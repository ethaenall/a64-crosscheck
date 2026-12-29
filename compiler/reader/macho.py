# SPDX-License-Identifier: Apache-2.0
"""Read fixed instruction images from a trusted, freshly built Rattle executable.

Adapted from arm64-model/oracle/emitted/check.py in the Mac verification work.
Addresses here are preferred virtual addresses, before the loader applies ASLR.
"""
from pathlib import Path
import struct
import subprocess

_HEADER = struct.Struct("<8I")
_SEGMENT = struct.Struct("<II16s4Q4I")
_SECTION = struct.Struct("<16s16sQQ8I")
_LC_SEGMENT_64 = 0x19
_LC_BUILD_VERSION = 0x32
_PLATFORM_MACOS = 1
_RELOC_FLAGS = 0x100 | 0x200  # S_ATTR_LOC_RELOC and S_ATTR_EXT_RELOC


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _text_image(data: bytes) -> tuple[int, bytes]:
    _require(len(data) >= _HEADER.size, "truncated Mach-O header")
    magic, cpu, subtype, kind, count, size, _, _ = _HEADER.unpack_from(data)
    _require((magic, cpu, subtype, kind) == (0xFEEDFACF, 0x0100000C, 0, 2),
             "expected a thin arm64 macOS executable")
    pos = _HEADER.size
    end = pos + size
    _require(end <= len(data) and count <= size // 8, "invalid load-command table")
    text = None
    seen_text = False
    seen_platform = False
    for _ in range(count):
        _require(pos + 8 <= end, "missing load command")
        tag, length = struct.unpack_from("<II", data, pos)
        _require(length >= 8 and length % 8 == 0 and pos + length <= end,
                 "invalid load-command size")
        start, pos = pos, pos + length
        if tag == _LC_BUILD_VERSION:
            _require(not seen_platform and length >= 24, "invalid build version")
            platform, _, _, tools = struct.unpack_from("<4I", data, start + 8)
            _require(platform == _PLATFORM_MACOS and length == 24 + 8 * tools,
                     "expected a macOS build")
            seen_platform = True
        if tag != _LC_SEGMENT_64:
            continue
        _require(length >= _SEGMENT.size, "truncated segment")
        _, _, name, vm, span, file, size, _, prot, sections, _ = _SEGMENT.unpack_from(data, start)
        _require(length == _SEGMENT.size + sections * _SECTION.size, "invalid section table")
        _require(file + size <= len(data) and size <= span and vm + span <= 2**64,
                 "invalid segment extent")
        if name.rstrip(b"\0") != b"__TEXT":
            continue
        _require(not seen_text and prot & 4, "duplicate or non-executable __TEXT")
        seen_text = True
        for offset in range(start + _SEGMENT.size, pos, _SECTION.size):
            sect, parent, addr, n, off, align, reloc, count_reloc, flags, *_ = _SECTION.unpack_from(
                data, offset)
            if sect.rstrip(b"\0") != b"__text":
                continue
            _require(text is None and parent == name, "ambiguous __text section")
            _require(flags & 0xFF == 0 and flags & 0x80000000, "expected regular instruction bytes")
            _require(reloc == count_reloc == 0 and not flags & _RELOC_FLAGS,
                     "expected fully linked __text without relocations")
            _require(2 <= align < 64 and addr % (1 << align) == 0 and off % (1 << align) == 0
                     and n > 0 and n % 4 == 0, "invalid __text alignment or length")
            _require(end <= off and file <= off and off + n <= file + size
                     and addr - vm == off - file, "inconsistent __text mapping")
            text = addr, data[off:off + n]
    _require(pos == end, "load-command count disagrees with size")
    _require(seen_platform, "missing macOS build version")
    if text is None:
        raise ValueError("missing __TEXT,__text")
    return text


def text_segment(path: Path) -> tuple[int, bytes]:
    """Check the signature and read the text section without running the file."""
    path = path.resolve(strict=True)
    data = path.read_bytes()
    result = subprocess.run(["/usr/bin/codesign", "--verify", "--strict", path],
                            capture_output=True, timeout=30)
    _require(result.returncode == 0, "Mach-O signature verification failed")
    _require(data == path.read_bytes(), "executable changed during verification")
    return _text_image(data)


def _address(value: int) -> bool:
    return type(value) is int and 0 <= value < 2**64 and value % 4 == 0


def checked_words(base: int, text: bytes, address: int, words: list[int]) -> None:
    """Require every little-endian word at its exact address. Never search for a match."""
    _require(_address(base) and _address(address) and len(text) % 4 == 0
             and base + len(text) <= 2**64, "invalid text address or extent")
    _require(words and all(type(w) is int and 0 <= w < 2**32 for w in words),
             "expected a nonempty list of 32-bit words")
    offset = address - base
    _require(0 <= offset and offset + 4 * len(words) <= len(text), "block outside __text")
    for i, word in enumerate(words):
        actual, = struct.unpack_from("<I", text, offset + 4 * i)
        if actual != word:
            raise ValueError(f"word mismatch at {address + 4*i:#x}, expected {word:#010x}, got {actual:#010x}")


def branch_target(pc: int, word: int) -> int:
    """Resolve a direct BL relative to the instruction itself, rejecting address wrap."""
    _require(_address(pc) and type(word) is int and word >> 26 == 0b100101, "expected aligned BL")
    displacement = word & 0x03FFFFFF
    if displacement & (1 << 25):
        displacement -= 1 << 26
    target = pc + displacement * 4
    _require(_address(target), "BL target outside address space")
    return target


def adr_target(pc: int, word: int) -> int:
    """Resolve an ADR byte address in a linked image. Its target may be unaligned."""
    _require(_address(pc) and type(word) is int and 0 <= word < 2**32
             and word & 0x9f000000 == 0x10000000, "expected aligned ADR")
    displacement = ((word >> 5) & 0x7ffff) * 4 + ((word >> 29) & 3)
    if displacement >= 1 << 20:
        displacement -= 1 << 21
    target = pc + displacement
    _require(0 <= target < 2**64, "ADR target outside address space")
    return target


def adrp_target(pc: int, word: int) -> int:
    """Resolve a signed 21-bit page displacement without wrapping the address space."""
    _require(_address(pc) and type(word) is int and 0 <= word < 2**32
             and word & 0x9f000000 == 0x90000000, "expected aligned ADRP")
    pages = ((word >> 5) & 0x7ffff) * 4 + ((word >> 29) & 3)
    if pages >= 1 << 20:
        pages -= 1 << 21
    target = (pc // 4096 + pages) * 4096
    _require(0 <= target < 2**64, "ADRP target outside address space")
    return target


def conditional_target(pc: int, word: int) -> int:
    """Resolve CBZ/CBNZ and TBZ/TBNZ at their linked PC, in either width."""
    _require(_address(pc) and type(word) is int and 0 <= word < 2**32
             and word & 0x7c000000 == 0x34000000, "expected aligned compare or test branch")
    bits = 14 if word & (1 << 25) else 19
    displacement = (word >> 5) & ((1 << bits) - 1)
    if displacement >= 1 << (bits - 1):
        displacement -= 1 << bits
    target = pc + 4 * displacement
    _require(_address(target), "branch target outside address space")
    return target
