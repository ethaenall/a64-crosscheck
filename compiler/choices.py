# SPDX-License-Identifier: Apache-2.0
"""Bind each proved selection program to its own signed caller and BL target."""
from dataclasses import replace
import struct
import subprocess

from build_cases import BASE, HERE, Image, build, digest, literal, replace_once, require
from reader.macho import branch_target, checked_words, text_segment

CASES = (("minimum", 19, 61, min), ("maximum", 61, 19, max))


def extract(binary, name, x, y):
    stamp = digest(binary)
    subprocess.run(["/usr/bin/codesign", "--verify", "--strict", binary], check=True)
    base, text = text_segment(binary)
    require(base == BASE and stamp == digest(binary), "unstable choice image")
    main = struct.unpack_from("<24I", text)
    calls = [j for j, w in enumerate(main) if w >> 26 == 37]
    require(calls == [10] and main.index(0xd65f03c0) == 23, "unexpected choice caller")
    target = branch_target(base + 40, main[10])
    require(target == BASE + 0x784, "unexpected choice BL target")
    fn = struct.unpack_from("<21I", text, target - base)
    require(fn.index(0xd65f03c0) == 20, "unexpected choice callee")
    return Image(name, x, y, 42, binary, stamp, main, fn, 10, target)


def programs(repo, work):
    logic = work / "logic" / "linux_logic.hashes"
    stamp = digest(logic)
    images = []
    for name, x, y, reference in CASES:
        src = (HERE / "fixture" / f"{name}.rt").read_text(encoding="utf-8")
        binary, theorem = build(repo, work / name, work / "logic", src,
                                crate="choose_demo", proof="choose.antt")
        images.append(extract(binary, name, x, y))
        # Swap one arm but leave both contracts unchanged.
        wrong = replace_once(src, "{ a } else" if reference is min else "{ b } else",
                             "{ b } else" if reference is min else "{ a } else")
        build(repo, work / (name + "-bad"), work / "logic", wrong, "choose-ensures-as-written",
              crate="choose_demo", proof="choose.antt")
        print(f"PASS {name} source theorem {theorem}, incorrect arm rejected", flush=True)
    require(digest(logic) == stamp, "logic libraries changed during choice proofs")
    return images


def observations(images):
    require([(i.name, i.a, i.b, i.call, i.status) for i in images] ==
            [(name, a, b, 10, 42) for name, a, b, _ in CASES], "wrong choice cases")
    source = """-- SPDX-License-Identifier: Apache-2.0
-- Linked output checked by choices.observations.
import Compiled.Choice

namespace Compiled
"""
    for i in images:
        b = "true" if i.name == "maximum" else "false"
        source += f"""
-- {i.name} Mach-O SHA-256 {i.sha}
theorem words_{i.name} :
    mainPC = {BASE:#x} ∧ fnPC = {i.target:#x} ∧
    choiceMain {b} = {literal(i.main)} ∧
    choiceWords {b} = {literal(i.fn)} := by
  decide +kernel
"""
    return source + "\nend Compiled\n"


def mutation_checks(images, source):
    count = 0
    for i, image in enumerate(images):
        base, text = text_segment(image.binary)
        for key, pc in (("main", base), ("fn", image.target)):
            words = getattr(image, key)
            checked_words(base, text, pc, words)
            data = bytearray(text)
            for bit in range(32 * len(words)):
                offset = pc - base + bit // 8
                data[offset] ^= 1 << (bit % 8)
                actual = struct.unpack_from(f"<{len(words)}I", data, pc - base)
                variants = images.copy()
                variants[i] = replace(image, **{key: actual})
                require(observations(variants) != source, "unchanged choice proof input")
                try:
                    checked_words(base, data, pc, words)
                except ValueError as error:
                    require(f"word mismatch at {pc + bit // 32 * 4:#x}," in str(error), str(error))
                    count += 1
                else:
                    raise ValueError(f"missed {image.name} {key} bit {bit}")
                data[offset] ^= 1 << (bit % 8)
    require(count == 2880, "incomplete choice sweep")
    print(f"PASS {count} single-bit changes rejected across both choice images", flush=True)
