# SPDX-License-Identifier: Apache-2.0
"""Translate the closed expression subset in arm64.rt into Lean bit vectors.

The front matter (enum declarations, ABI constants and mask_signed) has a
separate, reviewed interpretation. A change there must stop the translation.
No unrecognized token, statement or function can be silently skipped.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import re

PRELUDE = "bd2c7129a34d34ed85b020fad45d2ea97bdf5e3ffc3cb2f47f6f89f543b14cc1"
CORRECTED = "20b9d2abff10c6f8182d7a03bb53e72fe2d5f2632360d44e2ecae6cf5bff5e39"
TYPES = {"u32": "BitVec 32", "i64": "BitVec 64", "bool": "Bool",
         "Width": "BitVec 2", "Cond": "BitVec 4"}
TOKEN = re.compile(r"\s+|//[^\n]*|0x[\da-fA-F_]+|\d+(?:u32)?|[a-zA-Z_]\w*|"
                   r"::|==|<<|>>|=>|->|[|&=,.{}():;]")
OPS = {"|": (1, "|||"), "&": (2, "&&&"), "<<": (3, "<<<"), ">>": (3, ">>>")}
HEADER = """-- SPDX-License-Identifier: Apache-2.0
-- Generated from Rattle arm64.rt. Original copyright 2026 Anthropic PBC.
namespace Backend.Generated

-- The only enum operations needed by the word encoders. Codes 14 and 15
-- are outside Rattle's Cond type. Width is the log2 byte size.
def bits (w : BitVec 2) : BitVec 32 := w.setWidth 32
def code (c : BitVec 4) : BitVec 32 := c.setWidth 32
def invert (c : BitVec 4) := c ^^^ 1
def XZR : BitVec 32 := 31

-- Intended bit pattern. Backend.Signed proves equality to the repaired
-- wide mask, which is always representable on the final u32 cast.
def mask_signed (bits : BitVec 32) (v : BitVec 64) : BitVec 32 :=
  let mask := if bits ≥ 32 then 0xffffffff#32 else (1#32 <<< bits.toNat) - 1
  v.setWidth 32 &&& mask

"""


@dataclass(frozen=True)
class Function:
    name: str
    args: tuple[tuple[str, str], ...]
    body: str
    public: bool

    def binders(self):
        return "".join(f" ({k} : {TYPES[t]})" for k, t in self.args)

    def call(self):
        return self.name + "".join(f" {k}" for k, _ in self.args)


def tokens(text):
    pos = 0
    while pos < len(text):
        m = TOKEN.match(text, pos)
        if not m:
            raise ValueError(f"unexpected token at {text[pos:pos+30]!r}")
        pos = m.end()
        if not m[0].isspace() and not m[0].startswith("//"):
            yield m[0]


class Parser:
    def __init__(self, text):
        before, sep, rest = text.partition("fn rd_rn(")
        if not sep or hashlib.sha256(before.encode()).hexdigest() not in (PRELUDE, CORRECTED):
            raise ValueError("review the changed width, condition, register or signed-mask definitions")
        self.stream = iter(tokens(sep + rest))
        self.token = next(self.stream)
        self.arities = {"mask_signed": 2}

    def take(self, expected=None):
        t = self.token
        if not t or (expected is not None and t != expected):
            raise ValueError(f"expected {expected!r}, got {t!r}")
        self.token = next(self.stream, "")
        return t

    def accept(self, t):
        if self.token == t:
            self.take()
            return True
        return False

    def identifier(self):
        t = self.take()
        if not re.fullmatch(r"[A-Za-z_]\w*", t):
            raise ValueError(f"expected identifier, got {t!r}")
        return t

    def function(self):
        public = self.accept("pub")
        if self.accept("const"):
            name = self.identifier()
            self.take(":")
            self.take("u32")
            self.take("=")
            value = self.expr()
            self.take(";")
            return Function(name, (), value, public)
        self.take("fn")
        name = self.identifier()
        self.take("(")
        args = []
        while True:
            key = self.identifier()
            self.take(":")
            typ = self.take()
            if typ not in TYPES:
                raise ValueError(f"unexpected parameter type {typ}")
            if any(other == key for other, _ in args):
                raise ValueError(f"duplicate parameter {key}")
            args.append((key, typ))
            if not self.accept(","):
                break
        self.take(")")
        self.take("->")
        self.take("u32")
        body = self.block()
        self.arities[name] = len(args)
        return Function(name, tuple(args), body, public)

    def block(self):
        self.take("{")
        bindings = []
        while self.accept("let"):
            local = self.identifier()
            self.take("=")
            bindings.append(f"let {local} := {self.expr()}; ")
            self.take(";")
        value = self.expr()
        self.take("}")
        return "(" + "".join(bindings) + value + ")" if bindings else value

    def atom(self):
        if self.accept("("):
            value = self.expr()
            self.take(")")
        elif self.accept("if"):
            test = self.expr()
            if self.accept("=="):
                test += " = " + self.expr()
            yes = self.block()
            self.take("else")
            value = f"(if {test} then {yes} else {self.block()})"
        elif self.accept("match"):
            width = self.identifier()
            self.take("{")
            arms = []
            for variant in ("B8", "B16", "B32", "B64"):
                self.take("Width")
                self.take("::")
                self.take(variant)
                self.take("=>")
                arms.append(self.expr())
                self.take(",")
            self.take("}")
            value = arms[3]
            for i in (2, 1, 0):
                value = f"(if {width} = {i} then {arms[i]} else {value})"
        elif self.token[0:1].isdigit():
            number = self.take().removesuffix("u32").replace("_", "")
            if not 0 <= int(number, 0) < 2**32:
                raise ValueError(f"out-of-range u32 literal {number}")
            value = number + "#32"
        else:
            value = self.identifier()
            if self.accept("("):
                if value not in self.arities:
                    raise ValueError(f"unexpected call {value}")
                args = [self.expr()]
                while self.accept(","):
                    args.append(self.expr())
                self.take(")")
                if len(args) != self.arities[value]:
                    raise ValueError(f"wrong argument count for {value}")
                value = f"({value} {' '.join(args)})"
        while self.accept("."):
            method = self.take()
            self.take("(")
            if method == "wrapping_sub":
                value = f"({value} - {self.expr()})"
            elif method in ("invert", "bits", "code"):
                value = f"({method} {value})"
            else:
                raise ValueError(f"unexpected method {method}")
            self.take(")")
        return value

    def expr(self, minimum=0):
        left = self.atom()
        while self.token in OPS and OPS[self.token][0] >= minimum:
            prec, op = OPS[self.take()]
            if op in ("<<<", ">>>"):
                shift = self.take()
                if not shift.isdecimal() or int(shift) >= 32:
                    raise ValueError("expected a constant 32-bit shift amount below 32")
                right = shift
            else:
                right = self.expr(prec + 1)
            left = f"({left} {op} {right})"
        return left


def parse(text):
    parser = Parser(text)
    functions = {}
    while parser.token:
        item = parser.function()
        if item.name in functions:
            raise ValueError(f"duplicate declaration {item.name}")
        functions[item.name] = item
    return functions


def translate(functions):
    declarations = [f"def {f.name}{f.binders()} : BitVec 32 :=\n  {f.body}\n\n"
                    for f in functions.values()]
    return HEADER + "".join(declarations) + "end Backend.Generated\n"
