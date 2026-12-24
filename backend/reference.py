# SPDX-License-Identifier: Apache-2.0
"""Encode independent, assembler-produced samples as closed Lean propositions."""
from __future__ import annotations

from collections import defaultdict


def literal(typ, value):
    if type(value) is not int:
        raise ValueError("non-integer operand")
    if typ == "i64" and -(1 << 63) <= value < 1 << 63:
        return f"{value % (1 << 64)}#64"
    if typ == "bool" and value in (0, 1):
        return ("false", "true")[value]
    width = {"u32": 32, "Cond": 4, "Width": 2}.get(typ)
    if width and 0 <= value < (14 if typ == "Cond" else 1 << width):
        return f"{value}#{width}"
    raise ValueError(f"invalid {typ} operand {value}")


def assembled(fs, rows):
    cases = defaultdict(list)
    if len(rows) != 8203 or len({(n, tuple(a)) for n, a, _ in rows}) != len(rows):
        raise ValueError("missing or duplicate assembler cases")
    if {n for n, _, _ in rows} != {n for n, f in fs.items() if f.public}:
        raise ValueError("incomplete assembler coverage")
    for name, operands, word in rows:
        args = fs[name].args
        if len(args) != len(operands):
            raise ValueError(f"wrong arity for {name}")
        call = name + "".join(" " + literal(t, v) for (_, t), v in zip(args, operands))
        cases[name].append(f"Generated.{call} = {literal('u32', word)}")
    header = """-- SPDX-License-Identifier: Apache-2.0
-- The object file is data only. It never executes.
import Backend.Generated

namespace Backend.Assembled
"""
    parts = [header]
    for name, checks in cases.items():
        for i in range(0, len(checks), 32):
            goal = " ∧\n    ".join(checks[i:i + 32])
            parts.append(f"\ntheorem word_{name}_{i//32} :\n    {goal} := by\n  decide +kernel\n")
    return "".join(parts) + "\nend Backend.Assembled\n"


def constants():
    """Bind the strict MIR load_imm expectations to the Lean selector on the same inputs."""
    import bufcheck
    blocks = ["-- SPDX-License-Identifier: Apache-2.0\nimport Backend.Constant\n"
              "namespace Backend.Plans\nopen Backend.Constant\n"]
    for rd in range(32):
        cases = []
        for val in bufcheck._values():
            words = ", ".join(f"{word:#010x}" for word in bufcheck._expected(rd, val))
            cases.append(f"loadImm {rd} {val:#018x} = [{words}]")
        for i in range(0, len(cases), 32):
            blocks.append(f"\ntheorem plan_{rd}_{i//32} :\n    " + " ∧\n    ".join(cases[i:i+32]) +
                          " := by\n  decide +kernel\n")
    return "".join(blocks) + "\nend Backend.Plans\n"


def branches():
    """Use the same B/BL guard vectors in strict MIR and the direct-branch theorem model."""
    import linkcheck
    blocks = ["-- SPDX-License-Identifier: Apache-2.0\nimport Backend.Direct\n"
              "namespace Backend.Sites\nopen Backend.Direct\n"]
    cases = []
    for row in linkcheck._cases():
        start, emitted, index, target, link = row
        word = linkcheck._expected(row)
        result = f"some {word:#010x}" if word else "none"
        cases.append(f"fixup {str(link).lower()} (site {start} {emitted} {index}) {target} = {result}")
    for i in range(0, len(cases), 32):
        blocks.append(f"\ntheorem branch_{i//32} :\n    " + " ∧\n    ".join(cases[i:i+32]) +
                      " := by\n  decide +kernel\n")
    return "".join(blocks) + "\nend Backend.Sites\n"
