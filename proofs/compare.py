#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare validated A64 Crosscheck recordings with Mixed.emit and Mixed.eval."""

import io
import subprocess
from pathlib import Path


def request(batch):
    """Lean receives symbols and inputs only. Keep expected results in Python."""
    data = io.StringIO()
    print(batch.plan.functions, batch.plan.inputs, file=data)
    for program in batch.programs:
        print(program.ops or "-", file=data)
        for trial in program.trials:
            print(*trial.args[:3], file=data)
    return data.getvalue().encode("ascii")


def verify(batch, output):
    """Require the full ordered transcript including indices and a final newline."""
    stream = io.BytesIO(output)

    def expect(line):
        actual = stream.readline()
        if actual != (line + "\n").encode("ascii"):
            raise ValueError(f"expected {line!r}, got {actual[:160]!r}")

    total = steps = 0
    for i, program in enumerate(batch.programs, 1):
        expect(f"P {i} " + " ".join(map(str, program.words)))
        for j, trial in enumerate(program.trials, 1):
            x0, flags, count = trial.want[0], trial.want[2], trial.want[-1]
            expect(f"O {i} {j} {x0} {flags} {count}")
            total += 1
            steps += count
    expect(f"END {len(batch.programs)} {total} {steps}")
    if stream.read(1):
        raise ValueError("trailing data after Lean results")
    return total, steps


def compare(project, batch):
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run",
         str(Path(__file__).resolve().with_name("Bridge.lean"))],
        cwd=project, input=request(batch), stdout=subprocess.PIPE,
        check=True, timeout=600,
    )
    return verify(batch, result.stdout)
