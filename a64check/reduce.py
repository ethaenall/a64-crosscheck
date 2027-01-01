# SPDX-License-Identifier: Apache-2.0
"""Isolate a model disagreement and remove operations while it persists."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

from . import corpus, models, spec


@dataclass(frozen=True)
class Mismatch:
    function: int
    case: int
    field: str
    expected: int
    actual: int


def first(binary: Path, batch: corpus.Batch, function=None, case=None):
    """Keep the first difference, but reject any incomplete or malformed run."""
    found = None
    output = models.run(binary, batch)
    for i, j, program, trial, got in models.responses(output, batch):
        if max(got) > corpus.MASK or got[2] >= 16 or not 1 <= got[-1] <= len(program.words):
            raise ValueError(f"model function {i}, input {j} returned an out-of-range value")
        if found or function not in (None, i) or case not in (None, j):
            continue
        for field, want, actual in zip(models.FIELDS.split(), trial.want, got):
            if want != actual:
                found = Mismatch(i, j, field, want, actual)
                break
    return found


def single(batch: corpus.Batch, original: Mismatch, ops: str) -> corpus.Batch:
    """Recompute both the instruction words and the reference after a deletion."""
    program = batch.programs[original.function - 1]
    args = program.trials[original.case - 1].args
    x, y, flags, sp, fp, lr = args
    result, nzcv, steps = spec.evaluate(ops, x, y, flags)
    trial = corpus.Trial(args, (result, y, nzcv, sp, fp, lr, lr, steps))
    plan = corpus.Plan(batch.plan.seed, 1, 1, batch.plan.profile)
    return corpus.Batch(plan, [corpus.Program(ops, program.pc, spec.encode(ops), [trial])])


def check_selection(batch: corpus.Batch, function, case):
    if function is not None and not 1 <= function <= batch.plan.functions:
        raise ValueError("function outside the recording")
    if case is not None and (function is None or not 1 <= case <= batch.plan.inputs):
        raise ValueError("select a function and a valid input within it")


def minimize(binary: Path, batch: corpus.Batch, function=None, case=None):
    """Use a verified replay batch, whose register addresses are synthetic."""
    check_selection(batch, function, case)
    original = first(binary, batch, function, case)
    if original is None:
        raise ValueError("no model mismatch for the selected cases")

    program = batch.programs[original.function - 1]
    ops = program.ops
    current = first(binary, single(batch, original, ops))
    if current != Mismatch(1, 1, original.field, original.expected, original.actual):
        raise ValueError("the selected mismatch did not reproduce in isolation")

    # Each symbol includes its entire branch pair or call frame. Restart after
    # each deletion because removing a later operation may free an earlier one.
    while ops:
        tried = set()
        for index in range(len(ops)):
            shorter = ops[:index] + ops[index + 1:]
            if shorter in tried:
                continue
            tried.add(shorter)
            candidate = first(binary, single(batch, original, shorter))
            if candidate and candidate.field == original.field:
                ops, current = shorter, candidate
                break
        else:
            break

    result = single(batch, original, ops)
    if first(binary, result) != current:
        raise ValueError("the reduced mismatch did not repeat")
    return {
        "function": original.function, "input": original.case, "field": original.field,
        "original": {"operations": program.ops, "words": len(program.words),
                     "expected": original.expected, "actual": original.actual},
        "reduced": {"operations": ops, "words": len(result.programs[0].words),
                    "expected": current.expected, "actual": current.actual},
        "reader_input": models.request(result).decode("ascii"),
    }
