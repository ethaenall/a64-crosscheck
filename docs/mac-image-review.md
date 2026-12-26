# Why eleven signed images changed

Foundation’s [Mac branch build d3a2502](https://github.com/rattle-foundation/rattle/actions/runs/51918299342) produced different executables from the [earlier test build e8d88ca](hosted-archive.md). All eleven full-file digests changed. The [comparison](../results/foundation-linked-images.json) shows identical bytes at the same address in each 16,384-byte `__TEXT,__text` section.

The newer images have 112 chained imports, up from 106. The six additions are `_gettimeofday`, `_settimeofday`, `_clock_settime`, `_time`, `_times` and `_utime`. Differences include the loader commands, UUID, global offset table and link-edit data. Matching instruction bytes alone cannot establish equivalent behavior after loading.

## What the verifier accepts

The [new manifest](../candidate/manifests/foundation-ci-d3a2502.json) pins the compiler, archive, source revision, logic libraries, theorem, model and all eleven executables. The earlier manifests are unchanged.

For the nine distance examples, only the SHA-256 comments vary in the generated Lean file. The verifier still compares the entire generated file against the reviewed template. A different instruction, address, call target or step count fails that comparison. AND and XOR keep separate image and instruction checks.

Two clean proof builds produced identical theorem files for this compiler. The compiler UUID changed between builds, which affected the kernel build ID. The eleven AnTT module bodies in the base theorem matched the earlier build. The Lean proof covers the modeled functions. It does not cover external calls or the dynamic loader.

## One Apple silicon run

On an Apple M5 Pro with macOS 27.2, [the complete run](../results/foundation-ci-d3a2502.json) matched the reference on 2,048 programs in each of three modes. Across 6,144 comparisons, the two builds always returned the same exit status and always produced different executable hashes. The eleven linked fixtures above are the only images in this comparison whose full instruction sections were checked for equality.

* The proof check replayed nine Lean modules, audited 28 named theorems and rejected three false claims. A native copy of the distance function matched 103,175 full-width results.
* The verifier rejected four incorrect source programs and 1,600 single-bit changes. In each mode it reduced a deliberately wrong program from nine operations to two.
* A separate 256-program run matched the first 256 cases in each mode, including every binary digest. The matrix checks that ordered list independently of the checksum supplied in the report.

These results cover one machine and two specific CI archives. The three modes share a compiler backend. Each generated program checks its result internally and signals success or failure through its exit status.

## Reproduce the comparison

Use a native Apple silicon Mac with Python 3.11+, Apple’s Command Line Tools, Lean 4.33.1 and an authenticated GitHub CLI. Start in the A64 Crosscheck repository root. Inspect the two Foundation runs before executing either compiler. Both are experimental CI artifacts and can expire. If you saved the exact tarballs, set `before` and `after` to their paths.

```sh
work=$(mktemp -d)
gh run download 51897720755 -R rattle-foundation/rattle -n rattle-aarch64-macos -D "$work/first"
gh run download 51918299342 -R rattle-foundation/rattle -n rattle-aarch64-macos -D "$work/second"
before="$work/first/rattle-aarch64-macos.tar.gz"
after="$work/second/rattle-aarch64-macos.tar.gz"
python3 -IB candidate/compare_links.py foundation-ci-e8d88ca "$before" \
    foundation-ci-d3a2502 "$after" > "$work/images.json" &&
    cmp "$work/images.json" results/foundation-linked-images.json
```

[The comparison](../candidate/compare_links.py) verifies the packages, links the same fixtures from MIR with each compiler, checks image hashes and code signatures, then compares the instruction sections. It never runs the generated programs. Use the full check below for execution and proofs.

## Check the Mac branch archive

```sh
commit=d3a25029edd15863c2752f4d1507cefebccf52a8
git init --bare -q "$work/foundation.git"
git -C "$work/foundation.git" fetch --no-tags --depth=1 \
    https://github.com/rattle-foundation/rattle.git "$commit"
python3 -IBu candidate/verify_candidate.py "$after" --repo "$work/foundation.git" \
    --candidate foundation-ci-d3a2502 --out "$work/run"
python3 -IB candidate/matrix.py "$work/run"
python3 -IB candidate/test_differential.py --controls "$after" --candidate foundation-ci-d3a2502
```

To replay only the Lean checks on Linux or macOS, use a trusted Foundation checkout with the pinned model. The compiler archive is optional for this step.

```sh
python3 -IBu candidate/replay.py "$FOUNDATION" --candidate foundation-ci-d3a2502
```

See [proof assumptions](../candidate/README.md#what-is-proved) and [how to review future revisions](releases.md#review-a-new-compiler).
