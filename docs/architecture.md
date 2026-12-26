# From a program to a claim

A wrong instruction can leave the exit status unchanged. A stale incremental build can even print the right constant. The checks below observe different parts of each run so a match has a precise meaning.

```mermaid
flowchart TD
    A["Reviewed compiler and facade"] --> B["Compile source and extract Mach-O text"]
    A --> C["2,048 generated programs"]
    B --> D["Check exact words and branch targets"]
    D --> E["Lean replay with Foundation A64"]
    D --> F["M5 Pro native calls"]
    G["Independent arithmetic"] --> F
    C --> H["Baseline, optimized and incremental"]
    I["Python reference checked against C"] --> J["Compare case-specific exit codes"]
    H --> J
    J --> K["Save failing source, edit history and reduced case"]
    L["Generated ARM64 call trees"] --> M["Native state and linked words"]
    M --> N["Replay on two Lean models and Python"]
```

## What the checks observe

1. **Native functions.** The [capture runner](../a64check/native.py) links the selected templates, checks the words, then records registers and flags. [Replay](../a64check/models.py) feeds the same words to each model as data. The [template proofs](../proofs/README.md) reason about fetched words and execution lengths. The models share ancestry.
2. **Emitted code.** The [Mach-O reader](../candidate/compiler/reader/macho.py) locates the text section in an arm64 executable and checks its ad hoc signature. The extractor follows the call instruction to the callee. A declaration about an unrelated copy of a function would not establish that the compiler emitted it. Fresh extraction and pinned comparisons connect the two. The reader, verifier, ABI conventions and hardware remain assumptions.
3. **Generated sources.** Several build modes share a backend. [Python](../candidate/differential.py) calculates each full word independently. [C](../candidate/test_differential.py) checks that calculation. Each program compares its result and returns a case-specific status. This can detect stale output, but a compiler bug in the comparison itself could mask an error. The native distance observer reads X0 separately.
4. **Installation.** The [archive verifier](../candidate/rattle_macos_archive.py) checks the package, simulates browser quarantine on a copy and builds outside the source tree. It can find missing files or broken packaging even when a compiler proof succeeds.

For one example, compare [the caller that expects 43](../candidate/compiler/Compiled/Extracted.lean) with the distance result of 42. The correct program exits 1. A constant-success executable fails that test.

## Check the Mac write stub separately

The linked errno table check lives upstream in [Foundation #507](https://github.com/rattle-foundation/rattle/pull/507). It reads the stub at a supplied address, checks the imported symbols and compares the mapping bytes. It is independent of the arithmetic examples. In a trusted Foundation checkout at [the merge commit](https://github.com/rattle-foundation/rattle/tree/f71a64f2b319ca71510e91537443748ed8578653/arm64-model/oracle), run the six reader tests with

```sh
cd arm64-model/oracle
python3 -B -m unittest -v test_functions.TestMapErrno
```

This exercises the reader against fixtures. A live check needs a signed Mac executable with that stub, its pre-ASLR entry address and the developer tools. No indirect-call model result follows from table readback.
