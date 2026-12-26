# Run Rattle on an Apple silicon Mac

Start with macOS 15 or later, a native Terminal and Apple’s Command Line Tools. This example uses Foundation’s experimental compiler. **Builds skip proofs.** The launcher runs code with your account’s file permissions.

Review the scripts and [Foundation CI build](https://github.com/rattle-foundation/rattle/actions/runs/51897720755) before you start. If macOS marks a script or download as quarantined, stop and check its source. The launcher leaves quarantine in place.

## Get the example

If you already have a trusted checkout, use its [try-mac.py](try-mac.py) directly. Otherwise, run these commands in a fresh folder. They check out the example at its reviewed commit. Stop if any command fails.

```sh
(
  set -eu
  revision=7c48b71a40517f7dabb4ca995b0e9714630ad744
  printf '%s\n' "$revision" | grep -Eq '^[0-9a-f]{40}$'
  git clone --filter=blob:none --no-checkout https://github.com/ethaenall/a64-crosscheck.git a64-tryout
  cd a64-tryout
  git sparse-checkout set --no-cone '/examples/mac-first-run/'
  git checkout --detach "$revision"
  test "$(git rev-parse HEAD)" = "$revision"
)
```

## Build and run

GitHub lists [this artifact](https://github.com/rattle-foundation/rattle/actions/runs/51897720755/artifacts/17893191676) for expiry on **2027-01-02 at 04:54 UTC**. From the directory containing `a64-tryout`, use an authenticated GitHub CLI to download it while available.

```sh
/usr/bin/python3 -IB a64-tryout/examples/mac-first-run/try-mac.py --download
```

Expect a proof warning and **`Hello from Rattle on macOS`**. You can [edit the program now](#try-an-edit).

The script prints the rerun command before it starts compiling. If you press Control-C during the build, retry with that command. If setup stopped before you saw it, repeat setup with `--into "Another project"`. The script refuses to overwrite existing folders. Spaces and Unicode work. Avoid commas and equals signs in project paths because the compiler treats them as separators.

## Optional offline install

To keep a copy for a later install, download the original tarball while the artifact is available. The launcher’s `--download` option only keeps the extracted compiler.

```sh
gh run download 51897720755 -R rattle-foundation/rattle -n rattle-aarch64-macos -D saved
```

To install offline, use the saved tarball in a fresh folder or choose a second project as below. This command also works after expiry.

```sh
/usr/bin/python3 -IB a64-tryout/examples/mac-first-run/try-mac.py saved/rattle-aarch64-macos.tar.gz --into rattle-offline
```

## Try an edit

For the offline example, substitute `rattle-offline` for `rattle-demo` below. Replace the greeting inside `rattle-demo/src/main.rt` with these two lines.

```rattle
    let x: u32 = true;
    println!("The answer is {}", x);
```

```sh
./rattle-demo/run
```

The compiler points at `true`. Replace it with `42`, save and run again. Expect `The answer is 42`. A failed build never runs the previous program.

## What the launcher checks

The compiler comes from [Foundation #610](https://github.com/rattle-foundation/rattle/pull/610), test merge `e8d88ca476e8b497dffd9cf6fab66480d01f7b8d`. The inner tarball’s SHA-256 is `dd33a4d48be4ce84fcb428d9fac8b33ad4ba7918ebb6c83e4c760095dce067bb`.

The launcher checks the pinned checksum list and all 1,330 entries on each run. It uses the package’s `build.sh` to rebuild one file in a fresh temporary directory, then checks for an arm64 executable. The compiler and program get a temporary home and a minimal environment. Keep the local compiler folder and its licenses together. Nothing is installed system-wide.

## Optional package manager

The launcher works with Apple’s Python 3.9. For the full project workflow, use Python 3.11 or later with the generated `Rattle.json`. This direct command uses your normal environment, skips the launcher’s checks and can reuse cached builds under `target/`.

```sh
cd rattle-demo
python3 -IB rattle-aarch64-macos/cargo-rattle run --compiler "$PWD/rattle-aarch64-macos"
```

To run the [tests](check-mac.py), pass the original tarball to `/usr/bin/python3 -IB check-mac.py` from the example folder. Tests use temporary projects.
