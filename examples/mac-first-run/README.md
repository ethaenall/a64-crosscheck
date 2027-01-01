# Run Rattle on an Apple silicon Mac

You’ll need macOS 15 or later, a native Terminal and Apple’s Command Line Tools. For the first download, sign in to the GitHub CLI with an account that can read [Foundation’s Mac build](https://github.com/rattle-foundation/rattle/actions/runs/52484412900). Already saved the launcher and compiler? [Start offline](#make-another-project-offline).

**This compiler is experimental and skips proofs.** Review the [launcher](try-mac.py) and the build before running them. Your program runs with your account’s file permissions. If macOS marks a file as quarantined, stop and check its source. The launcher leaves quarantine in place.

## Get the example

In a fresh folder, check out the scripts, license and credits at the reviewed commit. Stop if any command fails.

```sh
(
  set -eu
  revision=ab7f038fcf34ce10f3d059f6d9426a430b4f1ca5
  git clone --filter=blob:none --no-checkout https://github.com/ethaenall/a64-crosscheck.git a64-tryout
  cd a64-tryout
  git sparse-checkout set --no-cone '/examples/mac-first-run/*.py' '/LICENSE' '/NOTICE'
  git checkout --detach "$revision"
  test "$(git rev-parse HEAD)" = "$revision"
)
```

## Build and run

From the folder containing `a64-tryout`, run

```sh
/usr/bin/python3 -IB a64-tryout/examples/mac-first-run/try-mac.py --download
```

Expect a proof warning and **`Hello from Rattle on macOS`**. Your project lives in `rattle-demo`. The download also saves the verified archive there for [offline use](#make-another-project-offline).

GitHub lists [the download](https://github.com/rattle-foundation/rattle/actions/runs/52484412900/artifacts/18128729452) for expiry on **January 5, 2027 at 09:02 UTC**. The launcher requests this exact run. If it becomes unavailable, use a saved archive. Existing projects can still build offline.

**Already using an older build?** Keep its `run` and archive together. To try the new compiler, use the updated checkout above and add `--into rattle-next` to the download command. Try the greeting before copying over your edits. To go back to your original project, run `./rattle-demo/run` from its parent folder.

## Check the package before running the compiler

To keep a copy for later, you can use this **instead of** the build command above. It downloads the pinned archive, saves it under `rattle-ready`, extracts the package and checks the installation. It stops before running the compiler or the demo.

```sh
/usr/bin/python3 -IB a64-tryout/examples/mac-first-run/try-mac.py --download --prepare-only --into rattle-ready &&
./rattle-ready/run --check-package
```

Already have a saved archive? Replace `--download` with its path, for example `rattle-demo/rattle-aarch64-macos.tar.gz`. That works offline and keeps the original archive in place.

Both commands should print **`Package verified.`** The second command works offline. It checks the installed compiler files and leaves your edits alone. It does not check your source, the backup tarball or the launcher itself. Run `./rattle-ready/run` when you want to compile. Use `rattle-ready` in place of `rattle-demo` below.

## Try an edit

**Keep your edits in plain `.rt` files.** In the launcher test, build `702ac5b` selected both `pick.arm64-macos.rt` and the macOS branch of a Rust module. The two older builds chose `pick.rt` instead of its Mac-specific sibling. Build `d3a2502` also chose the Linux branch in the Rust example. The launcher warns if it sees a `.rs` or `.arm64-macos.rt` file under `src`. It still runs your program. The warning does not check which branch ran.

Open `rattle-demo/src/main.rt`. Replace the greeting inside `main` with these two lines.

```rattle
    let x: u32 = true;
    println!("The answer is {}", x);
```

```sh
./rattle-demo/run
```

The compiler points at `true`. Replace it with `42`, save and rerun. Expect **`The answer is 42`**. A failed build never runs the previous program.

## Make another project offline

After `--download`, keep two files together for your own offline use. You can move them to a folder without the rest of the project.

* `rattle-demo/run`
* `rattle-demo/rattle-aarch64-macos.tar.gz`

If an older launcher prints `Usage: ./run`, use the saved archive command below. A local archive install leaves the file where it was. To use `--new`, copy the matching archive beside `run` first.

From the parent of `rattle-demo`, run

```sh
./rattle-demo/run --new rattle-offline &&
./rattle-offline/run
```

The first command checks the archive against the original build, sets up a fresh greeting, checks the installation and stops. It copies the launcher and archive so you can repeat this from the new folder. Your edits stay in the old project. Each new project needs space for the compiler plus about 41 MB for the archive. The second command compiles and prints **`Hello from Rattle on macOS`**.

If the transfer lost execute permissions, use `/usr/bin/python3 -IB ./rattle-demo/run --new rattle-offline`. Stop if macOS flags a file as quarantined.

**An older launcher or a tarball without a launcher?** With the checkout above, use

```sh
/usr/bin/python3 -IB a64-tryout/examples/mac-first-run/try-mac.py rattle-demo/rattle-aarch64-macos.tar.gz --into rattle-offline --prepare-only &&
./rattle-offline/run
```

You can substitute the path to any supported archive. The archive and extracted compiler are excluded from Git in the project.

## If setup stops

* If the GitHub download fails or expires, use [a saved copy](#make-another-project-offline) from any of the three reviewed builds. Without one, wait for a reviewed replacement.
* If the package check fails, keep your `src` folder. Set up a fresh project and copy your edits across.
* During compilation, press Control-C to stop. Retry with the command printed before the build.
* If setup stopped before you saw that command, repeat setup with `--into "Another project"`. The launcher refuses to overwrite existing folders.
* Spaces and Unicode work. Avoid commas and equals signs in project paths because the compiler treats them as separators.

## What the launcher checks

The default download is [Foundation’s Mac branch build `702ac5b`](https://github.com/rattle-foundation/rattle/actions/runs/52484412900). The launcher checks the tarball’s SHA-256 before extracting it. For local installs it also accepts the two earlier archives below. Each generated launcher stays tied to its original package.

| Foundation build | Files in the checksum list | SHA-256 of `rattle-aarch64-macos.tar.gz` |
| --- | ---: | --- |
| [`702ac5b`](https://github.com/rattle-foundation/rattle/actions/runs/52484412900) | 1,351 | `f8c15e727912e82982328bfe8207dfac9182e3d20cc7a80b336e7343b2d21156` |
| [`d3a2502`](https://github.com/ethaenall/a64-crosscheck/blob/1af9ead97f14dccadb9180e3f33a0ca671385d7e/docs/mac-image-review.md) | 1,330 | `29f8a82a01b576d4654ecda9ee477f9de6b4b1e6a93f3cee9864fd5f323c6186` |
| [`e8d88ca`](https://github.com/rattle-foundation/rattle/actions/runs/51897720755) | 1,330 | `dd33a4d48be4ce84fcb428d9fac8b33ad4ba7918ebb6c83e4c760095dce067bb` |

The [#610 run](https://github.com/rattle-foundation/rattle/pull/610) lists the PR head `15f7075`. Its package identifies the test merge `e8d88ca` in `VERSION`.

On each run the launcher checks the pinned checksum list and every file it names. It rejects symbolic links, missing or extra files, unexpected directories and missing execute permission on the three tools. Finder’s regular `.DS_Store` files are allowed. Keep edits outside the compiler package.

For a normal run it uses the package’s `build.sh` to rebuild one file in a fresh temporary directory, then checks for an arm64 executable. The compiler and program get a temporary home and a minimal environment. Keep the compiler folder and its licenses together. Nothing is installed system-wide.

## Optional package manager

The launcher works with Apple’s Python 3.9. For the full project workflow, use Python 3.11 or later with the generated `Rattle.json`. This direct command uses your normal environment, skips the launcher’s checks and can reuse builds under `target/`. It can also cache compiler information in `~/.cache/cargo-rattle/`.

```sh
cd rattle-demo &&
python3 -IB rattle-aarch64-macos/cargo-rattle run --compiler "$PWD/rattle-aarch64-macos"
```

## Test the launcher

From the example folder, run `python3 -IB test_inventory.py` on macOS or Linux. On an Apple silicon Mac, `/usr/bin/python3 -IB check-offline.py` tests setup with a temporary fixture. It checks that the normal pins reject the fixture before trusting it in the test process. No download or working compiler is needed.

To test the [actual compiler](check-mac.py), pass the original archives to `/usr/bin/python3 -IB check-mac.py NEW.tar.gz PREVIOUS.tar.gz EARLIER.tar.gz`. A subset works too. The test report identifies any cases that need another archive. Tests use temporary projects and a local stand-in for the GitHub download.
