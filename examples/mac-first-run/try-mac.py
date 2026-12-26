#!/usr/bin/python3 -I
# SPDX-License-Identifier: Apache-2.0
"""Start an editable project with Foundation's experimental Apple silicon compiler."""
import argparse
import hashlib
import os
from pathlib import Path
import platform
import shlex
import shutil
import struct
import subprocess
import sys
import tempfile

# Foundation #610, test merge e8d88ca476e8b497dffd9cf6fab66480d01f7b8d.
RUN = "51897720755"
PACKAGE = "rattle-aarch64-macos"
ARCHIVE = "dd33a4d48be4ce84fcb428d9fac8b33ad4ba7918ebb6c83e4c760095dce067bb"
SUMS = "d2f0c63b641771c435c64d57e645007fc30393654d4192f9bb26da973350d1c8"
SYSTEM = {"PATH": "/usr/bin:/bin:/usr/sbin:/sbin", "LANG": "en_US.UTF-8"}
SCRIPT = Path(__file__).resolve()


def check_quarantine(*paths):
    for path in paths:
        names = subprocess.check_output(["/usr/bin/xattr", path], env=SYSTEM)
        if b"com.apple.quarantine" in names.splitlines():
            sys.exit(f"macOS marked {path.name} as quarantined. Stopping without changing it.")


def check_path(root):
    # Stock build.sh passes absolute crate paths as name=path,dependency.
    if any(c in str(root) or c in str(root.resolve()) for c in ",="):
        sys.exit("The compiler treats commas and = as separators. Use a project path without either.")


def install(archive, root):
    if not archive.is_file():
        sys.exit(f"Expected the original {PACKAGE}.tar.gz at {archive}")
    check_quarantine(archive)
    with archive.open("rb") as source:
        data = source.read(41_171_941 + 1)  # Cap reads at the pinned size plus one.
    if hashlib.sha256(data).hexdigest() != ARCHIVE:
        sys.exit(f"Archive SHA-256 mismatch. Only Foundation run {RUN} is supported.")
    root.mkdir(mode=0o700)
    # Extract exactly the verified bytes. This pinned tar contains only directories and files.
    subprocess.run(["/usr/bin/tar", "-xzf", "-"], input=data, cwd=root, env=SYSTEM, check=True)
    (root / "src").mkdir()
    (root / "src/main.rt").write_bytes((root / PACKAGE / "hello.rt").read_bytes())
    (root / "Rattle.json").write_text(
        '{"name":"demo","version":"0.1.0","crates":{"demo":{"path":".","deps":["std"]}}}\n'
    )
    (root / ".gitignore").write_text(f"/{PACKAGE}/\n/target/\n/.build-*/\n")
    # A copy keeps the launcher independent of the original script and current directory.
    launcher = root / "run"
    launcher.write_bytes(SCRIPT.read_bytes())
    launcher.chmod(0o700)


def launch(root):
    package = root / PACKAGE
    check_quarantine(package, package / "build.sh", package / "rattle", package / "libantt_facade.dylib")
    if hashlib.sha256((package / "SHA256SUMS").read_bytes()).hexdigest() != SUMS:
        sys.exit("The package checksum list changed. Use a fresh project.")
    subprocess.run(["/usr/bin/shasum", "-a", "256", "-cq", "SHA256SUMS"],
                   cwd=package, env=SYSTEM, check=True)
    # A failed edit must never launch an earlier successful build.
    with tempfile.TemporaryDirectory(prefix=".build-", dir=root) as tmp:
        env = dict(SYSTEM, HOME=tmp, TMPDIR=tmp)
        app = Path(tmp) / "hello"
        subprocess.run([package / "build.sh", "src/main.rt", app], cwd=root, env=env, check=True)
        with app.open("rb") as binary:
            header = binary.read(16)
        # 64-bit Mach-O magic, CPU_TYPE_ARM64, MH_EXECUTE.
        if len(header) != 16 or struct.unpack("<II4xI", header) != (0xFEEDFACF, 0x0100000C, 2):
            sys.exit("Expected a native arm64 executable.")
        subprocess.run([app], cwd=root, env=env, check=True)


def main():
    if sys.platform != "darwin" or platform.machine() != "arm64" or int(platform.mac_ver()[0].split(".")[0]) < 15:
        sys.exit("Use a native Apple silicon Terminal on macOS 15 or later.")
    check_quarantine(SCRIPT)
    if SCRIPT.name == "run":
        if len(sys.argv) != 1:
            sys.exit("Usage: ./run")
        check_path(SCRIPT.parent)
        return launch(SCRIPT.parent)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", nargs="?", type=Path, help=f"original {PACKAGE}.tar.gz")
    parser.add_argument("--download", action="store_true", help=f"get Foundation CI run {RUN} with gh")
    parser.add_argument("--into", type=Path, default=Path("rattle-demo"), help="new folder")
    args = parser.parse_args()
    if args.download == bool(args.archive):
        parser.error("provide an archive or use --download")
    root = args.into.absolute()
    if root.exists() or root.is_symlink():
        sys.exit(f"{root} already exists. Pick a new folder with --into.")
    check_path(root)
    if args.download:
        gh = shutil.which("gh")
        if not gh:
            sys.exit("Download requires GitHub CLI. You can also pass a local .tar.gz instead.")
        print(f"Downloading the experimental Mac compiler from Foundation run {RUN}…", flush=True)
        with tempfile.TemporaryDirectory(dir=root.parent) as tmp:
            # gh needs its own credentials. The compiler only receives the clean environment above.
            subprocess.run([Path(gh).absolute(), "run", "download", RUN, "--repo",
                            "github.com/rattle-foundation/rattle", "--name", PACKAGE, "--dir", tmp],
                           cwd=tmp, env=dict(os.environ, TMPDIR=tmp, PWD=tmp), check=True)
            install(Path(tmp) / (PACKAGE + ".tar.gz"), root)
    else:
        install(args.archive.absolute(), root)
    folder = str(args.into) if args.into.is_absolute() else "./" + str(args.into)
    print(f"Edit {args.into / 'src/main.rt'}", file=sys.stderr)
    print(f"Run again with {shlex.quote(folder + '/run')}", file=sys.stderr, flush=True)
    launch(root)


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        print("Interrupted.", file=sys.stderr)
        sys.exit(130)
    except subprocess.CalledProcessError as e:
        sys.exit(e.returncode if e.returncode > 0 else 128 - e.returncode)
    except OSError as e:
        sys.exit(str(e))
