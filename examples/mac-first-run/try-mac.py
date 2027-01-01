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

RUN = "52484412900"
PACKAGE = "rattle-aarch64-macos"
TARBALL = PACKAGE + ".tar.gz"
# Reviewed tarball SHA-256 -> (Foundation run, SHA-256 of the inner SHA256SUMS).
PINS = {
    # Mac branch 702ac5bd, artifact 18128729452.
    "f8c15e727912e82982328bfe8207dfac9182e3d20cc7a80b336e7343b2d21156": (
        "52484412900", "299d5823f63f418fbb7ebf09fb7dbdcebf2fdf1f93d001c2b188173ed5b87231"),
    # Mac branch d3a25029, artifact 17900728824.
    "29f8a82a01b576d4654ecda9ee477f9de6b4b1e6a93f3cee9864fd5f323c6186": (
        "51918299342", "024b1f6c1df867a59023958db84846d1a179e89770303f90e108be4c9c3f04b6"),
    # Earlier #610 test merge e8d88ca4, available from a saved archive.
    "dd33a4d48be4ce84fcb428d9fac8b33ad4ba7918ebb6c83e4c760095dce067bb": (
        "51897720755", "d2f0c63b641771c435c64d57e645007fc30393654d4192f9bb26da973350d1c8"),
}
PROJECT_SUMS = None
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


def destination(folder):
    root = folder.absolute()
    if root.exists() or root.is_symlink():
        sys.exit(f"{root} already exists. Pick a new folder.")
    if not root.parent.is_dir():
        sys.exit(f"Choose an existing parent folder. Can't find {root.parent}")
    # The package inventory rejects even one extra folder. Resolve aliases
    # before checking so an offline restore cannot break the original install.
    parent = root.parent.resolve()
    for folder in (parent, *parent.parents):
        if folder.name.casefold() == PACKAGE and (folder / "SHA256SUMS").is_file():
            sys.exit("Choose a folder outside the compiler package.")
    check_path(root)
    return root


def run_command(folder):
    path = str(folder) if folder.is_absolute() else "./" + str(folder)
    return shlex.quote(path + "/run")


def install(archive, root, *, downloaded=False):
    if not archive.is_file():
        sys.exit(f"Expected the original {TARBALL} at {archive}")
    check_quarantine(archive)
    with archive.open("rb") as source:
        data = source.read(41_174_491 + 1)  # Largest reviewed tarball plus one.
    pin = PINS.get(hashlib.sha256(data).hexdigest())
    if downloaded and (not pin or pin[0] != RUN):
        sys.exit(f"Archive SHA-256 mismatch. Expected Foundation run {RUN}.")
    if not pin:
        sys.exit("Archive SHA-256 mismatch. Use an original tarball from a reviewed Foundation run.")
    run, sums = pin
    if PROJECT_SUMS is not None and sums != PROJECT_SUMS:
        sys.exit("This backup belongs to a different build. Keep run and its original archive together.")
    # Bind the project to this one checksum list, independently of the installed
    # package and the optional backup. No paths or archive metadata enter the script.
    template = SCRIPT.read_text(encoding="utf-8")
    marker = "\nPROJECT_SUMS = None\n"
    if PROJECT_SUMS is None:
        if template.count(marker) != 1:
            sys.exit("Use the original try-mac.py to create a project.")
        template = template.replace(marker, f"\nPROJECT_SUMS = {sums!r}\n")
    root.mkdir(mode=0o700)
    (root / ".gitignore").write_text(f"/{PACKAGE}/\n/{TARBALL}\n/target/\n/.build-*/\n")
    print(f"Verified Foundation run {run}.", file=sys.stderr)
    if downloaded or PROJECT_SUMS is not None:
        backup = root / TARBALL
        with os.fdopen(os.open(backup, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600), "wb") as saved:
            saved.write(data)
        if backup.read_bytes() != data:
            sys.exit("Could not verify the saved archive. Keep the original.")
        print(f"Saved for offline setup at {backup}", file=sys.stderr, flush=True)
    # Extract exactly the verified bytes. The reviewed tarballs contain only directories and files.
    subprocess.run(["/usr/bin/tar", "-xzf", "-"], input=data, cwd=root, env=SYSTEM, check=True)
    (root / "src").mkdir()
    (root / "src/main.rt").write_bytes((root / PACKAGE / "hello.rt").read_bytes())
    (root / "Rattle.json").write_text(
        '{"name":"demo","version":"0.1.0","crates":{"demo":{"path":".","deps":["std"]}}}\n'
    )
    launcher = root / "run"
    launcher.write_text(template, encoding="utf-8")
    launcher.chmod(0o700)
    return sums


def check_inventory(package, manifest):
    # The reviewed manifests list regular files as "<sha256> *<relative path>".
    # shasum checks listed contents but would accept an extra module or a link
    # to a file with the right bytes. Inspect entries without following links.
    files = {package / line[66:] for line in manifest.decode("utf-8").splitlines()}
    files.add(package / "SHA256SUMS")
    directories = {parent for file in files for parent in file.relative_to(package).parents}
    pending = [package]
    while pending:
        folder = pending.pop()
        with os.scandir(folder) as entries:
            for entry in entries:
                path = Path(entry.path)
                if entry.is_dir(follow_symlinks=False) and path.relative_to(package) in directories:
                    pending.append(path)
                elif entry.is_file(follow_symlinks=False) and entry.name == ".DS_Store":
                    continue  # Finder metadata is local to this Mac.
                elif entry.is_file(follow_symlinks=False) and path in files:
                    files.remove(path)
                else:
                    sys.exit("Unexpected entry in the compiler package. Use a fresh project.")
    if files:
        sys.exit("A compiler package file is missing. Use a fresh project.")
    for name in ("build.sh", "rattle", "cargo-rattle"):
        if not os.access(package / name, os.X_OK):
            sys.exit(f"{name} is not executable. Use a fresh project.")


def check_package(root, sums):
    package = root / PACKAGE
    checksum = package / "SHA256SUMS"
    if package.is_symlink() or checksum.is_symlink() or not checksum.is_file():
        sys.exit("Expected an installed package and its original checksum list.")
    manifest = checksum.read_bytes()
    if hashlib.sha256(manifest).hexdigest() != sums:
        sys.exit("The package checksum list changed. Use a fresh project.")
    check_inventory(package, manifest)
    check_quarantine(package, package / "build.sh", package / "rattle", package / "cargo-rattle",
                     package / "libantt_facade.dylib")
    subprocess.run(["/usr/bin/shasum", "-a", "256", "-cq", "SHA256SUMS"],
                   cwd=package, env=SYSTEM, check=True)


def launch(root, sums):
    check_package(root, sums)
    package = root / PACKAGE
    # A native Mach-O header says nothing about which module was selected.
    src = root / "src"
    if any(src.rglob("*.arm64-macos.rt")) or any(src.rglob("*.rs")):
        print("Warning: this experimental compiler may ignore a .arm64-macos.rt file "
              "or choose Linux code in a Rust module. Use plain .rt files for this demo.",
              file=sys.stderr, flush=True)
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


def ready(root, sums, folder):
    check_package(root, sums)
    print("Package verified.", file=sys.stderr)
    print(f"Build and run with {run_command(folder)}", file=sys.stderr)


def main():
    if sys.platform != "darwin" or platform.machine() != "arm64" or int(platform.mac_ver()[0].split(".")[0]) < 15:
        sys.exit("Use a native Apple silicon Terminal on macOS 15 or later.")
    check_quarantine(SCRIPT)
    if PROJECT_SUMS is not None:
        usage = "Usage: ./run [--check-package | --new FOLDER]"
        if sys.argv[1:] in (["-h"], ["--help"]):
            print(usage)
            print("With no arguments, verify, build and run src/main.rt without proofs.")
            print("--check-package verifies the installed compiler without running it.")
            print(f"--new creates a fresh project offline from {TARBALL} beside this launcher.")
            print("It leaves your edits here and stops before building.")
            return
        if len(sys.argv) == 3 and sys.argv[1] == "--new" and not sys.argv[2].startswith("-"):
            folder = Path(sys.argv[2])
            root = destination(folder)
            sums = install(SCRIPT.with_name(TARBALL), root)
            return ready(root, sums, folder)
        check_path(SCRIPT.parent)
        if sys.argv[1:] == ["--check-package"]:
            check_package(SCRIPT.parent, PROJECT_SUMS)
            print("Package verified.", file=sys.stderr)
            return
        if len(sys.argv) != 1:
            sys.exit(usage)
        return launch(SCRIPT.parent, PROJECT_SUMS)
    parser = argparse.ArgumentParser(description=__doc__)
    runs = ", ".join(run for run, _ in PINS.values())
    parser.add_argument("archive", nargs="?", type=Path, help=f"saved {TARBALL} from a reviewed Foundation run ({runs})")
    parser.add_argument("--download", action="store_true", help=f"get Foundation run {RUN} with gh and keep the tarball")
    parser.add_argument("--prepare-only", action="store_true",
                        help="install and verify the project without running the compiler or demo")
    parser.add_argument("--into", type=Path, default=Path("rattle-demo"), help="new folder")
    args = parser.parse_args()
    if args.download == bool(args.archive):
        parser.error("provide an archive or use --download")
    root = destination(args.into)
    if args.download:
        gh = shutil.which("gh")
        if not gh:
            sys.exit("Download requires GitHub CLI. You can also pass a local .tar.gz instead.")
        print(f"Downloading the experimental Mac compiler from Foundation run {RUN}…", file=sys.stderr, flush=True)
        with tempfile.TemporaryDirectory(dir=root.parent) as tmp:
            # gh needs its own credentials. The compiler only receives the clean environment above.
            try:
                subprocess.run([Path(gh).absolute(), "run", "download", RUN, "--repo",
                                "github.com/rattle-foundation/rattle", "--name", PACKAGE, "--dir", tmp],
                               cwd=tmp, env=dict(os.environ, TMPDIR=tmp, PWD=tmp), check=True)
            except subprocess.CalledProcessError:
                print("Download failed. If you have a saved archive, replace --download with "
                      f"the path to {TARBALL}.", file=sys.stderr)
                raise
            sums = install(Path(tmp) / TARBALL, root, downloaded=True)
    else:
        sums = install(args.archive.absolute(), root)
    if args.prepare_only:
        return ready(root, sums, args.into)
    print(f"Edit {args.into / 'src/main.rt'}", file=sys.stderr)
    print(f"Run again with {run_command(args.into)}", file=sys.stderr, flush=True)
    launch(root, sums)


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
