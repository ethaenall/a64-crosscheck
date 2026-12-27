# SPDX-License-Identifier: Apache-2.0
"""Exercise the sibling edit protocol without a Rattle installation."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import sibling_recovery as sr

MAC = "pick.arm64-macos.rt"
MISSING = ("error: there is no {}, which this target needs, since the module has a file "
           "for another target: only `x86_64-linux` reads its plain `.rt` file\n")


class Diagnostics(unittest.TestCase):
    def test_only_the_missing_mac_sibling_explains_a_failure(self):
        folder = Path.cwd() / "trial Ω"
        relative = MISSING.format(MAC)
        full = MISSING.format(folder / MAC)
        for line in (relative, full):
            self.assertEqual(sr.classify(("checks no proof\n" + line).encode(), folder), "missing-mac")
        for line in (relative + full, full + "error: private\n", MISSING.format(folder.parent / MAC),
                     MISSING.format("pick.rt"), relative.replace("x86_64-linux", "arm64-macos"),
                     relative.replace("plain `.rt` file", "other file")):
            with self.subTest(line=line):
                self.assertEqual(sr.classify(line.encode(), folder), "other")
        self.assertEqual(sr.classify(b"checks no proof\n", folder), "none")


@unittest.skipUnless(os.name == "posix", "the Mac runner polls pipe descriptors")
class Recovery(unittest.TestCase):
    def test_replies_are_complete_lines(self):
        for data in (b"ok\n", b"failed\n", b"", b"ok", b"fail", b"failed!\n", b" ok\n", b"\xff\n"):
            reader, writer = os.pipe()
            with self.subTest(data=data), os.fdopen(reader, "rb", buffering=0) as stream:
                with os.fdopen(writer, "wb") as output:
                    output.write(data)
                if data in (b"ok\n", b"failed\n"):
                    self.assertEqual(sr.reply(stream), data.decode().strip())
                else:
                    with self.assertRaises(ValueError):
                        sr.reply(stream)

    def exercise(self, fault=""):
        with tempfile.TemporaryDirectory(prefix="siblings Ω ") as tmp:
            root = Path(tmp).resolve()
            kit = root / "kit"
            start = subprocess.Popen
            launches = []

            def compiler(argv, **kwargs):
                self.assertEqual(argv[0], kit / "rattle")
                self.assertEqual(argv[argv.index("--target") + 1], "arm64-macos")
                launches.append("--incremental" in argv)
                return start([sys.executable, "-IB", "-c", COMPILER, fault, MISSING, *argv[1:]], **kwargs)

            def execute(image, env):
                return int(image.read_bytes()), "0" * 64

            with patch.object(subprocess, "Popen", side_effect=compiler), \
                    patch.object(sr.cases, "native"), patch.object(sr.differential, "execute", execute):
                report = sr.run(kit, root, {})
            self.assertEqual(launches, [True] + [False] * 5)
            self.assertNotIn(str(root), json.dumps(report))
            self.assertNotIn("private", json.dumps(report))
            return report

    def test_both_modes_recover_after_each_missing_module(self):
        report = self.exercise()
        for mode in ("baseline", "incremental"):
            rows = report[mode]
            self.assertEqual([r["step"] for r in rows],
                             ["plain", "add-linux", "add-mac", "remove-mac", "remove-linux"])
            for field in ("expected", "exit"):
                self.assertEqual([r[field] for r in rows], [17, None, 53, None, 17])
            self.assertTrue(all(r["matches"] for r in rows))

    def test_a_stale_file_a_wrong_error_or_a_wrong_value_cannot_pass(self):
        for fault, index in (("stale", 1), ("wrong-error", 1), ("wrong-value", 2)):
            with self.subTest(fault=fault):
                report = self.exercise(fault)
                self.assertTrue(all(r["matches"] for r in report["baseline"]))
                self.assertEqual([i for i, r in enumerate(report["incremental"]) if not r["matches"]],
                                 [index])

    def test_fresh_build_has_to_remove_its_own_old_image(self):
        report = self.exercise("cold-stale")
        self.assertTrue(all(r["matches"] for r in report["incremental"]))
        self.assertEqual([r["retained"] for r in report["baseline"]], [False, True, False, True, False])
        self.assertEqual([r["matches"] for r in report["baseline"]], [True, False, True, False, True])

    def test_old_image_survives_only_with_the_injected_bug(self):
        report = self.exercise("stale")
        self.assertTrue(report["incremental"][1]["retained"])
        self.assertFalse(report["baseline"][1]["executable"])

    def test_a_later_round_must_still_disclose_the_unproved_build(self):
        with self.assertRaisesRegex(ValueError, "unproved build notice"):
            self.exercise("notice")

    def test_extra_reply_at_shutdown_is_rejected(self):
        with self.assertRaisesRegex(RuntimeError, "incremental shutdown"):
            self.exercise("extra")


# Read the sibling files as they change. The fake images contain only decimal digits.
COMPILER = r"""
from pathlib import Path
import re, sys
fault, message, *args = sys.argv[1:]
image = Path(args[args.index("--output") + 1])
live = "--incremental" in args
mac, linux = Path("pick.arm64-macos.rt"), Path("pick.aarch64-linux.rt")
step = 0
while True:
    failed = linux.exists() and not mac.exists()
    if failed:
        stale = (live and fault == "stale" and step == 1) or (not live and fault == "cold-stale")
        if not stale:
            image.unlink(missing_ok=True)
        error = message.format(mac.resolve())
        if live and step == 1:
            if fault == "wrong-error":
                error = "error: private\n"
        print(error, end="", file=sys.stderr, flush=True)
    else:
        if not (live and fault == "notice" and step == 2):
            print("checks no proof", file=sys.stderr, flush=True)
        active = mac if mac.exists() else Path("pick.rt")
        value = re.search(rb"{ (\d+) }", active.read_bytes())[1]
        image.write_bytes(b"17" if live and step == 2 and fault == "wrong-value" else value)
    if not live:
        sys.exit(int(failed))
    print("failed" if failed else "ok", flush=True)
    if not sys.stdin.readline():
        break
    step += 1
if fault == "extra":
    print("ok")
"""
