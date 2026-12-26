# SPDX-License-Identifier: Apache-2.0
"""Check the incremental protocol over a real pipe on POSIX."""
import os
import sys
import tempfile
import unittest
from pathlib import Path

import rattle_macos_archive as a
import rattle_macos_cases as cases


class Incremental(unittest.TestCase):
    @unittest.skipUnless(os.name == "posix", "Mac runner uses POSIX process groups")
    def test_incremental_rejects_two_replies_in_one_write(self):
        # Match the first four builds. Deliver both final replies together so
        # readline can buffer the extra line before the compiler closes stdout.
        program = """
import os, sys
from pathlib import Path
exe = Path("edited program")
for i in range(5):
    if i and not sys.stdin.readline():
        sys.exit(2)
    if i in (2, 3):
        exe.unlink(missing_ok=True)
        os.write(1, b"failed\\n")
    else:
        exe.write_bytes(b"program")
        os.write(1, b"ok\\nok\\n" if i == 4 else b"ok\\n")
"""
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            command = a.runner(work, a.clean_environment(work), [])

            def run(name, argv, *, interact):
                result = command(name, [sys.executable, "-c", program], timeout=8, interact=interact)
                self.fail(f"accepted duplicate status: {result.stdout!r}")

            with self.assertRaisesRegex(ValueError, "extra incremental replies"):
                cases.compiler(work, work, run)
