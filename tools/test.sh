#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Run modules with distinct local import roots in separate Python interpreters.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -IB -m unittest discover -s conformance/blr
export PYTHONDONTWRITEBYTECODE=1
python3 -IB examples/mac-first-run/test_inventory.py
python3 -m a64check replay
for folder in tests proofs compiler compiler/reader backend backend/source backend/oracle candidate candidate/compiler candidate/compiler/reader candidate/open_mac candidate/open_mac/reader; do
  echo "Testing $folder"
  python3 -m unittest discover -s "$folder"
done
python3 -IB conformance/bl/test_run.py
python3 -IB candidate/matrix.py candidate/evidence
python3 -IB -m unittest discover -s conformance/errno
python3 -IB -m unittest discover -s conformance/wide
