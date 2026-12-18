#!/bin/sh
set -eu
cd "$(dirname "$0")"
for check in check_mult_ge12 check_mult11_m1 check_mult11_followups check_mult11_mixed; do
    python3 "$check.py"
done
