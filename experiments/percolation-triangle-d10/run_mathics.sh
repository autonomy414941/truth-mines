#!/bin/bash
# Run one Mathics3 driver at low priority:  run_mathics.sh OUTDIR DRIVER 'NAME=VALUE;' ...
# Writes OUTDIR/driver.m (the settings, then Get of mathics/DRIVER.m) and OUTDIR/run.log; returns at once.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
out="$1"; driver="$2"; shift 2
mkdir -p "$out"
{ printf 'HERE="%s";\n' "$here"; for s in "$@"; do printf '%s\n' "$s"; done; printf 'Get[HERE<>"/mathics/%s.m"];\n' "$driver"; } > "$out/driver.m"
cd "$out"
PYTHONUNBUFFERED=1 nohup nice -n 19 ionice -c 3 /usr/bin/time -v "${MATHICS:-mathics}" -q --file driver.m < /dev/null > run.log 2> run.err &
