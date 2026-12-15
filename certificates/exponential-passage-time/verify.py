"""Driver and exact rational log-series checker for planar exponential FPP bounds.

Standard library only. Contains no bare assert statements so `python3 -E -B -O`
enforces every check.

Subcommands:
  upper      Run `markov_cert` and enforce an integer upper-bound threshold.
  log-bound  Verify `(1/theta) * log(s) > target` via exact rational atanh series.
"""
import argparse
from fractions import Fraction
import re
import subprocess
import sys

ITER_RE = re.compile(
    r"iter=(\d+)\s+swept_rows=(\d+)\s+epoch_rows=(\d+)\s+"
    r"min_residual=(-?\d+)\s+max_residual=(-?\d+)\b"
)
BEST_RE = re.compile(r"best\s+(upper|lower)_bound=(\S+)\s+residual=(-?\d+)\s+iter=(\d+)")


def parse_fraction(text):
    value = Fraction(text)
    if value <= 0:
        raise ValueError(f"expected positive rational, got {text!r}")
    return value


def log_bounds(tilt, terms=20):
    """Exact rational lower and upper bounds on log(tilt) for tilt > 1."""
    if tilt <= 1:
        raise ValueError(f"tilt must exceed 1, got {tilt}")
    z = (tilt - 1) / (tilt + 1)
    max_odd = 2 * terms - 1
    lower = 2 * sum(z**j / j for j in range(1, max_odd + 1, 2))
    next_odd = max_odd + 2
    upper = lower + 2 * z**next_odd / (next_odd * (1 - z**2))
    return lower, upper


def cmd_upper(args):
    cmd = [
        args.bin,
        str(args.W),
        str(args.A),
        str(args.B),
        str(args.C),
        str(args.iterations),
        "--round",
        "up",
    ]
    if args.threads is not None:
        cmd.extend(["--threads", str(args.threads)])
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.stdout:
        sys.stdout.write(proc.stdout)
    if proc.stderr:
        sys.stderr.write(proc.stderr)
    if proc.returncode != 0:
        print(f"FAIL: markov_cert exited with status {proc.returncode}")
        return 1

    iters = []
    for line in proc.stdout.splitlines():
        m = ITER_RE.match(line.strip())
        if m:
            iters.append(tuple(int(g) for g in m.groups()))
    if len(iters) != args.iterations:
        print(f"FAIL: expected {args.iterations} iteration lines, got {len(iters)}")
        return 1
    for expected_idx, (it, swept, epoch, _lo, _hi) in enumerate(iters, 1):
        if it != expected_idx:
            print(f"FAIL: expected iter={expected_idx}, got iter={it}")
            return 1
        if args.expect_swept is not None and swept != args.expect_swept:
            print(f"FAIL: iter {it} swept_rows={swept}, expected {args.expect_swept}")
            return 1
        if args.expect_epoch is not None and epoch != args.expect_epoch:
            print(f"FAIL: iter {it} epoch_rows={epoch}, expected {args.expect_epoch}")
            return 1

    best_match = None
    for line in proc.stdout.splitlines():
        m = BEST_RE.match(line.strip())
        if m:
            best_match = m
    if best_match is None or best_match.group(1) != "upper":
        print("FAIL: missing best upper_bound summary line")
        return 1
    best_residual = int(best_match.group(3))
    min_max_res = min(row[4] for row in iters)
    if best_residual != min_max_res:
        print(f"FAIL: reported best residual {best_residual} disagrees with iteration min {min_max_res}")
        return 1

    if best_residual <= args.max_residual:
        print(f"PASS: certified upper bound {best_residual}/1000000 <= {args.max_residual}/1000000")
        return 0
    print(f"FAIL: upper bound {best_residual}/1000000 exceeds target {args.max_residual}/1000000")
    return 1


def cmd_log_bound(args):
    theta = parse_fraction(args.theta)
    s = parse_fraction(args.s)
    target = parse_fraction(args.target)
    lower, upper = log_bounds(s, terms=args.terms)
    low_mu = lower / theta
    high_mu = upper / theta
    if low_mu > target:
        print(
            f"PASS: exact log-series lower bound exceeds {target} "
            f"(theta={theta}, s={s}, series_terms={args.terms})"
        )
        return 0
    print(
        f"FAIL: exact log-series lower bound does not exceed {target} "
        f"(upper bracket <= {float(high_mu):.12f}, theta={theta}, s={s})"
    )
    return 1


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_up = sub.add_parser("upper", help="run markov_cert and check upper bound residual")
    p_up.add_argument("--bin", required=True, help="path to compiled markov_cert binary")
    p_up.add_argument("W", type=int)
    p_up.add_argument("A", type=int)
    p_up.add_argument("B", type=int)
    p_up.add_argument("C", type=int)
    p_up.add_argument("iterations", type=int)
    p_up.add_argument("--max-residual", type=int, required=True)
    p_up.add_argument("--expect-swept", type=int, default=None)
    p_up.add_argument("--expect-epoch", type=int, default=None)
    p_up.add_argument("--threads", type=int, default=None)
    p_up.set_defaults(func=cmd_upper)

    p_log = sub.add_parser("log-bound", help="verify rational lower bound on (1/theta)*log(s)")
    p_log.add_argument("--theta", required=True, help="rational theta, e.g. 11/4")
    p_log.add_argument("--s", required=True, help="rational tilt s > 1, e.g. 63/25")
    p_log.add_argument("--target", required=True, help="claimed rational lower bound, e.g. 336094146/1000000000")
    p_log.add_argument("--terms", type=int, default=20, help="number of odd atanh terms")
    p_log.set_defaults(func=cmd_log_bound)

    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
