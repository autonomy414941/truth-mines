"""Write certificates/nine-vertex-refutations.lrat.xz: one LRAT refutation of `verify.immersion_cnf` for each of the
37 classes of 9-vertex triangulations of N4.

Usage: make_refutations.py WORKDIR OUT.lrat.xz [--jobs N] [--solver-option OPT ...]

For each class (in canonical form, sorted) the CNF goes to CaDiCaL, which writes a DRAT proof; drat-trim checks it
backwards and writes the lemmas it used as LRAT; lrat-check (from drat-trim) checks that LRAT. The output file holds,
for each class, a line "t" followed by the 66 vertex numbers of its 22 triangles, then the LRAT lines.
Needs cadical, drat-trim and lrat-check on PATH.
"""
import argparse
import concurrent.futures
import hashlib
import lzma
import os
import subprocess
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import verify  # noqa: E402


def write_cnf(path, triangles):
    nvars, clauses = verify.immersion_cnf(triangles)
    with open(path, "w") as out:
        out.write(f"p cnf {nvars} {len(clauses)}\n")
        for c in clauses:
            out.write(" ".join(map(str, c)) + " 0\n")


def refute(workdir, triangles, options):
    name = hashlib.sha256(repr(triangles).encode()).hexdigest()[:16]
    cnf, drat, lrat = (os.path.join(workdir, name + ext) for ext in (".cnf", ".drat", ".lrat"))
    write_cnf(cnf, triangles)
    solve = subprocess.run(["cadical", "-q", "--binary=false", *options, cnf, drat], capture_output=True, text=True)
    if solve.returncode != 20:
        return triangles, None, f"cadical exit {solve.returncode}"
    trim = subprocess.run(["drat-trim", cnf, drat, "-L", lrat], capture_output=True, text=True)
    if "s VERIFIED" not in trim.stdout:
        return triangles, None, "drat-trim did not verify"
    check = subprocess.run(["lrat-check", cnf, lrat], capture_output=True, text=True)
    if "c VERIFIED" not in check.stdout and "s VERIFIED" not in check.stdout:
        return triangles, None, "lrat-check did not verify: " + check.stdout[-200:]
    return triangles, lrat, None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("workdir")
    parser.add_argument("out")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--solver-option", action="append", default=[])
    args = parser.parse_args()
    os.makedirs(args.workdir, exist_ok=True)
    classes = sorted(verify.nine_vertex_classes())
    print(f"{len(classes)} classes", flush=True)
    with concurrent.futures.ProcessPoolExecutor(args.jobs) as pool:
        results = list(pool.map(refute, [args.workdir] * len(classes), classes, [args.solver_option] * len(classes)))
    failed = [(t, why) for t, _, why in results if why]
    for t, why in failed:
        print("FAILED", t, why)
    if failed:
        return 1
    with lzma.open(args.out, "wt", preset=9) as out:
        for triangles, lrat, _ in results:
            out.write("t " + " ".join(str(v) for t in triangles for v in t) + "\n")
            with open(lrat) as f:
                for line in f:
                    out.write(line)
    print(f"wrote {args.out} ({os.path.getsize(args.out)} bytes)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
