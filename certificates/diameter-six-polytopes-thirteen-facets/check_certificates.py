"""Check the certificate tables: every row records an accepted proof, and the cases are covered.

certify.sh writes one row per type to certificates/dD-nN-kK.tsv. A row records which formula was
refuted (encoding = base, or ridges for the base clauses plus the ridge clauses), that the two CNF
writers produced the same file (writers = identical), that CaDiCaL reported unsatisfiable (exit
code 20) while writing an LRAT proof, and that cake_lpr printed exactly "s VERIFIED UNSAT" with
nothing on stderr (checker = VERIFIED_UNSAT). This script checks that every row records
acceptance, that no type has two rows, that the two reproduced cases have a row for every type,
and that the partial case (6,13,8) has exactly the number of rows the README states; it lists the
types of that case still without a row. It reads the record only: the proofs are not stored, so
rechecking a proof means running certify.sh again, and verify_cnf_writers.py compares recorded
CNF hashes with freshly written files for a sample.
"""
import argparse
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
COLUMNS = ["type", "encoding", "cnf_sha256", "writers", "solver_exit", "checker_exit", "checker",
           "seconds"]
ENCODINGS = {"base", "ridges"}
# the two reproductions of published bounds, complete
COMPLETE = ["d6-n12-k7", "d5-n12-k8"]
# the new case, with the number of types refuted so far (stated in README.md)
PARTIAL = {"d6-n13-k8": 414}
NAME = re.compile(r"^(d\d+-n\d+-k\d+)\.tsv$")
SHA = re.compile(r"^[0-9a-f]{64}$")


def check_case(table):
    name = NAME.match(table.name).group(1)
    types = (HERE / "paths" / f"{name}.txt").read_text().splitlines()
    rows = table.read_text().splitlines()
    problems = []
    if rows[0].split("\t") != COLUMNS:
        problems.append("unexpected header")
        return name, len(types), problems, 0.0, {}, []
    seen = {}
    seconds = 0.0
    encodings = {}
    for row in rows[1:]:
        values = row.split("\t")
        if len(values) != len(COLUMNS):
            problems.append(f"row with {len(values)} fields: {row[:40]}")
            continue
        f = dict(zip(COLUMNS, values))
        index = int(f["type"])
        if index in seen:
            problems.append(f"type {index} listed twice")
        seen[index] = f
        if f["encoding"] not in ENCODINGS:
            problems.append(f"type {index}: unknown encoding {f['encoding']}")
        if not SHA.match(f["cnf_sha256"]):
            problems.append(f"type {index}: malformed hash")
        if f["writers"] != "identical":
            problems.append(f"type {index}: writers differ")
        if f["solver_exit"] != "20":
            problems.append(f"type {index}: solver exit {f['solver_exit']}")
        if f["checker_exit"] != "0" or f["checker"] != "VERIFIED_UNSAT":
            problems.append(f"type {index}: proof not verified")
        seconds += float(f["seconds"])
        encodings[f["encoding"]] = encodings.get(f["encoding"], 0) + 1
    missing = sorted(set(range(1, len(types) + 1)) - set(seen))
    extra = sorted(set(seen) - set(range(1, len(types) + 1)))
    if name in PARTIAL:
        if len(seen) != PARTIAL[name]:
            problems.append(f"{len(seen)} types with a row, the README states {PARTIAL[name]}")
    elif missing:
        problems.append(f"{len(missing)} types without a row, first {missing[:5]}")
    if extra:
        problems.append(f"rows for types not in the list: {extra[:5]}")
    return name, len(types), problems, seconds, encodings, missing


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certs-dir", type=Path, default=HERE / "certificates")
    args = parser.parse_args()
    tables = sorted(p for p in args.certs_dir.iterdir() if NAME.match(p.name))
    failures = 0
    present = {NAME.match(p.name).group(1) for p in tables}
    for name in COMPLETE + list(PARTIAL):
        if name not in present:
            print(f"FAIL {name}: no certificate table")
            failures += 1
    for table in tables:
        name, count, problems, seconds, encodings, missing = check_case(table)
        failures += bool(problems)
        status = "ok  " if not problems else "FAIL"
        print(f"{status} {name}: {count - len(missing)} of {count} types refuted, every row records "
              f"an accepted proof: {not problems}; {seconds / 3600:.1f} hours of solving and "
              "checking; formulas " + ", ".join(f"{e} {c}" for e, c in sorted(encodings.items())))
        if missing and name in PARTIAL:
            print(f"     {len(missing)} types without a checked proof yet: "
                  + " ".join(map(str, missing)))
        for p in problems[:10]:
            print(f"     {p}")
    print("all checks passed" if not failures else f"{failures} case(s) failed")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
