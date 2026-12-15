"""Check that the two CNF writers agree and that the certified formulas are the ones they write.

encode_path.py and encode_path_second.py were written separately; the second from the written
specification in its docstring. For a sample of path types this script runs both writers, as the
certification did, with the encoding recorded for that type (base, or ridges for the base clauses
plus the ridge clauses), compares the files byte for byte, and compares the SHA-256 of the file
with the hash recorded in certificates/. The sample is the first and last recorded type of each
certified case and the first type recorded with each encoding; the small uncertified cases are compared in
both encodings. With --full D N K [FIRST LAST] it checks every recorded type of one case, or those
from FIRST to LAST (slow for the larger cases; run it on a machine meant for long jobs, in parallel
ranges).
"""
import argparse
import hashlib
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
# the first two cases are not certified, only compared
SMALL = [(4, 10, 6), (5, 11, 7)]
CERTIFIED = [(6, 12, 7), (5, 12, 8), (6, 13, 8)]


def case_name(d, n, k):
    return f"d{d}-n{n}-k{k}"


def recorded(d, n, k, certs_dir=None):
    """type -> (encoding, cnf_sha256) as recorded in certificates/."""
    base = HERE / "certificates" if certs_dir is None else Path(certs_dir)
    table = base / f"{case_name(d, n, k)}.tsv"
    out = {}
    if not table.exists():
        return out
    rows = table.read_text().splitlines()
    header = rows[0].split("\t")
    for row in rows[1:]:
        fields = dict(zip(header, row.split("\t")))
        out[int(fields["type"])] = (fields["encoding"], fields["cnf_sha256"])
    return out


def write(script, d, n, k, path_text, encoding, out):
    extra = ["ridges"] if encoding == "ridges" else []
    subprocess.run([sys.executable, "-E", "-B", "-O", str(HERE / script), str(d), str(n), str(k),
                    path_text, str(out)] + extra, check=True)
    return out.read_bytes()


def sample_types(records):
    picks = sorted({min(records), max(records)})
    for encoding in ("base", "ridges"):
        first = next((i for i in sorted(records) if records[i][0] == encoding), None)
        if first is not None and first not in picks:
            picks.append(first)
    return picks


def small_case_paths(d, n, k):
    sys.path.insert(0, str(HERE))
    import enumerate_paths
    types = sorted(enumerate_paths.enumerate_types(d, n, k))
    picked = [types[0], types[-1]]
    paths = [" ".join(",".join(map(str, F)) for F in t) for t in picked]
    return [(None, encoding, p) for p in paths for encoding in ("base", "ridges")]


def check(d, n, k, rows, tmp, certs_dir=None):
    """rows: (type or None, encoding, path line); a type's hash is compared with the record."""
    failures = 0
    records = recorded(d, n, k, certs_dir=certs_dir)
    for index, encoding, path_text in rows:
        first = write("encode_path.py", d, n, k, path_text, encoding, tmp / "first.cnf")
        second = write("encode_path_second.py", d, n, k, path_text, encoding, tmp / "second.cnf")
        same = first == second
        digest = hashlib.sha256(first).hexdigest()
        if index is None:
            hash_ok = True
            note = f"{encoding}, not certified"
        else:
            hash_ok = records.get(index) == (encoding, digest)
            note = f"type {index} ({encoding}), hash matches certificate: {hash_ok}"
        ok = same and hash_ok
        failures += not ok
        header = first.split(b"\n", 1)[0].decode()
        print(f"{'ok  ' if ok else 'FAIL'} d={d} n={n} k={k} {note}: writers identical {same} "
              f"({header})")
    return failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certs-dir", type=Path, default=HERE / "certificates")
    parser.add_argument("--full", nargs="+", type=int, metavar="INT")
    args = parser.parse_args()
    failures = 0
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        if args.full is not None:
            if len(args.full) not in (3, 5):
                parser.error("--full expects D N K [FIRST LAST]")
            d, n, k = args.full[:3]
            lines = (HERE / "paths" / f"{case_name(d, n, k)}.txt").read_text().splitlines()
            first, last = args.full[3:5] if len(args.full) == 5 else (1, len(lines))
            records = recorded(d, n, k, certs_dir=args.certs_dir)
            rows = [(i, records[i][0], lines[i - 1]) for i in range(first, last + 1) if i in records]
            failures += check(d, n, k, rows, tmp, certs_dir=args.certs_dir)
        else:
            for d, n, k in SMALL:
                failures += check(d, n, k, small_case_paths(d, n, k), tmp, certs_dir=args.certs_dir)
            for d, n, k in CERTIFIED:
                lines = (HERE / "paths" / f"{case_name(d, n, k)}.txt").read_text().splitlines()
                records = recorded(d, n, k, certs_dir=args.certs_dir)
                rows = [(i, records.get(i, ("base", None))[0], lines[i - 1])
                        for i in sample_types(records)]
                failures += check(d, n, k, rows, tmp, certs_dir=args.certs_dir)
    print("all checks passed" if not failures else f"{failures} check(s) failed")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
