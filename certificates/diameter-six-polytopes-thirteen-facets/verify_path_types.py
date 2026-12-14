"""Check that the lists in paths/ hold every type of geodesic between disjoint facets.

For each case (d, n, k) in paths/:
1. enumerate_paths.py reproduces the list exactly.
2. Every listed sequence qualifies: k + 1 d-subsets of {0..n-1}, consecutive ones differ by one
   pivot, ones at index distance >= 2 share at most d - 2 points, and the end facets are disjoint.
3. Every listed sequence is in canonical form (relabelled here by code of its own) and is not larger
   than the canonical form of its reverse; the directed forms of all listed types are distinct.
4. The number of labelled sequences predicted from the list equals the brute-force count in
   labelled-counts.txt (count_labelled_paths.c, run once on a separate machine), and, for small
   cases, a brute-force count made here.

Step 4 is what makes the list complete: each labelled sequence with F_0 = {0..d-1} is obtained from
exactly one directed canonical form c, in d! * (n-d)! / (n-used(c))! ways, so the predicted sum
reaches the true count only if no directed form is missing.
"""
import argparse
import math
import re
import sys
from pathlib import Path

import enumerate_paths

HERE = Path(__file__).resolve().parent
CASE_FILE = re.compile(r"^d(\d+)-n(\d+)-k(\d+)\.txt$")
COUNT_LINE = re.compile(r"^d=(\d+) n=(\d+) k=(\d+) labelled=(\d+)")
REQUIRED = [(6, 12, 7), (5, 12, 8), (6, 13, 8), (7, 14, 8)]
SMALL_CASES = [(3, 7, 5), (3, 8, 5), (3, 8, 6), (4, 8, 5), (4, 9, 5)]


def read_types(path):
    out = []
    for line in path.read_text().splitlines():
        out.append(tuple(tuple(int(x) for x in F.split(",")) for F in line.split()))
    return out


def qualifies(seq, d, n, k):
    if len(seq) != k + 1:
        return False
    sets = []
    for F in seq:
        if len(F) != d or len(set(F)) != d or list(F) != sorted(F):
            return False
        if any(x < 0 or x >= n for x in F):
            return False
        sets.append(set(F))
    for i in range(k):
        if len(sets[i] & sets[i + 1]) != d - 1:
            return False
    for i in range(k + 1):
        for j in range(i + 2, k + 1):
            if len(sets[i] & sets[j]) > d - 2:
                return False
    return not (sets[0] & sets[k])


def relabel(seq, d):
    """Canonical relabelling: old points by first departure, new points by first entry."""
    sets = [set(F) for F in seq]
    start = sets[0]
    names = {}
    old_count = 0
    new_count = 0
    for prev, cur in zip(sets, sets[1:]):
        gone = (prev - cur).pop()
        came = (cur - prev).pop()
        if gone in start and gone not in names:
            names[gone] = old_count
            old_count += 1
        if came not in start and came not in names:
            names[came] = d + new_count
            new_count += 1
    return tuple(tuple(sorted(names[x] for x in F)) for F in sets)


def brute_force_count(d, n, k):
    start = frozenset(range(d))
    count = 0
    stack = [[start]]
    while stack:
        seq = stack.pop()
        cur = seq[-1]
        if len(seq) == k + 1:
            if not cur & start:
                count += 1
            continue
        for v in cur:
            for e in range(n):
                if e in cur:
                    continue
                F = (cur - {v}) | {e}
                if all(len(F & G) <= d - 2 for G in seq[:-1]):
                    stack.append(seq + [F])
    return count


def predicted_count(types, d, n):
    total = 0
    for t in types:
        forms = {relabel(t, d), relabel(t[::-1], d)}
        used = len({x for F in t for x in F})
        total += len(forms) * math.factorial(d) * math.perm(n - d, used - d)
    return total


def recorded_counts(counts_path):
    out = {}
    for line in Path(counts_path).read_text().splitlines():
        m = COUNT_LINE.match(line)
        if m:
            d, n, k, c = map(int, m.groups())
            out.setdefault((d, n, k), set()).add(c)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--counts", type=Path, default=HERE / "labelled-counts.txt")
    parser.add_argument("--paths-dir", type=Path, default=HERE / "paths")
    args = parser.parse_args()
    failures = 0
    counts = recorded_counts(args.counts)
    cases = []
    for path in sorted(args.paths_dir.iterdir()):
        m = CASE_FILE.match(path.name)
        if not m:
            print(f"FAIL unexpected file {path.name}")
            failures += 1
            continue
        cases.append((tuple(map(int, m.groups())), path))
    for case in REQUIRED:
        if case not in {c for c, _ in cases}:
            print(f"FAIL no type list for d={case[0]} n={case[1]} k={case[2]}")
            failures += 1
    for (d, n, k), path in cases:
        listed = read_types(path)
        produced = sorted(enumerate_paths.enumerate_types(d, n, k))
        same = listed == produced
        valid = all(qualifies(t, d, n, k) for t in listed)
        canonical = all(relabel(t, d) == t and t <= relabel(t[::-1], d) for t in listed)
        forms = [f for t in listed for f in {relabel(t, d), relabel(t[::-1], d)}]
        distinct = len(forms) == len(set(forms))
        predicted = predicted_count(listed, d, n)
        recorded = counts.get((d, n, k), set())
        ok = same and valid and canonical and distinct and recorded == {predicted}
        failures += not ok
        print(f"{'ok  ' if ok else 'FAIL'} d={d} n={n} k={k}: {len(listed)} types, "
              f"reproduced={same}, qualify={valid}, canonical={canonical}, distinct={distinct}, "
              f"predicted {predicted}, brute force (recorded) {sorted(recorded)}")
    for d, n, k in SMALL_CASES:
        types = sorted(enumerate_paths.enumerate_types(d, n, k))
        predicted = predicted_count(types, d, n)
        actual = brute_force_count(d, n, k)
        ok = predicted == actual and all(qualifies(t, d, n, k) for t in types)
        failures += not ok
        print(f"{'ok  ' if ok else 'FAIL'} d={d} n={n} k={k}: {len(types)} types, "
              f"predicted {predicted}, brute force here {actual}")
    print("all checks passed" if not failures else f"{failures} check(s) failed")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
