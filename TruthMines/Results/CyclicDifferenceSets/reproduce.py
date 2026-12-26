"""Reproduce the witness search from three published files. Lean checks the proofs."""

import csv
import hashlib
import json
from math import gcd
from pathlib import Path
import sys


DIGESTS = {
    "ds.json": "94324d16db357e77c1fda82d2ecccaf458373f1350ac163d8aa3b36a53feb062",
    "cyclic_open.csv": "dd50880fc57e289102c33d4d05190ff1b195f5e87d4f8a7a31f55ccf53d69a91",
    "ledger.csv": "defb8cc9a46660e57347da84b300bb913af90181b43f2a9e1fc2122d0b3c40d1",
}


def factors(n):
    p = 2
    while p * p <= n:
        while n % p == 0:
            yield p
            n //= p
        p += 1
    if n > 1:
        yield n


def order(a, m):
    # Start with Euler's totient and remove redundant prime factors.
    h = m
    for p in set(factors(m)):
        h = h // p * (p - 1)
    for p in factors(h):
        if pow(a, h // p, m) == 1:
            h //= p
    return h


def passes_orbit_counts(v, k, l):
    """Keep only rows with feasible counts for every coprime prime split."""
    for q in set(factors(v)):
        s = v // q
        if s % q == 0:
            continue
        h = order(pow(k - l, order(k - l, s), q), q)
        if h == 1:
            continue  # The multiplier power acts trivially.
        # Gordon's third inequality and f >= 1 bound a from above.
        # Taking the largest such a minimizes f, hence also f*(f-1).
        a = min((k - 1) // h, l * (q - 1) // (h * (h - 1)))
        f = k - a * h
        if not (a > 0 and 0 < f <= s and a * h <= s * (q - 1)
                and f * (f - 1) <= l * (s - 1) and a * h * (h - 1) <= l * (q - 1)):
            return False
    return True


def witness(v, k, l):
    n = k - l
    if n <= l or list(factors(n)) != [n] or gcd(n, v) != 1:
        return None
    spacing = parity = None
    for q in sorted(set(factors(v)), reverse=True):
        s = v // q
        if s == 1 or s % q == 0 or gcd(k, s) != 1:
            continue
        e = order(n, s)
        h = order(pow(n, e, q), q)
        if h < 3:
            continue
        # Try the nearer multiple of h to the mean first, rounding ties up.
        d = s * h
        for t in ((2 * k + d) // (2 * d), k // d, k // d + 1):
            r = h * t
            energy = n + q * l + s * r * (r + 1) - (2 * r + 1) * k
            b = energy // (h * (h - 1))
            if h * (h + 1) * b < energy:
                return s, q, e, h, t, b
            if spacing is None and energy < h * (k - s * (r + 1)):
                spacing = s, q, e, h, t, 0
            if (parity is None and h * (h + 1) * (b - 1) < energy
                    and (k + s * r + h * b) % (2 * h) > s):
                parity = s, q, e, h, t, b
    return spacing or parity


def reproduce(folder):
    for name, digest in DIGESTS.items():
        if hashlib.sha256((folder / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Unexpected version of {name}")
    with (folder / "cyclic_open.csv").open(newline="", encoding="utf-8") as file:
        triples = sorted((int(row["v"]), int(row["k"]), int(row["lambda"]))
                         for row in csv.DictReader(file) if row["status"] == "undecided")
    with (folder / "ledger.csv").open(newline="", encoding="utf-8") as file:
        ledger = {(int(row["v"]), int(row["n"])) for row in csv.DictReader(file)
                  if row["difference_set"] == "open"}
    with (folder / "ds.json").open(encoding="utf-8") as file:
        database = json.load(file)

    expected = []
    ledger_hits = 0
    for v, k, l in triples:
        result = witness(v, k, l)
        if result is None or not passes_orbit_counts(v, k, l):
            continue
        if database[f"DS({v},{k},{l},[{v}])"]["status"] != "Open":
            raise SystemExit(f"La Jolla status mismatch at {(v, k, l)}")
        if v == 2 * k + 1 == 4 * l + 3 and v < 100000:
            if (v, k - l) not in ledger:
                raise SystemExit(f"Ledger status mismatch at {v}")
            ledger_hits += 1
        s, q, e, h, t, b = result
        expected.append(f"⟨{v}, {k}, {l}, {s}, {q}, {e}, {h}, {t}, {b}, {list(factors(h))}⟩")

    source = (Path(__file__).parent / "Statement" / "Certificates.lean").read_text(encoding="utf-8")
    actual = [line.strip().rstrip(",]") for line in source.splitlines()
              if line.strip().startswith("⟨") and line.strip()[1].isdigit()]
    if expected != actual:
        raise SystemExit("Search result differs from the Lean witnesses")
    print(f"Matched {len(actual)} rows from {len(triples)} undecided triples")
    print(f"Matched {ledger_hits} Hadamard parameters in the open ledger")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Supply the directory containing the three source files")
    reproduce(Path(sys.argv[1]))
