"""Clean-room finite replay of periodic perturbation-table miss probabilities.

Enumerate all small tables and compare with the product over independent
residues. With repeated residues, compute the forbidden union first.
"""

import itertools
from fractions import Fraction


def verify_perturbation_table(p, m, max_len):
    tables = list(itertools.product(range(p), repeat=m))
    count = len(tables)
    configs = naive_wrong = 0
    for length in range(1, max_len + 1):
        res = [n % m for n in range(length)]
        repeats = length > m
        # Enumerate misses before comparing with the two product formulas.
        for theta, c, w in itertools.product(range(p), range(p), range(1, p)):
            forbidden = [frozenset((c + theta * n + t) % p for t in range(w))
                         for n in range(length)]
            misses = sum(1 for s in tables
                         if all(s[r] not in f for r, f in zip(res, forbidden)))
            exact = Fraction(misses, count)
            unions: dict[int, frozenset] = {}
            for r, f in zip(res, forbidden):
                unions[r] = unions.get(r, frozenset()) | f
            formula = Fraction(1)
            for u in unions.values():
                formula *= Fraction(p - len(u), p)
            if exact != formula:
                raise ArithmeticError(
                    f"residue-union formula differs: p={p} m={m} L={length} theta={theta} c={c} w={w}: "
                    f"{exact} != {formula}")
            naive = Fraction(p - w, p) ** length
            if (exact == naive) == repeats:
                raise ArithmeticError(
                    f"unexpected independence comparison: p={p} m={m} L={length} theta={theta} c={c} w={w} "
                    f"repeats={repeats} exact={exact} naive={naive}")
            configs += 1
            naive_wrong += exact != naive

    return configs, naive_wrong


if __name__ == "__main__":
    cases = ((3, 2, 5), (3, 4, 9), (5, 3, 7), (7, 2, 5))
    results = [verify_perturbation_table(*case) for case in cases]
    print("PASS,", sum(row[0] for row in results), "exact table probabilities,",
          sum(row[1] for row in results), "repeated-residue negative controls.")
