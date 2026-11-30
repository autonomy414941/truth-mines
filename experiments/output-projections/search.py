import argparse
from collections import defaultdict
from itertools import combinations, combinations_with_replacement


PAIRS = tuple(combinations(range(6), 2))
MONOMIALS = {f"{i + 1}{j + 1}": 1 << index for index, (i, j) in enumerate(PAIRS)}
OUTPUTS = tuple(
    sum(MONOMIALS[term] for term in terms.split())
    for terms in (
        "12 13 14",
        "13 14 34",
        "12 13 23 24 34",
        "13 23 14 34 15 35 45 26 46",
        "13 23 14 15 25 45 46",
    )
)


def output_combinations():
    forms = [0]
    for output in OUTPUTS:
        forms += [form ^ output for form in forms]
    return forms


def quadratic_part(left, right):
    result = 0
    for index, (i, j) in enumerate(PAIRS):
        straight = ((left >> i) & (right >> j)) & 1
        crossed = ((left >> j) & (right >> i)) & 1
        result |= (straight ^ crossed) << index
    return result


def independent_products(products):
    pivots = {}
    independent = []
    for product in products:
        residual = product
        while residual:
            pivot = residual.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = residual
                independent.append(product)
                break
            residual ^= pivots[pivot]
    return independent


def find_circuit(target, products):
    cosets = defaultdict(list)
    for product in products:
        representative = min(product ^ element for element in target)
        cosets[representative].append(product)

    inside = cosets.pop(0, [])
    witness = independent_products(inside)
    if len(witness) == 4:
        return witness

    for outside in cosets.values():
        witness = independent_products(inside + outside)
        if len(witness) == 5:
            return witness

    # Two quotient dimensions give three nonzero cosets.
    for first, second in combinations(cosets, 2):
        candidates = inside + cosets[first] + cosets[second] + cosets.get(first ^ second, [])
        witness = independent_products(candidates)
        if len(witness) == 6:
            return witness

    return None


def main():
    parser = argparse.ArgumentParser(description="Find quadratic circuits for the 31 output hyperplanes.")
    parser.add_argument("--lean", action="store_true", help="Print the Lean list of AND gate pairs.")
    args = parser.parse_args()

    factors = {}
    for left, right in combinations_with_replacement(range(1, 64), 2):
        product = quadratic_part(left, right)
        if product:
            factors.setdefault(product, (left, right))

    products = sorted(factors)
    forms = output_combinations()
    certificates = []
    for normal in range(1, 32):
        target = [form for mask, form in enumerate(forms) if (normal & mask).bit_count() % 2 == 0]
        witness = find_circuit(target, products)
        if witness is None:
            raise RuntimeError(f"No circuit found for normal {normal}.")
        certificates.append([factors[product] for product in witness])

    if args.lean:
        rows = ",\n".join(f"  {gates}" for gates in certificates)
        print(f"private def certificates : List (List (Nat × Nat)) := [\n{rows}\n]")
    else:
        for normal, gates in enumerate(certificates, start=1):
            print(f"{normal:02d}  {len(gates)} AND  {gates}")


if __name__ == "__main__":
    main()
