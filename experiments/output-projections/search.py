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
    dimension = len(target).bit_length() - 1
    cosets = defaultdict(list)
    for product in products:
        representative = min(product ^ element for element in target)
        cosets[representative].append(product)

    inside = cosets.pop(0, [])
    witness = independent_products(inside)
    if len(witness) == dimension:
        return witness

    for outside in cosets.values():
        witness = independent_products(inside + outside)
        if len(witness) == dimension + 1:
            return witness

    # Two quotient dimensions give three nonzero cosets.
    for first, second in combinations(cosets, 2):
        candidates = inside + cosets[first] + cosets[second] + cosets.get(first ^ second, [])
        witness = independent_products(candidates)
        if len(witness) == dimension + 2:
            return witness

    return None


def xor(values):
    result = 0
    for value in values:
        result ^= value
    return result


def circuits():
    """For each nonzero direction, a quadratic circuit that computes the map up to that direction.

    Output `a` of the circuit for `normal` is output `a` of the map plus bit `a` of `normal`
    times output `pivot` of the map. A row holds the gates, the pivot, and for each output the
    variables and the gates that it adds up.
    """
    factors = {}
    for left, right in combinations_with_replacement(range(1, 64), 2):
        product = quadratic_part(left, right)
        if product:
            factors.setdefault(product, (left, right))

    products = sorted(factors)
    forms = output_combinations()
    rows = {}
    for normal in range(1, 32):
        target = [form for mask, form in enumerate(forms) if (normal & mask).bit_count() % 2 == 0]
        witness = find_circuit(target, products)
        if witness is None:
            raise RuntimeError(f"No circuit found for normal {normal}.")
        gates = [factors[product] for product in witness]
        pivot = (normal & -normal).bit_length() - 1
        variables, selections = [], []
        for output in range(5):
            mask = 0 if output == pivot else (1 << output) | ((normal >> output & 1) << pivot)
            selection = next(
                choice
                for choice in range(1 << len(gates))
                if forms[mask] == xor(quadratic_part(*gate) for k, gate in enumerate(gates) if choice >> k & 1)
            )
            # A product of two linear forms also contains each variable that both forms contain.
            variables.append(xor(left & right for k, (left, right) in enumerate(gates) if selection >> k & 1))
            selections.append(selection)
        rows[normal] = (gates, pivot, variables, selections)
    return rows


def check(rows):
    """Evaluate every circuit on all 64 inputs."""

    def parity(value):
        return value.bit_count() & 1

    def evaluate(form, x):
        return xor((x >> i) & (x >> j) & 1 for index, (i, j) in enumerate(PAIRS) if form >> index & 1)

    for normal, (gates, pivot, variables, selections) in rows.items():
        for x in range(64):
            values = [parity(left & x) & parity(right & x) for left, right in gates]
            error = evaluate(OUTPUTS[pivot], x)
            for output in range(5):
                computed = parity(variables[output] & x) ^ xor(
                    value for k, value in enumerate(values) if selections[output] >> k & 1
                )
                if computed != evaluate(OUTPUTS[output], x) ^ ((normal >> output & 1) & error):
                    raise RuntimeError(f"Circuit for normal {normal} is wrong at input {x}.")


def span(basis):
    values = {0}
    for value in basis:
        values |= {value ^ previous for previous in values}
    return frozenset(values)


def gate_counts(dimension):
    """Count the output subspaces of one dimension by the size of the smallest circuit found."""
    factors = {}
    for left, right in combinations_with_replacement(range(1, 64), 2):
        product = quadratic_part(left, right)
        if product:
            factors.setdefault(product, (left, right))
    products = sorted(factors)
    forms = output_combinations()
    spaces = {space for basis in combinations(range(1, 32), dimension) if len(space := span(basis)) == 1 << dimension}
    counts = defaultdict(int)
    for masks in spaces:
        witness = find_circuit([forms[mask] for mask in sorted(masks)], products)
        if witness is None:
            raise RuntimeError(f"No circuit with at most {dimension + 2} gates for {sorted(masks)}.")
        counts[len(witness)] += 1
    return dict(sorted(counts.items()))


def lean_table(name, doc, row, width):
    body = ",\n".join("    ![" + ", ".join(str(value) for value in row(normal)) + "]" for normal in range(32))
    return f"/-- {doc} -/\ndef {name} : Fin 32 → Fin {width} → ℕ :=\n  ![\n{body}]\n"


def main():
    parser = argparse.ArgumentParser(description="Find quadratic circuits for the 31 output directions.")
    parser.add_argument("--lean", action="store_true", help="Print the tables of the Lean module.")
    parser.add_argument(
        "--subspaces",
        action="store_true",
        help="Count the output subspaces of every dimension by quadratic gates.",
    )
    args = parser.parse_args()

    if args.subspaces:
        for dimension in range(1, 5):
            counts = gate_counts(dimension)
            print(f"{dimension} outputs: " + ", ".join(f"{n} with {gates} AND" for gates, n in counts.items()))
        return

    rows = circuits()
    check(rows)
    if not args.lean:
        for normal, (gates, _, _, _) in rows.items():
            print(f"{normal:02d}  {len(gates)} AND  {gates}")
        return

    def padded(values, width):
        return list(values) + [0] * (width - len(values))

    print(lean_table(
        "lefts",
        "Left input of each AND gate, as a bit mask of the six variables. "
        "Row `m` is for the direction with bit mask `m`.",
        lambda normal: padded([left for left, _ in rows[normal][0]], 6) if normal else [0] * 6,
        6,
    ))
    print(lean_table(
        "rights",
        "Right input of each AND gate.",
        lambda normal: padded([right for _, right in rows[normal][0]], 6) if normal else [0] * 6,
        6,
    ))
    print(lean_table(
        "outVars",
        "Variables that each output adds to its gates.",
        lambda normal: rows[normal][2] if normal else [0] * 5,
        5,
    ))
    print(lean_table(
        "outGates",
        "Gates that each output adds up, as a bit mask of the six gates.",
        lambda normal: rows[normal][3] if normal else [0] * 5,
        5,
    ))
    pivots = ", ".join(str(rows[normal][1] if normal else 0) for normal in range(32))
    print(f"/-- The lowest output index at which the direction is nonzero. -/\ndef pivot : Fin 32 → Fin 5 :=\n  ![{pivots}]")


if __name__ == "__main__":
    main()
