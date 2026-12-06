"""Exact corner replacement on the eight-site cube via connected-component weights."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod


def require(truth, description):
    if not truth:
        raise ArithmeticError(description)


def set_bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def subsets(mask):
    part = mask
    while part:
        yield part
        part = (part - 1) & mask
    yield 0


def vacuum_masses(vertices, cubic_bonds, triangle_bonds):
    """Z(S)^2 for every induced graph S. Sum single-current even subgraphs first."""
    edges = cubic_bonds + triangle_bonds
    homogeneous = (1 << len(cubic_bonds)) - 1
    weights = {}
    for chosen in range(1 << len(edges)):
        parity = support = 0
        for bit in set_bits(chosen):
            endpoints = edges[bit.bit_length() - 1]
            parity ^= endpoints
            support |= endpoints
        if parity:
            continue
        count = (chosen & homogeneous).bit_count()
        require(count % 2 == 0, "even incidence on the opposite sublattice")
        value = Q(2, 3) ** (count // 2) * Q(1, 2) ** (chosen.bit_count() - count)
        weights[support] = weights.get(support, 0) + value
    masses = {}
    for inside in subsets(vertices):
        cosh_squared = prod(3 for edge in cubic_bonds if edge & inside == edge)
        cosh_squared *= prod(Q(4, 3) for edge in triangle_bonds if edge & inside == edge)
        series = sum(weight for support, weight in weights.items() if support & inside == support)
        masses[inside] = cosh_squared * series ** 2
    return masses


def connected_weights(masses):
    """Condition on the full component of the least vertex of the induced graph."""
    weights = {}
    for inside in sorted(masses):
        if inside:
            root = inside & -inside
            weights[inside] = masses[inside] - sum(
                weights[block] * masses[inside ^ block]
                for block in subsets(inside) if block & root and block != inside)
            require(weights[inside] >= 0, "nonnegative connected spanning mass")
    return weights


def joint_mass(masses, connected, marks):
    all_vertices = max(masses)
    return sum(connected[block] * masses[all_vertices ^ block]
               for block in subsets(all_vertices) if block & marks == marks)


def rooted_branches():
    ports = [1 << i for i in (1, 2, 3)]
    leaves = [1 << i for i in (4, 5, 6)]
    arms = [port | leaf for port, leaf in zip(ports, leaves)]
    star = [1 | port for port in ports]
    triangle = [i | j for i, j in combinations(ports, 2)]
    vertices = sum(ports) + sum(leaves)
    marks = sum(leaves)
    for active in subsets(7):
        active_arms = [edge for i, edge in enumerate(arms) if active & (1 << i)]
        common = Q(2, 3) ** 3 if active == 7 else Q(0)
        models = [(vacuum_masses(vertices | 1, active_arms + star, []), Q(8, 27)),
                  (vacuum_masses(vertices, active_arms, triangle), Q(1, 3))]
        for masses, baseline in models:
            probability = joint_mass(masses, connected_weights(masses), marks) / masses[max(masses)]
            require(probability == common * baseline, "factorization across three rooted arms")


def main():
    rooted_branches()
    vertices = (1 << 8) - 1
    port_sites = (1, 2, 4)
    marks = sum(1 << i for i in port_sites)
    pair_marks = [(1 << i) | (1 << j) for i, j in combinations(port_sites, 2)]
    bonds = [(1 << i) | (1 << j) for i, j in combinations(range(8), 2)
             if (i ^ j).bit_count() == 1]
    outside = [edge for edge in bonds if not edge & 1]
    cube = vacuum_masses(vertices, bonds, [])
    exterior = vacuum_masses(vertices ^ 1, outside, [])
    replaced = vacuum_masses(vertices ^ 1, outside, pair_marks)
    probabilities = []
    separated_mass = None
    for model in (cube, replaced, exterior):
        connected = connected_weights(model)
        vacuum = model[max(model)]
        pairs = [joint_mass(model, connected, pair) / vacuum for pair in pair_marks]
        triple = joint_mass(model, connected, marks) / vacuum
        probabilities.append((pairs, triple))
        if model is exterior:
            separated_mass = vacuum * (1 - sum(pairs) + 2 * triple)
    require(probabilities[0][0] == probabilities[1][0], "unchanged cube pair probabilities")
    gap = probabilities[1][1] - probabilities[0][1]
    # The isolated star has squared vacuum 27 and the local defect is 1/27.
    require(gap == separated_mass / cube[vertices], "corner response from the separated exterior")
    for index, coefficient in enumerate((Q(1, 7), Q(1, 9))):
        pairs, triple = probabilities[index]
        separated = 1 - sum(pairs) + 2 * triple
        require(gap == coefficient * separated, "gap from the full port partition on either graph")
    require(gap == Q(3703, 55130625), "eight-site exact corner gap")
    require(0 < gap < Q(1, 27), "a connected exterior attenuates the isolated-star defect")
    print(f"PASS: eight-site cube corner gap {gap}, pair invariance and 16 rooted-branch controls.")


if __name__ == "__main__":
    main()
