"""Reproduce Bui's comparison and exercise geometric failure cases."""
import argparse
from dataclasses import replace
from fractions import Fraction

from verify import DEN, HERE, boundary, placement, run, split_groups


def bui_right_hand_sides(z, weights):
    C,D,E,F,G,H,P,Q,R,S,T,U,V,W,X,Y,Z = weights
    return [
        z + z*E,
        z + z*G,
        z + z*F,
        G + P,
        E + Q,
        D + S,
        E*H + Q*D + X*R + V*Y + U*Y*Z,
        z*G + z*G*E + z**2*(U + T*G + R*U),
        Y + W,
        z*G + z*E**2 + z**2*(T + X*G + Y*U),
        X + V,
        D*H + S*D + Y*R + W*Y + U*Z**2,
        z*S + z**2*(G**2 + T*E + R*T),
        z*S + z**2*(E*G + X*E + Y*T),
        z*D + z**2*(G + U),
        z*C + z**2*(G + T),
        z*C + z**2*(E + X),
    ]


def bui():
    numerators = [1742,2157,2879,8024,4757,3702,3267,1878,1198,
                  1545,1454,2532,621,509,833,689,567]
    weights = [Fraction(n,5000) for n in numerators]
    def gaps(z):
        return [w-v for w,v in zip(weights, bui_right_hand_sides(z,weights), strict=True)]
    reference = gaps(Fraction(10000,45238))
    assert min(reference) == 0 and reference.count(0) == 5
    assert min(gaps(Fraction(1,4))) < 0


def rejects(test, *args):
    try:
        test(*args)
    except ValueError:
        return
    raise AssertionError("invalid geometry passed")


def geometry():
    origin = (0,0)
    group = frozenset({(1,0)})
    occ = group | {origin}
    cut = {"block": [origin], "groups": [list(group)], "assign": []}
    sealed = boundary({origin}) - group
    split_groups(occ, sealed, cut)
    # The trimer {-1,0,1} on a line loses a component when the centre is deleted.
    rejects(split_groups, occ, sealed-{(-1,0)}, cut)
    rejects(split_groups, occ, sealed, dict(cut, assign=[[(4,0),0]]))
    rejects(split_groups, occ, sealed, dict(cut, groups=[list(group),list(group)]))
    rejects(placement, frozenset({origin}), {(1,0)}, frozenset({origin}), set())

    # A block exit may attach through a neighbouring retained cell.
    elbow = {(1,0),(1,1)}
    split_groups(elbow|{origin}, {(-1,0),(0,-1)},
                 {"block":[origin], "groups":[list(elbow)], "assign":[]})


def fixed_counts():
    generation = {((0,0),)}
    for expected in [1,2,6,19,63,216,760,2725]:
        assert len(generation) == expected
        for shape in generation:
            assert shape[0] == (0,0)
            assert not set(shape) & {(-1,-1),(-1,0),(-1,1),(0,-1)}
        if expected == 2725:
            break
        children = set()
        for shape in generation:
            for cell in boundary(set(shape)):
                enlarged = (*shape,cell)
                x0,y0 = min(enlarged)
                children.add(tuple(sorted((x-x0,y-y0) for x,y in enlarged)))
        generation = children


def numerical_controls():
    import independent

    grammar_path = HERE / "grammar.json.gz"
    weights_path = HERE / "weights.tsv.gz"
    grammar = independent.load_grammar(str(grammar_path))
    catalogue = independent.load_witnesses(str(weights_path), grammar)
    trials = [("A001", (4, 1), False), (grammar.goal, (2129, 500), True)]
    for base, rate, corrupt_root in trials:
        try:
            run(grammar_path, weights_path, rate, corrupt_root)
        except ValueError as error:
            if str(error) != f"supersolution inequality at {base} []":
                raise
        else:
            raise AssertionError("primary verifier accepted the corrupted input")

        entries = catalogue[base]
        if corrupt_root:
            catalogue[base] = [e if e.extra else replace(e, weight=Fraction(1, DEN))
                               for e in entries]
        entry = next(e for e in catalogue[base] if not e.extra)
        evaluator = independent.Evaluator(grammar, catalogue, Fraction(rate[1], rate[0]))
        value, _ = evaluator.evaluate(entry)
        if value <= entry.weight:
            raise AssertionError("independent verifier accepted the corrupted row")
        print(f"Both checkers rejected the mutation at {base}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="also challenge the full numerical certificate")
    args = parser.parse_args()
    bui()
    geometry()
    fixed_counts()
    print("Bui 4.5238, geometric controls, and fixed counts through area eight passed.")
    if args.full:
        numerical_controls()
