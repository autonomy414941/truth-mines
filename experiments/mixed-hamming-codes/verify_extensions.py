"""Verify the finite NoExtension statement in MixedHammingCodes.DistanceTen.

Each certificate line gives the columns of a six-word base and the rows
of a largest extension. Recompute the entire universe of bases, the orbit
cover, the candidate words, and the obstruction to one more row.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def normalize(column):
    """Relabel the symbols of this column by order of first appearance."""
    names = {}
    return "".join(names.setdefault(c, str(len(names))) for c in column)


ROWS = range(6)
PAIRS = tuple(combinations(ROWS, 2))
COLUMNS = sorted({normalize(c) for c in product("012", repeat=6)})
AGREE = {c: tuple(k for k, (i, j) in enumerate(PAIRS) if c[i] == c[j]) for c in COLUMNS}
COST = {c: len(AGREE[c]) - 3 for c in COLUMNS}
MATCHINGS = [c for c in COLUMNS if COST[c] == 0]


def groups(profile):
    """Multisets of columns with given costs and their row excesses."""
    choices = [
        combinations_with_replacement([c for c in COLUMNS if COST[c] == cost], count)
        for cost, count in Counter(profile).items()
    ]
    for blocks in product(*choices):
        cols = sum(blocks, ())
        # Relative to a perfect matching, row i gains size(class(i)) - 2.
        yield cols, tuple(sum(c.count(c[i]) - 2 for c in cols) for i in ROWS)


def irregular_parts():
    """Join two multisets on the six required row excesses."""
    costs = sorted(set(COST.values()) - {0})
    require(min(costs) > 0, "negative column cost")
    # Total excess is 15*3 - 13*3 = 6. Each row has excess 5*3 - 13 = 2.
    for size in range(1, 7):
        for profile in combinations_with_replacement(costs, size):
            if sum(profile) != 6:
                continue
            cut = size // 2
            left = defaultdict(list)
            for cols, degrees in groups(profile[:cut]):
                left[degrees].append(cols)
            for suffix, degrees in groups(profile[cut:]):
                for prefix in left.get(tuple(2 - d for d in degrees), ()):
                    # Sort even when a group of equal costs straddles the cut.
                    if prefix and COST[prefix[-1]] == COST[suffix[0]] and prefix[-1] > suffix[0]:
                        continue
                    yield prefix + suffix


@cache
def completions(needed, start):
    """Subtract perfect matchings in nondecreasing order, allowing repeats."""
    if not any(needed):
        return [()]
    result = []
    for i in range(start, len(MATCHINGS)):
        c = MATCHINGS[i]
        if all(needed[k] > 0 for k in AGREE[c]):
            rest = list(needed)
            for k in AGREE[c]:
                rest[k] -= 1
            if max(rest) <= sum(rest) // 3:  # each remaining column uses a pair at most once
                result.extend((c,) + tail for tail in completions(tuple(rest), i))
    return result


def all_bases():
    """Keep row labels. Normalize only the individual symbols and column order."""
    require(len(PAIRS) == 15 and min(COST.values()) == 0, "wrong partition universe")
    require(all(all(c.count(s) == 2 for s in "012") for c in MATCHINGS),
            "expected three pairs in every zero-cost column")
    bases = set()
    for cols in irregular_parts():
        needed = [3] * len(PAIRS)
        for c in cols:
            for k in AGREE[c]:
                needed[k] -= 1
        if min(needed) >= 0:
            for tail in completions(tuple(needed), 0):
                require(len(cols) + len(tail) == 13, "wrong number of columns")
                bases.add(tuple(sorted(cols + tail)))
    completions.cache_clear()
    return bases


def check_orbits(bases, representatives):
    """Check that the actual row orbits partition the independently computed set."""
    actions = [{c: normalize(c[i] for i in perm) for c in COLUMNS}
               for perm in permutations(ROWS)]
    unseen = bases.copy()
    for cols in representatives:
        require(cols in unseen, "invalid or repeated base orbit")
        orbit = {tuple(sorted(action[c] for c in cols)) for action in actions}
        require(orbit <= unseen, "overlapping or invalid orbit")
        unseen.difference_update(orbit)
    require(not unseen, f"{len(unseen)} uncovered bases")


def agreements(u, v):
    return sum(a == b for a, b in zip(u, v, strict=True))


def candidates(rows):
    """Join all prefixes and suffixes whose agreement counts add to four."""
    prefixes = defaultdict(list)
    for p in product("012", repeat=6):
        key = tuple(agreements(p, r[:6]) for r in rows)
        prefixes[key].append("".join(p))
    for s in product("012", repeat=7):
        key = tuple(4 - agreements(s, r[6:]) for r in rows)
        for p in prefixes.get(key, ()):
            yield p + "".join(s)


def has_clique(later, available, size):
    """Each nonempty clique has a unique first vertex."""
    if size == 0:
        return True
    while available.bit_count() >= size:
        bit = available & -available
        available ^= bit
        if has_clique(later, available & later[bit.bit_length() - 1], size - 1):
            return True
    return False


def check_extension(cols, witness):
    rows = tuple(zip(*cols, strict=True))
    require(all(agreements(u, v) == 3 for u, v in combinations(rows, 2)), "bad base")
    require(len(witness) <= 4, "extension too large for the obstruction")
    require(all(len(w) == 13 and set(w) <= set("012") for w in witness), "invalid symbols")
    require(all(agreements(r, w) == 4 for r in rows for w in witness), "bad cross distance")
    require(all(agreements(u, v) == 3 for u, v in combinations(witness, 2)), "bad distance")
    words = list(candidates(rows))
    require(set(witness) <= set(words), "candidate generation lost a witness")
    later = [0] * len(words)
    for i, j in combinations(range(len(words)), 2):
        if agreements(words[i], words[j]) == 3:
            later[i] |= 1 << j
    all_vertices = (1 << len(words)) - 1
    require(has_clique(later, all_vertices, len(witness)), "missed a certified clique")
    require(not has_clique(later, all_vertices, len(witness) + 1), "larger extension exists")


def verify():
    certificate = []
    path = Path(__file__).with_name("extensions.txt")
    for line in path.read_text(encoding="ascii").splitlines():
        base, extension = line.split("|")
        certificate.append((tuple(base.split()), extension.split()))
    bases = all_bases()
    check_orbits(bases, (base for base, _ in certificate))
    for base, witness in certificate:
        check_extension(base, witness)
    sizes = Counter(len(witness) for _, witness in certificate)
    require(len(bases) == 131985 and sizes == {0: 9, 3: 6, 4: 227}, "census mismatch")
    print(f"{len(bases)} bases, {len(certificate)} orbits, extension maxima {dict(sizes)}")
    print("NoExtension verified. No five rows meet the distance constraints.")


if __name__ == "__main__":
    verify()
