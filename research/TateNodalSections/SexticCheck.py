"""Full character enumeration for the smooth Dwork sextic fourfold."""
from collections import Counter, defaultdict
from itertools import combinations, product, permutations


def check(condition, *information):
    if not condition:
        raise ArithmeticError(information)


def shift(b, j):
    return tuple((x + j) % 6 for x in b)


def orbit(b):
    return min(tuple(sorted(shift(b, j))) for j in range(6))


def hodge(b):
    return tuple(sorted(sum(v)//6 - 1 for j in range(6)
                        for v in [shift(b, j)] if 0 not in v))


def method(b):
    """An averaging projection separating this character from all its translates."""
    for I in combinations(range(6), 3):
        if len({b[i] for i in I}) == 3 and len({b[i] % 2 for i in I}) == 1:
            return ('triple', I)
    pairs = [(i, j) for i, j in combinations(range(6), 2) if (b[i]-b[j]) % 6 == 3]
    for I, J in combinations(pairs, 2):
        if not set(I).intersection(J):
            return ('pairs', I, J)
    return None


def distinct_translates(b, test):
    k, *sets = test
    # Check the diagonal kernel and injectivity after projecting to the original
    # character. Distinctness is taken in the quotient by simultaneous shifts.
    for I in sets:
        for i, j in combinations(I, 2):
            check((b[i]-b[j]) % (2 if k == 'triple' else 3) == 0)
    terms = []
    for choices in product(*(permutations(I) for I in sets)):
        a = list(b)
        for I, J in zip(sets, choices):
            for i, j in zip(I, J):
                a[i] = b[j]
        terms.append(shift(a, -a[0]))
    check(len(terms) == len(set(terms)), b, test)


def ranks(b):
    seen = set()
    remaining = []
    for x in b:
        if x in seen:
            remaining.append(x)
        seen.add(x)
    missing = sorted(set(range(6))-seen)
    blocks = tuple(sorted(Counter(remaining).values(), reverse=True))
    check(len(missing) == len(remaining) == len(hodge(b)))
    return remaining, missing, blocks


def main():
    classes = defaultdict(list)
    for a in product(range(6), repeat=4):
        b = (0,) + a + ((-sum(a)) % 6,)
        classes[orbit(b)].append(b)
    check(sum(map(len, classes.values())) == 6**4 and len(classes) == 14)
    total, const, hnums = 0, 0, Counter()
    print("type   size  Hodge indices    R     S     blocks     test")
    for b, bs in sorted(classes.items()):
        h = hodge(b)
        ortho = orbit(tuple(-x for x in b)) == b
        R, S, blocks = ranks(b)
        for c in bs:
            check(hodge(c) == h)
            if set(h) == {2}:
                way = method(c)
                check(way is not None, c)
                distinct_translates(c, way)
            else:
                check(all(sorted(shift(c, j)) != sorted(c) for j in range(1, 6)))
            hnums.update(h)
        m = len(bs)
        total += m*len(h)
        if set(h) == {2}:
            test = method(b)[0]
            const += m*len(h)
        elif len(h) == 5:
            test = 'invariant'
        elif len(h) == 3 and ortho:
            # Also check that the transposition can be chosen of order two.
            check(any(tuple(p[p[i]] for i in range(6)) == tuple(range(6)) and
                      len({(b[i]+b[p[i]]) % 6 for i in range(6)}) == 1
                      for p in permutations(range(6))))
            test = 'orthogonal 3'
        elif len(h) == 3:
            check(blocks == (2, 1))
            test = 'unipotent 2+1'
        else:
            check(len(h) in (2, 4))
            test = 'even rank'
        string = lambda v: ''.join(map(str, v))
        print(f"{string(b)} {m:4}  {string(h):15}  {string(R):5} {string(S):5}"
              f" {str(blocks):10} {test}")
    print("primitive Hodge dimensions", [hnums[i] for i in range(5)])
    print("total primitive rank", total, "pure (2,2) sectors", const,
          "fixed rank after finite extension including hyperplane", const+1)
    check(total == (5**6+5)//6 == 2605)
    check([hnums[i] for i in range(5)] == [1, 426, 1751, 426, 1])


if __name__ == '__main__':
    main()
