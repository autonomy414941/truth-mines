"""Independent integer and rational checks for the mixed-visit note."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations, permutations


def require(condition, message):
    if not condition:
        raise ValueError(message)


def local():
    for m in range(4, 41):
        n = 2*m
        cover = [0]*n
        for i,j in combinations(range(n), 2):
            p = list(range(i,j))
            q = list(range(j,n)) + list(range(i))
            if len(p) != len(q):
                selected = [min((p,q), key=len)]
            elif m % 2:
                selected = [min((p,q), key=lambda path: sum(e % 2 for e in path))]
            else:
                selected = [p,q]
            for path in selected:
                for e in path:
                    cover[e] += 2//len(selected)
        require(all(z == m*m+(0 if not m%2 else (-1 if i%2 else 1))
                    for i,z in enumerate(cover)), "full-pair incidence")
        if m % 2:
            require(Fraction(m*m+1,m*m)*(1-Fraction(4,m*(m+1))) <= 1,
                    "odd M budget")
            require(Fraction(1,m)+(1-Fraction(1,m))*(1-Fraction(4,m-1))
                    == 1-Fraction(4,m), "odd B budget")


def obstruction(negative):
    m = 48
    n = 2*m
    f = set(range(6)) | set(range(41,54)) | set(range(89,96))
    require(len(f) == 26 and sum(e%2 for e in f) == 14, "price mask")
    dual = 12 if negative else 11
    penalties = tuple(max(0,6-min(i,m-1-i)) for i in range(m))
    require(sum(penalties) == 42,"penalty total")
    for u in range(m):
        for v in range(m,n):
            a = sum(u <= e < v for e in f)
            b = len(f)-a
            c = min(a-2*bool(a),b-2*bool(b))
            require(dual-penalties[u]-penalties[v-m] <= c, "dual inequality")
    require(Fraction(dual)-Fraction(2*sum(penalties),36) == Fraction(26,3),
            "dual objective")
    require(Fraction(26,3) > Fraction(26,3)-Fraction(4*14,3*m),
            "strict budget separation")


def petersen():
    nodes = [frozenset(c) for c in combinations(range(5),2)]
    nbrs = [{j for j,y in enumerate(nodes) if not x&y} for x in nodes]
    n = len(nodes)
    require(min(sum(1 for i in range(n) if (s>>i)&1
                    for j in nbrs[i] if not (s>>j)&1)
                for s in range(1,(1<<n)-1)) == 3, "Petersen cut")
    masks = [sum(1<<i for i in x) for x in nodes]
    cycle = [masks.index(k) for k in (3,12,17,6,9,18,5,10,20)]
    require(len(set(cycle)) == 9
            and all(v in nbrs[u] for u,v in zip(cycle,cycle[1:]+cycle[:1])),
            "nine-cycle")
    turn = [cycle[-1],cycle[0],cycle[1]]
    orbit = set()
    for p in permutations(range(5)):
        a,b,c = [nodes.index(frozenset(p[j] for j in nodes[i])) for i in turn]
        orbit.add((b,min(a,c),max(a,c)))
    require(len(orbit) == 30,"turn orbit")


def components(n, edges):
    roots = list(range(n))

    def root(i):
        while roots[i] != i:
            i = roots[i]
        return i

    for a,b in edges:
        roots[root(a)] = root(b)
    return {root(i) for i in range(n)}


def robust_packing():
    # Check all Petersen perfect matchings using its Kneser representation.
    vertices = [set(pair) for pair in combinations(range(5), 2)]
    base = [(i,j) for i,j in combinations(range(10), 2)
            if not vertices[i] & vertices[j]]
    count = 0

    def match(unused, chosen):
        nonlocal count
        if not unused:
            rest = set(base) - set(chosen)
            require(len(components(10, rest)) == 2, "Petersen factor")
            for e in chosen:
                require(len(components(10, rest | {e})) == 1,
                        "matching edge not between factor cycles")
            count += 1
            return
        u = min(unused)
        for v in unused-{u}:
            if (u,v) in base:
                match(unused-{u,v},chosen+[(u,v)])

    match(set(range(10)),[])
    require(count == 6,"Petersen perfect matching count")

    # Exhaust partitions after representative protected 3-sums of the
    # factor quotients.  The analytic proof does not assume a finite size.
    state = 61

    def choose(n):
        nonlocal state
        state = (1664525*state + 1013904223) % 2**32
        return state % n

    for _ in range(50):
        edges = [(0,1)]*5
        for v in range(2,7):
            a,b = edges.pop(choose(len(edges)))
            if choose(2):
                a,b = b,a
            edges.extend([(a,v)]*4+[(b,v)])

            def partition(labels, count):
                if len(labels) == v+1:
                    if count > 1:
                        crossing = sum(labels[a] != labels[b] for a,b in edges)
                        require(crossing >= 4*(count-1)+1, "protected partition")
                    return
                for i in range(count+1):
                    partition(labels+[i], max(count,i+1))

            partition([0],1)


def arithmetic():
    for t in range(8,513,2):
        a = Fraction(7*t-24,t*(9*t-32))
        alpha = Fraction(8*t-32,9*t-32)
        require(0 <= alpha <= 1, "mixture")
        require((Fraction(4,3)-alpha/3)/t == Fraction(4,3)*a,
                "A endpoint")
        require(1+3*alpha/8-alpha/t == Fraction(4,3)*(1-a), "B endpoint")
    require(Fraction(8,9)*Fraction(5,6)+Fraction(1,9)*Fraction(4,3)
            == Fraction(8,9),"cyclic-eight mixture")


def main():
    p = ArgumentParser()
    p.add_argument("--negative", action="store_true")
    args = p.parse_args()
    obstruction(args.negative)
    local()
    petersen()
    robust_packing()
    arithmetic()
    print("PASS mixed block local counts, exact obstruction, and quotient arithmetic")


if __name__ == "__main__":
    main()
