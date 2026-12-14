"""Compare tau(V) with Delta(V) = 2^k - |V| for every class in a classify_largest.py output.

The colour of a pair of words is the position where they conflict; a rainbow triple has
three distinct colours; tau(V) is the least number of words meeting every rainbow triple
(arXiv:2611.35194, Problem (3)).  An exhaustive search finds tau.  The script prints the
largest tau - Delta over the classes and every class with tau > Delta.

    python3 rainbow_transversals.py k CLASSES.out
"""
import itertools
import sys


def read_classes(path):
    classes, cur = [], None
    for line in open(path):
        if line.startswith("class first seen"):
            cur = []
            classes.append(cur)
        elif cur is not None and line.startswith("  ") and set(line.strip()) <= set("01*"):
            cur.append(line.strip())
    return classes


def colour(u, v):
    c = [i for i, (a, b) in enumerate(zip(u, v)) if {a, b} == {"0", "1"}]
    if len(c) != 1:
        raise ValueError("not a neighbourly code")
    return c[0]


def tau(words):
    col = {p: colour(words[p[0]], words[p[1]]) for p in itertools.combinations(range(len(words)), 2)}
    rainbow = [t for t in itertools.combinations(range(len(words)), 3)
               if len({col[(t[0], t[1])], col[(t[0], t[2])], col[(t[1], t[2])]}) == 3]
    for size in range(len(words) + 1):
        for hit in itertools.combinations(range(len(words)), size):
            if all(set(hit) & set(t) for t in rainbow):
                return size, len(rainbow)


def main():
    args = sys.argv[1:]
    assert_le = False
    if "--assert-le-delta" in args:
        assert_le = True
        args.remove("--assert-le-delta")
    k = int(args[0])
    classes = read_classes(args[1])
    if not classes:
        raise ValueError("no classes found in input")
    worst = None
    exceeded = []
    for n, words in enumerate(classes):
        t, triples = tau(words)
        delta = 2 ** k - len(words)
        if worst is None or t - delta > worst[0]:
            worst = (t - delta, n, t, delta, triples)
        if t > delta:
            print(f"class {n}: tau {t} > Delta {delta}")
            exceeded.append(n)
    print(f"{len(classes)} classes; largest tau - Delta {worst[0]} (class {worst[1]}: tau {worst[2]}, "
          f"Delta {worst[3]}, {worst[4]} rainbow triples)")
    if assert_le and exceeded:
        raise SystemExit(f"tau > Delta for classes: {exceeded}")


if __name__ == "__main__":
    main()
