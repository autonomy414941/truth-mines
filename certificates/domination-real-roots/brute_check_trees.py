"""Check trees.c against a direct count of dominating sets.

Reads lines "ALL <coefficients> | <parent array> | <sunlike flag>" produced
by `trees -a`, counts every dominating set of the tree directly, and checks
the sunlike flag against a direct test.

    ./gentreeg -pq 9 | ./trees -a | python3 brute_check_trees.py
"""
import sys


def main():
    checked = 0
    for line in sys.stdin:
        head, parents, flag = line.split(" | ")
        coeffs = [int(c) for c in head.split()[1:]]
        parent = [int(p) for p in parents.split()]
        n = len(parent)
        adj = [set() for _ in range(n)]
        for v in range(1, n):
            adj[v].add(parent[v] - 1)
            adj[parent[v] - 1].add(v)
        closed = [(1 << v) | sum(1 << w for w in adj[v]) for v in range(n)]
        full = (1 << n) - 1
        expected = [0] * (n + 1)
        for s in range(1 << n):
            covered = 0
            for v in range(n):
                if s >> v & 1:
                    covered |= closed[v]
            if covered == full:
                expected[bin(s).count("1")] += 1
        leaves = {v for v in range(n) if len(adj[v]) == 1}
        sunlike = n == 2 or all(
            1 <= sum(w in leaves for w in adj[v]) <= 2 for v in range(n) if v not in leaves)
        if expected != coeffs or int(flag) != sunlike:
            print("MISMATCH", line.strip(), expected, sunlike)
            sys.exit(1)
        checked += 1
    print("checked", checked)


if __name__ == "__main__":
    main()
