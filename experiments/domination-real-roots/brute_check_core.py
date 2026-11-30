"""Check core_leaves.c against a direct count of dominating sets.

Reads lines "ALL <coefficients> | <graph6 of C> <m_1 ... m_r> | <sunlike>"
from `core_leaves M -a`, builds the graph, counts every dominating set
directly, and checks the sunlike flag against a direct test.

    ./geng -c 4 | ./core_leaves 2 -a | python3 brute_check_core.py
"""
import sys


def parse_graph6(s):
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        bits.extend((v >> (5 - i)) & 1 for i in range(6))
    adj = [set() for _ in range(n)]
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                adj[i].add(j)
                adj[j].add(i)
            k += 1
    return n, adj


def main():
    checked = 0
    for line in sys.stdin:
        head, graph, flag = line.split(" | ")
        coeffs = [int(c) for c in head.split()[1:]]
        g6, *mult = graph.split()
        r, adj = parse_graph6(g6)
        for v, mv in enumerate(int(x) for x in mult):
            for _ in range(mv):
                adj.append({v})
                adj[v].add(len(adj) - 1)
        n = len(adj)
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
