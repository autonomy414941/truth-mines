"""Check leafed.c against a direct count of dominating sets.

Reads lines "<graph6 of H> <u> <coefficients>" produced by `leafed -a`,
rebuilds G = H plus a leaf at u (H itself when u is -1), counts every dominating set of G
directly, and compares the coefficient lists.

    ./geng -c 6 | ./leafed -a | python3 brute_check.py
    ./geng -c 6 | ./leafed -g | python3 brute_check.py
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


def domination_coefficients(n, adj):
    closed = [(1 << v) | sum(1 << w for w in adj[v]) for v in range(n)]
    full = (1 << n) - 1
    coeffs = [0] * (n + 1)
    for s in range(1 << n):
        covered = 0
        for v in range(n):
            if s >> v & 1:
                covered |= closed[v]
        if covered == full:
            coeffs[bin(s).count("1")] += 1
    return coeffs


def main():
    checked = 0
    for line in sys.stdin:
        parts = line.split()
        g6, u, coeffs = parts[0], int(parts[1]), [int(c) for c in parts[2:]]
        m, adj = parse_graph6(g6)
        if u >= 0:
            adj.append({u})
            adj[u].add(m)
        expected = domination_coefficients(len(adj), adj)
        if expected != coeffs:
            print("MISMATCH", g6, u, coeffs, expected)
            sys.exit(1)
        checked += 1
    print("checked", checked)


if __name__ == "__main__":
    main()
