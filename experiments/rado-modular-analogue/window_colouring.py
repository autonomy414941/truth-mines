"""window_colouring.py Q N: check the colouring of the window model with Q + 4 colours (SHIFT-MODEL.md, Proposition 2).
e_j = sum_i C(j,i) (-2)^(j-i) x_i  (the value at 0 of (shift - 2)^j x).  Edges satisfy e''_{j+1} = e_j + e'_j - 2 e''_j.
Colour: if e_1 != 0 the value e_0; otherwise (parity of v, half of e_v) with v the least j >= 2 with e_j != 0."""
import sys, itertools
from math import comb
Q, N = int(sys.argv[1]), int(sys.argv[2])
def colour(w):
    e = [sum(comb(j, i) * pow(-2, j - i) * w[i] for i in range(j + 1)) % Q for j in range(N + 1)]
    if e[1]: return e[0]
    v = next((j for j in range(2, N + 1) if e[j]), None)
    if v is None: return None                      # a loop: x_{t+1} = 2 x_t throughout
    return Q + 2 * (v % 2) + (1 if e[v] > Q // 2 else 0)
words = list(itertools.product(range(Q), repeat=N + 1))
col = {w: colour(w) for w in words}
loops = sum(1 for w in words if col[w] is None)
assert loops == Q and all((col[w] is None) == all(w[t + 1] == 2 * w[t] % Q for t in range(N)) for w in words)
by = {}
for w in words:
    if col[w] is not None: by.setdefault(col[w], []).append(w)
bad = edges = 0
for c, ws in by.items():
    heads = {}
    for w in ws: heads.setdefault(w[1:], []).append(w)      # words of this colour by their coordinates 1..N
    for X in ws:
        for Y in ws:
            tail = tuple((X[t] + Y[t]) % Q for t in range(N))
            edges += 1
            if tail in heads: bad += len(heads[tail])
print("q", Q, "n", N, "words", len(words) - loops, "colours used", len(by), "same-colour pairs checked", edges, "monochromatic edges", bad, flush=True)
