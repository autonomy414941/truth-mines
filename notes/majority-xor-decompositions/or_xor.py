# kappa(d,D) = max k such that OR_k = a XOR b with deg_2(a) <= d, deg_3(b) <= D (b Boolean). CP-SAT feasibility per k.
import sys
from asym_xor import solve
def kappa(d, D, kmax, tl):
    res = []
    for k in range(max(d, D) + 1, kmax + 1):
        N = 1 << k
        tgt = [0] + [1] * (N - 1)
        name, t, bt = solve(k, d, D, tl, target=tgt, workers=1)
        res.append((k, name, round(t, 1)))
        if name != 'FEASIBLE': break
    return res
if __name__ == '__main__':
    kmax = int(sys.argv[1]); tl = float(sys.argv[2])
    for p in sys.argv[3:]:
        d, D = (int(t) for t in p.split(','))
        print((d, D), kappa(d, D, kmax, tl), flush=True)
