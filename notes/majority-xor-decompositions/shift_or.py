# Shift-invariant XOR decompositions of OR: the F_2 polynomial a (a(0) = 0, degree <= d) has coefficients invariant
# under translation of the index set inside {0,...,k-1} (coefficient of S equals that of S - min S), and
# b = OR_k xor a has F_3-degree <= D.  Every decomposition invariant under the cyclic shift of the variables is of
# this kind, and the property is inherited by the subcube x_{k-1} = 0, so the search runs variable by variable.
import sys, time
from or_ext import masks
def extend_shift(base_list, k, d, D, cap_nodes=None):
    pc, even, odd, proper = masks(k)
    z = 1 << (k - 1); half = 1 << (k - 1)
    out = []; nodes = 0
    for base in base_list:
        stack = [(0, base)]
        while stack:
            W, bits = stack.pop()
            if W == half:
                out.append(bits); continue
            S = W | z; nodes += 1
            if cap_nodes and nodes > cap_nodes: return None, nodes
            par = (bits & proper[S]).bit_count() & 1
            if pc[S] <= d:
                if S & 1: cands = (0, 1)
                else:
                    t = (S & -S).bit_length() - 1
                    Sp = S >> t
                    c = (bits & (proper[Sp] | (1 << Sp))).bit_count() & 1
                    cands = (c ^ par,)
            else: cands = (par,)
            for v in cands:
                nb = bits | (v << S)
                if pc[S] > D:
                    ap = nb ^ 1
                    if ((ap & even[S]).bit_count() - (ap & odd[S]).bit_count()) % 3: continue
                stack.append((W + 1, nb))
    return out, nodes
def cyclic_ok(bits, k):
    N = 1 << k
    for x in range(N):
        y = ((x << 1) | (x >> (k - 1))) & (N - 1)
        if ((bits >> x) & 1) != ((bits >> y) & 1): return False
    return True
def run(d, D, kmax, cap_nodes=30_000_000):
    sols = [0]; res = []
    for k in range(1, kmax + 1):
        t = time.time()
        sols, nodes = extend_shift(sols, k, d, D, cap_nodes)
        if sols is None:
            print(f"(d,D)=({d},{D}) k={k}: node cap reached ({nodes})", flush=True); return res, False
        cyc = sum(1 for s in sols if cyclic_ok(s, k)) if k <= 14 else -1
        print(f"(d,D)=({d},{D}) k={k}: {len(sols)} shift-invariant solutions ({cyc} cyclic), {nodes} nodes, {time.time()-t:.1f}s", flush=True)
        res.append((k, len(sols), cyc))
        if not sols: break
    return res, True
if __name__ == '__main__':
    d, D, kmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    run(d, D, kmax)
