# Exhaustive enumeration of pairs (a, a') on {0,1}^k with deg_2(a) <= d, a' = a XOR [x=0], deg_3(a') <= D, a(0)=0.
# Equivalent to OR_k = a XOR b with deg_3(b) <= D (b = 1 - a').  Built variable by variable (the property is
# inherited by the subcubes x_i = 0), with depth-first search and early mod 3 checks.
import sys, time
def masks(k):
    N = 1 << k
    pc = [bin(v).count('1') for v in range(N)]
    even = [0] * N; odd = [0] * N; proper = [0] * N
    for S in range(N):
        V = S
        while True:
            if pc[V] % 2 == 0: even[S] |= 1 << V
            else: odd[S] |= 1 << V
            if V != S: proper[S] |= 1 << V
            if V == 0: break
            V = (V - 1) & S
    return pc, even, odd, proper
def extend(base_list, k, d, D, limit=None):
    """base_list: bitmasks of a on {0,1}^(k-1); returns bitmasks on {0,1}^k."""
    pc, even, odd, proper = masks(k)
    z = 1 << (k - 1); half = 1 << (k - 1)
    out = []; nodes = 0
    for base in base_list:
        stack = [(0, base)]
        while stack:
            W, bits = stack.pop()
            if W == half:
                out.append(bits)
                if limit and len(out) >= limit: return out, nodes
                continue
            S = W | z; nodes += 1
            if pc[S] <= d: cands = (0, 1)
            else: cands = ((bits & proper[S]).bit_count() & 1,)
            for v in cands:
                nb = bits | (v << S)
                if pc[S] > D:
                    ap = nb ^ 1
                    if ((ap & even[S]).bit_count() - (ap & odd[S]).bit_count()) % 3: continue
                stack.append((W + 1, nb))
    return out, nodes
def run(d, D, kmax, cap=3_000_000):
    sols = [0]  # k = 0: a(0) = 0
    for k in range(1, kmax + 1):
        t = time.time()
        sols, nodes = extend(sols, k, d, D)
        print(f"(d,D)=({d},{D}) k={k}: {len(sols)} solutions, {nodes} nodes, {time.time()-t:.1f}s", flush=True)
        if not sols or len(sols) > cap: break
    return sols
if __name__ == '__main__':
    d, D, kmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    run(d, D, kmax)
