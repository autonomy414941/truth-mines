"""CNF: the number wall over F_2 of a binary word of length L has every window of side <= l.

Variables are the wall entries W[m][n], 0 <= m, m <= n <= L-1-m (the triangle the word determines);
row -1 is identically 1 and row -2 identically 0. Every constraint holds in every genuine wall:
  cross rule over F_2:  W[m-1][n] W[m+1][n] = W[m][n] + W[m][n-1] W[m][n+1];
  zeros form separated squares (no 2x2 block with three zeros or with exactly a diagonal pair of zeros);
  a window whose top row has exactly g zeros is a g x g zero square with a nonzero inner frame;
  second frame theorem over F_2 for each such window: E_k + F_k = G_{g+1-k} + H_{g+1-k}, 1 <= k <= g;
  no row or column of the triangle contains l+1 consecutive zeros.
usage: wallcnf.py L l [out.cnf]   (variables 1..(#cells) are the cells in row-major order; a comment maps row 0)
"""
import sys

def build(L, l):
    var = {}
    for m in range(L):
        for n in range(m, L - m):
            var[(m, n)] = len(var) + 1
    nv = [len(var)]
    clauses = []
    TRUE, FALSE = "T", "F"

    def lit(m, n):
        if m == -1 and 0 <= n < L: return TRUE
        if m == -2 and 0 <= n < L: return FALSE
        return var.get((m, n))

    def add(cl):
        out = []
        for x in cl:
            if x is None: return
            if x == TRUE: return
            if x == FALSE: continue
            out.append(x)
        clauses.append(out)

    def neg(x):
        return FALSE if x == TRUE else TRUE if x == FALSE else -x

    def new():
        nv[0] += 1
        return nv[0]

    def andv(a, b):
        if a == FALSE or b == FALSE: return FALSE
        if a == TRUE: return b
        if b == TRUE: return a
        v = new(); add([-v, a]); add([-v, b]); add([v, -a, -b]); return v

    def xor_zero(xs, premise):
        """premise (list of literals that are all true) implies XOR of xs = 0"""
        if any(x is None for x in xs) or any(p is None for p in premise): return
        const = 0; vs = []
        for x in xs:
            if x == TRUE: const ^= 1
            elif x == FALSE: pass
            else: vs.append(x)
        negp = [neg(p) for p in premise]
        k = len(vs)
        for mask in range(1 << k):
            # forbid assignments with parity != const... assignment bits: bit i = value of vs[i]
            if (bin(mask).count("1") & 1) ^ const:
                add(negp + [(-vs[i] if mask >> i & 1 else vs[i]) for i in range(k)])

    # cross rule
    for (m, n) in list(var):
        up, down, left, right, c = lit(m - 1, n), lit(m + 1, n), lit(m, n - 1), lit(m, n + 1), lit(m, n)
        if None in (up, down, left, right):
            continue
        xor_zero([andv(up, down), andv(left, right), c], [])
    # separated squares
    for m in range(-1, L):
        for n in range(L):
            a, b, c, d = lit(m, n), lit(m, n + 1), lit(m + 1, n), lit(m + 1, n + 1)
            if None in (a, b, c, d) or m < -1:
                continue
            cells = [a, b, c, d]
            for k in range(4):
                add([cells[t] for t in range(4) if t != k] + [neg(cells[k])])
            add([a, d, neg(b), neg(c)])
            add([b, c, neg(a), neg(d)])
    # windows: squares, inner frame, second frame theorem
    for (m0, n0) in list(var):
        up, left = lit(m0 - 1, n0), lit(m0, n0 - 1)
        if up is None or left is None:
            continue
        for g in range(1, l + 1):
            row = [lit(m0, n0 + j) for j in range(g)]
            end = lit(m0, n0 + g)
            if None in row or end is None:
                break
            premise = [up, left] + [neg(x) for x in row] + [end]
            negp = [neg(p) for p in premise]
            for i in range(g):
                for j in range(g):
                    x = lit(m0 + i, n0 + j)
                    if x is not None: add(negp + [neg(x)])
            for j in range(-1, g + 1):
                x = lit(m0 + g, n0 + j)
                if x is not None: add(negp + [x])
                y = lit(m0 + j, n0 + g)
                if y is not None: add(negp + [y])
            for k in range(1, g + 1):
                E = lit(m0 - 2, n0 - 1 + k)
                F = lit(m0 - 1 + k, n0 - 2)
                G = lit(m0 + g - k, n0 + g + 1)
                H = lit(m0 + g + 1, n0 + g - k)
                xor_zero([E, F, G, H], premise)
        # column-run version of the square condition
        for g in range(1, l + 1):
            col = [lit(m0 + i, n0) for i in range(g)]
            end = lit(m0 + g, n0)
            if None in col or end is None:
                break
            premise = [up, left] + [neg(x) for x in col] + [end]
            negp = [neg(p) for p in premise]
            for j in range(g):
                x = lit(m0, n0 + j)
                if x is not None: add(negp + [neg(x)])
            x = lit(m0, n0 + g)
            if x is not None: add(negp + [x])
    # window bound
    for (m, n) in list(var):
        r = [lit(m, n + j) for j in range(l + 1)]
        if None not in r: add(r)
        c = [lit(m + i, n) for i in range(l + 1)]
        if None not in c: add(c)
    return var, nv[0], clauses

if __name__ == "__main__":
    L, l = int(sys.argv[1]), int(sys.argv[2])
    var, nv, clauses = build(L, l)
    out = open(sys.argv[3], "w") if len(sys.argv) > 3 else sys.stdout
    out.write("c row0 vars %s\n" % " ".join(str(var[(0, n)]) for n in range(L)))
    out.write("p cnf %d %d\n" % (nv, len(clauses)))
    for cl in clauses:
        out.write(" ".join(map(str, cl)) + " 0\n")
