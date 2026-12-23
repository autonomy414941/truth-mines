# For extremal solutions OR_k = a XOR b (k = d + D, deg_2 a <= d, deg_3 b <= D, a(0) = 0), compare the supports of
# the top-degree parts: A = {S : |S| = d, coefficient of x^S in a over F_2 is 1} and
# B = {T : |T| = D, coefficient of x^T in b over F_3 is nonzero}.  Reports how often A = {complement of T : T in B}.
import sys
from or_ext import run, masks
def analyse(d, D):
    k = d + D
    sols = run(d, D, k)
    if not sols: print("no solutions"); return
    N = 1 << k; full = N - 1
    pc, even, odd, proper = masks(k)
    Ssets = [S for S in range(N) if pc[S] == d]
    Tsets = [T for T in range(N) if pc[T] == D]
    stats = {}
    ex = None
    for bits in sols:
        # a = bits; b = OR xor a  -> b bits = (~bits) & (N-bit mask) with origin cleared
        bb = (~bits) & ((1 << N) - 1) & ~1
        A = frozenset(S for S in Ssets if ((bits & (proper[S] | (1 << S))).bit_count() & 1))
        Bv = {}
        for T in Tsets:
            sub = proper[T] | (1 << T)
            e = (bb & sub & even[T]).bit_count() - (bb & sub & odd[T]).bit_count()
            c = (e if D % 2 == 0 else -e) % 3
            if c: Bv[T] = c
        Bc = frozenset(full ^ T for T in Bv)
        key = (A == Bc, A <= Bc, Bc <= A)
        stats[key] = stats.get(key, 0) + 1
        if not key[0] and ex is None: ex = (bits, sorted(A), sorted(Bc), dict(Bv))
    print(f"(d,D)=({d},{D}) k={k}: {len(sols)} solutions; (equal, A subset Bc, Bc subset A) counts: {stats}")
    if ex:
        print("  first non-equal example: a bits", bin(ex[0]), "A", [bin(s) for s in ex[1]], "Bc", [bin(s) for s in ex[2]])
if __name__ == '__main__':
    for arg in sys.argv[1:]:
        d, D = map(int, arg.split(','))
        analyse(d, D)
