"""Which non-regular equations a x + b y = c z (a <= b, gcd 1) are NOT shown 4-colourable by the
known lemmas? Lemmas: FK Lemma 4 / CDW 3.2 (three distinct valuations), CDW 3.1 with k = 4,
CDW 3.5 and 3.6 (even order), Rado / CDW 4.4 (a = b)."""
import sys, math
from itertools import permutations

def vp(n, p):
    n = abs(n); v = 0
    while n % p == 0: n //= p; v += 1
    return v
def primes_of(n):
    n = abs(n); out = set(); d = 2
    while d * d <= n:
        while n % d == 0: out.add(d); n //= d
        d += 1
    if n > 1: out.add(n)
    return out
def order(g, m):
    g %= m; k = 1; x = g
    while x != 1: x = x * g % m; k += 1
    return k

def reason(a, b, c):
    co = (a, b, -c)
    ps = primes_of(a) | primes_of(b) | primes_of(c)
    for p in sorted(ps):
        if len({vp(t, p) for t in co}) == 3: return f"distinct valuations at {p}"
    if a == b: return "a = b (Rado, CDW Lemma 4.4)"
    S = a + b
    if S * c * c <= a ** 3: return "CDW 3.1(i)"
    if S ** 3 <= a * c * c: return "CDW 3.1(ii)"
    for p in sorted(ps):
        for al, be, ga in permutations(co):
            r = vp(ga, p)
            if r > 0 and vp(al, p) == 0 and vp(be, p) == 0 and vp(al + be, p) == 0:
                m = p ** r
                if order(-al * pow(be, -1, m), m) % 2 == 0: return f"CDW 3.5 at {p}"
            r = vp(be, p)
            if vp(al, p) == 0 and r > 0 and vp(ga, p) == r and vp(be + ga, p) == r:
                m = p ** r
                b1, c1 = be // m, ga // m
                if order(-b1 * pow(c1, -1, m), m) % 2 == 0: return f"CDW 3.6 at {p}"
    return None

def triples(B):
    for c in range(1, B + 1):
        for a in range(1, B + 1):
            for b in range(a, B + 1):
                if math.gcd(math.gcd(a, b), c) != 1: continue
                if a == c or b == c or a + b == c: continue
                yield a, b, c

if __name__ == "__main__":
    for B in map(int, sys.argv[1:]):
        esc = [t for t in triples(B) if reason(*t) is None]
        tot = sum(1 for _ in triples(B))
        print(f"B={B}: {tot} non-regular triples, {len(esc)} escape the lemmas")
        if B <= 12: print("   ", esc)
