"""Quartic-residue colouring (generalises Rado's base-5 colouring).
p prime, p = 1 mod 4, p does not divide abc, H = fourth powers in F_p^*.
Colour n by the coset of (n / p^v_p(n)) H: 4 colours. A monochromatic solution has unit parts
u1, u2, u3 in one coset gH, and the terms of minimal p-adic valuation cancel mod p:
  two terms:  a u1 + b u2 = 0  =>  -b/a in H;   a u1 = c u3  =>  c/a in H;   b u2 = c u3  =>  c/b in H;
  three terms: a u1 + b u2 = c u3  =>  c in aH + bH   (divide by g, use that H is a group).
So if -b/a, c/a, c/b are not in H and c is not in aH + bH, the equation is not 4-regular."""
import sys
import filter as flt
import filter2

def primes(lo, hi):
    return [p for p in range(lo, hi + 1) if all(p % d for d in range(2, int(p ** 0.5) + 1))]

def quartic(a, b, c, pmax=400):
    for p in primes(5, pmax):
        if p % 4 != 1 or a * b * c % p == 0: continue
        H = {pow(u, 4, p) for u in range(1, p)}
        inv = lambda u: pow(u, -1, p)
        if (-b * inv(a)) % p in H or c * inv(a) % p in H or c * inv(b) % p in H: continue
        if any((a * h1 + b * h2 - c) % p == 0 for h1 in H for h2 in H): continue
        return p
    return None

if __name__ == "__main__":
    for B in map(int, sys.argv[1:]):
        esc = [t for t in flt.triples(B) if filter2.reason(*t) is None]
        hit = {t: quartic(*t) for t in esc}
        got = {t: p for t, p in hit.items() if p}
        allhit = sum(1 for t in flt.triples(B) if quartic(*t))
        print(f"B={B}: escapes of corrected filter {len(esc)}; quartic lemma settles {len(got)} of them; primes used {sorted(set(got.values()))}; quartic lemma alone covers {allhit} of {sum(1 for _ in flt.triples(B))}")
        if B <= 12: print("   ", got)
