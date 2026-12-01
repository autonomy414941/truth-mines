"""Corrected filter: filter.py plus Rado's colouring (last non-zero digit in base p, here p = 5:
colour n by (n / 5^v_5(n)) mod 5). It has no monochromatic solution iff no sum of two or three of
the 5-free parts of a, b, -c is divisible by 5: in a monochromatic solution the terms of minimal
5-adic valuation have unit parts u * unit(coefficient) and must cancel modulo 5."""
import sys, math, itertools
import filter as flt

def unit(n, p):
    while n % p == 0: n //= p
    return n % p

def rado(a, b, c, p=5):
    us = [unit(a, p), unit(b, p), unit(-c, p)]
    for r in (2, 3):
        for sub in itertools.combinations(us, r):
            if sum(sub) % p == 0: return False
    return True

def reason(a, b, c):
    r = flt.reason(a, b, c)
    if r: return r
    if rado(a, b, c): return "Rado base 5"
    return None

if __name__ == "__main__":
    for B in map(int, sys.argv[1:]):
        tr = list(flt.triples(B))
        esc_old = [t for t in tr if flt.reason(*t) is None]
        esc = [t for t in tr if reason(*t) is None]
        rado_all = sum(1 for t in tr if rado(*t))
        print(f"B={B}: {len(tr)} non-regular triples; old filter escapes {len(esc_old)}; with Rado base 5: {len(esc)}; Rado base 5 alone covers {rado_all}")
        if B <= 12: print("   ", esc)
        open(f"escape_B{B}.txt", "w").write("".join(",".join(map(str, t)) + "\n" for t in esc))
