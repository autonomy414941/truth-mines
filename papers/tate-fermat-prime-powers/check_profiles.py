"""Small exact checks for the Fermat compensation proof, not a proof certificate."""
from itertools import combinations_with_replacement
from math import gcd


def require(ok, description):
    if not ok:
        raise SystemExit(description)


def profile(word, m, units):
    return tuple(sum(2 * ((g * a) % m) - m for a in word) for g in units)


def orbit(u, m):
    out = [1]
    x = u
    while x != 1:
        out.append(x)
        x = x * u % m
    return out


def defect_steps(word, m, units, u):
    dgrp = orbit(u, m)
    remaining = list(word)
    starts = []
    while remaining:
        v = remaining.pop()
        for r, power in enumerate(dgrp):
            w = (-v * power) % m
            if w in remaining:
                remaining.remove(w)
                starts.extend(v * x % m for x in dgrp[:r])
                break
        else:
            raise SystemExit("failed coset pairing")
    target = profile(word, m, units)
    require(profile([a for b in starts for a in (b, -u*b % m)], m, units)
            == target, "failed telescoping")
    shift = sum(starts) % m
    for a in range(m):
        block = [a * v % m for v in dgrp] if a else []
        if (shift + sum(block)) % m == 0:
            starts.extend(block)
            break
    else:
        raise SystemExit("failed start correction")
    triangles = []
    while len(starts) >= 2:
        a, b = starts.pop(), starts.pop()
        c = (a+b) % m
        if c:
            triangles.append((a,b,-c % m))
            starts.append(c)
    require(not starts, "nonzero residue left over")
    recovered = [a for t in triangles for b in t for a in (b,-u*b % m)]
    require(profile(recovered, m, units) == target, "failed triple recovery")


checked = 0
for m in (5, 7, 8, 9, 11, 16, 25, 27, 32):
    units = [x for x in range(1,m) if gcd(x,m)==1]
    for u in units[1:]:
        dgrp = orbit(u,m)
        if m-1 in dgrp:
            continue
        for length in (2,4):
            for word in combinations_with_replacement(units,length):
                if sum(word)%m:
                    continue
                if any(sum(profile(word,m,[g*h % m for h in dgrp]))
                       for g in units):
                    continue
                defect_steps(word,m,units,u)
                checked += 1
require(checked > 0, "no examples checked")
print(f"Passed {checked} exact unit-word compensation checks.")


def unit_expansion(word, m, l):
    stack = list(word)
    out = []
    while stack:
        a = stack.pop()
        if a % l:
            out.append(a)
        else:
            stack.extend(a//l + j*(m//l) for j in range(l))
    return out


normalizations = 0
for m, l in ((8,2),(9,3),(16,2),(25,5),(27,3),(32,2),(49,7)):
    units = [a for a in range(1,m) if gcd(a,m)==1]
    for u in units[1:]:
        dgrp = orbit(u,m)
        if m-1 in dgrp:
            continue
        for w in combinations_with_replacement(range(1,m),4):
            if sum(w)%m or all(a%l for a in w):
                continue
            if any(sum(profile(w,m,[g*h%m for h in dgrp])) for g in units):
                continue
            v = unit_expansion(w,m,l)
            require(len(v)%2 == 0 and sum(v)%m == 0, "bad unit normalization")
            require(profile(v,m,units)==profile(w,m,units), "lost defect")
            normalizations += 1
for m in (18,50):
    q=m//2
    units=[x for x in range(1,m) if gcd(x,m)==1]
    q_units=[x%q for x in units]
    for w in combinations_with_replacement(range(1,m),4):
        if sum(w)%m:
            continue
        v=[]
        for a in w:
            b=(a*pow(2,-1,q))%q
            if b:
                v.extend((a%q,-b%q) if a%2 else (b,))
        require(len(v)%2 == 0 and sum(v)%q == 0, "bad doubled normalization")
        full=profile(w,m,units)
        short=profile(v,q,q_units)
        require(all(x==2*y for x,y in zip(full,short)), "bad doubled profile")
        normalizations += 1
print(f"Passed {normalizations} exact distribution and doubled-degree checks.")
