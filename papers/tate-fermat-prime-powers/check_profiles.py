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
