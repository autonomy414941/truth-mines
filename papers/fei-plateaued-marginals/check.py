"""Check exact Walsh lifts and the fake law's parity tests."""
from itertools import product


def walsh(values):
    a = values[:]
    width = 1
    while width < len(a):
        for start in range(0, len(a), 2*width):
            for j in range(start, start+width):
                u, v = a[j], a[j+width]
                a[j], a[j+width] = u+v, u-v
        width *= 2
    return a


for probs in ((3, 1), (5, 1, 2), (7, 1), (1, 3, 4), (0, 3, 2, 3)):
    denom = sum(probs)
    D = denom.bit_length()-1
    n = (len(probs)-1).bit_length()
    chunks = []
    for s, p in enumerate(probs):
        j = 0
        for d in range(D+1):
            if p & (1 << (D-d)):
                chunks.append((d, s, j))
                j += 1
    extra = max(j for _, _, j in chunks).bit_length()
    prefix = []
    for d, s, j in sorted(chunks):
        prefix.extend([(d, s, j)] * (1 << (D-d)))
    size = 1 << (2*D+n+extra)
    values = []
    for z in range(size):
        x = z & ((1 << (n+extra))-1)
        y = z >> (n+extra)
        index = sum(((y >> i) & 1) << (D-1-i) for i in range(D))
        d, s, j = prefix[index]
        bit = (x & (s | (j << n))).bit_count()
        bit += sum(((y >> i) & 1) * ((y >> (i+1)) & 1)
                   for i in range(d, 2*D-d, 2))
        values.append(1-2*(bit % 2))
    counts = [0]*len(probs)
    actual_twice_cost = 0
    for z, a in enumerate(walsh(values)):
        if not a:
            continue
        s = z & ((1 << n)-1)
        if abs(a)*denom != size or s >= len(probs):
            raise SystemExit("invalid plateaued coefficient")
        counts[s] += 1
        actual_twice_cost += 2*z.bit_count()
    expected = sum((1 << (2*D-d)) *
                   (2*s.bit_count()+2*j.bit_count()+2*D-d)
                   for d, s, j in chunks)
    if counts != [denom*p for p in probs] or expected != actual_twice_cost:
        raise SystemExit("marginal or influence mismatch")
    print(f"{probs}: exact Walsh lift and influence agree")

r, ell = 2, 2
half = [sum(1 << (j*r+k) for j, k in enumerate(xs))
        for xs in product(range(r), repeat=ell)]
other = [a << (ell*r) for a in half]
base = r**ell
denom = 4*base**2
p = {0: base**2} | {a: base for a in half+other} | {a|b: 1 for a in half for b in other}
for d in range(1 << (2*ell*r)):
    odds = sum(w for s, w in p.items() if (s&d).bit_count() % 2)
    for s, w in p.items():
        mass = odds if (s&d).bit_count() % 2 else denom-odds
        if mass**2 < w*denom:
            raise SystemExit("invalid signed direction inequality")
print("Exact small fake-law directional inequalities agree")
