import sys
def anf(k, hexwords):
    N = 1 << k
    val = int(''.join(hexwords), 16)
    m2 = [(val >> x) & 1 for x in range(N)]
    for i in range(k):
        for x in range(N):
            if x >> i & 1: m2[x] ^= m2[x ^ (1 << i)]
    return m2
def orbits(k, m2):
    N = 1 << k
    rot = lambda x: ((x << 1) | (x >> (k - 1))) & (N - 1)
    seen = set(); reps = []
    for x in range(1, N):
        if m2[x] and x not in seen:
            orb = []; y = x
            while y not in orb: orb.append(y); y = rot(y)
            full = all(m2[y] for y in orb)
            seen.update(orb)
            reps.append((bin(x).count('1'), min(orb), len(orb), full))
    return sorted(reps)
for line in open(sys.argv[1]):
    parts = line.split(); k = int(parts[1].split('=')[1].rstrip(':'))
    m2 = anf(k, parts[2:])
    reps = orbits(k, m2)
    print(f"k={k}: cyclic orbits of monomials (degree, positions of the representative, orbit size, whole orbit present):")
    for deg, rep, size, full in reps:
        print("   ", deg, [i for i in range(k) if rep >> i & 1], size, full)
