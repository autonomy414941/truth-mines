# Independent check of a decomposition OR_k = a xor b from the truth table of a (hex words, most significant first):
# computes deg_2(a) by the F_2 Moebius transform and deg_3(b) by the integer Moebius transform reduced mod 3.
import sys
def check(k, hexwords):
    N = 1 << k
    val = int(''.join(hexwords), 16)
    a = [(val >> x) & 1 for x in range(N)]
    assert a[0] == 0
    b = [0] + [1 - a[x] for x in range(1, N)]          # b = OR xor a
    assert all((a[x] ^ b[x]) == (1 if x else 0) for x in range(N))
    m2 = a[:]; m3 = b[:]
    for i in range(k):
        for x in range(N):
            if x >> i & 1:
                m2[x] ^= m2[x ^ (1 << i)]
                m3[x] -= m3[x ^ (1 << i)]
    d2 = max((bin(x).count('1') for x in range(N) if m2[x]), default=0)
    d3 = max((bin(x).count('1') for x in range(N) if m3[x] % 3), default=0)
    # invariance of a under the cyclic shift and the reflection of the variables
    rot = lambda x: ((x << 1) | (x >> (k - 1))) & (N - 1)
    ref = lambda x: int(format(x, f'0{k}b')[::-1], 2)
    cyc = all(a[x] == a[rot(x)] for x in range(N)); rf = all(a[x] == a[ref(x)] for x in range(N))
    mons = sorted((bin(x).count('1'), x) for x in range(N) if m2[x])
    return d2, d3, cyc, rf, sum(a), len(mons)
for line in open(sys.argv[1]):
    parts = line.split()
    k = int(parts[1].split('=')[1].rstrip(':'))
    print(f"k={k}: (deg_2 a, deg_3 b, cyclic, reflection, weight of a, monomials of a) =", check(k, parts[2:]))
