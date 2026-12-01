"""2x + 7y = 14z: every solution is (x, y, z) = (7s, 2t, s + t). Check the explicit 4-colouring of
{1..16806}: multiples of 7 get colour v_7(n) (1..4); other n get a colour in {2,3,4} by n mod 7 up to sign."""
import itertools, numpy as np
N = 7 ** 5 - 1
n = np.arange(N + 1)
v = np.zeros(N + 1, dtype=np.int8); m = n.copy(); m[0] = 1
for _ in range(6):
    d = (m % 7 == 0); v[d] += 1; m[d] //= 7
r = np.minimum(n % 7, 7 - n % 7)             # 1, 2, 3 for non-multiples
ok = []
for perm in itertools.permutations((2, 3, 4)):
    col = np.where(v > 0, v, 0).astype(np.int8)
    for k, c in zip((1, 2, 3), perm): col[(v == 0) & (r == k)] = c
    assert col[1:].min() >= 1 and col[1:].max() <= 4
    bad = 0
    for s in range(1, N // 7 + 1):
        t = np.arange(1, min(N // 2, N - s) + 1)
        bad += int(np.count_nonzero((col[2 * t] == col[7 * s]) & (col[s + t] == col[7 * s])))
    ok.append((perm, bad))
print(ok)
