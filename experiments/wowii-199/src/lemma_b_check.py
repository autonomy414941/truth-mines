# Independent check of Lemma B and Theorem S on all connected graphs with n vertices.
import sys, subprocess
n = int(sys.argv[1])
def g6(line):
    b = [ord(c) - 63 for c in line.strip()]
    m = b[0]; bits = []
    for x in b[1:]:
        bits += [(x >> s) & 1 for s in (5, 4, 3, 2, 1, 0)]
    adj = [0] * m; k = 0
    for j in range(1, m):
        for i in range(j):
            if bits[k]:
                adj[i] |= 1 << j; adj[j] |= 1 << i
            k += 1
    return adj
def comps(adj, mask):
    c = 0
    while mask:
        c += 1
        stack = mask & -mask; seen = 0
        while stack:
            v = stack & -stack; stack ^= v; seen |= v
            stack |= adj[v.bit_length() - 1] & mask & ~seen
        mask &= ~seen
    return c
full = (1 << n) - 1
pop = [bin(m).count("1") for m in range(1 << n)]
out = subprocess.run(["nauty-geng", "-c", "-q", str(n)], capture_output=True, text=True).stdout.split()
bad = 0; hitB = [0, 0]; hitS = 0
for line in out:
    adj = g6(line)
    cc = [0] * (1 << n); edges = [0] * (1 << n)
    t = 1
    for m in range(1, 1 << n):
        cc[m] = comps(adj, m)
        e = 0; x = m
        while x:
            v = x & -x; x ^= v
            e += bin(adj[v.bit_length() - 1] & m).count("1")
        if cc[m] == 1 and e // 2 == pop[m] - 1 and pop[m] > t:
            t = pop[m]
    sur = max(cc[full ^ s] - pop[s] for s in range(1, full))
    kappa = n - 1
    for s in range(full):
        if pop[s] < kappa and pop[s] <= n - 2 and cc[full ^ s] > 1:
            kappa = pop[s]
    if sur >= 3:
        hitB[0] += 1
        if t < 5: bad += 1; print("B3 fails", line)
    if sur >= 4:
        hitB[1] += 1
        if t < 6: bad += 1; print("B4 fails", line)
    if sur >= 2 and kappa in (2, 3):
        hitS += 1
        if t < kappa + 3: bad += 1; print("S fails", line)
print(n, "graphs", len(out), "surplus>=3:", hitB[0], "surplus>=4:", hitB[1], "scattering with kappa 2 or 3:", hitS, "failures:", bad)
