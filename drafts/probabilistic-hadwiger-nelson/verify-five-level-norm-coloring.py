"""Check the exact five-level two-bit norm colouring over Z[i]/(1+i)^5."""
from itertools import product

M = 5
N = 1 << M

def encode(a, b):
    ans = 0
    for i in range(M):
        d = (a + b) & 1
        ans |= d << i
        a, b = (a - d + b) // 2, (b - a + d) // 2
    return ans

def decode(a):
    x, y = 0, 0
    r, s = 1, 0
    for j in range(M):
        if (a >> j) & 1:
            x, y = x + r, y + s
        r, s = r - s, r + s
    return x, y

def add(x, y):
    a, b = decode(x)
    c, d = decode(y)
    return encode(a+c, b+d)

def mul(x, y):
    a, b = decode(x)
    c, d = decode(y)
    return encode(a*c-b*d, a*d+b*c)

def colour(s, t):
    return ((s ^ (t >> 3)) & 1,
            (t ^ (s >> 2) ^ (s >> 3)) & 1)

def main():
    assert all(encode(*decode(x)) == x for x in range(N))
    units = range(1, N, 2)
    inverse = {a: next(b for b in units if mul(a,b) == 1) for a in units}
    directions = {(mul(1 << j, a), mul(1 << (4-j), inverse[a]))
                  for j in range(5) for a in units}
    assert len(directions) == 52
    assert all(mul(x,y) == (1 << 4) for x,y in directions)
    for s,t in product(range(N), repeat=2):
        for a,b in directions:
            assert colour(s,t) != colour(add(s,a), add(t,b))
    print("Exact norm colouring:", N*N, "vertices;", len(directions), "directions")

if __name__ == "__main__":
    main()
