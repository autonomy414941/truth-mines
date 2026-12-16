"""Nonzero resultant specialization B=(1,1,2), reduced modulo 5."""
P = 5
F = [1, 2, 10, 2, 1]

def trim(a):
    a = [x % P for x in a]
    while a and not a[-1]:
        a.pop()
    return a

def add(a, b):
    return trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
                 for i in range(max(len(a), len(b)))])

def neg(a):
    return trim([-x for x in a])

def prod(a, b):
    if not a or not b:
        return []
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return trim(c)

def rem(a, b):
    a, b = trim(a), trim(b)
    while a and len(a) >= len(b):
        factor = a[-1]*pow(b[-1], -1, P)
        a = add(a, [0]*(len(a)-len(b)) + prod([-factor], b))
    return a

def mul(a, b):
    return rem(prod(a, b), F)

def power(a, k):
    out = [1]
    for _ in range(k):
        out = mul(out, a)
    return out

def gcd(a, b):
    while b:
        a, b = b, rem(a, b)
    return prod(a, [pow(a[-1], -1, P)])

T = [0, 1]
inv_t = neg([2, 10, 2, 1])
if mul(T, inv_t) != [1]:
    raise SystemExit("invalid inverse of T")
v = power(inv_t, 2)
w = ([1], v, prod([pow(2, -1, P)], neg(add([1], v))))
edges = ((0, 1), (0, 2), (1, 2))
num = [power(add(w[i], w[j]), 2) for i, j in edges]
den = [mul(mul(w[i], w[j]), power(add(w[i], neg(w[j])), 4)) for i, j in edges]
if any(gcd(F, d) != [1] for d in den):
    raise SystemExit("invalid cleared denominator")
x, y, z = [mul(mul(num[i], den[(i+1) % 3]), den[(i+2) % 3]) for i in range(3)]
total = add(add(x, y), z)
result = add(power(total, 2), neg(prod([4], add(add(mul(x, y), mul(y, z)), mul(z, x)))))
if result != [3, 3, 2] or gcd(F, result) != [1]:
    raise SystemExit("generic triplet witness failed")
print("PASS: cleared numerator 3+3T+2T² is coprime to the quartic over F_5.")
