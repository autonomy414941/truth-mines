"""Exact mod-5 mixed-phase exclusion for the equal five-site coorbital pole."""
P = 5
F = [1, 2, 1, 2, 1]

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
    c = [0] * max(0, len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return trim(c)

def rem(a, b):
    a, b = trim(a), trim(b)
    while len(a) >= len(b):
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
inv_T = neg([2, 1, 2, 1])
if mul(T, inv_T) != [1]:
    raise SystemExit("invalid inverse of T")
t = power(inv_T, 2)
one_plus_t = add([1], t)
one_minus_t = add([1], neg(t))
two_plus_t = add([2], t)
one_plus_twot = add([1], prod([2], t))
num = [power(one_plus_t, 2), power(t, 2), [1]]
den = [mul(t, power(one_minus_t, 4)),
       mul(neg(one_plus_t), power(two_plus_t, 4)),
       mul(mul(t, neg(one_plus_t)), power(one_plus_twot, 4))]
if any(gcd(F, d) != [1] for d in den):
    raise SystemExit("invalid cleared denominator")
x, y, z = [mul(mul(num[i], den[(i+1) % 3]), den[(i+2) % 3]) for i in range(3)]
s = add(add(x, y), z)
result = add(power(s, 2), neg(prod([4], add(add(mul(x, y), mul(y, z)), mul(z, x)))))
if result != [3, 4] or gcd(F, result) != [1]:
    raise SystemExit("mixed-phase resultant check failed")
print("PASS: cleared mixed-phase numerator 3+4T is coprime to p over F_5.")
