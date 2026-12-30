"""Direct group-ring tests over Z/3^a, without using interpolation to count.

Rows are source generators.  Besides the Smith lengths for three different
orders, follow a basis of the kernel of the character tests back to one
regular specialization, and compute the individual elementary divisors.
Uses only Python's standard library.
"""

from math import factorial


def v3(n):
    assert n
    s = 0
    while n % 3 == 0:
        n //= 3
        s += 1
    return s


def smith(rows, a, tag=0):
    """Row Smith factors mod 3^a and images of integral kernel generators.

    Last tag columns hold auxiliary images of the same generators.
    They travel with the row operations and never enter pivot selection.
    """
    modulus = 3**a
    data = [[x % modulus for x in r] for r in rows]
    n = len(data[0])-tag
    factors, images = [], []
    while data and n:
        best = a
        for i, row in enumerate(data):
            for j, x in enumerate(row[:n]):
                if x:
                    v = v3(x)
                    if v < best:
                        best, ii, jj = v, i, j
                        if best == 0:
                            break
            if best == 0:
                break
        if best == a:
            break
        factors.append(best)
        pivot = data.pop(ii)
        power = 3**best
        unit = pow(pivot[jj]//power, -1, modulus)
        pivot = [unit*x % modulus for x in pivot]
        if tag:
            images.append([x*(modulus//power) % modulus for x in pivot[n:]])
        # Column operations that clear the rest of this pivot row
        # have no effect on remaining rows after clearing column jj.
        for i, row in enumerate(data):
            w = row[jj]//power
            if w:
                row = [(x-w*y) % modulus for x, y in zip(row, pivot)]
            row.pop(jj)
            data[i] = row
        n -= 1
    if tag:
        images.extend(r[n:] for r in data)
    assert factors == sorted(factors)
    return factors, images


def e(i):
    return 1 if i == 0 else 2*3**(i-1)


def root_vector(i, j):
    """Power basis of Z_3[z]/Phi_{3^i}.  Return coordinates of z^j."""
    v = [0]*e(i)
    t = j % 3**i
    if t < e(i):
        v[t] = 1
    else:
        v[t-e(i)] = v[t-e(i)//2] = -1
    return v


def target(v, exceptional):
    """For the exceptional row use coordinates in the maximal ideal.

    Its first coordinate is the sum of the power coefficients divided
    by three.  The remaining coordinates are those past the constant.
    """
    if not exceptional:
        return v
    assert sum(v) % 3 == 0
    return [sum(v)//3]+v[1:]


def matrices(h, a, exceptional):
    q = 3**h
    # X=U-1 satisfies X^q=0 mod 3 at every specialization.
    # U^j and, respectively, 3 and U^j-1 (j>0) suffice.  One
    # extra digit allows division in the maximal-ideal coordinates.
    reg, allchars, faithful, one = [], [], [], []
    for j in range(q*(a+1)):
        row_r, row_c, row_f = [], [], []
        g = [int(k == j % q) for k in range(q)]
        zs = [root_vector(i, j) for i in range(h+1)]
        # The weights n=2k+epsilon give U=16^k * gamma.
        # The (a+1)-st finite difference of 16^(jk) vanishes
        # mod 3^(a+1), so this grid suffices for all k.
        for k in range(1, a+2):
            t = pow(16, j*k, 3**(a+1))

            def at(v):
                w = [t*x for x in v]
                if exceptional:
                    w[0] += -1 if j else 2
                return target(w, exceptional)

            row_r.extend(at(g))
            for i, z in enumerate(zs):
                image = at(z)
                row_c.extend(image)
                if i == h:
                    row_f.extend(image)
        one.append(row_r[:q])
        reg.append(row_r)
        allchars.append(row_c+one[-1])
        faithful.append(row_f)
    return reg, allchars, faithful, one


def exponents(h, a, exceptional):
    out = []
    for i in range(h+1):
        d = max(0, a-h+i)
        extra = int(exceptional and i < h and a >= h-i)
        out.extend([d]*(e(i)-1)+[d+extra])
    return sorted(out)


def expected(h, a, exceptional):
    def count(t):
        terms = [t-(h+1)*j-v3(factorial(j)) for j in range(a+1)]
        return sum(max(0, x) for x in terms), sum(x >= 0 for x in terms)

    c, j = count(a)
    reg = 3**h*c+exceptional*(j-1)
    both = -exceptional
    for i in range(h+1):
        c_i, j_i = count(a-h+i)
        both += e(i)*c_i+exceptional*j_i
    if not h:
        return reg, both, reg
    m = e(h)*a+exceptional
    terms = [m-(e(h)*h+e(h)//2)*j-e(h)*v3(factorial(j)) for j in range(a+2)]
    return reg, both, sum(max(0, x) for x in terms)-exceptional


def check(h, a, exceptional):
    q = 3**h
    reg, chars, faithful, one = matrices(h, a, exceptional)
    r = smith(reg, a)[0]
    c, tags = smith(chars, a, q)
    s = smith(faithful, a)[0]
    lengths = tuple(sum(a-v for v in vs) for vs in (r, c, s))
    assert lengths == expected(h, a, exceptional), (h, a, exceptional, lengths)
    fixed = smith(tags, a)[0]
    fixed += [a]*(q-len(fixed))
    assert fixed == exponents(h, a, exceptional), (h, a, exceptional, fixed)
    assert smith(one, a)[0] == [0]*q
    return lengths


def fourier(h):
    q = 3**h
    matrix = [sum((root_vector(i, j) for i in range(h+1)), []) for j in range(q)]
    assert smith(matrix, h+1)[0] == sorted(h-i for i in range(h+1)
                                           for _ in range(e(i)))
    for a in range(1, h+4):
        # An explicit worst direction, the norm of the subgroup of
        # order 3^min(a,h), with a scalar when a exceeds h.
        s = min(a, h)
        v = [3**(a-s)*int(t % 3**(h-s) == 0) for t in range(q)]
        assert min(v3(x) for x in v if x) == max(0, a-h)
        for u in (1, 4, 7, 16, 28, 13**3):
            v_u = [x*pow(u, t, 3**a) for t, x in enumerate(v)]
            assert all(sum(x*y for x, y in zip(v_u, col)) % 3**a == 0
                       for col in zip(*matrix))


if __name__ == "__main__":
    tested = 0
    print("h a | regular, all, faithful | degree exponents A and B")
    for h, limit in enumerate((10, 9, 8, 6, 3)):
        fourier(h)
        for a in range(1, limit+1):
            clean = check(h, a, False)
            extra = check(h, a, True)
            tested += 2
            if a in (1, limit):
                print(h, a, tuple(16*x for x in clean),
                      tuple(12*x+4*y for x, y in zip(clean, extra)))
    print("verified", tested, "matrix triples, including fixed-weight kernel images")
