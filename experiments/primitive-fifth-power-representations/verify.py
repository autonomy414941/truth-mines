"""Check the trace sieve modulo 101 and the matrix identities in Z[zeta_5]."""

from itertools import combinations_with_replacement, product


def check(condition, detail):
    if not condition:
        raise ValueError(detail)


def trace_sieve():
    prime = 101
    root = pow(2, 20, prime)
    check(root != 1 and pow(root, 5, prime) == 1, "order five")

    def trace(exponents):
        return sum(pow(root, j % 5, prime) for j in exponents) % prime

    spectra = [v for v in combinations_with_replacement(range(5), 3)
               if sum(v) % 5 == 0]
    alphabet = {trace(v): trace(-j for j in v) for v in spectra}
    check(list(alphabet) == [3, 79, 23, 75, 66, 2, 56], "spectral alphabet")

    def moves(profile):
        x, y, z, t = profile
        return ((y, x, z, alphabet[t]),
                (alphabet[x], y, alphabet[t], alphabet[z]),
                (x, z, (x*z - alphabet[x]*y + alphabet[t]) % prime, alphabet[y]))

    pool = set(product(alphabet, repeat=4))
    sizes = [len(pool)]
    while True:
        keep = {v for v in pool if all(w in pool for w in moves(v))}
        sizes.append(len(keep))
        if keep == pool:
            break
        pool = keep
    check(sizes == [2401, 347, 119, 119], "Nielsen elimination")

    triples = [v for v in product(range(5), repeat=3) if sum(v) % 5 == 0]
    diagonal = {(trace(u), trace(v), trace(i+j for i, j in zip(u, v)),
                 trace(i-j for i, j in zip(u, v))) for u, v in product(triples, repeat=2)}
    check(len(diagonal) == 117 and diagonal <= pool, "diagonal profiles")
    check(pool - diagonal == {(s,)*4 for s in (79, 23)}, "exceptional profiles")
    check((3, 3, 79, 3) not in pool, "inconsistent identity traces")
    return sizes


# Compute in Z[C_5], reducing by 1+z+...+z^4 only for equality.
def monomial(index, coefficient=1):
    return tuple(coefficient if j == index % 5 else 0 for j in range(5))


ZERO = monomial(0, 0)
ONE = monomial(0)


def add(*values):
    return tuple(map(sum, zip(*values)))


def neg(value):
    return tuple(-v for v in value)


def mul(a, b):
    return tuple(sum(a[i]*b[(k-i) % 5] for i in range(5)) for k in range(5))


def equal(a, b):
    return len({x-y for x, y in zip(a, b)}) == 1


def diag(values):
    return tuple(tuple(v if i == j else ZERO for j in range(3))
                 for i, v in enumerate(values))


ID = diag((ONE, ONE, ONE))


def multiply(a, b):
    return tuple(tuple(add(*(mul(v, w) for v, w in zip(row, col)))
                       for col in zip(*b)) for row in a)


def power(a, n):
    result = ID
    for _ in range(n):
        result = multiply(result, a)
    return result


def same(a, b):
    return all(equal(v, w) for row, col in zip(a, b) for v, w in zip(row, col))


WORDS = "a b ab aB aab abb aaB aBB aabab aBaBB aaabaab aBBaBBB".split()


def check_matrix_pair(a, b, s):
    images = {"a": a, "A": power(a, 4), "b": b, "B": power(b, 4)}

    def evaluate(word):
        result = ID
        for letter in word:
            result = multiply(result, images[letter])
        return result

    for word in WORDS:
        check(same(power(evaluate(word), 5), ID), "primitive relation " + word)
    for length in range(1, 4):
        for letters in product(images, repeat=length):
            check(same(power(evaluate(letters), 5), ID), "short word")
    w = evaluate("aabb")
    check(equal(add(*(w[i][i] for i in range(3))), add(mul(s, s), mul(s, s))),
          "trace of length-four witness")
    check(not same(power(w, 5), ID), "ordinary Burnside control")


def matrices():
    for j in (1, 2):
        r, ri = monomial(j), monomial(-j)
        s = add(ONE, r, ri)
        check(equal(mul(s, s), add(s, ONE)), "quadratic trace")
        a = diag((r, ri, ONE))
        b = ((ZERO, ONE, ZERO), (neg(s), ZERO, ONE), (neg(s), ZERO, s))
        check_matrix_pair(a, b, s)
        check_matrix_pair(a, tuple(zip(*b)), s)
        # Chen-Lubotzky-Tiep's marked free generators at q=-r.
        x = ((r, ONE, ZERO), (ZERO, ONE, ZERO), (ZERO, ONE, ri))
        y = ((add(ONE, r), ri, neg(ri)), (add(ONE, neg(mul(r, r))), ri, ZERO),
             (ONE, ri, ZERO))
        check_matrix_pair(x, y, s)
    check(not equal(monomial(1), monomial(-1)), "distinct conjugate roots")


if __name__ == "__main__":
    print("Nielsen sieve:", trace_sieve())
    matrices()
    print("117 diagonal profiles, two exceptional profiles, six marked matrix pairs: PASS")
