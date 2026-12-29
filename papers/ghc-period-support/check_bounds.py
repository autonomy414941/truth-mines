"""Check the integer bounds in Geometric support from low degree period equations.

The Hilbert function computation uses Jacobian complete intersections,
independently of the pole-order formula. These checks are not a geometric proof.
"""


def require(condition, example):
    if not condition:
        raise ArithmeticError(example)


def ceil_ratio(n, t):
    return (n + t - 1)//t


def hilbert(v, d):
    coeff = [1]
    for _ in range(v):
        new = [0]*(len(coeff)+d-2)
        for j, x in enumerate(coeff):
            for k in range(d-1):
                new[j+k] += x
        coeff = new
    return coeff


def bound(k, length, d):
    return min(k+1, length-1-k+ceil_ratio(length, d-2))


def check():
    systems = linear = tests = 0
    for m in range(2, 27):
        v = m + 2
        for d in range(3, 21):
            hf = hilbert(v, d)
            top = len(hf)-1
            require(hf == hf[::-1] and top == v*(d-2), (v, d))
            for k in range(d-1, top):
                require(hf[k] >= bound(k, top, d), (v, d, k))
            t = next(i for i in range(m+1)
                     if 0 <= (i+1)*d-v <= top and hf[(i+1)*d-v])
            for c in range(1, m//2+1):
                n = (c+1)*d-v
                case = (m, c, d)
                require((n >= d) == (t < c), case)
                if n < d:
                    continue
                require(hf[(t+1)*d-v] and hf[(t+2)*d-v], case)
                for a in range(1, d):
                    p = d-a
                    # Count derivatives through the last candidate
                    # nonzero contraction killed by the Jacobian.
                    count = 0
                    while n-d+(count+1)*p <= top:
                        count += 1
                    require(count == ((v-c)*d-v)//p, case+(a,))
                    if m == 4 and c == 2 and a == 1:
                        require(count == 3, case)
                    systems += 1
                    if n-a >= d-1 and a <= d-2:
                        u = n+d-2*a
                        rhs = min(n-a+1, d-a-1+ceil_ratio(u, d-2))
                        for j in range(1, 10):
                            length = n-a+j*p
                            require(bound(length-p, length, d) >= rhs,
                                    case+(a, j))
                        tests += 1
                ell = ceil_ratio(n+1, d-2)
                threshold = ell + bound(n-1, n+1, d)
                if m == 2*c or (m == 2*c+1 and d >= 4):
                    require(v-1 < threshold, case)
                    linear += 1
                if m == 2*c and c >= 2 and d >= c+2:
                    require(v-1 + d-c-2 < bound(n-1, n+d-2, d), case)
    print(systems, "pole cutoffs,", tests, "rank tests,",
          linear, "linear cases")


if __name__ == "__main__":
    check()
