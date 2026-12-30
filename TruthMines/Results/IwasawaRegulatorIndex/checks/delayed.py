"""Check delayed descent in O/3 = F_3[t]/(t^e), alpha=1+t.

The first calculation uses the dual finite quotient and geometric sums.
The second uses the original cyclic-group coordinates. It computes kernel
dimensions and ranks of the actual downward maps on I_j / 3*S_j.
"""


def add(a, b, scale=1):
    return [(x+scale*y) % 3 for x, y in zip(a, b)]


def times_alpha(a):
    return add(a, [0]+a[:-1])


def order(a):
    return next((j for j, v in enumerate(a) if v), len(a))


def geometric(h):
    e = 2*3**(h-1)
    # Frobenius gives alpha^(3^i) = 1 + t^(3^i).
    for i in range(h+2):
        step = 3**i
        source = min(step, e)
        for j in range(i+1, h+3):
            target = min(3**j, e)
            acc = [0]*target
            u = [1]+[0]*(target-1)
            # Form successive norms, stopping if the projected sum is zero.
            for k in range(i, j):
                q = 3**k
                # 1+alpha^q+alpha^(2q), multiplied by the norm so far.
                once = add(u, [0]*q+u)
                twice = add(once, [0]*q+once)
                acc = add(add(u, once), twice)
                u = acc
                if not any(u):
                    break
            rank = target-order(acc)
            assert rank == (source if j < h else 0), (h, i, j, rank)
    print("h =", h, "e =", e, "first failure =", h,
          "base index = 3, first transition log_3 index =", 3**(h-1))


def rank(rows, width):
    a = [v[:] for v in rows]
    r = 0
    for j in range(width):
        if r == len(a):
            break
        k = next((i for i in range(r, len(a)) if a[i][j]), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        if a[r][j] == 2:
            a[r] = [(2*x) % 3 for x in a[r]]
        for i in range(r+1, len(a)):
            if a[i][j]:
                a[i] = add(a[i], a[r], -a[i][j])
        r += 1
    return r


def kernel(e, q):
    # (gamma-alpha)y=0 is the recurrence y_(i-1)=alpha*y_i.
    rows = []
    for j in range(e):
        v = [int(i == j) for i in range(e)]
        a = [v]
        for _ in range(q-1):
            a.append(times_alpha(a[-1]))
        if times_alpha(a[-1]) == v:
            rows.append(list(reversed(a)))
    assert len(rows) == min(e, q)
    return rows


def projection(rows, q, e):
    data = []
    for v in rows:
        w = [[0]*e for _ in range(q)]
        for j, row in enumerate(v):
            w[j % q] = add(w[j % q], row)
        assert all(times_alpha(w[j]) == w[j-1] for j in range(q))
        # The recurrence makes the last coordinate injective on this kernel.
        data.append(w[-1])
    return rank(data, e)


def coordinates(h):
    e = 2*3**(h-1)
    for j in range(1, h+2):
        rows = kernel(e, 3**j)
        for i in range(j):
            r = projection(rows, 3**i, e)
            assert r == (min(3**i, e) if j < h else 0)
    print("all group-ring transitions through layer", h+1, "checked for h =", h)


if __name__ == "__main__":
    for h in range(1, 10):
        geometric(h)
    for h in range(1, 5):
        coordinates(h)
