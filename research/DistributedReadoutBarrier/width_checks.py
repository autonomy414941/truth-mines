"""Exact separation of the transition intervals, with no enormous powers of two.

The log2 dimension D is an integer for qubit Bell groups.  The only other
factor in the comparisons is a small power of 24r.  Integer bit length
decides its ceiling logarithm without approximating rho.
"""


def clog2(value):
    assert value >= 1
    return (value - 1).bit_length()


def widths(r, logical):
    """A minimal admissible common D, expressed by its base-two logarithm."""
    ks = [48 * r * 4**i for i in range(r)]
    dim = 4 * max(ks) * logical
    assert 6 <= 24*r
    powers = [(k - 1) * logical for k in ks]   # tau = 2^(-power)
    radices = [2 * (k + 1) * logical for k in ks]  # mu = 2^(radix-dim)
    # In the variable t=D*rho^2 an exception requires
    # 2^power / (24r) < t < 2^radix * (24r)^2.
    for i, k in enumerate(ks):
        assert 4 * k * logical <= dim
        assert dim - radices[i] >= 48*r
        assert dim - radices[i] >= clog2((24*r)**2)
        assert max(ks) >= k >= 48*r
        for j in range(i + 1, r):
            assert ks[j] >= 4*k
            assert powers[j] - radices[i] >= 72*r
            assert powers[j] - radices[i] >= clog2((24*r)**3)
    return r*(r - 1)//2


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    trials = 0
    pairs = 0
    for logical in (1, 2, 3, 6, 31, 93, 96, 127):
        for r in (*range(1, 65), 80, 96, 128, 256):
            pairs += widths(r, logical)
            trials += 1
    # The 32-regular implementation has 3 directed slots per neighbor.
    slots = 32 * 3
    logical = slots - 3
    assert logical == 93 and logical <= slots <= 2 * logical
    for k in range(1, 125):
        assert 2 * (k * slots + k * slots) >= 4 * k * logical
        for exposed in (logical, slots):
            assert (k + 1)*exposed <= 2 * (k + 1)*logical
            assert (k - 1)*exposed >= (k - 1)*logical
    print(f"{trials} width schedules, {pairs} pairs of disjoint intervals")
    print(f"32-regular realization, {logical} external messages per edge endpoint")


if __name__ == "__main__":
    main()
