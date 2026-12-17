"""Exact finite checks of the selector identities and grouping; not a proof."""
from fractions import Fraction as Q
from itertools import product


def require(test):
    if not test:
        raise ValueError("finite check failed")


def fw(f):
    a = list(f)
    step = 1
    while step < len(a):
        for i in range(0, len(a), 2 * step):
            for j in range(i, i + step):
                a[j], a[j + step] = a[j] + a[j + step], a[j] - a[j + step]
        step *= 2
    return a


def first_trigger(widths, labels, address):
    for w, label in zip(widths, labels):
        if address & ((1 << w) - 1) == (1 << w) - 1:
            return label
        address >>= w
    return labels[-1]


def check_small(widths, labels):
    s = sum(widths)
    count = 1 << s
    labels_by_input = [first_trigger(widths, labels, a) for a in range(count)]
    qs = [fw(int(y == label) for y in labels_by_input)
          for label in range(labels[-1] + 1)]
    # One independent balanced character per label.
    f = fw((-1) ** ((j >> labels_by_input[a]) & 1)
           for j in range(1 << len(qs)) for a in range(count))
    for j in range(1 << len(qs)):
        for a in range(count):
            expect = 0
            if j.bit_count() == 1:
                expect = (1 << len(qs)) * qs[j.bit_length() - 1][a]
            require(f[j * count + a] == expect)
    # Compare every grouped degree moment to the independent gate factors.
    z = 1 + Q(1, 2 * max(widths))
    probs = [Q(1, 1 << w) for w in widths]
    weighted = [(1 - p) ** 2 + p * p * ((1 + z) ** w - 1)
                for p, w in zip(probs, widths)]
    for label, q in enumerate(qs):
        before, before_z, within, within_z = Q(1), Q(1), Q(1), Q(1)
        for i, current in enumerate(labels):
            if current < label:
                before *= 1 - probs[i]
                before_z *= weighted[i]
            if current == label:
                within *= 1 - probs[i]
                within_z *= weighted[i]
        predicted = before_z
        if label < labels[-1]:
            predicted *= 1 - 2 * within + within_z
        observed = sum(Q(v * v, count * count) * z ** a.bit_count() for a, v in enumerate(q))
        require(predicted == observed)
    return len(f) + len(qs)


def check_schedule(m, r_max):
    r = Q(1)
    loads = [Q(0)] * m
    steps = 0
    while r > Q(1, r_max):
        w = 2
        while (1 << w) < r_max * r:
            w += 1
        p = r / (1 << w)
        require(Q(1, 4 * r_max) <= p <= Q(1, r_max))
        label = int(m * (1 - r))
        loads[label] += p
        r -= p
        steps += 1
    loads[-1] += r
    require(sum(loads) == 1)
    require(max(loads) <= Q(1, m) + Q(2, r_max))
    return steps + m


if __name__ == "__main__":
    spectral = 0
    for widths in product((2, 3), repeat=3):
        for labels in ((0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 1, 2)):
            spectral += check_small(widths, labels)
    schedules = sum(check_schedule(m, 4 * m + extra)
                    for m in range(2, 17) for extra in (0, 1, 4, 8))
    print("Exact spectral and moment checks / grouping checks:", spectral, schedules)

def check_lex():
    checks = 0
    for d in range(1, 8):
        n = 1 << d
        for threshold in range(n + 1):
            truth = [int(j >= threshold) for j in range(n)]
            a = fw(truth)
            for z in (Q(3, 2), Q(2)):
                norm = sum(Q(v * v, n * n) * z ** s.bit_count()
                           for s, v in enumerate(a))
                half = n // 2
                l, r = truth[:half], truth[half:]
                if len(set(l)) != 1:
                    l, r = r, l
                require(len(set(l)) == 1)
                sub = sum(Q(v * v, half * half) * z ** s.bit_count()
                          for s, v in enumerate(fw(r)))
                require(norm <= (1 + z) * (l[0] + sub) / 4 <= 3)
                checks += 1
    return checks


def check_balance_counts():
    checks = 0
    for w in range(2, 10):
        p = Q(1, 1 << w)
        b, m = Q(1), 0
        while b * (1 - p) >= Q(1, 2):
            b *= 1 - p
            m += 1
        require(Q(1, 2) <= b < Q(1, 2) / (1 - p))
        other = b * (1 - p)
        if Q(1, 2) - other < b - Q(1, 2):
            b, m = other, m + 1
        majority = max(b, 1 - b)
        tau = abs(b - Q(1, 2)) / majority
        require(0 <= tau <= p / (2 * (1 - p)))
        for length in range(1, 31):
            lower = Q(int(tau * (1 << length)), 1 << length)
            diff = majority * (1 - lower) - Q(1, 2)
            require(0 <= diff <= Q(1, 1 << length))
            require((diff * (1 << (m * w + length))).denominator == 1)
            checks += 1
    return checks


if __name__ == "__main__":
    print("Lexicographic-moment and exact balance checks:",
          check_lex(), check_balance_counts())
