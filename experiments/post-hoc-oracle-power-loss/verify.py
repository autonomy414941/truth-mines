"""Exact finite experiments for the post-hoc oracle power loss theorem."""

from fractions import Fraction as F
from itertools import product


def require(condition, message):
    if not condition:
        raise ValueError(message)


def dot(weights, values):
    return sum(w * x for w, x in zip(weights, values))


def power(q, score, alpha):
    return sum(mass * min(1, alpha * e) for mass, e in zip(q, score))


def groups(p, q):
    by_ratio = {}
    for i, (null, alt) in enumerate(zip(p, q)):
        by_ratio.setdefault(alt / null, []).append(i)
    return sorted(by_ratio.items(), reverse=True)


def prefix_power(p, q, alpha):
    value = F(0)
    for ratio, indices in groups(p, q):
        used = min(alpha, sum(p[i] for i in indices))
        value += ratio * used
        alpha -= used
    return value


def vertex_power(p, q, alpha):
    """Maximize on the vertices of the cube intersected with the size constraint."""
    best = F(0)
    for bits in product((0, 1), repeat=len(p)):
        slack = alpha - dot(p, bits)
        if slack < 0:
            continue
        alt_mass = dot(q, bits)
        best = max(best, alt_mass)
        for i, already_rejects in enumerate(bits):
            if not already_rejects:
                best = max(best, alt_mass + q[i] * min(1, slack / p[i]))
    return best


def pooled_score(p, q, a, b):
    top_mass = prefix_power(p, q, b)
    top_mean = prefix_power(p, q, a) / a if a else 0
    score = [F(0)] * len(p)
    start = F(0)
    for ratio, indices in groups(p, q):
        width = sum(p[i] for i in indices)
        end = start + width
        pooled = max(0, min(end, a) - start)
        retained = max(0, min(end, b) - max(start, a))
        conditional_mean = (pooled * top_mean + retained * ratio) / (width * top_mass)
        for i in indices:
            score[i] = conditional_mean
        start = end
    return score


def two_atom_optimum(p, q, levels):
    """Minimize maximum regret directly over x, the budget spent on atom one."""
    oracle = [vertex_power(p, q, alpha) for alpha in levels]

    def losses(x):
        score = (x / p[0], (1 - x) / p[1])
        return [target - power(q, score, alpha) for target, alpha in zip(oracle, levels)]

    knots = {F(0), F(1)}
    for alpha in levels:
        knots.update(x for x in (p[0] / alpha, 1 - p[1] / alpha) if 0 < x < 1)
    endpoints = sorted(knots)
    candidates = set(endpoints)
    for left, right in zip(endpoints, endpoints[1:]):
        y_left, y_right = losses(left), losses(right)
        for i in range(len(levels)):
            for j in range(i):
                dl = y_left[i] - y_left[j]
                dr = y_right[i] - y_right[j]
                if dl * dr < 0:
                    candidates.add(left + (right - left) * dl / (dl - dr))
    return min(max(losses(x)) for x in candidates)


def law(masses):
    return tuple(F(x, sum(masses)) for x in masses)


def finite_experiments():
    count = 0
    levels = [F(1, 20), F(1, 4), F(1, 2), F(3, 4), F(1)]
    for weights in ((1, 1, 1), (3, 2, 1), (1, 3, 2, 4)):
        p = law(weights)
        for multipliers in product((1, 2, 4), repeat=len(p)):
            q = law(tuple(w * m for w, m in zip(weights, multipliers)))
            oracle = {alpha: vertex_power(p, q, alpha) for alpha in levels}
            for alpha in levels:
                require(oracle[alpha] == prefix_power(p, q, alpha), "oracle disagreement")
            for b in levels:
                for a in [F(0)] + [x for x in levels if x <= b]:
                    score = pooled_score(p, q, a, b)
                    require(dot(p, score) == 1, "budget")
                    for alpha in levels:
                        if a <= alpha <= b:
                            loss = oracle[alpha] - power(q, score, alpha)
                            bound = oracle[b] * max(1 - alpha / b, 1 - a / alpha) / 4
                            require(0 <= loss <= bound, "levelwise inequality")
                            count += 1
    return count


def maximum_power_sum(p, q, levels):
    """Enumerate all vertices of the capped-power cells in the budget simplex."""
    knots = [{F(0)} | {w / level for level in levels if w / level <= 1} for w in p]
    best = F(0)
    for free in range(len(p)):
        fixed = [i for i in range(len(p)) if i != free]
        for shares in product(*(knots[i] for i in fixed)):
            leftover = 1 - sum(shares)
            if leftover < 0:
                continue
            budget = dict(zip(fixed, shares))
            budget[free] = leftover
            score = [budget[i] / w for i, w in enumerate(p)]
            best = max(best, sum(power(q, score, level) for level in levels))
    return best


def sharp_two_level_experiments():
    count = 0
    for t in (F(1, 100), F(1, 7), F(1, 5), F(1, 2), F(2, 3), F(9, 10)):
        p = (t, 1 - t)
        q = ((1 + t) / 2, (1 - t) / 2)
        target = (1 - t) / 4
        for levels in ((t, F(1)), (t, (2 * t + 1) / 3, (t + 2) / 3, F(1))):
            require(two_atom_optimum(p, q, levels) == target, "direct minimax")
            score = pooled_score(p, q, t, F(1))
            for alpha in (t, F(1)):
                require(vertex_power(p, q, alpha) - power(q, score, alpha) == target,
                        "endpoint equality")
            count += 1
        h = F(3, 5)
        small = h * t
        p3 = (small, h - small, 1 - h)
        for eta in (F(0), F(1, 10), F(1, 31)):
            q3 = tuple((1 - eta) * v + eta * w for v, w in zip((*q, 0), p3))
            levels = (small, h)
            oracle_sum = sum(vertex_power(p3, q3, x) for x in levels)
            least_sum_loss = oracle_sum - maximum_power_sum(p3, q3, levels)
            require(least_sum_loss >= 2 * (1 - eta) * target, "contaminated lower bound")
            if not eta:
                require(least_sum_loss == 2 * target, "sharp summed-power inequality")
            count += 1
    return count


def sharp_levelwise_examples():
    count = 0
    for r, s in ((F(1, 7), F(1, 3)), (F(1, 5), F(4, 5)), (F(2, 3), F(3, 4)),
                 (F(1, 20), F(1)), (F(1, 3), F(1, 3))):
        # Each layout is a list of (null mass, alternative density) pairs.
        square = [(s, (1 + s) / (2 * s)), (1 - s, F(1, 2))]
        clipped = [(r, (s + r) / (2 * s * r)), (s - r, 1 / (2 * s)), (1 - s, F(0))]
        for layout, target in ((square, (1 - s) / 4), (clipped, (1 - r / s) / 4)):
            rows = [(w, v) for w, v in layout if w > 0]
            p = tuple(w for w, v in rows)
            q = tuple(w * v for w, v in rows)
            require(sum(p) == sum(q) == 1, "step density")
            score = pooled_score(p, q, r, F(1))
            require(vertex_power(p, q, s) - power(q, score, s) == target, "sharp branch")
            count += 1
    return count


def controls():
    t = F(1, 100)
    p, q = (t, 1 - t), ((1 + t) / 2, (1 - t) / 2)
    lr = [v / w for w, v in zip(p, q)]
    require(1 - power(q, lr, F(1)) > F(1, 8), "omitting lower pooling escaped detection")
    p, q = law((1, 4)), law((1, 1))
    level = F(1, 5)
    lr = [v / w for w, v in zip(p, q)]
    require(power(q, lr, level) < vertex_power(p, q, level), "missing top cutoff")
    p, q = law((1, 3)), law((5, 3))
    require(vertex_power(p, q, F(1, 4)) - power(q, (1, 1), F(1, 4)) > F(3, 16),
            "using the level-one oracle alone")
    require(two_atom_optimum(p, q, (F(1, 4), F(1))) == F(3, 16), "false strict bound")

    # The lower pooling boundary splits the middle likelihood-ratio plateau in half.
    p, q = law((1, 6, 3)), law((6, 3, 1))
    score = pooled_score(p, q, F(2, 5), F(1))
    before_averaging = power(law((12, 3, 3, 2)),
                             (F(15, 8), F(15, 8), F(1, 2), F(1, 3)), F(1))
    require(power(q, score, F(1)) - before_averaging == F(3, 40),
            "incorrect equality when averaging a score across ties")
    return 5


if __name__ == "__main__":
    print(f"PASS: {finite_experiments()} exact levelwise comparisons; "
          f"{sharp_two_level_experiments()} exact minimax and power-sum optimizations; "
          f"{sharp_levelwise_examples()} branch equalities; {controls()} negative controls.")
