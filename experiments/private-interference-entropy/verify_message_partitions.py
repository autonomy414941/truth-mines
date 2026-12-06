"""Exhaust binary partitions on a finite stochastic channel using exact entropy ratios."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import prod


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_pair(labels):
    names = ("m", "w", "x", "y")
    rows = []
    for m, n, a, b, noise in product(range(3), range(3), range(2), range(2), range(2)):
        # Each encoder has a private coin. Both outputs depend on both signals.
        x, z = m + a, n + b
        rows.append((m, n, labels[0][m], labels[1][n], x, z,
                     x + 2*z + noise, 2*x + z + noise))
    col = {(name, i): 2 * h + i for h, name in enumerate(names) for i in range(2)}
    size = len(rows)

    @lru_cache(maxsize=None)
    def entropy(indices):
        # This represents exp(size * H), including for joint variables.
        counts = Counter(tuple(row[t] for t in indices) for row in rows)
        return Fraction(size ** size, prod(count ** count for count in counts.values()))

    def conditioned(variables, given=()):
        return entropy(tuple(sorted(set(variables + given)))) / entropy(tuple(sorted(set(given))))

    results = []
    zero_slack_fails = False
    for i in (0, 1):
        j = 1 - i
        m, w, x, y = (col[name, i] for name in names)
        v = col["w", j]
        uncertainty = conditioned((m, v), (y,))
        receivers = (((x,), (w, v)), ((x,), (v,)), ((x, v), (w,)), ((x, v), ()))
        budgets = [conditioned((y,), given) / conditioned((y,), given + signal)
                   for signal, given in receivers]
        sources = [conditioned((m,), (w, v)), conditioned((m,), (v,)),
                   conditioned((m, v), (w,)), conditioned((m, v))]
        for source, budget in zip(sources, budgets):
            require(source <= budget * uncertainty, "partition source exceeds its mutual information plus uncertainty")
            zero_slack_fails |= source > budget
        results.append(([b * uncertainty for b in budgets], conditioned((m,))))

    (left, r), (right, s) = results
    a, d, e, g = left
    b, f, h, t = right
    require(r <= d and s <= f, "individual decoding")
    require(r*s <= min(a*t, g*b, e*h), "three sum inequalities")
    require(r*r*s <= a*g*h and r*s*s <= b*t*e, "two weighted sum inequalities")
    return zero_slack_fails


if __name__ == "__main__":
    # Fix label of the first message at zero to remove equivalent label complements.
    choices = [(0,) + suffix for suffix in product(range(2), repeat=2)]
    tested = [check_pair(pair) for pair in product(choices, repeat=2)]
    require(all(tested), "zero uncertainty negative control should violate a source inequality in each fixture")
    print(f"PASS: exact conditional entropies for {len(tested)} codebook partition pairs, seven inequalities and negative controls")
