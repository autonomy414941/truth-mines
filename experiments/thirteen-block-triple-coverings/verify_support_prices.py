"""Exclude mass above 23 at capacity 12. See support-prices.md for the reduction."""

from fractions import Fraction
from functools import cache
from itertools import combinations, permutations

LABELS = range(13)
FULL = (1 << 13) - 1
SUPPORTS = tuple(s for s in range(FULL + 1) if s.bit_count() >= 6)
SEVENS = tuple(s for s in SUPPORTS if s.bit_count() == 7)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def extensions(rows, degree):
    """Choose one initial segment in each class of identical columns."""
    groups = [FULL]
    for s in rows:
        groups = [part for g in groups for part in (g & s, g & ~s) if part]
    partial = [0]
    left = 13
    for g in groups:
        left -= g.bit_count()
        new = []
        prefix = 0
        while True:
            new.extend(s | prefix for s in partial
                       if degree - left <= (s | prefix).bit_count() <= degree)
            if prefix == g:
                break
            rest = g ^ prefix
            prefix |= rest & -rest
        partial = new
    return partial


@cache
def row_permutations(groups):
    """Byte translations on column masks. Only the first 2^n entries are used."""
    n = len(groups)
    return tuple(
        bytes(sum(((mask >> j) & 1) << p[j] for j in range(n))
              for mask in range(1 << n)).ljust(256, b'\0')
        for p in permutations(range(n)) if all(groups[j] == groups[p[j]] for j in range(n)))


def new_orbit(rows, seen):
    """Sort by intersection sizes, permute ties and sort away column order."""
    ranked = sorted((sorted((s & t).bit_count() for t in rows), s) for s in rows)
    rows = [s for _, s in ranked]
    groups = tuple(sum(ranked[j][0] != ranked[j-1][0] for j in range(1, i+1))
                   for i in range(len(rows)))
    columns = bytes(sorted(sum(((s >> i) & 1) << j for j, s in enumerate(rows))
                           for i in LABELS))
    if columns in seen:
        return False
    for table in row_permutations(groups):
        seen.add(bytes(sorted(columns.translate(table))))
    return True


def compatible(rows, candidates):
    """The new row must meet each row in >= 3 labels and hit each pair."""
    pairs = [s & t for s, t in combinations(rows, 2)]
    return (u for u in candidates if u not in rows
            and all((s & u).bit_count() >= 3 for s in rows)
            and all(p & u for p in pairs))


def inequalities(heavy, light):
    """Ax <= b in unshifted weights, with the RHS in the last position."""
    rows = heavy + light
    system = [[(s >> i) & 1 for s in rows] + [12] for i in LABELS]
    for s in heavy:
        system.append([(s & t).bit_count() - 3 for t in rows] + [12*s.bit_count() - 69])
    for s, t in combinations(heavy, 2):
        pair = s & t
        if pair.bit_count() == 3:
            system.append([(pair & u).bit_count() - 1 for u in rows] + [13])
    system.append([s.bit_count() - 6 for s in rows] + [18])
    if light:
        system.append([0]*len(heavy) + [1]*len(light) + [13 - len(heavy)])
    return system


def check_prices(system, h, scale, prices):
    """Check a certificate against *all* columns, independently of the optimizer.

    A heavy variable has lower bound one. A light variable is in [0,1].
    Return a certified upper bound on the unshifted sum of all variables.
    """
    require(type(scale) is int and scale > 0, "invalid denominator")
    require(len(prices) == len(system) and all(type(y) is int and y >= 0 for y in prices),
            "invalid multipliers")
    active = [(y, row) for y, row in zip(prices, system) if y]
    total = sum(y * row[-1] for y, row in active)
    for j in range(len(system[0]) - 1):
        gap = scale - sum(y * row[j] for y, row in active)
        if j < h:
            require(gap <= 0, "unpriced heavy support")
            total += gap
        else:
            total += max(0, gap)
    return Fraction(total, scale)


def propose_prices(system):
    """Untrusted fraction-free simplex for max sum(x) with x >= 0, Ax <= b.

    Swap an entering variable and a basic variable. Keep the whole dictionary
    scaled by the same denominator. Only the proposed slack prices escape.
    """
    m, n = len(system), len(system[0]) - 1
    basic = list(range(n, n + m))
    free = list(range(n))
    table = system + [[-1]*n + [0]]
    scale = 1
    while True:
        cost = table[-1]
        j = min((j for j in range(n) if cost[j] < 0), key=free.__getitem__, default=None)
        if j is None:
            prices = [0]*m
            for k, x in enumerate(free):
                if x >= n:
                    prices[x - n] = cost[k]
            return scale, prices
        i = None
        for r in range(m):
            if table[r][j] <= 0:
                continue
            if (i is None or (table[r][-1]*table[i][j], basic[r]) <
                    (table[i][-1]*table[r][j], basic[i])):
                i = r
        require(i is not None, "unbounded optimization")
        pivot_row = table[i]
        pivot = pivot_row[j]
        for r, row in enumerate(table):
            factor = row[j]
            if r == i or (factor == 0 and pivot == scale):
                continue
            table[r] = [(pivot*a - factor*b)//scale for a, b in zip(row, pivot_row)]
            table[r][j] = -factor
        table[i] = pivot_row.copy()
        table[i][j] = scale
        scale = pivot
        free[j], basic[i] = basic[i], free[j]


def upper_bound(heavy, light=()):
    system = inequalities(heavy, light)
    h = len(heavy)
    # Subtract the mandatory first unit of each heavy weight.
    require(all(min(row) >= 0 for row in system), "negative coefficient")
    rhs = [row[-1] - sum(row[:h]) for row in system]
    if min(rhs) < 0:
        return 0  # Infeasible even at the lower bounds.
    chosen = list(range(h))
    while True:
        reduced = [[row[j] for j in chosen] + [b] for row, b in zip(system, rhs)]
        reduced.extend([int(i == j) for j in chosen] + [1] for i in chosen[h:])
        scale, dual = propose_prices(reduced)
        prices = dual[:len(system)]
        bound = check_prices(system, h, scale, prices)
        if not light or bound <= 23:
            return bound
        # Try adding the three most underpriced light supports to the optimizer.
        # check_prices already charged for all of them, including those omitted.
        active = [(y, row) for y, row in zip(prices, system) if y]
        missing = [(scale - sum(y * row[j] for y, row in active), j)
                   for j in range(h, h + len(light)) if j not in chosen]
        add = [j for gap, j in sorted(missing, reverse=True)[:3] if gap > 0]
        if not add:
            return bound
        chosen.extend(add)


def check_with_lights(heavy):
    light = tuple(compatible(heavy, SUPPORTS))
    bound = upper_bound(heavy, light)
    require(bound <= 23, f"unresolved profile {heavy}, upper bound {bound}")
    return len(light)


def check_small_heavy_profiles():
    """Five or six heavies, possibly including a single degree-eight row."""
    layer = [()]
    final = []
    counts = []
    for n in range(1, 7):
        seen = set()
        survivors = []
        for rows in layer:
            # Five regulars in one column weigh at most 12. Even with
            # one further regular their total would be at most 12 + 15/4.
            full = 0
            for a, b, c, d in combinations(rows, 4):
                full |= a & b & c & d
            for s in compatible(rows, extensions(rows, 7)):
                if full & s:
                    continue
                regular = rows + (s,)
                if not new_orbit(regular, seen):
                    continue
                bound = upper_bound(regular)
                # Take regular rows in decreasing weight order. Every prefix
                # has average > 8/3 in each of the four possible profiles.
                if 3*bound <= 8*n:
                    continue
                survivors.append(regular)
                if n in (5, 6) and bound > 10 + n:
                    final.append(check_with_lights(regular))
                if n in (4, 5) and bound > 2*n + 4:
                    for t in compatible(regular, extensions(regular, 8)):
                        heavy = regular + (t,)
                        if upper_bound(heavy) > 10 + len(heavy):
                            final.append(check_with_lights(heavy))
        counts.append(len(survivors))
        layer = survivors
    return counts, final


def excess(row, rows):
    return sum((row & t).bit_count() - 3 for t in rows)


def light_families():
    """Six lights with at most two excess incidences between distinct pairs."""
    layer = [((), 2)]
    for _ in range(6):
        seen = set()
        new = []
        for rows, budget in layer:
            for s in compatible(rows, extensions(rows, 6)):
                left = budget - excess(s, rows)
                if left >= 0 and new_orbit(rows + (s,), seen):
                    new.append((rows + (s,), left))
        layer = new
    return layer


def can_exceed_eleven(a, b):
    # Four times the upper bounds for 0, 1, 2 and 3 regular heavies.
    return b >= 4 or 4*a + (0, 15, 26, 39)[b] > 44


def check_seven_heavies():
    leaves = 0
    families = light_families()
    for light, budget in families:
        candidates = sorted((excess(s, light), s) for s in compatible(light, SEVENS))
        a = [sum((s >> i) & 1 for s in light) for i in LABELS]

        def visit(heavy, options, left):
            nonlocal leaves
            more = 7 - len(heavy)
            if len(options) < more or sum(v for v, _ in options[:more]) > left:
                return
            if not more:
                leaves += 1
                for i in LABELS:
                    b = sum((s >> i) & 1 for s in heavy)
                    if not (can_exceed_eleven(a[i], b) and can_exceed_eleven(6-a[i], 7-b)):
                        return
                raise ValueError(f"unresolved column counts for {light}, {heavy}")
            for j, (cost, s) in enumerate(options):
                if more*cost > left:
                    break
                # All earlier triples were checked when their last row entered.
                later = [(v, t) for v, t in options[j+1:] if v + cost <= left
                         and (s & t).bit_count() >= 3 and all(s & t & u for u in light + heavy)]
                visit(heavy + (s,), later, left - cost)

        visit((), candidates, budget)
    return len(families), leaves


def main():
    counts, final = check_small_heavy_profiles()
    families, leaves = check_seven_heavies()
    # Regression controls. The exclusions above are checked independently
    # of these counts, including the column test on every completion.
    require(counts == [1, 2, 4, 19, 20, 7], "changed prefix counts")
    require(sorted(final) == [2458, 2489, 2502, 2503, 2505, 2513, 2528, 2645, 2645, 2933],
            "changed light support counts")
    require((families, leaves) == (361, 30024), "changed seven-heavy enumeration")
    print("Surviving regular prefixes:", counts)
    print("Light variables in the final pricing problems:", final)
    print(f"Seven heavies: {families} light families, {leaves} completions excluded.")
    print("All five profiles excluded at mass > 23 and capacity 12.")


if __name__ == "__main__":
    main()
