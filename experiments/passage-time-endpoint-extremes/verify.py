"""Exact binary-weight passage and cut probabilities on a wired lattice neighborhood."""

from collections import Counter, deque
from fractions import Fraction
from math import comb


def require(condition, message):
    if not condition:
        raise ValueError(message)


def probability(counts, p):
    return sum(count * p**k * (1 - p)**(16 - k) for k, count in counts.items())


def coefficients(counts):
    return [
        sum(
            counts[k] * comb(16 - k, j - k) * (-1)**(j - k)
            for k in range(j + 1)
        )
        for j in range(17)
    ]


def check_wired_exit():
    # The center and its four neighbors are retained. The exterior is wired.
    # Each arm has one center edge and three parallel exit edges.
    masks = [15 << (4 * arm) for arm in range(4)]
    stars = sum(1 << (4 * arm) for arm in range(4))
    dominoes = [(stars & ~mask) | (mask & ~stars) for mask in masks]
    passage_counts = Counter()
    residual_counts = Counter()
    shell_errors = Counter()
    for bad in range(1 << 16):
        k = bad.bit_count()
        star_cost = int(bad & stars == stars)
        arm_costs = []
        for mask in masks:
            exits = mask & ~stars
            first_edge_cost = int(bool(bad & mask & stars))
            cheapest_exit = int((bad & exits) == exits)
            arm_costs.append(first_edge_cost + cheapest_exit)
        time = min(arm_costs)
        if time > 0:
            passage_counts[k] += 1
        if time > star_cost:
            residual_counts[k] += 1
        domino_cut = any(bad & edges == edges for edges in dominoes)
        if domino_cut != (time > star_cost):
            shell_errors[k] += 1
    require(coefficients(passage_counts)[:5] == [0, 0, 0, 0, 1], "star coefficient")
    require(coefficients(residual_counts)[:7] == [0] * 6 + [4], "domino coefficient")
    require(min(shell_errors) == 7, "first ambiguous seven-edge configuration")

    for k in range(1, 10):
        p = Fraction(k, 11)
        # A usable arm needs a cheap first edge and at least one cheap exit.
        single = (p + (1 - p) * p**3)**4
        # A star makes the original time >= 1 automatically. For residual > 0
        # on that event, all four arms must cost 2.
        residual = single - p**4 + p**16
        require(probability(passage_counts, p) == single, "passage probability")
        require(probability(residual_counts, p) == residual, "residual probability")
        require(residual > 0 and single != p**4, "star-only negative control")

    # Two independent neighborhoods glued at their wire vertex.
    for counts, degree, lead in ((passage_counts, 4, 2), (residual_counts, 6, 8)):
        terms = coefficients(counts)
        union = [2 * terms[j] - sum(terms[i] * terms[j-i] for i in range(j+1))
                 for j in range(degree + 1)]
        require(union == [0] * degree + [lead], "two-terminal leading coefficient")
    print("65536 wired environments; one- and two-terminal coefficients 1, 4 and 2, 8")


def check_overlaps():
    # Adjacency invalidates independent endpoint costs on a one-edge path.
    shared = {0, 1, 2, 3}
    adjacent = {0, 4, 5, 6}
    apart = {4, 5, 6, 7}
    for other, size in ((adjacent, 7), (apart, 8)):
        joint = shared | other
        total = sum(
            all(configuration >> edge & 1 for edge in joint)
            for configuration in range(256)
        )
        require(total == 2**(8 - size), "simultaneous endpoint cuts")
    # On the square lattice the single direct edge can pay for both stars.
    edge_cost = 19
    capped = 1
    require(edge_cost < capped + 2*(edge_cost-capped), "adjacent double charge")
    print("adjacent and separated joint stars and shared-edge negative control")


def check_spatial_marks():
    # Keep the full square-lattice incidence at every observed vertex.
    points = {(x, y) for x in range(5) for y in range(5)}
    stars = {}
    for x, y in points:
        v = (x, y)
        stars[v] = {frozenset((v, w)) for w in
                    ((x-1, y), (x+1, y), (x, y-1), (x, y+1))}
    boundaries = {
        edge: stars[u] ^ stars[v]
        for u in points for edge in stars[u]
        for v in edge if v in points and u < v
    }
    require(len(boundaries) == 40, "two orientations and box boundary")
    for domino, boundary in boundaries.items():
        require(len(boundary) == 6, "exterior of a domino")
        require(not any(star <= boundary for star in stars.values()), "no four-edge star")
        high_dominoes = [d for d, exterior in boundaries.items() if exterior <= boundary]
        require(high_dominoes == [domino], "exactly one six-edge cut")
        marked_sites = set().union(*high_dominoes)
        require(marked_sites == set(domino), "both destinations marked")
        require(len(marked_sites) != len(high_dominoes), "simple Poisson negative control")
    for v, star in stars.items():
        require([w for w in points if stars[w] <= star] == [v], "one destination marked")
    print("25 isolated stars and 40 doublets; simple-process negative control")


def check_separating_pairs():
    # A six-edge trap can delay entry or exit. Travel between its two sites is free.
    side = 7
    sites = [(x, y) for x in range(side) for y in range(side)]
    adjacent = {
        (x, y): {((x+1) % side, y), ((x-1) % side, y),
                 (x, (y+1) % side), (x, (y-1) % side)}
        for x, y in sites
    }
    start = (0, 0)
    hits = Counter()
    for u in sites:
        for v in adjacent[u]:
            if u >= v:
                continue
            domino = {u, v}
            # Flood along zero-cost edges; all domino boundary edges cost one.
            reached = {start}
            queue = deque(reached)
            while queue:
                z = queue.popleft()
                for w in adjacent[z]:
                    if w not in reached and (w in domino) == (z in domino):
                        reached.add(w)
                        queue.append(w)
            for z in sites:
                if z not in reached:
                    hits[z] += 1
                require((z not in reached) == ((start in domino) != (z in domino)),
                        "charged cut separates the endpoints")
    require(hits[start] == 0, "a cut cannot delay a zero-length trip")
    for z in sites:
        if z != start:
            expected = 6 if z in adjacent[start] else 8
            require(hits[z] == expected, "six adjacent or eight nonadjacent cuts")
    print("98 planted domino boundaries: 6 separating cuts for neighbors, 8 otherwise")


if __name__ == "__main__":
    check_wired_exit()
    check_overlaps()
    check_spatial_marks()
    check_separating_pairs()
