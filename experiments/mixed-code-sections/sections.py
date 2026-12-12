"""Finite distance checks for pairs of sections of a mixed Hamming code.

All integers used as sets have bit i set iff element i is present.
Ternary words are indexed by their ordinary base-three value.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def indices(mask):
    while mask:
        i = mask.bit_length() - 1
        mask ^= 1 << i
        yield i


@cache
def isometries(width):
    """Permute the coordinates of a binary word, then flip any subset."""
    maps = []
    for perm in permutations(range(width)):
        p = [sum(((v >> j) & 1) << i for i, j in enumerate(perm))
             for v in range(1 << width)]
        maps.extend(tuple(x ^ s for x in p) for s in range(1 << width))
    return maps


def binary_patterns(n, b, t, d):
    """All feasible binary projections up to row and binary symmetries.

    The largest unordered distance sums in a column are floor(n²/4)
    for bits and floor(n²/3) for trits. Charge losses as we append bits.
    """
    cap = n * n // 4
    slack = b * cap + t * (n * n // 3) - d * (n * (n - 1) // 2)
    patterns = {(0,) * n: slack} if slack >= 0 else {}
    for width in range(1, b + 1):
        pool = {}
        for rows, budget in patterns.items():
            hist = sorted(Counter(rows).items())
            for ones in product(*(range(m + 1) for _, m in hist)):
                w = sum(ones)
                left = budget - (cap - w * (n - w))
                if left < 0:
                    continue
                new = tuple(2 * x + bit for (x, m), k in zip(hist, ones)
                            for bit in [0] * (m - k) + [1] * k)
                if width == b and t < d and any(
                    (x ^ y).bit_count() + t < d for x, y in combinations(new, 2)
                ):
                    continue
                pool[new] = left
        patterns = {}
        for rows in sorted(pool):
            if rows in pool:
                patterns[rows] = pool[rows]
                for f in isometries(width):
                    pool.pop(tuple(sorted(f[x] for x in rows)), None)
    return patterns


def row_order(bits):
    """Try rows close to those already placed first, keeping all labels."""
    result = []
    todo = list(bits)
    while todo:
        v = min(todo, key=lambda x: sum((x ^ y).bit_count() for y in result))
        result.append(v)
        todo.remove(v)
    return tuple(result)


@cache
def shells(r, length, limit):
    """Mask j consists of the words with exactly j agreements with r.

    Concatenate three blocks by leading digit. A matching leading digit
    contributes one agreement, and other leading digits contribute none.
    """
    if length == 0:
        return (1,) + (0,) * limit
    size = 3 ** (length - 1)
    lead, suffix = divmod(r, size)
    short = shells(suffix, length - 1, limit)
    result = []
    for j in range(limit + 1):
        blocks = [short[j]] * 3
        blocks[lead] = short[j - 1] if j else 0
        result.append(blocks[0] | (blocks[1] << size) | (blocks[2] << (2 * size)))
    return tuple(result)


class Sections:
    def __init__(self, b, t, d):
        require(b >= 0 and t >= 1 and 1 <= d <= t + 1, "unsupported parameters")
        self.b, self.t, self.d = b, t, d
        self.words = list(product(range(3), repeat=t))
        self.full = (1 << len(self.words)) - 1
        self.limit = t - d + b + 1
        self.no_two = [sum(1 << i for i, w in enumerate(self.words) if w[j] != 2)
                       for j in range(t)]
        self.increasing = [sum(1 << i for i, w in enumerate(self.words) if w[j - 1] <= w[j])
                           for j in range(1, t)]
        self.zeros = [sum((v == 0) << j for j, v in enumerate(w)) for w in self.words]
        self.equal = [sum((w[j - 1] == w[j]) << j for j in range(1, t)) for w in self.words]

    @cache
    def allowed(self, zeros, equal):
        """First appearances are 0,1,2. Equal column prefixes stay sorted."""
        mask = self.full
        for j in indices(zeros):
            mask &= self.no_two[j]
        for j in indices(equal):
            mask &= self.increasing[j - 1]
        return mask

    def bases(self, bits, budget):
        """Enumerate all trit matrices with normalized, sorted columns."""
        n = len(bits)
        bounds = [[self.t - self.d + (x ^ y).bit_count() for y in bits] for x in bits]
        require(all(bounds[i][j] >= 0 for i, j in combinations(range(n), 2)),
                "binary distance too small")
        rows = [0] * n

        def extend(i, zeros, equal, left):
            if i == n:
                yield tuple(rows)
                return
            # masks[e] gives the possible next rows with total distance
            # excess e against the previous rows processed so far.
            masks = [self.allowed(zeros, equal)] + [0] * left
            for j in range(i):
                match = shells(rows[j], self.t, self.limit)
                k = bounds[i][j]
                if left == 0:
                    masks[0] &= match[k]
                elif left == 1:
                    masks[1] = (masks[1] & match[k]) | (masks[0] & match[k-1] if k else 0)
                    masks[0] &= match[k]
                else:
                    new = [0] * (left + 1)
                    for e, mask in enumerate(masks):
                        if mask:
                            for extra in range(min(k, left - e) + 1):
                                new[e + extra] |= mask & match[k - extra]
                    masks = new
                if not any(masks):
                    return
            for e, mask in enumerate(masks):
                for v in indices(mask):
                    rows[i] = v
                    yield from extend(i + 1, zeros & self.zeros[v], equal & self.equal[v], left - e)

        # The first row is all zero after normalization.
        yield from extend(1, self.zeros[0], self.equal[0], budget)

    def candidates(self, bits, rows):
        """Every word in the other section needs distance at least d-1."""
        masks = [self.full] * (1 << self.b)
        for x, r in zip(bits, rows, strict=True):
            exact = shells(r, self.t, self.limit)
            for y in range(len(masks)):
                k = self.t - self.d + 1 + (x ^ y).bit_count()
                masks[y] &= sum(exact[:k + 1])
        return [(y, v) for y, mask in enumerate(masks) for v in indices(mask)]

    def graph(self, candidates):
        """Store only edges to earlier candidates. Each trit uses two bits."""
        values = [(x, sum(a << (2 * j) for j, a in enumerate(self.words[r])))
                  for x, r in candidates]
        low = sum(1 << (2 * j) for j in range(self.t))
        adj = []
        for i, (x, u) in enumerate(values):
            neighbors = 0
            for j, (y, v) in enumerate(values[:i]):
                diff = u ^ v
                if (x ^ y).bit_count() + ((diff | (diff >> 1)) & low).bit_count() >= self.d:
                    neighbors |= 1 << j
            adj.append(neighbors)
        return adj


def row_permutations(bits, b):
    """All permutations of row labels induced by a binary isometry.

    Within a repeated binary pattern allow every bijection independently.
    """
    groups = {v: tuple(i for i, x in enumerate(bits) if x == v) for v in set(bits)}
    for f in isometries(b):
        if all(len(groups.get(f[x], ())) == len(g) for x, g in groups.items()):
            for images in product(*(permutations(groups[f[x]]) for x in groups)):
                p = [None] * len(bits)
                for g, image in zip(groups.values(), images):
                    for i, j in zip(g, image):
                        p[i] = j
                yield tuple(p)


def normalize(column):
    names = {}
    return tuple(names.setdefault(x, len(names)) for x in column)


def orbit(columns, perms):
    return {tuple(sorted(normalize(c[i] for i in p) for c in columns)) for p in perms}


def has_clique(adj, size):
    """Split by largest vertex, with adj[i] restricted to vertices below i."""
    def search(mask, need):
        if need == 1:
            return bool(mask)
        while mask.bit_count() >= need:
            i = mask.bit_length() - 1
            mask ^= 1 << i
            if search(mask & adj[i], need - 1):
                return True
        return False

    return size == 0 or search((1 << len(adj)) - 1, size)


def read_certificate(lines, b, t, n):
    def parse(word):
        x, y = map(int, word.split(","))
        require(0 <= x < 2**b and 0 <= y < 3**t, "word out of range")
        return x, y

    entries = defaultdict(list)
    for line in lines:
        left, right = line.split("|")
        base = tuple(map(parse, left.split()))
        require(len(base) == n, "wrong base size")
        bits, rows = zip(*base)
        entries[bits].append((rows, tuple(map(parse, right.split()))))
    return entries


def check_pair(space, bits, rows, extra, r):
    """Check both the supplied witness and the obstruction one row above it."""
    def distance(u, v):
        x, i = u
        y, j = v
        return (x ^ y).bit_count() + sum(a != b for a, b in zip(space.words[i], space.words[j]))

    base = tuple(zip(bits, rows, strict=True))
    require(all(distance(u, v) >= space.d for block in (base, extra)
                for u, v in combinations(block, 2)), "internal distance")
    require(all(distance(u, v) >= space.d - 1 for u in base for v in extra),
            "cross distance")
    require(len(extra) < r, "extension reaches forbidden size")
    candidates = space.candidates(bits, rows)
    require(set(extra) <= set(candidates), "missing witness vertex")
    require(not has_clique(space.graph(candidates), len(extra) + 1), "larger extension exists")


def check_case(b, t, d, n, r, lines):
    """Verify NoExtension b t d n r by covering the full normalized universe."""
    require(n >= 1 and r >= 0, "invalid section sizes")
    space = Sections(b, t, d)
    entries = read_certificate(lines, b, t, n)
    census = Counter()
    patterns = binary_patterns(n, b, t, d)
    total = 0
    for pattern, budget in patterns.items():
        bits = row_order(pattern)

        def columns(rows):
            return tuple(zip(*(space.words[i] for i in rows)))

        unseen = {columns(rows) for rows in space.bases(bits, budget)}
        total += len(unseen)
        if not unseen:
            continue
        perms = set(row_permutations(bits, b))
        for rows, extra in entries.pop(bits, []):
            rep = columns(rows)
            require(rep in unseen, "invalid or repeated representative")
            images = orbit(rep, perms)
            require(rep in images and images <= unseen, "invalid or overlapping orbit")
            unseen.difference_update(images)
            check_pair(space, bits, rows, extra, r)
            census[len(extra)] += 1
        require(not unseen, f"uncovered bases with bit labels {bits}")
    require(not entries, "surplus certificate entries")
    shells.cache_clear()
    space.allowed.cache_clear()
    return len(patterns), total, dict(census)


def verify(b, t, d, n, r, filename, patterns, bases, census):
    lines = Path(__file__).with_name(filename).read_text().splitlines() if filename else []
    result = check_case(b, t, d, n, r, lines)
    require(result == (patterns, bases, census), f"unexpected census {result}")
    print(f"NoExtension {b} {t} {d} {n} {r} verified. "
          f"{patterns} projections, {bases} normalized bases, {sum(census.values())} orbits.")
