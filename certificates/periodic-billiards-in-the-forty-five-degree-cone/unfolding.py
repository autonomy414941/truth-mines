"""Expand projected vertices as integral sine sums in the even phase chart."""

import json
from collections import Counter
from pathlib import Path

# A key (k,m,n,q) denotes k*pi/4 + (m+n*u+q*d)*a.
ZERO = (0, 0, 0, 0)
ALPHA = (0, 1, 0, 0)
BETA = (1, 0, 0, 1)
ALPHA_BETA = (1, 1, 0, 1)


def add(*angles):
    k, *rest = map(sum, zip(*angles))
    return (k % 8, *rest)


def scale(factor, angle):
    return tuple(factor * component for component in angle)


def vector(direction, radius_angle):
    """Vector 2i exp(i*direction) sin(radius_angle) in the group algebra."""
    point = Counter()
    point[add(direction, radius_angle)] += 1
    point[add(direction, scale(-1, radius_angle))] -= 1
    return point


def combine(*parts):
    result = Counter()
    for sign, point in parts:
        for key, value in point.items():
            result[key] += sign * value
    return Counter({key: value for key, value in result.items() if value})


def projected_vertices(displacement, points):
    heights = set()
    for point in points:
        height = Counter()
        for h, coeff_h in displacement.items():
            for v, coeff_v in point.items():
                angle = add(scale(-1, h), v)
                coefficient = coeff_h * coeff_v
                if angle[1:] < (0, 0, 0):
                    angle = add(scale(-1, angle))
                    coefficient = -coefficient
                k, *rest = angle
                if k >= 4:
                    k -= 4
                    coefficient = -coefficient
                if k or any(rest):
                    height[k, *rest] += coefficient
        heights.add(tuple(sorted((key, c) for key, c in height.items() if c)))
    return sorted(heights)


def literal_sides(template, even_N):
    result = []
    for first, long, offset in template:
        length = long * even_N + offset
        if length < 1:
            raise ValueError("empty fan")
        result.append(0)
        result.extend(first if j % 2 == 0 else 3 - first for j in range(length))
    return result


def balanced(template, even_N):
    sides = literal_sides(template, even_N)
    return len(sides) % 2 == 0 and Counter(sides[::2]) == Counter(sides[1::2])


def word(template):
    # With N even each signed side count is affine in N/2.
    if not balanced(template, 4) or not balanced(template, 6):
        raise ValueError("unstable itinerary")
    orientation = 1
    direction = ZERO
    pivot = Counter()
    high, low = [], []

    def crossed(upper, lower):
        high.append(upper)
        low.append(lower)

    for first, long, offset in template:
        if first not in (1, 2) or long not in (0, 1):
            raise ValueError("invalid fan")
        b = combine((1, pivot), (1, vector(direction, ALPHA_BETA)))
        c = combine(
            (1, pivot), (1, vector(add(direction, scale(orientation, ALPHA)), BETA))
        )
        crossed(*((c, b) if orientation == 1 else (b, c)))
        direction = add(direction, scale(-2 * orientation, BETA))
        pivot = combine((1, b), (-1, vector(direction, ALPHA_BETA)))
        orientation = -orientation
        step = orientation if first == 1 else -orientation

        for parity in (0, 1):
            side = first if parity == 0 else 3 - first
            sign = orientation if parity == 0 else -orientation
            turn = 2 * orientation if first == 1 and parity == 1 else 0
            start = add(direction, scale(turn + (sign if side == 1 else 0), ALPHA))
            last_offset = (offset - 1 - parity) // 2
            if long:
                peel = max(0, last_offset + 1)
                # The remaining sweep ends strictly before a half turn.
                if 2 * (last_offset - peel) >= 0:
                    raise ArithmeticError("fan sweep")
                initial = range(peel + 1)
            else:
                initial = range(last_offset + 1)
            angles = [add(start, scale(2 * step * j, ALPHA)) for j in initial]
            if long:
                angles.append(add(start, (4 * step, 2 * last_offset * step, -step, 0)))
            for angle in angles:
                rim = combine(
                    (1, pivot), (1, vector(angle, BETA if side == 1 else ALPHA_BETA))
                )
                crossed(*((rim, pivot) if (side == 2) == (sign == 1) else (pivot, rim)))
        turn = offset + (offset % 2) * (3 - 2 * first)
        direction = add(direction, (4 * step * long, step * turn, -step * long, 0))
        if offset % 2:
            orientation = -orientation

    if orientation != 1 or direction != ZERO:
        raise ArithmeticError("terminal frame differs from initial frame")
    return projected_vertices(pivot, high), projected_vertices(pivot, low)


def templates(words_path=None):
    path = Path(words_path) if words_path is not None else Path(__file__).with_name("words.json")
    return json.loads(path.read_text())


def load_words(words_path=None):
    return {name: word(template) for name, template in sorted(templates(words_path).items())}
