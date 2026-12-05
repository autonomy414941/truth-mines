"""Compare the defining word grammar with reconstruction from lower Newton edges."""

from fractions import Fraction
from itertools import product


def require(condition, message):
    if not condition:
        raise ValueError(message)


def grammar(max_length):
    words = {"X"}
    frontier = ["X"]
    while frontier:
        word = frontier.pop()
        candidates = ["A" + word, word + "A"]
        for gap in range(max_length - 2 * len(word) + 1):
            block = word + "A" * gap
            for copies in range(2, 1 + (max_length + gap) // len(block)):
                candidates.append(block * (copies - 1) + word)
        for candidate in candidates:
            if len(candidate) <= max_length and candidate not in words:
                words.add(candidate)
                frontier.append(candidate)
    return words


def points(word):
    heights = []
    height = 0
    for letter in word.strip("A"):
        if letter == "X":
            heights.append(height)
        else:
            height += 1
    return list(enumerate(heights))


def cross(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def edge_digits(support):
    hull = []
    for p in support:
        while len(hull) >= 2 and cross(hull[-2], hull[-1], p) <= 0:
            hull.pop()
        hull.append(p)
    factors = []
    for left, right in zip(hull, hull[1:]):
        factors.append([(i - left[0], h - left[1]) for i, h in support
                        if left[0] <= i <= right[0] and cross(left, right, (i, h)) == 0])
    return factors


def has_edge_product(word):
    support = points(word)
    if not support:
        return False
    sums = {(0, 0)}
    for factor in edge_digits(support):
        new_sums = {(i + j, h + k) for i, h in sums for j, k in factor}
        if len(new_sums) != len(sums) * len(factor):
            return False
        sums = new_sums
    return sums == set(support)


def affine_value(word, s, t, z):
    scale, shift = 1, 0
    for letter in word:
        if letter == "X":
            shift += scale * z
            scale *= s
        else:
            scale *= t
    return scale, shift


def main():
    maximum = 13
    decomposable = grammar(maximum)
    count = 0
    for length in range(maximum + 1):
        for letters in product("AX", repeat=length):
            word = "".join(letters)
            require(has_edge_product(word) == (word in decomposable), repr(word))
            count += 1
    s, t = Fraction(2), Fraction(-3, 4)
    for z in (0, 1, -6, Fraction(9, 13)):
        require(affine_value("XXAX", s, t, z) == (-6, 0), "affine collapse")
    require(affine_value("XAX", s, t, 2) == (-3, -1), "nonconstant affine control")
    require(not has_edge_product("XAXXXAX"), "indecomposable palindrome")
    inner = "XAX" * 2
    outer = inner + "AA" + inner
    factors = edge_digits(points(outer))
    require([(0, 0), (1, 1), (4, 4), (5, 5)] in factors, "nonconsecutive digits")
    require(has_edge_product(outer), "repeated edge direction")
    print(f"Grammar and edge product agree on {count} words, {len(decomposable)} decomposable.")
    print("Affine zero, affine nonzero, palindrome, and repeated-direction controls passed.")


if __name__ == "__main__":
    main()
