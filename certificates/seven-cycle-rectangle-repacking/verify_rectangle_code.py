#!/usr/bin/env python3
"""Check a seven-cycle code by propagating sizes and possible collisions."""

import argparse
import gzip
import json
from dataclasses import dataclass
from itertools import product
from pathlib import Path


HERE = Path(__file__).resolve().parent
OLD_FLOOR = 3258840749111019675776102925275
NEW_FLOOR = 3258840763059353409471577589461
NEW_SIZE = int(
    "139379216077627913771535457035191690987983438937327761402945321782938391977165710213513450"
    "568854101421187047559245898480616400529317321363409527692932054936857013198184778149871298"
    "380557206779144323917311368789992763844175683634902185383351580937052124079190909904249868"
    "778317574876807779422282747333257873355985719396751280275868876870359269973031127777188929"
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def index(value, length):
    require(type(value) is int and 0 <= value < length, "index outside its alphabet")
    return value


def pair(value):
    require(isinstance(value, (list, tuple)) and len(value) == 2, "expected a pair")
    return tuple(value)


@dataclass
class Family:
    width: int
    sizes: list
    collisions: list


def boolean_images(masks, images):
    """For each mask, take the union of images of its set bits."""
    width = (len(images) + 7) // 8
    encoded = [mask.to_bytes(width, "little") for mask in masks]
    result = [0] * len(masks)
    for offset in range(width):
        table = [0]
        for image in images[8 * offset:8 * offset + 8]:
            table += [subset | image for subset in table]
        result = [value | table[row[offset]] for value, row in zip(result, encoded)]
    return result


def disjoint_unions(rows, tokens):
    owners = [0] * len(tokens.sizes)
    sizes, neighborhoods = [], []
    for state, row in enumerate(rows):
        neighborhood = 0
        size = 0
        for token in row:
            require(not (neighborhood >> token) & 1, "two terms may collide in a union")
            neighborhood |= tokens.collisions[token]
            size += tokens.sizes[token]
            owners[token] |= 1 << state
        neighborhoods.append(neighborhood)
        sizes.append(size)
    return Family(tokens.width, sizes, boolean_images(neighborhoods, owners))


def product_tokens(tokens, left, right):
    def projected_collisions(child, coordinate):
        fibers = [0] * len(child.sizes)
        for label, token in enumerate(tokens):
            fibers[index(token[coordinate], len(fibers))] |= 1 << label
        return boolean_images(child.collisions, fibers)

    first = projected_collisions(left, 0)
    second = projected_collisions(right, 1)
    return Family(
        left.width + right.width,
        [left.sizes[a] * right.sizes[b] for a, b in tokens],
        [first[a] & second[b] for a, b in tokens],
    )


def mixed_tokens(tokens, width, history):
    sizes = []
    for group, state in tokens:
        source = history[index(group, len(history))]
        require(source.width == width, "mixed token has the wrong width")
        sizes.append(source.sizes[index(state, len(source.sizes))])
    # Across different sources we have no common separation table.
    collisions = [
        sum(1 << j for j, (h, b) in enumerate(tokens)
            if g != h or (history[g].collisions[a] >> b) & 1)
        for g, a in tokens
    ]
    return Family(width, sizes, collisions)


def read_shape(node, history):
    width, kind, rows = node["dim"], node["kind"], node["rows"]
    require(type(width) is int and width > 0, "invalid width")
    if kind == "letter":
        require(width == 1 and node["children"] is None, "invalid letter shape")
        tokens = Family(1, [1] * 7, [
            sum(1 << ((a + step) % 7) for step in (-1, 0, 1)) for a in range(7)
        ])
        coded_rows = [[index(a, 7) for a in row] for row in rows]
    else:
        pairs = sorted({pair(item) for row in rows for item in row})
        labels = {item: i for i, item in enumerate(pairs)}
        coded_rows = [[labels[tuple(item)] for item in row] for row in rows]
        if kind == "product":
            left, right = pair(node["children"])
            tokens = product_tokens(pairs, history[index(left, len(history))],
                                    history[index(right, len(history))])
        else:
            require(kind == "mixed" and node["children"] is None, "unknown shape")
            tokens = mixed_tokens(pairs, width, history)
    require(width == tokens.width, "declared width differs from product width")
    result = disjoint_unions(coded_rows, tokens)
    if "mass" in node:
        require(result.sizes == node["mass"], "stored sizes disagree with the grammar")
    return result


def load_grammar(name, history):
    path = Path(name)
    if not path.is_absolute():
        path = HERE / path
    with gzip.open(path, "rt", encoding="utf-8") as stream:
        data = json.load(stream)
    for shape in data["shapes"]:
        history.append(read_shape(shape, history))
    group, state = pair(data["root"])
    root = history[index(group, len(history))]
    require(root.width == 700, "wrong root length")
    return data, root.sizes[index(state, len(root.sizes))]


def count_rectangles(terminal, start):
    # Treat each of the three new block labels as one choice of side.
    shapes = terminal["shapes"]
    require([s["dim"] for s in shapes[:3]] == [40, 80, 55], "wrong block widths")
    counts = [[1] * len(s["rows"]) for s in shapes[:3]]

    def family(group):
        return counts[index(group - start, len(counts))]

    for shape in shapes[3:]:
        if shape["kind"] == "mixed":
            sizes = [sum(family(g)[s] for g, s in row) for row in shape["rows"]]
        else:
            left, right = map(family, shape["children"])
            sizes = [sum(left[a] * right[b] for a, b in row) for row in shape["rows"]]
        counts.append(sizes)
    group, state = terminal["root"]
    return family(group)[state]


def check_floor(size, numerator):
    target = size * 10 ** (30 * 700)
    require(numerator ** 700 < target < (numerator + 1) ** 700,
            "incorrect strict 30-place root enclosure")


def rejection(action, message):
    try:
        action()
    except ValueError as error:
        require(str(error) == message, "test failed for an unexpected reason")
    else:
        raise ValueError("accepted an invalid certificate")


def controls():
    def letters(rows):
        return dict(kind="letter", dim=1, children=None, rows=rows)

    def square(rows):
        return dict(kind="product", dim=2, children=[0, 0], rows=rows)

    singletons = read_shape(letters([[a] for a in range(7)]), [])
    words = list(product(range(7), repeat=2))
    physical = read_shape(square([[w] for w in words]), [singletons])
    for i, word in enumerate(words):
        direct = sum(1 << j for j, other in enumerate(words)
                     if all((a - b) % 7 in (0, 1, 6) for a, b in zip(word, other)))
        require(physical.collisions[i] == direct and physical.sizes[i] == 1,
                "two-letter table differs from direct enumeration")
    good = read_shape(square([[(0, 0), (1, 2), (3, 1)]]), [singletons])
    require(good.sizes == [3], "lost separated product terms")
    collision = "two terms may collide in a union"
    rejection(lambda: read_shape(letters([[0, 6]]), []), collision)
    rejection(lambda: read_shape(letters([[2, 2]]), []), collision)
    rejection(lambda: read_shape(square([[(0, 0), (6, 1)]]), [singletons]), collision)
    mixed = dict(kind="mixed", dim=1, children=None, rows=[[(0, 0), (1, 0)]])
    rejection(lambda: read_shape(mixed, [singletons, singletons]), collision)
    rejection(lambda: read_shape(dict(mixed, dim=2), [singletons, singletons]),
              "mixed token has the wrong width")
    rejection(lambda: read_shape(square([[(-1, 0)]]), [singletons]),
              "index outside its alphabet")
    rejection(lambda: check_floor(NEW_SIZE, NEW_FLOOR + 1),
              "incorrect strict 30-place root enclosure")


def decimal_bound(value):
    whole, fraction = divmod(value, 10**30)
    return f"{whole}.{fraction:030d}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--physical", type=Path, default=HERE / "physical-grammar.json.gz")
    parser.add_argument("--terminal", type=Path, default=HERE / "terminal-grammar.json.gz")
    args = parser.parse_args()
    controls()
    history = []
    _, old = load_grammar(args.physical, history)
    start = len(history)
    terminal, new = load_grammar(args.terminal, history)
    rectangles = count_rectangles(terminal, start)
    require(rectangles == 97772, "incorrect rectangle count")
    require(new == NEW_SIZE and new > old, "incorrect new cardinality or comparison")
    check_floor(old, OLD_FLOOR)
    check_floor(new, NEW_FLOOR)
    print(f"{rectangles} disjoint rectangles in 700 coordinates")
    print(f"Old size = {old}\nNew size = {new}")
    print(f"Old lower endpoint = {decimal_bound(OLD_FLOOR)}")
    print(f"Theta(C7) > {decimal_bound(NEW_FLOOR)}")
    print("PASS: separation, sizes, strict endpoints and negative controls")


if __name__ == "__main__":
    main()
