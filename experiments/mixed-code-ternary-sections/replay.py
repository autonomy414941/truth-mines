"""Reproduce the two mixed-code optima with C++20 and the Python standard library."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
CATALOGUE = HERE / "optimal-codes.txt"
# Seven-row bases by excess. Count bases, second sections of six and of seven.
CENSUS = {
    "high": (33197, 105231039, 2067810),
    "middle": (11704, 50709596, 1048696),
    "low": (5828, 52880109, 1873053),
}


def build(target, source):
    subprocess.run(["g++", "-std=c++20", "-O3", "-march=native", "-pthread", "-Wall",
                    "-Wextra", "-pedantic", HERE / source, "-o", target], check=True)


def run(source, bases, argument, expected):
    with tempfile.TemporaryDirectory() as directory:
        checker = Path(directory) / "checker"
        build(checker, source)
        with (HERE / bases).open("rb") as data:
            result = subprocess.check_output([checker, argument], stdin=data, text=True)
        print(result, end="")
        if result != expected + "\n":
            raise ValueError("unexpected census")


def triples(part):
    if part == "large":
        run("triples.cpp", "eight-row-sections.txt", part,
            "large leaves 15840 orbits 7567 tested 7567 counts 10933 0")
    else:
        n, six, seven = CENSUS[part]
        run("triples.cpp", "seven-row-sections.txt", part,
            f"{part} leaves 58991 orbits 50729 tested {n} counts {six} {seven}")


def decode(x):
    digits = []
    for q in (2, 2) + (3,) * 9:
        x, digit = divmod(x, q)
        digits.append(digit)
    if x:
        raise ValueError("word out of range")
    return tuple(digits)


def invariant(code):
    """Sizes of occupied cells for each triple of columns, by alphabet type."""
    triples = []
    for cols in combinations(range(11), 3):
        counts = Counter(tuple(w[j] for j in cols) for w in code)
        triples.append((sum(j < 2 for j in cols), tuple(sorted(counts.values()))))
    return tuple(sorted(triples))


def classify():
    signatures = set()
    for line in CATALOGUE.read_text().splitlines():
        words = [decode(int(s)) for s in line.split("|")[0].split()]
        signatures.add(invariant(words))
    if len(signatures) != 14:
        raise ValueError("catalogue invariants do not distinguish fourteen classes")
    run("classify.cpp", "ten-row-sections.txt", CATALOGUE,
        "leaves 290042 orbits 18656 completions 86 classes 14")
