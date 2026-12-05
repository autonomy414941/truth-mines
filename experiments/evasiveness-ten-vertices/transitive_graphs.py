"""The vertex-transitive graphs on ten vertices that the notes name, and the table of
Engström (arXiv:math/0512421) for their indicators (standard library only)."""
import itertools

N = 10
PAIRS = list(itertools.combinations(range(N), 2))


def circulant(jumps):
    """G_J: v and w are adjacent when w - v or v - w is in J modulo 10."""
    return sorted({(min(v, (v + j) % N), max(v, (v + j) % N)) for v in range(N) for j in jumps})


def petersen():
    edges = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] \
        + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    return sorted((min(a, b), max(a, b)) for a, b in edges)


def complement(edges):
    return sorted(set(PAIRS) - set(edges))


# The order of the rows of the table of Theorem "six columns".
NAMES = ["1", "2", "5", "12", "13", "14", "15", "24", "25", "123", "124", "125", "135", "145",
         "245", "1234", "1235", "1245", "P", "Pbar"]


def named_graph(name):
    if name == "P":
        return petersen()
    if name == "Pbar":
        return complement(petersen())
    return circulant([int(ch) for ch in name])


# G_{2,4} is two disjoint copies of K_5, and G_{1,3,5} is K_{5,5}.
TWO_K5 = "24"
K55 = "135"

# The six columns of the table, one character per row of NAMES.
COLUMNS = {
    "A":  "10101010000010000000",
    "A*": "11111110110111001011",
    "B":  "11110001100000100010",
    "B*": "11110111101001100010",
    "C":  "11100011100000100010",
    "C*": "11110111100101100010",
}

# The two columns of solutions of the level-one system that are not in the table, with the
# number of solutions that every column has.
OUTSIDE_TABLE = ["11101011000000000010", "11111111110101000010"]
SOLUTIONS_BY_COLUMN = {"B": 81, "B*": 81, "C": 159, "C*": 159,
                       OUTSIDE_TABLE[0]: 85, OUTSIDE_TABLE[1]: 85}

# The values that the three refutation certificates assume, by the names of the graphs,
# with the numbers of their equations, homology entries, classes and covers.
REFUTATIONS = {
    "refutation-g13-face.json": ({"13": 1}, (6, 0, 98, 106)),
    "refutation-column-c.json": ({"13": 0, "12": 0}, (2, 4, 46, 35)),
    "refutation-column-c-star.json": ({"125": 1, "245": 1}, (2, 9, 46, 32)),
}

# The equations of the three refutation certificates, each as (order of its group, state),
# and the orders of the groups of their homology entries.
REFUTATION_EQUATIONS = {
    "refutation-g13-face.json": ([(8, "root"), (10, "root"), (24, "deletion"), (100, "root"),
                                  (112, "link"), (192, "link")], []),
    "refutation-column-c.json": ([(5, "root"), (80, "root")], [5]),
    "refutation-column-c-star.json": ([(5, "root"), (80, "root")], [5]),
}

# The equations of the lemmas, as printed: (coefficients by name, right-hand side).
LEMMAS = {
    "T24, first part": ({"5": 1}, 1),
    "T24, second part": ({"1234": 1}, 0),
    "T1": ({"1": 2, "2": 2, "12": -2, "13": -1, "14": -2, "15": -2, "24": -1, "25": -2,
            "123": 2, "124": 2, "125": 2, "135": 1, "145": 2, "245": 1, "1235": -2,
            "1245": -2}, 0),
    "T4": ({"2": 2, "13": 1, "24": -1, "25": -2, "123": -2, "135": -1, "245": 1,
            "1235": 2}, 0),
    "T6": ({"2": 2, "24": -1, "135": 1, "1235": -2}, 1),
    "T8": ({"14": 1, "145": -1}, 0),
    "T18": ({"24": 1, "135": 1}, 1),
}

# Lemma T4 with the Petersen graph and its complement in place of G_{2,5} and G_{1,2,3}.
T4_CORRECTED = ({"2": 2, "13": 1, "24": -1, "P": -2, "Pbar": -2, "135": -1, "245": 1,
                 "1235": 2}, 0)

# The generators of the group of Lemma T4 as printed, in cycle notation on 1, ..., 10.
T4_GENERATORS = [[(1, 3, 5, 7, 9), (2, 4, 6, 8, 10)], [(1, 2, 9, 8), (3, 6, 7, 4), (5, 10)]]


def permutation_of_cycles(cycles):
    """The permutation of 0, ..., 9 for cycles written on 1, ..., 10."""
    result = list(range(N))
    for cycle in cycles:
        for i, v in enumerate(cycle):
            result[v - 1] = cycle[(i + 1) % len(cycle)] - 1
    return tuple(result)
