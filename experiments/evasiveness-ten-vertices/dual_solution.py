"""The Alexander dual of a solution: a graph is a face of the dual exactly when its
complement is no face.

Usage: dual_solution.py DIR SOLUTION.json OUTPUT.json
"""
import itertools
import json
import os
import sys

import pynauty


def main():
    folder, source, target = sys.argv[1], sys.argv[2], sys.argv[3]
    with open(os.path.join(folder, "classes.txt")) as handle:
        n, count = map(int, handle.readline().split())
        masks = [int(line) for line in handle if line.strip()]
    pairs = list(itertools.combinations(range(n), 2))

    def key_of(mask):
        adjacency = {v: [] for v in range(n)}
        for i, (a, b) in enumerate(pairs):
            if mask >> i & 1:
                adjacency[a].append(b)
        return pynauty.certificate(pynauty.Graph(n, adjacency_dict=adjacency))

    ident = {key_of(mask): c for c, mask in enumerate(masks)}
    full = (1 << len(pairs)) - 1
    x = json.load(open(source))["x"]
    dual = []
    for mask in masks:
        other = ident.get(key_of(full ^ mask))
        if other is None:
            raise ValueError("the classes are not closed under complements")
        dual.append(1 - x[other])
    with open(target, "w") as handle:
        json.dump({"x": dual}, handle)
    print(f"classes {count}, faces {sum(x)}, faces of the dual {sum(dual)}")


if __name__ == "__main__":
    main()
