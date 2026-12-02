"""Check individual selected-path probability bounds on all bond states of a unit cube."""
from collections import defaultdict, deque
from fractions import Fraction

from verify import coefficients, signature

# Bit i toggles coordinate i. The cube has twelve undirected edges.
VERTICES = range(8)
EDGES = [(v, v ^ (1 << i)) for v in VERTICES for i in range(3) if not v & (1 << i)]
ENCODE = [sum(unit for i, unit in enumerate((1, 64, 4096)) if v & (1 << i)) for v in VERTICES]
P = Fraction(1, 4)


def selected_paths():
    """Sum the exact lexicographic selection probabilities, conditional on each graph."""
    mass = defaultdict(int)
    for mask in range(1 << len(EDGES)):
        graph = [[] for _ in VERTICES]
        open_count = 0
        for i, (v, w) in enumerate(EDGES):
            if mask & (1 << i):
                graph[v].append(w)
                graph[w].append(v)
                open_count += 1
        graph_weight = 3 ** (len(EDGES) - open_count)
        for target in range(1, 8):
            distance = {target: 0}
            queue = deque([target])
            while queue:
                v = queue.popleft()
                for w in graph[v]:
                    if w not in distance:
                        distance[w] = distance[v] + 1
                        queue.append(w)
            if 0 not in distance:
                continue
            # Each step toward the target chooses uniformly among 1, 2 or 3
            # neighbors. A simple cube path takes at most seven such steps.
            stack = [((0,), 6 ** 7)]
            while stack:
                path, probability = stack.pop()
                v = path[-1]
                if v == target:
                    mass[path] += graph_weight * probability
                    continue
                choices = [w for w in graph[v] if distance[w] == distance[v] - 1]
                quotient, remainder = divmod(probability, len(choices))
                if remainder:
                    raise ArithmeticError("priority denominator too small")
                stack.extend((path + (w,), quotient) for w in choices)
    denominator = 4 ** len(EDGES) * 6 ** 7
    return {path: Fraction(value, denominator) for path, value in mass.items()}


def main():
    exact = selected_paths()
    if exact[(0, 1)] != P or exact[(0, 1, 3)] != P ** 2 * (1 - P ** 2 / 2):
        raise ArithmeticError("direct edge or square tie has incorrect probability")
    checked = 0
    for path, probability in exact.items():
        points = [ENCODE[v] for v in path]
        for lookback in (2, 3, 5, 11):
            bound = P
            for t in range(1, len(points) - 1):
                pattern = signature(points[max(0, t - lookback):t + 2])
                scale, (weight,) = coefficients([pattern], P)
                bound *= Fraction(weight, scale)
            if probability > bound:
                raise ArithmeticError(f"path {path}, lookback {lookback}: {probability} > {bound}")
            checked += 1
    print(f"Passed {checked} path bounds on all 4096 bond configurations")


if __name__ == "__main__":
    main()
