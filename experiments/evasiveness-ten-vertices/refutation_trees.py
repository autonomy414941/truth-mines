"""Refutation trees for systems of conditions on 0/1 values (standard library only).

The conditions and the trees have the form of TruthMines/EvasivenessTenVertices/
Refutation.lean. A term is a pair (coefficient, variable).

    ("le", a, b)              x_a <= x_b
    ("eq", k, terms)          the weighted sum of the terms is k
    ("mod", q, k, terms)      the weighted sum of the terms is k modulo q

    ("leaf", i)               condition i is violated
    ("chain", steps, tree)    steps (c, b, i): condition i is violated unless x_c = b
    ("node", c, tree1, tree0) the cases x_c = 1 and x_c = 0

Builder.build() makes a tree for a partial assignment that the conditions refute, and
sequence() a list of trees that prove values one after the other. check() and
check_sequence() are the tests of the Lean file, in Python.
"""
import sys


def bounds(terms, sigma):
    """The least and the greatest value of the weighted sum under sigma."""
    low = high = 0
    for coefficient, variable in terms:
        value = sigma.get(variable)
        if value is None:
            if coefficient < 0:
                low += coefficient
            else:
                high += coefficient
        elif value:
            low += coefficient
            high += coefficient
    return low, high


def violated(condition, sigma):
    kind = condition[0]
    if kind == "le":
        return sigma.get(condition[1]) == 1 and sigma.get(condition[2]) == 0
    if kind == "eq":
        low, high = bounds(condition[2], sigma)
        return condition[1] < low or high < condition[1]
    _, q, k, terms = condition
    low, high = bounds(terms, sigma)
    return low == high and (low - k) % q != 0


def satisfied(condition, values):
    """Whether the condition holds for the values (variables without a value count as 0)."""
    kind = condition[0]
    if kind == "le":
        return values.get(condition[1], 0) <= values.get(condition[2], 0)
    total = sum(coefficient * values.get(variable, 0) for coefficient, variable in condition[-1])
    if kind == "eq":
        return total == condition[1]
    return (total - condition[2]) % condition[1] == 0


def variables_of(condition):
    if condition[0] == "le":
        return [condition[1], condition[2]]
    return [variable for coefficient, variable in condition[-1] if coefficient]


def forced_by(condition, sigma):
    """A pair (variable, value) that the condition forces under sigma, or None."""
    kind = condition[0]
    if kind == "le":
        _, a, b = condition
        if sigma.get(a) == 1 and b not in sigma:
            return b, 1
        if sigma.get(b) == 0 and a not in sigma:
            return a, 0
        return None
    terms = condition[-1]
    if kind == "eq":
        k = condition[1]
        low, high = bounds(terms, sigma)
        for coefficient, variable in terms:
            if variable in sigma or not coefficient:
                continue
            # With x = 1 the least value rises by a positive coefficient and the greatest
            # value falls by a negative one; with x = 0 it is the other way round.
            if coefficient > 0:
                if k < low + coefficient:
                    return variable, 0
                if high - coefficient < k:
                    return variable, 1
            else:
                if high + coefficient < k:
                    return variable, 0
                if k < low - coefficient:
                    return variable, 1
        return None
    free = [(c, v) for c, v in terms if c and v not in sigma]
    if len(free) != 1:
        return None
    variable = free[0][1]
    for value in (0, 1):
        sigma[variable] = 1 - value
        fails = violated(condition, sigma)
        del sigma[variable]
        if fails:
            return variable, value
    return None


class Builder:
    """Builds refutation trees from the conditions with the numbers in active."""

    def __init__(self, conditions, active=None):
        self.conditions = conditions
        self.active = list(range(len(conditions))) if active is None else list(active)
        self.occurs = {}
        for index in self.active:
            for variable in set(variables_of(conditions[index])):
                self.occurs.setdefault(variable, []).append(index)
        self.sums = [index for index in self.active if conditions[index][0] != "le"]

    def propagate(self, sigma, pending):
        """Adds to sigma the values that single conditions force, starting with the
        conditions in pending. Returns (steps, number of a violated condition or None)."""
        steps = []
        waiting = set(pending)
        while pending:
            index = pending.pop()
            waiting.discard(index)
            condition = self.conditions[index]
            if violated(condition, sigma):
                return steps, index
            found = forced_by(condition, sigma)
            if found is not None:
                variable, value = found
                steps.append((variable, value, index))
                sigma[variable] = value
                for other in self.occurs.get(variable, []):
                    if other not in waiting:
                        waiting.add(other)
                        pending.append(other)
        return steps, None

    def build(self, sigma, pending=None):
        """A tree that refutes sigma; ValueError when the conditions do not refute it.
        pending: the conditions to look at first (all of them when it is not given)."""
        sigma = dict(sigma)
        steps, conflict = self.propagate(
            sigma, list(self.active) if pending is None else list(pending))
        if conflict is not None:
            return ("chain", steps, ("leaf", conflict)) if steps else ("leaf", conflict)
        best, fewest = None, None
        for index in self.sums:
            free = [v for v in variables_of(self.conditions[index]) if v not in sigma]
            if free and (fewest is None or len(free) < fewest):
                best, fewest = free[0], len(free)
        if best is None:
            rest = sorted(v for v in self.occurs if v not in sigma)
            if not rest:
                raise ValueError("the conditions do not refute the assignment")
            best = rest[0]
        with_one = self.build({**sigma, best: 1}, self.occurs[best])
        with_zero = self.build({**sigma, best: 0}, self.occurs[best])
        tree = ("node", best, with_one, with_zero)
        return ("chain", steps, tree) if steps else tree


def sequence(conditions, targets):
    """Entries (variable, value, tree) that prove the targets (variable, value) one after
    the other: every tree refutes the other value of its variable under the values of the
    entries before it. Values that single conditions force become entries of their own."""
    builder = Builder(conditions)
    sigma, entries = {}, []
    pending = list(builder.active)
    todo = list(targets)
    while True:
        steps, conflict = builder.propagate(sigma, pending)
        if conflict is not None:
            raise ValueError("the conditions have no solution")
        entries += [(variable, value, ("leaf", index)) for variable, value, index in steps]
        while todo and todo[0][0] in sigma:
            if sigma[todo[0][0]] != todo[0][1]:
                raise ValueError("the conditions force the other value of a target")
            todo.pop(0)
        if not todo:
            return entries
        variable, value = todo.pop(0)
        tree, _ = prune(conditions, builder.build({**sigma, variable: 1 - value},
                                                  builder.occurs.get(variable, [])))
        entries.append((variable, value, tree))
        sigma[variable] = value
        pending = list(builder.occurs.get(variable, []))


def check_sequence(conditions, entries):
    """The test `checkAll` of the Lean file."""
    sigma = {}
    for variable, value, tree in entries:
        if not check(conditions, {**sigma, variable: 1 - value}, tree):
            return False
        sigma[variable] = value
    return True


def used_conditions(tree):
    """The numbers of the conditions that a tree names."""
    if tree[0] == "leaf":
        return {tree[1]}
    if tree[0] == "chain":
        return {index for _, _, index in tree[1]} | used_conditions(tree[2])
    return used_conditions(tree[2]) | used_conditions(tree[3])


def renumbered(tree, number):
    """The tree with condition i renamed to number[i]."""
    if tree[0] == "leaf":
        return ("leaf", number[tree[1]])
    if tree[0] == "chain":
        return ("chain", [(c, b, number[i]) for c, b, i in tree[1]],
                renumbered(tree[2], number))
    return ("node", tree[1], renumbered(tree[2], number), renumbered(tree[3], number))


def prune(conditions, tree):
    """(tree without the steps that nothing below uses, variables whose values the tree
    reads from outside)."""
    kind = tree[0]
    if kind == "leaf":
        return tree, set(variables_of(conditions[tree[1]]))
    if kind == "node":
        _, variable, with_one, with_zero = tree
        one, need_one = prune(conditions, with_one)
        zero, need_zero = prune(conditions, with_zero)
        return ("node", variable, one, zero), (need_one | need_zero) - {variable}
    below, needed = prune(conditions, tree[2])
    kept = []
    for variable, value, index in reversed(tree[1]):
        if variable in needed:
            kept.append((variable, value, index))
            needed = (needed - {variable}) | (set(variables_of(conditions[index])) - {variable})
    if not kept:
        return below, needed
    return ("chain", kept[::-1], below), needed


def check(conditions, sigma, tree):
    """The test of the Lean file: True when the tree refutes the assignment."""
    kind = tree[0]
    if kind == "leaf":
        return 0 <= tree[1] < len(conditions) and violated(conditions[tree[1]], sigma)
    if kind == "chain":
        sigma = dict(sigma)
        for variable, value, index in tree[1]:
            if not 0 <= index < len(conditions):
                return False
            sigma[variable] = 1 - value
            fails = violated(conditions[index], sigma)
            sigma[variable] = value
            if not fails:
                return False
        return check(conditions, sigma, tree[2])
    _, variable, with_one, with_zero = tree
    return (check(conditions, {**sigma, variable: 1}, with_one)
            and check(conditions, {**sigma, variable: 0}, with_zero))


def size(tree):
    """(leaves, steps) of a tree."""
    if tree[0] == "leaf":
        return 1, 0
    if tree[0] == "chain":
        leaves, steps = size(tree[2])
        return leaves, steps + len(tree[1])
    a, b = size(tree[2]), size(tree[3])
    return a[0] + b[0], a[1] + b[1]


sys.setrecursionlimit(10000)
