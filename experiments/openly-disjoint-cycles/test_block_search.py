"""Tests for the SAT instances of block_search.py."""
import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import block_search
import two_sided_digraphs as family


def family_block(b, l):
    """The two partner sides 0 and 1 of stage 0 of D(b, l), numbered as block_search expects.

    Returns the parameters, the block (inner vertex -> set of out-neighbours), and for every
    inner vertex the numbers of the vertices of family.separator.
    """
    par = family.parameters(b, l)
    out = family.digraph(par)
    inner = [v for q in (0, 1) for v in
             [("K", 0, q, h) for h in range(par.k)] + [("L", 0, q, i) for i in range(1, l + 1)]]
    joints = [("O", 0, q, g) for q in (0, 1) for g in range(b)]
    number = {v: n for n, v in enumerate(inner + joints)}
    block = {number[u]: {number[w] for w in out[u] if w in number} for u in inner}
    separators = {number[u]: {number[w] for w in family.separator(par, u)} for u in inner}
    return par, block, separators


def reached_set(test, v, separator):
    seen = set()
    stack = [w for w in test[v] if w not in separator]
    while stack:
        u = stack.pop()
        if u not in seen:
            seen.add(u)
            stack.extend(w for w in test[u] if w not in separator and w not in seen)
    return seen


def satisfied_after_propagation(cnf, fixed):
    """Fix some variables, propagate units, set the rest to false; True when all clauses hold."""
    value = dict(fixed)
    changed = True
    while changed:
        changed = False
        for clause in cnf.clauses:
            if any(value.get(abs(lit)) == (lit > 0) for lit in clause):
                continue
            open_literals = [lit for lit in clause if abs(lit) not in value]
            if not open_literals:
                return False
            if len(open_literals) == 1:
                value[abs(open_literals[0])] = open_literals[0] > 0
                changed = True
    return all(any(value.get(abs(lit), False) == (lit > 0) for lit in clause)
               for clause in cnf.clauses)


def assignment(par, block, separators, variables, sets_of):
    """The values of the arc, deficient, chosen and reached variables for a block."""
    m = len(block)
    beta = 2 * par.b
    test = block_search.test_digraph(block, m, par.r, beta)
    in_degree = dict.fromkeys(range(m), 0)
    for u in block:
        for w in block[u]:
            if w < m:
                in_degree[w] += 1
    fixed = {}
    for u in range(m):
        fixed[variables.deficient[u]] = in_degree[u] < par.r
        for w in range(m + beta):
            if variables.arc[u][w]:
                fixed[variables.arc[u][w]] = w in block[u]
    for v in variables.chosen:
        separator = sets_of(v)
        reached = reached_set(test, v, separator)
        for u in variables.chosen[v]:
            fixed[variables.chosen[v][u]] = u in separator
            fixed[variables.reached[v][u]] = u in reached
    return fixed


class EncodingTest(unittest.TestCase):
    def test_accepts_the_block_of_the_degree_six_digraph(self):
        par, block, separators = family_block(1, 3)
        cnf, variables = block_search.build(len(block), par.r, 2 * par.b)
        fixed = assignment(par, block, separators, variables, separators.__getitem__)
        self.assertTrue(satisfied_after_propagation(cnf, fixed))

    def test_accepts_the_block_of_the_degree_six_digraph_with_the_symmetry(self):
        par, block, separators = family_block(1, 3)
        cnf, variables = block_search.build(len(block), par.r, 2 * par.b, sym=True)
        fixed = assignment(par, block, separators, variables, separators.__getitem__)
        self.assertTrue(satisfied_after_propagation(cnf, fixed))

    def test_accepts_the_block_of_the_degree_ten_digraph_with_target_eight(self):
        par, block, separators = family_block(1, 4)
        cnf, variables = block_search.build(len(block), par.r, 2 * par.b, sym=True, target=8)
        fixed = assignment(par, block, separators, variables, separators.__getitem__)
        self.assertTrue(satisfied_after_propagation(cnf, fixed))

    def test_rejects_sets_that_are_too_large(self):
        par, block, separators = family_block(1, 3)
        cnf, variables = block_search.build(len(block), par.r, 2 * par.b, target=4)
        fixed = assignment(par, block, separators, variables, separators.__getitem__)
        self.assertFalse(satisfied_after_propagation(cnf, fixed))

    def test_rejects_sets_that_miss_a_cycle(self):
        par, block, separators = family_block(1, 3)
        cnf, variables = block_search.build(len(block), par.r, 2 * par.b)
        fixed = assignment(par, block, separators, variables, lambda v: set())
        self.assertFalse(satisfied_after_propagation(cnf, fixed))

    def test_rejects_a_block_with_a_missing_arc(self):
        par, block, separators = family_block(1, 3)
        block[0] = set(sorted(block[0])[1:])
        cnf, variables = block_search.build(len(block), par.r, 2 * par.b)
        fixed = assignment(par, block, separators, variables, separators.__getitem__)
        self.assertFalse(satisfied_after_propagation(cnf, fixed))


class HelpersTest(unittest.TestCase):
    def test_maps_inner_vertices_to_the_other_half(self):
        self.assertEqual([block_search.image(6, 3, u) for u in range(6)], [3, 4, 5, 0, 1, 2])

    def test_swaps_joints_in_pairs_and_fixes_the_odd_one(self):
        self.assertEqual([block_search.image(6, 3, u) for u in (6, 7, 8)], [7, 6, 8])

    def test_refuses_the_symmetry_for_an_odd_number_of_inner_vertices(self):
        with self.assertRaises(ValueError):
            block_search.build(7, 4, 1, sym=True)

    def test_reads_the_true_variables_of_a_solver_output(self):
        text = "c comment\ns SATISFIABLE\nv 1 -2 3\nv -4 5 0\n"
        self.assertEqual(block_search.true_variables(text), {1, 3, 5})

    def test_refuses_a_solver_output_that_reports_no_assignment(self):
        with self.assertRaises(ValueError):
            block_search.true_variables("s UNSATISFIABLE\n")

    def test_refuses_a_solver_output_without_values(self):
        with self.assertRaises(ValueError):
            block_search.true_variables("s SATISFIABLE\n")

    def test_adds_arcs_from_joints_to_deficient_vertices(self):
        block = {0: {1, 2}, 1: {0, 2}}
        test = block_search.test_digraph(block, 2, 2, 1)
        self.assertEqual(test[2], {0, 1})

    def test_writes_the_header_with_the_numbers_of_variables_and_clauses(self):
        cnf, _ = block_search.build(4, 2, 1)
        self.assertEqual(block_search.dimacs(cnf).splitlines()[0],
                         f"p cnf {cnf.count} {len(cnf.clauses)}")


if __name__ == "__main__":
    unittest.main()
