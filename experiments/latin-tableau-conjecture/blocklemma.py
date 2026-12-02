"""Constructive proof of the block lemma, as code.

Input: row blocks (lists of row indices), column blocks (lists of column
indices), the set of rectangles (I, J) that lie in the shape, and counts
n[c][(I, J)] >= 0 with
    sum_c n[c][(I,J)] = |I||J|                       for each rectangle,
    sum_J n[c][(I,J)] <= |I|                         for each colour, row block,
    sum_I n[c][(I,J)] <= |J|                         for each colour, column block.
Output: a filling T (dict cell -> colour) in which colour c occupies exactly
n[c][(I,J)] cells of rectangle (I,J) and no colour repeats in a row/column.

Step 1 (per row block I): bipartite multigraph colours -- copies of column
blocks; each copy of J gets exactly |I| edges; edge-colour with |I| colours
(the rows of I).  Step 2 (per column block J): simple bipartite graph rows --
colours; edge-colour with |J| colours (the columns of J)."""
from collections import defaultdict
from common import bipartite_edge_colouring


def build_from_counts(row_blocks, col_blocks, rects, n):
    colours = sorted(n)
    rects = set(rects)
    # validate hypotheses
    for (I, J) in rects:
        assert sum(n[c].get((I, J), 0) for c in colours) == len(row_blocks[I]) * len(col_blocks[J])
    for c in colours:
        for (I, J), v in n[c].items():
            assert v >= 0 and ((I, J) in rects or v == 0)
        for I in range(len(row_blocks)):
            assert sum(n[c].get((I, J), 0) for J in range(len(col_blocks))) <= len(row_blocks[I])
        for J in range(len(col_blocks)):
            assert sum(n[c].get((I, J), 0) for I in range(len(row_blocks))) <= len(col_blocks[J])

    # Step 1: x[(row, c, J)] in {0,1}
    x = set()
    for I, rows in enumerate(row_blocks):
        k = len(rows)
        edges = []
        filled = defaultdict(int)        # J -> edges placed so far
        for c in colours:
            for J in range(len(col_blocks)):
                for _ in range(n[c].get((I, J), 0)):
                    copy = filled[J] // k
                    filled[J] += 1
                    edges.append((('L', c), ('R', J, copy)))
        if not edges:
            continue
        col = bipartite_edge_colouring(edges, k)
        for (u, v), r in zip(edges, col):
            c, J = u[1], v[1]
            key = (rows[r], c, J)
            assert key not in x          # colour c used once per row
            x.add(key)
    # every row r in I gets each colour at most once overall
    seen = set()
    for (r, c, J) in x:
        assert (r, c) not in seen
        seen.add((r, c))

    # Step 2: assign columns inside each column block
    T = {}
    for J, cols in enumerate(col_blocks):
        m = len(cols)
        edges = [(('L', r), ('R', c)) for (r, c, JJ) in sorted(x, key=str) if JJ == J]
        if not edges:
            continue
        col = bipartite_edge_colouring(edges, m)
        for (u, v), s in zip(edges, col):
            cell = (u[1], cols[s])
            assert cell not in T
            T[cell] = v[1]
    return T
