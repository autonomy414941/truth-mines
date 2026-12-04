"""Write the Lean certificate of D(b, l): neighbour sets and a separator for every vertex.

The output is a complete Lean file for `TruthMines/OpenlyDisjointCycles/`. Vertices are numbered
in the order of `two_sided_digraphs.vertices`. Every set of vertices is written as a bit mask:
bit n is set when vertex number n belongs to the set. The file has one row per vertex v with
its number and four masks: the out-neighbours of v, its in-neighbours, the set W of v and the
vertices that v reaches without passing through separator(v), and separator(v) itself.

Usage: write_lean_certificate.py B L NAME > NAME.lean   (NAME is the Lean constant)
"""
import sys

import openly_disjoint_cycles as odc
import two_sided_digraphs as family


def closed_set(out, v, separator):
    """v together with everything reachable from v outside the separator."""
    seen = {v}
    stack = [v]
    while stack:
        u = stack.pop()
        for w in out[u]:
            if w not in separator and w not in seen:
                seen.add(w)
                stack.append(w)
    return seen


def certificate(b, l):
    """The four lists of bit masks of the certificate, one mask per vertex."""
    par = family.parameters(b, l)
    order = family.vertices(par)
    number = {v: n for n, v in enumerate(order)}
    out = family.digraph(par)
    inn = {v: set() for v in order}
    for u in order:
        for w in out[u]:
            inn[w].add(u)

    def mask(vertex_set):
        return sum(1 << number[w] for w in vertex_set)

    rows = {"out": [], "inn": [], "closed": [], "sep": []}
    for v in order:
        separator = family.separator(par, v)
        if not odc.meets_every_cycle(out, v, separator):
            raise SystemExit(f"separator of {v} misses a cycle")
        rows["out"].append(mask(out[v]))
        rows["inn"].append(mask(inn[v]))
        rows["closed"].append(mask(closed_set(out, v, separator)))
        rows["sep"].append(mask(separator))
    return par, rows


def lean_rows(rows):
    """The Lean list of rows, one row per line, with hexadecimal masks."""
    lines = []
    for position in range(len(rows["out"])):
        fields = ", ".join(f"0x{rows[key][position]:x}" for key in ("out", "inn", "closed", "sep"))
        lines.append(f"    ⟨{position}, {fields}⟩" + ("," if position + 1 < len(rows["out"]) else "]"))
    return "[\n" + "\n".join(lines)


def lean_file(b, l, name):
    par, rows = certificate(b, l)
    return f"""import TruthMines.OpenlyDisjointCycles.Certificate

/-!
# The digraph `D({b}, {l})`

The certificate of the digraph `D({b}, {l})` of `experiments/openly-disjoint-cycles/README.md`:
{par.vertices} vertices, degree {par.r}, and for every vertex a separator of at most {par.bound} vertices.
Each row lists, for one vertex, its number and, as bit masks, its out-neighbours, its
in-neighbours, the set `W` and the set `S`. The kernel evaluates `Certificate.check` in `{name}_valid`.

This file is written by
`experiments/openly-disjoint-cycles/write_lean_certificate.py {b} {l} {name}`.
-/

namespace TruthMines.OpenlyDisjointCycles

/-- The neighbour sets of `D({b}, {l})` and a separator for each of its {par.vertices} vertices. -/
def {name} : Certificate where
  n := {par.vertices}
  r := {par.r}
  t := {par.bound}
  rows := {lean_rows(rows)}

/-- The rows of `{name}` satisfy `Certificate.Valid`. -/
theorem {name}_valid : {name}.Valid := Certificate.valid_of_check (by decide +kernel)

end TruthMines.OpenlyDisjointCycles
"""


def main():
    if len(sys.argv) != 4:
        raise SystemExit(__doc__)
    sys.stdout.write(lean_file(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]))


if __name__ == "__main__":
    main()
