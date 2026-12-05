"""Certificates for verify_small_cubic_graphs.py, and the same classification at a larger order.

Needs choosability_witnesses and paint_game compiled in this directory:
  gcc -O2 -o choosability_witnesses choosability_witnesses.c
  gcc -O2 -o paint_game paint_game.c

  python3 small_cubic_certificates.py
      writes cubic-choosability-witnesses.txt and cubic-lister-strategies.txt (about a minute).  For each
      connected cubic graph on at most 10 vertices that is 3-edge-colourable and whose line graph has a zero
      coefficient at prod x_e^2, run choosability_witnesses on the line graph; for each graph on 10 vertices
      whose line graph is not 3-paintable, record the Lister strategy that paint_game writes.  The cubic graph of
      girth 5 on 12 vertices checked by the verifier gets both kinds of certificate.
  python3 small_cubic_certificates.py --order 12
      decides the List Edge Colouring Conjecture for every connected cubic graph on 12 vertices (needs nauty's
      geng; several CPU hours).  Class 2 graphs: a nonzero coefficient with exponents at most 3.  Class 1 graphs:
      the coefficient at prod x_e^2; when it vanishes, paint_game on the line graph (edge 3-paintable implies
      3-edge-choosable), and otherwise the reduction of verify_small_cubic_graphs.py with the admissible classes
      computed by choosability_witnesses.  Nothing is written to disk."""
import os
import subprocess
import sys
import tempfile
from verify_small_cubic_graphs import (GIRTH_FIVE, GRAPHS, check_covers, coefficient, edge_colourable,
                                       four_witness, line_graph, parse)


def solver_input(E, tokens=None):
    HE = line_graph(E)
    text = "%d %d\n" % (len(E), len(HE)) + "".join("%d %d\n" % e for e in HE)
    if tokens is not None:
        text += " ".join([str(tokens)] * len(E)) + "\n"
    return text


def run(cmd, text):
    res = subprocess.run(cmd, input=text, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError("%s failed: %s" % (cmd[0], res.stderr.strip()))
    return res.stdout


def write_certificates():
    witnesses = ["# H = L(G), vertex i of H = edge i of G in graph6 order",
                 "# per graph: the listed colour classes (vertex masks of H; they contain every admissible class), then witnesses: I-mask and d_0 .. d_{m-1}"]
    strategies = ["# per graph: a winning Lister strategy on L(G) with three tokens per vertex "
                  "(format of lister-strategy.txt)"]
    for g in [g for n in GRAPHS for g in GRAPHS[n]] + [GIRTH_FIVE]:
        n, E = parse(g)
        if not edge_colourable(E, 3) or coefficient(len(E), line_graph(E), 0, [2] * len(E)):
            continue
        witnesses.append("graph " + g)
        witnesses += run(["./choosability_witnesses"], solver_input(E)).strip().split("\n")
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "strategy.txt")
            if run(["./paint_game", path], solver_input(E, 3)).startswith("not paintable") and n > 8:
                strategies.append("graph " + g)
                with open(path) as f:
                    strategies += f.read().strip().split("\n")
    with open("cubic-choosability-witnesses.txt", "w") as f:
        f.write("\n".join(witnesses) + "\n")
    with open("cubic-lister-strategies.txt", "w") as f:
        f.write("\n".join(strategies) + "\n")


def classify(order):
    res = subprocess.run(["geng", "-cq", "-d3", "-D3", str(order)], capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError("geng failed: " + res.stderr.strip())
    counts = {"class 2": 0, "nonzero coefficient": 0, "paintable": 0, "reduction": 0}
    for g in res.stdout.split():
        n, E = parse(g)
        m, HE = len(E), line_graph(E)
        if not edge_colourable(E, 3):
            four_witness(m, HE)
            counts["class 2"] += 1
            continue
        if coefficient(m, HE, 0, [2] * m):
            counts["nonzero coefficient"] += 1
            continue
        if run(["./paint_game"], solver_input(E, 3)).startswith("paintable"):
            counts["paintable"] += 1
            print("%s zero coefficient, edge 3-paintable" % g, flush=True)
            continue
        adm = [int(x) for x in run(["./choosability_witnesses"], solver_input(E)).split("\n")[0].split()[1:]]
        covers = check_covers(m, HE, adm, 3, g)
        counts["reduction"] += 1
        print("%s zero coefficient, not edge 3-paintable; %d admissible classes, %d covers, all colourable"
              % (g, len(adm), covers), flush=True)
    print("order %d: %s; every graph satisfies the List Edge Colouring Conjecture" % (order, counts), flush=True)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--order":
        classify(int(sys.argv[2]))
    elif len(sys.argv) == 1:
        write_certificates()
    else:
        sys.exit(__doc__)
