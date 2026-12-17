# Two-edge augmentation screen for four published unit graphs

The [two-exceptional-edge criterion](two-exceptional-edges.md)
suggests looking for a unit graph that needs seven colours
after two additional inequalities. We rule out **every**
two-edge augmentation of the four listed unit graphs from
[Heule's CNP-SAT archive](https://github.com/marijnheule/CNP-SAT)
with 510, 517, 529 and 553 vertices. This is a finite negative
screen, not a theorem about larger graphs, unions of copies,
or the full plane. It concerns forced equality of at least one
of two pairs under a six-colouring; the earlier
[Zeta42 census](https://github.com/keithadler/zeta42/blob/main/note.md)
principally tests forced inequality of single pairs under
five-colourings, a different predicate.

If a graph has a five-colouring, two added edges sharing an
endpoint are handled by recolouring that endpoint with a
sixth colour. If the endpoints are disjoint and there is
any missing cross edge between their endpoint pairs, recolour
that cross pair with the sixth colour. Thus a possible
obstruction must add both diagonals of an induced four-cycle.
In a unit-distance embedding its four unit cross edges
form a rhombus. This elementary combinatorial reduction
does not require a test of the diagonal lengths.

The four inputs have respectively 3183, 3385, 3593 and 3526
such induced cycles. The companion program checks a five-colouring
of each graph, then gives ordinary six-colourings whose unions
of covered cycles include every cycle. Coverage means that
both opposite vertex pairs get different colours in the
same checked colouring. The numbers of six-colour witnesses
are respectively 9, 9, 10 and 8. A seeded local search only
proposes each assignment: every edge and every required
augmentation is then tested as a discrete certificate.
The proof does not treat a failed search as an impossibility.

We also check that no actual unit edge of the supplied
coordinates was omitted. All coordinates are rational
expressions in \(\sqrt3,\sqrt5,\sqrt{11}\); reduce them
in the prime field with \(p=2000029\), with these radicals
sent to \(672750,79888,38523\), respectively. The program
checks the prime, square roots and all denominators involved.
Evaluation is a homomorphism on the localization of the
radical ring used in the input, so any actual squared
distance one must have residue one. The residue-one pairs
are exactly the published edges in all four files. For this
negative screen there is no need to infer actual equality
from equality of residues: containing every actual edge
is the direction used to certify the six-colourings.

Reproduce after obtaining the public archive:

    node drafts/probabilistic-hadwiger-nelson/verify-two-edge-screen.cjs /path/to/CNP-SAT

The verifier pins the eight source blob hashes and needs
no network, SAT solver, or floating-point geometry.
