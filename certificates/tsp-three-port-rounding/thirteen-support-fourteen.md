# Complete real thirteen-slot rounding through fourteen residual edges

Consider thirteen slots, with three ports and five prescribed pairs.
This certificate covers every admissible real local point with at
most fourteen positive residual coordinates. The theorem remains
restricted to this block family. Unit-containing points contract
to eleven slots or fewer by the unit-chain reduction. Half-integral
points and the real residual two-factor region are independently
covered. A unit-free residual point has positive support of
minimum degree two and therefore at least thirteen edges.
It remains to treat its non-half-integral fourteen-edge extremes.

The support has total degree surplus two above degree two.
Suppress degree-two paths, retaining separate pure-cycle
components. At most two branch vertices remain. Loops require
odd path length and at least two internal vertices; among parallel
threads at most one can have length one. Complete branch kernel
and path-length generation gives 97 presentations. A positive
degree-one solution exists exactly when every arc in the
bipartite double-cover support lies in some perfect matching.
The exact alternating-reachability filter leaves 68 distinct
labeled presentations before quotienting by uncolored support
isomorphism, and 60 uncolored supports. In the degree-one affine
space the dimension is 14-13 plus the number of bipartite
components. A positive degree-one solution forces every bipartite
component to be balanced and even-sized; each has at least four
vertices. Thirteen vertices therefore permit at most two such
components, so the dimension is at most three.

For each support, rationally intersect every possible
independent set of active equations arising from unions of
two, three, four or five prescribed pairs. Before the pairs
are labeled this is done by considering all slot subsets of the
corresponding sizes. Eliminate nonpositive and half-integral
weights, then recursively assign disjoint nonedges as prescribed
pairs. Check each union inequality as soon as it is formed and
check exact active rank at completion. These are the only
required inequalities after degree equations and singleton
pair cuts. The result has 248,048 normalized presentations
and 87,404 distinct weighted orbits, representing
2,003,425,920 fixed-port/fixed-pair labeled points.
Denominators 4,6,8,10 occur in 67,229,17,943,1,960,272 orbits
respectively.

The universal pair-refinement test resolves 53,443 orbits by
at least one tight two-pair contraction, leaving at most
eleven slots. More explicitly the minimum number of retained
pair clusters after a sequence of universal merges is 1,2,3,4,5
in respectively 2,673,9,841,15,257,25,672,33,961 orbits.
The actual proof needs only whether a first merge is available;
multi-merge counts give additional hierarchy diagnostics.
Each of the last 33,961 orbits has a recorded rational robust law
verified for all ports, unit charges, and edge loads. In total,
the certificate covers every real point on each support with no
more than fourteen edges by convexity on the corresponding
support face. The next unit-free non-half-integral unresolved
supports have fifteen, sixteen or seventeen positive edges.

## Reproducing the compact files

The standard verifier reads two XZ streams with Python's standard
library. A catalogue record consists of 31 bytes: denominator,
stabilizer size, and minimum retained-pair count, followed by
fourteen pairs of bytes. The first byte of each pair stores the
two endpoint labels in its high and low four bits; its second byte
is the residual numerator. Orbit representatives use the stated
port-and-pair label normalization. The certificate confirms the
local inequalities for each stored point and a constructively
universal first contraction for every representative classified
as reducible. The heavy regeneration verifies the complete
catalogue keys and stabilizers by exact kernel and cut enumeration.

For each irreducible catalogue record the second stream holds
positive integer common scale k and number of states as unsigned
base-128 varints. Each state consists of one little-endian 32-bit
integer (fourteen successive 2-bit residual multiplicities in
catalogue order) and a positive weight varint. The high four bits
of the state code are zero. Even-port mode and prescribed-unit
multiplicities are not stored: the verifier reconstructs them
from residual parities and the requirement that prescribed units
are taken once at odd parity and twice at even parity.
Connectivity is checked after contracting those obligatory units,
an equivalent exact test. The two independent budgets are
per-mode mass k and per-edge expected multiplicity at most
4 times its residual or unit weight divided by 3. No optimization
package is needed for replay. Truncating the last law is rejected.
