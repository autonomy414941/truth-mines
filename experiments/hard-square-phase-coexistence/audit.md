# Independent checks

The proof in [README.md](README.md) combines a geometric inequality and a
finite weighted-word bound. The published upper endpoint for the
ordinary hard-square model was 5.3506. The certificate gives coexistence
on the closed half-line beginning at 4.745. It compares contour weights
separately at every activity.

## Geometry and the shift

Claude Opus 5.5 derived the contour checks from the BCGRT square rule and
a description of the proposed witness charge, without the primary code.
Its [witness checker](independent/witnesses.py) constructed 1,501 contours
in 1,002 configurations, comprising 4,426 concave corners and 3,768 distinct
witnesses. It encountered 58 isolated opposite pairs and 70 triple
witnesses. All charges obeyed the bound. Replacing the free diamond by
a coordinate square produced 180 failures on the boundary negative control.

~~~sh
python3 -B independent/witnesses.py --n-random 1000 --seed 19019
python3 -B independent/witnesses.py --domain box --n-random 100 --seed 19019
~~~

Two separate audits identified the same flaw in an earlier manuscript
that invoked BCGRT Lemma 3.7. An occupied even site in a finite hole can
shift onto an odd neighbor of the fixed observation window. The proof
now moves the observation window as well, and compares its four translates
under a hypothesized unique Gibbs measure. Independent tests found all
four translated-window inclusions in each of 600 configurations. The
primary [controls](controls.py) include three configurations in which all
four fixed windows fail while all four translated windows succeed.

## Exclusion of signed patterns

A second clean-room construction by Claude Opus 5.5 encoded the finite
window in Boolean variables for even occupation, odd unblocked stars,
star membership, membership in the chosen component, and membership in
the infinite exterior. It imposed local implications and added separating
clauses when a proposed component could not reach the boundary. The
model excluded each catalogue word. The [strict replay](independent/check_patterns.py)
drops the optional implication about the opposite odd vertex at an
exterior corner, disables the optional planarity test, and independently
checks each learned clause by reverse unit propagation through the empty
clause. It obtains 2,582 Boolean refutations, 2,582 tangent-inconsistent
placements and five feasible negative-control words. The analytical
justification for the separating clauses is that an interior path must
reach the large square and an exterior path must reach infinity.

~~~sh
python3 -B independent/check_patterns.py corners.txt --jobs 4
~~~

## Weighted count

The primary recurrence rounds upward at every iteration. Its 75,206,591
reachable states give a minimum strict decrease of 31,084 from iteration
80 to 96. The exact rounding margins at the endpoint are
$r^2-\lambda/(1+\lambda)=228989/11490000000000$ and
$1+\lambda-s^4=349057000935039/6250000000000000000$.

The clean-room [spectral verifier](independent/taxi_cert.cpp) starts with
an empty turn history. At the first turn it admits either sign, omits the
initial charge and allows the discount for a preceding gap of two. This
overestimates any actual initial weight. Thereafter it uses the two
actual successive gaps. It finds strongly connected components of the
resulting finite automaton. In each component containing a cycle it
rounds a candidate vector to positive integers and tests every row of
$Av<\sigma v$ by checked integer arithmetic. These component matrices
are the diagonal blocks of a block triangular form of $A$. The search
for the vector uses floating point; acceptance depends only on the
integer inequalities. This is a different certificate from the primary
block contraction.

~~~sh
c++ -O3 -std=c++17 -fopenmp independent/taxi_cert.cpp -o independent-count
./independent-count --L 48 --signed corners.txt --lambda 949/200 \
  --r-rule linear --r 8259356161/10000000000 --h 90881/100000 \
  --s 77409/50000 --iters 230 --tol 1e-7
~~~

Both implementations use a full charge of $(90881/100000)^2$ and
a half charge of $90881/100000$. In the independent command these
multipliers are called `r` and `h`. During the replay we caught a
reversal of the concave/convex convention in the independent code.
The corrected replay charges only concave turns.

As a spectral negative control, at loop cutoff 16, the same catalogue
and $\sigma=3/2$ yield 15,258 violations in the 15,258-state component.
The primary controls also reject the adjacent inadmissible rational
roundings at the theorem endpoint and find 813 contours on which
charging every concave corner in full would overcount witnesses.

The signed replay explores 101,339,529 reachable states. Of its
54,038,034 strongly connected components, two contain a cycle. They
have 47,301,496 states and one state, respectively. The remaining
singleton blocks are zero. Every tested integer row has strictly
positive slack. At the stated parameters the minimum integer slack in
the larger component is 95,053,154,833,000,000,000,000,000.

## Manuscript audit

In separate read-only sessions, Claude Opus 5.5 audited the
translated-window proof, witness sharing, geometric exclusions, turn
orientation, the finite matrix criterion and the pointwise half-line
argument. The final endpoint review accepted the mathematics subject
to reproducing the catalogue count and the primary strict decrease.
Both outputs were reproduced. The text includes the reflection fixing
the Manhattan convention and identifies the filled component with
the vertex interior of the contour. The bibliographic and independent
check reports accompany the manuscript.
