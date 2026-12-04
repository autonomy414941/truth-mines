# Connected realization spaces of rank-3 oriented matroids on at most 11 elements in low dimension

`experiments/smallest-disconnected-realization-space` found rank-3 oriented matroids on 12 elements whose
realization spaces are disconnected. Tsukamoto writes that every oriented matroid on fewer than 9 elements has a
contractible realization space, so the smallest number of elements with a disconnected realization space lies
between 9 and 12. The earlier search decided the constructions with one parameter. For two or more parameters it
only looked for one kind of certificate, so it left open whether some oriented matroid on 9, 10 or 11 elements has
a disconnected realization space. This experiment settles that question for two whole classes of matroids on at
most 11 elements. Every decision is exact.

## Result

Let M be a simple rank-3 matroid on at most 11 elements, and χ an oriented matroid with underlying matroid M. As in
Tsukamoto's Definition 1.2 and the earlier experiment, the realization space of χ is
R(χ) = {X ∈ R^(3×n) : χ_X = ±χ} / GL(3, R). The realization space of M is the set of point configurations whose
collinear triples are exactly the dependent triples of M, modulo projective maps. Its dimension is its dimension as
a real semialgebraic set.

**Theorem A.** If the realization space of M has dimension at most 1, then R(χ) is connected for every χ with
underlying matroid M.

**Theorem B.** If M has an empty 3-lines core and its realization space has dimension 2, then R(χ) is connected for
every χ with underlying matroid M. More generally, the same holds for the matroid of every construction with two
parameters on at most 11 points, in the sense of the earlier experiment.

The 12-element example of the earlier experiment has an empty 3-lines core and a realization space of dimension 2.
By Theorems A and B, it is a smallest example among the oriented matroids whose matroid has an empty 3-lines core
and a realization space of dimension at most 2. On at most 11 elements, a disconnected realization space needs a
matroid whose realization space has dimension at least 2, and if that dimension is exactly 2, a nonempty 3-lines
core.

| Matroids on at most 11 elements | Number | R(χ) connected for every χ | Dimension at least 2 | No real realization | Undecided |
| :--- | ---: | ---: | ---: | ---: | ---: |
| 3-lines cores, 7 to 11 elements | 16,397 | 8,875 | 1,464 | 6,058 | 0 |
| Cores with added points, 10 and 11 elements | 9,832 | 7,111 | 1,828 | 893 | 0 |
| Construction classes with no parameter, 5 to 11 points | 731 | 731 | | | 0 |
| Construction classes with one parameter, 5 to 11 points | 21,065 | 21,065 (earlier experiment) | | | 0 |
| Construction classes with two parameters, 5 to 11 points | 57,013 | 57,013 | | | 0 |

The rows overlap a little: a construction can have a nonempty core. Pappus's configuration, for example, is a
9-element core whose realization space has dimension 2, and also a construction class with two parameters. In all,
119,890 normalized chirotopes of matroids with a nonempty core and 4,551,638 of two-parameter classes have connected
realization spaces, counted on the stored representative of each isomorphism class.

## Setting

Every element of M lies on some set of lines, where a line is a maximal set of at least three collinear elements.
The **3-lines core** of M is the largest subset in which every element lies on at least three lines of the
restriction. It is unique, and deleting elements that lie on at most two lines, one at a time in any order, reaches
it. M is **constructible** when its core is empty.

A configuration is normalized by a frame: four elements, no three on a line, sent to e1, e2, e3 and e1 + e2 + e3.
The other elements are then placed one at a time. Each one is the meet of two lines through earlier elements (no
parameter), a point a + T·b on one such line (one parameter), or a point (T, U, 1) of the plane (two parameters).
The equations say that the triples M makes dependent have zero bracket. As the earlier README shows (section
"Constructions and their realization spaces"), every realization of χ is, after a linear map and a scaling of each
vector, the configuration at exactly one point of the parameter space, and that point and the scalars depend
continuously on the realization. So R(χ) is homeomorphic to P(χ) × (0, ∞)^(n−1), where P(χ) is the set of points
of the parameter space whose configuration has the chirotope χ up to reorientation. The code compares chirotopes
after normalizing them: it makes one bracket of each non-frame element with two frame elements positive.

A bracket that M makes zero and that does not vanish identically gives an equation. A factor of a bracket that M
makes nonzero cannot vanish on a realization, so it is removed from every equation. The realization space of M is
then the union of the **systems**: choose one remaining factor in each equation, and take the points where the
chosen factors vanish and no basis bracket vanishes. The normalized chirotope is constant on each connected
component of the realization space of M. So R(χ) is disconnected exactly when two components carry the same
chirotope.

## Which matroids

**Empty core.** Deleting elements on at most two lines until none is left, and reading the order backwards, lists
the elements so that each lies on at most two lines through two earlier elements.

*Lemma.* Let M have a real realization, an empty core and four elements in general position. Then M is the matroid
of a construction that starts from a frame, and the construction has as many parameters as the realization space
of M has dimensions.

*Proof.* Let b1, ..., bn be the backward deletion order and k the first index for which {b1, ..., bk} contains
four elements in general position. A set of at least four elements with no four in general position has all its
elements but at most one on a line. Indeed, if no three are collinear, any four are in general position. If ℓ is a
line with at least three elements of the set and q, q' are two elements off ℓ, then q, q' and two elements of ℓ
off the line qq' are in general position. So either k = 4 and the frame is b1, ..., b4, or b1, ..., b(k−1) are at
least three elements of a line ℓ and at most one element q off it. Adding bk creates four elements in general
position, so bk is off ℓ and q exists. In the second case take as frame q, bk and two elements of ℓ off the line
through q and bk. Then place the other elements of ℓ among b1, ..., b(k−1), and then b(k+1), ..., bn in their
order. An element of ℓ lies on ℓ and at most on the line q bk among the lines through two earlier elements. Each
b(j) with j > k has the same earlier elements as before. So every step is a meet, a point on a line or a point of
the plane. The last element of each line of M is placed on that line, so every dependent triple of M vanishes
identically in the construction. No other triple vanishes identically, because M is realizable and every
realization is the construction at some parameter value. The realization space of M is an open subset of the
parameter space, so its dimension is the number of parameters. ∎

The earlier enumeration forms every child of every class at each level. It identifies two constructions when
their matroids are isomorphic and they have the same number of parameters, and the matroid of a child depends only
on the realizations of the parent's matroid. So by induction every prefix of the order above is reached, and so is
M. That enumeration told classes apart by a 128-bit hash. `enumerate_classes.py` repeats it with the full canonical
key and finds the same classes (see Checks). For dimension 0 or 1 the classes have at most one parameter. A class
with no parameter has one realization per chirotope, and the earlier experiment decided all 21,065 classes with
one parameter. Theorem B covers the 57,013 classes with two parameters.

A matroid with no four elements in general position has all elements but one, q, on a line ℓ. A linear map sends
any realization to one with q = e3 and the other elements in the plane z = 0, where they are vectors
r_i (cos θ_i, sin θ_i) with r_i > 0. A reflection of that plane changes the global sign of the chirotope, so it is
enough to take the realizations with chirotope χ itself. These have prescribed signs of sin(θ_j − θ_i). Put θ_1 = 0
and each θ_i in the open interval of length π that the sign of sin θ_i prescribes. Then each θ_j − θ_i lies in an
open interval of length 2π with ends at multiples of π, and its prescribed sign picks one half of it. So every
condition is a linear inequality on the angles, the realizations form a convex set of angles times the radii and
the rotations, and R(χ) is connected, whatever its dimension.

**M is its own core.** On 7 and 8 elements the only matroids with the 3-lines property are the Fano plane and the
Möbius-Kantor configuration. On 6 or fewer elements there are none, since an element on three lines needs six
other elements. `enumerate_cores.py` lists the simple rank-3 matroids on 7, 8 and 9 elements (23, 68 and 383) and
keeps those with the 3-lines property (1, 1 and 10). On 10 and 11 elements, Corey and Luber (arXiv:2307.11915)
list all of them: 151 and 16,234. All of these are classified here, including the ones Corey and Luber found not
realizable over C. `enumerate_cores.py` finds the same 151 and 16,234 matroids up to isomorphism, so the lists do
not rest on their data.

**Nonempty core, M larger.** A realization of M restricts to a realization of its core. Adding back the deleted
elements in the backward order adds no parameter for an element on two lines, one for an element on one line and two
for an element on no line. So a realization of the core that extends to M extends in a nonempty open subset of R^p
of ways, where p is the sum of these numbers, and the realization space of M has dimension at least p. Dimension at
most 1 allows no element on no line and at most one element on one line. The core then has 9 or 10 elements, since
cores on 7 and 8 elements have no real realization. `extend_cores.py` starts from every core on 9 or 10 elements
that has a real realization. It adds meets and at most one point on a line, up to 11 elements, and keeps one matroid
per isomorphism class. For every isomorphism class it keeps a copy that used the fewest points on a line, so no
extension within the budget is lost.

## Method

### Dimension of a system

The dimension of a system over C is computed from a lex Gröbner basis. It is the size of a largest set of
variables that contains the support of no leading monomial. The real dimension is at most this number.

### Dimension 0

A system of dimension 0 is put into shape position over Q. Its radical (Seidenberg's lemma) has a lex Gröbner basis
{q(z), p_i − g_i(z)} after a linear change z = Σ c_i p_i if needed. The real roots of q are isolated by rational
intervals. The sign of every bracket at a root is decided exactly: a zero test by division by q, then interval
evaluation on refined intervals. See `rigid.py`.

### Dimension 1

An equation that is linear in some variable, with a coefficient that is not zero on the system, is solved for that
variable. The system then lives in fewer variables, as rational functions of the free ones. All points where one of
these coefficients vanishes (exceptional points) are solved separately, before the system is counted as empty or
decomposed. Their finite sets go through the dimension-0 method. A positive-dimensional set counts as empty only
when a factor that never vanishes on realizations vanishes on all of it: some power of the factor reduces to 0
modulo the Gröbner basis, or 1 lies in the ideal together with 1 − w·f (Rabinowitsch's trick), computed within 20
seconds. If an exceptional point is a realization, or the test fails or runs out of time, the matroid is retried
with another frame. A system on which a basis bracket or one of the coefficients vanishes identically has no other
realizations. What remains has one of four shapes (`curves.py`):

- **One free variable t.** The components are the open intervals between the real roots of the numerators and
  denominators of the basis brackets. The chirotope is read at a rational point of each interval.
- **A curve h = A(x)y² + B(x)y + C(x) = 0.** The x-axis is cut at the real roots of A, of the discriminant
  D = B² − 4AC, and of the resultants of h with the removed factors. Over an interval between cuts, the curve is two
  arcs y = (−B ± √D)/(2A), and their chirotopes are decided at a rational x by exact arithmetic in Q(√D). Arcs over
  neighbouring intervals are joined through the point over the cut only when that point is on the curve and no
  removed factor vanishes there. This is decided exactly at the cut, which is a real algebraic number: by the
  pseudo-remainder of the factor by h when A ≠ 0, and at the finite point y = −C/B when A = 0. Where A and B both
  vanish, the curve has no point, because h is irreducible.
- **A curve h(x, y) = 0 of higher degree in both variables.** The x-axis is cut at the real roots of the leading
  coefficient and the discriminant of h in y, and of the resultants in y of h with the removed factors. Over an
  interval between cuts the real roots in y of h are disjoint arcs, each with one chirotope, decided at a rational x
  with exact real algebraic numbers. Over a cut c, every real point of the curve has y among the real roots of N(y)
  = Res_x(m(x), h(x, y)), where m is the polynomial of c. Rational separators between those roots are proved free of
  the curve for x in an interval [xl, xr] around c by exact root counting. An arc that lies between two separators
  at xl or xr stays there and converges to the only possible curve point P between them. The arcs that converge to P
  are joined when interval evaluation proves that no removed factor vanishes at P. Otherwise they stay apart, and P
  is not recorded on its own; P lies in the closure of its arcs, so this can split a component but loses no
  chirotope. An arc between the outer separators and infinity goes to infinity. Where no arc converges to a root of
  N, a real point of the curve would be isolated, hence a singular point. So unless interval evaluation proves h
  nonzero there, the real solutions of h = h_x = h_y = 0 are computed exactly in shape position (as for dimension
  0), and one that lies there is a component of its own when no removed factor vanishes at it.
- **Vertical lines h(x) = 0.** On the line x = r the parameter is y. A removed factor g can vanish there only at a
  real root of Res_x(h, g). Such a root is dropped only when interval evaluation proves g(r, y) ≠ 0.

If a system has another shape, or one frame takes more than 600 seconds, the matroid is classified again with the
other frames in turn. The realization space does not depend on the frame, but the coordinates and the shapes of
the systems do. A time limit only sends a matroid to the next frame, so it can leave a matroid undecided but never
change a decision.

Components of different systems are never joined, and two arcs are joined only through a point proved to be a
realization. So the method may report too many components, never too few. Two systems can meet, so the number of
components in the records is an upper bound. A matroid counts as connected only when no chirotope occurs on two
components, which is then exact. Every realization lies on some system, either at an exceptional point or in the
reduced set, so none is missed.

### Dimension at least 2

A system of dimension at least 2 over C may still have real dimension at most 1. `dimension.py` looks for a
realization with a neighbourhood of dimension at least 2. If no equation is left after elimination, it tries
rational values of at least two free variables. If one equation h in at least three free variables is left, it
tries rational values of all free variables but one, and a simple real root of h in the last one, which gives a
neighbourhood of dimension at least 2 by the implicit function theorem. Each candidate point is checked against
every bracket and every elimination coefficient. Such a point shows that the realization space has dimension at
least 2. If no such point is found and the one remaining equation h is a quadratic polynomial whose homogenized
matrix is positive or negative semidefinite (all principal minors, exactly), then h ≥ 0 or h ≤ 0 everywhere. Every
real zero of h is then a minimum or a maximum, where the gradient of h vanishes. So the real points of the system,
away from exceptional points (checked as for dimension 1), are those of the system with the partial derivatives of
h added. If that system has dimension at most 1, it is classified as above; otherwise a witness is looked for in it.
A matroid with a system of dimension at least 2 that none of this decides is reported as unresolved after all
frames have been tried.

### Two parameters

For a construction with parameters x and y, P(χ) is a union of components of the complement U of the zero sets of
the factors of the brackets. `plane_cells.py` cuts the x-axis at every real root of the leading coefficients and
discriminants in y of the factors, of their pairwise resultants in y, and of the factors that do not contain y.
Over each open interval between cuts (a strip), the real roots in y of the factors are continuous functions of x
that never meet. So the cells between consecutive roots (sectors) are connected, and every component of U contains
a sector. The sign of each factor on a sector, and so its chirotope, is read off at any x of the strip. Sectors of
neighbouring strips are joined when a straight segment from one to the other avoids every curve, which interval
arithmetic (Arb) proves. Segments are tried closer and closer to the cut. A segment that cannot be proved is not
used, so the method may report sectors as apart that are joined, never the reverse. A class is connected when all
sectors with the same chirotope are joined. If they are not, the class is analysed again with x and y exchanged,
which cuts the other axis. The components of U are the same, so a class joined in either analysis is connected.

## Results

Theorem A, matroids with a nonempty 3-lines core. "No complex realization" counts matroids whose equations force a
basis bracket to vanish, so that they have no realization over C. "No real realization" counts the other matroids
with no real realization; whether they have a complex one is not decided here. The cores with added points are
built from the 95 cores on 9 or 10 elements that have a real realization.

| Matroids | Elements | Number | No complex realization | No real realization | Connected, systems of dimension 0 | Connected, a system of dimension 1 | Dimension at least 2 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3-lines core | 7 | 1 | 1 | 0 | 0 | 0 | 0 |
| 3-lines core | 8 | 1 | 0 | 1 | 0 | 0 | 0 |
| 3-lines core | 9 | 10 | 3 | 2 | 1 | 3 | 1 |
| 3-lines core | 10 | 151 | 37 | 24 | 31 | 49 | 10 |
| 3-lines core | 11 | 16,234 | 3,721 | 2,269 | 2,984 | 5,807 | 1,453 |
| Core with added points | 10 | 51 | 4 | 0 | 9 | 24 | 14 |
| Core with added points | 11 | 9,781 | 879 | 10 | 1,739 | 5,339 | 1,814 |

No matroid is undecided, and no two components of one realization space of a matroid share a chirotope. The
matroids of dimension 0 or 1 with an empty core are the construction classes with no or one parameter. A class with
no parameter has one realization for each chirotope. The earlier experiment decided the 21,065 classes with one
parameter on at most 11 points, all connected.

Theorem B, construction classes with two parameters (the class counts are those of the earlier experiment and of
`enumerate_classes.py`):

| Points | Classes with no / one / two parameters | Two-parameter classes connected | Their chirotopes |
| ---: | :--- | ---: | ---: |
| 5 | 1 / 1 / 1 | 1 | 12 |
| 6 | 1 / 2 / 3 | 3 | 33 |
| 7 | 1 / 3 / 6 | 6 | 77 |
| 8 | 1 / 6 / 14 | 14 | 238 |
| 9 | 3 / 30 / 77 | 77 | 1,899 |
| 10 | 25 / 435 / 1,174 | 1,174 | 48,740 |
| 11 | 699 / 20,588 / 55,738 | 55,738 | 4,500,639 |

All 57,013 classes are connected. The largest arrangement has 23 factors, and the largest has 2,202 sectors.

## Checks

- `verify.py` uses only the Python standard library and shares no code with the classification. It rechecks 74
  certificates: every two-parameter class on at most 8 points (24), every 1200th class beyond (47), one 11-point
  class with a sector about 10⁻⁵ wide, and the two 11-point classes that are joined only with x and y exchanged. For
  each class it rebuilds the construction with exact rational polynomials and checks the stored vectors, their
  divisors, the steps and the number of parameters. It checks the factorization of every bracket into the stored
  factors, computes the cuts again (resultants by Bareiss elimination, real roots by Sturm sequences), and takes a
  rational point in every strip. Then it recomputes the sectors and their chirotopes, checks that each stored
  segment meets no curve (a Sturm count on the segment), and finds the strip and sector of each end. Finally it
  checks that the segments join all sectors with the same chirotope. `python3 -E -B -O verify.py` reports 74 classes
  checked and 0 failures in under a minute. On the 12-point class of the earlier experiment it reports NOT JOINED.
  It also rejects a tampered bracket, a missing segment, a segment that crosses a curve, constructions that are
  degenerate, have the wrong number of parameters or divide by a zero polynomial written with a zero term, factors
  that are not integer polynomials, and brackets listed twice or stored with a power that is not positive. All but
  the first two are in `test_verify.py`, which also checks that the root count finds a segment that only touches a
  curve.
- The plane method never joins components that are known to be apart: all 811 two-parameter classes among the 940
  disconnected 12-point classes that the earlier experiment certified are reported split.
- `enumerate_classes.py` repeats the class enumeration with the full canonical key instead of a hash. It finds
  the same number of classes with zero, one and two parameters as the earlier table on every level from 5 to 11
  points, and the same step lists for the 21,065 classes with one parameter and the 57,013 with two.
- All records of Theorem A come from one run that follows the Reproduce section. An earlier run, made before the
  method for curves of higher degree, the semidefinite reduction and the time limits were added, left 47 matroids
  undecided and did not finish 8. Each of the other 26,174 matroids has the same outcome, number of components and
  number of chirotopes in both runs. The final run used the code before the last fixes to the time limits and to
  semidefinite systems that keep dimension 2. Neither fix acts on its records: no matroid took more than 16
  seconds, and no such system occurred.
- The two-parameter records come from a run made before the exchange of axes was added. The exchange acts only on
  a split class, so the 2 split classes were classified again with the final code, and their new records replace
  the old ones.
- `compare_curve_methods.py` decomposes every quadratic curve of the records with both the quadratic method and the
  method for curves of higher degree. Both give the same components with the same chirotopes on all 4,796 quadratic
  curves of the final records.
- `enumerate_cores.py` finds 23, 68, 383 and 5,249 simple rank-3 matroids on 7, 8, 9 and 10 elements. Those with
  the 3-lines property are 1, 1, 10 and 151. On 11 elements it finds 232,928 simple rank-3 matroids and 16,234
  with the 3-lines property. Up to isomorphism, the 151 and the 16,234 are exactly Corey and Luber's lists.
- Corey and Luber list 4,762 matroids on 10 and 11 elements with the 3-lines property as not realizable over C. None
  of them has a real realization here: 3,758 have no realization over C, and the other 1,004 have no real
  realization.
- `extend_cores.py`, run again from the real cores of the final classification, gives the same 9,832 matroids
  as the run whose records are in `results/`.
- 39 tests (`test_*.py`) cover the exact root and sign routines, the time limits, the plane method on small
  arrangements (two lines, a circle, a tangency, which is split), three 10-element cores (two rigid realizations,
  six rational arcs, eight arcs of a quadratic curve), the 12-point example (split), the thin-sector class and a
  class joined only with x and y exchanged (connected), the dimension of an ideal, rows without frame marks, and
  the verifier.

## Audit

Two models of other vendors read the code and this README before the final runs, without changing files: GPT
(gpt-6.2-sol, reasoning effort high, through the Codex CLI) and Gemini (Gemini 4 Neon, reasoning effort medium,
through the Antigravity CLI). Both judged the plane method of Theorem B sound, and found that the classifier of
Theorem A could miss realizations. GPT then read the fixes again, confirmed them and found three more defects.
Then both models read the method for curves of higher degree, the time limits and the exchange of axes, and GPT read
its fixes, the semidefinite reduction and, after the final runs, a faster `verify.py`. Neither found a false join, a
lost realization or a wrong chirotope in the classification. Every defect below is fixed. The records in `results/`
come from code without the last fixes to the time limits and to semidefinite systems, which cannot change them (see
Checks).

- A one-dimensional system whose reduced equations had no admissible factor was dropped before its exceptional
  points were checked (both). Realizations where an elimination coefficient vanishes could be lost. Now the
  exceptional points of every one-dimensional system are checked first.
- A basis bracket or an elimination coefficient that became identically zero after elimination was dropped, so a
  dimension witness could lie outside the realization space (GPT). Now such a system has only exceptional points,
  and every witness is checked against every bracket and coefficient.
- The dimension of an ideal was counted from the first variable of each leading monomial, which can undercount, as
  for (xy, y²) (both). It is now the size of a largest set of variables that contains no leading monomial.
- At a cut where A and B both vanish, removed points were computed before the cut was skipped, which could only
  raise an error (both). A rational root at the end of its isolating interval was lost in the root refinement of
  `plane_cells.py` (Gemini) and could make `exact.py` loop.
- `verify.py` accepted a degenerate construction, the meet of a line with itself with divisor 0, and did not check
  the number of parameters (GPT).
- The README equated empty cores with the frame-based constructions (both). Near-pencils have an empty core and no
  frame, and Pappus's configuration is a construction whose core is all of it. The Lemma and the paragraph on
  near-pencils above replace that claim. The earlier enumeration told classes apart by a 128-bit hash (GPT), which
  `enumerate_classes.py` removes.
- Unresolved matroids are now retried with other frames, and the script that lists the 9-element cores is in the
  table of files (Gemini).
- `verify.py` accepted a zero divisor written as a term with coefficient 0 (GPT, second reading). It now drops
  zero terms when it reads a polynomial.
- The records called the largest complex dimension of the systems "dimension", which can exceed the real dimension
  (GPT, second reading). The outcome now reads "systems of dimension at most d".
- Rows without frame marks were stored as given and could not be summarized (GPT, second reading). Records now
  store the row with its frame marks. The same reading noted that the component counts of different systems are
  added; the section on dimension 1 now says that they are an upper bound.
- The 20-second limit inside a frame could catch the end of the frame's own limit, or leave itself registered when
  the frame's limit ended while it was being entered, so a frame could run past its limit or stop a later frame
  (GPT and Gemini, last reading). Each limit now ends only its own block and is always removed. A time limit can
  only leave a matroid undecided, and no record of the final run reached the frame limit.
- The comparison of the two curve methods compared only numbers of chirotopes, and replaced the quadratic method
  only in the parent process (GPT). It now decomposes each quadratic curve with both methods and compares the
  chirotopes with their multiplicities, also on curves of reduced semidefinite systems.
- A semidefinite reduction can keep dimension 2 (GPT). Such a system is now searched for a witness before the
  matroid is reported as unresolved.
- After the final runs, `verify.py` was made faster: its Sturm sequences, sector tests and segment tests use integer
  polynomials that are positive multiples of the rational ones. GPT read the change and found that it accepted a
  factor with a negative exponent or with float coefficients, which the code before happened to reject. `verify.py`
  now accepts only integer polynomials, and only brackets stored as a nonzero integer times positive powers of
  factors. A second reading found that a bracket listed twice was read only once, also before the change; each
  triple must now be listed once.

## Limits

- The enumerations (`enumerate_cores.py`, `extend_cores.py`, `enumerate_classes.py`) tell isomorphism classes apart
  by nauty certificates, through pynauty.
- Only the 74 sampled certificates are rechecked independently. The other two-parameter classes rest on
  `plane_cells.py`, which uses python-flint (Arb root isolation and interval arithmetic). Theorem A rests on
  `classify_low_dimension.py`, which uses exact SymPy arithmetic (Gröbner bases, factorization, resultants) and
  python-flint, and has no independent verifier. Its checks are the tests, the comparison of the two curve methods,
  the agreement of the two runs and the audits.
- The time limits make the frame at which a matroid is decided depend on the speed of the machine, but not the
  decision. In the final run no limit was reached.
- The constructions and their parameter spaces are those of the earlier experiment, including its argument that
  every realization is the construction at exactly one parameter value.
- The theorems leave open, on 9 to 11 elements: matroids with a nonempty core whose realization space has dimension
  at least 2 (3,292 among those classified here, and all their extensions by further points), and constructible
  matroids whose realization space has dimension at least 3 (93, 1,393 and 58,550 classes with three parameters on
  9, 10 and 11 points, and more with four or more). So the smallest number of elements of a disconnected realization
  space still lies between 9 and 12.

## Files

| File | Contents |
| :--- | :--- |
| `realization_spaces.py` | Matroids in the Corey-Luber row format, frame coordinates, brackets, systems and their dimension |
| `exact.py` | Real algebraic numbers: isolation of real roots and signs of polynomials at them |
| `rigid.py` | Exact real realizations of systems of dimension 0 |
| `curves.py` | Linear elimination, exceptional points, and the components of systems of dimension 1 |
| `compare_curve_methods.py` | Every quadratic curve of the records decomposed by both curve methods, and the results compared |
| `dimension.py` | Realizations that prove a realization space of dimension at least 2 |
| `classify_low_dimension.py` | Classification of matroids by the components of their systems (Theorem A) |
| `enumerate_cores.py` | Simple rank-3 matroids on n elements and those with the 3-lines property |
| `extend_cores.py` | Matroids built from cores by meets and points on lines |
| `enumerate_classes.py` | Construction classes with at most two parameters, told apart without hashing |
| `plane_cells.py` | Components of the complement of plane curves, joined by proved segments |
| `classify_two_parameters.py` | Classification of the two-parameter classes (Theorem B) and their certificates |
| `sample_certificates.py` | The sample of certificates that `verify.py` checks |
| `verify.py` | Independent check of the certificate sample with the Python standard library alone |
| `summarize_results.py` | The record files and counts in `results/` |
| `test_*.py` | Tests of the modules |
| `prior-work.md` | Prior-art search and the literature |
| `results/low-dimension-records.tsv.gz` | One row per matroid with a nonempty core: outcome, components, chirotopes, frame, matroid |
| `results/two-parameter-records.tsv.gz` | One row per two-parameter class: outcome, factors, sectors, chirotopes, steps |
| `results/twelve-point-control.tsv.gz` | The same for the 811 certified 12-point classes with two parameters |
| `results/two-parameter-certificates.jsonl` | The 74 certificates that `verify.py` checks |
| `results/summary.json` | All counts of this README |

## Reproduce

The runs below take about 13 CPU hours in all; run them on a machine meant for long jobs. They need
SymPy, python-flint and pynauty. The data of Corey and Luber is in their repository
github.com/dcorey2814/matroidRealizationSpaces at commit 9b1a60a, in `d3n10/data` and `d3n11/data`.

```
mkdir -p run
for n in 7 8 9; do python3 enumerate_cores.py $n cores-$n.dat; done
cat cores-7.dat cores-8.dat cores-9.dat d3n10/data/univariate_ideal_3_10.dat d3n10/data/zero_ideal_3_10.dat \
    d3n10/data/multivariate_principal_ideal_3_10.dat > small.dat
cat d3n10/data/nonrealizable_3_10.dat d3n11/data/nonrealizable_3_11.dat > nonrealizable.dat
cat d3n11/data/univariate_ideal_3_11.dat d3n11/data/zero_ideal_3_11.dat \
    d3n11/data/multivariate_principal_ideal_3_11.dat > cores11.dat
python3 classify_low_dimension.py small.dat 1 run/small.jsonl
python3 classify_low_dimension.py nonrealizable.dat 2 run/nonrealizable.jsonl
python3 classify_low_dimension.py cores11.dat 4 run/cores11.jsonl
python3 -c "import json; [print(r['row']) for r in map(json.loads, open('run/small.jsonl'))
    if len(r['row']) in (93, 130) and (r.get('components', 0) > 0 or r['status'].startswith('outside'))]" > real-cores.dat
python3 extend_cores.py real-cores.dat 11 1 ext.dat
python3 classify_low_dimension.py ext.dat 3 run/ext.jsonl
cat run/small.jsonl run/nonrealizable.jsonl run/cores11.jsonl run/ext.jsonl > low.jsonl
python3 compare_curve_methods.py low.jsonl 4 compare.jsonl
python3 enumerate_classes.py 11 1 classes.jsonl > run/classes.log
python3 classify_two_parameters.py classes.jsonl 4 run/two.jsonl
python3 classify_two_parameters.py ../smallest-disconnected-realization-space/results/certificates-12-points.jsonl 1 run/cert12.jsonl
python3 summarize_results.py run results
cat > extra.jsonl <<'END'
{"steps": [["line", 0, 1], ["line", 0, 1], ["meet", 0, 2, 1, 3], ["meet", 0, 3, 1, 2], ["meet", 2, 4, 5, 6], ["meet", 1, 8, 2, 5], ["meet", 0, 8, 7, 9]]}
{"steps": [["line", 0, 1], ["line", 0, 1], ["meet", 0, 2, 1, 3], ["meet", 0, 3, 4, 6], ["meet", 2, 3, 5, 7], ["meet", 2, 5, 4, 8], ["meet", 0, 9, 2, 7]]}
{"steps": [["line", 0, 1], ["line", 0, 2], ["meet", 0, 3, 1, 2], ["meet", 1, 3, 4, 6], ["meet", 3, 4, 5, 7], ["meet", 1, 5, 2, 8], ["meet", 0, 9, 2, 7]]}
END
python3 sample_certificates.py classes.jsonl 1200 results/two-parameter-certificates.jsonl extra.jsonl
python3 -E -B -O verify.py
python3 -m pytest -q
```

The SHA-256 sums of the Corey-Luber files used are:

```
9f2661366f17c9810b3aef473e23670757fc0d63f748bf7fa0ccd05d8f5dbf25  d3n10/data/3lines_3_10.dat
f2d7803a958610ac17fa7af1ee8330998df2270dcba0161f5f76356622cd6a3c  d3n10/data/multivariate_principal_ideal_3_10.dat
8e07db187efce5df95f711f862ed14d6afbc5462ea054cc9511c094131280820  d3n10/data/nonrealizable_3_10.dat
953837e8c7ecd789dbf8418ca180dda4b00d31e83b5658e5c983e5290db51132  d3n10/data/univariate_ideal_3_10.dat
d91256acdf2e5bee689561ce006eef40fc27c12709e5c7b6ff5c24a8348a862d  d3n10/data/zero_ideal_3_10.dat
eefc5102e39f771ec3b05774f0e49c1013be1c190915e6c4e9b55a8f887e0997  d3n11/data/3lines_3_11.dat
5a198e1cb3703c33d42aecc64007722b968c71cab8f671d8c3248d465d5c1232  d3n11/data/multivariate_principal_ideal_3_11.dat
00e25ce41747bf4849257d26a4956fe0d2dfe6c057628d2b45033b926fa8af80  d3n11/data/nonrealizable_3_11.dat
e39d722c2ad646e767686b204431aaa1a36bbed12243a3bf1854a243df2634e1  d3n11/data/univariate_ideal_3_11.dat
9674e50545d48e759792e41742c4bf45cca901fed59eda21ec9654e5c664e8de  d3n11/data/zero_ideal_3_11.dat
```
