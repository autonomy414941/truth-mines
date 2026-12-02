# Complete cells of hyperplane arrangements (McMullen's problem)

McMullen's problem asks for ν(d), the largest n such that every set of n points in general
position in R^d can be mapped by a permissible projective transformation onto the vertices of a
convex polytope. The published bounds are 2d + 1 ≤ ν(d) (Larman 1972) and
ν(d) < 2d + ⌈(d+1)/2⌉ (Ramírez Alfonsín 2001). Equality ν(d) = 2d + 1 is known for d = 2 and 3
(Larman 1972) and for d = 4 (Forge, Las Vergnas and Schuchert 2001). So ν(5) is 11 or 12, and
ν(6) is 13, 14 or 15.

This folder holds searches for point sets that cannot be made convex, a formula for a SAT
solver, certificates for what they found, and proofs that the new examples have no realization.
The new result is in rank 7:

**There is a uniform oriented matroid of rank 7 on 15 elements with no complete cell.**

In the oriented-matroid form of the problem (Cordovil and da Silva 1985; Conjecture 1.4 of
arXiv:2306.00414, where the number is written ν(r, 1) with r = d + 1), this gives ν(7, 1) ≤ 14.
The bound quoted there, ν(r, 1) < 2(r − 1) + ⌈r/2⌉, gives 15, and the lower bound 2r − 1 of
Cordovil and da Silva gives 13, so ν(7, 1) is 13 or 14.

The four matroids found here do not come from real matrices: each has a biquadratic final
polynomial, a short proof of this that `check_final_polynomial.py` verifies. So they say nothing
about points in R^6. Only a real matrix with no complete cell would give ν(6) ≤ 14, and the
walk on real matrices has not found one.

## The question in terms of cells

Write n points of R^d in homogeneous coordinates as the rows v_1, ..., v_n of an n × (d+1)
matrix. The hyperplanes orthogonal to the rows cut R^(d+1) into cells. A cell and its opposite
are counted once. A cell is *complete* when each of the n hyperplanes bounds it. A permissible
projective transformation is a choice of a linear form that vanishes at no v_i, so a point in
one of the cells. The transformed points are the vertices of their convex hull exactly when that
cell is complete. Hence ν(d) < n exactly when some n × (d+1) real matrix with no vanishing
maximal minor has no complete cell.

The cells depend only on the signs of the maximal minors, the chirotope. For a chirotope χ of
rank r, a sign vector X in {+, −}^n is a cell (a tope) exactly when no circuit conforms to X or
to −X, where the circuit on the r+1 elements s_0 < ... < s_r has the sign
(−1)^i χ(S − s_i) at s_i. Element e bounds the cell X exactly when X with the sign at e
flipped is again a cell. These definitions need no matrix, so the question extends to all
uniform oriented matroids.

## What the certificates show

| File in `certificates/` | Content | Check |
| :--- | :--- | :--- |
| `rank7-15-elements-walk-seed-12.chirotope`, `...-14`, `...-31`, `...-32` | Four chirotopes of rank 7 on 15 elements with no complete cell (new) | `python3 om_cells.py 15 7 FILE` |
| `rank7-15-elements-walk-seed-12.final-polynomial`, `...-14`, `...-31`, `...-32` | For each of the four, a proof that no real matrix has this chirotope | `python3 check_final_polynomial.py 15 7 CHIROTOPE FILE` |
| `rank6-13-hyperplanes.matrix` | 13 integer vectors in R^6 with no complete cell, so ν(5) ≤ 12 (known since 2001) | `python3 matrix_cells.py FILE 0` |
| `rank5-10-hyperplanes.matrix` | 10 integer vectors in R^5, entries at most 10 in absolute value, with no complete cell, so ν(4) ≤ 9 (known since 2001) | `python3 matrix_cells.py FILE 0` |
| `rank6-12-elements-four-complete-cells-walk-seed-11.chirotope`, ..., `...-18` | Eight chirotopes of rank 6 on 12 elements with exactly four complete cells | `python3 om_cells.py 12 6 FILE --cells` |
| `rank7-15-hyperplanes-three-complete-cells.matrix` | 15 integer vectors in R^7 with exactly three complete cells, the fewest the matrix walk has reached | `python3 matrix_cells.py FILE 0` (exit status 1) |

`om_cells.py` reads one sign for each r-subset, the subsets in increasing order of their bit
masks. It checks every three-term Grassmann-Plücker relation; for a sign map on all r-subsets
these relations characterize the uniform chirotopes (Björner, Las Vergnas, Sturmfels, White and
Ziegler, *Oriented Matroids*, Section 3.6). It then lists the cells twice, through the circuits
and through the cocircuits, checks that the two lists agree and that the number of topes is
2 Σ_{i<r} C(n−1, i), and counts the cells bounded by all n elements.
`matrix_cells.py` takes an integer matrix instead. It computes every maximal minor exactly and
stops if one is zero. The signs of the minors of a matrix are a chirotope, so it checks no
Grassmann-Plücker relation. It lists the cells through the circuits only, checks their number,
and counts the complete ones. Both exit with status 0 exactly when the checks pass and, for
`matrix_cells.py`, no cell is complete.

For the four rank 7 chirotopes `om_cells.py` prints 0 violations, 12952 topes, 0 disagreements
and no complete cell. The checker shares no code with the walk that produced them. The four
are different oriented matroids even after relabelling and reorientation: they have 326, 366,
300 and 337 cells bounded by exactly 14 elements.

## The rank 7 matroids have no realization

For R − 2 elements T and four more elements a < b < c < d, the maximal minors of a real matrix
satisfy [T a b][T c d] − [T a c][T b d] + [T a d][T b c] = 0. With the signs of a uniform
chirotope, one of the three terms has the sign that the other two do not have, so its absolute
value is larger than each of theirs. A biquadratic final polynomial (Bokowski and
Richter-Gebert) is a list of such inequalities |[B1]| |[B2]| > |[S1]| |[S2]| with positive
integer weights in which every basis has the same total weight on the left as on the right.
The product of the inequalities, each raised to its weight, then says that a number is larger
than itself, so no real matrix has the chirotope.

`final_polynomial.py` finds such lists by linear programming, one minor of the oriented
matroid at a time, and `check_final_polynomial.py` verifies a list with integer arithmetic and
shares no code with it. For the four chirotopes the lists in `certificates/` have 21, 10, 17
and 15 inequalities with weights up to 2. Each list uses bases inside 11 of the 15 elements
only, so already the restriction to those 11 elements has no realization.

## What the searches saw

`om_walk.c` walks over uniform oriented matroids by mutations at simplex cells, and
`matrix_walk.c` walks over real matrices by sliding one row across one wall at a time. Both are
simulated annealings on the number of complete cells. The table gives the fewest complete cells
each walk reached. A zero is a certificate once checked; a positive number is only what the
search saw.

| Elements, rank | Oriented matroids | Real matrices |
| :--- | :--- | :--- |
| 5, 3 | 1 | 1 |
| 6, 3 | 0 | 0 |
| 7, 4 | 4 | 4 |
| 8, 4 | 0 | 0 |
| 9, 5 | 10 | 11 |
| 10, 5 | 0 | 0 |
| 11, 6 | 43 | 44 |
| 12, 6 | 4 | 4 |
| 13, 6 | 0 | 0 |
| 14, 7 | 28 | |
| 15, 7 | 0 | 3 |
| 16, 7 | 0 | |

The rows for 5 to 10 elements and for 13 elements are what `sh small_cases.sh 60` prints: one
run of each walk, 60 seconds each. The other rows come from longer runs on one machine. Their
outputs are not in this folder; `search-runs.tsv` lists each run that ended, with its seed, its
options, its time limit, its number of moves and the fewest complete cells it reached. The
matrix-walk runs on
11 and 12 elements used an earlier, slower version of `matrix_walk.c`. The positive numbers are
observations, not results.

- **11 elements, rank 6.** One run of `om_walk` and one run of the matrix walk.
- **12 elements, rank 6** is the open case ν(5) ∈ {11, 12}. Of fourteen runs of `om_walk`,
  twelve reached four complete cells and none went below; the fewest in the other two was six
  and nine. The fewest in two runs of the matrix walk was four and five. The eight runs with
  seeds 11 to 18 left the eight chirotopes in `certificates/`. In each of them the twelve
  elements fall into four triples, and the four complete cells form a cycle in which
  neighbours differ on one triple; `test_checkers.py` checks this. It is evidence for
  ν(5) = 12, not a proof.
- **15 elements, rank 7.** Four runs of `om_walk` reached zero, after 4.0, 4.8, 5.8 and
  9.8 × 10^9 moves. Eight runs had a time limit of 3000 seconds or more and were not stopped
  by hand. These four are among them, and each of the other four reached one complete cell and
  no fewer. Two of the four had the options `20000000 0.1 1.0 0.05` and two
  `200000000 0.03 0.6 0.03`. The matrix walk has not reached zero. The fewest complete cells it
  has reached is three, in the matrix in `certificates/`. Apart from one early run, its runs on
  15 elements are chains of restarts from saved matrices and are not in `search-runs.tsv`.
- **14 elements, rank 7.** No run of `om_walk` went below 28.
- **16 elements, rank 7.** Two runs of `om_walk` reached zero after 3 × 10^7 moves. This case
  also follows from the 2001 bound.

## The formula

`om_cnf.py R N OUT.cnf` writes a CNF that is satisfiable exactly when some uniform oriented
matroid of rank R on N elements has no complete cell. It has one variable for each basis sign,
one for each cell, and one for each sign pattern of a circuit or cocircuit; the docstring lists
the clauses and the symmetry options. With `--simplex` the formula asks in addition for a cell
bounded by exactly R elements. Every arrangement of real hyperplanes has one (Shannon), but for
oriented matroids in general this is Las Vergnas' open conjecture, so only `--old-symmetry`
covers all uniform oriented matroids. CaDiCaL 3.1.0 answers as the theory says in every settled
case:

| Elements, rank | Answer | Seconds with `--old-symmetry` | Seconds with `--simplex --order` |
| :--- | :--- | ---: | ---: |
| 5, 3 | unsatisfiable | 0.0 | 0.0 |
| 7, 4 | unsatisfiable | 0.0 | 0.0 |
| 9, 5 | unsatisfiable | 0.2 | 0.0 |
| 11, 6 | unsatisfiable | 6.7 | 0.5 |
| 6, 3 | satisfiable | 0.0 | 0.0 |
| 8, 4 | satisfiable | 0.0 | 0.0 |
| 10, 5 | satisfiable | 4.5 | 4.2 |
| 13, 6 | satisfiable | not run | 22.9 |

`python3 settled_cases.py` prints these lines. The unsatisfiable answers restate the lower bound
of Cordovil and da Silva for these ranks; no proof files were kept. The script turns each model
into a chirotope with `model_chirotope.py` and has `om_cells.py` confirm that it has no complete
cell.

For 12 elements of rank 6 the formula has 104,348 variables and 5.02 million clauses (105,116
and 5.03 million with `--lemma`). CaDiCaL did not decide it in 26 to 35 minutes in any of four
variants (`--simplex`, `--old-symmetry`, `--simplex --order`, `--simplex --order --lemma`).
`look.c` and `probe.py` estimate a cube-and-conquer run by random probes into a lookahead
splitting tree. With a limit of 2000 conflicts per leaf, three probes into the last variant
ended at depths 27, 35 and 31, each at a leaf that the solver refuted in 4 to 5 seconds. The
mean of 2^depth is 1.2 × 10^10 leaves, and the mean of 2^depth times the leaf's solver time is
1.5 × 10^7 hours. Three probes are a small sample and the deepest one dominates both means, so
these figures are an estimate that may be off by orders of magnitude. The solver times and
probe outputs are observations from one machine and are not in this folder. Even so, that
route does not look feasible without a better formula or a better way to split.

## Rerun

```
cc -O2 -o om_walk om_walk.c -lm
cc -O3 -march=native -o matrix_walk matrix_walk.c -lm
python3 gen_matrix.py 15 7 12 > start.matrix
./om_walk start.matrix 3000 12 20000000 0.1 1.0 0.05 > walk.out   # about 2e6 moves per second
python3 om_cells.py 15 7 walk.out
python3 -B -m unittest discover -s . -p 'test_*.py'
```

The rank 7 chirotope of seed 12 came from this command, and that of seed 31 from the same
command with 31 in both places and 6000 seconds. Those of seeds 14 and 32 came from it with
their seed in both places and the options `200000000 0.03 0.6 0.03` (seed 32 with 6000
seconds). The walk reads the clock only to decide when to stop, so the number of seconds does
not change its path. A rerun of seed 14 from this folder gave the committed chirotope again,
byte for byte, after 3,990,366,192 moves.

```
python3 final_polynomial.py 15 7 certificates/rank7-15-elements-walk-seed-14.chirotope proof.txt --delete-set 1,4,7,8
python3 check_final_polynomial.py 15 7 certificates/rank7-15-elements-walk-seed-14.chirotope proof.txt
```

`final_polynomial.py` needs NumPy and SciPy. With `--delete-set` it looks at the one minor that
deletes these elements, which takes seconds; the committed proofs delete 1,3,7,8 (seed 12),
1,4,7,8 (seed 14), 2,7,8,10 (seed 31) and 2,5,8,13 (seed 32). With `--delete 4` it tries all
1365 minors on 11 elements, at one to two seconds each. The checker needs neither library.

`realize.py` looks for a matrix with a given chirotope by gradient descent, and with
`--start FILE --polish` raises the smallest minor of a matrix so that `round_matrix.py` can
round it to small integers; the two matrices in `certificates/` were made this way from outputs
of `matrix_walk`.

## Sources

- D. G. Larman, On sets projectively equivalent to the vertices of a convex polytope, Bull.
  London Math. Soc. 4 (1972).
- R. Cordovil and I. P. da Silva, A problem of McMullen on the projective equivalences of
  polytopes, European J. Combin. 6 (1985).
- D. Forge, M. Las Vergnas and P. Schuchert, 10 points in dimension 4 not projectively
  equivalent to the vertices of a convex polytope, European J. Combin. 22 (2001).
- J. L. Ramírez Alfonsín, Lawrence oriented matroids and a problem of McMullen on projective
  equivalences of polytopes, European J. Combin. 22 (2001).
- R. Hernández-Ortiz, K. Knauer and L. P. Montejano, On k-neighborly reorientations of oriented
  matroids, arXiv:2306.00414.
- J. Bokowski and J. Richter, On the finding of final polynomials, European J. Combin. 11
  (1990), for the method of the non-realizability proofs. The argument used here is written
  out in `check_final_polynomial.py`.

The statements of the 1972, 1985 and 2001 papers are taken from later papers that cite them
(arXiv:2306.00414, arXiv:1303.3675, arXiv:1712.06119); their full texts were not read here. The
one exception is the attribution of the cases d = 2, 3 and d = 4, which a reviewer of this
folder read in the introduction of Ramírez Alfonsín's paper. The 1990 paper was not read
either; it is cited for the origin of the method only.
