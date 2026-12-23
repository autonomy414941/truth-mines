# Kronecker coefficients: exploratory scripts (work in progress, no claim)

Scratch computations for the open problem of a positive combinatorial interpretation of Kronecker
coefficients `g(lambda, mu, nu)`. Nothing here is a proved or machine-checked result, and nothing here is
part of the Lean library. The scripts only reproduce the numerical evidence recorded on the research
notes card for this problem. They need Python 3 with `numpy` and `sympy`; all output files are written
to the current directory.

## Prior art (read first)

The case of a third partition with two rows is settled by A. D. Lauda and G. Panova, *Two-row Kronecker
coefficients via Gaussian forests*, arXiv:2612.11653 (December 2026), through a rigged-configuration
(fermionic) formula for `(s_lambda * s_mu)(1, q)`. Items 1 and 2 below were written before that paper was
found; they turn out to give a realization of its formula: for every pair `(lambda, mu)` tested, the
multiset of terms of the formula equals the multiset of characters of the degeneration pieces
(`lp_compare.py`, `lp_compare4.py`). They are not a new rule for the two-row case.

## What the scripts test

1. **Layer-independent degeneration (third partition with two rows).**
   The algebra of highest-weight vectors of pencils of `a x b` matrices is degenerated with a weight
   that does not depend on the layer. The initial algebra is graded by contingency matrices `M` with
   margins `(lambda, mu)`, and every computed piece has character `q^d` times a product of Gaussian
   binomials.
   - `kron.py` — exact Kronecker coefficients from the character table.
   - `hwv.py`, `partial.py`, `partial2.py`, `partial3.py`, `partial4.py` — highest-weight vectors, initial
     forms and the pieces `A_0[M]` (`python3 partial4.py 3x3x2 8` writes `A0_3x3x2_8.pkl`).
   - `piece_struct.py`, `one.py` — factor each piece into brackets and symmetric blocks.
   - `supp_test.py`, `semi.py`, `weights_cmp.py` — support conjecture, support semigroup, independence
     of the weight.
   - `rule33.py` — the explicit conjectural rule when `lambda`, `mu` have at most three rows.
     `python3 rule33.py pieces A0_3x3x2_8.pkl` compares with the computed pieces (299 of 299 agree);
     `python3 rule33.py totals 1 24` checks `sum_M ch A_0[M] = (s_lambda * s_mu)(1, q)` for all pairs
     (no mismatch for `n <= 24`).

2. **Functional model (third partition with two rows).**
   `funcmodel.py` (three points) and `funcN.py` (`python3 funcN.py N nmin nmax`) compute the space of
   functions of `N` points of the plane with values in `S_lambda[kappa] (x) S_mu[kappa]` whose images under
   `E_ij^s (x) E_ij^t` are divisible by the bracket `[w_i, w_j]^(s+t)`, and compare the sum over `kappa`
   of the characters with `(s_lambda * s_mu)(1, q)`. `refine.py` compares each `kappa`-piece with the
   rule of `rule33.py` (shell sums of `M` equal `kappa`).
   No mismatch: `N = 3, n <= 8`; `N = 4, n <= 8`; `N = 5, n <= 6`; `N = 6, n <= 5`.
   `refine4.py` does the same comparison for four points against the computed `4 x 4` pieces
   (`python3 piece_struct.py 4x4x2 1 6`, then `python3 refine4.py struct_4x4x2_1_6.pkl`): 878 triples
   `(lambda, mu, kappa)` with `n <= 6`, no mismatch.

3. **Three-factor weight-space model (all Kronecker coefficients).**
   `G_kappa(lambda, mu, nu)` is the space of stabiliser-invariant vectors of
   `S_lambda[kappa] (x) S_mu[kappa] (x) S_nu[kappa]` killed by `E_ij^s (x) E_ij^t (x) E_ij^c` for all
   `i < j` and `s + t + c > kappa_j`.
   - `sym3.py`, `sym3k.py`, `sym3_variants.py` — exact-rational implementation, variants (adjacent pairs
     only, no stabiliser) and the comparison with a count of triples of semistandard tableaux.
   - `sym3gt.py` — fast implementation with Gelfand-Tsetlin matrices modulo a prime
     (`python3 sym3gt.py selftest`, `python3 sym3gt.py all 2 6`,
     `python3 sym3gt.py one "(3,3,3)" "(3,3,3)" "(3,3,3)" 5`).
   - `tworow_gt.py` — the case where one partition has at most two rows (`python3 tworow_gt.py 6`).
   Observed: `sum_kappa dim G_kappa = g` for every triple with `n <= 5`; for `n = 6` equality in 284 of
   286 triples and an excess of 1 for `((2,2,1,1),(2,2,1,1),(2,2,1,1))` and
   `((2,1,1,1,1),(2,2,2),(2,2,2))`; equality for all triples with a two-row partition for `n <= 6`.
   The model is therefore an upper bound in general (the notes give an argument for the inequality) and
   is conjecturally exact when one partition has two rows.

4. **Comparison with the published two-row formula, and three layers.**
   - `lp_compare.py` — the fermionic formula transcribed from the introduction of arXiv:2612.11653:
     `python3 lp_compare.py 1 10 10` checks it against exact values for all pairs of partitions
     (`n <= 10`, no mismatch); `python3 lp_compare.py 1 16 3` compares its terms with the three-row rule
     (identical multisets for `n <= 16`).
   - `lp_compare4.py` — the same comparison with directly computed pieces
     (`python3 lp_compare4.py struct_4x4x2_1_6.pkl`): identical multisets for `4 x 4` (`n <= 6`),
     `3 x 4` (`n = 7`) and `3 x 3` (`n = 8`).
   - `partial_c.py` — the degeneration for any number of layers with Schur decompositions of the pieces
     (`python3 partial_c.py 3x3x3 6`): the pieces are `GL_3`-modules and their sum reproduces all
     Kronecker coefficients with at most three rows for `n <= 6`, but they are no longer free products
     (for `lambda = mu = (4,2)` the piece of `((3,1,0),(1,1,0))` has dimension 53).

5. **Symmetric-group form of the degeneration, all third partitions at once.**
   - `qm.py` — the leading-block filtration of `S^lambda (x) S^mu` inside `M^lambda (x) M^mu` (blocks are
     contingency matrices `M`, ordered by a strictly supermodular weight); prints the `S_n`-character of
     every piece `Q_M` and asserts that the multiplicities are non-negative integers and that their sum
     over `M` is the Kronecker coefficient (`python3 qm.py 2 6 3`: all pairs with at most three rows,
     `n <= 6`).
   - `wcmp.py` — the same refinement for six weight families and two tie-breaking perturbations
     (`python3 wcmp.py 6 3`). The refinement is **not** canonical once all third partitions are kept:
     first differences at `(2,2,1) (x) (2,2,1)` and `(2,2,2) (x) (2,2,2)`, between blocks that are tied
     under `i*j` and ordered differently by other weights.
   - `claimD.py` — the diagonal piece for `lambda = mu`, i.e. the span of pointwise products of two
     Specht functions on tabloids, compared with the functions invariant under permuting rows of equal
     length (`python3 claimD.py 2 8 3000`): equal for every `lambda` of size at most 8 except
     `(2,2,2,1,1)` (rank 406, 420 classes).
   - `thmA.py`, `kostka_test.py` — for `lambda` with distinct parts the pointwise product of two explicit
     polytabloids is a single tabloid indicator (`python3 thmA.py 11`), so `M^lambda` is a summand of
     `S^lambda (x) S^lambda` and `g(lambda, lambda, nu) >= K_{nu, lambda}`; the inequality is also
     checked against exact values (`python3 kostka_test.py 12`, no violation).

   - `skbound.py` — the bound of each piece by the two one-sided Littlewood-Richardson expressions
     (`python3 skbound.py 6 3`: no violation, slack in about half of the cases).
   - `inter.py` — compares each piece with the intersection of the two one-sided pieces inside the block
     (`python3 inter.py 2 6 3`): equal for every block in 32 of 62 pairs, first failure `(3,2) (x) (3,2)`.
   - `skewfit.py`, `randw.py` — tests whether pieces are skew Specht modules with rows the cells of the
     matrix (`python3 qm.py 2 6 3` writes the pickle, then `python3 skewfit.py qm_2_6_3_s1.pkl`: 81 of 104
     pieces fit), and lists the refinements for arbitrary generic weights
     (`python3 randw.py "(4,2)" "(4,2)" 40`).
   - `corner.py` — the alternating recursion predicted by the spectral sequence of the degeneration that
     separates the corner cell (Kostant classes of the radical of the stabiliser of a line; equivalently
     Bernstein straightening): `python3 corner.py 7` checks it for all triples of partitions of `n <= 7`
     and reports how often the sign-free part alone is exact.

   - `mincorner.py` — the sign-free part of that recursion, minimised over the 24 symmetries of a triple
     (`python3 mincorner.py 6`): equal to the Kronecker coefficient for 275 of 286 triples at `n = 6`,
     first failures at `n = 5`.

   - `levels.py` — level-by-level comparison of the alternating corner terms with the pieces computed
     directly (`python3 levels.py 6 3`): differences from `n = 4` on, so the spectral sequence has
     differentials beyond the first.

6. **Earlier dead ends** (`orders_scan.py`, `family_scan.py`, `cone.py`, `tri22*.py`, `trigen.py`,
   `analyze223.py`, `show223.py`, `conv.py`, `test1.py`): scans of full toric degenerations and of
   reading-word rules, kept only so the negative results can be reproduced.
