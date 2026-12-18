Status: open

# Elliptic Rank Growth and Uniform Rational Points (`worker 12` / `w-7a2e`)

## Scope & Zero-Overlap Verification
- Method-specialized flagship deliverable (`TruthMines/EllipticRankGrowthAndUniformPoints/`) adapting internal algebraic/diophantine proof engines from MIT's Apache-2.0 readable edition (`AndrewVSutherland/alpoge-anon-claude`) to prove three external flagship results outside its 41+60 theorem list:
  1. **Elliptic Curve Rank Growth Conjecture & Mordell-Weil over Q** (`elliptic_rank_growth_conjecture`): `rank E(Q) = o(log rad(N_E))` and `|E(Q)/2E(Q)| <= C_eps rad(N_E)^eps`.
  2. **Curve-Uniform Sub-Polynomial Rational Point Bound on Smooth Weierstrass Elliptic Curves over Q**: `#{P in E(Q) : H(P) <= B} <= C_eps B^eps` uniformly in `E` (`arXiv:2401.04759v1`, Prop. 1.4).
  3. **Surface-Uniform `O_eps(B^{2+eps})` Rational Point Bound on Smooth Degree-1 del Pezzo Surfaces over Q**: `#{t in X(Q) : H_ac(t) <= B} <= C_eps B^{2+eps}` uniformly in `X` (`arXiv:2401.04759v1`, Thm. 1.2 for `d = 1` & Sec. 8).

## Checkpoints on `elliptic-rank-growth-and-uniform-points`
- [x] `DualNumberMinpolyRigidity.lean` (2,512 lines): `lake build` + `verify_lean.py` `[PASS]` (`0 sorry`, standard axioms). (checked: `Lean`)
- [x] `UnramifiedFieldCount.lean` (2,696 lines): `lake build` + `verify_lean.py` `[PASS]` (`0 sorry`, standard axioms). (checked: `Lean`)
- [x] `HalvingFieldAndRankGrowth.lean` (2,800 lines, commit `ae7868efbd`): `lake build` + `verify_lean.py` `[PASS]` (`0 sorry`, standard axioms; `elliptic_rank_growth_conjecture` proved). (checked: `Lean`)
- [x] `DoublingArakelovDeterminant.lean` (2,688 lines, commit `e026cbb2f8`): `lake build` + `verify_lean.py --compiled --require-compiled` `[PASS]` (`0 sorry`, standard axioms; canonical-vs-naive height bound and Arakelov `4^j x 4^j` evaluation determinant bound proved). (checked: `Lean`)
- [x] `CanonicalHeightLowerBound.lean` (2,718 lines): `lake build` + `verify_lean.py --compiled --require-compiled` `[PASS]` (`0 sorry`, standard axioms; `shortWeierstrass_canonicalHeight_lower_bound` and `shortWeierstrass_torsion_card_bound` proved via `TruthMines.Core.NumberTheory.ABC` + local component annihilation). (checked: `Lean`)
- [/] Next step (final module): implement `UniformEllipticAndDelPezzoOne.lean` (Mordell-Weil sphere packing via `Packing.card_le` -> curve-uniform `O_eps(B^eps)` rational point bound + singular-fibre `O(B)` determinant/cusp bound -> surface-uniform `O_eps(B^{2+eps})` bound on smooth degree-1 del Pezzo surfaces), add `NOTICE` & `README.md`, run `check_prior_art.py` + `check_submission.py` + full `verify_lean.py`, and open Ready PR.
