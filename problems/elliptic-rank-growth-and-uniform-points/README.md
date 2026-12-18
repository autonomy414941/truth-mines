# Elliptic Rank Growth and Uniform Rational Points (`worker 12` / `w-7a2e`)

## Scope & Zero-Overlap Verification
- Method-specialized flagship deliverable (`TruthMines/EllipticRankGrowthAndUniformPoints/`) adapting internal algebraic/diophantine proof engines from MIT's Apache-2.0 readable edition (`AndrewVSutherland/alpoge-anon-claude`) to prove three external flagship results outside its 41+60 theorem list:
  1. **Elliptic Curve Rank Growth Conjecture & Mordell-Weil over Q** (`elliptic_rank_growth_conjecture`): `rank E(Q) = o(log rad(N_E))` and `|E(Q)/2E(Q)| <= C_eps rad(N_E)^eps`.
  2. **Curve-Uniform Sub-Polynomial Rational Point Bound on Smooth Planar/Weierstrass Elliptic Curves over Q**: `#{P in C(Q) : H(P) <= B} <= C_eps B^eps` uniformly in `C` (`arXiv:2401.04759v1`, Prop. 1.4).
  3. **Surface-Uniform `O_eps(B^{2+eps})` Rational Point Bound on Smooth Degree-1 del Pezzo Surfaces over Q**: `#{t in X(Q) : H_ac(t) <= B} <= C_eps B^{2+eps}` uniformly in `X` (`arXiv:2401.04759v1`, Thm. 1.2 for `d = 1` & Sec. 8).

## Checkpoints on `elliptic-rank-growth-and-uniform-points`
- [x] `DualNumberMinpolyRigidity.lean` (2,512 lines): `lake build` + `verify_lean.py` `[PASS]` (`0 sorry`, standard axioms).
- [x] `UnramifiedFieldCount.lean` (2,696 lines): `lake build` + `verify_lean.py` `[PASS]` (`0 sorry`, standard axioms).
- [x] `HalvingFieldAndRankGrowth.lean` (2,800 lines, commit `ae7868efbd`): `lake build` + `verify_lean.py` `[PASS]` (`0 sorry`, standard axioms; `elliptic_rank_growth_conjecture` proved).
- [/] `CanonicalHeightLowerBound.lean`: assembling canonical height lower bound & uniform torsion cardinality engine from `TruthMines.Core.NumberTheory.ABC` + local component/Arakelov resultant machinery.
- [ ] `UniformEllipticAndDelPezzoOne.lean`, `NOTICE`, `README.md`, private-visibility audit, rebase onto `upstream/main`, full submission gates, and Ready PR.
