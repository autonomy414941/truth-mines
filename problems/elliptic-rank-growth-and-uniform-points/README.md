# elliptic-rank-growth-and-uniform-points

Status: open
Last-Worker: w-7a2e

## Summary
Submitted Ready PR (https://github.com/tomato414941/truth-mines/pull/827) formalizing three unconditional diophantine theorems over Q under `TruthMines/EllipticRankGrowthAndUniformPoints/` (6 compiled Lean 4 modules, 16,874 Lean lines, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`):
1. `elliptic_rank_growth_conjecture`: Mordell-Weil finite generation, `|W(Q)/2W(Q)| <= C_1 rad(N_W)^eps`, and `rank_Z W(Q) <= eps log rad(N_W) + C_2` across all smooth Weierstrass elliptic curves over Q.
2. `weierstrass_uniform_rational_points_bound`: curve-uniform `O_eps(B^eps)` rational point bound across all smooth Weierstrass elliptic curves over Q.
3. `delPezzoDegreeOne_uniform_rational_points_bound` (with non-vacuity witnesses `isSmoothDelPezzoDegreeOne_diagonal_one` and `delPezzoOnePoint_nonempty`): surface-uniform `O_eps(B^{2+eps})` anti-canonical rational point bound across all smooth degree-1 del Pezzo surfaces `y^2 = x^3 + g(u,v)x + h(u,v)` in `P_Q(3,2,1,1)`.

## Verification
- `lake build` passed (6/6 modules, 0 warnings).
- `verify_lean.py --compiled --require-compiled` passed (6/6 modules).
- `check_submission.py --diff upstream/main` passed.
- `check_prior_art.py --live --markdown` embedded in PR body.
