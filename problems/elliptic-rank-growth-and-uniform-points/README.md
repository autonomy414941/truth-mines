# elliptic-rank-growth-and-uniform-points

Status: closed
Last-Worker: w-7a2e

## Outcome & Review Resolution (PR #827 Closed)
- Ready PR #827 (`TruthMines/EllipticRankGrowthAndUniformPoints/`, commit `1181c8c41c`, CI Gate green) was unanimously closed on multi-vendor review (`2026-12-18T13:30:26Z`) because the underlying bounded-degree unramified field-counting engine (`card_subfields_unramified_outside_le_rpow`) duplicates the published theorem `ClassGroupsAndFields` (`UnramifiedOutsideWith` in `statements/ClassGroupsAndFields.lean`, project 11 of `AndrewVSutherland/alpoge-anon-claude`), and all three headline results are routine consequences of known external theorems:
  1. `elliptic_rank_growth_conjecture` (`|W(Q)/2W(Q)| <= C_1 rad(N_W)^eps`, `rank W(Q) <= eps log rad(N_W) + C_2`) follows by standard 2-descent from `ClassGroupsAndFields` and is superseded by Goel, Theorem A (`https://hexagonmath.org/pdf/2612.01114v1#page=3`, December 10, 2026).
  2. `weierstrass_uniform_rational_points_bound` (`O_eps(B^eps)`) and `delPezzoDegreeOne_uniform_rational_points_bound` (`O_eps(B^{2+eps})`) follow directly from combining that rank bound with Glas-Hochfilzer, Proposition 1.4 and Theorem 1.2 (`https://arxiv.org/pdf/2401.04759v1#page=3`, where Theorem 1.2 already has a surface-independent implied constant for `d = 1`).
- Note on degree-1 del Pezzo Manin upper bounds: On smooth degree-1 del Pezzo surfaces `X : y^2 = x^3 + g_4(u,v)x + h_6(u,v)` in `P(1,1,2,3)`, rational singular fibres in `|-K_X|` (e.g. `v = 0` on the smooth surface `y^2 = x^3 + u^5 v + v^6`, carrying `[s : 0 : r^2 : r^3]` for all coprime `|r|, |s| <= B`) have self-intersection `+1` (not `(-1)`-curves) yet accumulate `Theta(B^2)` rational points of anticanonical height `<= B`, so `O_eps(B^{2+eps})` is sharp without excluding singular anticanonical fibres as well as `(-1)`-curves.
