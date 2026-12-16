# Shifted Mixed Lonely Runner Parameter Spaces (Jensen 2026, Open Question 5)

Status: closed
Closed reason: out-of-scope (self-defined space, PR #619 closed under AGENTS.md/REVIEW.md).
Branch: shifted-mixed-lonely-runner
PR: tomato414941/truth-mines#619 (CLOSED)

## Target & Review Obstruction

Alathea Jensen, *Mixed thresholds in the Lonely Runner Conjecture*, `arXiv:2605.27941v1` (May 27, 2026), Section 5, Open Question 5 (p. 21).

- `[argument]` Independent multi-vendor review adjudicated `CLOSE` on PR `#619` (`ce3d546f1d`) under `AGENTS.md` / `REVIEW.md` items 1–3:
  1. Verbatim Question 5 in `arXiv:2605.27941v1` Section 5 asks only: *"Can the zonotopal covering-radius methods used for shifted lonely runner problems be adapted to mixed thresholds?"* (it does not define `SMLPS_k` or ask how arbitrary initial positions transform `MLPS_k`).
  2. The mixed-zonotope torus-covering equivalence (`holdsShiftedMixedLRCOn_iff_mixedZonotope_covers_torus`) is a routine per-coordinate orthotope generalization of Henze–Malikiosis (2017) and Alcantara–Criado–Santos (`arXiv:2506.13379`, Proposition 2.4).
  3. The structural theorems on `SMLPS_k` (`SMLPS_2 = MLPS_2`, `SMLPS_k ⊂ MLPS_k`, `c_3 ∉ convexHull(SMLPS_3 \ {c_3})`, and `¬ Convex ℝ SMLPS_k` for `k ≥ 3`) concern a space introduced by the PR rather than an external open conjecture or record, so rewording cannot lift the PR above the significance bar.

## Reusable Formalized Machinery (Preserved on Fork Branch `shifted-mixed-lonely-runner`)

- `[Lean]` `exists_unimodularKernelProj_of_gcd_eq_one` and `holdsShiftedMixedLRCOn_iff_mixedZonotope_covers_torus` (`ShiftedZonotope.lean`): unimodular integer kernel projection and mixed-zonotope torus-covering equivalence (`0 sorry`, `0 native_decide`, standard axioms only).
- `[Lean]` `classical_lrc_three_mem_smlps` (`ShiftedThreeDim.lean`) and shifted periodic-intersection measure bounds (`ShiftedNonConvex.lean`), reusable if paired with a genuinely qualifying external open problem (e.g., an open case of the Lonely Runner Conjecture or Shifted Lonely Runner Conjecture).
