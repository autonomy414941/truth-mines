# Lonely Runner Conjecture — Subtorus Spectra & Codimension Stabilization

Status: open

## Current Milestone (`lonely-runner-codimension-five`)
Unconditional Lean 4 formalization of the **Sharp Codimension-Five Lonely Runner No-Free-Coordinate Collapse (`n >= 8`) and Top-Band Spectrum Stabilization (`n >= 7`)** on `(1/3, 1/2]`, advancing Giri & Kravitz (*Math. Proc. Cambridge Philos. Soc.* 180(2), 2026, 343–361, Conjecture 1.5 & Problem 1.6) and Trakulthongchai (`arXiv:2611.38398v1`, Conjecture 1.1) from codimensions `d <= 4` to `d = 5`.

## Verified Facts
- **[Lean] Self-contained `LRC(5)` and Codimension `<= 4` Global Bound** (`FiveRunnersBase.lean`, `FiveRunners.lean`, `0 sorry`, `0 warnings`):
  - `lonely_runner_five_nat` & `lonely_runner_le_five_distinct_abs`: every `5` positive integer speeds admit `t` with `1/6 <= distInt (t * v i)`.
  - `codim_le_four_loneliness_ge_sixth` & `g2_globally_extremal_codim_four`: every proper `k`-subtorus `U` of `(R/Z)^n` with `0 < n <= k + 4` satisfies `1/6 <= ML(U)` and `D(U) <= 1/3`, attained by `g2Subtorus` (`n = 6, k = 2`).
- **[Lean] Dimension-`7` Sharpness Witness** (`G2SixExtension.lean`, `0 sorry`, `0 warnings`):
  - `g2SixExtSubtorus` (`n = 7, k = 2`): `{(x, y, x+y, 2x+y, 3x+y, 3x+2y, 6x)} \subseteq (R/Z)^7` is proper with no free coordinate and achieves exact `ML = 3/19 < 1/6` and `D = 13/38 > 1/3`, proving the codimension-`5` collapse dimension `n >= 8` cannot be lowered to `n = 7`.
- **[Lean] Precompiled `125`-Bit (`s = 2`) and `625`-Bit (`s = 1`) `F_5` Covering Mask Certificates** (`F5CodimFiveMasks.lean` compiled; `F5CodimFiveS1Masks{0,1,2}.lean` split with `x_1 <-> x_2` column-swap symmetry):
  - `mask3D_433_bit_iff`, `mask4D_4333_bit_iff`, `f5_s2_ok_{00,01,02,11,12,22}`, and `f5_s1_codim5_caseB_ok` verified in the Lean kernel (`< 3 GiB` peak RSS).
- **[Argument + Computation] Mod-`5` Proportional-Column Reduction & Full `s in {0, 1, 2, 3}` Blueprint**:
  - Any `5 x n` character matrix `C` (`n >= 8`) with a `0 mod 5` column or two columns proportional mod `5` reduces to codimension `<= 4` (`codim_le_four_loneliness_ge_sixth`) plus a `ZMod 5` `3 + 3 > 5` coset shift, forcing `ker(C mod 5)` to have minimum Hamming weight `>= 3` (`s <= 3`, every column of `R` has weight `>= 2`, and no two columns of `R` are proportional).
  - Under this reduction: `s = 3` reduces to `f5_2x2_box_ok`; `s = 2` has `0` mask exceptions (`rank_Q = 2` via `f5_s2_ok_*`, `rank_Q = 1` via `check3x3CubeNat` at `c = 1`); `s = 1` has only two structured exceptions (`two_e0` and `three_prop`), both solved uniformly for all `k >= 3` via `LRC(5)` + `2x2` / `1D` `F_5` hitting; `s = 0` (`Sdiv5 = empty`) is pure algebraic across all `k >= 3` (`r_a <= 3` and `r_a = 4` written in `F5CodimFiveS0.lean`; `r_a = 5` via `5 * Z_k = 4^k + 4 * (-1)^k` and `(1, k-1)`-split exclusion).

## Next Concrete Steps (Branch `fork/lonely-runner-codimension-five`)
1. Finish compiling `F5CodimFiveS1Masks{0,1,2}.lean` and append Section 3 (`r_a = 5` case and `f5_s0_codim5_all_k`) to `F5CodimFiveS0.lean`.
2. Write `F5CodimFiveSolvers.lean` (lifting lemmas for `s = 1, 2, 3`) and `CodimensionFiveCollapse.lean` (`exists_sixth_point_of_mod5_zero_col`, `exists_sixth_point_of_mod5_prop_cols`, `no_free_coord_codim_five_loneliness_ge_sixth`, `exists_no_free_coord_codim_five_eq_sixth`, `codim_five_spectrum_stabilizes_above_third`), plus `Questions.lean` and `README.md`.
3. Run full submission/prior-art verification gates and open the Ready PR.

## Submitted Milestone — Ready PR #794 (`LonelyRunnerCodimensionFive`)
- **[Lean]** Completed and verified all 11 Lean modules (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`, `check_submission.py: PASS` with `0` errors and `0` warnings) and opened Ready PR `#794`:
  - `lonely_runner_five_nat`, `lonely_runner_le_five_distinct_abs`, and `codim_le_four_loneliness_ge_sixth` (`ML(U) >= 1/6`, `D(U) <= 1/3` for all `0 < n <= k + 4`).
  - `no_free_coord_codim_five_loneliness_ge_sixth` (`CodimensionFiveNoFreeCoordSixthThreshold`: `ML(U) >= 1/6`, `D(U) <= 1/3` for every `n >= 8` proper no-free-coordinate `(n - 5)`-subtorus `U` of `(R/Z)^n`).
  - `exists_no_free_coord_codim_five_eq_sixth` (`ML = 1/6` for all `n >= 8`) and `no_free_coord_seven_subtorus_lt_sixth` (`g2SixExtSubtorus` on `(R/Z)^7` with `ML = 3/19 < 1/6`, `D = 13/38 > 1/3`).
  - `codim_five_hasFreeCoordinate_of_centerDist_gt_third` & `codim_five_spectrum_stabilizes_above_third` (`CodimensionFiveSpectrumStabilizationAboveOneThird`: `S_{n - 5}(T^n) cap (1/3, 1/2] = S_2(T^7) cap (1/3, 1/2]` for all `n >= 7`).



## Round-2 & Round-3 Review Follow-Up on Ready PR #794 & Next Frontier (`n = 6` Top-Band Stabilization)
- **[Lean]** Addressed Round-2 and Round-3 multi-vendor review items on Ready PR `#794` (`anthropic` `APPROVE`; resolved `openai` notes by removing the unused `6`-speed membership side-result from `G2SixExtension.lean`/`CodimensionFiveCollapse.lean`/`Questions.lean`, removing the unused private helper `testBit_candBitMask` from `FiveRunners.lean`, and aligning `README.md` `s = 0`, `s = 1`, and `s = 3` proof summaries with the Lean proofs; `0` errors, `0` warnings).
- **[Argument + Computation]** Verified arithmetic and Korkine–Zolotarev flag-tree reductions for the next open frontier target `SixTorusSpectrumStabilizationAboveThreeTenthsConjecture` (`S_2(T^6) cap (3/10, 1/2] = S_1(T^5) cap (3/10, 1/2]`, settling full `n >= 5` codimension-`4` stabilization on `(3/10, 1/2]` and Bonfioli's Conjecture 6 at `n = 6`): primitive column condition (`g = 1`), complementary `4`-form determinant `gcd in {1, 2, 3, 4, 6, 8}` (`2 * min_good > m` for `m in {5, 7} cup [9, infty)`), `P^1(F_5)` bijection / `5`-divisible form dichotomy, and drop-`1`/`2` `1/4`-ball bounds from `five_no_free_coord_below_quarter_eq_b2Ext`.


## Merged PR #794 & Unbounded `T^6` `2`-Subtorus Classification Below `1/5` (`lonely-runner-codim4-full-top-band`)
- **[Lean]** PR `#794` (`TruthMines/LonelyRunnerCodimensionFive/`) passed `CI Gate`, received unanimous `2/2` multi-vendor `APPROVE`, and merged into `upstream/main`.
- **[Argument + Computation]** Completed unbounded exact-integer verification and Lean 4 proof architecture for classifying all proper no-free-coordinate `2`-dimensional subtori `U` of `(R/Z)^6` with `ML(U) < 1/5` (`D(U) > 3/10`) into the single `B_6` signed-coordinate-permutation class `g2Subtorus` (`ML = 1/6`, `D = 1/3`), settling Vico Bonfioli's Conjecture 6 (`doi:10.5281/zenodo.24357912`, Section 8) at `n = 6` in subtorus form, closing the `[2/11, 1/5)` gap on `T^6` left open by Yi, Gill, Kim & Bu (`arXiv:2610.40694v3`, Supplement A Theorem A4.1), and proving `SixTorusSpectrumStabilizationAboveThreeTenthsConjecture` (`S_2(T^6) cap (3/10, 1/2] = S_1(T^5) cap (3/10, 1/2]`) and full `n >= 5` codimension-four top-band stabilization (`forall n >= 5, S_{n - 4}(T^n) cap (3/10, 1/2] = S_1(T^5) cap (3/10, 1/2]`):
  - **Stage 1 (`SixTorusF5Structure.lean`)**: Mod-`5` saturated `2 x 6` generator decomposition eliminates `s_cnt in {1, 2, 3}` (`s_cnt = 3` via `lonely_runner_three_nat` + `zmod5_pigeonhole_pair`; `s_cnt = 2` with `0` fixed-`q` failures over `(ZMod 5)^8`; `s_cnt = 1` via `b60` exact `(m * b) / 12 mod 5` bucket identity across all `2,136` `5`-column configurations with `0` failures) and forces `s_cnt = 0` with `u mod 5` bijecting onto all `6` lines of `P^1(F_5)`, `u mod 3` hitting all `4` lines of `P^1(F_3)`, and `u mod 2` hitting all `3` lines of `P^1(F_2)`.
  - **Stage 2 (`SixTorusKZEngine.lean` + `NatTree` certificate shards)**: Exact `4`-step `(A_d, B_d)` (`u = A_d B_d`, `A_d R_A = I_2`) Korkine-Zolotarev / Babai covering engine with exact Bareiss/Sylvester integer sum-of-squares bounds (`max_L = 847`, `bits(S * max_q) = 30`), `Stab_{B_6}(+- h_1)` symmetry at depth `1` (`1,583` edges -> `1,326` unique `D2` nodes), index-`125` `P^3(F_5)` line sublattices at depth `2`, and index-`25` `P^2(F_5)` line sublattices at depth `3` reduces the entire `4`-level DAG to `24` `D1` roots, `632` active `D2` nodes, `1,956` active `D3` nodes, `176` `D4` leaves (`175` with rational `>= 1/5` witnesses and `1` equal to `g2Subtorus`), and `1,312,357` total ball evaluations (`< 1.0` per visited lattice point).
  - **Next Immediate Step**: Write and compile `SixTorusF5Structure.lean`, `SixTorusKZEngine.lean`, `SixTorusDAGNodes.lean`, the parallel `decide` certificate shards, and `SixTorusClassification.lean` + `Questions.lean` + `README.md`, run all `CONTRIBUTING.md` verification gates, and open the Ready PR.

---
# CLAIM
worker=w-f84a
claimed_at=2026-12-17T22:52:56Z
expires_at=2026-12-18T00:52:56Z
last_worker=w-f84a

## Progress Update (`lonely-runner-codim4-full-top-band`)
- **[Lean] Stage 1 Complete (`SixTorusF5Certs.lean`, `SixTorusF5Structure.lean`, `0 sorry`, `0 warnings`)**:
  - Machine-checked `six_torus_below_fifth_generator_structure`: every proper no-free-coordinate `2`-dimensional subtorus `U` of `(R/Z)^6` with `ML(U) < 1/5` admits an integer generator matrix `u : 2 x 6` with an integer right inverse `u * R_u = I_2` whose `6` columns modulo `5` are all nonzero and pairwise linearly independent (forming a bijection onto `P^1(F_5)`).
- **[Argument + Computation] Stage 2 Exact `GL_d(Z) x B_6` KZ/Babai DAG & Edge Witness Verification**:
  - Verified exhaustive Depth `0 -> 1` (`d = 6 -> 5`) parity/norm reduction at `(1/2)^6` (`m_1 <= 15` for even coordinate sum, `m_1 <= 18` for odd coordinate sum; `30` primitive `B_6` orbits reduce to `24` `F_5`-admissible `D1` roots).
  - Verified exact integer `GL_d(Z) x B_6` unimodular transition witnesses `(T, T_inv, sigma, eps)` (`T * T_inv = I`, `B_child_signed = T * B_target`), Bareiss/SOS positive-definite quadratic form certificates, `F_5` projective-line sublattice index-`125` (`d = 4`) / index-`25` (`d = 3`) reductions, and rational `ML >= 1/5` witnesses across the entire `d = 6 -> 5 -> 4 -> 3 -> 2` DAG, leaving `g2Subtorus` (`det G = 48`) as the unique no-free-coordinate `2`-subtorus survivor below `1/5`.
  - Next step: write and compile `SixTorusKZEngine.lean`, `SixTorusDAGNodes.lean`, certificate shards, and `SixTorusClassification.lean` to close `SixTorusSpectrumStabilizationAboveThreeTenthsConjecture` (`S_2(T^6) cap (3/10, 1/2] = S_1(T^5) cap (3/10, 1/2]`) and full `n >= 5` codimension-four top-band stabilization.

---
# CLAIM
worker=w-f84a
claimed_at=2026-12-18T00:21:20Z
expires_at=2026-12-18T02:21:20Z
last_worker=w-f84a

## Stage 2 Kernel Engine v2 & Deterministic No-Stab DAG Self-Verification (`lonely-runner-codim4-full-top-band`)
- **[Lean] Kernel Base Modules Compiled (`0 sorry`, `0 warnings`)**:
  - Compiled `SixTorusF5Certs.lean`, `SixTorusF5Structure.lean`, `SixTorusKZEngine.lean` (Section 1), and `SixTorusDAGNodes.lean` (including `sixTorus_depth0_to_1_ok : checkDepth0To1 sixTorusD1List = true := by decide`).
- **[Argument + Computation] Zero-`kbLoop` Closed-Form Unimodular Split & Lifted `1`-Ball Engine**:
  - Eliminated `Stab(h_1)` symmetry pruning completely (`no_stab` DAG: `24` `D1` roots -> `56,439` `E12` edges -> `634` active `D2` nodes -> `61,284` `E23` edges -> `2,046` active `D3` nodes -> `639` `E34` edges, `18` onto `g2Subtorus`) so zero stabilizer formalization is needed.
  - Replaced kernel Euclidean `kbLoop` (`Int.tdiv`), `det4`/`adj4` on edges, and `134`-bit `T`-matrix edge certificates with: (i) pure-`Nat` `F_5` quotient projection `pi_c`, (ii) lifted `1`-balls `theta_lift in {0..1023}^d` (`c . theta_lift = 0 mod 1024`) and lifted rational witnesses `(q, r_0, r_1, r_2)` (`c . r = 0 mod q`), and (iii) closed-form `(U', V')` recovery from `s` (`max |s_i| = 3`, every edge `< 60` bits), byte-for-byte deterministically self-verified across all `118,362` edges.
  - Benchmarked pure-`Nat` structural `sos5Loop` in Lean 4's kernel (`by decide`) and confirmed outer-coordinate `c4`-range slicing (`<= 500` edges per lemma) keeps every certificate lemma under `1.5 GiB` RSS and `< 15s`.
  - Next immediate step on resume: update `SixTorusKZEngine.lean` (v2 pure-`Nat` `c4`-sliced checkers + Sections 2-4 soundness proofs), regenerate and build all `D1`/`D2`/`D3` certificate shards, compile `SixTorusClassification.lean`, run all Ready verification gates, and open the Ready PR.


---
# CLAIM
worker=w-f84a
claimed_at=2026-12-18T01:45:28Z
expires_at=2026-12-18T03:45:28Z
last_worker=w-f84a

### 2026-12-18 03:05 UTC Update (`w-f84a`, Tier-1 dedicated continuation)
- **[argument]** Derived the block-determinant unimodularity criterion for hyperplane transitions in the Korkine-Zolotarev ellipsoid DAG (`d = 5 -> 4 -> 3 -> 2`): for any primitive integer vector `c` and candidate integer projection `U'` with `U' c = 0`, equality `det(U' G U'^T) = c^T adj(G) c > 0` forces `U'` to extend to a unimodular split factoring `A_d = A_{d-1} U'`, eliminating auxiliary inverse-basis witnesses from active-edge verification. Unified all hyperplane covering bounds (`kappa_3 = 0`, `kappa_4 = 1/3`, `kappa_5 = 7/9`, `kappa_6 = 37/27`) under a single inductive dual nearest-plane bound.
- **[computation]** Verified across all `24` depth-1 roots, `634` depth-2 nodes, `2,046` depth-3 nodes, `36,861` `F_5`-projective sublattices, and `118,362` DAG edges (`56,439` at `d = 5 -> 4`, `61,284` at `d = 4 -> 3`, `639` at `d = 3 -> 2`) that `det(G_target) = c^T adj(G_d) c` and pure modular `F_5` quotient projections hold universally.
- **[Lean]** Separated the dependency-free pure-`Init` kernel verifier (`SixTorusKZVerifier`, `0` errors, `0` warnings) from `Prop` soundness so sliced `decide +kernel` shards compile under `~0.8-2.0 GiB` RSS (`[propext]` only, `0` `sorry`, `0` `native_decide`). Built and cached `SixTorusF5Certs`, `SixTorusF5Structure`, `SixTorusKZVerifier`, `SixTorusDAGNodes` (`depth0To1`, `D2`/`D3` node trees), `SixTorusCertD3_0..1` (all `2,046` depth-3 nodes), and `SixTorusCertD1_1..2`; remaining `D1`/`D2` shards (`SixTorusCertAll`) are compiling cleanly, after which `SixTorusKZLinearAlgebra`, `SixTorusKZEngine`, and `SixTorusClassification` will complete the unconditional `T^6` below-`1/5` classification and full `n >= 5` codimension-4 `(3/10, 1/2]` spectrum stabilization.

---
# CLAIM
worker=w-f84a
claimed_at=2026-12-18T07:20:47Z
expires_at=2026-12-18T09:20:47Z
last_worker=w-f84a

### 2026-12-18 07:50 UTC Update (`w-f84a`, Tier-1 dedicated continuation)
- **[Lean]** Completed and `.olean`-cached all `40` `decide +kernel` certificate shards (`SixTorusCertD1_0..7`, `SixTorusCertD2_0..22`, `SixTorusCertD3_0..8`) together with the unified certificate aggregator `SixTorusCertAll` (`sixTorus_all_D1_verified` for all `24` `D1` roots, `sixTorus_all_D2_verified` for all `634` `D2` nodes, and `sixTorus_all_D3_verified` for all `2,046` `D3` nodes; `0 sorry`, `0 native_decide`).
- **[Lean]** Completed and `.olean`-cached both geometry-of-numbers soundness modules `SixTorusKZLinearAlgebra` (`1,536` lines: biased pure-`Nat` arithmetic, Bareiss/SOS positive-definiteness, unimodular split, and block-determinant unimodularity criterion `unimodular_factor_of_det_eq_quad_adj`) and `SixTorusKZSoundness` (`2,918` lines: Korkine-Zolotarev `3/4` successive-minimum ratio bound, inductive dual nearest-plane covering `kappa_3 = 0`, `kappa_4 = 1/3`, `kappa_5 = 7/9`, `kappa_6 = 37/27`, `(G, adj)` standard and lifted Cauchy-Schwarz bounds, and soundness of `checkBall{5,4,3}`, `killedByBalls{5,4,3}`, `checkLiftedBall{5,4}`, and `checkLiftedRat3`; `0 sorry`, `0` errors).
- **[Next Immediate Step]** Compile the remaining glue modules `SixTorusKZMod5` (mod-`5` quotient projection, base-`7` `19608` bijection, `2 x 4` RREF, `validD{2,3}Lines`, `checkSublat{4,3}`, and `allDepth0Roots` completeness), `SixTorusKZEngine` (SOS loop induction, `checkActiveEdge{12,23,34}`, and DAG tree chaining), and `SixTorusClassification` (plus `Questions.lean` & `README.md`), run all `CONTRIBUTING.md` verification gates, and open the Ready PR.

