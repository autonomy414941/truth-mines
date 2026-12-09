# State: Lebesgue Universal Covering Upper-Bound & Lean 4 Formalization (`wip/lebesgue-universal-covering`)

## Current Frontier & Literature Baseline
- **Curated frontier (`frontier/curated.csv`)**: `0.8366 <= A <= 0.844093594386489758783`
  - Lower bound `0.8366`: Tejasvi Tomar (2026, `doi:10.5281/zenodo.24644666`), formalized in Lean 4 via 16,193,402 leaves across 75,061 modules; Efe Eren (Oct 2026, `doi:10.5281/zenodo.23711421`) reports `0.8368` in unformalized C++ (2,553,687 leaves).
  - Upper bound `0.844093594386489758783`: Gibbs (2018, `arXiv:1810.10089`, `0.8440935944`), tightened by Gonzalez (2026, `doi:10.5281/zenodo.21701519`) and `experiments/lebesgue-universal-covering/certify.py` at rational slant `s = 1.549400933602341879 deg`.
- **Recent preprint drift (`frontier/evidence.jsonl`, Dec 5, 2026)**:
  - Ali Uyar (`doi:10.5281/zenodo.24852139`): Python two-stage support-bisection certificate at `sigma = 1.57 deg`, symmetric endpoints `t_L = t_R = 0.42`, negative knot `kappa = -0.08`, dip ladder `0.000295 -> 0.00054` (49,891 tree nodes: 522 + 49,369), proving `A < 0.844087886357655`. Explicitly notes: (1) no Lean 4 formalization exists for any non-trivial upper bound, (2) constant-width completion and Gibbs's starting-cover theorem are assumed externally, and (3) any universal cover with area `< 0.844087` remains open.

## Key Mathematical Discoveries Verified This Turn

### 1. Algebraic Rational Half-Angle Slant (`k = tan(sigma / 2) = 137 / 10000`)
- Setting `k = 137 / 10000` (`sigma ≈ 1.56980 deg`) makes the entire slanted dodecagon/octagon construction (`v, z, reg, m, r, S, U, T, G, X, M, O, A, P, gamma(t)`) purely algebraic over `Q(sqrt(3))` via nested square roots, eliminating transcendental trig/atan series from the Lean 4 geometric definitions.
- Gibbs baseline area at `k = 137 / 10000`: `<= 0.844093601939450655` (`branch > 0`).

### 2. Off-Curve Reuleaux Pentagon Obstruction & Exact Critical Endpoint `t_*(k)`
- Any asymmetric wing extension `t_L > t_*(k)` (`t_*(137/10000) ≈ 0.4270`) fails against off-curve Reuleaux pentagons anchored at `q = O + t_0 (A - O) + eps * n_AO` for `t_*(k) < t_0 < t_L` and `0 < eps < delta(t_0)`:
  - Placement 1 violates `[A, R]` by `+eps > 0`;
  - Reflected placement `rho` lands `~eps` inside `gamma(t_0)`, which still violates the cut `[B, L]` by `delta(t_0) - eps > 0`;
  - Every third rotated placement fails the 4 necessary Sprague/`E_H` constraints once `t_0 > t_*(k)`.
- Conversely, whenever `t_R, t_L <= 0.425 < t_*(137/10000)`, every `t_0 >= t_L` lies on the uncut curve `gamma([t_L, 1])` so `rho`-placement succeeds for `eps > 0`, while every `t_0 < t_L` has a valid third rotated placement.

### 3. Positive-Knot Shift & Knot-Sweep Bootstrap Breaking `< 0.844087`
- Uyar placed the bend vertex `B = (1 - d)(O + kappa (A - O))` at **negative** `kappa = -0.08` (along the outward tangent ray past `O` over the curved `gamma` sector). At `eff_dip_at_O = 0.000454` (`d = 0.00054`), this yielded area `0.8440878864` at the cost of 49,891 nodes.
- Moving `kappa` onto `[O, A]` (**positive** `kappa in [-0.02, +0.08]`) at `t_R = t_L = 0.424` or `0.425` (`< t_* = 0.4270`) keeps the cut shallow near `[R, O]` while a long straight chord `B -> L = gamma(t_L)` shaves the convex bulge of `gamma([0, t_L])`:
  - `t = 0.424, kappa = -0.02, d = 0.00046` (`eff_dip_at_O = 0.000439`): strict convexity + `first_failure` + full adversarial suite (`worst = +1.67e-16`), **area `<= 0.844087765068123699`** (already strictly below `0.844087886357655` with shallower `O`-depth than Uyar!).
  - `t = 0.425, kappa = +0.04, d = 0.00046`: strict convexity + `first_failure` + full adversarial suite (`worst = +1.67e-16`), **area `<= 0.844086954551316534` (`< 0.844087`!)**.
  - `t = 0.425, kappa = +0.06, d = 0.00046`: strict convexity + `first_failure` + full adversarial suite (`worst = +1.67e-16`), **area `<= 0.844086692008033793` (`< 0.8440867`!)**.
  - `t = 0.425, kappa = +0.08, d = 0.00046`: strict convexity + `first_failure` + full adversarial suite (`worst = +1.67e-16`), **area `<= 0.844086429464751052` (`< 0.8440865`!)**.
- **Knot-Sweep Multi-Stage Bootstrap Principle**: Because every stage cover has the form `Omega_s = Gibbs \cap H(R_s -> B_s) \cap H(B_s -> L_s) \subseteq Gibbs`, Stage `s` validly bootstraps from any certified Stage `s-1` cover `Omega_{s-1} \subseteq Gibbs` (regardless of whether `(t_s, kappa_s, d_s)` shifts `kappa` rightward), partitioning `rho(K) \not\subseteq Omega_s` by excluded middle into `rho(K) \not\subseteq Omega_{s-1}` (`B-0`, crossing `chain_{s-1}`) and `rho(K) \subseteq Omega_{s-1} \setminus Omega_s` (`B-1`, crossing `path_s` with both `K, rho(K) \subseteq Omega_{s-1}`).
  - Stage 1 (`kappa_1 = -0.08, d_1 = 0.000295`, `eff_dip_at_O = 0.000248`) closes in **246 nodes**; Stage 2 (`kappa_2 = -0.08, d_2 = 0.000430`) closes in **3,745 nodes**; sweeping `kappa` in 3–4 gentle steps (`eff_dip_at_O: 0.00025 -> 0.00037 -> 0.00045 -> 0.00051`) keeps every stage compact for Lean 4 kernel replay (`decide +kernel`).

### 4. Unconditional First-Principles Lean 4 Architecture (`TruthMines/LebesgueUniversalCovering/`)
1. **Circumscribed Rational Convex Polygon (`P_final`)**: Replace the 6 circular arcs and retained `gamma([t_L, 1])` by `~80` exact rational tangent supporting half-planes (area overhead `< 2e-8`, preserving `< 0.844087`). Then `P_final` is a finite intersection of rational half-planes (`Convex R P_final` is immediate, and `MeasureTheory.volume P_final` is an exact rational triangulation sum via `PlanarArea.lean` — zero Green's theorem, zero `arcsin`, zero Taylor `Jet` calculus in Lean!).
2. **`Defs.lean`**: `IsUniversalCover`, `IsConstantWidthOne`, `supportFun`, planar rigid motions (`EuclideanSpace R (Fin 2) ≃ᵢ EuclideanSpace R (Fin 2)`), rational half-plane polygons.
3. **`ConstantWidthCompletion.lean`**: Self-contained Zorn + quadrant separation proof that every planar set of diameter `<= 1` embeds in a compact convex body `K` of constant width `1`, plus unique boundary contact `p - u \in K`.
4. **`SlantedOctagon.lean` & `GibbsPolygonalBaseline.lean`**: Pal's hexagon (`F(theta + pi/3) = -F(theta)` + IVT), BBG slanted octagon at `k = 137 / 10000`, Sprague tangent half-planes, `E_H` 3-case reflection/rotation lemma, and `A_H` rational tangent half-planes via the 4-circle chain `image(g)`.
5. **`CornerCutVerifier.lean` + Certificate Modules**: Pre-witnessed linear contractions and 2-ray polar cone witnesses verified by pure `decide +kernel` (zero `native_decide`, zero `sorry`), culminating in `@[open_question] theorem lebesgue_universal_cover_upper_bound`.

## Immediate Next Steps for Resuming Turn
1. Run `experiments/lebesgue-universal-covering/corner_cut_prover.py` to generate and freeze the compact multi-stage knot-sweep certificate tree achieving `< 0.844087` (with pre-witnessed 2-ray polar cones and exact rational circumscribed polygon `P_final` verified to have exact rational area `< 844087 / 1000000`).
2. Implement and kernel-verify the Lean 4 modules under `TruthMines/LebesgueUniversalCovering/` (`-DwarningAsError=true`, `check-lean-claim --standalone`).
3. Wire `Questions.lean`, `README.md`, `TruthMines.lean`, and `TruthMines/README.md`, pass `python3 -E -B tools/check_submission.py --diff main`, and promote to `review/lebesgue-universal-covering`.

## Verified Lean 4 Foundation Modules Committed (`TruthMines/LebesgueUniversalCovering/`)
All 8 core Lean 4 modules below (2,736 lines total) compile cleanly under `lean-mathlib -DwarningAsError=true` with `0` `sorry`, `0` `native_decide`, and zero broad `import Mathlib`:
1. `Defs.lean` (356 lines): `Plane`, `euc2EquivProd` (`MeasurePreserving`), `planarRigidMotion`, `adjointDir`, `IsDiameterAtMostOne`, `IsUniversalCover`, `supportFun` (attainment, subadditivity, positive homogeneity, continuity, rigid-motion transformation), `IsConstantWidthOne`.
2. `PlanarPolygonArea.lean` (398 lines): `RatHalfPlane`, `polyOfHalfPlanes` (`Convex ℝ`, `IsClosed`), cyclic sign-change lemma `exists_cyclic_step_nonpos`, `StarPolygonCert`, `verifyStarPolygon`, and exact rational Lebesgue measure bound `volume_polyOfHalfPlanes_lt_of_cert`.
3. `ConstantWidthCompletion.lean` (327 lines): Self-contained Zorn + orthogonal quadrant-separation proof of `exists_constantWidthOne_superset`, `antipodal_mem_and_unique_contact`, and `isUniversalCover_iff_forall_constantWidthOne`.
4. `SlantedOctagon.lean` (310 lines): `hexNorm`, `exists_inscribed_regularHexagon` (Pal 1920 via IVT + centering translation), `slashNorm`, and `exists_inscribed_slantedOctagon` (Baez-Bagdasaryan-Gibbs 2015 via 60-degree rotations).
5. `SegmentBounds.lean` (755 lines): Exact integer grid `gridS = 10^10`, `ValidIntPlane`, `validIntPlane_dichotomy`, continuous `ValidContactSystem` (`σ : Fin 5 → ℝ`, zero discretization gap), `RuleWitness`, `contractWithSteps_sound`, `PlaneSource`, 2-ray Farkas determinant `SupportWitness`, and `evalSupportUpper_sound`.
6. `RotationPlacement.lean` (212 lines): Hexagon circumradius bound `norm_le_inv_sqrt_three_of_inHexagon` (`‖p‖ ≤ 1 / √3`), rational half-angle parameterization `turnCos`/`turnSin`, exact algebraic factorization `turn_chord_interp_sq_le`, and `supportFun_rotTurnDir_interp`.
7. `TreeVerifier.lean` (146 lines): Polymorphic certificate tree `CertNode α` (`empty`, `leaf`, `splitVar`, `splitPlane`), `verifyCertNode`, and `verifyCertNode_sound`.
8. `PlacementVerifier.lean` (232 lines, Part 1): `modeSpec` (all 12 dihedral modes), `baseModeDir`, `placementMotion`, `fHex`, `mismatchReal`, `continuous_mismatchReal`, `mode_fHex_sum_eq_zero`, `centerTrans`, and `placementMotion_centered_hexNorm`.

## Exact Architectural Simplifications Discovered for Finalizing `< 0.844087` Next Turn
- **252-Node Pure-Exclusion Stage 0 (`A_H` without `Jet` calculus)**: Shifting 19 rational supporting tangent half-planes of `Arc5 + [A, O] + gamma([0, 1])` outward by `2e-6` yields a purely rational outer chain whose 190 segment pairs close in **252 pure-`'e'` nodes** (`CertNode PEmpty` via `TreeVerifier.lean`), completely eliminating `gamma(t)` and differential calculus from Lean 4.
- **Unified Tangent Witness Polytopes (`Arc1, Arc2, Arc3, Arc4, Arc6`)**: Using outward supporting tangents (not secant chords!) on all 5 unit-circle arcs, `Arc1` (`conv {z[6], v[4]}`), `Arc2` (`conv {v[4], z[7], z[8]}`), `Arc3` (`conv {v[0], z[11], z[0]}`), `Arc4` (`conv {z[2], v[2]}`), and `Arc6` (`conv {v[2], G}`, cut at `G` by the `Arc3` tangent at `G`) all follow from a single 5-line convex-hull tangent lemma.
- **Compact Straight-Chord-to-Positive-Knot Bootstrap (`< 0.8440865`)**: Bootstrapping through straight asymmetric chords (`C1: (0.20, 0.22)` = 49 nodes -> `C2: (0.31, 0.34)` -> `C3: (0.39, 0.424)`, area `< 0.8440867`) into the strictly nested positive-knot 1-bend (`t = 0.425, kappa = +0.08, dip = 0.00046`, all 3 vertices strictly inside `C3`, area `<= 0.84408643 < 0.844087`) shrinks the certificate by an order of magnitude compared to negative-knot sweeping.

## Next Turn Action Plan to Promote to `review/lebesgue-universal-covering`
1. Complete `PlacementVerifier.lean` Part 2 (`PlacementCert` fixed & multi-cell bracket IVT soundness) and `GibbsBaseline.lean` (`P_init` inscription + multi-stage `first_failure` bootstrap).
2. Export witnessed Lean certificate modules + rational tangent `P_final` (`StarPolygonCert` with area `< 844087 / 1000000`), write `MainBound.lean`, `Questions.lean`, and `README.md`, verify via `check-lean-claim --standalone` and `tools/check_submission.py --diff main`, clean `/tmp/leb_*`, and promote to `review/lebesgue-universal-covering`.
