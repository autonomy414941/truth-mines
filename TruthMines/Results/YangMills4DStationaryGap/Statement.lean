/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TruthMines.Core.MeasureTheory.GaugeTheory.InfiniteLattice
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNHaar

/-!
# Result Statement: `2 π²` Small-Curvature Asymptotic Lower Bound, Quantitative Small-Defect Isolation, and Minimal Stationary Attainment for 4D `SU(2)` Lattice Yang–Mills on `ℤ⁴`

Formalizes the infinite-volume 4D `SU(2)` Wilson lattice gauge defect action
`wilsonDefectActionZ4` on `ℤ⁴` (`SiteZ4 := Fin 4 → ℤ`), its manifold-intrinsic compactly
supported first-variation stationarity predicate `IsStationaryWilsonZ4`, and three linked
classical stationary theorems (`Claim.smallCurvatureStationaryActionGapSU2`) valid across all
chiralities without topological-charge, self-duality, or Morse-index hypotheses: quantitative
small-defect vacuum isolation up to macroscopic total defect action `12 π² / 11` (Clause 2),
an all-chirality `2 π²` small-curvature asymptotic lower bound matching the continuum
one-instanton constant (Clause 3), and unconditional global attainment of the minimal
non-trivial stationary Wilson defect action on `ℤ⁴` (Clause 5), supported by the `S_def = 12`
center-flip non-vacuity witness (Clause 1) and an explicit-constant supporting action floor
`(1 / 180000 : ℝ) < wilsonDefectActionZ4 U` derived from Clause 2 (Clause 4).

## Mathematical Scope and Literature Context
- **Discrete Wilson action and pure-gauge structure on `ℤ⁴`**:
  **K. G. Wilson**, *Confinement of quarks*, Phys. Rev. D **10**, 2445–2459 (1974);
  **M. Lüscher**, *Topology of lattice gauge fields*, Commun. Math. Phys. **85**, 39–48 (1982).
- **Continuum 4D classical Yang–Mills small-curvature isolation and one-instanton threshold**:
  **J.-P. Bourguignon and H. B. Lawson**, *Stability and isolation phenomena for Yang–Mills fields*,
  Commun. Math. Phys. **79**, 189–230 (1981); **C. L. Shen**, Math. Z. **180**, 69–77 (1982);
  **K. K. Uhlenbeck**, Commun. Math. Phys. **83**, 11–29 (1982); **P. M. N. Feehan**, *Energy gap
  for Yang–Mills connections, I: Four-dimensional closed Riemannian manifolds*, Adv. Math. **296**,
  55–84 (2016); **M. J. Gursky, C. L. Kelleher, and J. Streets**, *A conformally invariant gap
  theorem in Yang–Mills theory*, Commun. Math. Phys. **361**(3), 1155–1167 (2018)
  (`arXiv:1708.01157`, Theorem 1.1, §3.2, Corollary 1.2 Eq. (1.4) for non-instanton stationary
  `SU(2)` connections on `S⁴`, and Corollary 1.3 for Yang–Mills flow on trivial bundles,
  establishing the continuum one-instanton energy threshold `16 π²` in their `-tr(AB)/2` and
  `|dx¹²|² = 2` convention, corresponding to `8 π²` in standard `|F|²/4` physics normalization and
  `2 π²` in the normalized lattice plaquette defect `1 - Re(tr U_p)/2`). While qualitative
  non-sharp small-energy isolation arguments admit discrete `ℤ^d` analogues (see Yates
  `doi:10.5281/zenodo.25556265` and `doi:10.5281/zenodo.25561251` below), continuum
  sharp-constant (`2 π²`) refined-Kato, conformal-Yamabe, and removable-singularity proofs do not
  transfer directly to discrete `SU(2)` parallel transport on `ℤ⁴`.
- **Discrete lattice stationary prior art and role of supporting Clause 4**:
  **B. Yates**, *An interior curvature estimate for critical points of the SU(2) lattice Yang–Mills
  action, and minimizers with nearly parallel vector fields on the boundary*, Zenodo preprint
  (`2026-12-23`, `https://zenodo.org/records/25556265`, `doi:10.5281/zenodo.25556265`, Theorem 3
  and Lemma 6) proves for `d ∈ {3, 4}` (via an exact adjoint-transport covariant discrete Laplace
  equation for `φ_{ij} = Im W_{ij}` and a discrete Schoen/Nakajima mean-value inequality) that there
  exist non-explicit constants `ε₁ > 0` and `C` such that every stationary `SU(2)` field on the
  cube `Q_R = {x ∈ ℤ^d : |x|_∞ ≤ R}` with `E := R^(4-d) ∑_{p ⊂ Q_R} |1 - W_p|² ≤ ε₁` satisfies
  `|1 - W_p| ≤ C √E (R - |x|_∞)^(-2)` without stability, chirality, or separate small-plaquette
  hypotheses. In `d = 4`, `|1 - W_p|² = 2 · plaquetteDefectZ4 U p`, so `E ≤ 2 · wilsonDefectActionZ4 U`;
  if `2 · wilsonDefectActionZ4 U ≤ ε₁` on `ℤ⁴`, letting `R → ∞` forces `W_p = 1` everywhere (pure
  gauge), already yielding the qualitative small-total-action isolation content of Clause 4 with a
  non-explicit constant `ε₁ / 2`. Related discrete small-norm and covariant Weitzenböck/div-curl
  results appear in **B. Yates**, *Uniqueness of stationary lattice gauge fields with small critical
  norm* (`https://zenodo.org/records/25552076`, `doi:10.5281/zenodo.25552076`, showing stationary
  fields on `ℤ^d`, `d ≥ 3`, with small global `ℓ²` link-logarithm norm are pure gauge) and
  **B. Yates**, *A gauge-free div-curl estimate for lattice connections of small critical curvature*
  (`https://zenodo.org/records/25561251`, `doi:10.5281/zenodo.25561251`, Lemma 2 and Corollary 4,
  giving a 1-form covariant Weitzenböck identity and `d = 4` `SU(2)` div-curl coercivity under local
  Wilson action `≤ 1 / 2000`; cf. **L. Eriksson**, `doi:10.5281/zenodo.25245361`, Theorem 3.1(a),
  and **B. Yates**, `doi:10.5281/zenodo.25561414`). Accordingly, Clause 4 (`1 / 180000 < S_def(U)`)
  serves here strictly as an explicit-constant, kernel-checked supporting step derived from Clause 2
  to exclude zero-action limits in Clause 5. On **`ℤ³` (`d = 3`)**, **B. Yates**, *Stationary
  SU(2) lattice gauge fields of bounded action and index: curvature decay and profile decomposition*
  (`https://zenodo.org/records/25552228`, `doi:10.5281/zenodo.25552228`, Theorem 3 and Corollary 4)
  proves profile decomposition and minimal non-flat action attainment under a **Morse-index bound
  `ind(U) ≤ m`** using `ℝ³` finite-index rigidity; Clause 5 instead treats **scale-critical
  dimension `d = 4` (`ℤ⁴`) with no Morse-index bound**, ruling out diffuse vanishing via Clause 3's
  `2 π² > 12` small-curvature barrier.
- **Discrete center-flip witness, `12 π² / 11` small-defect isolation, and `2 π²` asymptotic bound**:
  Flipping a single link at the origin to `-I₂ ∈ Z(SU(2))` and setting all other links to `I₂`
  produces a direct non-pure-gauge stationary `SU(2)` configuration on `ℤ⁴` with `plaquetteDefectZ4 = 2`
  on the 6 incident plaquettes and exact Wilson defect action `12` (Clause 1), witnessing
  non-vacuity of `IsStationaryWilsonZ4 U ∧ ¬ IsPureGaugeZ4 U` and showing that a small-defect
  bound `< 2` is necessary for any stationary action lower bound above `12` (in particular for
  `2 π² ≈ 19.7392`). In the small-defect regime, **M. García Pérez, A. González-Arroyo, J. Snippe,
  and P. van Baal**, *Instantons from over-improved cooling*, Nucl. Phys. B **413**, 535–552 (1994)
  (`arXiv:hep-lat/9309009`, §1 and Eq. (19) at `ε = 1`) show that smooth discretized instantons of
  scale `ρ ≫ a` have standard Wilson action below the continuum one-instanton value by an
  `O((a/ρ)²)` lattice-artefact term (`8 π² {1 - (1/5)(a/ρ)² + …}`), causing standard Wilson cooling
  to shrink smooth instantons into non-stationary lattice dislocations (**D. J. R. Pugh and
  M. Teper**, Phys. Lett. B **224**, 159–165 (1989); **T. DeGrand, A. Hasenfratz, and D. Zhu**,
  Nucl. Phys. B **475**, 321–338 (1996), `arXiv:hep-lat/9603015`). Clause 2 establishes gauge-invariant
  small-defect vacuum isolation up to macroscopic total action `12 π² / 11 ≈ 10.767` under
  `plaquetteDefectZ4 U p ≤ 1 / 180000` (where `12 π² / 11` is an explicit rational multiple of `π²`
  certified inside the `< 1` contraction range of the `r = 4/5` Laplace-box `L³` Gagliardo–Nirenberg
  estimate, rather than an external literature constant), and Clause 3 establishes the one-sided
  asymptotic small-curvature lower bound `2 π² - ε ≤ wilsonDefectActionZ4 U` as `δ → 0⁺`. Both
  Clauses 2 and 3 may be vacuously satisfied by non-pure-gauge configurations if no non-pure-gauge
  stationary Wilson field exists at small pointwise defect `δ`, and optimality of `2 π²` on `ℤ⁴` is
  not claimed. Combining Clause 1 (`S_def = 12`), Clause 3 (`2 π² > 12`), and the supporting floor
  of Clause 4 yields unconditional global attainment of the minimal non-trivial stationary Wilson
  defect action on `ℤ⁴` (`∈ (1 / 180000, 12]`, Clause 5) via discrete concentration-compactness
  modulo `ℤ⁴` translations without Morse-index restrictions. All results concern deterministic
  classical critical points of `wilsonDefectActionZ4` rather than quantum spectral gaps of
  finite-`β` Gibbs measures.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory

/-- Positively oriented elementary plaquettes `(x, μ, ν)` on `ℤ⁴` with `0 ≤ μ < ν < 4`,
matching `TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D` in infinite volume. -/
abbrev PlaquetteZ4 : Type :=
  { p : SiteZ4 × Fin 4 × Fin 4 // p.2.1 < p.2.2 }

/-- Oriented plaquette holonomy
`U_p = U(x, μ) * U(x + e_μ, ν) * U(x + e_ν, μ)⁻¹ * U(x, ν)⁻¹` on `ℤ⁴`,
matching `TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy`. -/
def plaquetteHolonomyZ4 {G : Type*} [Group G] (U : LinkField G) (p : PlaquetteZ4) : G :=
  U (p.1.1, p.1.2.1) * U (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) *
    (U (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1))⁻¹ * (U (p.1.1, p.1.2.2))⁻¹

/-- Normalized elementary Wilson plaquette defect `1 - Re(tr U_p) / N ∈ [0, 2]` on `ℤ⁴`,
matching the summand of `TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction`. -/
noncomputable def plaquetteDefectZ4 {N : ℕ} (U : LinkField (SUN N)) (p : PlaquetteZ4) : ℝ :=
  1 - (plaquetteHolonomyZ4 U p).1.trace.re / (N : ℝ)

/-- Finite total Wilson defect action condition on `ℤ⁴`. -/
def HasFiniteWilsonActionZ4 {N : ℕ} (U : LinkField (SUN N)) : Prop :=
  Summable (plaquetteDefectZ4 U)

/-- Infinite-volume unscaled 4D Wilson defect action `S_def(U) = ∑'_{p ∈ P(ℤ⁴)} (1 - Re(tr U_p)/N)`. -/
noncomputable def wilsonDefectActionZ4 {N : ℕ} (U : LinkField (SUN N)) : ℝ :=
  ∑' p : PlaquetteZ4, plaquetteDefectZ4 U p

/-- Global pure-gauge equivalence to the trivial vacuum link configuration `1` on `ℤ⁴`
under `TruthMines.Core.MeasureTheory.GaugeTheory.gaugeTransformZ4`. -/
def IsPureGaugeZ4 {G : Type*} [Group G] (U : LinkField G) : Prop :=
  ∃ g : SiteZ4 → G, U = gaugeTransformZ4 g (fun _ => 1)

/-- Manifold-intrinsic first-variation stationarity for the 4D Wilson defect action on `ℤ⁴`:
`U` has summable plaquette defect and `t ↦ wilsonDefectActionZ4 (γ t)` has zero derivative at
`t = 0` along every finitely-supported `SUN N`-valued curve `γ` through `U` whose matrix entries
are differentiable at `t = 0`. -/
def IsStationaryWilsonZ4 {N : ℕ} (U : LinkField (SUN N)) : Prop :=
  HasFiniteWilsonActionZ4 U ∧
    ∀ γ : ℝ → LinkField (SUN N),
      γ 0 = U →
      (∃ S : Finset LinkZ4, ∀ (t : ℝ) (e : LinkZ4), e ∉ S → γ t e = U e) →
      (∀ (e : LinkZ4) (i j : Fin N), DifferentiableAt ℝ (fun t : ℝ => (γ t e).1 i j) 0) →
      HasDerivAt (fun t : ℝ => wilsonDefectActionZ4 (γ t)) 0 0

/-- **`2 π²` Small-Curvature Asymptotic Lower Bound, Quantitative Small-Defect Isolation, and
Minimal Stationary Attainment for 4D `SU(2)` Lattice Yang–Mills on `ℤ⁴`**:
1. *(Large-defect non-vacuity witness at `S_def = 12`, `δ_max = 2`)*: There exists a
   non-pure-gauge finite-action stationary `SU(2)` link configuration on `ℤ⁴` (the direct
   single-link `ℤ₂` center-flip configuration) with exact Wilson defect action `12`, demonstrating
   non-vacuity of `IsStationaryWilsonZ4 U ∧ ¬ IsPureGaugeZ4 U` and showing that a small-defect
   bound `< 2` is necessary for any stationary action lower bound above `12`.
2. *(Quantitative small-defect vacuum isolation up to `12 π² / 11`)*:
   Every finite-action stationary `SU(2)` link configuration `U` on `ℤ⁴` with plaquette defect
   `plaquetteDefectZ4 U p ≤ 1 / 180000` everywhere and `wilsonDefectActionZ4 U ≤ 12 * π^2 / 11`
   is globally pure gauge (`IsPureGaugeZ4 U`), where `12 π² / 11` is an explicit `r = 4/5`
   contraction threshold (possibly vacuously satisfied by non-pure-gauge fields if none exist at
   `δ ≤ 1 / 180000`).
3. *(All-chirality `2 π²` small-curvature asymptotic lower bound)*:
   For every `ε > 0`, there exists `δ > 0` such that every non-pure-gauge finite-action stationary
   `SU(2)` link configuration `U` on `ℤ⁴` with `plaquetteDefectZ4 U p ≤ δ` everywhere satisfies
   `2 * π^2 - ε ≤ wilsonDefectActionZ4 U` (possibly vacuous at small `δ` if no such non-pure-gauge
   stationary field exists).
4. *(Explicit-constant supporting stationary action floor for global attainment)*:
   Every non-pure-gauge finite-action stationary `SU(2)` link configuration `U` on `ℤ⁴` satisfies
   `(1 / 180000 : ℝ) < wilsonDefectActionZ4 U` (an explicit-constant corollary of Clause 2 used to
   exclude zero-action limits in Clause 5; qualitatively with a non-explicit threshold this also
   follows by letting `R → ∞` in B. Yates, `doi:10.5281/zenodo.25556265`, Theorem 3).
5. *(Unconditional global attainment of minimal non-trivial stationary action on `ℤ⁴`)*:
   There exists a non-pure-gauge finite-action stationary `SU(2)` link configuration `U_min` on
   `ℤ⁴` attaining the global infimum of `wilsonDefectActionZ4` over all non-pure-gauge stationary
   `SU(2)` configurations (with no Morse-index restriction), satisfying
   `(1 / 180000 : ℝ) < wilsonDefectActionZ4 U_min` and `wilsonDefectActionZ4 U_min ≤ 12`. -/
def Claim.smallCurvatureStationaryActionGapSU2 : Prop :=
  (∃ U : LinkField (SUN 2),
      IsStationaryWilsonZ4 U ∧ ¬ IsPureGaugeZ4 U ∧ wilsonDefectActionZ4 U = 12) ∧
  (∀ U : LinkField (SUN 2),
      IsStationaryWilsonZ4 U →
      (∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ 1 / 180000) →
      wilsonDefectActionZ4 U ≤ 12 * Real.pi ^ 2 / 11 →
      IsPureGaugeZ4 U) ∧
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ U : LinkField (SUN 2),
        IsStationaryWilsonZ4 U →
        ¬ IsPureGaugeZ4 U →
        (∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ) →
        2 * Real.pi ^ 2 - ε ≤ wilsonDefectActionZ4 U) ∧
  (∀ U : LinkField (SUN 2),
      IsStationaryWilsonZ4 U →
      ¬ IsPureGaugeZ4 U →
      (1 / 180000 : ℝ) < wilsonDefectActionZ4 U) ∧
  (∃ U_min : LinkField (SUN 2),
      IsStationaryWilsonZ4 U_min ∧
      ¬ IsPureGaugeZ4 U_min ∧
      (1 / 180000 : ℝ) < wilsonDefectActionZ4 U_min ∧
      wilsonDefectActionZ4 U_min ≤ 12 ∧
      ∀ U : LinkField (SUN 2),
        IsStationaryWilsonZ4 U →
        ¬ IsPureGaugeZ4 U →
        wilsonDefectActionZ4 U_min ≤ wilsonDefectActionZ4 U)

end TruthMines.Results.YangMills4DStationaryGap
