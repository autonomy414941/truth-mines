/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TruthMines.Core.MeasureTheory.GaugeTheory.InfiniteLattice
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNHaar

/-!
# Result Statement: Small-Curvature Stationary Isolation and Sharp `2 π²` Action Gap for 4D `SU(2)` Lattice Yang–Mills on `ℤ⁴`

Formalizes the infinite-volume 4D `SU(2)` Wilson lattice gauge defect action
`wilsonDefectActionZ4` on `ℤ⁴` (`SiteZ4 := Fin 4 → ℤ`), its manifold-intrinsic compactly
supported first-variation stationarity predicate `IsStationaryWilsonZ4`, and a quantitative
infinite-volume discrete small-curvature stationary isolation and sharp `2 π²` action-gap theorem
(`Claim.smallCurvatureStationaryActionGapSU2`) valid across all chiralities without topological-charge
or self-duality hypotheses.

## Mathematical Scope and Literature Context
- **Discrete Wilson action and pure-gauge structure on `ℤ⁴`**:
  **K. G. Wilson**, *Confinement of quarks*, Phys. Rev. D **10**, 2445–2459 (1974);
  **M. Lüscher**, *Topology of lattice gauge fields*, Commun. Math. Phys. **85**, 39–48 (1982).
- **Continuum 4D Yang–Mills small-curvature isolation and `2 π²` (`8 π²` in `|F|²/4` normalization)
  Bochner–Weitzenböck gap**:
  **J.-P. Bourguignon and H. B. Lawson**, *Stability and isolation phenomena for Yang–Mills fields*,
  Commun. Math. Phys. **79**, 189–230 (1981); **C. L. Shen**, Ann. Inst. H. Poincaré Sect. A **36**,
  1982; **K. K. Uhlenbeck**, Commun. Math. Phys. **83**, 11–29 (1982); **P. M. N. Feehan**,
  Adv. Math. **312**, 547–587 (2017); **M. J. Gursky, C. Kelleher, and J. Streets**, *Apriori bounds
  for four-dimensional Yang–Mills fields*, Calc. Var. PDE **57**, 141 (2018) (`arXiv:1708.01157`),
  Theorem 1.1 and Corollary 1.2. Continuum Bochner–Kato and removable-singularity proofs do not
  transfer directly to `ℤ⁴` lattice fields.
- **Large-defect stationary center-flip fluxon vs. non-stationary lattice dislocations**:
  **M. Kremer et al.**, *Topology on the lattice*, Nucl. Phys. B **285**, 1987 (§2, Table 2 and
  Eq. 2.10), construct the action-`12` single-link `ℤ₂` center-flip fluxon (`plaquetteDefectZ4 = 2`
  on 6 frustrated plaquettes), witnessing non-vacuity of `IsStationaryWilsonZ4 U ∧ ¬ IsPureGaugeZ4 U`
  at `δ_max = 2` and showing that a small-defect condition `< 2` is necessary for any stationary
  action floor above `12` (in particular for the sharp `2 π² ≈ 19.7392` small-curvature floor).
  Unlike non-stationary `O(a)` cooling dislocations studied in **D. J. R. Pugh and M. Teper**,
  Phys. Lett. B **224**, 159–165 (1989) and **T. DeGrand, A. Hasenfratz, and D. Zhu**, Nucl. Phys. B
  **475**, 321–338 (1996) (`hep-lat/9603015`), Clauses 2–4 below apply specifically to stationary
  configurations (`IsStationaryWilsonZ4 U`) in the small-plaquette-defect regime.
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

/-- **Small-Curvature Stationary Isolation and Sharp `2 π²` Action Gap for 4D `SU(2)` Lattice
Yang–Mills on `ℤ⁴`**:
1. *(Large-defect non-vacuity witness at `S_def = 12`, `δ_max = 2`)*: There exists a
   non-pure-gauge finite-action stationary `SU(2)` link configuration on `ℤ⁴` (the single-link
   `ℤ₂` center-flip fluxon of Kremer et al.) with exact Wilson defect action `12`, demonstrating
   non-vacuity of `IsStationaryWilsonZ4 U ∧ ¬ IsPureGaugeZ4 U` and showing that a small-defect
   bound `< 2` is necessary for any stationary action floor above `12`.
2. *(Quantitative small-curvature vacuum isolation below `12 π² / 11`)*:
   Every finite-action stationary `SU(2)` link configuration `U` on `ℤ⁴` with plaquette defect
   `plaquetteDefectZ4 U p ≤ 1 / 180000` everywhere and `wilsonDefectActionZ4 U ≤ 12 * π^2 / 11`
   is globally pure gauge (`IsPureGaugeZ4 U`).
3. *(Quantitative small-curvature vacuum isolation below the `ℤ₂` fluxon action `12`)*:
   Every finite-action stationary `SU(2)` link configuration `U` on `ℤ⁴` with plaquette defect
   `plaquetteDefectZ4 U p ≤ 1 / 500000` everywhere and `wilsonDefectActionZ4 U ≤ 12` is
   globally pure gauge (`IsPureGaugeZ4 U`).
4. *(Sharp all-chirality small-curvature stationary action floor `2 π²`)*:
   For every `ε > 0`, there exists `δ > 0` such that every non-pure-gauge finite-action stationary
   `SU(2)` link configuration `U` on `ℤ⁴` with `plaquetteDefectZ4 U p ≤ δ` everywhere satisfies
   `2 * π^2 - ε ≤ wilsonDefectActionZ4 U`. -/
def Claim.smallCurvatureStationaryActionGapSU2 : Prop :=
  (∃ U : LinkField (SUN 2),
      IsStationaryWilsonZ4 U ∧ ¬ IsPureGaugeZ4 U ∧ wilsonDefectActionZ4 U = 12) ∧
  (∀ U : LinkField (SUN 2),
      IsStationaryWilsonZ4 U →
      (∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ 1 / 180000) →
      wilsonDefectActionZ4 U ≤ 12 * Real.pi ^ 2 / 11 →
      IsPureGaugeZ4 U) ∧
  (∀ U : LinkField (SUN 2),
      IsStationaryWilsonZ4 U →
      (∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ 1 / 500000) →
      wilsonDefectActionZ4 U ≤ 12 →
      IsPureGaugeZ4 U) ∧
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ U : LinkField (SUN 2),
        IsStationaryWilsonZ4 U →
        ¬ IsPureGaugeZ4 U →
        (∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ) →
        2 * Real.pi ^ 2 - ε ≤ wilsonDefectActionZ4 U)

end TruthMines.Results.YangMills4DStationaryGap
