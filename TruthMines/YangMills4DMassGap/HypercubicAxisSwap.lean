module

public import TruthMines.YangMills4DMassGap.CenterVortexDecay
public import TruthMines.YangMills4DMassGap.WilsonLoopLogConvexity

/-!
# 4D Hypercubic `(0 ↔ 1)` Duality, Isotropic Two-Axis Wilson-Loop Decay, and Temporal OS Positivity

Establishes measure- and action-preserving `(0 ↔ 1)` hypercubic axis-swap duality on 4D periodic
`SU(N)` (`N ≥ 2`) Wilson lattice gauge theory across **all couplings `β`**:
- Exchanging spacetime axes `0 ↔ 1` via `pullSwap01` preserves both `configHaar` and `wilsonAction β`
  while conjugating `rectWilsonLoop x₀ R T` to `star (rectWilsonLoop x₀' T R)`
  (`wilsonExpectationC_rectWilsonLoop_swap01`);
- Combining spatial and temporal `ℤ_N` center-vortex factorizations yields the isotropic two-axis
  all-`β` exponential perimeter/temporal bound (`norm_wilsonExpectationC_rectWilsonLoop_le_min`):
  `‖⟨W_{R×T}⟩_{N, L, β}‖ ≤ min ((1 - e^{-12β})^R, (1 - e^{-12β})^T)` for all `1 ≤ R < L 0`,
  `1 ≤ T < L 1`, `N ≥ 2`, and `β ≥ 0`;
- Transfers OS reflection positivity and three-point log-convexity to the temporal direction
  (`rectWilsonLoop_even_temporal_expectation_nonneg`, `rectWilsonLoop_temporal_expectation_logConvex`)
  whenever `L 1 = 2 * M₁`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix


/-! ## Section 1: Measure- and Action-Preserving `(0 ↔ 1)` Hypercubic Swap Duality -/

/-- Torus side-length tuple with axes `0` and `1` exchanged. -/
abbrev swapDim01 (L : Fin 4 → ℕ) : Fin 4 → ℕ :=
  fun μ => L ((Equiv.swap (0 : Fin 4) 1).symm μ)

instance instNeZeroSwapDim01 {L : Fin 4 → ℕ} [h : ∀ μ, NeZero (L μ)] (μ : Fin 4) :
    NeZero (swapDim01 L μ) :=
  h ((Equiv.swap (0 : Fin 4) 1).symm μ)

/-- Coordinate equivalence `Site4D L ≃ Site4D (swapDim01 L)` exchanging axes `0 ↔ 1`. -/
def swapSite01Equiv (L : Fin 4 → ℕ) : Site4D L ≃ Site4D (swapDim01 L) :=
  Equiv.piCongrLeft' (fun μ : Fin 4 => ZMod (L μ)) (Equiv.swap (0 : Fin 4) 1)

/-- Link equivalence `Link4D L ≃ Link4D (swapDim01 L)` exchanging axes `0 ↔ 1`. -/
def swapLink01Equiv (L : Fin 4 → ℕ) : Link4D L ≃ Link4D (swapDim01 L) :=
  Equiv.prodCongr (swapSite01Equiv L) (Equiv.swap (0 : Fin 4) 1)

/-- Pullback measurable equivalence `GaugeConfig N (swapDim01 L) ≃ᵐ GaugeConfig N L` under `0 ↔ 1`. -/
noncomputable def pullSwap01 (N : ℕ) (L : Fin 4 → ℕ) :
    GaugeConfig N (swapDim01 L) ≃ᵐ GaugeConfig N L :=
  MeasurableEquiv.piCongrLeft (fun _ : Link4D L => SUN N) (swapLink01Equiv L).symm

theorem pullSwap01_apply {N : ℕ} {L : Fin 4 → ℕ}
    (U' : GaugeConfig N (swapDim01 L)) (x : Site4D L) (μ : Fin 4) :
    pullSwap01 N L U' (x, μ) = U' (swapSite01Equiv L x, Equiv.swap (0 : Fin 4) 1 μ) := by
  simp only [pullSwap01, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
    Equiv.symm_symm, swapLink01Equiv, Equiv.prodCongr_apply, Prod.map_apply, eqRec_eq_cast,
    cast_eq]

theorem measurePreserving_pullSwap01 (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    MeasurePreserving (pullSwap01 N L)
      (configHaar N (swapDim01 L)) (configHaar N L) :=
  measurePreserving_piCongrLeft (fun _ : Link4D L => sunHaar N)
    (swapLink01Equiv L).symm

theorem swapSite01Equiv_shiftSite {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) :
    swapSite01Equiv L (shiftSite x μ) =
      shiftSite (swapSite01Equiv L x) (Equiv.swap (0 : Fin 4) 1 μ) := by
  ext τ
  fin_cases μ <;> fin_cases τ <;> rfl

theorem swapSite01Equiv_shiftSiteN {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) (m : ℕ) :
    swapSite01Equiv L (shiftSiteN x μ m) =
      shiftSiteN (swapSite01Equiv L x) (Equiv.swap (0 : Fin 4) 1 μ) m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp [shiftSiteN, ih, swapSite01Equiv_shiftSite]

private def swapPlaqPairFun (q : { q : Fin 4 × Fin 4 // q.1 < q.2 }) :
    { q : Fin 4 × Fin 4 // q.1 < q.2 } :=
  ⟨(min (Equiv.swap (0 : Fin 4) 1 q.1.1) (Equiv.swap (0 : Fin 4) 1 q.1.2),
    max (Equiv.swap (0 : Fin 4) 1 q.1.1) (Equiv.swap (0 : Fin 4) 1 q.1.2)), by
    fin_cases q <;> decide⟩

private theorem swapPlaqPairFun_involutive
    (q : { q : Fin 4 × Fin 4 // q.1 < q.2 }) :
    swapPlaqPairFun (swapPlaqPairFun q) = q := by
  fin_cases q <;> decide

private def swapPlaquette01Equiv (L : Fin 4 → ℕ) :
    Plaquette4D L ≃ Plaquette4D (swapDim01 L) where
  toFun p :=
    let q' := swapPlaqPairFun ⟨p.1.2, p.2⟩
    ⟨(swapSite01Equiv L p.1.1, q'.1), q'.2⟩
  invFun p' :=
    let q := swapPlaqPairFun ⟨p'.1.2, p'.2⟩
    ⟨((swapSite01Equiv L).symm p'.1.1, q.1), q.2⟩
  left_inv p := by
    rcases p with ⟨⟨x, pair⟩, h⟩
    have hq := swapPlaqPairFun_involutive ⟨pair, h⟩
    ext1
    simp only [Prod.mk.injEq, Equiv.symm_apply_apply, true_and]
    exact congrArg Subtype.val hq
  right_inv p' := by
    rcases p' with ⟨⟨x', pair'⟩, h'⟩
    have hq := swapPlaqPairFun_involutive ⟨pair', h'⟩
    ext1
    simp only [Prod.mk.injEq, Equiv.apply_symm_apply, true_and]
    exact congrArg Subtype.val hq

private theorem swap01_lt_or_zero_one {μ ν : Fin 4} (h : μ < ν) :
    (μ = 0 ∧ ν = 1) ∨ Equiv.swap (0 : Fin 4) 1 μ < Equiv.swap (0 : Fin 4) 1 ν := by
  revert h
  fin_cases μ <;> fin_cases ν <;> decide

theorem wilsonAction_pullSwap01 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U' : GaugeConfig N (swapDim01 L)) :
    wilsonAction β (pullSwap01 N L U') = wilsonAction β U' := by
  unfold wilsonAction
  apply congrArg (β * ·)
  have htr : ∀ p : Plaquette4D L,
      (plaquetteHolonomy (pullSwap01 N L U') p).1.trace.re =
        (plaquetteHolonomy U' (swapPlaquette01Equiv L p)).1.trace.re := by
    intro p
    rcases swap01_lt_or_zero_one p.2 with ⟨h0, h1⟩ | hlt
    · have hinv_re : ∀ W : SUN N, (W⁻¹).1.trace.re = W.1.trace.re := by
        intro W
        rw [coe_inv_sun, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
      have hhol : plaquetteHolonomy (pullSwap01 N L U') p =
          (plaquetteHolonomy U' (swapPlaquette01Equiv L p))⁻¹ := by
        unfold plaquetteHolonomy
        rw [pullSwap01_apply, pullSwap01_apply, pullSwap01_apply, pullSwap01_apply,
          swapSite01Equiv_shiftSite, swapSite01Equiv_shiftSite]
        have hp1 : (swapPlaquette01Equiv L p).1.1 = swapSite01Equiv L p.1.1 := rfl
        have hp2 : (swapPlaquette01Equiv L p).1.2.1 = 0 := by
          change min (Equiv.swap (0 : Fin 4) 1 p.1.2.1) (Equiv.swap (0 : Fin 4) 1 p.1.2.2) = 0
          rw [h0, h1]; decide
        have hp3 : (swapPlaquette01Equiv L p).1.2.2 = 1 := by
          change max (Equiv.swap (0 : Fin 4) 1 p.1.2.1) (Equiv.swap (0 : Fin 4) 1 p.1.2.2) = 1
          rw [h0, h1]; decide
        rw [hp1, hp2, hp3, h0, h1]
        have hs0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := rfl
        have hs1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := rfl
        rw [hs0, hs1]
        group
      rw [hhol, hinv_re]
    · have hhol : plaquetteHolonomy (pullSwap01 N L U') p =
          plaquetteHolonomy U' (swapPlaquette01Equiv L p) := by
        unfold plaquetteHolonomy
        rw [pullSwap01_apply, pullSwap01_apply, pullSwap01_apply, pullSwap01_apply,
          swapSite01Equiv_shiftSite, swapSite01Equiv_shiftSite]
        have hp1 : (swapPlaquette01Equiv L p).1.1 = swapSite01Equiv L p.1.1 := rfl
        have hp2 : (swapPlaquette01Equiv L p).1.2.1 = Equiv.swap (0 : Fin 4) 1 p.1.2.1 :=
          min_eq_left (le_of_lt hlt)
        have hp3 : (swapPlaquette01Equiv L p).1.2.2 = Equiv.swap (0 : Fin 4) 1 p.1.2.2 :=
          max_eq_right (le_of_lt hlt)
        rw [hp1, hp2, hp3]
      rw [hhol]
  simp_rw [htr]
  exact Fintype.sum_equiv (swapPlaquette01Equiv L) _ _ (fun _ => rfl)

theorem partitionFunction_swapDim01 (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    partitionFunction N L β = partitionFunction N (swapDim01 L) β := by
  unfold partitionFunction
  rw [← (measurePreserving_pullSwap01 N L).integral_comp' (boltzmannWeight β)]
  congr 1
  funext U'
  unfold boltzmannWeight
  rw [wilsonAction_pullSwap01]

theorem lineHolonomy_pullSwap01 {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (μ : Fin 4) (m : ℕ) (U' : GaugeConfig N (swapDim01 L)) :
    lineHolonomy x μ m (pullSwap01 N L U') =
      lineHolonomy (swapSite01Equiv L x) (Equiv.swap (0 : Fin 4) 1 μ) m U' := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [lineHolonomy, lineHolonomy, ih, ← swapSite01Equiv_shiftSiteN, pullSwap01_apply]

theorem rectWilsonLoop_pullSwap01 {N : ℕ} {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (R T : ℕ) (U' : GaugeConfig N (swapDim01 L)) :
    rectWilsonLoop x₀ R T (pullSwap01 N L U') =
      star (rectWilsonLoop (swapSite01Equiv L x₀) T R U') := by
  have hhol : rectLoopHolonomy x₀ R T (pullSwap01 N L U') =
      (rectLoopHolonomy (swapSite01Equiv L x₀) T R U')⁻¹ := by
    unfold rectLoopHolonomy
    rw [lineHolonomy_pullSwap01, lineHolonomy_pullSwap01,
      lineHolonomy_pullSwap01, lineHolonomy_pullSwap01,
      swapSite01Equiv_shiftSiteN, swapSite01Equiv_shiftSiteN]
    have h0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := rfl
    have h1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := rfl
    rw [h0, h1]
    group
  unfold rectWilsonLoop
  rw [hhol, coe_inv_sun, Matrix.trace_conjTranspose, star_div₀, Complex.star_def,
    map_natCast]

/-- **Exact `(0 ↔ 1)` Hypercubic Wilson-Loop Expectation Duality**:
Swapping axes `0 ↔ 1` conjugates the `R × T` Wilson-loop expectation into the `T × R` expectation
on `swapDim01 L`. -/
theorem wilsonExpectationC_rectWilsonLoop_swap01 {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) (x₀ : Site4D L) (R T : ℕ) :
    wilsonExpectationC N L β (rectWilsonLoop x₀ R T) =
      star (wilsonExpectationC N (swapDim01 L) β
        (rectWilsonLoop (swapSite01Equiv L x₀) T R)) := by
  unfold wilsonExpectationC
  rw [partitionFunction_swapDim01 N L β,
    ← (measurePreserving_pullSwap01 N L).integral_comp'
      (fun U => (boltzmannWeight β U : ℂ) * rectWilsonLoop x₀ R T U)]
  have hpt : ∀ U' : GaugeConfig N (swapDim01 L),
      (boltzmannWeight β (pullSwap01 N L U') : ℂ) *
          rectWilsonLoop x₀ R T (pullSwap01 N L U') =
        star ((boltzmannWeight β U' : ℂ) *
          rectWilsonLoop (swapSite01Equiv L x₀) T R U') := by
    intro U'
    have hbw : boltzmannWeight β (pullSwap01 N L U') = boltzmannWeight β U' := by
      unfold boltzmannWeight; rw [wilsonAction_pullSwap01]
    rw [hbw, rectWilsonLoop_pullSwap01, star_mul', Complex.star_def, Complex.conj_ofReal]
  simp_rw [hpt, Complex.star_def]
  rw [integral_conj, map_div₀, Complex.conj_ofReal]

/-! ## Section 2: Isotropic Two-Axis Exponential Decay and Temporal OS Positivity -/

/-- **All-`β` Temporal-Extent Exponential Decay of 4D `SU(N)` Wilson Loops**:
For all `N ≥ 2`, `1 ≤ R < L 0`, `T ≤ L 1`, and `β ≥ 0`,
`‖⟨W_{R×T}⟩_{N, L, β}‖ ≤ (1 - e^{-12β}) ^ T`. -/
theorem norm_wilsonExpectationC_rectWilsonLoop_le_temporal {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {β : ℝ} (hβ : 0 ≤ β) (x₀ : Site4D L) {R T : ℕ}
    (hR1 : 1 ≤ R) (hRL : R < L 0) (hTL : T ≤ L 1) :
    ‖wilsonExpectationC N L β (rectWilsonLoop x₀ R T)‖ ≤
      (1 - Real.exp (-12 * β)) ^ T := by
  rw [wilsonExpectationC_rectWilsonLoop_swap01, norm_star]
  exact norm_wilsonExpectationC_rectWilsonLoop_le hN hβ
    (swapSite01Equiv L x₀) hTL hR1 hRL

/-- **Isotropic Two-Axis All-`β` Exponential Bound on 4D `SU(N)` Wilson Loops**:
For all `N ≥ 2`, `1 ≤ R < L 0`, `1 ≤ T < L 1`, and `β ≥ 0`,
`‖⟨W_{R×T}⟩_{N, L, β}‖ ≤ min ((1 - e^{-12β}) ^ R, (1 - e^{-12β}) ^ T)`. -/
theorem norm_wilsonExpectationC_rectWilsonLoop_le_min {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {β : ℝ} (hβ : 0 ≤ β) (x₀ : Site4D L) {R T : ℕ}
    (hR1 : 1 ≤ R) (hRL : R < L 0) (hT1 : 1 ≤ T) (hTL : T < L 1) :
    ‖wilsonExpectationC N L β (rectWilsonLoop x₀ R T)‖ ≤
      min ((1 - Real.exp (-12 * β)) ^ R) ((1 - Real.exp (-12 * β)) ^ T) :=
  le_min
    (norm_wilsonExpectationC_rectWilsonLoop_le hN hβ x₀ (le_of_lt hRL) hT1 hTL)
    (norm_wilsonExpectationC_rectWilsonLoop_le_temporal hN hβ x₀ hR1 hRL (le_of_lt hTL))

/-- Temporal-direction OS spectral positivity: when `L 1 = 2 * M₁`, even-`T` Wilson loops have
real non-negative expectations across all `β ∈ ℝ` and all `R : ℕ`. -/
theorem rectWilsonLoop_even_temporal_expectation_nonneg {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M₁ : ℕ} (heven1 : L 1 = 2 * M₁) (β : ℝ)
    (x₀ : Site4D L) (R : ℕ) {t : ℕ} (ht : t ≤ M₁) :
    (wilsonExpectationC N L β (rectWilsonLoop x₀ R (2 * t))).im = 0 ∧
      0 ≤ (wilsonExpectationC N L β (rectWilsonLoop x₀ R (2 * t))).re := by
  rw [wilsonExpectationC_rectWilsonLoop_swap01]
  have heven' : swapDim01 L 0 = 2 * M₁ := heven1
  let xBase : Site4D (swapDim01 L) := Function.update (swapSite01Equiv L x₀) 0 0
  have hxBase : xBase 0 = 0 := by simp [xBase]
  have hsp : ∀ μ : Fin 4, μ ≠ 0 → (shiftSiteBack0 xBase t) μ = (swapSite01Equiv L x₀) μ := by
    intro μ hμ; simp [shiftSiteBack0, xBase, Function.update_of_ne hμ]
  rw [← wilsonExpectationC_rectWilsonLoop_shift0_eq β _ (swapSite01Equiv L x₀) hsp (2 * t) R]
  have hpos := rectWilsonLoop_even_expectation_nonneg hN heven' β hxBase ht R
  simp only [Complex.star_def, Complex.conj_im, Complex.conj_re, neg_eq_zero]
  exact hpos

/-- Temporal-direction OS log-convexity of 4D `SU(N)` Wilson loops when `L 1 = 2 * M₁`. -/
theorem rectWilsonLoop_temporal_expectation_logConvex {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M₁ : ℕ} (heven1 : L 1 = 2 * M₁) (β : ℝ)
    (x₀ : Site4D L) (R : ℕ) {t : ℕ} (ht1 : 1 ≤ t) (htM : t + 1 ≤ M₁) :
    ((wilsonExpectationC N L β (rectWilsonLoop x₀ R (2 * t))).re) ^ 2 ≤
      (wilsonExpectationC N L β (rectWilsonLoop x₀ R (2 * (t - 1)))).re *
      (wilsonExpectationC N L β (rectWilsonLoop x₀ R (2 * (t + 1)))).re := by
  rw [wilsonExpectationC_rectWilsonLoop_swap01 (L := L) β x₀ R (2 * t),
    wilsonExpectationC_rectWilsonLoop_swap01 (L := L) β x₀ R (2 * (t - 1)),
    wilsonExpectationC_rectWilsonLoop_swap01 (L := L) β x₀ R (2 * (t + 1))]
  simp only [Complex.star_def, Complex.conj_re]
  exact rectWilsonLoop_expectation_logConvex hN heven1 β (swapSite01Equiv L x₀) ht1 htM R

end TruthMines.YangMills4DMassGap
