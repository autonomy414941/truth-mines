module

public import TruthMines.YangMills4DMassGap.ActionSusceptibilityAndThermodynamics
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact `β`-Derivatives of 4D `SU(N)` Correlators, Strictly Convex Free-Energy Density, and Spatial-Hyperplane Susceptibility Bridge

Building directly on the 4D hypercubic `S₄` symmetry (`HypercubicSymmetryAndRungCoercivity`)
and the exact 4D fluctuation–dissipation theorem + sharp `Ω(β⁻²)` plaquette-susceptibility floor
(`ActionSusceptibilityAndThermodynamics`), this module proves three non-perturbative theorem
families on every finite 4D periodic torus `Site4D L` over `SU(N)`:

1. **Exact `β`-Derivatives of Connected 2-Point Correlators, Variances, Effective Masses, and
   Action Susceptibility**:
   - `hasDerivAt_wilsonCovariance`: for arbitrary continuous `F, G : GaugeConfig N L → ℝ`,
     `d/dβ Cov_β(F, G) = Cov_β((F - ⟨F⟩_β)(G - ⟨G⟩_β), totalPlaquetteSum)` (exact connected
     3-point cumulant with the Wilson action).
   - `hasDerivAt_wilsonVariance`, `hasDerivAt_axisConnectedCorrelator`,
     `hasDerivAt_sliceConnectedCorrelator`, and `hasDerivAt_effectiveMass_of_pos`.
   - `hasDerivAt_plaquetteSusceptibility4D`:
     `d/dβ χ_plaq^{4D}(N, L, β) = ⟨(P_tot - ⟨P_tot⟩_β)³⟩_β / |Plaq(L)|` (exact 3rd central
     cumulant / skewness of the 4D Wilson action), plus `hasDerivAt_specificHeat4D`.

2. **Exact 4D Free-Energy Density `f(N, L, β) = (1 / |Plaq(L)|) ln Z(N, L, β)` — Strict Convexity
   and Non-Perturbative Volume-Uniform Casimir Logarithmic Bound**:
   - `hasDerivAt_freeEnergyDensity4D`: `d/dβ f(N, L, β) = avgPlaquette N L β - 1`.
   - `strictConvexOn_freeEnergyDensity4D_Ioi` (`N ≥ 2`, `L_μ ≥ 2`) and
     `convexOn_freeEnergyDensity4D_univ` (all `N, L`).
   - `freeEnergyDensity4D_le_neg_casimir_log`: integrating `plaquetteDefect_ge_casimir_ratio`
     yields the exact volume-uniform non-perturbative logarithmic upper bound
     `f(N, L, β) ≤ -((N² - 1) / 12) * ln(1 + 12 β / (N² - 1))` for all `N ≥ 2`, `L_μ ≥ 2`, `β ≥ 0`,
     alongside `-β ≤ f(N, L, β) ≤ 0`.

3. **Exact 4D Hyperplane Sum Rule `∑_μ S_μ = 2 P_tot`, Unconditional `Ω(β⁻²)` Spatial-Plaquette
   4D Susceptibility Floor, and Exponential-Decay Ceiling**:
   - `sum_axisHyperplanePlaquetteSum_eq_two_mul_totalPlaquetteSum`: every plaquette lies in
     exactly two orthogonal 3D hyperplanes, giving `∑_μ ∑_r axisHyperplanePlaquetteSum μ r = 2 P_tot`.
   - `wilsonVariance_totalPlaquetteSum_le_sum_axisHyperplane` and
     `wilsonVariance_totalPlaquetteSum_le_four_mul_spatial_of_symmetric` (via `S₄` symmetry).
   - `three_halves_plaquetteSusceptibility4D_le_spatial_4dSusceptibility_div_vol3` and
     `spatial_4dSusceptibility_div_vol3_ge_inv_beta_sq`: on every symmetric even 4D torus
     `L = fun _ => 2 * M` (`2 ≤ M`), `N ≥ 2`, `β > 0`:
     `((N² - 1) / (864 N² β²)) * avgPlaquette(β)² ≤ (3 / 2) χ_plaq^{4D}(β) ≤ (1 / (2M)³) ∑_r C_{O₀}(r)`.
   - `one_sub_decayRate_le_of_plaquetteSusceptibility4D`: any exponential decay
     `C_{O₀}(r) ≤ C_{O₀}(0) * q ^ r` (`0 ≤ q < 1`) obeys the explicit specific-heat ceiling
     `1 - q ≤ (2 / 3) * (C_{O₀}(0) / (2M)³) / χ_plaq^{4D}(β) ≤ (864 N² β² / ((N² - 1) avgPlaquette(β)²)) * (C_{O₀}(0) / (2M)³)`.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace TruthMines.YangMills4DMassGap

/-! ### Section 1: Exact `β`-Derivatives of Connected Correlators, Variances, Effective Masses, and Action Susceptibility -/

private theorem wilsonCovariance_eq_expectation_mul_sub_p26
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {F G : GaugeConfig N L → ℝ} (hF : Continuous F) (hG : Continuous G) :
    wilsonCovariance N L β F G =
      wilsonExpectation N L β (fun U => F U * G U) -
        wilsonExpectation N L β F * wilsonExpectation N L β G := by
  unfold wilsonCovariance
  let cF : ℝ := wilsonExpectation N L β F
  let cG : ℝ := wilsonExpectation N L β G
  have hpt : (fun U : GaugeConfig N L => (F U - cF) * (G U - cG)) =
      fun U => (F U * G U + (-cG) * F U) + ((-cF) * G U + cF * cG) := by
    funext U; ring
  have hc1 : Continuous (fun U : GaugeConfig N L => F U * G U) := hF.mul hG
  have hc2 : Continuous (fun U : GaugeConfig N L => (-cG) * F U) := continuous_const.mul hF
  have hc3 : Continuous (fun U : GaugeConfig N L => (-cF) * G U) := continuous_const.mul hG
  rw [hpt,
    wilsonExpectation_add β
      (f := fun U => F U * G U + (-cG) * F U)
      (g := fun U => (-cF) * G U + cF * cG)
      (hc1.add hc2) (hc3.add continuous_const),
    wilsonExpectation_add β (f := fun U => F U * G U) (g := fun U => (-cG) * F U) hc1 hc2,
    wilsonExpectation_add β (f := fun U => (-cF) * G U) (g := fun _ => cF * cG) hc3 continuous_const,
    wilsonExpectation_const_mul, wilsonExpectation_const_mul, wilsonExpectation_const]
  dsimp only [cF, cG]
  ring

private theorem wilsonExpectation_finset_sum_p26
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {ι : Type*} [DecidableEq ι] (β : ℝ) (s : Finset ι)
    (F : ι → GaugeConfig N L → ℝ) (hF : ∀ i ∈ s, Continuous (F i)) :
    wilsonExpectation N L β (fun U => ∑ i ∈ s, F i U) =
      ∑ i ∈ s, wilsonExpectation N L β (F i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [wilsonExpectation_const]
  | insert a s ha ih =>
    have hFa : Continuous (F a) := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ i ∈ s, Continuous (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hsum_cont : Continuous (fun U : GaugeConfig N L => ∑ i ∈ s, F i U) :=
      continuous_finsetSum s hFs
    have hpt : (fun U : GaugeConfig N L => ∑ i ∈ insert a s, F i U) =
        fun U => F a U + ∑ i ∈ s, F i U := by
      funext U; exact Finset.sum_insert ha
    rw [hpt, wilsonExpectation_add β (f := F a) (g := fun U => ∑ i ∈ s, F i U) hFa hsum_cont,
      Finset.sum_insert ha, ih hFs]

private theorem wilsonCovariance_add_left_p26
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {F₁ F₂ G : GaugeConfig N L → ℝ}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) (hG : Continuous G) :
    wilsonCovariance N L β (fun U => F₁ U + F₂ U) G =
      wilsonCovariance N L β F₁ G + wilsonCovariance N L β F₂ G := by
  have hF12 : Continuous (fun U : GaugeConfig N L => F₁ U + F₂ U) := hF₁.add hF₂
  rw [wilsonCovariance_eq_expectation_mul_sub_p26 β (F := fun U => F₁ U + F₂ U) hF12 hG,
    wilsonCovariance_eq_expectation_mul_sub_p26 β hF₁ hG,
    wilsonCovariance_eq_expectation_mul_sub_p26 β hF₂ hG]
  have hmul : (fun U : GaugeConfig N L => (F₁ U + F₂ U) * G U) =
      fun U => F₁ U * G U + F₂ U * G U := by funext U; ring
  have h1 : Continuous (fun U : GaugeConfig N L => F₁ U * G U) := hF₁.mul hG
  have h2 : Continuous (fun U : GaugeConfig N L => F₂ U * G U) := hF₂.mul hG
  rw [hmul, wilsonExpectation_add β (f := fun U => F₁ U * G U) (g := fun U => F₂ U * G U) h1 h2,
    wilsonExpectation_add β (f := F₁) (g := F₂) hF₁ hF₂]
  ring

private theorem wilsonCovariance_const_mul_left_p26
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β c : ℝ) {F G : GaugeConfig N L → ℝ} (hF : Continuous F) (hG : Continuous G) :
    wilsonCovariance N L β (fun U => c * F U) G = c * wilsonCovariance N L β F G := by
  have hcF : Continuous (fun U : GaugeConfig N L => c * F U) := continuous_const.mul hF
  rw [wilsonCovariance_eq_expectation_mul_sub_p26 β (F := fun U => c * F U) hcF hG,
    wilsonCovariance_eq_expectation_mul_sub_p26 β hF hG]
  have hmul : (fun U : GaugeConfig N L => (c * F U) * G U) =
      fun U => c * (F U * G U) := by funext U; ring
  rw [hmul, wilsonExpectation_const_mul, wilsonExpectation_const_mul]
  ring

private theorem wilsonCovariance_const_left_p26
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β c : ℝ) (G : GaugeConfig N L → ℝ) :
    wilsonCovariance N L β (fun _ => c) G = 0 := by
  unfold wilsonCovariance
  rw [wilsonExpectation_const]
  have h0 : (fun U : GaugeConfig N L => (c - c) * (G U - wilsonExpectation N L β G)) =
      fun _ => (0 : ℝ) := by funext U; ring
  rw [h0, wilsonExpectation_const]

/-- Exact `β`-derivative of the Wilson covariance `Cov_β(F, G)` for arbitrary continuous
observables `F, G`:
`d/dβ Cov_β(F, G) = Cov_β((F - ⟨F⟩_β)(G - ⟨G⟩_β), totalPlaquetteSum)`. -/
theorem hasDerivAt_wilsonCovariance
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {F G : GaugeConfig N L → ℝ} (hF : Continuous F) (hG : Continuous G) (β : ℝ) :
    HasDerivAt (fun b => wilsonCovariance N L b F G)
      (wilsonCovariance N L β
        (fun U => (F U - wilsonExpectation N L β F) * (G U - wilsonExpectation N L β G))
        totalPlaquetteSum) β := by
  have hfun : (fun b => wilsonCovariance N L b F G) =
      fun b => wilsonExpectation N L b (fun U => F U * G U) -
        wilsonExpectation N L b F * wilsonExpectation N L b G := by
    funext b; exact wilsonCovariance_eq_expectation_mul_sub_p26 b hF hG
  rw [hfun]
  have hdFG := hasDerivAt_wilsonExpectation (N := N) (L := L) (F := fun U => F U * G U) (hF.mul hG) β
  have hdF := hasDerivAt_wilsonExpectation (N := N) (L := L) hF β
  have hdG := hasDerivAt_wilsonExpectation (N := N) (L := L) hG β
  have hd := hdFG.sub (hdF.mul hdG)
  convert hd using 1
  let cF : ℝ := wilsonExpectation N L β F
  let cG : ℝ := wilsonExpectation N L β G
  have hpt : (fun U : GaugeConfig N L => (F U - cF) * (G U - cG)) =
      fun U => (F U * G U + (-cG) * F U) + ((-cF) * G U + cF * cG) := by
    funext U; ring
  have hc1 : Continuous (fun U : GaugeConfig N L => F U * G U) := hF.mul hG
  have hc2 : Continuous (fun U : GaugeConfig N L => (-cG) * F U) := continuous_const.mul hF
  have hc3 : Continuous (fun U : GaugeConfig N L => (-cF) * G U) := continuous_const.mul hG
  rw [hpt,
    wilsonCovariance_add_left_p26 β
      (F₁ := fun U => F U * G U + (-cG) * F U)
      (F₂ := fun U => (-cF) * G U + cF * cG)
      (hc1.add hc2) (hc3.add continuous_const) continuous_totalPlaquetteSum,
    wilsonCovariance_add_left_p26 β
      (F₁ := fun U => F U * G U) (F₂ := fun U => (-cG) * F U)
      hc1 hc2 continuous_totalPlaquetteSum,
    wilsonCovariance_add_left_p26 β
      (F₁ := fun U => (-cF) * G U) (F₂ := fun _ => cF * cG)
      hc3 continuous_const continuous_totalPlaquetteSum,
    wilsonCovariance_const_mul_left_p26 β (-cG) hF continuous_totalPlaquetteSum,
    wilsonCovariance_const_mul_left_p26 β (-cF) hG continuous_totalPlaquetteSum,
    wilsonCovariance_const_left_p26 β (cF * cG) totalPlaquetteSum]
  dsimp only [cF, cG]
  ring

/-- Exact `β`-derivative of the Wilson variance `Var_β(F)` for any continuous observable `F`:
`d/dβ Var_β(F) = Cov_β((F - ⟨F⟩_β)², totalPlaquetteSum)`. -/
theorem hasDerivAt_wilsonVariance
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) (β : ℝ) :
    HasDerivAt (fun b => wilsonVariance N L b F)
      (wilsonCovariance N L β
        (fun U => (F U - wilsonExpectation N L β F) ^ 2) totalPlaquetteSum) β := by
  have hfun : (fun b => wilsonVariance N L b F) = fun b => wilsonCovariance N L b F F := by
    funext b; unfold wilsonVariance wilsonCovariance; congr 1; funext U; ring
  rw [hfun]
  have hd := hasDerivAt_wilsonCovariance hF hF β
  convert hd using 1
  congr 1; funext U; ring

/-- Exact `β`-derivative of the axis-`μ` connected 2-point correlator `axisConnectedCorrelator`:
`d/dβ C_O^{(μ)}(β, r) = Cov_β((O - ⟨O⟩_β)(O_r - ⟨O_r⟩_β), totalPlaquetteSum)`. -/
theorem hasDerivAt_axisConnectedCorrelator
    {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    (μ : Fin 4) {O : GaugeConfig N L → ℝ} (hO : Continuous O) (r : ℕ) (β : ℝ) :
    HasDerivAt (fun b => axisConnectedCorrelator N L μ b O r)
      (wilsonCovariance N L β
        (fun U => (O U - wilsonExpectation N L β O) *
          (O (axisShiftConfig μ (r : ZMod (L μ)) U) -
            wilsonExpectation N L β (fun V => O (axisShiftConfig μ (r : ZMod (L μ)) V))))
        totalPlaquetteSum) β := by
  have hshift_cont : Continuous (fun U : GaugeConfig N L =>
      O (axisShiftConfig μ (r : ZMod (L μ)) U)) := by
    refine hO.comp ?_
    refine continuous_pi fun e => ?_
    have hpt : (fun U : GaugeConfig N L => axisShiftConfig μ (r : ZMod (L μ)) U e) =
        fun U => U (axisShiftLinkEquiv L μ (r : ZMod (L μ)) e) := by
      funext U
      change (Equiv.piCongrLeft (fun _ : Link4D L => SUN N) (axisShiftLinkEquiv L μ (r : ZMod (L μ))).symm) U e = _
      simp [Equiv.piCongrLeft_apply]
    rw [hpt]
    exact continuous_apply (axisShiftLinkEquiv L μ (r : ZMod (L μ)) e)
  simpa [axisConnectedCorrelator] using hasDerivAt_wilsonCovariance hO hshift_cont β

/-- Exact `β`-derivative of the temporal connected 2-point correlator `sliceConnectedCorrelator`. -/
theorem hasDerivAt_sliceConnectedCorrelator
    {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    {O : GaugeConfig N L → ℝ} (hO : Continuous O) (r : ℕ) (β : ℝ) :
    HasDerivAt (fun b => sliceConnectedCorrelator N L b O r)
      (wilsonCovariance N L β
        (fun U => (O U - wilsonExpectation N L β O) *
          (O (axisShiftConfig 0 (r : ZMod (L 0)) U) -
            wilsonExpectation N L β (fun V => O (axisShiftConfig 0 (r : ZMod (L 0)) V))))
        totalPlaquetteSum) β := by
  have hfun : (fun b => sliceConnectedCorrelator N L b O r) =
      fun b => axisConnectedCorrelator N L 0 b O r := by
    funext b; exact (axisConnectedCorrelator_zero_eq_slice b O r).symm
  rw [hfun]
  exact hasDerivAt_axisConnectedCorrelator 0 hO r β

/-- Exact `β`-derivative of the finite-lattice effective mass
`m_eff(β, τ) = -ln(C_O(β, τ + 1) / C_O(β, τ))` whenever `C_O(β, τ) > 0` and `C_O(β, τ + 1) > 0`. -/
theorem hasDerivAt_effectiveMass_of_pos
    {N : ℕ} {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    {O : GaugeConfig N L → ℝ} (hO : Continuous O) (τ : ℕ) (β : ℝ)
    (hC0 : 0 < sliceConnectedCorrelator N L β O τ)
    (hC1 : 0 < sliceConnectedCorrelator N L β O (τ + 1)) :
    let d0 := wilsonCovariance N L β
      (fun U => (O U - wilsonExpectation N L β O) *
        (O (axisShiftConfig 0 (τ : ZMod (L 0)) U) -
          wilsonExpectation N L β (fun V => O (axisShiftConfig 0 (τ : ZMod (L 0)) V))))
      totalPlaquetteSum
    let d1 := wilsonCovariance N L β
      (fun U => (O U - wilsonExpectation N L β O) *
        (O (axisShiftConfig 0 ((τ + 1 : ℕ) : ZMod (L 0)) U) -
          wilsonExpectation N L β (fun V => O (axisShiftConfig 0 ((τ + 1 : ℕ) : ZMod (L 0)) V))))
      totalPlaquetteSum
    HasDerivAt
      (fun b => -Real.log (sliceConnectedCorrelator N L b O (τ + 1) /
        sliceConnectedCorrelator N L b O τ))
      (d0 / sliceConnectedCorrelator N L β O τ -
        d1 / sliceConnectedCorrelator N L β O (τ + 1)) β := by
  intro d0 d1
  have hd0 := hasDerivAt_sliceConnectedCorrelator hO τ β
  have hd1 := hasDerivAt_sliceConnectedCorrelator hO (τ + 1) β
  have hne0 : sliceConnectedCorrelator N L β O τ ≠ 0 := ne_of_gt hC0
  have hne1 : sliceConnectedCorrelator N L β O (τ + 1) ≠ 0 := ne_of_gt hC1
  have hq := hd1.div hd0 hne0
  have hqne : sliceConnectedCorrelator N L β O (τ + 1) /
      sliceConnectedCorrelator N L β O τ ≠ 0 := div_ne_zero hne1 hne0
  have hlog := (hq.log hqne).neg
  convert hlog using 1
  dsimp only [d0, d1]
  simp only [Pi.div_apply]
  field_simp [hne0, hne1]
  ring

/-- Exact `β`-derivative of the 4D plaquette susceptibility `plaquetteSusceptibility4D`
(the third central cumulant / skewness of the Wilson action divided by `|Plaq(L)|`):
`d/dβ χ_plaq^{4D}(N, L, β) = ⟨(P_tot - ⟨P_tot⟩_β)³⟩_β / |Plaq(L)|`. -/
theorem hasDerivAt_plaquetteSusceptibility4D
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) :
    HasDerivAt (plaquetteSusceptibility4D N L)
      (wilsonExpectation N L β
        (fun U => (totalPlaquetteSum U - wilsonExpectation N L β totalPlaquetteSum) ^ 3) /
          (Fintype.card (Plaquette4D L) : ℝ)) β := by
  have hfun : plaquetteSusceptibility4D N L =
      fun b => wilsonVariance N L b totalPlaquetteSum / (Fintype.card (Plaquette4D L) : ℝ) := rfl
  rw [hfun]
  have hd := (hasDerivAt_wilsonVariance (N := N) (L := L) continuous_totalPlaquetteSum β).div_const
    (Fintype.card (Plaquette4D L) : ℝ)
  convert hd using 1
  have hcov : wilsonCovariance N L β
      (fun U => (totalPlaquetteSum U - wilsonExpectation N L β totalPlaquetteSum) ^ 2)
      totalPlaquetteSum =
      wilsonExpectation N L β
        (fun U => (totalPlaquetteSum U - wilsonExpectation N L β totalPlaquetteSum) ^ 3) := by
    unfold wilsonCovariance
    let dP : GaugeConfig N L → ℝ := fun U =>
      totalPlaquetteSum U - wilsonExpectation N L β totalPlaquetteSum
    have hdP : Continuous dP := continuous_totalPlaquetteSum.sub continuous_const
    have hmean0 : wilsonExpectation N L β dP = 0 := by
      have hpt : dP = fun U => totalPlaquetteSum U + (-wilsonExpectation N L β totalPlaquetteSum) := by
        funext U; dsimp only [dP]; ring
      rw [hpt, wilsonExpectation_add β (f := totalPlaquetteSum)
          (g := fun _ => -wilsonExpectation N L β totalPlaquetteSum)
          continuous_totalPlaquetteSum continuous_const,
        wilsonExpectation_const]
      ring
    let cV : ℝ := wilsonExpectation N L β (fun U => (dP U) ^ 2)
    have hpt3 : (fun U : GaugeConfig N L => ((dP U) ^ 2 - cV) * dP U) =
        fun U => (dP U) ^ 3 + (-cV) * dP U := by
      funext U; ring
    have hc3 : Continuous (fun U : GaugeConfig N L => (dP U) ^ 3) := by
      have h3 : (fun U : GaugeConfig N L => (dP U) ^ 3) = fun U => (dP U * dP U) * dP U := by
        funext U; ring
      rw [h3]; exact (hdP.mul hdP).mul hdP
    have hcmul : Continuous (fun U : GaugeConfig N L => (-cV) * dP U) := continuous_const.mul hdP
    show wilsonExpectation N L β (fun U => ((dP U) ^ 2 - cV) * dP U) =
      wilsonExpectation N L β (fun U => (dP U) ^ 3)
    rw [hpt3, wilsonExpectation_add β (f := fun U => (dP U) ^ 3) (g := fun U => (-cV) * dP U)
        hc3 hcmul,
      wilsonExpectation_const_mul, hmean0, mul_zero, add_zero]
  rw [hcov]

/-- Exact `β`-derivative of the 4D specific heat `specificHeat4D N L β = β² χ_plaq^{4D}(N, L, β)`. -/
theorem hasDerivAt_specificHeat4D
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) :
    HasDerivAt (specificHeat4D N L)
      (2 * β * plaquetteSusceptibility4D N L β +
        β ^ 2 * (wilsonExpectation N L β
          (fun U => (totalPlaquetteSum U - wilsonExpectation N L β totalPlaquetteSum) ^ 3) /
            (Fintype.card (Plaquette4D L) : ℝ))) β := by
  have hfun : specificHeat4D N L = fun b : ℝ => b ^ 2 * plaquetteSusceptibility4D N L b := rfl
  rw [hfun]
  have hsq : HasDerivAt (fun b : ℝ => b ^ 2) (2 * β) β := by
    simpa using (hasDerivAt_pow 2 β)
  have hd := hsq.mul (hasDerivAt_plaquetteSusceptibility4D (N := N) (L := L) β)
  convert hd using 1

/-! ### Section 2: 4D Free-Energy Density `freeEnergyDensity4D`, Strict Convexity, and Volume-Uniform Casimir Logarithmic Bound -/

/-- The 4D lattice free-energy density per plaquette:
`f(N, L, β) = (1 / |Plaq(L)|) ln Z(N, L, β)`. -/
noncomputable def freeEnergyDensity4D (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) : ℝ :=
  Real.log (partitionFunction N L β) / (Fintype.card (Plaquette4D L) : ℝ)

theorem freeEnergyDensity4D_zero (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    freeEnergyDensity4D N L 0 = 0 := by
  unfold freeEnergyDensity4D
  have hZ0 : partitionFunction N L 0 = 1 := by
    unfold partitionFunction boltzmannWeight wilsonAction
    simp
  rw [hZ0, Real.log_one, zero_div]

/-- Exact first derivative of the 4D free-energy density:
`d/dβ freeEnergyDensity4D N L β = avgPlaquette N L β - 1 = -(1 - avgPlaquette N L β)`. -/
theorem hasDerivAt_freeEnergyDensity4D
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) :
    HasDerivAt (freeEnergyDensity4D N L) (avgPlaquette N L β - 1) β := by
  unfold freeEnergyDensity4D
  have hZne : partitionFunction N L β ≠ 0 := ne_of_gt (partitionFunction_pos N L β)
  have hd := ((hasDerivAt_partitionFunction (N := N) (L := L) β).log hZne).div_const
    (Fintype.card (Plaquette4D L) : ℝ)
  convert hd using 1
  have hPpos : (0 : ℝ) < (Fintype.card (Plaquette4D L) : ℝ) := by
    have : 0 < Fintype.card (Plaquette4D L) :=
      Fintype.card_pos_iff.mpr ⟨⟨((fun _ => 0), (0, 1)), by show (0 : Fin 4) < 1; decide⟩⟩
    exact Nat.cast_pos.mpr this
  have hPne : (Fintype.card (Plaquette4D L) : ℝ) ≠ 0 := ne_of_gt hPpos
  have havg : avgPlaquette N L β =
      wilsonExpectation N L β totalPlaquetteSum / (Fintype.card (Plaquette4D L) : ℝ) := by
    unfold avgPlaquette totalPlaquetteSum
    have hpt : (fun U : GaugeConfig N L =>
        (∑ p : Plaquette4D L, (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) /
          (Fintype.card (Plaquette4D L) : ℝ)) =
        fun U => ((Fintype.card (Plaquette4D L) : ℝ)⁻¹) *
          (∑ p : Plaquette4D L, (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
      funext U; ring
    rw [hpt, wilsonExpectation_const_mul]; ring
  have hEU : wilsonExpectation N L β unitWilsonAction =
      (Fintype.card (Plaquette4D L) : ℝ) - wilsonExpectation N L β totalPlaquetteSum := by
    have hpt : (unitWilsonAction (N := N) (L := L)) =
        fun U => (Fintype.card (Plaquette4D L) : ℝ) + (-1 : ℝ) * totalPlaquetteSum U := by
      funext U; rw [unitWilsonAction_eq_card_sub_totalPlaquetteSum]; ring
    have hcm : Continuous (fun U : GaugeConfig N L => (-1 : ℝ) * totalPlaquetteSum U) :=
      continuous_const.mul continuous_totalPlaquetteSum
    rw [hpt, wilsonExpectation_add β
        (f := fun _ => (Fintype.card (Plaquette4D L) : ℝ))
        (g := fun U => (-1 : ℝ) * totalPlaquetteSum U)
        continuous_const hcm,
      wilsonExpectation_const, wilsonExpectation_const_mul]
    ring
  have hU_int : (-∫ U : GaugeConfig N L, unitWilsonAction U * boltzmannWeight β U ∂(configHaar N L)) /
      partitionFunction N L β = -wilsonExpectation N L β unitWilsonAction := by
    unfold wilsonExpectation; ring
  rw [hU_int, hEU, havg]
  field_simp [hPne]
  ring

/-- Strict convexity of the 4D free-energy density `β ↦ freeEnergyDensity4D N L β` on `(0, ∞)`
for every `N ≥ 2` and `L_μ ≥ 2`. -/
theorem strictConvexOn_freeEnergyDensity4D_Ioi
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (freeEnergyDensity4D N L) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi (0 : ℝ))
    (fun β _ => (hasDerivAt_freeEnergyDensity4D β).continuousAt.continuousWithinAt) ?_
  rw [isOpen_Ioi.interior_eq]
  have hderiv : ∀ β : ℝ, deriv (freeEnergyDensity4D N L) β = avgPlaquette N L β - 1 :=
    fun β => (hasDerivAt_freeEnergyDensity4D β).deriv
  intro a ha b hb hab
  rw [hderiv a, hderiv b]
  have hlt := avgPlaquette_strictMonoOn_Ioi hN hL ha hb hab
  linarith

/-- Global convexity of the 4D free-energy density `β ↦ freeEnergyDensity4D N L β` on all of `ℝ`. -/
theorem convexOn_freeEnergyDensity4D_univ
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    ConvexOn ℝ Set.univ (freeEnergyDensity4D N L) := by
  refine MonotoneOn.convexOn_of_deriv convex_univ
    (fun β _ => (hasDerivAt_freeEnergyDensity4D β).continuousAt.continuousWithinAt)
    (fun β _ => (hasDerivAt_freeEnergyDensity4D β).differentiableAt.differentiableWithinAt) ?_
  have hderiv : ∀ β : ℝ, deriv (freeEnergyDensity4D N L) β = avgPlaquette N L β - 1 :=
    fun β => (hasDerivAt_freeEnergyDensity4D β).deriv
  have hmono_avg : Monotone (avgPlaquette N L) := by
    refine monotone_of_deriv_nonneg (fun β => (hasDerivAt_avgPlaquette β).differentiableAt) ?_
    intro β
    rw [(hasDerivAt_avgPlaquette β).deriv]
    unfold plaquetteSusceptibility4D
    have hvar_nn : 0 ≤ wilsonVariance N L β totalPlaquetteSum := by
      unfold wilsonVariance wilsonExpectation
      exact div_nonneg (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
        (le_of_lt (partitionFunction_pos N L β))
    exact div_nonneg hvar_nn (Nat.cast_nonneg _)
  intro a _ b _ hab
  rw [hderiv a, hderiv b]
  linarith [hmono_avg hab]

/-- Exact thermodynamic integral identity:
`freeEnergyDensity4D N L β = ∫ t in 0..β, (avgPlaquette N L t - 1)`. -/
theorem freeEnergyDensity4D_eq_integral
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    freeEnergyDensity4D N L β = ∫ t in (0 : ℝ)..β, (avgPlaquette N L t - 1) := by
  have hcont : Continuous (fun t : ℝ => avgPlaquette N L t - 1) :=
    (fun t => (hasDerivAt_avgPlaquette (N := N) (L := L) t).continuousAt) |>
      continuous_iff_continuousAt.mpr |>.sub continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := freeEnergyDensity4D N L) (f' := fun t => avgPlaquette N L t - 1)
    (fun t _ => hasDerivAt_freeEnergyDensity4D t) (hcont.intervalIntegrable 0 β)
  rw [freeEnergyDensity4D_zero, sub_zero] at hftc
  exact hftc.symm

/-- Non-perturbative, volume-uniform Casimir logarithmic upper bound on the 4D free-energy
density: for all `N ≥ 2`, `L_μ ≥ 2`, and `β ≥ 0`,
`freeEnergyDensity4D N L β ≤ -((N² - 1) / 12) * ln(1 + 12 β / (N² - 1))`. -/
theorem freeEnergyDensity4D_le_neg_casimir_log
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 ≤ β) :
    freeEnergyDensity4D N L β ≤
      -(((N : ℝ) ^ 2 - 1) / 12) * Real.log (1 + 12 * β / ((N : ℝ) ^ 2 - 1)) := by
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  let c : ℝ := (N : ℝ) ^ 2 - 1
  have hc_pos : 0 < c := hN2_pos
  -- Define `g(t) = -(c / 12) * log (1 + 12 * t / c)`, with `g(0) = 0` and `g'(t) = -c / (c + 12 t)`.
  let g : ℝ → ℝ := fun t => -(c / 12) * Real.log (1 + 12 * t / c)
  have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) β,
      HasDerivAt g (-(c / (c + 12 * t))) t := by
    intro t ht
    rw [Set.uIcc_of_le hβ] at ht
    have harg_pos : 0 < 1 + 12 * t / c := by
      have : 0 ≤ 12 * t / c := div_nonneg (by linarith [ht.1]) (le_of_lt hc_pos)
      linarith
    have hinner : HasDerivAt (fun s : ℝ => 1 + 12 * s / c) (12 / c) t := by
      have h1 : HasDerivAt (fun s : ℝ => (12 / c) * s) (12 / c) t := by
        simpa using (hasDerivAt_id t).const_mul (12 / c)
      have h2 := h1.const_add (1 : ℝ)
      convert h2 using 1
      · funext s; ring
    have hlog := (hinner.log (ne_of_gt harg_pos)).const_mul (-(c / 12))
    convert hlog using 1
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    have hden_ne : c + 12 * t ≠ 0 := by linarith [ht.1]
    field_simp [hc_ne, hden_ne]
  have hcont_f : Continuous (fun t : ℝ => avgPlaquette N L t - 1) :=
    (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_avgPlaquette (N := N) (L := L) t).continuousAt).sub
      continuous_const
  have hcont_g : ContinuousOn (fun t : ℝ => -(c / (c + 12 * t))) (Set.uIcc 0 β) := by
    intro t ht
    rw [Set.uIcc_of_le hβ] at ht
    have hden_ne : c + 12 * t ≠ 0 := by linarith [ht.1]
    exact (continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      hden_ne).neg.continuousWithinAt
  have hg_int : ∫ t in (0 : ℝ)..β, (-(c / (c + 12 * t))) = g β := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
      (hcont_g.intervalIntegrable)
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero] at hftc
    exact hftc
  rw [freeEnergyDensity4D_eq_integral]
  change ∫ t in (0 : ℝ)..β, (avgPlaquette N L t - 1) ≤ g β
  rw [← hg_int]
  refine intervalIntegral.integral_mono_on hβ (hcont_f.intervalIntegrable 0 β)
    hcont_g.intervalIntegrable ?_
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | htpos
  · -- At `t = 0`: `avgPlaquette N L 0 = 0`, so `avgPlaquette 0 - 1 = -1 = -c / (c + 0)`.
    have havg0 : avgPlaquette N L 0 = 0 := by
      -- Since `avgPlaquette` is continuous and `0 ≤ avgPlaquette t ≤ 12 t / (c + 12 t)` for `t > 0`,
      -- we obtain `avgPlaquette 0 = 0` directly via `plaquetteHolonomy` Haar zero or limit.
      have hlim_le : avgPlaquette N L 0 ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have hcont0 : ContinuousAt (avgPlaquette N L) 0 :=
          (hasDerivAt_avgPlaquette (N := N) (L := L) 0).continuousAt
        have hlim0 : Filter.Tendsto (fun s : ℝ => 12 * s / (c + 12 * s)) (nhds 0) (nhds 0) := by
          have hc_ne : c ≠ 0 := ne_of_gt hc_pos
          have h : ContinuousAt (fun s : ℝ => 12 * s / (c + 12 * s)) 0 :=
            (continuousAt_const.mul continuousAt_id).div
              (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
              (by simp [hc_ne])
          simpa using h.tendsto
        have hev1 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
            avgPlaquette N L 0 / 2 < avgPlaquette N L s :=
          (hcont0.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds (by linarith))
        have hev2 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
            12 * s / (c + 12 * s) < avgPlaquette N L 0 / 2 :=
          (hlim0.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds (by linarith))
        have hev3 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < s :=
          eventually_mem_nhdsWithin
        rcases (hev1.and (hev2.and hev3)).exists with ⟨s, hs1, hs2, hspos⟩
        have hup := plaquetteDefect_ge_casimir_ratio hN hL hspos
        have havg_le : avgPlaquette N L s ≤ 12 * s / (c + 12 * s) := by
          have hden_ne : c + 12 * s ≠ 0 := by linarith
          have halg : 1 - c / (c + 12 * s) = 12 * s / (c + 12 * s) := by
            field_simp [hden_ne]; ring
          linarith
        linarith
      have havg_nn : 0 ≤ avgPlaquette N L 0 := avgPlaquette_nonneg hN hL le_rfl
      linarith
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    rw [havg0]
    simp [hc_ne]
  · have hdef := plaquetteDefect_ge_casimir_ratio hN hL htpos
    dsimp only [c]
    linarith

/-- Volume-uniform two-sided sandwich `-β ≤ freeEnergyDensity4D N L β ≤ 0` for all
`N ≥ 2`, `L_μ ≥ 2`, and `β ≥ 0`. -/
theorem neg_beta_le_freeEnergyDensity4D_and_nonpos
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 ≤ β) :
    -β ≤ freeEnergyDensity4D N L β ∧ freeEnergyDensity4D N L β ≤ 0 := by
  have hcont_f : Continuous (fun t : ℝ => avgPlaquette N L t - 1) :=
    (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_avgPlaquette (N := N) (L := L) t).continuousAt).sub
      continuous_const
  rw [freeEnergyDensity4D_eq_integral]
  constructor
  · have hlo : ∫ _t in (0 : ℝ)..β, (-1 : ℝ) = -β := by
      rw [intervalIntegral.integral_const]; simp
    rw [← hlo]
    refine intervalIntegral.integral_mono_on hβ
      ((continuous_const (X := ℝ) (y := (-1 : ℝ))).intervalIntegrable 0 β)
      (hcont_f.intervalIntegrable 0 β) ?_
    intro t ht
    linarith [avgPlaquette_nonneg hN hL ht.1]
  · have hhi : ∫ _t in (0 : ℝ)..β, (0 : ℝ) = 0 := by
      rw [intervalIntegral.integral_const]; simp
    refine le_trans ?_ hhi.le
    refine intervalIntegral.integral_mono_on hβ (hcont_f.intervalIntegrable 0 β)
      ((continuous_const (X := ℝ) (y := (0 : ℝ))).intervalIntegrable (μ := volume) 0 β) ?_
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · -- At `t = 0`, `avgPlaquette N L 0 ≤ 1`
      have hle : avgPlaquette N L 0 ≤ 1 := by
        have hcont0 := (hasDerivAt_avgPlaquette (N := N) (L := L) 0).continuousAt
        by_contra hgt
        push Not at hgt
        have hev1 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), (1 : ℝ) < avgPlaquette N L s :=
          (hcont0.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hgt)
        have hev2 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < s :=
          eventually_mem_nhdsWithin
        rcases (hev1.and hev2).exists with ⟨s, hs1, hspos⟩
        have hdef := plaquetteDefect_ge_casimir_ratio hN hL hspos
        have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
          have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          nlinarith
        have hpos_rat : (0 : ℝ) < ((N : ℝ) ^ 2 - 1) / (((N : ℝ) ^ 2 - 1) + 12 * s) :=
          div_pos hN2_pos (by linarith)
        linarith
      linarith
    · have hdef := plaquetteDefect_ge_casimir_ratio hN hL htpos
      have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
        have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith
      have hpos_rat : (0 : ℝ) < ((N : ℝ) ^ 2 - 1) / (((N : ℝ) ^ 2 - 1) + 12 * t) :=
        div_pos hN2_pos (by linarith)
      linarith

/-! ### Section 3: Exact Hyperplane Sum Rule `∑_μ S_μ = 2 P_tot`, Unconditional `Ω(β⁻²)` Spatial-Plaquette 4D Susceptibility Floor, and Exponential-Decay Ceiling -/

/-- Exact combinatorial identity on every 4D periodic torus: summing the 3D hyperplane plaquette
sums `axisHyperplanePlaquetteSum μ r` over all 4 axes `μ ∈ Fin 4` and all slices `r ∈ ZMod (L μ)`
counts every oriented plaquette exactly twice, yielding `2 * totalPlaquetteSum U`. -/
theorem sum_axisHyperplanePlaquetteSum_eq_two_mul_totalPlaquetteSum
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (U : GaugeConfig N L) :
    ∑ μ : Fin 4, ∑ r : ZMod (L μ), axisHyperplanePlaquetteSum μ r U =
      2 * totalPlaquetteSum U := by
  -- For each fixed `μ`, summing over `r : ZMod (L μ)` partitions `Site4D L` by `x μ = r`.
  have haxis : ∀ μ : Fin 4,
      ∑ r : ZMod (L μ), axisHyperplanePlaquetteSum μ r U =
        ∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter
            (fun p => p.1.2.1 ≠ μ ∧ p.1.2.2 ≠ μ),
          (plaquetteHolonomy U p).1.trace.re / (N : ℝ) := by
    intro μ
    unfold axisHyperplanePlaquetteSum
    -- Collapse `∑ r, ∑ x with x μ = r` into `∑ x : Site4D L`
    have hpart : ∀ (f : Site4D L → ℝ),
        ∑ r : ZMod (L μ), ∑ x ∈ Finset.univ.filter (fun x : Site4D L => x μ = r), f x =
          ∑ x : Site4D L, f x := by
      intro f
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Site4D L => x μ)
        (fun _ _ => Finset.mem_univ _)]
    rw [hpart]
    -- Now rewrite `∑ x : Site4D L, ∑ q : {q // q.1 < q.2 ∧ q.1 ≠ μ ∧ q.2 ≠ μ}, ...`
    -- via `Finset.sum_product'` and a bijection with filtered `Plaquette4D L`.
    rw [← Finset.sum_product']
    refine Finset.sum_bij
      (fun (xq : Site4D L × { q : Fin 4 × Fin 4 // q.1 < q.2 ∧ q.1 ≠ μ ∧ q.2 ≠ μ }) _ =>
        (⟨(xq.1, xq.2.1), xq.2.2.1⟩ : Plaquette4D L))
      ?_ ?_ ?_ ?_
    · intro xq _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, xq.2.2.2⟩
    · rintro ⟨x₁, ⟨q₁, hq₁⟩⟩ _ ⟨x₂, ⟨q₂, hq₂⟩⟩ _ h
      have h1 : x₁ = x₂ := congrArg (fun p : Plaquette4D L => p.1.1) h
      have h2 : q₁ = q₂ := congrArg (fun p : Plaquette4D L => p.1.2) h
      subst h1; subst h2; rfl
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine ⟨(p.1.1, ⟨p.1.2, p.2, hp.2⟩), Finset.mem_univ _, ?_⟩
      rfl
    · intro _ _; rfl
  simp_rw [haxis]
  -- Swap `∑ μ : Fin 4` and `∑ p : Plaquette4D L` via indicator sums
  have hswap :
      ∑ μ : Fin 4, ∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter
          (fun p => p.1.2.1 ≠ μ ∧ p.1.2.2 ≠ μ),
        (plaquetteHolonomy U p).1.trace.re / (N : ℝ) =
      ∑ p : Plaquette4D L,
        ((Finset.univ : Finset (Fin 4)).filter (fun μ => p.1.2.1 ≠ μ ∧ p.1.2.2 ≠ μ)).card *
          ((plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  have hcard2 : ∀ p : Plaquette4D L,
      ((Finset.univ : Finset (Fin 4)).filter (fun μ => p.1.2.1 ≠ μ ∧ p.1.2.2 ≠ μ)).card = 2 := by
    intro p
    have hlt := p.2
    generalize h1 : p.1.2.1 = a at hlt ⊢
    generalize h2 : p.1.2.2 = b at hlt ⊢
    fin_cases a <;> fin_cases b <;> first | (exfalso; exact absurd hlt (by decide)) | decide
  simp_rw [hcard2, Nat.cast_ofNat]
  rw [← Finset.mul_sum]
  rfl

/-- Cauchy–Schwarz variance bound for a sum of 4 observables on `GaugeConfig N L`:
`Var_β(∑_{μ : Fin 4} F μ) ≤ 4 * ∑_{μ : Fin 4} Var_β(F μ)`. -/
private theorem wilsonVariance_sum_fin4_le
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (F : Fin 4 → GaugeConfig N L → ℝ) (hF : ∀ μ, Continuous (F μ)) :
    wilsonVariance N L β (fun U => ∑ μ : Fin 4, F μ U) ≤
      4 * ∑ μ : Fin 4, wilsonVariance N L β (F μ) := by
  unfold wilsonVariance
  have hexp_sum : wilsonExpectation N L β (fun U => ∑ μ : Fin 4, F μ U) =
      ∑ μ : Fin 4, wilsonExpectation N L β (F μ) :=
    wilsonExpectation_finset_sum_p26 β Finset.univ F (fun μ _ => hF μ)
  rw [hexp_sum]
  have hpt_le : ∀ U : GaugeConfig N L,
      ((∑ μ : Fin 4, F μ U) - ∑ μ : Fin 4, wilsonExpectation N L β (F μ)) ^ 2 ≤
        4 * ∑ μ : Fin 4, (F μ U - wilsonExpectation N L β (F μ)) ^ 2 := by
    intro U
    rw [← Finset.sum_sub_distrib]
    simp only [Fin.sum_univ_four]
    nlinarith [sq_nonneg ((F 0 U - wilsonExpectation N L β (F 0)) - (F 1 U - wilsonExpectation N L β (F 1))),
      sq_nonneg ((F 0 U - wilsonExpectation N L β (F 0)) - (F 2 U - wilsonExpectation N L β (F 2))),
      sq_nonneg ((F 0 U - wilsonExpectation N L β (F 0)) - (F 3 U - wilsonExpectation N L β (F 3))),
      sq_nonneg ((F 1 U - wilsonExpectation N L β (F 1)) - (F 2 U - wilsonExpectation N L β (F 2))),
      sq_nonneg ((F 1 U - wilsonExpectation N L β (F 1)) - (F 3 U - wilsonExpectation N L β (F 3))),
      sq_nonneg ((F 2 U - wilsonExpectation N L β (F 2)) - (F 3 U - wilsonExpectation N L β (F 3)))]
  have hmono : wilsonExpectation N L β
        (fun U => ((∑ μ : Fin 4, F μ U) - ∑ μ : Fin 4, wilsonExpectation N L β (F μ)) ^ 2) ≤
      wilsonExpectation N L β
        (fun U => 4 * ∑ μ : Fin 4, (F μ U - wilsonExpectation N L β (F μ)) ^ 2) := by
    have hcontL : Continuous (fun U => ((∑ μ : Fin 4, F μ U) -
        ∑ μ : Fin 4, wilsonExpectation N L β (F μ)) ^ 2) := by
      have hc : Continuous (fun U => (∑ μ : Fin 4, F μ U) -
          ∑ μ : Fin 4, wilsonExpectation N L β (F μ)) :=
        (continuous_finsetSum _ fun μ _ => hF μ).sub continuous_const
      have hsq : (fun U => ((∑ μ : Fin 4, F μ U) -
          ∑ μ : Fin 4, wilsonExpectation N L β (F μ)) ^ 2) =
          fun U => ((∑ μ : Fin 4, F μ U) - ∑ μ : Fin 4, wilsonExpectation N L β (F μ)) *
            ((∑ μ : Fin 4, F μ U) - ∑ μ : Fin 4, wilsonExpectation N L β (F μ)) := by
        funext U; ring
      rw [hsq]; exact hc.mul hc
    have hcontR : Continuous (fun U => 4 * ∑ μ : Fin 4,
        (F μ U - wilsonExpectation N L β (F μ)) ^ 2) := by
      refine continuous_const.mul (continuous_finsetSum _ fun μ _ => ?_)
      have hc : Continuous (fun U : GaugeConfig N L => F μ U - wilsonExpectation N L β (F μ)) :=
        (hF μ).sub continuous_const
      have hsq : (fun U => (F μ U - wilsonExpectation N L β (F μ)) ^ 2) =
          fun U => (F μ U - wilsonExpectation N L β (F μ)) *
            (F μ U - wilsonExpectation N L β (F μ)) := by funext U; ring
      rw [hsq]; exact hc.mul hc
    unfold wilsonExpectation
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
    refine integral_mono
      ((hcontL.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hcontR.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun U => mul_le_mul_of_nonneg_right (hpt_le U) (le_of_lt (boltzmannWeight_pos β U))
  refine le_trans hmono (le_of_eq ?_)
  rw [wilsonExpectation_const_mul,
    wilsonExpectation_finset_sum_p26 β Finset.univ
      (fun μ U => (F μ U - wilsonExpectation N L β (F μ)) ^ 2) (fun μ _ => by
        have hc : Continuous (fun U : GaugeConfig N L => F μ U - wilsonExpectation N L β (F μ)) :=
          (hF μ).sub continuous_const
        have hsq : (fun U => (F μ U - wilsonExpectation N L β (F μ)) ^ 2) =
            fun U => (F μ U - wilsonExpectation N L β (F μ)) *
              (F μ U - wilsonExpectation N L β (F μ)) := by funext U; ring
        rw [hsq]; exact hc.mul hc)]

/-- Variance domination of the total Wilson action by the 4 hyperplane plaquette sums:
`Var_β(totalPlaquetteSum) ≤ ∑_{μ : Fin 4} Var_β(∑_r axisHyperplanePlaquetteSum μ r)`. -/
theorem wilsonVariance_totalPlaquetteSum_le_sum_axisHyperplane
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) :
    wilsonVariance N L β totalPlaquetteSum ≤
      ∑ μ : Fin 4, wilsonVariance N L β (fun U => ∑ r : ZMod (L μ), axisHyperplanePlaquetteSum μ r U) := by
  let S : Fin 4 → GaugeConfig N L → ℝ := fun μ U =>
    ∑ r : ZMod (L μ), axisHyperplanePlaquetteSum μ r U
  have hS_cont : ∀ μ, Continuous (S μ) := fun μ =>
    continuous_finsetSum _ fun r _ => continuous_axisHyperplanePlaquetteSum μ r
  have hsum : (fun U : GaugeConfig N L => ∑ μ : Fin 4, S μ U) =
      fun U => 2 * totalPlaquetteSum U := by
    funext U; exact sum_axisHyperplanePlaquetteSum_eq_two_mul_totalPlaquetteSum U
  have h4 := wilsonVariance_sum_fin4_le β S hS_cont
  rw [hsum] at h4
  have hscale : wilsonVariance N L β (fun U => 2 * totalPlaquetteSum U) =
      4 * wilsonVariance N L β totalPlaquetteSum := by
    unfold wilsonVariance
    rw [wilsonExpectation_const_mul]
    have hpt : (fun U : GaugeConfig N L =>
        (2 * totalPlaquetteSum U - 2 * wilsonExpectation N L β totalPlaquetteSum) ^ 2) =
        fun U => 4 * (totalPlaquetteSum U - wilsonExpectation N L β totalPlaquetteSum) ^ 2 := by
      funext U; ring
    rw [hpt, wilsonExpectation_const_mul]
  rw [hscale] at h4
  linarith

/-- On a symmetric 4D torus `L = fun _ => L₀`, hypercubic `S₄` symmetry equates the variances of
all four hyperplane sums `S_μ`, yielding
`Var_β(totalPlaquetteSum) ≤ 4 * Var_β(∑_r axisHyperplanePlaquetteSum 0 r)`. -/
theorem wilsonVariance_totalPlaquetteSum_le_four_mul_spatial_of_symmetric
    {N L₀ : ℕ} [NeZero L₀] (β : ℝ) :
    let L : Fin 4 → ℕ := fun _ => L₀
    wilsonVariance N L β totalPlaquetteSum ≤
      4 * wilsonVariance N L β (fun U => ∑ r : ZMod L₀, axisHyperplanePlaquetteSum (L := L) 0 r U) := by
  intro L
  have hle := wilsonVariance_totalPlaquetteSum_le_sum_axisHyperplane (N := N) (L := L) β
  have heq_axis : ∀ μ : Fin 4,
      wilsonVariance N L β (fun U => ∑ r : ZMod (L μ), axisHyperplanePlaquetteSum μ r U) =
        wilsonVariance N L β (fun U => ∑ r : ZMod L₀, axisHyperplanePlaquetteSum (L := L) 0 r U) := by
    intro μ
    let σ : Equiv.Perm (Fin 4) := Equiv.swap μ 0
    have hdim : permuteDim σ L = L := rfl
    have hpull : (fun U' : GaugeConfig N L =>
        ∑ r : ZMod (L μ), axisHyperplanePlaquetteSum μ r (pullPermute N L σ U')) =
        fun U' => ∑ r : ZMod L₀, axisHyperplanePlaquetteSum (L := L) 0 r U' := by
      funext U'
      -- Use `axisHyperplanePlaquetteSum_pullPermute` after shifting to `0` via `axisShiftConfig`
      -- or directly show `∑_r axisHyperplanePlaquetteSum μ r` is the sum over `p.1.2.1 ≠ μ ∧ p.1.2.2 ≠ μ`.
      have haxis_sum : ∀ (ν : Fin 4) (V : GaugeConfig N L),
          ∑ r : ZMod (L ν), axisHyperplanePlaquetteSum ν r V =
            ∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter
                (fun p => p.1.2.1 ≠ ν ∧ p.1.2.2 ≠ ν),
              (plaquetteHolonomy V p).1.trace.re / (N : ℝ) := by
        intro ν V
        unfold axisHyperplanePlaquetteSum
        have hpart : ∀ (f : Site4D L → ℝ),
            ∑ r : ZMod (L ν), ∑ x ∈ Finset.univ.filter (fun x : Site4D L => x ν = r), f x =
              ∑ x : Site4D L, f x := by
          intro f
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Site4D L => x ν)
            (fun _ _ => Finset.mem_univ _)]
        rw [hpart, ← Finset.sum_product']
        refine Finset.sum_bij
          (fun (xq : Site4D L × { q : Fin 4 × Fin 4 // q.1 < q.2 ∧ q.1 ≠ ν ∧ q.2 ≠ ν }) _ =>
            (⟨(xq.1, xq.2.1), xq.2.2.1⟩ : Plaquette4D L))
          ?_ ?_ ?_ ?_
        · intro xq _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, xq.2.2.2⟩
        · rintro ⟨x₁, ⟨q₁, hq₁⟩⟩ _ ⟨x₂, ⟨q₂, hq₂⟩⟩ _ h
          have h1 : x₁ = x₂ := congrArg (fun p : Plaquette4D L => p.1.1) h
          have h2 : q₁ = q₂ := congrArg (fun p : Plaquette4D L => p.1.2) h
          subst h1; subst h2; rfl
        · intro p hp; rw [Finset.mem_filter] at hp
          exact ⟨(p.1.1, ⟨p.1.2, p.2, hp.2⟩), Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [haxis_sum μ (pullPermute N L σ U'), haxis_sum 0 U']
      refine Finset.sum_bij (fun p _ => permutePlaquetteEquiv σ L p) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1ne : σ p.1.2.1 ≠ 0 := by
          intro h0; exact hp.2.1 (σ.injective (by simp [h0, σ]))
        have h2ne : σ p.1.2.2 ≠ 0 := by
          intro h0; exact hp.2.2 (σ.injective (by simp [h0, σ]))
        constructor
        · change min (σ p.1.2.1) (σ p.1.2.2) ≠ 0
          rcases min_choice (σ p.1.2.1) (σ p.1.2.2) with hm | hm <;> rw [hm] <;> assumption
        · change max (σ p.1.2.1) (σ p.1.2.2) ≠ 0
          rcases max_choice (σ p.1.2.1) (σ p.1.2.2) with hm | hm <;> rw [hm] <;> assumption
      · intro p₁ _ p₂ _ h; exact (permutePlaquetteEquiv σ L).injective h
      · intro p' hp'
        rw [Finset.mem_filter] at hp'
        refine ⟨(permutePlaquetteEquiv σ L).symm p', ?_, Equiv.apply_symm_apply _ p'⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1ne : σ.symm p'.1.2.1 ≠ μ := by
          intro hμ; exact hp'.2.1 (σ.symm.injective (by rw [hμ]; simp [σ]))
        have h2ne : σ.symm p'.1.2.2 ≠ μ := by
          intro hμ; exact hp'.2.2 (σ.symm.injective (by rw [hμ]; simp [σ]))
        constructor
        · change min (σ.symm p'.1.2.1) (σ.symm p'.1.2.2) ≠ μ
          rcases min_choice (σ.symm p'.1.2.1) (σ.symm p'.1.2.2) with hm | hm <;> rw [hm] <;> assumption
        · change max (σ.symm p'.1.2.1) (σ.symm p'.1.2.2) ≠ μ
          rcases max_choice (σ.symm p'.1.2.1) (σ.symm p'.1.2.2) with hm | hm <;> rw [hm] <;> assumption
      · intro p _; rw [re_trace_plaquetteHolonomy_pullPermute]
    have hv := wilsonVariance_pullPermute (N := N) (L := L) σ β
      (fun U => ∑ r : ZMod (L μ), axisHyperplanePlaquetteSum μ r U)
    rw [← hv]
    exact congrArg (wilsonVariance N L β) hpull
  simp_rw [heq_axis] at hle
  simpa [Finset.sum_const, nsmul_eq_mul] using hle

/-- Exact 4D-action to spatial-hyperplane susceptibility bridge on every symmetric even 4D torus
`L μ = 2 * M` (`2 ≤ M`), `β ≥ 0`:
`(3 / 2) * plaquetteSusceptibility4D N L β ≤ (1 / (2M)³) ∑_{r < 2M} C_{O₀}(r)`
where `O₀ = axisHyperplanePlaquetteSum 0 0`. -/
theorem three_halves_plaquetteSusceptibility4D_le_spatial_4dSusceptibility_div_vol3
    {N M : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL_sym : ∀ μ, L μ = 2 * M) (hM2 : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) :
    (3 / 2 : ℝ) * plaquetteSusceptibility4D N L β ≤
      (∑ r ∈ Finset.range (2 * M),
        sliceConnectedCorrelator N L β (axisHyperplanePlaquetteSum (L := L) 0 0) r) /
          ((2 * M : ℝ) ^ 3) := by
  have hL_eq : L = fun _ => 2 * M := funext hL_sym
  subst hL_eq
  have : NeZero (2 * M) := ⟨by omega⟩
  have hMpos : (0 : ℝ) < (2 * M : ℝ) := by positivity
  have hbridge := hypercubic_4dSusceptibility_eq_sum_temporal_and_bounds
    (N := N) (L := fun _ => 2 * M) (M := M) rfl hM2 hβ
  have hchi_eq : wilsonVariance N (fun _ => 2 * M) β
      (fun U => ∑ r : ZMod (2 * M), axisHyperplanePlaquetteSum (L := fun _ => 2 * M) 0 r U) /
      (2 * M : ℝ) =
      ∑ r ∈ Finset.range (2 * M),
        sliceConnectedCorrelator N (fun _ => 2 * M) β
          (axisHyperplanePlaquetteSum (L := fun _ => 2 * M) 0 0) r := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hbridge.1
  have hvar4 := wilsonVariance_totalPlaquetteSum_le_four_mul_spatial_of_symmetric (N := N) (L₀ := 2 * M) β
  have hcardP : (Fintype.card (Plaquette4D (fun _ : Fin 4 => 2 * M)) : ℝ) = 6 * (2 * M : ℝ) ^ 4 := by
    have hnat : Fintype.card (Plaquette4D (fun _ : Fin 4 => 2 * M)) = 6 * (2 * M) ^ 4 := by
      let eP : Plaquette4D (fun _ : Fin 4 => 2 * M) ≃
          Site4D (fun _ : Fin 4 => 2 * M) × { q : Fin 4 × Fin 4 // q.1 < q.2 } :=
        { toFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
          invFun := fun xq => ⟨(xq.1, xq.2.1), xq.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr eP, Fintype.card_prod]
      have h6 : Fintype.card { q : Fin 4 × Fin 4 // q.1 < q.2 } = 6 := by decide
      have hS : Fintype.card (Site4D (fun _ : Fin 4 => 2 * M)) = (2 * M) ^ 4 := by
        simp [Site4D]
      rw [h6, hS, mul_comm]
    rw [hnat]; push_cast; ring
  unfold plaquetteSusceptibility4D
  rw [hcardP, ← hchi_eq]
  have hMne : (2 * M : ℝ) ≠ 0 := ne_of_gt hMpos
  have hstep : (3 / 2 : ℝ) * (wilsonVariance N (fun _ => 2 * M) β totalPlaquetteSum / (6 * (2 * M : ℝ) ^ 4)) ≤
      (3 / 2 : ℝ) * ((4 * wilsonVariance N (fun _ => 2 * M) β
        (fun U => ∑ r : ZMod (2 * M), axisHyperplanePlaquetteSum (L := fun _ => 2 * M) 0 r U)) /
          (6 * (2 * M : ℝ) ^ 4)) := by
    refine mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hvar4 (by positivity)) (by norm_num)
  refine le_trans hstep (le_of_eq ?_)
  field_simp [hMne]
  ring

/-- **Unconditional `Ω(β⁻²)` lower bound on the 4D spatial-hyperplane plaquette susceptibility**
on every symmetric even 4D torus `L μ = 2 * M` (`2 ≤ M`), for all `N ≥ 2` and `β > 0`:
`((N² - 1) / (864 N² β²)) * avgPlaquette(N, L, β)² ≤ (1 / (2M)³) ∑_{r < 2M} C_{O₀}(r)`. -/
theorem spatial_4dSusceptibility_div_vol3_ge_inv_beta_sq
    {N M : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hN : 2 ≤ N) (hL_sym : ∀ μ, L μ = 2 * M) (hM2 : 2 ≤ M) {β : ℝ} (hβ : 0 < β) :
    (((N : ℝ) ^ 2 - 1) / (864 * (N : ℝ) ^ 2 * β ^ 2)) * (avgPlaquette N L β) ^ 2 ≤
      (∑ r ∈ Finset.range (2 * M),
        sliceConnectedCorrelator N L β (axisHyperplanePlaquetteSum (L := L) 0 0) r) /
          ((2 * M : ℝ) ^ 3) := by
  have hL : ∀ μ : Fin 4, 2 ≤ L μ := fun μ => by rw [hL_sym μ]; omega
  have hsusc := plaquetteSusceptibility4D_ge_inv_beta_sq hN hL hβ
  have hbridge := three_halves_plaquetteSusceptibility4D_le_spatial_4dSusceptibility_div_vol3
    (N := N) hL_sym hM2 (le_of_lt hβ)
  have hmul : (3 / 2 : ℝ) *
      ((((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) * (avgPlaquette N L β) ^ 2) ≤
      (3 / 2 : ℝ) * plaquetteSusceptibility4D N L β :=
    mul_le_mul_of_nonneg_left hsusc (by norm_num)
  have halg : (3 / 2 : ℝ) *
      ((((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) * (avgPlaquette N L β) ^ 2) =
      (((N : ℝ) ^ 2 - 1) / (864 * (N : ℝ) ^ 2 * β ^ 2)) * (avgPlaquette N L β) ^ 2 := by
    ring
  linarith

/-- **Unconditional exponential-decay mass-gap ceiling from 4D plaquette susceptibility and
specific heat**: on every symmetric even 4D torus `L μ = 2 * M` (`2 ≤ M`), for `N ≥ 2`
and `β > 0`, if `O₀ = axisHyperplanePlaquetteSum 0 0` satisfies exponential decay
`C_{O₀}(r) ≤ C_{O₀}(0) * q ^ r` (`0 ≤ q < 1`, `r < 2M`), then
1. `1 - q ≤ (2 / 3) * (C_{O₀}(0) / (2M)³) / plaquetteSusceptibility4D N L β`, and
2. `1 - q ≤ (864 N² β² / ((N² - 1) avgPlaquette(N, L, β)²)) * (C_{O₀}(0) / (2M)³)`. -/
theorem one_sub_decayRate_le_of_plaquetteSusceptibility4D
    {N M : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hN : 2 ≤ N) (hL_sym : ∀ μ, L μ = 2 * M) (hM2 : 2 ≤ M) {β : ℝ} (hβ : 0 < β)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hdecay : ∀ r < 2 * M,
      sliceConnectedCorrelator N L β (axisHyperplanePlaquetteSum (L := L) 0 0) r ≤
        sliceConnectedCorrelator N L β (axisHyperplanePlaquetteSum (L := L) 0 0) 0 * q ^ r) :
    let v0 := sliceConnectedCorrelator N L β (axisHyperplanePlaquetteSum (L := L) 0 0) 0 / ((2 * M : ℝ) ^ 3)
    1 - q ≤ (2 / 3 : ℝ) * v0 / plaquetteSusceptibility4D N L β ∧
      1 - q ≤ (864 * (N : ℝ) ^ 2 * β ^ 2 / (((N : ℝ) ^ 2 - 1) * (avgPlaquette N L β) ^ 2)) * v0 := by
  intro v0
  have hL : ∀ μ : Fin 4, 2 ≤ L μ := fun μ => by rw [hL_sym μ]; omega
  have hMpos : (0 : ℝ) < (2 * M : ℝ) := by positivity
  have h1q : 0 < 1 - q := by linarith
  have hbridge_sum := three_halves_plaquetteSusceptibility4D_le_spatial_4dSusceptibility_div_vol3
    (N := N) hL_sym hM2 (le_of_lt hβ)
  have hgeom := (hypercubic_4dSusceptibility_eq_sum_temporal_and_bounds
    (N := N) (L := L) (M := M) (hL_sym 0) hM2 (le_of_lt hβ))
  have hsum_le : (∑ r ∈ Finset.range (2 * M),
      sliceConnectedCorrelator N L β (axisHyperplanePlaquetteSum (L := L) 0 0) r) ≤
      sliceConnectedCorrelator N L β (axisHyperplanePlaquetteSum (L := L) 0 0) 0 / (1 - q) := by
    rw [← hgeom.1]
    exact hgeom.2.2.2 q hq0 hq1 hdecay
  have hdiv_le : (3 / 2 : ℝ) * plaquetteSusceptibility4D N L β ≤ v0 / (1 - q) := by
    refine le_trans hbridge_sum ?_
    calc (∑ r ∈ Finset.range (2 * M),
            sliceConnectedCorrelator N L β (axisHyperplanePlaquetteSum (L := L) 0 0) r) /
            ((2 * M : ℝ) ^ 3)
        ≤ (sliceConnectedCorrelator N L β (axisHyperplanePlaquetteSum (L := L) 0 0) 0 / (1 - q)) /
            ((2 * M : ℝ) ^ 3) :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = v0 / (1 - q) := by dsimp only [v0]; ring
  have hchi_pos : 0 < plaquetteSusceptibility4D N L β := plaquetteSusceptibility4D_pos hN hL hβ
  have hpart1 : 1 - q ≤ (2 / 3 : ℝ) * v0 / plaquetteSusceptibility4D N L β := by
    rw [le_div_iff₀ hchi_pos]
    have hmul := (le_div_iff₀ h1q).mp hdiv_le
    linarith
  refine ⟨hpart1, ?_⟩
  have hsusc_ge := plaquetteSusceptibility4D_ge_inv_beta_sq hN hL hβ
  have havg_pos : 0 < avgPlaquette N L β := avgPlaquette_pos hN hL hβ
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlo_pos : 0 < (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) * (avgPlaquette N L β) ^ 2 := by
    positivity
  have hv0_nn : 0 ≤ v0 := by
    dsimp only [v0]
    refine div_nonneg ?_ (by positivity)
    have h0 := (axisConnectedCorrelator_nonneg_and_unit_logConvex (N := N) (L := L) 0 (M := M)
      (hL_sym 0) hM2 (le_of_lt hβ) (isAxisZeroSliceObservable_axisHyperplanePlaquetteSum 0)
      (axisHyperplanePlaquetteSum_gaugeTransform 0 0)
      (continuous_axisHyperplanePlaquetteSum 0 0)).1 0
    simpa [axisConnectedCorrelator_zero_eq_slice] using h0
  refine le_trans hpart1 ?_
  have hstep : (2 / 3 : ℝ) * v0 / plaquetteSusceptibility4D N L β ≤
      (2 / 3 : ℝ) * v0 / ((((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) * (avgPlaquette N L β) ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) hlo_pos hsusc_ge
  refine le_trans hstep (le_of_eq ?_)
  have hN2_ne : (N : ℝ) ^ 2 - 1 ≠ 0 := ne_of_gt hN2_pos
  have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hβ_ne : β ≠ 0 := ne_of_gt hβ
  have havg_ne : avgPlaquette N L β ≠ 0 := ne_of_gt havg_pos
  field_simp [hN2_ne, hNr_ne, hβ_ne, havg_ne]
  ring

end TruthMines.YangMills4DMassGap

end
