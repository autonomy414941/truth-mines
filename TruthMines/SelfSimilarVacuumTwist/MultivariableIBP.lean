import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TruthMines.SelfSimilarVacuumTwist.LinearizedAndIncomingData

/-!
# Full 4D Multivariable Integration-by-Parts Annihilation of `linearizedRicci` by `axialLambdaIBP`

This module proves the **full 4D Cartesian multivariable integration-by-parts theorem** on the
closed self-similar double-cone wedge `SelfSimilarDoubleCone`:

* `axialLambdaIBP_linearizedRicciWithin_eq_zero`:
  for **every** `C²` symmetric degree-0-homogeneous (`L^W_K h = 2 h`) `4 × 4` Cartesian tensor
  perturbation `h : Spacetime4 → MetricTensor4` on `SelfSimilarDoubleCone`—with **zero boundary
  conditions** on `{t = -r}` or `{t = +r}`, **zero axisymmetry assumptions** (all `m ≠ 0`
  azimuthal modes included), **zero parity assumptions**, **zero harmonic restrictions** (all 7
  polar tensor sectors and all `ℓ ≠ 2` multipoles decouple identically), and **zero gauge-fixing
  conditions**—the pole-free `C⁰`-bounded functional `axialLambdaIBP` annihilates the
  domain-intrinsic linearized 4D Ricci tensor identically:
  `axialLambdaIBP (linearizedRicciWithin SelfSimilarDoubleCone h) = 0`.
* `axialLambdaIBP_linearizedRicci_eq_zero`:
  the corresponding ambient corollary on `{x : Spacetime4 | 0 < spatialRadiusSq x}`.
-/

set_option autoImplicit false

open scoped Topology
open MeasureTheory Filter

namespace TruthMines.SelfSimilarVacuumTwist

noncomputable section

/-! ## Part 0: 1D Axial `ℓ = 2` Adjoint Primitive and Boundary Cancellation -/

/-- Axial `ℓ = 2` linearized Ricci `(r, φ)` amplitude `R₁₃(s)`. -/
noncomputable def axialDRic13Explicit (dh₀ d2h₀ h₁ d2h₁ dh₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * s * d2h₀ s + (1 / 2 : ℝ) * d2h₁ s + dh₀ s + 2 * h₁ s + 2 * s * dh₂ s

/-- Axial `ℓ = 2` `(1 - u²) ∂_u`-projected linearized Ricci amplitude `r23Proj(D Ric_η(h))(s)`. -/
noncomputable def axialR23ProjExplicit (dh₀ h₁ dh₁ d2h₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (1 - s ^ 2) * d2h₂ s + (1 / 2 : ℝ) * s * dh₁ s -
    (1 / 2 : ℝ) * h₁ s + (1 / 2 : ℝ) * dh₀ s

/-- Exact 4-term first-order primitive `F(s)` for the gauge-invariant axial `ℓ = 2` integrand. -/
noncomputable def axialAdjointPrimitiveExplicit (dh₀ h₁ dh₁ dh₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (s * (3 * s ^ 2 - 5) / 4) * h₁ s +
    (s * (3 * s ^ 2 - 1) / 4) * dh₀ s +
    ((3 * s ^ 2 - 1) / 4) * dh₁ s +
    ((3 * s ^ 4 - 2 * s ^ 2 - 1) / 4) * dh₂ s

theorem hasDerivAt_axialAdjointPrimitiveExplicit {dh₀ d2h₀ h₁ dh₁ d2h₁ dh₂ d2h₂ : ℝ → ℝ} {s : ℝ}
    (hdh₀ : HasDerivAt dh₀ (d2h₀ s) s)
    (hh₁ : HasDerivAt h₁ (dh₁ s) s)
    (hdh₁ : HasDerivAt dh₁ (d2h₁ s) s)
    (hdh₂ : HasDerivAt dh₂ (d2h₂ s) s) :
    HasDerivAt (axialAdjointPrimitiveExplicit dh₀ h₁ dh₁ dh₂)
      (legendreP2 s * axialDRic13Explicit dh₀ d2h₀ h₁ d2h₁ dh₂ s +
        ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) *
          axialR23ProjExplicit dh₀ h₁ dh₁ d2h₂ s) s := by
  unfold axialAdjointPrimitiveExplicit legendreP2 axialDRic13Explicit axialR23ProjExplicit
  have hc1 : HasDerivAt (fun x : ℝ => x * (3 * x ^ 2 - 5) / 4) ((9 * s ^ 2 - 5) / 4) s := by
    have hpoly : (fun x : ℝ => x * (3 * x ^ 2 - 5) / 4) =
        fun x : ℝ => (3 * x ^ 3 - 5 * x) / 4 := by funext x; ring
    rw [hpoly]
    have hp3 : HasDerivAt (fun x : ℝ => 3 * x ^ 3) (9 * s ^ 2) s :=
      ((hasDerivAt_pow 3 s).const_mul 3).congr_deriv (by norm_num; ring)
    have hp1 : HasDerivAt (fun x : ℝ => 5 * x) 5 s :=
      ((hasDerivAt_id s).const_mul 5).congr_deriv (by ring)
    exact (hp3.sub hp1).div_const 4
  have hc2 : HasDerivAt (fun x : ℝ => x * (3 * x ^ 2 - 1) / 4) ((9 * s ^ 2 - 1) / 4) s := by
    have hpoly : (fun x : ℝ => x * (3 * x ^ 2 - 1) / 4) =
        fun x : ℝ => (3 * x ^ 3 - x) / 4 := by funext x; ring
    rw [hpoly]
    have hp3 : HasDerivAt (fun x : ℝ => 3 * x ^ 3) (9 * s ^ 2) s :=
      ((hasDerivAt_pow 3 s).const_mul 3).congr_deriv (by norm_num; ring)
    exact (hp3.sub (hasDerivAt_id s)).div_const 4
  have hc3 : HasDerivAt (fun x : ℝ => (3 * x ^ 2 - 1) / 4) (3 * s / 2) s := by
    have hp2 : HasDerivAt (fun x : ℝ => 3 * x ^ 2) (6 * s) s :=
      ((hasDerivAt_pow 2 s).const_mul 3).congr_deriv (by norm_num; ring)
    exact ((hp2.sub_const 1).div_const 4).congr_deriv (by ring)
  have hc4 : HasDerivAt (fun x : ℝ => (3 * x ^ 4 - 2 * x ^ 2 - 1) / 4) (3 * s ^ 3 - s) s := by
    have hp4 : HasDerivAt (fun x : ℝ => 3 * x ^ 4) (12 * s ^ 3) s :=
      ((hasDerivAt_pow 4 s).const_mul 3).congr_deriv (by norm_num; ring)
    have hp2 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * s) s :=
      ((hasDerivAt_pow 2 s).const_mul 2).congr_deriv (by norm_num; ring)
    exact (((hp4.sub hp2).sub_const 1).div_const 4).congr_deriv (by ring)
  exact ((((hc1.mul hh₁).add (hc2.mul hdh₀)).add (hc3.mul hdh₁)).add (hc4.mul hdh₂)).congr_deriv
    (by ring)

theorem axialAdjointPrimitiveExplicit_boundary_cancel
    (dh₀ h₁ dh₁ dh₂ d2h₂ : ℝ → ℝ) :
    (axialAdjointPrimitiveExplicit dh₀ h₁ dh₁ dh₂ 1 -
      axialAdjointPrimitiveExplicit dh₀ h₁ dh₁ dh₂ (-1)) -
      (axialR23ProjExplicit dh₀ h₁ dh₁ d2h₂ 1 +
        axialR23ProjExplicit dh₀ h₁ dh₁ d2h₂ (-1)) = 0 := by
  unfold axialAdjointPrimitiveExplicit axialR23ProjExplicit
  ring

/-! ## Part 1: Double-Cone Interior, `ContDiffOn` Regularity, Schwarz Symmetry, and 4D Euler Identities -/

/-- Open interior `{x ∈ ℝ⁴ | r² > 0 ∧ t² < r²}` of `SelfSimilarDoubleCone`. -/
def SelfSimilarDoubleConeInterior : Set Spacetime4 :=
  {x : Spacetime4 | 0 < spatialRadiusSq x} ∩ {x : Spacetime4 | x 0 ^ 2 < spatialRadiusSq x}

theorem isOpen_selfSimilarDoubleConeInterior : IsOpen SelfSimilarDoubleConeInterior := by
  have hc1 : Continuous spatialRadiusSq := by unfold spatialRadiusSq; fun_prop
  have hc2 : Continuous (fun x : Spacetime4 => x 0 ^ 2) := by fun_prop
  exact (isOpen_lt continuous_const hc1).inter (isOpen_lt hc2 hc1)

theorem selfSimilarDoubleConeInterior_subset :
    SelfSimilarDoubleConeInterior ⊆ SelfSimilarDoubleCone :=
  fun _ ⟨h1, h2⟩ => ⟨h1, le_of_lt h2⟩

theorem selfSimilarDoubleCone_mem_nhds_of_interior {x : Spacetime4}
    (hx : x ∈ SelfSimilarDoubleConeInterior) :
    SelfSimilarDoubleCone ∈ nhds x :=
  Filter.mem_of_superset (isOpen_selfSimilarDoubleConeInterior.mem_nhds hx)
    selfSimilarDoubleConeInterior_subset

theorem spatialRadiusSq_unitRadiusEmbed (s : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    spatialRadiusSq (unitRadiusEmbed s u φ) = 1 := by
  have h1mu : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  simp only [spatialRadiusSq, unitRadiusEmbed, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three]
  calc
    (Real.sqrt (1 - u ^ 2) * Real.cos φ) ^ 2 +
        (Real.sqrt (1 - u ^ 2) * Real.sin φ) ^ 2 + u ^ 2
      = Real.sqrt (1 - u ^ 2) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + u ^ 2 := by ring
    _ = (1 - u ^ 2) * 1 + u ^ 2 := by rw [Real.sq_sqrt h1mu, Real.cos_sq_add_sin_sq]
    _ = 1 := by ring

theorem sphere_rel_unitRadiusEmbed (s : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    (unitRadiusEmbed s u φ 1) ^ 2 + (unitRadiusEmbed s u φ 2) ^ 2 + u ^ 2 - 1 = 0 := by
  have h := spatialRadiusSq_unitRadiusEmbed s hu φ
  unfold spatialRadiusSq at h
  have h3 : unitRadiusEmbed s u φ 3 = u := rfl
  rw [h3] at h
  linarith

theorem unitRadiusEmbed_mem_selfSimilarDoubleCone {s u : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    unitRadiusEmbed s u φ ∈ SelfSimilarDoubleCone := by
  refine ⟨?_, ?_⟩
  · show 0 < spatialRadiusSq (unitRadiusEmbed s u φ)
    rw [spatialRadiusSq_unitRadiusEmbed s hu φ]; norm_num
  · show (unitRadiusEmbed s u φ 0) ^ 2 ≤ spatialRadiusSq (unitRadiusEmbed s u φ)
    rw [spatialRadiusSq_unitRadiusEmbed s hu φ]
    have h0 : unitRadiusEmbed s u φ 0 = s := rfl
    rw [h0]
    nlinarith [hs.1, hs.2]

theorem unitRadiusEmbed_mem_selfSimilarDoubleConeInterior {s u : ℝ}
    (hs : s ∈ Set.Ioo (-1 : ℝ) 1) (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    unitRadiusEmbed s u φ ∈ SelfSimilarDoubleConeInterior := by
  refine ⟨?_, ?_⟩
  · show 0 < spatialRadiusSq (unitRadiusEmbed s u φ)
    rw [spatialRadiusSq_unitRadiusEmbed s hu φ]; norm_num
  · show (unitRadiusEmbed s u φ 0) ^ 2 < spatialRadiusSq (unitRadiusEmbed s u φ)
    rw [spatialRadiusSq_unitRadiusEmbed s hu φ]
    have h0 : unitRadiusEmbed s u φ 0 = s := rfl
    rw [h0]
    nlinarith [hs.1, hs.2]

theorem unitRadiusEmbed_two_pi (s u : ℝ) :
    unitRadiusEmbed s u (2 * Real.pi) = unitRadiusEmbed s u 0 := by
  ext i
  fin_cases i <;> simp [unitRadiusEmbed]

theorem continuous_unitRadiusEmbed :
    Continuous (fun p : ℝ × ℝ × ℝ => unitRadiusEmbed p.1 p.2.1 p.2.2) := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> dsimp [unitRadiusEmbed] <;> fun_prop

theorem partialDerivWithin_eq_partialDeriv_on_interior (F : Spacetime4 → ℝ) (α : Fin 4)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) :
    partialDerivWithin SelfSimilarDoubleCone F α x = partialDeriv F α x := by
  rw [partialDerivWithin, partialDeriv,
    fderivWithin_of_mem_nhds (selfSimilarDoubleCone_mem_nhds_of_interior hx)]

theorem partialDerivWithin_second_eq_on_interior (F : Spacetime4 → ℝ) (α β : Fin 4)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) :
    partialDerivWithin SelfSimilarDoubleCone
      (fun y => partialDerivWithin SelfSimilarDoubleCone F α y) β x =
    partialDeriv (fun y => partialDeriv F α y) β x := by
  rw [partialDerivWithin_eq_partialDeriv_on_interior _ β hx]
  have heq : (fun y => partialDerivWithin SelfSimilarDoubleCone F α y) =ᶠ[nhds x]
      fun y => partialDeriv F α y := by
    filter_upwards [isOpen_selfSimilarDoubleConeInterior.mem_nhds hx] with y hy
    exact partialDerivWithin_eq_partialDeriv_on_interior F α hy
  rw [partialDeriv, partialDeriv, heq.fderiv_eq]

theorem linearizedRicciWithin_eq_linearizedRicci_on_interior (h : Spacetime4 → MetricTensor4)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) :
    linearizedRicciWithin SelfSimilarDoubleCone h x = linearizedRicci h x := by
  have hchr : ∀ γ α β : Fin 4,
      (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone h y γ α β) =ᶠ[nhds x]
      (fun y => linearizedChristoffel h y γ α β) := by
    intro γ α β
    filter_upwards [isOpen_selfSimilarDoubleConeInterior.mem_nhds hx] with y hy
    unfold linearizedChristoffelWithin linearizedChristoffel
    congr 1
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [partialDerivWithin_eq_partialDeriv_on_interior _ α hy,
      partialDerivWithin_eq_partialDeriv_on_interior _ β hy,
      partialDerivWithin_eq_partialDeriv_on_interior _ δ hy]
  ext α β
  simp only [linearizedRicciWithin, linearizedRicci, Matrix.of_apply]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [partialDerivWithin_eq_partialDeriv_on_interior _ γ hx,
    partialDerivWithin_eq_partialDeriv_on_interior _ β hx]
  congr 1
  · rw [partialDeriv, partialDeriv, (hchr γ α β).fderiv_eq]
  · rw [partialDeriv, partialDeriv, (hchr γ α γ).fderiv_eq]

theorem partialDeriv_comm_of_contDiffAt {F : Spacetime4 → ℝ} {x : Spacetime4}
    (hF : ContDiffAt ℝ 2 F x) (α β : Fin 4) :
    partialDeriv (fun y => partialDeriv F α y) β x =
      partialDeriv (fun y => partialDeriv F β y) α x := by
  have hsymm : IsSymmSndFDerivAt ℝ F x := hF.isSymmSndFDerivAt (by simp)
  have hd1 : ∀ γ : Fin 4,
      fderiv ℝ (fun y => partialDeriv F γ y) x =
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single γ (1 : ℝ)) :
          (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ)).comp (fderiv ℝ (fderiv ℝ F) x) := by
    intro γ
    let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single γ (1 : ℝ))
    have hdiff : DifferentiableAt ℝ (fderiv ℝ F) x :=
      (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hpa : (fun y => partialDeriv F γ y) = fun y => L (fderiv ℝ F y) := rfl
    rw [hpa]
    exact (L.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  rw [partialDeriv, partialDeriv, hd1 α, hd1 β]
  simpa using hsymm.eq (Pi.single β (1 : ℝ)) (Pi.single α (1 : ℝ))

theorem euler_first_order_on_interior {h : Spacetime4 → MetricTensor4}
    (hhom : ∀ x ∈ SelfSimilarDoubleCone,
      lieDerivMetricWithin SelfSimilarDoubleCone homotheticVec h x = (2 : ℝ) • h x)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) (μ ν : Fin 4) :
    ∑ α : Fin 4, x α * partialDeriv (fun y => h y μ ν) α x = 0 := by
  have hlie := congrArg (fun M => M μ ν) (hhom x (selfSimilarDoubleConeInterior_subset hx))
  have heq : lieDerivMetricWithin SelfSimilarDoubleCone homotheticVec h x μ ν =
      lieDerivMetric homotheticVec h x μ ν := by
    simp only [lieDerivMetricWithin, lieDerivMetric, Matrix.of_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [partialDerivWithin_eq_partialDeriv_on_interior _ α hx,
      partialDerivWithin_eq_partialDeriv_on_interior _ μ hx,
      partialDerivWithin_eq_partialDeriv_on_interior _ ν hx]
  rw [heq, lieDerivMetric_homotheticVec_apply] at hlie
  simp only [Matrix.smul_apply, smul_eq_mul] at hlie
  linarith

theorem euler_second_order_on_interior {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone)
    (hhom : ∀ x ∈ SelfSimilarDoubleCone,
      lieDerivMetricWithin SelfSimilarDoubleCone homotheticVec h x = (2 : ℝ) • h x)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) (μ ν γ : Fin 4) :
    partialDeriv (fun y => h y μ ν) γ x +
      ∑ α : Fin 4, x α *
        partialDeriv (fun z => partialDeriv (fun y => h y μ ν) γ z) α x = 0 := by
  let F : Spacetime4 → ℝ := fun y => h y μ ν
  have hF : ContDiffAt ℝ 2 F x :=
    (hC2 μ ν).contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hx)
  have hd1_diff : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => partialDeriv F α y) x := by
    intro α
    let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single α (1 : ℝ))
    have hdiff : DifferentiableAt ℝ (fderiv ℝ F) x :=
      (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact L.differentiableAt.comp x hdiff
  have hzero : partialDeriv (fun y => ∑ α : Fin 4, y α * partialDeriv F α y) γ x = 0 := by
    have heq : (fun y => ∑ α : Fin 4, y α * partialDeriv F α y) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_selfSimilarDoubleConeInterior.mem_nhds hx] with y hy
      exact euler_first_order_on_interior hhom hy μ ν
    rw [partialDeriv, heq.fderiv_eq]
    simp
  have hexp : partialDeriv (fun y : Spacetime4 => ∑ α : Fin 4, y α * partialDeriv F α y) γ x =
      partialDeriv F γ x +
        ∑ α : Fin 4, x α * partialDeriv (fun y => partialDeriv F α y) γ x := by
    have hrew : (fun y : Spacetime4 => ∑ α : Fin 4, y α * partialDeriv F α y) =
        fun y => ((y 0 * partialDeriv F 0 y + y 1 * partialDeriv F 1 y) +
          y 2 * partialDeriv F 2 y) + y 3 * partialDeriv F 3 y := by
      funext y; simp [Fin.sum_univ_four]
    rw [hrew]
    have hcoord : ∀ α : Fin 4, DifferentiableAt ℝ (fun y : Spacetime4 => y α) x :=
      fun α => differentiableAt_coord α x
    have hm : ∀ α : Fin 4, DifferentiableAt ℝ (fun y : Spacetime4 => y α * partialDeriv F α y) x :=
      fun α => (hcoord α).fun_mul (hd1_diff α)
    rw [partialDeriv_add (((hm 0).fun_add (hm 1)).fun_add (hm 2)) (hm 3),
      partialDeriv_add ((hm 0).fun_add (hm 1)) (hm 2),
      partialDeriv_add (hm 0) (hm 1)]
    simp only [partialDeriv_mul (hcoord _) (hd1_diff _), partialDeriv_coord, Fin.sum_univ_four]
    fin_cases γ <;> (simp; try ring)
  rw [hexp] at hzero
  have hcomm : (∑ α : Fin 4, x α * partialDeriv (fun y => partialDeriv F α y) γ x) =
      ∑ α : Fin 4, x α * partialDeriv (fun y => partialDeriv F γ y) α x := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [partialDeriv_comm_of_contDiffAt hF α γ]
  dsimp [F] at hzero hcomm
  linarith [hzero, hcomm]

theorem contDiffOn_one_partialDerivWithin_of_contDiffOn_two {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ 2 F SelfSimilarDoubleCone) (α : Fin 4) :
    ContDiffOn ℝ 1 (fun y => partialDerivWithin SelfSimilarDoubleCone F α y)
      SelfSimilarDoubleCone := by
  let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single α (1 : ℝ))
  have hf1 : ContDiffOn ℝ 1 (fderivWithin ℝ F SelfSimilarDoubleCone) SelfSimilarDoubleCone :=
    hF.fderivWithin uniqueDiffOn_selfSimilarDoubleCone (by norm_num)
  exact L.contDiff.comp_contDiffOn hf1

theorem continuousOn_partialDerivWithin_of_contDiffOn {F : Spacetime4 → ℝ} {n : WithTop ℕ∞}
    (hF : ContDiffOn ℝ n F SelfSimilarDoubleCone) (hn : 1 ≤ n) (α : Fin 4) :
    ContinuousOn (fun x => partialDerivWithin SelfSimilarDoubleCone F α x)
      SelfSimilarDoubleCone := by
  let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single α (1 : ℝ))
  have hf0 : ContDiffOn ℝ 0 (fderivWithin ℝ F SelfSimilarDoubleCone) SelfSimilarDoubleCone :=
    hF.fderivWithin uniqueDiffOn_selfSimilarDoubleCone (by simpa using hn)
  exact L.continuous.comp_continuousOn hf0.continuousOn

theorem continuousOn_partialDerivWithin_second_of_contDiffOn {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ 2 F SelfSimilarDoubleCone) (α β : Fin 4) :
    ContinuousOn
      (fun x => partialDerivWithin SelfSimilarDoubleCone
        (fun y => partialDerivWithin SelfSimilarDoubleCone F α y) β x)
      SelfSimilarDoubleCone :=
  continuousOn_partialDerivWithin_of_contDiffOn
    (contDiffOn_one_partialDerivWithin_of_contDiffOn_two hF α) le_rfl β

theorem continuousOn_linearizedRicciWithin {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone)
    (α β : Fin 4) :
    ContinuousOn (fun x => linearizedRicciWithin SelfSimilarDoubleCone h x α β)
      SelfSimilarDoubleCone := by
  have hchr_c1 : ∀ γ σ τ : Fin 4,
      ContDiffOn ℝ 1 (fun x => linearizedChristoffelWithin SelfSimilarDoubleCone h x γ σ τ)
        SelfSimilarDoubleCone := by
    intro γ σ τ
    have pd_c1 : ∀ μ ν ρ : Fin 4,
        ContDiffOn ℝ 1
          (fun y => partialDerivWithin SelfSimilarDoubleCone (fun z => h z μ ν) ρ y)
          SelfSimilarDoubleCone := fun μ ν ρ =>
      contDiffOn_one_partialDerivWithin_of_contDiffOn_two (hC2 μ ν) ρ
    unfold linearizedChristoffelWithin
    refine contDiffOn_const.mul (ContDiffOn.sum fun δ _ => ?_)
    exact contDiffOn_const.mul (((pd_c1 δ τ σ).add (pd_c1 δ σ τ)).sub (pd_c1 σ τ δ))
  simp only [linearizedRicciWithin, Matrix.of_apply]
  refine continuousOn_finsetSum Finset.univ fun γ _ => ?_
  exact (continuousOn_partialDerivWithin_of_contDiffOn (hchr_c1 γ α β) le_rfl γ).sub
    (continuousOn_partialDerivWithin_of_contDiffOn (hchr_c1 γ α γ) le_rfl β)

/-! ## Part 2: `PolyJet1` & `Jet1` Automatic Differentiation and 20-Pair 4D `(u, φ)`-Divergence Algebra -/

/-- Pure-algebraic value + 4D gradient pair matching `Jet1` combinators definitionally (`rfl`). -/
structure PolyJet1 where
  val : ℝ
  d : Fin 4 → ℝ

namespace PolyJet1

def const (c : ℝ) : PolyJet1 := ⟨c, fun _ => 0⟩
def var0 (s : ℝ) : PolyJet1 := ⟨s, fin4Select 1 0 0 0⟩
def var1 (y1 : ℝ) : PolyJet1 := ⟨y1, fin4Select 0 1 0 0⟩
def var2 (y2 : ℝ) : PolyJet1 := ⟨y2, fin4Select 0 0 1 0⟩
def var3 (u : ℝ) : PolyJet1 := ⟨u, fin4Select 0 0 0 1⟩

def add (A B : PolyJet1) : PolyJet1 := ⟨A.val + B.val, fun α => A.d α + B.d α⟩
def sub (A B : PolyJet1) : PolyJet1 := ⟨A.val - B.val, fun α => A.d α - B.d α⟩
def neg (A : PolyJet1) : PolyJet1 := ⟨-A.val, fun α => -A.d α⟩
def smul (c : ℝ) (A : PolyJet1) : PolyJet1 := ⟨c * A.val, fun α => c * A.d α⟩
def mul (A B : PolyJet1) : PolyJet1 :=
  ⟨A.val * B.val, fun α => A.d α * B.val + A.val * B.d α⟩

def entryH (H : Fin 4 → Fin 4 → ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : PolyJet1 :=
  ⟨H μ ν, fun α => D1 μ ν α⟩

def entryD1 (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ) (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (μ ν β : Fin 4) : PolyJet1 :=
  ⟨D1 μ ν β, fun α => D2 μ ν β α⟩

end PolyJet1

/-- First-order Cartesian automatic-differentiation bundle at `x ∈ ℝ⁴`. -/
structure Jet1 (x : Spacetime4) where
  fn : Spacetime4 → ℝ
  pj : PolyJet1
  eq_val : fn x = pj.val
  diff : DifferentiableAt ℝ fn x
  eq_pd : ∀ α : Fin 4, partialDeriv fn α x = pj.d α

namespace Jet1

def const (x : Spacetime4) (c : ℝ) : Jet1 x where
  fn := fun _ => c
  pj := PolyJet1.const c
  eq_val := rfl
  diff := differentiableAt_const c
  eq_pd := fun α => partialDeriv_const c α x

def var0 (x : Spacetime4) : Jet1 x where
  fn := fun y => y 0
  pj := PolyJet1.var0 (x 0)
  eq_val := rfl
  diff := differentiableAt_coord 0 x
  eq_pd := fun α => by rw [partialDeriv_coord]; fin_cases α <;> rfl

def var1 (x : Spacetime4) : Jet1 x where
  fn := fun y => y 1
  pj := PolyJet1.var1 (x 1)
  eq_val := rfl
  diff := differentiableAt_coord 1 x
  eq_pd := fun α => by rw [partialDeriv_coord]; fin_cases α <;> rfl

def var2 (x : Spacetime4) : Jet1 x where
  fn := fun y => y 2
  pj := PolyJet1.var2 (x 2)
  eq_val := rfl
  diff := differentiableAt_coord 2 x
  eq_pd := fun α => by rw [partialDeriv_coord]; fin_cases α <;> rfl

def var3 (x : Spacetime4) : Jet1 x where
  fn := fun y => y 3
  pj := PolyJet1.var3 (x 3)
  eq_val := rfl
  diff := differentiableAt_coord 3 x
  eq_pd := fun α => by rw [partialDeriv_coord]; fin_cases α <;> rfl

def add {x : Spacetime4} (A B : Jet1 x) : Jet1 x where
  fn := fun y => A.fn y + B.fn y
  pj := A.pj.add B.pj
  eq_val := by dsimp [PolyJet1.add]; rw [A.eq_val, B.eq_val]
  diff := A.diff.fun_add B.diff
  eq_pd := fun α => by rw [partialDeriv_add A.diff B.diff α, A.eq_pd, B.eq_pd]; rfl

def sub {x : Spacetime4} (A B : Jet1 x) : Jet1 x where
  fn := fun y => A.fn y - B.fn y
  pj := A.pj.sub B.pj
  eq_val := by dsimp [PolyJet1.sub]; rw [A.eq_val, B.eq_val]
  diff := A.diff.fun_sub B.diff
  eq_pd := fun α => by rw [partialDeriv_sub A.diff B.diff α, A.eq_pd, B.eq_pd]; rfl

def neg {x : Spacetime4} (A : Jet1 x) : Jet1 x where
  fn := fun y => -A.fn y
  pj := A.pj.neg
  eq_val := by dsimp [PolyJet1.neg]; rw [A.eq_val]
  diff := A.diff.fun_neg
  eq_pd := fun α => by rw [partialDeriv_neg, A.eq_pd]; rfl

def smul {x : Spacetime4} (c : ℝ) (A : Jet1 x) : Jet1 x where
  fn := fun y => c * A.fn y
  pj := A.pj.smul c
  eq_val := by dsimp [PolyJet1.smul]; rw [A.eq_val]
  diff := (differentiableAt_const c).fun_mul A.diff
  eq_pd := fun α => by rw [partialDeriv_const_mul c A.diff α, A.eq_pd]; rfl

def mul {x : Spacetime4} (A B : Jet1 x) : Jet1 x where
  fn := fun y => A.fn y * B.fn y
  pj := A.pj.mul B.pj
  eq_val := by dsimp [PolyJet1.mul]; rw [A.eq_val, B.eq_val]
  diff := A.diff.fun_mul B.diff
  eq_pd := fun α => by
    rw [partialDeriv_mul A.diff B.diff α, A.eq_pd, B.eq_pd, A.eq_val, B.eq_val]; rfl

end Jet1

theorem hasDerivAt_comp_spacetime4 {F : Spacetime4 → ℝ} {γ : ℝ → Spacetime4}
    {γ' : Spacetime4} {t₀ : ℝ}
    (hF : DifferentiableAt ℝ F (γ t₀)) (hγ : HasDerivAt γ γ' t₀) :
    HasDerivAt (fun t => F (γ t)) (∑ α : Fin 4, γ' α * partialDeriv F α (γ t₀)) t₀ := by
  have hcomp : HasDerivAt (fun t => F (γ t)) (fderiv ℝ F (γ t₀) γ') t₀ :=
    hF.hasFDerivAt.comp_hasDerivAt t₀ hγ
  have hdecomp : γ' = ∑ α : Fin 4, (γ' α) • (Pi.single α (1 : ℝ) : Spacetime4) := by
    ext i
    simp [Fin.sum_univ_four]
    fin_cases i <;> simp
  refine hcomp.congr_deriv ?_
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, partialDeriv]

theorem hasDerivAt_unitRadiusEmbed_s (s u φ : ℝ) :
    HasDerivAt (fun t => unitRadiusEmbed t u φ) (fin4Select 1 0 0 0) s := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [unitRadiusEmbed] using hasDerivAt_id' s
  · simpa [unitRadiusEmbed] using hasDerivAt_const s (Real.sqrt (1 - u ^ 2) * Real.cos φ)
  · simpa [unitRadiusEmbed] using hasDerivAt_const s (Real.sqrt (1 - u ^ 2) * Real.sin φ)
  · simpa [unitRadiusEmbed] using hasDerivAt_const s u

theorem hasDerivAt_unitRadiusEmbed_phi (s u φ : ℝ) :
    HasDerivAt (fun ψ => unitRadiusEmbed s u ψ)
      (fin4Select 0 (-(unitRadiusEmbed s u φ 2)) (unitRadiusEmbed s u φ 1) 0) φ := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [unitRadiusEmbed] using hasDerivAt_const φ s
  · simpa [unitRadiusEmbed, mul_neg] using (Real.hasDerivAt_cos φ).const_mul (Real.sqrt (1 - u ^ 2))
  · simpa [unitRadiusEmbed] using (Real.hasDerivAt_sin φ).const_mul (Real.sqrt (1 - u ^ 2))
  · simpa [unitRadiusEmbed] using hasDerivAt_const φ u

theorem hasDerivAt_unitRadiusEmbed_u (s : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) (φ : ℝ) :
    HasDerivAt (fun w => unitRadiusEmbed s w φ)
      (fin4Select 0
        (-(u * unitRadiusEmbed s u φ 1) / (1 - u ^ 2))
        (-(u * unitRadiusEmbed s u φ 2) / (1 - u ^ 2))
        1) u := by
  have h1mu : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hne : 1 - u ^ 2 ≠ 0 := ne_of_gt h1mu
  have hsqrt_ne : Real.sqrt (1 - u ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1mu)
  have hpoly : HasDerivAt (fun w : ℝ => 1 - w ^ 2) (-2 * u) u := by
    have hp2 : HasDerivAt (fun w : ℝ => w ^ 2) (2 * u) u :=
      (hasDerivAt_pow 2 u).congr_deriv (by norm_num)
    exact ((hasDerivAt_const u (1 : ℝ)).sub hp2).congr_deriv (by ring)
  have hsq : HasDerivAt (fun w : ℝ => Real.sqrt (1 - w ^ 2))
      (-u / Real.sqrt (1 - u ^ 2)) u :=
    (hpoly.sqrt hne).congr_deriv (by ring)
  have hrew : ∀ c : ℝ, (-u / Real.sqrt (1 - u ^ 2)) * c =
      -(u * (Real.sqrt (1 - u ^ 2) * c)) / (1 - u ^ 2) := by
    intro c
    have hsq2 : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (le_of_lt h1mu)
    field_simp [hne, hsqrt_ne]
    rw [hsq2]
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [unitRadiusEmbed] using hasDerivAt_const u s
  · have hm := hsq.mul_const (Real.cos φ)
    rw [hrew (Real.cos φ)] at hm
    simpa [unitRadiusEmbed] using hm
  · have hm := hsq.mul_const (Real.sin φ)
    rw [hrew (Real.sin φ)] at hm
    simpa [unitRadiusEmbed] using hm
  · simpa [unitRadiusEmbed] using hasDerivAt_id' u

/-! ### Pure-Algebraic 2nd-Jet Operators via `PolyJet1` and 20-Component Ideal Decomposition -/

def etJet : Spacetime4 := fin4Select 1 0 0 0
def erJet (y1 y2 u : ℝ) : Spacetime4 := fin4Select 0 y1 y2 u
def duSJet (y1 y2 u : ℝ) : Spacetime4 := fin4Select 0 (-u * y1) (-u * y2) (1 - u ^ 2)
def ephJet (y1 y2 : ℝ) : Spacetime4 := fin4Select 0 (-y2) y1 0

def bilJet (M : Fin 4 → Fin 4 → ℝ) (v w : Spacetime4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, v μ * M μ ν * w ν

def linChrDerivJet (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (γ α β σ : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * (fin4Select (-1 : ℝ) 1 1 1 γ) *
    (D2 γ β α σ + D2 γ α β σ - D2 α β γ σ)

def linRicJet (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (α β : Fin 4) : ℝ :=
  ∑ γ : Fin 4, (linChrDerivJet D2 γ α β γ - linChrDerivJet D2 γ α γ β)

def dsPJ (P : PolyJet1) : ℝ := P.d 0

def duScaledPJ (y1 y2 u : ℝ) (P : PolyJet1) : ℝ :=
  -u * y1 * P.d 1 - u * y2 * P.d 2 + (1 - u ^ 2) * P.d 3

def dphiPJ (y1 y2 : ℝ) (P : PolyJet1) : ℝ :=
  -y2 * P.d 1 + y1 * P.d 2

def a0PJ (y1 y2 : ℝ) (H : Fin 4 → Fin 4 → ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ) : PolyJet1 :=
  ((PolyJet1.var2 y2).neg.mul (PolyJet1.entryH H D1 0 1)).add
    ((PolyJet1.var1 y1).mul (PolyJet1.entryH H D1 0 2))

def ds_a0PJ (y1 y2 : ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : PolyJet1 :=
  ((PolyJet1.var2 y2).neg.mul (PolyJet1.entryD1 D1 D2 0 1 0)).add
    ((PolyJet1.var1 y1).mul (PolyJet1.entryD1 D1 D2 0 2 0))

def a1PJ (y1 y2 u : ℝ) (H : Fin 4 → Fin 4 → ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ) : PolyJet1 :=
  let v1 := PolyJet1.var1 y1
  let v2 := PolyJet1.var2 y2
  let v3 := PolyJet1.var3 u
  let nv2 := v2.neg
  (((v1.mul (PolyJet1.entryH H D1 1 1)).add (v2.mul (PolyJet1.entryH H D1 2 1))).add
      (v3.mul (PolyJet1.entryH H D1 3 1))).mul nv2
  |>.add
    ((((v1.mul (PolyJet1.entryH H D1 1 2)).add (v2.mul (PolyJet1.entryH H D1 2 2))).add
      (v3.mul (PolyJet1.entryH H D1 3 2))).mul v1)

def ds_a1PJ (y1 y2 u : ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : PolyJet1 :=
  let v1 := PolyJet1.var1 y1
  let v2 := PolyJet1.var2 y2
  let v3 := PolyJet1.var3 u
  let nv2 := v2.neg
  (((v1.mul (PolyJet1.entryD1 D1 D2 1 1 0)).add (v2.mul (PolyJet1.entryD1 D1 D2 2 1 0))).add
      (v3.mul (PolyJet1.entryD1 D1 D2 3 1 0))).mul nv2
  |>.add
    ((((v1.mul (PolyJet1.entryD1 D1 D2 1 2 0)).add (v2.mul (PolyJet1.entryD1 D1 D2 2 2 0))).add
      (v3.mul (PolyJet1.entryD1 D1 D2 3 2 0))).mul v1)

/-- `PolyJet1` for `(1 - u²) ∂_u a₁ = -u y₁ ∂₁ a₁ - u y₂ ∂₂ a₁ + (1 - u²) ∂₃ a₁`. -/
def du_a1PJ (y1 y2 u : ℝ) (H : Fin 4 → Fin 4 → ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : PolyJet1 :=
  let v1 := PolyJet1.var1 y1
  let v2 := PolyJet1.var2 y2
  let v3 := PolyJet1.var3 u
  let nv2 := v2.neg
  let one_mu2 := (PolyJet1.const 1).sub (v3.mul v3)
  let rowD1 (β : Fin 4) :=
    (((v1.mul (PolyJet1.entryD1 D1 D2 1 1 β)).add (v2.mul (PolyJet1.entryD1 D1 D2 2 1 β))).add
        (v3.mul (PolyJet1.entryD1 D1 D2 3 1 β))).mul nv2
    |>.add
      ((((v1.mul (PolyJet1.entryD1 D1 D2 1 2 β)).add (v2.mul (PolyJet1.entryD1 D1 D2 2 2 β))).add
        (v3.mul (PolyJet1.entryD1 D1 D2 3 2 β))).mul v1)
  let da1_1 := ((PolyJet1.entryH H D1 1 1).mul nv2).add ((PolyJet1.entryH H D1 1 2).mul v1)
    |>.add (rowD1 1)
    |>.add (((v1.mul (PolyJet1.entryH H D1 1 2)).add (v2.mul (PolyJet1.entryH H D1 2 2))).add
      (v3.mul (PolyJet1.entryH H D1 3 2)))
  let da1_2 := ((PolyJet1.entryH H D1 2 1).mul nv2).add ((PolyJet1.entryH H D1 2 2).mul v1)
    |>.add (rowD1 2)
    |>.sub (((v1.mul (PolyJet1.entryH H D1 1 1)).add (v2.mul (PolyJet1.entryH H D1 2 1))).add
      (v3.mul (PolyJet1.entryH H D1 3 1)))
  let da1_3 := ((PolyJet1.entryH H D1 3 1).mul nv2).add ((PolyJet1.entryH H D1 3 2).mul v1)
    |>.add (rowD1 3)
  ((((v3.neg.mul v1).mul da1_1).sub ((v3.mul v2).mul da1_2)).add (one_mu2.mul da1_3))

def a2PJ (y1 y2 u : ℝ) (H : Fin 4 → Fin 4 → ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ) : PolyJet1 :=
  let v1 := PolyJet1.var1 y1
  let v2 := PolyJet1.var2 y2
  let v3 := PolyJet1.var3 u
  let nv2 := v2.neg
  let w1 := v3.neg.mul v1
  let w2 := v3.neg.mul v2
  let w3 := (PolyJet1.const 1).sub (v3.mul v3)
  (((w1.mul (PolyJet1.entryH H D1 1 1)).add (w2.mul (PolyJet1.entryH H D1 2 1))).add
      (w3.mul (PolyJet1.entryH H D1 3 1))).mul nv2
  |>.add
    ((((w1.mul (PolyJet1.entryH H D1 1 2)).add (w2.mul (PolyJet1.entryH H D1 2 2))).add
      (w3.mul (PolyJet1.entryH H D1 3 2))).mul v1)

def ds_a2PJ (y1 y2 u : ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : PolyJet1 :=
  let v1 := PolyJet1.var1 y1
  let v2 := PolyJet1.var2 y2
  let v3 := PolyJet1.var3 u
  let nv2 := v2.neg
  let w1 := v3.neg.mul v1
  let w2 := v3.neg.mul v2
  let w3 := (PolyJet1.const 1).sub (v3.mul v3)
  (((w1.mul (PolyJet1.entryD1 D1 D2 1 1 0)).add (w2.mul (PolyJet1.entryD1 D1 D2 2 1 0))).add
      (w3.mul (PolyJet1.entryD1 D1 D2 3 1 0))).mul nv2
  |>.add
    ((((w1.mul (PolyJet1.entryD1 D1 D2 1 2 0)).add (w2.mul (PolyJet1.entryD1 D1 D2 2 2 0))).add
      (w3.mul (PolyJet1.entryD1 D1 D2 3 2 0))).mul v1)

def phiU13PJ (s y1 y2 u : ℝ) (H : Fin 4 → Fin 4 → ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : PolyJet1 :=
  let v0 := PolyJet1.var0 s
  let v3 := PolyJet1.var3 u
  let one_m3u2 := (PolyJet1.const 1).sub ((v3.mul v3).smul 3)
  (((v3.mul (du_a1PJ y1 y2 u H D1 D2)).smul (3 / 2 : ℝ)).sub
      ((one_m3u2.mul (a1PJ y1 y2 u H D1)).smul (3 / 2 : ℝ))
    |>.add (((v3.mul v0).mul (ds_a2PJ y1 y2 u D1 D2)).smul (3 / 2 : ℝ))).smul (5 / 12 : ℝ)

def psi13PJ (s y1 y2 u : ℝ) (H : Fin 4 → Fin 4 → ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : PolyJet1 :=
  let v0 := PolyJet1.var0 s
  let v1 := PolyJet1.var1 y1
  let v2 := PolyJet1.var2 y2
  let v3 := PolyJet1.var3 u
  let u2_m1 := (v3.mul v3).sub (PolyJet1.const 1)
  let one_m2u2 := (PolyJet1.const 1).sub ((v3.mul v3).smul 2)
  let t_sp := ((((v1.mul v1).mul v3).neg).mul (PolyJet1.entryD1 D1 D2 1 1 3)).sub
      ((((v1.mul v2).mul v3).smul 2).mul (PolyJet1.entryD1 D1 D2 1 2 3))
    |>.sub (((v2.mul v2).mul v3).mul (PolyJet1.entryD1 D1 D2 2 2 3))
  let t_y1 := v1.mul
    (((u2_m1.mul (PolyJet1.entryD1 D1 D2 0 1 0)).sub
        ((v0.mul v3).mul (PolyJet1.entryD1 D1 D2 1 3 0)))
      |>.add (one_m2u2.mul (PolyJet1.entryD1 D1 D2 1 3 3))
      |>.sub (v3.mul (PolyJet1.entryH H D1 1 3)))
  let t_y2 := v2.mul
    (((u2_m1.mul (PolyJet1.entryD1 D1 D2 0 2 0)).sub
        ((v0.mul v3).mul (PolyJet1.entryD1 D1 D2 2 3 0)))
      |>.add (one_m2u2.mul (PolyJet1.entryD1 D1 D2 2 3 3))
      |>.sub (v3.mul (PolyJet1.entryH H D1 2 3)))
  let t_rem := u2_m1.mul
    ((((((v0.mul (PolyJet1.entryD1 D1 D2 0 0 0)).add (v3.mul (PolyJet1.entryD1 D1 D2 0 3 0))).sub
        (v0.mul (PolyJet1.entryD1 D1 D2 3 3 0))).sub (v3.mul (PolyJet1.entryD1 D1 D2 3 3 3))).add
        (PolyJet1.entryH H D1 0 0)).sub (PolyJet1.entryH H D1 3 3))
  (v3.mul (((t_sp.add t_y1).add t_y2).add t_rem)).smul (-(5 / 8 : ℝ))

def phiU23PJ (s y1 y2 u : ℝ) (H : Fin 4 → Fin 4 → ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : PolyJet1 :=
  let v0 := PolyJet1.var0 s
  let v3 := PolyJet1.var3 u
  let one_mu2 := (PolyJet1.const 1).sub (v3.mul v3)
  (one_mu2.mul
    (((v0.mul (ds_a1PJ y1 y2 u D1 D2)).sub (a1PJ y1 y2 u H D1)).add (ds_a0PJ y1 y2 D1 D2))).smul
      (-(5 / 32 : ℝ))

def psi23PJ (s y1 y2 u : ℝ) (H : Fin 4 → Fin 4 → ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : PolyJet1 :=
  let v0 := PolyJet1.var0 s
  let v1 := PolyJet1.var1 y1
  let v2 := PolyJet1.var2 y2
  let v3 := PolyJet1.var3 u
  let one_mu2 := (PolyJet1.const 1).sub (v3.mul v3)
  let b1 := (((v0.mul v3).mul (PolyJet1.entryD1 D1 D2 0 0 0)).add
      (PolyJet1.entryD1 D1 D2 0 0 3)).add (v3.mul (PolyJet1.entryH H D1 0 0))
    |>.sub (one_mu2.mul (PolyJet1.entryD1 D1 D2 0 3 0))
  let b2 := v3.mul ((v1.mul (PolyJet1.entryD1 D1 D2 0 1 0)).add
    (v2.mul (PolyJet1.entryD1 D1 D2 0 2 0)))
  let b3 := (((v1.mul v1).mul (PolyJet1.entryD1 D1 D2 1 1 3)).add
      (((v1.mul v2).smul 2).mul (PolyJet1.entryD1 D1 D2 1 2 3))).add
    ((v2.mul v2).mul (PolyJet1.entryD1 D1 D2 2 2 3))
  let b4 := v1.mul
    ((((v0.mul (PolyJet1.entryD1 D1 D2 1 3 0)).add
        ((v1.smul 2).mul (PolyJet1.entryD1 D1 D2 1 3 1))).add
      ((v2.smul 2).mul (PolyJet1.entryD1 D1 D2 1 3 2))).sub (PolyJet1.entryH H D1 1 3))
  let b5 := v2.mul
    ((((v0.mul (PolyJet1.entryD1 D1 D2 2 3 0)).add
        ((v1.smul 2).mul (PolyJet1.entryD1 D1 D2 2 3 1))).add
      ((v2.smul 2).mul (PolyJet1.entryD1 D1 D2 2 3 2))).sub (PolyJet1.entryH H D1 2 3))
  let b6 := (((v0.mul v3).mul (PolyJet1.entryD1 D1 D2 3 3 0)).add
    ((v3.mul v3).mul (PolyJet1.entryD1 D1 D2 3 3 3))).add (v3.mul (PolyJet1.entryH H D1 3 3))
  (one_mu2.mul (((((b1.add b2).sub b3).add b4).add b5).sub b6)).smul (5 / 32 : ℝ)

def a0Jet (y1 y2 : ℝ) (H : Fin 4 → Fin 4 → ℝ) : ℝ :=
  bilJet H etJet (ephJet y1 y2)
def d1a0Jet (y1 y2 : ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  bilJet (fun μ ν => D1 μ ν 0) etJet (ephJet y1 y2)
def d2s_a0Jet (y1 y2 : ℝ) (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  bilJet (fun μ ν => D2 μ ν 0 0) etJet (ephJet y1 y2)

def a1Jet (y1 y2 u : ℝ) (H : Fin 4 → Fin 4 → ℝ) : ℝ :=
  bilJet H (erJet y1 y2 u) (ephJet y1 y2)
def d1a1Jet (y1 y2 u : ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  bilJet (fun μ ν => D1 μ ν 0) (erJet y1 y2 u) (ephJet y1 y2)
def d2s_a1Jet (y1 y2 u : ℝ) (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  bilJet (fun μ ν => D2 μ ν 0 0) (erJet y1 y2 u) (ephJet y1 y2)

def a2Jet (y1 y2 u : ℝ) (H : Fin 4 → Fin 4 → ℝ) : ℝ :=
  bilJet H (duSJet y1 y2 u) (ephJet y1 y2)
def d1a2Jet (y1 y2 u : ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  bilJet (fun μ ν => D1 μ ν 0) (duSJet y1 y2 u) (ephJet y1 y2)
def d2s_a2Jet (y1 y2 u : ℝ) (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  bilJet (fun μ ν => D2 μ ν 0 0) (duSJet y1 y2 u) (ephJet y1 y2)

def h0Jet (y1 y2 u : ℝ) (H : Fin 4 → Fin 4 → ℝ) : ℝ :=
  (5 / 12 : ℝ) * (-3 * u) * a0Jet y1 y2 H
def dh0Jet (y1 y2 u : ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  (5 / 12 : ℝ) * (-3 * u) * d1a0Jet y1 y2 D1
def d2h0Jet (y1 y2 u : ℝ) (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  (5 / 12 : ℝ) * (-3 * u) * d2s_a0Jet y1 y2 D2

def h1Jet (y1 y2 u : ℝ) (H : Fin 4 → Fin 4 → ℝ) : ℝ :=
  (5 / 12 : ℝ) * (-3 * u) * a1Jet y1 y2 u H
def dh1Jet (y1 y2 u : ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  (5 / 12 : ℝ) * (-3 * u) * d1a1Jet y1 y2 u D1
def d2h1Jet (y1 y2 u : ℝ) (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  (5 / 12 : ℝ) * (-3 * u) * d2s_a1Jet y1 y2 u D2

def h2Jet (y1 y2 u : ℝ) (H : Fin 4 → Fin 4 → ℝ) : ℝ :=
  -(5 / 48 : ℝ) * 3 * a2Jet y1 y2 u H
def dh2Jet (y1 y2 u : ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  -(5 / 48 : ℝ) * 3 * d1a2Jet y1 y2 u D1
def d2h2Jet (y1 y2 u : ℝ) (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  -(5 / 48 : ℝ) * 3 * d2s_a2Jet y1 y2 u D2

def ax13Jet (s y1 y2 u : ℝ) (H : Fin 4 → Fin 4 → ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * s * d2h0Jet y1 y2 u D2 + (1 / 2 : ℝ) * d2h1Jet y1 y2 u D2 +
    dh0Jet y1 y2 u D1 + 2 * h1Jet y1 y2 u H + 2 * s * dh2Jet y1 y2 u D1

def ax23Jet (s y1 y2 u : ℝ) (H : Fin 4 → Fin 4 → ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (1 - s ^ 2) * d2h2Jet y1 y2 u D2 + (1 / 2 : ℝ) * s * dh1Jet y1 y2 u D1 -
    (1 / 2 : ℝ) * h1Jet y1 y2 u H + (1 / 2 : ℝ) * dh0Jet y1 y2 u D1

def lhs13Jet (y1 y2 u : ℝ) (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  (5 / 12 : ℝ) * (-3 * u) * bilJet (linRicJet D2) (erJet y1 y2 u) (ephJet y1 y2)

def lhs23Jet (y1 y2 u : ℝ) (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  (5 / 48 : ℝ) * 3 * bilJet (linRicJet D2) (duSJet y1 y2 u) (ephJet y1 y2)

def jetRem13 (s y1 y2 u : ℝ) (H : Fin 4 → Fin 4 → ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  (1 - u ^ 2) * (lhs13Jet y1 y2 u D2 - ax13Jet s y1 y2 u H D1 D2) -
    duScaledPJ y1 y2 u (phiU13PJ s y1 y2 u H D1 D2) -
    dphiPJ y1 y2 (psi13PJ s y1 y2 u H D1 D2)

def jetRem23 (s y1 y2 u : ℝ) (H : Fin 4 → Fin 4 → ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  (1 - u ^ 2) * (lhs23Jet y1 y2 u D2 - ax23Jet s y1 y2 u H D1 D2) -
    duScaledPJ y1 y2 u (phiU23PJ s y1 y2 u H D1 D2) -
    dphiPJ y1 y2 (psi23PJ s y1 y2 u H D1 D2)

/-- 15-parameter scalar 2nd-jet for one symmetric tensor index pair `(a, b)`. -/
structure ScalarJet2 where
  val : ℝ
  g0 : ℝ
  g1 : ℝ
  g2 : ℝ
  g3 : ℝ
  H00 : ℝ
  H01 : ℝ
  H02 : ℝ
  H03 : ℝ
  H11 : ℝ
  H12 : ℝ
  H13 : ℝ
  H22 : ℝ
  H23 : ℝ
  H33 : ℝ

def extractScalarJet2 (H : Fin 4 → Fin 4 → ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a b : Fin 4) : ScalarJet2 :=
  { val := H a b
    g0 := D1 a b 0, g1 := D1 a b 1, g2 := D1 a b 2, g3 := D1 a b 3
    H00 := D2 a b 0 0, H01 := D2 a b 0 1, H02 := D2 a b 0 2, H03 := D2 a b 0 3
    H11 := D2 a b 1 1, H12 := D2 a b 1 2, H13 := D2 a b 1 3
    H22 := D2 a b 2 2, H23 := D2 a b 2 3, H33 := D2 a b 3 3 }

def singlePairH (a b : Fin 4) (J : ScalarJet2) (μ ν : Fin 4) : ℝ :=
  if a = b then (if μ = a ∧ ν = a then J.val else 0)
  else (if (μ = a ∧ ν = b) ∨ (μ = b ∧ ν = a) then J.val else 0)

def singlePairD1 (a b : Fin 4) (J : ScalarJet2) (μ ν α : Fin 4) : ℝ :=
  let g := fin4Select J.g0 J.g1 J.g2 J.g3 α
  if a = b then (if μ = a ∧ ν = a then g else 0)
  else (if (μ = a ∧ ν = b) ∨ (μ = b ∧ ν = a) then g else 0)

def singlePairD2 (a b : Fin 4) (J : ScalarJet2) (μ ν α β : Fin 4) : ℝ :=
  let row0 := fin4Select J.H00 J.H01 J.H02 J.H03 β
  let row1 := fin4Select J.H01 J.H11 J.H12 J.H13 β
  let row2 := fin4Select J.H02 J.H12 J.H22 J.H23 β
  let row3 := fin4Select J.H03 J.H13 J.H23 J.H33 β
  let hij := fin4Select row0 row1 row2 row3 α
  if a = b then (if μ = a ∧ ν = a then hij else 0)
  else (if (μ = a ∧ ν = b) ∨ (μ = b ∧ ν = a) then hij else 0)

theorem decompose_H (H : Fin 4 → Fin 4 → ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hsym : ∀ μ ν, H μ ν = H ν μ) (μ ν : Fin 4) :
    H μ ν =
      singlePairH 0 0 (extractScalarJet2 H D1 D2 0 0) μ ν +
      singlePairH 0 1 (extractScalarJet2 H D1 D2 0 1) μ ν +
      singlePairH 0 2 (extractScalarJet2 H D1 D2 0 2) μ ν +
      singlePairH 0 3 (extractScalarJet2 H D1 D2 0 3) μ ν +
      singlePairH 1 1 (extractScalarJet2 H D1 D2 1 1) μ ν +
      singlePairH 1 2 (extractScalarJet2 H D1 D2 1 2) μ ν +
      singlePairH 1 3 (extractScalarJet2 H D1 D2 1 3) μ ν +
      singlePairH 2 2 (extractScalarJet2 H D1 D2 2 2) μ ν +
      singlePairH 2 3 (extractScalarJet2 H D1 D2 2 3) μ ν +
      singlePairH 3 3 (extractScalarJet2 H D1 D2 3 3) μ ν := by
  fin_cases μ <;> fin_cases ν <;>
    simp [singlePairH, extractScalarJet2] <;>
    exact hsym _ _

theorem decompose_D1 (H : Fin 4 → Fin 4 → ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hsym : ∀ μ ν α, D1 μ ν α = D1 ν μ α) (μ ν α : Fin 4) :
    D1 μ ν α =
      singlePairD1 0 0 (extractScalarJet2 H D1 D2 0 0) μ ν α +
      singlePairD1 0 1 (extractScalarJet2 H D1 D2 0 1) μ ν α +
      singlePairD1 0 2 (extractScalarJet2 H D1 D2 0 2) μ ν α +
      singlePairD1 0 3 (extractScalarJet2 H D1 D2 0 3) μ ν α +
      singlePairD1 1 1 (extractScalarJet2 H D1 D2 1 1) μ ν α +
      singlePairD1 1 2 (extractScalarJet2 H D1 D2 1 2) μ ν α +
      singlePairD1 1 3 (extractScalarJet2 H D1 D2 1 3) μ ν α +
      singlePairD1 2 2 (extractScalarJet2 H D1 D2 2 2) μ ν α +
      singlePairD1 2 3 (extractScalarJet2 H D1 D2 2 3) μ ν α +
      singlePairD1 3 3 (extractScalarJet2 H D1 D2 3 3) μ ν α := by
  fin_cases μ <;> fin_cases ν <;> fin_cases α <;>
    simp [singlePairD1, extractScalarJet2] <;>
    exact hsym _ _ _

theorem decompose_D2 (H : Fin 4 → Fin 4 → ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hsym : ∀ μ ν α β, D2 μ ν α β = D2 ν μ α β)
    (hcomm : ∀ μ ν α β, D2 μ ν α β = D2 μ ν β α) (μ ν α β : Fin 4) :
    D2 μ ν α β =
      singlePairD2 0 0 (extractScalarJet2 H D1 D2 0 0) μ ν α β +
      singlePairD2 0 1 (extractScalarJet2 H D1 D2 0 1) μ ν α β +
      singlePairD2 0 2 (extractScalarJet2 H D1 D2 0 2) μ ν α β +
      singlePairD2 0 3 (extractScalarJet2 H D1 D2 0 3) μ ν α β +
      singlePairD2 1 1 (extractScalarJet2 H D1 D2 1 1) μ ν α β +
      singlePairD2 1 2 (extractScalarJet2 H D1 D2 1 2) μ ν α β +
      singlePairD2 1 3 (extractScalarJet2 H D1 D2 1 3) μ ν α β +
      singlePairD2 2 2 (extractScalarJet2 H D1 D2 2 2) μ ν α β +
      singlePairD2 2 3 (extractScalarJet2 H D1 D2 2 3) μ ν α β +
      singlePairD2 3 3 (extractScalarJet2 H D1 D2 3 3) μ ν α β := by
  fin_cases μ <;> fin_cases ν <;> fin_cases α <;> fin_cases β <;>
    simp [singlePairD2, extractScalarJet2] <;>
    first | exact hsym _ _ _ _ | exact hcomm _ _ _ _ | (rw [hsym]; exact hcomm _ _ _ _)

theorem bilJet_add (M₁ M₂ : Fin 4 → Fin 4 → ℝ) (v w : Spacetime4) :
    bilJet (fun μ ν => M₁ μ ν + M₂ μ ν) v w = bilJet M₁ v w + bilJet M₂ v w := by
  unfold bilJet
  simp only [Fin.sum_univ_four]
  ring

theorem linRicJet_add (D2₁ D2₂ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    linRicJet (fun μ ν σ τ => D2₁ μ ν σ τ + D2₂ μ ν σ τ) =
      fun α β => linRicJet D2₁ α β + linRicJet D2₂ α β := by
  funext α β
  unfold linRicJet linChrDerivJet
  simp only [Fin.sum_univ_four]
  ring

private theorem phiU13PJ_d_add (s y1 y2 u : ℝ)
    (H₁ H₂ : Fin 4 → Fin 4 → ℝ)
    (D1₁ D1₂ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2₁ D2₂ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (α : Fin 4) :
    (phiU13PJ s y1 y2 u (fun μ ν => H₁ μ ν + H₂ μ ν)
        (fun μ ν σ => D1₁ μ ν σ + D1₂ μ ν σ)
        (fun μ ν σ τ => D2₁ μ ν σ τ + D2₂ μ ν σ τ)).d α =
      (phiU13PJ s y1 y2 u H₁ D1₁ D2₁).d α + (phiU13PJ s y1 y2 u H₂ D1₂ D2₂).d α := by
  dsimp only [phiU13PJ, a1PJ, du_a1PJ, ds_a2PJ,
    PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
    PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
    PolyJet1.entryH, PolyJet1.entryD1]
  fin_cases α <;> (dsimp; ring)

private theorem psi13PJ_d_add (s y1 y2 u : ℝ)
    (H₁ H₂ : Fin 4 → Fin 4 → ℝ)
    (D1₁ D1₂ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2₁ D2₂ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (α : Fin 4) :
    (psi13PJ s y1 y2 u (fun μ ν => H₁ μ ν + H₂ μ ν)
        (fun μ ν σ => D1₁ μ ν σ + D1₂ μ ν σ)
        (fun μ ν σ τ => D2₁ μ ν σ τ + D2₂ μ ν σ τ)).d α =
      (psi13PJ s y1 y2 u H₁ D1₁ D2₁).d α + (psi13PJ s y1 y2 u H₂ D1₂ D2₂).d α := by
  dsimp only [psi13PJ,
    PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
    PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
    PolyJet1.entryH, PolyJet1.entryD1]
  fin_cases α <;> (dsimp; ring)

private theorem phiU23PJ_d_add (s y1 y2 u : ℝ)
    (H₁ H₂ : Fin 4 → Fin 4 → ℝ)
    (D1₁ D1₂ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2₁ D2₂ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (α : Fin 4) :
    (phiU23PJ s y1 y2 u (fun μ ν => H₁ μ ν + H₂ μ ν)
        (fun μ ν σ => D1₁ μ ν σ + D1₂ μ ν σ)
        (fun μ ν σ τ => D2₁ μ ν σ τ + D2₂ μ ν σ τ)).d α =
      (phiU23PJ s y1 y2 u H₁ D1₁ D2₁).d α + (phiU23PJ s y1 y2 u H₂ D1₂ D2₂).d α := by
  dsimp only [phiU23PJ, a1PJ, ds_a1PJ, ds_a0PJ,
    PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
    PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
    PolyJet1.entryH, PolyJet1.entryD1]
  fin_cases α <;> (dsimp; ring)

private theorem psi23PJ_d_add (s y1 y2 u : ℝ)
    (H₁ H₂ : Fin 4 → Fin 4 → ℝ)
    (D1₁ D1₂ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2₁ D2₂ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (α : Fin 4) :
    (psi23PJ s y1 y2 u (fun μ ν => H₁ μ ν + H₂ μ ν)
        (fun μ ν σ => D1₁ μ ν σ + D1₂ μ ν σ)
        (fun μ ν σ τ => D2₁ μ ν σ τ + D2₂ μ ν σ τ)).d α =
      (psi23PJ s y1 y2 u H₁ D1₁ D2₁).d α + (psi23PJ s y1 y2 u H₂ D1₂ D2₂).d α := by
  dsimp only [psi23PJ,
    PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
    PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
    PolyJet1.entryH, PolyJet1.entryD1]
  fin_cases α <;> (dsimp; ring)

private theorem jetRem13_add (s y1 y2 u : ℝ)
    (H₁ H₂ : Fin 4 → Fin 4 → ℝ)
    (D1₁ D1₂ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2₁ D2₂ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    jetRem13 s y1 y2 u (fun μ ν => H₁ μ ν + H₂ μ ν)
        (fun μ ν α => D1₁ μ ν α + D1₂ μ ν α)
        (fun μ ν α β => D2₁ μ ν α β + D2₂ μ ν α β) =
      jetRem13 s y1 y2 u H₁ D1₁ D2₁ + jetRem13 s y1 y2 u H₂ D1₂ D2₂ := by
  dsimp only [jetRem13, lhs13Jet, ax13Jet, duScaledPJ, dphiPJ,
    h0Jet, dh0Jet, d2h0Jet, h1Jet, dh1Jet, d2h1Jet, h2Jet, dh2Jet, d2h2Jet,
    a0Jet, d1a0Jet, d2s_a0Jet, a1Jet, d1a1Jet, d2s_a1Jet, a2Jet, d1a2Jet, d2s_a2Jet]
  rw [linRicJet_add, bilJet_add, bilJet_add, bilJet_add, bilJet_add, bilJet_add, bilJet_add,
    phiU13PJ_d_add, phiU13PJ_d_add, phiU13PJ_d_add,
    psi13PJ_d_add, psi13PJ_d_add]
  ring

private theorem jetRem23_add (s y1 y2 u : ℝ)
    (H₁ H₂ : Fin 4 → Fin 4 → ℝ)
    (D1₁ D1₂ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2₁ D2₂ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    jetRem23 s y1 y2 u (fun μ ν => H₁ μ ν + H₂ μ ν)
        (fun μ ν α => D1₁ μ ν α + D1₂ μ ν α)
        (fun μ ν α β => D2₁ μ ν α β + D2₂ μ ν α β) =
      jetRem23 s y1 y2 u H₁ D1₁ D2₁ + jetRem23 s y1 y2 u H₂ D1₂ D2₂ := by
  dsimp only [jetRem23, lhs23Jet, ax23Jet, duScaledPJ, dphiPJ,
    h0Jet, dh0Jet, d2h0Jet, h1Jet, dh1Jet, d2h1Jet, h2Jet, dh2Jet, d2h2Jet,
    a0Jet, d1a0Jet, d2s_a0Jet, a1Jet, d1a1Jet, d2s_a1Jet, a2Jet, d1a2Jet, d2s_a2Jet]
  rw [linRicJet_add, bilJet_add, bilJet_add, bilJet_add, bilJet_add, bilJet_add,
    phiU23PJ_d_add, phiU23PJ_d_add, phiU23PJ_d_add,
    psi23PJ_d_add, psi23PJ_d_add]
  ring

private theorem jetRem13_pair_00 (s y1 y2 u : ℝ) (J : ScalarJet2)
    (_hsph : y1 ^ 2 + y2 ^ 2 + u ^ 2 - 1 = 0)
    (_hE1 : s * J.g0 + y1 * J.g1 + y2 * J.g2 + u * J.g3 = 0)
    (_hE2_0 : J.g0 + s * J.H00 + y1 * J.H01 + y2 * J.H02 + u * J.H03 = 0)
    (hE2_1 : J.g1 + s * J.H01 + y1 * J.H11 + y2 * J.H12 + u * J.H13 = 0)
    (hE2_2 : J.g2 + s * J.H02 + y1 * J.H12 + y2 * J.H22 + u * J.H23 = 0)
    (_hE2_3 : J.g3 + s * J.H03 + y1 * J.H13 + y2 * J.H23 + u * J.H33 = 0) :
    jetRem13 s y1 y2 u (singlePairH 0 0 J) (singlePairD1 0 0 J) (singlePairD2 0 0 J) = 0 := by
  have hred : jetRem13 s y1 y2 u (singlePairH 0 0 J) (singlePairD1 0 0 J) (singlePairD2 0 0 J) =
      -5*J.g1*u ^ 3*y2/8 + 5*J.g1*u*y2/8 + 5*J.g2*u ^ 3*y1/8 - 5*J.g2*u*y1/8 - 5*J.H01*s*u ^ 3*y2/8 + 5*J.H01*s*u*y2/8 + 5*J.H02*s*u ^ 3*y1/8 - 5*J.H02*s*u*y1/8 - 5*J.H11*u ^ 3*y1*y2/8 + 5*J.H11*u*y1*y2/8 + 5*J.H12*u ^ 3*y1 ^ 2/8 - 5*J.H12*u ^ 3*y2 ^ 2/8 - 5*J.H12*u*y1 ^ 2/8 + 5*J.H12*u*y2 ^ 2/8 - 5*J.H13*u ^ 4*y2/8 + 5*J.H13*u ^ 2*y2/8 + 5*J.H22*u ^ 3*y1*y2/8 - 5*J.H22*u*y1*y2/8 + 5*J.H23*u ^ 4*y1/8 - 5*J.H23*u ^ 2*y1/8 := by
    dsimp only [jetRem13, jetRem23, lhs13Jet, lhs23Jet, ax13Jet, ax23Jet,
      linRicJet, linChrDerivJet, bilJet, duScaledPJ, dphiPJ, dsPJ,
      phiU13PJ, psi13PJ, phiU23PJ, psi23PJ,
      a0PJ, ds_a0PJ, a1PJ, ds_a1PJ, du_a1PJ, a2PJ, ds_a2PJ,
      h0Jet, dh0Jet, d2h0Jet, h1Jet, dh1Jet, d2h1Jet, h2Jet, dh2Jet, d2h2Jet,
      a0Jet, d1a0Jet, d2s_a0Jet, a1Jet, d1a1Jet, d2s_a1Jet, a2Jet, d1a2Jet, d2s_a2Jet,
      erJet, duSJet, ephJet, etJet,
      PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
      PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
      PolyJet1.entryH, PolyJet1.entryD1]
    simp only [Fin.sum_univ_four, singlePairH, singlePairD1, singlePairD2,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    norm_num
    ring
  rw [hred]
  linear_combination (-5*u ^ 3*y2/8 + 5*u*y2/8) * hE2_1 + (5*u ^ 3*y1/8 - 5*u*y1/8) * hE2_2

private theorem jetRem13_pair_01 (s y1 y2 u : ℝ) (J : ScalarJet2)
    (_hsph : y1 ^ 2 + y2 ^ 2 + u ^ 2 - 1 = 0)
    (_hE1 : s * J.g0 + y1 * J.g1 + y2 * J.g2 + u * J.g3 = 0)
    (hE2_0 : J.g0 + s * J.H00 + y1 * J.H01 + y2 * J.H02 + u * J.H03 = 0)
    (_hE2_1 : J.g1 + s * J.H01 + y1 * J.H11 + y2 * J.H12 + u * J.H13 = 0)
    (_hE2_2 : J.g2 + s * J.H02 + y1 * J.H12 + y2 * J.H22 + u * J.H23 = 0)
    (_hE2_3 : J.g3 + s * J.H03 + y1 * J.H13 + y2 * J.H23 + u * J.H33 = 0) :
    jetRem13 s y1 y2 u (singlePairH 0 1 J) (singlePairD1 0 1 J) (singlePairD2 0 1 J) = 0 := by
  have hred : jetRem13 s y1 y2 u (singlePairH 0 1 J) (singlePairD1 0 1 J) (singlePairD2 0 1 J) =
      5*J.g0*u ^ 3*y2/8 - 5*J.g0*u*y2/8 + 5*J.H00*s*u ^ 3*y2/8 - 5*J.H00*s*u*y2/8 + 5*J.H01*u ^ 3*y1*y2/8 - 5*J.H01*u*y1*y2/8 + 5*J.H02*u ^ 3*y2 ^ 2/8 - 5*J.H02*u*y2 ^ 2/8 + 5*J.H03*u ^ 4*y2/8 - 5*J.H03*u ^ 2*y2/8 := by
    dsimp only [jetRem13, jetRem23, lhs13Jet, lhs23Jet, ax13Jet, ax23Jet,
      linRicJet, linChrDerivJet, bilJet, duScaledPJ, dphiPJ, dsPJ,
      phiU13PJ, psi13PJ, phiU23PJ, psi23PJ,
      a0PJ, ds_a0PJ, a1PJ, ds_a1PJ, du_a1PJ, a2PJ, ds_a2PJ,
      h0Jet, dh0Jet, d2h0Jet, h1Jet, dh1Jet, d2h1Jet, h2Jet, dh2Jet, d2h2Jet,
      a0Jet, d1a0Jet, d2s_a0Jet, a1Jet, d1a1Jet, d2s_a1Jet, a2Jet, d1a2Jet, d2s_a2Jet,
      erJet, duSJet, ephJet, etJet,
      PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
      PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
      PolyJet1.entryH, PolyJet1.entryD1]
    simp only [Fin.sum_univ_four, singlePairH, singlePairD1, singlePairD2,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    norm_num
    ring
  rw [hred]
  linear_combination (5*u ^ 3*y2/8 - 5*u*y2/8) * hE2_0

private theorem jetRem13_pair_02 (s y1 y2 u : ℝ) (J : ScalarJet2)
    (_hsph : y1 ^ 2 + y2 ^ 2 + u ^ 2 - 1 = 0)
    (_hE1 : s * J.g0 + y1 * J.g1 + y2 * J.g2 + u * J.g3 = 0)
    (hE2_0 : J.g0 + s * J.H00 + y1 * J.H01 + y2 * J.H02 + u * J.H03 = 0)
    (_hE2_1 : J.g1 + s * J.H01 + y1 * J.H11 + y2 * J.H12 + u * J.H13 = 0)
    (_hE2_2 : J.g2 + s * J.H02 + y1 * J.H12 + y2 * J.H22 + u * J.H23 = 0)
    (_hE2_3 : J.g3 + s * J.H03 + y1 * J.H13 + y2 * J.H23 + u * J.H33 = 0) :
    jetRem13 s y1 y2 u (singlePairH 0 2 J) (singlePairD1 0 2 J) (singlePairD2 0 2 J) = 0 := by
  have hred : jetRem13 s y1 y2 u (singlePairH 0 2 J) (singlePairD1 0 2 J) (singlePairD2 0 2 J) =
      -5*J.g0*u ^ 3*y1/8 + 5*J.g0*u*y1/8 - 5*J.H00*s*u ^ 3*y1/8 + 5*J.H00*s*u*y1/8 - 5*J.H01*u ^ 3*y1 ^ 2/8 + 5*J.H01*u*y1 ^ 2/8 - 5*J.H02*u ^ 3*y1*y2/8 + 5*J.H02*u*y1*y2/8 - 5*J.H03*u ^ 4*y1/8 + 5*J.H03*u ^ 2*y1/8 := by
    dsimp only [jetRem13, jetRem23, lhs13Jet, lhs23Jet, ax13Jet, ax23Jet,
      linRicJet, linChrDerivJet, bilJet, duScaledPJ, dphiPJ, dsPJ,
      phiU13PJ, psi13PJ, phiU23PJ, psi23PJ,
      a0PJ, ds_a0PJ, a1PJ, ds_a1PJ, du_a1PJ, a2PJ, ds_a2PJ,
      h0Jet, dh0Jet, d2h0Jet, h1Jet, dh1Jet, d2h1Jet, h2Jet, dh2Jet, d2h2Jet,
      a0Jet, d1a0Jet, d2s_a0Jet, a1Jet, d1a1Jet, d2s_a1Jet, a2Jet, d1a2Jet, d2s_a2Jet,
      erJet, duSJet, ephJet, etJet,
      PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
      PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
      PolyJet1.entryH, PolyJet1.entryD1]
    simp only [Fin.sum_univ_four, singlePairH, singlePairD1, singlePairD2,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    norm_num
    ring
  rw [hred]
  linear_combination (-5*u ^ 3*y1/8 + 5*u*y1/8) * hE2_0

private theorem jetRem13_pair_03 (s y1 y2 u : ℝ) (J : ScalarJet2)
    (_hsph : y1 ^ 2 + y2 ^ 2 + u ^ 2 - 1 = 0)
    (_hE1 : s * J.g0 + y1 * J.g1 + y2 * J.g2 + u * J.g3 = 0)
    (_hE2_0 : J.g0 + s * J.H00 + y1 * J.H01 + y2 * J.H02 + u * J.H03 = 0)
    (_hE2_1 : J.g1 + s * J.H01 + y1 * J.H11 + y2 * J.H12 + u * J.H13 = 0)
    (_hE2_2 : J.g2 + s * J.H02 + y1 * J.H12 + y2 * J.H22 + u * J.H23 = 0)
    (_hE2_3 : J.g3 + s * J.H03 + y1 * J.H13 + y2 * J.H23 + u * J.H33 = 0) :
    jetRem13 s y1 y2 u (singlePairH 0 3 J) (singlePairD1 0 3 J) (singlePairD2 0 3 J) = 0 := by
  have hred : jetRem13 s y1 y2 u (singlePairH 0 3 J) (singlePairD1 0 3 J) (singlePairD2 0 3 J) =
      0 := by
    dsimp only [jetRem13, jetRem23, lhs13Jet, lhs23Jet, ax13Jet, ax23Jet,
      linRicJet, linChrDerivJet, bilJet, duScaledPJ, dphiPJ, dsPJ,
      phiU13PJ, psi13PJ, phiU23PJ, psi23PJ,
      a0PJ, ds_a0PJ, a1PJ, ds_a1PJ, du_a1PJ, a2PJ, ds_a2PJ,
      h0Jet, dh0Jet, d2h0Jet, h1Jet, dh1Jet, d2h1Jet, h2Jet, dh2Jet, d2h2Jet,
      a0Jet, d1a0Jet, d2s_a0Jet, a1Jet, d1a1Jet, d2s_a1Jet, a2Jet, d1a2Jet, d2s_a2Jet,
      erJet, duSJet, ephJet, etJet,
      PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
      PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
      PolyJet1.entryH, PolyJet1.entryD1]
    simp only [Fin.sum_univ_four, singlePairH, singlePairD1, singlePairD2,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    norm_num
    ring
  exact hred

private theorem jetRem13_pair_11 (s y1 y2 u : ℝ) (J : ScalarJet2)
    (hsph : y1 ^ 2 + y2 ^ 2 + u ^ 2 - 1 = 0)
    (hE1 : s * J.g0 + y1 * J.g1 + y2 * J.g2 + u * J.g3 = 0)
    (_hE2_0 : J.g0 + s * J.H00 + y1 * J.H01 + y2 * J.H02 + u * J.H03 = 0)
    (hE2_1 : J.g1 + s * J.H01 + y1 * J.H11 + y2 * J.H12 + u * J.H13 = 0)
    (hE2_2 : J.g2 + s * J.H02 + y1 * J.H12 + y2 * J.H22 + u * J.H23 = 0)
    (hE2_3 : J.g3 + s * J.H03 + y1 * J.H13 + y2 * J.H23 + u * J.H33 = 0) :
    jetRem13 s y1 y2 u (singlePairH 1 1 J) (singlePairD1 1 1 J) (singlePairD2 1 1 J) = 0 := by
  have hred : jetRem13 s y1 y2 u (singlePairH 1 1 J) (singlePairD1 1 1 J) (singlePairD2 1 1 J) =
      15*J.g0*s*u ^ 3*y1*y2/8 - 5*J.g0*s*u*y1*y2/8 + 5*J.g1*u ^ 3*y1 ^ 2*y2/2 - 5*J.g1*u*y1 ^ 2*y2/8 + 5*J.g2*u ^ 3*y1*y2 ^ 2/2 - 5*J.g2*u*y1*y2 ^ 2/8 + 5*J.g3*u ^ 4*y1*y2/2 - 5*J.g3*u ^ 2*y1*y2/4 + 5*J.H01*s*u ^ 3*y1 ^ 2*y2/8 + 5*J.H02*s*u ^ 3*y1*y2 ^ 2/8 + 5*J.H03*s*u ^ 4*y1*y2/8 - 5*J.H03*s*u ^ 2*y1*y2/8 + 5*J.H11*u ^ 3*y1 ^ 3*y2/8 + 5*J.H12*u ^ 3*y1 ^ 2*y2 ^ 2/4 + 5*J.H13*u ^ 4*y1 ^ 2*y2/4 - 5*J.H13*u ^ 2*y1 ^ 2*y2/8 + 5*J.H22*u ^ 3*y1*y2 ^ 3/8 + 5*J.H23*u ^ 4*y1*y2 ^ 2/4 - 5*J.H23*u ^ 4*y1/8 - 5*J.H23*u ^ 2*y1 ^ 3/8 - 5*J.H23*u ^ 2*y1*y2 ^ 2/4 + 5*J.H23*u ^ 2*y1/8 + 5*J.H33*u ^ 5*y1*y2/8 - 5*J.H33*u ^ 3*y1*y2/8 := by
    dsimp only [jetRem13, jetRem23, lhs13Jet, lhs23Jet, ax13Jet, ax23Jet,
      linRicJet, linChrDerivJet, bilJet, duScaledPJ, dphiPJ, dsPJ,
      phiU13PJ, psi13PJ, phiU23PJ, psi23PJ,
      a0PJ, ds_a0PJ, a1PJ, ds_a1PJ, du_a1PJ, a2PJ, ds_a2PJ,
      h0Jet, dh0Jet, d2h0Jet, h1Jet, dh1Jet, d2h1Jet, h2Jet, dh2Jet, d2h2Jet,
      a0Jet, d1a0Jet, d2s_a0Jet, a1Jet, d1a1Jet, d2s_a1Jet, a2Jet, d1a2Jet, d2s_a2Jet,
      erJet, duSJet, ephJet, etJet,
      PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
      PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
      PolyJet1.entryH, PolyJet1.entryD1]
    simp only [Fin.sum_univ_four, singlePairH, singlePairD1, singlePairD2,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    norm_num
    ring
  rw [hred]
  linear_combination (5*J.g1*u ^ 3*y2/8 + 5*J.H01*s*u ^ 3*y2/8 + 5*J.H11*u ^ 3*y1*y2/8 + 5*J.H12*u ^ 3*y2 ^ 2/8 + 5*J.H13*u ^ 4*y2/8 - 5*J.H23*u ^ 2*y1/8) * hsph + (15*u ^ 3*y1*y2/8 - 5*u*y1*y2/8) * hE1 + (-5*u ^ 5*y2/8 - 5*u ^ 3*y2 ^ 3/8 + 5*u ^ 3*y2/8) * hE2_1 + (5*u ^ 3*y1*y2 ^ 2/8) * hE2_2 + (5*u ^ 4*y1*y2/8 - 5*u ^ 2*y1*y2/8) * hE2_3

private theorem jetRem13_pair_12 (s y1 y2 u : ℝ) (J : ScalarJet2)
    (hsph : y1 ^ 2 + y2 ^ 2 + u ^ 2 - 1 = 0)
    (hE1 : s * J.g0 + y1 * J.g1 + y2 * J.g2 + u * J.g3 = 0)
    (_hE2_0 : J.g0 + s * J.H00 + y1 * J.H01 + y2 * J.H02 + u * J.H03 = 0)
    (hE2_1 : J.g1 + s * J.H01 + y1 * J.H11 + y2 * J.H12 + u * J.H13 = 0)
    (hE2_2 : J.g2 + s * J.H02 + y1 * J.H12 + y2 * J.H22 + u * J.H23 = 0)
    (hE2_3 : J.g3 + s * J.H03 + y1 * J.H13 + y2 * J.H23 + u * J.H33 = 0) :
    jetRem13 s y1 y2 u (singlePairH 1 2 J) (singlePairD1 1 2 J) (singlePairD2 1 2 J) = 0 := by
  have hred : jetRem13 s y1 y2 u (singlePairH 1 2 J) (singlePairD1 1 2 J) (singlePairD2 1 2 J) =
      -15*J.g0*s*u ^ 3*y1 ^ 2/8 + 15*J.g0*s*u ^ 3*y2 ^ 2/8 + 5*J.g0*s*u*y1 ^ 2/8 - 5*J.g0*s*u*y2 ^ 2/8 - 5*J.g1*u ^ 3*y1 ^ 3/2 + 5*J.g1*u ^ 3*y1*y2 ^ 2/2 + 5*J.g1*u*y1 ^ 3/8 - 5*J.g1*u*y1*y2 ^ 2/8 - 5*J.g2*u ^ 3*y1 ^ 2*y2/2 + 5*J.g2*u ^ 3*y2 ^ 3/2 + 5*J.g2*u*y1 ^ 2*y2/8 - 5*J.g2*u*y2 ^ 3/8 - 5*J.g3*u ^ 4*y1 ^ 2/2 + 5*J.g3*u ^ 4*y2 ^ 2/2 + 5*J.g3*u ^ 2*y1 ^ 2/4 - 5*J.g3*u ^ 2*y2 ^ 2/4 - 5*J.H01*s*u ^ 3*y1 ^ 3/8 + 5*J.H01*s*u ^ 3*y1*y2 ^ 2/8 - 5*J.H02*s*u ^ 3*y1 ^ 2*y2/8 + 5*J.H02*s*u ^ 3*y2 ^ 3/8 - 5*J.H03*s*u ^ 4*y1 ^ 2/8 + 5*J.H03*s*u ^ 4*y2 ^ 2/8 + 5*J.H03*s*u ^ 2*y1 ^ 2/8 - 5*J.H03*s*u ^ 2*y2 ^ 2/8 - 5*J.H11*u ^ 3*y1 ^ 4/8 + 5*J.H11*u ^ 3*y1 ^ 2*y2 ^ 2/8 - 5*J.H12*u ^ 3*y1 ^ 3*y2/4 + 5*J.H12*u ^ 3*y1*y2 ^ 3/4 - 5*J.H13*u ^ 4*y1 ^ 3/4 + 5*J.H13*u ^ 4*y1*y2 ^ 2/4 + 5*J.H13*u ^ 4*y1/8 + 5*J.H13*u ^ 2*y1 ^ 3/4 - 5*J.H13*u ^ 2*y1/8 - 5*J.H22*u ^ 3*y1 ^ 2*y2 ^ 2/8 + 5*J.H22*u ^ 3*y2 ^ 4/8 - 5*J.H23*u ^ 4*y1 ^ 2*y2/4 + 5*J.H23*u ^ 4*y2 ^ 3/4 - 5*J.H23*u ^ 4*y2/8 - 5*J.H23*u ^ 2*y2 ^ 3/4 + 5*J.H23*u ^ 2*y2/8 - 5*J.H33*u ^ 5*y1 ^ 2/8 + 5*J.H33*u ^ 5*y2 ^ 2/8 + 5*J.H33*u ^ 3*y1 ^ 2/8 - 5*J.H33*u ^ 3*y2 ^ 2/8 := by
    dsimp only [jetRem13, jetRem23, lhs13Jet, lhs23Jet, ax13Jet, ax23Jet,
      linRicJet, linChrDerivJet, bilJet, duScaledPJ, dphiPJ, dsPJ,
      phiU13PJ, psi13PJ, phiU23PJ, psi23PJ,
      a0PJ, ds_a0PJ, a1PJ, ds_a1PJ, du_a1PJ, a2PJ, ds_a2PJ,
      h0Jet, dh0Jet, d2h0Jet, h1Jet, dh1Jet, d2h1Jet, h2Jet, dh2Jet, d2h2Jet,
      a0Jet, d1a0Jet, d2s_a0Jet, a1Jet, d1a1Jet, d2s_a1Jet, a2Jet, d1a2Jet, d2s_a2Jet,
      erJet, duSJet, ephJet, etJet,
      PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
      PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
      PolyJet1.entryH, PolyJet1.entryD1]
    simp only [Fin.sum_univ_four, singlePairH, singlePairD1, singlePairD2,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    norm_num
    ring
  rw [hred]
  linear_combination (-15*J.g0*s*u ^ 3/8 + 5*J.g0*s*u/8 - 5*J.g1*u ^ 3*y1/2 + 5*J.g1*u*y1/8 - 5*J.g2*u ^ 3*y2/2 + 5*J.g2*u*y2/8 - 5*J.g3*u ^ 4/2 + 5*J.g3*u ^ 2/4 - 5*J.H01*s*u ^ 3*y1/8 - 5*J.H02*s*u ^ 3*y2/8 - 5*J.H03*s*u ^ 4/8 + 5*J.H03*s*u ^ 2/8 - 5*J.H11*u ^ 3*y1 ^ 2/8 - 5*J.H12*u ^ 3*y1*y2/4 - 5*J.H13*u ^ 4*y1/4 + 5*J.H13*u ^ 2*y1/4 - 5*J.H22*u ^ 3*y2 ^ 2/8 - 5*J.H23*u ^ 4*y2/4 - 5*J.H33*u ^ 5/8 + 5*J.H33*u ^ 3/8) * hsph + (15*u ^ 5/8 + 15*u ^ 3*y2 ^ 2/4 - 5*u ^ 3/2 - 5*u*y2 ^ 2/4 + 5*u/8) * hE1 + (5*u ^ 5*y1/8 + 5*u ^ 3*y1*y2 ^ 2/4 - 5*u ^ 3*y1/8) * hE2_1 + (5*u ^ 5*y2/8 + 5*u ^ 3*y2 ^ 3/4 - 5*u ^ 3*y2/8) * hE2_2 + (5*u ^ 6/8 + 5*u ^ 4*y2 ^ 2/4 - 5*u ^ 4/4 - 5*u ^ 2*y2 ^ 2/4 + 5*u ^ 2/8) * hE2_3

private theorem jetRem13_pair_13 (s y1 y2 u : ℝ) (J : ScalarJet2)
    (hsph : y1 ^ 2 + y2 ^ 2 + u ^ 2 - 1 = 0)
    (hE1 : s * J.g0 + y1 * J.g1 + y2 * J.g2 + u * J.g3 = 0)
    (_hE2_0 : J.g0 + s * J.H00 + y1 * J.H01 + y2 * J.H02 + u * J.H03 = 0)
    (hE2_1 : J.g1 + s * J.H01 + y1 * J.H11 + y2 * J.H12 + u * J.H13 = 0)
    (hE2_2 : J.g2 + s * J.H02 + y1 * J.H12 + y2 * J.H22 + u * J.H23 = 0)
    (hE2_3 : J.g3 + s * J.H03 + y1 * J.H13 + y2 * J.H23 + u * J.H33 = 0) :
    jetRem13 s y1 y2 u (singlePairH 1 3 J) (singlePairD1 1 3 J) (singlePairD2 1 3 J) = 0 := by
  have hred : jetRem13 s y1 y2 u (singlePairH 1 3 J) (singlePairD1 1 3 J) (singlePairD2 1 3 J) =
      15*J.g0*s*u ^ 4*y2/8 - 5*J.g0*s*u ^ 2*y2/4 + 5*J.g1*u ^ 4*y1*y2/2 - 5*J.g1*u ^ 2*y1*y2/4 + 5*J.g2*u ^ 4*y2 ^ 2/2 - 5*J.g2*u ^ 2*y1 ^ 2/8 - 15*J.g2*u ^ 2*y2 ^ 2/8 + 5*J.g3*u ^ 5*y2/2 - 5*J.g3*u ^ 3*y2/2 + 5*J.g3*u*y2/8 + 5*J.H01*s*u ^ 4*y1*y2/8 + 5*J.H02*s*u ^ 4*y2 ^ 2/8 - 5*J.H02*s*u ^ 2*y1 ^ 2/8 - 5*J.H02*s*u ^ 2*y2 ^ 2/8 + 5*J.H03*s*u ^ 5*y2/8 - 5*J.H03*s*u ^ 3*y2/4 + 5*J.H03*s*u*y2/8 + 5*J.H11*u ^ 4*y1 ^ 2*y2/8 + 5*J.H12*u ^ 4*y1*y2 ^ 2/4 + 5*J.H12*u ^ 4*y1/8 - 5*J.H12*u ^ 2*y1/8 + 5*J.H13*u ^ 5*y1*y2/4 - 5*J.H13*u ^ 3*y1*y2/4 + 5*J.H13*u*y1*y2/8 + 5*J.H22*u ^ 4*y2 ^ 3/8 + 5*J.H22*u ^ 4*y2/8 - 5*J.H22*u ^ 2*y2/8 + 5*J.H23*u ^ 5*y2 ^ 2/4 - 5*J.H23*u ^ 3*y1 ^ 2/8 - 15*J.H23*u ^ 3*y2 ^ 2/8 + 5*J.H23*u*y2 ^ 2/8 + 5*J.H33*u ^ 6*y2/8 - 5*J.H33*u ^ 4*y2/4 + 5*J.H33*u ^ 2*y2/8 := by
    dsimp only [jetRem13, jetRem23, lhs13Jet, lhs23Jet, ax13Jet, ax23Jet,
      linRicJet, linChrDerivJet, bilJet, duScaledPJ, dphiPJ, dsPJ,
      phiU13PJ, psi13PJ, phiU23PJ, psi23PJ,
      a0PJ, ds_a0PJ, a1PJ, ds_a1PJ, du_a1PJ, a2PJ, ds_a2PJ,
      h0Jet, dh0Jet, d2h0Jet, h1Jet, dh1Jet, d2h1Jet, h2Jet, dh2Jet, d2h2Jet,
      a0Jet, d1a0Jet, d2s_a0Jet, a1Jet, d1a1Jet, d2s_a1Jet, a2Jet, d1a2Jet, d2s_a2Jet,
      erJet, duSJet, ephJet, etJet,
      PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
      PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
      PolyJet1.entryH, PolyJet1.entryD1]
    simp only [Fin.sum_univ_four, singlePairH, singlePairD1, singlePairD2,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    norm_num
    ring
  rw [hred]
  linear_combination (-5*J.g2*u ^ 2/8 - 5*J.H02*s*u ^ 2/8 - 5*J.H23*u ^ 3/8) * hsph + (15*u ^ 4*y2/8 - 5*u ^ 2*y2/4) * hE1 + (5*u ^ 4*y1*y2/8) * hE2_1 + (5*u ^ 4*y2 ^ 2/8 + 5*u ^ 4/8 - 5*u ^ 2/8) * hE2_2 + (5*u ^ 5*y2/8 - 5*u ^ 3*y2/4 + 5*u*y2/8) * hE2_3

private theorem jetRem13_pair_22 (s y1 y2 u : ℝ) (J : ScalarJet2)
    (hsph : y1 ^ 2 + y2 ^ 2 + u ^ 2 - 1 = 0)
    (hE1 : s * J.g0 + y1 * J.g1 + y2 * J.g2 + u * J.g3 = 0)
    (_hE2_0 : J.g0 + s * J.H00 + y1 * J.H01 + y2 * J.H02 + u * J.H03 = 0)
    (hE2_1 : J.g1 + s * J.H01 + y1 * J.H11 + y2 * J.H12 + u * J.H13 = 0)
    (hE2_2 : J.g2 + s * J.H02 + y1 * J.H12 + y2 * J.H22 + u * J.H23 = 0)
    (hE2_3 : J.g3 + s * J.H03 + y1 * J.H13 + y2 * J.H23 + u * J.H33 = 0) :
    jetRem13 s y1 y2 u (singlePairH 2 2 J) (singlePairD1 2 2 J) (singlePairD2 2 2 J) = 0 := by
  have hred : jetRem13 s y1 y2 u (singlePairH 2 2 J) (singlePairD1 2 2 J) (singlePairD2 2 2 J) =
      -15*J.g0*s*u ^ 3*y1*y2/8 + 5*J.g0*s*u*y1*y2/8 - 5*J.g1*u ^ 3*y1 ^ 2*y2/2 + 5*J.g1*u*y1 ^ 2*y2/8 - 5*J.g2*u ^ 3*y1*y2 ^ 2/2 + 5*J.g2*u*y1*y2 ^ 2/8 - 5*J.g3*u ^ 4*y1*y2/2 + 5*J.g3*u ^ 2*y1*y2/4 - 5*J.H01*s*u ^ 3*y1 ^ 2*y2/8 - 5*J.H02*s*u ^ 3*y1*y2 ^ 2/8 - 5*J.H03*s*u ^ 4*y1*y2/8 + 5*J.H03*s*u ^ 2*y1*y2/8 - 5*J.H11*u ^ 3*y1 ^ 3*y2/8 - 5*J.H12*u ^ 3*y1 ^ 2*y2 ^ 2/4 - 5*J.H13*u ^ 4*y1 ^ 2*y2/4 + 5*J.H13*u ^ 4*y2/8 + 5*J.H13*u ^ 2*y1 ^ 2*y2/4 + 5*J.H13*u ^ 2*y2 ^ 3/8 - 5*J.H13*u ^ 2*y2/8 - 5*J.H22*u ^ 3*y1*y2 ^ 3/8 - 5*J.H23*u ^ 4*y1*y2 ^ 2/4 + 5*J.H23*u ^ 2*y1*y2 ^ 2/8 - 5*J.H33*u ^ 5*y1*y2/8 + 5*J.H33*u ^ 3*y1*y2/8 := by
    dsimp only [jetRem13, jetRem23, lhs13Jet, lhs23Jet, ax13Jet, ax23Jet,
      linRicJet, linChrDerivJet, bilJet, duScaledPJ, dphiPJ, dsPJ,
      phiU13PJ, psi13PJ, phiU23PJ, psi23PJ,
      a0PJ, ds_a0PJ, a1PJ, ds_a1PJ, du_a1PJ, a2PJ, ds_a2PJ,
      h0Jet, dh0Jet, d2h0Jet, h1Jet, dh1Jet, d2h1Jet, h2Jet, dh2Jet, d2h2Jet,
      a0Jet, d1a0Jet, d2s_a0Jet, a1Jet, d1a1Jet, d2s_a1Jet, a2Jet, d1a2Jet, d2s_a2Jet,
      erJet, duSJet, ephJet, etJet,
      PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
      PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
      PolyJet1.entryH, PolyJet1.entryD1]
    simp only [Fin.sum_univ_four, singlePairH, singlePairD1, singlePairD2,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    norm_num
    ring
  rw [hred]
  linear_combination (-5*J.g1*u ^ 3*y2/8 - 5*J.H01*s*u ^ 3*y2/8 - 5*J.H11*u ^ 3*y1*y2/8 - 5*J.H12*u ^ 3*y2 ^ 2/8 - 5*J.H13*u ^ 4*y2/8 + 5*J.H13*u ^ 2*y2/8) * hsph + (-15*u ^ 3*y1*y2/8 + 5*u*y1*y2/8) * hE1 + (5*u ^ 5*y2/8 + 5*u ^ 3*y2 ^ 3/8 - 5*u ^ 3*y2/8) * hE2_1 + (-5*u ^ 3*y1*y2 ^ 2/8) * hE2_2 + (-5*u ^ 4*y1*y2/8 + 5*u ^ 2*y1*y2/8) * hE2_3

private theorem jetRem13_pair_23 (s y1 y2 u : ℝ) (J : ScalarJet2)
    (hsph : y1 ^ 2 + y2 ^ 2 + u ^ 2 - 1 = 0)
    (hE1 : s * J.g0 + y1 * J.g1 + y2 * J.g2 + u * J.g3 = 0)
    (_hE2_0 : J.g0 + s * J.H00 + y1 * J.H01 + y2 * J.H02 + u * J.H03 = 0)
    (hE2_1 : J.g1 + s * J.H01 + y1 * J.H11 + y2 * J.H12 + u * J.H13 = 0)
    (hE2_2 : J.g2 + s * J.H02 + y1 * J.H12 + y2 * J.H22 + u * J.H23 = 0)
    (hE2_3 : J.g3 + s * J.H03 + y1 * J.H13 + y2 * J.H23 + u * J.H33 = 0) :
    jetRem13 s y1 y2 u (singlePairH 2 3 J) (singlePairD1 2 3 J) (singlePairD2 2 3 J) = 0 := by
  have hred : jetRem13 s y1 y2 u (singlePairH 2 3 J) (singlePairD1 2 3 J) (singlePairD2 2 3 J) =
      -15*J.g0*s*u ^ 4*y1/8 + 5*J.g0*s*u ^ 2*y1/4 - 5*J.g1*u ^ 4*y1 ^ 2/2 + 15*J.g1*u ^ 2*y1 ^ 2/8 + 5*J.g1*u ^ 2*y2 ^ 2/8 - 5*J.g2*u ^ 4*y1*y2/2 + 5*J.g2*u ^ 2*y1*y2/4 - 5*J.g3*u ^ 5*y1/2 + 5*J.g3*u ^ 3*y1/2 - 5*J.g3*u*y1/8 - 5*J.H01*s*u ^ 4*y1 ^ 2/8 + 5*J.H01*s*u ^ 2*y1 ^ 2/8 + 5*J.H01*s*u ^ 2*y2 ^ 2/8 - 5*J.H02*s*u ^ 4*y1*y2/8 - 5*J.H03*s*u ^ 5*y1/8 + 5*J.H03*s*u ^ 3*y1/4 - 5*J.H03*s*u*y1/8 - 5*J.H11*u ^ 4*y1 ^ 3/8 - 5*J.H11*u ^ 4*y1/8 + 5*J.H11*u ^ 2*y1/8 - 5*J.H12*u ^ 4*y1 ^ 2*y2/4 - 5*J.H12*u ^ 4*y2/8 + 5*J.H12*u ^ 2*y2/8 - 5*J.H13*u ^ 5*y1 ^ 2/4 + 15*J.H13*u ^ 3*y1 ^ 2/8 + 5*J.H13*u ^ 3*y2 ^ 2/8 - 5*J.H13*u*y1 ^ 2/8 - 5*J.H22*u ^ 4*y1*y2 ^ 2/8 - 5*J.H23*u ^ 5*y1*y2/4 + 5*J.H23*u ^ 3*y1*y2/4 - 5*J.H23*u*y1*y2/8 - 5*J.H33*u ^ 6*y1/8 + 5*J.H33*u ^ 4*y1/4 - 5*J.H33*u ^ 2*y1/8 := by
    dsimp only [jetRem13, jetRem23, lhs13Jet, lhs23Jet, ax13Jet, ax23Jet,
      linRicJet, linChrDerivJet, bilJet, duScaledPJ, dphiPJ, dsPJ,
      phiU13PJ, psi13PJ, phiU23PJ, psi23PJ,
      a0PJ, ds_a0PJ, a1PJ, ds_a1PJ, du_a1PJ, a2PJ, ds_a2PJ,
      h0Jet, dh0Jet, d2h0Jet, h1Jet, dh1Jet, d2h1Jet, h2Jet, dh2Jet, d2h2Jet,
      a0Jet, d1a0Jet, d2s_a0Jet, a1Jet, d1a1Jet, d2s_a1Jet, a2Jet, d1a2Jet, d2s_a2Jet,
      erJet, duSJet, ephJet, etJet,
      PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
      PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
      PolyJet1.entryH, PolyJet1.entryD1]
    simp only [Fin.sum_univ_four, singlePairH, singlePairD1, singlePairD2,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    norm_num
    ring
  rw [hred]
  linear_combination (-5*J.g1*u ^ 4/8 + 5*J.g1*u ^ 2/8 - 5*J.H01*s*u ^ 4/8 + 5*J.H01*s*u ^ 2/8 - 5*J.H11*u ^ 4*y1/8 - 5*J.H12*u ^ 4*y2/8 - 5*J.H13*u ^ 5/8 + 5*J.H13*u ^ 3/8) * hsph + (-15*u ^ 4*y1/8 + 5*u ^ 2*y1/4) * hE1 + (5*u ^ 6/8 + 5*u ^ 4*y2 ^ 2/8 - 5*u ^ 4/4 + 5*u ^ 2/8) * hE2_1 + (-5*u ^ 4*y1*y2/8) * hE2_2 + (-5*u ^ 5*y1/8 + 5*u ^ 3*y1/4 - 5*u*y1/8) * hE2_3

private theorem jetRem13_pair_33 (s y1 y2 u : ℝ) (J : ScalarJet2)
    (_hsph : y1 ^ 2 + y2 ^ 2 + u ^ 2 - 1 = 0)
    (_hE1 : s * J.g0 + y1 * J.g1 + y2 * J.g2 + u * J.g3 = 0)
    (_hE2_0 : J.g0 + s * J.H00 + y1 * J.H01 + y2 * J.H02 + u * J.H03 = 0)
    (hE2_1 : J.g1 + s * J.H01 + y1 * J.H11 + y2 * J.H12 + u * J.H13 = 0)
    (hE2_2 : J.g2 + s * J.H02 + y1 * J.H12 + y2 * J.H22 + u * J.H23 = 0)
    (_hE2_3 : J.g3 + s * J.H03 + y1 * J.H13 + y2 * J.H23 + u * J.H33 = 0) :
    jetRem13 s y1 y2 u (singlePairH 3 3 J) (singlePairD1 3 3 J) (singlePairD2 3 3 J) = 0 := by
  have hred : jetRem13 s y1 y2 u (singlePairH 3 3 J) (singlePairD1 3 3 J) (singlePairD2 3 3 J) =
      5*J.g1*u ^ 3*y2/8 - 5*J.g1*u*y2/8 - 5*J.g2*u ^ 3*y1/8 + 5*J.g2*u*y1/8 + 5*J.H01*s*u ^ 3*y2/8 - 5*J.H01*s*u*y2/8 - 5*J.H02*s*u ^ 3*y1/8 + 5*J.H02*s*u*y1/8 + 5*J.H11*u ^ 3*y1*y2/8 - 5*J.H11*u*y1*y2/8 - 5*J.H12*u ^ 3*y1 ^ 2/8 + 5*J.H12*u ^ 3*y2 ^ 2/8 + 5*J.H12*u*y1 ^ 2/8 - 5*J.H12*u*y2 ^ 2/8 + 5*J.H13*u ^ 4*y2/8 - 5*J.H13*u ^ 2*y2/8 - 5*J.H22*u ^ 3*y1*y2/8 + 5*J.H22*u*y1*y2/8 - 5*J.H23*u ^ 4*y1/8 + 5*J.H23*u ^ 2*y1/8 := by
    dsimp only [jetRem13, jetRem23, lhs13Jet, lhs23Jet, ax13Jet, ax23Jet,
      linRicJet, linChrDerivJet, bilJet, duScaledPJ, dphiPJ, dsPJ,
      phiU13PJ, psi13PJ, phiU23PJ, psi23PJ,
      a0PJ, ds_a0PJ, a1PJ, ds_a1PJ, du_a1PJ, a2PJ, ds_a2PJ,
      h0Jet, dh0Jet, d2h0Jet, h1Jet, dh1Jet, d2h1Jet, h2Jet, dh2Jet, d2h2Jet,
      a0Jet, d1a0Jet, d2s_a0Jet, a1Jet, d1a1Jet, d2s_a1Jet, a2Jet, d1a2Jet, d2s_a2Jet,
      erJet, duSJet, ephJet, etJet,
      PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
      PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
      PolyJet1.entryH, PolyJet1.entryD1]
    simp only [Fin.sum_univ_four, singlePairH, singlePairD1, singlePairD2,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    norm_num
    ring
  rw [hred]
  linear_combination (5*u ^ 3*y2/8 - 5*u*y2/8) * hE2_1 + (-5*u ^ 3*y1/8 + 5*u*y1/8) * hE2_2

private theorem jetRem23_pair_00 (s y1 y2 u : ℝ) (J : ScalarJet2)
    (_hsph : y1 ^ 2 + y2 ^ 2 + u ^ 2 - 1 = 0)
    (_hE1 : s * J.g0 + y1 * J.g1 + y2 * J.g2 + u * J.g3 = 0)
    (_hE2_0 : J.g0 + s * J.H00 + y1 * J.H01 + y2 * J.H02 + u * J.H03 = 0)
    (hE2_1 : J.g1 + s * J.H01 + y1 * J.H11 + y2 * J.H12 + u * J.H13 = 0)
    (hE2_2 : J.g2 + s * J.H02 + y1 * J.H12 + y2 * J.H22 + u * J.H23 = 0)
    (_hE2_3 : J.g3 + s * J.H03 + y1 * J.H13 + y2 * J.H23 + u * J.H33 = 0) :
    jetRem23 s y1 y2 u (singlePairH 0 0 J) (singlePairD1 0 0 J) (singlePairD2 0 0 J) = 0 := by
  have hred : jetRem23 s y1 y2 u (singlePairH 0 0 J) (singlePairD1 0 0 J) (singlePairD2 0 0 J) =
      -5*J.g1*u ^ 3*y2/32 + 5*J.g1*u*y2/32 + 5*J.g2*u ^ 3*y1/32 - 5*J.g2*u*y1/32 - 5*J.H01*s*u ^ 3*y2/32 + 5*J.H01*s*u*y2/32 + 5*J.H02*s*u ^ 3*y1/32 - 5*J.H02*s*u*y1/32 - 5*J.H11*u ^ 3*y1*y2/32 + 5*J.H11*u*y1*y2/32 + 5*J.H12*u ^ 3*y1 ^ 2/32 - 5*J.H12*u ^ 3*y2 ^ 2/32 - 5*J.H12*u*y1 ^ 2/32 + 5*J.H12*u*y2 ^ 2/32 - 5*J.H13*u ^ 4*y2/32 + 5*J.H13*u ^ 2*y2/32 + 5*J.H22*u ^ 3*y1*y2/32 - 5*J.H22*u*y1*y2/32 + 5*J.H23*u ^ 4*y1/32 - 5*J.H23*u ^ 2*y1/32 := by
    dsimp only [jetRem13, jetRem23, lhs13Jet, lhs23Jet, ax13Jet, ax23Jet,
      linRicJet, linChrDerivJet, bilJet, duScaledPJ, dphiPJ, dsPJ,
      phiU13PJ, psi13PJ, phiU23PJ, psi23PJ,
      a0PJ, ds_a0PJ, a1PJ, ds_a1PJ, du_a1PJ, a2PJ, ds_a2PJ,
      h0Jet, dh0Jet, d2h0Jet, h1Jet, dh1Jet, d2h1Jet, h2Jet, dh2Jet, d2h2Jet,
      a0Jet, d1a0Jet, d2s_a0Jet, a1Jet, d1a1Jet, d2s_a1Jet, a2Jet, d1a2Jet, d2s_a2Jet,
      erJet, duSJet, ephJet, etJet,
      PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
      PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
      PolyJet1.entryH, PolyJet1.entryD1]
    simp only [Fin.sum_univ_four, singlePairH, singlePairD1, singlePairD2,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    norm_num
    ring
  rw [hred]
  linear_combination (-5*u ^ 3*y2/32 + 5*u*y2/32) * hE2_1 + (5*u ^ 3*y1/32 - 5*u*y1/32) * hE2_2

private theorem jetRem23_pair_01 (s y1 y2 u : ℝ) (J : ScalarJet2)
    (_hsph : y1 ^ 2 + y2 ^ 2 + u ^ 2 - 1 = 0)
    (_hE1 : s * J.g0 + y1 * J.g1 + y2 * J.g2 + u * J.g3 = 0)
    (_hE2_0 : J.g0 + s * J.H00 + y1 * J.H01 + y2 * J.H02 + u * J.H03 = 0)
    (_hE2_1 : J.g1 + s * J.H01 + y1 * J.H11 + y2 * J.H12 + u * J.H13 = 0)
    (_hE2_2 : J.g2 + s * J.H02 + y1 * J.H12 + y2 * J.H22 + u * J.H23 = 0)
    (_hE2_3 : J.g3 + s * J.H03 + y1 * J.H13 + y2 * J.H23 + u * J.H33 = 0) :
    jetRem23 s y1 y2 u (singlePairH 0 1 J) (singlePairD1 0 1 J) (singlePairD2 0 1 J) = 0 := by
  have hred : jetRem23 s y1 y2 u (singlePairH 0 1 J) (singlePairD1 0 1 J) (singlePairD2 0 1 J) =
      0 := by
    dsimp only [jetRem13, jetRem23, lhs13Jet, lhs23Jet, ax13Jet, ax23Jet,
      linRicJet, linChrDerivJet, bilJet, duScaledPJ, dphiPJ, dsPJ,
      phiU13PJ, psi13PJ, phiU23PJ, psi23PJ,
      a0PJ, ds_a0PJ, a1PJ, ds_a1PJ, du_a1PJ, a2PJ, ds_a2PJ,
      h0Jet, dh0Jet, d2h0Jet, h1Jet, dh1Jet, d2h1Jet, h2Jet, dh2Jet, d2h2Jet,
      a0Jet, d1a0Jet, d2s_a0Jet, a1Jet, d1a1Jet, d2s_a1Jet, a2Jet, d1a2Jet, d2s_a2Jet,
      erJet, duSJet, ephJet, etJet,
      PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
      PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
      PolyJet1.entryH, PolyJet1.entryD1]
    simp only [Fin.sum_univ_four, singlePairH, singlePairD1, singlePairD2,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    norm_num
    ring
  exact hred

private theorem jetRem23_pair_02 (s y1 y2 u : ℝ) (J : ScalarJet2)
    (_hsph : y1 ^ 2 + y2 ^ 2 + u ^ 2 - 1 = 0)
    (_hE1 : s * J.g0 + y1 * J.g1 + y2 * J.g2 + u * J.g3 = 0)
    (_hE2_0 : J.g0 + s * J.H00 + y1 * J.H01 + y2 * J.H02 + u * J.H03 = 0)
    (_hE2_1 : J.g1 + s * J.H01 + y1 * J.H11 + y2 * J.H12 + u * J.H13 = 0)
    (_hE2_2 : J.g2 + s * J.H02 + y1 * J.H12 + y2 * J.H22 + u * J.H23 = 0)
    (_hE2_3 : J.g3 + s * J.H03 + y1 * J.H13 + y2 * J.H23 + u * J.H33 = 0) :
    jetRem23 s y1 y2 u (singlePairH 0 2 J) (singlePairD1 0 2 J) (singlePairD2 0 2 J) = 0 := by
  have hred : jetRem23 s y1 y2 u (singlePairH 0 2 J) (singlePairD1 0 2 J) (singlePairD2 0 2 J) =
      0 := by
    dsimp only [jetRem13, jetRem23, lhs13Jet, lhs23Jet, ax13Jet, ax23Jet,
      linRicJet, linChrDerivJet, bilJet, duScaledPJ, dphiPJ, dsPJ,
      phiU13PJ, psi13PJ, phiU23PJ, psi23PJ,
      a0PJ, ds_a0PJ, a1PJ, ds_a1PJ, du_a1PJ, a2PJ, ds_a2PJ,
      h0Jet, dh0Jet, d2h0Jet, h1Jet, dh1Jet, d2h1Jet, h2Jet, dh2Jet, d2h2Jet,
      a0Jet, d1a0Jet, d2s_a0Jet, a1Jet, d1a1Jet, d2s_a1Jet, a2Jet, d1a2Jet, d2s_a2Jet,
      erJet, duSJet, ephJet, etJet,
      PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
      PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
      PolyJet1.entryH, PolyJet1.entryD1]
    simp only [Fin.sum_univ_four, singlePairH, singlePairD1, singlePairD2,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    norm_num
    ring
  exact hred

private theorem jetRem23_pair_03 (s y1 y2 u : ℝ) (J : ScalarJet2)
    (_hsph : y1 ^ 2 + y2 ^ 2 + u ^ 2 - 1 = 0)
    (_hE1 : s * J.g0 + y1 * J.g1 + y2 * J.g2 + u * J.g3 = 0)
    (_hE2_0 : J.g0 + s * J.H00 + y1 * J.H01 + y2 * J.H02 + u * J.H03 = 0)
    (_hE2_1 : J.g1 + s * J.H01 + y1 * J.H11 + y2 * J.H12 + u * J.H13 = 0)
    (_hE2_2 : J.g2 + s * J.H02 + y1 * J.H12 + y2 * J.H22 + u * J.H23 = 0)
    (_hE2_3 : J.g3 + s * J.H03 + y1 * J.H13 + y2 * J.H23 + u * J.H33 = 0) :
    jetRem23 s y1 y2 u (singlePairH 0 3 J) (singlePairD1 0 3 J) (singlePairD2 0 3 J) = 0 := by
  have hred : jetRem23 s y1 y2 u (singlePairH 0 3 J) (singlePairD1 0 3 J) (singlePairD2 0 3 J) =
      0 := by
    dsimp only [jetRem13, jetRem23, lhs13Jet, lhs23Jet, ax13Jet, ax23Jet,
      linRicJet, linChrDerivJet, bilJet, duScaledPJ, dphiPJ, dsPJ,
      phiU13PJ, psi13PJ, phiU23PJ, psi23PJ,
      a0PJ, ds_a0PJ, a1PJ, ds_a1PJ, du_a1PJ, a2PJ, ds_a2PJ,
      h0Jet, dh0Jet, d2h0Jet, h1Jet, dh1Jet, d2h1Jet, h2Jet, dh2Jet, d2h2Jet,
      a0Jet, d1a0Jet, d2s_a0Jet, a1Jet, d1a1Jet, d2s_a1Jet, a2Jet, d1a2Jet, d2s_a2Jet,
      erJet, duSJet, ephJet, etJet,
      PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
      PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
      PolyJet1.entryH, PolyJet1.entryD1]
    simp only [Fin.sum_univ_four, singlePairH, singlePairD1, singlePairD2,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    norm_num
    ring
  exact hred

private theorem jetRem23_pair_11 (s y1 y2 u : ℝ) (J : ScalarJet2)
    (hsph : y1 ^ 2 + y2 ^ 2 + u ^ 2 - 1 = 0)
    (hE1 : s * J.g0 + y1 * J.g1 + y2 * J.g2 + u * J.g3 = 0)
    (hE2_0 : J.g0 + s * J.H00 + y1 * J.H01 + y2 * J.H02 + u * J.H03 = 0)
    (_hE2_1 : J.g1 + s * J.H01 + y1 * J.H11 + y2 * J.H12 + u * J.H13 = 0)
    (_hE2_2 : J.g2 + s * J.H02 + y1 * J.H12 + y2 * J.H22 + u * J.H23 = 0)
    (hE2_3 : J.g3 + s * J.H03 + y1 * J.H13 + y2 * J.H23 + u * J.H33 = 0) :
    jetRem23 s y1 y2 u (singlePairH 1 1 J) (singlePairD1 1 1 J) (singlePairD2 1 1 J) = 0 := by
  have hred : jetRem23 s y1 y2 u (singlePairH 1 1 J) (singlePairD1 1 1 J) (singlePairD2 1 1 J) =
      5*J.g1*u ^ 3*y1 ^ 2*y2/32 - 5*J.g1*u*y1 ^ 2*y2/32 + 5*J.g2*u ^ 3*y1*y2 ^ 2/32 - 5*J.g2*u*y1*y2 ^ 2/32 + 5*J.g3*u ^ 4*y1*y2/32 - 5*J.g3*y1*y2/32 - 5*J.H00*s ^ 2*u ^ 3*y1*y2/32 + 5*J.H00*s ^ 2*u*y1*y2/32 - 5*J.H01*s*u ^ 3*y1 ^ 2*y2/32 + 5*J.H01*s*u*y1 ^ 2*y2/32 - 5*J.H02*s*u ^ 3*y1*y2 ^ 2/32 + 5*J.H02*s*u*y1*y2 ^ 2/32 - 5*J.H03*s*u ^ 4*y1*y2/32 + 5*J.H03*s*u ^ 2*y1*y2/16 - 5*J.H03*s*y1*y2/32 + 5*J.H13*u ^ 2*y1 ^ 2*y2/32 - 5*J.H13*y1 ^ 2*y2/32 - 5*J.H23*u ^ 4*y1/32 - 5*J.H23*u ^ 2*y1 ^ 3/32 + 5*J.H23*u ^ 2*y1/16 + 5*J.H23*y1 ^ 3/32 - 5*J.H23*y1/32 + 5*J.H33*u ^ 3*y1*y2/32 - 5*J.H33*u*y1*y2/32 := by
    dsimp only [jetRem13, jetRem23, lhs13Jet, lhs23Jet, ax13Jet, ax23Jet,
      linRicJet, linChrDerivJet, bilJet, duScaledPJ, dphiPJ, dsPJ,
      phiU13PJ, psi13PJ, phiU23PJ, psi23PJ,
      a0PJ, ds_a0PJ, a1PJ, ds_a1PJ, du_a1PJ, a2PJ, ds_a2PJ,
      h0Jet, dh0Jet, d2h0Jet, h1Jet, dh1Jet, d2h1Jet, h2Jet, dh2Jet, d2h2Jet,
      a0Jet, d1a0Jet, d2s_a0Jet, a1Jet, d1a1Jet, d2s_a1Jet, a2Jet, d1a2Jet, d2s_a2Jet,
      erJet, duSJet, ephJet, etJet,
      PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
      PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
      PolyJet1.entryH, PolyJet1.entryD1]
    simp only [Fin.sum_univ_four, singlePairH, singlePairD1, singlePairD2,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    norm_num
    ring
  rw [hred]
  linear_combination (-5*J.H23*u ^ 2*y1/32 + 5*J.H23*y1/32) * hsph + (5*u ^ 3*y1*y2/32 - 5*u*y1*y2/32) * hE1 + (-5*s*u ^ 3*y1*y2/32 + 5*s*u*y1*y2/32) * hE2_0 + (5*u ^ 2*y1*y2/32 - 5*y1*y2/32) * hE2_3

private theorem jetRem23_pair_12 (s y1 y2 u : ℝ) (J : ScalarJet2)
    (hsph : y1 ^ 2 + y2 ^ 2 + u ^ 2 - 1 = 0)
    (hE1 : s * J.g0 + y1 * J.g1 + y2 * J.g2 + u * J.g3 = 0)
    (hE2_0 : J.g0 + s * J.H00 + y1 * J.H01 + y2 * J.H02 + u * J.H03 = 0)
    (_hE2_1 : J.g1 + s * J.H01 + y1 * J.H11 + y2 * J.H12 + u * J.H13 = 0)
    (_hE2_2 : J.g2 + s * J.H02 + y1 * J.H12 + y2 * J.H22 + u * J.H23 = 0)
    (hE2_3 : J.g3 + s * J.H03 + y1 * J.H13 + y2 * J.H23 + u * J.H33 = 0) :
    jetRem23 s y1 y2 u (singlePairH 1 2 J) (singlePairD1 1 2 J) (singlePairD2 1 2 J) = 0 := by
  have hred : jetRem23 s y1 y2 u (singlePairH 1 2 J) (singlePairD1 1 2 J) (singlePairD2 1 2 J) =
      -5*J.g1*u ^ 3*y1 ^ 3/32 + 5*J.g1*u ^ 3*y1*y2 ^ 2/32 + 5*J.g1*u*y1 ^ 3/32 - 5*J.g1*u*y1*y2 ^ 2/32 - 5*J.g2*u ^ 3*y1 ^ 2*y2/32 + 5*J.g2*u ^ 3*y2 ^ 3/32 + 5*J.g2*u*y1 ^ 2*y2/32 - 5*J.g2*u*y2 ^ 3/32 - 5*J.g3*u ^ 4*y1 ^ 2/32 + 5*J.g3*u ^ 4*y2 ^ 2/32 + 5*J.g3*y1 ^ 2/32 - 5*J.g3*y2 ^ 2/32 + 5*J.H00*s ^ 2*u ^ 3*y1 ^ 2/32 - 5*J.H00*s ^ 2*u ^ 3*y2 ^ 2/32 - 5*J.H00*s ^ 2*u*y1 ^ 2/32 + 5*J.H00*s ^ 2*u*y2 ^ 2/32 + 5*J.H01*s*u ^ 3*y1 ^ 3/32 - 5*J.H01*s*u ^ 3*y1*y2 ^ 2/32 - 5*J.H01*s*u*y1 ^ 3/32 + 5*J.H01*s*u*y1*y2 ^ 2/32 + 5*J.H02*s*u ^ 3*y1 ^ 2*y2/32 - 5*J.H02*s*u ^ 3*y2 ^ 3/32 - 5*J.H02*s*u*y1 ^ 2*y2/32 + 5*J.H02*s*u*y2 ^ 3/32 + 5*J.H03*s*u ^ 4*y1 ^ 2/32 - 5*J.H03*s*u ^ 4*y2 ^ 2/32 - 5*J.H03*s*u ^ 2*y1 ^ 2/16 + 5*J.H03*s*u ^ 2*y2 ^ 2/16 + 5*J.H03*s*y1 ^ 2/32 - 5*J.H03*s*y2 ^ 2/32 + 5*J.H13*u ^ 4*y1/32 + 5*J.H13*u ^ 2*y1*y2 ^ 2/16 - 5*J.H13*u ^ 2*y1/16 - 5*J.H13*y1*y2 ^ 2/16 + 5*J.H13*y1/32 - 5*J.H23*u ^ 4*y2/32 - 5*J.H23*u ^ 2*y1 ^ 2*y2/16 + 5*J.H23*u ^ 2*y2/16 + 5*J.H23*y1 ^ 2*y2/16 - 5*J.H23*y2/32 - 5*J.H33*u ^ 3*y1 ^ 2/32 + 5*J.H33*u ^ 3*y2 ^ 2/32 + 5*J.H33*u*y1 ^ 2/32 - 5*J.H33*u*y2 ^ 2/32 := by
    dsimp only [jetRem13, jetRem23, lhs13Jet, lhs23Jet, ax13Jet, ax23Jet,
      linRicJet, linChrDerivJet, bilJet, duScaledPJ, dphiPJ, dsPJ,
      phiU13PJ, psi13PJ, phiU23PJ, psi23PJ,
      a0PJ, ds_a0PJ, a1PJ, ds_a1PJ, du_a1PJ, a2PJ, ds_a2PJ,
      h0Jet, dh0Jet, d2h0Jet, h1Jet, dh1Jet, d2h1Jet, h2Jet, dh2Jet, d2h2Jet,
      a0Jet, d1a0Jet, d2s_a0Jet, a1Jet, d1a1Jet, d2s_a1Jet, a2Jet, d1a2Jet, d2s_a2Jet,
      erJet, duSJet, ephJet, etJet,
      PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
      PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
      PolyJet1.entryH, PolyJet1.entryD1]
    simp only [Fin.sum_univ_four, singlePairH, singlePairD1, singlePairD2,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    norm_num
    ring
  rw [hred]
  linear_combination (-5*J.g1*u ^ 3*y1/32 + 5*J.g1*u*y1/32 - 5*J.g2*u ^ 3*y2/32 + 5*J.g2*u*y2/32 - 5*J.g3*u ^ 4/32 + 5*J.g3/32 + 5*J.H00*s ^ 2*u ^ 3/32 - 5*J.H00*s ^ 2*u/32 + 5*J.H01*s*u ^ 3*y1/32 - 5*J.H01*s*u*y1/32 + 5*J.H02*s*u ^ 3*y2/32 - 5*J.H02*s*u*y2/32 + 5*J.H03*s*u ^ 4/32 - 5*J.H03*s*u ^ 2/16 + 5*J.H03*s/32 - 5*J.H23*u ^ 2*y2/16 + 5*J.H23*y2/16 - 5*J.H33*u ^ 3/32 + 5*J.H33*u/32) * hsph + (5*u ^ 5/32 + 5*u ^ 3*y2 ^ 2/16 - 5*u ^ 3/16 - 5*u*y2 ^ 2/16 + 5*u/32) * hE1 + (-5*s*u ^ 5/32 - 5*s*u ^ 3*y2 ^ 2/16 + 5*s*u ^ 3/16 + 5*s*u*y2 ^ 2/16 - 5*s*u/32) * hE2_0 + (5*u ^ 4/32 + 5*u ^ 2*y2 ^ 2/16 - 5*u ^ 2/16 - 5*y2 ^ 2/16 + 5/32) * hE2_3

private theorem jetRem23_pair_13 (s y1 y2 u : ℝ) (J : ScalarJet2)
    (hsph : y1 ^ 2 + y2 ^ 2 + u ^ 2 - 1 = 0)
    (hE1 : s * J.g0 + y1 * J.g1 + y2 * J.g2 + u * J.g3 = 0)
    (hE2_0 : J.g0 + s * J.H00 + y1 * J.H01 + y2 * J.H02 + u * J.H03 = 0)
    (hE2_1 : J.g1 + s * J.H01 + y1 * J.H11 + y2 * J.H12 + u * J.H13 = 0)
    (hE2_2 : J.g2 + s * J.H02 + y1 * J.H12 + y2 * J.H22 + u * J.H23 = 0)
    (_hE2_3 : J.g3 + s * J.H03 + y1 * J.H13 + y2 * J.H23 + u * J.H33 = 0) :
    jetRem23 s y1 y2 u (singlePairH 1 3 J) (singlePairD1 1 3 J) (singlePairD2 1 3 J) = 0 := by
  have hred : jetRem23 s y1 y2 u (singlePairH 1 3 J) (singlePairD1 1 3 J) (singlePairD2 1 3 J) =
      5*J.g1*u ^ 4*y1*y2/32 - 5*J.g1*u ^ 2*y1*y2/8 + 15*J.g1*y1*y2/32 + 5*J.g2*u ^ 4*y2 ^ 2/32 + 5*J.g2*u ^ 2*y1 ^ 2/32 - 15*J.g2*u ^ 2*y2 ^ 2/32 - 5*J.g2*y1 ^ 2/32 + 5*J.g2*y2 ^ 2/16 + 5*J.g3*u ^ 5*y2/32 - 5*J.g3*u ^ 3*y2/16 + 5*J.g3*u*y2/32 - 5*J.H00*s ^ 2*u ^ 4*y2/32 + 5*J.H00*s ^ 2*u ^ 2*y2/16 - 5*J.H00*s ^ 2*y2/32 - 5*J.H01*s*u ^ 4*y1*y2/32 + 5*J.H01*s*y1*y2/32 - 5*J.H02*s*u ^ 4*y2 ^ 2/32 + 5*J.H02*s*u ^ 2*y1 ^ 2/32 + 5*J.H02*s*u ^ 2*y2 ^ 2/32 - 5*J.H02*s*y1 ^ 2/32 - 5*J.H03*s*u ^ 5*y2/32 + 5*J.H03*s*u ^ 3*y2/16 - 5*J.H03*s*u*y2/32 - 5*J.H11*u ^ 2*y1 ^ 2*y2/16 + 5*J.H11*y1 ^ 2*y2/16 + 5*J.H12*u ^ 4*y1/32 + 5*J.H12*u ^ 2*y1 ^ 3/16 - 5*J.H12*u ^ 2*y1*y2 ^ 2/16 - 5*J.H12*u ^ 2*y1/16 - 5*J.H12*y1 ^ 3/16 + 5*J.H12*y1*y2 ^ 2/16 + 5*J.H12*y1/32 - 5*J.H13*u ^ 3*y1*y2/16 + 5*J.H13*u*y1*y2/16 + 5*J.H22*u ^ 4*y2/32 + 5*J.H22*u ^ 2*y1 ^ 2*y2/16 - 5*J.H22*u ^ 2*y2/16 - 5*J.H22*y1 ^ 2*y2/16 + 5*J.H22*y2/32 + 5*J.H23*u ^ 3*y1 ^ 2/32 - 5*J.H23*u ^ 3*y2 ^ 2/32 - 5*J.H23*u*y1 ^ 2/32 + 5*J.H23*u*y2 ^ 2/32 := by
    dsimp only [jetRem13, jetRem23, lhs13Jet, lhs23Jet, ax13Jet, ax23Jet,
      linRicJet, linChrDerivJet, bilJet, duScaledPJ, dphiPJ, dsPJ,
      phiU13PJ, psi13PJ, phiU23PJ, psi23PJ,
      a0PJ, ds_a0PJ, a1PJ, ds_a1PJ, du_a1PJ, a2PJ, ds_a2PJ,
      h0Jet, dh0Jet, d2h0Jet, h1Jet, dh1Jet, d2h1Jet, h2Jet, dh2Jet, d2h2Jet,
      a0Jet, d1a0Jet, d2s_a0Jet, a1Jet, d1a1Jet, d2s_a1Jet, a2Jet, d1a2Jet, d2s_a2Jet,
      erJet, duSJet, ephJet, etJet,
      PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
      PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
      PolyJet1.entryH, PolyJet1.entryD1]
    simp only [Fin.sum_univ_four, singlePairH, singlePairD1, singlePairD2,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    norm_num
    ring
  rw [hred]
  linear_combination (5*J.g2*u ^ 2/32 - 5*J.g2/32 + 5*J.H02*s*u ^ 2/32 - 5*J.H02*s/32 + 5*J.H12*u ^ 2*y1/16 - 5*J.H12*y1/16 + 5*J.H22*u ^ 2*y2/16 - 5*J.H22*y2/16 + 5*J.H23*u ^ 3/32 - 5*J.H23*u/32) * hsph + (5*u ^ 4*y2/32 - 5*u ^ 2*y2/16 + 5*y2/32) * hE1 + (-5*s*u ^ 4*y2/32 + 5*s*u ^ 2*y2/16 - 5*s*y2/32) * hE2_0 + (-5*u ^ 2*y1*y2/16 + 5*y1*y2/16) * hE2_1 + (-5*u ^ 4/32 - 5*u ^ 2*y2 ^ 2/16 + 5*u ^ 2/16 + 5*y2 ^ 2/16 - 5/32) * hE2_2

private theorem jetRem23_pair_22 (s y1 y2 u : ℝ) (J : ScalarJet2)
    (hsph : y1 ^ 2 + y2 ^ 2 + u ^ 2 - 1 = 0)
    (hE1 : s * J.g0 + y1 * J.g1 + y2 * J.g2 + u * J.g3 = 0)
    (hE2_0 : J.g0 + s * J.H00 + y1 * J.H01 + y2 * J.H02 + u * J.H03 = 0)
    (_hE2_1 : J.g1 + s * J.H01 + y1 * J.H11 + y2 * J.H12 + u * J.H13 = 0)
    (_hE2_2 : J.g2 + s * J.H02 + y1 * J.H12 + y2 * J.H22 + u * J.H23 = 0)
    (hE2_3 : J.g3 + s * J.H03 + y1 * J.H13 + y2 * J.H23 + u * J.H33 = 0) :
    jetRem23 s y1 y2 u (singlePairH 2 2 J) (singlePairD1 2 2 J) (singlePairD2 2 2 J) = 0 := by
  have hred : jetRem23 s y1 y2 u (singlePairH 2 2 J) (singlePairD1 2 2 J) (singlePairD2 2 2 J) =
      -5*J.g1*u ^ 3*y1 ^ 2*y2/32 + 5*J.g1*u*y1 ^ 2*y2/32 - 5*J.g2*u ^ 3*y1*y2 ^ 2/32 + 5*J.g2*u*y1*y2 ^ 2/32 - 5*J.g3*u ^ 4*y1*y2/32 + 5*J.g3*y1*y2/32 + 5*J.H00*s ^ 2*u ^ 3*y1*y2/32 - 5*J.H00*s ^ 2*u*y1*y2/32 + 5*J.H01*s*u ^ 3*y1 ^ 2*y2/32 - 5*J.H01*s*u*y1 ^ 2*y2/32 + 5*J.H02*s*u ^ 3*y1*y2 ^ 2/32 - 5*J.H02*s*u*y1*y2 ^ 2/32 + 5*J.H03*s*u ^ 4*y1*y2/32 - 5*J.H03*s*u ^ 2*y1*y2/16 + 5*J.H03*s*y1*y2/32 + 5*J.H13*u ^ 4*y2/32 + 5*J.H13*u ^ 2*y2 ^ 3/32 - 5*J.H13*u ^ 2*y2/16 - 5*J.H13*y2 ^ 3/32 + 5*J.H13*y2/32 - 5*J.H23*u ^ 2*y1*y2 ^ 2/32 + 5*J.H23*y1*y2 ^ 2/32 - 5*J.H33*u ^ 3*y1*y2/32 + 5*J.H33*u*y1*y2/32 := by
    dsimp only [jetRem13, jetRem23, lhs13Jet, lhs23Jet, ax13Jet, ax23Jet,
      linRicJet, linChrDerivJet, bilJet, duScaledPJ, dphiPJ, dsPJ,
      phiU13PJ, psi13PJ, phiU23PJ, psi23PJ,
      a0PJ, ds_a0PJ, a1PJ, ds_a1PJ, du_a1PJ, a2PJ, ds_a2PJ,
      h0Jet, dh0Jet, d2h0Jet, h1Jet, dh1Jet, d2h1Jet, h2Jet, dh2Jet, d2h2Jet,
      a0Jet, d1a0Jet, d2s_a0Jet, a1Jet, d1a1Jet, d2s_a1Jet, a2Jet, d1a2Jet, d2s_a2Jet,
      erJet, duSJet, ephJet, etJet,
      PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
      PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
      PolyJet1.entryH, PolyJet1.entryD1]
    simp only [Fin.sum_univ_four, singlePairH, singlePairD1, singlePairD2,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    norm_num
    ring
  rw [hred]
  linear_combination (5*J.H13*u ^ 2*y2/32 - 5*J.H13*y2/32) * hsph + (-5*u ^ 3*y1*y2/32 + 5*u*y1*y2/32) * hE1 + (5*s*u ^ 3*y1*y2/32 - 5*s*u*y1*y2/32) * hE2_0 + (-5*u ^ 2*y1*y2/32 + 5*y1*y2/32) * hE2_3

private theorem jetRem23_pair_23 (s y1 y2 u : ℝ) (J : ScalarJet2)
    (hsph : y1 ^ 2 + y2 ^ 2 + u ^ 2 - 1 = 0)
    (hE1 : s * J.g0 + y1 * J.g1 + y2 * J.g2 + u * J.g3 = 0)
    (hE2_0 : J.g0 + s * J.H00 + y1 * J.H01 + y2 * J.H02 + u * J.H03 = 0)
    (hE2_1 : J.g1 + s * J.H01 + y1 * J.H11 + y2 * J.H12 + u * J.H13 = 0)
    (hE2_2 : J.g2 + s * J.H02 + y1 * J.H12 + y2 * J.H22 + u * J.H23 = 0)
    (_hE2_3 : J.g3 + s * J.H03 + y1 * J.H13 + y2 * J.H23 + u * J.H33 = 0) :
    jetRem23 s y1 y2 u (singlePairH 2 3 J) (singlePairD1 2 3 J) (singlePairD2 2 3 J) = 0 := by
  have hred : jetRem23 s y1 y2 u (singlePairH 2 3 J) (singlePairD1 2 3 J) (singlePairD2 2 3 J) =
      -5*J.g1*u ^ 4*y1 ^ 2/32 + 15*J.g1*u ^ 2*y1 ^ 2/32 - 5*J.g1*u ^ 2*y2 ^ 2/32 - 5*J.g1*y1 ^ 2/16 + 5*J.g1*y2 ^ 2/32 - 5*J.g2*u ^ 4*y1*y2/32 + 5*J.g2*u ^ 2*y1*y2/8 - 15*J.g2*y1*y2/32 - 5*J.g3*u ^ 5*y1/32 + 5*J.g3*u ^ 3*y1/16 - 5*J.g3*u*y1/32 + 5*J.H00*s ^ 2*u ^ 4*y1/32 - 5*J.H00*s ^ 2*u ^ 2*y1/16 + 5*J.H00*s ^ 2*y1/32 + 5*J.H01*s*u ^ 4*y1 ^ 2/32 - 5*J.H01*s*u ^ 2*y1 ^ 2/32 - 5*J.H01*s*u ^ 2*y2 ^ 2/32 + 5*J.H01*s*y2 ^ 2/32 + 5*J.H02*s*u ^ 4*y1*y2/32 - 5*J.H02*s*y1*y2/32 + 5*J.H03*s*u ^ 5*y1/32 - 5*J.H03*s*u ^ 3*y1/16 + 5*J.H03*s*u*y1/32 - 5*J.H11*u ^ 4*y1/32 - 5*J.H11*u ^ 2*y1*y2 ^ 2/16 + 5*J.H11*u ^ 2*y1/16 + 5*J.H11*y1*y2 ^ 2/16 - 5*J.H11*y1/32 - 5*J.H12*u ^ 4*y2/32 + 5*J.H12*u ^ 2*y1 ^ 2*y2/16 - 5*J.H12*u ^ 2*y2 ^ 3/16 + 5*J.H12*u ^ 2*y2/16 - 5*J.H12*y1 ^ 2*y2/16 + 5*J.H12*y2 ^ 3/16 - 5*J.H12*y2/32 + 5*J.H13*u ^ 3*y1 ^ 2/32 - 5*J.H13*u ^ 3*y2 ^ 2/32 - 5*J.H13*u*y1 ^ 2/32 + 5*J.H13*u*y2 ^ 2/32 + 5*J.H22*u ^ 2*y1*y2 ^ 2/16 - 5*J.H22*y1*y2 ^ 2/16 + 5*J.H23*u ^ 3*y1*y2/16 - 5*J.H23*u*y1*y2/16 := by
    dsimp only [jetRem13, jetRem23, lhs13Jet, lhs23Jet, ax13Jet, ax23Jet,
      linRicJet, linChrDerivJet, bilJet, duScaledPJ, dphiPJ, dsPJ,
      phiU13PJ, psi13PJ, phiU23PJ, psi23PJ,
      a0PJ, ds_a0PJ, a1PJ, ds_a1PJ, du_a1PJ, a2PJ, ds_a2PJ,
      h0Jet, dh0Jet, d2h0Jet, h1Jet, dh1Jet, d2h1Jet, h2Jet, dh2Jet, d2h2Jet,
      a0Jet, d1a0Jet, d2s_a0Jet, a1Jet, d1a1Jet, d2s_a1Jet, a2Jet, d1a2Jet, d2s_a2Jet,
      erJet, duSJet, ephJet, etJet,
      PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
      PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
      PolyJet1.entryH, PolyJet1.entryD1]
    simp only [Fin.sum_univ_four, singlePairH, singlePairD1, singlePairD2,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    norm_num
    ring
  rw [hred]
  linear_combination (5*J.g1*u ^ 2/32 - 5*J.g1/32 + 5*J.H01*s*u ^ 2/32 - 5*J.H01*s/32 + 5*J.H13*u ^ 3/32 - 5*J.H13*u/32) * hsph + (-5*u ^ 4*y1/32 + 5*u ^ 2*y1/16 - 5*y1/32) * hE1 + (5*s*u ^ 4*y1/32 - 5*s*u ^ 2*y1/16 + 5*s*y1/32) * hE2_0 + (-5*u ^ 4/32 - 5*u ^ 2*y2 ^ 2/16 + 5*u ^ 2/16 + 5*y2 ^ 2/16 - 5/32) * hE2_1 + (5*u ^ 2*y1*y2/16 - 5*y1*y2/16) * hE2_2

private theorem jetRem23_pair_33 (s y1 y2 u : ℝ) (J : ScalarJet2)
    (_hsph : y1 ^ 2 + y2 ^ 2 + u ^ 2 - 1 = 0)
    (_hE1 : s * J.g0 + y1 * J.g1 + y2 * J.g2 + u * J.g3 = 0)
    (_hE2_0 : J.g0 + s * J.H00 + y1 * J.H01 + y2 * J.H02 + u * J.H03 = 0)
    (hE2_1 : J.g1 + s * J.H01 + y1 * J.H11 + y2 * J.H12 + u * J.H13 = 0)
    (hE2_2 : J.g2 + s * J.H02 + y1 * J.H12 + y2 * J.H22 + u * J.H23 = 0)
    (_hE2_3 : J.g3 + s * J.H03 + y1 * J.H13 + y2 * J.H23 + u * J.H33 = 0) :
    jetRem23 s y1 y2 u (singlePairH 3 3 J) (singlePairD1 3 3 J) (singlePairD2 3 3 J) = 0 := by
  have hred : jetRem23 s y1 y2 u (singlePairH 3 3 J) (singlePairD1 3 3 J) (singlePairD2 3 3 J) =
      5*J.g1*u ^ 3*y2/32 - 5*J.g1*u*y2/32 - 5*J.g2*u ^ 3*y1/32 + 5*J.g2*u*y1/32 + 5*J.H01*s*u ^ 3*y2/32 - 5*J.H01*s*u*y2/32 - 5*J.H02*s*u ^ 3*y1/32 + 5*J.H02*s*u*y1/32 + 5*J.H11*u ^ 3*y1*y2/32 - 5*J.H11*u*y1*y2/32 - 5*J.H12*u ^ 3*y1 ^ 2/32 + 5*J.H12*u ^ 3*y2 ^ 2/32 + 5*J.H12*u*y1 ^ 2/32 - 5*J.H12*u*y2 ^ 2/32 + 5*J.H13*u ^ 4*y2/32 - 5*J.H13*u ^ 2*y2/32 - 5*J.H22*u ^ 3*y1*y2/32 + 5*J.H22*u*y1*y2/32 - 5*J.H23*u ^ 4*y1/32 + 5*J.H23*u ^ 2*y1/32 := by
    dsimp only [jetRem13, jetRem23, lhs13Jet, lhs23Jet, ax13Jet, ax23Jet,
      linRicJet, linChrDerivJet, bilJet, duScaledPJ, dphiPJ, dsPJ,
      phiU13PJ, psi13PJ, phiU23PJ, psi23PJ,
      a0PJ, ds_a0PJ, a1PJ, ds_a1PJ, du_a1PJ, a2PJ, ds_a2PJ,
      h0Jet, dh0Jet, d2h0Jet, h1Jet, dh1Jet, d2h1Jet, h2Jet, dh2Jet, d2h2Jet,
      a0Jet, d1a0Jet, d2s_a0Jet, a1Jet, d1a1Jet, d2s_a1Jet, a2Jet, d1a2Jet, d2s_a2Jet,
      erJet, duSJet, ephJet, etJet,
      PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
      PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
      PolyJet1.entryH, PolyJet1.entryD1]
    simp only [Fin.sum_univ_four, singlePairH, singlePairD1, singlePairD2,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    norm_num
    ring
  rw [hred]
  linear_combination (5*u ^ 3*y2/32 - 5*u*y2/32) * hE2_1 + (-5*u ^ 3*y1/32 + 5*u*y1/32) * hE2_2

theorem jetRem13_eq_zero (s y1 y2 u : ℝ)
    (H : Fin 4 → Fin 4 → ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hHsym : ∀ μ ν, H μ ν = H ν μ)
    (hD1sym : ∀ μ ν α, D1 μ ν α = D1 ν μ α)
    (hD2sym : ∀ μ ν α β, D2 μ ν α β = D2 ν μ α β)
    (hD2comm : ∀ μ ν α β, D2 μ ν α β = D2 μ ν β α)
    (hsph : y1 ^ 2 + y2 ^ 2 + u ^ 2 - 1 = 0)
    (hE1 : ∀ a b : Fin 4, s * D1 a b 0 + y1 * D1 a b 1 + y2 * D1 a b 2 + u * D1 a b 3 = 0)
    (hE2 : ∀ a b c : Fin 4,
      D1 a b c + s * D2 a b c 0 + y1 * D2 a b c 1 + y2 * D2 a b c 2 + u * D2 a b c 3 = 0) :
    jetRem13 s y1 y2 u H D1 D2 = 0 := by
  set J00 := extractScalarJet2 H D1 D2 0 0
  set J01 := extractScalarJet2 H D1 D2 0 1
  set J02 := extractScalarJet2 H D1 D2 0 2
  set J03 := extractScalarJet2 H D1 D2 0 3
  set J11 := extractScalarJet2 H D1 D2 1 1
  set J12 := extractScalarJet2 H D1 D2 1 2
  set J13 := extractScalarJet2 H D1 D2 1 3
  set J22 := extractScalarJet2 H D1 D2 2 2
  set J23 := extractScalarJet2 H D1 D2 2 3
  set J33 := extractScalarJet2 H D1 D2 3 3
  have hH_eq : H = fun μ ν =>
      ((((((((singlePairH 0 0 J00 μ ν + singlePairH 0 1 J01 μ ν) +
        singlePairH 0 2 J02 μ ν) + singlePairH 0 3 J03 μ ν) +
        singlePairH 1 1 J11 μ ν) + singlePairH 1 2 J12 μ ν) +
        singlePairH 1 3 J13 μ ν) + singlePairH 2 2 J22 μ ν) +
        singlePairH 2 3 J23 μ ν) + singlePairH 3 3 J33 μ ν := by
    funext μ ν; exact decompose_H H D1 D2 hHsym μ ν
  have hD1_eq : D1 = fun μ ν α =>
      ((((((((singlePairD1 0 0 J00 μ ν α + singlePairD1 0 1 J01 μ ν α) +
        singlePairD1 0 2 J02 μ ν α) + singlePairD1 0 3 J03 μ ν α) +
        singlePairD1 1 1 J11 μ ν α) + singlePairD1 1 2 J12 μ ν α) +
        singlePairD1 1 3 J13 μ ν α) + singlePairD1 2 2 J22 μ ν α) +
        singlePairD1 2 3 J23 μ ν α) + singlePairD1 3 3 J33 μ ν α := by
    funext μ ν α; exact decompose_D1 H D1 D2 hD1sym μ ν α
  have hD2_eq : D2 = fun μ ν α β =>
      ((((((((singlePairD2 0 0 J00 μ ν α β + singlePairD2 0 1 J01 μ ν α β) +
        singlePairD2 0 2 J02 μ ν α β) + singlePairD2 0 3 J03 μ ν α β) +
        singlePairD2 1 1 J11 μ ν α β) + singlePairD2 1 2 J12 μ ν α β) +
        singlePairD2 1 3 J13 μ ν α β) + singlePairD2 2 2 J22 μ ν α β) +
        singlePairD2 2 3 J23 μ ν α β) + singlePairD2 3 3 J33 μ ν α β := by
    funext μ ν α β; exact decompose_D2 H D1 D2 hD2sym hD2comm μ ν α β
  have hjE1 : ∀ a b : Fin 4,
      let J := extractScalarJet2 H D1 D2 a b
      s * J.g0 + y1 * J.g1 + y2 * J.g2 + u * J.g3 = 0 := fun a b => hE1 a b
  have hjE2_0 : ∀ a b : Fin 4,
      let J := extractScalarJet2 H D1 D2 a b
      J.g0 + s * J.H00 + y1 * J.H01 + y2 * J.H02 + u * J.H03 = 0 := fun a b => hE2 a b 0
  have hjE2_1 : ∀ a b : Fin 4,
      let J := extractScalarJet2 H D1 D2 a b
      J.g1 + s * J.H01 + y1 * J.H11 + y2 * J.H12 + u * J.H13 = 0 := fun a b => by
    dsimp [extractScalarJet2]; rw [hD2comm a b 0 1]; exact hE2 a b 1
  have hjE2_2 : ∀ a b : Fin 4,
      let J := extractScalarJet2 H D1 D2 a b
      J.g2 + s * J.H02 + y1 * J.H12 + y2 * J.H22 + u * J.H23 = 0 := fun a b => by
    dsimp [extractScalarJet2]; rw [hD2comm a b 0 2, hD2comm a b 1 2]; exact hE2 a b 2
  have hjE2_3 : ∀ a b : Fin 4,
      let J := extractScalarJet2 H D1 D2 a b
      J.g3 + s * J.H03 + y1 * J.H13 + y2 * J.H23 + u * J.H33 = 0 := fun a b => by
    dsimp [extractScalarJet2]; rw [hD2comm a b 0 3, hD2comm a b 1 3, hD2comm a b 2 3]; exact hE2 a b 3
  calc
    jetRem13 s y1 y2 u H D1 D2 =
        jetRem13 s y1 y2 u
          (fun μ ν => ((((((((singlePairH 0 0 J00 μ ν + singlePairH 0 1 J01 μ ν) +
            singlePairH 0 2 J02 μ ν) + singlePairH 0 3 J03 μ ν) +
            singlePairH 1 1 J11 μ ν) + singlePairH 1 2 J12 μ ν) +
            singlePairH 1 3 J13 μ ν) + singlePairH 2 2 J22 μ ν) +
            singlePairH 2 3 J23 μ ν) + singlePairH 3 3 J33 μ ν)
          (fun μ ν α => ((((((((singlePairD1 0 0 J00 μ ν α + singlePairD1 0 1 J01 μ ν α) +
            singlePairD1 0 2 J02 μ ν α) + singlePairD1 0 3 J03 μ ν α) +
            singlePairD1 1 1 J11 μ ν α) + singlePairD1 1 2 J12 μ ν α) +
            singlePairD1 1 3 J13 μ ν α) + singlePairD1 2 2 J22 μ ν α) +
            singlePairD1 2 3 J23 μ ν α) + singlePairD1 3 3 J33 μ ν α)
          (fun μ ν α β => ((((((((singlePairD2 0 0 J00 μ ν α β + singlePairD2 0 1 J01 μ ν α β) +
            singlePairD2 0 2 J02 μ ν α β) + singlePairD2 0 3 J03 μ ν α β) +
            singlePairD2 1 1 J11 μ ν α β) + singlePairD2 1 2 J12 μ ν α β) +
            singlePairD2 1 3 J13 μ ν α β) + singlePairD2 2 2 J22 μ ν α β) +
            singlePairD2 2 3 J23 μ ν α β) + singlePairD2 3 3 J33 μ ν α β) := by
      rw [← hH_eq, ← hD1_eq, ← hD2_eq]
    _ = 0 := by
      iterate 9 rw [jetRem13_add]
      rw [jetRem13_pair_00 s y1 y2 u J00 hsph (hjE1 0 0) (hjE2_0 0 0) (hjE2_1 0 0) (hjE2_2 0 0) (hjE2_3 0 0),
        jetRem13_pair_01 s y1 y2 u J01 hsph (hjE1 0 1) (hjE2_0 0 1) (hjE2_1 0 1) (hjE2_2 0 1) (hjE2_3 0 1),
        jetRem13_pair_02 s y1 y2 u J02 hsph (hjE1 0 2) (hjE2_0 0 2) (hjE2_1 0 2) (hjE2_2 0 2) (hjE2_3 0 2),
        jetRem13_pair_03 s y1 y2 u J03 hsph (hjE1 0 3) (hjE2_0 0 3) (hjE2_1 0 3) (hjE2_2 0 3) (hjE2_3 0 3),
        jetRem13_pair_11 s y1 y2 u J11 hsph (hjE1 1 1) (hjE2_0 1 1) (hjE2_1 1 1) (hjE2_2 1 1) (hjE2_3 1 1),
        jetRem13_pair_12 s y1 y2 u J12 hsph (hjE1 1 2) (hjE2_0 1 2) (hjE2_1 1 2) (hjE2_2 1 2) (hjE2_3 1 2),
        jetRem13_pair_13 s y1 y2 u J13 hsph (hjE1 1 3) (hjE2_0 1 3) (hjE2_1 1 3) (hjE2_2 1 3) (hjE2_3 1 3),
        jetRem13_pair_22 s y1 y2 u J22 hsph (hjE1 2 2) (hjE2_0 2 2) (hjE2_1 2 2) (hjE2_2 2 2) (hjE2_3 2 2),
        jetRem13_pair_23 s y1 y2 u J23 hsph (hjE1 2 3) (hjE2_0 2 3) (hjE2_1 2 3) (hjE2_2 2 3) (hjE2_3 2 3),
        jetRem13_pair_33 s y1 y2 u J33 hsph (hjE1 3 3) (hjE2_0 3 3) (hjE2_1 3 3) (hjE2_2 3 3) (hjE2_3 3 3)]
      norm_num

theorem jetRem23_eq_zero (s y1 y2 u : ℝ)
    (H : Fin 4 → Fin 4 → ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hHsym : ∀ μ ν, H μ ν = H ν μ)
    (hD1sym : ∀ μ ν α, D1 μ ν α = D1 ν μ α)
    (hD2sym : ∀ μ ν α β, D2 μ ν α β = D2 ν μ α β)
    (hD2comm : ∀ μ ν α β, D2 μ ν α β = D2 μ ν β α)
    (hsph : y1 ^ 2 + y2 ^ 2 + u ^ 2 - 1 = 0)
    (hE1 : ∀ a b : Fin 4, s * D1 a b 0 + y1 * D1 a b 1 + y2 * D1 a b 2 + u * D1 a b 3 = 0)
    (hE2 : ∀ a b c : Fin 4,
      D1 a b c + s * D2 a b c 0 + y1 * D2 a b c 1 + y2 * D2 a b c 2 + u * D2 a b c 3 = 0) :
    jetRem23 s y1 y2 u H D1 D2 = 0 := by
  set J00 := extractScalarJet2 H D1 D2 0 0
  set J01 := extractScalarJet2 H D1 D2 0 1
  set J02 := extractScalarJet2 H D1 D2 0 2
  set J03 := extractScalarJet2 H D1 D2 0 3
  set J11 := extractScalarJet2 H D1 D2 1 1
  set J12 := extractScalarJet2 H D1 D2 1 2
  set J13 := extractScalarJet2 H D1 D2 1 3
  set J22 := extractScalarJet2 H D1 D2 2 2
  set J23 := extractScalarJet2 H D1 D2 2 3
  set J33 := extractScalarJet2 H D1 D2 3 3
  have hH_eq : H = fun μ ν =>
      ((((((((singlePairH 0 0 J00 μ ν + singlePairH 0 1 J01 μ ν) +
        singlePairH 0 2 J02 μ ν) + singlePairH 0 3 J03 μ ν) +
        singlePairH 1 1 J11 μ ν) + singlePairH 1 2 J12 μ ν) +
        singlePairH 1 3 J13 μ ν) + singlePairH 2 2 J22 μ ν) +
        singlePairH 2 3 J23 μ ν) + singlePairH 3 3 J33 μ ν := by
    funext μ ν; exact decompose_H H D1 D2 hHsym μ ν
  have hD1_eq : D1 = fun μ ν α =>
      ((((((((singlePairD1 0 0 J00 μ ν α + singlePairD1 0 1 J01 μ ν α) +
        singlePairD1 0 2 J02 μ ν α) + singlePairD1 0 3 J03 μ ν α) +
        singlePairD1 1 1 J11 μ ν α) + singlePairD1 1 2 J12 μ ν α) +
        singlePairD1 1 3 J13 μ ν α) + singlePairD1 2 2 J22 μ ν α) +
        singlePairD1 2 3 J23 μ ν α) + singlePairD1 3 3 J33 μ ν α := by
    funext μ ν α; exact decompose_D1 H D1 D2 hD1sym μ ν α
  have hD2_eq : D2 = fun μ ν α β =>
      ((((((((singlePairD2 0 0 J00 μ ν α β + singlePairD2 0 1 J01 μ ν α β) +
        singlePairD2 0 2 J02 μ ν α β) + singlePairD2 0 3 J03 μ ν α β) +
        singlePairD2 1 1 J11 μ ν α β) + singlePairD2 1 2 J12 μ ν α β) +
        singlePairD2 1 3 J13 μ ν α β) + singlePairD2 2 2 J22 μ ν α β) +
        singlePairD2 2 3 J23 μ ν α β) + singlePairD2 3 3 J33 μ ν α β := by
    funext μ ν α β; exact decompose_D2 H D1 D2 hD2sym hD2comm μ ν α β
  have hjE1 : ∀ a b : Fin 4,
      let J := extractScalarJet2 H D1 D2 a b
      s * J.g0 + y1 * J.g1 + y2 * J.g2 + u * J.g3 = 0 := fun a b => hE1 a b
  have hjE2_0 : ∀ a b : Fin 4,
      let J := extractScalarJet2 H D1 D2 a b
      J.g0 + s * J.H00 + y1 * J.H01 + y2 * J.H02 + u * J.H03 = 0 := fun a b => hE2 a b 0
  have hjE2_1 : ∀ a b : Fin 4,
      let J := extractScalarJet2 H D1 D2 a b
      J.g1 + s * J.H01 + y1 * J.H11 + y2 * J.H12 + u * J.H13 = 0 := fun a b => by
    dsimp [extractScalarJet2]; rw [hD2comm a b 0 1]; exact hE2 a b 1
  have hjE2_2 : ∀ a b : Fin 4,
      let J := extractScalarJet2 H D1 D2 a b
      J.g2 + s * J.H02 + y1 * J.H12 + y2 * J.H22 + u * J.H23 = 0 := fun a b => by
    dsimp [extractScalarJet2]; rw [hD2comm a b 0 2, hD2comm a b 1 2]; exact hE2 a b 2
  have hjE2_3 : ∀ a b : Fin 4,
      let J := extractScalarJet2 H D1 D2 a b
      J.g3 + s * J.H03 + y1 * J.H13 + y2 * J.H23 + u * J.H33 = 0 := fun a b => by
    dsimp [extractScalarJet2]; rw [hD2comm a b 0 3, hD2comm a b 1 3, hD2comm a b 2 3]; exact hE2 a b 3
  calc
    jetRem23 s y1 y2 u H D1 D2 =
        jetRem23 s y1 y2 u
          (fun μ ν => ((((((((singlePairH 0 0 J00 μ ν + singlePairH 0 1 J01 μ ν) +
            singlePairH 0 2 J02 μ ν) + singlePairH 0 3 J03 μ ν) +
            singlePairH 1 1 J11 μ ν) + singlePairH 1 2 J12 μ ν) +
            singlePairH 1 3 J13 μ ν) + singlePairH 2 2 J22 μ ν) +
            singlePairH 2 3 J23 μ ν) + singlePairH 3 3 J33 μ ν)
          (fun μ ν α => ((((((((singlePairD1 0 0 J00 μ ν α + singlePairD1 0 1 J01 μ ν α) +
            singlePairD1 0 2 J02 μ ν α) + singlePairD1 0 3 J03 μ ν α) +
            singlePairD1 1 1 J11 μ ν α) + singlePairD1 1 2 J12 μ ν α) +
            singlePairD1 1 3 J13 μ ν α) + singlePairD1 2 2 J22 μ ν α) +
            singlePairD1 2 3 J23 μ ν α) + singlePairD1 3 3 J33 μ ν α)
          (fun μ ν α β => ((((((((singlePairD2 0 0 J00 μ ν α β + singlePairD2 0 1 J01 μ ν α β) +
            singlePairD2 0 2 J02 μ ν α β) + singlePairD2 0 3 J03 μ ν α β) +
            singlePairD2 1 1 J11 μ ν α β) + singlePairD2 1 2 J12 μ ν α β) +
            singlePairD2 1 3 J13 μ ν α β) + singlePairD2 2 2 J22 μ ν α β) +
            singlePairD2 2 3 J23 μ ν α β) + singlePairD2 3 3 J33 μ ν α β) := by
      rw [← hH_eq, ← hD1_eq, ← hD2_eq]
    _ = 0 := by
      iterate 9 rw [jetRem23_add]
      rw [jetRem23_pair_00 s y1 y2 u J00 hsph (hjE1 0 0) (hjE2_0 0 0) (hjE2_1 0 0) (hjE2_2 0 0) (hjE2_3 0 0),
        jetRem23_pair_01 s y1 y2 u J01 hsph (hjE1 0 1) (hjE2_0 0 1) (hjE2_1 0 1) (hjE2_2 0 1) (hjE2_3 0 1),
        jetRem23_pair_02 s y1 y2 u J02 hsph (hjE1 0 2) (hjE2_0 0 2) (hjE2_1 0 2) (hjE2_2 0 2) (hjE2_3 0 2),
        jetRem23_pair_03 s y1 y2 u J03 hsph (hjE1 0 3) (hjE2_0 0 3) (hjE2_1 0 3) (hjE2_2 0 3) (hjE2_3 0 3),
        jetRem23_pair_11 s y1 y2 u J11 hsph (hjE1 1 1) (hjE2_0 1 1) (hjE2_1 1 1) (hjE2_2 1 1) (hjE2_3 1 1),
        jetRem23_pair_12 s y1 y2 u J12 hsph (hjE1 1 2) (hjE2_0 1 2) (hjE2_1 1 2) (hjE2_2 1 2) (hjE2_3 1 2),
        jetRem23_pair_13 s y1 y2 u J13 hsph (hjE1 1 3) (hjE2_0 1 3) (hjE2_1 1 3) (hjE2_2 1 3) (hjE2_3 1 3),
        jetRem23_pair_22 s y1 y2 u J22 hsph (hjE1 2 2) (hjE2_0 2 2) (hjE2_1 2 2) (hjE2_2 2 2) (hjE2_3 2 2),
        jetRem23_pair_23 s y1 y2 u J23 hsph (hjE1 2 3) (hjE2_0 2 3) (hjE2_1 2 3) (hjE2_2 2 3) (hjE2_3 2 3),
        jetRem23_pair_33 s y1 y2 u J33 hsph (hjE1 3 3) (hjE2_0 3 3) (hjE2_1 3 3) (hjE2_2 3 3) (hjE2_3 3 3)]
      norm_num


/-! ## Part 3: Domain-Intrinsic `ConeJet1` Pullbacks, `(u, φ)`-Divergence Integration, and 4D `Λ_IBP` Annihilation -/

theorem eqOn_Icc_of_eqOn_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (heq : Set.EqOn f g (Set.Ioo a b)) :
    Set.EqOn f g (Set.Icc a b) := by
  have hcl : Set.Icc a b ⊆ closure (Set.Ioo a b) := by
    rw [closure_Ioo (ne_of_lt hab)]
  intro x hx
  have hmem : x ∈ closure (Set.Ioo a b) := hcl hx
  rw [mem_closure_iff_nhdsWithin_neBot] at hmem
  have h1 : Tendsto f (nhdsWithin x (Set.Ioo a b)) (nhds (f x)) :=
    (hf x hx).mono Set.Ioo_subset_Icc_self
  have h2 : Tendsto g (nhdsWithin x (Set.Ioo a b)) (nhds (g x)) :=
    (hg x hx).mono Set.Ioo_subset_Icc_self
  have hfeq : f =ᶠ[nhdsWithin x (Set.Ioo a b)] g :=
    eventually_nhdsWithin_of_forall fun y hy => heq hy
  exact tendsto_nhds_unique (h1.congr' hfeq) h2

theorem swap_intervalIntegral_of_continuousOn {f : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  have hu : Set.uIoc a b ×ˢ Set.uIoc c d ⊆ Set.Icc a b ×ˢ Set.Icc c d := by
    rw [Set.uIoc_of_le hab, Set.uIoc_of_le hcd]
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hint : IntegrableOn (Function.uncurry f) (Set.uIoc a b ×ˢ Set.uIoc c d) :=
    (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hu
  exact intervalIntegral_intervalIntegral_swap hint

theorem intervalIntegrable_of_continuousOn_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) :
    IntervalIntegrable f volume a b := by
  refine (hf.mono ?_).intervalIntegrable
  rw [Set.uIcc_of_le hab]

theorem continuousOn_div_real {X : Type*} [TopologicalSpace X]
    {S : Set X} {f g : X → ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) (h0 : ∀ x ∈ S, g x ≠ 0) :
    ContinuousOn (fun x => f x / g x) S :=
  hf.div hg h0

theorem continuousOn_fst_slice {f : ℝ × ℝ → ℝ} {S T : Set ℝ} {y : ℝ}
    (hy : y ∈ T) (hf : ContinuousOn f (S ×ˢ T)) :
    ContinuousOn (fun x => f (x, y)) S :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx => ⟨hx, hy⟩

theorem continuousOn_snd_slice {f : ℝ × ℝ → ℝ} {S T : Set ℝ} {x : ℝ}
    (hx : x ∈ S) (hf : ContinuousOn f (S ×ˢ T)) :
    ContinuousOn (fun y => f (x, y)) T :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy => ⟨hx, hy⟩

theorem continuousOn_parametric_intervalIntegral {X : Type*} [TopologicalSpace X]
    {S : Set X} {f : X → ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hf : ContinuousOn (fun p : X × ℝ => f p.1 p.2) (S ×ˢ Set.Icc c d)) :
    ContinuousOn (fun x => ∫ y in c..d, f x y) S := by
  let g : S → ℝ → ℝ := fun x y => f x.1 (Set.projIcc c d hcd y)
  have hg_cont : Continuous (Function.uncurry g) := by
    have hmap : Continuous (fun p : S × ℝ =>
        ((p.1.1, (Set.projIcc c d hcd p.2 : ℝ)) : X × ℝ)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
    refine hf.comp_continuous hmap fun p => ⟨p.1.2, (Set.projIcc c d hcd p.2).2⟩
  have hparam : Continuous (fun x : S => ∫ y in c..d, g x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_cont c d
  rw [continuousOn_iff_continuous_domRestrict]
  refine hparam.congr fun x => ?_
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [Set.uIcc_of_le hcd] at hy
  dsimp [g]
  rw [Set.projIcc_of_mem hcd hy]

theorem tendsto_endpoints_sub_of_continuousOn {G : ℝ → ℝ}
    (hG : ContinuousOn G (Set.Icc (-1 : ℝ) 1)) :
    Tendsto (fun δ : ℝ => G (1 - δ) - G (-1 + δ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (G 1 - G (-1))) := by
  have ht1 : Tendsto (fun δ : ℝ => (1 : ℝ) - δ) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 1 (Set.Icc (-1 : ℝ) 1)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun δ : ℝ => (1 : ℝ) - δ) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with δ h0 h1
      have h0' : 0 < δ := h0
      have h1' : δ < 1 := h1
      exact ⟨by linarith, by linarith⟩
  have ht2 : Tendsto (fun δ : ℝ => (-1 : ℝ) + δ) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin (-1) (Set.Icc (-1 : ℝ) 1)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun δ : ℝ => (-1 : ℝ) + δ) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with δ h0 h1
      have h0' : 0 < δ := h0
      have h1' : δ < 1 := h1
      exact ⟨by linarith, by linarith⟩
  have hp1 : Tendsto (fun δ : ℝ => G (1 - δ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (G 1)) :=
    ((hG 1 ⟨by norm_num, le_rfl⟩).tendsto).comp ht1
  have hp2 : Tendsto (fun δ : ℝ => G (-1 + δ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (G (-1))) :=
    ((hG (-1) ⟨le_rfl, by norm_num⟩).tendsto).comp ht2
  exact hp1.sub hp2

theorem tendsto_subintervalIntegral_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    Tendsto (fun δ : ℝ => ∫ u in (-1 + δ)..(1 - δ), f u)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ u in (-1 : ℝ)..1, f u)) := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hu : Set.uIcc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := Set.uIcc_of_le hle
  have hint_all : IntegrableOn f (Set.uIcc (-1 : ℝ) 1) := by
    rw [hu]; exact hf.integrableOn_compact isCompact_Icc
  have hprim : ContinuousOn (fun x => ∫ t in (-1 : ℝ)..x, f t) (Set.Icc (-1 : ℝ) 1) := by
    rw [← hu]; exact intervalIntegral.continuousOn_primitive_interval hint_all
  have hint_sub : ∀ {p q : ℝ}, p ∈ Set.Icc (-1 : ℝ) 1 → q ∈ Set.Icc (-1 : ℝ) 1 →
      IntervalIntegrable f volume p q := by
    intro p q hp hq
    refine (hf.mono ?_).intervalIntegrable
    rw [Set.uIcc_eq_union]
    exact Set.union_subset (Set.Icc_subset_Icc hp.1 hq.2) (Set.Icc_subset_Icc hq.1 hp.2)
  have heq : (fun δ : ℝ => ∫ u in (-1 + δ)..(1 - δ), f u) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun δ : ℝ => (∫ t in (-1 : ℝ)..(1 - δ), f t) - (∫ t in (-1 : ℝ)..(-1 + δ), f t) := by
    filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with δ h0 h1
    have h0' : 0 < δ := h0
    have h1' : δ < 1 := h1
    have hm1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have hm2 : (-1 + δ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hm3 : (1 - δ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub hm1 hm2) (hint_sub hm2 hm3)
    linarith
  have hsub := tendsto_endpoints_sub_of_continuousOn hprim
  rw [intervalIntegral.integral_same, sub_zero] at hsub
  exact hsub.congr' heq.symm

/-! ### Cube Continuity (`[-1, 1] × [-1, 1] × [0, 2π]`) and Spherical Averaging -/

def ContOnCube (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : (ℝ × ℝ) × ℝ => F p.1.1 p.1.2 p.2)
    ((Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ Set.Icc 0 (2 * Real.pi))

def sphereAvg (F : ℝ → ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..1, azimuthalAvg (fun φ => F s u φ)

theorem ContOnCube.const (c : ℝ) : ContOnCube (fun _ _ _ => c) :=
  continuousOn_const

theorem ContOnCube.s : ContOnCube (fun s _ _ => s) :=
  (continuous_fst.comp continuous_fst).continuousOn

theorem ContOnCube.u : ContOnCube (fun _ u _ => u) :=
  (continuous_snd.comp continuous_fst).continuousOn

theorem ContOnCube.embed {K : Spacetime4 → ℝ}
    (hK : ContinuousOn K SelfSimilarDoubleCone) :
    ContOnCube (fun s u φ => K (unitRadiusEmbed s u φ)) := by
  have hemb : Continuous (fun p : (ℝ × ℝ) × ℝ => unitRadiusEmbed p.1.1 p.1.2 p.2) :=
    continuous_unitRadiusEmbed.comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  refine hK.comp hemb.continuousOn ?_
  intro p hp
  exact unitRadiusEmbed_mem_selfSimilarDoubleCone hp.1.1 hp.1.2 p.2

theorem ContOnCube.y1 : ContOnCube (fun s u φ => unitRadiusEmbed s u φ 1) :=
  ContOnCube.embed (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).continuous.continuousOn

theorem ContOnCube.y2 : ContOnCube (fun s u φ => unitRadiusEmbed s u φ 2) :=
  ContOnCube.embed (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).continuous.continuousOn

theorem ContOnCube.add {F G : ℝ → ℝ → ℝ → ℝ}
    (hF : ContOnCube F) (hG : ContOnCube G) :
    ContOnCube (fun s u φ => F s u φ + G s u φ) :=
  ContinuousOn.add hF hG

theorem ContOnCube.sub {F G : ℝ → ℝ → ℝ → ℝ}
    (hF : ContOnCube F) (hG : ContOnCube G) :
    ContOnCube (fun s u φ => F s u φ - G s u φ) :=
  ContinuousOn.sub hF hG

theorem ContOnCube.neg {F : ℝ → ℝ → ℝ → ℝ} (hF : ContOnCube F) :
    ContOnCube (fun s u φ => -F s u φ) :=
  ContinuousOn.neg hF

theorem ContOnCube.mul {F G : ℝ → ℝ → ℝ → ℝ}
    (hF : ContOnCube F) (hG : ContOnCube G) :
    ContOnCube (fun s u φ => F s u φ * G s u φ) :=
  ContinuousOn.mul hF hG

theorem ContOnCube.pow {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContOnCube F) (n : ℕ) :
    ContOnCube (fun s u φ => F s u φ ^ n) :=
  ContinuousOn.pow hF n

theorem ContOnCube.continuousOn_azimuthalAvg {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContOnCube F) :
    ContinuousOn (fun p : ℝ × ℝ => azimuthalAvg (fun φ => F p.1 p.2 φ))
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
  unfold azimuthalAvg
  exact continuousOn_const.mul
    (continuousOn_parametric_intervalIntegral (by positivity) hF)

theorem ContOnCube.continuousOn_sphereAvg {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContOnCube F) :
    ContinuousOn (sphereAvg F) (Set.Icc (-1 : ℝ) 1) :=
  continuousOn_parametric_intervalIntegral (by norm_num) hF.continuousOn_azimuthalAvg

theorem ContOnCube.continuousOn_u_phi {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContOnCube F) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    ContinuousOn (fun q : ℝ × ℝ => F s q.1 q.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc 0 (2 * Real.pi)) := by
  have hm : Continuous (fun q : ℝ × ℝ => (((s, q.1), q.2) : (ℝ × ℝ) × ℝ)) :=
    (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  exact hF.comp hm.continuousOn fun q hq => ⟨⟨hs, hq.1⟩, hq.2⟩

theorem ContOnCube.continuousOn_phi {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContOnCube F) {s u : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    ContinuousOn (fun φ : ℝ => F s u φ) (Set.Icc 0 (2 * Real.pi)) := by
  have hm : Continuous (fun φ : ℝ => (((s, u), φ) : (ℝ × ℝ) × ℝ)) :=
    continuous_const.prodMk continuous_id
  exact hF.comp hm.continuousOn fun φ hφ => ⟨⟨hs, hu⟩, hφ⟩

theorem ContOnCube.continuousOn_s_phi {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContOnCube F) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    ContinuousOn (fun q : ℝ × ℝ => F q.1 u q.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc 0 (2 * Real.pi)) := by
  have hm : Continuous (fun q : ℝ × ℝ => (((q.1, u), q.2) : (ℝ × ℝ) × ℝ)) :=
    (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  exact hF.comp hm.continuousOn fun q hq => ⟨⟨hq.1, hu⟩, hq.2⟩

theorem ContOnCube.continuousOn_s {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContOnCube F) {u φ : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hφ : φ ∈ Set.Icc 0 (2 * Real.pi)) :
    ContinuousOn (fun s : ℝ => F s u φ) (Set.Icc (-1 : ℝ) 1) := by
  have hm : Continuous (fun s : ℝ => (((s, u), φ) : (ℝ × ℝ) × ℝ)) :=
    (continuous_id.prodMk continuous_const).prodMk continuous_const
  exact hF.comp hm.continuousOn fun s hs => ⟨⟨hs, hu⟩, hφ⟩

theorem sphereAvg_s_mul (w : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ) (s : ℝ) :
    sphereAvg (fun t u φ => w t * F t u φ) s = w s * sphereAvg F s := by
  unfold sphereAvg azimuthalAvg
  have h1 : ∀ u : ℝ,
      (1 / (2 * Real.pi)) * (∫ φ in (0 : ℝ)..(2 * Real.pi), w s * F s u φ) =
        w s * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), F s u φ) := by
    intro u
    rw [intervalIntegral.integral_const_mul]
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul]

theorem ContOnCube.sphereAvg_add {F G : ℝ → ℝ → ℝ → ℝ}
    (hF : ContOnCube F) (hG : ContOnCube G) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    sphereAvg (fun t u φ => F t u φ + G t u φ) s = sphereAvg F s + sphereAvg G s := by
  have hle_phi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hle_u : (-1 : ℝ) ≤ 1 := by norm_num
  have hphi_eq : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      azimuthalAvg (fun φ => F s u φ + G s u φ) =
        azimuthalAvg (fun φ => F s u φ) + azimuthalAvg (fun φ => G s u φ) := by
    intro u hu
    rw [Set.uIcc_of_le hle_u] at hu
    have hiF : IntervalIntegrable (fun φ => F s u φ) volume 0 (2 * Real.pi) :=
      intervalIntegrable_of_continuousOn_Icc hle_phi (hF.continuousOn_phi hs hu)
    have hiG : IntervalIntegrable (fun φ => G s u φ) volume 0 (2 * Real.pi) :=
      intervalIntegrable_of_continuousOn_Icc hle_phi (hG.continuousOn_phi hs hu)
    unfold azimuthalAvg
    rw [intervalIntegral.integral_add hiF hiG]
    ring
  unfold sphereAvg
  rw [intervalIntegral.integral_congr hphi_eq]
  have huF : ContinuousOn (fun u => azimuthalAvg (fun φ => F s u φ)) (Set.Icc (-1 : ℝ) 1) :=
    hF.continuousOn_azimuthalAvg.comp (continuous_const.prodMk continuous_id).continuousOn
      fun u hu => ⟨hs, hu⟩
  have huG : ContinuousOn (fun u => azimuthalAvg (fun φ => G s u φ)) (Set.Icc (-1 : ℝ) 1) :=
    hG.continuousOn_azimuthalAvg.comp (continuous_const.prodMk continuous_id).continuousOn
      fun u hu => ⟨hs, hu⟩
  exact intervalIntegral.integral_add
    (intervalIntegrable_of_continuousOn_Icc hle_u huF)
    (intervalIntegrable_of_continuousOn_Icc hle_u huG)

theorem ContOnCube.sphereAvg_sub {F G : ℝ → ℝ → ℝ → ℝ}
    (hF : ContOnCube F) (hG : ContOnCube G) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    sphereAvg (fun t u φ => F t u φ - G t u φ) s = sphereAvg F s - sphereAvg G s := by
  have hsub : (fun t u φ => F t u φ - G t u φ) = fun t u φ => F t u φ + (-1 : ℝ) * G t u φ := by
    funext t u φ; ring
  rw [hsub, hF.sphereAvg_add ((ContOnCube.const (-1)).mul hG) hs,
    sphereAvg_s_mul (fun _ => (-1 : ℝ)) G s]
  ring

theorem ContOnCube.fix_s {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContOnCube F) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (-1 : ℝ) 1) :
    ContOnCube (fun _ u φ => F s₀ u φ) :=
  hF.comp
    ((continuous_const.prodMk (continuous_snd.comp continuous_fst)).prodMk
      continuous_snd).continuousOn
    fun _ hp => ⟨⟨hs₀, hp.1.2⟩, hp.2⟩

theorem ContOnCube.integral_s {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContOnCube F) :
    ContOnCube (fun _ u φ => ∫ s in (-1 : ℝ)..1, F s u φ) :=
  continuousOn_parametric_intervalIntegral (by norm_num)
    (hF.comp
      ((continuous_snd.prodMk
        (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
        (continuous_snd.comp continuous_fst)).continuousOn
      fun _ hq => ⟨⟨hq.2, hq.1.1.2⟩, hq.1.2⟩)

theorem ContOnCube.integral_sphereAvg_swap {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContOnCube F) :
    (∫ s in (-1 : ℝ)..1, sphereAvg F s) =
      ∫ u in (-1 : ℝ)..1, azimuthalAvg (fun φ => ∫ s in (-1 : ℝ)..1, F s u φ) := by
  have hle_u : (-1 : ℝ) ≤ 1 := by norm_num
  have hle_phi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  unfold sphereAvg
  rw [swap_intervalIntegral_of_continuousOn hle_u hle_u hF.continuousOn_azimuthalAvg]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le hle_u] at hu
  unfold azimuthalAvg
  rw [intervalIntegral.integral_const_mul]
  congr 1
  exact swap_intervalIntegral_of_continuousOn hle_u hle_phi (hF.continuousOn_s_phi hu)

/-! ### Domain-Intrinsic 2nd-Jet Extraction and `ConeJet1` Automatic Differentiation -/

def jetHWithin (h : Spacetime4 → MetricTensor4) (x : Spacetime4) (μ ν : Fin 4) : ℝ :=
  h x μ ν

def jetD1Within (h : Spacetime4 → MetricTensor4) (x : Spacetime4) (μ ν α : Fin 4) : ℝ :=
  partialDerivWithin SelfSimilarDoubleCone (fun y => h y μ ν) α x

def jetD2Within (h : Spacetime4 → MetricTensor4) (x : Spacetime4) (μ ν α β : Fin 4) : ℝ :=
  partialDerivWithin SelfSimilarDoubleCone
    (fun z => partialDerivWithin SelfSimilarDoubleCone (fun y => h y μ ν) α z) β x

theorem jetHWithin_symm {h : Spacetime4 → MetricTensor4}
    (hsym : ∀ x ∈ SelfSimilarDoubleCone, (h x).IsSymm)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) (μ ν : Fin 4) :
    jetHWithin h x μ ν = jetHWithin h x ν μ := by
  have h1 := congr_fun (congr_fun (hsym x hx) ν) μ
  simpa [jetHWithin, Matrix.transpose_apply] using h1

theorem jetD1Within_symm_on_interior {h : Spacetime4 → MetricTensor4}
    (hsym : ∀ x ∈ SelfSimilarDoubleCone, (h x).IsSymm)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) (μ ν α : Fin 4) :
    jetD1Within h x μ ν α = jetD1Within h x ν μ α := by
  unfold jetD1Within
  rw [partialDerivWithin_eq_partialDeriv_on_interior _ α hx,
    partialDerivWithin_eq_partialDeriv_on_interior _ α hx]
  have heq : (fun y => h y μ ν) =ᶠ[nhds x] fun y => h y ν μ := by
    filter_upwards [isOpen_selfSimilarDoubleConeInterior.mem_nhds hx] with y hy
    exact jetHWithin_symm hsym (selfSimilarDoubleConeInterior_subset hy) μ ν
  rw [partialDeriv, partialDeriv, heq.fderiv_eq]

theorem jetD2Within_symm_on_interior {h : Spacetime4 → MetricTensor4}
    (hsym : ∀ x ∈ SelfSimilarDoubleCone, (h x).IsSymm)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) (μ ν α β : Fin 4) :
    jetD2Within h x μ ν α β = jetD2Within h x ν μ α β := by
  unfold jetD2Within
  rw [partialDerivWithin_second_eq_on_interior _ α β hx,
    partialDerivWithin_second_eq_on_interior _ α β hx]
  have heq : (fun z => partialDeriv (fun y => h y μ ν) α z) =ᶠ[nhds x]
      fun z => partialDeriv (fun y => h y ν μ) α z := by
    filter_upwards [isOpen_selfSimilarDoubleConeInterior.mem_nhds hx] with z hz
    have h1 : (fun y => h y μ ν) =ᶠ[nhds z] fun y => h y ν μ := by
      filter_upwards [isOpen_selfSimilarDoubleConeInterior.mem_nhds hz] with y hy
      exact jetHWithin_symm hsym (selfSimilarDoubleConeInterior_subset hy) μ ν
    rw [partialDeriv, partialDeriv, h1.fderiv_eq]
  rw [partialDeriv, partialDeriv, heq.fderiv_eq]

theorem jetD2Within_comm_on_interior {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) (μ ν α β : Fin 4) :
    jetD2Within h x μ ν α β = jetD2Within h x μ ν β α := by
  unfold jetD2Within
  rw [partialDerivWithin_second_eq_on_interior _ α β hx,
    partialDerivWithin_second_eq_on_interior _ β α hx]
  exact partialDeriv_comm_of_contDiffAt
    ((hC2 μ ν).contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hx)) α β

theorem linearizedRicciWithin_eq_linRicJet_on_interior
    {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) (α β : Fin 4) :
    linearizedRicciWithin SelfSimilarDoubleCone h x α β = linRicJet (jetD2Within h x) α β := by
  rw [linearizedRicciWithin_eq_linearizedRicci_on_interior h hx]
  have hd1_diff : ∀ μ ν ρ : Fin 4,
      DifferentiableAt ℝ (fun y => partialDeriv (fun z => h z μ ν) ρ y) x := by
    intro μ ν ρ
    have hF : ContDiffAt ℝ 2 (fun z => h z μ ν) x :=
      (hC2 μ ν).contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hx)
    let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single ρ (1 : ℝ))
    exact L.differentiableAt.comp x
      ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hchr : ∀ γ σ τ ρ : Fin 4,
      partialDeriv (fun y => linearizedChristoffel h y γ σ τ) ρ x =
        linChrDerivJet (jetD2Within h x) γ σ τ ρ := by
    intro γ σ τ ρ
    have hfun : (fun y => linearizedChristoffel h y γ σ τ) =
        fun y => ((1 / 2 : ℝ) * fin4Select (-1 : ℝ) 1 1 1 γ) *
          ((partialDeriv (fun z => h z γ τ) σ y + partialDeriv (fun z => h z γ σ) τ y) -
            partialDeriv (fun z => h z σ τ) γ y) := by
      funext y
      unfold linearizedChristoffel
      rw [Fin.sum_univ_four]
      fin_cases γ <;> (simp [minkowskiMetric]; try ring)
    rw [hfun,
      partialDeriv_const_mul _ (((hd1_diff γ τ σ).fun_add (hd1_diff γ σ τ)).fun_sub (hd1_diff σ τ γ)),
      partialDeriv_sub ((hd1_diff γ τ σ).fun_add (hd1_diff γ σ τ)) (hd1_diff σ τ γ),
      partialDeriv_add (hd1_diff γ τ σ) (hd1_diff γ σ τ)]
    unfold linChrDerivJet jetD2Within
    rw [partialDerivWithin_second_eq_on_interior _ σ ρ hx,
      partialDerivWithin_second_eq_on_interior _ τ ρ hx,
      partialDerivWithin_second_eq_on_interior _ γ ρ hx]
  simp only [linearizedRicci, Matrix.of_apply, linRicJet]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [hchr γ α β γ, hchr γ α γ β]

/-- Domain-intrinsic first-order jet bundle on `SelfSimilarDoubleCone` whose `.val` and `.d α` are
continuous on the closed double cone and represent the exact value and 4D gradient on the open
interior `SelfSimilarDoubleConeInterior`. -/
structure ConeJet1 (h : Spacetime4 → MetricTensor4) where
  pj : Spacetime4 → PolyJet1
  contOn : ContinuousOn (fun x => (pj x).val) SelfSimilarDoubleCone
  contOn_d : ∀ α : Fin 4, ContinuousOn (fun x => (pj x).d α) SelfSimilarDoubleCone
  diffAt : ∀ x ∈ SelfSimilarDoubleConeInterior,
    DifferentiableAt ℝ (fun y => (pj y).val) x
  pd_eq : ∀ x ∈ SelfSimilarDoubleConeInterior, ∀ α : Fin 4,
    partialDeriv (fun y => (pj y).val) α x = (pj x).d α

namespace ConeJet1

def const (h : Spacetime4 → MetricTensor4) (c : ℝ) : ConeJet1 h where
  pj := fun _ => PolyJet1.const c
  contOn := continuousOn_const
  contOn_d := fun _ => continuousOn_const
  diffAt := fun _ _ => differentiableAt_const c
  pd_eq := fun x _ α => partialDeriv_const c α x

def var0 (h : Spacetime4 → MetricTensor4) : ConeJet1 h where
  pj := fun x => PolyJet1.var0 (x 0)
  contOn := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).continuous.continuousOn
  contOn_d := fun _ => continuousOn_const
  diffAt := fun x _ => differentiableAt_coord 0 x
  pd_eq := fun x _ α => by dsimp [PolyJet1.var0]; rw [partialDeriv_coord]; fin_cases α <;> rfl

def var1 (h : Spacetime4 → MetricTensor4) : ConeJet1 h where
  pj := fun x => PolyJet1.var1 (x 1)
  contOn := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).continuous.continuousOn
  contOn_d := fun _ => continuousOn_const
  diffAt := fun x _ => differentiableAt_coord 1 x
  pd_eq := fun x _ α => by dsimp [PolyJet1.var1]; rw [partialDeriv_coord]; fin_cases α <;> rfl

def var2 (h : Spacetime4 → MetricTensor4) : ConeJet1 h where
  pj := fun x => PolyJet1.var2 (x 2)
  contOn := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).continuous.continuousOn
  contOn_d := fun _ => continuousOn_const
  diffAt := fun x _ => differentiableAt_coord 2 x
  pd_eq := fun x _ α => by dsimp [PolyJet1.var2]; rw [partialDeriv_coord]; fin_cases α <;> rfl

def var3 (h : Spacetime4 → MetricTensor4) : ConeJet1 h where
  pj := fun x => PolyJet1.var3 (x 3)
  contOn := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).continuous.continuousOn
  contOn_d := fun _ => continuousOn_const
  diffAt := fun x _ => differentiableAt_coord 3 x
  pd_eq := fun x _ α => by dsimp [PolyJet1.var3]; rw [partialDeriv_coord]; fin_cases α <;> rfl

def entryH {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone)
    (μ ν : Fin 4) : ConeJet1 h where
  pj := fun x => PolyJet1.entryH (jetHWithin h x) (jetD1Within h x) μ ν
  contOn := (hC2 μ ν).continuousOn
  contOn_d := fun α => continuousOn_partialDerivWithin_of_contDiffOn (hC2 μ ν) (by norm_num) α
  diffAt := fun x hx =>
    ((hC2 μ ν).contDiffAt
      (selfSimilarDoubleCone_mem_nhds_of_interior hx)).differentiableAt (by norm_num)
  pd_eq := fun x hx α =>
    (partialDerivWithin_eq_partialDeriv_on_interior (fun y => h y μ ν) α hx).symm

def entryD1 {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone)
    (μ ν β : Fin 4) : ConeJet1 h where
  pj := fun x => PolyJet1.entryD1 (jetD1Within h x) (jetD2Within h x) μ ν β
  contOn := continuousOn_partialDerivWithin_of_contDiffOn (hC2 μ ν) (by norm_num) β
  contOn_d := fun α => continuousOn_partialDerivWithin_second_of_contDiffOn (hC2 μ ν) β α
  diffAt := fun x hx => by
    have hF : ContDiffAt ℝ 2 (fun z => h z μ ν) x :=
      (hC2 μ ν).contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hx)
    let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single β (1 : ℝ))
    have hdiff : DifferentiableAt ℝ (fun y => partialDeriv (fun z => h z μ ν) β y) x :=
      L.differentiableAt.comp x
        ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    have heq : (fun y => jetD1Within h y μ ν β) =ᶠ[nhds x]
        fun y => partialDeriv (fun z => h z μ ν) β y := by
      filter_upwards [isOpen_selfSimilarDoubleConeInterior.mem_nhds hx] with y hy
      exact partialDerivWithin_eq_partialDeriv_on_interior (fun z => h z μ ν) β hy
    exact (hdiff.hasFDerivAt.congr_of_eventuallyEq heq).differentiableAt
  pd_eq := fun x hx α => by
    dsimp [PolyJet1.entryD1, jetD1Within, jetD2Within]
    exact (partialDerivWithin_eq_partialDeriv_on_interior _ α hx).symm

def add {h : Spacetime4 → MetricTensor4} (A B : ConeJet1 h) : ConeJet1 h where
  pj := fun x => (A.pj x).add (B.pj x)
  contOn := A.contOn.add B.contOn
  contOn_d := fun α => (A.contOn_d α).add (B.contOn_d α)
  diffAt := fun x hx => (A.diffAt x hx).fun_add (B.diffAt x hx)
  pd_eq := fun x hx α => by
    dsimp [PolyJet1.add]
    rw [partialDeriv_add (A.diffAt x hx) (B.diffAt x hx) α, A.pd_eq x hx α, B.pd_eq x hx α]

def sub {h : Spacetime4 → MetricTensor4} (A B : ConeJet1 h) : ConeJet1 h where
  pj := fun x => (A.pj x).sub (B.pj x)
  contOn := A.contOn.sub B.contOn
  contOn_d := fun α => (A.contOn_d α).sub (B.contOn_d α)
  diffAt := fun x hx => (A.diffAt x hx).fun_sub (B.diffAt x hx)
  pd_eq := fun x hx α => by
    dsimp [PolyJet1.sub]
    rw [partialDeriv_sub (A.diffAt x hx) (B.diffAt x hx) α, A.pd_eq x hx α, B.pd_eq x hx α]

def neg {h : Spacetime4 → MetricTensor4} (A : ConeJet1 h) : ConeJet1 h where
  pj := fun x => (A.pj x).neg
  contOn := A.contOn.neg
  contOn_d := fun α => (A.contOn_d α).neg
  diffAt := fun x hx => (A.diffAt x hx).fun_neg
  pd_eq := fun x hx α => by
    dsimp [PolyJet1.neg]
    rw [partialDeriv_neg, A.pd_eq x hx α]

def smul {h : Spacetime4 → MetricTensor4} (c : ℝ) (A : ConeJet1 h) : ConeJet1 h where
  pj := fun x => (A.pj x).smul c
  contOn := continuousOn_const.mul A.contOn
  contOn_d := fun α => continuousOn_const.mul (A.contOn_d α)
  diffAt := fun x hx => (differentiableAt_const c).fun_mul (A.diffAt x hx)
  pd_eq := fun x hx α => by
    dsimp [PolyJet1.smul]
    rw [partialDeriv_const_mul c (A.diffAt x hx) α, A.pd_eq x hx α]

def mul {h : Spacetime4 → MetricTensor4} (A B : ConeJet1 h) : ConeJet1 h where
  pj := fun x => (A.pj x).mul (B.pj x)
  contOn := A.contOn.mul B.contOn
  contOn_d := fun α => ((A.contOn_d α).mul B.contOn).add (A.contOn.mul (B.contOn_d α))
  diffAt := fun x hx => (A.diffAt x hx).fun_mul (B.diffAt x hx)
  pd_eq := fun x hx α => by
    dsimp [PolyJet1.mul]
    rw [partialDeriv_mul (A.diffAt x hx) (B.diffAt x hx) α, A.pd_eq x hx α, B.pd_eq x hx α]

theorem hasDerivAt_s {h : Spacetime4 → MetricTensor4} (C : ConeJet1 h)
    {s u : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    HasDerivAt (fun t => (C.pj (unitRadiusEmbed t u φ)).val)
      (dsPJ (C.pj (unitRadiusEmbed s u φ))) s := by
  have hx : unitRadiusEmbed s u φ ∈ SelfSimilarDoubleConeInterior :=
    unitRadiusEmbed_mem_selfSimilarDoubleConeInterior hs hu φ
  have hc := hasDerivAt_comp_spacetime4 (γ := fun t => unitRadiusEmbed t u φ)
    (C.diffAt _ hx) (hasDerivAt_unitRadiusEmbed_s s u φ)
  refine hc.congr_deriv ?_
  rw [Fin.sum_univ_four, C.pd_eq _ hx 0, C.pd_eq _ hx 1, C.pd_eq _ hx 2, C.pd_eq _ hx 3]
  dsimp [dsPJ, fin4Select]
  ring

theorem hasDerivAt_phi {h : Spacetime4 → MetricTensor4} (C : ConeJet1 h)
    {s u : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    HasDerivAt (fun ψ => (C.pj (unitRadiusEmbed s u ψ)).val)
      (dphiPJ (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2)
        (C.pj (unitRadiusEmbed s u φ))) φ := by
  have hx : unitRadiusEmbed s u φ ∈ SelfSimilarDoubleConeInterior :=
    unitRadiusEmbed_mem_selfSimilarDoubleConeInterior hs hu φ
  have hc := hasDerivAt_comp_spacetime4 (γ := fun ψ => unitRadiusEmbed s u ψ)
    (C.diffAt _ hx) (hasDerivAt_unitRadiusEmbed_phi s u φ)
  refine hc.congr_deriv ?_
  rw [Fin.sum_univ_four, C.pd_eq _ hx 0, C.pd_eq _ hx 1, C.pd_eq _ hx 2, C.pd_eq _ hx 3]
  dsimp [dphiPJ, fin4Select]
  ring

theorem hasDerivAt_u {h : Spacetime4 → MetricTensor4} (C : ConeJet1 h)
    {s u : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) (hu : u ∈ Set.Ioo (-1 : ℝ) 1) (φ : ℝ) :
    HasDerivAt (fun w => (C.pj (unitRadiusEmbed s w φ)).val)
      (duScaledPJ (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
        (C.pj (unitRadiusEmbed s u φ)) / (1 - u ^ 2)) u := by
  have hx : unitRadiusEmbed s u φ ∈ SelfSimilarDoubleConeInterior :=
    unitRadiusEmbed_mem_selfSimilarDoubleConeInterior hs (Set.Ioo_subset_Icc_self hu) φ
  have hne : 1 - u ^ 2 ≠ 0 := ne_of_gt (by nlinarith [hu.1, hu.2])
  have hc := hasDerivAt_comp_spacetime4 (γ := fun w => unitRadiusEmbed s w φ)
    (C.diffAt _ hx) (hasDerivAt_unitRadiusEmbed_u s hu φ)
  refine hc.congr_deriv ?_
  rw [Fin.sum_univ_four, C.pd_eq _ hx 0, C.pd_eq _ hx 1, C.pd_eq _ hx 2, C.pd_eq _ hx 3]
  dsimp [duScaledPJ, fin4Select]
  field_simp [hne]
  ring

end ConeJet1

/-! ### `ConeJet1` Instantiations Matching `PolyJet1` Fluxes and Axial Profiles Definitionally -/

private def cj_a0 {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone) : ConeJet1 h :=
  ((ConeJet1.var2 h).neg.mul (ConeJet1.entryH hC2 0 1)).add
    ((ConeJet1.var1 h).mul (ConeJet1.entryH hC2 0 2))

private def cj_ds_a0 {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone) : ConeJet1 h :=
  ((ConeJet1.var2 h).neg.mul (ConeJet1.entryD1 hC2 0 1 0)).add
    ((ConeJet1.var1 h).mul (ConeJet1.entryD1 hC2 0 2 0))

private def cj_a1 {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone) : ConeJet1 h :=
  let v1 := ConeJet1.var1 h
  let v2 := ConeJet1.var2 h
  let v3 := ConeJet1.var3 h
  let nv2 := v2.neg
  (((v1.mul (ConeJet1.entryH hC2 1 1)).add (v2.mul (ConeJet1.entryH hC2 2 1))).add
      (v3.mul (ConeJet1.entryH hC2 3 1))).mul nv2
  |>.add
    ((((v1.mul (ConeJet1.entryH hC2 1 2)).add (v2.mul (ConeJet1.entryH hC2 2 2))).add
      (v3.mul (ConeJet1.entryH hC2 3 2))).mul v1)

private def cj_ds_a1 {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone) : ConeJet1 h :=
  let v1 := ConeJet1.var1 h
  let v2 := ConeJet1.var2 h
  let v3 := ConeJet1.var3 h
  let nv2 := v2.neg
  (((v1.mul (ConeJet1.entryD1 hC2 1 1 0)).add (v2.mul (ConeJet1.entryD1 hC2 2 1 0))).add
      (v3.mul (ConeJet1.entryD1 hC2 3 1 0))).mul nv2
  |>.add
    ((((v1.mul (ConeJet1.entryD1 hC2 1 2 0)).add (v2.mul (ConeJet1.entryD1 hC2 2 2 0))).add
      (v3.mul (ConeJet1.entryD1 hC2 3 2 0))).mul v1)

private def cj_du_a1 {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone) : ConeJet1 h :=
  let v1 := ConeJet1.var1 h
  let v2 := ConeJet1.var2 h
  let v3 := ConeJet1.var3 h
  let nv2 := v2.neg
  let one_mu2 := (ConeJet1.const h 1).sub (v3.mul v3)
  let rowD1 (β : Fin 4) :=
    (((v1.mul (ConeJet1.entryD1 hC2 1 1 β)).add (v2.mul (ConeJet1.entryD1 hC2 2 1 β))).add
        (v3.mul (ConeJet1.entryD1 hC2 3 1 β))).mul nv2
    |>.add
      ((((v1.mul (ConeJet1.entryD1 hC2 1 2 β)).add (v2.mul (ConeJet1.entryD1 hC2 2 2 β))).add
        (v3.mul (ConeJet1.entryD1 hC2 3 2 β))).mul v1)
  let da1_1 := ((ConeJet1.entryH hC2 1 1).mul nv2).add ((ConeJet1.entryH hC2 1 2).mul v1)
    |>.add (rowD1 1)
    |>.add (((v1.mul (ConeJet1.entryH hC2 1 2)).add (v2.mul (ConeJet1.entryH hC2 2 2))).add
      (v3.mul (ConeJet1.entryH hC2 3 2)))
  let da1_2 := ((ConeJet1.entryH hC2 2 1).mul nv2).add ((ConeJet1.entryH hC2 2 2).mul v1)
    |>.add (rowD1 2)
    |>.sub (((v1.mul (ConeJet1.entryH hC2 1 1)).add (v2.mul (ConeJet1.entryH hC2 2 1))).add
      (v3.mul (ConeJet1.entryH hC2 3 1)))
  let da1_3 := ((ConeJet1.entryH hC2 3 1).mul nv2).add ((ConeJet1.entryH hC2 3 2).mul v1)
    |>.add (rowD1 3)
  ((((v3.neg.mul v1).mul da1_1).sub ((v3.mul v2).mul da1_2)).add (one_mu2.mul da1_3))

private def cj_ds_a2 {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone) : ConeJet1 h :=
  let v1 := ConeJet1.var1 h
  let v2 := ConeJet1.var2 h
  let v3 := ConeJet1.var3 h
  let nv2 := v2.neg
  let w1 := v3.neg.mul v1
  let w2 := v3.neg.mul v2
  let w3 := (ConeJet1.const h 1).sub (v3.mul v3)
  (((w1.mul (ConeJet1.entryD1 hC2 1 1 0)).add (w2.mul (ConeJet1.entryD1 hC2 2 1 0))).add
      (w3.mul (ConeJet1.entryD1 hC2 3 1 0))).mul nv2
  |>.add
    ((((w1.mul (ConeJet1.entryD1 hC2 1 2 0)).add (w2.mul (ConeJet1.entryD1 hC2 2 2 0))).add
      (w3.mul (ConeJet1.entryD1 hC2 3 2 0))).mul v1)

private def cj_phiU13 {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone) : ConeJet1 h :=
  let v0 := ConeJet1.var0 h
  let v3 := ConeJet1.var3 h
  let one_m3u2 := (ConeJet1.const h 1).sub ((v3.mul v3).smul 3)
  (((v3.mul (cj_du_a1 hC2)).smul (3 / 2 : ℝ)).sub
      ((one_m3u2.mul (cj_a1 hC2)).smul (3 / 2 : ℝ))
    |>.add (((v3.mul v0).mul (cj_ds_a2 hC2)).smul (3 / 2 : ℝ))).smul (5 / 12 : ℝ)

private def cj_psi13 {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone) : ConeJet1 h :=
  let v0 := ConeJet1.var0 h
  let v1 := ConeJet1.var1 h
  let v2 := ConeJet1.var2 h
  let v3 := ConeJet1.var3 h
  let u2_m1 := (v3.mul v3).sub (ConeJet1.const h 1)
  let one_m2u2 := (ConeJet1.const h 1).sub ((v3.mul v3).smul 2)
  let t_sp := ((((v1.mul v1).mul v3).neg).mul (ConeJet1.entryD1 hC2 1 1 3)).sub
      ((((v1.mul v2).mul v3).smul 2).mul (ConeJet1.entryD1 hC2 1 2 3))
    |>.sub (((v2.mul v2).mul v3).mul (ConeJet1.entryD1 hC2 2 2 3))
  let t_y1 := v1.mul
    (((u2_m1.mul (ConeJet1.entryD1 hC2 0 1 0)).sub
        ((v0.mul v3).mul (ConeJet1.entryD1 hC2 1 3 0)))
      |>.add (one_m2u2.mul (ConeJet1.entryD1 hC2 1 3 3))
      |>.sub (v3.mul (ConeJet1.entryH hC2 1 3)))
  let t_y2 := v2.mul
    (((u2_m1.mul (ConeJet1.entryD1 hC2 0 2 0)).sub
        ((v0.mul v3).mul (ConeJet1.entryD1 hC2 2 3 0)))
      |>.add (one_m2u2.mul (ConeJet1.entryD1 hC2 2 3 3))
      |>.sub (v3.mul (ConeJet1.entryH hC2 2 3)))
  let t_rem := u2_m1.mul
    ((((((v0.mul (ConeJet1.entryD1 hC2 0 0 0)).add (v3.mul (ConeJet1.entryD1 hC2 0 3 0))).sub
        (v0.mul (ConeJet1.entryD1 hC2 3 3 0))).sub (v3.mul (ConeJet1.entryD1 hC2 3 3 3))).add
        (ConeJet1.entryH hC2 0 0)).sub (ConeJet1.entryH hC2 3 3))
  (v3.mul (((t_sp.add t_y1).add t_y2).add t_rem)).smul (-(5 / 8 : ℝ))

private def cj_phiU23 {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone) : ConeJet1 h :=
  let v0 := ConeJet1.var0 h
  let v3 := ConeJet1.var3 h
  let one_mu2 := (ConeJet1.const h 1).sub (v3.mul v3)
  (one_mu2.mul
    (((v0.mul (cj_ds_a1 hC2)).sub (cj_a1 hC2)).add (cj_ds_a0 hC2))).smul (-(5 / 32 : ℝ))

private def cj_psi23 {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone) : ConeJet1 h :=
  let v0 := ConeJet1.var0 h
  let v1 := ConeJet1.var1 h
  let v2 := ConeJet1.var2 h
  let v3 := ConeJet1.var3 h
  let one_mu2 := (ConeJet1.const h 1).sub (v3.mul v3)
  let b1 := (((v0.mul v3).mul (ConeJet1.entryD1 hC2 0 0 0)).add
      (ConeJet1.entryD1 hC2 0 0 3)).add (v3.mul (ConeJet1.entryH hC2 0 0))
    |>.sub (one_mu2.mul (ConeJet1.entryD1 hC2 0 3 0))
  let b2 := v3.mul ((v1.mul (ConeJet1.entryD1 hC2 0 1 0)).add
    (v2.mul (ConeJet1.entryD1 hC2 0 2 0)))
  let b3 := (((v1.mul v1).mul (ConeJet1.entryD1 hC2 1 1 3)).add
      (((v1.mul v2).smul 2).mul (ConeJet1.entryD1 hC2 1 2 3))).add
    ((v2.mul v2).mul (ConeJet1.entryD1 hC2 2 2 3))
  let b4 := v1.mul
    ((((v0.mul (ConeJet1.entryD1 hC2 1 3 0)).add
        ((v1.smul 2).mul (ConeJet1.entryD1 hC2 1 3 1))).add
      ((v2.smul 2).mul (ConeJet1.entryD1 hC2 1 3 2))).sub (ConeJet1.entryH hC2 1 3))
  let b5 := v2.mul
    ((((v0.mul (ConeJet1.entryD1 hC2 2 3 0)).add
        ((v1.smul 2).mul (ConeJet1.entryD1 hC2 2 3 1))).add
      ((v2.smul 2).mul (ConeJet1.entryD1 hC2 2 3 2))).sub (ConeJet1.entryH hC2 2 3))
  let b6 := (((v0.mul v3).mul (ConeJet1.entryD1 hC2 3 3 0)).add
    ((v3.mul v3).mul (ConeJet1.entryD1 hC2 3 3 3))).add (v3.mul (ConeJet1.entryH hC2 3 3))
  (one_mu2.mul (((((b1.add b2).sub b3).add b4).add b5).sub b6)).smul (5 / 32 : ℝ)

private theorem cj_phiU13_pj {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone)
    (x : Spacetime4) :
    (cj_phiU13 hC2).pj x =
      phiU13PJ (x 0) (x 1) (x 2) (x 3) (jetHWithin h x) (jetD1Within h x) (jetD2Within h x) := rfl

private theorem cj_psi13_pj {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone)
    (x : Spacetime4) :
    (cj_psi13 hC2).pj x =
      psi13PJ (x 0) (x 1) (x 2) (x 3) (jetHWithin h x) (jetD1Within h x) (jetD2Within h x) := rfl

private theorem cj_phiU23_pj {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone)
    (x : Spacetime4) :
    (cj_phiU23 hC2).pj x =
      phiU23PJ (x 0) (x 1) (x 2) (x 3) (jetHWithin h x) (jetD1Within h x) (jetD2Within h x) := rfl

private theorem cj_psi23_pj {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone)
    (x : Spacetime4) :
    (cj_psi23 hC2).pj x =
      psi23PJ (x 0) (x 1) (x 2) (x 3) (jetHWithin h x) (jetD1Within h x) (jetD2Within h x) := rfl

private theorem phiU13_at_one (s φ : ℝ)
    {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone) :
    ((cj_phiU13 hC2).pj (unitRadiusEmbed s 1 φ)).val = 0 := by
  rw [cj_phiU13_pj]
  have h1 : unitRadiusEmbed s 1 φ 1 = 0 := by simp [unitRadiusEmbed]
  have h2 : unitRadiusEmbed s 1 φ 2 = 0 := by simp [unitRadiusEmbed]
  have h3 : unitRadiusEmbed s 1 φ 3 = 1 := rfl
  rw [h1, h2, h3]
  dsimp only [phiU13PJ, du_a1PJ, a1PJ, ds_a2PJ,
    PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
    PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
    PolyJet1.entryH, PolyJet1.entryD1]
  ring

private theorem phiU13_at_neg_one (s φ : ℝ)
    {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone) :
    ((cj_phiU13 hC2).pj (unitRadiusEmbed s (-1) φ)).val = 0 := by
  rw [cj_phiU13_pj]
  have h1 : unitRadiusEmbed s (-1) φ 1 = 0 := by simp [unitRadiusEmbed]
  have h2 : unitRadiusEmbed s (-1) φ 2 = 0 := by simp [unitRadiusEmbed]
  have h3 : unitRadiusEmbed s (-1) φ 3 = -1 := rfl
  rw [h1, h2, h3]
  dsimp only [phiU13PJ, du_a1PJ, a1PJ, ds_a2PJ,
    PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
    PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
    PolyJet1.entryH, PolyJet1.entryD1]
  ring

private theorem phiU23_at_one (s φ : ℝ)
    {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone) :
    ((cj_phiU23 hC2).pj (unitRadiusEmbed s 1 φ)).val = 0 := by
  rw [cj_phiU23_pj]
  have h3 : unitRadiusEmbed s 1 φ 3 = 1 := rfl
  rw [h3]
  dsimp only [phiU23PJ, a1PJ, ds_a1PJ, ds_a0PJ,
    PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
    PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
    PolyJet1.entryH, PolyJet1.entryD1]
  ring

private theorem phiU23_at_neg_one (s φ : ℝ)
    {h : Spacetime4 → MetricTensor4}
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone) :
    ((cj_phiU23 hC2).pj (unitRadiusEmbed s (-1) φ)).val = 0 := by
  rw [cj_phiU23_pj]
  have h3 : unitRadiusEmbed s (-1) φ 3 = -1 := rfl
  rw [h3]
  dsimp only [phiU23PJ, a1PJ, ds_a1PJ, ds_a0PJ,
    PolyJet1.const, PolyJet1.var0, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
    PolyJet1.add, PolyJet1.sub, PolyJet1.neg, PolyJet1.smul, PolyJet1.mul,
    PolyJet1.entryH, PolyJet1.entryD1]
  ring

/-! ### Reusable `(u, φ)`-Divergence Annihilation Theorem on `S²` -/

theorem sphereAvg_eq_of_divergence {h : Spacetime4 → MetricTensor4}
    {L A : ℝ → ℝ → ℝ → ℝ} (hL : ContOnCube L) (hA : ContOnCube A)
    (Phi Psi : ConeJet1 h)
    (hPhi1 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ, (Phi.pj (unitRadiusEmbed s 1 φ)).val = 0)
    (hPhi_neg1 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ, (Phi.pj (unitRadiusEmbed s (-1) φ)).val = 0)
    (hdiv : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, ∀ u ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      (1 - u ^ 2) * (L s u φ - A s u φ) =
        duScaledPJ (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
          (Phi.pj (unitRadiusEmbed s u φ)) +
        dphiPJ (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2)
          (Psi.pj (unitRadiusEmbed s u φ))) :
    ∀ s ∈ Set.Icc (-1 : ℝ) 1, sphereAvg L s = sphereAvg A s := by
  refine eqOn_Icc_of_eqOn_Ioo (by norm_num) hL.continuousOn_sphereAvg hA.continuousOn_sphereAvg ?_
  intro s hs
  have hsIcc : s ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hs
  have hle_phi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  let duNum : ℝ → ℝ → ℝ := fun u φ =>
    duScaledPJ (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
      (Phi.pj (unitRadiusEmbed s u φ))
  let dphiNum : ℝ → ℝ → ℝ := fun u φ =>
    dphiPJ (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2)
      (Psi.pj (unitRadiusEmbed s u φ))
  let duPhi : ℝ → ℝ → ℝ := fun u φ => duNum u φ / (1 - u ^ 2)
  let dphiPsi : ℝ → ℝ → ℝ := fun u φ => dphiNum u φ / (1 - u ^ 2)
  have hPhi_cube : ContOnCube (fun t u φ => (Phi.pj (unitRadiusEmbed t u φ)).val) :=
    ContOnCube.embed Phi.contOn
  have hduNum_cube : ContOnCube (fun t u φ =>
      duScaledPJ (unitRadiusEmbed t u φ 1) (unitRadiusEmbed t u φ 2) u
        (Phi.pj (unitRadiusEmbed t u φ))) := by
    unfold duScaledPJ
    exact (((ContOnCube.u.neg.mul ContOnCube.y1).mul (ContOnCube.embed (Phi.contOn_d 1))).sub
      ((ContOnCube.u.mul ContOnCube.y2).mul (ContOnCube.embed (Phi.contOn_d 2)))).add
      (((ContOnCube.const 1).sub (ContOnCube.u.pow 2)).mul
        (ContOnCube.embed (Phi.contOn_d 3)))
  have hdphiNum_cube : ContOnCube (fun t u φ =>
      dphiPJ (unitRadiusEmbed t u φ 1) (unitRadiusEmbed t u φ 2)
        (Psi.pj (unitRadiusEmbed t u φ))) := by
    unfold dphiPJ
    exact (ContOnCube.y2.neg.mul (ContOnCube.embed (Psi.contOn_d 1))).add
      (ContOnCube.y1.mul (ContOnCube.embed (Psi.contOn_d 2)))
  have haz_eq : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      azimuthalAvg (fun φ => L s u φ) =
        azimuthalAvg (fun φ => A s u φ) + azimuthalAvg (fun φ => duPhi u φ) := by
    intro u hu
    have huIcc : u ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hu
    have hne : 1 - u ^ 2 ≠ 0 := ne_of_gt (by nlinarith [hu.1, hu.2])
    have hpt : ∀ φ : ℝ, L s u φ = (A s u φ + duPhi u φ) + dphiPsi u φ := by
      intro φ
      have hd := hdiv s hs u hu φ
      dsimp [duPhi, dphiPsi, duNum, dphiNum]
      field_simp [hne]
      linarith
    have hiA : IntervalIntegrable (fun φ => A s u φ) volume 0 (2 * Real.pi) :=
      intervalIntegrable_of_continuousOn_Icc hle_phi (hA.continuousOn_phi hsIcc huIcc)
    have hidu : IntervalIntegrable (fun φ => duPhi u φ) volume 0 (2 * Real.pi) :=
      intervalIntegrable_of_continuousOn_Icc hle_phi
        (continuousOn_div_real (hduNum_cube.continuousOn_phi hsIcc huIcc) continuousOn_const
          fun _ _ => hne)
    have hidphi : IntervalIntegrable (fun φ => dphiPsi u φ) volume 0 (2 * Real.pi) :=
      intervalIntegrable_of_continuousOn_Icc hle_phi
        (continuousOn_div_real (hdphiNum_cube.continuousOn_phi hsIcc huIcc) continuousOn_const
          fun _ _ => hne)
    have hpsi_int : ∫ φ in (0 : ℝ)..(2 * Real.pi), dphiPsi u φ = 0 := by
      have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun ψ => (Psi.pj (unitRadiusEmbed s u ψ)).val / (1 - u ^ 2))
            (dphiPsi u φ) φ :=
        fun φ _ => (Psi.hasDerivAt_phi hs huIcc φ).div_const (1 - u ^ 2)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hidphi,
        unitRadiusEmbed_two_pi s u, sub_self]
    unfold azimuthalAvg
    simp_rw [hpt]
    rw [intervalIntegral.integral_add (hiA.add hidu) hidphi,
      intervalIntegral.integral_add hiA hidu, hpsi_int]
    ring
  let G : ℝ → ℝ := fun u => azimuthalAvg (fun φ => (Phi.pj (unitRadiusEmbed s u φ)).val)
  have hG_cont : ContinuousOn G (Set.Icc (-1 : ℝ) 1) :=
    hPhi_cube.continuousOn_azimuthalAvg.comp (continuous_const.prodMk continuous_id).continuousOn
      fun u hu => ⟨hsIcc, hu⟩
  have hG1 : G 1 = 0 := by
    dsimp [G, azimuthalAvg]
    simp_rw [hPhi1 s hs]
    simp
  have hG_neg1 : G (-1) = 0 := by
    dsimp [G, azimuthalAvg]
    simp_rw [hPhi_neg1 s hs]
    simp
  have hdelta_eq : (fun δ : ℝ => ∫ u in (-1 + δ)..(1 - δ), azimuthalAvg (fun φ => L s u φ))
      =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun δ : ℝ =>
        (∫ u in (-1 + δ)..(1 - δ), azimuthalAvg (fun φ => A s u φ)) +
          (G (1 - δ) - G (-1 + δ)) := by
    filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < (1 / 2 : ℝ) by norm_num))] with δ h0 hhalf
    have h0' : 0 < δ := h0
    have hhalf' : δ < 1 / 2 := hhalf
    have hle_d : -1 + δ ≤ 1 - δ := by linarith
    have hsub_Ioo : Set.Icc (-1 + δ) (1 - δ) ⊆ Set.Ioo (-1 : ℝ) 1 :=
      fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hsub_Icc : Set.Icc (-1 + δ) (1 - δ) ⊆ Set.Icc (-1 : ℝ) 1 :=
      fun u hu => Set.Ioo_subset_Icc_self (hsub_Ioo hu)
    have hdu_cont : ContinuousOn (fun q : ℝ × ℝ => duPhi q.1 q.2)
        (Set.Icc (-1 + δ) (1 - δ) ×ˢ Set.Icc 0 (2 * Real.pi)) := by
      have hnum : ContinuousOn (fun q : ℝ × ℝ => duNum q.1 q.2)
          (Set.Icc (-1 + δ) (1 - δ) ×ˢ Set.Icc 0 (2 * Real.pi)) :=
        (hduNum_cube.continuousOn_u_phi hsIcc).mono (Set.prod_mono hsub_Icc Set.Subset.rfl)
      have hden : ContinuousOn (fun q : ℝ × ℝ => 1 - q.1 ^ 2)
          (Set.Icc (-1 + δ) (1 - δ) ×ˢ Set.Icc 0 (2 * Real.pi)) :=
        (continuous_const.sub (continuous_fst.pow 2)).continuousOn
      refine continuousOn_div_real hnum hden fun q hq => ?_
      have hw := hsub_Ioo hq.1
      exact ne_of_gt (by nlinarith [hw.1, hw.2])
    have haz_A_cont : ContinuousOn (fun u => azimuthalAvg (fun φ => A s u φ))
        (Set.Icc (-1 + δ) (1 - δ)) :=
      (hA.continuousOn_azimuthalAvg.comp (continuous_const.prodMk continuous_id).continuousOn
        fun u hu => ⟨hsIcc, hu⟩).mono hsub_Icc
    have haz_du_cont : ContinuousOn (fun u => azimuthalAvg (fun φ => duPhi u φ))
        (Set.Icc (-1 + δ) (1 - δ)) :=
      continuousOn_const.mul (continuousOn_parametric_intervalIntegral hle_phi hdu_cont)
    have hcongr : ∫ u in (-1 + δ)..(1 - δ), azimuthalAvg (fun φ => L s u φ) =
        ∫ u in (-1 + δ)..(1 - δ),
          (azimuthalAvg (fun φ => A s u φ) + azimuthalAvg (fun φ => duPhi u φ)) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hle_d] at hu
      exact haz_eq u (hsub_Ioo hu)
    rw [hcongr, intervalIntegral.integral_add
      (intervalIntegrable_of_continuousOn_Icc hle_d haz_A_cont)
      (intervalIntegrable_of_continuousOn_Icc hle_d haz_du_cont)]
    congr 1
    unfold azimuthalAvg
    rw [intervalIntegral.integral_const_mul,
      swap_intervalIntegral_of_continuousOn (f := duPhi) hle_d hle_phi hdu_cont]
    have hftc_u : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        (∫ u in (-1 + δ)..(1 - δ), duPhi u φ) =
          (Phi.pj (unitRadiusEmbed s (1 - δ) φ)).val -
            (Phi.pj (unitRadiusEmbed s (-1 + δ) φ)).val := by
      intro φ hφ
      rw [Set.uIcc_of_le hle_phi] at hφ
      have hderiv_u : ∀ u ∈ Set.uIcc (-1 + δ) (1 - δ),
          HasDerivAt (fun w => (Phi.pj (unitRadiusEmbed s w φ)).val) (duPhi u φ) u := by
        intro u hu
        rw [Set.uIcc_of_le hle_d] at hu
        exact Phi.hasDerivAt_u hs (hsub_Ioo hu) φ
      have hint_u : IntervalIntegrable (fun u => duPhi u φ) volume (-1 + δ) (1 - δ) :=
        intervalIntegrable_of_continuousOn_Icc hle_d
          (continuousOn_fst_slice (f := fun q => duPhi q.1 q.2) hφ hdu_cont)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hint_u
    rw [intervalIntegral.integral_congr hftc_u]
    have hi1 : IntervalIntegrable (fun φ => (Phi.pj (unitRadiusEmbed s (1 - δ) φ)).val)
        volume 0 (2 * Real.pi) :=
      intervalIntegrable_of_continuousOn_Icc hle_phi
        (hPhi_cube.continuousOn_phi hsIcc (hsub_Icc ⟨hle_d, le_rfl⟩))
    have hi2 : IntervalIntegrable (fun φ => (Phi.pj (unitRadiusEmbed s (-1 + δ) φ)).val)
        volume 0 (2 * Real.pi) :=
      intervalIntegrable_of_continuousOn_Icc hle_phi
        (hPhi_cube.continuousOn_phi hsIcc (hsub_Icc ⟨le_rfl, hle_d⟩))
    rw [intervalIntegral.integral_sub hi1 hi2]
    dsimp [G, azimuthalAvg]
    ring
  have htL : Tendsto (fun δ : ℝ => ∫ u in (-1 + δ)..(1 - δ), azimuthalAvg (fun φ => L s u φ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (sphereAvg L s)) :=
    tendsto_subintervalIntegral_of_continuousOn
      (hL.continuousOn_azimuthalAvg.comp (continuous_const.prodMk continuous_id).continuousOn
        fun u hu => ⟨hsIcc, hu⟩)
  have htA : Tendsto (fun δ : ℝ => ∫ u in (-1 + δ)..(1 - δ), azimuthalAvg (fun φ => A s u φ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (sphereAvg A s)) :=
    tendsto_subintervalIntegral_of_continuousOn
      (hA.continuousOn_azimuthalAvg.comp (continuous_const.prodMk continuous_id).continuousOn
        fun u hu => ⟨hsIcc, hu⟩)
  have htG : Tendsto (fun δ : ℝ => G (1 - δ) - G (-1 + δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (G 1 - G (-1))) :=
    tendsto_endpoints_sub_of_continuousOn hG_cont
  rw [hG1, hG_neg1, sub_zero] at htG
  have htR : Tendsto
      (fun δ : ℝ =>
        (∫ u in (-1 + δ)..(1 - δ), azimuthalAvg (fun φ => A s u φ)) +
          (G (1 - δ) - G (-1 + δ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (sphereAvg A s + 0)) :=
    htA.add htG
  rw [add_zero] at htR
  exact tendsto_nhds_unique htL (htR.congr' hdelta_eq.symm)

/-! ### Full 4D Multivariable Integration-by-Parts Annihilation Theorem -/

private theorem cj_ds_a0_val_eq (y1 y2 : ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (ds_a0PJ y1 y2 D1 D2).val = d1a0Jet y1 y2 D1 := by
  dsimp [ds_a0PJ, d1a0Jet, bilJet, etJet, ephJet,
    PolyJet1.var1, PolyJet1.var2, PolyJet1.neg, PolyJet1.mul, PolyJet1.add, PolyJet1.entryD1]
  simp only [Fin.sum_univ_four, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
  ring

private theorem cj_ds_a0_dsPJ_eq (y1 y2 : ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    dsPJ (ds_a0PJ y1 y2 D1 D2) = d2s_a0Jet y1 y2 D2 := by
  dsimp [dsPJ, ds_a0PJ, d2s_a0Jet, bilJet, etJet, ephJet,
    PolyJet1.var1, PolyJet1.var2, PolyJet1.neg, PolyJet1.mul, PolyJet1.add, PolyJet1.entryD1]
  simp only [Fin.sum_univ_four, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
  ring

private theorem cj_a1_val_eq (y1 y2 u : ℝ) (H : Fin 4 → Fin 4 → ℝ)
    (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (a1PJ y1 y2 u H D1).val = a1Jet y1 y2 u H := by
  dsimp [a1PJ, a1Jet, bilJet, erJet, ephJet,
    PolyJet1.var1, PolyJet1.var2, PolyJet1.var3, PolyJet1.neg, PolyJet1.mul, PolyJet1.add,
    PolyJet1.entryH]
  simp only [Fin.sum_univ_four, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
  ring

private theorem cj_a1_dsPJ_eq (y1 y2 u : ℝ) (H : Fin 4 → Fin 4 → ℝ)
    (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    dsPJ (a1PJ y1 y2 u H D1) = d1a1Jet y1 y2 u D1 := by
  dsimp [dsPJ, a1PJ, d1a1Jet, bilJet, erJet, ephJet,
    PolyJet1.var1, PolyJet1.var2, PolyJet1.var3, PolyJet1.neg, PolyJet1.mul, PolyJet1.add,
    PolyJet1.entryH]
  simp only [Fin.sum_univ_four, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
  ring

private theorem cj_ds_a1_val_eq (y1 y2 u : ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (ds_a1PJ y1 y2 u D1 D2).val = d1a1Jet y1 y2 u D1 := by
  dsimp [ds_a1PJ, d1a1Jet, bilJet, erJet, ephJet,
    PolyJet1.var1, PolyJet1.var2, PolyJet1.var3, PolyJet1.neg, PolyJet1.mul, PolyJet1.add,
    PolyJet1.entryD1]
  simp only [Fin.sum_univ_four, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
  ring

private theorem cj_ds_a1_dsPJ_eq (y1 y2 u : ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    dsPJ (ds_a1PJ y1 y2 u D1 D2) = d2s_a1Jet y1 y2 u D2 := by
  dsimp [dsPJ, ds_a1PJ, d2s_a1Jet, bilJet, erJet, ephJet,
    PolyJet1.var1, PolyJet1.var2, PolyJet1.var3, PolyJet1.neg, PolyJet1.mul, PolyJet1.add,
    PolyJet1.entryD1]
  simp only [Fin.sum_univ_four, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
  ring

private theorem cj_ds_a2_val_eq (y1 y2 u : ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (ds_a2PJ y1 y2 u D1 D2).val = d1a2Jet y1 y2 u D1 := by
  dsimp [ds_a2PJ, d1a2Jet, bilJet, duSJet, ephJet,
    PolyJet1.const, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
    PolyJet1.neg, PolyJet1.sub, PolyJet1.mul, PolyJet1.add, PolyJet1.entryD1]
  simp only [Fin.sum_univ_four, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
  ring

private theorem cj_ds_a2_dsPJ_eq (y1 y2 u : ℝ) (D1 : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    dsPJ (ds_a2PJ y1 y2 u D1 D2) = d2s_a2Jet y1 y2 u D2 := by
  dsimp [dsPJ, ds_a2PJ, d2s_a2Jet, bilJet, duSJet, ephJet,
    PolyJet1.const, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
    PolyJet1.neg, PolyJet1.sub, PolyJet1.mul, PolyJet1.add, PolyJet1.entryD1]
  simp only [Fin.sum_univ_four, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
  ring

/-- **Full 4D Multivariable Integration-by-Parts Annihilation (`Λ_IBP (D Ric^W_η(h)) = 0`)**:
for **every** `C²` symmetric degree-0-homogeneous (`L^W_K h = 2 h`) `4 × 4` Cartesian metric
perturbation `h` on `SelfSimilarDoubleCone`, with **zero boundary conditions** on `{t = ±r}`,
**zero axisymmetry or parity assumptions**, **zero harmonic restrictions**, and **zero gauge
conditions**, `axialLambdaIBP` annihilates `linearizedRicciWithin SelfSimilarDoubleCone h`
identically. -/
theorem axialLambdaIBP_linearizedRicciWithin_eq_zero
    (h : Spacetime4 → MetricTensor4)
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone)
    (hsym : ∀ x ∈ SelfSimilarDoubleCone, (h x).IsSymm)
    (hhom : ∀ x ∈ SelfSimilarDoubleCone,
      lieDerivMetricWithin SelfSimilarDoubleCone homotheticVec h x = (2 : ℝ) • h x) :
    axialLambdaIBP (linearizedRicciWithin SelfSimilarDoubleCone h) = 0 := by
  let R := linearizedRicciWithin SelfSimilarDoubleCone h
  let F_lhs13 : ℝ → ℝ → ℝ → ℝ := fun s u φ =>
    let x := unitRadiusEmbed s u φ
    (5 / 12 : ℝ) * (-3 * u) *
      bilinearEval (R x) ![0, x 1, x 2, x 3] (azimuthalKillingVec x)
  let F_lhs23 : ℝ → ℝ → ℝ → ℝ := fun s u φ =>
    let x := unitRadiusEmbed s u φ
    (5 / 48 : ℝ) * (3 : ℝ) *
      bilinearEval (R x) ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2] (azimuthalKillingVec x)
  let F_ax13 : ℝ → ℝ → ℝ → ℝ := fun s u φ =>
    let x := unitRadiusEmbed s u φ
    ax13Jet s (x 1) (x 2) u (jetHWithin h x) (jetD1Within h x) (jetD2Within h x)
  let F_ax23 : ℝ → ℝ → ℝ → ℝ := fun s u φ =>
    let x := unitRadiusEmbed s u φ
    ax23Jet s (x 1) (x 2) u (jetHWithin h x) (jetD1Within h x) (jetD2Within h x)
  have hvec_cont : ∀ v : Spacetime4 → ℝ, Continuous v →
      ContOnCube (fun s u φ => v (unitRadiusEmbed s u φ)) :=
    fun _ hv => ContOnCube.embed hv.continuousOn
  have hbil_R_cont : ∀ (v w : Spacetime4 → Spacetime4),
      (∀ μ : Fin 4, Continuous (fun x => v x μ)) →
      (∀ ν : Fin 4, Continuous (fun x => w x ν)) →
      ContOnCube (fun s u φ =>
        bilinearEval (R (unitRadiusEmbed s u φ))
          (v (unitRadiusEmbed s u φ)) (w (unitRadiusEmbed s u φ))) := by
    intro v w hv hw
    have hexp : (fun s u φ =>
        bilinearEval (R (unitRadiusEmbed s u φ))
          (v (unitRadiusEmbed s u φ)) (w (unitRadiusEmbed s u φ))) =
        fun s u φ =>
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            v (unitRadiusEmbed s u φ) μ *
              R (unitRadiusEmbed s u φ) μ ν *
              w (unitRadiusEmbed s u φ) ν := rfl
    rw [hexp]
    unfold ContOnCube
    refine continuousOn_finsetSum Finset.univ fun μ _ => ?_
    refine continuousOn_finsetSum Finset.univ fun ν _ => ?_
    exact ((hvec_cont _ (hv μ)).mul
      (ContOnCube.embed (continuousOn_linearizedRicciWithin hC2 μ ν))).mul
      (hvec_cont _ (hw ν))
  have hL13_cont : ContOnCube F_lhs13 := by
    dsimp [F_lhs13]
    refine ((ContOnCube.const (5 / 12 : ℝ)).mul ((ContOnCube.const (-3 : ℝ)).mul ContOnCube.u)).mul ?_
    refine hbil_R_cont (fun x => ![0, x 1, x 2, x 3]) azimuthalKillingVec ?_ ?_
    · intro μ; fin_cases μ <;> dsimp <;> fun_prop
    · intro ν; fin_cases ν <;> dsimp [azimuthalKillingVec] <;> fun_prop
  have hL23_cont : ContOnCube F_lhs23 := by
    dsimp [F_lhs23]
    refine (ContOnCube.const ((5 / 48 : ℝ) * 3)).mul ?_
    refine hbil_R_cont (fun x => ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2]) azimuthalKillingVec ?_ ?_
    · intro μ; fin_cases μ <;> dsimp <;> fun_prop
    · intro ν; fin_cases ν <;> dsimp [azimuthalKillingVec] <;> fun_prop
  have hdh0_cont : ContOnCube (fun s u φ =>
      dh0Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
        (jetD1Within h (unitRadiusEmbed s u φ))) := by
    have heq : (fun s u φ =>
        dh0Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
          (jetD1Within h (unitRadiusEmbed s u φ))) =
        fun s u φ => (5 / 12 : ℝ) * (-3 * u) *
          ((cj_ds_a0 hC2).pj (unitRadiusEmbed s u φ)).val := by
      funext s u φ; dsimp [dh0Jet]; rw [← cj_ds_a0_val_eq _ _ _ (jetD2Within h (unitRadiusEmbed s u φ))]; rfl
    rw [heq]
    exact ((ContOnCube.const (5 / 12 : ℝ)).mul
      ((ContOnCube.const (-3 : ℝ)).mul ContOnCube.u)).mul
      (ContOnCube.embed (cj_ds_a0 hC2).contOn)
  have hd2h0_cont : ContOnCube (fun s u φ =>
      d2h0Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
        (jetD2Within h (unitRadiusEmbed s u φ))) := by
    have heq : (fun s u φ =>
        d2h0Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
          (jetD2Within h (unitRadiusEmbed s u φ))) =
        fun s u φ => (5 / 12 : ℝ) * (-3 * u) *
          ((cj_ds_a0 hC2).pj (unitRadiusEmbed s u φ)).d 0 := by
      funext s u φ; dsimp [d2h0Jet]
      rw [← cj_ds_a0_dsPJ_eq _ _ (jetD1Within h (unitRadiusEmbed s u φ)) _]; rfl
    rw [heq]
    exact ((ContOnCube.const (5 / 12 : ℝ)).mul
      ((ContOnCube.const (-3 : ℝ)).mul ContOnCube.u)).mul
      (ContOnCube.embed ((cj_ds_a0 hC2).contOn_d 0))
  have hh1_cont : ContOnCube (fun s u φ =>
      h1Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
        (jetHWithin h (unitRadiusEmbed s u φ))) := by
    have heq : (fun s u φ =>
        h1Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
          (jetHWithin h (unitRadiusEmbed s u φ))) =
        fun s u φ => (5 / 12 : ℝ) * (-3 * u) *
          ((cj_a1 hC2).pj (unitRadiusEmbed s u φ)).val := by
      funext s u φ; dsimp [h1Jet]
      rw [← cj_a1_val_eq _ _ _ _ (jetD1Within h (unitRadiusEmbed s u φ))]; rfl
    rw [heq]
    exact ((ContOnCube.const (5 / 12 : ℝ)).mul
      ((ContOnCube.const (-3 : ℝ)).mul ContOnCube.u)).mul
      (ContOnCube.embed (cj_a1 hC2).contOn)
  have hdh1_cont : ContOnCube (fun s u φ =>
      dh1Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
        (jetD1Within h (unitRadiusEmbed s u φ))) := by
    have heq : (fun s u φ =>
        dh1Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
          (jetD1Within h (unitRadiusEmbed s u φ))) =
        fun s u φ => (5 / 12 : ℝ) * (-3 * u) *
          ((cj_ds_a1 hC2).pj (unitRadiusEmbed s u φ)).val := by
      funext s u φ; dsimp [dh1Jet]
      rw [← cj_ds_a1_val_eq _ _ _ _ (jetD2Within h (unitRadiusEmbed s u φ))]; rfl
    rw [heq]
    exact ((ContOnCube.const (5 / 12 : ℝ)).mul
      ((ContOnCube.const (-3 : ℝ)).mul ContOnCube.u)).mul
      (ContOnCube.embed (cj_ds_a1 hC2).contOn)
  have hd2h1_cont : ContOnCube (fun s u φ =>
      d2h1Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
        (jetD2Within h (unitRadiusEmbed s u φ))) := by
    have heq : (fun s u φ =>
        d2h1Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
          (jetD2Within h (unitRadiusEmbed s u φ))) =
        fun s u φ => (5 / 12 : ℝ) * (-3 * u) *
          ((cj_ds_a1 hC2).pj (unitRadiusEmbed s u φ)).d 0 := by
      funext s u φ; dsimp [d2h1Jet]
      rw [← cj_ds_a1_dsPJ_eq _ _ _ (jetD1Within h (unitRadiusEmbed s u φ)) _]; rfl
    rw [heq]
    exact ((ContOnCube.const (5 / 12 : ℝ)).mul
      ((ContOnCube.const (-3 : ℝ)).mul ContOnCube.u)).mul
      (ContOnCube.embed ((cj_ds_a1 hC2).contOn_d 0))
  have hdh2_cont : ContOnCube (fun s u φ =>
      dh2Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
        (jetD1Within h (unitRadiusEmbed s u φ))) := by
    have heq : (fun s u φ =>
        dh2Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
          (jetD1Within h (unitRadiusEmbed s u φ))) =
        fun s u φ => (-(5 / 48 : ℝ) * 3) *
          ((cj_ds_a2 hC2).pj (unitRadiusEmbed s u φ)).val := by
      funext s u φ; dsimp [dh2Jet]
      rw [← cj_ds_a2_val_eq _ _ _ _ (jetD2Within h (unitRadiusEmbed s u φ))]; rfl
    rw [heq]
    exact (ContOnCube.const (-(5 / 48 : ℝ) * 3)).mul (ContOnCube.embed (cj_ds_a2 hC2).contOn)
  have hd2h2_cont : ContOnCube (fun s u φ =>
      d2h2Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
        (jetD2Within h (unitRadiusEmbed s u φ))) := by
    have heq : (fun s u φ =>
        d2h2Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
          (jetD2Within h (unitRadiusEmbed s u φ))) =
        fun s u φ => (-(5 / 48 : ℝ) * 3) *
          ((cj_ds_a2 hC2).pj (unitRadiusEmbed s u φ)).d 0 := by
      funext s u φ; dsimp [d2h2Jet]
      rw [← cj_ds_a2_dsPJ_eq _ _ _ (jetD1Within h (unitRadiusEmbed s u φ)) _]; rfl
    rw [heq]
    exact (ContOnCube.const (-(5 / 48 : ℝ) * 3)).mul (ContOnCube.embed ((cj_ds_a2 hC2).contOn_d 0))
  have hA13_cont : ContOnCube F_ax13 := by
    dsimp [F_ax13, ax13Jet]
    exact (((((ContOnCube.const (1 / 2 : ℝ)).mul ContOnCube.s).mul hd2h0_cont).add
      ((ContOnCube.const (1 / 2 : ℝ)).mul hd2h1_cont)).add hdh0_cont).add
      ((ContOnCube.const 2).mul hh1_cont) |>.add
      (((ContOnCube.const 2).mul ContOnCube.s).mul hdh2_cont)
  have hA23_cont : ContOnCube F_ax23 := by
    dsimp [F_ax23, ax23Jet]
    exact (((((ContOnCube.const (-(1 / 2 : ℝ))).mul
      ((ContOnCube.const 1).sub (ContOnCube.s.pow 2))).mul hd2h2_cont).add
      (((ContOnCube.const (1 / 2 : ℝ)).mul ContOnCube.s).mul hdh1_cont)).sub
      ((ContOnCube.const (1 / 2 : ℝ)).mul hh1_cont)).add
      ((ContOnCube.const (1 / 2 : ℝ)).mul hdh0_cont)
  -- Verify the `(u, φ)`-divergence premises for both `13` and `23`:
  have hE_setup : ∀ {s u : ℝ}, s ∈ Set.Ioo (-1 : ℝ) 1 → u ∈ Set.Ioo (-1 : ℝ) 1 → ∀ φ : ℝ,
      let x := unitRadiusEmbed s u φ
      let H := jetHWithin h x
      let D1 := jetD1Within h x
      let D2 := jetD2Within h x
      (∀ μ ν, H μ ν = H ν μ) ∧
      (∀ μ ν α, D1 μ ν α = D1 ν μ α) ∧
      (∀ μ ν α β, D2 μ ν α β = D2 ν μ α β) ∧
      (∀ μ ν α β, D2 μ ν α β = D2 μ ν β α) ∧
      ((x 1) ^ 2 + (x 2) ^ 2 + u ^ 2 - 1 = 0) ∧
      (∀ a b : Fin 4, s * D1 a b 0 + (x 1) * D1 a b 1 + (x 2) * D1 a b 2 + u * D1 a b 3 = 0) ∧
      (∀ a b c : Fin 4,
        D1 a b c + s * D2 a b c 0 + (x 1) * D2 a b c 1 + (x 2) * D2 a b c 2 + u * D2 a b c 3 = 0) := by
    intro s u hs hu φ
    have huIcc : u ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hu
    have hx : unitRadiusEmbed s u φ ∈ SelfSimilarDoubleConeInterior :=
      unitRadiusEmbed_mem_selfSimilarDoubleConeInterior hs huIcc φ
    refine ⟨fun μ ν => jetHWithin_symm hsym (selfSimilarDoubleConeInterior_subset hx) μ ν,
      fun μ ν α => jetD1Within_symm_on_interior hsym hx μ ν α,
      fun μ ν α β => jetD2Within_symm_on_interior hsym hx μ ν α β,
      fun μ ν α β => jetD2Within_comm_on_interior hC2 hx μ ν α β,
      sphere_rel_unitRadiusEmbed s huIcc φ, ?_, ?_⟩
    · intro a b
      have he1 := euler_first_order_on_interior hhom hx a b
      rw [Fin.sum_univ_four] at he1
      unfold jetD1Within
      rw [partialDerivWithin_eq_partialDeriv_on_interior _ 0 hx,
        partialDerivWithin_eq_partialDeriv_on_interior _ 1 hx,
        partialDerivWithin_eq_partialDeriv_on_interior _ 2 hx,
        partialDerivWithin_eq_partialDeriv_on_interior _ 3 hx]
      have hx0 : unitRadiusEmbed s u φ 0 = s := rfl
      have hx3 : unitRadiusEmbed s u φ 3 = u := rfl
      rw [hx0, hx3] at he1
      linarith
    · intro a b c
      have he2 := euler_second_order_on_interior hC2 hhom hx a b c
      rw [Fin.sum_univ_four] at he2
      unfold jetD1Within jetD2Within
      rw [partialDerivWithin_eq_partialDeriv_on_interior _ c hx,
        partialDerivWithin_second_eq_on_interior _ c 0 hx,
        partialDerivWithin_second_eq_on_interior _ c 1 hx,
        partialDerivWithin_second_eq_on_interior _ c 2 hx,
        partialDerivWithin_second_eq_on_interior _ c 3 hx]
      have hx0 : unitRadiusEmbed s u φ 0 = s := rfl
      have hx3 : unitRadiusEmbed s u φ 3 = u := rfl
      rw [hx0, hx3] at he2
      linarith
  have h13_avg : ∀ s ∈ Set.Icc (-1 : ℝ) 1, sphereAvg F_lhs13 s = sphereAvg F_ax13 s := by
    refine sphereAvg_eq_of_divergence hL13_cont hA13_cont (cj_phiU13 hC2) (cj_psi13 hC2)
      (fun s _ φ => phiU13_at_one s φ hC2) (fun s _ φ => phiU13_at_neg_one s φ hC2) ?_
    intro s hs u hu φ
    rcases hE_setup hs hu φ with ⟨hHs, hD1s, hD2s, hD2c, hsp, hE1, hE2⟩
    have hx : unitRadiusEmbed s u φ ∈ SelfSimilarDoubleConeInterior :=
      unitRadiusEmbed_mem_selfSimilarDoubleConeInterior hs (Set.Ioo_subset_Icc_self hu) φ
    have hR_eq : R (unitRadiusEmbed s u φ) = linRicJet (jetD2Within h (unitRadiusEmbed s u φ)) := by
      ext α β; exact linearizedRicciWithin_eq_linRicJet_on_interior hC2 hx α β
    have hL_eq : F_lhs13 s u φ =
        lhs13Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
          (jetD2Within h (unitRadiusEmbed s u φ)) := by
      dsimp [F_lhs13, lhs13Jet, bilinearEval, bilJet]
      rw [hR_eq]
      have hv1 : (![0, unitRadiusEmbed s u φ 1, unitRadiusEmbed s u φ 2,
          unitRadiusEmbed s u φ 3] : Spacetime4) =
          erJet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u := by
        ext i; fin_cases i <;> rfl
      have hv2 : azimuthalKillingVec (unitRadiusEmbed s u φ) =
          ephJet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) := by
        ext i; fin_cases i <;> rfl
      rw [hv1, hv2]
    have hrem := jetRem13_eq_zero s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
      (jetHWithin h (unitRadiusEmbed s u φ))
      (jetD1Within h (unitRadiusEmbed s u φ))
      (jetD2Within h (unitRadiusEmbed s u φ))
      hHs hD1s hD2s hD2c hsp hE1 hE2
    unfold jetRem13 at hrem
    rw [hL_eq, cj_phiU13_pj, cj_psi13_pj]
    have hx0 : unitRadiusEmbed s u φ 0 = s := rfl
    have hx3 : unitRadiusEmbed s u φ 3 = u := rfl
    rw [hx0, hx3]
    dsimp [F_ax13]
    linarith
  have h23_avg : ∀ s ∈ Set.Icc (-1 : ℝ) 1, sphereAvg F_lhs23 s = sphereAvg F_ax23 s := by
    refine sphereAvg_eq_of_divergence hL23_cont hA23_cont (cj_phiU23 hC2) (cj_psi23 hC2)
      (fun s _ φ => phiU23_at_one s φ hC2) (fun s _ φ => phiU23_at_neg_one s φ hC2) ?_
    intro s hs u hu φ
    rcases hE_setup hs hu φ with ⟨hHs, hD1s, hD2s, hD2c, hsp, hE1, hE2⟩
    have hx : unitRadiusEmbed s u φ ∈ SelfSimilarDoubleConeInterior :=
      unitRadiusEmbed_mem_selfSimilarDoubleConeInterior hs (Set.Ioo_subset_Icc_self hu) φ
    have hR_eq : R (unitRadiusEmbed s u φ) = linRicJet (jetD2Within h (unitRadiusEmbed s u φ)) := by
      ext α β; exact linearizedRicciWithin_eq_linRicJet_on_interior hC2 hx α β
    have hL_eq : F_lhs23 s u φ =
        lhs23Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
          (jetD2Within h (unitRadiusEmbed s u φ)) := by
      dsimp [F_lhs23, lhs23Jet, bilinearEval, bilJet]
      rw [hR_eq]
      have hv1 : (![0, -unitRadiusEmbed s u φ 3 * unitRadiusEmbed s u φ 1,
          -unitRadiusEmbed s u φ 3 * unitRadiusEmbed s u φ 2,
          1 - unitRadiusEmbed s u φ 3 ^ 2] : Spacetime4) =
          duSJet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u := by
        ext i; fin_cases i <;> rfl
      have hv2 : azimuthalKillingVec (unitRadiusEmbed s u φ) =
          ephJet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) := by
        ext i; fin_cases i <;> rfl
      rw [hv1, hv2]
    have hrem := jetRem23_eq_zero s (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
      (jetHWithin h (unitRadiusEmbed s u φ))
      (jetD1Within h (unitRadiusEmbed s u φ))
      (jetD2Within h (unitRadiusEmbed s u φ))
      hHs hD1s hD2s hD2c hsp hE1 hE2
    unfold jetRem23 at hrem
    rw [hL_eq, cj_phiU23_pj, cj_psi23_pj]
    have hx0 : unitRadiusEmbed s u φ 0 = s := rfl
    have hx3 : unitRadiusEmbed s u φ 3 = u := rfl
    rw [hx0, hx3]
    dsimp [F_ax23]
    linarith
  -- Identify `r13Proj` and `r23Proj` inside `axialLambdaIBP R` with `sphereAvg F_lhs13` and `sphereAvg F_lhs23`:
  have hr13_def : ∀ s : ℝ,
      ((5 / 12 : ℝ) * ∫ u in (-1 : ℝ)..1,
        (-3 * u) * azimuthalAvg (fun φ =>
          let x := unitRadiusEmbed s u φ
          bilinearEval (R x) ![0, x 1, x 2, x 3] (azimuthalKillingVec x))) =
      sphereAvg F_lhs13 s := by
    intro s
    unfold sphereAvg azimuthalAvg
    dsimp [F_lhs13]
    rw [← intervalIntegral.integral_const_mul (5 / 12 : ℝ)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hpull : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (5 / 12 : ℝ) * (-3 * u) *
          bilinearEval (R (unitRadiusEmbed s u φ))
            ![0, unitRadiusEmbed s u φ 1, unitRadiusEmbed s u φ 2, unitRadiusEmbed s u φ 3]
            (azimuthalKillingVec (unitRadiusEmbed s u φ))) =
        ((5 / 12 : ℝ) * (-3 * u)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          bilinearEval (R (unitRadiusEmbed s u φ))
            ![0, unitRadiusEmbed s u φ 1, unitRadiusEmbed s u φ 2, unitRadiusEmbed s u φ 3]
            (azimuthalKillingVec (unitRadiusEmbed s u φ)) :=
      intervalIntegral.integral_const_mul ((5 / 12 : ℝ) * (-3 * u)) _
    rw [hpull]
    ring
  have hr23_def : ∀ s : ℝ,
      ((5 / 48 : ℝ) * ∫ u in (-1 : ℝ)..1,
        (3 : ℝ) * azimuthalAvg (fun φ =>
          let x := unitRadiusEmbed s u φ
          bilinearEval (R x) ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2]
            (azimuthalKillingVec x))) =
      sphereAvg F_lhs23 s := by
    intro s
    unfold sphereAvg azimuthalAvg
    dsimp [F_lhs23]
    rw [← intervalIntegral.integral_const_mul (5 / 48 : ℝ)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hpull : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (5 / 48 : ℝ) * (3 : ℝ) *
          bilinearEval (R (unitRadiusEmbed s u φ))
            ![0, -unitRadiusEmbed s u φ 3 * unitRadiusEmbed s u φ 1,
              -unitRadiusEmbed s u φ 3 * unitRadiusEmbed s u φ 2,
              1 - unitRadiusEmbed s u φ 3 ^ 2]
            (azimuthalKillingVec (unitRadiusEmbed s u φ))) =
        ((5 / 48 : ℝ) * (3 : ℝ)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          bilinearEval (R (unitRadiusEmbed s u φ))
            ![0, -unitRadiusEmbed s u φ 3 * unitRadiusEmbed s u φ 1,
              -unitRadiusEmbed s u φ 3 * unitRadiusEmbed s u φ 2,
              1 - unitRadiusEmbed s u φ 3 ^ 2]
            (azimuthalKillingVec (unitRadiusEmbed s u φ)) :=
      intervalIntegral.integral_const_mul ((5 / 48 : ℝ) * (3 : ℝ)) _
    rw [hpull]
    ring
  -- Swap `∫_s` and `sphereAvg`, then annihilate pointwise for every `(u, φ)`:
  change axialLambdaIBP R = 0
  unfold axialLambdaIBP
  dsimp only []
  simp_rw [hr13_def, hr23_def]
  have hle_s : (-1 : ℝ) ≤ 1 := by norm_num
  have hm_pos1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hm_neg1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  rw [h23_avg 1 hm_pos1, h23_avg (-1) hm_neg1]
  let F_comb : ℝ → ℝ → ℝ → ℝ := fun s u φ =>
    legendreP2 s * F_ax13 s u φ + ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) * F_ax23 s u φ
  have hw1_cont : ContOnCube (fun s _ _ => legendreP2 s) := by
    unfold legendreP2
    exact (((ContOnCube.const 3).mul (ContOnCube.s.mul ContOnCube.s)).sub
      (ContOnCube.const 1)).mul (ContOnCube.const (1 / 2 : ℝ)) |> fun h => by
      convert h using 1; funext s u φ; ring
  have hw2_cont : ContOnCube (fun s _ _ => (9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) := by
    exact ((((ContOnCube.const 9).mul (ContOnCube.s.mul ContOnCube.s)).sub
      (ContOnCube.const 1)).mul (ContOnCube.const (1 / 2 : ℝ))).sub
      ((ContOnCube.const 2).mul hw1_cont) |> fun h => by
      convert h using 1; funext s u φ; ring
  have hFcomb_cont : ContOnCube F_comb :=
    (hw1_cont.mul hA13_cont).add (hw2_cont.mul hA23_cont)
  have hint_eq : (∫ s in (-1 : ℝ)..1,
      (legendreP2 s * sphereAvg F_lhs13 s +
        ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) * sphereAvg F_lhs23 s)) =
      ∫ s in (-1 : ℝ)..1, sphereAvg F_comb s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hle_s] at hs
    rw [h13_avg s hs, h23_avg s hs]
    dsimp [F_comb]
    rw [(hw1_cont.mul hA13_cont).sphereAvg_add (hw2_cont.mul hA23_cont) hs,
      sphereAvg_s_mul legendreP2 F_ax13 s,
      sphereAvg_s_mul (fun t => (9 * t ^ 2 - 1) / 2 - 2 * legendreP2 t) F_ax23 s]
  rw [hint_eq, hFcomb_cont.integral_sphereAvg_swap]
  let F_bd : ℝ → ℝ → ℝ → ℝ := fun _ u φ => F_ax23 1 u φ + F_ax23 (-1) u φ
  have hbd1_cont : ContOnCube (fun _ u φ => F_ax23 1 u φ) := hA23_cont.fix_s hm_pos1
  have hbd2_cont : ContOnCube (fun _ u φ => F_ax23 (-1) u φ) := hA23_cont.fix_s hm_neg1
  have hbd_eq : sphereAvg F_ax23 1 + sphereAvg F_ax23 (-1) = sphereAvg F_bd 0 := by
    have h1 : sphereAvg F_ax23 1 = sphereAvg (fun _ u φ => F_ax23 1 u φ) 0 := rfl
    have h2 : sphereAvg F_ax23 (-1) = sphereAvg (fun _ u φ => F_ax23 (-1) u φ) 0 := rfl
    rw [h1, h2, ← hbd1_cont.sphereAvg_add hbd2_cont ⟨by norm_num, by norm_num⟩]
  have hint_cube : ContOnCube (fun _ u φ => ∫ s in (-1 : ℝ)..1, F_comb s u φ) :=
    hFcomb_cont.integral_s
  change sphereAvg (fun _ u φ => ∫ s in (-1 : ℝ)..1, F_comb s u φ) 0 -
    (sphereAvg F_ax23 1 + sphereAvg F_ax23 (-1)) = 0
  rw [hbd_eq, ← hint_cube.sphereAvg_sub (hbd1_cont.add hbd2_cont) ⟨by norm_num, by norm_num⟩]
  -- Now prove the inner 1D `s`-expression vanishes for every `(u, φ) ∈ [-1, 1] × [0, 2π]`:
  have hle_phi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  unfold sphereAvg
  refine (intervalIntegral.integral_congr fun u hu => ?_).trans intervalIntegral.integral_zero
  rw [Set.uIcc_of_le hle_s] at hu
  unfold azimuthalAvg
  suffices hphi_zero : (∫ φ in (0 : ℝ)..(2 * Real.pi),
      ((∫ s in (-1 : ℝ)..1, F_comb s u φ) - F_bd 0 u φ)) = 0 by
    rw [hphi_zero, mul_zero]
  refine (intervalIntegral.integral_congr fun φ hφ => ?_).trans intervalIntegral.integral_zero
  rw [Set.uIcc_of_le hle_phi] at hφ
  let dh₀ : ℝ → ℝ := fun s =>
    (5 / 12 : ℝ) * (-3 * u) * ((cj_ds_a0 hC2).pj (unitRadiusEmbed s u φ)).val
  let d2h₀ : ℝ → ℝ := fun s =>
    (5 / 12 : ℝ) * (-3 * u) * dsPJ ((cj_ds_a0 hC2).pj (unitRadiusEmbed s u φ))
  let h₁ : ℝ → ℝ := fun s =>
    (5 / 12 : ℝ) * (-3 * u) * ((cj_a1 hC2).pj (unitRadiusEmbed s u φ)).val
  let dh₁ : ℝ → ℝ := fun s =>
    (5 / 12 : ℝ) * (-3 * u) * ((cj_ds_a1 hC2).pj (unitRadiusEmbed s u φ)).val
  let d2h₁ : ℝ → ℝ := fun s =>
    (5 / 12 : ℝ) * (-3 * u) * dsPJ ((cj_ds_a1 hC2).pj (unitRadiusEmbed s u φ))
  let dh₂ : ℝ → ℝ := fun s =>
    (-(5 / 48 : ℝ) * 3) * ((cj_ds_a2 hC2).pj (unitRadiusEmbed s u φ)).val
  let d2h₂ : ℝ → ℝ := fun s =>
    (-(5 / 48 : ℝ) * 3) * dsPJ ((cj_ds_a2 hC2).pj (unitRadiusEmbed s u φ))
  have h13_pt : ∀ s : ℝ, F_ax13 s u φ = axialDRic13Explicit dh₀ d2h₀ h₁ d2h₁ dh₂ s := by
    intro s
    dsimp [F_ax13, ax13Jet, axialDRic13Explicit, dh₀, d2h₀, h₁, d2h₁, dh₂,
      dh0Jet, d2h0Jet, h1Jet, d2h1Jet, dh2Jet]
    have e1 : ((cj_ds_a0 hC2).pj (unitRadiusEmbed s u φ)).val =
        d1a0Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2)
          (jetD1Within h (unitRadiusEmbed s u φ)) :=
      cj_ds_a0_val_eq _ _ _ (jetD2Within h (unitRadiusEmbed s u φ))
    have e2 : dsPJ ((cj_ds_a0 hC2).pj (unitRadiusEmbed s u φ)) =
        d2s_a0Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2)
          (jetD2Within h (unitRadiusEmbed s u φ)) :=
      cj_ds_a0_dsPJ_eq _ _ (jetD1Within h (unitRadiusEmbed s u φ)) _
    have e3 : ((cj_a1 hC2).pj (unitRadiusEmbed s u φ)).val =
        a1Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
          (jetHWithin h (unitRadiusEmbed s u φ)) :=
      cj_a1_val_eq _ _ _ _ (jetD1Within h (unitRadiusEmbed s u φ))
    have e4 : dsPJ ((cj_ds_a1 hC2).pj (unitRadiusEmbed s u φ)) =
        d2s_a1Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
          (jetD2Within h (unitRadiusEmbed s u φ)) :=
      cj_ds_a1_dsPJ_eq _ _ _ (jetD1Within h (unitRadiusEmbed s u φ)) _
    have e5 : ((cj_ds_a2 hC2).pj (unitRadiusEmbed s u φ)).val =
        d1a2Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
          (jetD1Within h (unitRadiusEmbed s u φ)) :=
      cj_ds_a2_val_eq _ _ _ _ (jetD2Within h (unitRadiusEmbed s u φ))
    rw [e1, e2, e3, e4, e5]
  have h23_pt : ∀ s : ℝ, F_ax23 s u φ = axialR23ProjExplicit dh₀ h₁ dh₁ d2h₂ s := by
    intro s
    dsimp [F_ax23, ax23Jet, axialR23ProjExplicit, dh₀, h₁, dh₁, d2h₂,
      dh0Jet, h1Jet, dh1Jet, d2h2Jet]
    have e1 : ((cj_ds_a0 hC2).pj (unitRadiusEmbed s u φ)).val =
        d1a0Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2)
          (jetD1Within h (unitRadiusEmbed s u φ)) :=
      cj_ds_a0_val_eq _ _ _ (jetD2Within h (unitRadiusEmbed s u φ))
    have e3 : ((cj_a1 hC2).pj (unitRadiusEmbed s u φ)).val =
        a1Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
          (jetHWithin h (unitRadiusEmbed s u φ)) :=
      cj_a1_val_eq _ _ _ _ (jetD1Within h (unitRadiusEmbed s u φ))
    have e4 : ((cj_ds_a1 hC2).pj (unitRadiusEmbed s u φ)).val =
        d1a1Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
          (jetD1Within h (unitRadiusEmbed s u φ)) :=
      cj_ds_a1_val_eq _ _ _ _ (jetD2Within h (unitRadiusEmbed s u φ))
    have e5 : dsPJ ((cj_ds_a2 hC2).pj (unitRadiusEmbed s u φ)) =
        d2s_a2Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
          (jetD2Within h (unitRadiusEmbed s u φ)) :=
      cj_ds_a2_dsPJ_eq _ _ _ (jetD1Within h (unitRadiusEmbed s u φ)) _
    rw [e1, e3, e4, e5]
  have hcont_s : ∀ C : ConeJet1 h,
      ContinuousOn (fun s => (C.pj (unitRadiusEmbed s u φ)).val) (Set.Icc (-1 : ℝ) 1) :=
    fun C => (ContOnCube.embed C.contOn).continuousOn_s hu hφ
  have hprim_cont : ContinuousOn (axialAdjointPrimitiveExplicit dh₀ h₁ dh₁ dh₂)
      (Set.Icc (-1 : ℝ) 1) := by
    unfold axialAdjointPrimitiveExplicit
    have hp1 : ContinuousOn (fun s : ℝ => s * (3 * s ^ 2 - 5) / 4) (Set.Icc (-1 : ℝ) 1) :=
      ( by fun_prop : Continuous (fun s : ℝ => s * (3 * s ^ 2 - 5) / 4) ).continuousOn
    have hp2 : ContinuousOn (fun s : ℝ => s * (3 * s ^ 2 - 1) / 4) (Set.Icc (-1 : ℝ) 1) :=
      ( by fun_prop : Continuous (fun s : ℝ => s * (3 * s ^ 2 - 1) / 4) ).continuousOn
    have hp3 : ContinuousOn (fun s : ℝ => (3 * s ^ 2 - 1) / 4) (Set.Icc (-1 : ℝ) 1) :=
      ( by fun_prop : Continuous (fun s : ℝ => (3 * s ^ 2 - 1) / 4) ).continuousOn
    have hp4 : ContinuousOn (fun s : ℝ => (3 * s ^ 4 - 2 * s ^ 2 - 1) / 4) (Set.Icc (-1 : ℝ) 1) :=
      ( by fun_prop : Continuous (fun s : ℝ => (3 * s ^ 4 - 2 * s ^ 2 - 1) / 4) ).continuousOn
    exact (((hp1.mul (continuousOn_const.mul (hcont_s (cj_a1 hC2)))).add
      (hp2.mul (continuousOn_const.mul (hcont_s (cj_ds_a0 hC2))))).add
      (hp3.mul (continuousOn_const.mul (hcont_s (cj_ds_a1 hC2))))).add
      (hp4.mul (continuousOn_const.mul (hcont_s (cj_ds_a2 hC2))))
  have hprim_deriv : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (axialAdjointPrimitiveExplicit dh₀ h₁ dh₁ dh₂) (F_comb s u φ) s := by
    intro s hs
    have hd_dh0 : HasDerivAt dh₀ (d2h₀ s) s :=
      ((cj_ds_a0 hC2).hasDerivAt_s hs hu φ).const_mul ((5 / 12 : ℝ) * (-3 * u))
    have hd_h1 : HasDerivAt h₁ (dh₁ s) s := by
      have hd := ((cj_a1 hC2).hasDerivAt_s hs hu φ).const_mul ((5 / 12 : ℝ) * (-3 * u))
      refine hd.congr_deriv ?_
      dsimp [dh₁]
      congr 1
      have e1 : dsPJ ((cj_a1 hC2).pj (unitRadiusEmbed s u φ)) =
          d1a1Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
            (jetD1Within h (unitRadiusEmbed s u φ)) :=
        cj_a1_dsPJ_eq _ _ _ (jetHWithin h (unitRadiusEmbed s u φ)) _
      have e2 : ((cj_ds_a1 hC2).pj (unitRadiusEmbed s u φ)).val =
          d1a1Jet (unitRadiusEmbed s u φ 1) (unitRadiusEmbed s u φ 2) u
            (jetD1Within h (unitRadiusEmbed s u φ)) :=
        cj_ds_a1_val_eq _ _ _ _ (jetD2Within h (unitRadiusEmbed s u φ))
      rw [e1, e2]
    have hd_dh1 : HasDerivAt dh₁ (d2h₁ s) s :=
      ((cj_ds_a1 hC2).hasDerivAt_s hs hu φ).const_mul ((5 / 12 : ℝ) * (-3 * u))
    have hd_dh2 : HasDerivAt dh₂ (d2h₂ s) s :=
      ((cj_ds_a2 hC2).hasDerivAt_s hs hu φ).const_mul (-(5 / 48 : ℝ) * 3)
    have htot := hasDerivAt_axialAdjointPrimitiveExplicit hd_dh0 hd_h1 hd_dh1 hd_dh2
    refine htot.congr_deriv ?_
    dsimp [F_comb]
    rw [h13_pt s, h23_pt s]
  have hint_s : IntervalIntegrable (fun s => F_comb s u φ) volume (-1 : ℝ) 1 :=
    intervalIntegrable_of_continuousOn_Icc hle_s (hFcomb_cont.continuousOn_s hu hφ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle_s hprim_cont hprim_deriv hint_s]
  dsimp [F_bd]
  rw [h23_pt 1, h23_pt (-1)]
  exact axialAdjointPrimitiveExplicit_boundary_cancel dh₀ h₁ dh₁ dh₂ d2h₂

theorem axialLambdaIBP_congr_on_cone {R₁ R₂ : Spacetime4 → MetricTensor4}
    (heq : ∀ x ∈ SelfSimilarDoubleCone, R₁ x = R₂ x) :
    axialLambdaIBP R₁ = axialLambdaIBP R₂ := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hr13 : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      ((5 / 12 : ℝ) * ∫ u in (-1 : ℝ)..1,
        (-3 * u) * azimuthalAvg (fun φ =>
          let x := unitRadiusEmbed s u φ
          bilinearEval (R₁ x) ![0, x 1, x 2, x 3] (azimuthalKillingVec x))) =
      ((5 / 12 : ℝ) * ∫ u in (-1 : ℝ)..1,
        (-3 * u) * azimuthalAvg (fun φ =>
          let x := unitRadiusEmbed s u φ
          bilinearEval (R₂ x) ![0, x 1, x 2, x 3] (azimuthalKillingVec x))) := by
    intro s hs
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hle] at hu
    congr 1
    unfold azimuthalAvg
    congr 1
    refine intervalIntegral.integral_congr fun φ _ => ?_
    dsimp
    rw [heq _ (unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ)]
  have hr23 : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      ((5 / 48 : ℝ) * ∫ u in (-1 : ℝ)..1,
        (3 : ℝ) * azimuthalAvg (fun φ =>
          let x := unitRadiusEmbed s u φ
          bilinearEval (R₁ x) ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2]
            (azimuthalKillingVec x))) =
      ((5 / 48 : ℝ) * ∫ u in (-1 : ℝ)..1,
        (3 : ℝ) * azimuthalAvg (fun φ =>
          let x := unitRadiusEmbed s u φ
          bilinearEval (R₂ x) ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2]
            (azimuthalKillingVec x))) := by
    intro s hs
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hle] at hu
    congr 1
    unfold azimuthalAvg
    congr 1
    refine intervalIntegral.integral_congr fun φ _ => ?_
    dsimp
    rw [heq _ (unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ)]
  unfold axialLambdaIBP
  dsimp
  rw [hr23 1 ⟨by norm_num, le_rfl⟩, hr23 (-1) ⟨le_rfl, by norm_num⟩]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le hle] at hs
  rw [hr13 s hs, hr23 s hs]

/-- Ambient corollary on `{x ∈ ℝ⁴ : 0 < spatialRadiusSq x}`: for every `C²` symmetric
degree-0-homogeneous (`L_K h = 2 h`) `4 × 4` Cartesian metric perturbation `h` on `{r > 0}`,
`axialLambdaIBP (linearizedRicci h) = 0`. -/
theorem axialLambdaIBP_linearizedRicci_eq_zero
    (h : Spacetime4 → MetricTensor4)
    (hC2 : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν)
      {x : Spacetime4 | 0 < spatialRadiusSq x})
    (hsym : ∀ x : Spacetime4, 0 < spatialRadiusSq x → (h x).IsSymm)
    (hhom : ∀ x : Spacetime4, 0 < spatialRadiusSq x →
      lieDerivMetric homotheticVec h x = (2 : ℝ) • h x) :
    axialLambdaIBP (linearizedRicci h) = 0 := by
  have hU_open : IsOpen {x : Spacetime4 | 0 < spatialRadiusSq x} := by
    have hc : Continuous spatialRadiusSq := by unfold spatialRadiusSq; fun_prop
    exact isOpen_lt continuous_const hc
  have hC2_cone : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => h x μ ν) SelfSimilarDoubleCone :=
    fun μ ν => (hC2 μ ν).mono fun _ hx => hx.1
  have hpd1 : ∀ μ ν α : Fin 4, ∀ x ∈ SelfSimilarDoubleCone,
      partialDerivWithin SelfSimilarDoubleCone (fun y => h y μ ν) α x =
        partialDeriv (fun y => h y μ ν) α x := by
    intro μ ν α x hx
    have hdiff : DifferentiableAt ℝ (fun y => h y μ ν) x :=
      ((hC2 μ ν).contDiffAt (hU_open.mem_nhds hx.1)).differentiableAt (by norm_num)
    rw [partialDerivWithin, partialDeriv,
      hdiff.fderivWithin (uniqueDiffOn_selfSimilarDoubleCone x hx)]
  have hhom_cone : ∀ x ∈ SelfSimilarDoubleCone,
      lieDerivMetricWithin SelfSimilarDoubleCone homotheticVec h x = (2 : ℝ) • h x := by
    intro x hx
    rw [← hhom x hx.1]
    ext μ ν
    simp only [lieDerivMetricWithin, lieDerivMetric, Matrix.of_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hv_diff : ∀ β : Fin 4, DifferentiableAt ℝ (fun y : Spacetime4 => homotheticVec y β) x :=
      fun β => differentiableAt_coord β x
    have hvp : ∀ β σ : Fin 4,
        partialDerivWithin SelfSimilarDoubleCone (fun y => homotheticVec y β) σ x =
          partialDeriv (fun y => homotheticVec y β) σ x := by
      intro β σ
      rw [partialDerivWithin, partialDeriv,
        (hv_diff β).fderivWithin (uniqueDiffOn_selfSimilarDoubleCone x hx)]
    rw [hpd1 μ ν α x hx, hvp α μ, hvp α ν]
  have hchr_eq : ∀ γ α β : Fin 4,
      Set.EqOn (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone h y γ α β)
        (fun y => linearizedChristoffel h y γ α β) SelfSimilarDoubleCone := by
    intro γ α β y hy
    dsimp only []
    unfold linearizedChristoffelWithin linearizedChristoffel
    congr 1
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [hpd1 δ β α y hy, hpd1 δ α β y hy, hpd1 α β δ y hy]
  have hR_eq : ∀ x ∈ SelfSimilarDoubleCone,
      linearizedRicci h x = linearizedRicciWithin SelfSimilarDoubleCone h x := by
    intro x hx
    have hd1_diff : ∀ μ ν ρ : Fin 4,
        DifferentiableAt ℝ (fun y => partialDeriv (fun z => h z μ ν) ρ y) x := by
      intro μ ν ρ
      have hF : ContDiffAt ℝ 2 (fun z => h z μ ν) x :=
        (hC2 μ ν).contDiffAt (hU_open.mem_nhds hx.1)
      let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (Pi.single ρ (1 : ℝ))
      exact L.differentiableAt.comp x
        ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    have hchr_diff : ∀ γ σ τ : Fin 4,
        DifferentiableAt ℝ (fun y => linearizedChristoffel h y γ σ τ) x := by
      intro γ σ τ
      unfold linearizedChristoffel
      refine (differentiableAt_const _).fun_mul ?_
      have hsum : (fun y => ∑ δ : Fin 4, minkowskiMetric γ δ *
          (partialDeriv (fun z => h z δ τ) σ y + partialDeriv (fun z => h z δ σ) τ y -
            partialDeriv (fun z => h z σ τ) δ y)) =
          fun y =>
            ((minkowskiMetric γ 0 * (partialDeriv (fun z => h z 0 τ) σ y +
                partialDeriv (fun z => h z 0 σ) τ y - partialDeriv (fun z => h z σ τ) 0 y) +
              minkowskiMetric γ 1 * (partialDeriv (fun z => h z 1 τ) σ y +
                partialDeriv (fun z => h z 1 σ) τ y - partialDeriv (fun z => h z σ τ) 1 y)) +
              minkowskiMetric γ 2 * (partialDeriv (fun z => h z 2 τ) σ y +
                partialDeriv (fun z => h z 2 σ) τ y - partialDeriv (fun z => h z σ τ) 2 y)) +
              minkowskiMetric γ 3 * (partialDeriv (fun z => h z 3 τ) σ y +
                partialDeriv (fun z => h z 3 σ) τ y - partialDeriv (fun z => h z σ τ) 3 y) := by
        funext y; rw [Fin.sum_univ_four]
      rw [hsum]
      have ht : ∀ δ : Fin 4, DifferentiableAt ℝ (fun y =>
          minkowskiMetric γ δ * (partialDeriv (fun z => h z δ τ) σ y +
            partialDeriv (fun z => h z δ σ) τ y - partialDeriv (fun z => h z σ τ) δ y)) x :=
        fun δ => (differentiableAt_const _).fun_mul
          (((hd1_diff δ τ σ).fun_add (hd1_diff δ σ τ)).fun_sub (hd1_diff σ τ δ))
      exact (((ht 0).fun_add (ht 1)).fun_add (ht 2)).fun_add (ht 3)
    ext α β
    simp only [linearizedRicci, linearizedRicciWithin, Matrix.of_apply]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hp1 : partialDerivWithin SelfSimilarDoubleCone
        (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone h y γ α β) γ x =
        partialDeriv (fun y => linearizedChristoffel h y γ α β) γ x := by
      unfold partialDerivWithin partialDeriv
      rw [fderivWithin_congr (hchr_eq γ α β) (hchr_eq γ α β hx),
        (hchr_diff γ α β).fderivWithin (uniqueDiffOn_selfSimilarDoubleCone x hx)]
    have hp2 : partialDerivWithin SelfSimilarDoubleCone
        (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone h y γ α γ) β x =
        partialDeriv (fun y => linearizedChristoffel h y γ α γ) β x := by
      unfold partialDerivWithin partialDeriv
      rw [fderivWithin_congr (hchr_eq γ α γ) (hchr_eq γ α γ hx),
        (hchr_diff γ α γ).fderivWithin (uniqueDiffOn_selfSimilarDoubleCone x hx)]
    rw [hp1, hp2]
  rw [axialLambdaIBP_congr_on_cone hR_eq]
  exact axialLambdaIBP_linearizedRicciWithin_eq_zero h hC2_cone
    (fun x hx => hsym x hx.1) hhom_cone

end

end TruthMines.SelfSimilarVacuumTwist
