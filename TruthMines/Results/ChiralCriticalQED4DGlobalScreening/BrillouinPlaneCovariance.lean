/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteBrillouinLimit
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory.Bott
import Mathlib.MeasureTheory.Integral.Pi

/-! # Infinite-volume free Maxwell single-plane Parseval bounds -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Set MeasureTheory
open scoped ComplexConjugate ENNReal
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory

def brillouinPhaseZ4 (q : Fin 4 → ℝ) (x : SiteZ4) : ℂ :=
  Complex.exp (-((∑ γ : Fin 4, q γ * (x γ : ℝ) : ℝ):ℂ)*Complex.I)

def brillouinScalarFourier (supp : Finset SiteZ4) (g : SiteZ4 → ℝ)
    (q : Fin 4 → ℝ) : ℂ :=
  ∑ x ∈ supp, (g x : ℂ) * brillouinPhaseZ4 q x

theorem isCompact_brillouinZone4D : IsCompact brillouinZone4D := by
  unfold brillouinZone4D
  exact isCompact_univ_pi fun _ => isCompact_Icc

theorem continuous_brillouinPhaseZ4 (x : SiteZ4) :
    Continuous (fun q => brillouinPhaseZ4 q x) := by
  unfold brillouinPhaseZ4
  fun_prop

theorem continuous_brillouinScalarFourier (supp : Finset SiteZ4) (g : SiteZ4 → ℝ) :
    Continuous (brillouinScalarFourier supp g) := by
  unfold brillouinScalarFourier brillouinPhaseZ4
  fun_prop

theorem brillouinPhaseZ4_mul_star (q : Fin 4 → ℝ) (x y : SiteZ4) :
    brillouinPhaseZ4 q x * star (brillouinPhaseZ4 q y) = brillouinPhaseZ4 q (x-y) := by
  unfold brillouinPhaseZ4
  rw [show star (Complex.exp (-((∑ γ : Fin 4, q γ * (y γ : ℝ) : ℝ):ℂ)*Complex.I)) =
      Complex.exp (((∑ γ : Fin 4, q γ * (y γ : ℝ) : ℝ):ℂ)*Complex.I) by
    rw [← starRingEnd_apply,← Complex.exp_conj]
    simp]
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.sub_apply,Int.cast_sub,mul_sub,Finset.sum_sub_distrib,Complex.ofReal_sub]
  ring

/-- Integer-character orthogonality for the actual four-dimensional
Brillouin box, by finite product Fubini and one-dimensional Fourier
orthogonality. -/
theorem integral_brillouinPhaseZ4 (x : SiteZ4) :
    ∫ q in brillouinZone4D, brillouinPhaseZ4 q x = if x=0 then (2*Real.pi:ℂ)^4 else 0 := by
  have he (q : Fin 4 → ℝ) : brillouinPhaseZ4 q x =
      ∏ μ : Fin 4, Complex.exp ((-(x μ):ℂ)*(q μ:ℂ)*Complex.I) := by
    unfold brillouinPhaseZ4
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [← Finset.sum_mul, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro μ _
    ring
  simp_rw [he]
  unfold brillouinZone4D
  change ∫ q, (∏ μ : Fin 4, Complex.exp ((-(x μ):ℂ)*(q μ:ℂ)*Complex.I))
    ∂((Measure.pi fun _ : Fin 4 => (volume : Measure ℝ)).restrict
      (Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi))) = _
  rw [Measure.restrict_pi_pi,MeasureTheory.integral_fintype_prod_eq_prod (fun μ (t : ℝ) => Complex.exp ((-(x μ):ℂ)*(t:ℂ)*Complex.I))]
  have hh (μ : Fin 4) :
      (∫ t in Set.Icc (-Real.pi) Real.pi, Complex.exp ((-(x μ):ℂ)*(t:ℂ)*Complex.I)) =
        if x μ=0 then (2*Real.pi:ℂ) else 0 := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] :
        -Real.pi ≤ Real.pi)]
    simpa only [Int.cast_neg,neg_eq_zero] using Bott.integral_exp_int_mul_I (-(x μ))
  simp_rw [hh]
  by_cases hx : x=0
  · simp [hx]
  · obtain ⟨μ,hμ⟩ : ∃ μ, x μ ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ μ) (by simp [hμ]),ite_eq_right hx]

/-- Exact Parseval identity for a finitely supported real sequence
on the integer lattice. -/
theorem brillouinScalarFourier_parseval (supp : Finset SiteZ4) (g : SiteZ4 → ℝ) :
    ((2*Real.pi)^4)⁻¹ * ∫ q in brillouinZone4D,
      Complex.normSq (brillouinScalarFourier supp g q) = ∑ x∈supp,(g x)^2 := by
  have he (q : Fin 4 → ℝ) : (Complex.normSq (brillouinScalarFourier supp g q):ℂ) =
      ∑ x∈supp, ∑ y∈supp, (g x:ℂ)*(g y:ℂ)*brillouinPhaseZ4 q (x-y) := by
    rw [← Complex.mul_conj]
    unfold brillouinScalarFourier
    simp_rw [map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    change (↑(g x)*brillouinPhaseZ4 q x)*(↑(g y)*star (brillouinPhaseZ4 q y)) = _
    rw [show (↑(g x)*brillouinPhaseZ4 q x)*(↑(g y)*star (brillouinPhaseZ4 q y)) =
        ↑(g x)*↑(g y)*(brillouinPhaseZ4 q x*star (brillouinPhaseZ4 q y)) by ring,
      brillouinPhaseZ4_mul_star]
  have hi (x y : SiteZ4) : IntegrableOn (fun q => (g x:ℂ)*(g y:ℂ)*brillouinPhaseZ4 q (x-y))
      brillouinZone4D :=
    (continuous_const.mul (continuous_brillouinPhaseZ4 (x-y))).continuousOn.integrableOn_compact
      isCompact_brillouinZone4D
  have hI : (∫ q in brillouinZone4D, (Complex.normSq (brillouinScalarFourier supp g q):ℂ)) =
      (2*Real.pi:ℂ)^4 * ∑ x∈supp,(g x:ℂ)^2 := by
    simp_rw [he]
    rw [integral_finsetSum supp (fun x _ => integrable_finsetSum supp (fun y _ => hi x y))]
    simp_rw [integral_finsetSum supp (fun y _ => hi _ y),integral_const_mul,integral_brillouinPhaseZ4,
      sub_eq_zero]
    simp only [mul_ite,mul_zero]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.sum_ite_eq,hx,ite_true]
    ring
  rw [integral_complex_ofReal] at hI
  apply Complex.ofReal_injective
  push_cast
  rw [hI]
  have hp : (2*Real.pi:ℂ)^4 ≠ 0 := by exact_mod_cast (show (2*Real.pi)^4 ≠ 0 by positivity)
  simp [hp]

/-- Test supported in a single ordered plaquette plane. -/
def planePlaquetteTest (μ ν : Fin 4) (g : SiteZ4 → ℝ) : SiteZ4 → Fin 4 → Fin 4 → ℝ :=
  fun x i j => if i=μ ∧ j=ν then g x else 0

theorem antisymPlaquetteFourier_plane (supp : Finset SiteZ4) (g : SiteZ4 → ℝ)
    {μ ν : Fin 4} (hmn : μ≠ν) (q : Fin 4 → ℝ) (i j : Fin 4) :
    antisymPlaquetteFourierZ4 supp (planePlaquetteTest μ ν g) q i j =
      if i=μ ∧ j=ν then brillouinScalarFourier supp g q
      else if i=ν ∧ j=μ then -brillouinScalarFourier supp g q else 0 := by
  by_cases h1 : i=μ ∧ j=ν
  · obtain ⟨rfl,rfl⟩ := h1
    simp [antisymPlaquetteFourierZ4,planePlaquetteTest,brillouinScalarFourier,
      brillouinPhaseZ4,hmn,Ne.symm hmn]
  · by_cases h2 : i=ν ∧ j=μ
    · obtain ⟨rfl,rfl⟩ := h2
      simp [antisymPlaquetteFourierZ4,planePlaquetteTest,brillouinScalarFourier,
        brillouinPhaseZ4,hmn,Ne.symm hmn,← Finset.sum_neg_distrib,neg_mul]
    · have hh : ¬(j=μ ∧ i=ν) := fun h => h2 ⟨h.2,h.1⟩
      simp [antisymPlaquetteFourierZ4,planePlaquetteTest,h1,h2,hh]

def brillouinPlaneRatio (μ ν : Fin 4) (q : Fin 4 → ℝ) : ℝ :=
  (1/brillouinMomentumSq q) *
    (Complex.normSq (brillouinWavehat q μ) + Complex.normSq (brillouinWavehat q ν))

theorem brillouinPlaneRatio_le_one {μ ν : Fin 4} (hmn : μ≠ν) (q : Fin 4 → ℝ) :
    brillouinPlaneRatio μ ν q ≤ 1 := by
  unfold brillouinPlaneRatio
  by_cases hzero : brillouinMomentumSq q=0
  · simp [hzero]
  · have hp : 0 < brillouinMomentumSq q := lt_of_le_of_ne (brillouinMomentumSq_nonneg q) (Ne.symm hzero)
    rw [one_div,← div_eq_inv_mul]
    apply (div_le_one hp).mpr
    rw [brillouinMomentumSq_eq_sum_normSq]
    calc
      _ = ∑ j ∈ ({μ,ν} : Finset (Fin 4)),Complex.normSq (brillouinWavehat q j) := by simp [hmn]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => Complex.normSq_nonneg _)

theorem brillouinProjectedQuadratic_plane (supp : Finset SiteZ4) (g : SiteZ4 → ℝ)
    {μ ν : Fin 4} (hmn : μ≠ν) (q : Fin 4 → ℝ) :
    brillouinProjectedQuadratic q (antisymPlaquetteFourierZ4 supp (planePlaquetteTest μ ν g) q) =
      brillouinPlaneRatio μ ν q * Complex.normSq (brillouinScalarFourier supp g q) := by
  unfold brillouinProjectedQuadratic brillouinPlaneRatio
  have he (j : Fin 4) : (∑ i : Fin 4, star (brillouinWavehat q i)*
      antisymPlaquetteFourierZ4 supp (planePlaquetteTest μ ν g) q i j) =
      if j=ν then star (brillouinWavehat q μ)*brillouinScalarFourier supp g q
      else if j=μ then -(star (brillouinWavehat q ν)*brillouinScalarFourier supp g q) else 0 := by
    simp_rw [antisymPlaquetteFourier_plane supp g hmn]
    by_cases hj : j=ν
    · subst j
      simp only [Ne.symm hmn,and_false,and_true,ite_false,ite_true,mul_ite,mul_zero,
        Finset.sum_ite_eq']
      simp
    · by_cases hj' : j=μ
      · subst j
        simp [hmn,mul_ite,mul_neg,Finset.sum_ite_eq']
      · simp [hj,hj']
  simp_rw [he]
  have he' : (∑ j : Fin 4, Complex.normSq
    (if j=ν then star (brillouinWavehat q μ)*brillouinScalarFourier supp g q
    else if j=μ then -(star (brillouinWavehat q ν)*brillouinScalarFourier supp g q) else 0)) =
    Complex.normSq (brillouinWavehat q μ)*Complex.normSq (brillouinScalarFourier supp g q) +
    Complex.normSq (brillouinWavehat q ν)*Complex.normSq (brillouinScalarFourier supp g q) := by
    calc
      _ = ∑ j : Fin 4, ((if j=ν then Complex.normSq (brillouinWavehat q μ)*Complex.normSq (brillouinScalarFourier supp g q) else 0) +
          (if j=μ then Complex.normSq (brillouinWavehat q ν)*Complex.normSq (brillouinScalarFourier supp g q) else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j=ν
        · simp [hj,Ne.symm hmn,Complex.normSq_conj,← starRingEnd_apply]
        · by_cases hj' : j=μ
          · subst j
            simp [hmn,Complex.normSq_neg,Complex.normSq_conj,← starRingEnd_apply]
          · simp [hj,hj']
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  rw [he']
  ring

theorem freeMaxwellZ4QuadraticForm_plane_le (supp : Finset SiteZ4) (g : SiteZ4 → ℝ)
    {μ ν : Fin 4} (hmn : μ≠ν) :
    freeMaxwellZ4QuadraticForm supp (planePlaquetteTest μ ν g) ≤ ∑ x∈supp,(g x)^2 := by
  unfold freeMaxwellZ4QuadraticForm
  change ((2*Real.pi)^4)⁻¹ * (∫ q in brillouinZone4D,
    brillouinProjectedQuadratic q (antisymPlaquetteFourierZ4 supp (planePlaquetteTest μ ν g) q)) ≤ _
  rw [← brillouinScalarFourier_parseval supp g]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono (brillouinFreeKernel_integrableOn _ _)
  · exact (Complex.continuous_normSq.comp (continuous_brillouinScalarFourier supp g)).continuousOn.integrableOn_compact isCompact_brillouinZone4D
  · intro q
    change brillouinProjectedQuadratic q (antisymPlaquetteFourierZ4 supp (planePlaquetteTest μ ν g) q)
      ≤ Complex.normSq (brillouinScalarFourier supp g q)
    rw [brillouinProjectedQuadratic_plane supp g hmn]
    exact mul_le_of_le_one_left (Complex.normSq_nonneg _) (brillouinPlaneRatio_le_one hmn q)

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
