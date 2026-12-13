module

public import TruthMines.FourierTransport.Radial

/-!
# Pairing the smoothed measure with an arbitrary smooth test
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTransport

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold

open scoped ContDiff

variable {d : ℕ} {p D B : ℝ} {μ ν : Measure (Space d)} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] {K : 𝓢(Space d,ℂ)}

def factor (d : ℕ) (p B : ℝ) := B * volumeFactor d p + 1

lemma factor_pos (d : ℕ) (p : ℝ) (hB : 0 < B) : 0 < factor d p B :=
  add_pos_of_nonneg_of_pos (mul_nonneg hB.le (volumeFactor_nn ..)) one_pos

lemma density_int (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hp : 0 ≤ p) : Integrable (fun ξ => decay p ξ * residual μ ν ξ^2) := by
  refine ((decay_int hp).mul_const (2^2)).mono' (by fun_prop) (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (decay_nn ..) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (error_le ..) 2) (decay_nn ..)

lemma weighted_of_radial (h : (∫ ξ, decay p ξ * residual μ ν ξ ^ 2) ≤ volumeFactor d p * D^2)
    (hp : 0 ≤ p) (hB : 0 < B)
    (hK : ∀ ξ, ‖𝓕 K ξ‖^2 ≤ B * decay p ξ) :
    let V := fun ξ => ‖𝓕 K ξ‖ * residual μ ν ξ
    Integrable (fun ξ => V ξ ^ 2) ∧ (∫ ξ, V ξ ^ 2) ≤ factor d p B * D^2 := by
  intro V
  have hw := density_int μ ν hp
  have he (ξ : Space d) : V ξ^2 ≤ B * (decay p ξ * residual μ ν ξ^2) := by
    unfold V
    rw [← mul_assoc,mul_pow]
    exact mul_le_mul_of_nonneg_right (hK ξ) (sq_nonneg _)
  have hi : Integrable (fun ξ => V ξ ^ 2) :=
    (hw.const_mul B).mono' (by unfold V; fun_prop)
      (ae_of_all _ fun ξ => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact he _)
  refine ⟨hi,(integral_mono hi (hw.const_mul B) he).trans ?_⟩
  rw [integral_const_mul,factor,add_mul,one_mul,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h hB.le).trans (le_add_of_nonneg_right (sq_nonneg _))

lemma weighted (h : Angular μ ν p D) (hp : 0 ≤ p) (hB : 0 < B)
    (hK : ∀ ξ, ‖𝓕 K ξ‖^2 ≤ B * decay p ξ) :
    let V := fun ξ => ‖𝓕 K ξ‖ * residual μ ν ξ
    Integrable (fun ξ => V ξ ^ 2) ∧ (∫ ξ, V ξ ^ 2) ≤ factor d p B * D^2 := by
  exact weighted_of_radial (h.radial hp) hp hB hK

/-- Squared Fourier error seen by a single smoothing kernel. -/
def Filtered (μ ν : Measure (Space d)) (A : ℝ) : Prop :=
  let V := fun ξ => ‖𝓕 (kernel (bell d)) ξ‖ * residual μ ν ξ
  Integrable (fun ξ => V ξ ^ 2) ∧ (∫ ξ, V ξ ^ 2) ≤ A

lemma Filtered.smoothed {A : ℝ} (h : Filtered μ ν A)
    {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    |(∫ x, smooth (bell d) f x ∂μ) - ∫ x, smooth (bell d) f x ∂ν|^2 ≤
      (∫ x, ‖pack hs hf x‖^2) * A := by
  have hc := (smooth_diff (bell d) hf.continuous).continuous
  have hj : Continuous (fun x => (smooth (bell d) f x:ℂ)) := by fun_prop
  have ht := hj.integrable_of_hasCompactSupport (μ := volume)
    ((smooth_compact (bell d) hs).comp_left (g := Complex.ofReal) Complex.ofReal_zero)
  obtain ⟨hi,hl⟩ := h
  have he := product_bound (μ := μ) (ν := ν) (g := 1) (pack hs hf) hj ht
    (smooth_fourier _ hs hf) (fun ξ => norm_nonneg (𝓕 (pack hs hf) ξ))
    (fun ξ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (square_int _) hi (fun ξ => by
      have h1 : turn (1:Orth d) ξ = ξ := by rw [turn,inv_one]; exact orthApply_one _
      rw [h1]
      unfold phase
      ring)
  have h1 (x : Space d) : back (1:Orth d) x = x := orthApply_one x
  simp only [h1,integral_complex_ofReal,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    SchwartzMap.integral_norm_sq_fourier] at he
  exact he.trans (mul_le_mul_of_nonneg_left hl (integral_nonneg (fun _ => sq_nonneg _)))

lemma smoothed (h : Angular μ ν p D) (hp : 0 ≤ p) (hB : 0 < B)
    (hK : ∀ ξ, ‖𝓕 (kernel (bell d)) ξ‖^2 ≤ B * decay p ξ)
    {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    |(∫ x, smooth (bell d) f x ∂μ) - ∫ x, smooth (bell d) f x ∂ν|^2 ≤
      (∫ x, ‖pack hs hf x‖^2) * (factor d p B * D^2) :=
  Filtered.smoothed (weighted h hp hB hK) hf hs

end TruthMines.FourierTransport
