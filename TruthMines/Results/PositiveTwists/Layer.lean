module

public import TruthMines.Results.PositiveTwists.Mass

/-! # Integration against conjugate rows on opposite verticals -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate

namespace Rows

variable {ι : Type} {D : Rows ι} {L A : ℝ}

variable {f g : ι → ℝ → ℂ} {ε R S : ℝ} {k k' : ι → ℂ → ℂ}


/-- A single kernel, on both sides of the strip. -/
structure KernelBound (D : Rows ι) (R : ℝ) (k : ι → ℂ → ℂ) : Prop where
  pos : 0 ≤ R
  cont : ∀ i, Continuous (fun t => k i (line (1/8) t))
  neg : ∀ i, Continuous (fun t => k i (-line (1/8) t))
  size : ∀ i w, |w.re| = 1/8 → ‖k i w‖ ≤ R * D.height 1 i w.im

def density (D : Rows ι) (f : ι → ℝ → ℂ) (k : ι → ℂ → ℂ) (it : ι × ℝ) : ℂ :=
  f it.1 it.2 * k it.1 (line (1/8) it.2) -
  f (D.dual it.1) it.2 * k it.1 (-line (1/8) it.2)

theorem density_sub (D : Rows ι) (f g : ι → ℝ → ℂ) (k : ι → ℂ → ℂ) :
    D.density (f-g) k = D.density f k - D.density g k := by
  funext it
  simp only [density, Pi.sub_apply]
  ring

theorem KernelBound.major (h : D.KernelBound R k) (hf : ∀ i t, ‖f i t‖ ≤ S * D.decay i t)
    (it : ι × ℝ) :
    ‖D.density f k it‖ ≤ 2 * R * S * D.weight it := by
  obtain ⟨i,t⟩ := it
  have h₁ := h.size i (line (1/8) t) (by norm_num)
  have h₂ := h.size i (-line (1/8) t) (by norm_num)
  have h₃ := hf (D.dual i) t
  simp only [line_im, Complex.neg_im, height_neg, decay_dual] at h₁ h₂ h₃
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul]
  have hp : 0 ≤ S * D.decay i t := (norm_nonneg _).trans (hf i t)
  refine (add_le_add (mul_le_mul (hf i t) h₁ (norm_nonneg _) hp)
    (mul_le_mul h₃ h₂ (norm_nonneg _) hp)).trans ?_
  simp only [weight]
  exact le_of_eq (by ring)

theorem KernelBound.continuous (h : D.KernelBound R k) (hf : ∀ i, Continuous (f i))
    (i : ι) : Continuous (fun t => D.density f k (i,t)) :=
  ((hf i).mul (h.cont i)).sub ((hf (D.dual i)).mul (h.neg i))

theorem normalization_le : ‖(2*(Real.pi:ℂ))⁻¹‖ ≤ 1 := by
  rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])

variable [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

def layer (D : Rows ι) (f : ι → ℝ → ℂ) (k : ι → ℂ → ℂ) :=
  (2*(Real.pi:ℂ))⁻¹ * ∫ it, D.density f k it ∂board ι

theorem KernelBound.meas (h : D.KernelBound R k) (hf : ∀ i, Continuous (f i)) :
    Measurable (D.density f k) :=
  measurable_from_prod_countable_right fun i => (h.continuous hf i).measurable

theorem KernelBound.int (h : D.KernelBound R k) (hf : Boundary D f) :
    Integrable (D.density f k) (board ι) :=
  (D.weight_integrable.const_mul (2 * R * 40)).mono' (h.meas hf.cont).aestronglyMeasurable
    (ae_of_all _ (h.major hf.bound))

theorem KernelBound.norm (h : D.KernelBound R k)
    (hc : ∀ i, Continuous (f i)) (hf : ∀ i t, ‖f i t‖ ≤ S * D.decay i t) (hp : 0 ≤ S) :
    ‖D.layer f k‖ ≤ 2 * R * S * D.mass := by
  have hi := D.weight_integrable.const_mul (2 * R * S)
  have hint : Integrable (D.density f k) (board ι) :=
    hi.mono' (h.meas hc).aestronglyMeasurable (ae_of_all _ (h.major hf))
  rw [layer, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) normalization_le).trans ?_
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hint.norm hi (h.major hf)).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left D.integral_weight (by have := h.pos; positivity)

theorem KernelBound.control (h : D.KernelBound R k) (hf : D.Boundary f) :
    ‖D.layer f k‖ ≤ 80 * R * D.mass :=
  (h.norm hf.cont hf.bound (by norm_num)).trans (le_of_eq (by ring))

theorem KernelBound.change (h : D.KernelBound R k) (hf : D.Boundary f) (hg : D.Boundary g)
    (he : 0 ≤ ε) (hc : D.Close ε f g) :
    ‖D.layer f k - D.layer g k‖ ≤ 2 * R * ε * D.mass := by
  have heq : D.layer f k - D.layer g k = D.layer (f-g) k := by
    rw [layer, layer, layer, density_sub, ← mul_sub]
    congr 1
    exact (integral_sub (h.int hf) (h.int hg)).symm
  rw [heq]
  exact h.norm (hf.difference hg) hc he

end Rows

end TruthMines.Results.PositiveTwists
