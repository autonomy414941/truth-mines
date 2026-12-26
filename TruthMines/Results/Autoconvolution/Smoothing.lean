module

public import TruthMines.Results.Autoconvolution.Level

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.Autoconvolution

variable {f g h : ℝ → ℝ} {x R S d M p : ℝ}

variable {a : ℝ}

private lemma half_le (hd : 0 < d) (ha : |a| ≤ d/2) (x : ℝ) :
    box (d/2) (x+a) ≤ 2*box d x := by
  rw [box_val, box_val]
  split
  next hx =>
    have e : |x| ≤ d := by
      have h := abs_sub (x+a) a
      rw [add_sub_cancel_right] at h
      linarith
    rw [ite_eq_left e]
    apply le_of_eq
    field_simp
  split <;> positivity

private lemma half_ge (hd : 0 < d) (x : ℝ) :
    2*box d x ≤ box (d/2) (x+d/2) + box (d/2) (x + -(d/2)) := by
  have hn := (box_prob (half_pos hd)).nn
  rw [box_val d]
  split
  next hx =>
    have e : 2*(2*d)⁻¹ = (2*(d/2))⁻¹ := by field_simp
    rw [e]
    have h := abs_le.mp hx
    rcases le_total x 0 with h'|h'
    · apply le_add_of_le_of_nonneg _ (hn _)
      rw [box_val, ite_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
    · apply le_add_of_nonneg_of_le (hn _)
      rw [box_val, ite_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
  rw [mul_zero]
  exact add_nonneg (hn _) (hn _)

private lemma smaller_box (hf : Prob f 1) (hd : 0 < d) (ha : |a| ≤ d/2) (x : ℝ) :
    conv f (box (d/2)) (x+a) ≤ 2*conv f (box d) x := by
  unfold conv
  rw [← integral_const_mul]
  refine integral_mono (hf.pair (box_prob (half_pos hd)).toGood _)
    ((hf.pair (box_prob hd).toGood _).const_mul _) ?_
  intro t
  dsimp
  rw [show x+a-t = (x-t)+a by ring, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (half_le hd ha _) (hf.nn _)

private lemma larger_box (hf : Prob f 1) (hd : 0 < d) (x : ℝ) :
    2*conv f (box d) x ≤ conv f (box (d/2)) (x+d/2) + conv f (box (d/2)) (x + -(d/2)) := by
  have h := hf.pair (box_prob (half_pos hd)).toGood
  unfold conv
  rw [← integral_const_mul, ← integral_add (h _) (h _)]
  refine integral_mono ((hf.pair (box_prob hd).toGood _).const_mul _)
    ((h _).add (h _)) ?_
  intro t
  change 2 * (f t * box d (x - t)) ≤ f t * box (d/2) (x+d/2-t) + f t * box (d/2) (x + -(d/2)-t)
  rw [mul_left_comm, ← mul_add, show x+d/2-t = x-t+d/2 by ring,
    show x + -(d/2)-t = x-t + -(d/2) by ring]
  exact mul_le_mul_of_nonneg_left (half_ge hd _) (hf.nn _)

private lemma smaller_norm (hf : Prob f 1) (hd : 0 < d) :
    (∫ x, conv f (box d) x ^ 2) ≤ ∫ x, conv f (box (d/2)) x ^ 2 := by
  let g := conv f (box (d/2))
  have hg : Good g := (hf.convolve (box_prob (half_pos hd))).toGood
  have i₁ := hg.sq.int.comp_add_right (d/2)
  have i₂ := hg.sq.int.comp_add_right (-(d/2))
  have he : (∫ x, 2 * conv f (box d) x ^ 2) ≤
      ∫ x, g (x+d/2)^2 + g (x + -(d/2))^2 := by
    refine integral_mono ((hf.convolve (box_prob hd)).sq.int.const_mul 2) (i₁.add i₂) ?_
    intro x
    change 2 * conv f (box d) x ^ 2 ≤ g (x+d/2)^2 + g (x + -(d/2))^2
    have hu : 2*conv f (box d) x ≤ g (x+d/2)+g (x + -(d/2)) := larger_box hf hd _
    linarith only [pow_le_pow_left₀ (mul_nonneg (by norm_num)
      ((hf.convolve (box_prob hd)).nn x)) hu 2, sq_nonneg (g (x+d/2) - g (x + -(d/2)))]
  rw [integral_const_mul, integral_add i₁ i₂, integral_add_right_eq_self (fun t => g t ^ 2),
    integral_add_right_eq_self (fun t => g t ^ 2)] at he
  change _ ≤ ∫ x, g x ^ 2
  linarith only [he]

/-- Reflection turns the central overlap of the two box averages into
a uniform lower bound on a full interval of displacements. -/
lemma central (hf : Prob f 1) (he : Function.Even f) (hd : 0 < d) (hx : |x| ≤ d) :
    (∫ y, conv f (box d) y ^ 2) ≤ 4 * selfConv (conv f (box d)) x := by
  apply (smaller_norm hf hd).trans
  let g := conv f (box d)
  let k := conv f (box (d/2))
  have hg : Prob g (1+d) := hf.convolve (box_prob hd)
  have hk : Prob k (1+d/2) := hf.convolve (box_prob (half_pos hd))
  have eg : Function.Even g := conv_even he (box_even d)
  change (∫ y, k y ^ 2) ≤ 4 * ∫ t, g t * g (x-t)
  rw [← integral_add_right_eq_self (fun y => k y ^ 2) (-(x/2)), ← integral_const_mul]
  apply integral_mono (hk.sq.int.comp_add_right _) ((hg.pair hg.toGood _).const_mul _)
  intro t
  have h₀ : |x/2| ≤ d/2 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  have h₁ : k (t + -(x/2)) ≤ 2*g t :=
    smaller_box hf hd (by rw [abs_neg]; exact h₀) t
  have h₂ : k (t + -(x/2)) ≤ 2*g (x-t) := by
    rw [← eg (x-t), show -(x-t) = t-x by ring,
      show t + -(x/2) = t-x + x/2 by ring]
    exact smaller_box hf hd h₀ (t-x)
  change k (t + -(x/2)) ^ 2 ≤ 4 * (g t * g (x-t))
  linarith only [mul_le_mul h₁ h₂ (hk.nn _) ((hk.nn _).trans h₁)]

end TruthMines.Results.Autoconvolution
