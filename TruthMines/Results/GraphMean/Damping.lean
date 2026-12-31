module

public import TruthMines.Results.GraphMean.Channel
public import TruthMines.Results.GraphMean.Counting
public import TruthMines.Results.GraphMean.Patch

/-!
# Exponential damping from the three untouched margins
-/

@[expose] public section

namespace TruthMines.Results.GraphMean

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real AverageTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {G F : Graph n} {x y : Vertices} {f g : Vertices → ℂ}

def attenuation (p : Parameter) := p.d*rate p/1280000

lemma attenuation_pos (p : Parameter) : 0 < attenuation p :=
  div_pos (mul_pos p.pos (rate_pos p)) (by norm_num)

lemma attenuation_le (p : Parameter) : attenuation p ≤ 1 := by
  have hh := mul_le_of_le_one_left (rate_pos p).le p.lt.le
  unfold attenuation
  linarith [rate_lt p]

lemma far_power (h : Window n s) (hz : ‖z‖ = 1) (hi : s^4 ≤ i)
    (ht : radius s/8 ≤ ‖1-channel p z‖) :
    ‖channel p z‖^i ≤ exp (-(attenuation p*(s:ℝ)^2)) := by
  refine (pow_le_pow_of_le_one (norm_nonneg _) (channel_unit p hz) hi).trans ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (channel_decay p hz) (s^4)).trans ?_
  rw [← exp_nat_mul,exp_le_exp,Nat.cast_pow]
  have hs := h.pos
  have he : (s:ℝ)^4 * (-(p.d*rate p/2)*(radius s/8)^2) = -(attenuation p*(s:ℝ)^2) := by
    unfold attenuation radius
    field_simp
    ring
  rw [← he]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ (by have := h.radius_pos; positivity) ht 2)
    (neg_nonpos.mpr (by have := p.pos; have := rate_pos p; positivity))) (by positivity)

lemma triple_bound {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (hx' : X ≤ 1) (hy' : Y ≤ 1) (hz' : Z ≤ 1)
    (hh : X ≤ B ∨ Y ≤ B ∨ Z ≤ B) : X*Y*Z ≤ B := by
  rcases hh with h|h|h
  · exact (mul_le_of_le_one_right (mul_nonneg hx hy) hz').trans
      ((mul_le_of_le_one_right hx hy').trans h)
  · exact (mul_le_of_le_one_right (mul_nonneg hx hy) hz').trans
      ((mul_le_of_le_one_left hy hx').trans h)
  exact (mul_le_of_le_one_left hz ((mul_le_of_le_one_right hx hy').trans hx')).trans h

lemma far_patch (h : Window n s) (P Q : Pattern (width s))
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (ht : radius s/8 ≤ ‖1-channel p z‖ ∨ radius s/8 ≤ ‖1-channel p v‖ ∨
      radius s/8 ≤ ‖1-channel p w‖) :
    ‖surface (patch n (s^4) P) (channel p z) (channel p v) (channel p w) -
      surface (patch n (s^4) Q) (channel p z) (channel p v) (channel p w)‖ ≤
      (n:ℝ)^2 * exp (-(attenuation p*(s:ℝ)^2)) := by
  rw [expand_patch h.room,expand_patch h.room,← sum_sub_distrib]
  trans (univ : Finset (Square (width s))).card * exp (-(attenuation p*(s:ℝ)^2))
  · refine (norm_sum_le_of_le _ (n := fun _ => exp (-(attenuation p*(s:ℝ)^2))) ?_).trans
      (by simp [nsmul_eq_mul])
    intro x _
    rw [← sub_mul,← sub_mul,← sub_mul,← Complex.ofReal_sub,norm_mul,norm_mul,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,norm_pow,norm_pow,norm_pow,mul_assoc,mul_assoc,
      ← mul_assoc (‖channel p z‖^_)]
    have hb : |bit (P x) - bit (Q x)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(bit_bounds (P x)).1,(bit_bounds (P x)).2,
        (bit_bounds (Q x)).1,(bit_bounds (Q x)).2]
    refine (mul_le_of_le_one_left (by positivity) hb).trans ?_
    refine triple_bound (by positivity) (by positivity) (by positivity)
      (pow_le_one₀ (norm_nonneg _) (channel_unit p hz))
      (pow_le_one₀ (norm_nonneg _) (channel_unit p hv))
      (pow_le_one₀ (norm_nonneg _) (channel_unit p hw)) ?_
    rcases ht with h₁|h₂|h₃
    · exact Or.inl (far_power h hz (by omega) h₁)
    · exact Or.inr (Or.inl (far_power h hv (by omega) h₂))
    exact Or.inr (Or.inr (far_power h hw (by unfold tailGap; have := h.room; omega) h₃))
  simp only [card_univ,Square,Fintype.card_prod,Fintype.card_fin,Nat.cast_pow,← sq]
  gcongr
  exact h.width_le

end

end TruthMines.Results.GraphMean
