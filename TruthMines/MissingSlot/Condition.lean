import TruthMines.MissingSlot.Average
import TruthMines.MissingSlot.Boost

/-!
# Conditioning integral weights on both labels
-/

set_option autoImplicit false

namespace TruthMines.MissingSlot

open Finset
open scoped Classical

variable {X : Type} [Fintype X] (u : X → ℕ) (label : X → Bool)

/-- An integral weighting conditioned on one label. The same instance
may appear with arbitrary multiplicity. -/
abbrev ClassSample (b : Bool) := (x : X) × Fin (if b = label x then u x else 0)

theorem sample_card (b : Bool) :
    Fintype.card (ClassSample u label b) = goodWeight u label (fun _ => b) := by
  simp [ClassSample, Fintype.card_sigma, goodWeight]

omit [Fintype X] in
theorem label_sample (b : Bool) (z : ClassSample u label b) : label z.1 = b := by
  have he := z.2.isLt
  by_contra h
  simp [Ne.symm h] at he

theorem sample_partition :
    Fintype.card (ClassSample u label false) + Fintype.card (ClassSample u label true) =
      ∑ x, u x := by
  rw [sample_card, sample_card]
  unfold goodWeight
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases label x <;> simp

abbrev Pairs := ClassSample u label false × ClassSample u label true

def paired (z : Pairs u label) (b : Bool) : X :=
  if b then z.2.1 else z.1.1

omit [Fintype X] in
theorem label_paired (z : Pairs u label) (b : Bool) : label (paired u label z b) = b := by
  cases b
  · exact label_sample u label false z.1
  · exact label_sample u label true z.2

def conditional (f : X → Bool) (b : Bool) : ℚ :=
  avg fun z : ClassSample u label b => if f z.1 = b then 1 else 0

theorem correct_total (f : X → Bool) (b : Bool) :
    (Fintype.card (ClassSample u label b) : ℚ) * conditional u label f b =
      ∑ x, if f x = b ∧ b = label x then (u x : ℚ) else 0 := by
  unfold conditional avg
  have hm : (∑ z : ClassSample u label b, if f z.1 = b then (1 : ℚ) else 0) =
      ∑ x, if f x = b ∧ b = label x then (u x : ℚ) else 0 := by
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro x _
    by_cases h : f x = b <;> by_cases e : b = label x <;> simp [h,e]
  rw [← hm]
  by_cases hc : Fintype.card (ClassSample u label b) = 0
  · let _ := Fintype.card_eq_zero_iff.mp hc
    simp
  · rw [mul_div_cancel₀ _ (by exact_mod_cast hc)]

theorem correct_weight (f : X → Bool) :
    Fintype.card (ClassSample u label false) * conditional u label f false +
    Fintype.card (ClassSample u label true) * conditional u label f true =
      (goodWeight u label f : ℚ) := by
  rw [correct_total, correct_total, ← sum_add_distrib]
  unfold goodWeight
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  cases f x <;> cases label x <;> simp

theorem conditional_nonneg (f : X → Bool) (b : Bool) : 0 ≤ conditional u label f b := by
  unfold conditional avg
  apply div_nonneg _ (by positivity)
  exact sum_nonneg (fun _ _ => by split <;> norm_num)

variable [Nonempty (ClassSample u label false)] [Nonempty (ClassSample u label true)]

omit [Nonempty (ClassSample u label true)] in
theorem paired_true (f : X → Bool) :
    rate (paired u label) f true = conditional u label f true := by
  let F := fun (_ : ClassSample u label false) (z : ClassSample u label true) =>
    if f z.1 = true then (1 : ℚ) else 0
  change avg (fun z : Pairs u label => F z.1 z.2) = _
  rw [← avg_prod F]
  unfold F
  rw [avg_const]
  rfl

theorem paired_false (f : X → Bool) :
    rate (paired u label) f false = 1 - conditional u label f false := by
  let F := fun (z : ClassSample u label false) (_ : ClassSample u label true) =>
    if f z.1 = true then (1 : ℚ) else 0
  change avg (fun z : Pairs u label => F z.1 z.2) = _
  rw [← avg_prod F]
  simp only [F, avg_const]
  unfold conditional
  have he : (1 : ℚ) = avg (fun _ : ClassSample u label false => (1 : ℚ)) :=
    (avg_const _).symm
  conv_rhs => lhs; rw [he]
  rw [← avg_sub]
  apply avg_congr
  intro z
  cases f z.1 <;> simp

omit [Nonempty (ClassSample u label false)] [Nonempty (ClassSample u label true)] in
theorem minority (K : ℕ)
    (small : ∀ b, 2*K*goodWeight u label (fun _ => b) ≤ (K+1)*(∑ x, u x))
    (b : Bool) :
    ((K : ℚ)-1)*(∑ x, (u x : ℚ)) ≤
      2*K*(Fintype.card (ClassSample u label b) : ℚ) := by
  have hi (c : Bool) :
      2*(K : ℚ)*(Fintype.card (ClassSample u label c) : ℚ) ≤
        (K+1)*(∑ x, (u x : ℚ)) := by
    rw [sample_card]
    exact_mod_cast small c
  have ht : (Fintype.card (ClassSample u label false) : ℚ) +
      Fintype.card (ClassSample u label true) = ∑ x, (u x : ℚ) := by
    exact_mod_cast sample_partition u label
  have hm := congrArg (fun v => 2*(K : ℚ)*v) ht
  cases b <;> linarith only [hm, hi true, hi false]

omit [Nonempty (ClassSample u label false)] [Nonempty (ClassSample u label true)] in
theorem classes_nonempty {K : ℕ} (hK : 2 ≤ K) (hu : 0 < ∑ x, u x)
    (small : ∀ b, 2*K*goodWeight u label (fun _ => b) ≤ (K+1)*(∑ x, u x))
    (b : Bool) : Nonempty (ClassSample u label b) := by
  apply Fintype.card_pos_iff.mp
  have hk : (1 : ℚ) < K := by exact_mod_cast hK
  have hm : (0 : ℚ) < ∑ x, (u x : ℚ) := by exact_mod_cast hu
  have hp := lt_of_lt_of_le (mul_pos (sub_pos.mpr hk) hm) (minority u label K small b)
  by_contra h
  rw [show Fintype.card (ClassSample u label b) = 0 by omega] at hp
  norm_num at hp

/-- If neither constant nor the given test wins by the required margin,
its positive-minus-negative gap on the paired seed is small. -/
theorem paired_gap {K : ℕ} (hK : 2 ≤ K) (hu : 0 < ∑ x, u x)
    (small : ∀ b, 2*K*goodWeight u label (fun _ => b) ≤ (K+1)*(∑ x, u x))
    (f : X → Bool) (hf : 2*K*goodWeight u label f ≤ (K+1)*(∑ x, u x)) :
    rate (paired u label) f true ≤ rate (paired u label) f false + 2/((K : ℚ)-1) := by
  have hk : (1 : ℚ) < K := by exact_mod_cast hK
  have hm : (0 : ℚ) < ∑ x, (u x : ℚ) := by exact_mod_cast hu
  have B : 2*(K : ℚ)*goodWeight u label f ≤ (K+1)*(∑ x, (u x : ℚ)) := by
    exact_mod_cast hf
  rw [← correct_weight] at B
  have H (b : Bool) := mul_le_mul_of_nonneg_right (minority u label K small b)
      (conditional_nonneg u label f b)
  rw [paired_true, paired_false, ← sub_le_iff_le_add', le_div_iff₀ (sub_pos.mpr hk)]
  apply le_of_mul_le_mul_left _ hm
  linarith only [H true, H false, B]

end TruthMines.MissingSlot
