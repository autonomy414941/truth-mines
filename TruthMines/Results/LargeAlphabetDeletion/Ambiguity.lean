module

public import TruthMines.Results.LargeAlphabetDeletion.Statement


/-!
# Where a deletion can be hidden

The conditional ambiguity at the first flag is a sum of homogeneous
binary entropies. The upper bound pools cells over traces with the
correct first symbol. A neighbouring duplicate gives a lower bound.
-/

@[expose] public section

namespace TruthMines.Results.LargeAlphabetDeletion

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real

variable {q n : ℕ} {d : ℝ}

lemma log_loss {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * (log y - log x) ≤ y - x := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa using hy.le
  have t := log_le_sub_one_of_pos (div_pos hy h)
  rw [log_div hy.ne' h.ne'] at t
  apply (mul_le_mul_of_nonneg_left t hx).trans
  rw [mul_sub, mul_div_cancel₀ _ h.ne', mul_one]

@[simp] lemma phi_zero : phi 0 = 0 := by simp [phi]

lemma phi_mul (x y : ℝ) : phi (x*y) = x*phi y + y*phi x := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  unfold phi
  rw [log_mul hx hy]
  ring

/-- Binary entropy multiplied by the total mass. -/
def mix (a b : ℝ) : ℝ := phi (a+b) - phi a - phi b

@[simp] lemma mix_zero_left (x : ℝ) : mix 0 x = 0 := by simp [mix]
@[simp] lemma mix_zero_right (x : ℝ) : mix x 0 = 0 := by simp [mix]

lemma mix_eq (x y : ℝ) :
    mix x y = x * (log (x+y) - log x) + y * (log (x+y) - log y) := by
  unfold mix phi
  ring

lemma mix_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ mix a b := by
  rcases ha.eq_or_lt with h|h
  · simp [← h]
  rcases hb.eq_or_lt with h'|h'
  · simp [← h']
  rw [mix_eq]
  exact add_nonneg
    (mul_nonneg ha (sub_nonneg.mpr (log_le_log h (le_add_of_nonneg_right hb))))
    (mul_nonneg hb (sub_nonneg.mpr (log_le_log h' (le_add_of_nonneg_left ha))))

lemma mix_plane {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 < u) (hv : 0 < v) :
    mix a b ≤ a * (log (u+v) - log u) + b * (log (u+v) - log v) := by
  by_cases h : a + b = 0
  · have ea : a = 0 := by linarith
    have eb : b = 0 := by linarith
    simp [ea, eb]
  have ht : 0 < a+b := lt_of_le_of_ne (by linarith) (Ne.symm h)
  have hsum : 0 < u+v := add_pos hu hv
  have l := log_loss ha (div_pos (mul_pos ht hu) hsum)
  have r := log_loss hb (div_pos (mul_pos ht hv) hsum)
  rw [log_div (mul_pos ht hu).ne' hsum.ne', log_mul ht.ne' hu.ne'] at l
  rw [log_div (mul_pos ht hv).ne' hsum.ne', log_mul ht.ne' hv.ne'] at r
  have sum : (a+b)*u/(u+v) + (a+b)*v/(u+v) = a+b := by
    rw [← add_div, ← mul_add, mul_div_cancel_right₀ _ hsum.ne']
  rw [mix_eq]
  linarith only [l, r, sum]

lemma mix_sum_le {ι : Type} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i ∈ s, mix (a i) (b i) ≤ mix (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  have A := sum_nonneg (s := s) (fun i _ => ha i)
  have B := sum_nonneg (s := s) (fun i _ => hb i)
  rcases A.eq_or_lt with ea|ea
  · have h := (sum_eq_zero_iff_of_nonneg (s := s) (fun i _ => ha i)).mp ea.symm
    rw [sum_eq_zero (fun i hi => by rw [h i hi, mix_zero_left])]
    exact mix_nonneg A B
  rcases B.eq_or_lt with eb|eb
  · have h := (sum_eq_zero_iff_of_nonneg (s := s) (fun i _ => hb i)).mp eb.symm
    rw [sum_eq_zero (fun i hi => by rw [h i hi, mix_zero_right])]
    exact mix_nonneg A B
  apply (sum_le_sum (s := s) (fun i _ => mix_plane (ha i) (hb i) ea eb)).trans
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, mix_eq]

lemma mix_lower {a b t : ℝ} (ht : 0 ≤ t) (ha : t ≤ a) (hb : t ≤ b) :
    2*t*log 2 ≤ mix a b := by
  rcases ht.eq_or_lt with h|h
  · subst t
    simpa using mix_nonneg ha hb
  have h1 := h.trans_le ha
  have h2 := h.trans_le hb
  have eq : mix t t = 2*t*log 2 := by
    rw [mix_eq, ← two_mul t, log_mul (by norm_num : (2:ℝ) ≠ 0) h.ne']
    ring
  rw [← eq]
  apply (mix_plane ht ht h1 h2).trans
  rw [mix_eq]
  exact add_le_add
    (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr (log_le_log h1 (by linarith))))
    (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr (log_le_log h2 (by linarith))))

def row (d : ℝ) (x : Word q) : ℝ := avg d x (fun y => log (channel d x y))

def loss (d : ℝ) (a : Fin q) (x : Word q) : ℝ :=
  ∑ y ∈ traces q x.length, mix (d*channel d x (a :: y)) ((1-d)*channel d x y)

lemma scale_row (c : ℝ) (x : Word q) :
    ∑ y ∈ traces q x.length, phi (c*channel d x y) = c*row d x + phi c := by
  simp only [phi_mul, sum_add_distrib, ← mul_sum, ← sum_mul, channel_sum, one_mul]
  rfl

lemma row_cons (a : Fin q) (x : Word q) :
    row d (a :: x) = row d x + noise d + loss d a x := by
  have step (b : Fin q) (y : Word q) :
      phi (channel d (a::x) (b::y)) = phi (d*channel d x (b::y)) +
        if b = a then phi ((1-d)*channel d x y) +
          mix (d*channel d x (a::y)) ((1-d)*channel d x y) else 0 := by
    by_cases h : b = a
    · subst b
      rw [channel, ite_eq_left rfl, ite_eq_left rfl, mix]
      ring
    simp [h, channel]
  have h : ∑ y ∈ traces q (x.length+1), phi (d*channel d x y) =
      d*row d x + phi d := by
    rw [← scale_row d x]
    symm
    apply sum_subset
    · intro y hy
      simp only [mem_traces] at *
      omega
    · intro y _ hy
      rw [channel_zero (by simp at hy; exact hy), mul_zero, phi_zero]
  rw [traces_sum] at h
  change (∑ y ∈ traces q (x.length+1), phi (channel d (a::x) y)) = _
  rw [traces_sum, channel]
  simp only [step, sum_add_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq',
    mem_univ, ite_true]
  unfold noise loss
  rw [scale_row]
  linarith

end

end TruthMines.Results.LargeAlphabetDeletion
