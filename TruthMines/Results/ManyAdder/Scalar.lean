module

public import TruthMines.Results.ManyAdder.Bias

/-!
# The fair coin maximizes the binomial fractional power sum
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ManyAdder

open Finset Function Real
open scoped Classical

variable {h : ℕ} {a p : ℝ}

private theorem diff_bin (k : Count h) (hp : 0 < p) (hu : p < 1) :
    HasDerivAt (fun x ↦ bin x k)
      (bin p k * ((k.val:ℝ) - h*p) / (p*(1-p))) p := by
  have hq := sub_pos.mpr hu
  have ht := (((hasDerivAt_id' p).rpow_const (p := (k.val:ℝ)) (.inl hp.ne')).mul
    (((hasDerivAt_id' p).const_sub 1).rpow_const
      (p := ((h-k.val:ℕ):ℝ)) (.inl hq.ne'))).const_mul (ways k)
  simp only [rpow_sub_one hp.ne', rpow_sub_one hq.ne', rpow_natCast] at ht
  simp only [Nat.cast_sub (Nat.le_of_lt_succ k.isLt)] at ht
  convert ht using 1
  · rfl
  unfold bin term
  field_simp
  ring

private theorem diff_bin_power (k : Count h) (a : ℝ) (hp : 0 < p) (hu : p < 1) :
    HasDerivAt (fun x ↦ bin x k ^ a)
      (a / (p*(1-p)) * (bin p k ^ a * k.val - bin p k ^ a * (h*p))) p := by
  have hf := bin_pos k hp hu
  have hq := sub_pos.mpr hu
  convert (diff_bin k hp hu).rpow_const (p := a) (.inl hf.ne') using 1
  rw [rpow_sub_one hf.ne']
  field_simp

private theorem right_half (hh : 0 < h) (ha : 0 < a) (hu : a < 1) :
    AntitoneOn (binPowers h a) (Set.Icc (1/2) 1) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (f' := fun p ↦ ∑ k : Count h, a / (p*(1-p)) *
      (bin p k ^ a * k.val - bin p k ^ a * (h*p)))
  · apply Continuous.continuousOn
    apply continuous_finsetSum
    intro k _
    apply Continuous.rpow_const _ (fun _ ↦ Or.inr ha.le)
    unfold bin term
    fun_prop
  · intro p hp
    rw [interior_Icc, Set.mem_Ioo] at hp
    apply HasDerivAt.hasDerivWithinAt
    exact HasDerivAt.fun_sum (fun k _ ↦ diff_bin_power k a (by linarith [hp.1]) hp.2)
  · intro p hp
    rw [interior_Icc, Set.mem_Ioo] at hp
    have hp' : 0 < p := by linarith [hp.1]
    have hq := sub_pos.mpr hp.2
    rw [← mul_sum, sum_sub_distrib, ← sum_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (power_bias hh ha hu hp.1.le hp.2))

theorem scalar_max (hh : 0 < h) (ha : 0 < a) (hu : a < 1) (hp : 0 ≤ p) (hq : p ≤ 1) :
    binPowers h a p ≤ binPowers h a (1/2) := by
  have ht := right_half hh ha hu
  rcases le_total (1/2) p with he|he
  · exact ht ⟨le_rfl, by norm_num⟩ ⟨he,hq⟩ he
  rw [← binPowers_flip h a p]
  exact ht ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)

end TruthMines.Results.ManyAdder
