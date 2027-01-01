module

public import TruthMines.Results.AverageTrace.Series

/-!
# Coherence across nearby cuts of the source
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {x y w : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : Bits → ℂ} {α β γ : ℂ}
variable {P Q : Mark}

lemma freq_power (hz : ‖z‖ ≤ 1) (j : ℕ) : ‖1-z^j‖ ≤ j*‖1-z‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',show 1-z*z^j = (1-z)+z*(1-z^j) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add_left ((mul_le_of_le_one_left (norm_nonneg _) hz).trans ih) _

lemma drop_series (h : Pairing x y N d) (H : Room p a δ R N B)
    (hP : Live a δ r P) (hr : r ≤ R) (hz : ‖z‖ ≤ 1) (hk : k ≤ d) :
    ‖series (N-k) (d-k) (diff P (x.drop k) (y.drop k)) z -
      series N d (diff P x y) z‖ ≤ 2*N*B^(r+1)*exp (-a*((d-k:ℕ):ℝ)) := by
  have hb := H.base
  have hx := h.left
  have hy := h.right
  have hd := h.proper
  rw [series,series,show N-k-(d-k) = N-d by omega,← sum_sub_distrib]
  let L := B^(r+1)*exp (-a*((d-k:ℕ):ℝ))
  have hl : 0 ≤ L := by unfold L; positivity
  refine le_trans (b := ((N-d:ℕ):ℝ)*(L+L)) ?_ ?_
  · apply sum_norm_range
    intro i hi
    have hu (w : Bits) (hw : w.length = N) :
        ‖readAt P w (d+i)-readAt P (w.drop k) (d-k+i)‖ ≤ L := by
      have hh := hP.forget H hr hw.le (k := k) (i := d-k+i) (by omega)
      rw [show k+(d-k+i) = d+i by omega] at hh
      refine hh.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
      rw [neg_mul,neg_mul,neg_le_neg_iff]
      have := H.pos
      gcongr; omega
    rw [← mul_sub,norm_mul,norm_pow]
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans ?_
    rw [norm_sub_rev,diff,diff,sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add (hu x hx) (hu y hy))
  · refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N d))
      (add_nonneg hl hl)).trans_eq ?_
    unfold L
    ring

private lemma close_product (he : ‖v-q‖ ≤ ‖q‖/16) (hz : ‖1-z^j‖ ≤ 1/16)
    (k : ℕ) : ‖z^k*v-z^(k+j)*q‖ ≤ ‖z^(k+j)*q‖/4 := by
  have hl := norm_sub_norm_le (1:ℂ) (z^j)
  rw [norm_one] at hl
  have hh : ‖q-z^j*q‖ ≤ (1/16)*‖q‖ := by
    simpa only [one_mul,sub_mul] using
      (show ‖(1-z^j)*q‖ ≤ (1/16)*‖q‖ by rw [norm_mul]; gcongr)
  have h := norm_sub_le_norm_sub_add_norm_sub v q (z^j*q)
  rw [pow_add,mul_assoc,← mul_sub,norm_mul,norm_mul,norm_mul,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  nlinarith [norm_nonneg q]

lemma coherent (h : Pairing x y N d) (H : Room p a δ R N B)
    (hP : Live a δ r P) (hr : r ≤ R) (hz : ‖z‖ ≤ 1) (hl : l ≤ d)
    (hi : i ≤ l) (ht : i*‖1-z‖ ≤ 1/16)
    (he : 2*N*B^(r+1)*exp (-a*((l-i:ℕ):ℝ)) ≤ ‖series N d (diff P x y) z‖/16)
    (hj : j ≤ i) :
    ‖totalMark z P ((x.drop (d-l)).drop j) - totalMark z P ((y.drop (d-l)).drop j) -
      z^l*series N d (diff P x y) z‖ ≤ ‖z^l*series N d (diff P x y) z‖/4 := by
  have hk : d-l+j ≤ d := by omega
  rw [List.drop_drop,List.drop_drop,(h.drop hk).total]
  have hb := H.base
  have ha := H.pos
  have hh := drop_series h H hP hr hz hk
  have hg := close_product (hh.trans (le_trans ?_ he))
    ((freq_power hz j).trans (le_trans ?_ ht)) (d-(d-l+j))
  · rwa [show d-(d-l+j)+j = l by omega] at hg
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) ha.le
  gcongr

end

end TruthMines.Results.AverageTrace
