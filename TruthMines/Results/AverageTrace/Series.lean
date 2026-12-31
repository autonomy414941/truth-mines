module

public import TruthMines.Results.AverageTrace.Truncation

/-!
# Power series based at the first discrepancy
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped ComplexConjugate

variable {σ : Type} [Inhabited σ] {x y w : List σ} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : Bits → ℂ} {α β γ : ℂ}
variable {P Q : MarkOn σ}

abbrev Row := ℕ → ℂ

variable {F G : Row}

def series (N d : ℕ) (F : Row) (z : ℂ) :=
  ∑ i ∈ range (N-d), z^i*F (d+i)

def diff (P : MarkOn σ) (x y : List σ) : Row := fun i => readAt P x i-readAt P y i

lemma sum_norm_const {ι : Type} {s : Finset ι} {f : ι → ℂ}
    (h : ∀ i ∈ s, ‖f i‖ ≤ L) : ‖∑ i ∈ s, f i‖ ≤ s.card * L := by
  simpa only [sum_const,nsmul_eq_mul] using norm_sum_le_of_le s (n := fun _ => L) h

lemma sum_norm_range (h : ∀ i < n, ‖F i‖ ≤ L) : ‖∑ i ∈ range n, F i‖ ≤ n * L := by
  simpa only [card_range] using sum_norm_const (s := range n) (f := F)
    (fun i hi => h i (mem_range.mp hi))

lemma series_le (hL : 0 ≤ L) (h : ∀ i, d ≤ i → i < N → ‖F i‖ ≤ L)
    (hz : ‖z‖ ≤ 1) : ‖series N d F z‖ ≤ N * L := by
  refine (le_trans ?_ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le N d)) hL))
  apply sum_norm_range
  intro i hi
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans
    (h _ (by omega) (by omega))

lemma sum_split (hd : d ≤ N) (h : ∀ i < d, F i = 0) :
    (∑ i ∈ range N, F i) = ∑ i ∈ range (N-d), F (d+i) := by
  have hh := sum_range_add F d (N-d)
  rw [Nat.add_sub_of_le hd,sum_eq_zero (s := range d) (fun i hi => h i (mem_range.mp hi)),
    zero_add] at hh
  exact hh

lemma series_expand (hd : d ≤ N) (h : ∀ i < d, F i = 0) (z : ℂ) :
    (∑ i ∈ range N, z^i*F i) = z^d*series N d F z := by
  rw [sum_split hd (fun i hi => by rw [h i hi,mul_zero]),series,mul_sum]
  simp only [pow_add,mul_assoc]

lemma series_zero (hd : d < N) (F : Row) : series N d F 0 = F d := by
  rw [series,sum_eq_single_of_mem 0 (mem_range.mpr (by omega : 0 < N-d))]
  · simp
  intro i _ hi
  rw [zero_pow hi,zero_mul]

open Polynomial in
lemma series_polynomial (N d : ℕ) (F : Row) (α : ℂ) :
    ∃ Q : ℂ[X], ∀ z, Q.eval z = series N d F (α*z) := by
  refine ⟨∑ i ∈ range (N-d), (C α * X)^i*C (F (d+i)),fun z => ?_⟩
  simp only [series,eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X]

lemma Pairing.zero (h : Pairing x y N d) (P : MarkOn σ) (hi : i < d) :
    diff P x y i = 0 := sub_eq_zero.mpr (readAt_common h.split P hi)

lemma Pairing.diff_le [Marks σ] (h : Pairing x y N d) (H : Room p a δ R N B) (hP : Live a δ r P)
    (hr : r ≤ R) (i : ℕ) : ‖diff P x y i‖ ≤ 2*B^r := by
  rw [diff,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hP.bound H hr h.left.le i)
    (hP.bound H hr h.right.le i))

lemma Pairing.total (h : Pairing x y N d) (P : MarkOn σ) (z : ℂ) :
    totalMark z P x-totalMark z P y = z^d*series N d (diff P x y) z := by
  simp only [totalMark,h.left,h.right,← sum_sub_distrib,← mul_sub]
  exact series_expand h.proper.le (fun _ hi => h.zero P hi) z

omit [Inhabited σ] in
lemma Pairing.drop (h : Pairing x y N d) (hk : k ≤ d) :
    Pairing (x.drop k) (y.drop k) (N-k) (d-k) := by
  refine ⟨by rw [List.length_drop,h.left],by rw [List.length_drop,h.right],
    by have := h.proper; omega,?_⟩
  constructor
  · rw [List.take_drop,List.take_drop,Nat.add_sub_of_le hk,h.split.1]
  intro hh
  apply h.split.2
  rw [show d+1 = k+(d-k+1) by omega,List.take_add (i := k),List.take_add (i := k) (l := y),
    h.split.common hk,hh]

end

end TruthMines.Results.AverageTrace
