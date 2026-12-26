module

public import TruthMines.Results.SparseGap.Variation

/-!
# Zeros of the two components of a trigonometric polynomial

Multiplying a component by z^d on the circle turns it into a polynomial
of degree at most 2d. We also keep the possibility of a zero component.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseGap

open Polynomial Finset Real Core.NumberTheory.MahlerMeasure.LogKernel
open scoped ComplexConjugate

lemma circle_turn (t : ℝ) : circleMap 0 1 t = turn t := by simp [circleMap, turn]

lemma turn_ne (t : ℝ) : turn t ≠ 0 := Complex.exp_ne_zero _

lemma finite_zeros {P : ℂ[X]} (hp : P ≠ 0) :
    ∃ s : Finset ℝ, #s ≤ P.natDegree ∧ (∀ t ∈ s, t ∈ Set.Ioo 0 (2*π)) ∧
      ∀ t ∈ Set.Ioo 0 (2*π), P.eval (turn t) = 0 → t ∈ s := by
  classical
  let S := {t : ℝ | t ∈ Set.Ioo 0 (2*π) ∧ P.eval (turn t) = 0}
  have hi : Set.InjOn turn S := by
    have hc := injOn_circleMap_of_abs_sub_le' (c := 0) (R := 1) one_ne_zero
      (show 2*π - 0 ≤ 2*π by simp)
    rw [show circleMap 0 1 = turn from funext circle_turn] at hc
    exact hc.mono fun t ht ↦ Set.Ioo_subset_Ico_self ht.1
  have hs : turn '' S ⊆ (P.roots.toFinset : Set ℂ) := by
    rintro _ ⟨t,ht,rfl⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr ht.2)
  have hf := Set.Finite.of_finite_image ((P.roots.toFinset.finite_toSet).subset hs) hi
  refine ⟨hf.toFinset,?_,fun t ht ↦ (hf.mem_toFinset.mp ht).1,
    fun t ht he ↦ hf.mem_toFinset.mpr ⟨ht,he⟩⟩
  rw [← Set.ncard_eq_toFinset_card S hf, ← hi.ncard_image]
  refine (Set.ncard_le_ncard hs).trans ?_
  rw [Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

variable {ι : Type*} {s : Finset ι} {a : ι → ℕ} {d : ℕ}

private lemma reverse_mode (t : ℝ) {j : ℕ} (hj : j ≤ d) :
    turn t ^ (d-j) = turn t ^ d * conj (turn t ^ j) := by
  have he : turn t * conj (turn t) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_turn,one_pow,Complex.ofReal_one]
  rw [map_pow,← Nat.sub_add_cancel hj, Nat.add_sub_cancel, pow_add, mul_assoc,
    ← mul_pow, he,one_pow,mul_one]

private lemma component_zeros (ha : ∀ i ∈ s, a i ≤ d) (c : ι → ℂ) (z : ℂ)
    (g : ℝ → ℝ) (he : ∀ t, g t = 0 ↔
      wave s a c t + z * conj (wave s a c t) = 0) : FewZeros d g := by
  let P := ∑ i ∈ s, (C (c i) * X^(d + a i) + C (z * conj (c i)) * X^(d - a i))
  have hp : P.natDegree ≤ 2*d := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have hu := ha i hi
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_X_pow_le _ _).trans (by omega))
      ((natDegree_C_mul_X_pow_le _ _).trans (by omega)))
  have hv (t) : P.eval (turn t) = turn t ^ d *
      (wave s a c t + z * conj (wave s a c t)) := by
    unfold P wave
    rw [eval_finsetSum,map_sum,mul_sum,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [eval_add,eval_mul,eval_mul,eval_C,eval_C,eval_pow,eval_pow,eval_X,
      map_mul,pow_add,reverse_mode t (ha i hi)]
    ring
  have hw (t) : P.eval (turn t) = 0 ↔ g t = 0 := by
    rw [he,hv,mul_eq_zero,or_iff_right (pow_ne_zero _ (turn_ne t))]
  by_cases hn : P = 0
  · exact .inl fun t ↦ (hw t).mp (by simp [hn])
  obtain ⟨T,ht,hT,ht'⟩ := finite_zeros hn
  exact .inr ⟨T,ht.trans hp,hT,fun t h e ↦ ht' t h ((hw t).mpr e)⟩

lemma real_zeros (ha : ∀ i ∈ s, a i ≤ d) (c : ι → ℂ) :
    FewZeros d (fun t ↦ (wave s a c t).re) := by
  apply component_zeros ha c 1
  intro t
  simp [Complex.add_conj]

lemma imag_zeros (ha : ∀ i ∈ s, a i ≤ d) (c : ι → ℂ) :
    FewZeros d (fun t ↦ (wave s a c t).im) := by
  apply component_zeros ha c (-1)
  intro t
  rw [neg_one_mul,← sub_eq_add_neg,Complex.sub_conj]
  simp

end TruthMines.Results.SparseGap
