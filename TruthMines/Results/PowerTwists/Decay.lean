module

public import TruthMines.Results.PowerTwists.Shells

/-!
# Geometric decay away from the maximizing face
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

variable {ι : Type} [Fintype ι] {c w : ι → ℕ} {α β : ℝ}

private lemma choose_gap (h : Optimum c w α) (hl : α < β) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ α ∧ δ ≤ β-α ∧
      ∀ i, i ∉ maxima c w α → δ ≤ α*c i - w i := by
  let f (i : ι) := if i ∈ maxima c w α then α else α*c i - w i
  obtain ⟨j,_,hj⟩ := univ.exists_min_image f (h.attained.mono (subset_univ _))
  have hp : 0 < f j := by
    unfold f
    split
    · exact h.positive
    next hj => exact sub_pos.mpr ((h.bound j).lt_of_ne (mt mem_maxima.mpr hj))
  refine ⟨min (f j) (min α (β-α)),lt_min hp (lt_min h.positive (sub_pos.mpr hl)),
    (min_le_right ..).trans (min_le_left ..),(min_le_right ..).trans (min_le_right ..),?_⟩
  intro i hi
  apply (min_le_left ..).trans
  simpa only [f,ite_eq_right hi] using hj i (mem_univ _)

private lemma deficit {δ : ℝ}
    (hd : ∀ i, i ∉ maxima c w α → δ ≤ α*c i - w i) (t : ι → ℕ) :
    (grade w t:ℝ) + δ * ((∑ i, if i ∈ maxima c w α then 0 else t i : ℕ):ℝ) ≤
      α * grade c t := by
  simp only [grade,Nat.cast_sum,Nat.cast_mul,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ maxima c w α
  · rw [ite_eq_left hi,Nat.cast_zero,mul_zero,add_zero,← mul_assoc,mem_maxima.mp hi]
  rw [ite_eq_right hi,← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hd i hi]) (by positivity)

def scaleTerm (c w : ι → ℕ) (β : ℝ) (T : ℕ) (t : ι → ℕ) : ℝ :=
  2 ^ grade w t * min 1 (((2:ℝ)^T / (2:ℝ)^grade c t)^β)

theorem decay (h : Optimum c w α) (hl : α < β) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ (T : ℕ) (t : ι → ℕ),
      scaleTerm c w β T t ≤ (2:ℝ)^(α*T) * q ^ loss c w α T t := by
  obtain ⟨δ,hp,h₁,h₂,hd⟩ := choose_gap h hl
  refine ⟨2^(-δ),by positivity,rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith),?_⟩
  intro T t
  have hh := deficit hd t
  have ht : (0:ℝ) < 2 := by norm_num
  rw [scaleTerm,← rpow_mul_natCast ht.le,← rpow_add ht]
  rcases le_total (grade c t) T with he|he
  · apply (mul_le_of_le_one_right (by positivity) (min_le_left ..)).trans
    rw [← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    rw [loss,Nat.sub_eq_zero_of_le he,zero_add,Nat.cast_add,Nat.cast_sub he]
    linarith only [hh,mul_le_mul_of_nonneg_right h₁
      (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr he))]
  apply (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)).trans
  rw [← rpow_natCast 2 T,← rpow_natCast 2 (grade c t),← rpow_sub ht,
    ← rpow_mul ht.le,← rpow_natCast 2 (grade w t),← rpow_add ht]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  rw [loss,Nat.sub_eq_zero_of_le he,add_zero,Nat.cast_add,Nat.cast_sub he]
  linarith only [hh,mul_le_mul_of_nonneg_right h₂
    (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr he))]

end PowerTwists
