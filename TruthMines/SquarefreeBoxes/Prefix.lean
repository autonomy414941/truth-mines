import TruthMines.SquarefreeBoxes.Interval
import TruthMines.SquarefreeBoxes.CRT
import TruthMines.PolynomialPowerFree.Count

/-! # Cancellation of the local main terms on a fibre -/

open Finset Real Filter Polynomial
noncomputable section
namespace PolynomialPowerFree

variable {F : ℤ[X]} {N H : ℕ}

lemma prefix_sum (hf : F ≠ 0) (hn : N ≤ H) (hh : 0 < H)
    (s : Finset ℕ) (hs : ∀ m ∈ s, Squarefree m) :
    √H * (∑ m ∈ s, |actual F 2 N m - (N / (H : ℝ)) * actual F 2 H m|) ≤
      4 * (∑ m ∈ s, min (m : ℝ) (H : ℝ) * actual F 2 H m) + 6 * H * F.natDegree := by
  let t := s.filter (fun m : ℕ => (m : ℝ) ≤ √H)
  have hc : (#t : ℝ) ≤ √H := by
    have ht : t ⊆ Icc 1 ⌊√(H : ℝ)⌋₊ := by
      intro m hm
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hm
      exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (hs m h₁).ne_zero,Nat.le_floor h₂⟩
    refine le_trans (b := (⌊√(H : ℝ)⌋₊ : ℝ)) ?_ (Nat.floor_le (by positivity))
    exact Nat.cast_le.mpr ((card_le_card ht).trans (by simp))
  rw [mul_sum]
  apply (sum_le_sum (s := s) (fun m hm => prefix_error hf hn hh
    (Nat.pos_of_ne_zero (hs m hm).ne_zero))).trans
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
  apply add_le_add le_rfl
  calc
    _ ≤ √H * (6 * √H * (F.natDegree : ℝ)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      linarith only [congrArg (fun x : ℝ => x * F.natDegree) (sq_sqrt (Nat.cast_nonneg (α := ℝ) H))]

lemma prefix_sieve (hf : F ≠ 0) (hn : N ≤ H) (hh : 0 < H) {A : ℝ}
    (h : ∀ s : Finset ℕ, (∀ m ∈ s, Squarefree m) →
      ∑ m ∈ s, min (m : ℝ) (H : ℝ) * actual F 2 H m ≤ A) :
    √H * |(count F 2 N : ℝ) - (N / (H : ℝ)) * count F 2 H| ≤
      4 * A + 6 * H * F.natDegree := by
  refine le_of_tendsto (((sifted_limit F 2 N).sub
    ((sifted_limit F 2 H).const_mul (N / (H : ℝ)))).abs.const_mul (√H)) ?_
  refine Eventually.of_forall fun s => ?_
  let t := s.powerset.image modulus
  have ht (m) (hm : m ∈ t) : Squarefree m := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hm
    exact SquarefreeBoxes.modulus_squarefree u
  apply le_trans _ ((prefix_sum hf hn hh t ht).trans
    (add_le_add (mul_le_mul_of_nonneg_left (h t ht) (by norm_num)) le_rfl))
  rw [sifted_expansion, sifted_expansion, mul_sum, ← sum_sub_distrib,
    show t = s.powerset.image modulus from rfl, sum_image modulus_injective.injOn]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro u _
  rw [mul_left_comm (N / (H : ℝ)), ← mul_sub, abs_mul, abs_neg_one_pow, one_mul]

theorem prefix_means (hf : F ≠ 0) (hn : N ≤ H) (hl : H ≤ 2*N) (hh : 0 < H)
    {A ε : ℝ} (ha : 0 < A) (he : 0 < ε)
    (h : ∀ s : Finset ℕ, (∀ m ∈ s, Squarefree m) →
      ∑ m ∈ s, min (m : ℝ) (H : ℝ) * actual F 2 H m ≤ A * (H : ℝ)^(1+ε)) :
    |(count F 2 N : ℝ)/N - (count F 2 H : ℝ)/H| ≤
      (8*A + 12*F.natDegree) * (H : ℝ)^(ε-1/2) := by
  have hN : 0 < N := by omega
  have hH : (0 : ℝ) < H := by positivity
  have heq : √H * (H : ℝ) * (H : ℝ)^(ε-1/2) = (H : ℝ)^(1+ε) := by
    rw [sqrt_eq_rpow, mul_comm _ (H : ℝ), mul_assoc, ← rpow_add hH,
      show 1/(2:ℝ) + (ε-1/2) = ε by ring, rpow_add hH 1, rpow_one]
  have hl' : (H : ℝ) ≤ 2*N := by exact_mod_cast hl
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < √H * N by positivity)
  have he' : (N : ℝ) * ((count F 2 N : ℝ)/N - (count F 2 H : ℝ)/H) =
      (count F 2 N : ℝ) - N / (H : ℝ) * count F 2 H := by field_simp
  rw [mul_assoc]
  have hb := prefix_sieve hf hn hh h
  have hp := SquarefreeBoxes.pow_side hh he
  calc
    _ = √H * |(count F 2 N : ℝ) - N / (H : ℝ) * count F 2 H| := by
      rw [← he', abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
    _ ≤ (4*A+6*F.natDegree) * (H : ℝ)^(1+ε) := by
      linarith only [hb,mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) F.natDegree)]
    _ = √H * (H : ℝ) * ((4*A+6*F.natDegree) * (H : ℝ)^(ε-1/2)) := by rw [← heq]; ring
    _ ≤ √H * (2 * N : ℝ) * ((4*A+6*F.natDegree) * (H : ℝ)^(ε-1/2)) := by gcongr
    _ = _ := by ring

end PolynomialPowerFree
