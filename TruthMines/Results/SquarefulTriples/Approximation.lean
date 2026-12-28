module

public import TruthMines.Results.SquarefulTriples.Quadrant

/-!
# Simultaneous approximation with an integral denominator

Use a square partition of the two remainders. The error bounds stay in
integer arithmetic so they can be used in descent with no rounding loss.
-/

@[expose] public section

open Finset

namespace SquarefulTriples

private def bin (H : ℕ) (z x i : ℤ) := (i*x % z * H) / z

private lemma bin_mem {H : ℕ} (hH : 0 < H) {z : ℤ} (hz : 0 < z) (x i : ℤ) :
    bin H z x i ∈ Ico (0 : ℤ) H := by
  have hp : (0 : ℤ) < H := by positivity
  refine mem_Ico.mpr ⟨Int.ediv_nonneg (mul_nonneg (Int.emod_nonneg _ hz.ne') hp.le) hz.le,
    Int.ediv_lt_of_lt_mul hz ?_⟩
  rw [mul_comm (H : ℤ)]
  exact mul_lt_mul_of_pos_right (Int.emod_lt_of_pos _ hz) hp

private lemma bin_error {H : ℕ} {z x i j : ℤ} (hz : 0 < z)
    (h : bin H z x i = bin H z x j) :
    ∃ u : ℤ, |(H : ℤ) * ((i-j)*x - u*z)| < z := by
  refine ⟨i*x/z - j*x/z,?_⟩
  have he : (i-j)*x - (i*x/z - j*x/z)*z = i*x%z - j*x%z := by
    linarith [Int.emod_add_mul_ediv (i*x) z,Int.emod_add_mul_ediv (j*x) z]
  unfold bin at h
  have hi := Int.ediv_mul_le (i*x%z * H) hz.ne'
  have hj := Int.lt_ediv_add_one_mul_self (i*x%z * H) hz
  rw [h] at hi hj
  rw [he,abs_lt]
  constructor <;> linarith [Int.ediv_mul_le (j*x%z * H) hz.ne',
    Int.lt_ediv_add_one_mul_self (j*x%z * H) hz]

lemma simultaneous {H : ℕ} (hH : 0 < H) {z : ℤ} (hz : 0 < z) (x y : ℤ) :
    ∃ k u v : ℤ, 0 < k ∧ k ≤ (H : ℤ)^2 ∧
      |(H : ℤ) * (k*x-u*z)| < z ∧ |(H : ℤ) * (k*y-v*z)| < z := by
  let s := range (H^2+1)
  let t := Ico (0 : ℤ) H
  let b (i : ℕ) := (bin H z x i,bin H z y i)
  have hc : #(t ×ˢ t) < #s := by simp [s,t,card_product,Int.card_Ico,sq]
  have hm : Set.MapsTo b ↑s ↑(t ×ˢ t) := fun i _ =>
    mem_product.mpr ⟨bin_mem hH hz _ _,bin_mem hH hz _ _⟩
  obtain ⟨i,hi,j,hj,hij,h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hm
  obtain ⟨i,hi,j,hij,h⟩ : ∃ i ∈ s, ∃ j, j < i ∧ b i = b j := by
    rcases lt_or_gt_of_ne hij with h'|h'
    · exact ⟨j,hj,i,h',h.symm⟩
    · exact ⟨i,hi,j,h',h⟩
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  obtain ⟨u,hu⟩ := bin_error hz h₁
  obtain ⟨v,hv⟩ := bin_error hz h₂
  have hi' : (i : ℤ) ≤ (H : ℤ)^2 := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
  exact ⟨i-j,u,v,by omega,by omega,hu,hv⟩

end SquarefulTriples
