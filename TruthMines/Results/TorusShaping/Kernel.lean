module

public import TruthMines.Results.TorusShaping.Energy

/-!
# The fourth-power kernel on the circle

Its real constant coefficient is a collision count. Only the positive-frequency half is used in the filter.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TorusShaping

open Finset Complex

open scoped ComplexConjugate

def dirichlet (m : ℕ) (z : ℂ) := ∑ i ∈ range m, z ^ i

def pairs (m : ℕ) : Finset (ℕ × ℕ) := range m ×ˢ range m

def pairWeight (v : ℕ × ℕ) := v.1 + v.2

def center (m : ℕ) : ℝ := (collisions (pairs m) pairWeight : ℝ)

def peak (m : ℕ) : ℂ → ℂ := upperPart (pairs m) pairWeight

lemma pairWeight_lt {m : ℕ} {x : ℕ × ℕ} (hx : x ∈ pairs m) : pairWeight x < 2*m := by
  simp only [pairs, mem_product, mem_range] at hx
  unfold pairWeight
  omega

lemma center_lower {m : ℕ} (hm : 0 < m) : (m : ℝ) ^ 3 ≤ 2 * center m := by
  have h := collisions_bound (s := pairs m) (t := range (2*m)) (f := pairWeight)
    (fun _ hx => mem_range.mpr (pairWeight_lt hx))
  rw [card_range, pairs, card_product, card_range] at h
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hm : (0:ℝ) < m)
  unfold center pairs
  rw [show (m : ℝ) * (m : ℝ) ^ 3 = ((m : ℝ)*m)^2 by ring, ← mul_assoc,
    mul_comm (m : ℝ) 2]
  exact_mod_cast h

lemma center_pos {m : ℕ} (hm : 0 < m) : 0 < center m := by
  linarith [center_lower hm, pow_pos (by exact_mod_cast hm : 0 < (m : ℝ)) 3]

lemma peak_freq (m : ℕ) (u : ℂ) : PositiveFreq (2*m) (fun z => peak m (u*z)) :=
  upperPart_freq (fun _ hi => (pairWeight_lt hi).le) u

lemma peak_identity (m : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖dirichlet m z‖ ^ 4 = center m + 2 * (peak m z).re := by
  have hs : ∑ v ∈ pairs m, z ^ pairWeight v = dirichlet m z ^ 2 := by
    unfold pairs dirichlet pairWeight
    rw [sum_product, sq, sum_mul]
    simp_rw [pow_add, mul_sum]
  have h := upperPart_identity (pairs m) pairWeight hz
  rw [hs, norm_pow, ← pow_mul] at h
  exact h

lemma peak_norm (m : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : ‖peak m z‖ ≤ (m : ℝ) ^ 4 := by
  have h := upperPart_norm (pairs m) pairWeight hz
  rw [pairs, card_product, card_range, Nat.cast_mul] at h
  rw [show (m : ℝ) ^ 4 = ((m : ℝ) * m) ^ 2 by ring]
  exact h

lemma dirichlet_bound (m : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : ‖dirichlet m z‖ ≤ (m : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp [hz]

lemma dirichlet_off {m : ℕ} (hm : 0 < m) {z u : ℂ} (hz : ‖z‖ = 1) (hu : ‖u‖ = 1)
    (hf : 128 / (m : ℝ) < ‖conj z - u‖) : ‖dirichlet m (u*z)‖ ≤ 2 * (m : ℝ) / 128 := by
  have he : ‖conj z - u‖ = ‖1 - u*z‖ := by
    rw [← one_mul ‖conj z - u‖, ← hz, ← norm_mul, mul_sub, Complex.mul_conj', hz]
    simp [mul_comm]
  rw [he, div_lt_iff₀ (by positivity)] at hf
  have hbound : ‖dirichlet m (u*z)‖ * ‖1 - u*z‖ ≤ 2 := by
    rw [dirichlet, ← norm_mul, geom_sum_mul_neg]
    exact (norm_sub_le _ _).trans (by simp [norm_pow, hz, hu]; norm_num)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 128)]
  calc
    _ ≤ ‖dirichlet m (u*z)‖ * (‖1 - u*z‖ * m) :=
      mul_le_mul_of_nonneg_left hf.le (norm_nonneg _)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hbound (by positivity)

private lemma pair_grid {m : ℕ} {z : ℂ} (hz : ‖z‖ = 1)
    {a b : ℕ} (ha : a < m) (hb : b < m) :
    ∑ j ∈ range (2*m), (pt (2*m) j*z)^a * conj (pt (2*m) j*z)^b =
      if a = b then ((2*m : ℕ) : ℂ) else 0 := by
  calc
    _ = (z ^ a * conj z ^ b) *
        (∑ j ∈ range (2*m), pt (2*m) j ^ a * conj (pt (2*m) j) ^ b) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [map_mul, mul_pow]
      ring
    _ = _ := by
      rw [grid_orth (by omega : a < 2*m) (by omega : b < 2*m)]
      split
      next h => subst b; rw [conj_cancel_pow hz, one_mul]
      next => rw [mul_zero]

lemma parseval_grid (m : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∑ j ∈ range (2*m), ‖dirichlet m (pt (2*m) j*z)‖ ^ 2 = 2 * (m : ℝ) ^ 2 := by
  have aux (w : ℂ) : ((‖dirichlet m w‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ range m, ∑ b ∈ range m, w ^ a * conj w ^ b := by
    rw [Complex.ofReal_pow, ← mul_conj', dirichlet, map_sum, sum_mul]
    simp_rw [map_pow, mul_sum]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [aux]
  rw [sum_comm]
  calc
    _ = ∑ _a ∈ range m, ((2*m : ℕ) : ℂ) := by
      apply sum_congr rfl
      intro a ha
      rw [sum_comm]
      calc
        _ = ∑ b ∈ range m, if a = b then ((2*m : ℕ) : ℂ) else 0 :=
          sum_congr rfl fun b hb => pair_grid hz (mem_range.mp ha) (mem_range.mp hb)
        _ = _ := by simp [ha]
    _ = _ := by simp; ring

end TruthMines.Results.TorusShaping

end
