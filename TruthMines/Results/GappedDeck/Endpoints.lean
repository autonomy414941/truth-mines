module

public import TruthMines.Results.GappedDeck.Weights

/-!
# Recovering both end letters from three levels
-/

@[expose] public section

namespace TruthMines.Results.GappedDeck

noncomputable section

open Finset Polynomial

variable {i j k l m n N a b t r : ℕ} {x y : ℕ → Bool} {d : ℕ → ℝ}

lemma Moments.left (h : Moments N k d) (hj : j < k) : dot N d (count j) = 0 := by
  simpa only [count_zero,mul_one] using h j 0 hj

lemma Moments.right (h : Moments N k d) (hj : j < k) :
    dot N d (fun i => count j (N-i)) = 0 := by
  simpa only [count_zero,one_mul] using h 0 j (by omega)

lemma Moments.constant (h : Moments N k d) (hk : 0 < k) (c : ℝ) :
    dot N d (fun _ => c) = 0 := by
  simpa only [count_zero,mul_one,h.left hk,mul_zero] using
    (dot_smul N d c (count 0)).trans (by rw [h.left hk,mul_zero])

lemma spike_reverse (hi : i ≤ N) (ha : a ≤ N) : spike a (N-i) = spike (N-a) i := by
  unfold spike
  simp only [show N-i = a ↔ i = N-a by omega]

lemma Moments.ends_sum (h : Moments N k d) (hk : 1 < k) : d 0 + d N = 0 := by
  have he : dot N d (fun i => count 1 i + count 1 (N-i)) =
      dot N d (fun i => (N:ℝ)-2 + (spike 0 i + spike N i)) := by
    refine dot_congr fun i hi => ?_
    rw [count_one,count_one,Nat.cast_sub hi,spike_reverse hi (Nat.zero_le _),Nat.sub_zero]
    ring
  rw [dot_add,h.left hk,h.right hk,dot_add,h.constant (by omega),dot_add,
    dot_spike _ (Nat.zero_le _),dot_spike _ le_rfl] at he
  linarith

lemma Moments.ends_diff (h : Moments N k d) (hk : 2 < k) (hn : 2 ≤ N) :
    ((N:ℝ)+1)*d 0 = d (N-1) - d 1 := by
  have he : dot N d (fun i => count 2 i - count 2 (N-i)) =
      dot N d (fun i => ((N:ℝ)-5)*count 1 i + (((N:ℝ)-5)*(1-(N:ℝ)/2)) -
        ((N:ℝ)-2)*spike 0 i - spike 1 i + 3*spike N i + spike (N-1) i) := by
    refine dot_congr fun i hi => ?_
    rw [count_two,count_two,count_one,Nat.cast_sub hi,
      spike_reverse hi (Nat.zero_le _),Nat.sub_zero,spike_reverse hi (by omega : 1 ≤ N)]
    ring
  rw [dot_sub,h.left hk,h.right hk,dot_add,dot_add,dot_sub,dot_sub,dot_add,
    dot_smul,h.left (by omega : 1 < k),h.constant (by omega),dot_smul,dot_spike _ (Nat.zero_le _),
    dot_spike _ (by omega : 1 ≤ N),dot_smul,dot_spike _ le_rfl,
    dot_spike _ (Nat.sub_le N 1)] at he
  linarith only [he,h.ends_sum (by omega)]

lemma delta_cases (x y : ℕ → Bool) (i : ℕ) :
    delta x y i = 0 ∨ |delta x y i| = 1 := by
  unfold delta bit
  cases x i <;> cases y i <;> norm_num

lemma delta_le (x y : ℕ → Bool) (i : ℕ) : |delta x y i| ≤ 1 := by
  rcases delta_cases x y i with h|h <;> simp [h]

lemma endpoints (h : Moments N k (delta x y)) (hk : 2 < k) (hn : 2 ≤ N) :
    delta x y 0 = 0 ∧ delta x y N = 0 := by
  have he := h.ends_sum (by omega)
  rcases delta_cases x y 0 with hz|hz
  · exact ⟨hz,by linarith⟩
  have hh := abs_sub (delta x y (N-1)) (delta x y 1)
  rw [← h.ends_diff hk hn,abs_mul,hz,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)+1)] at hh
  have hn' : 2 ≤ (N:ℝ) := by exact_mod_cast hn
  exfalso
  linarith [delta_le x y (N-1),delta_le x y 1]

end

end TruthMines.Results.GappedDeck
