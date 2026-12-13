import TruthMines.PolynomialPowerFree.Moment

/-!
# Weighted counts of power divisors

The moment bound holds simultaneously for every exponent k ≥ 2
and every finite collection of moduli. Zeros of F are excluded.
-/

open Filter Polynomial Real Finset AbcCounting

noncomputable section

namespace PolynomialPowerFree

def hit (F : ℤ[X]) (k m n : ℕ) : ℝ :=
  if value F n ≠ 0 ∧ m^k ∣ value F n then 1 else 0

def actual (F : ℤ[X]) (k N m : ℕ) : ℝ := ∑ n ∈ range N, hit F k m n

lemma hit_nonneg (F : ℤ[X]) (k m n : ℕ) : 0 ≤ hit F k m n := by
  unfold hit; split <;> norm_num

lemma actual_nonneg (F : ℤ[X]) (k N m : ℕ) : 0 ≤ actual F k N m :=
  sum_nonneg (fun _ _ => hit_nonneg ..)

lemma actual_eq_card (F : ℤ[X]) (k N m : ℕ) :
    actual F k N m = #((range N).filter (fun n => value F n ≠ 0 ∧ m^k ∣ value F n)) := by
  simp [actual, hit]

private lemma weighted_at {p : ℝ} (hp : 1 < p) {l : ℕ} (hl : 0 < l)
    (F : ℤ[X]) (n : ℕ) (s : Finset ℕ) :
    ∑ m ∈ s, (m : ℝ)^l * hit F (l+1) m n ≤ (weight F n)^p * series p := by
  by_cases hn : value F n = 0
  · have hs := series_pos hp
    simp only [hit, hn, ne_eq, not_true_eq_false,
      false_and, ite_false, mul_zero, sum_const_zero]
    exact mul_nonneg (rpow_nonneg (weight_nonneg F n) _) hs.le
  simp only [hit, hn, ne_eq, not_false_eq_true, true_and, mul_ite, mul_one, mul_zero, ← sum_filter]
  exact power_sum hp hl hn _ (fun m hm => (mem_filter.mp hm).2)

def Weighted (F : ℤ[X]) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N l : ℕ), 1 ≤ N → 1 ≤ l → ∀ s : Finset ℕ,
    ∑ m ∈ s, (m : ℝ)^l * actual F (l+1) N m ≤ C * (N : ℝ) ^ (1+ε)

theorem weighted_of_tails {F : ℤ[X]} (hu : ∀ δ : ℝ, 0 < δ → LargeValues F δ)
    {ε : ℝ} (he : 0 < ε) : Weighted F ε := by
  let δ := ε/2
  let p := (1+ε)/(1+δ)
  have hd : 0 < δ := by unfold δ; linarith
  have hp : 1 < p := (one_lt_div (by positivity : 0 < 1+δ)).mpr (by unfold δ; linarith)
  have hs := series_pos hp
  obtain ⟨C,hC,h⟩ := hu δ hd
  refine ⟨C^p * series p * series p, by positivity, ?_⟩
  intro N l hN hl s
  have hin : 0 < (N : ℝ) := by exact_mod_cast hN
  have hm := moment_of_distribution (weight F) (weight_nonneg F) hp
    (by positivity : 0 ≤ C * (N : ℝ)^(1+δ)) (range N)
    (fun t ht Y hY hy => h N hN Y hY t ht hy)
  simp only [actual, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ n ∈ range N, weight F n ^ p * series p :=
      sum_le_sum (fun n _ => weighted_at hp hl F n s)
    _ = _ := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hm hs.le
    _ = _ := by
      rw [mul_rpow hC.le (by positivity), ← rpow_mul hin.le,
        show (1+δ)*p = 1+ε from mul_div_cancel₀ _ (by positivity : (1:ℝ)+δ ≠ 0)]
      ring

end PolynomialPowerFree
