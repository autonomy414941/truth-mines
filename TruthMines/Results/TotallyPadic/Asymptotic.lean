module

public import TruthMines.Results.TotallyPadic.Extrema

/-!
# Sharp large-prime asymptotics over the totally p-adic field

This answers the question on p-dependence in §5.6 of Dimitrov's
arXiv:1912.12545, including both the infimum and the liminf at degree 2.
In fact the estimate holds for every positive relative degree o(log p).
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TotallyPadic

open Real Filter Topology

private lemma normalized_bounds {p : Nat.Primes} {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : x ∈ Set.Icc ((log p.val - n * log 2) / (n * (p.val + 1 : ℝ))) (cap p / n)) :
    (1 - n / log p.val * log 2) / (1 + 1 / (p.val : ℝ)) ≤ n * p.val * x / log p.val ∧
    n * p.val * x / log p.val ≤ (1 + log 2 / log p.val) / (1 - 1 / (p.val : ℝ)) := by
  have hp : (1:ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hp0 : (0:ℝ) < p.val := by linarith
  have hl := log_pos hp
  have hd : (0:ℝ) < p.val - 1 := by linarith
  have hm : Monotone (fun u : ℝ ↦ n * p.val * u / log p.val) :=
    fun _ _ h ↦ div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) hl.le
  constructor
  · refine le_trans (le_of_eq ?_) (hm hx.1)
    dsimp
    field_simp
  · have hlog : log (p.val + 1 : ℝ) ≤ log p.val + log 2 := by
      rw [← log_mul hp0.ne' (by norm_num)]
      exact log_le_log (by positivity) (by linarith)
    have hcap : cap p / n ≤ ((log p.val + log 2) / (p.val - 1 : ℝ)) / n :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hlog hd.le) (by positivity)
    refine (hm (hx.2.trans hcap)).trans_eq ?_
    dsimp
    field_simp

private lemma primes_tendsto : Tendsto (fun p : Nat.Primes ↦ (p.val : ℝ)) cofinite atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  rw [← Nat.cofinite_eq_atTop]
  exact Subtype.val_injective.tendsto_cofinite

private lemma squeeze {n : Nat.Primes → ℕ} (hn : ∀ p, 0 < n p)
    (hsmall : Tendsto (fun p ↦ (n p : ℝ) / log p.val) cofinite (𝓝 0))
    {x : Nat.Primes → ℝ}
    (hx : ∀ p, x p ∈ Set.Icc ((log p.val - n p * log 2) / (n p * (p.val + 1 : ℝ)))
      (cap p / n p)) :
    Tendsto (fun p ↦ n p * p.val * x p / log p.val) cofinite (𝓝 1) := by
  have h1 : Tendsto (fun _ : Nat.Primes ↦ (1:ℝ)) cofinite (𝓝 1) := tendsto_const_nhds
  have h2 : Tendsto (fun _ : Nat.Primes ↦ log 2) cofinite (𝓝 (log 2)) := tendsto_const_nhds
  have hi := h1.div_atTop primes_tendsto
  have hl := h2.div_atTop (tendsto_log_atTop.comp primes_tendsto)
  have hlo := (h1.sub (hsmall.mul h2)).div (h1.add hi) (by norm_num)
  have hhi := (h1.add hl).div (h1.sub hi) (by norm_num)
  simp only [zero_mul, sub_zero, add_zero, div_one] at hlo hhi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
    (fun p ↦ (normalized_bounds (hn p) (hx p)).1)
    (fun p ↦ (normalized_bounds (hn p) (hx p)).2)

/-- As p runs over the primes, both the least possible nontorsion height
(infimum) and the first accumulation level (liminf over points) are
asymptotic to log p / (n p), for any relative degrees n = o(log p). -/
theorem relative_height_asymptotic_proof (n : Nat.Primes → ℕ) (hn : ∀ p, 0 < n p)
    (hsmall : Tendsto (fun p ↦ (n p : ℝ) / log p.val) cofinite (𝓝 0)) :
    Tendsto (fun p ↦ n p * p.val * infimum p (n p) / log p.val) cofinite (𝓝 1) ∧
    Tendsto (fun p ↦ n p * p.val * essentialMinimum p (n p) / log p.val) cofinite (𝓝 1) :=
  ⟨squeeze hn hsmall (fun p ↦ (extrema_bounds_proof p (hn p)).1),
   squeeze hn hsmall (fun p ↦ (extrema_bounds_proof p (hn p)).2)⟩

end TruthMines.Results.TotallyPadic
