module

public import TruthMines.Results.CriticalTwists.Fees

@[expose] public noncomputable section

namespace TruthMines.Results.CriticalTwists

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # More than 0.26 times the squared denominator bound -/

open TwistDisks Filter

private theorem share_sum (n : ℕ) :
    ∑ r ∈ Icc 1 n, share r = 3/8 * (n:ℝ)^2 +
      if 2 ∣ n then (n:ℝ)/4 else (n:ℝ)/2+1/8 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),ih,share]
    split_ifs <;> try omega
    all_goals push_cast; ring

private theorem share_bounds (n : ℕ) :
    3/8 * (n:ℝ)^2 ≤ ∑ r ∈ Icc 1 n, share r ∧
    ∑ r ∈ Icc 1 n, share r ≤ 3/8 * (n:ℝ)^2+n := by
  rw [share_sum]
  split
  · constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  next he =>
    have : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    constructor <;> linarith

private theorem share_mul {k : ℕ} (hk : Odd k) (r : ℕ) :
    share (k*r) = k * share r := by
  have h : 2 ∣ k*r ↔ 2 ∣ r :=
    ⟨(Nat.coprime_two_left.mpr hk).dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩
  simp only [share,h,Nat.cast_mul]
  split <;> ring

private theorem grouped (N : ℕ) :
    (∑ r ∈ Icc 1 N, ∑ k ∈ r.divisors, share r * cost k) =
      ∑ k ∈ Icc 1 N, (∑ r ∈ Icc 1 (N/k), share r) * k * cost k := by
  let f := fun k r => share (k*r) * cost k
  refine Eq.trans ?_ ((sum_pairs N f).trans ?_)
  · refine sum_congr rfl fun r _ => ?_
    rw [Nat.sum_divisorsAntidiagonal f]
    refine sum_congr rfl fun k hk => ?_
    dsimp [f]
    rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hk).1]
  refine sum_congr rfl fun k _ => ?_
  simp only [sum_mul]
  refine sum_congr rfl fun r _ => ?_
  dsimp [f]
  by_cases h : Odd k
  · rw [share_mul h,mul_comm (k:ℝ)]
  simp [cost,fee,h]

private theorem by_divisor {N k : ℕ} (hk : 0 < k) :
    (∑ r ∈ Icc 1 (N/k), share r) * k * cost k ≤
      3/8 * (N:ℝ)^2 * (cost k / k) + N * cost k := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have h : ((N/k:ℕ):ℝ) ≤ N/k := Nat.cast_div_le
  have h' := pow_le_pow_left₀ (by positivity) h 2
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (share_bounds (N/k)).2 hp.le)
    (cost_nonneg k)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 3/8)) h) hp.le)
      (cost_nonneg k)).trans (le_of_eq ?_)
  field_simp

def population (N : ℕ) : ℝ :=
  ∑ r ∈ Icc 1 N, wt r * ((level (modulus r)).card:ℝ)

theorem population_lower : ∀ᶠ N : ℕ in atTop, 26/100 * (N:ℝ)^2 ≤ population N := by
  filter_upwards [eventually_ge_atTop 20000000] with N hN
  have hn : (20000000:ℝ) ≤ N := by exact_mod_cast hN
  have hu := sum_le_sum (s := Icc 1 N) (fun r hr => cost_bound (mem_Icc.mp hr).1)
  rw [sum_add_distrib,grouped] at hu
  have hv := sum_le_sum (s := Icc 1 N)
    (fun k hk => by_divisor (N := N) (show 0 < k from (mem_Icc.mp hk).1))
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hv
  have hm := mul_le_mul_of_nonneg_left (cost_sum N) (by positivity : (0:ℝ) ≤ 3/8*N^2)
  have hm' := mul_le_mul_of_nonneg_left (cost_crude N) (Nat.cast_nonneg (α := ℝ) N)
  unfold population
  nlinarith [ (share_bounds N).1, mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) N)]

theorem population_upper (N : ℕ) : population N ≤ (N:ℝ)^2 := by
  unfold population
  refine (sum_le_card_nsmul _ _ (N:ℝ) (fun r hr => (weight_level r).trans
    (Nat.cast_le.mpr (mem_Icc.mp hr).2))).trans ?_
  simp [Nat.card_Icc,nsmul_eq_mul,sq]

end TruthMines.Results.CriticalTwists
