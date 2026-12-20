module

public import TruthMines.Green25.Parameters
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A two-thirds exponent in Green's Problem 25

The question concerns the union of the restricted sumsets of the classes
in a partition of [1,N]. We use colorings and count ordinary integer sums,
allowing no diagonal pairs. The finite estimate is uniform in the target
fraction. For very small fractions, singletons suffice.
-/

@[expose] public section

open Finset Filter Real

namespace TruthMines.Green25

private theorem singletons {N : ℕ} (hN : 0 < N) (A : ℕ) :
    ∃ c : ℕ → Fin N, A * (sums N c).card < N := by
  let c (x : ℕ) : Fin N := ⟨(x-1)%N, Nat.mod_lt _ hN⟩
  have he : sums N c = ∅ := by
    apply eq_empty_of_forall_notMem
    intro s hs
    simp only [sums, mem_filter] at hs
    obtain ⟨_,x,hx,y,hy,hn,hc,_⟩ := hs
    simp only [mem_Icc] at hx hy
    have hu := congrArg Fin.val hc
    simp only [c, Nat.mod_eq_of_lt (by omega : x-1 < N),
      Nat.mod_eq_of_lt (by omega : y-1 < N)] at hu
    omega
  exact ⟨c, by simpa [he] using hN⟩

/-- Uniform quantitative bound. For each integer A ≥ 1 we can force the
restricted sum union below N/A. The bound on (log k)³ is stated without
fractional powers and holds even when A depends on N. -/
theorem green25_quantitative {N : ℕ} (hN : 3 ≤ N) (A : ℕ) :
    ∃ k : ℕ, (log (k:ℝ))^3 ≤
        512^3 * (log (N:ℝ))^2 * (1 + log (log (N:ℝ)) + log ((A:ℝ)+1)) ∧
      ∃ c : ℕ → Fin k, A * (sums N c).card < N := by
  have hn : 1 ≤ log (N:ℝ) :=
    (le_log_iff_exp_le (by positivity)).mpr (exp_one_lt_three.le.trans (by exact_mod_cast hN))
  let n := log (N:ℝ)
  let B := 1 + log n + log ((A:ℝ)+1)
  have hB : 1 ≤ B := by
    unfold B n
    linarith [log_nonneg hn, log_nonneg (show (1:ℝ) ≤ (A:ℝ)+1 by simp)]
  let t := ⌈192*B⌉₊
  have ht : 192*B ≤ (t:ℝ) := Nat.le_ceil _
  have ht0 : 0 < t := by exact_mod_cast (show (0:ℝ) < t by linarith)
  have ht1 : (t:ℝ) ≤ 193*B := by
    have hv : (t:ℝ) < 192*B+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  by_cases hu : (t:ℝ) ≤ 32*n
  · obtain ⟨k,hk,hc⟩ := parameter_bound (by omega : 0 < N) hn ht0 hu (A := A) ht
    refine ⟨k, hk.trans ?_, hc⟩
    change 8^3 * (t:ℝ) * (32*n)^2 ≤ 512^3 * n^2 * B
    linarith only [mul_le_mul_of_nonneg_right ht1 (sq_nonneg n),
      mul_nonneg (sq_nonneg n) (show 0 ≤ B by linarith)]
  · refine ⟨N, ?_, singletons (by omega) A⟩
    change n^3 ≤ 512^3 * n^2 * B
    have hh : n ≤ 512^3 * B := by linarith
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg n)]

/-- For every positive ε the number of colors needed to push the restricted
sum union below any fixed positive fraction of N is eventually at most
exp((log N)^(2/3 + ε)). Take A = 10 for Green's threshold. -/
theorem green25_ball_coloring (ε : ℝ) (hε : 0 < ε) (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ k : ℕ, (k : ℝ) ≤ exp ((log (N : ℝ)) ^ (2 / 3 + ε)) ∧
      ∃ c : ℕ → Fin k, A * (sums N c).card < N := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ho := ht.eventually ((isLittleO_log_rpow_atTop
    (by positivity : 0 < ε*3)).bound (by norm_num : (0:ℝ) < 1 / (2*512^3)))
  filter_upwards [ho, ht.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp ht).eventually_ge_atTop (1 + log ((A:ℝ)+1)),
    eventually_ge_atTop 3] with N h₁ h₂ h₃ hN
  obtain ⟨k,hk,hc⟩ := green25_quantitative hN A
  refine ⟨k, ?_, hc⟩
  have hk0 : 0 < k := (hc.choose 0).pos
  apply (log_le_iff_le_exp (by positivity)).mp
  simp only [Function.comp_apply] at h₂ h₃
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h₂),
    abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ log (N:ℝ)) _)] at h₁
  have hu : 512^3 * (1 + log (log (N:ℝ)) + log ((A:ℝ)+1)) ≤
      (log (N:ℝ))^(ε*3) := by linarith only [h₁, h₃]
  have hv : (log (k:ℝ))^3 ≤ ((log (N:ℝ))^(2/3+ε))^3 := by
    have hn : 0 < log (N:ℝ) := by linarith
    rw [← Real.rpow_mul_natCast hn.le, show (2/3+ε)*↑(3:ℕ) = ↑(2:ℕ) + ε*3 by push_cast; ring,
      Real.rpow_add hn, Real.rpow_natCast]
    linarith only [hk, mul_le_mul_of_nonneg_left hu (sq_nonneg (log (N:ℝ)))]
  exact le_of_not_gt fun h => hv.not_gt (pow_lt_pow_left₀ h (by positivity) (by decide))

end TruthMines.Green25
