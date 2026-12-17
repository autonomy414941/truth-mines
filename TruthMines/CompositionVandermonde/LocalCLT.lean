module

public import TruthMines.CompositionVandermonde.SmallAlphabets
public import TruthMines.Composition.Factorial
public import TruthMines.Composition.Benchmark
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Fixed-alphabet Local-CLT asymptotic rate bound and separation from multinomial entropy

For every fixed alphabet size `q ≥ 2`, we establish the two-sided Local-CLT asymptotic
for `log (inverseChance q k)` and the asymptotic lower bound for D'yachkov, Polyanskii,
Vorobyev and Shchukin's multinomial Shannon-entropy benchmark `Composition.benchmark q h`
by induction on `q` via 1D binomial projections. Choosing `m ≍ s^(3/4)` in our even and odd
multi-band Vandermonde bounds `compEvenBound` and `compOddBound` yields a unified all-order
upper bound `compVandermondeRate q h` (covering both even and odd `h ≥ 3`) that eliminates
the entire `+(q - 1) / (2 h)` second-order constant of `Composition.benchmark q h`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.CompositionVandermonde

open Finset Function Real Filter
open scoped Classical Topology

open TruthMines.Composition

/-! ### Part 1: Two-sided Robbins-Stirling, elementary Taylor/Hoeffding bounds, and 1D Binomial -/

private theorem log_factorial_lower {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * log n - n + log n / 2 + log (2 * π) / 2 ≤ log (n.factorial : ℝ) :=
  Stirling.le_log_factorial_stirling (by omega)

private theorem log_factorial_upper {n : ℕ} (hn : 1 ≤ n) :
    log (n.factorial : ℝ) ≤
      (n : ℝ) * log n - n + log n / 2 + log (2 * π) / 2 + 1 / (12 * (n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hstep (K : ℕ) :
      log (Stirling.stirlingSeq n) - log (Stirling.stirlingSeq (K + n)) ≤
        1 / (12 * (n : ℝ)) := by
    let f (k : ℕ) : ℝ := log (Stirling.stirlingSeq (k + n))
    let g (k : ℕ) : ℝ := 1 / (12 * ((k + n : ℕ) : ℝ))
    have hdiff (k : ℕ) (_ : k ∈ range K) : f k - f (k + 1) ≤ g k - g (k + 1) := by
      have hs := Stirling.log_stirlingSeq_sdiff_le (k + n)
      have hnk : (0 : ℝ) < ((k + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + n)
      have hnk1 : (0 : ℝ) < ((k + n : ℕ) : ℝ) + 1 := by positivity
      have hge : 1 / (12 * ((k + n : ℕ) : ℝ) * (((k + n : ℕ) : ℝ) + 1)) =
          g k - g (k + 1) := by
        dsimp [g]
        push_cast
        field_simp [hnk.ne', hnk1.ne']
        ring
      dsimp [f]
      rw [show k + 1 + n = k + n + 1 by omega, ← hge]
      exact hs
    have hsum := sum_le_sum hdiff
    rw [sum_range_sub', sum_range_sub'] at hsum
    dsimp [f, g] at hsum
    rw [Nat.zero_add] at hsum
    have hgK : 0 ≤ 1 / (12 * ((K + n : ℕ) : ℝ)) := by positivity
    linarith
  have htend : Tendsto (fun K : ℕ ↦
      log (Stirling.stirlingSeq n) - log (Stirling.stirlingSeq (K + n)))
      atTop (𝓝 (log (Stirling.stirlingSeq n) - log (√π))) := by
    have hs := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat n)
    have hlog := (continuousAt_log (by positivity : √π ≠ 0)).tendsto.comp hs
    exact tendsto_const_nhds.sub hlog
  have hlim : log (Stirling.stirlingSeq n) - log (√π) ≤ 1 / (12 * (n : ℝ)) :=
    le_of_tendsto' htend hstep
  have hform := Stirling.log_stirlingSeq_formula n
  rw [log_div hn0.ne' (exp_pos 1).ne', log_exp,
    log_mul two_ne_zero hn0.ne'] at hform
  have hpi : log (√π) = log π / 2 := log_sqrt pi_pos.le
  have h2pi : log (2 * π) = log 2 + log π := log_mul two_ne_zero pi_pos.ne'
  linarith

private theorem abs_log_one_add_le_two {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |log (1 + u)| ≤ 2 * |u| := by
  have hu_ge : -1 / 2 ≤ u := by linarith [(abs_le.mp hu).1]
  have h1u : 1 / 2 ≤ 1 + u := by linarith
  have h1u_pos : 0 < 1 + u := by linarith
  by_cases h0 : 0 ≤ u
  · rw [abs_of_nonneg (log_nonneg (by linarith)), abs_of_nonneg h0]
    linarith [log_le_sub_one_of_pos h1u_pos]
  · push Not at h0
    have hlog_neg : log (1 + u) ≤ 0 := log_nonpos h1u_pos.le (by linarith)
    rw [abs_of_nonpos hlog_neg, abs_of_neg h0, ← log_inv]
    have hinv : (1 + u)⁻¹ - 1 = -u / (1 + u) := by
      field_simp [h1u_pos.ne']
      ring
    have hdiv : -u / (1 + u) ≤ 2 * (-u) := by
      rw [div_le_iff₀ h1u_pos]
      nlinarith
    exact (log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)).trans (by rw [hinv]; exact hdiv)

private theorem abs_log_one_add_sub_quad_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |log (1 + u) - (u - u ^ 2 / 2)| ≤ 14 * |u| ^ 3 := by
  have hu_ge : -1 / 2 ≤ u := by linarith [(abs_le.mp hu).1]
  have h1u_pos : 0 < 1 + u := by linarith
  let y := log (1 + u)
  have hey : exp y = 1 + u := exp_log h1u_pos
  have hy_le : |y| ≤ 2 * |u| := abs_log_one_add_le_two hu
  have hy1 : |y| ≤ 1 := by linarith
  have hb2 := Real.abs_exp_sub_one_sub_id_le hy1
  rw [hey] at hb2
  have hb3 := Real.exp_bound hy1 (n := 3) (by decide)
  rw [hey, sum_range_succ, sum_range_succ, sum_range_one] at hb3
  norm_num [Nat.factorial] at hb3
  have hb3' : |u - y - y ^ 2 / 2| ≤ |y| ^ 3 := by
    have hrew : 1 + u - (1 + y + y ^ 2 / 2) = u - y - y ^ 2 / 2 := by ring
    rw [hrew] at hb3
    have h29 : |y| ^ 3 * (2 / 9) ≤ |y| ^ 3 :=
      mul_le_of_le_one_right (pow_nonneg (abs_nonneg y) 3) (by norm_num)
    exact hb3.trans h29
  have hy3 : |y| ^ 3 ≤ 8 * |u| ^ 3 := by
    calc
      |y| ^ 3 ≤ (2 * |u|) ^ 3 := pow_le_pow_left₀ (abs_nonneg y) hy_le 3
      _ = 8 * |u| ^ 3 := by ring
  have huy_diff : |y - u| ≤ 4 * |u| ^ 2 := by
    have hrew : u - y = 1 + u - 1 - y := by ring
    have h1 : |y - u| ≤ y ^ 2 := by rw [abs_sub_comm, hrew]; exact hb2
    have h2 : y ^ 2 ≤ (2 * |u|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg y) hy_le 2
    linarith [show (2 * |u|) ^ 2 = 4 * |u| ^ 2 by ring]
  have hy_plus_u : |y + u| ≤ 3 * |u| := by
    calc
      |y + u| ≤ |y| + |u| := abs_add_le y u
      _ ≤ 2 * |u| + |u| := by linarith
      _ = 3 * |u| := by ring
  have hsq_diff : |y ^ 2 / 2 - u ^ 2 / 2| ≤ 6 * |u| ^ 3 := by
    have hfac : |y ^ 2 / 2 - u ^ 2 / 2| = |y - u| * |y + u| / 2 := by
      have : y ^ 2 / 2 - u ^ 2 / 2 = (y - u) * (y + u) / 2 := by ring
      rw [this, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hfac]
    have hmul : |y - u| * |y + u| ≤ (4 * |u| ^ 2) * (3 * |u|) :=
      mul_le_mul huy_diff hy_plus_u (abs_nonneg _) (by positivity)
    linarith [show (4 * |u| ^ 2) * (3 * |u|) = 12 * |u| ^ 3 by ring]
  have htri : |y - (u - u ^ 2 / 2)| ≤ |u - y - y ^ 2 / 2| + |y ^ 2 / 2 - u ^ 2 / 2| := by
    have : y - (u - u ^ 2 / 2) = -(u - y - y ^ 2 / 2) - (y ^ 2 / 2 - u ^ 2 / 2) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
  linarith

private theorem abs_one_add_mul_log_sub_quad_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(1 + u) * log (1 + u) - (u + u ^ 2 / 2)| ≤ 22 * |u| ^ 3 := by
  have h1 := abs_log_one_add_sub_quad_le hu
  have hrew : (1 + u) * log (1 + u) - (u + u ^ 2 / 2) =
      (1 + u) * (log (1 + u) - (u - u ^ 2 / 2)) - u ^ 3 / 2 := by ring
  rw [hrew]
  have h1u : |1 + u| ≤ 3 / 2 := by
    calc
      |1 + u| ≤ |1| + |u| := abs_add_le 1 u
      _ ≤ 1 + 1 / 2 := by rw [abs_one]; linarith
      _ = 3 / 2 := by norm_num
  have hmul : |(1 + u) * (log (1 + u) - (u - u ^ 2 / 2))| ≤ 21 * |u| ^ 3 := by
    rw [abs_mul]
    calc
      |1 + u| * |log (1 + u) - (u - u ^ 2 / 2)|
        ≤ (3 / 2) * (14 * |u| ^ 3) := mul_le_mul h1u h1 (abs_nonneg _) (by norm_num)
      _ = 21 * |u| ^ 3 := by ring
  have hcub : |u ^ 3 / 2| ≤ |u| ^ 3 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [pow_nonneg (abs_nonneg u) 3]
  exact (abs_sub _ _).trans (by linarith)

/-- Pure integer window radius `R(n) = (⌊√n⌋ + 1) · ⌊n^(1/8)⌋ ≍ n^(5/8)`. -/
def windowRadius (n : ℕ) : ℕ :=
  (Nat.sqrt n + 1) * Nat.sqrt (Nat.sqrt (Nat.sqrt n))

/-- Binomial probability `B_{n, p}(t) = choose(n, t) * p^t * (1 - p)^(n - t)`. -/
def binomProb (p : ℝ) (n t : ℕ) : ℝ :=
  (n.choose t : ℝ) * p ^ t * (1 - p) ^ (n - t)

theorem binomProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n t : ℕ) :
    0 ≤ binomProb p n t := by
  unfold binomProb
  have hq0 : 0 ≤ 1 - p := by linarith
  positivity

theorem binomProb_sum (p : ℝ) (n : ℕ) :
    ∑ t ∈ range (n + 1), binomProb p n t = 1 := by
  have h := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  apply sum_congr rfl
  intro t _
  unfold binomProb
  ring

theorem binomProb_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n t : ℕ}
    (ht : t ∈ range (n + 1)) : binomProb p n t ≤ 1 := by
  rw [← binomProb_sum p n]
  exact single_le_sum (fun k _ ↦ binomProb_nonneg hp0 hp1 n k) ht

/-- Elementary 1D Hoeffding/Chernoff tail bound for `binomProb p n`. -/
theorem binomProb_tail_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR0 : 0 ≤ R) (hR2n : R ≤ 2 * (n : ℝ)) :
    (∑ t ∈ (range (n + 1)).filter (fun (t : ℕ) ↦ R < |(t : ℝ) - p * n|),
        binomProb p n t) ≤ 2 * exp (-(R ^ 2 / (4 * (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmgf (lam : ℝ) (hlam : |lam| ≤ 1) :
      (∑ t ∈ range (n + 1), exp (lam * ((t : ℝ) - p * n)) * binomProb p n t) ≤
        exp ((n : ℝ) * lam ^ 2) := by
    have hrew (t : ℕ) (ht : t ∈ range (n + 1)) :
        exp (lam * ((t : ℝ) - p * n)) * binomProb p n t =
          (n.choose t : ℝ) * (p * exp (lam * (1 - p))) ^ t *
            ((1 - p) * exp (-lam * p)) ^ (n - t) := by
      have htle : t ≤ n := mem_range_succ_iff.mp ht
      unfold binomProb
      rw [mul_pow, mul_pow, ← exp_nat_mul, ← exp_nat_mul]
      have hexp : exp ((t : ℝ) * (lam * (1 - p))) *
          exp (((n - t : ℕ) : ℝ) * (-lam * p)) = exp (lam * ((t : ℝ) - p * n)) := by
        rw [← exp_add, Nat.cast_sub htle]
        congr 1
        ring
      calc
        exp (lam * ((t : ℝ) - p * n)) * ((n.choose t : ℝ) * p ^ t * (1 - p) ^ (n - t))
          = (n.choose t : ℝ) * p ^ t * (1 - p) ^ (n - t) *
              (exp ((t : ℝ) * (lam * (1 - p))) *
                exp (((n - t : ℕ) : ℝ) * (-lam * p))) := by rw [hexp]; ring
        _ = _ := by ring
    rw [sum_congr rfl hrew]
    have hpow := (add_pow (p * exp (lam * (1 - p))) ((1 - p) * exp (-lam * p)) n).symm
    have hsum_eq :
        (∑ t ∈ range (n + 1),
            (n.choose t : ℝ) * (p * exp (lam * (1 - p))) ^ t *
              ((1 - p) * exp (-lam * p)) ^ (n - t)) =
          (p * exp (lam * (1 - p)) + (1 - p) * exp (-lam * p)) ^ n := by
      rw [← hpow]
      apply sum_congr rfl
      intro t _
      ring
    rw [hsum_eq]
    have h1p : 0 ≤ 1 - p := by linarith
    have hl1 : |lam * (1 - p)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg h1p]
      calc
        |lam| * (1 - p) ≤ 1 * 1 := mul_le_mul hlam (by linarith) h1p zero_le_one
        _ = 1 := one_mul 1
    have hl2 : |-lam * p| ≤ 1 := by
      rw [abs_mul, abs_neg, abs_of_nonneg hp0]
      calc
        |lam| * p ≤ 1 * 1 := mul_le_mul hlam hp1 hp0 zero_le_one
        _ = 1 := one_mul 1
    have he1 : exp (lam * (1 - p)) ≤ 1 + lam * (1 - p) + (lam * (1 - p)) ^ 2 := by
      have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hl1)).2
      linarith
    have he2 : exp (-lam * p) ≤ 1 + (-lam * p) + (-lam * p) ^ 2 := by
      have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hl2)).2
      linarith
    have hbase_nonneg : 0 ≤ p * exp (lam * (1 - p)) + (1 - p) * exp (-lam * p) := by
      positivity
    have hbase_le : p * exp (lam * (1 - p)) + (1 - p) * exp (-lam * p) ≤ exp (lam ^ 2) := by
      calc
        p * exp (lam * (1 - p)) + (1 - p) * exp (-lam * p)
          ≤ p * (1 + lam * (1 - p) + (lam * (1 - p)) ^ 2) +
              (1 - p) * (1 + (-lam * p) + (-lam * p) ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left he1 hp0) (mul_le_mul_of_nonneg_left he2 h1p)
        _ = 1 + p * (1 - p) * lam ^ 2 := by ring
        _ ≤ 1 + 1 * lam ^ 2 := by
            have hp1p : p * (1 - p) ≤ 1 := by nlinarith
            nlinarith [sq_nonneg lam]
        _ = lam ^ 2 + 1 := by ring
        _ ≤ exp (lam ^ 2) := add_one_le_exp (lam ^ 2)
    calc
      (p * exp (lam * (1 - p)) + (1 - p) * exp (-lam * p)) ^ n
        ≤ (exp (lam ^ 2)) ^ n := pow_le_pow_left₀ hbase_nonneg hbase_le n
      _ = exp ((n : ℝ) * lam ^ 2) := (exp_nat_mul (lam ^ 2) n).symm
  let lam0 : ℝ := R / (2 * (n : ℝ))
  have hlam0_nonneg : 0 ≤ lam0 := by dsimp [lam0]; positivity
  have hlam0_le : |lam0| ≤ 1 := by
    rw [abs_of_nonneg hlam0_nonneg]
    dsimp [lam0]
    rw [div_le_one (by positivity)]
    exact hR2n
  let S_pos := (range (n + 1)).filter (fun (t : ℕ) ↦ R < (t : ℝ) - p * n)
  let S_neg := (range (n + 1)).filter (fun (t : ℕ) ↦ R < -((t : ℝ) - p * n))
  have hpos_side : (∑ t ∈ S_pos, binomProb p n t) ≤ exp (-(R ^ 2 / (4 * (n : ℝ)))) := by
    have hm := hmgf lam0 hlam0_le
    have hsub : exp (lam0 * R) * (∑ t ∈ S_pos, binomProb p n t) ≤
        ∑ t ∈ range (n + 1), exp (lam0 * ((t : ℝ) - p * n)) * binomProb p n t := by
      rw [mul_sum]
      refine (sum_le_sum (fun t ht ↦ ?_)).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun t _ _ ↦ mul_nonneg (exp_pos _).le (binomProb_nonneg hp0 hp1 n t)))
      have hgt : R ≤ (t : ℝ) - p * n := (mem_filter.mp ht).2.le
      exact mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgt hlam0_nonneg))
        (binomProb_nonneg hp0 hp1 n t)
    have hdiv : (∑ t ∈ S_pos, binomProb p n t) ≤ exp ((n : ℝ) * lam0 ^ 2 - lam0 * R) := by
      rw [exp_sub, le_div_iff₀ (exp_pos _), mul_comm]
      exact hsub.trans hm
    refine hdiv.trans_eq ?_
    congr 1
    dsimp [lam0]
    field_simp [hn_pos.ne']
    ring
  have hneg_side : (∑ t ∈ S_neg, binomProb p n t) ≤ exp (-(R ^ 2 / (4 * (n : ℝ)))) := by
    have hm := hmgf (-lam0) (by rwa [abs_neg])
    have hsub : exp (lam0 * R) * (∑ t ∈ S_neg, binomProb p n t) ≤
        ∑ t ∈ range (n + 1), exp ((-lam0) * ((t : ℝ) - p * n)) * binomProb p n t := by
      rw [mul_sum]
      refine (sum_le_sum (fun t ht ↦ ?_)).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun t _ _ ↦ mul_nonneg (exp_pos _).le (binomProb_nonneg hp0 hp1 n t)))
      have hgt : R ≤ -((t : ℝ) - p * n) := (mem_filter.mp ht).2.le
      have hexp_le : exp (lam0 * R) ≤ exp ((-lam0) * ((t : ℝ) - p * n)) := by
        rw [exp_le_exp, show (-lam0) * ((t : ℝ) - p * n) = lam0 * (-((t : ℝ) - p * n)) by ring]
        exact mul_le_mul_of_nonneg_left hgt hlam0_nonneg
      exact mul_le_mul_of_nonneg_right hexp_le (binomProb_nonneg hp0 hp1 n t)
    have hdiv : (∑ t ∈ S_neg, binomProb p n t) ≤ exp ((n : ℝ) * (-lam0) ^ 2 - lam0 * R) := by
      rw [exp_sub, le_div_iff₀ (exp_pos _), mul_comm]
      exact hsub.trans hm
    refine hdiv.trans_eq ?_
    congr 1
    dsimp [lam0]
    field_simp [hn_pos.ne']
    ring
  have hunion : (range (n + 1)).filter (fun (t : ℕ) ↦ R < |(t : ℝ) - p * n|) ⊆
      S_pos ∪ S_neg := by
    intro t ht
    simp only [S_pos, S_neg, mem_filter, mem_union] at ht ⊢
    rcases lt_abs.mp ht.2 with h1 | h2
    · exact Or.inl ⟨ht.1, h1⟩
    · exact Or.inr ⟨ht.1, h2⟩
  have hunion_sum : (∑ t ∈ S_pos ∪ S_neg, binomProb p n t) ≤
      (∑ t ∈ S_pos, binomProb p n t) + (∑ t ∈ S_neg, binomProb p n t) := by
    have h := sum_union_inter (s₁ := S_pos) (s₂ := S_neg) (f := binomProb p n)
    have hint : 0 ≤ ∑ t ∈ S_pos ∩ S_neg, binomProb p n t :=
      sum_nonneg (fun t _ ↦ binomProb_nonneg hp0 hp1 n t)
    linarith
  calc
    (∑ t ∈ (range (n + 1)).filter (fun (t : ℕ) ↦ R < |(t : ℝ) - p * n|), binomProb p n t)
      ≤ ∑ t ∈ S_pos ∪ S_neg, binomProb p n t :=
        sum_le_sum_of_subset_of_nonneg hunion (fun t _ _ ↦ binomProb_nonneg hp0 hp1 n t)
    _ ≤ (∑ t ∈ S_pos, binomProb p n t) + (∑ t ∈ S_neg, binomProb p n t) := hunion_sum
    _ ≤ exp (-(R ^ 2 / (4 * (n : ℝ)))) + exp (-(R ^ 2 / (4 * (n : ℝ)))) :=
        add_le_add hpos_side hneg_side
    _ = 2 * exp (-(R ^ 2 / (4 * (n : ℝ)))) := by ring

/-- Pointwise Local-CLT approximation for `log (binomProb p n t)` on `|t - p n| ≤ R`. -/
private theorem binomProb_central_log {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n t : ℕ} {R : ℝ} (hR0 : 0 ≤ R)
    (hcn : 2 ≤ min p (1 - p) * (n : ℝ))
    (hRn : R ≤ min p (1 - p) * (n : ℝ) / 2)
    (ht_le : t ≤ n) (ht_win : |(t : ℝ) - p * n| ≤ R) :
    0 < binomProb p n t ∧
      |log (binomProb p n t) +
          (log (2 * π * p * (1 - p) * (n : ℝ)) / 2 +
            ((t : ℝ) - p * n) ^ 2 / (2 * p * (1 - p) * (n : ℝ)))| ≤
        (1 + 2 * R) / (min p (1 - p) * (n : ℝ)) +
          22 * R ^ 3 / (min p (1 - p) ^ 3 * (n : ℝ) ^ 2) := by
  let c := min p (1 - p)
  have h1p : 0 < 1 - p := by linarith
  have hc_pos : 0 < c := lt_min hp0 h1p
  have hc_le_p : c ≤ p := min_le_left p (1 - p)
  have hc_le_1p : c ≤ 1 - p := min_le_right p (1 - p)
  have hcn_pos : 0 < c * (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < n := pos_of_mul_pos_right hcn_pos hc_pos.le
  have hn1 : 1 ≤ n := by
    by_contra! h
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hcn_pos
  let Δ : ℝ := (t : ℝ) - p * n
  let u1 : ℝ := Δ / (p * (n : ℝ))
  let u2 : ℝ := -Δ / ((1 - p) * (n : ℝ))
  have hpn_pos : 0 < p * (n : ℝ) := mul_pos hp0 hn_pos
  have hq_n_pos : 0 < (1 - p) * (n : ℝ) := mul_pos h1p hn_pos
  have hpn_ge : c * (n : ℝ) ≤ p * (n : ℝ) := mul_le_mul_of_nonneg_right hc_le_p hn_pos.le
  have hqn_ge : c * (n : ℝ) ≤ (1 - p) * (n : ℝ) := mul_le_mul_of_nonneg_right hc_le_1p hn_pos.le
  have hu1_le : |u1| ≤ R / (c * (n : ℝ)) := by
    dsimp [u1]
    rw [abs_div, abs_of_pos hpn_pos]
    exact div_le_div₀ hR0 ht_win hcn_pos hpn_ge
  have hu2_le : |u2| ≤ R / (c * (n : ℝ)) := by
    dsimp [u2]
    rw [abs_div, abs_neg, abs_of_pos hq_n_pos]
    exact div_le_div₀ hR0 ht_win hcn_pos hqn_ge
  have hR_half : R / (c * (n : ℝ)) ≤ 1 / 2 := by
    rw [div_le_iff₀ hcn_pos]
    dsimp [c]
    linarith
  have hu1_half : |u1| ≤ 1 / 2 := hu1_le.trans hR_half
  have hu2_half : |u2| ≤ 1 / 2 := hu2_le.trans hR_half
  have ht_eq : (t : ℝ) = p * (n : ℝ) * (1 + u1) := by
    dsimp [u1, Δ]
    field_simp [hpn_pos.ne']
    ring
  have hnt_eq : ((n - t : ℕ) : ℝ) = (1 - p) * (n : ℝ) * (1 + u2) := by
    rw [Nat.cast_sub ht_le]
    dsimp [u2, Δ]
    field_simp [hq_n_pos.ne']
    ring
  have ht_ge_one : (1 : ℝ) ≤ t := by
    have h1u1 : 1 / 2 ≤ 1 + u1 := by linarith [(abs_le.mp hu1_half).1]
    calc
      (1 : ℝ) ≤ c * (n : ℝ) * (1 / 2) := by dsimp [c]; linarith
      _ ≤ p * (n : ℝ) * (1 + u1) :=
          mul_le_mul hpn_ge h1u1 (by norm_num) hpn_pos.le
      _ = t := ht_eq.symm
  have hnt_ge_one : (1 : ℝ) ≤ ((n - t : ℕ) : ℝ) := by
    have h1u2 : 1 / 2 ≤ 1 + u2 := by linarith [(abs_le.mp hu2_half).1]
    calc
      (1 : ℝ) ≤ c * (n : ℝ) * (1 / 2) := by dsimp [c]; linarith
      _ ≤ (1 - p) * (n : ℝ) * (1 + u2) :=
          mul_le_mul hqn_ge h1u2 (by norm_num) hq_n_pos.le
      _ = ((n - t : ℕ) : ℝ) := hnt_eq.symm
  have ht1 : 1 ≤ t := by exact_mod_cast ht_ge_one
  have hnt1 : 1 ≤ n - t := by exact_mod_cast hnt_ge_one
  have ht_pos : (0 : ℝ) < t := zero_lt_one.trans_le ht_ge_one
  have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := zero_lt_one.trans_le hnt_ge_one
  have hbp_pos : 0 < binomProb p n t := by
    unfold binomProb
    have hch : (0 : ℝ) < n.choose t := Nat.cast_pos.mpr (Nat.choose_pos ht_le)
    positivity
  refine ⟨hbp_pos, ?_⟩
  have hlog_bp : log (binomProb p n t) =
      log (n.factorial : ℝ) - log (t.factorial : ℝ) - log ((n - t).factorial : ℝ) +
        (t : ℝ) * log p + ((n - t : ℕ) : ℝ) * log (1 - p) := by
    unfold binomProb
    have hch_eq : (n.choose t : ℝ) =
        (n.factorial : ℝ) / ((t.factorial : ℝ) * ((n - t).factorial : ℝ)) := by
      have hm := (Nat.choose_mul_factorial_mul_factorial ht_le).symm
      have hmR : (n.factorial : ℝ) =
          (n.choose t : ℝ) * (t.factorial : ℝ) * ((n - t).factorial : ℝ) := by
        exact_mod_cast hm
      have htf : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos t).ne'
      have hntf : ((n - t).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_pos (n - t)).ne'
      rw [hmR]
      field_simp [htf, hntf]
    have hch_pos : (0 : ℝ) < n.choose t := Nat.cast_pos.mpr (Nat.choose_pos ht_le)
    have htf_pos : (0 : ℝ) < t.factorial := Nat.cast_pos.mpr (Nat.factorial_pos t)
    have hntf_pos : (0 : ℝ) < (n - t).factorial := Nat.cast_pos.mpr (Nat.factorial_pos (n - t))
    rw [log_mul (mul_pos hch_pos (pow_pos hp0 t)).ne' (pow_pos h1p (n - t)).ne',
      log_mul hch_pos.ne' (pow_pos hp0 t).ne', hch_eq,
      log_div (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne' (mul_pos htf_pos hntf_pos).ne',
      log_mul htf_pos.ne' hntf_pos.ne', log_pow, log_pow]
    ring
  let E_stir : ℝ :=
    (log (n.factorial : ℝ) - ((n : ℝ) * log n - n + log n / 2 + log (2 * π) / 2)) -
      (log (t.factorial : ℝ) - ((t : ℝ) * log t - t + log t / 2 + log (2 * π) / 2)) -
      (log ((n - t).factorial : ℝ) -
        (((n - t : ℕ) : ℝ) * log ((n - t : ℕ) : ℝ) - ((n - t : ℕ) : ℝ) +
          log ((n - t : ℕ) : ℝ) / 2 + log (2 * π) / 2))
  have hE_stir_le : |E_stir| ≤ 1 / (c * (n : ℝ)) := by
    have hnl := log_factorial_lower hn1
    have hnu := log_factorial_upper hn1
    have htl := log_factorial_lower ht1
    have htu := log_factorial_upper ht1
    have hntl := log_factorial_lower hnt1
    have hntu := log_factorial_upper hnt1
    have hEst_abs : |E_stir| ≤
        1 / (12 * (n : ℝ)) + 1 / (12 * (t : ℝ)) + 1 / (12 * ((n - t : ℕ) : ℝ)) := by
      rw [abs_le]
      dsimp [E_stir]
      constructor <;> linarith
    have h1n : 1 / (12 * (n : ℝ)) ≤ 1 / (12 * (c * (n : ℝ))) := by
      apply one_div_le_one_div_of_le (by positivity)
      have hc1 : c ≤ 1 := hc_le_p.trans hp1.le
      nlinarith
    have h1t : 1 / (12 * (t : ℝ)) ≤ 1 / (6 * (c * (n : ℝ))) := by
      apply one_div_le_one_div_of_le (by positivity)
      have h1u1 : 1 / 2 ≤ 1 + u1 := by linarith [(abs_le.mp hu1_half).1]
      have ht_ge : c * (n : ℝ) / 2 ≤ t := by
        rw [ht_eq]
        calc
          c * (n : ℝ) / 2 = c * (n : ℝ) * (1 / 2) := by ring
          _ ≤ p * (n : ℝ) * (1 + u1) := mul_le_mul hpn_ge h1u1 (by norm_num) hpn_pos.le
      linarith
    have h1nt : 1 / (12 * ((n - t : ℕ) : ℝ)) ≤ 1 / (6 * (c * (n : ℝ))) := by
      apply one_div_le_one_div_of_le (by positivity)
      have h1u2 : 1 / 2 ≤ 1 + u2 := by linarith [(abs_le.mp hu2_half).1]
      have hnt_ge : c * (n : ℝ) / 2 ≤ ((n - t : ℕ) : ℝ) := by
        rw [hnt_eq]
        calc
          c * (n : ℝ) / 2 = c * (n : ℝ) * (1 / 2) := by ring
          _ ≤ (1 - p) * (n : ℝ) * (1 + u2) := mul_le_mul hqn_ge h1u2 (by norm_num) hq_n_pos.le
      linarith
    calc
      |E_stir| ≤ 1 / (12 * (c * (n : ℝ))) + 1 / (6 * (c * (n : ℝ))) +
          1 / (6 * (c * (n : ℝ))) := by linarith
      _ = (5 / 12) * (1 / (c * (n : ℝ))) := by ring
      _ ≤ 1 * (1 / (c * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1 / (c * (n : ℝ)) := one_mul _
  have h1u1_pos : 0 < 1 + u1 := by linarith [(abs_le.mp hu1_half).1]
  have h1u2_pos : 0 < 1 + u2 := by linarith [(abs_le.mp hu2_half).1]
  have hlog_t : log (t : ℝ) = log p + log n + log (1 + u1) := by
    rw [ht_eq, log_mul hpn_pos.ne' h1u1_pos.ne', log_mul hp0.ne' hn_pos.ne']
  have hlog_nt : log ((n - t : ℕ) : ℝ) = log (1 - p) + log n + log (1 + u2) := by
    rw [hnt_eq, log_mul hq_n_pos.ne' h1u2_pos.ne', log_mul h1p.ne' hn_pos.ne']
  have hlog_pref : log (2 * π * p * (1 - p) * (n : ℝ)) =
      log (2 * π) + log p + log (1 - p) + log n := by
    rw [log_mul (by positivity) hn_pos.ne', log_mul (by positivity) h1p.ne',
      log_mul (by positivity) hp0.ne']
  have hsum_t_nt : (t : ℝ) + ((n - t : ℕ) : ℝ) = n := by
    rw [Nat.cast_sub ht_le]
    ring
  have hquad_id : p * (n : ℝ) * (u1 + u1 ^ 2 / 2) +
      (1 - p) * (n : ℝ) * (u2 + u2 ^ 2 / 2) =
      Δ ^ 2 / (2 * p * (1 - p) * (n : ℝ)) := by
    dsimp [u1, u2]
    field_simp [hp0.ne', h1p.ne', hn_pos.ne']
    ring
  have hmain_eq :
      log (binomProb p n t) +
          (log (2 * π * p * (1 - p) * (n : ℝ)) / 2 +
            Δ ^ 2 / (2 * p * (1 - p) * (n : ℝ))) =
        E_stir - (log (1 + u1) + log (1 + u2)) / 2 -
          p * (n : ℝ) * ((1 + u1) * log (1 + u1) - (u1 + u1 ^ 2 / 2)) -
          (1 - p) * (n : ℝ) * ((1 + u2) * log (1 + u2) - (u2 + u2 ^ 2 / 2)) := by
    dsimp [E_stir]
    have h1 : (t : ℝ) * log (1 + u1) = p * (n : ℝ) * ((1 + u1) * log (1 + u1)) := by
      rw [ht_eq]; ring
    have h2 : ((n - t : ℕ) : ℝ) * log (1 + u2) =
        (1 - p) * (n : ℝ) * ((1 + u2) * log (1 + u2)) := by
      rw [hnt_eq]; ring
    rw [hlog_bp, ← hquad_id, hlog_pref, hlog_t, hlog_nt]
    simp only [mul_add]
    rw [h1, h2, Nat.cast_sub ht_le]
    ring
  rw [hmain_eq]
  have hhalf_err : |(log (1 + u1) + log (1 + u2)) / 2| ≤ 2 * R / (c * (n : ℝ)) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hl1 := abs_log_one_add_le_two hu1_half
    have hl2 := abs_log_one_add_le_two hu2_half
    have hadd := (abs_add_le (log (1 + u1)) (log (1 + u2))).trans (add_le_add hl1 hl2)
    have hrew : 2 * (R / (c * (n : ℝ))) = 2 * R / (c * (n : ℝ)) := by ring
    linarith [hu1_le, hu2_le, hrew]
  have hkl1 : |p * (n : ℝ) * ((1 + u1) * log (1 + u1) - (u1 + u1 ^ 2 / 2))| ≤
      p * (22 * R ^ 3 / (c ^ 3 * (n : ℝ) ^ 2)) := by
    rw [abs_mul, abs_of_pos hpn_pos]
    have hq1 := abs_one_add_mul_log_sub_quad_le hu1_half
    have hu1_3 : |u1| ^ 3 ≤ (R / (c * (n : ℝ))) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg u1) hu1_le 3
    calc
      p * (n : ℝ) * |(1 + u1) * log (1 + u1) - (u1 + u1 ^ 2 / 2)|
        ≤ p * (n : ℝ) * (22 * (R / (c * (n : ℝ))) ^ 3) :=
          mul_le_mul_of_nonneg_left (hq1.trans (by linarith)) hpn_pos.le
      _ = p * (22 * R ^ 3 / (c ^ 3 * (n : ℝ) ^ 2)) := by
          field_simp [hc_pos.ne', hn_pos.ne']
  have hkl2 : |(1 - p) * (n : ℝ) * ((1 + u2) * log (1 + u2) - (u2 + u2 ^ 2 / 2))| ≤
      (1 - p) * (22 * R ^ 3 / (c ^ 3 * (n : ℝ) ^ 2)) := by
    rw [abs_mul, abs_of_pos hq_n_pos]
    have hq2 := abs_one_add_mul_log_sub_quad_le hu2_half
    have hu2_3 : |u2| ^ 3 ≤ (R / (c * (n : ℝ))) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg u2) hu2_le 3
    calc
      (1 - p) * (n : ℝ) * |(1 + u2) * log (1 + u2) - (u2 + u2 ^ 2 / 2)|
        ≤ (1 - p) * (n : ℝ) * (22 * (R / (c * (n : ℝ))) ^ 3) :=
          mul_le_mul_of_nonneg_left (hq2.trans (by linarith)) hq_n_pos.le
      _ = (1 - p) * (22 * R ^ 3 / (c ^ 3 * (n : ℝ) ^ 2)) := by
          field_simp [hc_pos.ne', hn_pos.ne']
  have htri1 := abs_sub (E_stir - (log (1 + u1) + log (1 + u2)) / 2 -
      p * (n : ℝ) * ((1 + u1) * log (1 + u1) - (u1 + u1 ^ 2 / 2)))
    ((1 - p) * (n : ℝ) * ((1 + u2) * log (1 + u2) - (u2 + u2 ^ 2 / 2)))
  have htri2 := abs_sub (E_stir - (log (1 + u1) + log (1 + u2)) / 2)
    (p * (n : ℝ) * ((1 + u1) * log (1 + u1) - (u1 + u1 ^ 2 / 2)))
  have htri3 := abs_sub E_stir ((log (1 + u1) + log (1 + u2)) / 2)
  have hcomb : (1 / (c * (n : ℝ)) + 2 * R / (c * (n : ℝ))) +
      (p * (22 * R ^ 3 / (c ^ 3 * (n : ℝ) ^ 2)) +
        (1 - p) * (22 * R ^ 3 / (c ^ 3 * (n : ℝ) ^ 2))) =
      (1 + 2 * R) / (c * (n : ℝ)) + 22 * R ^ 3 / (c ^ 3 * (n : ℝ) ^ 2) := by
    field_simp [hc_pos.ne', hn_pos.ne']
    ring
  dsimp [c] at hcomb hE_stir_le hhalf_err hkl1 hkl2 ⊢
  linarith

/-! ### Part 2: Window-radius scaling, 1D Gaussian grid sum, and 1D Binomial Local-CLT + Entropy -/

private theorem root8_ge_of_pow8_le {m n : ℕ} (h : m ^ 8 ≤ n) :
    m ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt n)) := by
  have h4 : (m ^ 4) * (m ^ 4) ≤ n := by linarith [show (m ^ 4) * (m ^ 4) = m ^ 8 by ring]
  have hs1 : m ^ 4 ≤ Nat.sqrt n := by
    rw [← Nat.sqrt_eq (m ^ 4)]
    exact Nat.sqrt_le_sqrt h4
  have h2 : (m ^ 2) * (m ^ 2) ≤ Nat.sqrt n := by
    linarith [show (m ^ 2) * (m ^ 2) = m ^ 4 by ring]
  have hs2 : m ^ 2 ≤ Nat.sqrt (Nat.sqrt n) := by
    rw [← Nat.sqrt_eq (m ^ 2)]
    exact Nat.sqrt_le_sqrt h2
  have h1 : m * m ≤ Nat.sqrt (Nat.sqrt n) := by linarith [show m * m = m ^ 2 by ring]
  rw [← Nat.sqrt_eq m]
  exact Nat.sqrt_le_sqrt h1

private theorem root8_tendsto :
    Tendsto (fun n : ℕ ↦ Nat.sqrt (Nat.sqrt (Nat.sqrt n))) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b ^ 8, fun n hn ↦ root8_ge_of_pow8_le hn⟩

theorem windowRadius_tendsto : Tendsto windowRadius atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b ^ 8, fun n hn ↦ ?_⟩
  have hr := root8_ge_of_pow8_le hn
  unfold windowRadius
  calc
    b ≤ 1 * Nat.sqrt (Nat.sqrt (Nat.sqrt n)) := by simpa using hr
    _ ≤ (Nat.sqrt n + 1) * Nat.sqrt (Nat.sqrt (Nat.sqrt n)) :=
        Nat.mul_le_mul_right _ (by omega)

private theorem root8_pow8_bounds (n : ℕ) :
    (Nat.sqrt (Nat.sqrt (Nat.sqrt n))) ^ 8 ≤ n ∧
      n < (Nat.sqrt (Nat.sqrt (Nat.sqrt n)) + 1) ^ 8 := by
  let s1 := Nat.sqrt n
  let s2 := Nat.sqrt s1
  let w := Nat.sqrt s2
  have hw2 : w * w ≤ s2 := Nat.sqrt_le s2
  have hs2 : s2 * s2 ≤ s1 := Nat.sqrt_le s1
  have hs1 : s1 * s1 ≤ n := Nat.sqrt_le n
  have hle : w ^ 8 ≤ n := by
    have h4 : w ^ 4 ≤ s1 := by
      calc
        w ^ 4 = (w * w) * (w * w) := by ring
        _ ≤ s2 * s2 := Nat.mul_le_mul hw2 hw2
        _ ≤ s1 := hs2
    calc
      w ^ 8 = (w ^ 4) * (w ^ 4) := by ring
      _ ≤ s1 * s1 := Nat.mul_le_mul h4 h4
      _ ≤ n := hs1
  have hw2_lt : s2 < (w + 1) * (w + 1) := Nat.lt_succ_sqrt s2
  have hs2_lt : s1 < (s2 + 1) * (s2 + 1) := Nat.lt_succ_sqrt s1
  have hs1_lt : n < (s1 + 1) * (s1 + 1) := Nat.lt_succ_sqrt n
  have hlt : n < (w + 1) ^ 8 := by
    have hs2_le : s2 + 1 ≤ (w + 1) ^ 2 := by
      have : (w + 1) * (w + 1) = (w + 1) ^ 2 := by ring
      omega
    have hs1_le : s1 + 1 ≤ (w + 1) ^ 4 := by
      have hmul : (s2 + 1) * (s2 + 1) ≤ (w + 1) ^ 2 * (w + 1) ^ 2 :=
        Nat.mul_le_mul hs2_le hs2_le
      have : (w + 1) ^ 2 * (w + 1) ^ 2 = (w + 1) ^ 4 := by ring
      omega
    have hmul2 : (s1 + 1) * (s1 + 1) ≤ (w + 1) ^ 4 * (w + 1) ^ 4 :=
      Nat.mul_le_mul hs1_le hs1_le
    have : (w + 1) ^ 4 * (w + 1) ^ 4 = (w + 1) ^ 8 := by ring
    omega
  exact ⟨hle, hlt⟩

theorem pow_mul_exp_windowRadius_tendsto_zero (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d * exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ)))))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := 256 ^ d * 4 ^ (4 * d + 1) * ((4 * d + 1).factorial : ℝ)
  have hC_pos : 0 < C := by
    dsimp [C]
    have : (0 : ℝ) < (4 * d + 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (root8_tendsto.eventually_ge_atTop
    (⌊C / ε⌋₊ + 2))
  refine ⟨max N0 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  let w := Nat.sqrt (Nat.sqrt (Nat.sqrt n))
  have hw_ge : ⌊C / ε⌋₊ + 2 ≤ w := hN0 n (le_of_max_le_left hn)
  have hw1 : 1 ≤ w := by omega
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have hR2_ge : (n : ℝ) * (w : ℝ) ^ 2 ≤ (windowRadius n : ℝ) ^ 2 := by
    have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hleR : (n : ℝ) ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2 := by
      have : n ≤ (Nat.sqrt n + 1) ^ 2 := by rw [sq]; omega
      exact_mod_cast this
    unfold windowRadius
    push_cast
    calc
      (n : ℝ) * (w : ℝ) ^ 2 ≤ ((Nat.sqrt n : ℝ) + 1) ^ 2 * (w : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by simpa using hleR) (sq_nonneg _)
      _ = (((Nat.sqrt n : ℝ) + 1) * (w : ℝ)) ^ 2 := by ring
  have hw2_le : (w : ℝ) ^ 2 / 4 ≤ (windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hexp_ge : ((w : ℝ) ^ 2 / 4) ^ (4 * d + 1) / ((4 * d + 1).factorial : ℝ) ≤
      exp ((w : ℝ) ^ 2 / 4) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ (w : ℝ) ^ 2 / 4 by positivity) (4 * d + 2)
    have hmem : 4 * d + 1 ∈ range (4 * d + 2) := mem_range.mpr (by omega)
    exact (single_le_sum (fun k _ ↦ by positivity) hmem).trans hsum
  have hn_le_256 : (n : ℝ) ≤ 256 * (w : ℝ) ^ 8 := by
    have hlt := (root8_pow8_bounds n).2
    have h2w : w + 1 ≤ 2 * w := by omega
    have hnat : n ≤ 256 * w ^ 8 := by
      calc
        n ≤ (w + 1) ^ 8 := hlt.le
        _ ≤ (2 * w) ^ 8 := Nat.pow_le_pow_left h2w 8
        _ = 256 * w ^ 8 := by ring
    exact_mod_cast hnat
  have hval_nonneg : 0 ≤ (n : ℝ) ^ d * exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ)))) := by
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hval_nonneg]
  have hbound : (n : ℝ) ^ d * exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ)))) ≤
      C / (w : ℝ) ^ 2 := by
    have hexp_le : exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ)))) ≤
        (exp ((w : ℝ) ^ 2 / 4))⁻¹ := by
      rw [← exp_neg]
      exact exp_le_exp.mpr (neg_le_neg hw2_le)
    have hinv_le : (exp ((w : ℝ) ^ 2 / 4))⁻¹ ≤
        ((4 * d + 1).factorial : ℝ) / ((w : ℝ) ^ 2 / 4) ^ (4 * d + 1) := by
      rw [inv_eq_one_div]
      have hpos_lhs : 0 < ((w : ℝ) ^ 2 / 4) ^ (4 * d + 1) / ((4 * d + 1).factorial : ℝ) := by
        have : (0 : ℝ) < (4 * d + 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
        positivity
      exact (one_div_le_one_div (exp_pos _) hpos_lhs).mpr hexp_ge |>.trans_eq (one_div_div _ _)
    calc
      (n : ℝ) ^ d * exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ))))
        ≤ (256 * (w : ℝ) ^ 8) ^ d *
            (((4 * d + 1).factorial : ℝ) / ((w : ℝ) ^ 2 / 4) ^ (4 * d + 1)) :=
          mul_le_mul (pow_le_pow_left₀ hn_pos.le hn_le_256 d)
            (hexp_le.trans hinv_le) (exp_pos _).le (by positivity)
      _ = C / (w : ℝ) ^ 2 := by
          dsimp [C]
          rw [mul_pow, div_pow, ← pow_mul, ← pow_mul,
            show 2 * (4 * d + 1) = 8 * d + 2 by omega, pow_add (w : ℝ) (8 * d) 2]
          have hw_ne : (w : ℝ) ≠ 0 := hw_pos.ne'
          field_simp [hw_ne]
  have hw_gt_C : C / ε < (w : ℝ) ^ 2 := by
    have hfl : C / ε < (⌊C / ε⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (C / ε)
    have hwR : ((⌊C / ε⌋₊ : ℝ) + 2) ≤ (w : ℝ) := by exact_mod_cast hw_ge
    have hw1R : (1 : ℝ) ≤ w := by exact_mod_cast hw1
    nlinarith
  have hCw_lt : C / (w : ℝ) ^ 2 < ε := by
    rw [div_lt_iff₀ (sq_pos_of_pos hw_pos)]
    rw [div_lt_iff₀ hε] at hw_gt_C
    linarith
  exact hbound.trans_lt hCw_lt

theorem windowRadius_cubed_div_sq_tendsto_zero :
    Tendsto (fun n : ℕ ↦ (windowRadius n : ℝ) ^ 3 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((256 : ℝ) ^ 3 / ε ^ 8)
  refine ⟨max N0 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hs1_ge : 1 ≤ Nat.sqrt n := by
    rw [← Nat.sqrt_eq 1]
    exact Nat.sqrt_le_sqrt hn1
  have hs1_sq : (Nat.sqrt n + 1) ^ 2 ≤ 4 * n := by
    have h2 : Nat.sqrt n + 1 ≤ 2 * Nat.sqrt n := by omega
    have hle := Nat.sqrt_le n
    calc
      (Nat.sqrt n + 1) ^ 2 ≤ (2 * Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = 4 * (Nat.sqrt n * Nat.sqrt n) := by ring
      _ ≤ 4 * n := Nat.mul_le_mul_left 4 hle
  have hw8 : (Nat.sqrt (Nat.sqrt (Nat.sqrt n))) ^ 8 ≤ n := (root8_pow8_bounds n).1
  have hR8 : (windowRadius n) ^ 8 ≤ 256 * n ^ 5 := by
    unfold windowRadius
    calc
      ((Nat.sqrt n + 1) * Nat.sqrt (Nat.sqrt (Nat.sqrt n))) ^ 8
        = ((Nat.sqrt n + 1) ^ 2) ^ 4 * (Nat.sqrt (Nat.sqrt (Nat.sqrt n))) ^ 8 := by ring
      _ ≤ (4 * n) ^ 4 * n := Nat.mul_le_mul (Nat.pow_le_pow_left hs1_sq 4) hw8
      _ = 256 * n ^ 5 := by ring
  have hR8R : (windowRadius n : ℝ) ^ 8 ≤ 256 * (n : ℝ) ^ 5 := by exact_mod_cast hR8
  have hx0 : 0 ≤ (windowRadius n : ℝ) ^ 3 / (n : ℝ) ^ 2 := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]
  have hpow8 : ((windowRadius n : ℝ) ^ 3 / (n : ℝ) ^ 2) ^ 8 < ε ^ 8 := by
    have hle24 : (windowRadius n : ℝ) ^ 24 ≤ (256 : ℝ) ^ 3 * (n : ℝ) ^ 15 := by
      calc
        (windowRadius n : ℝ) ^ 24 = ((windowRadius n : ℝ) ^ 8) ^ 3 := by ring
        _ ≤ (256 * (n : ℝ) ^ 5) ^ 3 := pow_le_pow_left₀ (by positivity) hR8R 3
        _ = (256 : ℝ) ^ 3 * (n : ℝ) ^ 15 := by ring
    calc
      ((windowRadius n : ℝ) ^ 3 / (n : ℝ) ^ 2) ^ 8
        = (windowRadius n : ℝ) ^ 24 / (n : ℝ) ^ 16 := by rw [div_pow]; ring
      _ ≤ ((256 : ℝ) ^ 3 * (n : ℝ) ^ 15) / (n : ℝ) ^ 16 :=
          div_le_div_of_nonneg_right hle24 (by positivity)
      _ = (256 : ℝ) ^ 3 / (n : ℝ) := by
          field_simp [hn_pos.ne']
      _ < ε ^ 8 := by
          rw [div_lt_iff₀ hn_pos]
          have hnN0 : (N0 : ℝ) ≤ n := by exact_mod_cast (le_of_max_le_left hn)
          have hgt : (256 : ℝ) ^ 3 < ε ^ 8 * (N0 : ℝ) := by
            rwa [div_lt_iff₀ (pow_pos hε 8), mul_comm] at hN0
          nlinarith [pow_pos hε 8]
  by_contra! hge
  exact hpow8.not_ge (pow_le_pow_left₀ hε.le hge 8)

theorem windowRadius_div_tendsto_zero :
    Tendsto (fun n : ℕ ↦ (windowRadius n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp windowRadius_cubed_div_sq_tendsto_zero (ε ^ 3)
    (pow_pos hε 3)
  refine ⟨max N0 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hcub := hN0 n (le_of_max_le_left hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hcub ⊢
  have h3 : ((windowRadius n : ℝ) / (n : ℝ)) ^ 3 ≤ (windowRadius n : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
    rw [div_pow]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    calc
      (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hn1R (sq_nonneg _)
      _ = (n : ℝ) ^ 3 := by ring
  have hlt3 : ((windowRadius n : ℝ) / (n : ℝ)) ^ 3 < ε ^ 3 := h3.trans_lt hcub
  by_contra! hge
  exact hlt3.not_ge (pow_le_pow_left₀ hε.le hge 3)

/-- 1D half-line Gaussian grid sum `∑_{k=0}^{M-1} exp(-(h (k + 1))²)`. -/
def gaussHalfSum (M : ℕ) (h : ℝ) : ℝ :=
  ∑ k ∈ range M, exp (-(h * ((k : ℝ) + 1)) ^ 2)

private theorem gaussHalfSum_nonneg (M : ℕ) (h : ℝ) : 0 ≤ gaussHalfSum M h :=
  sum_nonneg (fun _ _ ↦ (exp_pos _).le)

private theorem gaussHalfSum_mono_M {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (h : ℝ) :
    gaussHalfSum M₁ h ≤ gaussHalfSum M₂ h :=
  sum_le_sum_of_subset_of_nonneg (range_mono hM) (fun _ _ _ ↦ (exp_pos _).le)

private theorem gaussHalfSum_anti_h (M : ℕ) {h₁ h₂ : ℝ} (hh0 : 0 ≤ h₁) (hh : h₁ ≤ h₂) :
    gaussHalfSum M h₂ ≤ gaussHalfSum M h₁ := by
  apply sum_le_sum
  intro k _
  apply exp_le_exp.mpr
  apply neg_le_neg
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right hh (by positivity)) 2

private theorem shifted_gauss_window_bounds {h μ : ℝ} {M n : ℕ}
    (hh : 0 < h) (hM3 : 3 ≤ M) (hM_mu : (M : ℝ) ≤ μ) (hmu_n : μ + (M : ℝ) ≤ (n : ℝ)) :
    2 * gaussHalfSum (M - 1) h - 1 ≤
        (∑ t ∈ (range (n + 1)).filter (fun (t : ℕ) ↦ |(t : ℝ) - μ| ≤ (M : ℝ)),
          exp (-(h * ((t : ℝ) - μ)) ^ 2)) ∧
      (∑ t ∈ (range (n + 1)).filter (fun (t : ℕ) ↦ |(t : ℝ) - μ| ≤ (M : ℝ)),
          exp (-(h * ((t : ℝ) - μ)) ^ 2)) ≤
        2 * gaussHalfSum M h + 2 := by
  have hmu0 : 0 ≤ μ := (Nat.cast_nonneg M).trans hM_mu
  let a : ℕ := ⌊μ⌋₊
  have ha_le_mu : (a : ℝ) ≤ μ := Nat.floor_le hmu0
  have hmu_lt_a1 : μ < (a : ℝ) + 1 := Nat.lt_floor_add_one μ
  have hM_le_a : M ≤ a := Nat.le_floor hM_mu
  have haM_le_n : a + M ≤ n := by
    have : ((a + M : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  let W := (range (n + 1)).filter (fun (t : ℕ) ↦ |(t : ℝ) - μ| ≤ (M : ℝ))
  let W_pos := W.filter (fun t ↦ a + 1 ≤ t)
  let W_neg := W.filter (fun t ↦ ¬ (a + 1 ≤ t))
  let f (t : ℕ) : ℝ := exp (-(h * ((t : ℝ) - μ)) ^ 2)
  have hsplit : (∑ t ∈ W, f t) = (∑ t ∈ W_pos, f t) + (∑ t ∈ W_neg, f t) :=
    (sum_filter_add_sum_filter_not W (fun t ↦ a + 1 ≤ t) f).symm
  have hpos_low : gaussHalfSum (M - 1) h ≤ ∑ t ∈ W_pos, f t := by
    let ι (k : ℕ) : ℕ := a + 1 + k
    have hι_inj : Injective ι := fun k₁ k₂ heq ↦ by dsimp [ι] at heq; omega
    have hsub : (range (M - 1)).image ι ⊆ W_pos := by
      intro t ht
      rcases mem_image.mp ht with ⟨k, hk, rfl⟩
      rw [mem_range] at hk
      simp only [W_pos, W, mem_filter, mem_range, ι]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [abs_le]
      push_cast
      have hkR : (k : ℝ) + 1 ≤ (M : ℝ) := by
        have : k + 1 ≤ M := by omega
        exact_mod_cast this
      constructor <;> linarith
    calc
      gaussHalfSum (M - 1) h
        ≤ ∑ k ∈ range (M - 1), f (ι k) := by
          apply sum_le_sum
          intro k hk
          dsimp [f, ι]
          apply exp_le_exp.mpr
          apply neg_le_neg
          have h1 : 0 ≤ h * (((a + 1 + k : ℕ) : ℝ) - μ) := by
            apply mul_nonneg hh.le
            push_cast
            linarith
          have h2 : h * (((a + 1 + k : ℕ) : ℝ) - μ) ≤ h * ((k : ℝ) + 1) := by
            apply mul_le_mul_of_nonneg_left _ hh.le
            push_cast
            linarith
          exact pow_le_pow_left₀ h1 h2 2
      _ = ∑ t ∈ (range (M - 1)).image ι, f t := (sum_image (fun _ _ _ _ h ↦ hι_inj h)).symm
      _ ≤ ∑ t ∈ W_pos, f t := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ (exp_pos _).le)
  have hpos_up : (∑ t ∈ W_pos, f t) ≤ 1 + gaussHalfSum M h := by
    let ι (k : ℕ) : ℕ := a + 1 + k
    have hι_inj : Injective ι := fun k₁ k₂ heq ↦ by dsimp [ι] at heq; omega
    have hsub : W_pos ⊆ (range M).image ι := by
      intro t ht
      simp only [W_pos, W, mem_filter, mem_range] at ht
      have hup := (abs_le.mp ht.1.2).2
      have hlt : t < a + 1 + M := by
        have : (t : ℝ) < (a : ℝ) + 1 + (M : ℝ) := by linarith
        exact_mod_cast this
      exact mem_image.mpr ⟨t - (a + 1), mem_range.mpr (by omega), by dsimp [ι]; omega⟩
    have hm_eq : M = (M - 1) + 1 := by omega
    calc
      (∑ t ∈ W_pos, f t)
        ≤ ∑ t ∈ (range M).image ι, f t :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ (exp_pos _).le)
      _ = ∑ k ∈ range M, f (ι k) := sum_image (fun _ _ _ _ h ↦ hι_inj h)
      _ = (∑ j ∈ range (M - 1), f (ι (j + 1))) + f (ι 0) := by
          conv_lhs => rw [hm_eq, sum_range_succ']
      _ ≤ gaussHalfSum (M - 1) h + 1 := by
          apply add_le_add
          · apply sum_le_sum
            intro j _
            dsimp [f, ι]
            apply exp_le_exp.mpr
            apply neg_le_neg
            have h1 : 0 ≤ h * ((j : ℝ) + 1) := by positivity
            have h2 : h * ((j : ℝ) + 1) ≤ h * (((a + 1 + (j + 1) : ℕ) : ℝ) - μ) := by
              apply mul_le_mul_of_nonneg_left _ hh.le
              push_cast
              linarith
            exact pow_le_pow_left₀ h1 h2 2
          · dsimp [f]
            exact exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
      _ ≤ 1 + gaussHalfSum M h := by
          linarith [gaussHalfSum_mono_M (by omega : M - 1 ≤ M) h]
  have hneg_low : gaussHalfSum (M - 1) h - 1 ≤ ∑ t ∈ W_neg, f t := by
    let ι (k : ℕ) : ℕ := a - (k + 1)
    have hι_inj : Set.InjOn ι ↑(range (M - 2)) := by
      intro k₁ hk₁ k₂ hk₂ heq
      simp only [mem_coe, mem_range] at hk₁ hk₂
      dsimp [ι] at heq
      omega
    have hsub : (range (M - 2)).image ι ⊆ W_neg := by
      intro t ht
      rcases mem_image.mp ht with ⟨k, hk, rfl⟩
      rw [mem_range] at hk
      simp only [W_neg, W, mem_filter, mem_range, ι]
      have hkle : k + 1 ≤ a := by omega
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [abs_le, Nat.cast_sub hkle]
      push_cast
      have hkM : (k : ℝ) + 2 ≤ (M : ℝ) := by
        have : k + 2 ≤ M := by omega
        exact_mod_cast this
      constructor <;> linarith
    have hm1 : M - 1 = (M - 2) + 1 := by omega
    have hshift : gaussHalfSum (M - 1) h - 1 ≤
        ∑ k ∈ range (M - 2), exp (-(h * (((k + 1 : ℕ) : ℝ) + 1)) ^ 2) := by
      have hgs : gaussHalfSum (M - 1) h =
          (∑ k ∈ range (M - 2), exp (-(h * (((k + 1 : ℕ) : ℝ) + 1)) ^ 2)) +
            exp (-(h * (((0 : ℕ) : ℝ) + 1)) ^ 2) := by
        unfold gaussHalfSum
        conv_lhs => rw [hm1, sum_range_succ']
      have he0 : exp (-(h * (((0 : ℕ) : ℝ) + 1)) ^ 2) ≤ 1 :=
        exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
      linarith
    calc
      gaussHalfSum (M - 1) h - 1
        ≤ ∑ k ∈ range (M - 2), exp (-(h * (((k + 1 : ℕ) : ℝ) + 1)) ^ 2) := hshift
      _ ≤ ∑ k ∈ range (M - 2), f (ι k) := by
          apply sum_le_sum
          intro k hk
          rw [mem_range] at hk
          have hkle : k + 1 ≤ a := by omega
          dsimp [f, ι]
          apply exp_le_exp.mpr
          apply neg_le_neg
          rw [show (h * (((a - (k + 1) : ℕ) : ℝ) - μ)) ^ 2 =
            (h * (μ - ((a - (k + 1) : ℕ) : ℝ))) ^ 2 by ring]
          have h1 : 0 ≤ h * (μ - ((a - (k + 1) : ℕ) : ℝ)) := by
            apply mul_nonneg hh.le
            rw [Nat.cast_sub hkle]
            push_cast
            linarith
          have h2 : h * (μ - ((a - (k + 1) : ℕ) : ℝ)) ≤ h * (((k + 1 : ℕ) : ℝ) + 1) := by
            apply mul_le_mul_of_nonneg_left _ hh.le
            rw [Nat.cast_sub hkle]
            push_cast
            linarith
          exact pow_le_pow_left₀ h1 h2 2
      _ = ∑ t ∈ (range (M - 2)).image ι, f t := (sum_image hι_inj).symm
      _ ≤ ∑ t ∈ W_neg, f t := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ (exp_pos _).le)
  have hneg_up : (∑ t ∈ W_neg, f t) ≤ 1 + gaussHalfSum M h := by
    let ι (k : ℕ) : ℕ := a - k
    have hι_inj : Set.InjOn ι ↑(range (M + 1)) := by
      intro k₁ hk₁ k₂ hk₂ heq
      simp only [mem_coe, mem_range] at hk₁ hk₂
      dsimp [ι] at heq
      omega
    have hsub : W_neg ⊆ (range (M + 1)).image ι := by
      intro t ht
      simp only [W_neg, W, mem_filter, mem_range] at ht
      have htle : t ≤ a := by omega
      have hlow := (abs_le.mp ht.1.2).1
      have hat : a - t ≤ M := by
        have : ((a - t : ℕ) : ℝ) ≤ M := by
          rw [Nat.cast_sub htle]
          linarith
        exact_mod_cast this
      exact mem_image.mpr ⟨a - t, mem_range.mpr (by omega), by dsimp [ι]; omega⟩
    calc
      (∑ t ∈ W_neg, f t)
        ≤ ∑ t ∈ (range (M + 1)).image ι, f t :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ (exp_pos _).le)
      _ = ∑ k ∈ range (M + 1), f (ι k) := sum_image hι_inj
      _ = (∑ j ∈ range M, f (ι (j + 1))) + f (ι 0) := sum_range_succ' _ M
      _ ≤ gaussHalfSum M h + 1 := by
          apply add_le_add
          · apply sum_le_sum
            intro j hj
            rw [mem_range] at hj
            have hjle : j + 1 ≤ a := by omega
            dsimp [f, ι]
            apply exp_le_exp.mpr
            apply neg_le_neg
            rw [show (h * (((a - (j + 1) : ℕ) : ℝ) - μ)) ^ 2 =
              (h * (μ - ((a - (j + 1) : ℕ) : ℝ))) ^ 2 by ring]
            have h1 : 0 ≤ h * ((j : ℝ) + 1) := by positivity
            have h2 : h * ((j : ℝ) + 1) ≤ h * (μ - ((a - (j + 1) : ℕ) : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ hh.le
              rw [Nat.cast_sub hjle]
              push_cast
              linarith
            exact pow_le_pow_left₀ h1 h2 2
          · dsimp [f]
            exact exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
      _ = 1 + gaussHalfSum M h := add_comm _ _
  rw [hsplit]
  constructor <;> linarith

private theorem gaussHalfSum_tail_le {h : ℝ} (hh : 0 < h) {M0 M : ℕ}
    (hM0 : 1 ≤ M0) (hMM : M0 ≤ M) :
    gaussHalfSum M h - gaussHalfSum M0 h ≤ 24 / (h ^ 8 * (M0 : ℝ) ^ 6) := by
  have hM0_pos : (0 : ℝ) < M0 := by exact_mod_cast hM0
  have hsplit : gaussHalfSum M h - gaussHalfSum M0 h =
      ∑ j ∈ range (M - M0), exp (-(h * (((M0 + j : ℕ) : ℝ) + 1)) ^ 2) := by
    unfold gaussHalfSum
    have heq : M = M0 + (M - M0) := (Nat.add_sub_of_le hMM).symm
    conv_lhs => rw [heq, sum_range_add]
    ring
  rw [hsplit]
  let g (j : ℕ) : ℝ := 1 / ((M0 + j : ℕ) : ℝ)
  have hterm (j : ℕ) (_ : j ∈ range (M - M0)) :
      exp (-(h * (((M0 + j : ℕ) : ℝ) + 1)) ^ 2) ≤
        (24 / (h ^ 8 * (M0 : ℝ) ^ 6)) * (g j - g (j + 1)) := by
    let x : ℝ := (h * (((M0 + j : ℕ) : ℝ) + 1)) ^ 2
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hexp_ge : x ^ 4 / 24 ≤ exp x := by
      have hs := Real.sum_le_exp_of_nonneg hx_pos.le 5
      have hmem : 4 ∈ range 5 := mem_range.mpr (by decide)
      have h4 := (single_le_sum (fun k _ ↦ by positivity) hmem).trans hs
      norm_num [Nat.factorial] at h4
      exact h4
    have hexp_le : exp (-x) ≤ 24 / x ^ 4 := by
      rw [exp_neg, inv_eq_one_div]
      refine (one_div_le_one_div (exp_pos x) (by positivity)).mpr hexp_ge |>.trans_eq ?_
      field_simp [hx_pos.ne']
    have hmj_pos : (0 : ℝ) < ((M0 + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M0 + j)
    have hmj1_pos : (0 : ℝ) < ((M0 + j : ℕ) : ℝ) + 1 := by positivity
    have hgj : g j - g (j + 1) = 1 / (((M0 + j : ℕ) : ℝ) * (((M0 + j : ℕ) : ℝ) + 1)) := by
      dsimp [g]
      rw [show M0 + (j + 1) = M0 + j + 1 by omega]
      push_cast
      field_simp [hmj_pos.ne', hmj1_pos.ne']
      ring
    have hden_ge : h ^ 8 * (M0 : ℝ) ^ 6 * (((M0 + j : ℕ) : ℝ) * (((M0 + j : ℕ) : ℝ) + 1)) ≤
        x ^ 4 := by
      dsimp [x]
      have h1 : (M0 : ℝ) ≤ ((M0 + j : ℕ) : ℝ) + 1 := by push_cast; linarith
      have h2 : ((M0 + j : ℕ) : ℝ) ≤ ((M0 + j : ℕ) : ℝ) + 1 := by linarith
      have h1_6 : (M0 : ℝ) ^ 6 ≤ (((M0 + j : ℕ) : ℝ) + 1) ^ 6 :=
        pow_le_pow_left₀ hM0_pos.le h1 6
      have hprod : (M0 : ℝ) ^ 6 * (((M0 + j : ℕ) : ℝ) * (((M0 + j : ℕ) : ℝ) + 1)) ≤
          (((M0 + j : ℕ) : ℝ) + 1) ^ 8 := by
        calc
          (M0 : ℝ) ^ 6 * (((M0 + j : ℕ) : ℝ) * (((M0 + j : ℕ) : ℝ) + 1))
            ≤ (((M0 + j : ℕ) : ℝ) + 1) ^ 6 *
                ((((M0 + j : ℕ) : ℝ) + 1) * (((M0 + j : ℕ) : ℝ) + 1)) := by
              gcongr
          _ = (((M0 + j : ℕ) : ℝ) + 1) ^ 8 := by ring
      calc
        h ^ 8 * (M0 : ℝ) ^ 6 * (((M0 + j : ℕ) : ℝ) * (((M0 + j : ℕ) : ℝ) + 1))
          = h ^ 8 * ((M0 : ℝ) ^ 6 * (((M0 + j : ℕ) : ℝ) * (((M0 + j : ℕ) : ℝ) + 1))) := by ring
        _ ≤ h ^ 8 * (((M0 + j : ℕ) : ℝ) + 1) ^ 8 :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = ((h * (((M0 + j : ℕ) : ℝ) + 1)) ^ 2) ^ 4 := by ring
    refine hexp_le.trans ?_
    rw [hgj, div_mul_div_comm, mul_one, div_le_div_iff₀ (pow_pos hx_pos 4) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hden_ge (by norm_num : (0 : ℝ) ≤ 24)]
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum, sum_range_sub']
  dsimp [g]
  have hg_end : 0 ≤ 1 / ((M0 + (M - M0) : ℕ) : ℝ) := by positivity
  have hsub_le : 1 / (M0 : ℝ) - 1 / ((M0 + (M - M0) : ℕ) : ℝ) ≤ 1 := by
    have h1M0 : 1 / (M0 : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hM0) hM0_pos.le
    linarith
  calc
    (24 / (h ^ 8 * (M0 : ℝ) ^ 6)) * (1 / (M0 : ℝ) - 1 / ((M0 + (M - M0) : ℕ) : ℝ))
      ≤ (24 / (h ^ 8 * (M0 : ℝ) ^ 6)) * 1 :=
        mul_le_mul_of_nonneg_left hsub_le (by positivity)
    _ = 24 / (h ^ 8 * (M0 : ℝ) ^ 6) := mul_one _

private theorem gaussHalfSum_block_lower {h : ℝ} (hh : 0 ≤ h) (N Q : ℕ) :
    (N : ℝ) * gaussHalfSum Q ((N : ℝ) * h) ≤ gaussHalfSum (Q * N) h := by
  induction Q with
  | zero => simp [gaussHalfSum]
  | succ Q ih =>
    have hadd : gaussHalfSum ((Q + 1) * N) h =
        gaussHalfSum (Q * N) h +
          ∑ r ∈ range N, exp (-(h * (((Q * N + r : ℕ) : ℝ) + 1)) ^ 2) := by
      unfold gaussHalfSum
      rw [Nat.succ_mul, sum_range_add]
    have hgs_succ : gaussHalfSum (Q + 1) ((N : ℝ) * h) =
        gaussHalfSum Q ((N : ℝ) * h) + exp (-(((N : ℝ) * h) * ((Q : ℝ) + 1)) ^ 2) := by
      unfold gaussHalfSum
      exact sum_range_succ _ Q
    rw [hadd, hgs_succ, mul_add]
    apply add_le_add ih
    have hterm (r : ℕ) (hr : r ∈ range N) :
        exp (-(((N : ℝ) * h) * ((Q : ℝ) + 1)) ^ 2) ≤
          exp (-(h * (((Q * N + r : ℕ) : ℝ) + 1)) ^ 2) := by
      rw [mem_range] at hr
      apply exp_le_exp.mpr
      apply neg_le_neg
      have h1 : 0 ≤ h * (((Q * N + r : ℕ) : ℝ) + 1) := by positivity
      have h2 : h * (((Q * N + r : ℕ) : ℝ) + 1) ≤ ((N : ℝ) * h) * ((Q : ℝ) + 1) := by
        have hrN : ((Q * N + r : ℕ) : ℝ) + 1 ≤ (N : ℝ) * ((Q : ℝ) + 1) := by
          have : Q * N + r + 1 ≤ N * (Q + 1) := by nlinarith
          exact_mod_cast this
        calc
          h * (((Q * N + r : ℕ) : ℝ) + 1) ≤ h * ((N : ℝ) * ((Q : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hrN hh
          _ = ((N : ℝ) * h) * ((Q : ℝ) + 1) := by ring
      exact pow_le_pow_left₀ h1 h2 2
    refine le_trans ?_ (sum_le_sum hterm)
    rw [sum_const, card_range, nsmul_eq_mul]

private theorem gaussHalfSum_block_upper {h : ℝ} (hh : 0 ≤ h) (N Q : ℕ) :
    gaussHalfSum ((Q + 1) * N) h ≤ (N : ℝ) + (N : ℝ) * gaussHalfSum Q ((N : ℝ) * h) := by
  induction Q with
  | zero =>
    simp only [Nat.zero_add, Nat.one_mul, gaussHalfSum, range_zero, sum_empty,
      mul_zero, add_zero]
    refine (sum_le_sum (fun r _ ↦ exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))).trans_eq ?_
    simp
  | succ Q ih =>
    have hadd : gaussHalfSum ((Q + 2) * N) h =
        gaussHalfSum ((Q + 1) * N) h +
          ∑ r ∈ range N, exp (-(h * ((((Q + 1) * N + r : ℕ) : ℝ) + 1)) ^ 2) := by
      unfold gaussHalfSum
      rw [show (Q + 2) * N = (Q + 1) * N + N by ring, sum_range_add]
    have hgs_succ : gaussHalfSum (Q + 1) ((N : ℝ) * h) =
        gaussHalfSum Q ((N : ℝ) * h) + exp (-(((N : ℝ) * h) * ((Q : ℝ) + 1)) ^ 2) := by
      unfold gaussHalfSum
      exact sum_range_succ _ Q
    rw [hadd, hgs_succ, mul_add, ← add_assoc]
    apply add_le_add ih
    have hterm (r : ℕ) (_ : r ∈ range N) :
        exp (-(h * ((((Q + 1) * N + r : ℕ) : ℝ) + 1)) ^ 2) ≤
          exp (-(((N : ℝ) * h) * ((Q : ℝ) + 1)) ^ 2) := by
      apply exp_le_exp.mpr
      apply neg_le_neg
      have h1 : 0 ≤ ((N : ℝ) * h) * ((Q : ℝ) + 1) := by positivity
      have h2 : ((N : ℝ) * h) * ((Q : ℝ) + 1) ≤ h * ((((Q + 1) * N + r : ℕ) : ℝ) + 1) := by
        have hrN : (N : ℝ) * ((Q : ℝ) + 1) ≤ (((Q + 1) * N + r : ℕ) : ℝ) + 1 := by
          have : N * (Q + 1) ≤ (Q + 1) * N + r + 1 := by nlinarith
          exact_mod_cast this
        calc
          ((N : ℝ) * h) * ((Q : ℝ) + 1) = h * ((N : ℝ) * ((Q : ℝ) + 1)) := by ring
          _ ≤ h * ((((Q + 1) * N + r : ℕ) : ℝ) + 1) := mul_le_mul_of_nonneg_left hrN hh
      exact pow_le_pow_left₀ h1 h2 2
    refine (sum_le_sum hterm).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]

private theorem central_binom_tendsto :
    Tendsto (fun n : ℕ ↦
      √(π * (n : ℝ)) * ∑ t ∈ range (n + 1), binomProb (1 / 2) n t ^ 2) atTop (𝓝 1) := by
  have hlog_tend : Tendsto (fun n : ℕ ↦
      log (√(π * (n : ℝ)) * (((2 * n).choose n : ℝ) / (4 : ℝ) ^ n))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / ε)
    refine ⟨max N0 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have h2n1 : 1 ≤ 2 * n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have h2n_pos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast h2n1
    have hch_eq : ((2 * n).choose n : ℝ) =
        ((2 * n).factorial : ℝ) / ((n.factorial : ℝ) * (n.factorial : ℝ)) := by
      have hm := (Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)).symm
      rw [show 2 * n - n = n by omega] at hm
      have hmR : ((2 * n).factorial : ℝ) =
          ((2 * n).choose n : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ) := by
        exact_mod_cast hm
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
      rw [hmR]
      field_simp [hnf]
    have hch_pos : (0 : ℝ) < (2 * n).choose n :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hnf_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have h2nf_pos : (0 : ℝ) < (2 * n).factorial := Nat.cast_pos.mpr (Nat.factorial_pos (2 * n))
    have h4 : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      push_cast; rfl
    have hlog_exp : log (√(π * (n : ℝ)) * (((2 * n).choose n : ℝ) / (4 : ℝ) ^ n)) =
        log ((2 * n).factorial : ℝ) - 2 * log (n.factorial : ℝ) +
          (log π + log (n : ℝ)) / 2 - 2 * (n : ℝ) * log 2 := by
      rw [log_mul (sqrt_pos.mpr (mul_pos pi_pos hn_pos)).ne' (by positivity),
        log_sqrt (mul_pos pi_pos hn_pos).le, log_mul pi_pos.ne' hn_pos.ne',
        log_div hch_pos.ne' (by positivity), hch_eq,
        log_div h2nf_pos.ne' (mul_pos hnf_pos hnf_pos).ne',
        log_mul hnf_pos.ne' hnf_pos.ne', log_pow, h4]
      ring
    have hl2n := log_factorial_lower h2n1
    have hu2n := log_factorial_upper h2n1
    have hln := log_factorial_lower hn1
    have hun := log_factorial_upper hn1
    have hlog2n : log ((2 * n : ℕ) : ℝ) = log 2 + log (n : ℝ) := by
      push_cast
      exact log_mul two_ne_zero hn_pos.ne'
    have hlog2pi : log (2 * π) = log 2 + log π := log_mul two_ne_zero pi_pos.ne'
    rw [hlog2n, hlog2pi] at hl2n hu2n
    rw [hlog2pi] at hln hun
    push_cast at hl2n hu2n
    rw [Real.dist_eq, sub_zero, hlog_exp]
    have habs : |log ((2 * n).factorial : ℝ) - 2 * log (n.factorial : ℝ) +
          (log π + log (n : ℝ)) / 2 - 2 * (n : ℝ) * log 2| ≤ 1 / (n : ℝ) := by
      rw [abs_le]
      have hcancel :
          (2 * (n : ℝ) * (log 2 + log (n : ℝ)) - 2 * (n : ℝ) +
              (log 2 + log (n : ℝ)) / 2 + (log 2 + log π) / 2) -
            2 * ((n : ℝ) * log (n : ℝ) - (n : ℝ) + log (n : ℝ) / 2 + (log 2 + log π) / 2) +
            (log π + log (n : ℝ)) / 2 - 2 * (n : ℝ) * log 2 = 0 := by ring
      have h16 : 2 * (1 / (12 * (n : ℝ))) = (1 / 6) * (1 / (n : ℝ)) := by ring
      have h24 : 1 / (12 * (2 * (n : ℝ))) = (1 / 24) * (1 / (n : ℝ)) := by ring
      have hinv_pos : 0 < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
      constructor <;> linarith
    refine habs.trans_lt ?_
    rw [one_div_lt hn_pos hε]
    have hnN0 : (N0 : ℝ) ≤ n := by exact_mod_cast (le_of_max_le_left hn)
    linarith
  have hexp_tend := (Real.continuous_exp.tendsto 0).comp hlog_tend
  rw [exp_zero] at hexp_tend
  refine hexp_tend.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  dsimp
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hch_pos : (0 : ℝ) < (2 * n).choose n :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [exp_log (mul_pos (sqrt_pos.mpr (mul_pos pi_pos hn_pos)) (by positivity))]
  congr 1
  have hterm (t : ℕ) (ht : t ∈ range (n + 1)) :
      binomProb (1 / 2) n t ^ 2 = ((n.choose t) ^ 2 : ℕ) / (4 : ℝ) ^ n := by
    have htle : t ≤ n := mem_range_succ_iff.mp ht
    unfold binomProb
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hsub, mul_assoc, ← pow_add, Nat.add_sub_cancel' htle, mul_pow,
      one_div, inv_pow, Nat.cast_pow, div_eq_mul_inv, inv_pow, ← pow_mul,
      Nat.mul_comm n 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  rw [sum_congr rfl hterm, ← sum_div, ← Nat.cast_sum, Nat.sum_range_choose_sq]

/-- Universal two-sided window comparison between `∑_{t ∈ W} B_{n, p}(t)²` and `gaussHalfSum`. -/
private theorem window_binomProb_sq_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᶠ n : ℕ in atTop,
      let σ : ℝ := √(p * (1 - p))
      let h : ℝ := 1 / (σ * √(n : ℝ))
      let η : ℝ := (1 + 2 * (windowRadius n : ℝ)) / (min p (1 - p) * (n : ℝ)) +
        22 * (windowRadius n : ℝ) ^ 3 / (min p (1 - p) ^ 3 * (n : ℝ) ^ 2)
      let W := (range (n + 1)).filter (fun (t : ℕ) ↦ |(t : ℝ) - p * n| ≤ (windowRadius n : ℝ))
      exp (-2 * η) * (h / √π) * (2 * gaussHalfSum (windowRadius n - 1) h - 1) ≤
          √(4 * π * p * (1 - p) * (n : ℝ)) * (∑ t ∈ W, binomProb p n t ^ 2) ∧
        √(4 * π * p * (1 - p) * (n : ℝ)) * (∑ t ∈ W, binomProb p n t ^ 2) ≤
          exp (2 * η) * (h / √π) * (2 * gaussHalfSum (windowRadius n) h + 2) := by
  let c := min p (1 - p)
  have h1p : 0 < 1 - p := by linarith
  have hc_pos : 0 < c := lt_min hp0 h1p
  have hev_R3 : ∀ᶠ n : ℕ in atTop, 3 ≤ windowRadius n :=
    windowRadius_tendsto.eventually_ge_atTop 3
  have hev_div : ∀ᶠ n : ℕ in atTop, (windowRadius n : ℝ) / (n : ℝ) < c / 2 :=
    windowRadius_div_tendsto_zero.eventually (gt_mem_nhds (by positivity : 0 < c / 2))
  obtain ⟨N_cn, hN_cn⟩ := exists_nat_gt (2 / c)
  filter_upwards [hev_R3, hev_div, eventually_ge_atTop (max N_cn 1)] with n hM3 hdiv hn_ge
  intro σ h η W
  have hn1 : 1 ≤ n := le_of_max_le_right hn_ge
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hcn : 2 ≤ c * (n : ℝ) := by
    have hnN : (N_cn : ℝ) ≤ n := by exact_mod_cast (le_of_max_le_left hn_ge)
    have hgt : 2 < c * (N_cn : ℝ) := by rwa [div_lt_iff₀ hc_pos, mul_comm] at hN_cn
    nlinarith
  have hRn : (windowRadius n : ℝ) ≤ c * (n : ℝ) / 2 := by
    rw [div_lt_iff₀ hn_pos] at hdiv
    linarith
  have hM_mu : (windowRadius n : ℝ) ≤ p * (n : ℝ) := by
    have hcp : c ≤ p := min_le_left p (1 - p)
    nlinarith
  have hmu_n : p * (n : ℝ) + (windowRadius n : ℝ) ≤ (n : ℝ) := by
    have hc1p : c ≤ 1 - p := min_le_right p (1 - p)
    nlinarith
  have hσ_pos : 0 < σ := sqrt_pos.mpr (mul_pos hp0 h1p)
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hgw := shifted_gauss_window_bounds hh_pos hM3 hM_mu hmu_n
  have hpref : √(4 * π * p * (1 - p) * (n : ℝ)) / (2 * π * p * (1 - p) * (n : ℝ)) =
      h / √π := by
    dsimp [h, σ]
    have hpi_sq : √π * √π = π := mul_self_sqrt pi_pos.le
    have hp_sq : √(p * (1 - p)) * √(p * (1 - p)) = p * (1 - p) :=
      mul_self_sqrt (mul_pos hp0 h1p).le
    have hn_sq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := mul_self_sqrt hn_pos.le
    have hsqrt_split : √(4 * π * p * (1 - p) * (n : ℝ)) =
        2 * √π * √(p * (1 - p)) * √(n : ℝ) := by
      rw [show 4 * π * p * (1 - p) * (n : ℝ) =
          (2 : ℝ) ^ 2 * π * (p * (1 - p)) * (n : ℝ) by ring,
        sqrt_mul (by positivity), sqrt_mul (by positivity), sqrt_mul (by positivity),
        sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsqrt_split]
    have hne1 : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    have hne2 : √(p * (1 - p)) ≠ 0 := hσ_pos.ne'
    have hne3 : √(n : ℝ) ≠ 0 := (sqrt_pos.mpr hn_pos).ne'
    field_simp [hne1, hne2, hne3, pi_pos.ne', hp0.ne', h1p.ne', hn_pos.ne']
    rw [sq_sqrt pi_pos.le, sq_sqrt (mul_pos hp0 h1p).le, sq_sqrt hn_pos.le]
    ring
  have hpt (t : ℕ) (ht : t ∈ W) :
      exp (-2 * η) / (2 * π * p * (1 - p) * (n : ℝ)) *
          exp (-(h * ((t : ℝ) - p * n)) ^ 2) ≤ binomProb p n t ^ 2 ∧
        binomProb p n t ^ 2 ≤
          exp (2 * η) / (2 * π * p * (1 - p) * (n : ℝ)) *
            exp (-(h * ((t : ℝ) - p * n)) ^ 2) := by
    simp only [W, mem_filter, mem_range_succ_iff] at ht
    obtain ⟨hbp_pos, hlog⟩ := binomProb_central_log hp0 hp1 (Nat.cast_nonneg _)
      hcn hRn ht.1 ht.2
    rw [abs_le] at hlog
    have hh2 : (h * ((t : ℝ) - p * n)) ^ 2 =
        2 * (((t : ℝ) - p * n) ^ 2 / (2 * p * (1 - p) * (n : ℝ))) := by
      dsimp [h, σ]
      rw [mul_pow, div_pow, one_pow, mul_pow, sq_sqrt (mul_pos hp0 h1p).le, sq_sqrt hn_pos.le]
      field_simp [hp0.ne', h1p.ne', hn_pos.ne']
    have h2log_low : -2 * η - log (2 * π * p * (1 - p) * (n : ℝ)) -
        (h * ((t : ℝ) - p * n)) ^ 2 ≤ 2 * log (binomProb p n t) := by
      rw [hh2]
      dsimp [η, c] at hlog ⊢
      linarith [hlog.1]
    have h2log_up : 2 * log (binomProb p n t) ≤
        2 * η - log (2 * π * p * (1 - p) * (n : ℝ)) -
          (h * ((t : ℝ) - p * n)) ^ 2 := by
      rw [hh2]
      dsimp [η, c] at hlog ⊢
      linarith [hlog.2]
    have hexp_bp : exp (2 * log (binomProb p n t)) = binomProb p n t ^ 2 := by
      rw [show (2 : ℝ) * log (binomProb p n t) = ((2 : ℕ) : ℝ) * log (binomProb p n t) by norm_num,
        ← log_pow, exp_log (pow_pos hbp_pos 2)]
    have hrew_exp (s_η : ℝ) :
        exp (s_η - log (2 * π * p * (1 - p) * (n : ℝ)) - (h * ((t : ℝ) - p * n)) ^ 2) =
          exp s_η / (2 * π * p * (1 - p) * (n : ℝ)) *
            exp (-(h * ((t : ℝ) - p * n)) ^ 2) := by
      rw [sub_eq_add_neg (_ - _), exp_add, exp_sub, exp_log (by positivity)]
    constructor
    · rw [← hexp_bp, ← hrew_exp (-2 * η)]
      exact exp_le_exp.mpr h2log_low
    · rw [← hexp_bp, ← hrew_exp (2 * η)]
      exact exp_le_exp.mpr h2log_up
  have hsum_low := sum_le_sum (s := W) (fun t ht ↦ (hpt t ht).1)
  have hsum_up := sum_le_sum (s := W) (fun t ht ↦ (hpt t ht).2)
  rw [← mul_sum] at hsum_low hsum_up
  have hfac_pos : 0 ≤ √(4 * π * p * (1 - p) * (n : ℝ)) := sqrt_nonneg _
  have hm_low := mul_le_mul_of_nonneg_left hsum_low hfac_pos
  have hm_up := mul_le_mul_of_nonneg_left hsum_up hfac_pos
  have hcoeff (s_η : ℝ) :
      √(4 * π * p * (1 - p) * (n : ℝ)) *
          (exp s_η / (2 * π * p * (1 - p) * (n : ℝ))) =
        exp s_η * (h / √π) := by
    calc
      √(4 * π * p * (1 - p) * (n : ℝ)) *
          (exp s_η / (2 * π * p * (1 - p) * (n : ℝ)))
        = exp s_η * (√(4 * π * p * (1 - p) * (n : ℝ)) /
            (2 * π * p * (1 - p) * (n : ℝ))) := by ring
      _ = exp s_η * (h / √π) := by rw [hpref]
  constructor
  · calc
      exp (-2 * η) * (h / √π) * (2 * gaussHalfSum (windowRadius n - 1) h - 1)
        ≤ exp (-2 * η) * (h / √π) *
            (∑ t ∈ W, exp (-(h * ((t : ℝ) - p * n)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hgw.1 (by positivity)
      _ = √(4 * π * p * (1 - p) * (n : ℝ)) *
            ((exp (-2 * η) / (2 * π * p * (1 - p) * (n : ℝ))) *
              ∑ t ∈ W, exp (-(h * ((t : ℝ) - p * n)) ^ 2)) := by
          rw [← mul_assoc, ← hcoeff (-2 * η), mul_assoc]
      _ ≤ √(4 * π * p * (1 - p) * (n : ℝ)) * (∑ t ∈ W, binomProb p n t ^ 2) := hm_low
  · calc
      √(4 * π * p * (1 - p) * (n : ℝ)) * (∑ t ∈ W, binomProb p n t ^ 2)
        ≤ √(4 * π * p * (1 - p) * (n : ℝ)) *
            ((exp (2 * η) / (2 * π * p * (1 - p) * (n : ℝ))) *
              ∑ t ∈ W, exp (-(h * ((t : ℝ) - p * n)) ^ 2)) := hm_up
      _ = exp (2 * η) * (h / √π) *
            (∑ t ∈ W, exp (-(h * ((t : ℝ) - p * n)) ^ 2)) := by
          rw [← mul_assoc, hcoeff (2 * η)]
      _ ≤ exp (2 * η) * (h / √π) * (2 * gaussHalfSum (windowRadius n) h + 2) :=
          mul_le_mul_of_nonneg_left hgw.2 (by positivity)

private theorem eta_tendsto_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ ↦
      (1 + 2 * (windowRadius n : ℝ)) / (min p (1 - p) * (n : ℝ)) +
        22 * (windowRadius n : ℝ) ^ 3 / (min p (1 - p) ^ 3 * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
  let c := min p (1 - p)
  have hc_pos : 0 < c := lt_min hp0 (by linarith)
  have h1 : Tendsto (fun n : ℕ ↦ 1 / (c * (n : ℝ))) atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hcn : Tendsto (fun n : ℕ ↦ c * (n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hc_pos hn
    exact (tendsto_inv_atTop_zero.comp hcn).congr (fun n ↦ by simp [one_div])
  have h2 : Tendsto (fun n : ℕ ↦ (2 / c) * ((windowRadius n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using windowRadius_div_tendsto_zero.const_mul (2 / c)
  have h3 : Tendsto (fun n : ℕ ↦
      (22 / c ^ 3) * ((windowRadius n : ℝ) ^ 3 / (n : ℝ) ^ 2)) atTop (𝓝 0) := by
    simpa using windowRadius_cubed_div_sq_tendsto_zero.const_mul (22 / c ^ 3)
  have hsum := (h1.add h2).add h3
  simp only [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  dsimp [c] at hc_pos ⊢
  field_simp [hc_pos.ne', hn_pos.ne']

private theorem gaussHalfSum_anchor_tendsto :
    Tendsto (fun n : ℕ ↦
      (2 / √(n : ℝ)) * gaussHalfSum (windowRadius n - 1) (2 / √(n : ℝ)))
      atTop (𝓝 (√π / 2)) := by
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hwin_central :
      Tendsto (fun n : ℕ ↦
        √(π * (n : ℝ)) *
          ∑ t ∈ (range (n + 1)).filter
              (fun (t : ℕ) ↦ |(t : ℝ) - (1 / 2 : ℝ) * n| ≤ (windowRadius n : ℝ)),
            binomProb (1 / 2) n t ^ 2) atTop (𝓝 1) := by
    have htail0 : Tendsto (fun n : ℕ ↦
        √(π * (n : ℝ)) *
          ∑ t ∈ (range (n + 1)).filter
              (fun (t : ℕ) ↦ (windowRadius n : ℝ) < |(t : ℝ) - (1 / 2 : ℝ) * n|),
            binomProb (1 / 2) n t ^ 2) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun n : ℕ ↦
          (2 * √π) * ((n : ℝ) ^ 1 * exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ))))))
          atTop (𝓝 0) := by
        simpa using (pow_mul_exp_windowRadius_tendsto_zero 1).const_mul (2 * √π)
      refine squeeze_zero' (Eventually.of_forall (fun n ↦ by positivity)) ?_ hexp0
      filter_upwards [windowRadius_div_tendsto_zero.eventually (gt_mem_nhds two_pos),
        eventually_ge_atTop 1] with n hdiv hn1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hR2n : (windowRadius n : ℝ) ≤ 2 * (n : ℝ) := by
        rw [div_lt_iff₀ hn_pos] at hdiv; linarith
      have hsq_le :
          (∑ t ∈ (range (n + 1)).filter
              (fun (t : ℕ) ↦ (windowRadius n : ℝ) < |(t : ℝ) - (1 / 2 : ℝ) * n|),
            binomProb (1 / 2) n t ^ 2) ≤
          ∑ t ∈ (range (n + 1)).filter
              (fun (t : ℕ) ↦ (windowRadius n : ℝ) < |(t : ℝ) - (1 / 2 : ℝ) * n|),
            binomProb (1 / 2) n t := by
        apply sum_le_sum
        intro t ht
        have hbp0 := binomProb_nonneg hp0.le hp1.le n t
        have hbp1 := binomProb_le_one hp0.le hp1.le (mem_filter.mp ht).1
        nlinarith
      have ht := binomProb_tail_le hp0.le hp1.le hn1 (Nat.cast_nonneg _) hR2n
      have hsqrt_le : √(π * (n : ℝ)) ≤ √π * (n : ℝ) := by
        rw [sqrt_mul pi_pos.le]
        apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
        have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        have hsqn : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := mul_self_sqrt hn_pos.le
        have hge1 : 1 ≤ √(n : ℝ) := by
          nlinarith [sqrt_nonneg (n : ℝ)]
        nlinarith
      calc
        √(π * (n : ℝ)) * _
          ≤ (√π * (n : ℝ)) * (2 * exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ))))) :=
            mul_le_mul hsqrt_le (hsq_le.trans ht)
              (sum_nonneg (fun _ _ ↦ sq_nonneg _)) (by positivity)
        _ = (2 * √π) * ((n : ℝ) ^ 1 * exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ))))) := by
            ring
    have hdiff := central_binom_tendsto.sub htail0
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [] with n
    rw [← mul_sub]
    congr 1
    have hsp := sum_filter_add_sum_filter_not (range (n + 1))
      (fun (t : ℕ) ↦ |(t : ℝ) - (1 / 2 : ℝ) * n| ≤ (windowRadius n : ℝ))
      (fun t ↦ binomProb (1 / 2) n t ^ 2)
    have hnot : (range (n + 1)).filter
        (fun (t : ℕ) ↦ ¬ |(t : ℝ) - (1 / 2 : ℝ) * n| ≤ (windowRadius n : ℝ)) =
        (range (n + 1)).filter
          (fun (t : ℕ) ↦ (windowRadius n : ℝ) < |(t : ℝ) - (1 / 2 : ℝ) * n|) := by
      ext t; simp only [mem_filter, not_le]
    rw [hnot] at hsp
    linarith
  let S (n : ℕ) : ℝ :=
    √(π * (n : ℝ)) *
      ∑ t ∈ (range (n + 1)).filter
          (fun (t : ℕ) ↦ |(t : ℝ) - (1 / 2 : ℝ) * n| ≤ (windowRadius n : ℝ)),
        binomProb (1 / 2) n t ^ 2
  let ηf (n : ℕ) : ℝ :=
    (1 + 2 * (windowRadius n : ℝ)) / (min (1 / 2 : ℝ) (1 - 1 / 2) * (n : ℝ)) +
      22 * (windowRadius n : ℝ) ^ 3 / (min (1 / 2 : ℝ) (1 - 1 / 2) ^ 3 * (n : ℝ) ^ 2)
  have heta0 : Tendsto ηf atTop (𝓝 0) := eta_tendsto_zero hp0 hp1
  have hexp_pos : Tendsto (fun n : ℕ ↦ exp (2 * ηf n)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 2 * ηf n) atTop (𝓝 0) := by
      simpa only [mul_zero] using heta0.const_mul 2
    have h := (Real.continuous_exp.tendsto 0).comp h0
    rwa [exp_zero] at h
  have hexp_neg : Tendsto (fun n : ℕ ↦ exp (-2 * ηf n)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ -2 * ηf n) atTop (𝓝 0) := by
      simpa only [mul_zero] using heta0.const_mul (-2)
    have h := (Real.continuous_exp.tendsto 0).comp h0
    rwa [exp_zero] at h
  have hh0 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / √(n : ℝ)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := exists_nat_gt (max b 0 ^ 2)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hlt : max b 0 ^ 2 ≤ (n : ℝ) := hN.le.trans hnN
      calc
        b ≤ max b 0 := le_max_left b 0
        _ = √(max b 0 ^ 2) := (sqrt_sq (le_max_right b 0)).symm
        _ ≤ √(n : ℝ) := sqrt_le_sqrt hlt
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsq).const_mul 2
  have hlow_lim : Tendsto (fun n : ℕ ↦
      (√π / 2) * (exp (-2 * ηf n) * S n) - 2 * ((2 : ℝ) / √(n : ℝ)))
      atTop (𝓝 (√π / 2)) := by
    have h1 := (hexp_neg.mul hwin_central).const_mul (√π / 2)
    have h2 := h1.sub (hh0.const_mul 2)
    have hlim : (√π / 2) * (1 * 1) - 2 * 0 = √π / 2 := by ring
    rwa [hlim] at h2
  have hup_lim : Tendsto (fun n : ℕ ↦
      (√π / 2) * (exp (2 * ηf n) * S n) + (1 / 2) * ((2 : ℝ) / √(n : ℝ)))
      atTop (𝓝 (√π / 2)) := by
    have h1 := (hexp_pos.mul hwin_central).const_mul (√π / 2)
    have h2 := h1.add (hh0.const_mul (1 / 2))
    have hlim : (√π / 2) * (1 * 1) + (1 / 2) * 0 = √π / 2 := by ring
    rwa [hlim] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · filter_upwards [window_binomProb_sq_bounds hp0 hp1,
      windowRadius_tendsto.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hwb hM1 hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hσ_half : √((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
        sqrt_sq (by norm_num)]
    have hh_half : (1 : ℝ) / (√((1 / 2 : ℝ) * (1 - 1 / 2)) * √(n : ℝ)) = 2 / √(n : ℝ) := by
      rw [hσ_half]; ring
    have hpref_half : √(4 * π * (1 / 2 : ℝ) * (1 - 1 / 2) * (n : ℝ)) = √(π * (n : ℝ)) := by
      congr 1; ring
    have hup : S n ≤ exp (2 * ηf n) * ((2 / √(n : ℝ)) / √π) *
        (2 * gaussHalfSum (windowRadius n) (2 / √(n : ℝ)) + 2) := by
      have h := hwb.2
      rwa [hh_half, hpref_half] at h
    have hstep1 : gaussHalfSum (windowRadius n) (2 / √(n : ℝ)) ≤
        gaussHalfSum (windowRadius n - 1) (2 / √(n : ℝ)) + 1 := by
      have hm : windowRadius n = (windowRadius n - 1) + 1 := by omega
      conv_lhs => rw [hm]
      unfold gaussHalfSum
      rw [sum_range_succ]
      linarith [exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg
        ((2 / √(n : ℝ)) * (((windowRadius n - 1 : ℕ) : ℝ) + 1))))]
    have hpi_pos : 0 < √π := sqrt_pos.mpr pi_pos
    have hmul := mul_le_mul_of_nonneg_left hup (by positivity : 0 ≤ (√π / 2) * exp (-2 * ηf n))
    have hexp_cancel : exp (-2 * ηf n) * exp (2 * ηf n) = 1 := by
      rw [← exp_add]; simp
    have hsimpl : ((√π / 2) * exp (-2 * ηf n)) *
        (exp (2 * ηf n) * ((2 / √(n : ℝ)) / √π) *
          (2 * gaussHalfSum (windowRadius n) (2 / √(n : ℝ)) + 2)) =
        (2 / √(n : ℝ)) * gaussHalfSum (windowRadius n) (2 / √(n : ℝ)) +
          (2 / √(n : ℝ)) := by
      have h1 : ((√π / 2) * exp (-2 * ηf n)) *
          (exp (2 * ηf n) * ((2 / √(n : ℝ)) / √π) *
            (2 * gaussHalfSum (windowRadius n) (2 / √(n : ℝ)) + 2)) =
          (exp (-2 * ηf n) * exp (2 * ηf n)) * ((√π / √π) * ((2 / √(n : ℝ)) / 2) *
            (2 * gaussHalfSum (windowRadius n) (2 / √(n : ℝ)) + 2)) := by ring
      rw [h1, hexp_cancel, div_self hpi_pos.ne']
      ring
    rw [hsimpl] at hmul
    have hh_pos : 0 < (2 : ℝ) / √(n : ℝ) := by positivity
    nlinarith
  · filter_upwards [window_binomProb_sq_bounds hp0 hp1, eventually_ge_atTop 1] with n hwb hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hσ_half : √((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
        sqrt_sq (by norm_num)]
    have hh_half : (1 : ℝ) / (√((1 / 2 : ℝ) * (1 - 1 / 2)) * √(n : ℝ)) = 2 / √(n : ℝ) := by
      rw [hσ_half]; ring
    have hpref_half : √(4 * π * (1 / 2 : ℝ) * (1 - 1 / 2) * (n : ℝ)) = √(π * (n : ℝ)) := by
      congr 1; ring
    have hlow : exp (-2 * ηf n) * ((2 / √(n : ℝ)) / √π) *
        (2 * gaussHalfSum (windowRadius n - 1) (2 / √(n : ℝ)) - 1) ≤ S n := by
      have h := hwb.1
      rwa [hh_half, hpref_half] at h
    have hpi_pos : 0 < √π := sqrt_pos.mpr pi_pos
    have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ (√π / 2) * exp (2 * ηf n))
    have hexp_cancel : exp (2 * ηf n) * exp (-2 * ηf n) = 1 := by
      rw [← exp_add]; simp
    have hsimpl : ((√π / 2) * exp (2 * ηf n)) *
        (exp (-2 * ηf n) * ((2 / √(n : ℝ)) / √π) *
          (2 * gaussHalfSum (windowRadius n - 1) (2 / √(n : ℝ)) - 1)) =
        (2 / √(n : ℝ)) * gaussHalfSum (windowRadius n - 1) (2 / √(n : ℝ)) -
          (1 / 2) * (2 / √(n : ℝ)) := by
      have h1 : ((√π / 2) * exp (2 * ηf n)) *
          (exp (-2 * ηf n) * ((2 / √(n : ℝ)) / √π) *
            (2 * gaussHalfSum (windowRadius n - 1) (2 / √(n : ℝ)) - 1)) =
          (exp (2 * ηf n) * exp (-2 * ηf n)) * ((√π / √π) * ((2 / √(n : ℝ)) / 2) *
            (2 * gaussHalfSum (windowRadius n - 1) (2 / √(n : ℝ)) - 1)) := by ring
      rw [h1, hexp_cancel, div_self hpi_pos.ne']
      ring
    rw [hsimpl] at hmul
    linarith

private theorem gaussHalfSum_tendsto {M : ℕ → ℕ} {h : ℕ → ℝ}
    (hh_pos : ∀ᶠ k in atTop, 0 < h k)
    (hh_zero : Tendsto h atTop (𝓝 0))
    (hhM_top : Tendsto (fun k ↦ h k * (M k : ℝ)) atTop atTop) :
    Tendsto (fun k ↦ h k * gaussHalfSum (M k) (h k)) atTop (𝓝 (√π / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε6 : 0 < ε / 6 := by positivity
  have hev_anch := (Metric.tendsto_atTop.mp gaussHalfSum_anchor_tendsto (ε / 6) hε6)
  obtain ⟨N_a, hN_a⟩ := hev_anch
  obtain ⟨N_r, hN_r⟩ := eventually_atTop.mp (windowRadius_tendsto.eventually_ge_atTop 4)
  obtain ⟨N_w, hN_w⟩ := eventually_atTop.mp (root8_tendsto.eventually_ge_atTop
    (⌊384 / (ε / 6)⌋₊ + 2))
  obtain ⟨N_h, hN_h⟩ := exists_nat_gt ((12 / ε) ^ 2)
  let n0 : ℕ := max (max N_a N_r) (max N_w (max N_h 1))
  have hn0_a : N_a ≤ n0 := (le_max_left _ _).trans (le_max_left _ _)
  have hn0_r : N_r ≤ n0 := (le_max_right _ _).trans (le_max_left _ _)
  have hn0_w : N_w ≤ n0 := (le_max_left _ _).trans (le_max_right _ _)
  have hn0_h : N_h ≤ n0 := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hn0_1 : 1 ≤ n0 := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hn0_pos : (0 : ℝ) < n0 := by exact_mod_cast hn0_1
  let href : ℝ := 2 / √(n0 : ℝ)
  let Mref : ℕ := windowRadius n0 - 1
  have hhref_pos : 0 < href := by dsimp [href]; positivity
  have hWR4 : 4 ≤ windowRadius n0 := hN_r n0 hn0_r
  have hMref1 : 1 ≤ Mref := by dsimp [Mref]; omega
  have hhref_lt : href < ε / 6 := by
    dsimp [href]
    rw [div_lt_iff₀ (sqrt_pos.mpr hn0_pos)]
    have hgt : (12 / ε) ^ 2 < (n0 : ℝ) :=
      hN_h.trans_le (by exact_mod_cast hn0_h)
    have h12 : 12 / ε < √(n0 : ℝ) := by
      rw [← sqrt_sq (by positivity : 0 ≤ 12 / ε)]
      exact sqrt_lt_sqrt (by positivity) hgt
    rw [div_lt_iff₀ hε] at h12
    linarith
  have hanch_dist := hN_a n0 hn0_a
  rw [Real.dist_eq] at hanch_dist
  have htail_ref : 2 * href * (24 / (href ^ 8 * (Mref : ℝ) ^ 6)) < ε / 6 := by
    let w0 := Nat.sqrt (Nat.sqrt (Nat.sqrt n0))
    have hw0_ge : ⌊384 / (ε / 6)⌋₊ + 2 ≤ w0 := hN_w n0 hn0_w
    have hw0_1 : 1 ≤ w0 := by omega
    have hw0_pos : (0 : ℝ) < w0 := by exact_mod_cast (show 0 < w0 by omega)
    have hMref_ge : (windowRadius n0 : ℝ) / 2 ≤ (Mref : ℝ) := by
      have : windowRadius n0 ≤ 2 * Mref := by dsimp [Mref]; omega
      have hR : (windowRadius n0 : ℝ) ≤ 2 * (Mref : ℝ) := by exact_mod_cast this
      linarith
    have hWR2_ge : (n0 : ℝ) * (w0 : ℝ) ^ 2 ≤ (windowRadius n0 : ℝ) ^ 2 := by
      have hlt : n0 < (Nat.sqrt n0 + 1) * (Nat.sqrt n0 + 1) := Nat.lt_succ_sqrt n0
      have hleR : (n0 : ℝ) ≤ ((Nat.sqrt n0 + 1 : ℕ) : ℝ) ^ 2 := by
        have : n0 ≤ (Nat.sqrt n0 + 1) ^ 2 := by rw [sq]; omega
        exact_mod_cast this
      unfold windowRadius
      push_cast
      calc
        (n0 : ℝ) * (w0 : ℝ) ^ 2 ≤ ((Nat.sqrt n0 : ℝ) + 1) ^ 2 * (w0 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by simpa using hleR) (sq_nonneg _)
        _ = _ := by ring
    have hMref6 : (n0 : ℝ) ^ 3 * (w0 : ℝ) ^ 6 / 64 ≤ (Mref : ℝ) ^ 6 := by
      have h2 : (windowRadius n0 : ℝ) ^ 2 / 4 ≤ (Mref : ℝ) ^ 2 := by
        have : ((windowRadius n0 : ℝ) / 2) ^ 2 ≤ (Mref : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hMref_ge 2
        linarith [show ((windowRadius n0 : ℝ) / 2) ^ 2 = (windowRadius n0 : ℝ) ^ 2 / 4 by ring]
      have h1 : (n0 : ℝ) * (w0 : ℝ) ^ 2 / 4 ≤ (Mref : ℝ) ^ 2 := by linarith
      calc
        (n0 : ℝ) ^ 3 * (w0 : ℝ) ^ 6 / 64 = ((n0 : ℝ) * (w0 : ℝ) ^ 2 / 4) ^ 3 := by ring
        _ ≤ ((Mref : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
        _ = (Mref : ℝ) ^ 6 := by ring
    have hsqrtn0_le : √(n0 : ℝ) ≤ 16 * (w0 : ℝ) ^ 4 := by
      have hlt := (root8_pow8_bounds n0).2
      have h2w : w0 + 1 ≤ 2 * w0 := by omega
      have hnat : n0 ≤ 256 * w0 ^ 8 :=
        hlt.le.trans ((Nat.pow_le_pow_left h2w 8).trans_eq (by ring))
      have hR : (n0 : ℝ) ≤ (16 * (w0 : ℝ) ^ 4) ^ 2 := by
        calc
          (n0 : ℝ) ≤ 256 * (w0 : ℝ) ^ 8 := by exact_mod_cast hnat
          _ = (16 * (w0 : ℝ) ^ 4) ^ 2 := by ring
      exact (sqrt_le_sqrt hR).trans_eq (sqrt_sq (by positivity))
    have hden7 : (w0 : ℝ) ^ 2 / 8 ≤ href ^ 7 * (Mref : ℝ) ^ 6 := by
      have hhref7 : href ^ 7 = 128 / ((n0 : ℝ) ^ 3 * √(n0 : ℝ)) := by
        dsimp [href]
        rw [div_pow, show (2 : ℝ) ^ 7 = 128 by norm_num]
        congr 1
        have hsq : √(n0 : ℝ) ^ 2 = (n0 : ℝ) := sq_sqrt hn0_pos.le
        calc
          √(n0 : ℝ) ^ 7 = (√(n0 : ℝ) ^ 2) ^ 3 * √(n0 : ℝ) := by ring
          _ = (n0 : ℝ) ^ 3 * √(n0 : ℝ) := by rw [hsq]
      calc
        (w0 : ℝ) ^ 2 / 8 = 2 * (w0 : ℝ) ^ 6 / (16 * (w0 : ℝ) ^ 4) := by
            field_simp [hw0_pos.ne']; ring
        _ ≤ 2 * (w0 : ℝ) ^ 6 / √(n0 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (sqrt_pos.mpr hn0_pos) hsqrtn0_le
        _ = (128 / ((n0 : ℝ) ^ 3 * √(n0 : ℝ))) * ((n0 : ℝ) ^ 3 * (w0 : ℝ) ^ 6 / 64) := by
            field_simp [hn0_pos.ne', (sqrt_pos.mpr hn0_pos).ne']; ring
        _ ≤ href ^ 7 * (Mref : ℝ) ^ 6 := by
            rw [← hhref7]
            exact mul_le_mul_of_nonneg_left hMref6 (by positivity)
    have h48_le : 2 * href * (24 / (href ^ 8 * (Mref : ℝ) ^ 6)) ≤ 384 / (w0 : ℝ) ^ 2 := by
      have hrew : 2 * href * (24 / (href ^ 8 * (Mref : ℝ) ^ 6)) =
          48 / (href ^ 7 * (Mref : ℝ) ^ 6) := by
        field_simp [hhref_pos.ne', (show (Mref : ℝ) ≠ 0 by exact_mod_cast (by omega : Mref ≠ 0))]
        ring
      rw [hrew, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hw0_pos)]
      linarith
    have hw0_gt : 384 / (ε / 6) < (w0 : ℝ) ^ 2 := by
      have hfl := Nat.lt_floor_add_one (384 / (ε / 6))
      have hwR : ((⌊384 / (ε / 6)⌋₊ : ℝ) + 2) ≤ (w0 : ℝ) := by exact_mod_cast hw0_ge
      have hw1R : (1 : ℝ) ≤ w0 := by exact_mod_cast hw0_1
      nlinarith
    have hlt_eps : 384 / (w0 : ℝ) ^ 2 < ε / 6 := by
      rw [div_lt_iff₀ (sq_pos_of_pos hw0_pos)]
      rw [div_lt_iff₀ hε6] at hw0_gt
      linarith
    exact h48_le.trans_lt hlt_eps
  let Gref : ℝ := gaussHalfSum Mref href
  have hGref_nonneg : 0 ≤ Gref := gaussHalfSum_nonneg Mref href
  let δ_cap : ℝ := min href (min (ε / 6) ((ε / 6) / (Gref + 1)))
  have hδ_pos : 0 < δ_cap := lt_min hhref_pos (lt_min hε6 (by positivity))
  have hev_hsmall : ∀ᶠ k in atTop, |h k - 0| < δ_cap :=
    (Metric.tendsto_nhds.mp hh_zero) δ_cap hδ_pos
  have hev_hM : ∀ᶠ k in atTop, href * (Mref : ℝ) ≤ h k * (M k : ℝ) :=
    hhM_top.eventually_ge_atTop (href * (Mref : ℝ))
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp (hh_pos.and (hev_hsmall.and hev_hM))
  refine ⟨K0, fun k hk ↦ ?_⟩
  rcases hK0 k hk with ⟨hhk_pos, hhk_small, hhk_M⟩
  rw [sub_zero, abs_of_pos hhk_pos] at hhk_small
  have hhk_lt_href : h k < href := hhk_small.trans_le (min_le_left _ _)
  have hhk_lt_eps : h k < ε / 6 :=
    hhk_small.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hhk_Gref : h k * Gref < ε / 6 := by
    have h1 : h k < (ε / 6) / (Gref + 1) :=
      hhk_small.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith
  let Nk : ℕ := ⌊href / h k⌋₊
  have hNk_le : (Nk : ℝ) * h k ≤ href :=
    (le_div_iff₀ hhk_pos).mp (Nat.floor_le (by positivity : 0 ≤ href / h k))
  have hhref_lt_Nk1 : href < ((Nk : ℝ) + 1) * h k :=
    (div_lt_iff₀ hhk_pos).mp (Nat.lt_floor_add_one (href / h k))
  have hMref_Nk_le : Mref * Nk ≤ M k := by
    have hmulR : ((Mref * Nk : ℕ) : ℝ) * h k ≤ (M k : ℝ) * h k := by
      push_cast
      calc
        (Mref : ℝ) * (Nk : ℝ) * h k = (Mref : ℝ) * ((Nk : ℝ) * h k) := by ring
        _ ≤ (Mref : ℝ) * href := mul_le_mul_of_nonneg_left hNk_le (Nat.cast_nonneg _)
        _ = href * (Mref : ℝ) := mul_comm _ _
        _ ≤ h k * (M k : ℝ) := hhk_M
        _ = (M k : ℝ) * h k := mul_comm _ _
    have hleR : ((Mref * Nk : ℕ) : ℝ) ≤ (M k : ℝ) := le_of_mul_le_mul_right hmulR hhk_pos
    exact_mod_cast hleR
  have hlow_k : href * Gref - ε / 6 < h k * gaussHalfSum (M k) (h k) := by
    have h1 : gaussHalfSum (Mref * Nk) (h k) ≤ gaussHalfSum (M k) (h k) :=
      gaussHalfSum_mono_M hMref_Nk_le (h k)
    have h2 : (Nk : ℝ) * gaussHalfSum Mref ((Nk : ℝ) * h k) ≤
        gaussHalfSum (Mref * Nk) (h k) :=
      gaussHalfSum_block_lower hhk_pos.le Nk Mref
    have h3 : Gref ≤ gaussHalfSum Mref ((Nk : ℝ) * h k) :=
      gaussHalfSum_anti_h Mref (by positivity) hNk_le
    have h4 : (href - h k) * Gref ≤ ((Nk : ℝ) * h k) * Gref :=
      mul_le_mul_of_nonneg_right (by linarith) hGref_nonneg
    calc
      href * Gref - ε / 6 < href * Gref - h k * Gref := by linarith
      _ = (href - h k) * Gref := by ring
      _ ≤ ((Nk : ℝ) * h k) * Gref := h4
      _ ≤ ((Nk : ℝ) * h k) * gaussHalfSum Mref ((Nk : ℝ) * h k) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = h k * ((Nk : ℝ) * gaussHalfSum Mref ((Nk : ℝ) * h k)) := by ring
      _ ≤ h k * gaussHalfSum (M k) (h k) :=
          mul_le_mul_of_nonneg_left (h2.trans h1) hhk_pos.le
  let N' : ℕ := Nk + 1
  let Q : ℕ := max (M k) Mref
  have hMk_le_QN : M k ≤ (Q + 1) * N' := by
    have h1 : M k ≤ Q := le_max_left _ _
    have h2 : 1 ≤ N' := by dsimp [N']; omega
    nlinarith
  have hMref_le_Q : Mref ≤ Q := le_max_right _ _
  have hup_k : h k * gaussHalfSum (M k) (h k) < href * Gref + 4 * (ε / 6) := by
    have h1 : gaussHalfSum (M k) (h k) ≤ gaussHalfSum ((Q + 1) * N') (h k) :=
      gaussHalfSum_mono_M hMk_le_QN (h k)
    have h2 : gaussHalfSum ((Q + 1) * N') (h k) ≤
        (N' : ℝ) + (N' : ℝ) * gaussHalfSum Q ((N' : ℝ) * h k) :=
      gaussHalfSum_block_upper hhk_pos.le N' Q
    have hN'_hk_gt : href < (N' : ℝ) * h k := by
      dsimp [N']; push_cast; exact hhref_lt_Nk1
    have hN'_hk_le : (N' : ℝ) * h k ≤ href + h k := by
      dsimp [N']; push_cast; linarith
    have h3 : gaussHalfSum Q ((N' : ℝ) * h k) ≤ gaussHalfSum Q href :=
      gaussHalfSum_anti_h Q hhref_pos.le hN'_hk_gt.le
    have h4 : gaussHalfSum Q href ≤ Gref + 24 / (href ^ 8 * (Mref : ℝ) ^ 6) := by
      have ht := gaussHalfSum_tail_le hhref_pos hMref1 hMref_le_Q
      dsimp [Gref]; linarith
    have hN'_2href : (N' : ℝ) * h k ≤ 2 * href := by linarith
    calc
      h k * gaussHalfSum (M k) (h k)
        ≤ h k * ((N' : ℝ) + (N' : ℝ) * gaussHalfSum Q ((N' : ℝ) * h k)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hhk_pos.le
      _ = ((N' : ℝ) * h k) + ((N' : ℝ) * h k) * gaussHalfSum Q ((N' : ℝ) * h k) := by ring
      _ ≤ (href + h k) + ((N' : ℝ) * h k) * (Gref + 24 / (href ^ 8 * (Mref : ℝ) ^ 6)) := by
          apply add_le_add hN'_hk_le
          exact mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
      _ = href + h k + ((N' : ℝ) * h k) * Gref +
            ((N' : ℝ) * h k) * (24 / (href ^ 8 * (Mref : ℝ) ^ 6)) := by ring
      _ ≤ href + h k + (href + h k) * Gref +
            (2 * href) * (24 / (href ^ 8 * (Mref : ℝ) ^ 6)) := by
          gcongr
      _ = href * Gref + href + h k + h k * Gref +
            2 * href * (24 / (href ^ 8 * (Mref : ℝ) ^ 6)) := by ring
      _ < href * Gref + ε / 6 + ε / 6 + ε / 6 + ε / 6 := by linarith
      _ = href * Gref + 4 * (ε / 6) := by ring
  rw [Real.dist_eq, abs_lt]
  rw [abs_lt] at hanch_dist
  dsimp [href, Mref, Gref] at hanch_dist hlow_k hup_k
  constructor <;> linarith

/-- 1D Binomial Local-CLT collision asymptotic on the central window `|t - p n| ≤ windowRadius n`. -/
theorem sum_binomProb_sq_window_tendsto {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ ↦
      √(4 * π * p * (1 - p) * (n : ℝ)) *
        ∑ t ∈ (range (n + 1)).filter
            (fun (t : ℕ) ↦ |(t : ℝ) - p * n| ≤ (windowRadius n : ℝ)),
          binomProb p n t ^ 2) atTop (𝓝 1) := by
  let σ : ℝ := √(p * (1 - p))
  have h1p : 0 < 1 - p := by linarith
  have hσ_pos : 0 < σ := sqrt_pos.mpr (mul_pos hp0 h1p)
  let hf (n : ℕ) : ℝ := 1 / (σ * √(n : ℝ))
  let ηf (n : ℕ) : ℝ :=
    (1 + 2 * (windowRadius n : ℝ)) / (min p (1 - p) * (n : ℝ)) +
      22 * (windowRadius n : ℝ) ^ 3 / (min p (1 - p) ^ 3 * (n : ℝ) ^ 2)
  have hsqrtn : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt (max b 0 ^ 2)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
    calc
      b ≤ max b 0 := le_max_left b 0
      _ = √(max b 0 ^ 2) := (sqrt_sq (le_max_right b 0)).symm
      _ ≤ √(n : ℝ) := sqrt_le_sqrt (hN.le.trans hnN)
  have hhf_pos : ∀ᶠ n : ℕ in atTop, 0 < hf n := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    dsimp [hf]; positivity
  have hhf_zero : Tendsto hf atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ ↦ σ * √(n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hσ_pos hsqrtn
    exact (tendsto_inv_atTop_zero.comp hden).congr (fun n ↦ by simp [hf, one_div])
  have hhf_M1_top : Tendsto (fun n : ℕ ↦ hf n * ((windowRadius n - 1 : ℕ) : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp (root8_tendsto.eventually_ge_atTop
      (⌊2 * σ * max b 0⌋₊ + 1))
    obtain ⟨N1, hN1⟩ := eventually_atTop.mp (windowRadius_tendsto.eventually_ge_atTop 2)
    refine ⟨max (max N0 N1) 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hWR2 : 2 ≤ windowRadius n := hN1 n ((le_max_right _ _).trans (le_of_max_le_left hn))
    let w := Nat.sqrt (Nat.sqrt (Nat.sqrt n))
    have hw_ge : ⌊2 * σ * max b 0⌋₊ + 1 ≤ w :=
      hN0 n ((le_max_left _ _).trans (le_of_max_le_left hn))
    have hWR_ge : √(n : ℝ) * (w : ℝ) ≤ (windowRadius n : ℝ) := by
      have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
      have hleR : (n : ℝ) ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2 := by
        have : n ≤ (Nat.sqrt n + 1) ^ 2 := by rw [sq]; omega
        exact_mod_cast this
      have hsq : √(n : ℝ) ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) :=
        (sqrt_le_sqrt hleR).trans_eq (sqrt_sq (by positivity))
      unfold windowRadius
      push_cast at hsq ⊢
      exact mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg w)
    have hM1_ge : (windowRadius n : ℝ) / 2 ≤ ((windowRadius n - 1 : ℕ) : ℝ) := by
      have : windowRadius n ≤ 2 * (windowRadius n - 1) := by omega
      have hR : (windowRadius n : ℝ) ≤ 2 * ((windowRadius n - 1 : ℕ) : ℝ) := by
        exact_mod_cast this
      linarith
    have hw_gt : 2 * σ * max b 0 ≤ (w : ℝ) := by
      have hfl := (Nat.lt_floor_add_one (2 * σ * max b 0)).le
      have hwR : ((⌊2 * σ * max b 0⌋₊ : ℝ) + 1) ≤ (w : ℝ) := by exact_mod_cast hw_ge
      linarith
    dsimp [hf]
    calc
      b ≤ max b 0 := le_max_left b 0
      _ = (2 * σ * max b 0) / (2 * σ) := by field_simp [hσ_pos.ne']
      _ ≤ (w : ℝ) / (2 * σ) := div_le_div_of_nonneg_right hw_gt (by positivity)
      _ = (1 / (σ * √(n : ℝ))) * ((√(n : ℝ) * (w : ℝ)) / 2) := by
          field_simp [hσ_pos.ne', (sqrt_pos.mpr hn_pos).ne']
      _ ≤ (1 / (σ * √(n : ℝ))) * ((windowRadius n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (1 / (σ * √(n : ℝ))) * ((windowRadius n - 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hM1_ge (by positivity)
  have hhf_M_top : Tendsto (fun n : ℕ ↦ hf n * (windowRadius n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hhf_M1_top
    filter_upwards [hhf_pos] with n hhn
    apply mul_le_mul_of_nonneg_left _ hhn.le
    exact_mod_cast (Nat.sub_le (windowRadius n) 1)
  have hg1 := gaussHalfSum_tendsto hhf_pos hhf_zero hhf_M1_top
  have hg2 := gaussHalfSum_tendsto hhf_pos hhf_zero hhf_M_top
  have heta0 : Tendsto ηf atTop (𝓝 0) := eta_tendsto_zero hp0 hp1
  have hexp_neg : Tendsto (fun n : ℕ ↦ exp (-2 * ηf n)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ -2 * ηf n) atTop (𝓝 0) := by
      simpa only [mul_zero] using heta0.const_mul (-2)
    have h := (Real.continuous_exp.tendsto 0).comp h0
    rwa [exp_zero] at h
  have hexp_pos : Tendsto (fun n : ℕ ↦ exp (2 * ηf n)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 2 * ηf n) atTop (𝓝 0) := by
      simpa only [mul_zero] using heta0.const_mul 2
    have h := (Real.continuous_exp.tendsto 0).comp h0
    rwa [exp_zero] at h
  have hpi_ne : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hlow_lim : Tendsto (fun n : ℕ ↦
      exp (-2 * ηf n) * (hf n / √π) * (2 * gaussHalfSum (windowRadius n - 1) (hf n) - 1))
      atTop (𝓝 1) := by
    have hrew : ∀ n,
        exp (-2 * ηf n) * (hf n / √π) * (2 * gaussHalfSum (windowRadius n - 1) (hf n) - 1) =
          exp (-2 * ηf n) * ((2 / √π) * (hf n * gaussHalfSum (windowRadius n - 1) (hf n)) -
            hf n / √π) := fun n ↦ by ring
    simp_rw [hrew]
    have hinner := (hg1.const_mul (2 / √π)).sub (hhf_zero.div_const √π)
    have hlim : 1 * ((2 / √π) * (√π / 2) - 0 / √π) = (1 : ℝ) := by
      field_simp [hpi_ne]
      ring
    rw [← hlim]
    exact hexp_neg.mul hinner
  have hup_lim : Tendsto (fun n : ℕ ↦
      exp (2 * ηf n) * (hf n / √π) * (2 * gaussHalfSum (windowRadius n) (hf n) + 2))
      atTop (𝓝 1) := by
    have hrew : ∀ n,
        exp (2 * ηf n) * (hf n / √π) * (2 * gaussHalfSum (windowRadius n) (hf n) + 2) =
          exp (2 * ηf n) * ((2 / √π) * (hf n * gaussHalfSum (windowRadius n) (hf n)) +
            2 * (hf n / √π)) := fun n ↦ by ring
    simp_rw [hrew]
    have hinner := (hg2.const_mul (2 / √π)).add ((hhf_zero.div_const √π).const_mul 2)
    have hlim : 1 * ((2 / √π) * (√π / 2) + 2 * (0 / √π)) = (1 : ℝ) := by
      field_simp [hpi_ne]
      ring
    rw [← hlim]
    exact hexp_pos.mul hinner
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · filter_upwards [window_binomProb_sq_bounds hp0 hp1] with n hwb
    exact hwb.1
  · filter_upwards [window_binomProb_sq_bounds hp0 hp1] with n hwb
    exact hwb.2

private theorem choose_mul_succ_real (m t : ℕ) :
    ((m + 1).choose (t + 1) : ℝ) * ((t : ℝ) + 1) = ((m : ℝ) + 1) * (m.choose t : ℝ) := by
  by_cases htm : t ≤ m
  · have h1 := (Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ htm)).symm
    have h2 := (Nat.choose_mul_factorial_mul_factorial htm).symm
    rw [Nat.succ_sub_succ_eq_sub] at h1
    have hmul : ((m + 1).choose (t + 1) * (t + 1)) * (t.factorial * (m - t).factorial) =
        ((m + 1) * m.choose t) * (t.factorial * (m - t).factorial) := by
      calc
        ((m + 1).choose (t + 1) * (t + 1)) * (t.factorial * (m - t).factorial)
          = (m + 1).choose (t + 1) * ((t + 1) * t.factorial) * (m - t).factorial := by ring
        _ = (m + 1).choose (t + 1) * (t + 1).factorial * (m - t).factorial := by
            rw [Nat.factorial_succ]
        _ = (m + 1).factorial := h1.symm
        _ = (m + 1) * m.factorial := Nat.factorial_succ m
        _ = (m + 1) * (m.choose t * t.factorial * (m - t).factorial) := by rw [h2]
        _ = ((m + 1) * m.choose t) * (t.factorial * (m - t).factorial) := by ring
    have hpos : 0 < t.factorial * (m - t).factorial :=
      Nat.mul_pos (Nat.factorial_pos t) (Nat.factorial_pos (m - t))
    have hnat := Nat.mul_right_cancel hpos hmul
    exact_mod_cast hnat
  · push Not at htm
    rw [Nat.choose_eq_zero_of_lt htm, Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ htm)]
    simp

private theorem binomProb_mean (p : ℝ) (n : ℕ) :
    ∑ t ∈ range (n + 1), (t : ℝ) * binomProb p n t = p * (n : ℝ) := by
  cases n with
  | zero => simp [binomProb]
  | succ m =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm (t : ℕ) (_ : t ∈ range (m + 1)) :
        ((t + 1 : ℕ) : ℝ) * binomProb p (m + 1) (t + 1) =
          p * ((m : ℝ) + 1) * binomProb p m t := by
      unfold binomProb
      rw [Nat.succ_sub_succ_eq_sub, pow_succ', Nat.cast_add, Nat.cast_one]
      have hc := choose_mul_succ_real m t
      linear_combination hc * (p * p ^ t * (1 - p) ^ (m - t))
    rw [sum_congr rfl hterm, ← mul_sum, binomProb_sum]
    push_cast
    ring

private theorem binomProb_fact2 (p : ℝ) (n : ℕ) :
    ∑ t ∈ range (n + 1), (t : ℝ) * ((t : ℝ) - 1) * binomProb p n t =
      p ^ 2 * (n : ℝ) * ((n : ℝ) - 1) := by
  rcases n with _ | _ | m
  · simp [binomProb]
  · simp [sum_range_succ, binomProb]
  · rw [sum_range_succ', sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.zero_add, Nat.cast_one,
      sub_self, mul_zero]
    have hterm (t : ℕ) (_ : t ∈ range (m + 1)) :
        ((t + 1 + 1 : ℕ) : ℝ) * (((t + 1 + 1 : ℕ) : ℝ) - 1) *
            binomProb p (m + 1 + 1) (t + 1 + 1) =
          p ^ 2 * (((m : ℝ) + 2) * ((m : ℝ) + 1)) * binomProb p m t := by
      unfold binomProb
      rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub, pow_succ', pow_succ']
      have hc1 := choose_mul_succ_real (m + 1) (t + 1)
      have hc2 := choose_mul_succ_real m t
      push_cast at hc1 hc2 ⊢
      have hcomb : ((m + 1 + 1).choose (t + 1 + 1) : ℝ) * ((t : ℝ) + 1 + 1) * ((t : ℝ) + 1) =
          ((m : ℝ) + 1 + 1) * ((m : ℝ) + 1) * (m.choose t : ℝ) := by
        calc
          ((m + 1 + 1).choose (t + 1 + 1) : ℝ) * ((t : ℝ) + 1 + 1) * ((t : ℝ) + 1)
            = (((m : ℝ) + 1 + 1) * ((m + 1).choose (t + 1) : ℝ)) * ((t : ℝ) + 1) := by rw [hc1]
          _ = ((m : ℝ) + 1 + 1) * (((m + 1).choose (t + 1) : ℝ) * ((t : ℝ) + 1)) := by ring
          _ = ((m : ℝ) + 1 + 1) * (((m : ℝ) + 1) * (m.choose t : ℝ)) := by rw [hc2]
          _ = _ := by ring
      linear_combination hcomb * (p * (p * p ^ t) * (1 - p) ^ (m - t))
    rw [sum_congr rfl hterm, ← mul_sum, binomProb_sum]
    push_cast
    ring

private theorem binomProb_variance (p : ℝ) (n : ℕ) :
    ∑ t ∈ range (n + 1), ((t : ℝ) - p * (n : ℝ)) ^ 2 * binomProb p n t =
      p * (1 - p) * (n : ℝ) := by
  have hterm (t : ℕ) :
      ((t : ℝ) - p * (n : ℝ)) ^ 2 * binomProb p n t =
        (t : ℝ) * ((t : ℝ) - 1) * binomProb p n t +
          (1 - 2 * p * (n : ℝ)) * ((t : ℝ) * binomProb p n t) +
          (p * (n : ℝ)) ^ 2 * binomProb p n t := by ring
  simp_rw [hterm]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    binomProb_fact2, binomProb_mean, binomProb_sum]
  ring

private theorem negMulLog_nonneg_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ negMulLog x := by
  rcases hx0.eq_or_lt with rfl | hpos
  · simp [negMulLog]
  · unfold negMulLog
    have hl : log x ≤ 0 := log_nonpos hpos.le hx1
    nlinarith

/-- 1D Binomial Shannon-entropy asymptotic lower bound. -/
theorem binom_entropy_asymptotic_lower {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      log (2 * π * p * (1 - p) * (n : ℝ)) / 2 + 1 / 2 - ε ≤
        ∑ t ∈ range (n + 1), negMulLog (binomProb p n t) := by
  let c := min p (1 - p)
  have h1p : 0 < 1 - p := by linarith
  have hc_pos : 0 < c := lt_min hp0 h1p
  let ηf (n : ℕ) : ℝ :=
    (1 + 2 * (windowRadius n : ℝ)) / (min p (1 - p) * (n : ℝ)) +
      22 * (windowRadius n : ℝ) ^ 3 / (min p (1 - p) ^ 3 * (n : ℝ) ^ 2)
  have heta_ev : ∀ᶠ n : ℕ in atTop, |ηf n - 0| < ε / 3 :=
    (Metric.tendsto_nhds.mp (eta_tendsto_zero hp0 hp1)) (ε / 3) (by positivity)
  have hexp1_ev : ∀ᶠ n : ℕ in atTop,
      |(n : ℝ) ^ 1 * exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ)))) - 0| <
        min ((ε / 3) / (4 * π)) ((p * (1 - p)) * (ε / 3)) :=
    (Metric.tendsto_nhds.mp (pow_mul_exp_windowRadius_tendsto_zero 1)) _
      (lt_min (by positivity) (by positivity))
  have hev_div : ∀ᶠ n : ℕ in atTop, (windowRadius n : ℝ) / (n : ℝ) < c / 2 :=
    windowRadius_div_tendsto_zero.eventually (gt_mem_nhds (by positivity : 0 < c / 2))
  obtain ⟨N_cn, hN_cn⟩ := exists_nat_gt (max (2 / c) (1 / (2 * π * p * (1 - p))))
  filter_upwards [heta_ev, hexp1_ev, hev_div, eventually_ge_atTop (max N_cn 1)]
    with n heta hexp1 hdiv hn_ge
  have hn1 : 1 ≤ n := le_of_max_le_right hn_ge
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnN : (N_cn : ℝ) ≤ n := by exact_mod_cast (le_of_max_le_left hn_ge)
  have hcn : 2 ≤ c * (n : ℝ) := by
    have hgt : 2 / c < (n : ℝ) := ((le_max_left _ _).trans_lt hN_cn).trans_le hnN
    rw [div_lt_iff₀ hc_pos] at hgt; linarith
  have hpref_ge1 : 1 ≤ 2 * π * p * (1 - p) * (n : ℝ) := by
    have hgt : 1 / (2 * π * p * (1 - p)) < (n : ℝ) :=
      ((le_max_right _ _).trans_lt hN_cn).trans_le hnN
    rw [div_lt_iff₀ (by positivity)] at hgt; linarith
  have hRn : (windowRadius n : ℝ) ≤ c * (n : ℝ) / 2 := by
    rw [div_lt_iff₀ hn_pos] at hdiv; linarith
  have hR2n : (windowRadius n : ℝ) ≤ 2 * (n : ℝ) := by
    have hc1 : c ≤ 1 := (min_le_left p (1 - p)).trans hp1.le
    nlinarith
  let W := (range (n + 1)).filter (fun (t : ℕ) ↦ |(t : ℝ) - p * n| ≤ (windowRadius n : ℝ))
  let T := (range (n + 1)).filter (fun (t : ℕ) ↦ (windowRadius n : ℝ) < |(t : ℝ) - p * n|)
  have hWT_prob : (∑ t ∈ W, binomProb p n t) + (∑ t ∈ T, binomProb p n t) = 1 := by
    have hsp := sum_filter_add_sum_filter_not (range (n + 1))
      (fun (t : ℕ) ↦ |(t : ℝ) - p * n| ≤ (windowRadius n : ℝ)) (binomProb p n)
    have hnot : (range (n + 1)).filter
        (fun (t : ℕ) ↦ ¬ |(t : ℝ) - p * n| ≤ (windowRadius n : ℝ)) = T := by
      ext t; simp only [T, mem_filter, not_le]
    rw [hnot, binomProb_sum] at hsp
    exact hsp
  have hWT_var : (∑ t ∈ W, ((t : ℝ) - p * n) ^ 2 * binomProb p n t) +
      (∑ t ∈ T, ((t : ℝ) - p * n) ^ 2 * binomProb p n t) = p * (1 - p) * (n : ℝ) := by
    have hsp := sum_filter_add_sum_filter_not (range (n + 1))
      (fun (t : ℕ) ↦ |(t : ℝ) - p * n| ≤ (windowRadius n : ℝ))
      (fun t ↦ ((t : ℝ) - p * n) ^ 2 * binomProb p n t)
    have hnot : (range (n + 1)).filter
        (fun (t : ℕ) ↦ ¬ |(t : ℝ) - p * n| ≤ (windowRadius n : ℝ)) = T := by
      ext t; simp only [T, mem_filter, not_le]
    rw [hnot, binomProb_variance] at hsp
    exact hsp
  have hT_prob : (∑ t ∈ T, binomProb p n t) ≤
      2 * exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ)))) :=
    binomProb_tail_le hp0.le hp1.le hn1 (Nat.cast_nonneg _) hR2n
  have hT_var : (∑ t ∈ T, ((t : ℝ) - p * n) ^ 2 * binomProb p n t) ≤
      2 * (n : ℝ) ^ 2 * exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ)))) := by
    have hle : (∑ t ∈ T, ((t : ℝ) - p * n) ^ 2 * binomProb p n t) ≤
        (n : ℝ) ^ 2 * (∑ t ∈ T, binomProb p n t) := by
      rw [mul_sum]
      apply sum_le_sum
      intro t ht
      have htle : (t : ℝ) ≤ n := by
        exact_mod_cast (mem_range_succ_iff.mp (mem_filter.mp ht).1)
      have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      have hsq_le : ((t : ℝ) - p * (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
        have habs : |(t : ℝ) - p * (n : ℝ)| ≤ (n : ℝ) := by
          rw [abs_le]
          constructor <;> nlinarith
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      exact mul_le_mul_of_nonneg_right hsq_le (binomProb_nonneg hp0.le hp1.le n t)
    calc
      (∑ t ∈ T, ((t : ℝ) - p * n) ^ 2 * binomProb p n t)
        ≤ (n : ℝ) ^ 2 * (2 * exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ))))) :=
          hle.trans (mul_le_mul_of_nonneg_left hT_prob (sq_nonneg _))
      _ = 2 * (n : ℝ) ^ 2 * exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ)))) := by ring
  have hsub_ent :
      (∑ t ∈ W, negMulLog (binomProb p n t)) ≤
        ∑ t ∈ range (n + 1), negMulLog (binomProb p n t) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t ht _ ↦
      negMulLog_nonneg_of_mem_Icc (binomProb_nonneg hp0.le hp1.le n t)
        (binomProb_le_one hp0.le hp1.le ht))
  have hpt_ent (t : ℕ) (ht : t ∈ W) :
      binomProb p n t *
          (log (2 * π * p * (1 - p) * (n : ℝ)) / 2 - ηf n) +
        ((t : ℝ) - p * n) ^ 2 * binomProb p n t / (2 * p * (1 - p) * (n : ℝ)) ≤
        negMulLog (binomProb p n t) := by
    simp only [W, mem_filter, mem_range_succ_iff] at ht
    obtain ⟨hbp_pos, hlog⟩ := binomProb_central_log hp0 hp1 (Nat.cast_nonneg _)
      hcn hRn ht.1 ht.2
    have hup := (abs_le.mp hlog).2
    have hneg_log : log (2 * π * p * (1 - p) * (n : ℝ)) / 2 - ηf n +
        ((t : ℝ) - p * n) ^ 2 / (2 * p * (1 - p) * (n : ℝ)) ≤
        -log (binomProb p n t) := by
      dsimp [ηf]
      linarith
    have hm := mul_le_mul_of_nonneg_left hneg_log hbp_pos.le
    unfold negMulLog
    linarith [show binomProb p n t *
        (log (2 * π * p * (1 - p) * (n : ℝ)) / 2 - ηf n +
          ((t : ℝ) - p * n) ^ 2 / (2 * p * (1 - p) * (n : ℝ))) =
      binomProb p n t * (log (2 * π * p * (1 - p) * (n : ℝ)) / 2 - ηf n) +
        ((t : ℝ) - p * n) ^ 2 * binomProb p n t / (2 * p * (1 - p) * (n : ℝ)) by ring]
  have hW_ent := sum_le_sum hpt_ent
  rw [sum_add_distrib, ← sum_mul, ← sum_div] at hW_ent
  rw [sub_zero, abs_of_nonneg (by dsimp [ηf]; positivity)] at heta
  rw [sub_zero, abs_of_nonneg (by positivity)] at hexp1
  have hexp_part1 : (n : ℝ) * exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ)))) <
      (ε / 3) / (4 * π) := by
    simpa using hexp1.trans_le (min_le_left _ _)
  have hexp_part2 : (n : ℝ) * exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ)))) <
      p * (1 - p) * (ε / 3) := by
    simpa using hexp1.trans_le (min_le_right _ _)
  have hlog_pref_nonneg : 0 ≤ log (2 * π * p * (1 - p) * (n : ℝ)) := log_nonneg hpref_ge1
  have hlog_pref_le : log (2 * π * p * (1 - p) * (n : ℝ)) ≤ 2 * π * (n : ℝ) := by
    have h1 := log_le_self (by positivity : 0 ≤ 2 * π * p * (1 - p) * (n : ℝ))
    have hp1p : p * (1 - p) ≤ 1 := by nlinarith
    calc
      log (2 * π * p * (1 - p) * (n : ℝ)) ≤ 2 * π * p * (1 - p) * (n : ℝ) := h1
      _ = (2 * π * (n : ℝ)) * (p * (1 - p)) := by ring
      _ ≤ (2 * π * (n : ℝ)) * 1 := mul_le_mul_of_nonneg_left hp1p (by positivity)
      _ = 2 * π * (n : ℝ) := mul_one _
  have hterm1 :
      log (2 * π * p * (1 - p) * (n : ℝ)) / 2 - 2 * (ε / 3) ≤
        (∑ t ∈ W, binomProb p n t) *
          (log (2 * π * p * (1 - p) * (n : ℝ)) / 2 - ηf n) := by
    have hW_ge : 1 - 2 * exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ)))) ≤
        ∑ t ∈ W, binomProb p n t := by linarith
    have hW_le1 : (∑ t ∈ W, binomProb p n t) ≤ 1 := by
      have : 0 ≤ ∑ t ∈ T, binomProb p n t :=
        sum_nonneg (fun t _ ↦ binomProb_nonneg hp0.le hp1.le n t)
      linarith
    have hW_nonneg : 0 ≤ ∑ t ∈ W, binomProb p n t :=
      sum_nonneg (fun t _ ↦ binomProb_nonneg hp0.le hp1.le n t)
    have hloss1 : (log (2 * π * p * (1 - p) * (n : ℝ)) / 2) *
        (2 * exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ))))) < ε / 3 := by
      calc
        (log (2 * π * p * (1 - p) * (n : ℝ)) / 2) *
            (2 * exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ)))))
          = log (2 * π * p * (1 - p) * (n : ℝ)) *
              exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ)))) := by ring
        _ ≤ (2 * π * (n : ℝ)) *
              exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ)))) :=
            mul_le_mul_of_nonneg_right hlog_pref_le (exp_pos _).le
        _ < 2 * π * ((ε / 3) / (4 * π)) := by
            rw [mul_assoc]
            exact mul_lt_mul_of_pos_left hexp_part1 (by positivity)
        _ = ε / 6 := by field_simp [pi_pos.ne']; ring
        _ < ε / 3 := by linarith
    have hloss2 : (∑ t ∈ W, binomProb p n t) * ηf n ≤ ε / 3 := by
      have : ηf n ≥ 0 := by dsimp [ηf]; positivity
      nlinarith
    have hprod1 : (1 - 2 * exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ))))) *
        (log (2 * π * p * (1 - p) * (n : ℝ)) / 2) ≤
        (∑ t ∈ W, binomProb p n t) * (log (2 * π * p * (1 - p) * (n : ℝ)) / 2) :=
      mul_le_mul_of_nonneg_right hW_ge (by positivity)
    linarith
  have hterm2 :
      1 / 2 - ε / 3 ≤
        (∑ t ∈ W, ((t : ℝ) - p * n) ^ 2 * binomProb p n t) /
          (2 * p * (1 - p) * (n : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hW_var_ge : p * (1 - p) * (n : ℝ) -
        2 * (n : ℝ) ^ 2 * exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ)))) ≤
        ∑ t ∈ W, ((t : ℝ) - p * n) ^ 2 * binomProb p n t := by linarith
    have htail_small : 2 * (n : ℝ) ^ 2 *
        exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ)))) ≤
        (ε / 3) * (2 * p * (1 - p) * (n : ℝ)) := by
      calc
        2 * (n : ℝ) ^ 2 * exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ))))
          = (2 * (n : ℝ)) * ((n : ℝ) * exp (-((windowRadius n : ℝ) ^ 2 / (4 * (n : ℝ))))) := by
              ring
        _ ≤ (2 * (n : ℝ)) * (p * (1 - p) * (ε / 3)) :=
            mul_le_mul_of_nonneg_left hexp_part2.le (by positivity)
        _ = (ε / 3) * (2 * p * (1 - p) * (n : ℝ)) := by ring
    linarith
  linarith

end TruthMines.CompositionVandermonde
