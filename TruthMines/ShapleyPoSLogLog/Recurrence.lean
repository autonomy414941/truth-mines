import TruthMines.ShapleyPoSLogLog.Harmonic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Squared-Threshold Recurrence for `O(log log n)` Social Cost

Closes the squared-threshold band recurrence: given `C ≥ 1`, `K ≥ 1`, and a family of
edges with nonnegative costs `cost e` and loads `load e ≤ n` satisfying the band inequality
for every threshold `1 ≤ G ≤ n`, deduces `∑_{1 ≤ load e} cost e ≤ C' * log (log (n + 3) + 2) * OPT`
with an explicit constant `C'` depending only on `C` and `K`.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyPoSLogLog

open Finset Real TruthMines.ShapleyNetworkDesignPoS
open ShapleyNetworkGame (harmonicSum)

/-- Scale `L(n) = log (n + 3)`. -/
noncomputable def logScale (n : ℕ) : ℝ := Real.log ((n : ℝ) + 3)

/-- Doubly-logarithmic scale `ℓ(n) = log (log (n + 3) + 2)`. -/
noncomputable def logLogScale (n : ℕ) : ℝ := Real.log (logScale n + 2)

lemma one_le_logScale (n : ℕ) : 1 ≤ logScale n := by
  unfold logScale
  have h3 : Real.exp 1 ≤ (n : ℝ) + 3 := by
    have he := Real.exp_one_lt_d9
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log ((n : ℝ) + 3) := Real.log_le_log (Real.exp_pos 1) h3

lemma one_le_logLogScale (n : ℕ) : 1 ≤ logLogScale n := by
  unfold logLogScale
  have h1 := one_le_logScale n
  have h3 : Real.exp 1 ≤ logScale n + 2 := by
    have he := Real.exp_one_lt_d9
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (logScale n + 2) := Real.log_le_log (Real.exp_pos 1) h3

/-- Reverse induction on a finite linear recurrence `X j ≤ a + (1/4) * X (j + 1)` with `X (J + 1) = 0`. -/
lemma reverse_quarter_recurrence {J : ℕ} {X : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hJ : X (J + 1) = 0)
    (hstep : ∀ j, 1 ≤ j → j ≤ J → X j ≤ a + (1 / 4 : ℝ) * X (j + 1)) :
    ∀ j, 1 ≤ j → j ≤ J → X j ≤ (4 / 3 : ℝ) * a := by
  suffices ∀ d, d ≤ J → 1 ≤ J + 1 - d → X (J + 1 - d) ≤ (4 / 3 : ℝ) * a by
    intro j hj1 hjJ
    have hd : J + 1 - j ≤ J := by omega
    have h1 : 1 ≤ J + 1 - (J + 1 - j) := by omega
    have heq : J + 1 - (J + 1 - j) = j := by omega
    simpa [heq] using this (J + 1 - j) hd h1
  intro d
  induction d with
  | zero =>
    intro _ _
    simp [hJ]
    linarith
  | succ k ih =>
    intro hkJ h1
    by_cases hk0 : k = 0
    · subst hk0
      have h1J : 1 ≤ J := by omega
      have hs := hstep J h1J le_rfl
      rw [hJ] at hs
      simpa using (show X J ≤ (4 / 3 : ℝ) * a by linarith)
    · have hj1 : 1 ≤ J - k := by omega
      have hjJ : J - k ≤ J := by omega
      have hsucc : J - k + 1 = J + 1 - k := by omega
      have hs := hstep (J - k) hj1 hjJ
      rw [hsucc] at hs
      have ih' := ih (by omega) (by omega)
      have hsub : J + 1 - (k + 1) = J - k := by omega
      rw [hsub]
      linarith

/-- Closing the squared-threshold band recurrence for every `n : ℕ`. -/
theorem close_squared_threshold_recurrence
    {ι : Type*} [DecidableEq ι] (E : Finset ι)
    (cost : ι → ℝ) (hcost : ∀ e ∈ E, 0 ≤ cost e)
    (load : ι → ℕ) (n : ℕ) (hload : ∀ e ∈ E, load e ≤ n)
    (OPT C : ℝ) (hOPT : 0 ≤ OPT) (hC : 1 ≤ C) (K : ℕ) (hK : 1 ≤ K)
    (hband : ∀ G : ℕ, 1 ≤ G → G ≤ n →
      ∑ e ∈ E.filter (fun e ↦ 1 ≤ load e ∧ load e ≤ G), cost e * harmonicSum (load e) ≤
        C * (Real.log (G : ℝ) + logLogScale n) * OPT +
        C * logLogScale n *
          ∑ e ∈ E.filter (fun e ↦ G < load e ∧ load e ≤ G * (Nat.ceil (logScale n) + 1) ^ K),
            cost e) :
    ∑ e ∈ E.filter (fun e ↦ 1 ≤ load e), cost e ≤
      (20 * C * C + 8 * C * (K : ℝ) + 24 * C) * logLogScale n * OPT := by
  classical
  set L := logScale n
  set ℓ := logLogScale n
  have hL1 : 1 ≤ L := one_le_logScale n
  have hℓ1 : 1 ≤ ℓ := one_le_logLogScale n
  set B₀ : ℕ := Nat.ceil L + 2
  have hB₀_ge : L + 2 ≤ (B₀ : ℝ) := by
    have hceil : L ≤ (Nat.ceil L : ℝ) := Nat.le_ceil L
    push_cast [B₀]
    linarith
  have hB₀_le : (B₀ : ℝ) ≤ L + 3 := by
    have hceil : (Nat.ceil L : ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith)
    push_cast [B₀]
    linarith
  have hB₀_ge3 : 3 ≤ B₀ := by
    have : 1 ≤ Nat.ceil L := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have : L ≤ 0 := by simpa [h0] using Nat.le_ceil L
      linarith)
    omega
  have hlogB₀_ge : ℓ ≤ Real.log (B₀ : ℝ) := by
    exact Real.log_le_log (by linarith) hB₀_ge
  have hlogB₀_le : Real.log (B₀ : ℝ) ≤ 2 * ℓ := by
    have hsq : (B₀ : ℝ) ≤ (L + 2) ^ 2 := by nlinarith
    calc Real.log (B₀ : ℝ) ≤ Real.log ((L + 2) ^ 2) := Real.log_le_log (by positivity) hsq
      _ = 2 * Real.log (L + 2) := by rw [Real.log_pow]; norm_num
      _ = 2 * ℓ := rfl
  set A : ℕ := max K (Nat.ceil (4 * C) + 1)
  have hAK : K ≤ A := le_max_left _ _
  have hAC : 4 * C ≤ (A : ℝ) := by
    have h1 : 4 * C ≤ (Nat.ceil (4 * C) : ℝ) := Nat.le_ceil (4 * C)
    have h2 : Nat.ceil (4 * C) + 1 ≤ A := le_max_right _ _
    have h3 : ((Nat.ceil (4 * C) + 1 : ℕ) : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr h2
    push_cast at h3
    linarith
  have hA_le : (A : ℝ) ≤ (K : ℝ) + 4 * C + 2 := by
    have hceil : (Nat.ceil (4 * C) : ℝ) < 4 * C + 1 := Nat.ceil_lt_add_one (by linarith)
    have hle1 : (A : ℝ) ≤ max (K : ℝ) ((Nat.ceil (4 * C) + 1 : ℕ) : ℝ) := by
      simp only [A, Nat.cast_max]
      exact le_rfl
    have hle2 : ((Nat.ceil (4 * C) + 1 : ℕ) : ℝ) ≤ 4 * C + 2 := by push_cast; linarith
    have : max (K : ℝ) ((Nat.ceil (4 * C) + 1 : ℕ) : ℝ) ≤ (K : ℝ) + 4 * C + 2 := by
      apply max_le
      · linarith
      · linarith
    linarith
  -- Squared-threshold sequence Gseq j = B₀ ^ (A * 2 ^ j)
  let Gseq : ℕ → ℕ := fun j ↦ B₀ ^ (A * 2 ^ j)
  have hGseq_pos : ∀ j, 1 ≤ Gseq j := fun j ↦ Nat.one_le_pow _ _ (by omega)
  have hGseq_succ : ∀ j, Gseq (j + 1) = (Gseq j) ^ 2 := fun j ↦ by
    show B₀ ^ (A * 2 ^ (j + 1)) = (B₀ ^ (A * 2 ^ j)) ^ 2
    rw [← pow_mul]
    congr 1
    ring
  have hGseq_mono : ∀ j, Gseq j ≤ Gseq (j + 1) := fun j ↦ by
    rw [hGseq_succ]
    exact Nat.le_self_pow (by norm_num) _
  have hGseq_mono_le : ∀ {a b}, a ≤ b → Gseq a ≤ Gseq b := fun {a b} hab ↦ by
    exact Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by norm_num) hab))
  have hGseq_log : ∀ j, Real.log (Gseq j : ℝ) = (A : ℝ) * (2 : ℝ) ^ j * Real.log (B₀ : ℝ) := by
    intro j
    simp only [Gseq, Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have hGseq_log_ge : ∀ j, 4 * C * ℓ ≤ Real.log (Gseq j : ℝ) := by
    intro j
    rw [hGseq_log]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hA1 : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
    have hlog_pos : 0 ≤ Real.log (B₀ : ℝ) := by linarith
    have hmul : (A : ℝ) * ℓ ≤ (A : ℝ) * (2 : ℝ) ^ j * Real.log (B₀ : ℝ) := by
      calc (A : ℝ) * ℓ ≤ (A : ℝ) * Real.log (B₀ : ℝ) := by gcongr
        _ = (A : ℝ) * 1 * Real.log (B₀ : ℝ) := by ring
        _ ≤ (A : ℝ) * (2 : ℝ) ^ j * Real.log (B₀ : ℝ) := by gcongr
    nlinarith
  -- Upper band containment: Gseq j * (ceil L + 1)^K ≤ Gseq (j + 1)
  have hband_contain : ∀ j, Gseq j * (Nat.ceil L + 1) ^ K ≤ Gseq (j + 1) := by
    intro j
    rw [hGseq_succ, sq]
    gcongr
    calc (Nat.ceil L + 1) ^ K ≤ B₀ ^ K := Nat.pow_le_pow_left (by omega) K
      _ ≤ B₀ ^ (A * 2 ^ j) := Nat.pow_le_pow_right (by omega) (by
          have h2 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
          calc K ≤ A := hAK
            _ = A * 1 := (Nat.mul_one A).symm
            _ ≤ A * 2 ^ j := Nat.mul_le_mul_left A h2)
  -- Helper: if n = 0, sum is 0
  by_cases hn0 : n = 0
  · have hemp : E.filter (fun e ↦ 1 ≤ load e) = ∅ := by
      rw [filter_eq_empty_iff]
      intro e he
      have := hload e he
      omega
    rw [hemp, sum_empty]
    positivity
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  -- Case 1: n ≤ Gseq 0
  by_cases hnG0 : n ≤ Gseq 0
  · have hfilter_eq : E.filter (fun e ↦ 1 ≤ load e) =
        E.filter (fun e ↦ 1 ≤ load e ∧ load e ≤ n) := by
      refine filter_congr fun e he ↦ ?_
      simp [hload e he]
    have hupper_empty : E.filter (fun e ↦ n < load e ∧ load e ≤ n * (Nat.ceil L + 1) ^ K) = ∅ := by
      rw [filter_eq_empty_iff]
      intro e he
      have := hload e he
      omega
    have hb := hband n hn1 le_rfl
    rw [hupper_empty, sum_empty, mul_zero, add_zero] at hb
    have hleH : ∑ e ∈ E.filter (fun e ↦ 1 ≤ load e), cost e ≤
        ∑ e ∈ E.filter (fun e ↦ 1 ≤ load e ∧ load e ≤ n), cost e * harmonicSum (load e) := by
      rw [hfilter_eq]
      refine sum_le_sum fun e he ↦ ?_
      have heE : e ∈ E := (mem_filter.mp he).1
      have h1 : 1 ≤ load e := (mem_filter.mp he).2.1
      have hH := one_le_harmonicSum h1
      nlinarith [hcost e heE]
    have hlogn : Real.log (n : ℝ) ≤ Real.log (Gseq 0 : ℝ) :=
      Real.log_le_log (by positivity) (Nat.cast_le.mpr hnG0)
    have hlogG0 : Real.log (Gseq 0 : ℝ) ≤ 2 * (A : ℝ) * ℓ := by
      rw [hGseq_log]
      simp only [pow_zero, mul_one]
      have hA0 : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
      nlinarith
    have h1 : C * (Real.log (n : ℝ) + ℓ) * OPT ≤ C * (2 * (A : ℝ) * ℓ + ℓ) * OPT := by
      have : Real.log (n : ℝ) + ℓ ≤ 2 * (A : ℝ) * ℓ + ℓ := by linarith
      gcongr
    have h2 : C * (2 * (A : ℝ) * ℓ + ℓ) * OPT ≤
        (20 * C * C + 8 * C * (K : ℝ) + 24 * C) * ℓ * OPT := by
      have hcoef : C * (2 * (A : ℝ) + 1) ≤ 20 * C * C + 8 * C * (K : ℝ) + 24 * C := by
        nlinarith
      calc C * (2 * (A : ℝ) * ℓ + ℓ) * OPT
          = C * (2 * (A : ℝ) + 1) * (ℓ * OPT) := by ring
        _ ≤ (20 * C * C + 8 * C * (K : ℝ) + 24 * C) * (ℓ * OPT) := by gcongr
        _ = (20 * C * C + 8 * C * (K : ℝ) + 24 * C) * ℓ * OPT := by ring
    linarith
  -- Case 2: Gseq 0 < n. Find least J ≥ 1 with n ≤ Gseq J.
  · have hexJ : ∃ j : ℕ, n ≤ Gseq j := by
      refine ⟨n, ?_⟩
      have h2n : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
      have hA1 : 1 ≤ A := le_trans hK hAK
      have hexp : n ≤ A * 2 ^ n := by nlinarith
      calc n ≤ 2 ^ n := h2n
        _ ≤ B₀ ^ n := Nat.pow_le_pow_left (by omega) n
        _ ≤ B₀ ^ (A * 2 ^ n) := Nat.pow_le_pow_right (by omega) hexp
    classical
    let J := Nat.find hexJ
    have hJ_spec : n ≤ Gseq J := Nat.find_spec hexJ
    have hJ_pos : 1 ≤ J := by
      by_contra h0
      have hJ0 : J = 0 := by omega
      rw [hJ0] at hJ_spec
      exact hnG0 hJ_spec
    have hJ_prev : Gseq (J - 1) < n := by
      have hnot := Nat.find_min hexJ (show J - 1 < J by omega)
      omega
    -- Bound J ≤ 2 * ℓ + 1 ≤ 3 * ℓ via 2^(J - 1) ≤ log Gseq (J - 1) < L
    have hJ_bound : (J : ℝ) ≤ 3 * ℓ := by
      have hlog_prev : Real.log (Gseq (J - 1) : ℝ) ≤ L := by
        have hlt : (Gseq (J - 1) : ℝ) ≤ (n : ℝ) + 3 := by
          have : (Gseq (J - 1) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hJ_prev
          linarith
        exact Real.log_le_log (by positivity) hlt
      have h2pow : (2 : ℝ) ^ (J - 1) ≤ L := by
        rw [hGseq_log] at hlog_prev
        have hA1 : (1 : ℝ) ≤ (A : ℝ) := Nat.one_le_cast.mpr (le_trans hK hAK)
        have hB1 : (1 : ℝ) ≤ Real.log (B₀ : ℝ) := by linarith
        calc (2 : ℝ) ^ (J - 1) = 1 * (2 : ℝ) ^ (J - 1) * 1 := by ring
          _ ≤ (A : ℝ) * (2 : ℝ) ^ (J - 1) * Real.log (B₀ : ℝ) := by gcongr
          _ ≤ L := hlog_prev
      -- (J - 1) * log 2 ≤ log L ≤ ℓ, and 1 / log 2 ≤ 2
      have hJ1_log : ((J - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log L := by
        calc ((J - 1 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (J - 1)) := by
              rw [Real.log_pow]
          _ ≤ Real.log L := Real.log_le_log (by positivity) h2pow
      have hlogL_le : Real.log L ≤ ℓ := Real.log_le_log (by linarith) (by linarith)
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have hJ1_le : ((J - 1 : ℕ) : ℝ) ≤ 2 * ℓ := by nlinarith
      have hcast : (J : ℝ) = ((J - 1 : ℕ) : ℝ) + 1 := by
        have : J = (J - 1) + 1 := by omega
        exact_mod_cast this
      linarith
    -- Define band costs X j for 1 ≤ j ≤ J, X 0 for ≤ Gseq 0, X (J + 1) = 0
    let X : ℕ → ℝ := fun j ↦
      if j = 0 then
        ∑ e ∈ E.filter (fun e ↦ 1 ≤ load e ∧ load e ≤ Gseq 0), cost e
      else if j ≤ J then
        ∑ e ∈ E.filter (fun e ↦ Gseq (j - 1) < load e ∧ load e ≤ min n (Gseq j)), cost e
      else 0
    have hX_nonneg : ∀ j, 0 ≤ X j := by
      intro j
      simp only [X]
      split_ifs
      · exact sum_nonneg fun e he ↦ hcost e (mem_filter.mp he).1
      · exact sum_nonneg fun e he ↦ hcost e (mem_filter.mp he).1
      · exact le_rfl
    -- Step recurrence for 1 ≤ j ≤ J
    have hX_step : ∀ j, 1 ≤ j → j ≤ J → X j ≤ 3 * C * OPT + (1 / 4 : ℝ) * X (j + 1) := by
      intro j hj1 hjJ
      set Gj := min n (Gseq j)
      have hGj1 : 1 ≤ Gj := le_min hn1 (hGseq_pos j)
      have hGjn : Gj ≤ n := min_le_left _ _
      have hb := hband Gj hGj1 hGjn
      have hlog_prev_pos : 0 < Real.log (Gseq (j - 1) : ℝ) := by
        have := hGseq_log_ge (j - 1)
        have : 4 ≤ 4 * C * ℓ := by nlinarith
        linarith
      -- Lower bound LHS by log(Gseq (j - 1)) * X j
      have hLHS : Real.log (Gseq (j - 1) : ℝ) * X j ≤
          ∑ e ∈ E.filter (fun e ↦ 1 ≤ load e ∧ load e ≤ Gj), cost e * harmonicSum (load e) := by
        have hj0 : j ≠ 0 := by omega
        have hXj : X j = ∑ e ∈ E.filter (fun e ↦ Gseq (j - 1) < load e ∧ load e ≤ Gj), cost e := by
          simp [X, hj0, hjJ, Gj]
        rw [hXj, mul_sum]
        calc ∑ e ∈ E.filter (fun e ↦ Gseq (j - 1) < load e ∧ load e ≤ Gj),
                Real.log (Gseq (j - 1) : ℝ) * cost e
            ≤ ∑ e ∈ E.filter (fun e ↦ Gseq (j - 1) < load e ∧ load e ≤ Gj),
                cost e * harmonicSum (load e) := by
              refine sum_le_sum fun e he ↦ ?_
              have heE : e ∈ E := (mem_filter.mp he).1
              have hgt : Gseq (j - 1) < load e := (mem_filter.mp he).2.1
              have hlog_le : Real.log (Gseq (j - 1) : ℝ) ≤ harmonicSum (load e) := by
                calc Real.log (Gseq (j - 1) : ℝ)
                    ≤ Real.log ((load e : ℝ) + 1) := Real.log_le_log (by positivity) (by
                      have : (Gseq (j - 1) : ℝ) < (load e : ℝ) := Nat.cast_lt.mpr hgt
                      linarith)
                  _ ≤ harmonicSum (load e) := log_add_one_le_harmonicSum (load e)
              nlinarith [hcost e heE]
          _ ≤ ∑ e ∈ E.filter (fun e ↦ 1 ≤ load e ∧ load e ≤ Gj),
                cost e * harmonicSum (load e) := by
              refine sum_le_sum_of_subset_of_nonneg ?_ (fun e he _ ↦
                mul_nonneg (hcost e (mem_filter.mp he).1) (harmonicSum_nonneg _))
              intro e he
              rw [mem_filter] at he ⊢
              exact ⟨he.1, by have := hGseq_pos (j - 1); omega, he.2.2⟩
      -- Upper bound the upper band sum by X (j + 1)
      have hupper :
          ∑ e ∈ E.filter (fun e ↦ Gj < load e ∧ load e ≤ Gj * (Nat.ceil L + 1) ^ K), cost e ≤
            X (j + 1) := by
        by_cases hjEq : j = J
        · subst hjEq
          have hGj_eq : Gj = n := min_eq_left hJ_spec
          have hemp : E.filter (fun e ↦ Gj < load e ∧ load e ≤ Gj * (Nat.ceil L + 1) ^ K) = ∅ := by
            rw [filter_eq_empty_iff]
            intro e he
            have := hload e he
            omega
          rw [hemp, sum_empty]
          exact hX_nonneg (J + 1)
        · have hjlt : j < J := by omega
          have hGseq_lt_n : Gseq j < n := by
            have hnot := Nat.find_min hexJ hjlt
            omega
          have hGj_eq : Gj = Gseq j := min_eq_right (le_of_lt hGseq_lt_n)
          have hXj1 : X (j + 1) =
              ∑ e ∈ E.filter (fun e ↦ Gseq j < load e ∧ load e ≤ min n (Gseq (j + 1))), cost e := by
            simp [X, (by omega : j + 1 ≤ J)]
          rw [hXj1]
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun e he _ ↦ hcost e (mem_filter.mp he).1)
          intro e he
          rw [mem_filter] at he ⊢
          refine ⟨he.1, by omega, le_min (hload e he.1) ?_⟩
          rw [hGj_eq] at he
          exact le_trans he.2.2 (hband_contain j)
      -- Combine and divide by log(Gseq (j - 1))
      have hlogGj : Real.log (Gj : ℝ) ≤ 2 * Real.log (Gseq (j - 1) : ℝ) := by
        have h1 : Real.log (Gj : ℝ) ≤ Real.log (Gseq j : ℝ) :=
          Real.log_le_log (by positivity) (Nat.cast_le.mpr (min_le_right _ _))
        have h2 : Real.log (Gseq j : ℝ) = 2 * Real.log (Gseq (j - 1) : ℝ) := by
          have hj_eq : j = (j - 1) + 1 := by omega
          conv_lhs => rw [hj_eq, hGseq_succ]
          rw [Nat.cast_pow, Real.log_pow]
          ring
        linarith
      have hlog_ge := hGseq_log_ge (j - 1)
      have hℓ_le : ℓ ≤ Real.log (Gseq (j - 1) : ℝ) := by nlinarith
      have hcomb : Real.log (Gseq (j - 1) : ℝ) * X j ≤
          Real.log (Gseq (j - 1) : ℝ) * (3 * C * OPT + (1 / 4 : ℝ) * X (j + 1)) := by
        have hCℓ : C * ℓ ≤ (1 / 4 : ℝ) * Real.log (Gseq (j - 1) : ℝ) := by linarith
        have h1 : C * (Real.log (Gj : ℝ) + ℓ) * OPT ≤
            Real.log (Gseq (j - 1) : ℝ) * (3 * C * OPT) := by
          have hsum : Real.log (Gj : ℝ) + ℓ ≤ 3 * Real.log (Gseq (j - 1) : ℝ) := by linarith
          calc C * (Real.log (Gj : ℝ) + ℓ) * OPT
              ≤ C * (3 * Real.log (Gseq (j - 1) : ℝ)) * OPT := by gcongr
            _ = Real.log (Gseq (j - 1) : ℝ) * (3 * C * OPT) := by ring
        have h2 : C * ℓ * X (j + 1) ≤ Real.log (Gseq (j - 1) : ℝ) * ((1 / 4 : ℝ) * X (j + 1)) := by
          nlinarith [hX_nonneg (j + 1)]
        have h3 : C * ℓ *
            ∑ e ∈ E.filter (fun e ↦ Gj < load e ∧ load e ≤ Gj * (Nat.ceil L + 1) ^ K), cost e ≤
            C * ℓ * X (j + 1) := by
          gcongr
        linarith
      exact le_of_mul_le_mul_left hcomb hlog_prev_pos
    -- Solve recurrence: X j ≤ 4 * C * OPT for all 1 ≤ j ≤ J
    have hX_bound : ∀ j, 1 ≤ j → j ≤ J → X j ≤ 4 * C * OPT := by
      have hrec := reverse_quarter_recurrence (J := J) (X := X) (a := 3 * C * OPT)
        (by positivity) (by simp [X]) hX_step
      intro j hj1 hjJ
      have := hrec j hj1 hjJ
      linarith
    -- Bound X 0 using hband at G = Gseq 0 < n
    have hG0_lt_n : Gseq 0 < n := by omega
    have hX0_bound : X 0 ≤ C * (2 * (A : ℝ) * ℓ + ℓ) * OPT + 4 * C * C * ℓ * OPT := by
      have hb0 := hband (Gseq 0) (hGseq_pos 0) (le_of_lt hG0_lt_n)
      have hLHS0 : X 0 ≤ ∑ e ∈ E.filter (fun e ↦ 1 ≤ load e ∧ load e ≤ Gseq 0),
          cost e * harmonicSum (load e) := by
        simp only [X, ↓reduceIte]
        refine sum_le_sum fun e he ↦ ?_
        have hH := one_le_harmonicSum (mem_filter.mp he).2.1
        nlinarith [hcost e (mem_filter.mp he).1]
      have hupper0 :
          ∑ e ∈ E.filter (fun e ↦ Gseq 0 < load e ∧ load e ≤ Gseq 0 * (Nat.ceil L + 1) ^ K), cost e ≤
            X 1 := by
        have hX1 : X 1 =
            ∑ e ∈ E.filter (fun e ↦ Gseq 0 < load e ∧ load e ≤ min n (Gseq 1)), cost e := by
          simp [X, hJ_pos]
        rw [hX1]
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun e he _ ↦ hcost e (mem_filter.mp he).1)
        intro e he
        rw [mem_filter] at he ⊢
        refine ⟨he.1, he.2.1, le_min (hload e he.1) ?_⟩
        exact le_trans he.2.2 (hband_contain 0)
      have hlogG0 : Real.log (Gseq 0 : ℝ) ≤ 2 * (A : ℝ) * ℓ := by
        rw [hGseq_log]; simp only [pow_zero, mul_one]
        have hA0 : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
        nlinarith
      have hX1_le := hX_bound 1 le_rfl hJ_pos
      have hterm1 : C * (Real.log (Gseq 0 : ℝ) + ℓ) * OPT ≤ C * (2 * (A : ℝ) * ℓ + ℓ) * OPT := by
        have : Real.log (Gseq 0 : ℝ) + ℓ ≤ 2 * (A : ℝ) * ℓ + ℓ := by linarith
        gcongr
      have hterm2 : C * ℓ *
          ∑ e ∈ E.filter (fun e ↦ Gseq 0 < load e ∧ load e ≤ Gseq 0 * (Nat.ceil L + 1) ^ K), cost e ≤
          4 * C * C * ℓ * OPT := by
        calc C * ℓ *
              ∑ e ∈ E.filter (fun e ↦ Gseq 0 < load e ∧ load e ≤ Gseq 0 * (Nat.ceil L + 1) ^ K), cost e
            ≤ C * ℓ * X 1 := by gcongr
          _ ≤ C * ℓ * (4 * C * OPT) := by gcongr
          _ = 4 * C * C * ℓ * OPT := by ring
      linarith
    -- Total sum is bounded by X 0 + ∑_{j=1}^J X j
    have htotal_le : ∑ e ∈ E.filter (fun e ↦ 1 ≤ load e), cost e ≤
        X 0 + ∑ j ∈ Icc 1 J, X j := by
      -- Every e ∈ E with 1 ≤ load e falls into either ≤ Gseq 0 or some unique (Gseq (j-1), min n (Gseq j)]
      have hsub : E.filter (fun e ↦ 1 ≤ load e) ⊆
          E.filter (fun e ↦ 1 ≤ load e ∧ load e ≤ Gseq 0) ∪
          (Icc 1 J).biUnion (fun j ↦
            E.filter (fun e ↦ Gseq (j - 1) < load e ∧ load e ≤ min n (Gseq j))) := by
        intro e he
        rw [mem_filter] at he
        rw [mem_union]
        by_cases h0 : load e ≤ Gseq 0
        · left; exact mem_filter.mpr ⟨he.1, he.2, h0⟩
        · right
          rw [mem_biUnion]
          have hex : ∃ j, load e ≤ Gseq j := ⟨J, (hload e he.1).trans hJ_spec⟩
          let j₀ := Nat.find hex
          have hj₀_spec : load e ≤ Gseq j₀ := Nat.find_spec hex
          have hj₀_pos : 1 ≤ j₀ := by
            by_contra hc
            have : j₀ = 0 := by omega
            rw [this] at hj₀_spec
            exact h0 hj₀_spec
          have hj₀_le : j₀ ≤ J := Nat.find_min' hex ((hload e he.1).trans hJ_spec)
          have hj₀_prev : Gseq (j₀ - 1) < load e := by
            have := Nat.find_min hex (show j₀ - 1 < j₀ by omega)
            omega
          refine ⟨j₀, mem_Icc.mpr ⟨hj₀_pos, hj₀_le⟩, mem_filter.mpr ⟨he.1, hj₀_prev, le_min (hload e he.1) hj₀_spec⟩⟩
      have hdisj_union : Disjoint
          (E.filter (fun e ↦ 1 ≤ load e ∧ load e ≤ Gseq 0))
          ((Icc 1 J).biUnion (fun j ↦
            E.filter (fun e ↦ Gseq (j - 1) < load e ∧ load e ≤ min n (Gseq j)))) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rw [mem_filter] at he1
        rw [mem_biUnion] at he2
        rcases he2 with ⟨j, _, hmem⟩
        rw [mem_filter] at hmem
        have hle := hGseq_mono_le (Nat.zero_le (j - 1))
        omega
      have hdisj_bi : Set.PairwiseDisjoint (Icc 1 J : Set ℕ) (fun j ↦
          E.filter (fun e ↦ Gseq (j - 1) < load e ∧ load e ≤ min n (Gseq j))) := by
        intro j₁ hj₁ j₂ hj₂ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro e he₁ he₂
        rw [mem_filter] at he₁ he₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle := hGseq_mono_le (show j₁ ≤ j₂ - 1 by omega)
          have : load e ≤ Gseq j₁ := le_trans he₁.2.2 (min_le_right _ _)
          omega
        · have hle := hGseq_mono_le (show j₂ ≤ j₁ - 1 by omega)
          have : load e ≤ Gseq j₂ := le_trans he₂.2.2 (min_le_right _ _)
          omega
      calc ∑ e ∈ E.filter (fun e ↦ 1 ≤ load e), cost e
          ≤ ∑ e ∈ E.filter (fun e ↦ 1 ≤ load e ∧ load e ≤ Gseq 0) ∪
              (Icc 1 J).biUnion (fun j ↦
                E.filter (fun e ↦ Gseq (j - 1) < load e ∧ load e ≤ min n (Gseq j))), cost e := by
            refine sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦ ?_
            rw [mem_union] at he
            rcases he with h1 | h2
            · exact hcost e (mem_filter.mp h1).1
            · rw [mem_biUnion] at h2
              rcases h2 with ⟨_, _, hmem⟩
              exact hcost e (mem_filter.mp hmem).1
        _ = ∑ e ∈ E.filter (fun e ↦ 1 ≤ load e ∧ load e ≤ Gseq 0), cost e +
            ∑ e ∈ (Icc 1 J).biUnion (fun j ↦
              E.filter (fun e ↦ Gseq (j - 1) < load e ∧ load e ≤ min n (Gseq j))), cost e :=
            sum_union hdisj_union
        _ = X 0 + ∑ j ∈ Icc 1 J, X j := by
            have hX0_eq : X 0 = ∑ e ∈ E.filter (fun e ↦ 1 ≤ load e ∧ load e ≤ Gseq 0), cost e := by
              simp [X]
            rw [hX0_eq, sum_biUnion hdisj_bi]
            congr 1
            refine sum_congr rfl fun j hj ↦ ?_
            rw [mem_Icc] at hj
            have hj0 : j ≠ 0 := by omega
            simp [X, hj0, hj.2]
    have hsum_X : ∑ j ∈ Icc 1 J, X j ≤ 12 * C * ℓ * OPT := by
      calc ∑ j ∈ Icc 1 J, X j
          ≤ ∑ _j ∈ Icc 1 J, (4 * C * OPT) := by
            refine sum_le_sum fun j hj ↦ ?_
            rw [mem_Icc] at hj
            exact hX_bound j hj.1 hj.2
        _ = (J : ℝ) * (4 * C * OPT) := by
            rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
            simp
        _ ≤ (3 * ℓ) * (4 * C * OPT) := by gcongr
        _ = 12 * C * ℓ * OPT := by ring
    have hfinal : C * (2 * (A : ℝ) * ℓ + ℓ) * OPT + 4 * C * C * ℓ * OPT + 12 * C * ℓ * OPT ≤
        (20 * C * C + 8 * C * (K : ℝ) + 24 * C) * ℓ * OPT := by
      have hcoef : C * (2 * (A : ℝ) + 1) + 4 * C * C + 12 * C ≤
          20 * C * C + 8 * C * (K : ℝ) + 24 * C := by
        nlinarith
      calc C * (2 * (A : ℝ) * ℓ + ℓ) * OPT + 4 * C * C * ℓ * OPT + 12 * C * ℓ * OPT
          = (C * (2 * (A : ℝ) + 1) + 4 * C * C + 12 * C) * (ℓ * OPT) := by ring
        _ ≤ (20 * C * C + 8 * C * (K : ℝ) + 24 * C) * (ℓ * OPT) := by gcongr
        _ = (20 * C * C + 8 * C * (K : ℝ) + 24 * C) * ℓ * OPT := by ring
    linarith

end TruthMines.ShapleyPoSLogLog
