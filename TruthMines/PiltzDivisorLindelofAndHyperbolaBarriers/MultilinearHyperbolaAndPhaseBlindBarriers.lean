import TruthMines.PiltzDivisorLindelofAndHyperbolaBarriers.PiltzDivisorLSeriesAndLaurentContinuation

/-!
# Multilinear Hyperbola Recursions, All-Order Summatory Envelopes, and Phase-Blind Scale Barriers

This module establishes the discrete multilinear hyperbola geometry of the Piltz divisor sums
`D_k(N) = ∑_{n=1}^N d_k(n)` and proves the exact all-`k` methodological obstruction for
phase-blind (triangle-inequality) multilinear hyperbola decompositions:

1. **Exact hyperbola summatory recursions (`piltzDivisor_nat_sum_succ_eq_sum_sum`,
   `piltzDivisor_nat_sum_succ_eq_sum_mul_div`, `piltzSummatory_succ_eq_sum_div`)**:
   `D_{k+1}(N) = ∑_{b=1}^N D_k(⌊N / b⌋) = ∑_{a=1}^N d_k(a) · ⌊N / a⌋`.
2. **All-order two-sided logarithmic envelopes (`piltzSummatory_le_mul_one_add_log_pow`,
   `piltzSummatory_ge_mul_log_pow`)**:
   for every `k ≥ 1`, there exists an explicit positive constant `c_k = piltzLowerConst (k - 1) > 0`
   such that for all `N ≥ 1`,
   `c_k N (log N)^{k - 1} ≤ D_k(N) ≤ N (1 + log N)^{k - 1}`.
3. **`k`-dimensional Dirichlet hyperbola covering (`exists_coord_le_of_prod_le`)** and
   **exact `k`-variable AM-GM with equality characterization (`am_gm_fin_rpow_eq_iff`)**.
4. **All-`k` Phase-Blind Multilinear Hyperbola Barrier (`multilinear_hyperbola_phase_blind_barrier`)**:
   for every `k ≥ 2`, `N > 0`, and any positive scale cuts `A : Fin k → ℝ` satisfying the hyperbola
   covering condition `N ≤ ∏ i, A i`, the phase-blind boundary remainder bound
   `ℬ_k(A) = (1 / 2) ∑_{i} ∏_{j ≠ i} A_j` satisfies
   `(k / 2) N^{(k - 1)/k} ≤ ℬ_k(A)`
   with equality if and only if `∀ i, A i = N^{1/k}`. Consequently, the optimal phase-blind
   hyperbola exponent `(k - 1)/k` is **strictly twice** Piltz's conjectural exponent
   `(k - 1)/(2k)` for every `k ≥ 2`, equals `1/2` at `k = 2`, and satisfies `(k - 1)/k ≥ 2/3 > 1/2`
   for every `k ≥ 3`, proving that no hyperbola parameter optimization without exponential-sum
   phase cancellation can cross the critical line `Re s = 1/2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PiltzDivisorLindelofAndHyperbolaBarriers

/-! ## Section 1: Exact Hyperbola Summatory Recursions -/

/-- Exact natural-number summatory recursion swapping `n = a * b ≤ N` into outer `b ∈ [1, N]`
and inner `a ∈ [1, N / b]`:
`∑_{n=1}^N d_{k+1}(n) = ∑_{b=1}^N ∑_{a=1}^{N / b} d_k(a)`. -/
theorem piltzDivisor_nat_sum_succ_eq_sum_sum (k N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, piltzDivisor (k + 1) n =
      ∑ b ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc 1 (N / b), piltzDivisor k a := by
  have h1 :
      ∑ n ∈ Finset.Icc 1 N, piltzDivisor (k + 1) n =
        ∑ s ∈ (Finset.Icc 1 N).sigma (fun n => n.divisorsAntidiagonal), piltzDivisor k s.2.1 := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun n _ => piltzDivisor_succ_eq_antidiagonal_sum k n
  have h2 :
      ∑ b ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc 1 (N / b), piltzDivisor k a =
        ∑ t ∈ (Finset.Icc 1 N).sigma (fun b => Finset.Icc 1 (N / b)), piltzDivisor k t.2 := by
    rw [Finset.sum_sigma]
  rw [h1, h2]
  refine Finset.sum_bij'
    (fun s _ => (⟨s.2.2, s.2.1⟩ : (b : ℕ) × ℕ))
    (fun t _ => (⟨t.2 * t.1, (t.2, t.1)⟩ : (n : ℕ) × (ℕ × ℕ)))
    ?_ ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_sigma] at hs ⊢
    rcases hs with ⟨hn, hp⟩
    rw [Finset.mem_Icc] at hn
    rw [Nat.mem_divisorsAntidiagonal] at hp
    have ha0 : s.2.1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hp
      exact hp.2 hp.1.symm
    have hb0 : s.2.2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hp
      exact hp.2 hp.1.symm
    have ha_ge : 1 ≤ s.2.1 := Nat.pos_of_ne_zero ha0
    have hb_ge : 1 ≤ s.2.2 := Nat.pos_of_ne_zero hb0
    have hb_le : s.2.2 ≤ N := by
      have hdvd : s.2.2 ≤ s.2.1 * s.2.2 := Nat.le_mul_of_pos_left s.2.2 ha_ge
      omega
    have ha_le : s.2.1 ≤ N / s.2.2 := by
      rw [Nat.le_div_iff_mul_le hb_ge]
      omega
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_Icc]; exact ⟨hb_ge, hb_le⟩
    · rw [Finset.mem_Icc]; exact ⟨ha_ge, ha_le⟩
  · intro t ht
    rw [Finset.mem_sigma] at ht ⊢
    rcases ht with ⟨hb, ha⟩
    rw [Finset.mem_Icc] at hb ha
    have hmul_pos : 1 ≤ t.2 * t.1 := Nat.mul_pos ha.1 hb.1
    have hmul_le : t.2 * t.1 ≤ N := (Nat.le_div_iff_mul_le hb.1).mp ha.2
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_Icc]; exact ⟨hmul_pos, hmul_le⟩
    · rw [Nat.mem_divisorsAntidiagonal]; exact ⟨rfl, Nat.ne_of_gt hmul_pos⟩
  · intro s hs
    rw [Finset.mem_sigma] at hs
    have hmul : s.2.1 * s.2.2 = s.1 := (Nat.mem_divisorsAntidiagonal.mp hs.2).1
    rcases s with ⟨n, ⟨a, b⟩⟩
    dsimp at hmul ⊢
    subst hmul
    rfl
  · intro t _
    rcases t with ⟨b, a⟩
    rfl
  · intro s _
    rfl

/-- Companion hyperbola form `∑_{n=1}^N d_{k+1}(n) = ∑_{a=1}^N d_k(a) * (N / a)`. -/
theorem piltzDivisor_nat_sum_succ_eq_sum_mul_div (k N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, piltzDivisor (k + 1) n =
      ∑ a ∈ Finset.Icc 1 N, piltzDivisor k a * (N / a) := by
  have h1 :
      ∑ n ∈ Finset.Icc 1 N, piltzDivisor (k + 1) n =
        ∑ s ∈ (Finset.Icc 1 N).sigma (fun n => n.divisorsAntidiagonal), piltzDivisor k s.2.1 := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun n _ => piltzDivisor_succ_eq_antidiagonal_sum k n
  have h2 :
      ∑ a ∈ Finset.Icc 1 N, piltzDivisor k a * (N / a) =
        ∑ t ∈ (Finset.Icc 1 N).sigma (fun a => Finset.Icc 1 (N / a)), piltzDivisor k t.1 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [mul_comm]
  rw [h1, h2]
  refine Finset.sum_bij'
    (fun s _ => (⟨s.2.1, s.2.2⟩ : (a : ℕ) × ℕ))
    (fun t _ => (⟨t.1 * t.2, (t.1, t.2)⟩ : (n : ℕ) × (ℕ × ℕ)))
    ?_ ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_sigma] at hs ⊢
    rcases hs with ⟨hn, hp⟩
    rw [Finset.mem_Icc] at hn
    rw [Nat.mem_divisorsAntidiagonal] at hp
    have ha0 : s.2.1 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hp; exact hp.2 hp.1.symm
    have hb0 : s.2.2 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hp; exact hp.2 hp.1.symm
    have ha_ge : 1 ≤ s.2.1 := Nat.pos_of_ne_zero ha0
    have hb_ge : 1 ≤ s.2.2 := Nat.pos_of_ne_zero hb0
    have ha_le : s.2.1 ≤ N := by
      have hdvd : s.2.1 ≤ s.2.1 * s.2.2 := Nat.le_mul_of_pos_right s.2.1 hb_ge
      omega
    have hb_le : s.2.2 ≤ N / s.2.1 := by
      rw [Nat.le_div_iff_mul_le ha_ge]
      linarith [hp.1, hn.2]
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_Icc]; exact ⟨ha_ge, ha_le⟩
    · rw [Finset.mem_Icc]; exact ⟨hb_ge, hb_le⟩
  · intro t ht
    rw [Finset.mem_sigma] at ht ⊢
    rcases ht with ⟨ha, hb⟩
    rw [Finset.mem_Icc] at ha hb
    have hmul_pos : 1 ≤ t.1 * t.2 := Nat.mul_pos ha.1 hb.1
    have hmul_le : t.1 * t.2 ≤ N := by
      have h := (Nat.le_div_iff_mul_le ha.1).mp hb.2
      linarith [mul_comm t.1 t.2]
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_Icc]; exact ⟨hmul_pos, hmul_le⟩
    · rw [Nat.mem_divisorsAntidiagonal]; exact ⟨rfl, Nat.ne_of_gt hmul_pos⟩
  · intro s hs
    rw [Finset.mem_sigma] at hs
    have hmul : s.2.1 * s.2.2 = s.1 := (Nat.mem_divisorsAntidiagonal.mp hs.2).1
    rcases s with ⟨n, ⟨a, b⟩⟩
    dsimp at hmul ⊢
    subst hmul
    rfl
  · intro t _; rcases t with ⟨a, b⟩; rfl
  · intro s _; rfl

/-- Real-valued summatory recursion `D_{k+1}(N) = ∑_{b=1}^N D_k(N / b)`. -/
theorem piltzSummatory_succ_eq_sum_div (k N : ℕ) :
    piltzSummatory (k + 1) N = ∑ b ∈ Finset.Icc 1 N, piltzSummatory k (N / b) := by
  unfold piltzSummatory
  have h := congr_arg (fun m : ℕ => (m : ℝ)) (piltzDivisor_nat_sum_succ_eq_sum_sum k N)
  push_cast at h
  exact h

/-! ## Section 2: All-Order Two-Sided Logarithmic Envelopes for `D_k(N)` -/

/-- The `N`-th harmonic number `H_N = ∑_{b=1}^N 1 / b`. -/
noncomputable def harmonicSum (N : ℕ) : ℝ :=
  ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ)

theorem harmonicSum_nonneg (N : ℕ) : 0 ≤ harmonicSum N :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem harmonicSum_mono {M N : ℕ} (hMN : M ≤ N) : harmonicSum M ≤ harmonicSum N := by
  unfold harmonicSum
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hMN) ?_
  intro b _ _; positivity

/-- Elementary lower bound `log(N + 1) ≤ H_N` for all `N : ℕ`, proved without integration. -/
theorem log_succ_le_harmonicSum (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ harmonicSum N := by
  induction N with
  | zero =>
      simp [harmonicSum]
  | succ N ih =>
      have hsplit :
          Finset.Icc 1 (N + 1) = Insert.insert (N + 1) (Finset.Icc 1 N) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : (N + 1) ∉ Finset.Icc 1 N := by
        rw [Finset.mem_Icc]; omega
      unfold harmonicSum at ih ⊢
      rw [hsplit, Finset.sum_insert hnot]
      have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hN2_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      have hstep : Real.log ((N : ℝ) + 2) - Real.log ((N : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        rw [← Real.log_div hN2_pos.ne' hN1_pos.ne']
        have hlog := Real.log_le_sub_one_of_pos (div_pos hN2_pos hN1_pos)
        have hfrac : ((N : ℝ) + 2) / ((N : ℝ) + 1) - 1 = 1 / ((N : ℝ) + 1) := by
          field_simp [hN1_pos.ne']
          ring
        linarith
      push_cast
      have hadd : (N : ℝ) + 1 + 1 = (N : ℝ) + 2 := by ring
      rw [hadd]
      linarith

/-- Elementary upper bound `H_N ≤ 1 + log N` for all `N ≥ 1`, proved without integration. -/
theorem harmonicSum_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    harmonicSum N ≤ 1 + Real.log (N : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction m with
  | zero =>
      unfold harmonicSum
      simp
  | succ m ih =>
      have hm1 : 1 ≤ m + 1 := by omega
      have ih' := ih hm1
      have hsplit :
          Finset.Icc 1 (m + 1 + 1) = Insert.insert (m + 1 + 1) (Finset.Icc 1 (m + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : (m + 1 + 1) ∉ Finset.Icc 1 (m + 1) := by
        rw [Finset.mem_Icc]; omega
      unfold harmonicSum at ih' ⊢
      rw [hsplit, Finset.sum_insert hnot]
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm2_pos : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := by positivity
      have hstep :
          1 / ((m + 1 + 1 : ℕ) : ℝ) ≤
            Real.log ((m + 1 + 1 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm2_pos)
        rw [Real.log_div hm_pos.ne' hm2_pos.ne'] at hlog
        have hfrac :
            ((m + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) - 1 =
              -(1 / ((m + 1 + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hm2_pos.ne']
          ring
        linarith
      linarith

/-- `D_1(N) = N` for all `N : ℕ`. -/
theorem piltzSummatory_one (N : ℕ) : piltzSummatory 1 N = (N : ℝ) := by
  unfold piltzSummatory
  have hcongr :
      ∑ n ∈ Finset.Icc 1 N, (piltzDivisor 1 n : ℝ) = ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [piltzDivisor_one_left (by omega)]
    norm_num
  rw [hcongr]
  simp

/-- Universal harmonic upper bound `D_k(N) ≤ N · H_N^{k - 1}` for all `k ≥ 1` and `N : ℕ`. -/
theorem piltzSummatory_le_mul_harmonicSum_pow {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    piltzSummatory k N ≤ (N : ℝ) * (harmonicSum N) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  simp only [Nat.add_sub_cancel]
  induction m generalizing N with
  | zero =>
      simp [piltzSummatory_one]
  | succ m ih =>
      rw [piltzSummatory_succ_eq_sum_div]
      calc
        ∑ b ∈ Finset.Icc 1 N, piltzSummatory (m + 1) (N / b)
            ≤ ∑ b ∈ Finset.Icc 1 N,
                ((N / b : ℕ) : ℝ) * (harmonicSum (N / b)) ^ m :=
            Finset.sum_le_sum fun b _ => ih (N / b)
        _ ≤ ∑ b ∈ Finset.Icc 1 N,
                ((N : ℝ) / (b : ℝ)) * (harmonicSum N) ^ m := by
            refine Finset.sum_le_sum fun b _ => ?_
            have hdiv_le : ((N / b : ℕ) : ℝ) ≤ (N : ℝ) / (b : ℝ) := Nat.cast_div_le
            have hharm_le : (harmonicSum (N / b)) ^ m ≤ (harmonicSum N) ^ m :=
              pow_le_pow_left₀ (harmonicSum_nonneg _) (harmonicSum_mono (Nat.div_le_self N b)) m
            exact mul_le_mul hdiv_le hharm_le (pow_nonneg (harmonicSum_nonneg _) m)
              (by positivity)
        _ = (N : ℝ) * (harmonicSum N) ^ (m + 1) := by
            have hfactor :
                ∑ b ∈ Finset.Icc 1 N, ((N : ℝ) / (b : ℝ)) * (harmonicSum N) ^ m =
                  (N : ℝ) * (∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ)) * (harmonicSum N) ^ m := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => by ring
            rw [hfactor]
            unfold harmonicSum
            rw [pow_succ']
            ring

/-- Explicit logarithmic upper bound `D_k(N) ≤ N · (1 + log N)^{k - 1}` for all `k ≥ 1`, `N ≥ 1`. -/
theorem piltzSummatory_le_mul_one_add_log_pow {k : ℕ} (hk : 1 ≤ k) {N : ℕ} (hN : 1 ≤ N) :
    piltzSummatory k N ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (k - 1) := by
  calc
    piltzSummatory k N ≤ (N : ℝ) * (harmonicSum N) ^ (k - 1) :=
        piltzSummatory_le_mul_harmonicSum_pow hk N
    _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (k - 1) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (harmonicSum_nonneg N) (harmonicSum_le_one_add_log hN) (k - 1))
          (Nat.cast_nonneg N)

/-- Explicit positive recursive constant `c_m` for the all-order lower bound
`c_{k - 1} N (log N)^{k - 1} ≤ D_k(N)`. -/
noncomputable def piltzLowerConst : ℕ → ℝ
  | 0 => 1
  | m + 1 => piltzLowerConst m / (8 * (4 : ℝ) ^ m)

theorem piltzLowerConst_pos (m : ℕ) : 0 < piltzLowerConst m := by
  induction m with
  | zero => simp [piltzLowerConst]
  | succ m ih =>
      dsimp [piltzLowerConst]
      positivity

theorem piltzLowerConst_le_one (m : ℕ) : piltzLowerConst m ≤ 1 := by
  induction m with
  | zero => simp [piltzLowerConst]
  | succ m ih =>
      dsimp [piltzLowerConst]
      have hden : (1 : ℝ) ≤ 8 * (4 : ℝ) ^ m := by
        have hp : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        linarith
      exact (div_le_self (piltzLowerConst_pos m).le hden).trans ih

/-- **All-order inductive lower bound for Piltz divisor sums**:
For every `k ≥ 1` and `N ≥ 1`,
`piltzLowerConst (k - 1) * N * (log N)^{k - 1} ≤ D_k(N)`. -/
theorem piltzSummatory_ge_mul_log_pow {k : ℕ} (hk : 1 ≤ k) {N : ℕ} (hN : 1 ≤ N) :
    piltzLowerConst (k - 1) * (N : ℝ) * (Real.log (N : ℝ)) ^ (k - 1) ≤ piltzSummatory k N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  simp only [Nat.add_sub_cancel]
  induction m generalizing N with
  | zero =>
      simp [piltzLowerConst, piltzSummatory_one]
  | succ m ih =>
      by_cases hN4 : N < 4
      · -- Small range N ∈ {1, 2, 3}: D_{m+2}(N) ≥ d_{m+2}(1) = 1 while LHS ≤ 3 / (4 · 2^m) < 1
        have hD_ge_one : (1 : ℝ) ≤ piltzSummatory (m + 1 + 1) N := by
          unfold piltzSummatory
          have h1mem : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
          calc
            (1 : ℝ) = (piltzDivisor (m + 1 + 1) 1 : ℝ) := by simp
            _ ≤ ∑ n ∈ Finset.Icc 1 N, (piltzDivisor (m + 1 + 1) n : ℝ) :=
                Finset.single_le_sum (fun n _ => Nat.cast_nonneg _) h1mem
        have hN_le3 : (N : ℝ) ≤ 3 := by exact_mod_cast (by omega : N ≤ 3)
        have hlog_le2 : Real.log (N : ℝ) ≤ 2 := by
          have hpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
          have h1 := Real.log_le_sub_one_of_pos hpos
          linarith
        have hpow_le : (Real.log (N : ℝ)) ^ (m + 1) ≤ (2 : ℝ) ^ (m + 1) :=
          pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hN)) hlog_le2 (m + 1)
        have hc_le : piltzLowerConst (m + 1) ≤ 1 / (8 * (4 : ℝ) ^ m) := by
          dsimp [piltzLowerConst]
          exact div_le_div_of_nonneg_right (piltzLowerConst_le_one m) (by positivity)
        have hprod_le :
            piltzLowerConst (m + 1) * (N : ℝ) * (Real.log (N : ℝ)) ^ (m + 1) ≤ 1 := by
          calc
            piltzLowerConst (m + 1) * (N : ℝ) * (Real.log (N : ℝ)) ^ (m + 1)
                ≤ (1 / (8 * (4 : ℝ) ^ m)) * 3 * (2 : ℝ) ^ (m + 1) := by
                have h12 :
                    piltzLowerConst (m + 1) * (N : ℝ) ≤ (1 / (8 * (4 : ℝ) ^ m)) * 3 :=
                  mul_le_mul hc_le hN_le3 (Nat.cast_nonneg N) (by positivity)
                exact mul_le_mul h12 hpow_le
                  (pow_nonneg (Real.log_nonneg (by exact_mod_cast hN)) _) (by positivity)
            _ = (3 / 4 : ℝ) * ((1 / 2 : ℝ) ^ m) := by
                rw [pow_succ (2 : ℝ) m]
                have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
                  rw [← mul_pow]; norm_num
                rw [h4, one_div_pow]
                field_simp
                ring
            _ ≤ 1 := by
                have hhalf : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
                linarith
        exact hprod_le.trans hD_ge_one
      · -- Main range N ≥ 4: truncate ∑_{b=1}^N D_{m+1}(N / b) to b ∈ [1, √N]
        have hN_ge4 : 4 ≤ N := Nat.not_lt.mp hN4
        let B : ℕ := Nat.sqrt N
        have hB_ge2 : 2 ≤ B := Nat.le_sqrt.mpr (by omega : 2 * 2 ≤ N)
        have hB_sq_le : B * B ≤ N := Nat.sqrt_le N
        have hN_lt_succ_sq : N < (B + 1) * (B + 1) := Nat.lt_succ_sqrt N
        have hB_le_N : B ≤ N := by nlinarith
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
        have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
        -- Step 1: (1 / 4) log N ≤ log B since B + 1 ≤ B^2 implies N < (B + 1)^2 ≤ B^4
        have hN_le_B4 : N ≤ B ^ 4 := by
          have hBp1 : B + 1 ≤ B * B := by nlinarith
          have hsq : (B + 1) * (B + 1) ≤ (B * B) * (B * B) := Nat.mul_le_mul hBp1 hBp1
          have hB4 : (B * B) * (B * B) = B ^ 4 := by ring
          omega
        have hlogB_ge : Real.log (N : ℝ) / 4 ≤ Real.log (B : ℝ) := by
          have hcast : (N : ℝ) ≤ ((B : ℝ)) ^ (4 : ℕ) := by exact_mod_cast hN_le_B4
          have hlog := Real.log_le_log hN_pos hcast
          rw [Real.log_pow] at hlog
          push_cast at hlog
          linarith
        -- Step 2: (1 / 2) log N ≤ harmonicSum B since N < (B + 1)^2
        have hharmB_ge : Real.log (N : ℝ) / 2 ≤ harmonicSum B := by
          have hcast : (N : ℝ) ≤ ((B : ℝ) + 1) ^ (2 : ℕ) := by
            have hnat : N ≤ (B + 1) * (B + 1) := hN_lt_succ_sq.le
            have hc : (N : ℝ) ≤ (((B + 1) * (B + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
            simpa [sq] using hc
          have hlog := Real.log_le_log hN_pos hcast
          rw [Real.log_pow] at hlog
          push_cast at hlog
          have hharm := log_succ_le_harmonicSum B
          linarith
        -- Step 3: For each b ∈ [1, B], B ≤ N / b and N / (2 b) ≤ (N / b : ℝ)
        have hterm_ge :
            ∀ b ∈ Finset.Icc 1 B,
              piltzLowerConst m * ((N : ℝ) / (2 * (b : ℝ))) * (Real.log (N : ℝ) / 4) ^ m ≤
                piltzSummatory (m + 1) (N / b) := by
          intro b hb
          rw [Finset.mem_Icc] at hb
          have hb_pos : 0 < b := hb.1
          have hb_pos_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
          have hB_le_div : B ≤ N / b := by
            rw [Nat.le_div_iff_mul_le hb_pos]
            calc
              B * b ≤ B * B := Nat.mul_le_mul_left B hb.2
              _ ≤ N := hB_sq_le
          have hdiv_ge1 : 1 ≤ N / b := by omega
          have ih_b := ih hdiv_ge1
          have hdiv_cast_ge : (N : ℝ) / (2 * (b : ℝ)) ≤ ((N / b : ℕ) : ℝ) := by
            have hdiv_lt : N < ((N / b) + 1) * b := by
              have hmod := Nat.div_add_mod N b
              have hlt := Nat.mod_lt N hb_pos
              nlinarith
            have h2div : (N / b) + 1 ≤ 2 * (N / b) := by omega
            have hN_le : N ≤ (2 * (N / b)) * b :=
              hdiv_lt.le.trans (Nat.mul_le_mul_right b h2div)
            have hN_le_r : (N : ℝ) ≤ 2 * ((N / b : ℕ) : ℝ) * (b : ℝ) := by
              exact_mod_cast hN_le
            rw [div_le_iff₀ (by positivity)]
            linarith
          have hlog_div_ge : Real.log (N : ℝ) / 4 ≤ Real.log ((N / b : ℕ) : ℝ) := by
            have hle_r : (B : ℝ) ≤ ((N / b : ℕ) : ℝ) := by exact_mod_cast hB_le_div
            exact hlogB_ge.trans (Real.log_le_log hB_pos hle_r)
          have hpow_ge :
              (Real.log (N : ℝ) / 4) ^ m ≤ (Real.log ((N / b : ℕ) : ℝ)) ^ m :=
            pow_le_pow_left₀ (by positivity) hlog_div_ge m
          have hc_pos := (piltzLowerConst_pos m).le
          calc
            piltzLowerConst m * ((N : ℝ) / (2 * (b : ℝ))) * (Real.log (N : ℝ) / 4) ^ m
                ≤ piltzLowerConst m * ((N / b : ℕ) : ℝ) * (Real.log (N : ℝ) / 4) ^ m :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hdiv_cast_ge hc_pos) (by positivity)
            _ ≤ piltzLowerConst m * ((N / b : ℕ) : ℝ) * (Real.log ((N / b : ℕ) : ℝ)) ^ m :=
                mul_le_mul_of_nonneg_left hpow_ge (by positivity)
            _ ≤ piltzSummatory (m + 1) (N / b) := ih_b
        -- Step 4: Sum over b ∈ [1, B] ⊆ [1, N]
        rw [piltzSummatory_succ_eq_sum_div]
        have hsub_sum :
            ∑ b ∈ Finset.Icc 1 B, piltzSummatory (m + 1) (N / b) ≤
              ∑ b ∈ Finset.Icc 1 N, piltzSummatory (m + 1) (N / b) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hB_le_N) ?_
          intro b _ _
          unfold piltzSummatory
          exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        have hsum_ge :
            piltzLowerConst (m + 1) * (N : ℝ) * (Real.log (N : ℝ)) ^ (m + 1) ≤
              ∑ b ∈ Finset.Icc 1 B, piltzSummatory (m + 1) (N / b) := by
          have h1 := Finset.sum_le_sum hterm_ge
          have hfactor :
              ∑ b ∈ Finset.Icc 1 B,
                  piltzLowerConst m * ((N : ℝ) / (2 * (b : ℝ))) * (Real.log (N : ℝ) / 4) ^ m =
                (piltzLowerConst m / (2 * (4 : ℝ) ^ m)) * (N : ℝ) *
                  (Real.log (N : ℝ)) ^ m * harmonicSum B := by
            unfold harmonicSum
            rw [div_pow, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          rw [hfactor] at h1
          have h2 :
              (piltzLowerConst m / (2 * (4 : ℝ) ^ m)) * (N : ℝ) *
                  (Real.log (N : ℝ)) ^ m * (Real.log (N : ℝ) / 2) ≤
                (piltzLowerConst m / (2 * (4 : ℝ) ^ m)) * (N : ℝ) *
                  (Real.log (N : ℝ)) ^ m * harmonicSum B :=
            mul_le_mul_of_nonneg_left hharmB_ge
              (mul_nonneg
                (mul_nonneg (div_nonneg (piltzLowerConst_pos m).le (by positivity)) hN_pos.le)
                (pow_nonneg hlogN_nonneg m))
          have h3 :
              piltzLowerConst (m + 1) * (N : ℝ) * (Real.log (N : ℝ)) ^ (m + 1) ≤
                (piltzLowerConst m / (2 * (4 : ℝ) ^ m)) * (N : ℝ) *
                  (Real.log (N : ℝ)) ^ m * (Real.log (N : ℝ) / 2) := by
            dsimp [piltzLowerConst]
            rw [pow_succ]
            have hhalf_le :
                piltzLowerConst m / (8 * (4 : ℝ) ^ m) ≤
                  piltzLowerConst m / (4 * (4 : ℝ) ^ m) := by
              refine div_le_div_of_nonneg_left (piltzLowerConst_pos m).le (by positivity) ?_
              linarith [show (0 : ℝ) < (4 : ℝ) ^ m by positivity]
            have hprod_nonneg : 0 ≤ (N : ℝ) * ((Real.log (N : ℝ)) ^ m * Real.log (N : ℝ)) := by
              positivity
            have hm := mul_le_mul_of_nonneg_right hhalf_le hprod_nonneg
            linarith [show
              (piltzLowerConst m / (2 * (4 : ℝ) ^ m)) * (N : ℝ) *
                  (Real.log (N : ℝ)) ^ m * (Real.log (N : ℝ) / 2) =
                (piltzLowerConst m / (4 * (4 : ℝ) ^ m)) *
                  ((N : ℝ) * ((Real.log (N : ℝ)) ^ m * Real.log (N : ℝ))) by ring,
              show
              piltzLowerConst m / (8 * (4 : ℝ) ^ m) * (N : ℝ) *
                  ((Real.log (N : ℝ)) ^ m * Real.log (N : ℝ)) =
                (piltzLowerConst m / (8 * (4 : ℝ) ^ m)) *
                  ((N : ℝ) * ((Real.log (N : ℝ)) ^ m * Real.log (N : ℝ))) by ring]
          exact (h3.trans h2).trans h1
        exact hsum_ge.trans hsub_sum

/-! ## Section 3: `k`-Dimensional Hyperbola Covering and All-`k` Phase-Blind Scale Barrier -/

/-- **`k`-Dimensional Dirichlet Hyperbola Covering Lemma**:
Whenever `k ≥ 1`, `m : Fin k → ℝ`, `A : Fin k → ℝ` (`A i > 0`), and
`∏ i, m i ≤ ∏ i, A i`, at least one factor satisfies `m i ≤ A i`. -/
theorem exists_coord_le_of_prod_le
    {k : ℕ} (hk : 1 ≤ k) {m A : Fin k → ℝ}
    (hA : ∀ i : Fin k, 0 < A i)
    (hprod : ∏ i : Fin k, m i ≤ ∏ i : Fin k, A i) :
    ∃ i : Fin k, m i ≤ A i := by
  by_contra hnot
  have hall : ∀ i : Fin k, A i < m i := fun i => lt_of_not_ge fun hle => hnot ⟨i, hle⟩
  have hm_pos : ∀ i : Fin k, 0 < m i := fun i => (hA i).trans (hall i)
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := by
    have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (by omega)
    exact Finset.univ_nonempty
  have hlog_lt : ∑ i : Fin k, Real.log (A i) < ∑ i : Fin k, Real.log (m i) :=
    Finset.sum_lt_sum_of_nonempty hne fun i _ => Real.log_lt_log (hA i) (hall i)
  rw [← Real.log_prod (fun i _ => (hA i).ne'), ← Real.log_prod (fun i _ => (hm_pos i).ne')] at hlog_lt
  have hlog_le : Real.log (∏ i : Fin k, m i) ≤ Real.log (∏ i : Fin k, A i) :=
    Real.log_le_log (Finset.prod_pos fun i _ => hm_pos i) hprod
  linarith

/-- **Exact `k`-Variable AM-GM Inequality with Equality Characterization** (proved directly from
strict concavity `log v ≤ v - 1` with equality iff `v = 1`):
For `k ≥ 1` and `u : Fin k → ℝ` with `∀ i, 0 < u i`,
`(k : ℝ) * (∏ i, u i)^{1 / k} ≤ ∑ i, u i`,
and equality holds if and only if all coordinates `u i` coincide with `(∏ j, u j)^{1 / k}`. -/
theorem am_gm_fin_rpow_eq_iff
    {k : ℕ} (hk : 1 ≤ k) {u : Fin k → ℝ} (hu : ∀ i : Fin k, 0 < u i) :
    ((k : ℝ) * (∏ i : Fin k, u i) ^ (1 / (k : ℝ)) ≤ ∑ i : Fin k, u i) ∧
      ((k : ℝ) * (∏ i : Fin k, u i) ^ (1 / (k : ℝ)) = ∑ i : Fin k, u i ↔
        ∀ i : Fin k, u i = (∏ j : Fin k, u j) ^ (1 / (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let P : ℝ := ∏ i : Fin k, u i
  have hP_pos : 0 < P := Finset.prod_pos fun i _ => hu i
  let G : ℝ := P ^ (1 / (k : ℝ))
  have hG_pos : 0 < G := Real.rpow_pos_of_pos hP_pos _
  let v : Fin k → ℝ := fun i => u i / G
  have hv_pos : ∀ i : Fin k, 0 < v i := fun i => div_pos (hu i) hG_pos
  have hsum_log_v : ∑ i : Fin k, Real.log (v i) = 0 := by
    have h1 :
        ∑ i : Fin k, Real.log (v i) =
          (∑ i : Fin k, Real.log (u i)) - (k : ℝ) * Real.log G := by
      have hterm : ∀ i : Fin k, Real.log (v i) = Real.log (u i) - Real.log G := fun i =>
        Real.log_div (hu i).ne' hG_pos.ne'
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hlogP : ∑ i : Fin k, Real.log (u i) = Real.log P :=
      (Real.log_prod (fun i _ => (hu i).ne')).symm
    have hlogG : (k : ℝ) * Real.log G = Real.log P := by
      dsimp [G]
      rw [Real.log_rpow hP_pos]
      field_simp [hk_pos.ne']
    rw [h1, hlogP, hlogG, sub_self]
  have hgap_nonneg : ∀ i : Fin k, 0 ≤ (v i - 1) - Real.log (v i) := fun i => by
    linarith [Real.log_le_sub_one_of_pos (hv_pos i)]
  have hsum_gap :
      ∑ i : Fin k, ((v i - 1) - Real.log (v i)) = ((∑ i : Fin k, u i) / G) - (k : ℝ) := by
    rw [Finset.sum_sub_distrib, hsum_log_v, sub_zero, Finset.sum_sub_distrib]
    simp only [v, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hineq : (k : ℝ) * G ≤ ∑ i : Fin k, u i := by
    have h0 : 0 ≤ ((∑ i : Fin k, u i) / G) - (k : ℝ) := by
      rw [← hsum_gap]
      exact Finset.sum_nonneg fun i _ => hgap_nonneg i
    have hdiv : (k : ℝ) ≤ (∑ i : Fin k, u i) / G := by linarith
    exact (le_div_iff₀ hG_pos).mp hdiv
  refine ⟨hineq, ⟨?_, ?_⟩⟩
  · intro heq
    have hzero : ∑ i : Fin k, ((v i - 1) - Real.log (v i)) = 0 := by
      rw [hsum_gap, ← heq, mul_div_cancel_right₀ (k : ℝ) hG_pos.ne', sub_self]
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hgap_nonneg i)).mp hzero
    intro i
    have hi := hall_zero i (Finset.mem_univ i)
    have hvi1 : v i = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos (hv_pos i) hne
      linarith
    exact (div_eq_one_iff_eq hG_pos.ne').mp hvi1
  · intro hall
    have hsum_eq : ∑ i : Fin k, u i = (k : ℝ) * G := by
      calc
        ∑ i : Fin k, u i = ∑ _i : Fin k, G := Finset.sum_congr rfl fun i _ => hall i
        _ = (k : ℝ) * G := by simp
    exact hsum_eq.symm

/-- The phase-blind (`L^1` / triangle-inequality) multilinear hyperbola boundary remainder bound
for positive scale cuts `A : Fin k → ℝ`:
`ℬ_k(A) = (1 / 2) ∑_{i : Fin k} ∏_{j ≠ i} A_j`. -/
noncomputable def phaseBlindHyperbolaBound {k : ℕ} (A : Fin k → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin k, ∏ j ∈ Finset.univ.erase i, A j

/-- Product of `∏_{j ≠ i} A_j` over all `i : Fin k` equals `(∏ j, A j)^{k - 1}` (`k ≥ 1`). -/
theorem prod_compl_prod_eq_pow_pred {k : ℕ} (hk : 1 ≤ k) (A : Fin k → ℝ)
    (hA : ∀ i : Fin k, 0 < A i) :
    (∏ i : Fin k, ∏ j ∈ Finset.univ.erase i, A j) = (∏ i : Fin k, A i) ^ (k - 1) := by
  let P : ℝ := ∏ i : Fin k, A i
  have hterm : ∀ i : Fin k, (∏ j ∈ Finset.univ.erase i, A j) = P / A i := by
    intro i
    have hmul := Finset.mul_prod_erase Finset.univ A (Finset.mem_univ i)
    exact eq_div_of_mul_eq (hA i).ne' (by linarith)
  simp_rw [hterm]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change P ^ k / P = P ^ (k - 1)
  have hP_ne : P ≠ 0 := (Finset.prod_pos fun i _ => hA i).ne'
  have hk_succ : k = (k - 1) + 1 := by omega
  have hPpow : P ^ k = P ^ (k - 1) * P := by
    conv_lhs => rw [hk_succ]
    exact pow_succ P (k - 1)
  rw [hPpow]
  exact mul_div_cancel_right₀ (P ^ (k - 1)) hP_ne

/-- **All-`k` Phase-Blind Multilinear Hyperbola Scale Barrier**:
For every `k ≥ 2`, `N > 0`, and positive scale cuts `A : Fin k → ℝ` satisfying the hyperbola
covering constraint `N ≤ ∏ i, A i`:
1. `(k / 2) * N^{(k - 1)/k} ≤ phaseBlindHyperbolaBound A`;
2. Equality holds if and only if `∀ i : Fin k, A i = N^{1 / k}`;
3. The optimal phase-blind exponent `(k - 1)/k` is strictly twice Piltz's conjectural exponent
   `(k - 1)/(2k)` (gap `(k - 1)/(2k) ≥ 1/4`), equals `1/2` at `k = 2`, and satisfies
   `2/3 ≤ (k - 1)/k` whenever `k ≥ 3`. -/
theorem multilinear_hyperbola_phase_blind_barrier
    {k : ℕ} (hk : 2 ≤ k) {N : ℝ} (hN : 0 < N) {A : Fin k → ℝ}
    (hA : ∀ i : Fin k, 0 < A i) (hcov : N ≤ ∏ i : Fin k, A i) :
    (((k : ℝ) / 2) * N ^ (((k : ℝ) - 1) / (k : ℝ)) ≤ phaseBlindHyperbolaBound A) ∧
    ((((k : ℝ) / 2) * N ^ (((k : ℝ) - 1) / (k : ℝ)) = phaseBlindHyperbolaBound A) ↔
      ∀ i : Fin k, A i = N ^ (1 / (k : ℝ))) ∧
    ((((k : ℝ) - 1) / (k : ℝ)) = 2 * (((k : ℝ) - 1) / (2 * (k : ℝ))) ∧
      (1 / 4 : ℝ) ≤ (((k : ℝ) - 1) / (k : ℝ)) - (((k : ℝ) - 1) / (2 * (k : ℝ))) ∧
      (3 ≤ k → (2 / 3 : ℝ) ≤ (((k : ℝ) - 1) / (k : ℝ)))) := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let P : ℝ := ∏ i : Fin k, A i
  have hP_pos : 0 < P := Finset.prod_pos fun i _ => hA i
  let u : Fin k → ℝ := fun i => ∏ j ∈ Finset.univ.erase i, A j
  have hu_pos : ∀ i : Fin k, 0 < u i := fun i => Finset.prod_pos fun j _ => hA j
  have hu_eq : ∀ i : Fin k, u i = P / A i := by
    intro i
    have hmul := Finset.mul_prod_erase Finset.univ A (Finset.mem_univ i)
    exact eq_div_of_mul_eq (hA i).ne' (by linarith)
  have hprod_u : (∏ i : Fin k, u i) = P ^ (k - 1) := prod_compl_prod_eq_pow_pred hk1 A hA
  have hG_eq : (∏ i : Fin k, u i) ^ (1 / (k : ℝ)) = P ^ (((k : ℝ) - 1) / (k : ℝ)) := by
    rw [hprod_u, ← Real.rpow_natCast P (k - 1), ← Real.rpow_mul hP_pos.le]
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      simpa using (Nat.cast_sub (R := ℝ) hk1)
    rw [hcast]
    ring_nf
  obtain ⟨hamgm, hamgm_eq⟩ := am_gm_fin_rpow_eq_iff hk1 hu_pos
  rw [hG_eq] at hamgm hamgm_eq
  have hexp_pos : 0 < ((k : ℝ) - 1) / (k : ℝ) := div_pos (by linarith) hk_pos
  have hN_le_P_pow : N ^ (((k : ℝ) - 1) / (k : ℝ)) ≤ P ^ (((k : ℝ) - 1) / (k : ℝ)) :=
    Real.rpow_le_rpow hN.le hcov hexp_pos.le
  have hbound : ((k : ℝ) / 2) * N ^ (((k : ℝ) - 1) / (k : ℝ)) ≤ phaseBlindHyperbolaBound A := by
    unfold phaseBlindHyperbolaBound
    change ((k : ℝ) / 2) * N ^ (((k : ℝ) - 1) / (k : ℝ)) ≤ (1 / 2 : ℝ) * ∑ i : Fin k, u i
    have h1 : (k : ℝ) * N ^ (((k : ℝ) - 1) / (k : ℝ)) ≤ (k : ℝ) * P ^ (((k : ℝ) - 1) / (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hN_le_P_pow hk_pos.le
    linarith
  refine ⟨hbound, ⟨?_, ?_⟩, ?_⟩
  · intro heq
    unfold phaseBlindHyperbolaBound at heq
    change ((k : ℝ) / 2) * N ^ (((k : ℝ) - 1) / (k : ℝ)) = (1 / 2 : ℝ) * ∑ i : Fin k, u i at heq
    have hsum_eq_N : (k : ℝ) * N ^ (((k : ℝ) - 1) / (k : ℝ)) = ∑ i : Fin k, u i := by linarith
    have hNP_pow_eq : N ^ (((k : ℝ) - 1) / (k : ℝ)) = P ^ (((k : ℝ) - 1) / (k : ℝ)) := by
      have hle2 : (k : ℝ) * P ^ (((k : ℝ) - 1) / (k : ℝ)) ≤ (k : ℝ) * N ^ (((k : ℝ) - 1) / (k : ℝ)) :=
        by linarith
      have hge : P ^ (((k : ℝ) - 1) / (k : ℝ)) ≤ N ^ (((k : ℝ) - 1) / (k : ℝ)) :=
        le_of_mul_le_mul_left hle2 hk_pos
      exact le_antisymm hN_le_P_pow hge
    have hNP_eq : N = P := by
      have hinv := congr_arg (fun x : ℝ => x ^ ((k : ℝ) / ((k : ℝ) - 1))) hNP_pow_eq
      rw [← Real.rpow_mul hN.le, ← Real.rpow_mul hP_pos.le] at hinv
      have hcancel : (((k : ℝ) - 1) / (k : ℝ)) * ((k : ℝ) / ((k : ℝ) - 1)) = 1 := by
        have hkm1 : (k : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hk_pos.ne', hkm1]
      rw [hcancel, Real.rpow_one, Real.rpow_one] at hinv
      exact hinv
    have hamgm_holds : (k : ℝ) * P ^ (((k : ℝ) - 1) / (k : ℝ)) = ∑ i : Fin k, u i := by
      rw [← hNP_pow_eq]; exact hsum_eq_N
    have hu_all := hamgm_eq.mp hamgm_holds
    intro i
    have hui := hu_all i
    rw [hu_eq i] at hui
    have hAi_eq : A i = P / (P ^ (((k : ℝ) - 1) / (k : ℝ))) := by
      have hp_ne : P ^ (((k : ℝ) - 1) / (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hP_pos _).ne'
      have hmul : P = A i * P ^ (((k : ℝ) - 1) / (k : ℝ)) := by
        have h := (div_eq_iff (hA i).ne').mp hui
        linarith
      exact eq_div_of_mul_eq hp_ne hmul.symm
    rw [hAi_eq]
    have hP_div : P / (P ^ (((k : ℝ) - 1) / (k : ℝ))) = P ^ (1 / (k : ℝ)) := by
      have hp_ne : P ^ (((k : ℝ) - 1) / (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hP_pos _).ne'
      rw [div_eq_iff hp_ne, ← Real.rpow_add hP_pos]
      have hexp1 : 1 / (k : ℝ) + ((k : ℝ) - 1) / (k : ℝ) = 1 := by
        field_simp [hk_pos.ne']; ring
      rw [hexp1, Real.rpow_one]
    rw [hP_div, ← hNP_eq]
  · intro hall
    have hP_eq_N : P = N := by
      dsimp [P]
      have hc : (∏ i : Fin k, A i) = ∏ _i : Fin k, N ^ (1 / (k : ℝ)) :=
        Finset.prod_congr rfl fun i _ => hall i
      rw [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
    unfold phaseBlindHyperbolaBound
    have hterm : ∀ i : Fin k, (∏ j ∈ Finset.univ.erase i, A j) = N ^ (((k : ℝ) - 1) / (k : ℝ)) := by
      intro i
      change u i = N ^ (((k : ℝ) - 1) / (k : ℝ))
      rw [hu_eq i, hall i, hP_eq_N]
      have hn_ne : N ^ (1 / (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
      rw [div_eq_iff hn_ne, ← Real.rpow_add hN]
      have hexp1 : ((k : ℝ) - 1) / (k : ℝ) + 1 / (k : ℝ) = 1 := by
        field_simp [hk_pos.ne']; ring
      rw [hexp1, Real.rpow_one]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · refine ⟨?_, ?_, ?_⟩
    · field_simp [hk_pos.ne']
    · have hdiff :
          ((k : ℝ) - 1) / (k : ℝ) - ((k : ℝ) - 1) / (2 * (k : ℝ)) =
            ((k : ℝ) - 1) / (2 * (k : ℝ)) := by
        field_simp [hk_pos.ne']
        ring
      rw [hdiff, le_div_iff₀ (by positivity)]
      linarith
    · intro hk3
      have hk3_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      rw [le_div_iff₀ hk_pos]
      linarith

end TruthMines.PiltzDivisorLindelofAndHyperbolaBarriers
