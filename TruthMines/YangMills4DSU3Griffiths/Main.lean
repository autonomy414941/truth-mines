module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import TruthMines.YangMills4DSU3Griffiths.TraceReduction

/-!
# Disproof of Non-Abelian Griffiths' First and Second Inequalities in 4D `SU(3)` Lattice Yang–Mills Theory

Proves the unconditional finite-volume counterexample theorem `su3_4d_griffiths_disproof` on 4D
periodic hypercubic tori `(ℤ / M ℤ)⁴` for all lattice sizes `M ≥ 63`:

1. `witnessLoop M` is a non-self-intersecting 62-link simple closed lattice loop on `(ℤ / M ℤ)⁴`.
2. **Disproof of Non-Abelian Griffiths' First and Second Inequalities**: there exists a
   finite-volume threshold `β₀ > 0` (depending on `M`) such that for every inverse coupling
   `β ∈ (0, β₀)`,
   - `⟨(1 / 3) Re Tr(U_γ)⟩_{3, M, β} < 0` (Griffiths' first inequality fails),
   - `(d / dβ) ⟨(1 / 3) Re Tr(U_γ)⟩_{3, M, β} < 0` (coupling monotonicity fails), and
   - there exists an elementary plaquette `Q : Plaquette4D M` with
     `Cov_{3, M, β}((1 / 3) Re Tr(U_γ), (1 / 3) Re Tr(U_Q)) < 0` (Griffiths' second inequality fails).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DSU3Griffiths

open MeasureTheory Finset
open scoped BigOperators

/-! ## Section 1: Elementary Taylor Remainder Bound for `Real.exp` and Strong-Coupling Asymptotics -/

/-- Degree-`n` Taylor polynomial `∑_{k = 0}^n x^k / k!` of `Real.exp`. -/
noncomputable def taylorExp (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), x ^ k / (Nat.factorial k : ℝ)

private theorem taylorExp_zero_arg : ∀ n : ℕ, taylorExp n 0 = 1
  | 0 => by simp [taylorExp]
  | n + 1 => by
    unfold taylorExp
    rw [Finset.sum_range_succ]
    change taylorExp n 0 + 0 ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) = 1
    rw [taylorExp_zero_arg n, zero_pow (Nat.succ_ne_zero n), zero_div, add_zero]

private theorem hasDerivAt_taylorExp_succ :
    ∀ (n : ℕ) (x : ℝ), HasDerivAt (taylorExp (n + 1)) (taylorExp n x) x
  | 0, x => by
    have hfun : taylorExp 1 = fun t : ℝ => 1 + t := by
      funext t
      unfold taylorExp
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp
    have hval : taylorExp 0 x = 1 := by
      unfold taylorExp; simp
    rw [hfun, hval]
    simpa using (hasDerivAt_id x).const_add (1 : ℝ)
  | n + 1, x => by
    have hfun : taylorExp (n + 2) =
        fun t : ℝ => taylorExp (n + 1) t + t ^ (n + 2) / (Nat.factorial (n + 2) : ℝ) := by
      funext t
      unfold taylorExp
      rw [Finset.sum_range_succ _ (n + 2)]
    have hval : taylorExp (n + 1) x =
        taylorExp n x + x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
      unfold taylorExp
      rw [Finset.sum_range_succ _ (n + 1)]
    rw [hfun, hval]
    refine (hasDerivAt_taylorExp_succ n x).add ?_
    have hk_ne : (Nat.factorial (n + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    have hpow : HasDerivAt (fun t : ℝ => t ^ (n + 2)) (((n + 2 : ℕ) : ℝ) * x ^ (n + 1)) x := by
      simpa using hasDerivAt_pow (n + 2) x
    have hdiv := hpow.div_const (Nat.factorial (n + 2) : ℝ)
    convert hdiv using 1
    rw [Nat.factorial_succ (n + 1), Nat.cast_mul]
    have hkp1 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
    field_simp [hk_ne, hkp1]

private theorem abs_sub_le_of_deriv_bound {g : ℝ → ℝ} {g' : ℝ → ℝ}
    (hg : ∀ t : ℝ, HasDerivAt g (g' t) t) (hg0 : g 0 = 0)
    (x : ℝ) {M_bound : ℝ}
    (hbound' : ∀ c : ℝ, |c| ≤ |x| → |g' c| ≤ M_bound) :
    |g x| ≤ |x| * M_bound := by
  let h : ℝ → ℝ := fun s => g (s * x)
  have hh_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt h (g' (s * x) * x) (Set.Icc (0 : ℝ) 1) s := by
    intro s _
    have hs_mul : HasDerivAt (fun t : ℝ => t * x) x s := by
      simpa using (hasDerivAt_id s).mul_const x
    exact ((hg (s * x)).comp s hs_mul).hasDerivWithinAt
  have hh_bound : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖g' (s * x) * x‖ ≤ |x| * M_bound := by
    intro s hs
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    have hs_abs : |s * x| ≤ |x| := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (abs_nonneg x) (le_of_lt hs.2)
    exact mul_le_mul_of_nonneg_left (hbound' (s * x) hs_abs) (abs_nonneg x)
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment_01' hh_deriv hh_bound
  simpa [h, one_mul, zero_mul, hg0, Real.norm_eq_abs] using hseg

/-- Elementary Lagrange-remainder exponential bound `|e^x - ∑_{k=0}^n x^k / k!| ≤ |x|^{n+1} e^{|x|}`. -/
theorem abs_exp_sub_taylorExp_le :
    ∀ (n : ℕ) (x : ℝ),
      |Real.exp x - taylorExp n x| ≤ |x| ^ (n + 1) * Real.exp |x|
  | 0, x => by
    have hg : ∀ t : ℝ, HasDerivAt (fun s => Real.exp s - taylorExp 0 s) (Real.exp t) t := by
      intro t
      have hf0 : (fun s => Real.exp s - taylorExp 0 s) = fun s => Real.exp s - 1 := by
        funext s; simp [taylorExp]
      rw [hf0]
      simpa using (Real.hasDerivAt_exp t).sub_const (1 : ℝ)
    have h0 : Real.exp 0 - taylorExp 0 0 = 0 := by rw [Real.exp_zero, taylorExp_zero_arg, sub_self]
    have hb : ∀ c : ℝ, |c| ≤ |x| → |Real.exp c| ≤ Real.exp |x| := by
      intro c hc
      rw [abs_of_pos (Real.exp_pos c)]
      exact Real.exp_le_exp.mpr ((le_abs_self c).trans hc)
    simpa [pow_one] using abs_sub_le_of_deriv_bound hg h0 x hb
  | n + 1, x => by
    have hg : ∀ t : ℝ, HasDerivAt (fun s => Real.exp s - taylorExp (n + 1) s)
        (Real.exp t - taylorExp n t) t :=
      fun t => (Real.hasDerivAt_exp t).sub (hasDerivAt_taylorExp_succ n t)
    have h0 : Real.exp 0 - taylorExp (n + 1) 0 = 0 := by
      rw [Real.exp_zero, taylorExp_zero_arg, sub_self]
    have hb : ∀ c : ℝ, |c| ≤ |x| →
        |Real.exp c - taylorExp n c| ≤ |x| ^ (n + 1) * Real.exp |x| := by
      intro c hc
      calc
        |Real.exp c - taylorExp n c| ≤ |c| ^ (n + 1) * Real.exp |c| :=
            abs_exp_sub_taylorExp_le n c
        _ ≤ |x| ^ (n + 1) * Real.exp |x| :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg c) hc (n + 1))
              (Real.exp_le_exp.mpr hc) (le_of_lt (Real.exp_pos |c|))
              (pow_nonneg (abs_nonneg x) _)
    have hres := abs_sub_le_of_deriv_bound hg h0 x hb
    calc
      |Real.exp x - taylorExp (n + 1) x| ≤ |x| * (|x| ^ (n + 1) * Real.exp |x|) := hres
      _ = |x| ^ (n + 2) * Real.exp |x| := by rw [← mul_assoc, ← pow_succ']

/-! ## Section 2: Unconditional Strong-Coupling Disproof of Griffiths' First and Second Inequalities -/

/-- For all `M ≥ 63`, there exists an explicit threshold `β₀ > 0` such that on `(0, β₀)`:
1. `wilsonExpectation3 M β (wilsonLoopReal (witnessLoop M)) < 0` (Griffiths I fails),
2. `deriv (fun b => wilsonExpectation3 M b (wilsonLoopReal (witnessLoop M))) β < 0`, and
3. `∃ Q : Plaquette4D M, wilsonCovariance3 M β (wilsonLoopReal (witnessLoop M)) (fun U => plaquetteRealTrace U Q) < 0`
   (Griffiths II fails). -/
theorem strong_coupling_griffiths_disproof {M : ℕ} [NeZero M] (hM : 63 ≤ M) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, 0 < β → β < β₀ →
        wilsonExpectation3 M β (wilsonLoopReal (witnessLoop M)) < 0 ∧
        deriv (fun b : ℝ => wilsonExpectation3 M b (wilsonLoopReal (witnessLoop M))) β < 0 ∧
        ∃ Q : Plaquette4D M,
          wilsonCovariance3 M β (wilsonLoopReal (witnessLoop M))
            (fun U => plaquetteRealTrace U Q) < 0 := by
  have : CompactSpace (GaugeConfig3 M) := Pi.compactSpace
  set f : GaugeConfig3 M → ℝ := wilsonLoopReal (witnessLoop M)
  set H : GaugeConfig3 M → ℝ := totalPlaquetteRealTrace
  have hf_cont : Continuous f := continuous_wilsonLoopReal (witnessLoop M)
  have hH_cont : Continuous H := continuous_totalPlaquetteRealTrace
  obtain ⟨K, hK_def⟩ : ∃ x : ℝ, x = (Fintype.card (Plaquette4D M) : ℝ) + 1 := ⟨_, rfl⟩
  have hK_pos : 0 < K := by rw [hK_def]; positivity
  have hH_le_K : ∀ U : GaugeConfig3 M, |H U| ≤ K := fun U => by
    have h1 := abs_totalPlaquetteRealTrace_le_card U
    rw [hK_def]; dsimp [H] at h1 ⊢; linarith
  obtain ⟨c₀, hc₀_def⟩ : ∃ x : ℝ, x = 1 / (9 * (18 : ℝ) ^ 56) := ⟨_, rfl⟩
  have hc₀_pos : 0 < c₀ := by rw [hc₀_def]; positivity
  obtain ⟨C_err1, hCerr1_def⟩ : ∃ x : ℝ, x = K ^ 57 * Real.exp K := ⟨_, rfl⟩
  have hCerr1_pos : 0 < C_err1 := by
    rw [hCerr1_def]; exact mul_pos (pow_pos hK_pos 57) (Real.exp_pos K)
  obtain ⟨C_err2, hCerr2_def⟩ : ∃ x : ℝ, x = (c₀ + C_err1) * K * Real.exp K := ⟨_, rfl⟩
  have hCerr2_pos : 0 < C_err2 := by
    rw [hCerr2_def]
    exact mul_pos (mul_pos (add_pos hc₀_pos hCerr1_pos) hK_pos) (Real.exp_pos K)
  set β₀ : ℝ := min 1 (min (c₀ / (2 * C_err1)) (14 * c₀ * Real.exp (-K) / C_err2))
  have hβ₀_pos : 0 < β₀ := by
    dsimp [β₀]
    refine lt_min zero_lt_one (lt_min ?_ ?_)
    · exact div_pos hc₀_pos (mul_pos (by norm_num) hCerr1_pos)
    · exact div_pos (mul_pos (mul_pos (by norm_num) hc₀_pos) (Real.exp_pos (-K))) hCerr2_pos
  refine ⟨β₀, hβ₀_pos, fun β hβ_pos hβ_lt => ?_⟩
  have hβ_le_one : β ≤ 1 := le_of_lt (lt_of_lt_of_le hβ_lt (min_le_left _ _))
  have hβ_lt_c1 : β < c₀ / (2 * C_err1) :=
    lt_of_lt_of_le hβ_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hβ_lt_c2 : β < 14 * c₀ * Real.exp (-K) / C_err2 :=
    lt_of_lt_of_le hβ_lt ((min_le_right _ _).trans (min_le_right _ _))
  have hCerr1_β : C_err1 * β < c₀ / 2 := by
    have h1 : β * (2 * C_err1) < c₀ := (lt_div_iff₀ (mul_pos (by norm_num) hCerr1_pos)).mp hβ_lt_c1
    linarith
  have hCerr2_β : C_err2 * β < 14 * c₀ * Real.exp (-K) := by
    have h1 : β * C_err2 < 14 * c₀ * Real.exp (-K) := (lt_div_iff₀ hCerr2_pos).mp hβ_lt_c2
    linarith
  -- Helper continuity & integrability
  have hexp_cont : Continuous (fun U : GaugeConfig3 M => Real.exp (β * H U)) :=
    Real.continuous_exp.comp (continuous_const.mul hH_cont)
  have htay_cont : ∀ n : ℕ, Continuous (fun U : GaugeConfig3 M => taylorExp n (β * H U)) := by
    intro n
    unfold taylorExp
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_const.mul hH_cont).pow k).div_const _
  have hint_c : ∀ {g : GaugeConfig3 M → ℝ}, Continuous g → Integrable g (configHaar3 M) :=
    fun hg => hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- Pointwise bounds on `|β * H U|` and `Real.exp (β * H U)` for `0 < β ≤ 1`
  have hβH_abs : ∀ U : GaugeConfig3 M, |β * H U| ≤ β * K := fun U => by
    rw [abs_mul, abs_of_pos hβ_pos]
    exact mul_le_mul_of_nonneg_left (hH_le_K U) (le_of_lt hβ_pos)
  have hβK_le_K : β * K ≤ K := by nlinarith
  have hexp_abs_le : ∀ U : GaugeConfig3 M, Real.exp |β * H U| ≤ Real.exp K := fun U =>
    Real.exp_le_exp.mpr ((hβH_abs U).trans hβK_le_K)
  -- Step 1: Evaluate `∫ f * taylorExp 56 (β * H)`
  have hItay56 : (∫ U : GaugeConfig3 M, f U * taylorExp 56 (β * H U) ∂(configHaar3 M)) =
      -c₀ * β ^ 56 := by
    have hpt : (fun U : GaugeConfig3 M => f U * taylorExp 56 (β * H U)) =
        fun U => ∑ k ∈ Finset.range 57,
          (β ^ k / (Nat.factorial k : ℝ)) * (f U * (H U) ^ k) := by
      funext U; unfold taylorExp; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow]; ring
    have hsum_int := integral_finsetSum (μ := configHaar3 M) (Finset.range 57)
      (f := fun (k : ℕ) (U : GaugeConfig3 M) =>
        (β ^ k / (Nat.factorial k : ℝ)) * (f U * (H U) ^ k))
      (fun k _ => hint_c (continuous_const.mul (hf_cont.mul (hH_cont.pow k))))
    rw [hpt, hsum_int, Finset.sum_range_succ _ 56]
    have hlow : (∑ k ∈ Finset.range 56,
        ∫ U : GaugeConfig3 M,
          (β ^ k / (Nat.factorial k : ℝ)) * (f U * (H U) ^ k) ∂(configHaar3 M)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [integral_const_mul,
        integral_wilsonLoopReal_mul_pow_eq_zero_of_lt hM (Finset.mem_range.mp hk), mul_zero]
    rw [hlow, zero_add, integral_const_mul, integral_wilsonLoopReal_mul_pow_fifty_six hM]
    have hfac_ne : (Nat.factorial 56 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 56)
    rw [hc₀_def]
    field_simp [hfac_ne]
  -- Step 2: Remainder bound for `N(β) = ∫ f * exp(β * H)`
  obtain ⟨N, hN_def⟩ :
      ∃ x : ℝ, x = ∫ U : GaugeConfig3 M, f U * Real.exp (β * H U) ∂(configHaar3 M) := ⟨_, rfl⟩
  have hN_rem : |N - (-c₀ * β ^ 56)| ≤ C_err1 * β ^ 57 := by
    rw [← hItay56]
    have hsub : N - (∫ U : GaugeConfig3 M, f U * taylorExp 56 (β * H U) ∂(configHaar3 M)) =
        ∫ U : GaugeConfig3 M,
          f U * (Real.exp (β * H U) - taylorExp 56 (β * H U)) ∂(configHaar3 M) := by
      rw [hN_def]
      have h1 := integral_sub (μ := configHaar3 M)
        (f := fun U : GaugeConfig3 M => f U * Real.exp (β * H U))
        (g := fun U : GaugeConfig3 M => f U * taylorExp 56 (β * H U))
        (hint_c (hf_cont.mul hexp_cont)) (hint_c (hf_cont.mul (htay_cont 56)))
      rw [← h1]
      congr 1; funext U; ring
    rw [hsub]
    calc
      |∫ U : GaugeConfig3 M,
          f U * (Real.exp (β * H U) - taylorExp 56 (β * H U)) ∂(configHaar3 M)|
          ≤ ∫ U : GaugeConfig3 M,
              |f U * (Real.exp (β * H U) - taylorExp 56 (β * H U))| ∂(configHaar3 M) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _U : GaugeConfig3 M, (C_err1 * β ^ 57) ∂(configHaar3 M) := by
            refine integral_mono
              (hint_c (hf_cont.mul (hexp_cont.sub (htay_cont 56))).abs)
              (integrable_const _) fun U => ?_
            rw [abs_mul]
            have hf1 : |f U| ≤ 1 := abs_wilsonLoopReal_le_one (witnessLoop M) U
            have hremU : |Real.exp (β * H U) - taylorExp 56 (β * H U)| ≤ C_err1 * β ^ 57 := by
              calc
                |Real.exp (β * H U) - taylorExp 56 (β * H U)|
                    ≤ |β * H U| ^ 57 * Real.exp |β * H U| := abs_exp_sub_taylorExp_le 56 _
                _ ≤ (β * K) ^ 57 * Real.exp K :=
                    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hβH_abs U) 57)
                      (hexp_abs_le U) (le_of_lt (Real.exp_pos _))
                      (pow_nonneg (by positivity) 57)
                _ = C_err1 * β ^ 57 := by rw [hCerr1_def, mul_pow]; ring
            calc
              |f U| * |Real.exp (β * H U) - taylorExp 56 (β * H U)|
                  ≤ 1 * (C_err1 * β ^ 57) :=
                    mul_le_mul hf1 hremU (abs_nonneg _) zero_le_one
              _ = C_err1 * β ^ 57 := one_mul _
      _ = C_err1 * β ^ 57 := by simp [Measure.real, measure_univ]
  have hβ56_pos : 0 < β ^ 56 := pow_pos hβ_pos 56
  have hN_neg : N < 0 := by
    have hupper : N ≤ -c₀ * β ^ 56 + C_err1 * β ^ 57 := by
      have h1 := (abs_le.mp hN_rem).2
      linarith
    have hfactor : -c₀ * β ^ 56 + C_err1 * β ^ 57 = (-c₀ + C_err1 * β) * β ^ 56 := by
      rw [pow_succ]; ring
    rw [hfactor] at hupper
    have hcoef_neg : -c₀ + C_err1 * β < 0 := by linarith
    have hprod_neg : (-c₀ + C_err1 * β) * β ^ 56 < 0 :=
      mul_neg_of_neg_of_pos hcoef_neg hβ56_pos
    linarith
  have hN_abs_le : |N| ≤ (c₀ + C_err1) * β ^ 56 := by
    have h1 := abs_add_le (N - (-c₀ * β ^ 56)) (-c₀ * β ^ 56)
    rw [sub_add_cancel] at h1
    have h2 : |-c₀ * β ^ 56| = c₀ * β ^ 56 := by
      rw [neg_mul, abs_neg, abs_mul, abs_of_pos hc₀_pos, abs_of_pos hβ56_pos]
    have h3 : C_err1 * β ^ 57 ≤ C_err1 * β ^ 56 := by
      rw [pow_succ]
      nlinarith [mul_pos hCerr1_pos hβ56_pos]
    linarith
  -- Deduce Griffiths I Disproof: `wilsonExpectation3 M β f < 0`
  obtain ⟨Zs, hZs_def⟩ :
      ∃ x : ℝ, x = ∫ U : GaugeConfig3 M, Real.exp (β * H U) ∂(configHaar3 M) := ⟨_, rfl⟩
  have hZs_pos : 0 < Zs := by rw [hZs_def]; exact shiftedPartition3_pos M β
  have hGI : wilsonExpectation3 M β f < 0 := by
    rw [wilsonExpectation3_eq_shifted M β f, ← hN_def, ← hZs_def]
    exact div_neg_of_neg_of_pos hN_neg hZs_pos
  -- Step 3: Evaluate `N₁(β) = ∫ f * H * exp(β * H)` via degree-55 Taylor polynomial
  have hItay55 : (∫ U : GaugeConfig3 M, f U * H U * taylorExp 55 (β * H U) ∂(configHaar3 M)) =
      -56 * c₀ * β ^ 55 := by
    have hpt : (fun U : GaugeConfig3 M => f U * H U * taylorExp 55 (β * H U)) =
        fun U => ∑ k ∈ Finset.range 56,
          (β ^ k / (Nat.factorial k : ℝ)) * (f U * (H U) ^ (k + 1)) := by
      funext U; unfold taylorExp; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, pow_succ]; ring
    have hsum_int := integral_finsetSum (μ := configHaar3 M) (Finset.range 56)
      (f := fun (k : ℕ) (U : GaugeConfig3 M) =>
        (β ^ k / (Nat.factorial k : ℝ)) * (f U * (H U) ^ (k + 1)))
      (fun k _ => hint_c (continuous_const.mul (hf_cont.mul (hH_cont.pow (k + 1)))))
    rw [hpt, hsum_int, Finset.sum_range_succ _ 55]
    have hlow : (∑ k ∈ Finset.range 55,
        ∫ U : GaugeConfig3 M,
          (β ^ k / (Nat.factorial k : ℝ)) * (f U * (H U) ^ (k + 1)) ∂(configHaar3 M)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk1 : k + 1 < 56 := by have := Finset.mem_range.mp hk; omega
      rw [integral_const_mul, integral_wilsonLoopReal_mul_pow_eq_zero_of_lt hM hk1, mul_zero]
    rw [hlow, zero_add, integral_const_mul, integral_wilsonLoopReal_mul_pow_fifty_six hM]
    have hfac56 : (Nat.factorial 56 : ℝ) = 56 * (Nat.factorial 55 : ℝ) := by
      rw [Nat.factorial_succ 55, Nat.cast_mul]; norm_num
    have hfac55_ne : (Nat.factorial 55 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 55)
    rw [hfac56, hc₀_def]
    field_simp [hfac55_ne]
  obtain ⟨N₁, hN₁_def⟩ :
      ∃ x : ℝ, x = ∫ U : GaugeConfig3 M, f U * H U * Real.exp (β * H U) ∂(configHaar3 M) :=
    ⟨_, rfl⟩
  have hN₁_upper : N₁ ≤ -28 * c₀ * β ^ 55 := by
    have hsub : N₁ - (∫ U : GaugeConfig3 M, f U * H U * taylorExp 55 (β * H U) ∂(configHaar3 M)) =
        ∫ U : GaugeConfig3 M,
          f U * H U * (Real.exp (β * H U) - taylorExp 55 (β * H U)) ∂(configHaar3 M) := by
      rw [hN₁_def]
      have h1 := integral_sub (μ := configHaar3 M)
        (f := fun U : GaugeConfig3 M => f U * H U * Real.exp (β * H U))
        (g := fun U : GaugeConfig3 M => f U * H U * taylorExp 55 (β * H U))
        (hint_c ((hf_cont.mul hH_cont).mul hexp_cont))
        (hint_c ((hf_cont.mul hH_cont).mul (htay_cont 55)))
      rw [← h1]
      congr 1; funext U; ring
    have hrem : N₁ - (-56 * c₀ * β ^ 55) ≤ C_err1 * β ^ 56 := by
      rw [← hItay55, hsub]
      refine le_trans (le_abs_self _) ?_
      calc
        |∫ U : GaugeConfig3 M,
            f U * H U * (Real.exp (β * H U) - taylorExp 55 (β * H U)) ∂(configHaar3 M)|
            ≤ ∫ U : GaugeConfig3 M,
                |f U * H U * (Real.exp (β * H U) - taylorExp 55 (β * H U))| ∂(configHaar3 M) :=
              abs_integral_le_integral_abs
        _ ≤ ∫ _U : GaugeConfig3 M, (C_err1 * β ^ 56) ∂(configHaar3 M) := by
              refine integral_mono
                (hint_c (((hf_cont.mul hH_cont).mul (hexp_cont.sub (htay_cont 55)))).abs)
                (integrable_const _) fun U => ?_
              rw [abs_mul, abs_mul]
              have hf1 : |f U| ≤ 1 := abs_wilsonLoopReal_le_one (witnessLoop M) U
              have hfH : |f U| * |H U| ≤ K := by
                have := mul_le_mul hf1 (hH_le_K U) (abs_nonneg _) zero_le_one
                linarith
              have hremU : |Real.exp (β * H U) - taylorExp 55 (β * H U)| ≤
                  K ^ 56 * Real.exp K * β ^ 56 := by
                calc
                  |Real.exp (β * H U) - taylorExp 55 (β * H U)|
                      ≤ |β * H U| ^ 56 * Real.exp |β * H U| := abs_exp_sub_taylorExp_le 55 _
                  _ ≤ (β * K) ^ 56 * Real.exp K :=
                      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hβH_abs U) 56)
                        (hexp_abs_le U) (le_of_lt (Real.exp_pos _))
                        (pow_nonneg (by positivity) 56)
                  _ = K ^ 56 * Real.exp K * β ^ 56 := by rw [mul_pow]; ring
              calc
                |f U| * |H U| * |Real.exp (β * H U) - taylorExp 55 (β * H U)|
                    ≤ K * (K ^ 56 * Real.exp K * β ^ 56) :=
                      mul_le_mul hfH hremU (abs_nonneg _) (le_of_lt hK_pos)
                _ = C_err1 * β ^ 56 := by rw [hCerr1_def, pow_succ' K 56]; ring
        _ = C_err1 * β ^ 56 := by simp [Measure.real, measure_univ]
    have hβ55_pos : 0 < β ^ 55 := pow_pos hβ_pos 55
    have h1 : -56 * c₀ * β ^ 55 + C_err1 * β ^ 56 = (-56 * c₀ + C_err1 * β) * β ^ 55 := by
      rw [pow_succ]; ring
    have h2 : (-56 * c₀ + C_err1 * β) * β ^ 55 ≤ (-28 * c₀) * β ^ 55 := by
      apply mul_le_mul_of_nonneg_right _ (le_of_lt hβ55_pos)
      linarith
    linarith
  -- Step 4: Bounds on `Zs` and `H₁ = ∫ H * exp(β * H)`
  have hZs_ge : Real.exp (-K) ≤ Zs := by
    rw [hZs_def]
    have hc_int : (∫ _U : GaugeConfig3 M, Real.exp (-K) ∂(configHaar3 M)) = Real.exp (-K) := by
      simp [Measure.real, measure_univ]
    rw [← hc_int]
    refine integral_mono (integrable_const _) (hint_c hexp_cont) fun U => ?_
    apply Real.exp_le_exp.mpr
    have h1 := neg_abs_le (β * H U)
    have h2 := (hβH_abs U).trans hβK_le_K
    linarith
  obtain ⟨H₁, hH₁_def⟩ :
      ∃ x : ℝ, x = ∫ U : GaugeConfig3 M, H U * Real.exp (β * H U) ∂(configHaar3 M) := ⟨_, rfl⟩
  have hH₁_abs : |H₁| ≤ K * Real.exp K := by
    rw [hH₁_def]
    calc
      |∫ U : GaugeConfig3 M, H U * Real.exp (β * H U) ∂(configHaar3 M)|
          ≤ ∫ U : GaugeConfig3 M, |H U * Real.exp (β * H U)| ∂(configHaar3 M) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _U : GaugeConfig3 M, (K * Real.exp K) ∂(configHaar3 M) := by
          refine integral_mono (hint_c (hH_cont.mul hexp_cont).abs) (integrable_const _) fun U => ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (hH_le_K U)
            (Real.exp_le_exp.mpr ((le_abs_self _).trans ((hβH_abs U).trans hβK_le_K)))
            (le_of_lt (Real.exp_pos _)) (le_of_lt hK_pos)
      _ = K * Real.exp K := by simp [Measure.real, measure_univ]
  -- Deduce `Cov(f, H) < 0`
  have hcov_neg : wilsonCovariance3 M β f H < 0 := by
    rw [wilsonCovariance3_eq_expectation_mul_sub M β hf_cont hH_cont,
      wilsonExpectation3_eq_shifted M β (fun U => f U * H U),
      wilsonExpectation3_eq_shifted M β f,
      wilsonExpectation3_eq_shifted M β H,
      ← hN₁_def, ← hN_def, ← hH₁_def, ← hZs_def]
    have hZs_ne : Zs ≠ 0 := ne_of_gt hZs_pos
    have hquot_eq : N₁ / Zs - (N / Zs) * (H₁ / Zs) = (N₁ * Zs - N * H₁) / Zs ^ 2 := by
      field_simp [hZs_ne]
    rw [hquot_eq]
    apply div_neg_of_neg_of_pos _ (pow_pos hZs_pos 2)
    have hβ55_pos : 0 < β ^ 55 := pow_pos hβ_pos 55
    have hN₁_neg : N₁ < 0 := by
      have : -28 * c₀ * β ^ 55 < 0 := mul_neg_of_neg_of_pos (by linarith) hβ55_pos
      linarith
    have hterm1 : N₁ * Zs ≤ -28 * c₀ * Real.exp (-K) * β ^ 55 := by
      calc
        N₁ * Zs ≤ N₁ * Real.exp (-K) :=
            mul_le_mul_of_nonpos_left hZs_ge (le_of_lt hN₁_neg)
        _ ≤ (-28 * c₀ * β ^ 55) * Real.exp (-K) :=
            mul_le_mul_of_nonneg_right hN₁_upper (le_of_lt (Real.exp_pos _))
        _ = -28 * c₀ * Real.exp (-K) * β ^ 55 := by ring
    have hterm2 : |N * H₁| ≤ C_err2 * β ^ 56 := by
      rw [abs_mul]
      calc
        |N| * |H₁| ≤ ((c₀ + C_err1) * β ^ 56) * (K * Real.exp K) :=
            mul_le_mul hN_abs_le hH₁_abs (abs_nonneg _) (by positivity)
        _ = C_err2 * β ^ 56 := by rw [hCerr2_def]; ring
    have hterm2' : -(N * H₁) ≤ (C_err2 * β) * β ^ 55 := by
      have h1 : -(N * H₁) ≤ |N * H₁| := neg_le_abs (N * H₁)
      have h2 : C_err2 * β ^ 56 = (C_err2 * β) * β ^ 55 := by rw [pow_succ]; ring
      linarith
    have hstrict : (C_err2 * β) * β ^ 55 < (14 * c₀ * Real.exp (-K)) * β ^ 55 :=
      mul_lt_mul_of_pos_right hCerr2_β hβ55_pos
    have hexp_pos : 0 < 14 * c₀ * Real.exp (-K) * β ^ 55 :=
      mul_pos (mul_pos (mul_pos (by norm_num) hc₀_pos) (Real.exp_pos _)) hβ55_pos
    linarith
  -- Connect `Cov(f, H)` to `deriv` and pairwise plaquette covariances via `hasDerivAt_wilsonExpectation3`
  have hsum_cov : (∑ Q : Plaquette4D M,
      wilsonCovariance3 M β f (fun U => plaquetteRealTrace U Q)) =
      wilsonCovariance3 M β f H := by
    symm
    exact wilsonCovariance3_finset_sum_right M β hf_cont Finset.univ
      (fun Q U => plaquetteRealTrace U Q) (fun Q _ => continuous_plaquetteRealTrace Q)
  have hderiv := hasDerivAt_wilsonExpectation3 M hf_cont β
  have hderiv_neg : deriv (fun b : ℝ => wilsonExpectation3 M b f) β < 0 := by
    rw [hderiv.deriv, hsum_cov]
    exact hcov_neg
  have hex_Q : ∃ Q : Plaquette4D M,
      wilsonCovariance3 M β f (fun U => plaquetteRealTrace U Q) < 0 := by
    by_contra hnone
    simp only [not_exists, not_lt] at hnone
    have hnn : 0 ≤ ∑ Q : Plaquette4D M,
        wilsonCovariance3 M β f (fun U => plaquetteRealTrace U Q) :=
      Finset.sum_nonneg fun Q _ => hnone Q
    rw [hsum_cov] at hnn
    linarith
  exact ⟨hGI, hderiv_neg, hex_Q⟩

/-! ## Section 3: Main Theorem — 4D `SU(3)` Griffiths I & II Disproof -/

/-- **Main Theorem (`su3_4d_griffiths_disproof`)**:
On every 4D periodic hypercubic lattice `(ℤ / M ℤ)⁴` of linear extent `M ≥ 63`, the 62-link witness
loop `γ = witnessLoop M` in 4D `SU(3)` Wilson lattice Yang–Mills theory satisfies:

1. `γ` is a non-self-intersecting simple closed lattice loop (`IsSimpleClosedLoop (witnessLoop M)`);
2. **Disproof of Non-Abelian Griffiths' First and Second Inequalities**: there exists a
   finite-volume threshold `β₀ > 0` (depending on `M`) such that for all `β ∈ (0, β₀)`,
   - `⟨u(U_γ)⟩_{3, M, β} < 0` (violating Griffiths' first inequality),
   - `(d / dβ) ⟨u(U_γ)⟩_{3, M, β} < 0` (violating coupling monotonicity), and
   - there exists an elementary plaquette `Q : Plaquette4D M` with
     `Cov_{3, M, β}(u(U_γ), u(U_Q)) < 0` (violating Griffiths' second inequality). -/
theorem su3_4d_griffiths_disproof {M : ℕ} [NeZero M] (hM : 63 ≤ M) :
    IsSimpleClosedLoop (witnessLoop M) ∧
    (∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, 0 < β → β < β₀ →
        wilsonExpectation3 M β (wilsonLoopReal (witnessLoop M)) < 0 ∧
        deriv (fun b : ℝ => wilsonExpectation3 M b (wilsonLoopReal (witnessLoop M))) β < 0 ∧
        ∃ Q : Plaquette4D M,
          wilsonCovariance3 M β (wilsonLoopReal (witnessLoop M))
            (fun U => plaquetteRealTrace U Q) < 0) :=
  ⟨isSimpleClosedLoop_witnessLoop (by omega), strong_coupling_griffiths_disproof hM⟩

end TruthMines.YangMills4DSU3Griffiths
