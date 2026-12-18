module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.PNat.Basic
public import TruthMines.YangMills4DSU3Griffiths.Dobrushin

/-!
# Volume-Uniform and Infinite-Volume (`ℤ⁴`) Disproof of Non-Abelian Griffiths' First and Second Inequalities in 4D `SU(3)` Lattice Yang–Mills Theory

Combines the exact 56-plaquette `ℤ₃` minimal-surface uniqueness and 119-step `SU(3)` Haar trace
reduction of the 62-link simple closed loop `witnessLoop M` (`C_4^(3)`) with Dobrushin
weighted-oscillation contraction and unwrapped finite-box measure equivalence to establish:

1. **Universal Volume-Independent Threshold `β₀ > 0`**: A single positive inverse-coupling
   threshold `β₀ ∈ (0, 1 / 25000]` independent of lattice volume `M` such that on every 4D periodic
   hypercubic torus `(ℤ / M ℤ)⁴` with `M ≥ 63` and every `β ∈ (0, β₀)`,
   - `⟨(1 / 3) Re Tr(U_{γ_M})⟩_{3, M, β} < 0` (Griffiths' first inequality fails uniformly in `M`),
   - `(d / dβ) ⟨(1 / 3) Re Tr(U_{γ_M})⟩_{3, M, β} < 0` (coupling monotonicity fails uniformly in `M`),
   - `Cov_{3, M, β}((1 / 3) Re Tr(U_{γ_M}), (1 / 3) Re Tr(U_{witnessPlaquette M})) < 0`
     (Griffiths' second inequality fails on an explicit deterministic plaquette uniformly in `M`).
2. **Infinite-Volume `ℤ⁴` Thermodynamic Limit (`M → ∞`)**: As `M → ∞`, the finite-volume
   expectations, coupling derivatives, and single-plaquette covariances converge on
   `(0, 1 / 25000)` to infinite-volume limits `W_inf β`, `deriv W_inf β`, and `C_inf β`, with
   `W_inf` differentiable on `(0, 1 / 25000)` and `W_inf β < 0`, `deriv W_inf β < 0`, and
   `C_inf β < 0` for all `β ∈ (0, β₀)`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DSU3Griffiths

open MeasureTheory Finset Filter Topology
open scoped BigOperators

/-! ## Section 1: Taylor Remainder Bounds and Truncated Subset Gibbs Asymptotics -/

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

/-- Connected covariance under a subset-restricted plaquette coupling `subsetCoupling S β`. -/
noncomputable def subsetCov3 (M : ℕ) [NeZero M] (S : Finset (Plaquette4D M)) (β : ℝ)
    (F G : GaugeConfig3 M → ℝ) : ℝ :=
  inhomExpectation3 M (subsetCoupling S β) (fun U => F U * G U) -
    inhomExpectation3 M (subsetCoupling S β) F *
      inhomExpectation3 M (subsetCoupling S β) G

@[irreducible] private noncomputable def leadingCoeff56 : ℝ :=
  1 / (9 * (18 : ℝ) ^ 56)

private theorem leadingCoeff56_pos : 0 < leadingCoeff56 := by
  unfold leadingCoeff56; positivity

private theorem neg_div_nine_eighteen56_eq (x : ℝ) :
    -(x / (9 * (18 : ℝ) ^ 56)) = -(x * leadingCoeff56) := by
  unfold leadingCoeff56; ring

/-- Leading `β^56` magnitude and negative upper bound for the subset-truncated Wilson-loop
expectation on any plaquette subset `S` containing `Σ_4^(3)` with `S.card ≤ K`. -/
private theorem subsetExpectation_wilsonLoop_bounds {M : ℕ} [NeZero M] (hM : 63 ≤ M)
    {S : Finset (Plaquette4D M)} (hS : ∀ j : Fin 56, (sigmaTuple56 M j).1 ∈ S)
    {K : ℝ} (hSK : (S.card : ℝ) ≤ K) (hK_pos : 0 < K)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_le_one : β ≤ 1) :
    |inhomExpectation3 M (subsetCoupling S β) (wilsonLoopReal (witnessLoop M))| ≤
      (leadingCoeff56 + K ^ 57 * Real.exp K) * Real.exp K * β ^ 56 ∧
    (K ^ 57 * Real.exp K * β ≤ leadingCoeff56 / 4 →
      inhomExpectation3 M (subsetCoupling S β) (wilsonLoopReal (witnessLoop M)) ≤
        -(3 / 4) * leadingCoeff56 * Real.exp (-K) * β ^ 56) := by
  have : CompactSpace (GaugeConfig3 M) := Pi.compactSpace
  have hc₀_pos : 0 < leadingCoeff56 := leadingCoeff56_pos
  let f : GaugeConfig3 M → ℝ := wilsonLoopReal (witnessLoop M)
  let HS : GaugeConfig3 M → ℝ := subsetPlaquetteRealTrace S
  have hf_cont : Continuous f := continuous_wilsonLoopReal (witnessLoop M)
  have hHS_cont : Continuous HS := continuous_subsetPlaquetteRealTrace S
  have hint_c : ∀ {g : GaugeConfig3 M → ℝ}, Continuous g → Integrable g (configHaar3 M) :=
    fun hg => hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hHS_le : ∀ U : GaugeConfig3 M, |HS U| ≤ K := fun U =>
    (abs_subsetPlaquetteRealTrace_le_card S U).trans hSK
  have hβHS_abs : ∀ U : GaugeConfig3 M, |β * HS U| ≤ β * K := fun U => by
    rw [abs_mul, abs_of_pos hβ_pos]
    exact mul_le_mul_of_nonneg_left (hHS_le U) (le_of_lt hβ_pos)
  have hβK_le : β * K ≤ K := by nlinarith
  have hexp_cont : Continuous (fun U : GaugeConfig3 M => Real.exp (β * HS U)) :=
    Real.continuous_exp.comp (continuous_const.mul hHS_cont)
  have htay_cont : Continuous (fun U : GaugeConfig3 M => taylorExp 56 (β * HS U)) := by
    unfold taylorExp
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_const.mul hHS_cont).pow k).div_const _
  have hItay : (∫ U : GaugeConfig3 M, f U * taylorExp 56 (β * HS U) ∂(configHaar3 M)) =
      -leadingCoeff56 * β ^ 56 := by
    have hpt : (fun U : GaugeConfig3 M => f U * taylorExp 56 (β * HS U)) =
        fun U => ∑ k ∈ Finset.range 57,
          (β ^ k / (Nat.factorial k : ℝ)) * (f U * (HS U) ^ k) := by
      funext U; unfold taylorExp; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow]; ring
    have hsum_int := integral_finsetSum (μ := configHaar3 M) (Finset.range 57)
      (f := fun (k : ℕ) (U : GaugeConfig3 M) =>
        (β ^ k / (Nat.factorial k : ℝ)) * (f U * (HS U) ^ k))
      (fun k _ => hint_c (continuous_const.mul (hf_cont.mul (hHS_cont.pow k))))
    rw [hpt, hsum_int, Finset.sum_range_succ _ 56]
    have hlow : (∑ k ∈ Finset.range 56,
        ∫ U : GaugeConfig3 M,
          (β ^ k / (Nat.factorial k : ℝ)) * (f U * (HS U) ^ k) ∂(configHaar3 M)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [integral_const_mul,
        integral_wilsonLoopReal_mul_subsetPow_eq_zero_of_lt hM S (Finset.mem_range.mp hk),
        mul_zero]
    rw [hlow, zero_add, integral_const_mul,
      integral_wilsonLoopReal_mul_subsetPow_fifty_six hM hS,
      neg_div_nine_eighteen56_eq]
    have hfac_ne : (Nat.factorial 56 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 56)
    field_simp [hfac_ne]
  let NS : ℝ := ∫ U : GaugeConfig3 M, f U * inhomShiftedWeight (subsetCoupling S β) U ∂(configHaar3 M)
  let ZS : ℝ := inhomPartition3 M (subsetCoupling S β)
  have hZS_pos : 0 < ZS := inhomPartition3_pos M (subsetCoupling S β)
  have hNS_eq : NS = ∫ U : GaugeConfig3 M, f U * Real.exp (β * HS U) ∂(configHaar3 M) := by
    dsimp [NS, HS]
    simp_rw [inhomShiftedWeight_subsetCoupling]
  have hZS_eq : ZS = ∫ U : GaugeConfig3 M, Real.exp (β * HS U) ∂(configHaar3 M) := by
    dsimp [ZS, inhomPartition3, HS]
    simp_rw [inhomShiftedWeight_subsetCoupling]
  have hZS_lb : Real.exp (-K) ≤ ZS := by
    rw [hZS_eq]
    have hc : (∫ _U : GaugeConfig3 M, Real.exp (-K) ∂(configHaar3 M)) = Real.exp (-K) := by
      simp [Measure.real, measure_univ]
    rw [← hc]
    refine integral_mono (integrable_const _) (hint_c hexp_cont) fun U =>
      Real.exp_le_exp.mpr ?_
    linarith [neg_abs_le (β * HS U), (hβHS_abs U).trans hβK_le]
  have hZS_ub : ZS ≤ Real.exp K := by
    rw [hZS_eq]
    have hc : (∫ _U : GaugeConfig3 M, Real.exp K ∂(configHaar3 M)) = Real.exp K := by
      simp [Measure.real, measure_univ]
    rw [← hc]
    refine integral_mono (hint_c hexp_cont) (integrable_const _) fun U =>
      Real.exp_le_exp.mpr ((le_abs_self _).trans ((hβHS_abs U).trans hβK_le))
  have hNS_rem : |NS - (-leadingCoeff56 * β ^ 56)| ≤ K ^ 57 * Real.exp K * β ^ 57 := by
    rw [hNS_eq, ← hItay]
    have hsub :
        (∫ U : GaugeConfig3 M, f U * Real.exp (β * HS U) ∂(configHaar3 M)) -
          (∫ U : GaugeConfig3 M, f U * taylorExp 56 (β * HS U) ∂(configHaar3 M)) =
        ∫ U : GaugeConfig3 M,
          f U * (Real.exp (β * HS U) - taylorExp 56 (β * HS U)) ∂(configHaar3 M) := by
      have hint1 : Integrable (fun U : GaugeConfig3 M => f U * Real.exp (β * HS U))
          (configHaar3 M) := hint_c (hf_cont.mul hexp_cont)
      have hint2 : Integrable (fun U : GaugeConfig3 M => f U * taylorExp 56 (β * HS U))
          (configHaar3 M) := hint_c (hf_cont.mul htay_cont)
      rw [← integral_sub hint1 hint2]
      congr 1; funext U; ring
    rw [hsub]
    calc
      |∫ U : GaugeConfig3 M,
          f U * (Real.exp (β * HS U) - taylorExp 56 (β * HS U)) ∂(configHaar3 M)|
          ≤ ∫ U : GaugeConfig3 M,
              |f U * (Real.exp (β * HS U) - taylorExp 56 (β * HS U))| ∂(configHaar3 M) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _U : GaugeConfig3 M, (K ^ 57 * Real.exp K * β ^ 57) ∂(configHaar3 M) := by
            refine integral_mono
              (hint_c (hf_cont.mul (hexp_cont.sub htay_cont)).abs)
              (integrable_const _) fun U => ?_
            rw [abs_mul]
            have hf1 : |f U| ≤ 1 := abs_wilsonLoopReal_le_one (witnessLoop M) U
            have hremU : |Real.exp (β * HS U) - taylorExp 56 (β * HS U)| ≤
                K ^ 57 * Real.exp K * β ^ 57 := by
              calc
                |Real.exp (β * HS U) - taylorExp 56 (β * HS U)|
                    ≤ |β * HS U| ^ 57 * Real.exp |β * HS U| := abs_exp_sub_taylorExp_le 56 _
                _ ≤ (β * K) ^ 57 * Real.exp K :=
                    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hβHS_abs U) 57)
                      (Real.exp_le_exp.mpr ((hβHS_abs U).trans hβK_le))
                      (le_of_lt (Real.exp_pos _)) (pow_nonneg (by positivity) 57)
                _ = K ^ 57 * Real.exp K * β ^ 57 := by rw [mul_pow]; ring
            calc
              |f U| * |Real.exp (β * HS U) - taylorExp 56 (β * HS U)|
                  ≤ 1 * (K ^ 57 * Real.exp K * β ^ 57) :=
                    mul_le_mul hf1 hremU (abs_nonneg _) zero_le_one
              _ = K ^ 57 * Real.exp K * β ^ 57 := one_mul _
      _ = K ^ 57 * Real.exp K * β ^ 57 := by simp [Measure.real, measure_univ]
  have hβ56_pos : 0 < β ^ 56 := pow_pos hβ_pos 56
  constructor
  · change |NS / ZS| ≤ _
    rw [abs_div, abs_of_pos hZS_pos, div_le_iff₀ hZS_pos]
    have hNS_abs : |NS| ≤ (leadingCoeff56 + K ^ 57 * Real.exp K) * β ^ 56 := by
      have h1 := abs_add_le (NS - (-leadingCoeff56 * β ^ 56)) (-leadingCoeff56 * β ^ 56)
      rw [sub_add_cancel] at h1
      have h2 : |-leadingCoeff56 * β ^ 56| = leadingCoeff56 * β ^ 56 := by
        rw [neg_mul, abs_neg, abs_mul, abs_of_pos hc₀_pos, abs_of_pos hβ56_pos]
      have h3 : K ^ 57 * Real.exp K * β ^ 57 ≤ K ^ 57 * Real.exp K * β ^ 56 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (le_of_lt hβ_pos) hβ_le_one (by omega))
          (mul_nonneg (pow_nonneg (le_of_lt hK_pos) 57) (le_of_lt (Real.exp_pos K)))
      have h4 : leadingCoeff56 * β ^ 56 + K ^ 57 * Real.exp K * β ^ 56 =
          (leadingCoeff56 + K ^ 57 * Real.exp K) * β ^ 56 := by ring
      linarith
    have hexp_inv : (1 : ℝ) ≤ Real.exp K * ZS := by
      calc
        (1 : ℝ) = Real.exp K * Real.exp (-K) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ Real.exp K * ZS := mul_le_mul_of_nonneg_left hZS_lb (le_of_lt (Real.exp_pos K))
    calc
      |NS| ≤ (leadingCoeff56 + K ^ 57 * Real.exp K) * β ^ 56 * 1 := by rw [mul_one]; exact hNS_abs
      _ ≤ (leadingCoeff56 + K ^ 57 * Real.exp K) * β ^ 56 * (Real.exp K * ZS) :=
          mul_le_mul_of_nonneg_left hexp_inv
            (mul_nonneg (add_nonneg (le_of_lt hc₀_pos)
              (mul_nonneg (pow_nonneg (le_of_lt hK_pos) 57) (le_of_lt (Real.exp_pos K))))
              (le_of_lt hβ56_pos))
      _ = (leadingCoeff56 + K ^ 57 * Real.exp K) * Real.exp K * β ^ 56 * ZS := by ring
  · intro hsmall
    change NS / ZS ≤ _
    rw [div_le_iff₀ hZS_pos]
    have hNS_ub : NS ≤ -(3 / 4) * leadingCoeff56 * β ^ 56 := by
      have h1 := (abs_le.mp hNS_rem).2
      have h3 : (K ^ 57 * Real.exp K * β) * β ^ 56 ≤ (leadingCoeff56 / 4) * β ^ 56 :=
        mul_le_mul_of_nonneg_right hsmall (le_of_lt hβ56_pos)
      calc
        NS = (-leadingCoeff56 * β ^ 56) + (NS - (-leadingCoeff56 * β ^ 56)) := by ring
        _ ≤ (-leadingCoeff56 * β ^ 56) + K ^ 57 * Real.exp K * β ^ 57 := add_le_add (le_refl _) h1
        _ = (-leadingCoeff56 * β ^ 56) + (K ^ 57 * Real.exp K * β) * β ^ 56 := by
              rw [pow_succ]; ring
        _ ≤ (-leadingCoeff56 * β ^ 56) + (leadingCoeff56 / 4) * β ^ 56 := add_le_add (le_refl _) h3
        _ = -(3 / 4) * leadingCoeff56 * β ^ 56 := by ring
    have hcoef_nonpos : -(3 / 4) * leadingCoeff56 * Real.exp (-K) * β ^ 56 ≤ 0 := by
      have : 0 < (3 / 4 : ℝ) * leadingCoeff56 * Real.exp (-K) * β ^ 56 := by positivity
      linarith
    calc
      NS ≤ -(3 / 4) * leadingCoeff56 * β ^ 56 := hNS_ub
      _ = (-(3 / 4) * leadingCoeff56 * Real.exp (-K) * β ^ 56) * Real.exp K := by
          have h1 : Real.exp (-K) * Real.exp K = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          calc
            -(3 / 4) * leadingCoeff56 * β ^ 56 =
                -(3 / 4) * leadingCoeff56 * β ^ 56 * (Real.exp (-K) * Real.exp K) := by
                rw [h1, mul_one]
            _ = (-(3 / 4) * leadingCoeff56 * Real.exp (-K) * β ^ 56) * Real.exp K := by ring
      _ ≤ (-(3 / 4) * leadingCoeff56 * Real.exp (-K) * β ^ 56) * ZS :=
          mul_le_mul_of_nonpos_left hZS_ub hcoef_nonpos

/-- Leading `-A β^55` upper bound for `subsetCov3 M S β (wilsonLoopReal (witnessLoop M)) g` when
lower moments `< 55` vanish and the 55-th moment equals `-55! * A`. -/
private theorem subsetCov3_degree55_upper {M : ℕ} [NeZero M] (hM : 63 ≤ M)
    {S : Finset (Plaquette4D M)} (hS : ∀ j : Fin 56, (sigmaTuple56 M j).1 ∈ S)
    {K : ℝ} (hSK : (S.card : ℝ) ≤ K) (hK_pos : 0 < K)
    {g : GaugeConfig3 M → ℝ} (hg_cont : Continuous g)
    {Bg : ℝ} (hBg_pos : 0 < Bg) (hg_le : ∀ U : GaugeConfig3 M, |g U| ≤ Bg)
    {A : ℝ} (hA_pos : 0 < A)
    (hlow : ∀ n : ℕ, n < 55 →
      (∫ U : GaugeConfig3 M,
        wilsonLoopReal (witnessLoop M) U * g U *
          (subsetPlaquetteRealTrace S U) ^ n ∂(configHaar3 M)) = 0)
    (h55 : (∫ U : GaugeConfig3 M,
        wilsonLoopReal (witnessLoop M) U * g U *
          (subsetPlaquetteRealTrace S U) ^ 55 ∂(configHaar3 M)) =
      -((Nat.factorial 55 : ℝ) * A))
    {β : ℝ} (hβ_pos : 0 < β) (hβ_le_one : β ≤ 1)
    (hβ1 : Bg * K ^ 56 * Real.exp K * β ≤ A / 4)
    (hβ2 : Bg * (leadingCoeff56 + K ^ 57 * Real.exp K) * Real.exp K * β ≤
      (1 / 4) * A * Real.exp (-K)) :
    subsetCov3 M S β (wilsonLoopReal (witnessLoop M)) g ≤
      -(1 / 2) * A * Real.exp (-K) * β ^ 55 := by
  have : CompactSpace (GaugeConfig3 M) := Pi.compactSpace
  let f : GaugeConfig3 M → ℝ := wilsonLoopReal (witnessLoop M)
  let HS : GaugeConfig3 M → ℝ := subsetPlaquetteRealTrace S
  have hf_cont : Continuous f := continuous_wilsonLoopReal (witnessLoop M)
  have hHS_cont : Continuous HS := continuous_subsetPlaquetteRealTrace S
  have hint_c : ∀ {h : GaugeConfig3 M → ℝ}, Continuous h → Integrable h (configHaar3 M) :=
    fun hh => hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hHS_le : ∀ U : GaugeConfig3 M, |HS U| ≤ K := fun U =>
    (abs_subsetPlaquetteRealTrace_le_card S U).trans hSK
  have hβHS_abs : ∀ U : GaugeConfig3 M, |β * HS U| ≤ β * K := fun U => by
    rw [abs_mul, abs_of_pos hβ_pos]
    exact mul_le_mul_of_nonneg_left (hHS_le U) (le_of_lt hβ_pos)
  have hβK_le : β * K ≤ K := by nlinarith
  have hexp_cont : Continuous (fun U : GaugeConfig3 M => Real.exp (β * HS U)) :=
    Real.continuous_exp.comp (continuous_const.mul hHS_cont)
  have htay_cont : Continuous (fun U : GaugeConfig3 M => taylorExp 55 (β * HS U)) := by
    unfold taylorExp
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_const.mul hHS_cont).pow k).div_const _
  have hItay : (∫ U : GaugeConfig3 M, f U * g U * taylorExp 55 (β * HS U) ∂(configHaar3 M)) =
      -A * β ^ 55 := by
    have hpt : (fun U : GaugeConfig3 M => f U * g U * taylorExp 55 (β * HS U)) =
        fun U => ∑ k ∈ Finset.range 56,
          (β ^ k / (Nat.factorial k : ℝ)) * (f U * g U * (HS U) ^ k) := by
      funext U; unfold taylorExp; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow]; ring
    have hsum_int := integral_finsetSum (μ := configHaar3 M) (Finset.range 56)
      (f := fun (k : ℕ) (U : GaugeConfig3 M) =>
        (β ^ k / (Nat.factorial k : ℝ)) * (f U * g U * (HS U) ^ k))
      (fun k _ => hint_c (continuous_const.mul ((hf_cont.mul hg_cont).mul (hHS_cont.pow k))))
    rw [hpt, hsum_int, Finset.sum_range_succ _ 55]
    have hlow_sum : (∑ k ∈ Finset.range 55,
        ∫ U : GaugeConfig3 M,
          (β ^ k / (Nat.factorial k : ℝ)) * (f U * g U * (HS U) ^ k) ∂(configHaar3 M)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [integral_const_mul, hlow k (Finset.mem_range.mp hk), mul_zero]
    rw [hlow_sum, zero_add, integral_const_mul, h55]
    have hfac_ne : (Nat.factorial 55 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 55)
    field_simp [hfac_ne]
  let N1 : ℝ :=
    ∫ U : GaugeConfig3 M, (f U * g U) * inhomShiftedWeight (subsetCoupling S β) U ∂(configHaar3 M)
  let ZS : ℝ := inhomPartition3 M (subsetCoupling S β)
  have hZS_pos : 0 < ZS := inhomPartition3_pos M (subsetCoupling S β)
  have hZS_ub : ZS ≤ Real.exp K := by
    dsimp [ZS, inhomPartition3]
    simp_rw [inhomShiftedWeight_subsetCoupling]
    have hc : (∫ _U : GaugeConfig3 M, Real.exp K ∂(configHaar3 M)) = Real.exp K := by
      simp [Measure.real, measure_univ]
    rw [← hc]
    refine integral_mono (hint_c hexp_cont) (integrable_const _) fun U =>
      Real.exp_le_exp.mpr ((le_abs_self _).trans ((hβHS_abs U).trans hβK_le))
  have hN1_rem : |N1 - (-A * β ^ 55)| ≤ Bg * K ^ 56 * Real.exp K * β ^ 56 := by
    have hN1_eq : N1 = ∫ U : GaugeConfig3 M, f U * g U * Real.exp (β * HS U) ∂(configHaar3 M) := by
      dsimp [N1, HS]
      simp_rw [inhomShiftedWeight_subsetCoupling]
    rw [hN1_eq, ← hItay]
    have hsub :
        (∫ U : GaugeConfig3 M, f U * g U * Real.exp (β * HS U) ∂(configHaar3 M)) -
          (∫ U : GaugeConfig3 M, f U * g U * taylorExp 55 (β * HS U) ∂(configHaar3 M)) =
        ∫ U : GaugeConfig3 M,
          f U * g U * (Real.exp (β * HS U) - taylorExp 55 (β * HS U)) ∂(configHaar3 M) := by
      have hint1 : Integrable (fun U : GaugeConfig3 M => f U * g U * Real.exp (β * HS U))
          (configHaar3 M) := hint_c ((hf_cont.mul hg_cont).mul hexp_cont)
      have hint2 : Integrable (fun U : GaugeConfig3 M => f U * g U * taylorExp 55 (β * HS U))
          (configHaar3 M) := hint_c ((hf_cont.mul hg_cont).mul htay_cont)
      rw [← integral_sub hint1 hint2]
      congr 1; funext U; ring
    rw [hsub]
    calc
      |∫ U : GaugeConfig3 M,
          f U * g U * (Real.exp (β * HS U) - taylorExp 55 (β * HS U)) ∂(configHaar3 M)|
          ≤ ∫ U : GaugeConfig3 M,
              |f U * g U * (Real.exp (β * HS U) - taylorExp 55 (β * HS U))| ∂(configHaar3 M) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _U : GaugeConfig3 M, (Bg * K ^ 56 * Real.exp K * β ^ 56) ∂(configHaar3 M) := by
            refine integral_mono
              (hint_c (((hf_cont.mul hg_cont).mul (hexp_cont.sub htay_cont))).abs)
              (integrable_const _) fun U => ?_
            rw [abs_mul, abs_mul]
            have hfg : |f U| * |g U| ≤ Bg := by
              calc
                |f U| * |g U| ≤ 1 * Bg :=
                    mul_le_mul (abs_wilsonLoopReal_le_one (witnessLoop M) U) (hg_le U)
                      (abs_nonneg _) zero_le_one
                _ = Bg := one_mul _
            have hremU : |Real.exp (β * HS U) - taylorExp 55 (β * HS U)| ≤
                K ^ 56 * Real.exp K * β ^ 56 := by
              calc
                |Real.exp (β * HS U) - taylorExp 55 (β * HS U)|
                    ≤ |β * HS U| ^ 56 * Real.exp |β * HS U| := abs_exp_sub_taylorExp_le 55 _
                _ ≤ (β * K) ^ 56 * Real.exp K :=
                    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hβHS_abs U) 56)
                      (Real.exp_le_exp.mpr ((hβHS_abs U).trans hβK_le))
                      (le_of_lt (Real.exp_pos _)) (pow_nonneg (by positivity) 56)
                _ = K ^ 56 * Real.exp K * β ^ 56 := by rw [mul_pow]; ring
            calc
              |f U| * |g U| * |Real.exp (β * HS U) - taylorExp 55 (β * HS U)|
                  ≤ Bg * (K ^ 56 * Real.exp K * β ^ 56) :=
                    mul_le_mul hfg hremU (abs_nonneg _) (le_of_lt hBg_pos)
              _ = Bg * K ^ 56 * Real.exp K * β ^ 56 := by ring
      _ = Bg * K ^ 56 * Real.exp K * β ^ 56 := by simp [Measure.real, measure_univ]
  have hβ55_pos : 0 < β ^ 55 := pow_pos hβ_pos 55
  have hterm1 : inhomExpectation3 M (subsetCoupling S β) (fun U => f U * g U) ≤
      -(3 / 4) * A * Real.exp (-K) * β ^ 55 := by
    change N1 / ZS ≤ _
    rw [div_le_iff₀ hZS_pos]
    have hN1_ub : N1 ≤ -(3 / 4) * A * β ^ 55 := by
      have h1 := (abs_le.mp hN1_rem).2
      have h2 : Bg * K ^ 56 * Real.exp K * β ^ 56 =
          (Bg * K ^ 56 * Real.exp K * β) * β ^ 55 := by rw [pow_succ]; ring
      have h3 : (Bg * K ^ 56 * Real.exp K * β) * β ^ 55 ≤ (A / 4) * β ^ 55 :=
        mul_le_mul_of_nonneg_right hβ1 (le_of_lt hβ55_pos)
      have h4 : -A * β ^ 55 + (A / 4) * β ^ 55 = -(3 / 4) * A * β ^ 55 := by ring
      linarith
    have hcoef_nonpos : -(3 / 4) * A * Real.exp (-K) * β ^ 55 ≤ 0 := by
      have : 0 < (3 / 4 : ℝ) * A * Real.exp (-K) * β ^ 55 := by positivity
      linarith
    calc
      N1 ≤ -(3 / 4) * A * β ^ 55 := hN1_ub
      _ = (-(3 / 4) * A * Real.exp (-K) * β ^ 55) * Real.exp K := by
          have h1 : Real.exp (-K) * Real.exp K = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          calc
            -(3 / 4) * A * β ^ 55 = -(3 / 4) * A * β ^ 55 * (Real.exp (-K) * Real.exp K) := by
                rw [h1, mul_one]
            _ = (-(3 / 4) * A * Real.exp (-K) * β ^ 55) * Real.exp K := by ring
      _ ≤ (-(3 / 4) * A * Real.exp (-K) * β ^ 55) * ZS :=
          mul_le_mul_of_nonpos_left hZS_ub hcoef_nonpos
  have hf_abs := (subsetExpectation_wilsonLoop_bounds hM hS hSK hK_pos hβ_pos hβ_le_one).1
  have hg_abs : |inhomExpectation3 M (subsetCoupling S β) g| ≤ Bg :=
    abs_inhomExpectation3_le_of_forall (subsetCoupling S β) hg_cont hg_le
  have hprod_abs : |inhomExpectation3 M (subsetCoupling S β) f *
      inhomExpectation3 M (subsetCoupling S β) g| ≤ (1 / 4) * A * Real.exp (-K) * β ^ 55 := by
    rw [abs_mul]
    calc
      |inhomExpectation3 M (subsetCoupling S β) f| *
          |inhomExpectation3 M (subsetCoupling S β) g|
          ≤ ((leadingCoeff56 + K ^ 57 * Real.exp K) * Real.exp K * β ^ 56) * Bg :=
            mul_le_mul hf_abs hg_abs (abs_nonneg _)
              (mul_nonneg (mul_nonneg (add_nonneg (le_of_lt leadingCoeff56_pos)
                (mul_nonneg (pow_nonneg (le_of_lt hK_pos) 57) (le_of_lt (Real.exp_pos K))))
                (le_of_lt (Real.exp_pos K))) (pow_nonneg (le_of_lt hβ_pos) 56))
      _ = (Bg * (leadingCoeff56 + K ^ 57 * Real.exp K) * Real.exp K * β) * β ^ 55 := by
            rw [pow_succ]; ring
      _ ≤ ((1 / 4) * A * Real.exp (-K)) * β ^ 55 :=
            mul_le_mul_of_nonneg_right hβ2 (le_of_lt hβ55_pos)
      _ = (1 / 4) * A * Real.exp (-K) * β ^ 55 := by ring
  unfold subsetCov3
  have hneg_prod : -(inhomExpectation3 M (subsetCoupling S β) f *
      inhomExpectation3 M (subsetCoupling S β) g) ≤ (1 / 4) * A * Real.exp (-K) * β ^ 55 :=
    (neg_le_abs _).trans hprod_abs
  have hcomb : -(3 / 4) * A * Real.exp (-K) * β ^ 55 +
      (1 / 4) * A * Real.exp (-K) * β ^ 55 =
      -(1 / 2) * A * Real.exp (-K) * β ^ 55 := by ring
  linarith

/-- Volume-uniform Dobrushin truncation bound between `wilsonCovariance3` and `subsetCov3`. -/
private theorem abs_wilsonCovariance3_sub_subsetCov3_le {M : ℕ} [NeZero M]
    {B_links : Finset (Link4D M)} (hw_sub : witnessLinks M ⊆ B_links)
    {R : ℕ} {S : Finset (Plaquette4D M)} (hRS : activePlaquettes B_links R ⊆ S)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_ub : β ≤ 1 / 16416)
    {g : GaugeConfig3 M → ℝ} (hg_cont : Continuous g)
    {Bg : ℝ} (hBg_one : 1 ≤ Bg) (hg_le : ∀ U : GaugeConfig3 M, |g U| ≤ Bg)
    (hg_inv : ∀ e ∉ B_links, ∀ (U : GaugeConfig3 M) (h : SU3),
      g (Function.update U e h) = g U) :
    |wilsonCovariance3 M β (wilsonLoopReal (witnessLoop M)) g -
      subsetCov3 M S β (wilsonLoopReal (witnessLoop M)) g| ≤
      1728 * (B_links.card : ℝ) ^ 2 * Bg * β * (8208 * β) ^ (R + 1) := by
  let f : GaugeConfig3 M → ℝ := wilsonLoopReal (witnessLoop M)
  have hf_cont : Continuous f := continuous_wilsonLoopReal (witnessLoop M)
  have hw_ub : ∀ p : Plaquette4D M, |(fun _ : Plaquette4D M => β) p| ≤ β := fun _ => by
    simp [abs_of_pos hβ_pos]
  have hsub_eq : (fun p : Plaquette4D M => if p ∈ S then (fun _ => β) p else 0) =
      subsetCoupling S β := rfl
  have hf_supp : ∀ e ∉ B_links, linkOsc e f = 0 := fun e he =>
    linkOsc_wilsonLoopReal_witness_eq_zero_of_not_mem (fun hm => he (hw_sub hm))
  have hg_supp : ∀ e ∉ B_links, linkOsc e g = 0 := fun e he =>
    linkOsc_eq_zero_of_update_eq hg_cont (hg_inv e he)
  have hfg_supp : ∀ e ∉ B_links, linkOsc e (fun U => f U * g U) = 0 := fun e he =>
    linkOsc_eq_zero_of_update_eq (hf_cont.mul hg_cont) fun U h => by
      change wilsonLoopReal (witnessLoop M) (Function.update U e h) *
          g (Function.update U e h) = wilsonLoopReal (witnessLoop M) U * g U
      rw [wilsonLoopReal_witness_update_of_not_mem U (fun hm => he (hw_sub hm)) h,
        hg_inv e he U h]
  have hfg_abs : ∀ U : GaugeConfig3 M, |f U * g U| ≤ Bg := fun U => by
    rw [abs_mul]
    calc
      |f U| * |g U| ≤ 1 * Bg :=
          mul_le_mul (abs_wilsonLoopReal_le_one (witnessLoop M) U) (hg_le U)
            (abs_nonneg _) zero_le_one
      _ = Bg := one_mul _
  have herr_fg := abs_inhomExpectation3_sub_restrict_le B_links hRS (fun _ => β) hβ_pos hβ_ub hw_ub
    (hf_cont.mul hg_cont) (B := 2 * Bg) (by linarith) hfg_supp
    (fun e _ => linkOsc_le_two_mul_of_abs_le e hfg_abs)
  have herr_f := abs_inhomExpectation3_sub_restrict_le B_links hRS (fun _ => β) hβ_pos hβ_ub hw_ub
    hf_cont (B := 2) (by norm_num) hf_supp
    (fun e _ => linkOsc_wilsonLoopReal_le_two (witnessLoop M) e)
  have herr_g := abs_inhomExpectation3_sub_restrict_le B_links hRS (fun _ => β) hβ_pos hβ_ub hw_ub
    hg_cont (B := 2 * Bg) (by linarith) hg_supp
    (fun e _ => linkOsc_le_two_mul_of_abs_le e hg_le)
  rw [hsub_eq] at herr_fg herr_f herr_g
  have hg_exp_le : |inhomExpectation3 M (fun _ => β) g| ≤ Bg :=
    abs_inhomExpectation3_le_of_forall (fun _ => β) hg_cont hg_le
  have hf_sub_le : |inhomExpectation3 M (subsetCoupling S β) f| ≤ 1 :=
    abs_inhomExpectation3_le_of_forall (subsetCoupling S β) hf_cont
      (abs_wilsonLoopReal_le_one (witnessLoop M))
  rw [wilsonCovariance3_eq_expectation_mul_sub M β hf_cont hg_cont,
    ← inhomExpectation3_const_coupling M β (fun U => f U * g U),
    ← inhomExpectation3_const_coupling M β f,
    ← inhomExpectation3_const_coupling M β g]
  unfold subsetCov3
  set a₁ := inhomExpectation3 M (fun _ => β) (fun U => f U * g U)
  set b₁ := inhomExpectation3 M (fun _ => β) f
  set c₁ := inhomExpectation3 M (fun _ => β) g
  set a₂ := inhomExpectation3 M (subsetCoupling S β) (fun U => f U * g U)
  set b₂ := inhomExpectation3 M (subsetCoupling S β) f
  set c₂ := inhomExpectation3 M (subsetCoupling S β) g
  have hdecomp : (a₁ - b₁ * c₁) - (a₂ - b₂ * c₂) =
      (a₁ - a₂) - ((b₁ - b₂) * c₁ + b₂ * (c₁ - c₂)) := by ring
  rw [hdecomp]
  calc
    |(a₁ - a₂) - ((b₁ - b₂) * c₁ + b₂ * (c₁ - c₂))|
        ≤ |a₁ - a₂| + |(b₁ - b₂) * c₁ + b₂ * (c₁ - c₂)| := abs_sub _ _
    _ ≤ |a₁ - a₂| + (|(b₁ - b₂) * c₁| + |b₂ * (c₁ - c₂)|) :=
        add_le_add (le_refl _) (abs_add_le _ _)
    _ = |a₁ - a₂| + |b₁ - b₂| * |c₁| + |b₂| * |c₁ - c₂| := by
        rw [abs_mul, abs_mul, add_assoc]
    _ ≤ (288 * (B_links.card : ℝ) ^ 2 * (2 * Bg) * β * (8208 * β) ^ (R + 1)) +
          (288 * (B_links.card : ℝ) ^ 2 * 2 * β * (8208 * β) ^ (R + 1)) * Bg +
          1 * (288 * (B_links.card : ℝ) ^ 2 * (2 * Bg) * β * (8208 * β) ^ (R + 1)) := by
        refine add_le_add (add_le_add herr_fg ?_) ?_
        · exact mul_le_mul herr_f hg_exp_le (abs_nonneg _) (by positivity)
        · exact mul_le_mul hf_sub_le herr_g (abs_nonneg _) zero_le_one
    _ = 1728 * (B_links.card : ℝ) ^ 2 * Bg * β * (8208 * β) ^ (R + 1) := by ring

/-! ## Section 2: Universal Volume-Independent Strong-Coupling Disproof Across All `M ≥ 63` -/

/-- **Uniform Volume-Independent Strong-Coupling Disproof (`M ≥ 63`)**:
There exist a single volume-independent threshold `β₀ ∈ (0, 1 / 25000]` and positive constants
`c_W, c_D, c_C > 0` (all independent of `M`) such that for every `M ≥ 63` and `β ∈ (0, β₀)`:
1. `⟨u(U_{γ_M})⟩_{3, M, β} ≤ -c_W * β ^ 56`,
2. `(d / dβ) ⟨u(U_{γ_M})⟩_{3, M, β} ≤ -c_D * β ^ 55`, and
3. `Cov_{3, M, β}(u(U_{γ_M}), u(U_{witnessPlaquette M})) ≤ -c_C * β ^ 55`. -/
theorem uniform_strong_coupling_griffiths_disproof :
    ∃ (β₀ c_W c_D c_C : ℝ),
      0 < β₀ ∧ β₀ ≤ 1 / 25000 ∧
      0 < c_W ∧ 0 < c_D ∧ 0 < c_C ∧
      ∀ (M : ℕ) [NeZero M], 63 ≤ M →
        ∀ β : ℝ, 0 < β → β < β₀ →
          wilsonExpectation3 M β (wilsonLoopReal (witnessLoop M)) ≤ -c_W * β ^ 56 ∧
          deriv (fun b : ℝ => wilsonExpectation3 M b (wilsonLoopReal (witnessLoop M))) β ≤
            -c_D * β ^ 55 ∧
          wilsonCovariance3 M β (wilsonLoopReal (witnessLoop M))
            (fun U => plaquetteRealTrace U (witnessPlaquette M)) ≤ -c_C * β ^ 55 := by
  obtain ⟨R₁, hR₁⟩ : ∃ r : ℕ, r = 60 := ⟨60, rfl⟩
  obtain ⟨R_mid, hRmid⟩ : ∃ r : ℕ, r = 61 := ⟨61, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ r : ℕ, r = 121 := ⟨121, rfl⟩
  have hc₀_pos : 0 < leadingCoeff56 := leadingCoeff56_pos
  obtain ⟨K₁, hK₁_def⟩ : ∃ x : ℝ, x = 396 * (19 : ℝ) ^ R₁ := ⟨_, rfl⟩
  obtain ⟨L_mid, hLmid_def⟩ : ∃ x : ℝ, x = 66 * (19 : ℝ) ^ R_mid := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂_def⟩ : ∃ x : ℝ, x = 396 * (19 : ℝ) ^ R₂ := ⟨_, rfl⟩
  have hK₁_ge : 1 ≤ K₁ := by
    have : (1 : ℝ) ≤ (19 : ℝ) ^ R₁ := one_le_pow₀ (by norm_num)
    rw [hK₁_def]; linarith
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one hK₁_ge
  have hLmid_pos : 0 < L_mid := by rw [hLmid_def]; positivity
  have hK₂_pos : 0 < K₂ := by rw [hK₂_def]; positivity
  obtain ⟨D_W, hDW_def⟩ : ∃ x : ℝ, x = 288 * (62 : ℝ) ^ 2 * 2 * (8208 : ℝ) ^ (R₁ + 1) := ⟨_, rfl⟩
  obtain ⟨D_C, hDC_def⟩ : ∃ x : ℝ, x = 1728 * (66 : ℝ) ^ 2 * 1 * (8208 : ℝ) ^ (R₁ + 1) := ⟨_, rfl⟩
  obtain ⟨D_D1, hDD1_def⟩ :
      ∃ x : ℝ, x = 288 * (62 : ℝ) ^ 2 * 2 * (12312 : ℝ) ^ (R₁ + 1) := ⟨_, rfl⟩
  obtain ⟨D_D2, hDD2_def⟩ :
      ∃ x : ℝ, x = 1728 * L_mid ^ 2 * K₁ * (8208 : ℝ) ^ (R₁ + 1) := ⟨_, rfl⟩
  obtain ⟨D_D, hDD_def⟩ : ∃ x : ℝ, x = D_D1 + D_D2 := ⟨_, rfl⟩
  have hDW_pos : 0 < D_W := by rw [hDW_def]; positivity
  have hDC_pos : 0 < D_C := by rw [hDC_def]; positivity
  have hDD_pos : 0 < D_D := by
    have h1 : 0 < D_D1 := by rw [hDD1_def]; positivity
    have h2 : 0 < D_D2 := by rw [hDD2_def]; positivity
    rw [hDD_def]; linarith
  obtain ⟨E₁, hE₁_def⟩ : ∃ x : ℝ, x = K₁ ^ 57 * Real.exp K₁ + 1 := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂_def⟩ :
      ∃ x : ℝ, x = (leadingCoeff56 + K₁ ^ 57 * Real.exp K₁) * Real.exp K₁ + 1 := ⟨_, rfl⟩
  obtain ⟨E₃, hE₃_def⟩ : ∃ x : ℝ, x = K₁ * K₂ ^ 56 * Real.exp K₂ + 1 := ⟨_, rfl⟩
  obtain ⟨E₄, hE₄_def⟩ :
      ∃ x : ℝ, x = K₁ * (leadingCoeff56 + K₂ ^ 57 * Real.exp K₂) * Real.exp K₂ + 1 := ⟨_, rfl⟩
  have hE₁_pos : 0 < E₁ := by rw [hE₁_def]; positivity
  have hE₂_pos : 0 < E₂ := by rw [hE₂_def]; positivity
  have hE₃_pos : 0 < E₃ := by rw [hE₃_def]; positivity
  have hE₄_pos : 0 < E₄ := by rw [hE₄_def]; positivity
  let b1 : ℝ := (leadingCoeff56 / 4) / E₁
  let b2 : ℝ := ((1 / 4) * leadingCoeff56 * Real.exp (-K₁)) / D_W
  let b3 : ℝ := ((1 / 4) * leadingCoeff56 * Real.exp (-K₁)) / E₂
  let b4 : ℝ := ((1 / 4) * leadingCoeff56 * Real.exp (-K₁)) / D_C
  let b5 : ℝ := (14 * leadingCoeff56) / E₃
  let b6 : ℝ := (14 * leadingCoeff56 * Real.exp (-K₂)) / E₄
  let b7 : ℝ := (14 * leadingCoeff56 * Real.exp (-K₂)) / D_D
  obtain ⟨β₀, hβ₀_def⟩ :
      ∃ x : ℝ, x = min (1 / 25000) (min b1 (min b2 (min b3 (min b4 (min b5 (min b6 b7)))))) :=
    ⟨_, rfl⟩
  have hβ₀_pos : 0 < β₀ := by
    rw [hβ₀_def]
    dsimp [b1, b2, b3, b4, b5, b6, b7]
    refine lt_min (by norm_num) (lt_min ?_ (lt_min ?_ (lt_min ?_ (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_))))))
    all_goals positivity
  have hβ₀_ub : β₀ ≤ 1 / 25000 := by rw [hβ₀_def]; exact min_le_left _ _
  obtain ⟨c_W, hcW_def⟩ : ∃ x : ℝ, x = (1 / 2) * leadingCoeff56 * Real.exp (-K₁) := ⟨_, rfl⟩
  obtain ⟨c_D, hcD_def⟩ : ∃ x : ℝ, x = 14 * leadingCoeff56 * Real.exp (-K₂) := ⟨_, rfl⟩
  obtain ⟨c_C, hcC_def⟩ : ∃ x : ℝ, x = (1 / 4) * leadingCoeff56 * Real.exp (-K₁) := ⟨_, rfl⟩
  have hcW_pos : 0 < c_W := by rw [hcW_def]; positivity
  have hcD_pos : 0 < c_D := by rw [hcD_def]; positivity
  have hcC_pos : 0 < c_C := by rw [hcC_def]; positivity
  refine ⟨β₀, c_W, c_D, c_C, hβ₀_pos, hβ₀_ub, hcW_pos, hcD_pos, hcC_pos,
    fun M _ hM β hβ_pos hβ_lt => ?_⟩
  have hβ_25k : β ≤ 1 / 25000 := le_of_lt (lt_of_lt_of_le hβ_lt hβ₀_ub)
  have hβ_le_one : β ≤ 1 := by linarith
  have hβ_le_16k : β ≤ 1 / 16416 := by linarith
  have hβ_le_24k : β ≤ 1 / 24624 := by linarith
  have hβ_lt' := hβ_lt; rw [hβ₀_def] at hβ_lt'
  have h_b1 : β ≤ b1 := le_of_lt (lt_of_lt_of_le hβ_lt'
    ((min_le_right _ _).trans (min_le_left _ _)))
  have h_b2 : β ≤ b2 := le_of_lt (lt_of_lt_of_le hβ_lt'
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have h_b3 : β ≤ b3 := le_of_lt (lt_of_lt_of_le hβ_lt'
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have h_b4 : β ≤ b4 := le_of_lt (lt_of_lt_of_le hβ_lt'
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have h_b5 : β ≤ b5 := le_of_lt (lt_of_lt_of_le hβ_lt'
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))
  have h_b6 : β ≤ b6 := le_of_lt (lt_of_lt_of_le hβ_lt'
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))))
  have h_b7 : β ≤ b7 := le_of_lt (lt_of_lt_of_le hβ_lt'
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))))
  -- Active plaquette regions `S₁` (radius `R₁ = 60`) and `S₂` (radius `R₂ = 121`)
  obtain ⟨S₀, hS₀_def⟩ : ∃ s : Finset (Link4D M), s = witnessAndPlaqLinks M := ⟨_, rfl⟩
  obtain ⟨S₁, hS₁_def⟩ : ∃ s : Finset (Plaquette4D M), s = activePlaquettes S₀ R₁ := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁_def⟩ : ∃ s : Finset (Link4D M), s = linkBall S₀ R_mid := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂_def⟩ : ∃ s : Finset (Plaquette4D M), s = activePlaquettes S₀ R₂ := ⟨_, rfl⟩
  have hw_sub_S₀ : witnessLinks M ⊆ S₀ := by rw [hS₀_def]; exact Finset.subset_union_left
  have hact_w_S₁ : activePlaquettes (witnessLinks M) R₁ ⊆ S₁ := by
    rw [hS₁_def]; exact activePlaquettes_subset_of_subset hw_sub_S₀ R₁
  have hsig_S₁ : ∀ j : Fin 56, (sigmaTuple56 M j).1 ∈ S₁ := fun j =>
    hact_w_S₁ (sigmaTuple56_mem_activePlaquettes_of_le (by omega) j)
  have hsig_S₂ : ∀ j : Fin 56, (sigmaTuple56 M j).1 ∈ S₂ := fun j => by
    rw [hS₂_def]
    exact (activePlaquettes_subset_of_subset hw_sub_S₀ R₂)
      (sigmaTuple56_mem_activePlaquettes_of_le (by omega) j)
  have hcard_S₀_le : S₀.card ≤ 66 := by rw [hS₀_def]; exact card_witnessAndPlaqLinks_le M
  have hcard_S₁ : (S₁.card : ℝ) ≤ K₁ := by
    have h1 : S₁.card ≤ 6 * S₀.card * 19 ^ R₁ := by
      rw [hS₁_def]; exact card_activePlaquettes_le S₀ R₁
    have h2 : 6 * S₀.card * 19 ^ R₁ ≤ 396 * 19 ^ R₁ :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : (S₁.card : ℝ) ≤ ((396 * 19 ^ R₁ : ℕ) : ℝ) := Nat.cast_le.mpr (h1.trans h2)
    rw [hK₁_def]; push_cast at h3; exact h3
  have hcard_B₁ : (B₁.card : ℝ) ≤ L_mid := by
    have h1 : B₁.card ≤ S₀.card * 19 ^ R_mid := by
      rw [hB₁_def]; exact card_linkBall_le S₀ R_mid
    have h2 : S₀.card * 19 ^ R_mid ≤ 66 * 19 ^ R_mid := Nat.mul_le_mul_right _ hcard_S₀_le
    have h3 : (B₁.card : ℝ) ≤ ((66 * 19 ^ R_mid : ℕ) : ℝ) := Nat.cast_le.mpr (h1.trans h2)
    rw [hLmid_def]; push_cast at h3; exact h3
  have hcard_S₂ : (S₂.card : ℝ) ≤ K₂ := by
    have h1 : S₂.card ≤ 6 * S₀.card * 19 ^ R₂ := by
      rw [hS₂_def]; exact card_activePlaquettes_le S₀ R₂
    have h2 : 6 * S₀.card * 19 ^ R₂ ≤ 396 * 19 ^ R₂ :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : (S₂.card : ℝ) ≤ ((396 * 19 ^ R₂ : ℕ) : ℝ) := Nat.cast_le.mpr (h1.trans h2)
    rw [hK₂_def]; push_cast at h3; exact h3
  have hβ_pow_R1_56 : β * β ^ (R₁ + 1) ≤ β * β ^ 56 := by
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hβ_pos)
    exact pow_le_pow_of_le_one (le_of_lt hβ_pos) hβ_le_one (by omega)
  have hβ_pow_R1_55 : β ^ (R₁ + 1) ≤ β * β ^ 55 := by
    have h1 : β ^ (R₁ + 1) ≤ β ^ 56 :=
      pow_le_pow_of_le_one (le_of_lt hβ_pos) hβ_le_one (by omega)
    have h2 : β ^ 56 = β * β ^ 55 := by rw [pow_succ']
    linarith only [h1, h2]
  have hβ_pow_R1_55_extra : β * β ^ (R₁ + 1) ≤ β * β ^ 55 := by
    calc
      β * β ^ (R₁ + 1) ≤ 1 * (β * β ^ 55) :=
          mul_le_mul hβ_le_one hβ_pow_R1_55 (by positivity) zero_le_one
      _ = β * β ^ 55 := one_mul _
  -- 1. Uniform Griffiths I upper bound: `⟨u(U_γ)⟩_{3, M, β} ≤ -c_W * β ^ 56`
  have hGI_unif : wilsonExpectation3 M β (wilsonLoopReal (witnessLoop M)) ≤ -c_W * β ^ 56 := by
    have hsm1 : K₁ ^ 57 * Real.exp K₁ * β ≤ leadingCoeff56 / 4 := by
      have h1 : β * E₁ ≤ leadingCoeff56 / 4 := (le_div_iff₀ hE₁_pos).mp h_b1
      rw [hE₁_def] at h1
      have h2 : β * (K₁ ^ 57 * Real.exp K₁ + 1) = K₁ ^ 57 * Real.exp K₁ * β + β := by ring
      linarith only [h1, h2, hβ_pos]
    have hsub_ub := (subsetExpectation_wilsonLoop_bounds hM hsig_S₁ hcard_S₁ hK₁_pos
      hβ_pos hβ_le_one).2 hsm1
    have hw_ub : ∀ p : Plaquette4D M, |(fun _ : Plaquette4D M => β) p| ≤ β := fun _ => by
      simp [abs_of_pos hβ_pos]
    have hdob := abs_inhomExpectation3_sub_restrict_le (witnessLinks M) hact_w_S₁
      (fun _ => β) hβ_pos hβ_le_16k hw_ub
      (continuous_wilsonLoopReal (witnessLoop M)) (B := 2) (by norm_num)
      (fun _ he => linkOsc_wilsonLoopReal_witness_eq_zero_of_not_mem he)
      (fun e _ => linkOsc_wilsonLoopReal_le_two (witnessLoop M) e)
    rw [inhomExpectation3_const_coupling] at hdob
    change |wilsonExpectation3 M β (wilsonLoopReal (witnessLoop M)) -
      inhomExpectation3 M (subsetCoupling S₁ β) (wilsonLoopReal (witnessLoop M))| ≤ _ at hdob
    have hcard_w : ((witnessLinks M).card : ℝ) ^ 2 ≤ (62 : ℝ) ^ 2 := by
      have hw62 : ((witnessLinks M).card : ℝ) ≤ 62 := by exact_mod_cast card_witnessLinks_le M
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hw62 2
    have hdob' : |wilsonExpectation3 M β (wilsonLoopReal (witnessLoop M)) -
        inhomExpectation3 M (subsetCoupling S₁ β) (wilsonLoopReal (witnessLoop M))| ≤
        (D_W * β) * β ^ 56 := by
      calc
        |wilsonExpectation3 M β (wilsonLoopReal (witnessLoop M)) -
            inhomExpectation3 M (subsetCoupling S₁ β) (wilsonLoopReal (witnessLoop M))|
            ≤ 288 * ((witnessLinks M).card : ℝ) ^ 2 * 2 * β * (8208 * β) ^ (R₁ + 1) := hdob
        _ ≤ 288 * (62 : ℝ) ^ 2 * 2 * β * (8208 * β) ^ (R₁ + 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) _)
              refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hβ_pos)
              linarith only [hcard_w]
        _ = D_W * (β * β ^ (R₁ + 1)) := by rw [hDW_def, mul_pow]; ring
        _ ≤ D_W * (β * β ^ 56) := mul_le_mul_of_nonneg_left hβ_pow_R1_56 (le_of_lt hDW_pos)
        _ = (D_W * β) * β ^ 56 := by ring
    have hDW_β : (D_W * β) * β ^ 56 ≤ ((1 / 4) * leadingCoeff56 * Real.exp (-K₁)) * β ^ 56 := by
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (le_of_lt hβ_pos) 56)
      have h1 : β * D_W ≤ (1 / 4) * leadingCoeff56 * Real.exp (-K₁) :=
        (le_div_iff₀ hDW_pos).mp h_b2
      linarith only [h1]
    have habs_ub := (abs_le.mp hdob').2
    rw [hcW_def]
    have hcomb : -(3 / 4) * leadingCoeff56 * Real.exp (-K₁) * β ^ 56 +
        ((1 / 4) * leadingCoeff56 * Real.exp (-K₁)) * β ^ 56 =
        -((1 / 2) * leadingCoeff56 * Real.exp (-K₁)) * β ^ 56 := by ring
    linarith only [hsub_ub, habs_ub, hDW_β, hcomb]
  -- 2. Uniform Griffiths II upper bound on deterministic `witnessPlaquette M`
  have hGII_unif : wilsonCovariance3 M β (wilsonLoopReal (witnessLoop M))
      (fun U => plaquetteRealTrace U (witnessPlaquette M)) ≤ -c_C * β ^ 55 := by
    have hsm_a : 1 * K₁ ^ 56 * Real.exp K₁ * β ≤ leadingCoeff56 / 4 := by
      have h1 : β * E₁ ≤ leadingCoeff56 / 4 := (le_div_iff₀ hE₁_pos).mp h_b1
      have hpow : K₁ ^ 56 * Real.exp K₁ ≤ K₁ ^ 57 * Real.exp K₁ := by
        refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos K₁))
        calc
          K₁ ^ 56 = K₁ ^ 56 * 1 := (mul_one _).symm
          _ ≤ K₁ ^ 56 * K₁ := mul_le_mul_of_nonneg_left hK₁_ge (pow_nonneg (le_of_lt hK₁_pos) 56)
          _ = K₁ ^ 57 := (pow_succ K₁ 56).symm
      have hpowβ : 1 * K₁ ^ 56 * Real.exp K₁ * β ≤ K₁ ^ 57 * Real.exp K₁ * β := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right hpow (le_of_lt hβ_pos)
      rw [hE₁_def] at h1
      have h2 : β * (K₁ ^ 57 * Real.exp K₁ + 1) = K₁ ^ 57 * Real.exp K₁ * β + β := by ring
      linarith only [h1, h2, hpowβ, hβ_pos]
    have hsm_b : 1 * (leadingCoeff56 + K₁ ^ 57 * Real.exp K₁) * Real.exp K₁ * β ≤
        (1 / 4) * leadingCoeff56 * Real.exp (-K₁) := by
      have h1 : β * E₂ ≤ (1 / 4) * leadingCoeff56 * Real.exp (-K₁) :=
        (le_div_iff₀ hE₂_pos).mp h_b3
      rw [hE₂_def] at h1
      have h2 : β * ((leadingCoeff56 + K₁ ^ 57 * Real.exp K₁) * Real.exp K₁ + 1) =
          1 * (leadingCoeff56 + K₁ ^ 57 * Real.exp K₁) * Real.exp K₁ * β + β := by ring
      linarith only [h1, h2, hβ_pos]
    have hsub_cov := subsetCov3_degree55_upper hM hsig_S₁ hcard_S₁ hK₁_pos
      (continuous_plaquetteRealTrace (witnessPlaquette M)) zero_lt_one
      (fun U => abs_plaquetteRealTrace_le_one U (witnessPlaquette M)) hc₀_pos
      (fun _ hn => integral_wilsonLoopReal_mul_plaq_mul_subsetPow_eq_zero_of_lt hM
        (witnessPlaquette M) S₁ hn)
      (by
        rw [integral_wilsonLoopReal_mul_witnessPlaq_mul_subsetPow_fifty_five hM hsig_S₁,
          neg_div_nine_eighteen56_eq])
      hβ_pos hβ_le_one hsm_a hsm_b
    have hact_S₀_S₁ : activePlaquettes S₀ R₁ ⊆ S₁ := by rw [hS₁_def]
    have hdob_cov := abs_wilsonCovariance3_sub_subsetCov3_le hw_sub_S₀ hact_S₀_S₁
      hβ_pos hβ_le_16k (continuous_plaquetteRealTrace (witnessPlaquette M)) (le_refl 1)
      (fun U => abs_plaquetteRealTrace_le_one U (witnessPlaquette M))
      (fun e he U h => plaquetteRealTrace_update_of_not_mem U (witnessPlaquette M)
        (fun hm => he (by rw [hS₀_def]; exact Finset.mem_union_right _ hm)) h)
    have hcard_S₀_sq : (S₀.card : ℝ) ^ 2 ≤ (66 : ℝ) ^ 2 := by
      have hc : (S₀.card : ℝ) ≤ 66 := by exact_mod_cast hcard_S₀_le
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
    have hdob_cov' :
        |wilsonCovariance3 M β (wilsonLoopReal (witnessLoop M))
            (fun U => plaquetteRealTrace U (witnessPlaquette M)) -
          subsetCov3 M S₁ β (wilsonLoopReal (witnessLoop M))
            (fun U => plaquetteRealTrace U (witnessPlaquette M))| ≤
        (D_C * β) * β ^ 55 := by
      calc
        |wilsonCovariance3 M β (wilsonLoopReal (witnessLoop M))
            (fun U => plaquetteRealTrace U (witnessPlaquette M)) -
          subsetCov3 M S₁ β (wilsonLoopReal (witnessLoop M))
            (fun U => plaquetteRealTrace U (witnessPlaquette M))|
            ≤ 1728 * (S₀.card : ℝ) ^ 2 * 1 * β * (8208 * β) ^ (R₁ + 1) := hdob_cov
        _ ≤ 1728 * (66 : ℝ) ^ 2 * 1 * β * (8208 * β) ^ (R₁ + 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) _)
              refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hβ_pos)
              linarith only [hcard_S₀_sq]
        _ = D_C * (β * β ^ (R₁ + 1)) := by rw [hDC_def, mul_pow]; ring
        _ ≤ D_C * (β * β ^ 55) := mul_le_mul_of_nonneg_left hβ_pow_R1_55_extra (le_of_lt hDC_pos)
        _ = (D_C * β) * β ^ 55 := by ring
    have hDC_β : (D_C * β) * β ^ 55 ≤ ((1 / 4) * leadingCoeff56 * Real.exp (-K₁)) * β ^ 55 := by
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (le_of_lt hβ_pos) 55)
      have h1 : β * D_C ≤ (1 / 4) * leadingCoeff56 * Real.exp (-K₁) :=
        (le_div_iff₀ hDC_pos).mp h_b4
      linarith only [h1]
    have habs_ub := (abs_le.mp hdob_cov').2
    rw [hcC_def]
    have hcomb : -(1 / 2) * leadingCoeff56 * Real.exp (-K₁) * β ^ 55 +
        ((1 / 4) * leadingCoeff56 * Real.exp (-K₁)) * β ^ 55 =
        -((1 / 4) * leadingCoeff56 * Real.exp (-K₁)) * β ^ 55 := by ring
    linarith only [hsub_cov, habs_ub, hDC_β, hcomb]
  -- 3. Uniform derivative upper bound: `(d / dβ) ⟨u(U_γ)⟩_{3, M, β} ≤ -c_D * β ^ 55`
  have hDeriv_unif :
      deriv (fun b : ℝ => wilsonExpectation3 M b (wilsonLoopReal (witnessLoop M))) β ≤
        -c_D * β ^ 55 := by
    let f : GaugeConfig3 M → ℝ := wilsonLoopReal (witnessLoop M)
    have hf_cont : Continuous f := continuous_wilsonLoopReal (witnessLoop M)
    have hderiv_eq := (hasDerivAt_wilsonExpectation3 M hf_cont β).deriv
    rw [hderiv_eq]
    have hsplit : (∑ Q : Plaquette4D M,
        wilsonCovariance3 M β f (fun U => plaquetteRealTrace U Q)) =
        (∑ Q ∈ S₁, wilsonCovariance3 M β f (fun U => plaquetteRealTrace U Q)) +
        (∑ Q ∈ Finset.univ \ S₁, wilsonCovariance3 M β f (fun U => plaquetteRealTrace U Q)) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ S₁)]
    rw [hsplit]
    have hins : (∑ Q ∈ S₁, wilsonCovariance3 M β f (fun U => plaquetteRealTrace U Q)) =
        wilsonCovariance3 M β f (subsetPlaquetteRealTrace S₁) :=
      (wilsonCovariance3_finset_sum_right M β hf_cont S₁
        (fun Q U => plaquetteRealTrace U Q) (fun Q _ => continuous_plaquetteRealTrace Q)).symm
    rw [hins]
    -- Tail outside `S₁`
    have htail := sum_abs_wilsonCovariance3_outside_le (witnessLinks M) hact_w_S₁
      hβ_pos hβ_le_24k hf_cont (B := 2) (by norm_num)
      (fun _ he => linkOsc_wilsonLoopReal_witness_eq_zero_of_not_mem he)
      (fun e _ => linkOsc_wilsonLoopReal_le_two (witnessLoop M) e)
    have hcard_w : ((witnessLinks M).card : ℝ) ^ 2 ≤ (62 : ℝ) ^ 2 := by
      have hw62 : ((witnessLinks M).card : ℝ) ≤ 62 := by exact_mod_cast card_witnessLinks_le M
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hw62 2
    have hDD1_pos : 0 < D_D1 := by rw [hDD1_def]; positivity
    have htail_ub : (∑ Q ∈ Finset.univ \ S₁,
        wilsonCovariance3 M β f (fun U => plaquetteRealTrace U Q)) ≤
        D_D1 * (β * β ^ 55) := by
      calc
        (∑ Q ∈ Finset.univ \ S₁,
            wilsonCovariance3 M β f (fun U => plaquetteRealTrace U Q))
            ≤ |∑ Q ∈ Finset.univ \ S₁,
                wilsonCovariance3 M β f (fun U => plaquetteRealTrace U Q)| := le_abs_self _
        _ ≤ ∑ Q ∈ Finset.univ \ S₁,
              |wilsonCovariance3 M β f (fun U => plaquetteRealTrace U Q)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ 288 * ((witnessLinks M).card : ℝ) ^ 2 * 2 * (12312 * β) ^ (R₁ + 1) := htail
        _ ≤ 288 * (62 : ℝ) ^ 2 * 2 * (12312 * β) ^ (R₁ + 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) _)
              linarith only [hcard_w]
        _ = D_D1 * β ^ (R₁ + 1) := by rw [hDD1_def, mul_pow]; ring
        _ ≤ D_D1 * (β * β ^ 55) := mul_le_mul_of_nonneg_left hβ_pow_R1_55 (le_of_lt hDD1_pos)
    -- Truncation of `Cov(f, H_{S₁})` onto `S₂`
    have hw_sub_B₁ : witnessLinks M ⊆ B₁ := by
      rw [hB₁_def]; exact hw_sub_S₀.trans (linkBall_mono S₀ (by omega : 0 ≤ R_mid))
    have hact_B₁_S₂ : activePlaquettes B₁ R₁ ⊆ S₂ := by
      rw [hB₁_def, hS₂_def]
      have h1 : activePlaquettes (linkBall S₀ R_mid) R₁ ⊆ activePlaquettes S₀ (R_mid + R₁) :=
        activePlaquettes_linkBall_subset S₀ R_mid R₁
      exact h1.trans (activePlaquettes_mono S₀ (by omega : R_mid + R₁ ≤ R₂))
    have hHS₁_inv : ∀ e ∉ B₁, ∀ (U : GaugeConfig3 M) (h : SU3),
        subsetPlaquetteRealTrace S₁ (Function.update U e h) = subsetPlaquetteRealTrace S₁ U := by
      intro e he U h
      refine subsetPlaquetteRealTrace_update_of_not_mem S₁ U (fun p hp hm => he ?_) h
      rw [hS₁_def] at hp
      rw [hB₁_def]
      have hsub : plaquetteLinks p ⊆ linkBall S₀ (R₁ + 1) := plaquetteLinks_subset_linkBall_succ hp
      exact linkBall_mono S₀ (by omega : R₁ + 1 ≤ R_mid) (hsub hm)
    have hdob_S₂ := abs_wilsonCovariance3_sub_subsetCov3_le hw_sub_B₁ hact_B₁_S₂
      hβ_pos hβ_le_16k (continuous_subsetPlaquetteRealTrace S₁) hK₁_ge
      (fun U => (abs_subsetPlaquetteRealTrace_le_card S₁ U).trans hcard_S₁) hHS₁_inv
    have hcard_B₁_sq : (B₁.card : ℝ) ^ 2 ≤ L_mid ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_B₁ 2
    have hDD2_pos : 0 < D_D2 := by rw [hDD2_def]; positivity
    have hdob_S₂' : |wilsonCovariance3 M β f (subsetPlaquetteRealTrace S₁) -
        subsetCov3 M S₂ β f (subsetPlaquetteRealTrace S₁)| ≤
        D_D2 * (β * β ^ 55) := by
      calc
        |wilsonCovariance3 M β f (subsetPlaquetteRealTrace S₁) -
            subsetCov3 M S₂ β f (subsetPlaquetteRealTrace S₁)|
            ≤ 1728 * (B₁.card : ℝ) ^ 2 * K₁ * β * (8208 * β) ^ (R₁ + 1) := hdob_S₂
        _ ≤ 1728 * L_mid ^ 2 * K₁ * β * (8208 * β) ^ (R₁ + 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) _)
              have hsq : 1728 * (B₁.card : ℝ) ^ 2 ≤ 1728 * L_mid ^ 2 := by
                linarith only [hcard_B₁_sq]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hsq (le_of_lt hK₁_pos)) (le_of_lt hβ_pos)
        _ = D_D2 * (β * β ^ (R₁ + 1)) := by rw [hDD2_def, mul_pow]; ring
        _ ≤ D_D2 * (β * β ^ 55) := mul_le_mul_of_nonneg_left hβ_pow_R1_55_extra (le_of_lt hDD2_pos)
    -- Subset covariance `subsetCov3 M S₂ β f (subsetPlaquetteRealTrace S₁)`
    have hsm_d1 : K₁ * K₂ ^ 56 * Real.exp K₂ * β ≤ (56 * leadingCoeff56) / 4 := by
      have h1 : β * E₃ ≤ 14 * leadingCoeff56 := (le_div_iff₀ hE₃_pos).mp h_b5
      rw [hE₃_def] at h1
      have h2 : β * (K₁ * K₂ ^ 56 * Real.exp K₂ + 1) =
          K₁ * K₂ ^ 56 * Real.exp K₂ * β + β := by ring
      have h3 : (14 : ℝ) * leadingCoeff56 = (56 * leadingCoeff56) / 4 := by ring
      linarith only [h1, h2, h3, hβ_pos]
    have hsm_d2 : K₁ * (leadingCoeff56 + K₂ ^ 57 * Real.exp K₂) * Real.exp K₂ * β ≤
        (1 / 4) * (56 * leadingCoeff56) * Real.exp (-K₂) := by
      have h1 : β * E₄ ≤ 14 * leadingCoeff56 * Real.exp (-K₂) := (le_div_iff₀ hE₄_pos).mp h_b6
      rw [hE₄_def] at h1
      have h2 : β * (K₁ * (leadingCoeff56 + K₂ ^ 57 * Real.exp K₂) * Real.exp K₂ + 1) =
          K₁ * (leadingCoeff56 + K₂ ^ 57 * Real.exp K₂) * Real.exp K₂ * β + β := by ring
      have h3 : (14 : ℝ) * leadingCoeff56 * Real.exp (-K₂) =
          (1 / 4) * (56 * leadingCoeff56) * Real.exp (-K₂) := by ring
      linarith only [h1, h2, h3, hβ_pos]
    have hsub_d := subsetCov3_degree55_upper hM hsig_S₂ hcard_S₂ hK₂_pos
      (continuous_subsetPlaquetteRealTrace S₁) hK₁_pos
      (fun U => (abs_subsetPlaquetteRealTrace_le_card S₁ U).trans hcard_S₁)
      (mul_pos (by norm_num) hc₀_pos)
      (fun _ hn => integral_wilsonLoopReal_mul_subset_mul_subsetPow_eq_zero_of_lt hM S₁ S₂ hn)
      (by
        rw [integral_wilsonLoopReal_mul_subset_mul_subsetPow_fifty_five hM hsig_S₁ hsig_S₂,
          neg_div_nine_eighteen56_eq]
        have hfac56 : (Nat.factorial 56 : ℝ) = 56 * (Nat.factorial 55 : ℝ) := by
          rw [Nat.factorial_succ 55, Nat.cast_mul]; norm_num
        rw [hfac56]; ring)
      hβ_pos hβ_le_one hsm_d1 hsm_d2
    have hDD_β : (D_D * β) * β ^ 55 ≤ (14 * leadingCoeff56 * Real.exp (-K₂)) * β ^ 55 := by
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (le_of_lt hβ_pos) 55)
      have h1 : β * D_D ≤ 14 * leadingCoeff56 * Real.exp (-K₂) := (le_div_iff₀ hDD_pos).mp h_b7
      linarith only [h1]
    have habs_S₂ := (abs_le.mp hdob_S₂').2
    rw [hDD_def] at hDD_β
    rw [hcD_def]
    have hcomb : -(1 / 2) * (56 * leadingCoeff56) * Real.exp (-K₂) * β ^ 55 +
        (14 * leadingCoeff56 * Real.exp (-K₂)) * β ^ 55 =
        -(14 * leadingCoeff56 * Real.exp (-K₂)) * β ^ 55 := by ring
    have hsum_dd : D_D1 * (β * β ^ 55) + D_D2 * (β * β ^ 55) =
        ((D_D1 + D_D2) * β) * β ^ 55 := by ring
    linarith only [hsub_d, habs_S₂, htail_ub, hDD_β, hcomb, hsum_dd]
  exact ⟨hGI_unif, hDeriv_unif, hGII_unif⟩

/-! ## Section 3: Infinite-Volume `ℤ⁴` Thermodynamic Limit (`M → ∞`) -/

private theorem tendsto_poly12_mul_half_pow (C : ℝ) :
    Tendsto (fun L : ℕ => C * (2 * (L : ℝ) + 10) ^ 12 * (1 / 2 : ℝ) ^ L) atTop (𝓝 0) := by
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) ^ 12 / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 12 (by norm_num : (1 : ℝ) < 2)
  have hshift : Tendsto (fun L : ℕ => ((L + 1 : ℕ) : ℝ) ^ 12 / (2 : ℝ) ^ (L + 1)) atTop (𝓝 0) :=
    hbase.comp (tendsto_add_atTop_nat 1)
  have hdom : Tendsto
      (fun L : ℕ => (|C| * (10 : ℝ) ^ 12 * 2) * (((L + 1 : ℕ) : ℝ) ^ 12 / (2 : ℝ) ^ (L + 1)))
      atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul hshift
  have habs :
      Tendsto (fun L : ℕ => |C * (2 * (L : ℝ) + 10) ^ 12 * (1 / 2 : ℝ) ^ L|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => abs_nonneg _) (fun L => ?_) hdom
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have h1 : 2 * (L : ℝ) + 10 ≤ 10 * ((L + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hpow : (2 * (L : ℝ) + 10) ^ 12 ≤ (10 : ℝ) ^ 12 * ((L + 1 : ℕ) : ℝ) ^ 12 := by
      calc
        (2 * (L : ℝ) + 10) ^ 12 ≤ (10 * ((L + 1 : ℕ) : ℝ)) ^ 12 :=
          pow_le_pow_left₀ (by positivity) h1 12
        _ = (10 : ℝ) ^ 12 * ((L + 1 : ℕ) : ℝ) ^ 12 := mul_pow _ _ _
    have hhalf : (1 / 2 : ℝ) ^ L = 2 / (2 : ℝ) ^ (L + 1) := by
      rw [one_div, inv_pow, pow_succ]
      field_simp
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * (L : ℝ) + 10) ^ 12),
      abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ L), hhalf]
    calc
      |C| * (2 * (L : ℝ) + 10) ^ 12 * (2 / (2 : ℝ) ^ (L + 1))
          ≤ |C| * ((10 : ℝ) ^ 12 * ((L + 1 : ℕ) : ℝ) ^ 12) * (2 / (2 : ℝ) ^ (L + 1)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hpow (abs_nonneg C)
      _ = (|C| * (10 : ℝ) ^ 12 * 2) * (((L + 1 : ℕ) : ℝ) ^ 12 / (2 : ℝ) ^ (L + 1)) := by ring
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)

private theorem exists_tendstoUniformlyOn_of_box_approx
    {F : ℕ+ → ℝ → ℝ} {G : ℕ → ℝ → ℝ} {ε : ℕ → ℝ} {M₀ : ℕ → ℕ} {I : Set ℝ}
    (hε_nn : ∀ L : ℕ, 0 ≤ ε L)
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (happrox : ∀ (L : ℕ) (M : ℕ+), M₀ L ≤ (M : ℕ) → ∀ β ∈ I, |F M β - G L β| ≤ ε L) :
    ∃ F_inf : ℝ → ℝ, TendstoUniformlyOn F F_inf atTop I := by
  classical
  have hcauchy : ∀ β ∈ I, CauchySeq (fun L : ℕ => G L β) := by
    intro β hβ
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have hδ2 : 0 < δ / 2 := half_pos hδ
    have hev : ∀ᶠ L in atTop, ε L < δ / 2 := by
      have h1 := (Metric.tendsto_nhds.mp hε_lim) (δ / 2) hδ2
      refine h1.mono fun L hL => ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε_nn L)] at hL
      exact hL
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    refine ⟨N, fun L₁ hL₁ L₂ hL₂ => ?_⟩
    let Mbig : ℕ+ := ⟨max (M₀ L₁) (M₀ L₂) + 1, by omega⟩
    have hM1 : M₀ L₁ ≤ (Mbig : ℕ) := le_trans (le_max_left _ _) (Nat.le_succ _)
    have hM2 : M₀ L₂ ≤ (Mbig : ℕ) := le_trans (le_max_right _ _) (Nat.le_succ _)
    rw [Real.dist_eq]
    calc
      |G L₁ β - G L₂ β|
          ≤ |F Mbig β - G L₁ β| + |F Mbig β - G L₂ β| := by
            have hsub : G L₁ β - G L₂ β = (F Mbig β - G L₂ β) - (F Mbig β - G L₁ β) := by ring
            rw [hsub]
            exact (abs_sub _ _).trans (by rw [add_comm])
      _ ≤ ε L₁ + ε L₂ := add_le_add (happrox L₁ Mbig hM1 β hβ) (happrox L₂ Mbig hM2 β hβ)
      _ < δ / 2 + δ / 2 := add_lt_add (hN L₁ hL₁) (hN L₂ hL₂)
      _ = δ := add_halves δ
  have hex : ∀ β : ℝ, ∃ y : ℝ, β ∈ I → Tendsto (fun L : ℕ => G L β) atTop (𝓝 y) := by
    intro β
    by_cases hβ : β ∈ I
    · obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hcauchy β hβ)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hβ⟩
  let F_inf : ℝ → ℝ := fun β => Classical.choose (hex β)
  have hG_lim : ∀ β ∈ I, Tendsto (fun L : ℕ => G L β) atTop (𝓝 (F_inf β)) :=
    fun β hβ => Classical.choose_spec (hex β) hβ
  have hG_err : ∀ (L₁ : ℕ) (β : ℝ), β ∈ I → |G L₁ β - F_inf β| ≤ ε L₁ := by
    intro L₁ β hβ
    have hlhs : Tendsto (fun L₂ : ℕ => |G L₁ β - G L₂ β|) atTop (𝓝 |G L₁ β - F_inf β|) :=
      (tendsto_const_nhds.sub (hG_lim β hβ)).abs
    have hrhs : Tendsto (fun L₂ : ℕ => ε L₁ + ε L₂) atTop (𝓝 (ε L₁ + 0)) :=
      tendsto_const_nhds.add hε_lim
    rw [add_zero] at hrhs
    refine le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun L₂ => ?_)
    dsimp only
    let Mbig : ℕ+ := ⟨max (M₀ L₁) (M₀ L₂) + 1, by omega⟩
    have hM1 : M₀ L₁ ≤ (Mbig : ℕ) := le_trans (le_max_left _ _) (Nat.le_succ _)
    have hM2 : M₀ L₂ ≤ (Mbig : ℕ) := le_trans (le_max_right _ _) (Nat.le_succ _)
    have hsub : G L₁ β - G L₂ β = (F Mbig β - G L₂ β) - (F Mbig β - G L₁ β) := by ring
    rw [hsub]
    exact ((abs_sub _ _).trans (by rw [add_comm])).trans
      (add_le_add (happrox L₁ Mbig hM1 β hβ) (happrox L₂ Mbig hM2 β hβ))
  refine ⟨F_inf, Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_⟩
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hev : ∃ L : ℕ, ε L < δ / 2 := by
    have h1 := (Metric.tendsto_nhds.mp hε_lim) (δ / 2) hδ2
    obtain ⟨L, hL⟩ := h1.exists
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε_nn L)] at hL
    exact ⟨L, hL⟩
  rcases hev with ⟨L, hL⟩
  rw [Filter.eventually_atTop]
  let Mcut : ℕ+ := ⟨M₀ L + 1, by omega⟩
  refine ⟨Mcut, fun M hM β hβ => ?_⟩
  have hML : M₀ L ≤ (M : ℕ) := by
    have h1 : (Mcut : ℕ) ≤ (M : ℕ) := hM
    dsimp [Mcut] at h1
    omega
  rw [Real.dist_eq]
  calc
    |F_inf β - F M β| = |F M β - F_inf β| := abs_sub_comm _ _
    _ ≤ |F M β - G L β| + |G L β - F_inf β| := abs_sub_le _ _ _
    _ ≤ ε L + ε L := add_le_add (happrox L M hML β hβ) (hG_err L β hβ)
    _ < δ / 2 + δ / 2 := add_lt_add hL hL
    _ = δ := add_halves δ

private theorem exists_infinite_volume_wilsonExpectation :
    ∃ W_inf : ℝ → ℝ,
      TendstoUniformlyOn
        (fun (M : ℕ+) (β : ℝ) =>
          wilsonExpectation3 (M : ℕ) β (wilsonLoopReal (witnessLoop (M : ℕ))))
        W_inf atTop (Set.Ioo 0 (1 / 25000)) := by
  let C1 : ℝ := 288 * (62 : ℝ) ^ 2 * 2
  refine exists_tendstoUniformlyOn_of_box_approx
    (G := fun L β => boxExpectation3 L β (boxWilsonLoop L))
    (ε := fun L => C1 * (2 * (L : ℝ) + 10) ^ 12 * (1 / 2 : ℝ) ^ L)
    (M₀ := fun L => 2 * L + 10)
    (fun L => by dsimp [C1]; positivity)
    (tendsto_poly12_mul_half_pow C1)
    fun L M hML β hβ => ?_
  have hβ_pos : 0 < β := hβ.1
  have hβ_ub : β ≤ 1 / 25000 := le_of_lt hβ.2
  have hsub_cube : activePlaquettes (witnessLinks (M : ℕ)) L ⊆ cubePlaquettes (M : ℕ) L :=
    activePlaquettes_subset_cubePlaquettes (inCubeRange_witnessLinks (M : ℕ) L)
      (by omega) (by omega)
  have hw_ub : ∀ p : Plaquette4D (M : ℕ), |(fun _ : Plaquette4D (M : ℕ) => β) p| ≤ β := fun _ => by
    simp [abs_of_pos hβ_pos]
  have hdob := abs_inhomExpectation3_sub_restrict_le (witnessLinks (M : ℕ)) hsub_cube
    (fun _ => β) hβ_pos (by linarith) hw_ub
    (continuous_wilsonLoopReal (witnessLoop (M : ℕ))) (B := 2) (by norm_num)
    (fun _ he => linkOsc_wilsonLoopReal_witness_eq_zero_of_not_mem he)
    (fun e _ => linkOsc_wilsonLoopReal_le_two (witnessLoop (M : ℕ)) e)
  rw [inhomExpectation3_const_coupling] at hdob
  change |wilsonExpectation3 (M : ℕ) β (wilsonLoopReal (witnessLoop (M : ℕ))) -
    inhomExpectation3 (M : ℕ) (subsetCoupling (cubePlaquettes (M : ℕ) L) β)
      (wilsonLoopReal (witnessLoop (M : ℕ)))| ≤ _ at hdob
  rw [inhomExpectation3_subsetCoupling_cubePlaquettes_eq_boxExpectation3 hML β
    (continuous_boxWilsonLoop L) (fun U => (boxWilsonLoop_restrictToBox (M : ℕ) L U).symm)] at hdob
  have hcard_w : ((witnessLinks (M : ℕ)).card : ℝ) ^ 2 ≤ (62 : ℝ) ^ 2 := by
    have hw62 : ((witnessLinks (M : ℕ)).card : ℝ) ≤ 62 := by
      exact_mod_cast card_witnessLinks_le (M : ℕ)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hw62 2
  have hpow : (8208 * β) ^ (L + 1) ≤ (1 / 2 : ℝ) ^ L := by
    calc
      (8208 * β) ^ (L + 1) ≤ (1 / 2 : ℝ) ^ (L + 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith) (L + 1)
      _ ≤ (1 / 2 : ℝ) ^ L :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ L)
  have hpoly_ge_one : (1 : ℝ) ≤ (2 * (L : ℝ) + 10) ^ 12 :=
    one_le_pow₀ (by have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L; linarith)
  calc
    |wilsonExpectation3 (M : ℕ) β (wilsonLoopReal (witnessLoop (M : ℕ))) -
        boxExpectation3 L β (boxWilsonLoop L)|
        ≤ 288 * ((witnessLinks (M : ℕ)).card : ℝ) ^ 2 * 2 * β * (8208 * β) ^ (L + 1) := hdob
    _ ≤ C1 * 1 * (1 / 2 : ℝ) ^ L := by
          dsimp [C1]
          have h1 : 288 * ((witnessLinks (M : ℕ)).card : ℝ) ^ 2 * 2 * β ≤
              288 * (62 : ℝ) ^ 2 * 2 * 1 := by nlinarith [hβ_pos]
          exact mul_le_mul h1 hpow (pow_nonneg (by positivity) _) (by positivity)
    _ ≤ C1 * (2 * (L : ℝ) + 10) ^ 12 * (1 / 2 : ℝ) ^ L := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by norm_num) L)
          exact mul_le_mul_of_nonneg_left hpoly_ge_one (by dsimp [C1]; positivity)

private theorem exists_infinite_volume_witnessPlaqCov :
    ∃ C_inf : ℝ → ℝ,
      TendstoUniformlyOn
        (fun (M : ℕ+) (β : ℝ) =>
          wilsonCovariance3 (M : ℕ) β (wilsonLoopReal (witnessLoop (M : ℕ)))
            (fun U => plaquetteRealTrace U (witnessPlaquette (M : ℕ))))
        C_inf atTop (Set.Ioo 0 (1 / 25000)) := by
  let C2 : ℝ := 1728 * (66 : ℝ) ^ 2
  refine exists_tendstoUniformlyOn_of_box_approx
    (G := fun L β =>
      boxExpectation3 L β (fun V => boxWilsonLoop L V * boxWitnessPlaq L V) -
        boxExpectation3 L β (boxWilsonLoop L) * boxExpectation3 L β (boxWitnessPlaq L))
    (ε := fun L => C2 * (2 * (L : ℝ) + 10) ^ 12 * (1 / 2 : ℝ) ^ L)
    (M₀ := fun L => 2 * L + 10)
    (fun L => by dsimp [C2]; positivity)
    (tendsto_poly12_mul_half_pow C2)
    fun L M hML β hβ => ?_
  have hβ_pos : 0 < β := hβ.1
  have hβ_ub : β ≤ 1 / 25000 := le_of_lt hβ.2
  let S₀ : Finset (Link4D (M : ℕ)) := witnessAndPlaqLinks (M : ℕ)
  have hw_sub : witnessLinks (M : ℕ) ⊆ S₀ := Finset.subset_union_left
  have hsub_cube : activePlaquettes S₀ L ⊆ cubePlaquettes (M : ℕ) L :=
    activePlaquettes_subset_cubePlaquettes (inCubeRange_witnessAndPlaqLinks (M : ℕ) L)
      (by omega) (by omega)
  have hdob := abs_wilsonCovariance3_sub_subsetCov3_le hw_sub hsub_cube
    hβ_pos (by linarith) (continuous_plaquetteRealTrace (witnessPlaquette (M : ℕ))) (le_refl 1)
    (fun U => abs_plaquetteRealTrace_le_one U (witnessPlaquette (M : ℕ)))
    (fun e he U h => plaquetteRealTrace_update_of_not_mem U (witnessPlaquette (M : ℕ))
      (fun hm => he (Finset.mem_union_right _ hm)) h)
  have hbox_eq :
      subsetCov3 (M : ℕ) (cubePlaquettes (M : ℕ) L) β
        (wilsonLoopReal (witnessLoop (M : ℕ)))
        (fun U => plaquetteRealTrace U (witnessPlaquette (M : ℕ))) =
      boxExpectation3 L β (fun V => boxWilsonLoop L V * boxWitnessPlaq L V) -
        boxExpectation3 L β (boxWilsonLoop L) * boxExpectation3 L β (boxWitnessPlaq L) := by
    unfold subsetCov3
    rw [inhomExpectation3_subsetCoupling_cubePlaquettes_eq_boxExpectation3 hML β
      (Φ := fun V : BoxConfig3 L => boxWilsonLoop L V * boxWitnessPlaq L V)
      ((continuous_boxWilsonLoop L).mul (continuous_boxWitnessPlaq L))
      (fun U => by
        rw [boxWilsonLoop_restrictToBox, boxWitnessPlaq_restrictToBox]),
      inhomExpectation3_subsetCoupling_cubePlaquettes_eq_boxExpectation3 hML β
        (continuous_boxWilsonLoop L) (fun U => (boxWilsonLoop_restrictToBox (M : ℕ) L U).symm),
      inhomExpectation3_subsetCoupling_cubePlaquettes_eq_boxExpectation3 hML β
        (continuous_boxWitnessPlaq L) (fun U => (boxWitnessPlaq_restrictToBox (M : ℕ) L U).symm)]
  rw [hbox_eq] at hdob
  have hcard_S₀ : (S₀.card : ℝ) ^ 2 ≤ (66 : ℝ) ^ 2 := by
    have hc : (S₀.card : ℝ) ≤ 66 := by exact_mod_cast card_witnessAndPlaqLinks_le (M : ℕ)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
  have hpow : (8208 * β) ^ (L + 1) ≤ (1 / 2 : ℝ) ^ L := by
    calc
      (8208 * β) ^ (L + 1) ≤ (1 / 2 : ℝ) ^ (L + 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith) (L + 1)
      _ ≤ (1 / 2 : ℝ) ^ L :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ L)
  have hpoly_ge_one : (1 : ℝ) ≤ (2 * (L : ℝ) + 10) ^ 12 :=
    one_le_pow₀ (by have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L; linarith)
  calc
    |wilsonCovariance3 (M : ℕ) β (wilsonLoopReal (witnessLoop (M : ℕ)))
        (fun U => plaquetteRealTrace U (witnessPlaquette (M : ℕ))) -
      (boxExpectation3 L β (fun V => boxWilsonLoop L V * boxWitnessPlaq L V) -
        boxExpectation3 L β (boxWilsonLoop L) * boxExpectation3 L β (boxWitnessPlaq L))|
        ≤ 1728 * (S₀.card : ℝ) ^ 2 * 1 * β * (8208 * β) ^ (L + 1) := hdob
    _ ≤ C2 * 1 * (1 / 2 : ℝ) ^ L := by
          dsimp [C2]
          have h1 : 1728 * (S₀.card : ℝ) ^ 2 * 1 * β ≤ 1728 * (66 : ℝ) ^ 2 * 1 := by
            nlinarith [hβ_pos]
          exact mul_le_mul h1 hpow (pow_nonneg (by positivity) _) (by positivity)
    _ ≤ C2 * (2 * (L : ℝ) + 10) ^ 12 * (1 / 2 : ℝ) ^ L := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by norm_num) L)
          exact mul_le_mul_of_nonneg_left hpoly_ge_one (by dsimp [C2]; positivity)

private theorem exists_infinite_volume_wilsonDeriv :
    ∃ D_inf : ℝ → ℝ,
      TendstoUniformlyOn
        (fun (M : ℕ+) (β : ℝ) =>
          deriv (fun b : ℝ =>
            wilsonExpectation3 (M : ℕ) b (wilsonLoopReal (witnessLoop (M : ℕ)))) β)
        D_inf atTop (Set.Ioo 0 (1 / 25000)) := by
  let C3 : ℝ := 288 * (62 : ℝ) ^ 2 * 2 + 1728 * 16 * 16
  let G_D : ℕ → ℝ → ℝ := fun L β =>
    let L' := 2 * L + 5
    let Φ_sub : BoxConfig3 L' → ℝ := fun V => boxPlaqSum L (subBoxRestrict L V)
    boxExpectation3 L' β (fun V => boxWilsonLoop L' V * Φ_sub V) -
      boxExpectation3 L' β (boxWilsonLoop L') * boxExpectation3 L' β Φ_sub
  refine exists_tendstoUniformlyOn_of_box_approx
    (G := G_D)
    (ε := fun L => C3 * (2 * (L : ℝ) + 10) ^ 12 * (1 / 2 : ℝ) ^ L)
    (M₀ := fun L => 4 * L + 20)
    (fun L => by dsimp [C3]; positivity)
    (tendsto_poly12_mul_half_pow C3)
    fun L M hML β hβ => ?_
  have hβ_pos : 0 < β := hβ.1
  have hβ_ub : β ≤ 1 / 25000 := le_of_lt hβ.2
  have hML1 : 2 * L + 10 ≤ (M : ℕ) := by omega
  have hML2 : 2 * (2 * L + 5) + 10 ≤ (M : ℕ) := by omega
  let f : GaugeConfig3 (M : ℕ) → ℝ := wilsonLoopReal (witnessLoop (M : ℕ))
  have hf_cont : Continuous f := continuous_wilsonLoopReal (witnessLoop (M : ℕ))
  have hderiv_eq := (hasDerivAt_wilsonExpectation3 (M : ℕ) hf_cont β).deriv
  rw [hderiv_eq]
  have hsplit : (∑ Q : Plaquette4D (M : ℕ),
      wilsonCovariance3 (M : ℕ) β f (fun U => plaquetteRealTrace U Q)) =
      wilsonCovariance3 (M : ℕ) β f (subsetPlaquetteRealTrace (cubePlaquettes (M : ℕ) L)) +
      (∑ Q ∈ Finset.univ \ cubePlaquettes (M : ℕ) L,
        wilsonCovariance3 (M : ℕ) β f (fun U => plaquetteRealTrace U Q)) := by
    have hunion : (∑ Q : Plaquette4D (M : ℕ),
        wilsonCovariance3 (M : ℕ) β f (fun U => plaquetteRealTrace U Q)) =
        (∑ Q ∈ cubePlaquettes (M : ℕ) L,
          wilsonCovariance3 (M : ℕ) β f (fun U => plaquetteRealTrace U Q)) +
        (∑ Q ∈ Finset.univ \ cubePlaquettes (M : ℕ) L,
          wilsonCovariance3 (M : ℕ) β f (fun U => plaquetteRealTrace U Q)) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    rw [hunion, ← wilsonCovariance3_finset_sum_right (M : ℕ) β hf_cont (cubePlaquettes (M : ℕ) L)
      (fun Q U => plaquetteRealTrace U Q) (fun Q _ => continuous_plaquetteRealTrace Q)]
    rfl
  rw [hsplit]
  -- Tail outside `cubePlaquettes M L`
  have hsub_cube : activePlaquettes (witnessLinks (M : ℕ)) L ⊆ cubePlaquettes (M : ℕ) L :=
    activePlaquettes_subset_cubePlaquettes (inCubeRange_witnessLinks (M : ℕ) L)
      (by omega) (by omega)
  have htail := sum_abs_wilsonCovariance3_outside_le (witnessLinks (M : ℕ)) hsub_cube
    hβ_pos (by linarith) hf_cont (B := 2) (by norm_num)
    (fun _ he => linkOsc_wilsonLoopReal_witness_eq_zero_of_not_mem he)
    (fun e _ => linkOsc_wilsonLoopReal_le_two (witnessLoop (M : ℕ)) e)
  have hcard_w : ((witnessLinks (M : ℕ)).card : ℝ) ^ 2 ≤ (62 : ℝ) ^ 2 := by
    have hw62 : ((witnessLinks (M : ℕ)).card : ℝ) ≤ 62 := by
      exact_mod_cast card_witnessLinks_le (M : ℕ)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hw62 2
  have hpow12k : (12312 * β) ^ (L + 1) ≤ (1 / 2 : ℝ) ^ L := by
    calc
      (12312 * β) ^ (L + 1) ≤ (1 / 2 : ℝ) ^ (L + 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith) (L + 1)
      _ ≤ (1 / 2 : ℝ) ^ L :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ L)
  have hpoly_ge_one : (1 : ℝ) ≤ (2 * (L : ℝ) + 10) ^ 12 :=
    one_le_pow₀ (by have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L; linarith)
  have htail_abs :
      |∑ Q ∈ Finset.univ \ cubePlaquettes (M : ℕ) L,
        wilsonCovariance3 (M : ℕ) β f (fun U => plaquetteRealTrace U Q)| ≤
      (288 * (62 : ℝ) ^ 2 * 2) * (2 * (L : ℝ) + 10) ^ 12 * (1 / 2 : ℝ) ^ L := by
    calc
      |∑ Q ∈ Finset.univ \ cubePlaquettes (M : ℕ) L,
          wilsonCovariance3 (M : ℕ) β f (fun U => plaquetteRealTrace U Q)|
          ≤ ∑ Q ∈ Finset.univ \ cubePlaquettes (M : ℕ) L,
              |wilsonCovariance3 (M : ℕ) β f (fun U => plaquetteRealTrace U Q)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ 288 * ((witnessLinks (M : ℕ)).card : ℝ) ^ 2 * 2 * (12312 * β) ^ (L + 1) := htail
      _ ≤ (288 * (62 : ℝ) ^ 2 * 2) * 1 * (1 / 2 : ℝ) ^ L := by
            have h1 : 288 * ((witnessLinks (M : ℕ)).card : ℝ) ^ 2 * 2 ≤
                288 * (62 : ℝ) ^ 2 * 2 * 1 := by linarith
            exact mul_le_mul h1 hpow12k (pow_nonneg (by positivity) _) (by positivity)
      _ ≤ (288 * (62 : ℝ) ^ 2 * 2) * (2 * (L : ℝ) + 10) ^ 12 * (1 / 2 : ℝ) ^ L := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by norm_num) L)
            exact mul_le_mul_of_nonneg_left hpoly_ge_one (by positivity)
  -- Truncate `Cov(f, H_{cube L})` onto `cubePlaquettes M (2 L + 5)`
  let Bg : ℝ := 16 * (2 * (L : ℝ) + 10) ^ 4
  have hBg_one : 1 ≤ Bg := by
    have : (1 : ℝ) ≤ (2 * (L : ℝ) + 10) ^ 4 :=
      one_le_pow₀ (by have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L; linarith)
    dsimp [Bg]; linarith
  have hcard_cp : ((cubePlaquettes (M : ℕ) L).card : ℝ) ≤ Bg := by
    have h1 : ((cubePlaquettes (M : ℕ) L).card : ℝ) ≤ 16 * (2 * (L : ℝ) + 9) ^ 4 := by
      exact_mod_cast card_cubePlaquettes_le (M : ℕ) L
    have h2 : (2 * (L : ℝ) + 9) ^ 4 ≤ (2 * (L : ℝ) + 10) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    dsimp [Bg]; linarith
  have hdob_sub := abs_wilsonCovariance3_sub_subsetCov3_le
    (witnessLinks_subset_cubeLinks (M : ℕ) L)
    (activePlaquettes_cubeLinks_subset_double (M : ℕ) L)
    hβ_pos (by linarith)
    (continuous_subsetPlaquetteRealTrace (cubePlaquettes (M : ℕ) L)) hBg_one
    (fun U => (abs_subsetPlaquetteRealTrace_le_card _ U).trans hcard_cp)
    (fun e he U h => subsetPlaquetteRealTrace_update_of_not_mem _ U
      (fun p hp hm => he (plaquetteLinks_subset_cubeLinks hp hm)) h)
  have hbox_D :
      subsetCov3 (M : ℕ) (cubePlaquettes (M : ℕ) (2 * L + 5)) β f
        (subsetPlaquetteRealTrace (cubePlaquettes (M : ℕ) L)) = G_D L β := by
    let L' := 2 * L + 5
    let Φ_sub : BoxConfig3 L' → ℝ := fun V => boxPlaqSum L (subBoxRestrict L V)
    have hΦ_cont : Continuous Φ_sub :=
      (continuous_boxPlaqSum L).comp (continuous_subBoxRestrict L)
    have hΦ_pull : ∀ U : GaugeConfig3 (M : ℕ),
        subsetPlaquetteRealTrace (cubePlaquettes (M : ℕ) L) U =
          Φ_sub (restrictToBox (M : ℕ) L' U) := by
      intro U
      dsimp [Φ_sub]
      rw [subBoxRestrict_restrictToBox, boxPlaqSum_restrictToBox hML1]
    unfold subsetCov3
    dsimp [G_D]
    rw [inhomExpectation3_subsetCoupling_cubePlaquettes_eq_boxExpectation3 hML2 β
      (Φ := fun V : BoxConfig3 L' => boxWilsonLoop L' V * Φ_sub V)
      ((continuous_boxWilsonLoop L').mul hΦ_cont)
      (fun U => by
        rw [boxWilsonLoop_restrictToBox, ← hΦ_pull U]),
      inhomExpectation3_subsetCoupling_cubePlaquettes_eq_boxExpectation3 hML2 β
        (continuous_boxWilsonLoop L')
        (fun U => (boxWilsonLoop_restrictToBox (M : ℕ) L' U).symm),
      inhomExpectation3_subsetCoupling_cubePlaquettes_eq_boxExpectation3 hML2 β
        hΦ_cont hΦ_pull]
  rw [hbox_D] at hdob_sub
  have hcard_cl_sq : ((cubeLinks (M : ℕ) L).card : ℝ) ^ 2 ≤
      16 * (2 * (L : ℝ) + 10) ^ 8 := by
    have h1 : ((cubeLinks (M : ℕ) L).card : ℝ) ≤ 4 * (2 * (L : ℝ) + 10) ^ 4 := by
      exact_mod_cast card_cubeLinks_le (M : ℕ) L
    calc
      ((cubeLinks (M : ℕ) L).card : ℝ) ^ 2 ≤ (4 * (2 * (L : ℝ) + 10) ^ 4) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      _ = 16 * (2 * (L : ℝ) + 10) ^ 8 := by ring
  have hpow8k : (8208 * β) ^ (L + 4 + 1) ≤ (1 / 2 : ℝ) ^ L := by
    calc
      (8208 * β) ^ (L + 4 + 1) ≤ (1 / 2 : ℝ) ^ (L + 4 + 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith) (L + 4 + 1)
      _ ≤ (1 / 2 : ℝ) ^ L :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hdob_sub' :
      |wilsonCovariance3 (M : ℕ) β f (subsetPlaquetteRealTrace (cubePlaquettes (M : ℕ) L)) -
        G_D L β| ≤
      (1728 * 16 * 16) * (2 * (L : ℝ) + 10) ^ 12 * (1 / 2 : ℝ) ^ L := by
    calc
      |wilsonCovariance3 (M : ℕ) β f (subsetPlaquetteRealTrace (cubePlaquettes (M : ℕ) L)) -
          G_D L β|
          ≤ 1728 * ((cubeLinks (M : ℕ) L).card : ℝ) ^ 2 * Bg * β *
              (8208 * β) ^ (L + 4 + 1) := hdob_sub
      _ ≤ (1728 * (16 * (2 * (L : ℝ) + 10) ^ 8) * Bg * 1) * (1 / 2 : ℝ) ^ L := by
            have h1 : 1728 * ((cubeLinks (M : ℕ) L).card : ℝ) ^ 2 * Bg * β ≤
                1728 * (16 * (2 * (L : ℝ) + 10) ^ 8) * Bg * 1 := by
              have hBg_pos : 0 < Bg := lt_of_lt_of_le zero_lt_one hBg_one
              have h2 : 1728 * ((cubeLinks (M : ℕ) L).card : ℝ) ^ 2 ≤
                  1728 * (16 * (2 * (L : ℝ) + 10) ^ 8) := by linarith
              have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hBg_pos)
              have hβ1 : β ≤ 1 := by linarith
              exact mul_le_mul h3 hβ1 (le_of_lt hβ_pos) (by positivity)
            exact mul_le_mul h1 hpow8k (pow_nonneg (by positivity) _) (by positivity)
      _ = (1728 * 16 * 16) * (2 * (L : ℝ) + 10) ^ 12 * (1 / 2 : ℝ) ^ L := by
            dsimp [Bg]; ring
  calc
    |wilsonCovariance3 (M : ℕ) β f (subsetPlaquetteRealTrace (cubePlaquettes (M : ℕ) L)) +
        (∑ Q ∈ Finset.univ \ cubePlaquettes (M : ℕ) L,
          wilsonCovariance3 (M : ℕ) β f (fun U => plaquetteRealTrace U Q)) - G_D L β|
        = |(wilsonCovariance3 (M : ℕ) β f (subsetPlaquetteRealTrace (cubePlaquettes (M : ℕ) L)) -
            G_D L β) +
          (∑ Q ∈ Finset.univ \ cubePlaquettes (M : ℕ) L,
            wilsonCovariance3 (M : ℕ) β f (fun U => plaquetteRealTrace U Q))| := by ring_nf
    _ ≤ |wilsonCovariance3 (M : ℕ) β f (subsetPlaquetteRealTrace (cubePlaquettes (M : ℕ) L)) -
          G_D L β| +
        |∑ Q ∈ Finset.univ \ cubePlaquettes (M : ℕ) L,
          wilsonCovariance3 (M : ℕ) β f (fun U => plaquetteRealTrace U Q)| := abs_add_le _ _
    _ ≤ (1728 * 16 * 16) * (2 * (L : ℝ) + 10) ^ 12 * (1 / 2 : ℝ) ^ L +
          (288 * (62 : ℝ) ^ 2 * 2) * (2 * (L : ℝ) + 10) ^ 12 * (1 / 2 : ℝ) ^ L :=
        add_le_add hdob_sub' htail_abs
    _ = C3 * (2 * (L : ℝ) + 10) ^ 12 * (1 / 2 : ℝ) ^ L := by dsimp [C3]; ring

/-! ## Section 4: Main Theorems — Infinite-Volume `ℤ⁴` and Finite-Volume 4D `SU(3)` Disproofs -/

/-- **Main Theorem (`su3_4d_infinite_volume_griffiths_disproof`)**:
Volume-uniform and infinite-volume (`ℤ⁴` thermodynamic-limit) disproof of non-Abelian Griffiths'
first and second inequalities and coupling monotonicity in 4D `SU(3)` Wilson lattice Yang–Mills
theory:

1. **Loop Simplicity**: On every 4D periodic hypercubic lattice `(ℤ / M ℤ)⁴` with `M ≥ 8`,
   `witnessLoop M` is a non-self-intersecting 62-link simple closed lattice loop.
2. **Infinite-Volume `ℤ⁴` Thermodynamic Limit (`M → ∞`)**: There exist infinite-volume limit
   functions `W_inf C_inf : ℝ → ℝ` on `(0, 1 / 25000)` such that as `M → ∞` (`M : ℕ+`):
   - the Wilson-loop expectation `⟨u(U_{γ_M})⟩_{3, M, β}` converges uniformly on
     `(0, 1 / 25000)` to `W_inf β`;
   - `W_inf` is differentiable at every `β ∈ (0, 1 / 25000)`, and the finite-volume coupling
     derivatives `(d / dβ) ⟨u(U_{γ_M})⟩_{3, M, β}` converge as `M → ∞` to `deriv W_inf β`;
   - the single-plaquette connected covariance
     `Cov_{3, M, β}(u(U_{γ_M}), u(U_{witnessPlaquette M}))` converges uniformly on
     `(0, 1 / 25000)` to `C_inf β`.
3. **Universal Volume-Independent Threshold `β₀ > 0` & Infinite-Volume Negativity**: There exists
   a single volume-independent threshold `β₀ ∈ (0, 1 / 25000]` (independent of `M`) such that for
   every inverse coupling `β ∈ (0, β₀)`:
   - `W_inf β < 0`, `deriv W_inf β < 0`, and `C_inf β < 0` in the `ℤ⁴` infinite-volume limit;
   - simultaneously, for every finite torus size `M ≥ 63`,
     `⟨u(U_{γ_M})⟩_{3, M, β} < 0`,
     `(d / dβ) ⟨u(U_{γ_M})⟩_{3, M, β} < 0`, and
     `Cov_{3, M, β}(u(U_{γ_M}), u(U_{witnessPlaquette M})) < 0`. -/
theorem su3_4d_infinite_volume_griffiths_disproof :
    (∀ (M : ℕ) [NeZero M], 8 ≤ M → IsSimpleClosedLoop (witnessLoop M)) ∧
    ∃ (W_inf C_inf : ℝ → ℝ) (β₀ : ℝ),
      0 < β₀ ∧ β₀ ≤ 1 / 25000 ∧
      TendstoUniformlyOn
        (fun (M : ℕ+) (β : ℝ) =>
          wilsonExpectation3 (M : ℕ) β (wilsonLoopReal (witnessLoop (M : ℕ))))
        W_inf Filter.atTop (Set.Ioo 0 (1 / 25000)) ∧
      TendstoUniformlyOn
        (fun (M : ℕ+) (β : ℝ) =>
          wilsonCovariance3 (M : ℕ) β (wilsonLoopReal (witnessLoop (M : ℕ)))
            (fun U => plaquetteRealTrace U (witnessPlaquette (M : ℕ))))
        C_inf Filter.atTop (Set.Ioo 0 (1 / 25000)) ∧
      (∀ β ∈ Set.Ioo (0 : ℝ) (1 / 25000),
        DifferentiableAt ℝ W_inf β ∧
        Filter.Tendsto
          (fun M : ℕ+ =>
            deriv (fun b : ℝ =>
              wilsonExpectation3 (M : ℕ) b (wilsonLoopReal (witnessLoop (M : ℕ)))) β)
          Filter.atTop (𝓝 (deriv W_inf β))) ∧
      (∀ β : ℝ, 0 < β → β < β₀ →
        W_inf β < 0 ∧
        deriv W_inf β < 0 ∧
        C_inf β < 0 ∧
        ∀ (M : ℕ) [NeZero M], 63 ≤ M →
          wilsonExpectation3 M β (wilsonLoopReal (witnessLoop M)) < 0 ∧
          deriv (fun b : ℝ =>
            wilsonExpectation3 M b (wilsonLoopReal (witnessLoop M))) β < 0 ∧
          wilsonCovariance3 M β (wilsonLoopReal (witnessLoop M))
            (fun U => plaquetteRealTrace U (witnessPlaquette M)) < 0) := by
  refine ⟨fun M _ hM8 => isSimpleClosedLoop_witnessLoop hM8, ?_⟩
  obtain ⟨W_inf, hW_unif⟩ := exists_infinite_volume_wilsonExpectation
  obtain ⟨C_inf, hC_unif⟩ := exists_infinite_volume_witnessPlaqCov
  obtain ⟨D_inf, hD_unif⟩ := exists_infinite_volume_wilsonDeriv
  obtain ⟨β₀, c_W, c_D, c_C, hβ₀_pos, hβ₀_ub, hcW_pos, hcD_pos, hcC_pos, hunif_neg⟩ :=
    uniform_strong_coupling_griffiths_disproof
  let I : Set ℝ := Set.Ioo (0 : ℝ) (1 / 25000)
  have hdiff_W : ∀ β ∈ I, HasDerivAt W_inf (D_inf β) β := by
    intro β hβ
    refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hD_unif ?_
      (fun x hx => hW_unif.tendsto_at hx) hβ
    exact Filter.Eventually.of_forall fun M x _ =>
      (hasDerivAt_wilsonExpectation3 (M : ℕ)
        (continuous_wilsonLoopReal (witnessLoop (M : ℕ))) x).congr_deriv
        (hasDerivAt_wilsonExpectation3 (M : ℕ)
          (continuous_wilsonLoopReal (witnessLoop (M : ℕ))) x).deriv.symm
  refine ⟨W_inf, C_inf, β₀, hβ₀_pos, hβ₀_ub, hW_unif, hC_unif, ?_, ?_⟩
  · intro β hβ
    have hd := hdiff_W β hβ
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    exact hD_unif.tendsto_at hβ
  · intro β hβ_pos hβ_lt
    have hβ_mem : β ∈ I := ⟨hβ_pos, lt_of_lt_of_le hβ_lt hβ₀_ub⟩
    have hW_pt : Tendsto
        (fun M : ℕ+ => wilsonExpectation3 (M : ℕ) β (wilsonLoopReal (witnessLoop (M : ℕ))))
        atTop (𝓝 (W_inf β)) := hW_unif.tendsto_at hβ_mem
    have hC_pt : Tendsto
        (fun M : ℕ+ =>
          wilsonCovariance3 (M : ℕ) β (wilsonLoopReal (witnessLoop (M : ℕ)))
            (fun U => plaquetteRealTrace U (witnessPlaquette (M : ℕ))))
        atTop (𝓝 (C_inf β)) := hC_unif.tendsto_at hβ_mem
    have hD_pt : Tendsto
        (fun M : ℕ+ =>
          deriv (fun b : ℝ =>
            wilsonExpectation3 (M : ℕ) b (wilsonLoopReal (witnessLoop (M : ℕ)))) β)
        atTop (𝓝 (deriv W_inf β)) := by
      rw [(hdiff_W β hβ_mem).deriv]
      exact hD_unif.tendsto_at hβ_mem
    let M63 : ℕ+ := ⟨63, by omega⟩
    have hev63 : ∀ᶠ M : ℕ+ in atTop, 63 ≤ (M : ℕ) := by
      rw [Filter.eventually_atTop]
      exact ⟨M63, fun M hM => hM⟩
    have hW_le : W_inf β ≤ -c_W * β ^ 56 :=
      le_of_tendsto hW_pt (hev63.mono fun M hM => (hunif_neg (M : ℕ) hM β hβ_pos hβ_lt).1)
    have hD_le : deriv W_inf β ≤ -c_D * β ^ 55 :=
      le_of_tendsto hD_pt (hev63.mono fun M hM => (hunif_neg (M : ℕ) hM β hβ_pos hβ_lt).2.1)
    have hC_le : C_inf β ≤ -c_C * β ^ 55 :=
      le_of_tendsto hC_pt (hev63.mono fun M hM => (hunif_neg (M : ℕ) hM β hβ_pos hβ_lt).2.2)
    have hβ56_pos : 0 < β ^ 56 := pow_pos hβ_pos 56
    have hβ55_pos : 0 < β ^ 55 := pow_pos hβ_pos 55
    have hW_neg : W_inf β < 0 := lt_of_le_of_lt hW_le (by nlinarith)
    have hD_neg : deriv W_inf β < 0 := lt_of_le_of_lt hD_le (by nlinarith)
    have hC_neg : C_inf β < 0 := lt_of_le_of_lt hC_le (by nlinarith)
    refine ⟨hW_neg, hD_neg, hC_neg, fun M _ hM => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hunif_neg M hM β hβ_pos hβ_lt
    exact ⟨lt_of_le_of_lt h1 (by nlinarith),
      lt_of_le_of_lt h2 (by nlinarith),
      lt_of_le_of_lt h3 (by nlinarith)⟩

/-- Finite-volume specialization (`strong_coupling_griffiths_disproof`) preserved from the initial
finite-torus package. -/
theorem strong_coupling_griffiths_disproof {M : ℕ} [NeZero M] (hM : 63 ≤ M) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, 0 < β → β < β₀ →
        wilsonExpectation3 M β (wilsonLoopReal (witnessLoop M)) < 0 ∧
        deriv (fun b : ℝ => wilsonExpectation3 M b (wilsonLoopReal (witnessLoop M))) β < 0 ∧
        ∃ Q : Plaquette4D M,
          wilsonCovariance3 M β (wilsonLoopReal (witnessLoop M))
            (fun U => plaquetteRealTrace U Q) < 0 := by
  obtain ⟨_, _, β₀, hβ₀_pos, _, _, _, _, hneg⟩ := su3_4d_infinite_volume_griffiths_disproof.2
  refine ⟨β₀, hβ₀_pos, fun β hβ_pos hβ_lt => ?_⟩
  obtain ⟨h1, h2, h3⟩ := (hneg β hβ_pos hβ_lt).2.2.2 M hM
  exact ⟨h1, h2, ⟨witnessPlaquette M, h3⟩⟩

/-- Finite-volume main theorem (`su3_4d_griffiths_disproof`) preserved from the initial finite-torus
package. -/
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
