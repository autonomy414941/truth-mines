/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import TruthMines.Core.Analysis.ContourShift
public import TruthMines.Results.BeyondEndoscopySymPower.Statement
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.RiemannZetaVerticalBounds
public import TruthMines.Results.BeyondEndoscopySymPower.LaurentDichotomy
public import TruthMines.Results.BeyondEndoscopySymPower.CharacterSeries
public import TruthMines.Results.BeyondEndoscopySymPower.MellinVerticalDecay

/-!
# Principal-Part Contour-Shift Meromorphic Continuation and Fixed-Kernel Fubini Collapse

This module establishes:
1. Exact agreement of the constant unit split `A = 1` with Warade's zero-mode kernel.
2. A master fixed-kernel Fubini / shell-divisor L-series collapse theorem converting any divisor-power
   vertical line integral representation of an orbital sequence `b(n)` into absolute convergence
   and the vertical `symZetaVerticalProd` integral on `{1 < Re(s_B)}`.
3. A unified 1-step principal-part-subtracted vertical contour-shift and meromorphic gluing theorem
   (built on `TruthMines.Core.Analysis.ContourShift.horizontal_contour_shift`), instantiated both
   for exponential-decay elliptic Mellin-Barnes kernels onto `{-1 < Re(s_B)}` and for the
   quadratic-decay hyperbolic kernel `H_hyp κ` onto `{σ₀ < Re(s_B)}` with `σ₀ < 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.BeyondEndoscopySymPower
open TruthMines.Core.NumberTheory.Analytic (differentiable_zetaMulSubOne norm_trapezoid_tail_le
  riemannZeta_eq_trapezoid_cutoff riemannZeta_eq_zetaMulSubOne_div trapezoidTerm zetaMulSubOne
  zetaMulSubOne_one)

open Complex Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

lemma splitThetaZeroModeKernel_const_one (κ l f n : ℕ) :
    splitThetaZeroModeKernel (fun _ => (1 : ℝ)) κ l f n =
      thetaSmoothedZeroModeKernel κ l f n := by
  unfold splitThetaZeroModeKernel thetaSmoothedZeroModeKernel
  simp

lemma splitEllipticDominantSummand_const_one (κ n : ℕ) (p : ℕ × ℕ) :
    splitEllipticDominantSummand (fun _ => (1 : ℝ)) κ n p =
      ellipticDominantSummand κ n p := by
  unfold splitEllipticDominantSummand ellipticDominantSummand
  dsimp only []
  rw [splitThetaZeroModeKernel_const_one]

lemma splitEllipticDominantZeroMode_const_one (κ n : ℕ) :
    splitEllipticDominantZeroMode (fun _ => (1 : ℝ)) κ n =
      ellipticDominantZeroMode κ n := by
  unfold splitEllipticDominantZeroMode ellipticDominantZeroMode
  simp_rw [splitEllipticDominantSummand_const_one]

/-! ## 2. Master Fixed-Kernel Fubini & Shell-Divisor L-Series Collapse -/

/-- General shell-divisor weighted Dirichlet coefficient attached to an orbital sequence `b`. -/
def shellDirichletCoeff (k : ℕ) (b : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ u ∈ symShellDivisors k d, globalBasicShellCoeff k d u * b (d ^ k / u ^ 2)

lemma norm_divisor_power_sum_imaginary_le (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ‖∑ e ∈ n.divisors,
        ((n : ℂ) ^ (I * (t : ℂ))) * ((e : ℂ) ^ (-2 * I * (t : ℂ)))‖ ≤
      (n.divisors.card : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc ‖∑ e ∈ n.divisors,
          ((n : ℂ) ^ (I * (t : ℂ))) * ((e : ℂ) ^ (-2 * I * (t : ℂ)))‖
      ≤ ∑ e ∈ n.divisors,
          ‖((n : ℂ) ^ (I * (t : ℂ))) * ((e : ℂ) ^ (-2 * I * (t : ℂ)))‖ := norm_sum_le _ _
    _ = ∑ _e ∈ n.divisors, (1 : ℝ) := by
        refine Finset.sum_congr rfl (fun e he => ?_)
        have he_pos : (0 : ℝ) < (e : ℝ) := by
          exact_mod_cast Nat.pos_of_mem_divisors he
        rw [norm_mul,
          show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
          show (e : ℂ) = ((e : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos he_pos]
        have hre1 : (I * (t : ℂ)).re = 0 := by simp
        have hre2 : (-2 * I * (t : ℂ)).re = 0 := by simp
        rw [hre1, hre2, Real.rpow_zero, Real.rpow_zero, mul_one]
    _ = (n.divisors.card : ℝ) := by simp

lemma continuous_divisor_power_sum_imaginary (n : ℕ) :
    Continuous (fun t : ℝ =>
      ∑ e ∈ n.divisors,
        ((n : ℂ) ^ (I * (t : ℂ))) * ((e : ℂ) ^ (-2 * I * (t : ℂ)))) := by
  by_cases hn0 : n = 0
  · subst hn0; simp; fun_prop
  · refine continuous_finsetSum _ (fun e he => ?_)
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have he_ne : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors he).ne'
    simp_rw [cpow_def_of_ne_zero hn_ne, cpow_def_of_ne_zero he_ne]
    fun_prop

lemma norm_symShellDivisorPowerCoeff_imaginary_le {k : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ∀ t : ℝ,
      ‖symShellDivisorPowerCoeff k (I * (t : ℂ)) d‖ ≤ C * ((d : ℝ) ^ ε) := by
  let ε₁ : ℝ := ε / (2 * ((k : ℝ) + 1))
  have hε₁ : 0 < ε₁ := div_pos hε (by positivity)
  let ε₂ : ℝ := ε / 2
  have hε₂ : 0 < ε₂ := by dsimp [ε₂]; linarith
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_divisors_card_pow_le_rpow 1 hε₁
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_divisors_card_pow_le_rpow (k + 2) hε₂
  refine ⟨C₁ * C₂, mul_pos hC₁_pos hC₂_pos, fun d hd t => ?_⟩
  have hd0 : d ≠ 0 := by omega
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le zero_lt_one hd_ge1
  unfold symShellDivisorPowerCoeff
  rw [ite_eq_right hd0]
  have hinner : ∀ u ∈ symShellDivisors k d,
      ‖∑ e ∈ (d ^ k / u ^ 2).divisors,
          (((d ^ k / u ^ 2 : ℕ) : ℂ) ^ (I * (t : ℂ))) *
            ((e : ℂ) ^ (-2 * (I * (t : ℂ))))‖ ≤
        C₁ * ((d : ℝ) ^ (ε / 2)) := by
    intro u hu
    have hu' := (mem_symShellDivisors_iff hd0).mp hu
    have hdk_pos : 0 < d ^ k := pow_pos (by omega) k
    have hq_pos : 1 ≤ d ^ k / u ^ 2 :=
      Nat.div_pos (Nat.le_of_dvd hdk_pos hu'.2) (pow_pos hu'.1 2)
    have hq_le : d ^ k / u ^ 2 ≤ d ^ k := Nat.div_le_self _ _
    have hrew : -2 * (I * (t : ℂ)) = -2 * I * (t : ℂ) := by ring
    simp_rw [hrew]
    have h1 := norm_divisor_power_sum_imaginary_le (d ^ k / u ^ 2) hq_pos t
    have h2 := hC₁ (d ^ k / u ^ 2) hq_pos
    rw [pow_one] at h2
    have hq_rpow : ((d ^ k / u ^ 2 : ℕ) : ℝ) ^ ε₁ ≤ (d : ℝ) ^ (ε / 2) := by
      have hcast_le : ((d ^ k / u ^ 2 : ℕ) : ℝ) ≤ ((d ^ k : ℕ) : ℝ) := by exact_mod_cast hq_le
      calc ((d ^ k / u ^ 2 : ℕ) : ℝ) ^ ε₁
          ≤ ((d ^ k : ℕ) : ℝ) ^ ε₁ := Real.rpow_le_rpow (by positivity) hcast_le hε₁.le
        _ = ((d : ℝ) ^ k) ^ ε₁ := by norm_cast
        _ = (d : ℝ) ^ ((k : ℝ) * ε₁) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
        _ ≤ (d : ℝ) ^ (ε / 2) := by
            refine Real.rpow_le_rpow_of_exponent_le hd_ge1 ?_
            dsimp [ε₁]
            have hk_lt : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
            have hkp : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            calc (k : ℝ) * (ε / (2 * ((k : ℝ) + 1)))
                = (ε / 2) * ((k : ℝ) / ((k : ℝ) + 1)) := by field_simp [hkp.ne']
              _ ≤ (ε / 2) * 1 :=
                  mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hk_lt) hε₂.le
              _ = ε / 2 := mul_one _
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hq_rpow hC₁_pos.le))
  calc ‖∑ u ∈ symShellDivisors k d,
          globalBasicShellCoeff k d u *
            ∑ e ∈ (d ^ k / u ^ 2).divisors,
              (((d ^ k / u ^ 2 : ℕ) : ℂ) ^ (I * (t : ℂ))) *
                ((e : ℂ) ^ (-2 * (I * (t : ℂ))))‖
      ≤ ∑ u ∈ symShellDivisors k d,
          ‖globalBasicShellCoeff k d u‖ * (C₁ * ((d : ℝ) ^ (ε / 2))) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun u hu => ?_))
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hinner u hu) (norm_nonneg _)
    _ = (∑ u ∈ symShellDivisors k d, ‖globalBasicShellCoeff k d u‖) *
          (C₁ * ((d : ℝ) ^ (ε / 2))) := (Finset.sum_mul _ _ _).symm
    _ ≤ (C₂ * ((d : ℝ) ^ ε₂)) * (C₁ * ((d : ℝ) ^ (ε / 2))) :=
        mul_le_mul_of_nonneg_right
          ((sum_norm_globalBasicShellCoeff_le k d hd).trans (hC₂ d hd))
          (by positivity)
    _ = (C₁ * C₂) * (((d : ℝ) ^ (ε / 2)) * ((d : ℝ) ^ (ε / 2))) := by
        dsimp [ε₂]; ring
    _ = (C₁ * C₂) * ((d : ℝ) ^ ε) := by
        rw [← Real.rpow_add hd_pos]; ring_nf

/-- **Master Fixed-Kernel Fubini & Shell-Divisor L-Series Collapse**:
If an orbital sequence `b : ℕ → ℂ` is represented for every `n ≥ 1` by the vertical divisor-power
integral against an `Integrable` kernel `K_line : ℝ → ℂ`, then `LSeries (shellDirichletCoeff k b)`
is analytic on `{1 < Re(s_B)}`, converges absolutely on `{1 < Re(s_B)}`, and equals
`(1 / (2 * π)) * ∫ t : ℝ, K_line t * symZetaVerticalProd k s_B t` on `{1 < Re(s_B)}`. -/
theorem summable_and_tsum_dirichlet_of_divisor_integral (k : ℕ) {K_line : ℝ → ℂ}
    (hK : Integrable K_line) {b : ℕ → ℂ}
    (hb : ∀ n : ℕ, 1 ≤ n →
      b n = (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ, K_line t *
          ∑ e ∈ n.divisors,
            ((n : ℂ) ^ (I * (t : ℂ))) * ((e : ℂ) ^ (-2 * I * (t : ℂ)))) :
    AnalyticOnNhd ℂ (LSeries (shellDirichletCoeff k b)) {s : ℂ | 1 < s.re} ∧
      ∀ s_B : ℂ, 1 < s_B.re →
        Summable (fun m : ℕ =>
          shellDirichletCoeff k b (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B))) ∧
        Integrable (fun t : ℝ => K_line t * symZetaVerticalProd k s_B t) ∧
        (∑' m : ℕ, shellDirichletCoeff k b (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B))) =
          (1 / (2 * (Real.pi : ℂ))) *
            ∫ t : ℝ, K_line t * symZetaVerticalProd k s_B t := by
  have hterm_int : ∀ (d : ℕ), 1 ≤ d → ∀ s_B : ℂ,
      shellDirichletCoeff k b d * ((d : ℂ) ^ (-s_B)) =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t : ℝ, K_line t *
            (symShellDivisorPowerCoeff k (I * (t : ℂ)) d * ((d : ℂ) ^ (-s_B))) := by
    intro d hd s_B
    have hd0 : d ≠ 0 := by omega
    unfold shellDirichletCoeff symShellDivisorPowerCoeff
    simp_rw [ite_eq_right hd0]
    have hsum_u : ∀ u ∈ symShellDivisors k d,
        Integrable (fun t : ℝ =>
          globalBasicShellCoeff k d u *
            (K_line t * ∑ e ∈ (d ^ k / u ^ 2).divisors,
              (((d ^ k / u ^ 2 : ℕ) : ℂ) ^ (I * (t : ℂ))) *
                ((e : ℂ) ^ (-2 * I * (t : ℂ))))) := by
      intro u hu
      have hu' := (mem_symShellDivisors_iff hd0).mp hu
      have hdk_pos : 0 < d ^ k := pow_pos (by omega) k
      have hq_pos : 1 ≤ d ^ k / u ^ 2 :=
        Nat.div_pos (Nat.le_of_dvd hdk_pos hu'.2) (pow_pos hu'.1 2)
      refine Integrable.const_mul ?_ _
      refine Integrable.mono' (hK.norm.mul_const (((d ^ k / u ^ 2).divisors.card : ℝ))) ?_ ?_
      · exact hK.aestronglyMeasurable.mul
          (continuous_divisor_power_sum_imaginary _).aestronglyMeasurable
      · filter_upwards with t
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (norm_divisor_power_sum_imaginary_le _ hq_pos t) (norm_nonneg _)
    have hlhs :
        (∑ u ∈ symShellDivisors k d, globalBasicShellCoeff k d u * b (d ^ k / u ^ 2)) *
            ((d : ℂ) ^ (-s_B)) =
          (1 / (2 * (Real.pi : ℂ))) *
            ((∑ u ∈ symShellDivisors k d,
              ∫ t : ℝ, globalBasicShellCoeff k d u *
                (K_line t * ∑ e ∈ (d ^ k / u ^ 2).divisors,
                  (((d ^ k / u ^ 2 : ℕ) : ℂ) ^ (I * (t : ℂ))) *
                    ((e : ℂ) ^ (-2 * I * (t : ℂ))))) *
              ((d : ℂ) ^ (-s_B))) := by
      have hcongr :
          ∑ u ∈ symShellDivisors k d, globalBasicShellCoeff k d u * b (d ^ k / u ^ 2) =
            (1 / (2 * (Real.pi : ℂ))) *
              ∑ u ∈ symShellDivisors k d,
                ∫ t : ℝ, globalBasicShellCoeff k d u *
                  (K_line t * ∑ e ∈ (d ^ k / u ^ 2).divisors,
                    (((d ^ k / u ^ 2 : ℕ) : ℂ) ^ (I * (t : ℂ))) *
                      ((e : ℂ) ^ (-2 * I * (t : ℂ)))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun u hu => ?_)
        have hu' := (mem_symShellDivisors_iff hd0).mp hu
        have hdk_pos : 0 < d ^ k := pow_pos (by omega) k
        have hq_pos : 1 ≤ d ^ k / u ^ 2 :=
          Nat.div_pos (Nat.le_of_dvd hdk_pos hu'.2) (pow_pos hu'.1 2)
        rw [hb _ hq_pos, ← mul_assoc,
          mul_comm (globalBasicShellCoeff k d u) (1 / (2 * (Real.pi : ℂ))),
          mul_assoc, ← integral_const_mul]
      rw [hcongr]; ring
    rw [hlhs, ← integral_finsetSum _ hsum_u, ← integral_mul_const]
    congr 1
    refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
    have hrew : -2 * (I * (t : ℂ)) = -2 * I * (t : ℂ) := by ring
    simp_rw [hrew]
    rw [← mul_assoc (K_line t), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun u _ => by ring)
  have hmain : ∀ s_B : ℂ, 1 < s_B.re →
      Summable (fun m : ℕ =>
        shellDirichletCoeff k b (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B))) ∧
      Integrable (fun t : ℝ => K_line t * symZetaVerticalProd k s_B t) ∧
      (∑' m : ℕ, shellDirichletCoeff k b (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B))) =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t : ℝ, K_line t * symZetaVerticalProd k s_B t := by
    intro s_B hs_B
    let ε : ℝ := (s_B.re - 1) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨C, hC_pos, hC⟩ := norm_symShellDivisorPowerCoeff_imaginary_le (k := k) hε
    let p : ℝ := (s_B.re + 1) / 2
    have hp_gt1 : 1 < p := by dsimp [p]; linarith
    let a_dom : ℕ → ℝ := fun m => C * (((m + 1 : ℕ) : ℝ) ^ (-p))
    have ha_sum : Summable a_dom := by
      have h0 : Summable (fun n : ℕ => (n : ℝ) ^ (-p)) :=
        Real.summable_nat_rpow.mpr (by linarith)
      exact ((_root_.summable_nat_add_iff 1).mpr h0).mul_left C
    have hterm_bnd : ∀ (m : ℕ) (t : ℝ),
        ‖symShellDivisorPowerCoeff k (I * (t : ℂ)) (m + 1) *
            (((m + 1 : ℕ) : ℂ) ^ (-s_B))‖ ≤ a_dom m := by
      intro m t
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [norm_mul,
        show (((m + 1 : ℕ) : ℂ)) = (((m + 1 : ℕ) : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos hm_pos, neg_re]
      calc ‖symShellDivisorPowerCoeff k (I * (t : ℂ)) (m + 1)‖ *
            (((m + 1 : ℕ) : ℝ) ^ (-s_B.re))
          ≤ (C * (((m + 1 : ℕ) : ℝ) ^ ε)) * (((m + 1 : ℕ) : ℝ) ^ (-s_B.re)) :=
            mul_le_mul_of_nonneg_right (hC (m + 1) (by omega) t) (by positivity)
        _ = C * ((((m + 1 : ℕ) : ℝ) ^ ε) * (((m + 1 : ℕ) : ℝ) ^ (-s_B.re))) := by ring
        _ = a_dom m := by
            dsimp [a_dom, ε, p]
            rw [← Real.rpow_add hm_pos]
            congr 2; ring
    have hsum_dir :
        Summable (fun m : ℕ =>
          shellDirichletCoeff k b (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B))) := by
      refine Summable.of_norm_bounded
        (ha_sum.mul_left ((1 / (2 * Real.pi)) * ∫ t : ℝ, ‖K_line t‖)) (fun m => ?_)
      rw [hterm_int (m + 1) (by omega) s_B, norm_mul]
      have hconst : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
        rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
      rw [hconst, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
      calc ‖∫ t : ℝ, K_line t *
              (symShellDivisorPowerCoeff k (I * (t : ℂ)) (m + 1) *
                (((m + 1 : ℕ) : ℂ) ^ (-s_B)))‖
          ≤ ∫ t : ℝ, ‖K_line t *
              (symShellDivisorPowerCoeff k (I * (t : ℂ)) (m + 1) *
                (((m + 1 : ℕ) : ℂ) ^ (-s_B)))‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, ‖K_line t‖ * a_dom m := by
            refine integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
              (hK.norm.mul_const (a_dom m)) (Eventually.of_forall (fun t => ?_))
            dsimp only []
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hterm_bnd m t) (norm_nonneg _)
        _ = (∫ t : ℝ, ‖K_line t‖) * a_dom m := integral_mul_const _ _
    -- Dominated convergence on partial sums F N t
    let f_m : ℕ → ℝ → ℂ := fun m t =>
      K_line t *
        (symShellDivisorPowerCoeff k (I * (t : ℂ)) (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B)))
    have hcont_m : ∀ m : ℕ,
        Continuous (fun t : ℝ =>
          symShellDivisorPowerCoeff k (I * (t : ℂ)) (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B))) := by
      intro m
      refine Continuous.mul ?_ continuous_const
      unfold symShellDivisorPowerCoeff
      simp_rw [ite_eq_right (Nat.succ_ne_zero m)]
      refine continuous_finsetSum _ (fun u _ => Continuous.mul continuous_const ?_)
      have hrew : ∀ t : ℝ, -2 * (I * (t : ℂ)) = -2 * I * (t : ℂ) := fun _ => by ring
      simp_rw [hrew]
      exact continuous_divisor_power_sum_imaginary _
    have hf_int : ∀ m : ℕ, Integrable (f_m m) := by
      intro m
      refine Integrable.mono' (hK.norm.mul_const (a_dom m))
        (hK.aestronglyMeasurable.mul (hcont_m m).aestronglyMeasurable)
        (Eventually.of_forall (fun t => ?_))
      dsimp [f_m]; rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hterm_bnd m t) (norm_nonneg _)
    let F_part : ℕ → ℝ → ℂ := fun N t => ∑ m ∈ Finset.range N, f_m m t
    let A_tot : ℝ := ∑' m : ℕ, a_dom m
    have ha_nonneg : ∀ m : ℕ, 0 ≤ a_dom m := fun m => by dsimp [a_dom]; positivity
    have hdom_int : Integrable (fun t : ℝ => ‖K_line t‖ * A_tot) := hK.norm.mul_const A_tot
    have hF_meas : ∀ N : ℕ, AEStronglyMeasurable (F_part N) volume := by
      intro N
      induction N with
      | zero =>
          have h0 : F_part 0 = fun _ => 0 := by funext t; simp [F_part]
          rw [h0]; exact aestronglyMeasurable_const
      | succ N ih =>
          have hsucc : F_part (N + 1) = fun t => F_part N t + f_m N t := by
            funext t; simp [F_part, Finset.sum_range_succ]
          rw [hsucc]; exact ih.add (hf_int N).aestronglyMeasurable
    have hF_dom : ∀ N : ℕ, ∀ᵐ t ∂volume, ‖F_part N t‖ ≤ ‖K_line t‖ * A_tot := by
      intro N
      refine Eventually.of_forall (fun t => ?_)
      calc ‖∑ m ∈ Finset.range N, f_m m t‖
          ≤ ∑ m ∈ Finset.range N, ‖f_m m t‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.range N, ‖K_line t‖ * a_dom m := by
            refine Finset.sum_le_sum (fun m _ => ?_)
            dsimp [f_m]; rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hterm_bnd m t) (norm_nonneg _)
        _ = ‖K_line t‖ * ∑ m ∈ Finset.range N, a_dom m := (Finset.mul_sum _ _ _).symm
        _ ≤ ‖K_line t‖ * A_tot :=
            mul_le_mul_of_nonneg_left
              (ha_sum.sum_le_tsum (Finset.range N) (fun m _ => ha_nonneg m)) (norm_nonneg _)
    have hpt_lim : ∀ t : ℝ,
        Tendsto (fun N : ℕ => F_part N t) atTop
          (𝓝 (K_line t * symZetaVerticalProd k s_B t)) := by
      intro t
      have hsw : 1 < s_B.re - (k : ℝ) * |(I * (t : ℂ)).re| := by
        simp; exact hs_B
      obtain ⟨hL_sum, hL_eq⟩ := lseries_symShellDivisorPowerCoeff k s_B (I * (t : ℂ)) hsw
      have hsum_t : Summable (fun m : ℕ =>
          symShellDivisorPowerCoeff k (I * (t : ℂ)) (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B))) :=
        (lseriesSummable_iff_summable_succ _ _).mp hL_sum
      have hprod_eq :
          (∏ j : Fin (k + 1),
            riemannZeta (s_B - ((k : ℂ) - 2 * (j.val : ℂ)) * (I * (t : ℂ)))) =
          symZetaVerticalProd k s_B t := by
        unfold symZetaVerticalProd
        refine Finset.prod_congr rfl (fun j _ => ?_)
        congr 1; push_cast; ring
      have htsum_eq :
          (∑' m : ℕ, symShellDivisorPowerCoeff k (I * (t : ℂ)) (m + 1) *
              (((m + 1 : ℕ) : ℂ) ^ (-s_B))) =
            symZetaVerticalProd k s_B t := by
        rw [← lseries_eq_tsum_succ, hL_eq, hprod_eq]
      have hhas := (hsum_t.hasSum.mul_left (K_line t)).tendsto_sum_nat
      rwa [htsum_eq] at hhas
    have hint_lim :
        Integrable (fun t : ℝ => K_line t * symZetaVerticalProd k s_B t) := by
      have hmeas : AEStronglyMeasurable
          (fun t : ℝ => K_line t * symZetaVerticalProd k s_B t) volume :=
        aestronglyMeasurable_of_tendsto_ae atTop hF_meas (Eventually.of_forall hpt_lim)
      refine hdom_int.mono' hmeas (Eventually.of_forall (fun t => ?_))
      refine le_of_tendsto (hpt_lim t).norm (Eventually.of_forall (fun N => ?_))
      calc ‖∑ m ∈ Finset.range N, f_m m t‖
          ≤ ∑ m ∈ Finset.range N, ‖f_m m t‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.range N, ‖K_line t‖ * a_dom m := by
            refine Finset.sum_le_sum (fun m _ => ?_)
            dsimp [f_m]; rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hterm_bnd m t) (norm_nonneg _)
        _ = ‖K_line t‖ * ∑ m ∈ Finset.range N, a_dom m := (Finset.mul_sum _ _ _).symm
        _ ≤ ‖K_line t‖ * A_tot :=
            mul_le_mul_of_nonneg_left
              (ha_sum.sum_le_tsum (Finset.range N) (fun m _ => ha_nonneg m)) (norm_nonneg _)
    have hdom_conv := tendsto_integral_of_dominated_convergence
      (fun t => ‖K_line t‖ * A_tot) hF_meas hdom_int hF_dom (Eventually.of_forall hpt_lim)
    have hpart_int :
        Tendsto (fun N : ℕ =>
          ∑ m ∈ Finset.range N,
            shellDirichletCoeff k b (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B))) atTop
          (𝓝 ((1 / (2 * (Real.pi : ℂ))) *
            ∫ t : ℝ, K_line t * symZetaVerticalProd k s_B t)) := by
      have hmul := hdom_conv.const_mul (1 / (2 * (Real.pi : ℂ)))
      refine hmul.congr (fun N => ?_)
      dsimp [F_part]
      rw [integral_finsetSum _ (fun m _ => hf_int m), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      exact (hterm_int (m + 1) (by omega) s_B).symm
    exact ⟨hsum_dir, hint_lim,
      tendsto_nhds_unique hsum_dir.hasSum.tendsto_sum_nat hpart_int⟩
  refine ⟨?_, hmain⟩
  refine analyticOnNhd_lseries_of_forall_gt (shellDirichletCoeff k b) 1 (fun σ hσ => ?_)
  exact (lseriesSummable_iff_summable_succ _ _).mpr (hmain (σ : ℂ) (by simpa using hσ)).1
/-! ## 3. Vertical Contour Shift, Principal-Part Dipoles, and Uniform Strip Zeta Bound -/

/-- Vertical-strip formulation of `TruthMines.Core.Analysis.ContourShift.horizontal_contour_shift`
shifting `Re(w) = 0` (`w = I * t`) to `Re(w) = σ₁` (`w = σ₁ + I * t`) for `0 ≤ σ₁`. -/
theorem vertical_contour_shift (g : ℂ → ℂ) {σ₁ : ℝ} (hσ₁ : 0 ≤ σ₁)
    (hg : DifferentiableOn ℂ g {w : ℂ | w.re ∈ Set.Icc 0 σ₁})
    (h0 : Integrable (fun t : ℝ => g (I * (t : ℂ))))
    (h1 : Integrable (fun t : ℝ => g ((σ₁ : ℂ) + I * (t : ℂ))))
    (M : ℝ → ℝ)
    (hM : ∀ t σ : ℝ, σ ∈ Set.Icc 0 σ₁ → ‖g ((σ : ℂ) + I * (t : ℂ))‖ ≤ M t)
    (hpos : Tendsto M atTop (𝓝 0)) (hneg : Tendsto M atBot (𝓝 0)) :
    (∫ t : ℝ, g (I * (t : ℂ))) = ∫ t : ℝ, g ((σ₁ : ℂ) + I * (t : ℂ)) := by
  let f : ℂ → ℂ := fun z => g (-I * z)
  have hf : DifferentiableOn ℂ f {z : ℂ | z.im ∈ Set.Icc 0 σ₁} := by
    refine hg.comp (differentiable_id.const_mul (-I)).differentiableOn ?_
    intro z hz
    change (-I * z).re ∈ Set.Icc 0 σ₁
    simpa using hz
  have hf0_eq : (fun t : ℝ => f (t : ℂ)) = fun t : ℝ => g (I * ((-t : ℝ) : ℂ)) := by
    funext t; dsimp [f]; congr 1; push_cast; ring
  have hf1_eq : (fun t : ℝ => f ((t : ℂ) + (σ₁ : ℂ) * I)) =
      fun t : ℝ => g ((σ₁ : ℂ) + I * ((-t : ℝ) : ℂ)) := by
    funext t; dsimp [f]; congr 1; push_cast
    calc -I * ((t : ℂ) + (σ₁ : ℂ) * I) = -(σ₁ : ℂ) * (I ^ 2) - I * (t : ℂ) := by ring
      _ = (σ₁ : ℂ) + I * -(t : ℂ) := by rw [I_sq]; ring
  have hf0 : Integrable (fun t : ℝ => f (t : ℂ)) := by
    rw [hf0_eq]; exact h0.comp_neg
  have hf1 : Integrable (fun t : ℝ => f ((t : ℂ) + (σ₁ : ℂ) * I)) := by
    rw [hf1_eq]; exact h1.comp_neg
  let M' : ℝ → ℝ := fun t => M (-t)
  have hM' : ∀ t v : ℝ, v ∈ Set.Icc 0 σ₁ → ‖f ((t : ℂ) + (v : ℂ) * I)‖ ≤ M' t := by
    intro t v hv
    have heq : -I * ((t : ℂ) + (v : ℂ) * I) = (v : ℂ) + I * ((-t : ℝ) : ℂ) := by
      push_cast
      calc -I * ((t : ℂ) + (v : ℂ) * I) = -(v : ℂ) * (I ^ 2) - I * (t : ℂ) := by ring
        _ = (v : ℂ) + I * -(t : ℂ) := by rw [I_sq]; ring
    dsimp [f, M']
    rw [heq]
    exact hM (-t) v hv
  have hsh := TruthMines.Core.Analysis.ContourShift.horizontal_contour_shift
    f hσ₁ hf hf0 hf1 M' hM'
    (hneg.comp tendsto_neg_atTop_atBot) (hpos.comp tendsto_neg_atBot_atTop)
  have hint0 : (∫ t : ℝ, f (t : ℂ)) = ∫ t : ℝ, g (I * (t : ℂ)) := by
    rw [hf0_eq]; exact integral_neg_eq_self (fun t : ℝ => g (I * (t : ℂ))) volume
  have hint1 : (∫ t : ℝ, f ((t : ℂ) + (σ₁ : ℂ) * I)) =
      ∫ t : ℝ, g ((σ₁ : ℂ) + I * (t : ℂ)) := by
    rw [hf1_eq]; exact integral_neg_eq_self (fun t : ℝ => g ((σ₁ : ℂ) + I * (t : ℂ))) volume
  rwa [hint0, hint1] at hsh

/-- Principal-part dipole $(w - w_0)^{-1} - (w - (w_0 - (\sigma_1 + 1)))^{-1}$ having a unit-residue
simple pole at $w_0$, a compensating pole at $w_0 - (\sigma_1 + 1)$ strictly to the left of
$\operatorname{Re}(w) = 0$ when $\operatorname{Re}(w_0) < \sigma_1$, and $O(|w|^{-2})$ vertical decay. -/
def principalDipole (w₀ : ℂ) (σ₁ : ℝ) (w : ℂ) : ℂ :=
  (w - w₀)⁻¹ - (w - (w₀ - ((σ₁ : ℂ) + 1)))⁻¹

lemma principalDipole_eq_div (w₀ : ℂ) (σ₁ : ℝ) {w : ℂ}
    (h0 : w - w₀ ≠ 0) (h1 : w - (w₀ - ((σ₁ : ℂ) + 1)) ≠ 0) :
    principalDipole w₀ σ₁ w =
      ((σ₁ : ℂ) + 1) / ((w - w₀) * (w - (w₀ - ((σ₁ : ℂ) + 1)))) := by
  unfold principalDipole
  field_simp [h0, h1]
  ring

private lemma inv_neg_add_mul_I (a u : ℝ) (ha : a ≠ 0) :
    ((-(a : ℂ)) + I * (u : ℂ))⁻¹ =
      (((-a / (a ^ 2 + u ^ 2) : ℝ)) : ℂ) - I * (((u / (a ^ 2 + u ^ 2) : ℝ)) : ℂ) := by
  have hpos : 0 < a ^ 2 + u ^ 2 := by
    have : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    nlinarith [sq_nonneg u]
  have hne_c : ((-(a : ℂ)) + I * (u : ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    exact ha this
  apply mul_left_cancel₀ hne_c
  rw [mul_inv_cancel₀ hne_c]
  have hpos_ne' : (a : ℂ) ^ 2 + (u : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hpos.ne'
  symm
  push_cast
  field_simp [hpos_ne']
  calc (-(a : ℂ) + I * (u : ℂ)) * (-(a : ℂ) - I * (u : ℂ))
      = (a : ℂ) ^ 2 - (I ^ 2) * ((u : ℂ) ^ 2) := by ring
    _ = (a : ℂ) ^ 2 + (u : ℂ) ^ 2 := by rw [I_sq]; ring

private lemma integrable_and_integral_cauchy_real {a : ℝ} (ha : a ≠ 0) :
    Integrable (fun u : ℝ => -a / (a ^ 2 + u ^ 2)) ∧
      (∫ u : ℝ, -a / (a ^ 2 + u ^ 2)) = -(a / |a|) * Real.pi := by
  have habs_pos : 0 < |a| := abs_pos.mpr ha
  have hrew : (fun u : ℝ => -a / (a ^ 2 + u ^ 2)) =
      fun u : ℝ => (-(a / (a ^ 2))) * ((1 + ((|a|⁻¹) * u) ^ 2)⁻¹) := by
    funext u
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
    have habs2 : |a| ^ 2 = a ^ 2 := sq_abs a
    field_simp [ha2, habs_pos.ne']
    rw [habs2]; ring
  rw [hrew]
  have hint_inner : Integrable (fun u : ℝ => (1 + ((|a|⁻¹) * u) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero habs_pos.ne')
  refine ⟨hint_inner.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hcomp := Measure.integral_comp_mul_left (fun v : ℝ => (1 + v ^ 2)⁻¹) (|a|⁻¹)
  dsimp [Function.comp] at hcomp
  rw [hcomp, integral_univ_inv_one_add_sq, inv_inv, abs_abs]
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have habs2 : a ^ 2 = |a| * |a| := by rw [← sq, sq_abs]
  field_simp [ha2, habs_pos.ne']
  rw [habs2]; ring

private lemma integrable_and_integral_dipole_same_im {a₀ a₁ b : ℝ}
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) :
    Integrable (fun t : ℝ =>
      (I * (t : ℂ) - ((a₀ : ℂ) + I * (b : ℂ)))⁻¹ -
        (I * (t : ℂ) - ((a₁ : ℂ) + I * (b : ℂ)))⁻¹) ∧
    (∫ t : ℝ,
      (I * (t : ℂ) - ((a₀ : ℂ) + I * (b : ℂ)))⁻¹ -
        (I * (t : ℂ) - ((a₁ : ℂ) + I * (b : ℂ)))⁻¹) =
      (((-(a₀ / |a₀|) + (a₁ / |a₁|)) * Real.pi : ℝ) : ℂ) := by
  let g_im : ℝ → ℝ := fun u => u / (a₀ ^ 2 + u ^ 2) - u / (a₁ ^ 2 + u ^ 2)
  have hg_im_int : Integrable g_im := by
    let μ : ℝ := min (min (a₀ ^ 2) (a₁ ^ 2)) 1
    have hμ_pos : 0 < μ :=
      lt_min (lt_min (sq_pos_of_ne_zero ha₀) (sq_pos_of_ne_zero ha₁)) zero_lt_one
    have hμ_le1 : μ ≤ 1 := min_le_right _ _
    have hμ_a0 : μ ≤ a₀ ^ 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hμ_a1 : μ ≤ a₁ ^ 2 := (min_le_left _ _).trans (min_le_right _ _)
    let C : ℝ := |a₁ ^ 2 - a₀ ^ 2| / (μ ^ 2)
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
      (by dsimp [g_im]; fun_prop) (Eventually.of_forall (fun u => ?_))
    dsimp [g_im]
    have hd0 : 0 < a₀ ^ 2 + u ^ 2 := by linarith [sq_pos_of_ne_zero ha₀, sq_nonneg u]
    have hd1 : 0 < a₁ ^ 2 + u ^ 2 := by linarith [sq_pos_of_ne_zero ha₁, sq_nonneg u]
    have hdiff : u / (a₀ ^ 2 + u ^ 2) - u / (a₁ ^ 2 + u ^ 2) =
        ((a₁ ^ 2 - a₀ ^ 2) * u) / ((a₀ ^ 2 + u ^ 2) * (a₁ ^ 2 + u ^ 2)) := by
      field_simp [hd0.ne', hd1.ne']; ring
    rw [hdiff, abs_div, abs_mul, abs_of_pos (mul_pos hd0 hd1)]
    have hu_le : |u| ≤ 1 + u ^ 2 := by
      have : 0 ≤ (1 - |u|) ^ 2 := sq_nonneg _
      have habs2 : |u| ^ 2 = u ^ 2 := sq_abs u
      nlinarith
    have hden_ge : (μ ^ 2) * ((1 + u ^ 2) ^ 2) ≤ (a₀ ^ 2 + u ^ 2) * (a₁ ^ 2 + u ^ 2) := by
      have h0 : μ * (1 + u ^ 2) ≤ a₀ ^ 2 + u ^ 2 := by nlinarith [sq_nonneg u]
      have h1 : μ * (1 + u ^ 2) ≤ a₁ ^ 2 + u ^ 2 := by nlinarith [sq_nonneg u]
      calc (μ ^ 2) * ((1 + u ^ 2) ^ 2) = (μ * (1 + u ^ 2)) * (μ * (1 + u ^ 2)) := by ring
        _ ≤ (a₀ ^ 2 + u ^ 2) * (a₁ ^ 2 + u ^ 2) :=
            mul_le_mul h0 h1 (by positivity) hd0.le
    calc |a₁ ^ 2 - a₀ ^ 2| * |u| / ((a₀ ^ 2 + u ^ 2) * (a₁ ^ 2 + u ^ 2))
        ≤ (|a₁ ^ 2 - a₀ ^ 2| * (1 + u ^ 2)) / ((μ ^ 2) * ((1 + u ^ 2) ^ 2)) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hu_le (abs_nonneg _))
            (by positivity) hden_ge
      _ = C * (1 + u ^ 2)⁻¹ := by
          dsimp [C]
          have h1u_ne : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
          field_simp [hμ_pos.ne', h1u_ne]
  have hg_im_zero : (∫ u : ℝ, g_im u) = 0 := by
    have hodd : ∀ u : ℝ, g_im (-u) = -g_im u := by
      intro u; dsimp [g_im]; ring
    have h1 : (∫ u : ℝ, g_im (-u)) = ∫ u : ℝ, g_im u := integral_neg_eq_self g_im volume
    have h2 : (∫ u : ℝ, g_im (-u)) = -(∫ u : ℝ, g_im u) := by
      simp_rw [hodd]; exact integral_neg g_im
    linarith
  obtain ⟨hre0_int, hre0_val⟩ := integrable_and_integral_cauchy_real ha₀
  obtain ⟨hre1_int, hre1_val⟩ := integrable_and_integral_cauchy_real ha₁
  let F_u : ℝ → ℂ := fun u =>
    (((-a₀ / (a₀ ^ 2 + u ^ 2) : ℝ) : ℂ) - ((-a₁ / (a₁ ^ 2 + u ^ 2) : ℝ) : ℂ)) -
      I * ((g_im u : ℝ) : ℂ)
  have hFu_int : Integrable F_u :=
    ((hre0_int.ofReal.sub hre1_int.ofReal).sub (hg_im_int.ofReal.const_mul I))
  have hrew_t :
      (fun t : ℝ =>
        (I * (t : ℂ) - ((a₀ : ℂ) + I * (b : ℂ)))⁻¹ -
          (I * (t : ℂ) - ((a₁ : ℂ) + I * (b : ℂ)))⁻¹) =
      fun t : ℝ => F_u (t - b) := by
    funext t
    have h0 : I * (t : ℂ) - ((a₀ : ℂ) + I * (b : ℂ)) = -(a₀ : ℂ) + I * ((t - b : ℝ) : ℂ) := by
      push_cast; ring
    have h1 : I * (t : ℂ) - ((a₁ : ℂ) + I * (b : ℂ)) = -(a₁ : ℂ) + I * ((t - b : ℝ) : ℂ) := by
      push_cast; ring
    rw [h0, h1, inv_neg_add_mul_I a₀ (t - b) ha₀, inv_neg_add_mul_I a₁ (t - b) ha₁]
    dsimp [F_u, g_im]; push_cast; ring
  rw [hrew_t]
  refine ⟨hFu_int.comp_sub_right b, ?_⟩
  rw [integral_sub_right_eq_self F_u b]
  have hint_split1 :
      (∫ u : ℝ, F_u u) =
        (∫ u : ℝ, ((-a₀ / (a₀ ^ 2 + u ^ 2) : ℝ) : ℂ) - ((-a₁ / (a₁ ^ 2 + u ^ 2) : ℝ) : ℂ)) -
          ∫ u : ℝ, I * ((g_im u : ℝ) : ℂ) :=
    integral_sub (hre0_int.ofReal.sub hre1_int.ofReal) (hg_im_int.ofReal.const_mul I)
  have hint_split2 :
      (∫ u : ℝ, ((-a₀ / (a₀ ^ 2 + u ^ 2) : ℝ) : ℂ) - ((-a₁ / (a₁ ^ 2 + u ^ 2) : ℝ) : ℂ)) =
        (∫ u : ℝ, ((-a₀ / (a₀ ^ 2 + u ^ 2) : ℝ) : ℂ)) -
          ∫ u : ℝ, ((-a₁ / (a₁ ^ 2 + u ^ 2) : ℝ) : ℂ) :=
    integral_sub hre0_int.ofReal hre1_int.ofReal
  have hio0 : (∫ u : ℝ, ((-a₀ / (a₀ ^ 2 + u ^ 2) : ℝ) : ℂ)) =
      (((∫ u : ℝ, -a₀ / (a₀ ^ 2 + u ^ 2) : ℝ)) : ℂ) := integral_ofReal
  have hio1 : (∫ u : ℝ, ((-a₁ / (a₁ ^ 2 + u ^ 2) : ℝ) : ℂ)) =
      (((∫ u : ℝ, -a₁ / (a₁ ^ 2 + u ^ 2) : ℝ)) : ℂ) := integral_ofReal
  have hiog : (∫ u : ℝ, ((g_im u : ℝ) : ℂ)) =
      (((∫ u : ℝ, g_im u : ℝ)) : ℂ) := integral_ofReal
  rw [hint_split1, hint_split2, integral_const_mul, hio0, hio1, hiog,
    hre0_val, hre1_val, hg_im_zero]
  push_cast; ring

lemma integrable_and_integral_principalDipole_zero {w₀ : ℂ} {σ₁ : ℝ}
    (hw_lo : 0 < w₀.re) (hw_hi : w₀.re < σ₁) :
    Integrable (fun t : ℝ => principalDipole w₀ σ₁ (I * (t : ℂ))) ∧
      (∫ t : ℝ, principalDipole w₀ σ₁ (I * (t : ℂ))) = -(2 * (Real.pi : ℂ)) := by
  let a₀ : ℝ := w₀.re
  let a₁ : ℝ := w₀.re - (σ₁ + 1)
  have ha₀_pos : 0 < a₀ := hw_lo
  have ha₁_neg : a₁ < 0 := by dsimp [a₁]; linarith
  have hw₀_eq : w₀ = (a₀ : ℂ) + I * (w₀.im : ℂ) := by
    dsimp [a₀]; apply Complex.ext <;> simp
  have hw₁_eq : w₀ - ((σ₁ : ℂ) + 1) = (a₁ : ℂ) + I * (w₀.im : ℂ) := by
    dsimp [a₁]; apply Complex.ext <;> simp
  have hcongr : (fun t : ℝ => principalDipole w₀ σ₁ (I * (t : ℂ))) =
      fun t : ℝ =>
        (I * (t : ℂ) - ((a₀ : ℂ) + I * (w₀.im : ℂ)))⁻¹ -
          (I * (t : ℂ) - ((a₁ : ℂ) + I * (w₀.im : ℂ)))⁻¹ := by
    funext t; unfold principalDipole; rw [← hw₀_eq, ← hw₁_eq]
  rw [hcongr]
  obtain ⟨hint, hval⟩ :=
    integrable_and_integral_dipole_same_im (b := w₀.im) ha₀_pos.ne' ha₁_neg.ne
  refine ⟨hint, ?_⟩
  rw [hval, abs_of_pos ha₀_pos, abs_of_neg ha₁_neg,
    div_self ha₀_pos.ne', div_neg, div_self ha₁_neg.ne]
  push_cast; ring

lemma integrable_and_integral_principalDipole_shift {w₀ : ℂ} {σ₁ : ℝ}
    (_hw_lo : 0 < w₀.re) (hw_hi : w₀.re < σ₁) :
    Integrable (fun t : ℝ => principalDipole w₀ σ₁ ((σ₁ : ℂ) + I * (t : ℂ))) ∧
      (∫ t : ℝ, principalDipole w₀ σ₁ ((σ₁ : ℂ) + I * (t : ℂ))) = 0 := by
  let a₀ : ℝ := w₀.re - σ₁
  let a₁ : ℝ := w₀.re - 2 * σ₁ - 1
  have ha₀_neg : a₀ < 0 := by dsimp [a₀]; linarith
  have ha₁_neg : a₁ < 0 := by dsimp [a₁]; linarith
  have hcongr : (fun t : ℝ => principalDipole w₀ σ₁ ((σ₁ : ℂ) + I * (t : ℂ))) =
      fun t : ℝ =>
        (I * (t : ℂ) - ((a₀ : ℂ) + I * (w₀.im : ℂ)))⁻¹ -
          (I * (t : ℂ) - ((a₁ : ℂ) + I * (w₀.im : ℂ)))⁻¹ := by
    funext t
    unfold principalDipole
    have h0 : (σ₁ : ℂ) + I * (t : ℂ) - w₀ =
        I * (t : ℂ) - ((a₀ : ℂ) + I * (w₀.im : ℂ)) := by
      dsimp [a₀]; apply Complex.ext <;> simp
    have h1 : (σ₁ : ℂ) + I * (t : ℂ) - (w₀ - ((σ₁ : ℂ) + 1)) =
        I * (t : ℂ) - ((a₁ : ℂ) + I * (w₀.im : ℂ)) := by
      dsimp [a₁]; apply Complex.ext <;> simp; ring
    rw [h0, h1]
  rw [hcongr]
  obtain ⟨hint, hval⟩ :=
    integrable_and_integral_dipole_same_im (b := w₀.im) ha₀_neg.ne ha₁_neg.ne
  refine ⟨hint, ?_⟩
  rw [hval, abs_of_neg ha₀_neg, abs_of_neg ha₁_neg,
    div_neg, div_self ha₀_neg.ne, div_neg, div_self ha₁_neg.ne]
  push_cast; ring

lemma norm_principalDipole_strip_le (w₀ : ℂ) {σ₁ : ℝ} (hσ₁ : 0 ≤ σ₁) :
    ∀ {t σ : ℝ}, |w₀.im| + 1 ≤ |t| →
      ‖principalDipole w₀ σ₁ ((σ : ℂ) + I * (t : ℂ))‖ ≤
        (σ₁ + 1) / ((|t| - |w₀.im|) ^ 2) := by
  intro t σ ht
  have hdiff_pos : 0 < |t| - |w₀.im| := by linarith
  have him_ge : |t| - |w₀.im| ≤ |t - w₀.im| := by
    have := abs_sub_abs_le_abs_sub t w₀.im
    linarith
  have hd0_ge : |t| - |w₀.im| ≤ ‖((σ : ℂ) + I * (t : ℂ)) - w₀‖ := by
    calc |t| - |w₀.im| ≤ |t - w₀.im| := him_ge
      _ = |(((σ : ℂ) + I * (t : ℂ)) - w₀).im| := by simp
      _ ≤ ‖((σ : ℂ) + I * (t : ℂ)) - w₀‖ := Complex.abs_im_le_norm _
  have hd1_ge : |t| - |w₀.im| ≤ ‖((σ : ℂ) + I * (t : ℂ)) - (w₀ - ((σ₁ : ℂ) + 1))‖ := by
    calc |t| - |w₀.im| ≤ |t - w₀.im| := him_ge
      _ = |(((σ : ℂ) + I * (t : ℂ)) - (w₀ - ((σ₁ : ℂ) + 1))).im| := by simp
      _ ≤ ‖((σ : ℂ) + I * (t : ℂ)) - (w₀ - ((σ₁ : ℂ) + 1))‖ := Complex.abs_im_le_norm _
  have hne0 : ((σ : ℂ) + I * (t : ℂ)) - w₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at hd0_ge; linarith
  have hne1 : ((σ : ℂ) + I * (t : ℂ)) - (w₀ - ((σ₁ : ℂ) + 1)) ≠ 0 := by
    intro h; rw [h, norm_zero] at hd1_ge; linarith
  rw [principalDipole_eq_div w₀ σ₁ hne0 hne1, norm_div, norm_mul]
  have hnum : ‖((σ₁ : ℂ) + 1)‖ = σ₁ + 1 := by
    rw [show ((σ₁ : ℂ) + 1) = ((σ₁ + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [hnum]
  refine div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hdiff_pos) ?_
  calc (|t| - |w₀.im|) ^ 2 = (|t| - |w₀.im|) * (|t| - |w₀.im|) := sq _
    _ ≤ ‖((σ : ℂ) + I * (t : ℂ)) - w₀‖ *
          ‖((σ : ℂ) + I * (t : ℂ)) - (w₀ - ((σ₁ : ℂ) + 1))‖ :=
        mul_le_mul hd0_ge hd1_ge hdiff_pos.le (norm_nonneg _)

lemma integrable_one_add_abs_rpow_neg_three_halves :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-(3 : ℝ) / 2)) := by
  have hpos : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-(3 : ℝ) / 2)) (Set.Ioi 0) := by
    have h0 := integrableOn_add_rpow_Ioi_of_lt (a := -(3 : ℝ) / 2) (c := 0) (m := 1)
      (by norm_num) (by norm_num)
    refine h0.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht0 : 0 < t := ht
    rw [abs_of_pos ht0, add_comm]
  have hneg : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-(3 : ℝ) / 2)) (Set.Iic 0) := by
    have hIci : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-(3 : ℝ) / 2)) (Set.Ici 0) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr hpos
    rw [← integrable_indicator_iff measurableSet_Iic]
    have hind_pos : Integrable ((Set.Ici (0 : ℝ)).indicator (fun t : ℝ => (1 + |t|) ^ (-(3 : ℝ) / 2))) :=
      (integrable_indicator_iff measurableSet_Ici).mpr hIci
    refine hind_pos.comp_neg.congr (Eventually.of_forall (fun t => ?_))
    by_cases ht : t ≤ 0
    · have hnt : 0 ≤ -t := by linarith
      simp [Set.indicator_of_mem, ht, hnt]
    · have hnt : ¬ (0 ≤ -t) := by linarith
      simp [Set.indicator_of_notMem, ht, hnt]
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos
/-- Uniform polynomial vertical bound on `riemannZeta s` across the critical line `Re(s) = 1`:
for every `η ∈ (0, 1 / 2]` and every `s : ℂ` with `1 - η ≤ s.re` and `1 ≤ |s.im|`,
`‖riemannZeta s‖ ≤ (4 / η + 10) * (1 + |s.im|) ^ η` (with no blowup as `s.re → 1`). -/
theorem norm_riemannZeta_ge_one_sub_le_rpow {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ (1 : ℝ) / 2)
    {s : ℂ} (hs_re : 1 - η ≤ s.re) (hs_im : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ (4 / η + 10) * ((1 + |s.im|) ^ η) := by
  have h1y_ge1 : (1 : ℝ) ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
  have hrpow_ge1 : (1 : ℝ) ≤ (1 + |s.im|) ^ η := Real.one_le_rpow h1y_ge1 hη0.le
  by_cases hs2 : 2 < s.re
  · have hzeta2 : ‖riemannZeta s‖ ≤ 2 := by
      have h0 := norm_riemannZeta_le_of_one_lt_re (s := s) (by linarith)
      have h1 : 1 / (s.re - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    calc ‖riemannZeta s‖ ≤ 2 * 1 := by linarith
      _ ≤ (4 / η + 10) * ((1 + |s.im|) ^ η) :=
          mul_le_mul (le_add_of_nonneg_of_le (by positivity : 0 ≤ 4 / η) (by norm_num))
            hrpow_ge1 zero_le_one (by positivity)
  · push Not at hs2
    have hs_gt_neg1 : -1 < s.re := by linarith
    have hs_nonneg : 0 ≤ s.re := by linarith
    have hs_ne1 : s ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this
      rw [this, abs_zero] at hs_im; linarith
    let N : ℕ := Nat.floor |s.im| + 2
    have hN2 : 2 ≤ N := by dsimp [N]; omega
    have hN1 : 1 ≤ N := by omega
    have hN_gt : |s.im| < (N : ℝ) - 1 := by
      dsimp [N]; push_cast; linarith [Nat.lt_floor_add_one |s.im|]
    have hN_le : (N : ℝ) ≤ 2 * (1 + |s.im|) := by
      have : (N : ℝ) ≤ |s.im| + 2 := by
        dsimp [N]; push_cast; linarith [Nat.floor_le (abs_nonneg s.im)]
      linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hN_rpow : (N : ℝ) ^ η ≤ 2 * ((1 + |s.im|) ^ η) := by
      calc (N : ℝ) ^ η ≤ (2 * (1 + |s.im|)) ^ η := Real.rpow_le_rpow hN_pos.le hN_le hη0.le
        _ = ((2 : ℝ) ^ η) * ((1 + |s.im|) ^ η) := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * ((1 + |s.im|) ^ η) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc (2 : ℝ) ^ η ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 2 := Real.rpow_one 2
    rw [riemannZeta_eq_trapezoid_cutoff N hN1 hs_gt_neg1 hs_ne1]
    have h1 : ‖∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s))‖ ≤
        (4 / η) * ((1 + |s.im|) ^ η) := by
      have hstep : ∀ n : ℕ, 1 ≤ n →
          ((n + 1 : ℝ) ^ (-(1 - η))) ≤
            (((n + 1 : ℝ) ^ η) / η) - (((n : ℝ) ^ η) / η) := by
        intro n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hderiv : ∀ x ∈ Set.uIcc (n : ℝ) ((n : ℝ) + 1),
            HasDerivAt (fun t : ℝ => (t ^ η) / η) (x ^ (-(1 - η))) x := by
          intro x hx
          rw [Set.uIcc_of_le (by linarith)] at hx
          have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
          have hd := (Real.hasDerivAt_rpow_const (p := η) (Or.inl hx_pos.ne')).div_const η
          refine hd.congr_deriv ?_
          have hexp : η - 1 = -(1 - η) := by ring
          rw [hexp, mul_comm, mul_div_cancel_right₀ _ hη0.ne']
        have hint : IntervalIntegrable (fun x : ℝ => x ^ (-(1 - η))) volume
            (n : ℝ) ((n : ℝ) + 1) := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
          refine (continuousOn_of_forall_continuousAt (fun x hx => ?_)).integrableOn_Icc
          exact Real.continuousAt_rpow_const x (-(1 - η))
            (Or.inl (lt_of_lt_of_le hn_pos hx.1).ne')
        rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
        have hconst : ((n + 1 : ℝ) ^ (-(1 - η))) =
            ∫ _x in (n : ℝ)..((n : ℝ) + 1), ((n + 1 : ℝ) ^ (-(1 - η))) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [hconst]
        refine intervalIntegral.integral_mono_on (by linarith)
          intervalIntegrable_const hint (fun x hx => ?_)
        exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hn_pos hx.1) hx.2 (by linarith)
      have htele : ∀ m : ℕ,
          ∑ n ∈ Finset.range (m + 1), ((n + 1 : ℝ) ^ (-(1 - η))) ≤
            1 + (((m + 1 : ℝ) ^ η) - 1) / η := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [Finset.sum_range_succ]
            have hst := hstep (m + 1) (by omega)
            have hcast1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
            rw [hcast1] at hst ⊢
            have hdiv_id :
                ((((m : ℝ) + 1) ^ η - 1) / η) +
                  ((((m : ℝ) + 1 + 1) ^ η) / η - (((m : ℝ) + 1) ^ η) / η) =
                ((((m : ℝ) + 1 + 1) ^ η) - 1) / η := by ring
            linarith
      have hN_sub : N - 1 = (N - 2) + 1 := by omega
      calc ‖∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s))‖
          ≤ ∑ n ∈ Finset.range (N - 1), ‖(((n + 1 : ℝ) : ℂ) ^ (-s))‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.range (N - 1), ((n + 1 : ℝ) ^ (-(1 - η))) := by
            refine Finset.sum_le_sum (fun n _ => ?_)
            have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le zero_lt_one hn_ge1), neg_re]
            exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
        _ ≤ 1 + ((((N - 2 : ℕ) + 1 : ℝ) ^ η) - 1) / η := by
            rw [hN_sub]; exact htele (N - 2)
        _ ≤ ((N : ℝ) ^ η) / η := by
            have hleN : ((N - 2 : ℕ) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N - 2 + 1 ≤ N)
            have hrp : (((N - 2 : ℕ) + 1 : ℝ) ^ η) ≤ (N : ℝ) ^ η :=
              Real.rpow_le_rpow (by positivity) hleN hη0.le
            have h1_sub : 1 - (1 : ℝ) / η ≤ 0 := by
              rw [sub_nonpos, one_le_div hη0]; linarith
            have : 1 + ((((N - 2 : ℕ) + 1 : ℝ) ^ η) - 1) / η =
                (1 - 1 / η) + (((N - 2 : ℕ) + 1 : ℝ) ^ η) / η := by ring
            rw [this]
            linarith [div_le_div_of_nonneg_right hrp hη0.le]
        _ ≤ (2 * ((1 + |s.im|) ^ η)) / η := div_le_div_of_nonneg_right hN_rpow hη0.le
        _ ≤ (4 / η) * ((1 + |s.im|) ^ η) := by
            have : (2 * ((1 + |s.im|) ^ η)) / η = (2 / η) * ((1 + |s.im|) ^ η) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) hη0.le)
              (by positivity)
    have h2 : ‖(((N : ℝ) : ℂ) ^ (1 - s)) / (s - 1)‖ ≤ 2 * ((1 + |s.im|) ^ η) := by
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
      have hre1 : (1 - s).re = 1 - s.re := by simp
      rw [hre1]
      have hNr : (N : ℝ) ^ (1 - s.re) ≤ (N : ℝ) ^ η :=
        Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      have hs1_ge : (1 : ℝ) ≤ ‖s - 1‖ :=
        hs_im.trans (by simpa using Complex.abs_im_le_norm (s - 1))
      calc ((N : ℝ) ^ (1 - s.re)) / ‖s - 1‖
          ≤ ((N : ℝ) ^ η) / 1 := div_le_div₀ (by positivity) hNr zero_lt_one hs1_ge
        _ = (N : ℝ) ^ η := div_one _
        _ ≤ 2 * ((1 + |s.im|) ^ η) := hN_rpow
    have h3 : ‖((1 : ℂ) / 2) * (((N : ℝ) : ℂ) ^ (-s))‖ ≤ (1 + |s.im|) ^ η := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat,
        Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, neg_re]
      have : (N : ℝ) ^ (-s.re) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by linarith)
      linarith
    have h4 : ‖(s * (s + 1) / 2) * ∑' m : ℕ, trapezoidTerm (m + (N - 1)) s‖ ≤
        7 * ((1 + |s.im|) ^ η) := by
      rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat]
      have htail := norm_trapezoid_tail_le hN2 hs_nonneg
      have hs_norm : ‖s‖ ≤ 2 * (N : ℝ) := by
        calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
          _ ≤ 2 + ((N : ℝ) - 1) := by rw [abs_of_nonneg hs_nonneg]; linarith
          _ ≤ 2 * (N : ℝ) := by
              have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
              linarith
      have hs1_norm : ‖s + 1‖ ≤ 3 * (N : ℝ) := by
        calc ‖s + 1‖ ≤ ‖s‖ + 1 := by simpa using norm_add_le s 1
          _ ≤ 2 * (N : ℝ) + 1 := by linarith
          _ ≤ 3 * (N : ℝ) := by linarith
      have hN1_ge : (N : ℝ) / 2 ≤ (N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        linarith
      have htail' : ((N : ℝ) ^ (-s.re)) / (6 * ((N : ℝ) - 1)) ≤
          ((N : ℝ) ^ (η - 1)) / (3 * (N : ℝ)) := by
        have hr1 : (N : ℝ) ^ (-s.re) ≤ (N : ℝ) ^ (η - 1) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
        refine div_le_div₀ (by positivity) hr1 (by positivity) (by linarith)
      calc (‖s‖ * ‖s + 1‖ / 2) * ‖∑' m : ℕ, trapezoidTerm (m + (N - 1)) s‖
          ≤ ((2 * (N : ℝ)) * (3 * (N : ℝ)) / 2) *
              (((N : ℝ) ^ (η - 1)) / (3 * (N : ℝ))) := by
            refine mul_le_mul ?_ (htail.trans htail') (norm_nonneg _) (by positivity)
            exact div_le_div_of_nonneg_right
              (mul_le_mul hs_norm hs1_norm (norm_nonneg _) (by positivity)) (by norm_num)
        _ = (N : ℝ) * ((N : ℝ) ^ (η - 1)) := by field_simp [hN_pos.ne']
        _ = ((N : ℝ) ^ (1 : ℝ)) * ((N : ℝ) ^ (η - 1)) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ η := by
            rw [← Real.rpow_add hN_pos]; ring_nf
        _ ≤ 2 * ((1 + |s.im|) ^ η) := hN_rpow
        _ ≤ 7 * ((1 + |s.im|) ^ η) := by nlinarith
    have htri1 := norm_add_le
      ((∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s))) +
        (((N : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
        ((1 : ℂ) / 2) * (((N : ℝ) : ℂ) ^ (-s)))
      ((s * (s + 1) / 2) * ∑' m : ℕ, trapezoidTerm (m + (N - 1)) s)
    have htri2 := norm_add_le
      ((∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s))) +
        (((N : ℝ) : ℂ) ^ (1 - s)) / (s - 1))
      (((1 : ℂ) / 2) * (((N : ℝ) : ℂ) ^ (-s)))
    have htri3 := norm_add_le
      (∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s)))
      ((((N : ℝ) : ℂ) ^ (1 - s)) / (s - 1))
    calc ‖(∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s))) +
            (((N : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
            ((1 : ℂ) / 2) * (((N : ℝ) : ℂ) ^ (-s)) +
            (s * (s + 1) / 2) * ∑' m : ℕ, trapezoidTerm (m + (N - 1)) s‖
        ≤ (4 / η) * ((1 + |s.im|) ^ η) + 2 * ((1 + |s.im|) ^ η) +
            ((1 + |s.im|) ^ η) + 7 * ((1 + |s.im|) ^ η) := by linarith
      _ = (4 / η + 10) * ((1 + |s.im|) ^ η) := by ring
/-! ## 4. Unified 1-Step Principal-Part Contour-Shift Meromorphic Continuation -/

/-- The $j$-th symmetric-power vertical shift coefficient $m_j = k - 2j \in \mathbb{R}$. -/
def symShiftCoeff (k : ℕ) (j : Fin (k + 1)) : ℝ :=
  (k : ℝ) - 2 * (j.val : ℝ)

/-- Indices $j \in \mathrm{Fin}(k + 1)$ with $k - 2j > 0$. -/
def symPosIdx (k : ℕ) : Finset (Fin (k + 1)) :=
  Finset.univ.filter (fun j => 0 < symShiftCoeff k j)

/-- Indices $j \in \mathrm{Fin}(k + 1)$ with $k - 2j = 0$ (nonempty iff `Even k`). -/
def symZeroIdx (k : ℕ) : Finset (Fin (k + 1)) :=
  Finset.univ.filter (fun j => symShiftCoeff k j = 0)

/-- Indices $j \in \mathrm{Fin}(k + 1)$ with $k - 2j \neq 0$. -/
def symNonZeroIdx (k : ℕ) : Finset (Fin (k + 1)) :=
  Finset.univ.filter (fun j => symShiftCoeff k j ≠ 0)

lemma symShiftCoeff_inj (k : ℕ) {j₁ j₂ : Fin (k + 1)}
    (h : symShiftCoeff k j₁ = symShiftCoeff k j₂) : j₁ = j₂ := by
  unfold symShiftCoeff at h
  have hv : (j₁.val : ℝ) = (j₂.val : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective hv)

lemma one_le_abs_symShiftCoeff {k : ℕ} {j : Fin (k + 1)} (hj : j ∈ symNonZeroIdx k) :
    (1 : ℝ) ≤ |symShiftCoeff k j| := by
  have hne : symShiftCoeff k j ≠ 0 := (Finset.mem_filter.mp hj).2
  have hint : ((k : ℤ) - 2 * (j.val : ℤ)) ≠ 0 := by
    intro hz
    apply hne
    unfold symShiftCoeff
    exact_mod_cast hz
  have habs_z : (1 : ℤ) ≤ |(k : ℤ) - 2 * (j.val : ℤ)| :=
    Int.one_le_abs hint
  have hcast : (((|(k : ℤ) - 2 * (j.val : ℤ)| : ℤ) : ℝ)) = |symShiftCoeff k j| := by
    rw [Int.cast_abs]; unfold symShiftCoeff; push_cast; rfl
  rw [← hcast]
  exact_mod_cast habs_z

lemma one_le_symShiftCoeff_of_pos {k : ℕ} {j : Fin (k + 1)} (hj : j ∈ symPosIdx k) :
    (1 : ℝ) ≤ symShiftCoeff k j := by
  have hpos : 0 < symShiftCoeff k j := (Finset.mem_filter.mp hj).2
  have hnz : j ∈ symNonZeroIdx k := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos.ne'⟩
  have h1 := one_le_abs_symShiftCoeff hnz
  rwa [abs_of_pos hpos] at h1

lemma abs_symShiftCoeff_le (k : ℕ) (j : Fin (k + 1)) :
    |symShiftCoeff k j| ≤ (k : ℝ) := by
  have hj_le : (j.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
  unfold symShiftCoeff
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma symZetaVerticalProd_eq_zero_mul_nonZero (k : ℕ) (s_B : ℂ) (t : ℝ) :
    symZetaVerticalProd k s_B t =
      (∏ _j ∈ symZeroIdx k, riemannZeta s_B) *
        (∏ j ∈ symNonZeroIdx k,
          riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (t : ℂ)))) := by
  unfold symZetaVerticalProd symZeroIdx symNonZeroIdx
  let F : Fin (k + 1) → ℂ := fun j =>
    riemannZeta (s_B - I * (((symShiftCoeff k j * t : ℝ)) : ℂ))
  have hsplit := (Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
    (p := fun j : Fin (k + 1) => symShiftCoeff k j = 0) F).symm
  have hF_orig : (∏ j : Fin (k + 1),
      riemannZeta (s_B - I * ((((k : ℝ) - 2 * (j.val : ℝ)) * t : ℝ) : ℂ))) =
      ∏ j : Fin (k + 1), F j := rfl
  rw [hF_orig, hsplit]
  congr 1
  · refine Finset.prod_congr rfl (fun j hj => ?_)
    have hz : symShiftCoeff k j = 0 := (Finset.mem_filter.mp hj).2
    dsimp [F]; rw [hz]; simp
  · refine Finset.prod_congr rfl (fun j _ => ?_)
    dsimp [F]; congr 1; push_cast; ring

/-- Explicit contour-shifted + Cauchy-residue continuation formula on an overlap strip `W`. -/
def shiftedMellinContinuation (k : ℕ) (K : ℂ → ℂ) (σ₁ : ℝ) (s_B : ℂ) : ℂ :=
  (∏ _j ∈ symZeroIdx k, riemannZeta s_B) *
    (((1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ, K ((σ₁ : ℂ) + I * (t : ℂ)) *
          ∏ j ∈ symNonZeroIdx k,
            riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ₁ : ℂ) + I * (t : ℂ)))) +
      ∑ j ∈ symPosIdx k,
        ((1 / ((symShiftCoeff k j : ℝ) : ℂ)) *
          K ((s_B - 1) / ((symShiftCoeff k j : ℝ) : ℂ)) *
          ∏ l ∈ (symNonZeroIdx k).erase j,
            riemannZeta
              (1 + ((1 - symShiftCoeff k l / symShiftCoeff k j : ℝ) : ℂ) * (s_B - 1))))

/-- `s ↦ riemannZeta (1 + c * (s - 1))` is meromorphic on every set `U` whenever `c ≠ 0`. -/
lemma meromorphicOn_riemannZeta_affine {c : ℂ} (hc : c ≠ 0) (U : Set ℂ) :
    MeromorphicOn (fun s : ℂ => riemannZeta (1 + c * (s - 1))) U := by
  intro s₀ _
  let q : ℂ → ℂ := fun s => zetaMulSubOne (1 + c * (s - 1)) / (c * (s - 1))
  have hq : MeromorphicAt q s₀ := by
    have hnum : AnalyticAt ℂ (fun s : ℂ => zetaMulSubOne (1 + c * (s - 1))) s₀ :=
      (differentiable_zetaMulSubOne.comp (by fun_prop)).analyticAt s₀
    have hden : AnalyticAt ℂ (fun s : ℂ => c * (s - 1)) s₀ := by fun_prop
    exact hnum.meromorphicAt.div hden.meromorphicAt
  refine hq.congr ?_
  have h1_compl : ({(1 : ℂ)}ᶜ : Set ℂ) ∈ 𝓝[≠] s₀ := by
    by_cases hs1 : s₀ = 1
    · subst hs1; exact self_mem_nhdsWithin
    · exact eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds hs1)
  filter_upwards [h1_compl] with s hs
  have hne : (1 : ℂ) + c * (s - 1) ≠ 1 := by
    intro h
    have hmul : c * (s - 1) = 0 := by linear_combination h
    exact sub_ne_zero.mpr hs ((mul_eq_zero.mp hmul).resolve_left hc)
  dsimp [q]
  rw [riemannZeta_eq_zetaMulSubOne_div hne]
  congr 1; ring

lemma meromorphicOn_riemannZeta (U : Set ℂ) : MeromorphicOn riemannZeta U := by
  have h := meromorphicOn_riemannZeta_affine (c := 1) one_ne_zero U
  simpa using h

/-- Exact 1-step residue identity on `{1 < s_B.re ∧ s_B.re < 1 + σ₁ / 2}` equating the vertical
`Re(w) = 0` integral `(1 / 2π) ∫ K(i t) * symZetaVerticalProd k s_B t dt` to
`shiftedMellinContinuation k K σ₁ s_B`. -/
theorem verticalMellin_eq_shiftedMellinContinuation (k : ℕ) {K : ℂ → ℂ} {σ₁ : ℝ}
    (hσ₁ : 0 < σ₁)
    (hK_holo : AnalyticOnNhd ℂ K {w : ℂ | w.re ∈ Set.Icc 0 σ₁})
    {s_B : ℂ} (hs_lo : 1 < s_B.re) (hs_hi : s_B.re < 1 + σ₁ / 2)
    (h0_int : Integrable (fun t : ℝ =>
      K (I * (t : ℂ)) *
        ∏ j ∈ symNonZeroIdx k,
          riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (t : ℂ)))))
    (h1_int : Integrable (fun t : ℝ =>
      K ((σ₁ : ℂ) + I * (t : ℂ)) *
        ∏ j ∈ symNonZeroIdx k,
          riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ₁ : ℂ) + I * (t : ℂ)))))
    (h_vert : ∃ C_v : ℝ, 0 < C_v ∧
      ∀ t : ℝ, 2 * (|s_B.im| + 1) ≤ |t| → ∀ σ ∈ Set.Icc 0 σ₁,
        ‖K ((σ : ℂ) + I * (t : ℂ)) *
            ∏ j ∈ symNonZeroIdx k,
              riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ : ℂ) + I * (t : ℂ)))‖ ≤
          C_v * ((1 + |t|) ^ (-(3 : ℝ) / 2))) :
    (1 / (2 * (Real.pi : ℂ))) *
        (∫ t : ℝ, K (I * (t : ℂ)) * symZetaVerticalProd k s_B t) =
      shiftedMellinContinuation k K σ₁ s_B := by
  have hpull :
      (∫ t : ℝ, K (I * (t : ℂ)) * symZetaVerticalProd k s_B t) =
        (∏ _j ∈ symZeroIdx k, riemannZeta s_B) *
          (∫ t : ℝ, K (I * (t : ℂ)) *
            ∏ j ∈ symNonZeroIdx k,
              riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (t : ℂ)))) := by
    have hcongr : (fun t : ℝ => K (I * (t : ℂ)) * symZetaVerticalProd k s_B t) =
        fun t : ℝ => (∏ _j ∈ symZeroIdx k, riemannZeta s_B) *
          (K (I * (t : ℂ)) *
            ∏ j ∈ symNonZeroIdx k,
              riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (t : ℂ)))) := by
      funext t; rw [symZetaVerticalProd_eq_zero_mul_nonZero]; ring
    rw [hcongr, integral_const_mul]
  rw [hpull]
  unfold shiftedMellinContinuation
  rw [show (1 / (2 * (Real.pi : ℂ))) *
      ((∏ _j ∈ symZeroIdx k, riemannZeta s_B) *
        (∫ t : ℝ, K (I * (t : ℂ)) *
          ∏ j ∈ symNonZeroIdx k,
            riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (t : ℂ))))) =
      (∏ _j ∈ symZeroIdx k, riemannZeta s_B) *
        ((1 / (2 * (Real.pi : ℂ))) *
          (∫ t : ℝ, K (I * (t : ℂ)) *
            ∏ j ∈ symNonZeroIdx k,
              riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (t : ℂ))))) by ring]
  congr 1
  -- Set up poles w_j = (s_B - 1) / m_j and residues ρ_j for j ∈ symPosIdx k
  let w_pole : Fin (k + 1) → ℂ := fun j => (s_B - 1) / ((symShiftCoeff k j : ℝ) : ℂ)
  let H_loc : Fin (k + 1) → ℂ → ℂ := fun j w =>
    (-(1 / ((symShiftCoeff k j : ℝ) : ℂ))) * K w *
      zetaMulSubOne (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * w) *
      ∏ l ∈ (symNonZeroIdx k).erase j,
        riemannZeta (s_B - ((symShiftCoeff k l : ℝ) : ℂ) * w)
  let ρ : Fin (k + 1) → ℂ := fun j => H_loc j (w_pole j)
  have hw_pole_re : ∀ j ∈ symPosIdx k,
      0 < (w_pole j).re ∧ (w_pole j).re < σ₁ := by
    intro j hj
    have hm1 : (1 : ℝ) ≤ symShiftCoeff k j := one_le_symShiftCoeff_of_pos hj
    have hm_pos : 0 < symShiftCoeff k j := lt_of_lt_of_le zero_lt_one hm1
    have hre : (w_pole j).re = (s_B.re - 1) / symShiftCoeff k j := by
      dsimp [w_pole]
      rw [div_eq_mul_inv, ← ofReal_inv, mul_comm, mul_re, ofReal_re, ofReal_im,
        zero_mul, sub_zero, sub_re, one_re, div_eq_mul_inv, mul_comm]
    rw [hre]
    refine ⟨div_pos (by linarith) hm_pos, ?_⟩
    calc (s_B.re - 1) / symShiftCoeff k j
        ≤ (s_B.re - 1) / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one hm1
      _ = s_B.re - 1 := div_one _
      _ < σ₁ / 2 := by linarith
      _ < σ₁ := by linarith
  have hw_pole_im : ∀ j ∈ symPosIdx k, |(w_pole j).im| ≤ |s_B.im| := by
    intro j hj
    have hm1 : (1 : ℝ) ≤ symShiftCoeff k j := one_le_symShiftCoeff_of_pos hj
    have hm_pos : 0 < symShiftCoeff k j := lt_of_lt_of_le zero_lt_one hm1
    have him : (w_pole j).im = s_B.im / symShiftCoeff k j := by
      dsimp [w_pole]
      rw [div_eq_mul_inv, ← ofReal_inv, mul_comm, mul_im, ofReal_re, ofReal_im,
        zero_mul, add_zero, sub_im, one_im, sub_zero, div_eq_mul_inv, mul_comm]
    rw [him, abs_div, abs_of_pos hm_pos]
    exact div_le_self (abs_nonneg _) hm1
  have hw_pole_inj : ∀ {j₁ j₂ : Fin (k + 1)},
      j₁ ∈ symNonZeroIdx k → j₂ ∈ symNonZeroIdx k → w_pole j₁ = w_pole j₂ → j₁ = j₂ := by
    intro j₁ j₂ hj₁ hj₂ hEq
    have hm1 : ((symShiftCoeff k j₁ : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Finset.mem_filter.mp hj₁).2
    have hm2 : ((symShiftCoeff k j₂ : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Finset.mem_filter.mp hj₂).2
    have hs1 : s_B - 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    dsimp [w_pole] at hEq
    have hcross : (s_B - 1) * ((symShiftCoeff k j₂ : ℝ) : ℂ) =
        (s_B - 1) * ((symShiftCoeff k j₁ : ℝ) : ℂ) :=
      (div_eq_div_iff hm1 hm2).mp hEq
    have hmEq : symShiftCoeff k j₁ = symShiftCoeff k j₂ :=
      ofReal_inj.mp (mul_left_cancel₀ hs1 hcross).symm
    exact symShiftCoeff_inj k hmEq
  have hρ_eq : ∀ j ∈ symPosIdx k,
      -ρ j = (1 / ((symShiftCoeff k j : ℝ) : ℂ)) *
        K ((s_B - 1) / ((symShiftCoeff k j : ℝ) : ℂ)) *
        ∏ l ∈ (symNonZeroIdx k).erase j,
          riemannZeta
            (1 + ((1 - symShiftCoeff k l / symShiftCoeff k j : ℝ) : ℂ) * (s_B - 1)) := by
    intro j hj
    have hm_ne : ((symShiftCoeff k j : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr ((Finset.mem_filter.mp hj).2).ne'
    dsimp [ρ, H_loc, w_pole]
    have harg_j : s_B - ((symShiftCoeff k j : ℝ) : ℂ) *
        ((s_B - 1) / ((symShiftCoeff k j : ℝ) : ℂ)) = 1 := by
      field_simp [hm_ne]; ring
    rw [harg_j, zetaMulSubOne_one, mul_one]
    have hprod_eq :
        (∏ l ∈ (symNonZeroIdx k).erase j,
          riemannZeta (s_B - ((symShiftCoeff k l : ℝ) : ℂ) *
            ((s_B - 1) / ((symShiftCoeff k j : ℝ) : ℂ)))) =
        ∏ l ∈ (symNonZeroIdx k).erase j,
          riemannZeta
            (1 + ((1 - symShiftCoeff k l / symShiftCoeff k j : ℝ) : ℂ) * (s_B - 1)) := by
      refine Finset.prod_congr rfl (fun l _ => ?_)
      congr 1; push_cast; field_simp [hm_ne]; ring
    rw [hprod_eq]; ring
  let g_raw : ℂ → ℂ := fun w =>
    K w * (∏ l ∈ symNonZeroIdx k, riemannZeta (s_B - ((symShiftCoeff k l : ℝ) : ℂ) * w)) -
      ∑ j ∈ symPosIdx k, ρ j * principalDipole (w_pole j) σ₁ w
  classical
  let g_reg : ℂ → ℂ := fun w =>
    if h : ∃ j ∈ symPosIdx k, w = w_pole j then
      let j₀ := Classical.choose h
      dslope (H_loc j₀) (w_pole j₀) w +
        ρ j₀ * (w - (w_pole j₀ - ((σ₁ : ℂ) + 1)))⁻¹ -
        ∑ l ∈ (symPosIdx k).erase j₀, ρ l * principalDipole (w_pole l) σ₁ w
    else g_raw w
  have hg_reg_eq_raw : ∀ w : ℂ, (∀ j ∈ symPosIdx k, w ≠ w_pole j) → g_reg w = g_raw w := by
    intro w hw
    have hnot : ¬ (∃ j ∈ symPosIdx k, w = w_pole j) := by
      rintro ⟨j, hj, hEq⟩; exact hw j hj hEq
    dsimp [g_reg]; rw [dite_eq_right hnot]
  have hraw_eq_dslope : ∀ j₀ ∈ symPosIdx k, ∀ w : ℂ, w ≠ w_pole j₀ →
      g_raw w =
        dslope (H_loc j₀) (w_pole j₀) w +
          ρ j₀ * (w - (w_pole j₀ - ((σ₁ : ℂ) + 1)))⁻¹ -
          ∑ l ∈ (symPosIdx k).erase j₀, ρ l * principalDipole (w_pole l) σ₁ w := by
    intro j₀ hj₀ w hw_ne
    have hj₀_nz : j₀ ∈ symNonZeroIdx k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, ((Finset.mem_filter.mp hj₀).2).ne'⟩
    have hm_ne : ((symShiftCoeff k j₀ : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr ((Finset.mem_filter.mp hj₀).2).ne'
    have harg_ne1 : s_B - ((symShiftCoeff k j₀ : ℝ) : ℂ) * w ≠ 1 := by
      intro h
      apply hw_ne
      dsimp [w_pole]
      field_simp [hm_ne]
      linear_combination -h
    have hprod_split :
        (∏ l ∈ symNonZeroIdx k, riemannZeta (s_B - ((symShiftCoeff k l : ℝ) : ℂ) * w)) =
          riemannZeta (s_B - ((symShiftCoeff k j₀ : ℝ) : ℂ) * w) *
            ∏ l ∈ (symNonZeroIdx k).erase j₀,
              riemannZeta (s_B - ((symShiftCoeff k l : ℝ) : ℂ) * w) :=
      (Finset.mul_prod_erase (symNonZeroIdx k) _ hj₀_nz).symm
    have hzeta_j₀ :
        riemannZeta (s_B - ((symShiftCoeff k j₀ : ℝ) : ℂ) * w) =
          (-(1 / ((symShiftCoeff k j₀ : ℝ) : ℂ))) *
            zetaMulSubOne (s_B - ((symShiftCoeff k j₀ : ℝ) : ℂ) * w) / (w - w_pole j₀) := by
      rw [riemannZeta_eq_zetaMulSubOne_div harg_ne1]
      dsimp [w_pole]
      have hw_sub : w - (s_B - 1) / ((symShiftCoeff k j₀ : ℝ) : ℂ) ≠ 0 :=
        sub_ne_zero.mpr hw_ne
      have hden_eq : s_B - ((symShiftCoeff k j₀ : ℝ) : ℂ) * w - 1 =
          -((symShiftCoeff k j₀ : ℝ) : ℂ) *
            (w - (s_B - 1) / ((symShiftCoeff k j₀ : ℝ) : ℂ)) := by
        field_simp [hm_ne]; ring
      rw [hden_eq]
      field_simp [hm_ne, hw_sub]
    have hmain_term :
        K w * (∏ l ∈ symNonZeroIdx k, riemannZeta (s_B - ((symShiftCoeff k l : ℝ) : ℂ) * w)) =
          H_loc j₀ w / (w - w_pole j₀) := by
      rw [hprod_split, hzeta_j₀]
      dsimp [H_loc]
      ring
    have hsum_split :
        (∑ j ∈ symPosIdx k, ρ j * principalDipole (w_pole j) σ₁ w) =
          ρ j₀ * principalDipole (w_pole j₀) σ₁ w +
            ∑ l ∈ (symPosIdx k).erase j₀, ρ l * principalDipole (w_pole l) σ₁ w :=
      (Finset.add_sum_erase (symPosIdx k) _ hj₀).symm
    have hdsl : dslope (H_loc j₀) (w_pole j₀) w =
        (H_loc j₀ w - ρ j₀) / (w - w_pole j₀) := by
      rw [dslope_of_ne (H_loc j₀) hw_ne, slope_def_field]
    dsimp [g_raw]
    rw [hmain_term, hsum_split, hdsl]
    unfold principalDipole
    have hw_sub : w - w_pole j₀ ≠ 0 := sub_ne_zero.mpr hw_ne
    field_simp [hw_sub]
    ring
  -- Check that g_reg agrees near each pole w_pole j₀ with the dslope formula
  have hg_reg_eq_dslope_near : ∀ j₀ ∈ symPosIdx k,
      g_reg =ᶠ[𝓝 (w_pole j₀)]
        fun w =>
          dslope (H_loc j₀) (w_pole j₀) w +
            ρ j₀ * (w - (w_pole j₀ - ((σ₁ : ℂ) + 1)))⁻¹ -
            ∑ l ∈ (symPosIdx k).erase j₀, ρ l * principalDipole (w_pole l) σ₁ w := by
    intro j₀ hj₀
    have hj₀_nz : j₀ ∈ symNonZeroIdx k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, ((Finset.mem_filter.mp hj₀).2).ne'⟩
    let S_other : Set ℂ := ↑(((symPosIdx k).erase j₀).image w_pole)
    have hS_closed : IsClosed S_other := Finset.finite_toSet _ |>.isClosed
    have hnot_mem : w_pole j₀ ∉ S_other := by
      simp only [S_other, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        Finset.mem_erase, not_exists, not_and]
      rintro l ⟨hne, hl⟩ hEq
      exact hne (hw_pole_inj
        (Finset.mem_filter.mpr ⟨Finset.mem_univ l, ((Finset.mem_filter.mp hl).2).ne'⟩)
        hj₀_nz hEq)
    filter_upwards [hS_closed.isOpen_compl.mem_nhds hnot_mem] with w hw
    by_cases hwj : w = w_pole j₀
    · subst hwj
      have hex : ∃ j ∈ symPosIdx k, w_pole j₀ = w_pole j := ⟨j₀, hj₀, rfl⟩
      dsimp [g_reg]
      rw [dite_eq_left hex]
      have hchoose_spec := Classical.choose_spec hex
      have hchoose_eq : Classical.choose hex = j₀ := by
        refine (hw_pole_inj hj₀_nz
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ((Finset.mem_filter.mp hchoose_spec.1).2).ne'⟩) hchoose_spec.2).symm
      rw [hchoose_eq]
    · have hforall : ∀ j ∈ symPosIdx k, w ≠ w_pole j := by
        intro j hj hEq
        by_cases hjj : j = j₀
        · subst hjj; exact hwj hEq
        · apply hw
          simp only [S_other, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_erase]
          exact ⟨j, ⟨hjj, hj⟩, hEq.symm⟩
      rw [hg_reg_eq_raw w hforall, hraw_eq_dslope j₀ hj₀ w hwj]
  -- Non-positive indices have poles strictly in {Re(w) < 0}, and compensating poles have Re < -1
  have hneg_pole_ne : ∀ {w : ℂ}, 0 ≤ w.re → ∀ l ∈ symNonZeroIdx k,
      l ∉ symPosIdx k → s_B - ((symShiftCoeff k l : ℝ) : ℂ) * w ≠ 1 := by
    intro w hw_re l hl_nz hl_not_pos hEq
    have hl_ne : symShiftCoeff k l ≠ 0 := (Finset.mem_filter.mp hl_nz).2
    have hl_neg : symShiftCoeff k l < 0 := by
      by_contra hge
      push Not at hge
      exact hl_not_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ l, lt_of_le_of_ne hge hl_ne.symm⟩)
    have hre := congrArg Complex.re hEq
    simp only [sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, one_re] at hre
    nlinarith
  have hcomp_pole_ne : ∀ {w : ℂ}, 0 ≤ w.re → ∀ j ∈ symPosIdx k,
      w - (w_pole j - ((σ₁ : ℂ) + 1)) ≠ 0 := by
    intro w hw_re j hj hEq
    have hre := congrArg Complex.re hEq
    simp only [sub_re, add_re, ofReal_re, one_re, zero_re] at hre
    have := (hw_pole_re j hj).2
    linarith
  -- Differentiability of g_reg on the closed strip {w | w.re ∈ Icc 0 σ₁}
  have hg_reg_diff : DifferentiableOn ℂ g_reg {w : ℂ | w.re ∈ Set.Icc 0 σ₁} := by
    intro w₀ hw₀
    have hw₀_lo : 0 ≤ w₀.re := hw₀.1
    let U_K : Set ℂ := {z : ℂ | AnalyticAt ℂ K z}
    have hUK_open : IsOpen U_K := isOpen_analyticAt ℂ K
    have hw₀_UK : w₀ ∈ U_K := hK_holo w₀ hw₀
    have hK_an_UK : ∀ z ∈ U_K, AnalyticAt ℂ K z := fun _ hz => hz
    by_cases hex : ∃ j₀ ∈ symPosIdx k, w₀ = w_pole j₀
    · rcases hex with ⟨j₀, hj₀, rfl⟩
      have hj₀_nz : j₀ ∈ symNonZeroIdx k :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, ((Finset.mem_filter.mp hj₀).2).ne'⟩
      let S_bad : Set ℂ :=
        ↑(((symNonZeroIdx k).erase j₀).image w_pole) ∪
          ↑((symPosIdx k).image (fun j => w_pole j - ((σ₁ : ℂ) + 1))) ∪
          {w : ℂ | w.re ≤ -(1 : ℝ) / 2}
      have hS_bad_closed : IsClosed S_bad :=
        ((Finset.finite_toSet _ |>.isClosed.union (Finset.finite_toSet _ |>.isClosed)).union
          (isClosed_le Complex.continuous_re continuous_const))
      have hw_not_bad : w_pole j₀ ∉ S_bad := by
        rintro ((h1 | h2) | h3)
        · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_erase] at h1
          rcases h1 with ⟨l, ⟨hl_ne, hl_nz⟩, hEq⟩
          exact hl_ne (hw_pole_inj hl_nz hj₀_nz hEq)
        · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at h2
          rcases h2 with ⟨j, hj, hEq⟩
          have hre := congrArg Complex.re hEq
          simp only [sub_re, add_re, ofReal_re, one_re] at hre
          have := (hw_pole_re j hj).2
          linarith [(hw_pole_re j₀ hj₀).1]
        · change (w_pole j₀).re ≤ -(1 : ℝ) / 2 at h3
          linarith [(hw_pole_re j₀ hj₀).1]
      let V : Set ℂ := U_K ∩ S_badᶜ
      have hV_open : IsOpen V := hUK_open.inter hS_bad_closed.isOpen_compl
      have hw_mem_V : w_pole j₀ ∈ V := ⟨hw₀_UK, hw_not_bad⟩
      have hH_diff_V : DifferentiableOn ℂ (H_loc j₀) V := by
        intro z hz
        refine DifferentiableAt.differentiableWithinAt ?_
        dsimp [H_loc]
        refine (((differentiableAt_const _).mul (hK_an_UK z hz.1).differentiableAt).mul
          ((differentiable_zetaMulSubOne.comp (by fun_prop)).differentiableAt)).mul ?_
        refine DifferentiableAt.fun_finsetProd (fun l hl => ?_)
        have hl_ne_j₀ : l ≠ j₀ := (Finset.mem_erase.mp hl).1
        have hl_nz : l ∈ symNonZeroIdx k := (Finset.mem_erase.mp hl).2
        have harg_ne1 : s_B - ((symShiftCoeff k l : ℝ) : ℂ) * z ≠ 1 := by
          intro hEq
          have hm_ne : ((symShiftCoeff k l : ℝ) : ℂ) ≠ 0 :=
            ofReal_ne_zero.mpr (Finset.mem_filter.mp hl_nz).2
          have hz_eq : z = w_pole l := by
            dsimp [w_pole]; field_simp [hm_ne]; linear_combination -hEq
          apply hz.2
          left; left
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_erase]
          exact ⟨l, ⟨hl_ne_j₀, hl_nz⟩, hz_eq.symm⟩
        exact (differentiableAt_riemannZeta harg_ne1).comp z (by fun_prop)
      have hdsl_at : DifferentiableAt ℂ (dslope (H_loc j₀) (w_pole j₀)) (w_pole j₀) :=
        ((differentiableOn_dslope (hV_open.mem_nhds hw_mem_V)).mpr hH_diff_V).differentiableAt
          (hV_open.mem_nhds hw_mem_V)
      have hcomp_at : DifferentiableAt ℂ
          (fun w => ρ j₀ * (w - (w_pole j₀ - ((σ₁ : ℂ) + 1)))⁻¹) (w_pole j₀) := by
        have hne := hcomp_pole_ne hw₀_lo j₀ hj₀
        exact (differentiableAt_const _).mul ((by fun_prop : DifferentiableAt ℂ
          (fun w => w - (w_pole j₀ - ((σ₁ : ℂ) + 1))) (w_pole j₀)).inv hne)
      have hrest_at : DifferentiableAt ℂ
          (fun w => ∑ l ∈ (symPosIdx k).erase j₀, ρ l * principalDipole (w_pole l) σ₁ w)
          (w_pole j₀) := by
        refine DifferentiableAt.fun_sum (fun l hl => (differentiableAt_const _).mul ?_)
        have hl_ne : l ≠ j₀ := (Finset.mem_erase.mp hl).1
        have hl_pos : l ∈ symPosIdx k := (Finset.mem_erase.mp hl).2
        have hne1 : w_pole j₀ - w_pole l ≠ 0 := by
          intro h
          exact hl_ne (hw_pole_inj
            (Finset.mem_filter.mpr ⟨Finset.mem_univ l, ((Finset.mem_filter.mp hl_pos).2).ne'⟩)
            hj₀_nz (sub_eq_zero.mp h).symm)
        have hne2 := hcomp_pole_ne hw₀_lo l hl_pos
        unfold principalDipole
        exact ((by fun_prop : DifferentiableAt ℂ (fun w => w - w_pole l) (w_pole j₀)).inv hne1).sub
          ((by fun_prop : DifferentiableAt ℂ
            (fun w => w - (w_pole l - ((σ₁ : ℂ) + 1))) (w_pole j₀)).inv hne2)
      exact (((hdsl_at.add hcomp_at).sub hrest_at).congr_of_eventuallyEq
        (hg_reg_eq_dslope_near j₀ hj₀)).differentiableWithinAt
    · have hforall_ne : ∀ j ∈ symPosIdx k, w₀ ≠ w_pole j := by
        intro j hj hEq; exact hex ⟨j, hj, hEq⟩
      let S_poles : Set ℂ := ↑((symPosIdx k).image w_pole)
      have hSp_closed : IsClosed S_poles := Finset.finite_toSet _ |>.isClosed
      have hw₀_not_Sp : w₀ ∉ S_poles := by
        simp only [S_poles, Finset.coe_image, Set.mem_image, Finset.mem_coe, not_exists, not_and]
        intro j hj hEq; exact hforall_ne j hj hEq.symm
      have heq_nhds : g_reg =ᶠ[𝓝 w₀] g_raw := by
        filter_upwards [hSp_closed.isOpen_compl.mem_nhds hw₀_not_Sp] with w hw
        refine hg_reg_eq_raw w (fun j hj hEq => hw ?_)
        simp only [S_poles, Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨j, hj, hEq.symm⟩
      have hraw_at : DifferentiableAt ℂ g_raw w₀ := by
        dsimp [g_raw]
        refine ((hK_an_UK w₀ hw₀_UK).differentiableAt.mul ?_).sub ?_
        · refine DifferentiableAt.fun_finsetProd (fun l hl => ?_)
          have harg_ne1 : s_B - ((symShiftCoeff k l : ℝ) : ℂ) * w₀ ≠ 1 := by
            by_cases hpos : l ∈ symPosIdx k
            · intro hEq
              have hm_ne : ((symShiftCoeff k l : ℝ) : ℂ) ≠ 0 :=
                ofReal_ne_zero.mpr ((Finset.mem_filter.mp hpos).2).ne'
              apply hforall_ne l hpos
              dsimp [w_pole]; field_simp [hm_ne]; linear_combination -hEq
            · exact hneg_pole_ne hw₀_lo l hl hpos
          exact (differentiableAt_riemannZeta harg_ne1).comp w₀ (by fun_prop)
        · refine DifferentiableAt.fun_sum (fun j hj => (differentiableAt_const _).mul ?_)
          have hne1 : w₀ - w_pole j ≠ 0 := sub_ne_zero.mpr (hforall_ne j hj)
          have hne2 := hcomp_pole_ne hw₀_lo j hj
          unfold principalDipole
          exact ((by fun_prop : DifferentiableAt ℂ (fun w => w - w_pole j) w₀).inv hne1).sub
            ((by fun_prop : DifferentiableAt ℂ
              (fun w => w - (w_pole j - ((σ₁ : ℂ) + 1))) w₀).inv hne2)
      exact (hraw_at.congr_of_eventuallyEq heq_nhds).differentiableWithinAt
  -- Pointwise agreement on Re(w) = 0 and Re(w) = σ₁
  have hline0_eq : ∀ t : ℝ, g_reg (I * (t : ℂ)) = g_raw (I * (t : ℂ)) := by
    intro t
    refine hg_reg_eq_raw _ (fun j hj hEq => ?_)
    have hre := congrArg Complex.re hEq
    simp only [mul_re, I_re, zero_mul, I_im, one_mul, ofReal_im, sub_self] at hre
    linarith [(hw_pole_re j hj).1]
  have hline1_eq : ∀ t : ℝ, g_reg ((σ₁ : ℂ) + I * (t : ℂ)) =
      g_raw ((σ₁ : ℂ) + I * (t : ℂ)) := by
    intro t
    refine hg_reg_eq_raw _ (fun j hj hEq => ?_)
    have hre := congrArg Complex.re hEq
    simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, one_mul, ofReal_im,
      sub_self, add_zero] at hre
    linarith [(hw_pole_re j hj).2]
  have hdip0 : ∀ j ∈ symPosIdx k,
      Integrable (fun t : ℝ => ρ j * principalDipole (w_pole j) σ₁ (I * (t : ℂ))) ∧
        (∫ t : ℝ, ρ j * principalDipole (w_pole j) σ₁ (I * (t : ℂ))) =
          ρ j * (-(2 * (Real.pi : ℂ))) := by
    intro j hj
    obtain ⟨hi, hv⟩ := integrable_and_integral_principalDipole_zero
      (σ₁ := σ₁) (hw_pole_re j hj).1 (hw_pole_re j hj).2
    exact ⟨hi.const_mul (ρ j), by rw [integral_const_mul, hv]⟩
  have hdip1 : ∀ j ∈ symPosIdx k,
      Integrable (fun t : ℝ =>
        ρ j * principalDipole (w_pole j) σ₁ ((σ₁ : ℂ) + I * (t : ℂ))) ∧
        (∫ t : ℝ, ρ j * principalDipole (w_pole j) σ₁ ((σ₁ : ℂ) + I * (t : ℂ))) = 0 := by
    intro j hj
    obtain ⟨hi, hv⟩ := integrable_and_integral_principalDipole_shift
      (σ₁ := σ₁) (hw_pole_re j hj).1 (hw_pole_re j hj).2
    exact ⟨hi.const_mul (ρ j), by rw [integral_const_mul, hv, mul_zero]⟩
  have hg0_int : Integrable (fun t : ℝ => g_reg (I * (t : ℂ))) := by
    simp_rw [hline0_eq]
    exact h0_int.sub (integrable_finsetSum _ (fun j hj => (hdip0 j hj).1))
  have hg1_int : Integrable (fun t : ℝ => g_reg ((σ₁ : ℂ) + I * (t : ℂ))) := by
    simp_rw [hline1_eq]
    exact h1_int.sub (integrable_finsetSum _ (fun j hj => (hdip1 j hj).1))
  -- Vertical end bound M(t) → 0 on {0 ≤ σ ≤ σ₁}
  obtain ⟨C_v, hCv_pos, hCv⟩ := h_vert
  let T₀ : ℝ := 2 * (|s_B.im| + 1)
  have hT₀_pos : 2 ≤ T₀ := by dsimp [T₀]; linarith [abs_nonneg s_B.im]
  let K_box : Set ℂ :=
    {w : ℂ | w.re ∈ Set.Icc 0 σ₁ ∧ w.im ∈ Set.Icc (-T₀) T₀}
  have hK_compact : IsCompact K_box := by
    have heq : K_box = (Set.Icc 0 σ₁) ×ℂ (Set.Icc (-T₀) T₀) := rfl
    rw [heq]
    exact isCompact_Icc.reProdIm isCompact_Icc
  have hg_cont_box : ContinuousOn (fun w => ‖g_reg w‖) K_box :=
    (hg_reg_diff.mono (fun _ hw => hw.1)).continuousOn.norm
  obtain ⟨w_max, _, hw_max⟩ :=
    hK_compact.exists_isMaxOn ⟨(0 : ℂ), ⟨⟨le_refl 0, hσ₁.le⟩, ⟨by simp; linarith, by simp; linarith⟩⟩⟩
      hg_cont_box
  let B_box : ℝ := ‖g_reg w_max‖ + 1
  let C_dip : ℝ := ∑ j ∈ symPosIdx k, ‖ρ j‖ * (4 * (σ₁ + 1))
  let M : ℝ → ℝ := fun t =>
    if |t| < T₀ then B_box
    else C_v * ((1 + |t|) ^ (-(3 : ℝ) / 2)) + C_dip / (t ^ 2)
  have hM_bnd : ∀ t σ : ℝ, σ ∈ Set.Icc 0 σ₁ →
      ‖g_reg ((σ : ℂ) + I * (t : ℂ))‖ ≤ M t := by
    intro t σ hσ
    dsimp [M]
    by_cases ht : |t| < T₀
    · rw [ite_eq_left ht]
      have hmem : ((σ : ℂ) + I * (t : ℂ)) ∈ K_box := by
        refine ⟨by simpa using hσ, ?_⟩
        have := abs_le.mp ht.le
        simpa using this
      have hle : ‖g_reg ((σ : ℂ) + I * (t : ℂ))‖ ≤ ‖g_reg w_max‖ := hw_max hmem
      dsimp [B_box]; linarith
    · rw [ite_eq_right ht]
      push Not at ht
      have hne_pole : ∀ j ∈ symPosIdx k, ((σ : ℂ) + I * (t : ℂ)) ≠ w_pole j := by
        intro j hj hEq
        have him := congrArg Complex.im hEq
        simp at him
        have := hw_pole_im j hj
        have h1 : |t| ≤ |s_B.im| := by rwa [him]
        dsimp [T₀] at ht; linarith
      rw [hg_reg_eq_raw _ hne_pole]
      dsimp [g_raw]
      refine (norm_sub_le _ _).trans (add_le_add (hCv t ht σ hσ) ?_)
      have ht_pos : 0 < |t| := lt_of_lt_of_le (by linarith) ht
      have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero (abs_pos.mp ht_pos)
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj => ?_))
      rw [norm_mul]
      have him_j := hw_pole_im j hj
      have ht_ge : |(w_pole j).im| + 1 ≤ |t| := by dsimp [T₀] at ht; linarith
      have hhalf : |t| / 2 ≤ |t| - |(w_pole j).im| := by dsimp [T₀] at ht; linarith
      have hdip_le := norm_principalDipole_strip_le (w_pole j) hσ₁.le (σ := σ) ht_ge
      have hsq_ge : (t ^ 2) / 4 ≤ (|t| - |(w_pole j).im|) ^ 2 := by
        have habs2 : |t| ^ 2 = t ^ 2 := sq_abs t
        nlinarith [hhalf, ht_pos]
      have hinv_le : (σ₁ + 1) / ((|t| - |(w_pole j).im|) ^ 2) ≤
          (4 * (σ₁ + 1)) * ((t ^ 2)⁻¹) := by
        calc (σ₁ + 1) / ((|t| - |(w_pole j).im|) ^ 2)
            ≤ (σ₁ + 1) / ((t ^ 2) / 4) :=
              div_le_div_of_nonneg_left (by linarith) (by positivity) hsq_ge
          _ = (4 * (σ₁ + 1)) * ((t ^ 2)⁻¹) := by field_simp [ht2_pos.ne']
      exact mul_assoc (‖ρ j‖) (4 * (σ₁ + 1)) ((t ^ 2)⁻¹) ▸
        mul_le_mul_of_nonneg_left (hdip_le.trans hinv_le) (norm_nonneg _)
  have hM_tail_zero :
      Tendsto (fun u : ℝ => C_v * ((1 + u) ^ (-(3 : ℝ) / 2)) + C_dip / (u ^ 2))
        atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => (1 + u) ^ (-(3 : ℝ) / 2)) atTop (𝓝 0) := by
      have h0 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
        ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_id)
      exact h0.congr (fun u => by dsimp [Function.comp]; ring_nf)
    have h2 : Tendsto (fun u : ℝ => (u ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
    have hsum := (h1.const_mul C_v).add (h2.const_mul C_dip)
    simpa [div_eq_mul_inv] using hsum
  have hM_pos : Tendsto M atTop (𝓝 0) := by
    refine (hM_tail_zero.comp tendsto_abs_atTop_atTop).congr' ?_
    filter_upwards [ eventually_ge_atTop T₀ ] with t ht
    have habs : T₀ ≤ |t| := ht.trans (le_abs_self t)
    dsimp [M, Function.comp]
    rw [ite_eq_right (not_lt.mpr habs), sq_abs]
  have hM_neg : Tendsto M atBot (𝓝 0) := by
    refine (hM_tail_zero.comp tendsto_abs_atBot_atTop).congr' ?_
    filter_upwards [ eventually_le_atBot (-T₀) ] with t ht
    have habs : T₀ ≤ |t| := (by linarith : T₀ ≤ -t).trans (neg_le_abs t)
    dsimp [M, Function.comp]
    rw [ite_eq_right (not_lt.mpr habs), sq_abs]
  have hshift := vertical_contour_shift g_reg hσ₁.le hg_reg_diff hg0_int hg1_int
    M hM_bnd hM_pos hM_neg
  -- Evaluate both line integrals of g_reg
  have hint0_eval :
      (∫ t : ℝ, g_reg (I * (t : ℂ))) =
        (∫ t : ℝ, K (I * (t : ℂ)) *
          ∏ j ∈ symNonZeroIdx k,
            riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (t : ℂ)))) -
          ∑ j ∈ symPosIdx k, ρ j * (-(2 * (Real.pi : ℂ))) := by
    simp_rw [hline0_eq]
    dsimp [g_raw]
    rw [integral_sub h0_int (integrable_finsetSum _ (fun j hj => (hdip0 j hj).1)),
      integral_finsetSum _ (fun j hj => (hdip0 j hj).1)]
    congr 1
    exact Finset.sum_congr rfl (fun j hj => (hdip0 j hj).2)
  have hint1_eval :
      (∫ t : ℝ, g_reg ((σ₁ : ℂ) + I * (t : ℂ))) =
        ∫ t : ℝ, K ((σ₁ : ℂ) + I * (t : ℂ)) *
          ∏ j ∈ symNonZeroIdx k,
            riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ₁ : ℂ) + I * (t : ℂ))) := by
    simp_rw [hline1_eq]
    dsimp [g_raw]
    rw [integral_sub h1_int (integrable_finsetSum _ (fun j hj => (hdip1 j hj).1)),
      integral_finsetSum _ (fun j hj => (hdip1 j hj).1)]
    have hzero : (∑ j ∈ symPosIdx k,
        ∫ t : ℝ, ρ j * principalDipole (w_pole j) σ₁ ((σ₁ : ℂ) + I * (t : ℂ))) = 0 :=
      Finset.sum_eq_zero (fun j hj => (hdip1 j hj).2)
    rw [hzero, sub_zero]
  rw [hint0_eval, hint1_eval] at hshift
  have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hsum_res :
      (1 / (2 * (Real.pi : ℂ))) *
          (∑ j ∈ symPosIdx k, ρ j * (-(2 * (Real.pi : ℂ)))) =
        ∑ j ∈ symPosIdx k, (-ρ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    field_simp [hpi_ne]
  have hsum_target :
      (∑ j ∈ symPosIdx k, (-ρ j)) =
        ∑ j ∈ symPosIdx k,
          ((1 / ((symShiftCoeff k j : ℝ) : ℂ)) *
            K ((s_B - 1) / ((symShiftCoeff k j : ℝ) : ℂ)) *
            ∏ l ∈ (symNonZeroIdx k).erase j,
              riemannZeta
                (1 + ((1 - symShiftCoeff k l / symShiftCoeff k j : ℝ) : ℂ) * (s_B - 1))) :=
    Finset.sum_congr rfl hρ_eq
  rw [← hsum_target, ← hsum_res]
  linear_combination (1 / (2 * (Real.pi : ℂ))) * hshift
/-- **Master Contour-Shift Meromorphic Gluing Theorem**:
Given an `LSeries` `F_right` analytic on `{1 < Re(s)}` that equals `(1 / 2π) ∫ K(i t) * symZetaVerticalProd k s t dt`
on `{1 < Re(s)}`, together with an overlap strip `W = {σ₀ < Re(s) < σ₂}` (`-1 ≤ σ₀ < 1 < σ₂ ≤ 1 + σ₁ / 2`,
`1 - σ₁ < σ₀`) where `shiftedMellinContinuation k K σ₁` has dominated shifted integral bounds,
`F s := if 1 < s.re then F_right s else shiftedMellinContinuation k K σ₁ s` extends `F_right`
meromorphically to `{σ₀ < Re(s)}`. -/
theorem exists_meromorphicContinuation_of_verticalMellin (k : ℕ)
    {F_right : ℂ → ℂ} (hF_right : AnalyticOnNhd ℂ F_right {s : ℂ | 1 < s.re})
    {K : ℂ → ℂ} {σ₀ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (_hσ₀_ge : -1 ≤ σ₀) (_hσ₀_lt1 : σ₀ < 1)
    (hσ₂_gt1 : 1 < σ₂) (hσ₂_hi : σ₂ ≤ 1 + σ₁ / 2) (hσ₁_margin : 1 - σ₁ < σ₀)
    (hK_holo : AnalyticOnNhd ℂ K {w : ℂ | w.re ∈ Set.Icc 0 σ₁})
    (hK_comp_mero : ∀ m : ℝ, 1 ≤ m →
      MeromorphicOn (fun s : ℂ => K ((s - 1) / (m : ℂ))) {s : ℂ | σ₀ < s.re ∧ s.re < σ₂})
    (hF_eq_int : ∀ s_B : ℂ, 1 < s_B.re →
      F_right s_B = (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ, K (I * (t : ℂ)) * symZetaVerticalProd k s_B t)
    (h0_int : ∀ s_B : ℂ, 1 < s_B.re → s_B.re < σ₂ →
      Integrable (fun t : ℝ =>
        K (I * (t : ℂ)) *
          ∏ j ∈ symNonZeroIdx k,
            riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (t : ℂ)))))
    (h_vert : ∀ s_B : ℂ, 1 < s_B.re → s_B.re < σ₂ →
      ∃ C_v : ℝ, 0 < C_v ∧
        ∀ t : ℝ, 2 * (|s_B.im| + 1) ≤ |t| → ∀ σ ∈ Set.Icc 0 σ₁,
          ‖K ((σ : ℂ) + I * (t : ℂ)) *
              ∏ j ∈ symNonZeroIdx k,
                riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ : ℂ) + I * (t : ℂ)))‖ ≤
            C_v * ((1 + |t|) ^ (-(3 : ℝ) / 2)))
    (h_shift_dom : ∀ s₀ : ℂ, σ₀ < s₀.re → s₀.re < σ₂ →
      ∃ (r C_s : ℝ), 0 < r ∧ 0 < C_s ∧
        Metric.closedBall s₀ r ⊆ {s : ℂ | σ₀ < s.re ∧ s.re < σ₂} ∧
        ∀ z ∈ Metric.closedBall s₀ r, ∀ t : ℝ,
          ‖K ((σ₁ : ℂ) + I * (t : ℂ)) *
              ∏ j ∈ symNonZeroIdx k,
                riemannZeta (z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ₁ : ℂ) + I * (t : ℂ)))‖ ≤
            C_s * ((1 + |t|) ^ (-(3 : ℝ) / 2))) :
    ∃ F : ℂ → ℂ,
      MeromorphicOn F {s : ℂ | σ₀ < s.re} ∧
      (∀ s_B : ℂ, 1 < s_B.re → F s_B = F_right s_B) := by
  let W : Set ℂ := {s : ℂ | σ₀ < s.re ∧ s.re < σ₂}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  -- No shifted-line factor ever hits 1 on W
  have hshift_ne1 : ∀ z ∈ W, ∀ j ∈ symNonZeroIdx k, ∀ t : ℝ,
      z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ₁ : ℂ) + I * (t : ℂ)) ≠ 1 := by
    intro z hz j hj t hEq
    have hre := congrArg Complex.re hEq
    simp only [sub_re, mul_re, ofReal_re, add_re, ofReal_im, I_re, I_im,
      zero_mul, one_mul, add_zero, sub_zero, one_re] at hre
    have hm1 : (1 : ℝ) ≤ |symShiftCoeff k j| := one_le_abs_symShiftCoeff hj
    by_cases hpos : 0 < symShiftCoeff k j
    · rw [abs_of_pos hpos] at hm1
      have : symShiftCoeff k j * σ₁ ≥ σ₁ := by nlinarith
      linarith [hz.2]
    · have hneg : symShiftCoeff k j < 0 :=
        lt_of_le_of_ne (not_lt.mp hpos) (Finset.mem_filter.mp hj).2
      rw [abs_of_neg hneg] at hm1
      have : (-symShiftCoeff k j) * σ₁ ≥ σ₁ := by nlinarith
      linarith [hz.1]
  -- Holomorphy of the shifted integral on W via ParametricIntegral + Cauchy derivative bound
  let J_shift : ℂ → ℂ := fun s_B =>
    ∫ t : ℝ, K ((σ₁ : ℂ) + I * (t : ℂ)) *
      ∏ j ∈ symNonZeroIdx k,
        riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ₁ : ℂ) + I * (t : ℂ)))
  have hJ_int : ∀ z ∈ W,
      Integrable (fun t : ℝ =>
        K ((σ₁ : ℂ) + I * (t : ℂ)) *
          ∏ j ∈ symNonZeroIdx k,
            riemannZeta (z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ₁ : ℂ) + I * (t : ℂ)))) := by
    intro z hz
    obtain ⟨r, C_s, hr_pos, _, _, hdom⟩ := h_shift_dom z hz.1 hz.2
    have hcont_t : Continuous (fun t : ℝ =>
        K ((σ₁ : ℂ) + I * (t : ℂ)) *
          ∏ j ∈ symNonZeroIdx k,
            riemannZeta (z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ₁ : ℂ) + I * (t : ℂ)))) := by
      refine Continuous.mul ?_ (continuous_finsetProd _ (fun j hj => ?_))
      · refine continuous_iff_continuousAt.mpr (fun t => ?_)
        have hmem : ((σ₁ : ℂ) + I * (t : ℂ)) ∈ {w : ℂ | w.re ∈ Set.Icc 0 σ₁} := by
          simp [hσ₁.le]
        exact ContinuousAt.comp (g := K) (f := fun u : ℝ => (σ₁ : ℂ) + I * (u : ℂ))
          (hK_holo _ hmem).continuousAt (by fun_prop : Continuous (fun u : ℝ =>
            (σ₁ : ℂ) + I * (u : ℂ))).continuousAt
      · refine continuous_iff_continuousAt.mpr (fun t => ?_)
        exact ContinuousAt.comp (g := riemannZeta)
          (f := fun u : ℝ => z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ₁ : ℂ) + I * (u : ℂ)))
          (differentiableAt_riemannZeta (hshift_ne1 z hz j hj t)).continuousAt
          (by fun_prop : Continuous (fun u : ℝ =>
            z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ₁ : ℂ) + I * (u : ℂ)))).continuousAt
    exact Integrable.mono' (integrable_one_add_abs_rpow_neg_three_halves.const_mul C_s)
      hcont_t.aestronglyMeasurable
      (Eventually.of_forall (fun t => hdom z (Metric.mem_closedBall_self hr_pos.le) t))
  have hJ_diff_W : DifferentiableOn ℂ J_shift W := by
    intro s₀ hs₀
    obtain ⟨r, C_s, hr_pos, hCs_pos, hball_sub, hdom⟩ := h_shift_dom s₀ hs₀.1 hs₀.2
    let Φ : ℂ → ℝ → ℂ := fun z t =>
      K ((σ₁ : ℂ) + I * (t : ℂ)) *
        ∏ j ∈ symNonZeroIdx k,
          riemannZeta (z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ₁ : ℂ) + I * (t : ℂ)))
    have hΦ_diff_z : ∀ t : ℝ, ∀ z ∈ W, DifferentiableAt ℂ (fun u => Φ u t) z := by
      intro t z hz
      dsimp [Φ]
      refine (differentiableAt_const _).mul (DifferentiableAt.fun_finsetProd (fun j hj => ?_))
      exact (differentiableAt_riemannZeta (hshift_ne1 z hz j hj t)).comp z (by fun_prop)
    let bound : ℝ → ℝ := fun t => ((2 * C_s) / r) * ((1 + |t|) ^ (-(3 : ℝ) / 2))
    have hbound_int : Integrable bound :=
      integrable_one_add_abs_rpow_neg_three_halves.const_mul ((2 * C_s) / r)
    have hr2_pos : 0 < r / 2 := by linarith
    have hderiv_bnd : ∀ z ∈ Metric.ball s₀ (r / 2), ∀ t : ℝ,
        ‖deriv (fun u => Φ u t) z‖ ≤ bound t := by
      intro z hz t
      have hsub_cb : Metric.closedBall z (r / 2) ⊆ Metric.closedBall s₀ r := by
        intro u hu
        rw [Metric.mem_closedBall] at hu ⊢
        rw [Metric.mem_ball] at hz
        calc dist u s₀ ≤ dist u z + dist z s₀ := dist_triangle u z s₀
          _ ≤ r / 2 + r / 2 := add_le_add hu hz.le
          _ = r := by ring
      have hdiff_cl : DiffContOnCl ℂ (fun u => Φ u t) (Metric.ball z (r / 2)) := by
        refine DifferentiableOn.diffContOnCl ?_
        rw [closure_ball z hr2_pos.ne']
        intro u hu
        exact (hΦ_diff_z t u (hball_sub (hsub_cb hu))).differentiableWithinAt
      have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr2_pos hdiff_cl
        (C := C_s * ((1 + |t|) ^ (-(3 : ℝ) / 2)))
        (fun u hu => hdom u (hsub_cb (Metric.sphere_subset_closedBall hu)) t)
      calc ‖deriv (fun u => Φ u t) z‖
          ≤ (C_s * ((1 + |t|) ^ (-(3 : ℝ) / 2))) / (r / 2) := hcauchy
        _ = bound t := by dsimp [bound]; field_simp [hr_pos.ne']
    have hF_meas : ∀ᶠ z in 𝓝 s₀, AEStronglyMeasurable (Φ z) volume := by
      filter_upwards [hW_open.mem_nhds hs₀] with z hz
      exact (hJ_int z hz).aestronglyMeasurable
    have hF_int : Integrable (Φ s₀) volume := hJ_int s₀ hs₀
    have hF'_meas : AEStronglyMeasurable (fun t => deriv (fun u => Φ u t) s₀) volume := by
      -- Express complex derivative along real offset n⁻¹ as limit of difference quotients
      let dq : ℕ → ℝ → ℂ := fun n t =>
        (((n : ℝ) + 1 : ℂ)) * (Φ (s₀ + (((n : ℝ) + 1 : ℂ))⁻¹) t - Φ s₀ t)
      have hdq_lim : ∀ t : ℝ, Tendsto (fun n : ℕ => dq n t) atTop
          (𝓝 (deriv (fun u => Φ u t) s₀)) := by
        intro t
        have hd := (hΦ_diff_z t s₀ hs₀).hasDerivAt
        have hinv0 : Tendsto (fun n : ℕ => (((n : ℝ) + 1 : ℂ))⁻¹) atTop (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hreal : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            exact ((Complex.continuous_ofReal.tendsto 0).comp hreal).congr
              (fun n => by simp)
          · refine Eventually.of_forall (fun n => inv_ne_zero ?_)
            exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) + 1).ne'
        have hslope := hd.tendsto_slope_zero.comp hinv0
        refine hslope.congr (fun n => ?_)
        simp [Function.comp, dq, smul_eq_mul]
      obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ n ≥ N₀, s₀ + (((n : ℝ) + 1 : ℂ))⁻¹ ∈ W := by
        have hreal : Tendsto (fun n : ℕ => s₀ + (((n : ℝ) + 1 : ℂ))⁻¹) atTop (𝓝 s₀) := by
          have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.add
            (((Complex.continuous_ofReal.tendsto 0).comp h0).congr (fun n => by simp))
        exact Filter.eventually_atTop.mp (hreal.eventually (hW_open.mem_nhds hs₀))
      exact aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun n t => dq (n + N₀) t)
        (fun n =>
          ((hJ_int _ (hN₀ (n + N₀) (Nat.le_add_left N₀ n))).sub hF_int).aestronglyMeasurable.const_mul _)
        (Eventually.of_forall (fun t =>
          (hdq_lim t).comp (tendsto_add_atTop_nat N₀)))
    have hball_nhds : Metric.ball s₀ (r / 2) ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ hr2_pos
    have hball_W : Metric.ball s₀ (r / 2) ⊆ W :=
      (Metric.ball_subset_ball (by linarith)).trans (Metric.ball_subset_closedBall.trans hball_sub)
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_nhds
      hF_meas hF_int hF'_meas
      (Eventually.of_forall (fun t z hz => hderiv_bnd z hz t))
      hbound_int
      (Eventually.of_forall (fun t z hz => (hΦ_diff_z t z (hball_W hz)).hasDerivAt))
    exact hderiv.2.differentiableAt.differentiableWithinAt
  have hJ_an_W : AnalyticOnNhd ℂ J_shift W :=
    hJ_diff_W.analyticOnNhd hW_open
  -- Meromorphy of shiftedMellinContinuation k K σ₁ on W
  have hcont_mero_W : MeromorphicOn (shiftedMellinContinuation k K σ₁) W := by
    intro s₀ hs₀
    unfold shiftedMellinContinuation
    have hmero_prod : ∀ {ι : Type} (S : Finset ι) (f : ι → ℂ → ℂ),
        (∀ i ∈ S, MeromorphicAt (f i) s₀) →
        MeromorphicAt (fun z : ℂ => ∏ i ∈ S, f i z) s₀ := by
      intro ι S f hf
      induction S using Finset.cons_induction with
      | empty =>
          have h1 : (fun _ : ℂ => (1 : ℂ)) = fun z : ℂ => ∏ i ∈ (∅ : Finset ι), f i z := by simp
          rw [← h1]; fun_prop
      | cons a s has ih =>
          simp_rw [Finset.prod_cons]
          exact (hf a (Finset.mem_cons_self a s)).mul
            (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)))
    have hmero_sum : ∀ {ι : Type} (S : Finset ι) (f : ι → ℂ → ℂ),
        (∀ i ∈ S, MeromorphicAt (f i) s₀) →
        MeromorphicAt (fun z : ℂ => ∑ i ∈ S, f i z) s₀ := by
      intro ι S f hf
      induction S using Finset.cons_induction with
      | empty =>
          have h0 : (fun _ : ℂ => (0 : ℂ)) = fun z : ℂ => ∑ i ∈ (∅ : Finset ι), f i z := by simp
          rw [← h0]; fun_prop
      | cons a s has ih =>
          simp_rw [Finset.sum_cons]
          exact (hf a (Finset.mem_cons_self a s)).add
            (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)))
    have hzero_prod : MeromorphicAt (fun s_B : ℂ => ∏ _j ∈ symZeroIdx k, riemannZeta s_B) s₀ :=
      hmero_prod (symZeroIdx k) (fun _ s_B => riemannZeta s_B)
        (fun _ _ => meromorphicOn_riemannZeta W s₀ hs₀)
    have hshift_term : MeromorphicAt (fun s_B : ℂ => (1 / (2 * (Real.pi : ℂ))) * J_shift s_B) s₀ :=
      (analyticAt_const.mul (hJ_an_W s₀ hs₀)).meromorphicAt
    have hres_sum : MeromorphicAt
        (fun s_B : ℂ =>
          ∑ j ∈ symPosIdx k,
            ((1 / ((symShiftCoeff k j : ℝ) : ℂ)) *
              K ((s_B - 1) / ((symShiftCoeff k j : ℝ) : ℂ)) *
              ∏ l ∈ (symNonZeroIdx k).erase j,
                riemannZeta
                  (1 + ((1 - symShiftCoeff k l / symShiftCoeff k j : ℝ) : ℂ) * (s_B - 1)))) s₀ := by
      have hterm : ∀ j ∈ symPosIdx k,
          MeromorphicAt
            (fun s_B : ℂ =>
              (1 / ((symShiftCoeff k j : ℝ) : ℂ)) *
                K ((s_B - 1) / ((symShiftCoeff k j : ℝ) : ℂ)) *
                ∏ l ∈ (symNonZeroIdx k).erase j,
                  riemannZeta
                    (1 + ((1 - symShiftCoeff k l / symShiftCoeff k j : ℝ) : ℂ) * (s_B - 1))) s₀ := by
        intro j hj
        have hm1 : (1 : ℝ) ≤ symShiftCoeff k j := one_le_symShiftCoeff_of_pos hj
        have hm_pos : 0 < symShiftCoeff k j := lt_of_lt_of_le zero_lt_one hm1
        have hKm : MeromorphicAt
            (fun s_B : ℂ => K ((s_B - 1) / ((symShiftCoeff k j : ℝ) : ℂ))) s₀ :=
          hK_comp_mero (symShiftCoeff k j) hm1 s₀ hs₀
        have hconst_m : MeromorphicAt
            (fun _ : ℂ => (1 / ((symShiftCoeff k j : ℝ) : ℂ))) s₀ := by fun_prop
        have hprod_m : MeromorphicAt
            (fun s_B : ℂ =>
              ∏ l ∈ (symNonZeroIdx k).erase j,
                riemannZeta
                  (1 + ((1 - symShiftCoeff k l / symShiftCoeff k j : ℝ) : ℂ) * (s_B - 1))) s₀ := by
          have hfac : ∀ l ∈ (symNonZeroIdx k).erase j,
              MeromorphicAt
                (fun s_B : ℂ =>
                  riemannZeta
                    (1 + ((1 - symShiftCoeff k l / symShiftCoeff k j : ℝ) : ℂ) * (s_B - 1))) s₀ := by
            intro l hl
            have hl_ne_j : l ≠ j := (Finset.mem_erase.mp hl).1
            have hc_ne : ((1 - symShiftCoeff k l / symShiftCoeff k j : ℝ) : ℂ) ≠ 0 := by
              refine ofReal_ne_zero.mpr (sub_ne_zero.mpr (fun hEq => hl_ne_j ?_))
              have hdiv : symShiftCoeff k l = symShiftCoeff k j := by
                field_simp [hm_pos.ne'] at hEq; linarith
              exact symShiftCoeff_inj k hdiv
            exact meromorphicOn_riemannZeta_affine hc_ne W s₀ hs₀
          exact hmero_prod ((symNonZeroIdx k).erase j) _ hfac
        exact (hconst_m.mul hKm).mul hprod_m
      exact hmero_sum (symPosIdx k) _ hterm
    exact hzero_prod.mul (hshift_term.add hres_sum)
  -- Glue F_right on {1 < s.re} with shiftedMellinContinuation k K σ₁ on W
  classical
  let F : ℂ → ℂ := fun s =>
    if 1 < s.re then F_right s else shiftedMellinContinuation k K σ₁ s
  have hagree_overlap : ∀ s ∈ W, 1 < s.re →
      F_right s = shiftedMellinContinuation k K σ₁ s := by
    intro s hsW hs1
    rw [hF_eq_int s hs1]
    exact verticalMellin_eq_shiftedMellinContinuation k hσ₁ hK_holo hs1
      (lt_of_lt_of_le hsW.2 hσ₂_hi)
      (h0_int s hs1 hsW.2) (hJ_int s hsW) (h_vert s hs1 hsW.2)
  refine ⟨F, ?_, fun s hs => ite_eq_left hs⟩
  intro s₀ hs₀
  by_cases hs1 : 1 < s₀.re
  · have hopen_R : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have heq_R : F =ᶠ[𝓝 s₀] F_right := by
      filter_upwards [hopen_R.mem_nhds hs1] with s hs
      exact ite_eq_left hs
    exact (hF_right s₀ hs1).meromorphicAt.congr (eventually_nhdsWithin_of_eventually_nhds heq_R.symm)
  · have hsW : s₀ ∈ W := ⟨hs₀, lt_of_le_of_lt (not_lt.mp hs1) hσ₂_gt1⟩
    have heq_W : F =ᶠ[𝓝 s₀] shiftedMellinContinuation k K σ₁ := by
      filter_upwards [hW_open.mem_nhds hsW] with s hs
      dsimp [F]
      by_cases h1 : 1 < s.re
      · rw [ite_eq_left h1]; exact hagree_overlap s hs h1
      · rw [ite_eq_right h1]
    exact (hcont_mero_W s₀ hsW).congr (eventually_nhdsWithin_of_eventually_nhds heq_W.symm)
/-! ## 5. Concrete Instantiations: Elliptic (`{-1 < Re(s_B)}`) & Hyperbolic (`{σ₀ < Re(s_B)}`) -/

lemma exists_exp_neg_pi_half_le_rpow_neg_three_halves (P : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 ≤ u →
      ((1 + u) ^ P) * Real.exp (-(Real.pi / 2) * u) ≤ C * ((1 + u) ^ (-(3 : ℝ) / 2)) := by
  let n : ℕ := Nat.ceil (max P 0 + 3) + 1
  have hn_pos : 0 < n := by dsimp [n]; omega
  have hn_ge : P + (3 : ℝ) / 2 ≤ (n : ℝ) := by
    have h1 : max P 0 + 3 ≤ (Nat.ceil (max P 0 + 3) : ℝ) := Nat.le_ceil _
    have h2 : P ≤ max P 0 := le_max_left _ _
    dsimp [n]; push_cast; linarith
  let α : ℝ := (Real.pi / 2) / (n : ℝ)
  have hα_pos : 0 < α := div_pos (by positivity) (by exact_mod_cast hn_pos)
  let μ : ℝ := min 1 α
  have hμ_pos : 0 < μ := lt_min zero_lt_one hα_pos
  have hμ_le1 : μ ≤ 1 := min_le_left _ _
  have hμ_leα : μ ≤ α := min_le_right _ _
  refine ⟨(μ ^ n)⁻¹, by positivity, fun u hu => ?_⟩
  have h1u_pos : 0 < 1 + u := by linarith
  have h1u_ge1 : (1 : ℝ) ≤ 1 + u := by linarith
  have hexp_ge : (μ ^ n) * ((1 + u) ^ n) ≤ Real.exp ((Real.pi / 2) * u) := by
    calc (μ ^ n) * ((1 + u) ^ n) = (μ * (1 + u)) ^ n := (mul_pow _ _ _).symm
      _ ≤ (1 + α * u) ^ n := by
          refine pow_le_pow_left₀ (by positivity) ?_ n
          nlinarith
      _ ≤ (Real.exp (α * u)) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (α * u)]) n
      _ = Real.exp ((n : ℝ) * (α * u)) := (Real.exp_nat_mul (α * u) n).symm
      _ = Real.exp ((Real.pi / 2) * u) := by
          congr 1; dsimp [α]
          have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
          field_simp [hn_ne]
  have hprod_le : ((1 + u) ^ (P + (3 : ℝ) / 2)) * Real.exp (-(Real.pi / 2) * u) ≤ (μ ^ n)⁻¹ := by
    calc ((1 + u) ^ (P + (3 : ℝ) / 2)) * Real.exp (-(Real.pi / 2) * u)
        ≤ ((1 + u) ^ (n : ℝ)) * Real.exp (-(Real.pi / 2) * u) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le h1u_ge1 hn_ge) (Real.exp_pos _).le
      _ = ((1 + u) ^ n) * (Real.exp ((Real.pi / 2) * u))⁻¹ := by
          rw [Real.rpow_natCast, neg_mul, Real.exp_neg]
      _ ≤ ((1 + u) ^ n) * (((μ ^ n) * ((1 + u) ^ n))⁻¹) :=
          mul_le_mul_of_nonneg_left
            (inv_anti₀ (by positivity) hexp_ge) (by positivity)
      _ = (μ ^ n)⁻¹ := by
          have h1un_ne : ((1 + u) ^ n) ≠ 0 := pow_ne_zero n h1u_pos.ne'
          have hμn_ne : (μ ^ n) ≠ 0 := pow_ne_zero n hμ_pos.ne'
          field_simp [h1un_ne, hμn_ne]
  calc ((1 + u) ^ P) * Real.exp (-(Real.pi / 2) * u)
      = ((1 + u) ^ ((P + (3 : ℝ) / 2) + (-(3 : ℝ) / 2))) *
          Real.exp (-(Real.pi / 2) * u) := by
        congr 2; ring
    _ = (((1 + u) ^ (P + (3 : ℝ) / 2)) * Real.exp (-(Real.pi / 2) * u)) *
          ((1 + u) ^ (-(3 : ℝ) / 2)) := by
        rw [Real.rpow_add h1u_pos]; ring
    _ ≤ (μ ^ n)⁻¹ * ((1 + u) ^ (-(3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hprod_le (by positivity)

/-- Meromorphic continuation to `{-1 < Re(s_B)}` for any orbital sequence represented by an
exponentially decaying vertical Mellin-Barnes kernel `K`. -/
theorem exists_elliptic_meromorphicContinuation (k : ℕ) (hk : 1 ≤ k)
    {K : ℂ → ℂ}
    (hK_holo : AnalyticOnNhd ℂ K mellinZeroFreeOpen)
    (hK_comp_mero : ∀ m : ℝ, 1 ≤ m →
      MeromorphicOn (fun s : ℂ => K ((s - 1) / (m : ℂ))) {s : ℂ | -1 < s.re ∧ s.re < (3 : ℝ) / 2})
    (hK_decay : ∃ (C B : ℝ), 0 < C ∧ 0 ≤ B ∧
      ∀ w : ℂ, 0 ≤ w.re → w.re ≤ (5 : ℝ) / 2 →
        ‖K w‖ ≤ C * ((1 + |w.im|) ^ B) * Real.exp (-(Real.pi / 2) * |w.im|))
    {b : ℕ → ℂ}
    (hb : ∀ n : ℕ, 1 ≤ n →
      b n = (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ, K (I * (t : ℂ)) *
          ∑ e ∈ n.divisors,
            ((n : ℂ) ^ (I * (t : ℂ))) * ((e : ℂ) ^ (-2 * I * (t : ℂ)))) :
    ∃ F : ℂ → ℂ,
      MeromorphicOn F {s : ℂ | -1 < s.re} ∧
      ∀ s_B : ℂ, 1 < s_B.re →
        Summable (fun m : ℕ =>
          shellDirichletCoeff k b (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B))) ∧
        Integrable (fun t : ℝ => K (I * (t : ℂ)) * symZetaVerticalProd k s_B t) ∧
        F s_B = ∑' m : ℕ, shellDirichletCoeff k b (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B)) ∧
        F s_B = (1 / (2 * (Real.pi : ℂ))) *
          ∫ t : ℝ, K (I * (t : ℂ)) * symZetaVerticalProd k s_B t := by
  obtain ⟨C_K, B_K, hCK_pos, hBK_nn, hK_bnd⟩ := hK_decay
  obtain ⟨C_exp0, hCexp0_pos, hCexp0⟩ := exists_exp_neg_pi_half_le_rpow_neg_three_halves B_K
  have hK_line_int : Integrable (fun t : ℝ => K (I * (t : ℂ))) := by
    have hcont : Continuous (fun t : ℝ => K (I * (t : ℂ))) := by
      refine continuous_iff_continuousAt.mpr (fun t => ?_)
      have hmem : I * (t : ℂ) ∈ mellinZeroFreeOpen :=
        mem_mellinZeroFreeOpen_of_nonneg_re (by simp)
      exact ContinuousAt.comp (g := K) (f := fun u : ℝ => I * (u : ℂ))
        (hK_holo _ hmem).continuousAt
        (by fun_prop : Continuous (fun u : ℝ => I * (u : ℂ))).continuousAt
    refine Integrable.mono'
      (integrable_one_add_abs_rpow_neg_three_halves.const_mul (C_K * C_exp0))
      hcont.aestronglyMeasurable (Eventually.of_forall (fun t => ?_))
    have h0 := hK_bnd (I * (t : ℂ)) (by simp) (by simp; norm_num)
    have him : (I * (t : ℂ)).im = t := by simp
    rw [him] at h0
    calc ‖K (I * (t : ℂ))‖ ≤ C_K * (((1 + |t|) ^ B_K) * Real.exp (-(Real.pi / 2) * |t|)) := by
          linarith
      _ ≤ C_K * (C_exp0 * ((1 + |t|) ^ (-(3 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (hCexp0 |t| (abs_nonneg t)) hCK_pos.le
      _ = (C_K * C_exp0) * ((1 + |t|) ^ (-(3 : ℝ) / 2)) := by ring
  obtain ⟨hL_an, hL_main⟩ := summable_and_tsum_dirichlet_of_divisor_integral k hK_line_int hb
  let σ₀ : ℝ := -1
  let σ₁ : ℝ := (9 : ℝ) / 4
  let σ₂ : ℝ := (3 : ℝ) / 2
  have ha_strip : -(2 + 3 * (k : ℝ)) ≤ 2 + 3 * (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨C_Z, M_Z, hCZ_pos, hMZ_nn, hZ_strip⟩ :=
    exists_riemannZeta_vertical_strip_bound (-(2 + 3 * (k : ℝ))) (2 + 3 * (k : ℝ)) ha_strip
  let P_tot : ℝ := B_K + ((k : ℝ) + 1) * M_Z
  obtain ⟨C_tail, hCtail_pos, hCtail⟩ := exists_exp_neg_pi_half_le_rpow_neg_three_halves P_tot
  -- Helper bounding any single zeta factor on the strip when |Im| ≥ 2
  have hzeta_fac_large : ∀ (z : ℂ) (σ t : ℝ) (j : Fin (k + 1)),
      j ∈ symNonZeroIdx k →
      -1 ≤ z.re → z.re ≤ (3 : ℝ) / 2 → σ ∈ Set.Icc 0 σ₁ →
      2 * (|z.im| + 1) ≤ |t| →
      ‖riemannZeta (z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ : ℂ) + I * (t : ℂ)))‖ ≤
        (C_Z * (((k : ℝ) + 2) ^ M_Z)) * ((1 + |t|) ^ M_Z) := by
    intro z σ t j hj hz_lo hz_hi hσ ht_large
    let u : ℂ := z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ : ℂ) + I * (t : ℂ))
    have hm1 : (1 : ℝ) ≤ |symShiftCoeff k j| := one_le_abs_symShiftCoeff hj
    have hmk : |symShiftCoeff k j| ≤ (k : ℝ) := abs_symShiftCoeff_le k j
    have hm_bnds := abs_le.mp hmk
    have hu_re : u.re = z.re - symShiftCoeff k j * σ := by
      dsimp [u]; simp
    have hu_im : u.im = z.im - symShiftCoeff k j * t := by
      dsimp [u]; simp
    have hu_re_lo : -(2 + 3 * (k : ℝ)) ≤ u.re := by
      rw [hu_re]
      have : symShiftCoeff k j * σ ≤ (k : ℝ) * ((9 : ℝ) / 4) := by
        calc symShiftCoeff k j * σ ≤ |symShiftCoeff k j| * σ :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hσ.1
          _ ≤ (k : ℝ) * σ₁ := mul_le_mul hmk hσ.2 hσ.1 (Nat.cast_nonneg k)
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hu_re_hi : u.re ≤ 2 + 3 * (k : ℝ) := by
      rw [hu_re]
      have : -(symShiftCoeff k j * σ) ≤ (k : ℝ) * ((9 : ℝ) / 4) := by
        calc -(symShiftCoeff k j * σ) = (-symShiftCoeff k j) * σ := by ring
          _ ≤ |symShiftCoeff k j| * σ :=
              mul_le_mul_of_nonneg_right (neg_le_abs _) hσ.1
          _ ≤ (k : ℝ) * σ₁ := mul_le_mul hmk hσ.2 hσ.1 (Nat.cast_nonneg k)
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hu_im_ge1 : 1 ≤ |u.im| := by
      rw [hu_im]
      have h1 : |symShiftCoeff k j * t| = |symShiftCoeff k j| * |t| := abs_mul _ _
      have h2 : |t| ≤ |symShiftCoeff k j| * |t| := le_mul_of_one_le_left (abs_nonneg t) hm1
      have htri := abs_sub_abs_le_abs_sub (symShiftCoeff k j * t) z.im
      rw [abs_sub_comm, h1] at htri
      linarith [abs_nonneg z.im]
    have hu_im_le : 1 + |u.im| ≤ ((k : ℝ) + 2) * (1 + |t|) := by
      rw [hu_im]
      have htri : |z.im - symShiftCoeff k j * t| ≤ |z.im| + |symShiftCoeff k j| * |t| := by
        calc |z.im - symShiftCoeff k j * t| ≤ |z.im| + |symShiftCoeff k j * t| := abs_sub _ _
          _ = |z.im| + |symShiftCoeff k j| * |t| := by rw [abs_mul]
      have hz_im_le : |z.im| ≤ |t| := by linarith [abs_nonneg z.im]
      have hmul_le : |symShiftCoeff k j| * |t| ≤ (k : ℝ) * |t| :=
        mul_le_mul_of_nonneg_right hmk (abs_nonneg t)
      nlinarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) k]
    calc ‖riemannZeta u‖ ≤ C_Z * ((1 + |u.im|) ^ M_Z) :=
          hZ_strip u hu_re_lo hu_re_hi hu_im_ge1
      _ ≤ C_Z * ((((k : ℝ) + 2) * (1 + |t|)) ^ M_Z) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hu_im_le hMZ_nn) hCZ_pos.le
      _ = (C_Z * (((k : ℝ) + 2) ^ M_Z)) * ((1 + |t|) ^ M_Z) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  -- Product bound across symNonZeroIdx k for large |t|
  have hprod_large : ∀ (z : ℂ) (σ t : ℝ),
      -1 ≤ z.re → z.re ≤ (3 : ℝ) / 2 → σ ∈ Set.Icc 0 σ₁ →
      2 * (|z.im| + 1) ≤ |t| →
      ‖K ((σ : ℂ) + I * (t : ℂ)) *
          ∏ j ∈ symNonZeroIdx k,
            riemannZeta (z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ : ℂ) + I * (t : ℂ)))‖ ≤
        (C_K * ((C_Z * (((k : ℝ) + 2) ^ M_Z) + 1) ^ (k + 1)) * C_tail) *
          ((1 + |t|) ^ (-(3 : ℝ) / 2)) := by
    intro z σ t hz_lo hz_hi hσ ht_large
    let L_fac : ℝ := C_Z * (((k : ℝ) + 2) ^ M_Z) + 1
    have hL_ge1 : (1 : ℝ) ≤ L_fac := by
      have : 0 < C_Z * (((k : ℝ) + 2) ^ M_Z) := by positivity
      dsimp [L_fac]; linarith
    have h1t_ge1 : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
    have hcard_le : (symNonZeroIdx k).card ≤ k + 1 :=
      (Finset.card_le_univ _).trans (by simp)
    have hprod_z :
        ‖∏ j ∈ symNonZeroIdx k,
            riemannZeta (z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ : ℂ) + I * (t : ℂ)))‖ ≤
          (L_fac ^ (k + 1)) * ((1 + |t|) ^ (((k : ℝ) + 1) * M_Z)) := by
      have hnorm_p : ∀ S : Finset (Fin (k + 1)),
          ‖∏ j ∈ S,
              riemannZeta (z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ : ℂ) + I * (t : ℂ)))‖ =
            ∏ j ∈ S,
              ‖riemannZeta (z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ : ℂ) + I * (t : ℂ)))‖ := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a s has ih => rw [Finset.prod_cons, Finset.prod_cons, norm_mul, ih]
      rw [hnorm_p]
      calc ∏ j ∈ symNonZeroIdx k,
            ‖riemannZeta (z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ : ℂ) + I * (t : ℂ)))‖
          ≤ ∏ _j ∈ symNonZeroIdx k, (L_fac * ((1 + |t|) ^ M_Z)) := by
            gcongr with j hj
            have h0 := hzeta_fac_large z σ t j hj hz_lo hz_hi hσ ht_large
            have : C_Z * (((k : ℝ) + 2) ^ M_Z) ≤ L_fac := by dsimp [L_fac]; linarith
            exact h0.trans (mul_le_mul_of_nonneg_right this (by positivity))
        _ = (L_fac ^ (symNonZeroIdx k).card) *
              (((1 + |t|) ^ M_Z) ^ (symNonZeroIdx k).card) := by
            rw [Finset.prod_const, mul_pow]
        _ ≤ (L_fac ^ (k + 1)) * (((1 + |t|) ^ M_Z) ^ (k + 1)) := by
            refine mul_le_mul
              (pow_le_pow_right₀ hL_ge1 hcard_le)
              (pow_le_pow_right₀ (Real.one_le_rpow h1t_ge1 hMZ_nn) hcard_le)
              (by positivity) (by positivity)
        _ = (L_fac ^ (k + 1)) * ((1 + |t|) ^ (((k : ℝ) + 1) * M_Z)) := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            push_cast; ring_nf
    have hK_pt := hK_bnd ((σ : ℂ) + I * (t : ℂ))
      (by simp; exact hσ.1)
      (by simp; have hhi : σ ≤ (9 : ℝ) / 4 := hσ.2; linarith)
    have him : (((σ : ℂ) + I * (t : ℂ))).im = t := by simp
    rw [him] at hK_pt
    rw [norm_mul]
    calc ‖K ((σ : ℂ) + I * (t : ℂ))‖ *
          ‖∏ j ∈ symNonZeroIdx k,
              riemannZeta (z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ : ℂ) + I * (t : ℂ)))‖
        ≤ (C_K * ((1 + |t|) ^ B_K) * Real.exp (-(Real.pi / 2) * |t|)) *
            ((L_fac ^ (k + 1)) * ((1 + |t|) ^ (((k : ℝ) + 1) * M_Z))) :=
          mul_le_mul hK_pt hprod_z (norm_nonneg _) (by positivity)
      _ = (C_K * (L_fac ^ (k + 1))) *
            ((((1 + |t|) ^ B_K) * ((1 + |t|) ^ (((k : ℝ) + 1) * M_Z))) *
              Real.exp (-(Real.pi / 2) * |t|)) := by ring
      _ = (C_K * (L_fac ^ (k + 1))) *
            (((1 + |t|) ^ P_tot) * Real.exp (-(Real.pi / 2) * |t|)) := by
          rw [← Real.rpow_add (by positivity)]
      _ ≤ (C_K * (L_fac ^ (k + 1))) * (C_tail * ((1 + |t|) ^ (-(3 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (hCtail |t| (abs_nonneg t)) (by positivity)
      _ = (C_K * (L_fac ^ (k + 1)) * C_tail) * ((1 + |t|) ^ (-(3 : ℝ) / 2)) := by ring
  -- Apply master continuation theorem
  have hK_strip : AnalyticOnNhd ℂ K {w : ℂ | w.re ∈ Set.Icc 0 σ₁} :=
    hK_holo.mono (fun _ hw => mem_mellinZeroFreeOpen_of_nonneg_re hw.1)
  have hF_eq_int : ∀ s_B : ℂ, 1 < s_B.re →
      LSeries (shellDirichletCoeff k b) s_B =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t : ℝ, K (I * (t : ℂ)) * symZetaVerticalProd k s_B t := by
    intro s_B hs_B
    rw [lseries_eq_tsum_succ]
    exact (hL_main s_B hs_B).2.2
  have h0_int : ∀ s_B : ℂ, 1 < s_B.re → s_B.re < σ₂ →
      Integrable (fun t : ℝ =>
        K (I * (t : ℂ)) *
          ∏ j ∈ symNonZeroIdx k,
            riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (t : ℂ)))) := by
    intro s_B hs1 _
    let C_s : ℝ := ((1 + 1 / (s_B.re - 1)) ^ (k + 1))
    have hcont : Continuous (fun t : ℝ =>
        ∏ j ∈ symNonZeroIdx k,
          riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (t : ℂ)))) := by
      refine continuous_finsetProd _ (fun j _ => continuous_iff_continuousAt.mpr (fun t => ?_))
      have hne1 : s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (t : ℂ)) ≠ 1 := by
        intro hEq; have := congrArg Complex.re hEq; simp at this; linarith
      exact ContinuousAt.comp (g := riemannZeta)
        (f := fun u : ℝ => s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (u : ℂ)))
        (differentiableAt_riemannZeta hne1).continuousAt
        (by fun_prop : Continuous (fun u : ℝ =>
          s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (u : ℂ)))).continuousAt
    refine Integrable.mono' (hK_line_int.norm.mul_const C_s)
      (hK_line_int.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
      (Eventually.of_forall (fun t => ?_))
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hcard_le : (symNonZeroIdx k).card ≤ k + 1 :=
      (Finset.card_le_univ _).trans (by simp)
    have h1 : (1 : ℝ) ≤ 1 + 1 / (s_B.re - 1) := by
      have : 0 < 1 / (s_B.re - 1) := div_pos zero_lt_one (by linarith)
      linarith
    have hnorm_p : ∀ S : Finset (Fin (k + 1)),
        ‖∏ j ∈ S, riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (t : ℂ)))‖ =
          ∏ j ∈ S, ‖riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (t : ℂ)))‖ := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a s has ih => rw [Finset.prod_cons, Finset.prod_cons, norm_mul, ih]
    rw [hnorm_p]
    calc ∏ j ∈ symNonZeroIdx k,
          ‖riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (t : ℂ)))‖
        ≤ ∏ _j ∈ symNonZeroIdx k, (1 + 1 / (s_B.re - 1)) := by
          gcongr with j _
          have h0 := norm_riemannZeta_le_of_one_lt_re
            (s := s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (t : ℂ))) (by simp; linarith)
          simp only [sub_re, mul_re, ofReal_re, I_re, zero_mul, mul_zero, I_im, ofReal_im,
            sub_self, sub_zero, one_div] at h0 ⊢
          linarith
      _ = (1 + 1 / (s_B.re - 1)) ^ (symNonZeroIdx k).card := Finset.prod_const _
      _ ≤ C_s := pow_le_pow_right₀ h1 hcard_le
  have h_vert : ∀ s_B : ℂ, 1 < s_B.re → s_B.re < σ₂ →
      ∃ C_v : ℝ, 0 < C_v ∧
        ∀ t : ℝ, 2 * (|s_B.im| + 1) ≤ |t| → ∀ σ ∈ Set.Icc 0 σ₁,
          ‖K ((σ : ℂ) + I * (t : ℂ)) *
              ∏ j ∈ symNonZeroIdx k,
                riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ : ℂ) + I * (t : ℂ)))‖ ≤
            C_v * ((1 + |t|) ^ (-(3 : ℝ) / 2)) := by
    intro s_B hs1 hs2
    refine ⟨C_K * ((C_Z * (((k : ℝ) + 2) ^ M_Z) + 1) ^ (k + 1)) * C_tail, by positivity,
      fun t ht σ hσ => hprod_large s_B σ t (by linarith) hs2.le hσ ht⟩
  have h_shift_dom : ∀ s₀ : ℂ, σ₀ < s₀.re → s₀.re < σ₂ →
      ∃ (r C_s : ℝ), 0 < r ∧ 0 < C_s ∧
        Metric.closedBall s₀ r ⊆ {s : ℂ | σ₀ < s.re ∧ s.re < σ₂} ∧
        ∀ z ∈ Metric.closedBall s₀ r, ∀ t : ℝ,
          ‖K ((σ₁ : ℂ) + I * (t : ℂ)) *
              ∏ j ∈ symNonZeroIdx k,
                riemannZeta (z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ₁ : ℂ) + I * (t : ℂ)))‖ ≤
            C_s * ((1 + |t|) ^ (-(3 : ℝ) / 2)) := by
    intro s₀ hs₀_lo hs₀_hi
    have hs₀_lo' : -1 < s₀.re := hs₀_lo
    have hs₀_hi' : s₀.re < (3 : ℝ) / 2 := hs₀_hi
    let r : ℝ := min ((s₀.re - (-1)) / 2) (((3 : ℝ) / 2 - s₀.re) / 2)
    have hr_pos : 0 < r := lt_min (by linarith) (by linarith)
    have hball_sub : Metric.closedBall s₀ r ⊆ {s : ℂ | σ₀ < s.re ∧ s.re < σ₂} := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hre_d := (Complex.abs_re_le_norm (z - s₀)).trans hz
      have hre_pair := abs_le.mp (by simpa using hre_d : |z.re - s₀.re| ≤ r)
      have hr1 : r ≤ (s₀.re - (-1)) / 2 := min_le_left _ _
      have hr2 : r ≤ ((3 : ℝ) / 2 - s₀.re) / 2 := min_le_right _ _
      change -1 < z.re ∧ z.re < (3 : ℝ) / 2
      exact ⟨by linarith, by linarith⟩
    -- Compact box |t| ≤ T_box, large-|t| tail |t| ≥ T_box
    let T_box : ℝ := 2 * (|s₀.im| + r + 1)
    have hT_pos : 2 ≤ T_box := by dsimp [T_box]; linarith [abs_nonneg s₀.im]
    let K_prod : Set (ℂ × ℝ) := (Metric.closedBall s₀ r) ×ˢ (Set.Icc (-T_box) T_box)
    have hKp_compact : IsCompact K_prod :=
      (ProperSpace.isCompact_closedBall s₀ r).prod isCompact_Icc
    let Φ : ℂ × ℝ → ℝ := fun p =>
      ‖K ((σ₁ : ℂ) + I * (p.2 : ℂ)) *
        ∏ j ∈ symNonZeroIdx k,
          riemannZeta (p.1 - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ₁ : ℂ) + I * (p.2 : ℂ)))‖
    have hΦ_cont : ContinuousOn Φ K_prod := by
      refine ContinuousOn.norm (ContinuousOn.mul ?_ ?_)
      · refine continuousOn_of_forall_continuousAt (fun p _ => ?_)
        have hmem : ((σ₁ : ℂ) + I * (p.2 : ℂ)) ∈ mellinZeroFreeOpen :=
          mem_mellinZeroFreeOpen_of_nonneg_re (by simp; norm_num [σ₁])
        exact ContinuousAt.comp (g := K) (f := fun q : ℂ × ℝ => (σ₁ : ℂ) + I * (q.2 : ℂ))
          (hK_holo _ hmem).continuousAt
          (by fun_prop : Continuous (fun q : ℂ × ℝ => (σ₁ : ℂ) + I * (q.2 : ℂ))).continuousAt
      · refine continuousOn_finsetProd _ (fun j hj => ?_)
        refine continuousOn_of_forall_continuousAt (fun p hp => ?_)
        have hzW : -1 < p.1.re ∧ p.1.re < (3 : ℝ) / 2 := hball_sub hp.1
        have hne1 : p.1 - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ₁ : ℂ) + I * (p.2 : ℂ)) ≠ 1 := by
          intro hEq
          have hre := congrArg Complex.re hEq
          simp only [sub_re, mul_re, ofReal_re, add_re, ofReal_im, I_re, I_im,
            zero_mul, one_mul, add_zero, sub_zero, one_re] at hre
          have hσ₁_val : σ₁ = (9 : ℝ) / 4 := rfl
          rw [hσ₁_val] at hre
          have hm1 : (1 : ℝ) ≤ |symShiftCoeff k j| := one_le_abs_symShiftCoeff hj
          by_cases hpos : 0 < symShiftCoeff k j
          · rw [abs_of_pos hpos] at hm1
            nlinarith [hzW.2]
          · have hneg : symShiftCoeff k j < 0 :=
              lt_of_le_of_ne (not_lt.mp hpos) (Finset.mem_filter.mp hj).2
            rw [abs_of_neg hneg] at hm1
            nlinarith [hzW.1]
        exact ContinuousAt.comp (g := riemannZeta)
          (f := fun q : ℂ × ℝ =>
            q.1 - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ₁ : ℂ) + I * (q.2 : ℂ)))
          (differentiableAt_riemannZeta hne1).continuousAt
          (by fun_prop : Continuous (fun q : ℂ × ℝ =>
            q.1 - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ₁ : ℂ) + I * (q.2 : ℂ)))).continuousAt
    obtain ⟨p_max, _, hp_max⟩ := hKp_compact.exists_isMaxOn
      ⟨(s₀, 0), Metric.mem_closedBall_self hr_pos.le, by simp; linarith, by simp; linarith⟩
      hΦ_cont
    let C_box : ℝ := (Φ p_max + 1) * ((1 + T_box) ^ ((3 : ℝ) / 2))
    let C_large : ℝ := C_K * ((C_Z * (((k : ℝ) + 2) ^ M_Z) + 1) ^ (k + 1)) * C_tail
    refine ⟨r, max C_box C_large, hr_pos,
      lt_max_of_lt_right (by dsimp [C_large]; positivity), hball_sub, ?_⟩
    intro z hz t
    by_cases ht : |t| ≤ T_box
    · have hmem : (z, t) ∈ K_prod := ⟨hz, abs_le.mp ht⟩
      have hle : Φ (z, t) ≤ Φ p_max := hp_max hmem
      have hrp_ge : ((1 + T_box) ^ (-(3 : ℝ) / 2)) ≤ ((1 + |t|) ^ (-(3 : ℝ) / 2)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [abs_nonneg t]) (by linarith) (by norm_num)
      have hprod_one :
          ((1 + T_box) ^ ((3 : ℝ) / 2)) * ((1 + T_box) ^ (-(3 : ℝ) / 2)) = 1 := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      calc Φ (z, t) ≤ (Φ p_max + 1) * 1 := by
            have : 0 ≤ Φ (z, t) := norm_nonneg _
            linarith
        _ = C_box * ((1 + T_box) ^ (-(3 : ℝ) / 2)) := by
            dsimp [C_box]; rw [mul_assoc, hprod_one]
        _ ≤ C_box * ((1 + |t|) ^ (-(3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hrp_ge (by dsimp [C_box]; positivity)
        _ ≤ (max C_box C_large) * ((1 + |t|) ^ (-(3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · push Not at ht
      have hzW := hball_sub hz
      have hz_im : |z.im| ≤ |s₀.im| + r := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        have him := (Complex.abs_im_le_norm (z - s₀)).trans hz
        have htri : |z.im| - |s₀.im| ≤ |z.im - s₀.im| := abs_sub_abs_le_abs_sub z.im s₀.im
        simp at him; linarith
      have ht_ge : 2 * (|z.im| + 1) ≤ |t| := by dsimp [T_box] at ht; linarith
      have h0 := hprod_large z σ₁ t hzW.1.le hzW.2.le ⟨by dsimp [σ₁]; norm_num, le_refl _⟩ ht_ge
      exact h0.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨F, hF_mero, hF_eq⟩ := exists_meromorphicContinuation_of_verticalMellin k hL_an
    (σ₀ := σ₀) (σ₁ := σ₁) (σ₂ := σ₂)
    (by dsimp [σ₁]; norm_num) (le_refl _) (by dsimp [σ₀]; norm_num)
    (by dsimp [σ₂]; norm_num) (by dsimp [σ₁, σ₂]; norm_num) (by dsimp [σ₀, σ₁]; norm_num)
    hK_strip hK_comp_mero hF_eq_int h0_int h_vert h_shift_dom
  refine ⟨F, hF_mero, fun s_B hs_B => ?_⟩
  obtain ⟨hsum, hint, htsum⟩ := hL_main s_B hs_B
  have hFeq : F s_B = ∑' m : ℕ, shellDirichletCoeff k b (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B)) := by
    rw [hF_eq s_B hs_B, lseries_eq_tsum_succ]
  exact ⟨hsum, hint, hFeq, hFeq.trans htsum⟩
lemma meromorphicOn_U_mellin_affine {m : ℝ} (_hm : 1 ≤ m) (U : Set ℂ) :
    MeromorphicOn (fun s : ℂ => U_mellin ((s - 1) / (m : ℂ))) U := by
  intro s₀ _
  unfold U_mellin
  have hnum : AnalyticAt ℂ (fun s : ℂ => xiEntire (4 * ((s - 1) / (m : ℂ)))) s₀ :=
    (differentiable_xiEntire.comp (by fun_prop)).analyticAt s₀
  have hden : AnalyticAt ℂ (fun s : ℂ => xiEntire (1 + 2 * ((s - 1) / (m : ℂ)))) s₀ :=
    (differentiable_xiEntire.comp (by fun_prop)).analyticAt s₀
  exact hnum.meromorphicAt.div hden.meromorphicAt

lemma meromorphicOn_E_unit_affine (κ : ℕ) {m : ℝ} (hm : 1 ≤ m) (U : Set ℂ) :
    MeromorphicOn (fun s : ℂ => E_unit κ ((s - 1) / (m : ℂ))) U := by
  intro s₀ hs₀
  unfold E_unit
  have hU := meromorphicOn_U_mellin_affine hm U s₀ hs₀
  have hden : MeromorphicAt
      (fun s : ℂ => ((((κ : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + ((s - 1) / (m : ℂ)))) s₀ := by
    fun_prop
  have hprod : MeromorphicAt
      (fun s : ℂ =>
        ∏ j ∈ Finset.Ico 2 κ,
          (((((j : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - ((s - 1) / (m : ℂ))) /
            ((((j : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + ((s - 1) / (m : ℂ))))) s₀ := by
    have hfac : ∀ j : ℕ, MeromorphicAt
        (fun s : ℂ =>
          ((((j : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - ((s - 1) / (m : ℂ))) /
            ((((j : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + ((s - 1) / (m : ℂ)))) s₀ := by
      intro j
      exact (by fun_prop : AnalyticAt ℂ _ s₀).meromorphicAt.div
        (by fun_prop : AnalyticAt ℂ _ s₀).meromorphicAt
    induction (Finset.Ico 2 κ) using Finset.cons_induction with
    | empty =>
        have h1 : (fun _ : ℂ => (1 : ℂ)) =
          fun s : ℂ => ∏ j ∈ (∅ : Finset ℕ),
            (((((j : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - ((s - 1) / (m : ℂ))) /
              ((((j : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + ((s - 1) / (m : ℂ)))) := by simp
        rw [← h1]; fun_prop
    | cons a s has ih =>
        simp_rw [Finset.prod_cons]
        exact (hfac a).mul ih
  exact (hU.div hden).mul hprod

/-- Mellin-Fourier kernel $H_{\mathrm{hyp}}(\kappa, w) = -\frac{\kappa - 1/2}{(\kappa - 1/2)^2 - w^2}$
representing `hyperbolicOrbitalTerm κ n + unipotentOrbitalTerm n`. -/
def H_hyp (κ : ℕ) (w : ℂ) : ℂ :=
  -(((κ : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) /
    (((((κ : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) ^ 2) - w ^ 2)

lemma H_hyp_imaginary (κ : ℕ) (t : ℝ) :
    H_hyp κ (I * (t : ℂ)) =
      -(((((κ : ℝ) - (1 / 2 : ℝ)) / ((((κ : ℝ) - (1 / 2 : ℝ)) ^ 2) + t ^ 2) : ℝ)) : ℂ) := by
  unfold H_hyp
  have hden : ((((κ : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) ^ 2) - (I * (t : ℂ)) ^ 2 =
      ((((((κ : ℝ) - (1 / 2 : ℝ)) ^ 2) + t ^ 2 : ℝ)) : ℂ) := by
    push_cast
    calc (((κ : ℝ) : ℂ) - 1 / 2) ^ 2 - (I * (t : ℂ)) ^ 2
        = (((κ : ℝ) : ℂ) - 1 / 2) ^ 2 - (I ^ 2) * ((t : ℂ) ^ 2) := by ring
      _ = (((κ : ℝ) : ℂ) - 1 / 2) ^ 2 + (t : ℂ) ^ 2 := by rw [I_sq]; ring
  rw [hden]
  push_cast
  ring

lemma norm_H_hyp_strip_le {κ : ℕ} (hκ : 2 ≤ κ) {w : ℂ}
    (hw_lo : 0 ≤ w.re) (hw_hi : w.re ≤ 1) :
    ‖H_hyp κ w‖ ≤ (4 * ((κ : ℝ) + 1)) / (1 + w.im ^ 2) := by
  let c : ℝ := (κ : ℝ) - (1 / 2 : ℝ)
  have hc_ge : (3 : ℝ) / 2 ≤ c := by
    have : (2 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
    dsimp [c]; linarith
  have hc_pos : 0 < c := by linarith
  have hden_re : (((c : ℂ) ^ 2) - w ^ 2).re = c ^ 2 - w.re ^ 2 + w.im ^ 2 := by
    simp only [sq, sub_re, mul_re, ofReal_re, ofReal_im]
    ring
  have hden_ge : (1 : ℝ) / 2 * (1 + w.im ^ 2) ≤ ‖((c : ℂ) ^ 2) - w ^ 2‖ := by
    have h1 : (5 : ℝ) / 4 + w.im ^ 2 ≤ c ^ 2 - w.re ^ 2 + w.im ^ 2 := by
      have hc2 : (9 : ℝ) / 4 ≤ c ^ 2 := by nlinarith
      have hw2 : w.re ^ 2 ≤ 1 := by nlinarith
      linarith
    calc (1 : ℝ) / 2 * (1 + w.im ^ 2) ≤ (5 : ℝ) / 4 + w.im ^ 2 := by nlinarith [sq_nonneg w.im]
      _ ≤ (((c : ℂ) ^ 2) - w ^ 2).re := by rw [hden_re]; exact h1
      _ ≤ ‖((c : ℂ) ^ 2) - w ^ 2‖ := Complex.re_le_norm _
  have hden_pos : 0 < ‖((c : ℂ) ^ 2) - w ^ 2‖ :=
    lt_of_lt_of_le (by positivity) hden_ge
  unfold H_hyp
  change ‖-(c : ℂ) / (((c : ℂ) ^ 2) - w ^ 2)‖ ≤ _
  rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
  calc c / ‖((c : ℂ) ^ 2) - w ^ 2‖
      ≤ c / ((1 : ℝ) / 2 * (1 + w.im ^ 2)) :=
        div_le_div_of_nonneg_left hc_pos.le (by positivity) hden_ge
    _ = (2 * c) / (1 + w.im ^ 2) := by
        have : 0 < 1 + w.im ^ 2 := by positivity
        field_simp [this.ne']
    _ ≤ (4 * ((κ : ℝ) + 1)) / (1 + w.im ^ 2) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        dsimp [c]; linarith

lemma analyticOnNhd_H_hyp_strip {κ : ℕ} (hκ : 2 ≤ κ) :
    AnalyticOnNhd ℂ (H_hyp κ) {w : ℂ | -1 < w.re ∧ w.re < (5 : ℝ) / 4} := by
  intro w₀ hw₀
  unfold H_hyp
  have hnum : AnalyticAt ℂ (fun _ : ℂ => -(((κ : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ)) w₀ := by fun_prop
  have hden : AnalyticAt ℂ
      (fun w : ℂ => ((((κ : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) ^ 2) - w ^ 2) w₀ := by fun_prop
  refine hnum.div hden ?_
  intro hEq
  have hre : ((((κ : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) ^ 2 - w₀ ^ 2).re =
      ((κ : ℝ) - 1 / 2) ^ 2 - w₀.re ^ 2 + w₀.im ^ 2 := by
    simp only [sq, sub_re, mul_re, ofReal_re, ofReal_im]
    ring
  have hzero : ((((κ : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) ^ 2 - w₀ ^ 2).re = 0 := by
    rw [hEq]; simp
  rw [hre] at hzero
  have hk2 : (2 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  have hc2 : (9 : ℝ) / 4 ≤ ((κ : ℝ) - 1 / 2) ^ 2 := by nlinarith
  have hw2 : w₀.re ^ 2 < (25 : ℝ) / 16 := by nlinarith [hw₀.1, hw₀.2]
  nlinarith [sq_nonneg w₀.im]

/-- Meromorphic continuation across `Re(s_B) = 1` onto `{σ₀ < Re(s_B)}` (`σ₀ < 1`) for the
combined hyperbolic + unipotent Dirichlet series represented by `H_hyp κ`. -/
theorem exists_hyperbolic_meromorphicContinuation (k κ : ℕ) (hk : 1 ≤ k) (hκ : 2 ≤ κ)
    {b : ℕ → ℂ}
    (hb : ∀ n : ℕ, 1 ≤ n →
      b n = (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ, H_hyp κ (I * (t : ℂ)) *
          ∑ e ∈ n.divisors,
            ((n : ℂ) ^ (I * (t : ℂ))) * ((e : ℂ) ^ (-2 * I * (t : ℂ)))) :
    ∃ (F_hu : ℂ → ℂ) (σ₀ : ℝ),
      σ₀ < 1 ∧
      MeromorphicOn F_hu {s : ℂ | σ₀ < s.re} ∧
      ∀ s_B : ℂ, 1 < s_B.re →
        Summable (fun m : ℕ =>
          shellDirichletCoeff k b (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B))) ∧
        Integrable (fun t : ℝ => H_hyp κ (I * (t : ℂ)) * symZetaVerticalProd k s_B t) ∧
        F_hu s_B = ∑' m : ℕ, shellDirichletCoeff k b (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B)) ∧
        F_hu s_B = (1 / (2 * (Real.pi : ℂ))) *
          ∫ t : ℝ, H_hyp κ (I * (t : ℂ)) * symZetaVerticalProd k s_B t := by
  have hH_line_int : Integrable (fun t : ℝ => H_hyp κ (I * (t : ℂ))) := by
    have hcont : Continuous (fun t : ℝ => H_hyp κ (I * (t : ℂ))) := by
      refine continuous_iff_continuousAt.mpr (fun t => ?_)
      have hmem : I * (t : ℂ) ∈ {w : ℂ | -1 < w.re ∧ w.re < (5 : ℝ) / 4} :=
        ⟨by simp, by simp⟩
      exact ContinuousAt.comp (g := H_hyp κ) (f := fun u : ℝ => I * (u : ℂ))
        (analyticOnNhd_H_hyp_strip hκ _ hmem).continuousAt
        (by fun_prop : Continuous (fun u : ℝ => I * (u : ℂ))).continuousAt
    refine Integrable.mono'
      (integrable_inv_one_add_sq.const_mul (4 * ((κ : ℝ) + 1)))
      hcont.aestronglyMeasurable (Eventually.of_forall (fun t => ?_))
    have h0 := norm_H_hyp_strip_le hκ (w := I * (t : ℂ)) (by simp) (by simp)
    simpa [div_eq_mul_inv] using h0
  obtain ⟨hL_an, hL_main⟩ := summable_and_tsum_dirichlet_of_divisor_integral k hH_line_int hb
  let δ : ℝ := 1 / (4 * (((k : ℝ) + 1) ^ 2))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le_sixteenth : δ ≤ (1 : ℝ) / 16 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let η : ℝ := 1 / (2 * ((k : ℝ) + 1))
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_le_half : η ≤ (1 : ℝ) / 2 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp [η]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let σ₀ : ℝ := 1 - δ / 2
  let σ₁ : ℝ := δ
  let σ₂ : ℝ := 1 + δ / 2
  -- Bound any single zeta factor on the strip when |t| ≥ 2 * (|z.im| + 1)
  have hzeta_fac_large : ∀ (z : ℂ) (σ t : ℝ) (j : Fin (k + 1)),
      j ∈ symNonZeroIdx k →
      σ₀ ≤ z.re → z.re ≤ σ₂ → σ ∈ Set.Icc 0 σ₁ →
      2 * (|z.im| + 1) ≤ |t| →
      ‖riemannZeta (z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ : ℂ) + I * (t : ℂ)))‖ ≤
        ((4 / η + 10) * (((k : ℝ) + 2) ^ η)) * ((1 + |t|) ^ η) := by
    intro z σ t j hj hz_lo _ hσ ht_large
    let u : ℂ := z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ : ℂ) + I * (t : ℂ))
    have hm1 : (1 : ℝ) ≤ |symShiftCoeff k j| := one_le_abs_symShiftCoeff hj
    have hmk : |symShiftCoeff k j| ≤ (k : ℝ) := abs_symShiftCoeff_le k j
    have hu_re : u.re = z.re - symShiftCoeff k j * σ := by dsimp [u]; simp
    have hu_im : u.im = z.im - symShiftCoeff k j * t := by dsimp [u]; simp
    have hu_re_ge : 1 - η ≤ u.re := by
      rw [hu_re]
      have hmul_le : symShiftCoeff k j * σ ≤ (k : ℝ) * δ := by
        calc symShiftCoeff k j * σ ≤ |symShiftCoeff k j| * σ :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hσ.1
          _ ≤ (k : ℝ) * σ₁ := mul_le_mul hmk hσ.2 hσ.1 (Nat.cast_nonneg k)
      have hmargin : (k : ℝ) * δ + δ / 2 ≤ η := by
        dsimp [δ, η]
        have hkp : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        field_simp [hkp.ne']
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      dsimp [σ₀] at hz_lo
      linarith
    have hu_im_ge1 : 1 ≤ |u.im| := by
      rw [hu_im]
      have h1 : |symShiftCoeff k j * t| = |symShiftCoeff k j| * |t| := abs_mul _ _
      have h2 : |t| ≤ |symShiftCoeff k j| * |t| := le_mul_of_one_le_left (abs_nonneg t) hm1
      have htri := abs_sub_abs_le_abs_sub (symShiftCoeff k j * t) z.im
      rw [abs_sub_comm, h1] at htri
      linarith [abs_nonneg z.im]
    have hu_im_le : 1 + |u.im| ≤ ((k : ℝ) + 2) * (1 + |t|) := by
      rw [hu_im]
      have htri : |z.im - symShiftCoeff k j * t| ≤ |z.im| + |symShiftCoeff k j| * |t| := by
        calc |z.im - symShiftCoeff k j * t| ≤ |z.im| + |symShiftCoeff k j * t| := abs_sub _ _
          _ = |z.im| + |symShiftCoeff k j| * |t| := by rw [abs_mul]
      have hz_im_le : |z.im| ≤ |t| := by linarith [abs_nonneg z.im]
      have hmul_le : |symShiftCoeff k j| * |t| ≤ (k : ℝ) * |t| :=
        mul_le_mul_of_nonneg_right hmk (abs_nonneg t)
      nlinarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) k]
    calc ‖riemannZeta u‖ ≤ (4 / η + 10) * ((1 + |u.im|) ^ η) :=
          norm_riemannZeta_ge_one_sub_le_rpow hη_pos hη_le_half hu_re_ge hu_im_ge1
      _ ≤ (4 / η + 10) * ((((k : ℝ) + 2) * (1 + |t|)) ^ η) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hu_im_le hη_pos.le) (by positivity)
      _ = ((4 / η + 10) * (((k : ℝ) + 2) ^ η)) * ((1 + |t|) ^ η) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  -- Product bound against H_hyp κ for large |t|: (1 + |t|)^{1/2} / (1 + t^2) ≤ 2 * (1 + |t|)^{-3/2}
  have hprod_large : ∀ (z : ℂ) (σ t : ℝ),
      σ₀ ≤ z.re → z.re ≤ σ₂ → σ ∈ Set.Icc 0 σ₁ →
      2 * (|z.im| + 1) ≤ |t| →
      ‖H_hyp κ ((σ : ℂ) + I * (t : ℂ)) *
          ∏ j ∈ symNonZeroIdx k,
            riemannZeta (z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ : ℂ) + I * (t : ℂ)))‖ ≤
        (8 * ((κ : ℝ) + 1) * (((4 / η + 10) * (((k : ℝ) + 2) ^ η) + 1) ^ (k + 1))) *
          ((1 + |t|) ^ (-(3 : ℝ) / 2)) := by
    intro z σ t hz_lo hz_hi hσ ht_large
    let L_fac : ℝ := (4 / η + 10) * (((k : ℝ) + 2) ^ η) + 1
    have hL_ge1 : (1 : ℝ) ≤ L_fac := by
      have : 0 < (4 / η + 10) * (((k : ℝ) + 2) ^ η) := by positivity
      dsimp [L_fac]; linarith
    have h1t_ge1 : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
    have hcard_le : (symNonZeroIdx k).card ≤ k + 1 :=
      (Finset.card_le_univ _).trans (by simp)
    have hprod_z :
        ‖∏ j ∈ symNonZeroIdx k,
            riemannZeta (z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ : ℂ) + I * (t : ℂ)))‖ ≤
          (L_fac ^ (k + 1)) * ((1 + |t|) ^ ((1 : ℝ) / 2)) := by
      have hnorm_p : ∀ S : Finset (Fin (k + 1)),
          ‖∏ j ∈ S,
              riemannZeta (z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ : ℂ) + I * (t : ℂ)))‖ =
            ∏ j ∈ S,
              ‖riemannZeta (z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ : ℂ) + I * (t : ℂ)))‖ := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a s has ih => rw [Finset.prod_cons, Finset.prod_cons, norm_mul, ih]
      rw [hnorm_p]
      have hexp_half : ((k : ℝ) + 1) * η = (1 : ℝ) / 2 := by
        dsimp [η]
        have hkp : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        field_simp [hkp.ne']
      calc ∏ j ∈ symNonZeroIdx k,
            ‖riemannZeta (z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ : ℂ) + I * (t : ℂ)))‖
          ≤ ∏ _j ∈ symNonZeroIdx k, (L_fac * ((1 + |t|) ^ η)) := by
            gcongr with j hj
            have h0 := hzeta_fac_large z σ t j hj hz_lo hz_hi hσ ht_large
            have : (4 / η + 10) * (((k : ℝ) + 2) ^ η) ≤ L_fac := by dsimp [L_fac]; linarith
            exact h0.trans (mul_le_mul_of_nonneg_right this (by positivity))
        _ = (L_fac ^ (symNonZeroIdx k).card) *
              (((1 + |t|) ^ η) ^ (symNonZeroIdx k).card) := by
            rw [Finset.prod_const, mul_pow]
        _ ≤ (L_fac ^ (k + 1)) * (((1 + |t|) ^ η) ^ (k + 1)) := by
            refine mul_le_mul
              (pow_le_pow_right₀ hL_ge1 hcard_le)
              (pow_le_pow_right₀ (Real.one_le_rpow h1t_ge1 hη_pos.le) hcard_le)
              (by positivity) (by positivity)
        _ = (L_fac ^ (k + 1)) * ((1 + |t|) ^ ((1 : ℝ) / 2)) := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            push_cast
            rw [mul_comm, hexp_half]
    have hH_pt := norm_H_hyp_strip_le hκ (w := (σ : ℂ) + I * (t : ℂ))
      (by simpa using hσ.1) (by simp; linarith [hσ.2, hδ_le_sixteenth])
    have him : (((σ : ℂ) + I * (t : ℂ))).im = t := by simp
    rw [him] at hH_pt
    have h1t_sq : (1 + |t|) ^ 2 ≤ 2 * (1 + t ^ 2) := by
      have : 0 ≤ (1 - |t|) ^ 2 := sq_nonneg _
      have habs2 : |t| ^ 2 = t ^ 2 := sq_abs t
      linarith
    have hquot : ((1 + |t|) ^ ((1 : ℝ) / 2)) / (1 + t ^ 2) ≤
        2 * ((1 + |t|) ^ (-(3 : ℝ) / 2)) := by
      have hinv : (1 + t ^ 2)⁻¹ ≤ 2 * (((1 + |t|) ^ (2 : ℕ))⁻¹) := by
        have hp1 : 0 < 1 + t ^ 2 := by positivity
        have hp2 : 0 < (1 + |t|) ^ (2 : ℕ) := by positivity
        rw [inv_le_iff_one_le_mul₀' hp1, mul_comm]
        have : (1 : ℝ) ≤ (2 * (((1 + |t|) ^ (2 : ℕ))⁻¹)) * (1 + t ^ 2) ↔
            (1 + |t|) ^ (2 : ℕ) ≤ 2 * (1 + t ^ 2) := by
          field_simp [hp2.ne']
        exact this.mpr h1t_sq
      calc ((1 + |t|) ^ ((1 : ℝ) / 2)) / (1 + t ^ 2)
          = ((1 + |t|) ^ ((1 : ℝ) / 2)) * ((1 + t ^ 2)⁻¹) := div_eq_mul_inv _ _
        _ ≤ ((1 + |t|) ^ ((1 : ℝ) / 2)) * (2 * (((1 + |t|) ^ (2 : ℕ))⁻¹)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 2 * (((1 + |t|) ^ ((1 : ℝ) / 2)) * ((1 + |t|) ^ (-(2 : ℝ)))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
            push_cast; ring
        _ = 2 * ((1 + |t|) ^ (-(3 : ℝ) / 2)) := by
            rw [← Real.rpow_add (by positivity)]; norm_num
    rw [norm_mul]
    calc ‖H_hyp κ ((σ : ℂ) + I * (t : ℂ))‖ *
          ‖∏ j ∈ symNonZeroIdx k,
              riemannZeta (z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ : ℂ) + I * (t : ℂ)))‖
        ≤ ((4 * ((κ : ℝ) + 1)) / (1 + t ^ 2)) *
            ((L_fac ^ (k + 1)) * ((1 + |t|) ^ ((1 : ℝ) / 2))) :=
          mul_le_mul hH_pt hprod_z (norm_nonneg _) (by positivity)
      _ = (4 * ((κ : ℝ) + 1) * (L_fac ^ (k + 1))) *
            (((1 + |t|) ^ ((1 : ℝ) / 2)) / (1 + t ^ 2)) := by ring
      _ ≤ (4 * ((κ : ℝ) + 1) * (L_fac ^ (k + 1))) *
            (2 * ((1 + |t|) ^ (-(3 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left hquot (by positivity)
      _ = (8 * ((κ : ℝ) + 1) * (L_fac ^ (k + 1))) *
            ((1 + |t|) ^ (-(3 : ℝ) / 2)) := by ring
  have hH_strip : AnalyticOnNhd ℂ (H_hyp κ) {w : ℂ | w.re ∈ Set.Icc 0 σ₁} :=
    (analyticOnNhd_H_hyp_strip hκ).mono (fun _ hw =>
      ⟨by linarith [hw.1], by linarith [hw.2, hδ_le_sixteenth]⟩)
  have hH_comp_mero : ∀ m : ℝ, 1 ≤ m →
      MeromorphicOn (fun s : ℂ => H_hyp κ ((s - 1) / (m : ℂ)))
        {s : ℂ | σ₀ < s.re ∧ s.re < σ₂} := by
    intro m _ s₀ _
    unfold H_hyp
    exact (by fun_prop : AnalyticAt ℂ _ s₀).meromorphicAt.div
      (by fun_prop : AnalyticAt ℂ _ s₀).meromorphicAt
  have hF_eq_int : ∀ s_B : ℂ, 1 < s_B.re →
      LSeries (shellDirichletCoeff k b) s_B =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t : ℝ, H_hyp κ (I * (t : ℂ)) * symZetaVerticalProd k s_B t := by
    intro s_B hs_B
    rw [lseries_eq_tsum_succ]
    exact (hL_main s_B hs_B).2.2
  have h0_int : ∀ s_B : ℂ, 1 < s_B.re → s_B.re < σ₂ →
      Integrable (fun t : ℝ =>
        H_hyp κ (I * (t : ℂ)) *
          ∏ j ∈ symNonZeroIdx k,
            riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (t : ℂ)))) := by
    intro s_B hs1 _
    let C_s : ℝ := ((1 + 1 / (s_B.re - 1)) ^ (k + 1))
    have hcont : Continuous (fun t : ℝ =>
        ∏ j ∈ symNonZeroIdx k,
          riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (t : ℂ)))) := by
      refine continuous_finsetProd _ (fun j _ => continuous_iff_continuousAt.mpr (fun t => ?_))
      have hne1 : s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (t : ℂ)) ≠ 1 := by
        intro hEq; have := congrArg Complex.re hEq; simp at this; linarith
      exact ContinuousAt.comp (g := riemannZeta)
        (f := fun u : ℝ => s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (u : ℂ)))
        (differentiableAt_riemannZeta hne1).continuousAt
        (by fun_prop : Continuous (fun u : ℝ =>
          s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (u : ℂ)))).continuousAt
    refine Integrable.mono' (hH_line_int.norm.mul_const C_s)
      (hH_line_int.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
      (Eventually.of_forall (fun t => ?_))
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hcard_le : (symNonZeroIdx k).card ≤ k + 1 :=
      (Finset.card_le_univ _).trans (by simp)
    have h1 : (1 : ℝ) ≤ 1 + 1 / (s_B.re - 1) := by
      have : 0 < 1 / (s_B.re - 1) := div_pos zero_lt_one (by linarith)
      linarith
    have hnorm_p : ∀ S : Finset (Fin (k + 1)),
        ‖∏ j ∈ S, riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (t : ℂ)))‖ =
          ∏ j ∈ S, ‖riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (t : ℂ)))‖ := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a s has ih => rw [Finset.prod_cons, Finset.prod_cons, norm_mul, ih]
    rw [hnorm_p]
    calc ∏ j ∈ symNonZeroIdx k,
          ‖riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (t : ℂ)))‖
        ≤ ∏ _j ∈ symNonZeroIdx k, (1 + 1 / (s_B.re - 1)) := by
          gcongr with j _
          have h0 := norm_riemannZeta_le_of_one_lt_re
            (s := s_B - ((symShiftCoeff k j : ℝ) : ℂ) * (I * (t : ℂ))) (by simp; linarith)
          simp only [sub_re, mul_re, ofReal_re, I_re, zero_mul, mul_zero, I_im, ofReal_im,
            sub_self, sub_zero, one_div] at h0 ⊢
          linarith
      _ = (1 + 1 / (s_B.re - 1)) ^ (symNonZeroIdx k).card := Finset.prod_const _
      _ ≤ C_s := pow_le_pow_right₀ h1 hcard_le
  have h_vert : ∀ s_B : ℂ, 1 < s_B.re → s_B.re < σ₂ →
      ∃ C_v : ℝ, 0 < C_v ∧
        ∀ t : ℝ, 2 * (|s_B.im| + 1) ≤ |t| → ∀ σ ∈ Set.Icc 0 σ₁,
          ‖H_hyp κ ((σ : ℂ) + I * (t : ℂ)) *
              ∏ j ∈ symNonZeroIdx k,
                riemannZeta (s_B - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ : ℂ) + I * (t : ℂ)))‖ ≤
            C_v * ((1 + |t|) ^ (-(3 : ℝ) / 2)) := by
    intro s_B hs1 hs2
    refine ⟨8 * ((κ : ℝ) + 1) * (((4 / η + 10) * (((k : ℝ) + 2) ^ η) + 1) ^ (k + 1)),
      by positivity,
      fun t ht σ hσ => hprod_large s_B σ t (by dsimp [σ₀]; linarith) hs2.le hσ ht⟩
  have h_shift_dom : ∀ s₀ : ℂ, σ₀ < s₀.re → s₀.re < σ₂ →
      ∃ (r C_s : ℝ), 0 < r ∧ 0 < C_s ∧
        Metric.closedBall s₀ r ⊆ {s : ℂ | σ₀ < s.re ∧ s.re < σ₂} ∧
        ∀ z ∈ Metric.closedBall s₀ r, ∀ t : ℝ,
          ‖H_hyp κ ((σ₁ : ℂ) + I * (t : ℂ)) *
              ∏ j ∈ symNonZeroIdx k,
                riemannZeta (z - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ₁ : ℂ) + I * (t : ℂ)))‖ ≤
            C_s * ((1 + |t|) ^ (-(3 : ℝ) / 2)) := by
    intro s₀ hs₀_lo hs₀_hi
    let r : ℝ := min ((s₀.re - σ₀) / 2) ((σ₂ - s₀.re) / 2)
    have hr_pos : 0 < r := lt_min (by linarith) (by linarith)
    have hball_sub : Metric.closedBall s₀ r ⊆ {s : ℂ | σ₀ < s.re ∧ s.re < σ₂} := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hre_d := (Complex.abs_re_le_norm (z - s₀)).trans hz
      have hre_pair := abs_le.mp (by simpa using hre_d : |z.re - s₀.re| ≤ r)
      have hr1 : r ≤ (s₀.re - σ₀) / 2 := min_le_left _ _
      have hr2 : r ≤ (σ₂ - s₀.re) / 2 := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    let T_box : ℝ := 2 * (|s₀.im| + r + 1)
    have hT_pos : 2 ≤ T_box := by dsimp [T_box]; linarith [abs_nonneg s₀.im]
    let K_prod : Set (ℂ × ℝ) := (Metric.closedBall s₀ r) ×ˢ (Set.Icc (-T_box) T_box)
    have hKp_compact : IsCompact K_prod :=
      (ProperSpace.isCompact_closedBall s₀ r).prod isCompact_Icc
    let Φ : ℂ × ℝ → ℝ := fun p =>
      ‖H_hyp κ ((σ₁ : ℂ) + I * (p.2 : ℂ)) *
        ∏ j ∈ symNonZeroIdx k,
          riemannZeta (p.1 - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ₁ : ℂ) + I * (p.2 : ℂ)))‖
    have hΦ_cont : ContinuousOn Φ K_prod := by
      refine ContinuousOn.norm (ContinuousOn.mul ?_ ?_)
      · refine continuousOn_of_forall_continuousAt (fun p _ => ?_)
        have hmem : ((σ₁ : ℂ) + I * (p.2 : ℂ)) ∈ {w : ℂ | -1 < w.re ∧ w.re < (5 : ℝ) / 4} :=
          ⟨by simp; linarith, by simp; linarith [hδ_le_sixteenth]⟩
        exact ContinuousAt.comp (g := H_hyp κ) (f := fun q : ℂ × ℝ => (σ₁ : ℂ) + I * (q.2 : ℂ))
          (analyticOnNhd_H_hyp_strip hκ _ hmem).continuousAt
          (by fun_prop : Continuous (fun q : ℂ × ℝ => (σ₁ : ℂ) + I * (q.2 : ℂ))).continuousAt
      · refine continuousOn_finsetProd _ (fun j hj => ?_)
        refine continuousOn_of_forall_continuousAt (fun p hp => ?_)
        have hzW : 1 - δ / 2 < p.1.re ∧ p.1.re < 1 + δ / 2 := hball_sub hp.1
        have hne1 : p.1 - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ₁ : ℂ) + I * (p.2 : ℂ)) ≠ 1 := by
          intro hEq
          have hre := congrArg Complex.re hEq
          simp only [sub_re, mul_re, ofReal_re, add_re, ofReal_im, I_re, I_im,
            zero_mul, one_mul, add_zero, sub_zero, one_re] at hre
          have hσ₁_val : σ₁ = δ := rfl
          rw [hσ₁_val] at hre
          have hm1 : (1 : ℝ) ≤ |symShiftCoeff k j| := one_le_abs_symShiftCoeff hj
          by_cases hpos : 0 < symShiftCoeff k j
          · rw [abs_of_pos hpos] at hm1
            nlinarith [hzW.2, hδ_pos]
          · have hneg : symShiftCoeff k j < 0 :=
              lt_of_le_of_ne (not_lt.mp hpos) (Finset.mem_filter.mp hj).2
            rw [abs_of_neg hneg] at hm1
            nlinarith [hzW.1, hδ_pos]
        exact ContinuousAt.comp (g := riemannZeta)
          (f := fun q : ℂ × ℝ =>
            q.1 - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ₁ : ℂ) + I * (q.2 : ℂ)))
          (differentiableAt_riemannZeta hne1).continuousAt
          (by fun_prop : Continuous (fun q : ℂ × ℝ =>
            q.1 - ((symShiftCoeff k j : ℝ) : ℂ) * ((σ₁ : ℂ) + I * (q.2 : ℂ)))).continuousAt
    obtain ⟨p_max, _, hp_max⟩ := hKp_compact.exists_isMaxOn
      ⟨(s₀, 0), Metric.mem_closedBall_self hr_pos.le, by simp; linarith, by simp; linarith⟩
      hΦ_cont
    let C_box : ℝ := (Φ p_max + 1) * ((1 + T_box) ^ ((3 : ℝ) / 2))
    let C_large : ℝ :=
      8 * ((κ : ℝ) + 1) * (((4 / η + 10) * (((k : ℝ) + 2) ^ η) + 1) ^ (k + 1))
    refine ⟨r, max C_box C_large, hr_pos,
      lt_max_of_lt_right (by dsimp [C_large]; positivity), hball_sub, ?_⟩
    intro z hz t
    by_cases ht : |t| ≤ T_box
    · have hmem : (z, t) ∈ K_prod := ⟨hz, abs_le.mp ht⟩
      have hle : Φ (z, t) ≤ Φ p_max := hp_max hmem
      have hrp_ge : ((1 + T_box) ^ (-(3 : ℝ) / 2)) ≤ ((1 + |t|) ^ (-(3 : ℝ) / 2)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [abs_nonneg t]) (by linarith) (by norm_num)
      have hprod_one :
          ((1 + T_box) ^ ((3 : ℝ) / 2)) * ((1 + T_box) ^ (-(3 : ℝ) / 2)) = 1 := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      calc Φ (z, t) ≤ (Φ p_max + 1) * 1 := by
            have : 0 ≤ Φ (z, t) := norm_nonneg _
            linarith
        _ = C_box * ((1 + T_box) ^ (-(3 : ℝ) / 2)) := by
            dsimp [C_box]; rw [mul_assoc, hprod_one]
        _ ≤ C_box * ((1 + |t|) ^ (-(3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hrp_ge (by dsimp [C_box]; positivity)
        _ ≤ (max C_box C_large) * ((1 + |t|) ^ (-(3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · push Not at ht
      have hzW := hball_sub hz
      have hz_im : |z.im| ≤ |s₀.im| + r := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        have him := (Complex.abs_im_le_norm (z - s₀)).trans hz
        have htri : |z.im| - |s₀.im| ≤ |z.im - s₀.im| := abs_sub_abs_le_abs_sub z.im s₀.im
        simp at him; linarith
      have ht_ge : 2 * (|z.im| + 1) ≤ |t| := by dsimp [T_box] at ht; linarith
      have h0 := hprod_large z σ₁ t hzW.1.le hzW.2.le ⟨hδ_pos.le, le_refl _⟩ ht_ge
      exact h0.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨F_hu, hF_mero, hF_eq⟩ := exists_meromorphicContinuation_of_verticalMellin k hL_an
    (σ₀ := σ₀) (σ₁ := σ₁) (σ₂ := σ₂)
    hδ_pos (by dsimp [σ₀]; linarith) (by dsimp [σ₀]; linarith)
    (by dsimp [σ₂]; linarith) (by dsimp [σ₁, σ₂]; linarith) (by dsimp [σ₀, σ₁]; linarith)
    hH_strip hH_comp_mero hF_eq_int h0_int h_vert h_shift_dom
  refine ⟨F_hu, σ₀, by dsimp [σ₀]; linarith, hF_mero, fun s_B hs_B => ?_⟩
  obtain ⟨hsum, hint, htsum⟩ := hL_main s_B hs_B
  have hFeq : F_hu s_B = ∑' m : ℕ, shellDirichletCoeff k b (m + 1) * (((m + 1 : ℕ) : ℂ) ^ (-s_B)) := by
    rw [hF_eq s_B hs_B, lseries_eq_tsum_succ]
  exact ⟨hsum, hint, hFeq, hFeq.trans htsum⟩

end

end TruthMines.Results.BeyondEndoscopySymPower
