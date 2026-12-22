/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.UnitaryLog
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.FourFactorBCH
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Lipschitz remainder estimates for the actual exponential and unitary logarithm

The power-series estimate is noncommutative. The logarithm is Mathlib's
principal complex continuous functional calculus, on its cut-free unitary ball.
These bounds drive the quantitative local Federbush mean.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.LogMean

open scoped BigOperators Nat ContinuousFunctionalCalculus
open NormedSpace Set

noncomputable section

private theorem norm_pow_sub_pow_on_ball {A : Type*} [NormedRing A]
    {r : ℝ} (hr : 0 ≤ r) {x y : A} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (n : ℕ) :
    ‖x ^ (n+1) - y ^ (n+1)‖ ≤ (n+1 : ℝ) * r^n * ‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : x ^ (n+2) - y ^ (n+2) =
        x^(n+1) * (x-y) + (x^(n+1)-y^(n+1)) * y := by
      rw [show n+2 = (n+1)+1 by omega, pow_succ, pow_succ]
      noncomm_ring
    have hxp : ‖x^(n+1)‖ ≤ r^(n+1) :=
      (norm_pow_le' x (by omega : 0 < n+1)).trans (pow_le_pow_left₀ (norm_nonneg x) hx _)
    calc
      _ = ‖x^(n+1) * (x-y) + (x^(n+1)-y^(n+1)) * y‖ := congrArg norm h
      _ ≤ ‖x^(n+1) * (x-y)‖ + ‖(x^(n+1)-y^(n+1)) * y‖ := norm_add_le _ _
      _ ≤ r^(n+1)*‖x-y‖ + ((n+1:ℝ)*r^n*‖x-y‖)*r := by
        apply add_le_add
        · exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right hxp (norm_nonneg _))
        · exact (norm_mul_le ..).trans
            (mul_le_mul ih hy (norm_nonneg _) (by positivity))
      _ = _ := by push_cast; rw [pow_succ r n]; ring

private def analyticTail {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (a : ℕ → ℂ) (x : A) : A := ∑' n : ℕ, a n • x^(n+2)

private theorem coeff_norm_le_one (a : ℕ → ℂ)
    (ha : ∀ n : ℕ, ‖a n‖ * (n+2:ℝ) ≤ 1) (n : ℕ) :
    ‖a n‖ ≤ 1 :=
  (le_mul_of_one_le_right (norm_nonneg _) (by exact_mod_cast (by omega : 1 ≤ n+2) : 1 ≤ (n+2:ℝ))).trans (ha n)

private theorem series_tail_summable_norm {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] (a : ℕ → ℂ) (ha : ∀ n : ℕ, ‖a n‖ * (n+2:ℝ) ≤ 1)
    {x : A} {r : ℝ} (hx : ‖x‖ ≤ r) (hr : r < 1) :
    Summable (fun n : ℕ => ‖a n • x^(n+2)‖) := by
  have hr₀ := (norm_nonneg x).trans hx
  have hR := (summable_geometric_of_lt_one hr₀ hr).mul_right (r^2)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hR
  rw [norm_smul]
  calc
    _ ≤ 1 * r^(n+2) :=
      mul_le_mul (coeff_norm_le_one a ha n)
        ((norm_pow_le' x (by omega : 0 < n+2)).trans (pow_le_pow_left₀ (norm_nonneg x) hx _))
        (norm_nonneg _) zero_le_one
    _ = _ := by rw [one_mul, pow_add]

private theorem analyticTail_dist_le {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A]
    (a : ℕ → ℂ) (ha : ∀ n : ℕ, ‖a n‖ * (n+2:ℝ) ≤ 1)
    {r : ℝ} (hr : r < 1) {x y : A} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖analyticTail a x - analyticTail a y‖ ≤ (r / (1-r)) * ‖x-y‖ := by
  have hr₀ := (norm_nonneg x).trans hx
  have hX := (series_tail_summable_norm a ha hx hr).of_norm
  have hY := (series_tail_summable_norm a ha hy hr).of_norm
  let d := ‖x-y‖
  have hd (n : ℕ) : ‖a n • x^(n+2) - a n • y^(n+2)‖ ≤ r^n * (r*d) := by
    rw [← smul_sub, norm_smul]
    have hp : ‖x^(n+2)-y^(n+2)‖ ≤ (n+2:ℝ)*r^(n+1)*d := by
      simpa [d, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using
        norm_pow_sub_pow_on_ball hr₀ hx hy (n+1)
    calc
      _ ≤ ‖a n‖ * ((n+2:ℝ)*r^(n+1)*d) :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = (‖a n‖ * (n+2:ℝ)) * (r^n * (r*d)) := by rw [pow_succ]; ring
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (ha n) (by dsimp [d]; positivity)
  have hB := (summable_geometric_of_lt_one hr₀ hr).mul_right (r*d)
  have hD := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hd hB
  unfold analyticTail
  rw [← hX.tsum_sub hY]
  calc
    _ ≤ ∑' n : ℕ, ‖a n • x^(n+2) - a n • y^(n+2)‖ := norm_tsum_le_tsum_norm hD
    _ ≤ ∑' n : ℕ, r^n * (r*d) := hD.tsum_le_tsum hd hB
    _ = _ := by rw [tsum_mul_right, tsum_geometric_of_lt_one hr₀ hr]; simp [d, div_eq_mul_inv, mul_assoc, mul_left_comm]

private def expCoeffs (n : ℕ) : ℂ := (Nat.factorial (n+2) : ℂ)⁻¹

private theorem expCoeffs_bound (n : ℕ) : ‖expCoeffs n‖ * (n+2:ℝ) ≤ 1 := by
  rw [expCoeffs, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  exact (div_le_one (by positivity)).2 (by exact_mod_cast Nat.self_le_factorial (n+2))

private theorem exp_eq_linear_add_tail {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (x : A) : NormedSpace.exp x = 1 + x + analyticTail expCoeffs x := by
  have h := (NormedSpace.expSeries_summable' (𝕂 := ℂ) x).sum_add_tsum_nat_add 2
  rw [NormedSpace.exp_eq_tsum ℂ]
  change (∑' n : ℕ, (n !⁻¹ : ℂ) • x ^ n) = _
  rw [← h]
  simp [analyticTail, expCoeffs, Finset.sum_range_succ]

/-- The nonlinear part of the Banach algebra exponential is Lipschitz of order r. -/
theorem norm_exp_sub_exp_sub_linear_le {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {r : ℝ} (hr : r < 1) {x y : A}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖NormedSpace.exp x - NormedSpace.exp y - (x-y)‖ ≤ (r / (1-r)) * ‖x-y‖ := by
  have he : NormedSpace.exp x - NormedSpace.exp y - (x-y) =
      analyticTail expCoeffs x - analyticTail expCoeffs y := by
    rw [exp_eq_linear_add_tail, exp_eq_linear_add_tail]
    abel
  rw [he]
  exact analyticTail_dist_le expCoeffs expCoeffs_bound hr hx hy

private def logCoeffs (n : ℕ) : ℂ :=
  (-1 : ℂ)^((n+2)+1) / (n+2 : ℝ)

private theorem logCoeffs_bound (n : ℕ) : ‖logCoeffs n‖ * (n+2:ℝ) ≤ 1 := by
  unfold logCoeffs
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_real]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact le_of_eq (div_mul_cancel₀ _ (by positivity))

private theorem complex_log_eq_linear_add_tail {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.log (1+z) = z + analyticTail logCoeffs z := by
  have hs := Complex.hasSum_taylorSeries_log hz
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, analyticTail, logCoeffs,
    smul_eq_mul]
  simp only [Nat.cast_add, Nat.cast_ofNat, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_ofNat]
  simp [add_comm]
  apply tsum_congr
  intro n
  simp only [div_eq_mul_inv]
  ring

/-- Use the standard Mathlib principal functional calculus, not a second
independently chosen matrix logarithm. -/
private theorem cfc_log_eq_linear_add_tail {A : Type*} [CStarAlgebra A]
    (u : unitary A) {r : ℝ} (hr : r < 1) (hu : ‖(u : A)-1‖ ≤ r) :
    cfc Complex.log (u : A) = (u : A)-1 + analyticTail logCoeffs ((u : A)-1) := by
  let a := (u : A)
  let S := spectrum ℂ a
  have ha : IsStarNormal a := inferInstanceAs (IsStarNormal (u : A))
  let Z : C(S, ℂ) := ⟨fun z => (z : ℂ)-1, by fun_prop⟩
  have haZ : cfcHom ha Z = a-1 := by
    have h0 : Continuous (fun z : ℂ => z-1) := by fun_prop
    calc
      cfcHom ha Z = cfc (fun z : ℂ => z-1) a := (cfc_apply _ _ ha h0.continuousOn).symm
      _ = a-1 := by
        rw [cfc_sub (fun z : ℂ => z) (fun _ => 1) a, cfc_id' ℂ a]
        change a - cfc (1 : ℂ → ℂ) a = _
        rw [cfc_one ℂ a]
  have hZ : ‖Z‖ ≤ r := by
    rw [← norm_cfcHom a Z ha, haZ]
    exact hu
  have hslit : S ⊆ Complex.slitPlane := by
    apply (Unitary.spectrum_subset_slitPlane_iff_norm_lt_two u.2).2
    exact hu.trans_lt (hr.trans (by norm_num))
  let L : C(S, ℂ) := ⟨fun z => Complex.log z,
    (continuousOn_iff_continuous_domRestrict.mp fun z hz =>
      (continuousAt_clog (hslit hz)).continuousWithinAt)⟩
  have hT := (series_tail_summable_norm logCoeffs logCoeffs_bound hZ hr).of_norm
  have hL : L = Z + analyticTail logCoeffs Z := by
    ext z
    have hz : ‖(z : ℂ)-1‖ < 1 := ((ContinuousMap.norm_coe_le_norm Z z).trans hZ).trans_lt hr
    change Complex.log (z : ℂ) = (z : ℂ)-1 +
      ((ContinuousMap.evalCLM ℂ z) (analyticTail logCoeffs Z))
    unfold analyticTail
    rw [ContinuousLinearMap.map_tsum _ hT]
    have hg := complex_log_eq_linear_add_tail hz
    rw [show 1+((z : ℂ)-1) = (z : ℂ) by ring] at hg
    rw [hg]
    congr 1
  have eval : cfc Complex.log a = cfcHom ha L := by
    exact cfc_apply Complex.log a ha (fun z hz => (continuousAt_clog (hslit hz)).continuousWithinAt)
  rw [eval, hL, map_add, haZ]
  change a-1 + cfcL ha (analyticTail logCoeffs Z) = _
  unfold analyticTail
  rw [ContinuousLinearMap.map_tsum _ hT]
  congr 1
  apply tsum_congr
  intro n
  change (cfcHom ha) (logCoeffs n • Z ^ (n+2)) = _
  rw [map_smul, map_pow, haZ]

/-- The nonlinear part of the canonical unitary logarithm is Lipschitz of order r. -/
theorem norm_log_sub_log_sub_linear_le {A : Type*} [CStarAlgebra A]
    (u v : unitary A) {r : ℝ} (hr : r < 1) (hu : ‖(u : A)-1‖ ≤ r)
    (hv : ‖(v : A)-1‖ ≤ r) :
    ‖cfc Complex.log (u : A) - cfc Complex.log (v : A) - ((u : A) - (v : A))‖ ≤
      (r/(1-r)) * ‖(u : A) - (v : A)‖ := by
  have eq : cfc Complex.log (u : A) - cfc Complex.log (v : A) - ((u : A)-(v : A)) =
      analyticTail logCoeffs ((u : A)-1) - analyticTail logCoeffs ((v : A)-1) := by
    rw [cfc_log_eq_linear_add_tail u hr hu, cfc_log_eq_linear_add_tail v hr hv]
    abel
  rw [eq]
  simpa only [sub_sub_sub_cancel_right] using analyticTail_dist_le logCoeffs logCoeffs_bound hr hu hv


/-- A geometric majorant for the exponential in a norm ball. -/
theorem norm_exp_sub_one_le_geometric {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {r : ℝ} (hr : r < 1) {x : A}
    (hx : ‖x‖ ≤ r) : ‖exp x - 1‖ ≤ r/(1-r) := by
  have hr₀ := (norm_nonneg x).trans hx
  have hp : ‖exp x - 1 - x‖ ≤ (r/(1-r))*‖x‖ := by
    simpa using norm_exp_sub_exp_sub_linear_le hr hx (y := (0 : A)) (by simpa)
  calc
    ‖exp x - 1‖ = ‖(exp x - 1 - x) + x‖ := by rw [sub_add_cancel]
    _ ≤ ‖exp x - 1 - x‖ + ‖x‖ := norm_add_le _ _
    _ ≤ (r/(1-r))*r + r := add_le_add
        (hp.trans (mul_le_mul_of_nonneg_left hx (by positivity))) hx
    _ = _ := by field_simp; ring

/-- A uniform Lipschitz estimate for the exponential in a norm ball. -/
theorem norm_exp_sub_exp_le_geometric {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {r : ℝ} (hr : r < 1) {x y : A}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖exp x - exp y‖ ≤ (1-r)⁻¹ * ‖x-y‖ := by
  have h := norm_exp_sub_exp_sub_linear_le hr hx hy
  calc
    _ = ‖(exp x - exp y - (x-y)) + (x-y)‖ := by rw [sub_add_cancel]
    _ ≤ ‖exp x - exp y - (x-y)‖ + ‖x-y‖ := norm_add_le _ _
    _ ≤ r/(1-r)*‖x-y‖ + ‖x-y‖ := add_le_add h le_rfl
    _ = _ := by field_simp; ring

/-- The principal logarithm and exponential cancel on skew-adjoint elements below the cut. -/
theorem cfc_log_exp_of_skew {A : Type*} [CStarAlgebra A]
    [NormOneClass A] {X : A}
    (hX : star X = -X) (hsmall : ‖X‖ < Real.pi) : cfc Complex.log (exp X) = X := by
  have hnormal : IsStarNormal X := by
    rw [isStarNormal_iff, commute_iff_eq, hX, neg_mul, mul_neg]
  have him (z : ℂ) (hz : z ∈ spectrum ℂ X) : |z.im| < Real.pi :=
    (Complex.abs_im_le_norm z).trans_lt ((spectrum.norm_le_norm_of_mem hz).trans_lt hsmall)
  have hcont : ContinuousOn Complex.log (Complex.exp '' (spectrum ℂ X)) := by
    rintro _ ⟨z,hz,rfl⟩
    have hh := abs_lt.mp (him z hz)
    have he : Complex.exp z ∈ Complex.slitPlane := by
      have hmod : toIocMod Real.two_pi_pos (-Real.pi) z.im = z.im :=
        (toIocMod_eq_self Real.two_pi_pos).2 ⟨hh.1, by linarith [hh.2]⟩
      rw [Complex.exp_mem_slitPlane, hmod]
      exact ne_of_lt hh.2
    exact (continuousAt_clog he).continuousWithinAt
  rw [← CFC.complex_exp_eq_normedSpace_exp hnormal, ← cfc_comp' Complex.log Complex.exp X hcont
    Complex.continuous_exp.continuousOn hnormal]
  calc
    _ = cfc (id : ℂ → ℂ) X := by
      apply cfc_congr
      intro z hz
      exact Complex.log_exp (abs_lt.mp (him z hz)).1 (abs_lt.mp (him z hz)).2.le
    _ = X := cfc_id ℂ X hnormal


/-- Operator-norm Lipschitz bound for the principal log on a small unitary ball. -/
theorem norm_log_sub_le_geometric {A : Type*} [CStarAlgebra A]
    (u v : unitary A) {r : ℝ} (hr : r < 1) (hu : ‖(u : A)-1‖ ≤ r)
    (hv : ‖(v : A)-1‖ ≤ r) :
    ‖cfc Complex.log (u : A) - cfc Complex.log (v : A)‖ ≤ (1-r)⁻¹*‖(u : A)-(v : A)‖ := by
  have he := norm_log_sub_log_sub_linear_le u v hr hu hv
  calc
    _ = ‖(cfc Complex.log (u : A) - cfc Complex.log (v : A) - ((u : A)-(v : A))) +
      ((u : A)-(v : A))‖ := by rw [sub_add_cancel]
    _ ≤ ‖cfc Complex.log (u : A) - cfc Complex.log (v : A) - ((u : A)-(v : A))‖ +
      ‖(u : A)-(v : A)‖ := norm_add_le _ _
    _ ≤ (r/(1-r))*‖(u : A)-(v : A)‖+‖(u : A)-(v : A)‖ := add_le_add he le_rfl
    _ = _ := by field_simp; ring

/-- Scalar geometric majorant for the norm of the principal unitary log. -/
theorem norm_unitary_log_le_geometric {A : Type*} [CStarAlgebra A]
    (u : unitary A) {r : ℝ} (hr : r < 1) (hu : ‖(u : A)-1‖ ≤ r) :
    ‖cfc Complex.log (u : A)‖ ≤ r/(1-r) := by
  have hp : (0:ℝ) ≤ r := (norm_nonneg _).trans hu
  have hl : cfc Complex.log (1 : A) = 0 := by simp
  have h := norm_log_sub_le_geometric u (1 : unitary A) hr hu (by simpa using hp)
  change ‖cfc Complex.log (u : A)-cfc Complex.log (1 : A)‖ ≤ (1-r)⁻¹*‖(u : A)-1‖ at h
  rw [hl,sub_zero] at h
  calc
    _ ≤ (1-r)⁻¹*‖(u : A)-1‖ := h
    _ ≤ (1-r)⁻¹*r := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by rw [div_eq_mul_inv,mul_comm]

/-- Two-factor specialization of the existing four-factor cubic BCH estimate. -/
theorem two_factor_log_bch_of_skew {A : Type*} [CStarAlgebra A] [Nontrivial A]
    (X Y : A) (hx : star X = -X) (hy : star Y = -Y)
    (hs : ‖X‖+‖Y‖ ≤ 1/2) :
    ‖cfc Complex.log (exp X * exp Y) - (X+Y) - (1/2 : ℝ) • (X*Y-Y*X)‖ ≤
      3*(‖X‖+‖Y‖)^3 := by
  let BX : selfAdjoint A := ⟨(-Complex.I) • X, by change star ((-Complex.I) • X) = (-Complex.I) • X; rw [star_smul,hx]; simp⟩
  let BY : selfAdjoint A := ⟨(-Complex.I) • Y, by change star ((-Complex.I) • Y) = (-Complex.I) • Y; rw [star_smul,hy]; simp⟩
  have hX : Complex.I • (BX : A) = X := by simp [BX,smul_smul]
  have hY : Complex.I • (BY : A) = Y := by simp [BY,smul_smul]
  have hnX : ‖(BX : A)‖ = ‖X‖ := by simp [BX,norm_smul]
  have hnY : ‖(BY : A)‖ = ‖Y‖ := by simp [BY,norm_smul]
  have hB : ‖(BX : A)‖ + ‖(BY : A)‖ + ‖((0 : selfAdjoint A) : A)‖ +
      ‖((0 : selfAdjoint A) : A)‖ ≤ 1/2 := by simpa [hnX,hnY] using hs
  simpa [commutatorQuadraticFour,selfAdjoint.expUnitary_coe,hX,hY,hnX,hnY] using
    (four_factor_principal_log_bch BX BY 0 0 hB).2

end

end TruthMines.Core.MeasureTheory.GaugeTheory.LogMean
