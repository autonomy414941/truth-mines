/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.GammaVerticalBounds
public import TruthMines.Core.NumberTheory.Analytic.ZetaRightHalfPlane

/-! # Classical uniform vertical strip bounds for Riemann zeta

This combines the complex Euler–Maclaurin continuation, the Gamma factor and
functional equation, and the classical de la Vallée Poussin product inequality to
give polynomial growth on every finite vertical strip away from bounded imaginary
part, and a polynomial inverse bound on the closed right half-plane strip near
Re(s)=1. No zero-free statement inside the critical strip is used.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Analytic.ZetaVerticalBounds

open Complex Filter MeasureTheory Set
open scoped BigOperators Topology Interval ComplexConjugate
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE

noncomputable section

/-- Uniform polynomial vertical bound on `riemannZeta s` on `[a, b]` for `|Im(s)| ≥ 1`. -/
theorem exists_riemannZeta_vertical_strip_bound (a b : ℝ) (_hab : a ≤ b) :
    ∃ (C M : ℝ), 0 < C ∧ 0 ≤ M ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
        ‖riemannZeta s‖ ≤ C * ((1 + |s.im|) ^ M) := by
  let B_hi : ℝ := max (max b 2) (1 - a)
  have hB_hi_ge : (1 / 2 : ℝ) ≤ B_hi := by
    dsimp [B_hi]; exact le_trans (by norm_num) ((le_max_right b 2).trans (le_max_left _ _))
  have hsum_trap : Summable (fun n : ℕ => ((1 : ℝ) / 6) * (((n : ℝ) + 1) ^ (-(3 : ℝ) / 2))) := by
    have hp : Summable (fun n : ℕ => ((n : ℝ) ^ (-(3 : ℝ) / 2))) :=
      (Real.summable_nat_rpow (p := -(3 : ℝ) / 2)).mpr (by norm_num)
    simpa [Nat.cast_add, Nat.cast_one] using ((summable_nat_add_iff 1).mpr hp).mul_left ((1 : ℝ) / 6)
  let S_trap : ℝ := ∑' n : ℕ, ((1 : ℝ) / 6) * (((n : ℝ) + 1) ^ (-(3 : ℝ) / 2))
  have hS_trap_nonneg : 0 ≤ S_trap := tsum_nonneg (fun n => by positivity)
  have h_right : ∀ z : ℂ, -(1 : ℝ) / 2 ≤ z.re → z.re ≤ B_hi → 1 ≤ |z.im| →
      ‖riemannZeta z‖ ≤ (2 + ((B_hi + 2) ^ 2) * (1 + S_trap)) * ((1 + |z.im|) ^ (2 : ℝ)) := by
    intro z hz_lo hz_hi hz_im
    have hz_ne1 : z ≠ 1 := by
      intro h; have : |z.im| = 0 := by rw [h]; simp
      linarith
    have hz_sub_ge1 : (1 : ℝ) ≤ ‖z - 1‖ := by
      calc (1 : ℝ) ≤ |z.im| := hz_im
        _ = |(z - 1).im| := by simp
        _ ≤ ‖z - 1‖ := Complex.abs_im_le_norm (z - 1)
    have htrap := zetaMulSubOne_eq_trapezoid (s := z) (by linarith)
    rw [zetaMulSubOne_eq_of_ne hz_ne1] at htrap
    have hterm_le : ∀ n : ℕ,
        ‖trapezoidTerm n z‖ ≤ ((1 : ℝ) / 6) * (((n : ℝ) + 1) ^ (-(3 : ℝ) / 2)) := by
      intro n
      refine (norm_trapezoidTerm_le n (by linarith)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
    have hnorm_sum : Summable (fun n : ℕ => ‖trapezoidTerm n z‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsum_trap
    have htsum_le : ‖∑' n : ℕ, trapezoidTerm n z‖ ≤ S_trap :=
      (norm_tsum_le_tsum_norm hnorm_sum).trans (Summable.tsum_le_tsum hterm_le hnorm_sum hsum_trap)
    have hnorm_z : ‖z‖ ≤ (B_hi + 1) * (1 + |z.im|) := by
      have hre_abs : |z.re| ≤ B_hi + 1 := by rw [abs_le]; constructor <;> linarith
      calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        _ ≤ (B_hi + 1) + (B_hi + 1) * |z.im| := by nlinarith [abs_nonneg z.im, hB_hi_ge]
        _ = (B_hi + 1) * (1 + |z.im|) := by ring
    have hnorm_z1 : ‖z + 1‖ ≤ (B_hi + 2) * (1 + |z.im|) := by
      calc ‖z + 1‖ ≤ ‖z‖ + 1 := by simpa using norm_add_le z (1 : ℂ)
        _ ≤ (B_hi + 1) * (1 + |z.im|) + (1 + |z.im|) := by linarith [abs_nonneg z.im]
        _ = (B_hi + 2) * (1 + |z.im|) := by ring
    have hmul_le : ‖(z - 1) * riemannZeta z‖ ≤
        1 + ‖z - 1‖ * ((1 : ℝ) / 2 + ‖z‖ * ‖z + 1‖ * S_trap) := by
      rw [htrap]
      have hrew : (1 : ℂ) + (z - 1) / 2 + (z * (z + 1) * (z - 1) / 2) * (∑' n : ℕ, trapezoidTerm n z) =
          1 + (z - 1) * ((1 / 2 : ℂ) + (z * (z + 1) / 2) * (∑' n : ℕ, trapezoidTerm n z)) := by ring
      rw [hrew]
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul]
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, norm_one, Complex.norm_ofNat, norm_mul, norm_div, norm_mul, Complex.norm_ofNat]
      have hhalf_le : ‖z‖ * ‖z + 1‖ / 2 ≤ ‖z‖ * ‖z + 1‖ := by
        nlinarith [mul_nonneg (norm_nonneg z) (norm_nonneg (z + 1))]
      exact add_le_add le_rfl (mul_le_mul hhalf_le htsum_le (norm_nonneg _) (by positivity))
    rw [norm_mul, mul_comm ‖z - 1‖] at hmul_le
    have hpos1 : 0 < ‖z - 1‖ := lt_of_lt_of_le zero_lt_one hz_sub_ge1
    have hdiv : ‖riemannZeta z‖ ≤ (1 + ‖z - 1‖ * ((1 : ℝ) / 2 + ‖z‖ * ‖z + 1‖ * S_trap)) / ‖z - 1‖ :=
      (le_div_iff₀ hpos1).mpr hmul_le
    have h1_inv : (1 : ℝ) / ‖z - 1‖ ≤ 1 := div_le_one_of_le₀ hz_sub_ge1 (norm_nonneg _)
    have hprod_zz1 : ‖z‖ * ‖z + 1‖ ≤ ((B_hi + 2) ^ 2) * ((1 + |z.im|) ^ 2) := by
      have h1 : ‖z‖ ≤ (B_hi + 2) * (1 + |z.im|) := by
        nlinarith [hnorm_z, abs_nonneg z.im]
      calc ‖z‖ * ‖z + 1‖ ≤ ((B_hi + 2) * (1 + |z.im|)) * ((B_hi + 2) * (1 + |z.im|)) :=
            mul_le_mul h1 hnorm_z1 (norm_nonneg _) (by positivity)
        _ = ((B_hi + 2) ^ 2) * ((1 + |z.im|) ^ 2) := by ring
    rw [Real.rpow_two]
    calc ‖riemannZeta z‖
        ≤ (1 + ‖z - 1‖ * ((1 : ℝ) / 2 + ‖z‖ * ‖z + 1‖ * S_trap)) / ‖z - 1‖ := hdiv
      _ = 1 / ‖z - 1‖ + (1 : ℝ) / 2 + (‖z‖ * ‖z + 1‖) * S_trap := by
          field_simp [hpos1.ne']; ring
      _ ≤ 1 + (1 : ℝ) / 2 + (((B_hi + 2) ^ 2) * ((1 + |z.im|) ^ 2)) * S_trap := by gcongr
      _ ≤ (2 + ((B_hi + 2) ^ 2) * (1 + S_trap)) * ((1 + |z.im|) ^ 2) := by
          have : (1 : ℝ) ≤ (1 + |z.im|) ^ 2 := by nlinarith [abs_nonneg z.im]
          nlinarith [hS_trap_nonneg, sq_nonneg (B_hi + 2)]
  obtain ⟨_, C_G, M_G, _, hCG_pos, hMG_nonneg, hG_bnd⟩ :=
    exists_gamma_strip_exp_bounds (a := (1 / 2 : ℝ)) (b := B_hi) (by norm_num) hB_hi_ge
  let C_R : ℝ := 2 + ((B_hi + 2) ^ 2) * (1 + S_trap)
  have hCR_pos : 0 < C_R := by dsimp [C_R]; nlinarith [hS_trap_nonneg, hB_hi_ge]
  let C_tot : ℝ := max C_R (2 * C_G * C_R)
  let M_tot : ℝ := M_G + 2
  refine ⟨C_tot, M_tot, lt_max_of_lt_left hCR_pos, by dsimp [M_tot]; positivity, ?_⟩
  intro s hsa hsb hsim
  have h1y : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
  by_cases hs_half : -(1 : ℝ) / 2 ≤ s.re
  · have hsb' : s.re ≤ B_hi := hsb.trans ((le_max_left b 2).trans (le_max_left _ _))
    calc ‖riemannZeta s‖
        ≤ C_R * ((1 + |s.im|) ^ (2 : ℝ)) := h_right s hs_half hsb' hsim
      _ ≤ C_tot * ((1 + |s.im|) ^ M_tot) :=
          mul_le_mul (le_max_left _ _)
            (Real.rpow_le_rpow_of_exponent_le h1y (by dsimp [M_tot]; linarith))
            (by positivity) (lt_max_of_lt_left hCR_pos).le
  · let w : ℂ := 1 - s
    have hw_lo : (1 / 2 : ℝ) ≤ w.re := by dsimp [w]; simp; linarith
    have hw_hi : w.re ≤ B_hi := by
      have : 1 - a ≤ B_hi := le_max_right _ _
      dsimp [w]; simp; linarith
    have hw_im : |w.im| = |s.im| := by dsimp [w]; simp
    have hw_not_neg_nat : ∀ n : ℕ, w ≠ -(n : ℂ) := by
      intro n hn
      have : w.re = -(n : ℝ) := by rw [hn]; simp
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_ne1 : w ≠ 1 := by
      intro h
      have : w.im = 0 := by rw [h]; simp
      rw [this, abs_zero] at hw_im
      linarith
    have hfe := riemannZeta_one_sub (s := w) hw_not_neg_nat hw_ne1
    have h1w : 1 - w = s := by dsimp [w]; ring
    rw [h1w] at hfe
    rw [hfe, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have h2pi_le : ‖((2 : ℂ) * (Real.pi : ℂ)) ^ (-w)‖ ≤ 1 := by
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      rw [show ((2 : ℂ) * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos]
      have hgt1 : (1 : ℝ) ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
      exact Real.rpow_le_one_of_one_le_of_nonpos hgt1 (by simp; linarith)
    have hcos_le : ‖Complex.cos ((Real.pi : ℂ) * w / 2)‖ ≤ Real.exp ((Real.pi / 2) * |s.im|) := by
      rw [Complex.cos, norm_div, Complex.norm_ofNat, neg_mul]
      have he1 : ‖Complex.exp (((Real.pi : ℂ) * w / 2) * I)‖ ≤
          Real.exp ((Real.pi / 2) * |s.im|) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have hre1 : (((Real.pi : ℂ) * w / 2) * I).re = -(Real.pi / 2) * w.im := by
          simp [mul_div_assoc]; ring
        rw [hre1, ← hw_im]
        calc -(Real.pi / 2) * w.im ≤ |-(Real.pi / 2) * w.im| := le_abs_self _
          _ = (Real.pi / 2) * |w.im| := by
              rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < Real.pi / 2)]
      have he2 : ‖Complex.exp (-(((Real.pi : ℂ) * w / 2) * I))‖ ≤
          Real.exp ((Real.pi / 2) * |s.im|) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have hre2 : (-(((Real.pi : ℂ) * w / 2) * I)).re = (Real.pi / 2) * w.im := by
          simp [mul_div_assoc]; ring
        rw [hre2, ← hw_im]
        calc (Real.pi / 2) * w.im ≤ |(Real.pi / 2) * w.im| := le_abs_self _
          _ = (Real.pi / 2) * |w.im| := by
              rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
      have hadd : ‖Complex.exp (((Real.pi : ℂ) * w / 2) * I) +
          Complex.exp (-(((Real.pi : ℂ) * w / 2) * I))‖ ≤
          2 * Real.exp ((Real.pi / 2) * |s.im|) := by
        have := (norm_add_le
          (Complex.exp (((Real.pi : ℂ) * w / 2) * I))
          (Complex.exp (-(((Real.pi : ℂ) * w / 2) * I)))).trans (add_le_add he1 he2)
        linarith
      exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith [hadd])
    have hGw_hi : ‖Gamma w‖ ≤ C_G * ((1 + |s.im|) ^ M_G) * Real.exp (-(Real.pi / 2) * |s.im|) := by
      simpa [hw_im] using (hG_bnd w hw_lo hw_hi).2
    have hzw_hi : ‖riemannZeta w‖ ≤ C_R * ((1 + |s.im|) ^ (2 : ℝ)) := by
      simpa [hw_im] using h_right w (by linarith) hw_hi (by rwa [hw_im])
    have hexp_cancel :
        Real.exp (-(Real.pi / 2) * |s.im|) * Real.exp ((Real.pi / 2) * |s.im|) = 1 := by
      rw [← Real.exp_add]; simp
    have hM_def : M_tot = M_G + 2 := rfl
    calc 2 * ‖((2 : ℂ) * (Real.pi : ℂ)) ^ (-w)‖ * ‖Gamma w‖ *
          ‖Complex.cos ((Real.pi : ℂ) * w / 2)‖ * ‖riemannZeta w‖
        ≤ 2 * 1 * (C_G * ((1 + |s.im|) ^ M_G) * Real.exp (-(Real.pi / 2) * |s.im|)) *
            Real.exp ((Real.pi / 2) * |s.im|) * (C_R * ((1 + |s.im|) ^ (2 : ℝ))) := by
          refine mul_le_mul ?_ hzw_hi (norm_nonneg _) (by positivity)
          refine mul_le_mul ?_ hcos_le (norm_nonneg _) (by positivity)
          refine mul_le_mul ?_ hGw_hi (norm_nonneg _) (by positivity)
          nlinarith [norm_nonneg (((2 : ℂ) * (Real.pi : ℂ)) ^ (-w))]
      _ = (2 * C_G * C_R) * (((1 + |s.im|) ^ M_G) * ((1 + |s.im|) ^ (2 : ℝ))) *
            (Real.exp (-(Real.pi / 2) * |s.im|) * Real.exp ((Real.pi / 2) * |s.im|)) := by
          ring
      _ = (2 * C_G * C_R) * ((1 + |s.im|) ^ M_tot) := by
          rw [hexp_cancel, mul_one, hM_def, Real.rpow_add (by positivity)]
      _ ≤ C_tot * ((1 + |s.im|) ^ M_tot) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Classical de la Vallée Poussin polynomial vertical bound on `‖(zetaMulSubOne s)⁻¹‖` for
`1 ≤ Re(s) ≤ 6` (using `DirichletCharacter.norm_LFunction_product_ge_one` with shift
`ε = c₀ (1 + |Im s|)⁻ᴬ`). -/
lemma exists_inv_zetaMulSubOne_vertical_bound :
    ∃ (C M : ℝ), 0 < C ∧ 0 ≤ M ∧
      ∀ s : ℂ, (1 : ℝ) ≤ s.re → s.re ≤ 6 →
        ‖(zetaMulSubOne s)⁻¹‖ ≤ C * ((1 + |s.im|) ^ M) := by
  let K_box : Set ℂ := Metric.closedBall (0 : ℂ) 10 ∩ {s : ℂ | (1 : ℝ) ≤ s.re}
  have hK_compact : IsCompact K_box :=
    (isCompact_closedBall (0 : ℂ) 10).inter_right (isClosed_le continuous_const continuous_re)
  have hZ_ne : ∀ s ∈ K_box, zetaMulSubOne s ≠ 0 := by
    intro s hs
    rcases eq_or_ne s 1 with rfl | hs1
    · rw [zetaMulSubOne_one]; exact one_ne_zero
    · rw [zetaMulSubOne_eq_of_ne hs1]
      exact mul_ne_zero (sub_ne_zero.mpr hs1) (riemannZeta_ne_zero_of_one_le_re hs.2)
  have hZinv_cont : ContinuousOn (fun s : ℂ => (zetaMulSubOne s)⁻¹) K_box :=
    continuous_zetaMulSubOne.continuousOn.inv₀ hZ_ne
  obtain ⟨s_max, _, hs_max⟩ :=
    hK_compact.exists_isMaxOn ⟨(1 : ℂ), by simp [K_box]⟩ hZinv_cont.norm
  let M_box : ℝ := ‖(zetaMulSubOne s_max)⁻¹‖ + 2
  have h_ge2 : ∀ s : ℂ, 2 ≤ s.re → (1 : ℝ) / 2 ≤ ‖zetaMulSubOne s‖ := by
    intro s hs2
    have hs1 : 1 < s.re := by linarith
    have hs_ne1 : s ≠ 1 := by intro h; rw [h] at hs1; simp at hs1
    have hmul := DirichletCharacter.LSeries.mul_mu_eq_one (1 : DirichletCharacter ℂ 1) hs1
    have hmu :
        ‖LSeries ((fun n : ℕ => (1 : DirichletCharacter ℂ 1) n) *
          fun n => (ArithmeticFunction.moebius n : ℂ)) s‖ ≤ 2 := by
      have hterm (n : ℕ) :
          ‖LSeries.term ((fun n : ℕ => (1 : DirichletCharacter ℂ 1) n) *
            fun n => (ArithmeticFunction.moebius n : ℂ)) s n‖ ≤ 1 / (n : ℝ) ^ 2 := by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · rw [LSeries.norm_term_eq, ite_eq_right hn, Pi.mul_apply, norm_mul]
          have h1 := (1 : DirichletCharacter ℂ 1).norm_le_one n
          have h2 : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          have hnum : ‖(1 : DirichletCharacter ℂ 1) n‖ * ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 :=
            by nlinarith [norm_nonneg ((1 : DirichletCharacter ℂ 1) n),
              norm_nonneg (ArithmeticFunction.moebius n : ℂ)]
          have hden : ((n : ℝ) ^ (2 : ℝ)) ≤ (n : ℝ) ^ s.re :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hs2
          rw [← Real.rpow_ofNat]
          exact div_le_div₀ zero_le_one hnum (by positivity) hden
      refine (tsum_of_norm_bounded hasSum_zeta_two hterm).trans ?_
      nlinarith [Real.pi_lt_d2, Real.pi_pos]
    rw [← DirichletCharacter.LFunction_eq_LSeries (1 : DirichletCharacter ℂ 1) hs1] at hmul
    have hL : (1 : ℝ) / 2 ≤ ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s‖ := by
      have := congrArg norm hmul
      rw [norm_mul, norm_one] at this
      nlinarith [norm_nonneg (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s)]
    rw [DirichletCharacter.LFunction_modOne_eq] at hL
    rw [zetaMulSubOne_eq_of_ne hs_ne1, norm_mul]
    have h1 : 1 ≤ ‖s - 1‖ := by
      have := Complex.re_le_norm (s - 1)
      simp only [sub_re, one_re] at this; linarith
    exact hL.trans (le_mul_of_one_le_left (norm_nonneg _) h1)
  obtain ⟨C₁, M₁, hC₁_pos, hM₁_nonneg, hZ_strip⟩ :=
    exists_riemannZeta_vertical_strip_bound (1 / 2) 3 (by norm_num)
  let N : ℝ := M₁ + 1
  have hN_ge1 : (1 : ℝ) ≤ N := by dsimp [N]; linarith
  let K₁ : ℝ := C₁ * ((3 : ℝ) ^ N) + 4
  have hK₁_gt1 : (1 : ℝ) < K₁ := by
    have : (0 : ℝ) < C₁ * ((3 : ℝ) ^ N) := by positivity
    dsimp [K₁]; linarith
  let A : ℝ := 8 * N + 8
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let c₁ : ℝ := ((8 * K₁) ^ (-(1 : ℝ) / 4))
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  let c₀ : ℝ := min (1 / 2) ((c₁ / (8 * K₁)) ^ (4 : ℕ))
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by positivity)
  have hc₀_le_half : c₀ ≤ (1 / 2 : ℝ) := min_le_left _ _
  have hc₀_small : 4 * K₁ * c₀ ≤ (1 / 2 : ℝ) * c₁ * (c₀ ^ ((3 : ℝ) / 4)) := by
    have hq : c₀ ^ ((1 : ℝ) / 4) ≤ c₁ / (8 * K₁) := by
      have hle : c₀ ≤ (c₁ / (8 * K₁)) ^ (4 : ℕ) := min_le_right _ _
      have hr := Real.rpow_le_rpow hc₀_pos.le hle (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ c₁ / (8 * K₁))] at hr
      simpa using hr
    have hsplit : c₀ = (c₀ ^ ((1 : ℝ) / 4)) * (c₀ ^ ((3 : ℝ) / 4)) := by
      rw [← Real.rpow_add hc₀_pos]; norm_num
    have hK_ne : K₁ ≠ 0 := (zero_lt_one.trans hK₁_gt1).ne'
    calc 4 * K₁ * c₀ = 4 * K₁ * ((c₀ ^ ((1 : ℝ) / 4)) * (c₀ ^ ((3 : ℝ) / 4))) := by
          conv_lhs => rw [hsplit]
      _ ≤ 4 * K₁ * ((c₁ / (8 * K₁)) * (c₀ ^ ((3 : ℝ) / 4))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hq (by positivity)) (by positivity)
      _ = (1 / 2 : ℝ) * c₁ * (c₀ ^ ((3 : ℝ) / 4)) := by field_simp [hK_ne]; ring
  let c_low : ℝ := (1 / 2 : ℝ) * c₁ * (c₀ ^ ((3 : ℝ) / 4))
  have hc_low_pos : 0 < c_low := by dsimp [c_low]; positivity
  let M_exp : ℝ := (3 / 4 : ℝ) * A + N / 4
  have hM_exp_nonneg : 0 ≤ M_exp := by dsimp [M_exp]; positivity
  refine ⟨max M_box (c_low⁻¹), M_exp, lt_max_of_lt_left (by dsimp [M_box]; positivity),
    hM_exp_nonneg, ?_⟩
  intro s hs_lo hs_hi
  have h1y : (1 : ℝ) ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
  have hrpow_ge1 : (1 : ℝ) ≤ (1 + |s.im|) ^ M_exp := Real.one_le_rpow h1y hM_exp_nonneg
  by_cases hs_im : |s.im| < 2
  · have hs_mem : s ∈ K_box := by
      refine ⟨Metric.mem_closedBall.mpr ?_, hs_lo⟩
      rw [dist_zero_right]
      have hre : |s.re| ≤ 6 := abs_le.mpr ⟨by linarith, hs_hi⟩
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ ≤ 6 + 2 := by linarith
        _ ≤ 10 := by norm_num
    calc ‖(zetaMulSubOne s)⁻¹‖ ≤ ‖(zetaMulSubOne s_max)⁻¹‖ := hs_max hs_mem
      _ ≤ M_box * 1 := by dsimp [M_box]; linarith
      _ ≤ (max M_box (c_low⁻¹)) * ((1 + |s.im|) ^ M_exp) :=
          mul_le_mul (le_max_left _ _) hrpow_ge1 zero_le_one
            (lt_max_of_lt_left (by dsimp [M_box]; positivity)).le
  · push Not at hs_im
    by_cases hs2 : 2 ≤ s.re
    · rw [norm_inv]
      have hlo := h_ge2 s hs2
      have hinv : (‖zetaMulSubOne s‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (lt_of_lt_of_le (by norm_num) hlo) (by norm_num)]; linarith
      have hM_ge2 : (2 : ℝ) ≤ max M_box (c_low⁻¹) :=
        le_trans (by dsimp [M_box]; linarith [norm_nonneg ((zetaMulSubOne s_max)⁻¹)])
          (le_max_left _ _)
      calc (‖zetaMulSubOne s‖)⁻¹ ≤ 2 * 1 := by linarith
        _ ≤ (max M_box (c_low⁻¹)) * ((1 + |s.im|) ^ M_exp) :=
            mul_le_mul hM_ge2 hrpow_ge1 zero_le_one (by linarith)
    · push Not at hs2
      have hs_ne1 : s ≠ 1 := by
        intro h
        have : |s.im| = 0 := by rw [h]; simp
        linarith
      have hs1_ge1 : (1 : ℝ) ≤ ‖s - 1‖ := by
        calc (1 : ℝ) ≤ |s.im| := by linarith
          _ = |(s - 1).im| := by simp
          _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
      have hZ_upper : ∀ u : ℂ, (1 / 2 : ℝ) ≤ u.re → u.re ≤ 3 →
          1 ≤ |u.im| → |u.im| ≤ 2 * |s.im| + 1 →
          ‖riemannZeta u‖ ≤ K₁ * ((1 + |s.im|) ^ N) := by
        intro u hu1 hu2 hu_im1 hu_im2
        have h1 := hZ_strip u hu1 hu2 hu_im1
        have h1u : 1 + |u.im| ≤ 3 * (1 + |s.im|) := by linarith
        have hrp : (1 + |u.im|) ^ M₁ ≤ ((3 : ℝ) ^ N) * ((1 + |s.im|) ^ N) := by
          calc (1 + |u.im|) ^ M₁
              ≤ (3 * (1 + |s.im|)) ^ M₁ := Real.rpow_le_rpow (by positivity) h1u hM₁_nonneg
            _ ≤ (3 * (1 + |s.im|)) ^ N :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [N]; linarith)
            _ = ((3 : ℝ) ^ N) * ((1 + |s.im|) ^ N) :=
                Real.mul_rpow (by norm_num) (by positivity)
        calc ‖riemannZeta u‖ ≤ C₁ * ((1 + |u.im|) ^ M₁) := h1
          _ ≤ C₁ * (((3 : ℝ) ^ N) * ((1 + |s.im|) ^ N)) :=
              mul_le_mul_of_nonneg_left hrp hC₁_pos.le
          _ ≤ K₁ * ((1 + |s.im|) ^ N) := by
              dsimp [K₁]; nlinarith [Real.rpow_pos_of_pos (by positivity : 0 < 1 + |s.im|) N]
      have h341 : ∀ x : ℝ, 0 < x → x ≤ 1 →
          c₁ * (x ^ ((3 : ℝ) / 4)) * ((1 + |s.im|) ^ (-(N / 4))) ≤
            ‖riemannZeta ((1 : ℂ) + (x : ℂ) + I * (s.im : ℂ))‖ := by
        intro x hx0 hx1
        have hprod := DirichletCharacter.norm_LFunction_product_ge_one
          (N := 1) (1 : DirichletCharacter ℂ 1) hx0 s.im
        have htriv1 : DirichletCharacter.LFunctionTrivChar 1 (1 + (x : ℂ)) =
            riemannZeta (1 + (x : ℂ)) := by
          have hne : (1 : ℂ) + (x : ℂ) ≠ 1 := by
            intro h; have := congrArg Complex.re h; simp at this; linarith
          rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hne]; simp
        have hL1 : ∀ z : ℂ, DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z =
            riemannZeta z := fun z => congrFun DirichletCharacter.LFunction_modOne_eq z
        have hsq1 : ((1 : DirichletCharacter ℂ 1) ^ 2) = 1 := one_pow 2
        rw [htriv1, hsq1, hL1, hL1, norm_mul, norm_mul, norm_pow, norm_pow] at hprod
        have hzx_le : ‖riemannZeta (1 + (x : ℂ))‖ ≤ 2 / x := by
          have h0 := norm_riemannZeta_le_of_one_lt_re (s := 1 + (x : ℂ)) (by simp; exact hx0)
          simp only [add_re, one_re, ofReal_re, add_sub_cancel_left] at h0
          have h1x : (1 : ℝ) ≤ 1 / x := (one_le_div hx0).mpr hx1
          have hsum_x : (1 : ℝ) / x + 1 / x = 2 / x := by ring
          linarith
        have hz2_le :
            ‖riemannZeta ((1 : ℂ) + (x : ℂ) + 2 * I * (s.im : ℂ))‖ ≤
              K₁ * ((1 + |s.im|) ^ N) := by
          have him2 : (((1 : ℂ) + (x : ℂ) + 2 * I * (s.im : ℂ))).im = 2 * s.im := by simp
          refine hZ_upper _ (by simp; linarith) (by simp; linarith) ?_ ?_
          · rw [him2, abs_mul, show |(2 : ℝ)| = 2 by norm_num]; linarith
          · rw [him2, abs_mul, show |(2 : ℝ)| = 2 by norm_num]; linarith
        have hden_pos : 0 < ((2 / x) ^ 3) * (K₁ * ((1 + |s.im|) ^ N)) := by positivity
        have h1_le :
            (1 : ℝ) ≤ ((2 / x) ^ 3) *
              (‖riemannZeta ((1 : ℂ) + (x : ℂ) + I * (s.im : ℂ))‖ ^ 4) *
              (K₁ * ((1 + |s.im|) ^ N)) := by
          calc (1 : ℝ) ≤ ‖riemannZeta (1 + (x : ℂ))‖ ^ 3 *
                ‖riemannZeta ((1 : ℂ) + (x : ℂ) + I * (s.im : ℂ))‖ ^ 4 *
                ‖riemannZeta ((1 : ℂ) + (x : ℂ) + 2 * I * (s.im : ℂ))‖ := hprod
            _ ≤ ((2 / x) ^ 3) *
                ‖riemannZeta ((1 : ℂ) + (x : ℂ) + I * (s.im : ℂ))‖ ^ 4 *
                (K₁ * ((1 + |s.im|) ^ N)) := by
                refine mul_le_mul ?_ hz2_le (norm_nonneg _) (by positivity)
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (norm_nonneg _) hzx_le 3) (by positivity)
        have hpow4_ge :
            (x ^ 3) / (8 * K₁ * ((1 + |s.im|) ^ N)) ≤
              ‖riemannZeta ((1 : ℂ) + (x : ℂ) + I * (s.im : ℂ))‖ ^ 4 := by
          have h8pos : 0 < 8 * K₁ * ((1 + |s.im|) ^ N) := by positivity
          rw [div_le_iff₀ h8pos]
          have hrew : ((2 / x) ^ 3) *
              (‖riemannZeta ((1 : ℂ) + (x : ℂ) + I * (s.im : ℂ))‖ ^ 4) *
              (K₁ * ((1 + |s.im|) ^ N)) * (x ^ 3) =
              ‖riemannZeta ((1 : ℂ) + (x : ℂ) + I * (s.im : ℂ))‖ ^ 4 *
                (8 * K₁ * ((1 + |s.im|) ^ N)) := by
            field_simp [hx0.ne']; ring
          rw [← hrew]
          simpa using mul_le_mul_of_nonneg_right h1_le (pow_nonneg hx0.le 3)
        have hr4 := Real.rpow_le_rpow (by positivity) hpow4_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have hrhs4 :
            (‖riemannZeta ((1 : ℂ) + (x : ℂ) + I * (s.im : ℂ))‖ ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) =
              ‖riemannZeta ((1 : ℂ) + (x : ℂ) + I * (s.im : ℂ))‖ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
        have hlhs4 :
            ((x ^ (3 : ℕ)) / (8 * K₁ * ((1 + |s.im|) ^ N))) ^ ((1 : ℝ) / 4) =
              c₁ * (x ^ ((3 : ℝ) / 4)) * ((1 + |s.im|) ^ (-(N / 4))) := by
          rw [div_eq_mul_inv,
            Real.mul_rpow (by positivity) (by positivity),
            mul_inv,
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast, ← Real.rpow_mul hx0.le,
            ← Real.rpow_neg_one (8 * K₁), ← Real.rpow_mul (by positivity : 0 ≤ 8 * K₁),
            ← Real.rpow_neg_one ((1 + |s.im|) ^ N),
            ← Real.rpow_mul (by positivity : 0 ≤ 1 + |s.im|),
            ← Real.rpow_mul (by positivity : 0 ≤ 1 + |s.im|)]
          dsimp [c₁]
          have he1 : (3 : ℝ) * (1 / 4) = (3 : ℝ) / 4 := by ring
          have he2 : (-1 : ℝ) * (1 / 4) = -(1 : ℝ) / 4 := by ring
          have he3 : N * (-1 : ℝ) * (1 / 4) = -(N / 4) := by ring
          rw [he1, he2, he3]; ring
        rwa [hlhs4, hrhs4] at hr4
      -- Set ε := c₀ * (1 + |s.im|) ^ (-A) ∈ (0, 1 / 2]
      let ε : ℝ := c₀ * ((1 + |s.im|) ^ (-A))
      have hε_pos : 0 < ε := by dsimp [ε]; positivity
      have hε_le_half : ε ≤ (1 / 2 : ℝ) := by
        dsimp [ε]
        have hrp_le1 : (1 + |s.im|) ^ (-A) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos h1y (by linarith)
        calc c₀ * ((1 + |s.im|) ^ (-A)) ≤ c₀ * 1 :=
              mul_le_mul_of_nonneg_left hrp_le1 hc₀_pos.le
          _ ≤ 1 / 2 := by rw [mul_one]; exact hc₀_le_half
      have hzeta_s_lo : c_low * ((1 + |s.im|) ^ (-M_exp)) ≤ ‖riemannZeta s‖ := by
        have hs_decomp : s = (1 : ℂ) + (((s.re - 1 : ℝ)) : ℂ) + I * (s.im : ℂ) := by
          apply Complex.ext <;> simp
        by_cases hx_ge : ε ≤ s.re - 1
        · have hx0 : 0 < s.re - 1 := lt_of_lt_of_le hε_pos hx_ge
          have hx1 : s.re - 1 ≤ 1 := by linarith
          have h1 := h341 (s.re - 1) hx0 hx1
          rw [← hs_decomp] at h1
          refine le_trans ?_ h1
          have hrp_ge : ε ^ ((3 : ℝ) / 4) ≤ (s.re - 1) ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow hε_pos.le hx_ge (by norm_num)
          have hε_rpow :
              c₁ * (ε ^ ((3 : ℝ) / 4)) * ((1 + |s.im|) ^ (-(N / 4))) =
                (2 * c_low) * ((1 + |s.im|) ^ (-M_exp)) := by
            dsimp [ε, c_low, M_exp]
            rw [Real.mul_rpow hc₀_pos.le (by positivity),
              ← Real.rpow_mul (by positivity : 0 ≤ 1 + |s.im|)]
            calc c₁ * (c₀ ^ ((3 : ℝ) / 4) * (1 + |s.im|) ^ (-A * ((3 : ℝ) / 4))) *
                  (1 + |s.im|) ^ (-(N / 4))
                = (c₁ * c₀ ^ ((3 : ℝ) / 4)) *
                    ((1 + |s.im|) ^ (-A * ((3 : ℝ) / 4)) * (1 + |s.im|) ^ (-(N / 4))) := by ring
              _ = (2 * (1 / 2 * c₁ * c₀ ^ ((3 : ℝ) / 4))) *
                    ((1 + |s.im|) ^ (-((3 / 4 : ℝ) * A + N / 4))) := by
                  rw [← Real.rpow_add (by positivity : 0 < 1 + |s.im|)]
                  congr 1; · ring
                  · congr 1; ring
          calc c_low * ((1 + |s.im|) ^ (-M_exp))
              ≤ (2 * c_low) * ((1 + |s.im|) ^ (-M_exp)) := by
                have : 0 < ((1 + |s.im|) ^ (-M_exp)) := by positivity
                nlinarith
            _ = c₁ * (ε ^ ((3 : ℝ) / 4)) * ((1 + |s.im|) ^ (-(N / 4))) := hε_rpow.symm
            _ ≤ c₁ * ((s.re - 1) ^ ((3 : ℝ) / 4)) * ((1 + |s.im|) ^ (-(N / 4))) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hrp_ge hc₁_pos.le) (by positivity)
        · push Not at hx_ge
          -- Compare s with s_ε := 1 + ε + I * s.im via Cauchy derivative bound on [s.re, 1 + ε]
          let s_ε : ℂ := (1 : ℂ) + (ε : ℂ) + I * (s.im : ℂ)
          have hs_ε_lo : (2 * c_low) * ((1 + |s.im|) ^ (-M_exp)) ≤ ‖riemannZeta s_ε‖ := by
            have h1 := h341 ε hε_pos (by linarith)
            refine le_trans ?_ h1
            dsimp [ε, c_low, M_exp]
            rw [Real.mul_rpow hc₀_pos.le (by positivity),
              ← Real.rpow_mul (by positivity : 0 ≤ 1 + |s.im|)]
            have hEq :
                (2 * (1 / 2 * c₁ * c₀ ^ ((3 : ℝ) / 4))) *
                    ((1 + |s.im|) ^ (-((3 / 4 : ℝ) * A + N / 4))) =
                  c₁ * (c₀ ^ ((3 : ℝ) / 4) * (1 + |s.im|) ^ (-A * ((3 : ℝ) / 4))) *
                    (1 + |s.im|) ^ (-(N / 4)) := by
              calc (2 * (1 / 2 * c₁ * c₀ ^ ((3 : ℝ) / 4))) *
                      ((1 + |s.im|) ^ (-((3 / 4 : ℝ) * A + N / 4)))
                  = (c₁ * c₀ ^ ((3 : ℝ) / 4)) *
                      ((1 + |s.im|) ^ (-A * ((3 : ℝ) / 4) + -(N / 4))) := by
                    congr 1; · ring
                    · congr 1; ring
                _ = c₁ * (c₀ ^ ((3 : ℝ) / 4) * (1 + |s.im|) ^ (-A * ((3 : ℝ) / 4))) *
                      (1 + |s.im|) ^ (-(N / 4)) := by
                    rw [Real.rpow_add (by positivity : 0 < 1 + |s.im|)]; ring
            exact hEq.le
          -- Bound ‖deriv riemannZeta (t + I * s.im)‖ ≤ 2 * K₁ * (1 + |s.im|)^N for t ∈ [1, 3/2]
          have hderiv_le : ∀ t ∈ Set.Icc s.re (1 + ε),
              ‖deriv riemannZeta ((t : ℂ) + I * (s.im : ℂ))‖ ≤
                2 * K₁ * ((1 + |s.im|) ^ N) := by
            intro t ht
            let z : ℂ := (t : ℂ) + I * (s.im : ℂ)
            have hdiff_ball : DiffContOnCl ℂ riemannZeta (Metric.ball z (1 / 2)) := by
              refine DifferentiableOn.diffContOnCl ?_
              rw [closure_ball z (by norm_num : (1 / 2 : ℝ) ≠ 0)]
              intro u hu
              have hu_ne1 : u ≠ 1 := by
                intro h
                have hdist : ‖u - z‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
                have him := (Complex.abs_im_le_norm (u - z)).trans hdist
                have him_eq : |(u - z).im| = |s.im| := by
                  rw [h]; dsimp [z]; simp
                rw [him_eq] at him
                linarith
              exact (differentiableAt_riemannZeta hu_ne1).differentiableWithinAt
            have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
              (by norm_num : (0 : ℝ) < 1 / 2) hdiff_ball
              (C := K₁ * ((1 + |s.im|) ^ N)) (fun u hu => by
                have huz : ‖u - z‖ = 1 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hu
                have hre_d := (Complex.abs_re_le_norm (u - z)).trans huz.le
                have him_d := (Complex.abs_im_le_norm (u - z)).trans huz.le
                have hre_eq : (u - z).re = u.re - t := by dsimp [z]; simp
                have him_eq : (u - z).im = u.im - s.im := by dsimp [z]; simp
                rw [hre_eq] at hre_d
                rw [him_eq] at him_d
                have hre_pair := abs_le.mp hre_d
                refine hZ_upper u (by linarith [ht.1]) (by linarith [ht.2]) ?_ ?_
                · have htri := abs_sub_abs_le_abs_sub s.im u.im
                  rw [abs_sub_comm] at htri
                  linarith
                · calc |u.im| = |(u.im - s.im) + s.im| := by ring_nf
                    _ ≤ |u.im - s.im| + |s.im| := abs_add_le _ _
                    _ ≤ 1 / 2 + |s.im| := by linarith
                    _ ≤ 2 * |s.im| + 1 := by linarith)
            calc ‖deriv riemannZeta z‖ ≤ (K₁ * ((1 + |s.im|) ^ N)) / (1 / 2 : ℝ) := hcauchy
              _ = 2 * K₁ * ((1 + |s.im|) ^ N) := by ring
          -- Horizontal segment difference via Convex.norm_image_sub_le_of_norm_deriv_le over ℂ
          let S_seg : Set ℂ := {z : ℂ | z.re ∈ Set.Icc s.re (1 + ε) ∧ z.im = s.im}
          have hS_conv : Convex ℝ S_seg := by
            intro u hu v hv a b ha hb hab
            refine ⟨?_, ?_⟩
            · have hc := convex_Icc s.re (1 + ε) hu.1 hv.1 ha hb hab
              simpa [smul_eq_mul] using hc
            · simp only [add_im, smul_im, hu.2, hv.2]
              calc a * s.im + b * s.im = (a + b) * s.im := by ring
                _ = s.im := by rw [hab, one_mul]
          have hS_eq : ∀ z ∈ S_seg, z = (z.re : ℂ) + I * (s.im : ℂ) := by
            intro z hz; apply Complex.ext <;> simp [hz.2]
          have hS_diff : ∀ z ∈ S_seg, DifferentiableAt ℂ riemannZeta z := by
            intro z hz
            have hne1 : z ≠ 1 := by
              intro h; have := congrArg Complex.im h; simp [hz.2] at this
              rw [this, abs_zero] at hs_im; linarith
            exact differentiableAt_riemannZeta hne1
          have hS_bnd : ∀ z ∈ S_seg, ‖deriv riemannZeta z‖ ≤ 2 * K₁ * ((1 + |s.im|) ^ N) := by
            intro z hz
            rw [hS_eq z hz]
            exact hderiv_le z.re hz.1
          have hs_mem_seg : s ∈ S_seg := ⟨Set.left_mem_Icc.mpr (by linarith), rfl⟩
          have hse_mem_seg : s_ε ∈ S_seg :=
            ⟨⟨by dsimp [s_ε]; simp; linarith, by dsimp [s_ε]; simp⟩, by dsimp [s_ε]; simp⟩
          have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
            hS_diff hS_bnd hS_conv hs_mem_seg hse_mem_seg
          have hdiff_le : ‖riemannZeta s_ε - riemannZeta s‖ ≤
              c_low * ((1 + |s.im|) ^ (-M_exp)) := by
            have hsub_eq : s_ε - s = ((1 + ε - s.re : ℝ) : ℂ) := by
              dsimp [s_ε]; apply Complex.ext <;> simp
            rw [hsub_eq, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (by linarith : 0 < 1 + ε - s.re)] at hmv
            have hlen : 1 + ε - s.re ≤ ε := by linarith
            calc ‖riemannZeta s_ε - riemannZeta s‖
                ≤ (2 * K₁ * ((1 + |s.im|) ^ N)) * (1 + ε - s.re) := hmv
              _ ≤ (2 * K₁ * ((1 + |s.im|) ^ N)) * ε :=
                  mul_le_mul_of_nonneg_left hlen (by positivity)
              _ = (2 * K₁ * c₀) * ((1 + |s.im|) ^ (N - A)) := by
                  dsimp [ε]
                  rw [show (2 * K₁ * ((1 + |s.im|) ^ N)) * (c₀ * ((1 + |s.im|) ^ (-A))) =
                      (2 * K₁ * c₀) * (((1 + |s.im|) ^ N) * ((1 + |s.im|) ^ (-A))) by ring,
                    ← Real.rpow_add (by positivity : 0 < 1 + |s.im|), sub_eq_add_neg]
              _ ≤ c_low * ((1 + |s.im|) ^ (-M_exp)) := by
                  refine mul_le_mul ?_ ?_ (by positivity) hc_low_pos.le
                  · dsimp [c_low]
                    have : 2 * K₁ * c₀ ≤ 4 * K₁ * c₀ := by nlinarith [hK₁_gt1, hc₀_pos]
                    exact this.trans hc₀_small
                  · refine Real.rpow_le_rpow_of_exponent_le h1y ?_
                    dsimp [M_exp, A]; linarith [hN_ge1]
          have htri := norm_sub_norm_le (riemannZeta s_ε) (riemannZeta s)
          linarith
      rw [norm_inv, zetaMulSubOne_eq_of_ne hs_ne1, norm_mul]
      have hZ_lo : c_low * ((1 + |s.im|) ^ (-M_exp)) ≤ ‖s - 1‖ * ‖riemannZeta s‖ := by
        calc c_low * ((1 + |s.im|) ^ (-M_exp))
            = 1 * (c_low * ((1 + |s.im|) ^ (-M_exp))) := (one_mul _).symm
          _ ≤ ‖s - 1‖ * ‖riemannZeta s‖ :=
              mul_le_mul hs1_ge1 hzeta_s_lo (by positivity) (norm_nonneg _)
      have hlo_pos : 0 < c_low * ((1 + |s.im|) ^ (-M_exp)) := by positivity
      have hinv := inv_anti₀ hlo_pos hZ_lo
      have hrhs_inv : (c_low * ((1 + |s.im|) ^ (-M_exp)))⁻¹ =
          (c_low⁻¹) * ((1 + |s.im|) ^ M_exp) := by
        rw [mul_inv, Real.rpow_neg (by positivity), inv_inv]
      rw [hrhs_inv] at hinv
      exact hinv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end TruthMines.Core.NumberTheory.Analytic.ZetaVerticalBounds
