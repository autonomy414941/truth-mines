/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TruthMines.RotatingWaveProfiles.ConeProfile

/-!
# No radial rotating self-similar blowup for the defocusing wave equation in three dimensions

For `u_tt - Δu + |u|^(2m) u = 0` on `R^{1+3}`, `m ≥ 1`, consider radial solutions of the form
`u(t,x) = (T-t)^(-1/m - i ω) Q(|x|/(T-t))` in the backward light cone of `(T,0)`. The profile solves

`(1-y²) Q'' + (2/y - 2(s+1) y) Q' - s(s+1) Q = |Q|^(2m) Q`, `0 < y < 1`, `s = 1/m + i ω`.

We prove that a profile that is smooth up to and across the light cone `y = 1`, and for which
`y Q(y) → 0` at the centre, is identically zero. This holds for every real frequency `ω`.
-/

open Set Filter Topology

namespace WaveProfile

/-- The change of variables from similarity to light-cone coordinates. -/
noncomputable def toCone (s : ℂ) (Q : ℝ → ℂ) (x : ℝ) : ℂ :=
  (((1 - x) / 2 : ℝ) : ℂ) * Complex.exp (-s * (Real.log ((1 + x) / 2) : ℝ))
    * Q ((1 - x) / (1 + x))

theorem no_rotating_profile {m : ℕ} (hm : 1 ≤ m) (ω : ℝ) {s : ℂ}
    (hs : s = ((1 / m : ℝ) : ℂ) + ω * Complex.I) {Q : ℝ → ℂ}
    (hQ : ∀ y ∈ Ioc (0 : ℝ) 1, ContDiffAt ℝ (⊤ : ℕ∞) Q y)
    (hQ0 : Tendsto (fun y : ℝ => (y : ℂ) * Q y) (𝓝[>] 0) (𝓝 0))
    (hode : ∀ y ∈ Ioo (0 : ℝ) 1,
      (1 - (y : ℂ) ^ 2) * deriv (deriv Q) y + (2 / (y : ℂ) - 2 * (s + 1) * y) * deriv Q y
        - s * (s + 1) * Q y = (‖Q y‖ ^ (2 * m) : ℝ) * Q y) :
    ∀ y ∈ Ioc (0 : ℝ) 1, Q y = 0 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set E : ℝ → ℂ := fun x => Complex.exp (-s * (Real.log ((1 + x) / 2) : ℝ)) with hE
  set p : ℝ → ℝ := fun x => (1 - x) / (1 + x) with hp
  set f : ℝ → ℂ := toCone s Q with hf
  have hfE : ∀ x, f x = (((1 - x) / 2 : ℝ) : ℂ) * E x * Q (p x) := fun x => rfl
  have hpI : ∀ x ∈ Ico (0 : ℝ) 1, p x ∈ Ioc (0 : ℝ) 1 := by
    intro x hx
    have h1 : 0 < 1 + x := by linarith [hx.1]
    exact ⟨div_pos (by linarith [hx.2]) h1, (div_le_one h1).2 (by linarith [hx.1])⟩
  have hpI' : ∀ x ∈ Ioo (0 : ℝ) 1, p x ∈ Ioo (0 : ℝ) 1 := by
    intro x hx
    have h1 : 0 < 1 + x := by linarith [hx.1]
    exact ⟨div_pos (by linarith [hx.2]) h1, (div_lt_one h1).2 (by linarith [hx.1])⟩
  -- smoothness
  have hfs : ∀ x ∈ Ico (0 : ℝ) 1, ContDiffAt ℝ (⊤ : ℕ∞) f x := by
    intro x hx
    have h1 : (1 + x) ≠ 0 := by linarith [hx.1]
    have h2 : (1 + x) / 2 ≠ 0 := by positivity
    have e1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => (((1 - x) / 2 : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x
        ((contDiffAt_const.sub contDiffAt_id).div_const 2)
    have e2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => ((Real.log ((1 + x) / 2) : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x
        (((contDiffAt_const.add contDiffAt_id).div_const 2).log h2)
    have e3 : ContDiffAt ℝ (⊤ : ℕ∞) E x := (contDiffAt_const.mul e2).cexp
    have e4 : ContDiffAt ℝ (⊤ : ℕ∞) p x :=
      (contDiffAt_const.sub contDiffAt_id).div (contDiffAt_const.add contDiffAt_id) h1
    exact (e1.mul e3).mul ((hQ _ (hpI x hx)).comp x e4)
  -- first derivatives of the building blocks
  have dE : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt E (-s / (1 + x) * E x) x := by
    intro x hx
    have h1 : (1 + x) ≠ 0 := by linarith [hx.1]
    have h2 : (1 + x) / 2 ≠ 0 := by have := hx.1; positivity
    have e1 : HasDerivAt (fun x : ℝ => (1 + x) / 2) (1 / 2) x := by
      simpa using ((hasDerivAt_id x).const_add 1).div_const 2
    have e2 := ((e1.log h2).ofReal_comp.const_mul (-s)).cexp
    convert! e2 using 1
    simp only [hE]
    have h1' : (1 + (x : ℂ)) ≠ 0 := by exact_mod_cast h1
    push_cast
    field_simp
  have dp : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt p (-2 / (1 + x) ^ 2) x := by
    intro x hx
    have h1 : (1 + x) ≠ 0 := by linarith [hx.1]
    have := ((hasDerivAt_id x).const_sub 1).div ((hasDerivAt_id x).const_add 1) h1
    convert! this using 1
    simp only [id]; ring
  have dQ : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun x => Q (p x)) (((-2 / (1 + x) ^ 2 : ℝ) : ℂ) * deriv Q (p x)) x := by
    intro x hx
    have h1 := ((hQ _ (hpI x ⟨hx.1.le, hx.2⟩)).differentiableAt (by simp)).hasDerivAt
    have h2 := h1.scomp x (dp x hx)
    rw [Complex.real_smul] at h2
    exact h2
  have dQ' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x => deriv Q (p x))
      (((-2 / (1 + x) ^ 2 : ℝ) : ℂ) * deriv (deriv Q) (p x)) x := by
    intro x hx
    have h1 := ((contDiffAt_deriv (hQ _ (hpI x ⟨hx.1.le, hx.2⟩))).differentiableAt
      (by simp)).hasDerivAt
    have h2 := h1.scomp x (dp x hx)
    rw [Complex.real_smul] at h2
    exact h2
  have dx : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := fun x =>
    (hasDerivAt_id x).ofReal_comp
  -- derivatives of `f`
  have df : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f
      (E x * (-(1 / 2) * (1 + s * ((1 - x) / (1 + x))) * Q (p x)
        - (1 - x) / (1 + x) ^ 2 * deriv Q (p x))) x := by
    intro x hx
    have h1 : (1 + (x : ℂ)) ≠ 0 := by
      have : (1 + x) ≠ 0 := by linarith [hx.1]
      exact_mod_cast this
    have e1 : HasDerivAt (fun x : ℝ => (((1 - x) / 2 : ℝ) : ℂ)) (-(1 / 2)) x := by
      have := (((dx x).const_sub 1).div_const 2)
      convert! this using 1
      · ext y; push_cast; ring
      · ring
    have := (e1.mul (dE x hx)).mul (dQ x hx)
    convert! this using 1
    simp only [Pi.mul_apply]
    push_cast
    field_simp
    ring
  have ddf : ∀ x ∈ Ioo (0 : ℝ) 1, deriv (deriv f) x
      = -s / (1 + x) * E x * (-(1 / 2) * (1 + s * ((1 - x) / (1 + x))) * Q (p x)
          - (1 - x) / (1 + x) ^ 2 * deriv Q (p x))
        + E x * (s / (1 + x) ^ 2 * Q (p x)
          + (1 + s * ((1 - x) / (1 + x))) / (1 + x) ^ 2 * deriv Q (p x)
          + (1 / (1 + x) ^ 2 + 2 * (1 - x) / (1 + x) ^ 3) * deriv Q (p x)
          + 2 * (1 - x) / (1 + x) ^ 4 * deriv (deriv Q) (p x)) := by
    intro x hx
    have h1 : (1 + (x : ℂ)) ≠ 0 := by
      have : (1 + x) ≠ 0 := by linarith [hx.1]
      exact_mod_cast this
    have hev : deriv f =ᶠ[𝓝 x] fun x => E x * (-(1 / 2) * (1 + s * ((1 - x) / (1 + x))) * Q (p x)
        - (1 - x) / (1 + x) ^ 2 * deriv Q (p x)) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (df y hy).deriv
    rw [hev.deriv_eq]
    have a1 : HasDerivAt (fun x : ℝ => (1 - (x : ℂ)) / (1 + x)) (-2 / (1 + (x : ℂ)) ^ 2) x := by
      have := ((dx x).const_sub 1).div ((dx x).const_add 1) h1
      convert! this using 1
      ring
    have a2 : HasDerivAt (fun x : ℝ => (1 - (x : ℂ)) / (1 + x) ^ 2)
        (-(1 / (1 + (x : ℂ)) ^ 2 + 2 * (1 - x) / (1 + x) ^ 3)) x := by
      have := ((dx x).const_sub 1).div (((dx x).const_add 1).pow 2) (pow_ne_zero 2 h1)
      convert! this using 1
      simp only [Pi.pow_apply]
      push_cast
      field_simp
      ring
    have b1 := (((a1.const_mul s).const_add 1).const_mul (-(1 / 2) : ℂ)).mul (dQ x hx)
    have b2 := a2.mul (dQ' x hx)
    have b3 := ((dE x hx).mul (b1.sub b2)).deriv
    refine Eq.trans ?_ (b3.trans ?_)
    · rfl
    · push_cast
      simp only [Pi.sub_apply, Pi.mul_apply]
      field_simp
      ring
  have hα : (0 : ℝ) < 1 / m := by positivity
  -- the equation in light-cone coordinates
  have hcone : ∀ x ∈ Ioo (0 : ℝ) 1,
      (x : ℂ) * deriv (deriv f) x + (((1 / m : ℝ) : ℂ) + ω * Complex.I) * deriv f x
        = (4 ^ m / 4 * ((1 - x)⁻¹) ^ (2 * m) : ℝ) * (‖f x‖ ^ 2 : ℝ) ^ m * f x := by
    intro x hx
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hx2 : 0 < 1 - x := by linarith [hx.2]
    have c1 : (1 + (x : ℂ)) ≠ 0 := by exact_mod_cast hx1.ne'
    have c2 : (1 - (x : ℂ)) ≠ 0 := by exact_mod_cast hx2.ne'
    have hO := hode (p x) (hpI' x hx)
    have hEn : ‖E x‖ ^ (2 * m) = (((1 + x) / 2) ^ 2)⁻¹ := by
      have h1 : (-s * (Real.log ((1 + x) / 2) : ℝ)).re = -(1 / m) * Real.log ((1 + x) / 2) := by
        rw [Complex.re_mul_ofReal, hs]; simp
      simp only [hE]
      rw [Complex.norm_exp, h1, ← Real.exp_nat_mul]
      have h2 : ((2 * m : ℕ) : ℝ) * (-(1 / m) * Real.log ((1 + x) / 2))
          = -(2 * Real.log ((1 + x) / 2)) := by
        push_cast; field_simp
      rw [h2, Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (by positivity), ← pow_two]
    have hnorm : 4 ^ m / 4 * ((1 - x)⁻¹) ^ (2 * m) * (‖f x‖ ^ 2) ^ m
        = 1 / (1 + x) ^ 2 * ‖Q (p x)‖ ^ (2 * m) := by
      rw [hfE, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < (1 - x) / 2), ← pow_mul, mul_pow, mul_pow, hEn, div_pow,
        inv_pow]
      have h4 : (2 : ℝ) ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
      have h5 : (1 - x) ^ (2 * m) ≠ 0 := by positivity
      rw [h4]
      field_simp
      norm_num
    have hC : ((4 ^ m / 4 * ((1 - x)⁻¹) ^ (2 * m) : ℝ) : ℂ) * ((‖f x‖ ^ 2 : ℝ) : ℂ) ^ m
        = 1 / (1 + (x : ℂ)) ^ 2 * ((‖Q (p x)‖ ^ (2 * m) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, hnorm]
      push_cast
      ring
    have hy : ((p x : ℝ) : ℂ) = (1 - x) / (1 + x) := by simp only [hp]; push_cast; ring
    rw [hC, ← hs, ddf x hx, (df x hx).deriv, hfE]
    have key : (x : ℂ) * (-s / (1 + x) * E x
          * (-(1 / 2) * (1 + s * ((1 - x) / (1 + x))) * Q (p x)
            - (1 - x) / (1 + x) ^ 2 * deriv Q (p x))
        + E x * (s / (1 + x) ^ 2 * Q (p x)
          + (1 + s * ((1 - x) / (1 + x))) / (1 + x) ^ 2 * deriv Q (p x)
          + (1 / (1 + x) ^ 2 + 2 * (1 - x) / (1 + x) ^ 3) * deriv Q (p x)
          + 2 * (1 - x) / (1 + x) ^ 4 * deriv (deriv Q) (p x)))
        + s * (E x * (-(1 / 2) * (1 + s * ((1 - x) / (1 + x))) * Q (p x)
          - (1 - x) / (1 + x) ^ 2 * deriv Q (p x)))
        = E x * (1 - x) / (2 * (1 + x) ^ 2) *
          ((1 - (p x : ℂ) ^ 2) * deriv (deriv Q) (p x)
            + (2 / (p x : ℂ) - 2 * (s + 1) * (p x)) * deriv Q (p x) - s * (s + 1) * Q (p x)) := by
      rw [hy]
      field_simp
      ring
    rw [key, hO]
    push_cast
    field_simp
  -- behaviour at the centre
  have hlim : Tendsto f (𝓝[<] 1) (𝓝 0) := by
    have hp1 : Tendsto p (𝓝[<] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hc : ContinuousAt p 1 :=
          (continuousAt_const.sub continuousAt_id).div (continuousAt_const.add continuousAt_id)
            (by norm_num)
        have h0 : p 1 = 0 := by simp [hp]
        have := hc.tendsto
        rw [h0] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (one_pos : (0 : ℝ) < 1)] with x hx using (hpI' x hx).1
    have h1 := hQ0.comp hp1
    have h2 : ContinuousAt (fun x : ℝ => E x * (((1 + x) / 2 : ℝ) : ℂ)) 1 := by
      have e1 : ContinuousAt (fun x : ℝ => (1 + x) / 2) 1 :=
        (continuousAt_const.add continuousAt_id).div_const 2
      have e2 : ContinuousAt (fun x : ℝ => Real.log ((1 + x) / 2)) 1 := e1.log (by norm_num)
      exact ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp e2)).cexp).mul
        (Complex.continuous_ofReal.continuousAt.comp e1)
    have h3 := (h2.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))).mul h1
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (one_pos : (0 : ℝ) < 1)] with x hx
    have c1 : (1 + (x : ℂ)) ≠ 0 := by
      have : (1 + x) ≠ 0 := by linarith [hx.1]
      exact_mod_cast this
    simp only [Function.comp_apply]
    rw [hfE]
    simp only [hp]
    push_cast
    field_simp
  have hzero := eq_zero_of_profile hα (by positivity) hfs hcone hlim
  intro y hy
  have hy1 : 0 < 1 + y := by linarith [hy.1]
  have hxI : (1 - y) / (1 + y) ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hy.2]) hy1.le, (div_lt_one hy1).2 (by linarith [hy.1])⟩
  have h1 := hzero _ hxI
  have h2 : p ((1 - y) / (1 + y)) = y := by
    simp only [hp]; field_simp; ring
  rw [hfE, h2] at h1
  have h3 : (((1 - (1 - y) / (1 + y)) / 2 : ℝ) : ℂ) ≠ 0 := by
    have : 0 < (1 - (1 - y) / (1 + y)) / 2 := by linarith [hxI.2]
    exact_mod_cast this.ne'
  have h4 : E ((1 - y) / (1 + y)) ≠ 0 := Complex.exp_ne_zero _
  exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero h3 h4)

end WaveProfile
