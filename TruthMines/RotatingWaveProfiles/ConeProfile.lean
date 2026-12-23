/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import TruthMines.RotatingWaveProfiles.DerivativeBounds

/-!
# Monotonicity of `|f|^2` for the profile equation in light-cone coordinates

The profile equation is `x f'' + (α + i ω) f' = g |f|^(2m) f` on `(0,1)`, with `α > 0` and `g` having
nonnegative derivatives of all orders at `0`.
-/

open Set Filter Topology
open scoped Nat

namespace WaveProfile

/-- The Euler operator `x d/dx + c` acts diagonally on Taylor coefficients at the origin. -/
theorem iteratedDeriv_euler_zero {h : ℝ → ℝ} (ha : ContDiffAt ℝ (⊤ : ℕ∞) h 0) (c : ℝ) (k : ℕ) :
    iteratedDeriv k (fun x => x * deriv h x + c * h x) 0 = (k + c) * iteratedDeriv k h 0 := by
  have hd := contDiffAt_deriv ha
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => x * deriv h x) 0 := contDiffAt_id.mul hd
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => c * h x) 0 := contDiffAt_const.mul ha
  rw [iteratedDeriv_fun_add (h1.of_le (by exact_mod_cast le_top))
    (h2.of_le (by exact_mod_cast le_top)), iteratedDeriv_id_mul_zero hd,
    iteratedDeriv_const_mul_field]
  rcases k with _ | k
  · simp
  · rw [Nat.add_sub_cancel, ← iteratedDeriv_succ']
    ring

/-- **Sign lemma.** Suppose `a + i b` solves the profile equation to the right of the origin
(written in real and imaginary parts), all derivatives of `g` at the origin are nonnegative, and
`α > 0`. Then all derivatives of `|f|^2 = a^2 + b^2` at the origin are nonnegative. -/
theorem iteratedDeriv_normSq_nonneg {m : ℕ} {α ω : ℝ} {g a b : ℝ → ℝ} (hα : 0 < α)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g 0) (hg0 : ∀ k, 0 ≤ iteratedDeriv k g 0)
    (ha : ContDiffAt ℝ (⊤ : ℕ∞) a 0) (hb : ContDiffAt ℝ (⊤ : ℕ∞) b 0)
    (hodea : ∀ᶠ x in 𝓝[>] (0 : ℝ), x * deriv (deriv a) x + α * deriv a x - ω * deriv b x
      = g x * (a x ^ 2 + b x ^ 2) ^ m * a x)
    (hodeb : ∀ᶠ x in 𝓝[>] (0 : ℝ), x * deriv (deriv b) x + α * deriv b x + ω * deriv a x
      = g x * (a x ^ 2 + b x ^ 2) ^ m * b x) (k : ℕ) :
    0 ≤ iteratedDeriv k (fun x => a x ^ 2 + b x ^ 2) 0 := by
  set A : ℝ → ℝ := fun x => a x ^ 2 + b x ^ 2 with hAdef
  set P : ℝ → ℝ := fun x => a x * deriv a x + b x * deriv b x with hPdef
  set S : ℝ → ℝ := fun x => a x * deriv b x - b x * deriv a x with hSdef
  set E : ℝ → ℝ := fun x => deriv a x ^ 2 + deriv b x ^ 2 with hEdef
  have ha' := contDiffAt_deriv ha
  have hb' := contDiffAt_deriv hb
  have hA : ContDiffAt ℝ (⊤ : ℕ∞) A 0 := (ha.pow 2).add (hb.pow 2)
  have hP : ContDiffAt ℝ (⊤ : ℕ∞) P 0 := (ha.mul ha').add (hb.mul hb')
  have hS : ContDiffAt ℝ (⊤ : ℕ∞) S 0 := (ha.mul hb').sub (hb.mul ha')
  have hE : ContDiffAt ℝ (⊤ : ℕ∞) E 0 := (ha'.pow 2).add (hb'.pow 2)
  have hdiff : ∀ {u : ℝ → ℝ}, ContDiffAt ℝ (⊤ : ℕ∞) u 0 →
      ∀ᶠ x in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ u x := by
    intro u hu
    have h1 : ContDiffAt ℝ 1 u 0 := hu.of_le (by exact_mod_cast le_top)
    have h2 := h1.eventually (by simp)
    exact (h2.mono fun x hx => hx.differentiableAt (by simp)).filter_mono nhdsWithin_le_nhds
  have eva := hdiff ha
  have evb := hdiff hb
  have eva' := hdiff ha'
  have evb' := hdiff hb'
  -- the four first-order identities to the right of the origin
  have dA : ∀ᶠ x in 𝓝[>] (0 : ℝ), deriv A x = 2 * P x := by
    filter_upwards [eva, evb] with x hax hbx
    have h1 := hax.hasDerivAt
    have h2 := hbx.hasDerivAt
    have := ((h1.pow 2).add (h2.pow 2)).deriv
    simp only [hAdef, hPdef]
    rw [show (fun x => a x ^ 2 + b x ^ 2) = a ^ 2 + b ^ 2 from rfl, this]
    push_cast
    ring
  have dP : ∀ᶠ x in 𝓝[>] (0 : ℝ), x * deriv P x + α * P x
      = (g x * A x ^ (m + 1) + x * E x) + ω * S x := by
    filter_upwards [eva, evb, eva', evb', hodea, hodeb] with x hax hbx hax' hbx' h3 h4
    have h1 := hax.hasDerivAt
    have h2 := hbx.hasDerivAt
    have h1' := hax'.hasDerivAt
    have h2' := hbx'.hasDerivAt
    have hd : deriv P x = _ := ((h1.mul h1').add (h2.mul h2')).deriv
    rw [hd]
    simp only [hPdef, hSdef, hEdef, hAdef, pow_succ (a x ^ 2 + b x ^ 2) m]
    linear_combination a x * h3 + b x * h4
  have dS : ∀ᶠ x in 𝓝[>] (0 : ℝ), x * deriv S x + α * S x = -ω * P x := by
    filter_upwards [eva, evb, eva', evb', hodea, hodeb] with x hax hbx hax' hbx' h3 h4
    have h1 := hax.hasDerivAt
    have h2 := hbx.hasDerivAt
    have h1' := hax'.hasDerivAt
    have h2' := hbx'.hasDerivAt
    have hd : deriv S x = _ := ((h1.mul h2').sub (h2.mul h1')).deriv
    rw [hd]
    simp only [hPdef, hSdef]
    linear_combination a x * h4 - b x * h3
  have dE : ∀ᶠ x in 𝓝[>] (0 : ℝ), x * deriv E x + 2 * α * E x
      = 2 * (g x * A x ^ m * P x) := by
    filter_upwards [eva', evb', hodea, hodeb] with x hax' hbx' h3 h4
    have h1' := hax'.hasDerivAt
    have h2' := hbx'.hasDerivAt
    have hd' : deriv E x = _ := ((h1'.pow 2).add (h2'.pow 2)).deriv
    rw [hd']
    simp only [hPdef, hEdef, hAdef]
    push_cast
    linear_combination 2 * deriv a x * h3 + 2 * deriv b x * h4
  -- smoothness of the two sides
  have le1 : ∀ {u : ℝ → ℝ} {n : ℕ}, ContDiffAt ℝ (⊤ : ℕ∞) u 0 → ContDiffAt ℝ n u 0 :=
    fun hu => hu.of_le (by exact_mod_cast le_top)
  have heul : ∀ {u : ℝ → ℝ} (c : ℝ), ContDiffAt ℝ (⊤ : ℕ∞) u 0 →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun x => x * deriv u x + c * u x) 0 := fun c hu =>
    (contDiffAt_id.mul (contDiffAt_deriv hu)).add (contDiffAt_const.mul hu)
  have hgA : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => g x * A x ^ (m + 1)) 0 := hg.mul (hA.pow _)
  have hxE : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => x * E x) 0 := contDiffAt_id.mul hE
  have hgE : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => g x * A x ^ (m + 1) + x * E x) 0 := hgA.add hxE
  have hωS : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => ω * S x) 0 := contDiffAt_const.mul hS
  have hωP : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => -ω * P x) 0 := contDiffAt_const.mul hP
  have hgP : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => g x * A x ^ m * P x) 0 :=
    (hg.mul (hA.pow _)).mul hP
  -- the resulting recursions for Taylor coefficients
  have rA : ∀ k, iteratedDeriv (k + 1) A 0 = 2 * iteratedDeriv k P 0 := by
    intro k
    rw [iteratedDeriv_succ', iteratedDeriv_eq_of_eventuallyEq_right (contDiffAt_deriv hA)
      (contDiffAt_const.mul hP) dA k, iteratedDeriv_const_mul_field]
  have rP : ∀ k : ℕ, (k + α) * iteratedDeriv k P 0
      = (iteratedDeriv k (fun x => g x * A x ^ (m + 1)) 0 + k * iteratedDeriv (k - 1) E 0)
        + ω * iteratedDeriv k S 0 := by
    intro k
    rw [← iteratedDeriv_euler_zero hP,
      iteratedDeriv_eq_of_eventuallyEq_right (heul α hP) (hgE.add hωS) dP k,
      iteratedDeriv_fun_add (le1 hgE) (le1 hωS),
      iteratedDeriv_fun_add (le1 hgA) (le1 hxE), iteratedDeriv_id_mul_zero hE,
      iteratedDeriv_const_mul_field]
  have rS : ∀ k : ℕ, (k + α) * iteratedDeriv k S 0 = -ω * iteratedDeriv k P 0 := by
    intro k
    rw [← iteratedDeriv_euler_zero hS,
      iteratedDeriv_eq_of_eventuallyEq_right (heul α hS) hωP dS k, iteratedDeriv_const_mul_field]
  have rE : ∀ k : ℕ, (k + 2 * α) * iteratedDeriv k E 0
      = 2 * iteratedDeriv k (fun x => g x * A x ^ m * P x) 0 := by
    intro k
    rw [← iteratedDeriv_euler_zero hE,
      iteratedDeriv_eq_of_eventuallyEq_right (heul (2 * α) hE) (contDiffAt_const.mul hgP) dE k,
      iteratedDeriv_const_mul_field]
  -- strong induction
  have hA0 : 0 ≤ iteratedDeriv 0 A 0 := by
    simp only [iteratedDeriv_zero, hAdef]
    positivity
  have key : ∀ k, 0 ≤ iteratedDeriv k P 0 ∧ 0 ≤ iteratedDeriv k E 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have jA : JetNonneg k A := by
        intro j hj
        rcases j with _ | j
        · exact hA0
        · rw [rA]
          exact mul_nonneg zero_le_two (ih j (by omega)).1
      have jg : JetNonneg k g := fun j _ => hg0 j
      have h1 : 0 ≤ iteratedDeriv k (fun x => g x * A x ^ (m + 1)) 0 :=
        (jg.mul hg (hA.pow _) (jA.pow hA _)) k le_rfl
      have h2 : 0 ≤ (k : ℝ) * iteratedDeriv (k - 1) E 0 := by
        rcases k with _ | k
        · simp
        · exact mul_nonneg (Nat.cast_nonneg _) (ih k (by omega)).2
      have hk : 0 < (k : ℝ) + α := by positivity
      have hPk : 0 ≤ iteratedDeriv k P 0 := by
        have e1 := rP k
        have e2 := rS k
        have e3 : ((k + α) ^ 2 + ω ^ 2) * iteratedDeriv k P 0
            = (k + α) * (iteratedDeriv k (fun x => g x * A x ^ (m + 1)) 0
              + k * iteratedDeriv (k - 1) E 0) := by
          linear_combination (k + α) * e1 + ω * e2
        have h4 : 0 < (k + α) ^ 2 + ω ^ 2 := by positivity
        have h5 : 0 ≤ ((k + α) ^ 2 + ω ^ 2) * iteratedDeriv k P 0 := by
          rw [e3]; positivity
        exact nonneg_of_mul_nonneg_right h5 h4
      refine ⟨hPk, ?_⟩
      have jP : JetNonneg k P := by
        intro j hj
        rcases hj.lt_or_eq with h | h
        · exact (ih j h).1
        · rw [h]; exact hPk
      have h6 : 0 ≤ iteratedDeriv k (fun x => g x * A x ^ m * P x) 0 :=
        ((jg.mul hg (hA.pow _) (jA.pow hA _)).mul (hg.mul (hA.pow _)) hP jP) k le_rfl
      have h7 : 0 ≤ ((k : ℝ) + 2 * α) * iteratedDeriv k E 0 := by
        rw [rE]; positivity
      exact nonneg_of_mul_nonneg_right h7 (by positivity)
  rcases k with _ | k
  · exact hA0
  · rw [rA]
    exact mul_nonneg zero_le_two (key k).1

/-! ### The weight `(1-x)⁻¹` -/

theorem iteratedDeriv_inv_one_sub (k : ℕ) {x : ℝ} (hx : x < 1) :
    iteratedDeriv k (fun x : ℝ => (1 - x)⁻¹) x = k ! * ((1 - x)⁻¹) ^ (k + 1) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have h1 : iteratedDeriv k (fun x : ℝ => (1 - x)⁻¹) =ᶠ[𝓝 x]
        fun x => k ! * ((1 - x)⁻¹) ^ (k + 1) := by
      filter_upwards [Iio_mem_nhds hx] with y hy using ih hy
    rw [h1.deriv_eq]
    have hne : (1 - x) ≠ 0 := by linarith
    have h2 : HasDerivAt (fun x : ℝ => (1 - x)⁻¹) (((1 - x)⁻¹) ^ 2) x := by
      have := ((hasDerivAt_id x).const_sub 1).inv hne
      convert! this using 1
      simp only [id]; field_simp
    have h3 := ((h2.pow (k + 1)).const_mul (k ! : ℝ)).deriv
    have h4 : (fun x : ℝ => (k ! : ℝ) * ((1 - x)⁻¹) ^ (k + 1))
        = fun y => (k ! : ℝ) * ((fun x : ℝ => (1 - x)⁻¹) ^ (k + 1)) y := rfl
    rw [h4, h3, Nat.factorial_succ]
    push_cast
    ring

theorem contDiffAt_inv_one_sub {x : ℝ} (hx : x < 1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => (1 - x)⁻¹) x :=
  (contDiffAt_const.sub contDiffAt_id).inv (by simp only [id]; linarith)

theorem jetBound_inv_one_sub {b : ℝ} (hb1 : b < 1) :
    JetBound b (fun x : ℝ => (1 - x)⁻¹) (PowerSeries.mk fun k => ((1 - b)⁻¹) ^ (k + 1)) := by
  intro k x hx
  have h1 : 0 < 1 - b := by linarith
  have h2 : 0 < 1 - x := by linarith [hx.2]
  rw [iteratedDeriv_inv_one_sub k (by linarith), PowerSeries.coeff_mk, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have : (1 - x)⁻¹ ≤ (1 - b)⁻¹ := inv_anti₀ h1 (by linarith [hx.2])
  gcongr

theorem psum_inv_one_sub_le {b : ℝ} (hb1 : b < 1) (K : ℕ) :
    psum ((1 - b) / 2) K (PowerSeries.mk fun k => ((1 - b)⁻¹) ^ (k + 1)) ≤ 2 * (1 - b)⁻¹ := by
  have h1 : 0 < 1 - b := by linarith
  have h2 : psum ((1 - b) / 2) K (PowerSeries.mk fun k => ((1 - b)⁻¹) ^ (k + 1))
      = (1 - b)⁻¹ * ∑ k ∈ Finset.range (K + 1), (1 / (2 : ℝ)) ^ k := by
    unfold psum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 : ((1 - b)⁻¹) ^ k * (1 - b) ^ k = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ h1.ne', one_pow]
    rw [PowerSeries.coeff_mk, pow_succ, div_eq_mul_one_div (1 - b) 2, mul_pow]
    linear_combination ((1 - b)⁻¹ * (1 / 2 : ℝ) ^ k) * h3
  rw [h2, mul_comm]
  exact mul_le_mul_of_nonneg_right (sum_geometric_two_le _) (by positivity)

theorem jetBound_const (b : ℝ) (C : ℝ) (hC : 0 ≤ C) :
    JetBound b (fun _ : ℝ => (C : ℂ)) (PowerSeries.C C) := by
  intro k x _
  rw [iteratedDeriv_const, PowerSeries.coeff_C]
  split_ifs with h
  · simp [h, abs_of_nonneg hC]
  · simp

theorem psum_C (r : ℝ) (K : ℕ) (C : ℝ) : psum r K (PowerSeries.C C) = C := by
  unfold psum
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [PowerSeries.coeff_C, hk]
  · simp

/-! ### Differentiating the equation -/

theorem iteratedDeriv_ofReal_mul {h : ℝ → ℂ} {x : ℝ} (hh : ContDiffAt ℝ (⊤ : ℕ∞) h x) (k : ℕ) :
    iteratedDeriv k (fun y : ℝ => (y : ℂ) * h y) x
      = x * iteratedDeriv k h x + k * iteratedDeriv (k - 1) h x := by
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ => (y : ℂ)) x := Complex.ofRealCLM.contDiff.contDiffAt
  have hd : deriv (fun y : ℝ => (y : ℂ)) = fun _ => 1 := by
    ext y
    exact (hasDerivAt_id y).ofReal_comp.deriv
  have e := iteratedDeriv_mul (n := k) (f := fun y : ℝ => (y : ℂ)) (g := h) (x := x)
    (hc.of_le (by exact_mod_cast le_top)) (hh.of_le (by exact_mod_cast le_top))
  have e' : (fun y : ℝ => (y : ℂ) * h y) = (fun y : ℝ => (y : ℂ)) * h := rfl
  rw [e', e]
  rcases k with _ | k
  · simp
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hz : ∀ i ∈ Finset.range k, ((k + 1).choose (i + 1 + 1) : ℂ)
        * iteratedDeriv (i + 1 + 1) (fun y : ℝ => (y : ℂ)) x
        * iteratedDeriv (k + 1 - (i + 1 + 1)) h x = 0 := by
      intro i _
      rw [iteratedDeriv_succ', hd, iteratedDeriv_const]
      simp
    rw [Finset.sum_eq_zero hz, iteratedDeriv_one, hd]
    simp
    ring

/-- **Main theorem in light-cone coordinates.** If `f` is smooth on `[0,1)` and solves
`x f'' + (α + i ω) f' = C (1-x)^(-n) |f|^(2m) f` on `(0,1)` with `α > 0` and `C ≥ 0`, then
`|f|^2` has nonnegative derivatives of all orders on `[0,1)`. -/
theorem iteratedDeriv_normSq_nonneg_of_profile {m n : ℕ} {α ω C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    {f : ℝ → ℂ} (hf : ∀ x ∈ Ico (0 : ℝ) 1, ContDiffAt ℝ (⊤ : ℕ∞) f x)
    (hode : ∀ x ∈ Ioo (0 : ℝ) 1, (x : ℂ) * deriv (deriv f) x + (α + ω * Complex.I) * deriv f x
      = (C * ((1 - x)⁻¹) ^ n : ℝ) * (‖f x‖ ^ 2 : ℝ) ^ m * f x) :
    ∀ x ∈ Ico (0 : ℝ) 1, ∀ k, 0 ≤ iteratedDeriv k (fun x => ‖f x‖ ^ 2) x := by
  intro b hb
  set s : ℂ := α + ω * Complex.I with hs
  have hsre : s.re = α := by simp [hs]
  have hsim : s.im = ω := by simp [hs]
  have hsub : ∀ {x}, x ∈ Icc (0 : ℝ) b → x ∈ Ico (0 : ℝ) 1 := fun hx =>
    ⟨hx.1, hx.2.trans_lt hb.2⟩
  -- the coefficient function
  set G : ℝ → ℂ := fun x => (C : ℂ) * (((1 - x)⁻¹ : ℝ) : ℂ) ^ n with hG
  have hwC : ∀ x ∈ Icc (0 : ℝ) b, ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => (((1 - x)⁻¹ : ℝ) : ℂ)) x :=
    fun x hx => Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_inv_one_sub (hsub hx).2)
  have hGs : ∀ x ∈ Icc (0 : ℝ) b, ContDiffAt ℝ (⊤ : ℕ∞) G x := fun x hx =>
    contDiffAt_const.mul ((hwC x hx).pow n)
  set cw : PowerSeries ℝ := PowerSeries.mk fun k => ((1 - b)⁻¹) ^ (k + 1) with hcw
  have h1b : 0 < 1 - b := by linarith [hb.2]
  have hcwn : ∀ k, 0 ≤ PowerSeries.coeff k cw := fun k => by
    rw [hcw, PowerSeries.coeff_mk]; positivity
  have hwb : JetBound b (fun x : ℝ => (((1 - x)⁻¹ : ℝ) : ℂ)) cw :=
    (JetBound.ofReal fun x hx => contDiffAt_inv_one_sub (hsub hx).2).2 (jetBound_inv_one_sub hb.2)
  have hGb : JetBound b G (PowerSeries.C C * cw ^ n) :=
    JetBound.mul hb.1 (fun x _ => contDiffAt_const) (fun x hx => (hwC x hx).pow n)
      (jetBound_const b C hC) (JetBound.pow hb.1 hwC hwb n)
  have hCn : ∀ k, 0 ≤ PowerSeries.coeff k (PowerSeries.C C) := fun k => by
    rw [PowerSeries.coeff_C]; split_ifs <;> simp [hC]
  have hr₀ : 0 < (1 - b) / 2 := by positivity
  have hΓ : ∀ K, psum ((1 - b) / 2) K (PowerSeries.C C * cw ^ n) ≤ C * (2 * (1 - b)⁻¹) ^ n := by
    intro K
    refine (psum_mul_le hr₀.le K hCn (coeff_pow_nonneg hcwn n)).trans ?_
    rw [psum_C]
    refine mul_le_mul_of_nonneg_left ?_ hC
    exact (psum_pow_le hr₀.le K hcwn n).trans
      (pow_le_pow_left₀ (psum_nonneg hr₀.le K hcwn) (psum_inv_one_sub_le hb.2 K) n)
  -- the differentiated equation on `[0,b]`
  have hNeq : ∀ x, G x * (f x * (starRingEnd ℂ) (f x)) ^ m * f x
      = (C * ((1 - x)⁻¹) ^ n : ℝ) * (‖f x‖ ^ 2 : ℝ) ^ m * f x := by
    intro x
    rw [Complex.mul_conj']
    simp only [hG]
    push_cast
    ring
  have hfc : ∀ x ∈ Ico (0 : ℝ) 1, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => (starRingEnd ℂ) (f x)) x :=
    fun x hx => (Complex.conjCLE.contDiff.contDiffAt).comp x (hf x hx)
  have hodek : ∀ k : ℕ, ∀ x ∈ Icc (0 : ℝ) b,
      (x : ℂ) * iteratedDeriv (k + 2) f x + ((k : ℂ) + s) * iteratedDeriv (k + 1) f x
        = iteratedDeriv k (fun x => G x * (f x * (starRingEnd ℂ) (f x)) ^ m * f x) x := by
    intro k x hx
    have hx' := hsub hx
    have hfx := hf x hx'
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (iteratedDeriv 2 f) x := contDiffAt_iteratedDeriv hfx 2
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (iteratedDeriv 1 f) x := contDiffAt_iteratedDeriv hfx 1
    have hx1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ => (y : ℂ) * iteratedDeriv 2 f y) x :=
      (Complex.ofRealCLM.contDiff.contDiffAt).mul h2
    have hx2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ => s * iteratedDeriv 1 f y) x :=
      contDiffAt_const.mul h1
    have hR : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => G x * (f x * (starRingEnd ℂ) (f x)) ^ m * f x) x :=
      ((hGs x hx).mul ((hfx.mul (hfc x hx')).pow m)).mul hfx
    have hev : ∀ᶠ y : ℝ in 𝓝[>] x, (y : ℂ) * iteratedDeriv 2 f y + s * iteratedDeriv 1 f y
        = G y * (f y * (starRingEnd ℂ) (f y)) ^ m * f y := by
      filter_upwards [Ioo_mem_nhdsGT hx'.2] with y hy
      rw [hNeq, ← hode y ⟨hx'.1.trans_lt hy.1, hy.2⟩, iteratedDeriv_one, iteratedDeriv_succ,
        iteratedDeriv_one]
    rw [← iteratedDeriv_eq_of_eventuallyEq_right (hx1.add hx2) hR hev k,
      iteratedDeriv_fun_add (hx1.of_le (by exact_mod_cast le_top))
        (hx2.of_le (by exact_mod_cast le_top)), iteratedDeriv_ofReal_mul h2,
      iteratedDeriv_const_mul_field, iteratedDeriv_iteratedDeriv, iteratedDeriv_iteratedDeriv,
      iteratedDeriv_iteratedDeriv]
    rcases k with _ | k
    · simp
    · rw [show k + 1 - 1 + 2 = k + 1 + 1 by omega]
      ring
  obtain ⟨r, hr, L, hL, c, hfb, hcL⟩ := exists_jetBound (m := m) (s := s) (by rw [hsre]; exact hα)
    hb.1 hr₀ hΓ hGs hGb (fun x hx => hf x (hsub hx)) hodek
  -- bounds for `|f|^2`
  have hAs : ∀ x ∈ Icc (0 : ℝ) b, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => ‖f x‖ ^ 2) x :=
    fun x hx => (hf x (hsub hx)).norm_sq ℂ
  have hcn := hfb.nonneg hb.1
  have hAb : JetBound b (fun x => ‖f x‖ ^ 2) (c * c) := by
    rw [← JetBound.ofReal hAs]
    have h1 := JetBound.mul hb.1 (fun x hx => hf x (hsub hx)) (fun x hx => hfc x (hsub hx)) hfb
      (hfb.conj fun x hx => hf x (hsub hx))
    have h2 : (fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ)) = fun x => f x * (starRingEnd ℂ) (f x) := by
      ext x; rw [Complex.mul_conj']; push_cast; ring
    rw [h2]; exact h1
  have hbd : ∀ k, ∀ x ∈ Icc (0 : ℝ) b,
      |iteratedDeriv k (fun x => ‖f x‖ ^ 2) x| ≤ k ! * (L * L / r ^ k) := by
    intro k x hx
    refine (hAb k x hx).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    refine coeff_le_of_psum_le hr (by simpa [pow_two] using coeff_pow_nonneg hcn 2) k ?_
    exact (psum_mul_le hr.le k hcn hcn).trans
      (mul_le_mul (hcL k) (hcL k) (psum_nonneg hr.le k hcn) hL)
  -- signs at the origin
  have h0 : ∀ k, 0 ≤ iteratedDeriv k (fun x => ‖f x‖ ^ 2) 0 := by
    have hz : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
    have hre : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt (fun x => (f x).re) (deriv f x).re x := fun x hx =>
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((hf x hx).differentiableAt (by simp)).hasDerivAt
    have him : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt (fun x => (f x).im) (deriv f x).im x := fun x hx =>
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x ((hf x hx).differentiableAt (by simp)).hasDerivAt
    have hre2 : ∀ x ∈ Ioo (0 : ℝ) 1, deriv (deriv fun x => (f x).re) x = (deriv (deriv f) x).re := by
      intro x hx
      have h1 : deriv (fun x => (f x).re) =ᶠ[𝓝 x] fun x => (deriv f x).re := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (hre y ⟨hy.1.le, hy.2⟩).deriv
      rw [h1.deriv_eq]
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
        ((contDiffAt_deriv (hf x ⟨hx.1.le, hx.2⟩)).differentiableAt (by simp)).hasDerivAt).deriv
    have him2 : ∀ x ∈ Ioo (0 : ℝ) 1, deriv (deriv fun x => (f x).im) x = (deriv (deriv f) x).im := by
      intro x hx
      have h1 : deriv (fun x => (f x).im) =ᶠ[𝓝 x] fun x => (deriv f x).im := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (him y ⟨hy.1.le, hy.2⟩).deriv
      rw [h1.deriv_eq]
      exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
        ((contDiffAt_deriv (hf x ⟨hx.1.le, hx.2⟩)).differentiableAt (by simp)).hasDerivAt).deriv
    have hns : ∀ x, ‖f x‖ ^ 2 = (f x).re ^ 2 + (f x).im ^ 2 := fun x => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hAeq : (fun x => ‖f x‖ ^ 2) = fun x => (f x).re ^ 2 + (f x).im ^ 2 := funext hns
    have hw0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => (1 - x)⁻¹) 0 := contDiffAt_inv_one_sub one_pos
    have hg : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => C * ((1 - x)⁻¹) ^ n) 0 :=
      contDiffAt_const.mul (hw0.pow n)
    have hg0 : ∀ k, 0 ≤ iteratedDeriv k (fun x : ℝ => C * ((1 - x)⁻¹) ^ n) 0 := by
      intro k
      rw [iteratedDeriv_const_mul_field]
      refine mul_nonneg hC ?_
      have hj : JetNonneg k (fun x : ℝ => (1 - x)⁻¹) := fun j _ => by
        rw [iteratedDeriv_inv_one_sub j one_pos]; positivity
      exact hj.pow hw0 n k le_rfl
    rw [hAeq]
    refine iteratedDeriv_normSq_nonneg (m := m) (ω := ω) hα hg hg0
      (Complex.reCLM.contDiff.contDiffAt.comp 0 (hf 0 hz))
      (Complex.imCLM.contDiff.contDiffAt.comp 0 (hf 0 hz)) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with x hx
      have hxI : x ∈ Ico (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
      have := congrArg Complex.re (hode x hx)
      rw [hre2 x hx, (hre x hxI).deriv, (him x hxI).deriv, ← hns x]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.re_ofReal_mul] at this
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        hsre, hsim] at this
      linear_combination this
    · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with x hx
      have hxI : x ∈ Ico (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
      have := congrArg Complex.im (hode x hx)
      rw [him2 x hx, (him x hxI).deriv, (hre x hxI).deriv, ← hns x]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.im_ofReal_mul] at this
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        hsre, hsim] at this
      linear_combination this
  intro k
  exact iteratedDeriv_nonneg_of_bounds hr (mul_nonneg hL hL) hAs hbd h0 b ⟨hb.1, le_rfl⟩ k

/-- A profile that vanishes at `x = 1` (the centre of symmetry) is identically zero. -/
theorem eq_zero_of_profile {m n : ℕ} {α ω C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    {f : ℝ → ℂ} (hf : ∀ x ∈ Ico (0 : ℝ) 1, ContDiffAt ℝ (⊤ : ℕ∞) f x)
    (hode : ∀ x ∈ Ioo (0 : ℝ) 1, (x : ℂ) * deriv (deriv f) x + (α + ω * Complex.I) * deriv f x
      = (C * ((1 - x)⁻¹) ^ n : ℝ) * (‖f x‖ ^ 2 : ℝ) ^ m * f x)
    (hlim : Tendsto f (𝓝[<] 1) (𝓝 0)) : ∀ x ∈ Ico (0 : ℝ) 1, f x = 0 := by
  have hsign := iteratedDeriv_normSq_nonneg_of_profile hα hC hf hode
  have hsm : ∀ x ∈ Ico (0 : ℝ) 1, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => ‖f x‖ ^ 2) x :=
    fun x hx => (hf x hx).norm_sq ℂ
  have hmono : MonotoneOn (fun x => ‖f x‖ ^ 2) (Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun x hx => (hsm x hx).continuousAt.continuousWithinAt) ?_ ?_
    · intro x hx
      exact ((hsm x (interior_subset hx)).differentiableAt (by simp)).differentiableWithinAt
    · intro x hx
      have := hsign x (interior_subset hx) 1
      rwa [iteratedDeriv_one] at this
  intro x hx
  have h1 : Tendsto (fun x => ‖f x‖ ^ 2) (𝓝[<] 1) (𝓝 0) := by
    simpa using (hlim.norm.pow 2)
  have h2 : ‖f x‖ ^ 2 ≤ 0 := by
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
    exact hmono hx ⟨hx.1.trans hy.1.le, hy.2⟩ hy.1.le
  have h3 : ‖f x‖ ^ 2 = 0 := le_antisymm h2 (by positivity)
  simpa using h3

end WaveProfile
