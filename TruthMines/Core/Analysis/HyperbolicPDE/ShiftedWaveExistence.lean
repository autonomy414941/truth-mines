module

public import TruthMines.Core.Analysis.HyperbolicPDE.ShiftedWaveMaterial
public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyExistence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence in time L² for the weak first-order shifted material law

A single terminal observation controls the initial-state pairing and the actual
Bochner force. Hilbert transposition produces a solution, with no closed-range
or pre-existing evolution assumption.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory
open TruthMines.Core.Analysis.HyperbolicPDE.Variational
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem exp_comparison {s t k : ℝ} (hst : s ≤ t) (hk : 0 ≤ k) {F : ℝ → ℝ}
    (cF : Continuous F) (nF : ∀ r ∈ Icc s t, 0 ≤ F r) :
    Real.exp (k*s)*(∫ r in s..t, F r) ≤ ∫ r in s..t, Real.exp (k*r)*F r ∧
      (∫ r in s..t, Real.exp (k*r)*F r) ≤ Real.exp (k*t)*(∫ r in s..t, F r) := by
  have c : Continuous (fun r : ℝ => Real.exp (k*r)) := by fun_prop
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hst ((continuous_const.mul cF).intervalIntegrable _ _)
      ((c.mul cF).intervalIntegrable _ _)
    intro r hr
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.1 hk)) (nF r hr)
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hst ((c.mul cF).intervalIntegrable _ _)
      ((continuous_const.mul cF).intervalIntegrable _ _)
    intro r hr
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hk)) (nF r hr)

def pathAction {D Y Z : Type*} [TopologicalSpace D] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (K : D → Y →L[ℝ] Z) (cK : Continuous K) :
    C(D,Y) →ₗ[ℝ] C(D,Z) where
  toFun g := ⟨fun r => K r (g r),cK.clm_apply g.continuous⟩
  map_add' a b := by ext r; exact (K r).map_add _ _
  map_smul' k a := by ext r; exact (K r).map_smul _ _

def adjointProfile (R : X →L[ℝ] X) (B Q : ℝ → X →L[ℝ] X)
    (cB : Continuous B) (cQ : Continuous Q) (t : ℝ) : zeroPaths X t →ₗ[ℝ] C(ℝ,X) :=
  pathValues t - (pathAction B cB).comp (pathVelocities R t) -
    (pathAction Q cQ).comp (pivotValues R t)

def residual (R : X →L[ℝ] X) (B Q : ℝ → X →L[ℝ] X) (cB : Continuous B)
    (cQ : Continuous Q) (s t : ℝ) : zeroPaths X t →ₗ[ℝ] TimeL2 X s t :=
  (timeLpLinear X s t).comp (adjointProfile R B Q cB cQ t)

theorem profile_eq (R : X →L[ℝ] X) (B Q : ℝ → X →L[ℝ] X) (cB : Continuous B)
    (cQ : Continuous Q) {t : ℝ} (φ : zeroPaths X t) (r : ℝ) :
    adjointProfile R B Q cB cQ t φ r = observation R B Q φ.val.1 r := by
  rw [observation, (φ.property.2.1 r).deriv]
  rfl

theorem unweighted_observation_squares (R : X →L[ℝ] X) (B Q : ℝ → X →L[ℝ] X)
    {k c d q s t : ℝ} (st : s ≤ t) (sk : ∀ x, inner ℝ x (R x) = 0)
    (sym : ∀ r ∈ Icc s t, ∀ x y, inner ℝ (B r x) y = inner ℝ (B r y) x)
    (cB : ContDiff ℝ 1 B) (cQ : Continuous Q) (hk : 0 ≤ k) (hgain : d + 2*q + 2 ≤ k*c)
    (hm : ∀ r ∈ Icc s t, ∀ x, c*‖x‖^2 ≤ inner ℝ (B r x) x)
    (hd : ∀ r ∈ Icc s t, ‖deriv B r‖ ≤ d) (hq : ∀ r ∈ Icc s t, ‖Q r‖ ≤ q) (φ : zeroPaths X t) :
    Real.exp (k*s) * (c*‖R (φ.val.1 s)‖^2 +
      ‖timeLpLinear X s t (pivotValues R t φ)‖^2) ≤
      Real.exp (k*t) * ‖residual R B Q cB.continuous cQ s t φ‖^2 := by
  let v := φ.val.1
  let z := pivotValues R t φ
  let T := adjointProfile R B Q cB.continuous cQ t φ
  have uz : ∀ r, z r = R (v r) := fun _ => rfl
  have uT : ∀ r, T r = observation R B Q v r := profile_eq R B Q cB.continuous cQ φ
  have L := (exp_comparison st hk (z.continuous.norm.pow 2) (fun r _ => sq_nonneg _)).1
  have U := (exp_comparison st hk (T.continuous.norm.pow 2) (fun r _ => sq_nonneg _)).2
  have H := weighted_observation R B Q v st φ.property.2.2 sk sym cB cQ (zeroPaths_contDiff φ)
    hk hgain hm hd hq
  have ez : ‖timeLpLinear X s t z‖^2 = ∫ r in s..t, ‖z r‖^2 := by
    rw [time_profile_norm_sq, intervalIntegral.integral_of_le st]
  have eT : ‖residual R B Q cB.continuous cQ s t φ‖^2 = ∫ r in s..t, ‖T r‖^2 := by
    change ‖timeLpLinear X s t T‖^2 = _
    rw [time_profile_norm_sq, intervalIntegral.integral_of_le st]
  change Real.exp (k*s)*(c*‖R (v s)‖^2+‖timeLpLinear X s t z‖^2) ≤ _
  rw [ez,eT,mul_add]
  simp only [Pi.pow_apply,uz] at L
  simp only [Pi.pow_apply,uT] at U
  simp only [uz,uT]
  linarith only [L,U,H]
private theorem of_square {a b x y : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : a * x^2 ≤ b * y^2) :
    x ≤ Real.sqrt (b/a) * y := by
  apply (sq_le_sq₀ hx (mul_nonneg (Real.sqrt_nonneg _) hy)).mp
  rw [mul_pow, Real.sq_sqrt (div_nonneg hb ha.le), div_mul_eq_mul_div]
  apply (le_div_iff₀ ha).2
  simpa only [mul_comm (x^2) a] using h

/-- The observation constant depends on the material and the slab, not on the test or data. -/
theorem observation_bound (R : X →L[ℝ] X) (B Q : ℝ → X →L[ℝ] X)
    {c s t : ℝ} (hc : 0 < c) (st : s ≤ t) (sk : ∀ x, inner ℝ x (R x) = 0)
    (sym : ∀ r ∈ Icc s t, ∀ x y, inner ℝ (B r x) y = inner ℝ (B r y) x)
    (cB : ContDiff ℝ 1 B) (cQ : Continuous Q)
    (hm : ∀ r ∈ Icc s t, ∀ x, c*‖x‖^2 ≤ inner ℝ (B r x) x) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ φ : zeroPaths X t,
      ‖R (φ.val.1 s)‖ ≤ L * ‖residual R B Q cB.continuous cQ s t φ‖ ∧
      ‖timeLpLinear X s t (pivotValues R t φ)‖ ≤ L * ‖residual R B Q cB.continuous cQ s t φ‖ := by
  obtain ⟨d,hd⟩ : ∃ d : ℝ, ∀ r ∈ Icc s t, ‖deriv B r‖ ≤ d :=
    isCompact_Icc.exists_bound_of_continuousOn (contDiff_one_iff_deriv.mp cB).2.continuousOn
  obtain ⟨q,hq⟩ : ∃ q : ℝ, ∀ r ∈ Icc s t, ‖Q r‖ ≤ q :=
    isCompact_Icc.exists_bound_of_continuousOn cQ.continuousOn
  have hd0 := (norm_nonneg _).trans (hd s (left_mem_Icc.mpr st))
  have hq0 := (norm_nonneg _).trans (hq s (left_mem_Icc.mpr st))
  let k := (d+2*q+2)/c
  have hk : 0 ≤ k := div_nonneg (by linarith only [hd0,hq0]) hc.le
  have kg : d+2*q+2 ≤ k*c := by simp [k, hc.ne']
  let a := Real.exp (k*s) * min c 1
  let b := Real.exp (k*t)
  have ha : 0 < a := mul_pos (Real.exp_pos _) (lt_min hc zero_lt_one)
  have hb : 0 ≤ b := (Real.exp_pos _).le
  refine ⟨Real.sqrt (b/a), Real.sqrt_nonneg _, ?_⟩
  intro φ
  let x := ‖R (φ.val.1 s)‖
  let y := ‖timeLpLinear X s t (pivotValues R t φ)‖
  let z := ‖residual R B Q cB.continuous cQ s t φ‖
  have H : Real.exp (k*s)*(c*x^2+y^2) ≤ b*z^2 :=
    unweighted_observation_squares R B Q st sk sym cB cQ hk kg hm hd hq φ
  have p : min c 1 * x^2 ≤ c*x^2+y^2 :=
    (mul_le_mul_of_nonneg_right (min_le_left c 1) (sq_nonneg x)).trans (le_add_of_nonneg_right (sq_nonneg y))
  have q' : min c 1 * y^2 ≤ c*x^2+y^2 := by
    calc
      _ ≤ 1*y^2 := mul_le_mul_of_nonneg_right (min_le_right c 1) (sq_nonneg y)
      _ ≤ _ := by rw [one_mul]; exact le_add_of_nonneg_left (mul_nonneg hc.le (sq_nonneg x))
  constructor
  · apply of_square ha hb (norm_nonneg _) (norm_nonneg _)
    rw [show a * x^2 = Real.exp (k*s)*(min c 1*x^2) by dsimp [a]; ring]
    exact (mul_le_mul_of_nonneg_left p (Real.exp_pos _).le).trans H
  · apply of_square ha hb (norm_nonneg _) (norm_nonneg _)
    rw [show a * y^2 = Real.exp (k*s)*(min c 1*y^2) by dsimp [a]; ring]
    exact (mul_le_mul_of_nonneg_left q' (Real.exp_pos _).le).trans H

variable [CompleteSpace X]

/-- Source and the full incoming physical material state, tested independently. -/
def loadFunctional (R : X →L[ℝ] X) {s t : ℝ} (y : X) (f : TimeL2 X s t) :
    zeroPaths X t →ₗ[ℝ] ℝ :=
  (innerSL ℝ f).toLinearMap.comp ((timeLpLinear X s t).comp (pivotValues R t)) +
    (innerSL ℝ y).toLinearMap.comp (R.toLinearMap.comp (testEvaluateAt s t))

/-- Weak existence, by actual Hilbert transposition, with an a priori L² estimate.
There is no assumption postulating surjectivity or a pre-existing solution. -/
theorem exists_weak_material (R : X →L[ℝ] X) (B Q : ℝ → X →L[ℝ] X)
    {c s t : ℝ} (hc : 0 < c) (st : s ≤ t) (sk : ∀ x, inner ℝ x (R x) = 0)
    (sym : ∀ r ∈ Icc s t, ∀ x y, inner ℝ (B r x) y = inner ℝ (B r y) x)
    (cB : ContDiff ℝ 1 B) (cQ : Continuous Q)
    (hm : ∀ r ∈ Icc s t, ∀ x, c*‖x‖^2 ≤ inner ℝ (B r x) x) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (y : X) (f : TimeL2 X s t), ∃ u : TimeL2 X s t,
      ‖u‖ ≤ (‖f‖ + ‖y‖) * L ∧ ∀ φ : zeroPaths X t,
      inner ℝ u (residual R B Q cB.continuous cQ s t φ) = loadFunctional R y f φ := by
  obtain ⟨L,hL,obs⟩ := observation_bound R B Q hc st sk sym cB cQ hm
  refine ⟨L,hL,?_⟩
  intro y f
  apply represent_on_test_image _ _ _ (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hL)
  intro φ
  let v := timeLpLinear X s t (pivotValues R t φ)
  let b := R (φ.val.1 s)
  let z := ‖residual R B Q cB.continuous cQ s t φ‖
  change ‖inner ℝ f v + inner ℝ y b‖ ≤ _
  calc
    _ ≤ ‖inner ℝ f v‖ + ‖inner ℝ y b‖ := norm_add_le _ _
    _ ≤ ‖f‖*‖v‖ + ‖y‖*‖b‖ := add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖f‖*(L*z) + ‖y‖*(L*z) := add_le_add
      (mul_le_mul_of_nonneg_left (obs φ).2 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (obs φ).1 (norm_nonneg _))
    _ = _ := by dsimp only [z]; ring
end TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave
