module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The bounded pivot rotation and the terminal-test estimate for shifted waves

For the genuine dense energy embedding J : V → H, the mixed wave momentum and
displacement form a Hamiltonian pair. The inverse graph of its unbounded skew
generator can equivalently be described using the bounded rotation on the
Hilbert product. Testing a varying positive material operator with this rotation
yields the terminal observation needed for weak existence by Hilbert duality.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
abbrev Phase (V H : Type*) := WithLp 2 (V × H)

/-- Bounded inverse graph of the physical skew generator. -/
def rotation (J : V →L[ℝ] H) : Phase V H →L[ℝ] Phase V H :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ V H
  let p := ((-J.adjoint).comp (ContinuousLinearMap.snd ℝ V H)).prod
    (J.comp (ContinuousLinearMap.fst ℝ V H))
  e.symm.toContinuousLinearMap.comp (p.comp e.toContinuousLinearMap)

theorem skew (J : V →L[ℝ] H) (x y : Phase V H) :
    inner ℝ (rotation J x) y = -inner ℝ x (rotation J y) := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change inner ℝ (-(J.adjoint x.ofLp.2)) y.ofLp.1 + inner ℝ (J x.ofLp.1) y.ofLp.2 =
    -(inner ℝ x.ofLp.1 (-(J.adjoint y.ofLp.2)) + inner ℝ x.ofLp.2 (J y.ofLp.1))
  rw [inner_neg_left, inner_neg_right, J.adjoint_inner_left, J.adjoint_inner_right]
  ring

/-- The weak polar relation is exactly the inverse graph, without a range assumption. -/
theorem inverseGraph (J : V →L[ℝ] H) (v k : Phase V H) :
    rotation J k = v ↔ ∀ l : Phase V H, inner ℝ k (rotation J l) + inner ℝ v l = 0 := by
  constructor
  · rintro rfl l
    linarith [skew J k l]
  · intro h
    apply ext_inner_right ℝ
    intro l
    linarith [skew J k l, h l]

/-- The true dense energy-to-pivot embedding makes the rotation injective. -/
theorem injective (J : V →L[ℝ] H) (iJ : Function.Injective J) (dJ : DenseRange J) :
    Function.Injective (rotation J) := by
  have iA : Function.Injective J.adjoint := by
    intro p q he
    apply ext_inner_right ℝ
    have inh (x : V) : inner ℝ p (J x) = inner ℝ q (J x) := by
      rw [← J.adjoint_inner_left, ← J.adjoint_inner_left, he]
    have ev : (fun z : H => inner ℝ p z) = (fun z => inner ℝ q z) :=
      dJ.equalizer (continuous_const.inner continuous_id) (continuous_const.inner continuous_id) (funext inh)
    exact congrFun ev
  intro x y he
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ V H).injective
  apply Prod.ext
  · exact iJ (congrArg (fun z : Phase V H => z.ofLp.2) he)
  · apply iA
    exact neg_inj.mp (congrArg (fun z : Phase V H => z.ofLp.1) he)

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Observation of a terminal-zero test: no derivative of the variable lower-order term is needed. -/
def observation (R : X →L[ℝ] X) (B Q : ℝ → X →L[ℝ] X) (φ : ℝ → X) (r : ℝ) : X :=
  φ r - B r (R (deriv φ r)) - Q r (R (φ r))

def testEnergy (R : X →L[ℝ] X) (B : ℝ → X →L[ℝ] X) (φ : ℝ → X) (r : ℝ) : ℝ :=
  inner ℝ (B r (R (φ r))) (R (φ r))

def gain (R : X →L[ℝ] X) (B Q : ℝ → X →L[ℝ] X) (φ : ℝ → X) (k r : ℝ) : ℝ :=
  k * testEnergy R B φ r + inner ℝ (deriv B r (R (φ r))) (R (φ r))
    - 2 * inner ℝ (Q r (R (φ r))) (R (φ r))

theorem weightedAdjointRate (R : X →L[ℝ] X) (B Q : ℝ → X →L[ℝ] X)
    (φ : ℝ → X) (k r : ℝ) (sk : ∀ x, inner ℝ x (R x) = 0)
    (hs : ∀ x y, inner ℝ (B r x) y = inner ℝ (B r y) x)
    (b : DifferentiableAt ℝ B r) (v : DifferentiableAt ℝ φ r) :
    HasDerivAt (fun a => Real.exp (k*a) * testEnergy R B φ a)
      (Real.exp (k*r) * (gain R B Q φ k r - 2 * inner ℝ (observation R B Q φ r) (R (φ r)))) r := by
  let q := fun a => R (φ a)
  have dq : HasDerivAt q (R (deriv φ r)) r := R.hasFDerivAt.comp_hasDerivAt r v.hasDerivAt
  have diag : HasDerivAt (testEnergy R B φ)
      (inner ℝ (deriv B r (q r)) (q r) + 2 * inner ℝ (B r (R (deriv φ r))) (q r)) r := by
    convert (b.hasDerivAt.clm_apply dq).inner ℝ dq using 1
    · rfl
    · simp only [inner_add_left]
      rw [hs (q r) (R (deriv φ r))]
      ring
  have de : HasDerivAt (fun a : ℝ => k*a) k r := by simpa using (hasDerivAt_id r).const_mul k
  convert de.exp.mul diag using 1
  simp only [gain, observation, inner_sub_left, sk, zero_sub, q]
  ring

theorem weightedAdjointEndpoint (R : X →L[ℝ] X) (B Q : ℝ → X →L[ℝ] X)
    (φ : ℝ → X) (k : ℝ) {s t : ℝ} (st : s ≤ t) (zeroT : φ t = 0)
    (sk : ∀ x, inner ℝ x (R x) = 0)
    (sym : ∀ r ∈ Icc s t, ∀ x y, inner ℝ (B r x) y = inner ℝ (B r y) x)
    (cB : ContDiff ℝ 1 B) (cQ : Continuous Q) (cφ : ContDiff ℝ 1 φ) :
    (∫ r in s..t, Real.exp (k*r) *
      (gain R B Q φ k r - 2 * inner ℝ (observation R B Q φ r) (R (φ r)))) =
      -(Real.exp (k*s) * testEnergy R B φ s) := by
  let d := fun r => Real.exp (k*r) *
    (gain R B Q φ k r - 2 * inner ℝ (observation R B Q φ r) (R (φ r)))
  have cb := (contDiff_one_iff_deriv.mp cB).2
  have cv := (contDiff_one_iff_deriv.mp cφ).2
  have cD : Continuous d := by
    dsimp [d, gain, testEnergy, observation]
    fun_prop (disch := first | exact cB.continuous | exact cφ.continuous | assumption)
  have id : (∫ r in s..t, d r) = Real.exp (k*t)*testEnergy R B φ t -
      Real.exp (k*s)*testEnergy R B φ s := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le st
    · apply Continuous.continuousOn
      dsimp [testEnergy]
      fun_prop (disch := first | exact cB.continuous | exact cφ.continuous | assumption)
    · intro r hr
      exact weightedAdjointRate R B Q φ k r sk (sym r ⟨hr.1.le,hr.2.le⟩)
        (cB.differentiable one_ne_zero r) (cφ.differentiable one_ne_zero r)
    · exact cD.intervalIntegrable _ _
  simpa only [d, testEnergy, zeroT, map_zero, inner_zero_right, mul_zero, zero_sub] using id
theorem operator_diagonal_bound (T : X →L[ℝ] X) (x : X) :
    |inner ℝ (T x) x| ≤ ‖T‖ * ‖x‖^2 := by
  calc
    _ ≤ ‖T x‖ * ‖x‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖T‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg x)
    _ = _ := by ring

theorem gain_lower (R : X →L[ℝ] X) (B Q : ℝ → X →L[ℝ] X) (φ : ℝ → X)
    {k c d q r : ℝ} (hk : 0 ≤ k) (hgain : d + 2*q + 2 ≤ k*c)
    (hm : ∀ x, c*‖x‖^2 ≤ inner ℝ (B r x) x) (hd : ‖deriv B r‖ ≤ d) (hq : ‖Q r‖ ≤ q) :
    2 * ‖R (φ r)‖^2 ≤ gain R B Q φ k r := by
  let z := R (φ r)
  have α := (operator_diagonal_bound (deriv B r) z).trans
    (mul_le_mul_of_nonneg_right hd (sq_nonneg ‖z‖))
  have β := (operator_diagonal_bound (Q r) z).trans
    (mul_le_mul_of_nonneg_right hq (sq_nonneg ‖z‖))
  have hd' := (abs_le.mp α).1
  have hq' := (abs_le.mp β).2
  have hv := mul_le_mul_of_nonneg_right hgain (sq_nonneg ‖z‖)
  have hm' := mul_le_mul_of_nonneg_left (hm z) hk
  change 2*‖z‖^2 ≤ k * inner ℝ (B r z) z + inner ℝ (deriv B r z) z - 2*inner ℝ (Q r z) z
  nlinarith only [hd',hq',hv,hm']

/-- A single observable controls both the incoming trace and the full time-integrated
rotated test. The weight absorbs variation of the material and any bounded lower order term. -/
theorem weighted_observation (R : X →L[ℝ] X) (B Q : ℝ → X →L[ℝ] X)
    (φ : ℝ → X) {k c d q s t : ℝ} (st : s ≤ t) (zeroT : φ t = 0)
    (sk : ∀ x, inner ℝ x (R x) = 0)
    (sym : ∀ r ∈ Icc s t, ∀ x y, inner ℝ (B r x) y = inner ℝ (B r y) x)
    (cB : ContDiff ℝ 1 B) (cQ : Continuous Q) (cφ : ContDiff ℝ 1 φ)
    (hk : 0 ≤ k) (hgain : d + 2*q + 2 ≤ k*c)
    (hm : ∀ r ∈ Icc s t, ∀ x, c*‖x‖^2 ≤ inner ℝ (B r x) x)
    (hd : ∀ r ∈ Icc s t, ‖deriv B r‖ ≤ d) (hq : ∀ r ∈ Icc s t, ‖Q r‖ ≤ q) :
    Real.exp (k*s)*(c*‖R (φ s)‖^2) + (∫ r in s..t, Real.exp (k*r)*‖R (φ r)‖^2) ≤
       ∫ r in s..t, Real.exp (k*r)*‖observation R B Q φ r‖^2 := by
  let z := fun r => R (φ r)
  let T := observation R B Q φ
  let weight := fun r : ℝ => Real.exp (k*r)
  let D := fun r => weight r * (gain R B Q φ k r - 2*inner ℝ (T r) (z r))
  have cb := (contDiff_one_iff_deriv.mp cB).2
  have cv := (contDiff_one_iff_deriv.mp cφ).2
  have cz : Continuous (fun r => weight r * ‖z r‖^2) := by
    dsimp [weight,z];fun_prop (disch := first | exact cφ.continuous | assumption)
  have cT : Continuous (fun r => weight r * ‖T r‖^2) := by
    dsimp [weight,T,observation];fun_prop (disch := first | exact cB.continuous | exact cφ.continuous | assumption)
  have cD : Continuous D := by
    dsimp [D,weight,T,z,gain,testEnergy,observation]
    fun_prop (disch := first | exact cB.continuous | exact cφ.continuous | assumption)
  have cmp : (∫ r in s..t, weight r*‖z r‖^2 - weight r*‖T r‖^2) ≤ ∫ r in s..t, D r := by
    apply intervalIntegral.integral_mono_on st ((cz.sub cT).intervalIntegrable _ _)
      (cD.intervalIntegrable _ _)
    intro r hr
    have young : 2*inner ℝ (T r) (z r) ≤ ‖T r‖^2 + ‖z r‖^2 := by
      nlinarith [real_inner_le_norm (T r) (z r), sq_nonneg (‖T r‖ - ‖z r‖)]
    have low : 2*‖z r‖^2 ≤ gain R B Q φ k r :=
      gain_lower R B Q φ hk hgain (hm r hr) (hd r hr) (hq r hr)
    change weight r*‖z r‖^2 - weight r*‖T r‖^2 ≤ weight r*(gain R B Q φ k r-2*inner ℝ (T r) (z r))
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith only [low,young]) (Real.exp_pos _).le
  rw [intervalIntegral.integral_sub (cz.intervalIntegrable _ _) (cT.intervalIntegrable _ _)] at cmp
  have bal : (∫ r in s..t, D r) = -(weight s * testEnergy R B φ s) :=
    weightedAdjointEndpoint R B Q φ k st zeroT sk sym cB cQ cφ
  rw [bal] at cmp
  have atS : weight s*(c*‖z s‖^2) ≤ weight s*testEnergy R B φ s :=
    mul_le_mul_of_nonneg_left (hm s (left_mem_Icc.mpr st) (z s)) (Real.exp_pos _).le
  change weight s*(c*‖z s‖^2) + (∫ r in s..t, weight r*‖z r‖^2) ≤ ∫ r in s..t, weight r*‖T r‖^2
  linarith only [cmp,atS]

end TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave
