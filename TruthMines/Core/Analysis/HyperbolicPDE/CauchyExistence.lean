module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyCoercivity
public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyObservability
public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyPrimitive
public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyRepresentation
public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyTrajectory

/-!
# Construction of a Bochner energy solution with its incoming Cauchy data.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Interval
noncomputable section
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Transfer the forcing caused by a nonzero initial displacement to the forward test
primitive, for which the coercivity estimate controls both the terminal and bulk V norms.
There is no time derivative assumed of the initial datum. -/
theorem stiffness_displacement_lift (A : ℝ → Form V) (hA : ContDiff ℝ 1 A)
    (s t k : ℝ) (d : V) (v : ℝ → V) (hv : Continuous v) :
    let U := forwardPrimitive s k v
    ∫ r in s..t, A r d (v r) =
      Real.exp (-(k*t))*A t d (U t) +
        ∫ r in s..t, Real.exp (-(k*r)) * (k*A r d (U r)-deriv A r d (U r)) := by
  let U := forwardPrimitive s k v
  let e := fun r : ℝ => Real.exp (-(k*r))
  have he (r : ℝ) : HasDerivAt e (-k * e r) r := by
    have hkr : HasDerivAt (fun y : ℝ => k*y) k r := by
      simpa using (hasDerivAt_id r).const_mul k
    simpa only [e, Pi.neg_apply, mul_comm] using hkr.neg.exp
  have ce : Continuous e := continuous_iff_continuousAt.mpr fun r => (he r).continuousAt
  have hU (r : ℝ) : HasDerivAt U (Real.exp (k*r) • v r) r := primitive_hasDerivAt s k v hv r
  have cU : Continuous U := continuous_iff_continuousAt.mpr fun r => (hU r).continuousAt
  have dA (r : ℝ) := ((contDiff_one_iff_deriv.mp hA).1 r).hasDerivAt
  have h (r : ℝ) :
      HasDerivAt (fun r => e r * A r d (U r))
        (A r d (v r) - e r * (k*A r d (U r)-deriv A r d (U r))) r := by
    have HD := (he r).mul (((dA r).clm_apply (hasDerivAt_const r d)).clm_apply (hU r))
    convert! HD using 1
    simp only [add_apply, map_zero, add_zero, zero_add, map_smul, smul_eq_mul]
    have h₁ : e r * Real.exp (k*r) = 1 := by simp [e, ← Real.exp_add]
    linear_combination -(A r d (v r))*h₁
  have cg : Continuous (fun r => A r d (v r)) :=
    (hA.continuous.clm_apply continuous_const).clm_apply hv
  have c₁ : Continuous (fun r => A r d (U r)) :=
    (hA.continuous.clm_apply continuous_const).clm_apply cU
  have c₂ : Continuous (fun r => deriv A r d (U r)) :=
    ((contDiff_one_iff_deriv.mp hA).2.clm_apply continuous_const).clm_apply cU
  have cf : Continuous (fun r => e r * (k*A r d (U r)-deriv A r d (U r))) :=
    ce.mul ((continuous_const.mul c₁).sub c₂)
  have ID := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r (_ : r ∈ uIcc s t) => h r) ((cg.sub cf).intervalIntegrable s t)
  rw [intervalIntegral.integral_sub (cg.intervalIntegrable _ _) (cf.intervalIntegrable _ _)] at ID
  have hs : U s = 0 := by simp [U,forwardPrimitive]
  rw [hs, map_zero,mul_zero,sub_zero] at ID
  change _ = e t * A t d (U t) + ∫ r in s..t, e r * (k*A r d (U r)-deriv A r d (U r))
  linarith

end TruthMines.Core.Analysis.HyperbolicPDE.Variational

open MeasureTheory Set
noncomputable section
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def testEvaluateAt (s t : ℝ) : zeroPaths V t →ₗ[ℝ] V where
  toFun q := q.val.1 s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pivotValues (J : V →L[ℝ] H) (t : ℝ) : zeroPaths V t →ₗ[ℝ] C(ℝ,H) where
  toFun q := ⟨fun r => J (q.val.1 r), J.continuous.comp (zeroPaths_continuous q)⟩
  map_add' _ _ := by ext; exact J.map_add _ _
  map_smul' _ _ := by ext; exact J.map_smul _ _

/-- The exact lifted right-hand side as a linear functional on the *terminal-zero test
space*. This does not assume the decisive adjoint bound. -/
def testData {s t : ℝ} {J : V →L[ℝ] H} (G : PrincipalForms J s t)
    (u₀ : V) (v₀ : H) (f : TimeL2 H s t) : zeroPaths V t →ₗ[ℝ] ℝ :=
  (innerSL ℝ f).toLinearMap.comp ((timeLpLinear H s t).comp (pivotValues J t)) +
  (G.mass s v₀).toLinearMap.comp (J.toLinearMap.comp (testEvaluateAt s t)) -
  (innerSL ℝ (timeLpLinear V s t (ContinuousMap.const ℝ u₀))).toLinearMap.comp
    ((timeLpLinear V s t).comp ((dualProfile G.stiffness G.stiffness_c1.continuous).comp (pathValues t)))

theorem testData_physical {s t : ℝ} (hst : s ≤ t) {J : V →L[ℝ] H} (G : PrincipalForms J s t)
    (u₀ : V) (v₀ : H) (f : TimeL2 H s t) (q : zeroPaths V t) :
    testData G u₀ v₀ f q = (∫ r, inner ℝ (f r) (J (q.val.1 r)) ∂slab s t) +
      G.mass s v₀ (J (q.val.1 s)) - ∫ r, G.stiffness r u₀ (q.val.1 r) ∂slab s t := by
  let fφ := timeLpLinear H s t (pivotValues J t q)
  let U := timeLpLinear V s t (ContinuousMap.const ℝ u₀)
  let A := timeLpLinear V s t (dualProfile G.stiffness G.stiffness_c1.continuous (pathValues t q))
  have hF : inner ℝ f fφ = ∫ r, inner ℝ (f r) (J (q.val.1 r)) ∂slab s t := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [timeLpLinear_ae s t (pivotValues J t q)] with r hr
    exact congrArg (inner ℝ (f r)) hr
  have hA : inner ℝ U A = ∫ r, G.stiffness r u₀ (q.val.1 r) ∂slab s t := by
    rw [(coefficient_contract G.stiffness G.stiffness_c1.continuous (pathValues t q) U).2]
    apply integral_congr_ae
    filter_upwards [timeLpLinear_ae s t (ContinuousMap.const ℝ u₀),
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr ht
    change G.stiffness r (q.val.1 r) (U r) = _
    rw [show U r = u₀ from hr]
    exact G.stiffness_symmetric r (Ioc_subset_Icc_self ht) _ _
  change inner ℝ f fφ + G.mass s v₀ (J (q.val.1 s)) - inner ℝ U A = _
  rw [hF,hA]

/-- Every source term is defined as a Bochner integral, even for non-smooth forcing. -/
theorem testData_source_integrable {s t : ℝ} (J : V →L[ℝ] H) (f : TimeL2 H s t)
    (q : zeroPaths V t) : Integrable (fun r => inner ℝ (f r) (J (q.val.1 r))) (slab s t) := by
  apply (L2.integrable_inner (𝕜 := ℝ) f (timeLpLinear H s t (pivotValues J t q))).congr
  filter_upwards [timeLpLinear_ae s t (pivotValues J t q)] with r hr
  exact congrArg (inner ℝ (f r)) hr

end TruthMines.Core.Analysis.HyperbolicPDE.Variational

open MeasureTheory Set
open scoped Interval
noncomputable section
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def initialDisplacementLiftProfile (A : ℝ → Form V) (hA : ContDiff ℝ 1 A) (d : V) (k : ℝ) : C(ℝ,V) := by
  have ca : Continuous (fun r => A r d) := hA.continuous.clm_apply continuous_const
  have cda : Continuous (fun r => deriv A r d) :=
    (contDiff_one_iff_deriv.mp hA).2.clm_apply continuous_const
  have cl : Continuous (fun r => k • A r d - deriv A r d) := (ca.const_smul k).sub cda
  have ce : Continuous (fun r : ℝ => Real.exp (-(k*r))) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  exact ⟨fun r => (InnerProductSpace.toDual ℝ V).symm
    (Real.exp (-(k*r)) • (k • A r d - deriv A r d)),
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp (ce.smul cl)⟩

/-- The nonzero initial displacement generates a bounded endpoint functional plus a
fixed L² coefficient paired with the *primitive*. No norm of the unconstrained raw
test in the V topology is necessary. -/
theorem stiffness_lift_profile {s t k : ℝ} (hst : s ≤ t) (A : ℝ → Form V)
    (hA : ContDiff ℝ 1 A) (d : V) (φ : zeroPaths V t) :
    let U := primitiveTrial s k φ
    (∫ r, A r d (φ.val.1 r) ∂slab s t) =
      (Real.exp (-(k*t)) • A t d) (U.val.1 t) +
        inner ℝ (timeLpLinear V s t (initialDisplacementLiftProfile A hA d k))
          (timeLpLinear V s t (pathValues s U)) := by
  let U := primitiveTrial s k φ
  rw [← intervalIntegral.integral_of_le hst,
    stiffness_displacement_lift A hA s t k d φ.val.1 (zeroPaths_continuous φ)]
  change _ + _ = _ + _
  congr 1
  rw [L2.inner_def,intervalIntegral.integral_of_le hst]
  apply integral_congr_ae
  filter_upwards [timeLpLinear_ae s t (initialDisplacementLiftProfile A hA d k),
    timeLpLinear_ae s t (pathValues s U)] with r ha hu
  rw [ha,hu]
  change _ = inner ℝ ((InnerProductSpace.toDual ℝ V).symm
    (Real.exp (-(k*r)) • (k • A r d - deriv A r d))) (forwardPrimitive s k φ.val.1 r)
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

/-- The true lifted functional is bounded by the square root of one observed energy,
using its forcing, incoming momentum, terminal stiffness, and interior stiffness parts. -/
theorem testData_observation_bound {s t k : ℝ} (hst : s ≤ t) (hk : 0 ≤ k)
    {J : V →L[ℝ] H} (G : PrincipalForms J s t) (u₀ : V) (v₀ : H) (f : TimeL2 H s t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : zeroPaths V t,
      ‖testData G u₀ v₀ f φ‖ ≤ C*Real.sqrt (observed J G k φ.val.1) := by
  obtain ⟨B,hB,control⟩ := primitive_observed_controls G hst hk
  let M := G.mass s v₀
  let D := Real.exp (-(k*t)) • G.stiffness t u₀
  let L := timeLpLinear V s t (initialDisplacementLiftProfile G.stiffness G.stiffness_c1 u₀ k)
  let C := ‖f‖ + ‖M‖ + (‖D‖+‖L‖)*Real.sqrt B
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro φ
  let U := primitiveTrial s k φ
  let Y := timeLpLinear H s t (pivotValues J t φ)
  let Y₀ := J (φ.val.1 s)
  let P := timeLpLinear V s t (pathValues s U)
  let Z := observed J G k φ.val.1
  have hx := control (pathValues t φ)
  have U₂ : ‖U.val.1 t‖^2 ≤ B*Z := hx.1
  have P₂ : ‖P‖^2 ≤ B*Z := by
    rw [show ‖P‖^2 = ∫ r, ‖U.val.1 r‖^2 ∂slab s t from time_profile_norm_sq _ _ _,
      ← intervalIntegral.integral_of_le hst]
    exact hx.2.1
  have Y₂ : ‖Y‖^2 ≤ Z := by
    rw [show ‖Y‖^2 = ∫ r, ‖J (φ.val.1 r)‖^2 ∂slab s t from time_profile_norm_sq _ _ _,
      ← intervalIntegral.integral_of_le hst]
    exact hx.2.2.1
  have Y₀₂ : ‖Y₀‖^2 ≤ Z := hx.2.2.2
  have hU := Real.sqrt_le_sqrt U₂
  have hP := Real.sqrt_le_sqrt P₂
  have hY := Real.sqrt_le_sqrt Y₂
  have hY₀ := Real.sqrt_le_sqrt Y₀₂
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul hB] at hU hP
  rw [Real.sqrt_sq (norm_nonneg _)] at hY hY₀
  have fY : (∫ r, inner ℝ (f r) (J (φ.val.1 r)) ∂slab s t) = inner ℝ f Y := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [timeLpLinear_ae s t (pivotValues J t φ)] with r hr
    exact congrArg (inner ℝ (f r)) hr.symm
  have hdata : testData G u₀ v₀ f φ =
      (inner ℝ f Y + M Y₀) - (D (U.val.1 t) + inner ℝ L P) := by
    rw [testData_physical hst G u₀ v₀ f φ,stiffness_lift_profile hst G.stiffness G.stiffness_c1 u₀ φ,fY]
  rw [hdata]
  calc
    _ ≤ (‖inner ℝ f Y‖ + ‖M Y₀‖) + (‖D (U.val.1 t)‖ + ‖inner ℝ L P‖) :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ (‖f‖ * Real.sqrt Z + ‖M‖ * Real.sqrt Z) +
          (‖D‖ * (Real.sqrt B*Real.sqrt Z) + ‖L‖ * (Real.sqrt B*Real.sqrt Z)) := by
      apply add_le_add <;> apply add_le_add
      · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hY (norm_nonneg f))
      · exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left hY₀ (norm_nonneg M))
      · exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hU (norm_nonneg D))
      · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hP (norm_nonneg L))
    _ = C * Real.sqrt Z := by dsimp [C]; ring

end TruthMines.Core.Analysis.HyperbolicPDE.Variational

open Filter MeasureTheory Set
open scoped Interval
noncomputable section
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For each datum there exists one Hilbert phase representing the physical momentum equation
on the closed space of initially zero kinematic trajectories. No weak limit of a
Galerkin basis, separability of V or global strong regularity is assumed. -/
theorem exists_representing_phase {s t : ℝ} (hst : s ≤ t) {J : V →L[ℝ] H}
    (G : PrincipalForms J s t) (u₀ : V) (v₀ : H) (f : TimeL2 H s t) :
    ∃ x : trialGraph J s t, ∀ φ : zeroPaths V t,
      inner ℝ x (adjointOnTrial G φ) = testData G u₀ v₀ f φ := by
  obtain ⟨k,A,hk,hA,hobs⟩ := adjoint_observes_tests G hst
  obtain ⟨B,hB,hdata⟩ := testData_observation_bound hst hk G u₀ v₀ f
  have hb (φ : zeroPaths V t) :
      ‖testData G u₀ v₀ f φ‖ ≤ (B*A)*‖adjointOnTrial G φ‖ := by
    rw [mul_assoc]
    exact (hdata φ).trans (mul_le_mul_of_nonneg_left (hobs φ) hB)
  obtain ⟨x,_,hx⟩ := represent_on_test_image (adjointOnTrial G)
    (testData G u₀ v₀ f) (B*A) (mul_nonneg hB hA) hb
  exact ⟨x,hx⟩

/-- Restore the prescribed incoming displacement. Integration of the scalar test
derivative supplies exactly the incoming boundary term, not an extra trace assumption. -/
theorem lifted_trial_kinematic {s t : ℝ} (hst : s ≤ t) (J : V →L[ℝ] H) (u₀ : V)
    (x : trialGraph J s t) (η : ℝ → ℝ) (z : H) (dη : ContDiff ℝ 1 η) (ht : η t = 0) :
    let u := timeLpLinear V s t (ContinuousMap.const ℝ u₀) + (WithLp.ofLp x.val).1
    let w := (WithLp.ofLp x.val).2
    Integrable (fun r => deriv η r * inner ℝ (J (u r)) z) (slab s t) ∧
    Integrable (fun r => η r * inner ℝ (w r) z) (slab s t) ∧
      -(∫ r, deriv η r * inner ℝ (J (u r)) z ∂slab s t) =
        (∫ r, η r * inner ℝ (w r) z ∂slab s t) + η s*inner ℝ (J u₀) z := by
  let d := timeLpLinear V s t (ContinuousMap.const ℝ u₀)
  let p := (WithLp.ofLp x.val).1
  let w := (WithLp.ofLp x.val).2
  let B := inner ℝ (J u₀) z
  have ⟨ip,iw,id⟩ := trialGraph_kinematic hst J x η dη ht z
  let g := fun r => deriv η r * B
  have dg := (contDiff_one_iff_deriv.mp dη).2
  have ig : Integrable g (slab s t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1
      ((dg.mul continuous_const).intervalIntegrable _ _)
  have e : (fun r => deriv η r * inner ℝ (J ((d+p) r)) z) =ᵐ[slab s t]
      fun r => g r + deriv η r * inner ℝ (J (p r)) z := by
    filter_upwards [timeLpLinear_ae s t (ContinuousMap.const ℝ u₀),Lp.coeFn_add d p]
      with r h₁ h₂
    change (d+p) r = d r + p r at h₂
    rw [h₂,show d r = u₀ from h₁,map_add,inner_add_left,mul_add]
  have e₁ : (∫ r,g r ∂slab s t) = -η s*B := by
    rw [← intervalIntegral.integral_of_le hst, intervalIntegral.integral_mul_const]
    have der := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := η) (f' := deriv η) (fun r _ => ((contDiff_one_iff_deriv.mp dη).1 r).hasDerivAt)
      (dg.intervalIntegrable s t)
    rw [der,ht,zero_sub]
  refine ⟨(ig.add ip).congr e.symm,iw,?_⟩
  rw [integral_congr_ae e,integral_add ig ip,e₁]
  change -(∫ r, deriv η r * inner ℝ (J (p r)) z ∂slab s t) = ∫ r, η r * inner ℝ (w r) z ∂slab s t at id
  dsimp only [B] at *
  linarith

end TruthMines.Core.Analysis.HyperbolicPDE.Variational

open MeasureTheory Set
noncomputable section
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem physicalCoefficientProfile_pair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {s t : ℝ} (A : ℝ → Form E) (hA : Continuous A)
    (hs : ∀ r ∈ Icc s t, ∀ x y, A r x y = A r y x) (v : C(ℝ,E)) (q : TimeL2 E s t) :
    Integrable (fun r => A r (q r) (v r)) (slab s t) ∧
      (∫ r,A r (v r) (q r) ∂slab s t) = ∫ r,A r (q r) (v r) ∂slab s t := by
  have e : (fun r => A r (v r) (q r)) =ᵐ[slab s t] fun r => A r (q r) (v r) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
    exact hs r (Ioc_subset_Icc_self hr) _ _
  exact ⟨(coefficient_contract A hA v q).1.congr e,integral_congr_ae e⟩

/-- Recover both *original weak equations* from the represented phase, with the actual
initial displacement, momentum and forcing. No implicit velocity trace is introduced. -/
theorem solution_of_representing_phase {s t : ℝ} (hst : s ≤ t) {J : V →L[ℝ] H}
    (G : PrincipalForms J s t) (u₀ : V) (v₀ : H) (f : TimeL2 H s t) (x : trialGraph J s t)
    (hx : ∀ φ : zeroPaths V t, inner ℝ x (adjointOnTrial G φ) = testData G u₀ v₀ f φ) :
    IsEnergySolution G u₀ v₀ f
      (timeLpLinear V s t (ContinuousMap.const ℝ u₀) + (WithLp.ofLp x.val).1)
      ((WithLp.ofLp x.val).2) := by
  refine ⟨fun η z dη ht => lifted_trial_kinematic hst J u₀ x η z dη ht,?_⟩
  intro φ cφ ht
  let q := pathOfContDiff φ cφ ht
  let B := (WithLp.ofLp x.val).1
  let w := (WithLp.ofLp x.val).2
  let d := timeLpLinear V s t (ContinuousMap.const ℝ u₀)
  let S := fun r => G.stiffness r u₀ (φ r)
  have hR := hx q
  rw [adjoint_is_variational_form,testData_physical hst G u₀ v₀ f q] at hR
  have ⟨iw,wm⟩ := physicalCoefficientProfile_pair G.mass G.mass_c1.continuous
    G.mass_symmetric (pathVelocities J t q) w
  have ⟨iB,Ba⟩ := physicalCoefficientProfile_pair G.stiffness G.stiffness_c1.continuous
    G.stiffness_symmetric (pathValues t q) B
  have iS : Integrable S (slab s t) := by
    have cs : Continuous S := (G.stiffness_c1.continuous.clm_apply continuous_const).clm_apply cφ.continuous
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 (cs.intervalIntegrable _ _)
  have ie : (fun r => G.stiffness r ((d+B) r) (φ r)) =ᵐ[slab s t]
      fun r => S r + G.stiffness r (B r) (φ r) := by
    filter_upwards [timeLpLinear_ae s t (ContinuousMap.const ℝ u₀),Lp.coeFn_add d B]
      with r h₁ h₂
    change (d+B) r = d r + B r at h₂
    rw [h₂,show d r = u₀ from h₁,map_add,add_apply]
  refine ⟨iw,(iS.add iB).congr ie.symm,testData_source_integrable J f q,?_⟩
  change (∫ r,G.stiffness r (φ r) (B r) ∂slab s t) -
    (∫ r,G.mass r (J (deriv φ r)) (w r) ∂slab s t) =
    (∫ r,inner ℝ (f r) (J (φ r)) ∂slab s t) + G.mass s v₀ (J (φ s)) -
    ∫ r,S r ∂slab s t at hR
  change (∫ r,G.stiffness r (φ r) (B r) ∂slab s t) = ∫ r,G.stiffness r (B r) (φ r) ∂slab s t at Ba
  change (∫ r,G.mass r (J (deriv φ r)) (w r) ∂slab s t) =
    ∫ r,G.mass r (w r) (J (deriv φ r)) ∂slab s t at wm
  rw [Ba,wm] at hR
  have iBφ : Integrable (fun r => G.stiffness r (B r) (φ r)) (slab s t) := iB
  rw [integral_congr_ae ie,integral_add iS iBφ]
  linarith

/-- Every finite-energy datum and forcing has a genuine solution of the stated
nonautonomous divergence-form wave equation. -/
theorem exists_energySolution {s t : ℝ} (hst : s ≤ t) {J : V →L[ℝ] H}
    (G : PrincipalForms J s t) (u₀ : V) (v₀ : H) (f : TimeL2 H s t) :
    ∃ u : TimeL2 V s t, ∃ w : TimeL2 H s t, IsEnergySolution G u₀ v₀ f u w := by
  obtain ⟨x,hx⟩ := exists_representing_phase hst G u₀ v₀ f
  exact ⟨_,_,solution_of_representing_phase hst G u₀ v₀ f x hx⟩

end TruthMines.Core.Analysis.HyperbolicPDE.Variational
