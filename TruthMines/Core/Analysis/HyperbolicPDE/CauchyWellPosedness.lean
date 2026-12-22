module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Linarith
public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyExistence
public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyObservability
public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyRepresentation
public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyTrajectory
public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyUniqueness

/-!
# The bounded all-data solution operator for the nonautonomous variational wave.
-/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set
noncomputable section
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private abbrev DataSpace (V H : Type*) [NormedAddCommGroup H] (s t : ℝ) :=
  V × H × TimeL2 H s t
private abbrev OutputSpace (V H : Type*) [NormedAddCommGroup V] [NormedAddCommGroup H] (s t : ℝ) :=
  TimeL2 V s t × TimeL2 H s t
private abbrev Tests (V H : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (t : ℝ) :=
  (zeroPaths ℝ t × H) ⊕ zeroPaths V t

/-- Each scalar weak residual is a continuous linear functional of all five actual
fields. This is what makes the solution graph closed; closedness is not assumed. -/
private def actualResidual {s t : ℝ} {J : V →L[ℝ] H} (G : PrincipalForms J s t) :
    Tests V H t → (DataSpace V H s t × OutputSpace V H s t) →L[ℝ] ℝ :=
  let d := ContinuousLinearMap.fst ℝ (DataSpace V H s t) (OutputSpace V H s t)
  let x := ContinuousLinearMap.snd ℝ (DataSpace V H s t) (OutputSpace V H s t)
  let phase := (WithLp.prodContinuousLinearEquiv 2 ℝ (TimeL2 V s t) (TimeL2 H s t)).symm.toContinuousLinearMap.comp x
  let x₀ := (ContinuousLinearMap.fst ℝ V (H × TimeL2 H s t)).comp d
  let rf := (ContinuousLinearMap.snd ℝ V (H × TimeL2 H s t)).comp d
  let v₀ := (ContinuousLinearMap.fst ℝ H (TimeL2 H s t)).comp rf
  let f := (ContinuousLinearMap.snd ℝ H (TimeL2 H s t)).comp rf
  fun i => match i with
  | .inl (η,z) =>
    (innerSL ℝ (kinematicProbe J s t η.val.1 (zeroPaths_contDiff η) z)).comp phase +
      η.val.1 s • ((innerSL ℝ z).comp (J.comp x₀))
  | .inr φ =>
    (innerSL ℝ (ambientAdjoint G φ)).comp phase -
      (innerSL ℝ (timeLpLinear H s t (pivotValues J t φ))).comp f -
      ((G.mass s).flip (J (φ.val.1 s))).comp v₀

private theorem actualResidual_kin {s t : ℝ} {J : V →L[ℝ] H} (G : PrincipalForms J s t)
    (d : DataSpace V H s t) (x : OutputSpace V H s t) (η : zeroPaths ℝ t) (z : H) :
    actualResidual G (.inl (η,z)) (d,x) =
      (∫ r,deriv η.val.1 r * inner ℝ (J (x.1 r)) z ∂slab s t) +
      (∫ r,η.val.1 r * inner ℝ (x.2 r) z ∂slab s t) + η.val.1 s * inner ℝ (J d.1) z := by
  let P := WithLp.toLp 2 x
  change inner ℝ (kinematicProbe J s t η.val.1 (zeroPaths_contDiff η) z) P +
    η.val.1 s * inner ℝ z (J d.1) = _
  rw [← real_inner_comm (kinematicProbe J s t η.val.1 (zeroPaths_contDiff η) z) P,
    ← real_inner_comm z (J d.1), (kinematicProbe_pair J η.val.1 (zeroPaths_contDiff η) z P).2.2]

private theorem actualResidual_mom {s t : ℝ} {J : V →L[ℝ] H} (G : PrincipalForms J s t)
    (d : DataSpace V H s t) (x : OutputSpace V H s t) (φ : zeroPaths V t) :
    actualResidual G (.inr φ) (d,x) =
      (∫ r,G.stiffness r (x.1 r) (φ.val.1 r) ∂slab s t) -
      (∫ r,G.mass r (x.2 r) (J (φ.val.2 r)) ∂slab s t) -
      (∫ r,inner ℝ (d.2.2 r) (J (φ.val.1 r)) ∂slab s t) - G.mass s d.2.1 (J (φ.val.1 s)) := by
  let P := WithLp.toLp 2 x
  change inner ℝ (ambientAdjoint G φ) P - inner ℝ (timeLpLinear H s t (pivotValues J t φ)) d.2.2 -
    G.mass s d.2.1 (J (φ.val.1 s)) = _
  rw [← real_inner_comm (ambientAdjoint G φ) P,
    ← real_inner_comm (timeLpLinear H s t (pivotValues J t φ)) d.2.2,
    (continuousL2Profile_pair d.2.2 (pivotValues J t φ)).2,WithLp.prod_inner_apply]
  change inner ℝ x.1 (timeLpLinear V s t (dualProfile G.stiffness G.stiffness_c1.continuous (pathValues t φ))) +
    inner ℝ x.2 (-(timeLpLinear H s t (dualProfile G.mass G.mass_c1.continuous (pathVelocities J t φ)))) - _ - _ = _
  rw [inner_neg_right,(coefficient_contract G.stiffness G.stiffness_c1.continuous (pathValues t φ) x.1).2,
    (coefficient_contract G.mass G.mass_c1.continuous (pathVelocities J t φ) x.2).2,
    (physicalCoefficientProfile_pair G.stiffness G.stiffness_c1.continuous G.stiffness_symmetric (pathValues t φ) x.1).2,
    (physicalCoefficientProfile_pair G.mass G.mass_c1.continuous G.mass_symmetric (pathVelocities J t φ) x.2).2]
  rfl

private theorem exists_residual_iff {s t : ℝ} {J : V →L[ℝ] H} (G : PrincipalForms J s t)
    (d : DataSpace V H s t) (x : OutputSpace V H s t) :
    IsEnergySolution G d.1 d.2.1 d.2.2 x.1 x.2 ↔ ∀ i, actualResidual G i (d,x) = 0 := by
  constructor
  · intro h i
    cases i with
    | inl e =>
      obtain ⟨η,z⟩ := e
      rw [actualResidual_kin]
      have hk := (h.1 η.val.1 z (zeroPaths_contDiff η) η.property.2.2).2.2
      linarith
    | inr φ =>
      rw [actualResidual_mom]
      have hm := (h.2 φ.val.1 (zeroPaths_contDiff φ) φ.property.2.2).2.2.2
      have deq : deriv φ.val.1 = φ.val.2 := funext (fun r => (φ.property.2.1 r).deriv)
      rw [deq] at hm
      linarith
  · intro e
    constructor
    · intro η z dη ht
      let q := pathOfContDiff η dη ht
      have hk := e (.inl (q,z)); rw [actualResidual_kin] at hk
      obtain ⟨iu,iw,_⟩ := kinematicProbe_pair J η dη z (WithLp.toLp 2 x)
      refine ⟨iu,iw,?_⟩
      change (∫ r,deriv η r * inner ℝ (J (x.1 r)) z ∂slab s t) +
        (∫ r,η r*inner ℝ (x.2 r) z ∂slab s t) + η s*inner ℝ (J d.1) z = 0 at hk
      linarith
    · intro φ dφ ht
      let q := pathOfContDiff φ dφ ht
      have hm := e (.inr q); rw [actualResidual_mom] at hm
      refine ⟨(physicalCoefficientProfile_pair G.mass G.mass_c1.continuous G.mass_symmetric (pathVelocities J t q) x.2).1,
        (physicalCoefficientProfile_pair G.stiffness G.stiffness_c1.continuous G.stiffness_symmetric (pathValues t q) x.1).1,
        testData_source_integrable J d.2.2 q,?_⟩
      change (∫ r,G.stiffness r (x.1 r) (φ r) ∂slab s t) -
        (∫ r,G.mass r (x.2 r) (J (deriv φ r)) ∂slab s t) -
        (∫ r,inner ℝ (d.2.2 r) (J (φ r)) ∂slab s t) - G.mass s d.2.1 (J (φ s)) = 0 at hm
      linarith

set_option maxHeartbeats 500000 in
/-- The bounded linear solution operator, among ALL weak solutions. In particular, the solution is picked from all weak solutions and its dependence on both
initial data and the forcing is bounded and linear. -/
theorem variationalWaveCauchyWellPosed_holds : variationalWaveCauchyWellPosed V H := by
  intro J hJ _ s t hst G
  have ex (d : DataSpace V H s t) : ∃ x : OutputSpace V H s t, ∀ i, actualResidual G i (d,x) = 0 := by
    obtain ⟨u,w,h⟩ := exists_energySolution hst.le G d.1 d.2.1 d.2.2
    exact ⟨(u,w),(exists_residual_iff G d (u,w)).mp h⟩
  have ker (x : OutputSpace V H s t) (hx : ∀ i, actualResidual G i (0,x) = 0) : x = 0 := by
    have zero := energySolution_homogeneous_unique hJ hst.le ((exists_residual_iff G 0 x).mpr hx)
    exact Prod.ext zero.1 zero.2
  obtain ⟨S,hS⟩ := solutionMap_of_test_residuals (actualResidual G) ex ker
  exact ⟨S,fun u₀ v₀ f u w => (exists_residual_iff G (u₀,v₀,f) (u,w)).trans (hS (u₀,v₀,f) (u,w))⟩

end TruthMines.Core.Analysis.HyperbolicPDE.Variational
