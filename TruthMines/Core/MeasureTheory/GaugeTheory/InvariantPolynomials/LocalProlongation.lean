module

public import TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials.LocalCoordinatePullback
public import TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials.UnitGaugeAdjoint
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Actual local connection transformations induce the full
second gauge-prolongation action

The unit-valued gauge is decomposed into its constant value and
its identity-valued part. Their product rule, together with the
coordinate pullback chain rule, gives exactly the semidirect
product action on the standard connection fiber.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

open Filter Topology
open scoped ContDiff RightActions
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]

/-- Constant gauge change on local connection coefficients. -/
def constantGaugeTransform (u : Aˣ) (a : I → E → A) (j : I) (y : E) : A :=
  (u : A) * a j y * ↑u⁻¹

theorem localConnectionFirstJet_constantGaugeTransform
    (directions : I → E) (u : Aˣ) (a : I → E → A) (x : E)
    (ha : ∀ j, DifferentiableAt ℝ (a j) x) :
    localConnectionFirstJet directions (constantGaugeTransform u a) x =
      colorFirstJet ((unitGaugeAdjoint A).lieEquiv u) (localConnectionFirstJet directions a x) := by
  let C := (unitGaugeConjugation A u).toContinuousLinearEquiv.toContinuousLinearMap
  apply ConnectionFirstJet.ext
  · rfl
  · funext i j
    have h : HasFDerivAt (constantGaugeTransform u a j)
        (C.comp (fderiv ℝ (a j) x)) x :=
      C.hasFDerivAt.comp x (ha j).hasFDerivAt
    change fderiv ℝ (constantGaugeTransform u a j) x (directions i) = _
    rw [h.fderiv]
    rfl

omit [FiniteDimensional ℝ A] in
theorem constantGaugeTransform_differentiableAt (u : Aˣ) (a : I → E → A) (x : E)
    (ha : ∀ j, DifferentiableAt ℝ (a j) x) (j : I) :
    DifferentiableAt ℝ (constantGaugeTransform u a j) x := by
  exact (differentiableAt_const (u : A)).mul (ha j) |>.mul (differentiableAt_const (↑u⁻¹ : A))

/-- The nonconstant gauge is normalized on the right by its actual
constant value. -/
def normalizedGauge (u : Aˣ) (g : E → A) (y : E) : A := g y * ↑u⁻¹

/-- The corresponding actual inverse is normalized on the left. -/
def normalizedGaugeInverse (u : Aˣ) (h : E → A) (y : E) : A := (u : A) * h y

omit [FiniteDimensional ℝ A] in
theorem normalizedGauge_contDiffAt (u : Aˣ) (g : E → A) (x : E)
    (hg : ContDiffAt ℝ 2 g x) :
    ContDiffAt ℝ 2 (normalizedGauge u g) x := hg.mul contDiffAt_const

omit [NormedSpace ℝ E] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] in
private theorem normalizedGauge_inverse (u : Aˣ) (g h : E → A) (x : E)
    (hinv : (fun y => g y * h y) =ᶠ[𝓝 x] (fun _ => (1 : A))) :
    (fun y => normalizedGauge u g y * normalizedGaugeInverse u h y) =ᶠ[𝓝 x]
      (fun _ => (1 : A)) := by
  filter_upwards [hinv] with y hy
  change (g y * ↑u⁻¹) * ((u : A) * h y) = 1
  calc
    _ = g y * ((↑u⁻¹ : A) * ↑u) * h y := by simp only [mul_assoc]
    _ = 1 := by simpa using hy

omit [FiniteDimensional ℝ A] in
private theorem normalizedGauge_fderiv (u : Aˣ) (g : E → A) (y v : E)
    (hg : DifferentiableAt ℝ g y) :
    fderiv ℝ (normalizedGauge u g) y v = fderiv ℝ g y v * ↑u⁻¹ := by
  have h : HasFDerivAt (normalizedGauge u g) (fderiv ℝ g y <• (↑u⁻¹ : A)) y :=
    hg.hasFDerivAt.mul_const' _
  rw [h.fderiv]
  rfl

omit [FiniteDimensional ℝ A] in
private theorem localGaugeTransform_normalize_eventually
    (directions : I → E) (u : Aˣ) (g h : E → A) (a : I → E → A) (x : E)
    (hg : ContDiffAt ℝ 2 g x) (j : I) :
    localGaugeTransform directions g h a j =ᶠ[𝓝 x]
      localGaugeTransform directions (normalizedGauge u g) (normalizedGaugeInverse u h)
        (constantGaugeTransform u a) j := by
  filter_upwards [hg.eventually (by norm_num)] with y hg_y
  have hd := normalizedGauge_fderiv u g y (directions j) (hg_y.differentiableAt (by norm_num))
  unfold localGaugeTransform
  rw [hd]
  change g y * a j y * h y - fderiv ℝ g y (directions j) * h y =
    (g y * ↑u⁻¹) * ((u : A) * a j y * ↑u⁻¹) * ((u : A) * h y) -
      (fderiv ℝ g y (directions j) * ↑u⁻¹) * ((u : A) * h y)
  have h₁ : (g y * ↑u⁻¹) * ((u : A) * a j y * ↑u⁻¹) * ((u : A) * h y) =
      g y * a j y * h y := by
    calc
      _ = g y * ((↑u⁻¹ : A) * ↑u) * a j y * ((↑u⁻¹ : A) * ↑u) * h y := by simp only [mul_assoc]
      _ = _ := by simp
  have h₂ : (fderiv ℝ g y (directions j) * ↑u⁻¹) * ((u : A) * h y) =
      fderiv ℝ g y (directions j) * h y := by
    calc
      _ = fderiv ℝ g y (directions j) * ((↑u⁻¹ : A) * ↑u) * h y := by simp only [mul_assoc]
      _ = _ := by simp
  rw [h₁,h₂]

/-- The jet of an arbitrary actual unit-valued gauge transformation
is the identity-gauge jet after the actual constant adjoint action,
with no restriction that the original base value equal the identity. -/
theorem localConnectionFirstJet_generalGaugeTransform
    (directions : I → E) (u : Aˣ) (g h : E → A) (a : I → E → A) (x : E)
    (hg : ContDiffAt ℝ 2 g x) (hh : DifferentiableAt ℝ h x)
    (ha : ∀ j, DifferentiableAt ℝ (a j) x) (hg₀ : g x = (u : A))
    (hinv : (fun y => g y * h y) =ᶠ[𝓝 x] (fun _ => (1 : A))) :
    localConnectionFirstJet directions (localGaugeTransform directions g h a) x =
      gaugeFirstJetAct
        (localIdentityGaugeJet directions (normalizedGauge u g) x (normalizedGauge_contDiffAt u g x hg))
        (colorFirstJet ((unitGaugeAdjoint A).lieEquiv u) (localConnectionFirstJet directions a x)) := by
  have he : localConnectionFirstJet directions (localGaugeTransform directions g h a) x =
      localConnectionFirstJet directions
        (localGaugeTransform directions (normalizedGauge u g) (normalizedGaugeInverse u h)
          (constantGaugeTransform u a)) x := by
    apply ConnectionFirstJet.ext
    · funext j
      exact (localGaugeTransform_normalize_eventually directions u g h a x hg j).eq_of_nhds
    · funext i j
      exact congrArg (fun F : E →L[ℝ] A => F (directions i))
        ((localGaugeTransform_normalize_eventually directions u g h a x hg j).fderiv_eq (𝕜:=ℝ))
  have hh' : DifferentiableAt ℝ (normalizedGaugeInverse u h) x :=
    (differentiableAt_const (u : A)).mul hh
  have hg₀' : normalizedGauge u g x = 1 := by simp [normalizedGauge,hg₀]
  rw [he,localConnectionFirstJet_gaugeTransform _ _ _ _ _ (normalizedGauge_contDiffAt u g x hg)
    hh' (constantGaugeTransform_differentiableAt u a x ha) hg₀'
      (normalizedGauge_inverse u g h x hinv),
    localConnectionFirstJet_constantGaugeTransform directions u a x ha]

/-- The first connection jet of the actual combined coordinate and
gauge transformation is the action of its full second prolongation
jet, in the left pullback convention. -/
theorem localConnectionFirstJet_fullProlongation [Fintype I]
    (φ : (I → ℝ) → (I → ℝ)) (u : Aˣ) (g h : (I → ℝ) → A)
    (a : I → (I → ℝ) → A) (x : I → ℝ)
    (q : CoordinateSecondJet (I → ℝ))
    (hφ : ContDiffAt ℝ 2 φ x) (ha : ∀ j, DifferentiableAt ℝ (a j) (φ x))
    (hQ : ∀ v, fderiv ℝ φ x v = q.linear v)
    (hH : ∀ v w, fderiv ℝ (fderiv ℝ φ) x v w = q.hessian v w)
    (hg : ContDiffAt ℝ 2 g x) (hh : DifferentiableAt ℝ h x) (hg₀ : g x = (u : A))
    (hinv : (fun y => g y * h y) =ᶠ[𝓝 x] (fun _ => (1 : A))) :
    localConnectionFirstJet (Pi.basisFun ℝ I)
        (localGaugeTransform (Pi.basisFun ℝ I) g h (localCoordinatePullback φ a)) x =
      gaugeProlongationAct (unitGaugeAdjoint A)
        ⟨localIdentityGaugeJet (Pi.basisFun ℝ I) (normalizedGauge u g) x
          (normalizedGauge_contDiffAt u g x hg), ⟨q,u⟩⟩
        (localConnectionFirstJet (Pi.basisFun ℝ I) a (φ x)) := by
  rw [localConnectionFirstJet_generalGaugeTransform (Pi.basisFun ℝ I) u g h
      (localCoordinatePullback φ a) x hg hh
      (localCoordinatePullback_differentiableAt φ a x hφ ha) hg₀ hinv,
    localConnectionFirstJet_coordinatePullback φ a x q hφ ha hQ hH]
  change _ = gaugeFirstJetAct
      (localIdentityGaugeJet (Pi.basisFun ℝ I) (normalizedGauge u g) x
        (normalizedGauge_contDiffAt u g x hg))
      (coordinateJetPullback q (colorFirstJet ((unitGaugeAdjoint A).lieEquiv u)
        (localConnectionFirstJet (Pi.basisFun ℝ I) a (φ x))))
  rw [coordinateJetPullback_colorFirstJet]

end TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials
