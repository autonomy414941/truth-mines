/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.HorizontalSpin.HorizontalLift
public import TruthMines.Core.Geometry.Lorentzian.HorizontalSpin.SpinGauge
public import TruthMines.Core.Geometry.Lorentzian.HorizontalSpin.ConformalSpin
public import TruthMines.Core.Geometry.Lorentzian.HorizontalSpin.BoundaryFlux

/-! Ordinary three-dimensional spin geometry and the regularized real
Dirac flux on stationary spatial quotient charts. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Set
open scoped Manifold ContDiff BigOperators
namespace TruthMines.Core.Geometry.Lorentzian.HorizontalSpin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]

/-- The lifted spatial frame is orthonormal for the actual stationary
lapse/shift bilinear form built from the orbit metric of the framed
Levi-Civita geometry, regardless of the twist of the lift. -/
theorem horizontal_frame_orthonormal (A : FramedGeometry E E)
    (α : E → E →L[ℝ] ℝ) (p : ℝ × E) (N : ℝ) (X : E) (i j : Fin 3) :
    HorizontalLift.stationaryPair (α p.2) (A.g.form p.2) N X
      (HorizontalLift.lift α (A.frame i) p) (HorizontalLift.lift α (A.frame j) p) =
      if i=j then 1 else 0 := by
  exact (HorizontalLift.horizontal_isometry (α p.2) (A.g.form p.2) N X
    (A.frame i p.2) (A.frame j p.2)).trans (A.gram p.2 i j)

/-- The pullback of the ordinary orbit-metric Dirac operator on a basic
spinor. The derivatives are along the actual, possibly noninvolutive
lifted frame, with the pullback of the spatial spin connection. No
ambient spacetime spin connection is substituted. -/
theorem horizontal_dirac_basic (A : FramedGeometry E E)
    (α : E → E →L[ℝ] ℝ) (ψ : E → Spinor) (p : ℝ × E)
    (hψ : DifferentiableAt ℝ ψ p.2) :
    (∑ i, cliff i *
      (fderiv ℝ (ψ ∘ Prod.snd : ℝ × E → Spinor) p
        (HorizontalLift.lift α (A.frame i) p) +
        A.spinRate (A.frame i) p.2 * ψ p.2)) = A.dirac ψ p.2 := by
  unfold FramedGeometry.dirac
  apply Finset.sum_congr rfl
  intro i _
  rw [HorizontalLift.basic_derivative _ _ _ hψ]
  simp [FramedGeometry.spinAlong,dir,HorizontalLift.lift,mvfderiv_eq_fderiv]
  left
  rfl

/-- Pull back the spatial spin derivative to a basic spinor, evaluating
the ordinary derivative along the actual horizontal lift. -/
def horizontalBasicAlong (A : FramedGeometry E E) (α : E → E →L[ℝ] ℝ)
    (X : E → E) (ψ : E → Spinor) (p : ℝ × E) : Spinor :=
  fderiv ℝ (ψ ∘ Prod.snd : ℝ × E → Spinor) p (HorizontalLift.lift α X p) +
    A.spinRate X p.2 * ψ p.2

theorem horizontalBasicAlong_eq (A : FramedGeometry E E)
    (α : E → E →L[ℝ] ℝ) (X : E → E) (ψ : E → Spinor)
    (p : ℝ × E) (hψ : DifferentiableAt ℝ ψ p.2) :
    horizontalBasicAlong A α X ψ p = A.spinAlong X ψ p.2 := by
  rw [horizontalBasicAlong,HorizontalLift.basic_derivative _ _ _ hψ]
  simp [FramedGeometry.spinAlong,dir,HorizontalLift.lift,mvfderiv_eq_fderiv] <;> rfl

/-- The bracket's vertical defect makes no contribution to basic
spinor differentiation, including the pullback of the spin connection. -/
theorem horizontal_bracket_spinAlong_basic (A : FramedGeometry E E)
    (α : E → E →L[ℝ] ℝ) (X Y : E → E) (ψ : E → Spinor) (p : ℝ × E)
    (hα : DifferentiableAt ℝ α p.2) (hX : DifferentiableAt ℝ X p.2)
    (hY : DifferentiableAt ℝ Y p.2) (hψ : DifferentiableAt ℝ ψ p.2) :
    fderiv ℝ (ψ ∘ Prod.snd : ℝ × E → Spinor) p
      (VectorField.lieBracket ℝ (HorizontalLift.lift α X) (HorizontalLift.lift α Y) p) +
      A.spinRate (VectorField.mlieBracket 𝓘(ℝ,E) X Y) p.2 * ψ p.2 =
      A.spinAlong (VectorField.mlieBracket 𝓘(ℝ,E) X Y) ψ p.2 := by
  rw [HorizontalLift.bracket_basic_derivative α X Y ψ p hα hX hY hψ]
  let X' : (x : E) → TangentSpace 𝓘(ℝ,E) x := X
  let Y' : (x : E) → TangentSpace 𝓘(ℝ,E) x := Y
  have hbr : VectorField.mlieBracket 𝓘(ℝ,E) X Y = VectorField.lieBracket ℝ X Y := by
    change VectorField.mlieBracket 𝓘(ℝ,E) X' Y' = VectorField.lieBracket ℝ X' Y'
    calc
      _ = VectorField.mlieBracketWithin 𝓘(ℝ,E) X' Y' Set.univ :=
        (VectorField.mlieBracketWithin_univ (I := 𝓘(ℝ,E)) (V := X') (W := Y')).symm
      _ = VectorField.lieBracketWithin ℝ X' Y' Set.univ :=
        VectorField.mlieBracketWithin_eq_lieBracketWithin
      _ = _ := VectorField.lieBracketWithin_univ
  rw [FramedGeometry.spinAlong,dir,mvfderiv_eq_fderiv,hbr] <;> rfl

/-- The commutator of the pulled-back spatial spin derivatives on basic
spinors is the actual spatial spin curvature. The true lifted bracket
appears in the third term; its vertical defect is not treated as torsion. -/
theorem horizontal_spinCurvature_basic (A : FramedGeometry E E)
    (α : E → E →L[ℝ] ℝ) (X Y : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) E)
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (ψ : E → Spinor) (hψ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Spinor) ∞ ψ)
    (p : ℝ × E) (hα : DifferentiableAt ℝ α p.2) :
    horizontalBasicAlong A α X (A.spinAlong Y ψ) p -
      horizontalBasicAlong A α Y (A.spinAlong X ψ) p -
      (fderiv ℝ (ψ ∘ Prod.snd : ℝ × E → Spinor) p
        (VectorField.lieBracket ℝ (HorizontalLift.lift α X) (HorizontalLift.lift α Y) p) +
        A.spinRate (VectorField.mlieBracket 𝓘(ℝ,E) X Y) p.2 * ψ p.2) =
      spinLift (A.axialCurvature p.2 (X p.2) (Y p.2)) * ψ p.2 := by
  have hx : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ X := by
    have h := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) E 𝓘(ℝ,E)).comp hX
    change ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ X at h
    exact h
  have hy : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ Y := by
    have h := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) E 𝓘(ℝ,E)).comp hY
    change ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ Y at h
    exact h
  have cdX : ContDiff ℝ ∞ X := contMDiff_iff_contDiff.mp hx
  have cdY : ContDiff ℝ ∞ Y := contMDiff_iff_contDiff.mp hy
  have cdψ : ContDiff ℝ ∞ ψ := contMDiff_iff_contDiff.mp hψ
  have cdSY : ContDiff ℝ ∞ (A.spinAlong Y ψ) :=
    contMDiff_iff_contDiff.mp (A.spinAlong_smooth Y hY ψ hψ)
  have cdSX : ContDiff ℝ ∞ (A.spinAlong X ψ) :=
    contMDiff_iff_contDiff.mp (A.spinAlong_smooth X hX ψ hψ)
  have hDx : DifferentiableAt ℝ X p.2 := ContDiff.differentiable cdX (by simp) p.2
  have hDy : DifferentiableAt ℝ Y p.2 := ContDiff.differentiable cdY (by simp) p.2
  have hDψ : DifferentiableAt ℝ ψ p.2 := ContDiff.differentiable cdψ (by simp) p.2
  have hSY : DifferentiableAt ℝ (A.spinAlong Y ψ) p.2 := ContDiff.differentiable cdSY (by simp) p.2
  have hSX : DifferentiableAt ℝ (A.spinAlong X ψ) p.2 := ContDiff.differentiable cdSX (by simp) p.2
  rw [horizontalBasicAlong_eq A α X _ p hSY,horizontalBasicAlong_eq A α Y _ p hSX,
    horizontal_bracket_spinAlong_basic A α X Y ψ p hα hDx hDy hDψ]
  exact A.spin_curvature X Y hX hY ψ hψ p.2

end TruthMines.Core.Geometry.Lorentzian.HorizontalSpin
end
