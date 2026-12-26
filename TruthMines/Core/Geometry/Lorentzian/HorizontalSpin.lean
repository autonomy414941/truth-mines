/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.HorizontalSpin.HorizontalLift
public import TruthMines.Core.Geometry.Lorentzian.HorizontalSpin.SpinGauge
public import TruthMines.Core.Geometry.Lorentzian.HorizontalSpin.ConformalSpin
public import TruthMines.Core.Geometry.Lorentzian.HorizontalSpin.BoundaryFlux

/-! Ordinary three-dimensional spin geometry and the regularized real
Dirac flux on stationary spatial quotient charts. -/

@[expose] public noncomputable section
open Bundle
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

/-- The ordinary horizontal Dirac expression on a basic spinor agrees
with the untwisted genuine orbit-metric Dirac operator. The derivative
is along the actual, possibly noninvolutive lifted orthonormal frame;
the spin connection is the torsion-free spatial Levi-Civita lift. -/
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

end TruthMines.Core.Geometry.Lorentzian.HorizontalSpin
end
