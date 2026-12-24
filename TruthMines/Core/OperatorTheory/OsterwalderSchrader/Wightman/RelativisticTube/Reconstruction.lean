module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube.TubeUniqueness
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.FullTube

/-! # Genuine full forward-tube Fourier--Laplace continuation

The joint time tube obtained from the corrected primitive OS input is
the restriction of a unique jointly holomorphic function on the
physical forward cone in every relative complex spacetime vector.
The full absolute Fourier distribution (not a separate relative
model) supplies that function. Its ordinary Lorentz covariance is
valid everywhere on the physical complex tube.

This is the full relativistic tube continuation step of the classical
spectral analyticity argument; local commutativity still requires the
continuation/permutation argument using corrected OS E3.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Complex Function
open scoped Topology BigOperators ContDiff SchwartzMap InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube

/-- Classical joint forward-tube continuation of the native time tube,
in the actual physical Lorentz cone and all relative coordinates.
The uniqueness criterion already follows from the unit-height slice. -/
structure ForwardTubeRealization (T : TimeTubeFamily) (U : DistributionFamily) : Prop where
  holomorphic : ∀ k,DifferentiableOn ℂ (relativisticTubeValue U k) (forwardTube k)
  native : ∀ k (s : Fin k→ℝ), (∀ i,0<s i) → ∀ (t : Fin k→ℝ) (y : Fin k→SpatialGap),
    relativisticTubeValue U k (nativeSliceGaps k s (relativeIncrement t y))=
      T.eval k (fun i=>(s i:ℂ)-I*(t i:ℂ)) y
  lorentz : ∀ L k w,w∈forwardTube k →
    relativisticTubeValue U k (complexLorentzGaps L k w)=relativisticTubeValue U k w
  unique : ∀ k (f : ComplexGaps k→ℂ),DifferentiableOn ℂ f (forwardTube k) →
    (∀ r : Tuples k, f (nativeSliceGaps k (fun _=>1) r)=
      flatKernel T k (fun _=>1) (flat (k+1) (positiveAbsoluteLift k r))) →
    EqOn f (relativisticTubeValue U k) (forwardTube k)

/-- Classical Fourier--Laplace continuation and uniqueness for the
genuine covariant boundary with full suffix spectral support. -/
theorem forward_tube_realization {T : TimeTubeFamily} {U : DistributionFamily}
    (hU : FourierLaplaceBoundary T U) (hSpec : DistributionSpectrum U)
    (hCov : ∀ (g : Poincare) (n : ℕ) (f : Test n),U n (actTest g n f)=U n f) :
    ForwardTubeRealization T U where
  holomorphic := relativisticTubeValue_holomorphic hU hSpec hCov
  native := fun k _ hs t y=>relativisticTubeValue_native hU hSpec hCov k hs t y
  lorentz := fun L k _ hw=>relativisticTubeValue_lorentz hU hSpec hCov L k hw
  unique := by
    intro k f hf he
    apply forwardTube_unique k hf (relativisticTubeValue_holomorphic hU hSpec hCov k)
    intro r
    rw [he r,relativisticTubeValue_native_absolute hU hSpec hCov k (fun _=>one_pos) r]

/-- From the original corrected primitive Euclidean analytic data,
produce the exact full relativistic forward-tube extension of the
unique tempered covariant boundary. No complex-spatial continuation,
hypothetical independent Wightman functions, or extra analytic
axioms are assumed. -/
theorem primitive_OS_full_relativistic_tube {S : FlatScalarFamily}
    (hS : FlatScalarOSAnalyticInput S) :
    ∃ (F : ScalarFamily) (h : ScalarOSAnalyticInput F) (T : TimeTubeFamily),
      PrimitiveOSRealSliceData S h ∧ EuclideanTrace T F ∧
      ∃! U : DistributionFamily, FourierLaplaceBoundary T U ∧
        (∀ (g : Poincare) (n : ℕ) (f : Test n), U n (actTest g n f)=U n f) ∧
        DistributionSpectrum U ∧ ForwardTubeRealization T U := by
  obtain ⟨F,h,T,hR,_,_,hTrace,U,⟨hU,hCov,hSpec⟩,hUnique⟩ := primitive_OS_full_time_tube hS
  refine ⟨F,h,T,hR,hTrace,U,⟨hU,hCov,hSpec,forward_tube_realization hU hSpec hCov⟩,?_⟩
  intro V hV
  exact hUnique V ⟨hV.1,hV.2.1,hV.2.2.1⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube
