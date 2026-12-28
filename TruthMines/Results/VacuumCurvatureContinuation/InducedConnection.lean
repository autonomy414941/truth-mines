module

public import TruthMines.Results.VacuumCurvatureContinuation.AccelerationEntries

/-! # Recovering the new connection from covariant accelerations -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open TruthMines.Results.VacuumCurvatureContinuation.Radial
namespace Fermi

variable {g m : Tensor} {E : Tetrad} {R Λ : ℝ} {F : V → V} {S : Set V} {q : V}

theorem christoffel_local (he : m =ᶠ[𝓝 q] g) : christoffel4 m q = christoffel4 g q := by
  have hd (i j k : Idx) :
      pderivE4 i (fun x => m x j k) q = pderivE4 i (fun x => g x j k) q :=
    DFunLike.congr_fun ((show (fun x => m x j k) =ᶠ[𝓝 q] fun x => g x j k from
      he.mono fun _ hx => congrFun (congrFun hx j) k).fderiv_eq (𝕜 := ℝ)) (d i)
  funext i j k
  simp only [christoffel4,he.eq_of_nhds,hd]

def coefficients (m : Tensor) (q : V) (a b : Idx) := vec fun i => christoffel4 m q i a b

theorem Change.nonsingular (h : Change S F) (hq : q ∈ S) : IsUnit (jacMatrix4 F q).det := by
  rw [jacMatrix4_det_eq_linearMap_det ((h.smooth _ hq).differentiableAt (by simp))]
  exact (h.linear hq).toLinearEquiv.isUnit_det'

theorem transport_symbols {U : Set V} (hu₀ : IsOpen U)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) U)
    (hl : IsLorentzianMetric4 g U) (ho : IsOpen S)
    (hf : ∀ q ∈ S, ContDiffAt ℝ ∞ F q)
    (hi : ∀ q ∈ S, IsUnit (jacMatrix4 F q).det)
    (hs : MapsTo F S U) (hq : q ∈ S)
    (he : m =ᶠ[𝓝 q] pullbackSym2Field4 g F) (a b : Idx) :
    fderiv ℝ F q (coefficients m q a b) = acceleration g F q (d a) (d b) := by
  have hu : ∀ i : Idx, ContDiffOn ℝ (2:ℕ) (fun y => F y i) S :=
    contDiffOn_spacetimePt4_iff.mp
      (fun y hy => ((hf y hy).of_le (by simp)).contDiffWithinAt)
  have hv := christoffel4_pullback_eq hu₀ ho
    (fun i j => (hg i j).of_le (by simp)) hl hu hs hi hq
  have hz : flat (coefficients m q a b) =
      ((jacMatrix4 F q)⁻¹).mulVec (flat (acceleration g F q (d a) (d b))) := by
    funext i
    change christoffel4 m q i a b = _
    rw [christoffel_local he,hv]
    unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl ?_
    intro j _
    exact congrArg (((jacMatrix4 F q)⁻¹ i j) * ·) (acceleration_component g (hf q hq) j a b).symm
  apply (show Function.Injective flat from fun x y hxy =>
    by simpa using congrArg vec hxy)
  rw [← derivative_column ((hf q hq).differentiableAt (by simp)),hz,
    Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (hi q hq),Matrix.one_mulVec]

theorem pulled_coefficients (h : Data g E R Λ) (hf : Change S F)
    (hs : MapsTo F S (cone R)) (hq : q ∈ S)
    (he : m =ᶠ[𝓝 q] pullbackSym2Field4 g F) (a b : Idx) :
    fderiv ℝ F q (coefficients m q a b) = acceleration g F q (d a) (d b) :=
  transport_symbols h.reg.domain h.reg.smooth h.reg.vacuum.lorentzian hf.opens
    hf.smooth (fun _ hx => hf.nonsingular hx) (hs.mono_right h.sub) hq he a b

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
