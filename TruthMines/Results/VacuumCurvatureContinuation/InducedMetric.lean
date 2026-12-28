module

public import TruthMines.Results.VacuumCurvatureContinuation.Acausal

/-! # Metric pullback through the frame-valued differential -/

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

def formAt (m : Mat) (x y : V) := dotProduct (flat x) (m.mulVec (flat y))

structure Model (m : Mat) (J : V →L[ℝ] V) (r d : ℝ) : Prop where
  pos : 0 < r
  small : r < 1
  scale : dilation r d
  near : ‖J - diag d‖ ≤ r/256
  pair : ∀ x y, formAt m x y = mink (J x) (J y)

variable {F : V → V} {p : V}

theorem derivative_entry (h : DifferentiableAt ℝ F p) (i j : Idx) :
    jacMatrix4 F p i j = fderiv ℝ F p (Frame.d j) i :=
  DFunLike.congr_fun ((((EuclideanSpace.proj i : V →L[ℝ] ℝ)).hasFDerivAt.comp p h.hasFDerivAt).fderiv)
    (Frame.d j)

theorem derivative_column (h : DifferentiableAt ℝ F p) (v : V) :
    (jacMatrix4 F p).mulVec (flat v) = flat (fderiv ℝ F p v) := by
  funext i
  have hi := congrArg (fun w => flat (fderiv ℝ F p w) i) (decompose v)
  dsimp only at hi
  rw [← hi,map_sum,map_sum,Finset.sum_apply]
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro j _
  change jacMatrix4 F p i j * flat v j = _
  rw [derivative_entry h,map_smul,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem pulled (g : Tensor) (h : DifferentiableAt ℝ F p) (x y : V) :
    formAt (pullbackSym2Field4 g F p) x y =
      formAt (g (F p)) (fderiv ℝ F p x) (fderiv ℝ F p y) := by
  unfold formAt
  rw [pullbackSym2Field4_eq_matrix_mul,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,derivative_column h,derivative_column h]

namespace Setup

variable {X : Type*} [TopologicalSpace X] {dev : VacuumDevelopment4 X}
  {Φ : V → X} {E : Tetrad} {R Λ M r A T d : ℝ}
  {c : Setup (dev.pullbackMetric Φ) E R Λ M r} (w : c.Width A T)
  (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
include w W

theorem Width.agree (hd : dilation r d) (hp : p ∈ wedge T r) :
    dev.pullbackMetric (Φ ∘ c.patch d) p =
      pullbackSym2Field4 (dev.pullbackMetric Φ) (c.patch d) p :=
  pullbackMetric_comp_of_compatible dev W.compatible_chart W.chart.open_target
    Subset.rfl W.eq_symm_on_target (W.cone_subset_target
    (interior_subset (c.patch_at hd (w.full hp))))
    ((c.patch_smooth hd (w.full hp)).differentiableAt (by simp))

theorem Width.model (hd : dilation r d) (he : slopeCost Λ M*T ≤ r/256) (hp : p ∈ wedge T r) :
    Model (dev.pullbackMetric (Φ ∘ c.patch d) p)
      (jac (dev.pullbackMetric Φ) E (c.patch d) p) r d := by
  refine ⟨c.size.pos,c.size.one,hd,(w.close hd hp).trans he,?_⟩
  intro x y
  rw [w.agree W hd hp,pulled _ ((c.patch_smooth hd (w.full hp)).differentiableAt (by simp))]
  exact (local_mink c.ctrl.data (interior_subset (c.patch_at hd (w.full hp))) _ _).symm

end Setup

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
