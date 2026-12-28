module

public import TruthMines.Results.VacuumCurvatureContinuation.RadialMap

/-! # Differentiation in the radial and label variables -/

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
namespace Radial

def axis : Parcel := (1,0)
def label (v : V) : Parcel := (0,v)

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : Parcel} {F : Parcel → X}
    {L : Parcel → X →L[ℝ] Y}

def diff (i : Parcel) (F : Parcel → X) (r : Parcel) : X := fderiv ℝ F r i

theorem diff_smooth (h : ContDiffAt ℝ ∞ F r) (i : Parcel) :
    ContDiffAt ℝ ∞ (diff i F) r :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem diff_regular (h : ContDiffAt ℝ ∞ F r) (i : Parcel) :
    DifferentiableAt ℝ (diff i F) r :=
  (diff_smooth h i).differentiableAt (by simp)

theorem diff_eq {G : Parcel → X} (h : F =ᶠ[𝓝 r] G) (i : Parcel) :
    diff i F r = diff i G r := DFunLike.congr_fun (h.fderiv_eq (𝕜 := ℝ)) _

theorem diff_add {G : Parcel → X} (hf : DifferentiableAt ℝ F r)
    (hg : DifferentiableAt ℝ G r) (i : Parcel) :
    diff i (fun p => F p + G p) r = diff i F r + diff i G r :=
  DFunLike.congr_fun (fderiv_add hf hg) _

theorem diff_eval (hl : DifferentiableAt ℝ L r) (x : X) (i : Parcel) :
    diff i (fun p => L p x) r = diff i L r x :=
  DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ Y x).hasFDerivAt.comp r
    hl.hasFDerivAt).fderiv) _

theorem diff_apply (hl : DifferentiableAt ℝ L r) (hf : DifferentiableAt ℝ F r) (i : Parcel) :
    diff i (fun p => L p (F p)) r = L r (diff i F r) + diff i L r (F r) :=
  DFunLike.congr_fun (hl.hasFDerivAt.clm_apply hf.hasFDerivAt).fderiv _

theorem diff_chain {f : X → Y} (hf : DifferentiableAt ℝ f (F r))
    (h : DifferentiableAt ℝ F r) (i : Parcel) :
    diff i (fun p => f (F p)) r = fderiv ℝ f (F r) (diff i F r) :=
  DFunLike.congr_fun (hf.hasFDerivAt.comp r h.hasFDerivAt).fderiv _

theorem diff_comm (h : ContDiffAt ℝ ∞ F r) (i j : Parcel) :
    diff i (diff j F) r = diff j (diff i F) r := by
  have hf := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  change diff i (fun p => fderiv ℝ F p j) r = diff j (fun p => fderiv ℝ F p i) r
  rw [diff_eval hf,diff_eval hf]
  exact h.isSymmSndFDerivAt (by simp) i j

theorem axis_rate (h : DifferentiableAt ℝ F r) :
    HasDerivAt (fun s => F (s,r.2)) (diff axis F r) r.1 :=
  h.hasFDerivAt.comp_hasDerivAt r.1 ((hasDerivAt_id r.1).prodMk (hasDerivAt_const r.1 r.2))

theorem label_rate (h : DifferentiableAt ℝ F r) (v : V) :
    fderiv ℝ (fun u => F (r.1,u)) r.2 v = diff (label v) F r :=
  DFunLike.congr_fun (h.hasFDerivAt.comp r.2
    ((hasFDerivAt_const r.1 r.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) r.2))).fderiv _

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
