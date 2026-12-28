module

public import TruthMines.Results.VacuumHarmonicContinuation.SpatialInterpolation
public import TruthMines.Results.VacuumCumulativeContinuation.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # Time rescaling for the larger cone -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

def compress : V →L[ℝ] V := ContinuousLinearMap.id ℝ V -
  (coordCLM4 0).smulRight ((1/2:ℝ) • basisE4 0)

def scaleDir (d : Idx) : ℝ := if d = 0 then 1 else 1/2

def reduceCurrent (J : Idx → V → ℝ) (d : Idx) (p : V) :=
  scaleDir d * J d (compress p)

theorem compress_time (p : V) : compress p 0 = p 0 / 2 := by
  simp [compress,coordCLM4,basisE4]
  ring

theorem compress_space (p : V) (i : J) : compress p i.succ = p i.succ := by
  simp [compress,basisE4,EuclideanSpace.single]

theorem compress_point (s : ℝ) (x : Vec3) :
    compress (point (2*s) x) = point s x := by
  ext i
  refine Fin.cases ?_ (fun j => compress_space _ _) i
  rw [compress_time]
  change 2*s/2 = s
  ring

theorem compress_basis (i : Idx) : scaleDir i • compress (basisE4 i) =
    (1/2:ℝ) • basisE4 i := by
  obtain rfl|hi := eq_or_ne i 0
  · simp [scaleDir,compress,coordCLM4,basisE4]
    module
  simp [scaleDir,hi,compress,coordCLM4,basisE4,EuclideanSpace.single,Ne.symm hi]

variable {G : Idx → V → ℝ} {p : V}

def Regular (G : Idx → V → ℝ) (p : V) :=
  ∀ d, ContDiffAt ℝ 1 (G d) p

theorem regular_open (G : Idx → V → ℝ) : IsOpen {p | Regular G p} :=
  isOpen_iff_mem_nhds.mpr fun _ hp => eventually_all.mpr fun d => (hp d).eventually (by simp)

theorem reduce_reg (h : Regular G (compress p)) : Regular (reduceCurrent G) p :=
  fun d => contDiffAt_const.mul ((h d).comp p compress.contDiff.contDiffAt)

theorem reduce_partial (h : Regular G (compress p)) (d : Idx) :
    pderivE4 d (reduceCurrent G d) p = (1/2:ℝ) * pderivE4 d (G d) (compress p) := by
  have he := (((h d).differentiableAt one_ne_zero).hasFDerivAt.comp p
    compress.hasFDerivAt).const_mul (scaleDir d)
  unfold reduceCurrent pderivE4
  change fderiv ℝ (fun y => scaleDir d * (G d ∘ compress) y) p (basisE4 d) = _
  rw [he.fderiv,smul_apply,ContinuousLinearMap.comp_apply,← map_smul,compress_basis,
    map_smul,smul_eq_mul]

def flatDiv (G : Idx → V → ℝ) (p : V) := ∑ i, pderivE4 i (G i) p

def cut (t : ℝ) (f : V → ℝ) := ∫ x in ball t, f (point t x)

def reducedCut (G : Idx → V → ℝ) (s : ℝ) :=
  ∫ x in ballAt s, reduceCurrent G 0 (point s x)

theorem reduced_cut (G : Idx → V → ℝ) (t : ℝ) :
    reducedCut G (2*t) = cut t (G 0) := by
  simp only [reducedCut,ballAt,cut,ball,reduceCurrent,scaleDir,ite_true,one_mul,compress_point,
    mul_neg]

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
