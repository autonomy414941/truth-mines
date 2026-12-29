module

public import TruthMines.Results.VacuumCurvatureContinuation.KasnerSymbols
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # An exactly time-parallel orthonormal tetrad with unit boost -/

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
open TruthMines.Results.VacuumCumulativeContinuation
namespace Kasner

def legs : Tetrad := fun p a i => if i = a then (scale a (p 0))⁻¹ else 0

theorem smooth (a i : Idx) : ContDiff ℝ ∞ (fun p => legs p a i) := by
  by_cases hi : i = a
  · simp only [legs,hi,↓reduceIte]
    exact ((diff a).comp (coordCLM4 0).contDiff).inv (fun _ => (positive _ _).ne')
  simp only [legs,hi,↓reduceIte]
  exact contDiff_const

theorem time_axis (p : V) : normal (gK p) = legs p 0 :=
  funext (diagonalTimeMetric4_adm_props positive p).2.2.2.2.2

theorem ortho (p : V) (a b : Idx) :
    dotProduct (legs p a) ((gK p).mulVec (legs p b)) =
      if a = b then (if a = 0 then -1 else 1) else 0 := by
  simp only [dotProduct,legs,gK,diagonalTimeMetric4,Matrix.mulVec_diagonal,
    ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  by_cases hab : a = b
  · subst b
    have h := (positive a (p 0)).ne'
    by_cases ha : a = 0
    · subst a
      simp only [↓reduceIte]
      field_simp
    simp only [ha,↓reduceIte]
    field_simp
  simp [hab]

theorem along (p : V) (a i : Idx) :
    dx 0 (fun q => legs q a i) p +
      ∑ j, Coordinate.christoffel dx gK p i 0 j * legs p a j = 0 := by
  simp only [legs,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,symbols]
  by_cases hi : i = a
  · subst i
    have hn := (positive a (p 0)).ne'
    have he := time_deriv p (((diff a).differentiable (by simp) (p 0)).hasDerivAt.inv hn) 0
    simp only [Pi.inv_apply,↓reduceIte] at he
    simp only [↓reduceIte,he]
    field_simp
    ring
  simp only [hi,↓reduceIte,zero_mul,add_zero]
  exact pderivE4_const _ _ _

def transport : Transport gK legs 1 32 where
  domain := univ
  opens := isOpen_univ
  covers := subset_univ _
  smooth a i := (smooth a i).contDiffOn
  ortho p _ := ortho p
  along p _ := along p
  boost p _ := by
    rw [time_axis,ortho]
    norm_num

end Kasner

end TruthMines.Results.VacuumCurvatureContinuation
