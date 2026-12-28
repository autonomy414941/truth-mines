module

public import TruthMines.Results.WeylBlackLens.Frames
public import TruthMines.Results.WeylBlackLens.Statement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The spherical rod pattern with arbitrary length and generator
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

def polarAxis (h : ℝ) (d : End) : Chain := ⟨{h},fun _ => d.standard,h⟩

def sphericalPattern (h : ℝ) (n : Vec) : Pattern :=
  ⟨h,polarAxis h .left,polarAxis h .right,n,fun _ => .smooth⟩

theorem spherical_shape (h : ℝ) (n : Vec) :
    (sphericalPattern h n).diagram = ([(0,1)],[(1,0)],1) := by
  simp [Pattern.diagram,sphericalPattern,polarAxis,End.standard,index]

theorem spherical_end (w : Weyl) (h : ℝ) (n : Vec) (d : End) :
    AxialEnd w (sphericalPattern h n) d := by
  have he : (sphericalPattern h n).chain d = polarAxis h d := by cases d <;> rfl
  have hl : (sphericalPattern h n).h = h := rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [he,hl,polarAxis,adjacent]
  cases d <;> norm_num [End.standard]

theorem spherical_low (h : ℝ) (n : Vec) {z : ℝ} (hz : z < 0) :
    (sphericalPattern h n).n z = End.left.unit := by
  ext i
  fin_cases i <;> simp [Pattern.n,hz,sphericalPattern,Chain.direction,polarAxis,
    rotation,End.standard,End.unit,End.index]

theorem spherical_high {h : ℝ} (n : Vec) (hh : 0 ≤ h) {z : ℝ} (hz : h < z) :
    (sphericalPattern h n).n z = End.right.unit := by
  ext i
  fin_cases i <;> simp [Pattern.n,hz,(hh.trans_lt hz).not_gt,sphericalPattern,Chain.direction,
    polarAxis,rotation,End.standard,End.unit,End.index]

end

end TruthMines.Results.WeylBlackLens
