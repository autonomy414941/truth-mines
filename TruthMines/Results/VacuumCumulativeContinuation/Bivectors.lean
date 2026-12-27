module

public import TruthMines.Results.VacuumCumulativeContinuation.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # Bivector slots and the two trace-free blocks -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Pointwise
namespace TruthMines.Results.VacuumCumulativeContinuation

/-- Five independent real entries of a symmetric trace-free 3 by 3 matrix. -/
structure STF where
  xx : ℝ
  xy : ℝ
  xz : ℝ
  yy : ℝ
  yz : ℝ

namespace STF

def val (A : STF) : Fin 3 → Fin 3 → ℝ :=
  ![![A.xx,A.xy,A.xz],![A.xy,A.yy,A.yz],![A.xz,A.yz,-A.xx-A.yy]]

end STF

namespace Polar

abbrev Entries := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ
abbrev Blocks := Fin 6 → Fin 6 → ℝ

/-- The order is 01, 02, 03, 23, 31, 12. -/
def select (f : Fin 4 → Fin 4 → ℝ) : Fin 6 → ℝ :=
  ![f 0 1, f 0 2, f 0 3, f 2 3, f 3 1, f 1 2]

def skew (v : Fin 6 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0,v 0,v 1,v 2],![-v 0,0,v 5,-v 4],
    ![-v 1,-v 5,0,v 3],![-v 2,v 4,-v 3,0]]

def expand (U : Blocks) : Entries := fun i j k l =>
  skew (fun a => skew (U a) k l) i j

def take (W : Entries) : Blocks := fun a b =>
  select (fun i j => select (W i j) b) a

private theorem recover {f : Fin 4 → Fin 4 → ℝ} (hf : ∀ i j, f i j = -f j i) :
    skew (select f) = f := by
  have hd (i : Fin 4) : f i i = 0 := by linarith only [hf i i]
  funext i j
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (hd _).symm | exact (hf _ _).symm

theorem rebuild {W : Entries} (h : ∀ i j k l, W i j k l = -W j i k l)
    (h' : ∀ i j k l, W i j k l = W k l i j) : expand (take W) = W := by
  have hs (i j k l : Fin 4) : W i j k l = -W i j l k := by
    rw [h',h,h' l]
  have ha (i j : Fin 4) : skew (select (W i j)) = W i j := recover (hs i j)
  have hb (a : Fin 6) (k l : Fin 4) : skew (take W a) k l = select (fun i j => W i j k l) a := by
    fin_cases a <;> exact congrFun (congrFun (ha _ _) k) l
  funext i j k l
  simp only [expand,hb]
  exact congrFun (congrFun (recover (f := fun a b => W a b k l) (fun a b => h a b k l)) i) j

theorem take_symmetric {W : Entries} (h : ∀ i j k l, W i j k l = W k l i j)
    (a b : Fin 6) : take W a b = take W b a := by
  fin_cases a <;> fin_cases b <;> exact h _ _ _ _

/-- Both off-diagonal blocks are B. The spatial diagonal block is -A. -/
def pair (A B : STF) : Blocks :=
  ![![A.xx,A.xy,A.xz,B.xx,B.xy,B.xz],
    ![A.xy,A.yy,A.yz,B.xy,B.yy,B.yz],
    ![A.xz,A.yz,-A.xx-A.yy,B.xz,B.yz,-B.xx-B.yy],
    ![B.xx,B.xy,B.xz,-A.xx,-A.xy,-A.xz],
    ![B.xy,B.yy,B.yz,-A.xy,-A.yy,-A.yz],
    ![B.xz,B.yz,-B.xx-B.yy,-A.xz,-A.yz,A.xx+A.yy]]

end Polar

end TruthMines.Results.VacuumCumulativeContinuation
