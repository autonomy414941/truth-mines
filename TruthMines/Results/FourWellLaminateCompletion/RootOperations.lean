module

public import TruthMines.Results.FourWellLaminateCompletion.WeightedMinors
import Mathlib.Tactic.Module

/-! Operations on genuine positive-weight partial splitting trees, not
merely on supports or convex hulls. -/
@[expose] public noncomputable section
namespace TruthMines.Results.FourWellLaminateCompletion

structure Root {k n : ℕ} (A : Fin k → Mat n) where
  w : ℝ
  X : Mat n
  orig : Fin k → ℝ
  tree : Split A w X orig

namespace Root
variable {k n : ℕ} {A : Fin k → Mat n}

theorem pos (x : Root A) : 0 < x.w := x.tree.mass_pos

def well (i : Fin k) (u : ℝ) (hu : 0 < u) : Root A :=
  ⟨u,A i,Pi.single i u,.well i u hu⟩

def plane (q : Row n) (u : ℝ) (hu : 0 < u) : Root A :=
  ⟨u,rows 0 q,0,.plane q u hu⟩

def bary (x y : Root A) : Mat n :=
  (x.w/(x.w+y.w)) • x.X + (y.w/(x.w+y.w)) • y.X

theorem bary_eq (x y : Root A) : (x.w+y.w) • bary x y=x.w • x.X+y.w • y.X := by
  have pos := add_pos x.pos y.pos
  simp only [bary,smul_add,smul_smul]
  congr 1 <;> congr 1 <;> field_simp

def join (x y : Root A) (h : Compatible x.X y.X) : Root A :=
  ⟨x.w+y.w,bary x y,x.orig+y.orig,.join x.tree y.tree h (bary_eq x y)⟩

/-- Weighted first row and weighted quadratic minor attached to a subtree. -/
def first (x : Root A) : Row n := x.w • x.X 0

def mins (x : Root A) : Fin n → Fin n → ℝ := fun i j => x.w*minor (x.X 0) (x.X 1) i j

@[simp] theorem first_join (x y : Root A) (h : Compatible x.X y.X) :
    (join x y h).first=x.first+y.first := congrFun (bary_eq x y) 0

@[simp] theorem mins_join (x y : Root A) (h : Compatible x.X y.X) :
    (join x y h).mins=x.mins+y.mins := by
  funext i j; exact minor_at_join h x.pos y.pos (bary_eq x y) i j

@[simp] theorem first_plane (q : Row n) (u : ℝ) (hu : 0 < u) :
    (plane (A:=A) q u hu).first=0 := by simp [plane,first]

@[simp] theorem mins_plane (q : Row n) (u : ℝ) (hu : 0 < u) :
    (plane (A:=A) q u hu).mins=0 := by funext i j; simp [plane,mins,minor]

/-- Exactly one correcting leaf moves a root along its second-row line and
decreases its first row from p to p/(1+h), with h>0. No bounded domain
hypothesis is imposed in this theorem. -/
def shift (x : Root A) (h : ℝ) (hh : 0<h) (t : ℝ) : Root A :=
  let y := plane (A:=A) (x.X 1 + ((1+h)/h*t) • x.X 0) (h*x.w) (mul_pos hh x.pos)
  join x y (Or.inr ⟨-((1+h)/h*t),by
    change x.X 1 - (x.X 1+((1+h)/h*t) • x.X 0) = _ • (x.X 0-0)
    rw [sub_zero,neg_smul]
    abel⟩)

theorem shift_info (x : Root A) (h : ℝ) (hh : 0<h) (t : ℝ) :
    let y := shift x h hh t
    y.X 0 = (1/(1+h)) • x.X 0 ∧ y.X 1 = x.X 1+t • x.X 0 ∧
      y.orig=x.orig ∧ y.first=x.first ∧ y.mins=x.mins := by
  dsimp only
  have hw := x.pos
  have ha : 0 < 1+h := by linarith
  have hc : x.w+h*x.w = (1+h)*x.w := by ring
  refine ⟨?_,?_,by simp [shift,join,plane],?_,?_⟩
  · ext j
    simp [shift,join,bary,plane,Matrix.add_apply,Matrix.smul_apply,hc]
    field_simp
  · ext j
    simp [shift,join,bary,plane,Matrix.add_apply,Matrix.smul_apply,hc]
    field_simp; ring
  · simp only [shift,first_join,first_plane,add_zero]
  · simp only [shift,mins_join,mins_plane,add_zero]

end Root
end TruthMines.Results.FourWellLaminateCompletion
end
