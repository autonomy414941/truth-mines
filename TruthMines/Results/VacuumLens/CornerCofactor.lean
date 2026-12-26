module

public import TruthMines.Results.VacuumLens.BoundaryEnds
import Mathlib.Tactic.Ring

/-!
# The shear at the first junction and its two inverse numerators
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

open Test

namespace Exterior

variable (e : Exterior)

/- The first two rows here are the rows of the junction matrix.
The last uses the unscaled axis, with the factor w-L removed. -/
@[expose] noncomputable def tt := e.A.form e.h e.B e.A.rowT e.A.rowT
@[expose] noncomputable def tf := e.A.form e.h e.B e.A.rowT e.A.rowF
@[expose] noncomputable def ff := e.A.form e.h e.B e.A.rowF e.A.rowF
@[expose] noncomputable def ta := e.A.form e.h e.B e.A.rowT axis
@[expose] noncomputable def fa := e.A.form e.h e.B e.A.rowF axis
@[expose] noncomputable def aa := e.A.form e.h e.B axis axis

theorem neighbour_expansion (X : ℝ) :
    e.neighbour X = e.ff X + 2*(e.n*(e.A.tip-X))*e.fa X +
      (e.n*(e.A.tip-X))^2*e.aa X :=
  e.A.shift_axis e.h e.B X e.A.f _

variable {e} {X : ℝ}

theorem paired.shear (p : e.paired X) :
    e.tt X*(e.ff X*e.aa X-e.fa X^2) - e.tf X*(e.tf X*e.aa X-e.fa X*e.ta X) +
      e.ta X*(e.tf X*e.fa X-e.ff X*e.ta X) = -1 := by
  refine Eq.trans ?_ p.1
  unfold tt tf ff ta fa aa
  rw [Matrix.det_fin_three, e.A.form_basis e.h e.B e.A.rowT e.A.rowT,
    e.A.form_basis e.h e.B e.A.rowT e.A.rowF,
    e.A.form_basis e.h e.B e.A.rowF e.A.rowF,
    e.A.form_left e.h e.B e.A.rowT axis, e.A.form_left e.h e.B e.A.rowF axis]
  simp [Chain.matrix,Chain.rowT,Chain.rowF]
  ring

theorem paired.mixed (p : e.paired X) :
    e.B.form e.h e.A clock e.A.dual (e.h-X) =
      e.ta X*e.ff X - e.tf X*e.fa X := by
  have hf := p.2
  have h₁ := congrFun (congrFun hf 0) 0
  have h₂ := congrFun (congrFun hf 0) 1
  have h₃ := congrFun (congrFun hf 0) 2
  simp [inverseFrame,toInverse,Chain.matrix,Matrix.adjugate_fin_three] at h₁ h₂ h₃
  rw [neg_eq_iff_eq_neg] at h₂
  unfold ta ff tf fa
  rw [e.B.form_right e.h e.A clock e.A.dual, e.A.form_left e.h e.B e.A.rowT axis,
    e.A.form_basis e.h e.B e.A.rowF e.A.rowF, e.A.form_basis e.h e.B e.A.rowT e.A.rowF,
    e.A.form_left e.h e.B e.A.rowF axis]
  simp only [Chain.dual,Chain.rowT,Chain.rowF,h₁,h₂,h₃]
  ring

theorem paired.angle (p : e.paired X) :
    e.B.form e.h e.A e.A.dual e.A.dual (e.h-X) = e.tf X^2 - e.tt X*e.ff X := by
  have hf := p.2
  have h₁ := congrFun (congrFun hf 0) 0
  have h₂ := congrFun (congrFun hf 0) 1
  have h₃ := congrFun (congrFun hf 0) 2
  have h₄ := congrFun (congrFun hf 1) 1
  have h₅ := congrFun (congrFun hf 1) 2
  have h₆ := congrFun (congrFun hf 2) 2
  simp [inverseFrame,toInverse,Chain.matrix,Matrix.adjugate_fin_three] at h₁ h₂ h₃ h₄ h₅ h₆
  rw [neg_eq_iff_eq_neg] at h₂ h₅
  unfold tt ff tf
  rw [e.B.form_basis e.h e.A e.A.dual e.A.dual,e.A.form_basis e.h e.B e.A.rowT e.A.rowT,
    e.A.form_basis e.h e.B e.A.rowF e.A.rowF,e.A.form_basis e.h e.B e.A.rowT e.A.rowF]
  simp only [Chain.dual,Chain.rowT,Chain.rowF,h₁,h₂,h₃,h₄,h₅,h₆]
  ring

end Exterior

end TruthMines.Results.VacuumLens
