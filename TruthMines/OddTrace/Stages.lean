module

public import TruthMines.OddTrace.Branch
public import TruthMines.OddTrace.Radicals
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# The two successive quadratic extensions

For a transcendental abscissa, adjoining the ordinate and then a
root of the quadratic defining the common lift has degrees two and
two over the coefficient field with the abscissa adjoined.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Branch

open Polynomial IntermediateField

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [CharZero k]
  {x y z : L} {σ g : k}

omit [CharZero k] in
theorem eval_nonsquare (hx : Transcendental k x) {P : k[X]}
    (h : ¬IsSquare (algebraMap k[X] (RatFunc k) P)) :
    ¬IsSquare (aeval (AdjoinSimple.gen k x) P) := by
  intro hs
  have he := hs.map (RatFunc.algEquivOfTranscendental x hx).symm
  rw [RatFunc.algEquivOfTranscendental_symm_aeval] at he
  exact h he

theorem two_stages (hx : Transcendental k x)
    (hs : σ^2 = 1) (hg : g ≠ 2*σ) (hg' : g ≠ -(2*σ))
    (hy : y^2 = (x + 2*algebraMap k L σ)*(dickson x + algebraMap k L g))
    (hz : z^2+1 = x*z) :
    Module.finrank k⟮x⟯ k⟮x⟯⟮y⟯ = 2 ∧
    Module.finrank k⟮x⟯⟮y⟯ k⟮x⟯⟮y⟯⟮2*z-x⟯ = 2 := by
  have hp := eval_nonsquare hx (branch_nonsquare hs hg)
  have hq := eval_nonsquare hx (disc_nonsquare k)
  have hm := eval_nonsquare hx (product_nonsquare hs hg')
  rw [map_mul] at hm
  have hy' : y^2 = algebraMap k⟮x⟯ L (aeval (AdjoinSimple.gen k x) (branch g σ)) := by
    rw [← aeval_algebraMap_apply]
    simp [branch,phi,hy,dickson,map_ofNat]
  refine ⟨degree_two hp hy',degree_two (separate hp hq hm hy') ?_⟩
  rw [← IsScalarTower.algebraMap_apply,← aeval_algebraMap_apply]
  simp [disc,map_ofNat]
  linear_combination 4*hz

end Branch

end Twist

end

end TruthMines.OddTrace
