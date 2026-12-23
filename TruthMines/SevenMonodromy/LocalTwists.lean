module

public import TruthMines.SevenMonodromy.Normal
public import TruthMines.SevenMonodromy.Ramification
public import TruthMines.SevenMonodromy.EvenMap

/-!
# Local structure of both integral twists

The isomorphisms here start with the integral forms preserved by the
five displayed operators. The same quaternion division algebra occurs
on both factors and for both twists.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

namespace Spin

def coordinates (K : Type) [Field K] :
    (Fin 6 → K) ≃ₗ[K] (Fin 5 → K) × K where
  toFun x := (![x 0, x 1, x 2, x 3, x 4], x 5)
  invFun x := ![x.1 0, x.1 1, x.1 2, x.1 3, x.1 4, x.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := by
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · rfl
  map_add' x y := by
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · rfl
  map_smul' r x := by
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · rfl

def modelEquiv : (form ℚ_[7] splitDiag).IsometryEquiv sevenModel := by
  refine ⟨coordinates ℚ_[7], fun x => ?_⟩
  change six (7 : ℚ_[7]) (-7) (![x 0, x 1, x 2, x 3, x 4], x 5) = _
  rw [six_apply, splitDiag, form_diagonal]
  norm_num [Fin.sum_univ_succ]
  ring

/-- The even Clifford algebra is a pair of rank-two matrix algebras
over the division quaternion algebra with squares three and seven. -/
def Ramified (q : Sq 6) : Prop :=
  Nonempty (CliffordAlgebra.even (form ℚ_[7] q) ≃ₐ[ℚ_[7]] factor × factor) ∧
    (∀ x : D (7 : ℚ_[7]), x ≠ 0 → IsUnit x)

theorem ramified_of_normal {q : Sq 6}
    (e : Nonempty ((form ℚ_[7] splitDiag).IsometryEquiv (form ℚ_[7] q))) :
    Ramified q := by
  obtain ⟨i⟩ := e
  obtain ⟨⟨a⟩, h⟩ := ramified
  exact ⟨⟨(evenEquiv (i.symm.trans modelEquiv)).trans a⟩, h⟩

theorem both_ramified : Ramified atSeven ∧ Ramified otherSeven :=
  ⟨ramified_of_normal (atSeven_normal _), ramified_of_normal (otherSeven_normal _)⟩

end Spin

end

end TruthMines.SevenMonodromy
