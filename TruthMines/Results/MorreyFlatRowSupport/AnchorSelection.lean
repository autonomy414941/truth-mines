module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Basic.Real.Basic

/-! The planar selection step only needs the values at the current atoms.
There is no infinitary generic-position or chamber-density hypothesis. -/
@[expose] public section
namespace TruthMines.Results.MorreyFlatRowSupport

/-- Either two vanishing-affine-function atoms share an actual zero anchor, or
two functions have the same strict positive and negative signs somewhere.
The `near` hypotheses mean that the i-th function changes sign near its
anchor without changing a strict sign of another function there. -/
theorem select_at_anchors {I S : Type*} (x : I → S) (L : I → S → ℝ) (i₀ : I)
    (diag : ∀ i, L i (x i) = 0)
    (balancedSigns : ∀ i, (∀ j, j ≠ i → L j (x i) ≠ 0) →
      ∃ a b, 0 < L a (x i) ∧ L b (x i) < 0)
    (nearPos : ∀ i j, 0 < L j (x i) → ∃ y, 0 < L i y ∧ 0 < L j y)
    (nearNeg : ∀ i j, L j (x i) < 0 → ∃ y, L i y < 0 ∧ L j y < 0) :
    (∃ i j, i ≠ j ∧ L i (x j) = 0) ∨
    (∃ i j, i ≠ j ∧ (∃ y, 0 < L i y ∧ 0 < L j y) ∧
      (∃ y, L i y < 0 ∧ L j y < 0)) := by
  classical
  by_cases common : ∃ i j, i ≠ j ∧ L i (x j) = 0
  · exact Or.inl common
  right
  have nonzero {i j : I} (hn : i ≠ j) : L i (x j) ≠ 0 := fun h => common ⟨i,j,hn,h⟩
  by_contra never
  have symmetricPos {i j : I} (hji : 0 < L j (x i)) : 0 < L i (x j) := by
    have hne : i ≠ j := by rintro rfl; simpa [diag] using hji
    rcases lt_or_gt_of_ne (nonzero hne) with neg | pos
    · obtain ⟨u,hu,hv⟩ := nearNeg j i neg
      exact (never ⟨i,j,hne,nearPos i j hji, u,hv,hu⟩).elim
    · exact pos
  have symmetricNeg {i j : I} (hji : L j (x i) < 0) : L i (x j) < 0 := by
    have hne : i ≠ j := by rintro rfl; simpa [diag] using hji
    rcases lt_or_gt_of_ne (nonzero hne) with neg | pos
    · exact neg
    · exact (lt_asymm hji (symmetricPos pos)).elim
  obtain ⟨a,b,ha,hb⟩ := balancedSigns i₀ fun _ h => nonzero h
  have hab : b ≠ a := by rintro rfl; exact lt_asymm ha hb
  have hia : i₀ ≠ a := by rintro rfl; simpa [diag] using ha
  have hib : i₀ ≠ b := by rintro rfl; simpa [diag] using hb
  rcases lt_or_gt_of_ne (nonzero hab) with h | h
  · exact never ⟨i₀,a,hia,nearPos _ _ ha, x b,symmetricNeg hb,symmetricNeg h⟩
  · exact never ⟨i₀,b,hib,⟨x a,symmetricPos ha,h⟩,nearNeg _ _ hb⟩

end TruthMines.Results.MorreyFlatRowSupport
end
