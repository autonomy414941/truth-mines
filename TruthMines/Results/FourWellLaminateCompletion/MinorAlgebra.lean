module

public import TruthMines.Results.FourWellLaminateCompletion.JoinGeometry
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

/-! Vanishing minors for two vectors, and the elementary three-vector
elimination used for laws on at most three wells. -/
@[expose] public noncomputable section
namespace TruthMines.Results.FourWellLaminateCompletion
variable {n : ℕ}

theorem minor_zero_of_dependent {p q : Row n} (t : ℝ) (h : q = t • p) (i j : Fin n) :
    minor p q i j = 0 := by simp [h,minor]; ring

theorem multiple_of_all_minors {p q : Row n} (hp : p ≠ 0) (h : ∀ i j, minor p q i j = 0) :
    ∃ t : ℝ, q = t • p := by
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra! he
    exact hp (funext he)
  refine ⟨q i / p i,?_⟩
  ext j
  have e := h i j
  simp only [minor] at e
  simp only [Pi.smul_apply,smul_eq_mul]
  field_simp
  linarith only [e]

/-- Cramer's rule using any nonzero two-coordinate pivot. -/
theorem extension_on_pivot {p r v : Row n} {i j : Fin n} (h : minor p r i j ≠ 0)
    (hdet : ∀ l, p i * (r j*v l-r l*v j) -
      p j * (r i*v l-r l*v i) + p l * (r i*v j-r j*v i) = 0) :
    ∃ a b : ℝ, v = a • p + b • r := by
  refine ⟨minor v r i j / minor p r i j, minor p v i j / minor p r i j,?_⟩
  ext l
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  simp only [minor] at *
  linear_combination hdet l

/-- From p∧v+r∧z=0 and independence of p,r, both v,z belong to the
two-plane they span. This uses three-coordinate minors only as identities
deduced from the *two*-minor hypotheses, not as input constraints. -/
theorem two_row_span {p r v z : Row n} {i j : Fin n} (h : minor p r i j ≠ 0)
    (hb : ∀ l m, minor p v l m + minor r z l m = 0) :
    (∃ a b : ℝ, v = a • p + b • r) ∧ (∃ a b : ℝ, z = a • p + b • r) := by
  constructor
  · apply extension_on_pivot h
    intro l
    dsimp only [minor] at hb
    linear_combination -(r i) * hb j l + (r j) * hb i l - (r l) * hb i j
  · apply extension_on_pivot h
    intro l
    dsimp only [minor] at hb
    linear_combination (p i) * hb j l - (p j) * hb i l + (p l) * hb i j

end TruthMines.Results.FourWellLaminateCompletion
end
