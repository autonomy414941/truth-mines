module

public import TruthMines.Results.FourWellLaminateCompletion.Statement.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The ruled set accessible below a subtree containing just one colour of
well. Its positive first-row direction cannot be lost on a finite branch. -/
@[expose] public noncomputable section
namespace TruthMines.Results.FourWellLaminateCompletion
variable {n : ℕ}

@[simp] theorem rows_first (p q : Row n) : rows p q 0 = p := rfl
@[simp] theorem rows_second (p q : Row n) : rows p q 1 = q := rfl

theorem Compatible.symm {A B : Mat n} (h : Compatible A B) : Compatible B A := by
  rcases h with h | ⟨t,h⟩
  · exact Or.inl h.symm
  · right; refine ⟨t,?_⟩
    calc
      _ = -(A 1-B 1) := (neg_sub ..).symm
      _ = t • (B 0-A 0) := by rw [h,← smul_neg,neg_sub]

theorem Split.mass_pos {k : ℕ} {A : Fin k → Mat n} {M : ℝ} {X : Mat n} {m : Fin k → ℝ}
    (T : Split A M X m) : 0 < M := by
  induction T with
  | well _ _ h => exact h
  | plane _ _ h => exact h
  | join _ _ _ _ ih jh => exact add_pos ih jh

/-- Positive ray in the first row, affine line with that same direction in
the second row. -/
def Ruled (p q : Row n) (X : Mat n) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, X 0 = a • p ∧ X 1 = q+b • p

theorem ruled_self (A : Mat n) : Ruled (A 0) (A 1) A :=
  ⟨1,zero_lt_one,0,by simp,by simp⟩

theorem compatible_ruled {p q p' q' : Row n} {X Y : Mat n}
    (hx : Ruled p q X) (hy : Ruled p' q' Y) (co : Compatible X Y) :
    Incident p q p' q' := by
  obtain ⟨a,ha,b,hx₀,hx₁⟩ := hx
  obtain ⟨c,hc,d,hy₀,hy₁⟩ := hy
  rcases co with eq | ⟨t,eq⟩
  · right; right; left
    refine ⟨a/c,div_pos ha hc,?_⟩
    rw [hx₀,hy₀] at eq
    ext j
    have e := congrFun eq j
    simp only [Pi.smul_apply,smul_eq_mul] at e ⊢
    field_simp
    linarith only [e]
  · right; right; right
    refine ⟨b-t*a,d-t*c,?_⟩
    rw [hx₁,hy₁,hx₀,hy₀] at eq
    ext j
    have e := congrFun eq j
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at e ⊢
    linarith only [e]

/-- If precisely one child is on the zero plane, its second row must lie
on the other child's affine line. -/
theorem flat_on_line {p q : Row n} {X Y : Mat n} (hn : p ≠ 0)
    (hx : Ruled p q X) (hy : Y 0 = 0) (co : Compatible X Y) :
    ∃ d : ℝ, Y 1 = q + d • p := by
  obtain ⟨a,ha,b,h₀,h₁⟩ := hx
  rcases co with eq | ⟨t,eq⟩
  · rw [h₀,hy] at eq
    exact False.elim ((smul_ne_zero (ne_of_gt ha) hn) eq)
  · rw [h₀,h₁,hy,sub_zero] at eq
    refine ⟨b-t*a,?_⟩
    ext j
    have e := congrFun eq j
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at e ⊢
    linarith only [e]

theorem root_weighted {X Y Z : Mat n} {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (centre : (u+v) • Z = u • X + v • Y) (i : Fin 2) :
    Z i = (u/(u+v)) • X i + (v/(u+v)) • Y i := by
  have hh := add_pos hu hv
  ext j
  have e := congrFun (congrFun centre i) j
  simp only [Matrix.smul_apply,Matrix.add_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul] at e ⊢
  field_simp
  linarith only [e]

/-- Form a weighted root when first-row coefficients are nonnegative and
at least one is positive, and both second rows lie on one common line. -/
theorem ruled_weighted {p q : Row n} {X Y Z : Mat n} {u v a b c d : ℝ}
    (hu : 0 < u) (hv : 0 < v) (ha : 0 < u*a+v*c)
    (x₀ : X 0 = a • p) (y₀ : Y 0 = c • p)
    (x₁ : X 1 = q+b • p) (y₁ : Y 1 = q+d • p)
    (centre : (u+v) • Z = u • X+v • Y) : Ruled p q Z := by
  have ht := add_pos hu hv
  refine ⟨(u*a+v*c)/(u+v),div_pos ha ht,(u*b+v*d)/(u+v),?_,?_⟩
  · rw [root_weighted hu hv centre 0,x₀,y₀]
    ext j
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    field_simp; ring
  · rw [root_weighted hu hv centre 1,x₁,y₁]
    ext j
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    field_simp; ring

end TruthMines.Results.FourWellLaminateCompletion
end
