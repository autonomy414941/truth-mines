module

public import TruthMines.PairedTrees.Paths

/-! A matching model with finite vertex types and finite port sets.

At a type there is at most one outgoing edge of a given letter. Its port
specifies the class of inverse occurrences to which it can be matched.
The parameters `mass` and `width` are square roots of probabilities. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.PairedTrees

open scoped ComplexOrder

structure Model {T : Type} (A : Type) (P : T → Type) [Fintype A] where
  sees : A → (s : Letter T) → P s.2 → Prop
  thin (x : A) (s : Letter T) (i j : P s.2) : sees x s i → sees x s j → i = j
  mass : A → ℝ
  pos (x : A) : 0 < mass x
  total : ∑ x, mass x ^ 2 = 1
  width : (t : T) → P t → ℝ
  wide (t : T) (i : P t) : 0 < width t i
  balance (s : Letter T) (i : P s.2) :
    (∑ x, if sees x s i then mass x ^ 2 else 0) = width s.2 i ^ 2

namespace Model

variable {T A : Type} {P : T → Type} [Fintype A]

variable (a : Model A P)

/-- Normalized port indicator. -/
def entry (s : Letter T) (x : A) (i : P s.2) : ℝ :=
  if a.sees x s i then a.mass x / a.width s.2 i else 0

def incidence (s : Letter T) : Matrix A (P s.2) ℂ :=
  Matrix.of fun x i => (a.entry s x i : ℂ)

theorem entry_nonneg (s : Letter T) (x : A) (i : P s.2) :
    0 ≤ a.entry s x i := by
  unfold entry
  split
  · exact (div_pos (a.pos x) (a.wide s.2 i)).le
  · exact le_rfl

theorem weighted (s : Letter T) (x : A) (i : P s.2) :
    a.entry s x i * a.width s.2 i = if a.sees x s i then a.mass x else 0 := by
  simp [entry, ite_mul, (a.wide s.2 i).ne']

theorem average (s : Letter T) (i : P s.2) :
    ∑ x, a.entry s x i * a.mass x = a.width s.2 i := by
  apply mul_right_cancel₀ (a.wide s.2 i).ne'
  rw [Finset.sum_mul, ← sq, ← a.balance s i]
  exact sum_congr rfl fun x _ => by
    rw [mul_right_comm, a.weighted]
    simp [ite_mul, sq]

theorem norm_column (s : Letter T) (i : P s.2) :
    ∑ x, a.entry s x i * a.entry s x i = 1 := by
  apply mul_right_cancel₀ (a.wide s.2 i).ne'
  rw [Finset.sum_mul, one_mul]
  conv_rhs => rw [← a.average s i]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_assoc, a.weighted]
  split
  · rfl
  · rename_i h
    simp [entry, h]

theorem isometry (s : Letter T) : (a.incidence s)ᴴ * a.incidence s = 1 := by
  ext i j
  simp only [Matrix.mul_apply, incidence, Matrix.of_apply, conjTranspose_apply,
    Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    simp only [ite_true]
    exact_mod_cast a.norm_column s i
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hi : a.sees x s i
    · have hj : ¬ a.sees x s j := fun hj => h (a.thin x s i j hi hj)
      simp [entry, hj]
    · simp [entry, hi]

end Model

namespace Model
variable {T A : Type} {P : T → Type} [Fintype A] [∀ t, Fintype (P t)] (a : Model A P)

theorem width_bound (s : Letter T) : ∑ i, a.width s.2 i ^ 2 ≤ 1 := by
  simp_rw [← a.balance s]
  rw [Finset.sum_comm, ← a.total]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : ∃ i, a.sees x s i
  · obtain ⟨i, hi⟩ := hx
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hj
      exact ite_eq_right (fun h => hj (a.thin x s j i h hi))
    · simp
  · push Not at hx
    simp [hx, sq_nonneg]

end Model

end TruthMines.PairedTrees
