import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Cylinder equations for finitely dependent proper colorings

We use contiguous words, as in Holroyd and Liggett, *Finitely dependent coloring*
(2016), arXiv:1403.2448. The equations are stated for probabilities. Summing
over a one-site gap encodes independence of the words on its two sides.
Taking either word empty gives marginal consistency and stationarity.

For calculations we multiply the probability of a word of length n by 2ⁿ.
On the space of functions satisfying the resulting gap and properness
equations in the prefix, appending one letter acts linearly. This makes the
sum of the four operators rank one, with no finite-state assumption.
-/

namespace TruthMines.FourColor

abbrev Color := Fin 4
abbrev Tri := Fin 3

/-- Cylinder laws of stationary one-dependent proper four-colorings of ℤ. -/
structure OneDependent (p : List Color → ℝ) : Prop where
  empty : p [] = 1
  nonneg (w) : 0 ≤ p w
  proper (u v) (i) : p (u ++ i :: i :: v) = 0
  gap (u v) : ∑ i : Color, p (u ++ i :: v) = p u * p v

/-- The two-site gap equation needs separate one-step marginal consistency
on each side. -/
structure TwoDependent (q : List Tri → ℝ) : Prop where
  empty : q [] = 1
  nonneg (w) : 0 ≤ q w
  proper (u v) (i) : q (u ++ i :: i :: v) = 0
  left (v) : ∑ i : Tri, q (i :: v) = q v
  right (u) : ∑ i : Tri, q (u ++ [i]) = q u
  gap (u v) : ∑ i : Tri, ∑ j : Tri, q (u ++ i :: j :: v) = q u * q v

noncomputable section

def weight (p : List Color → ℝ) (w : List Color) : ℝ :=
  2 ^ w.length * p w

namespace OneDependent

variable {p : List Color → ℝ} (h : OneDependent p)
include h

theorem unit_weight : weight p [] = 1 := by simp [weight, h.empty]

theorem weight_nonneg (w) : 0 ≤ weight p w := by
  exact mul_nonneg (pow_nonneg (by norm_num) _) (h.nonneg _)

theorem weight_gap (u v) :
    ∑ i : Color, weight p (u ++ i :: v) = 2 * weight p u * weight p v := by
  simp only [weight, List.length_append, List.length_cons, ← Finset.mul_sum, h.gap]
  rw [pow_add, pow_succ]
  ring

end OneDependent

/-- The equations hold with an arbitrary suffix fixed, and on the linear
span of all such functions. -/
def states (p : List Color → ℝ) : Submodule ℝ (List Color → ℝ) where
  carrier := {f | (∀ u v i, f (u ++ i :: i :: v) = 0) ∧
    ∀ u v, ∑ i : Color, f (u ++ i :: v) = 2 * weight p u * f v}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    constructor
    · intro u v i
      simp only [Pi.add_apply, hf, hg, add_zero]
    · intro u v
      simp only [Pi.add_apply, Finset.sum_add_distrib, hf', hg', mul_add]
  smul_mem' := by
    rintro a f ⟨hf, hf'⟩
    constructor
    · intro u v i
      simp only [Pi.smul_apply, smul_eq_mul, hf, mul_zero]
    · intro u v
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf']
      ring

/-- Package the endomorphism ring with a single choice of ring operations. -/
def Op (p : List Color → ℝ) := Module.End ℝ (states p)

instance (p) : Ring (Op p) := inferInstanceAs (Ring (Module.End ℝ (states p)))
instance (p) : CoeFun (Op p) (fun _ => states p → states p) :=
  ⟨fun (A : Module.End ℝ (states p)) => fun x => A x⟩

variable {p : List Color → ℝ}

def letter (p : List Color → ℝ) (i : Color) : Op p where
  toFun f := ⟨fun u => f.val (u ++ [i]), by
    constructor
    · intro u v j
      simpa using f.property.1 u (v ++ [i]) j
    · intro u v
      simpa using f.property.2 u (v ++ [i])⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem letter_square (i : Color) : letter p i * letter p i = 0 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext u
  change f.val ((u ++ [i]) ++ [i]) = 0
  simpa using f.property.1 u [] i

def word (p : List Color → ℝ) (w : List Color) : Op p :=
  (w.map (letter p)).prod

@[simp] theorem word_nil : word p [] = 1 := rfl

@[simp] theorem word_cons (i w) : word p (i :: w) = letter p i * word p w := rfl

@[simp] theorem word_append (u v) : word p (u ++ v) = word p u * word p v := by
  simp only [word, List.map_append, List.prod_append]

theorem word_apply (u w) (f : states p) : (word p w f).val u = f.val (u ++ w) := by
  induction w generalizing u with
  | nil => rw [List.append_nil]; rfl
  | cons i w ih =>
    change (word p w f).val (u ++ [i]) = _
    rw [ih, List.append_assoc]
    rfl

def total (p : List Color → ℝ) := ∑ i : Color, letter p i

namespace OneDependent

variable (h : OneDependent p)

def start : states p :=
  ⟨weight p, by
    refine ⟨?_, h.weight_gap⟩
    intro u v i
    simp [weight, h.proper]⟩

def val : Op p →+ ℝ where
  toFun A := (A h.start).val []
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem val_word (w) : h.val (word p w) = weight p w := by
  change (word p w h.start).val [] = _
  rw [word_apply]
  rfl

@[simp] theorem val_one : h.val 1 = 1 := h.unit_weight

theorem rank_one (f : states p) :
    total p f = (2 * f.val []) • h.start := by
  apply Subtype.ext
  funext u
  have e : ∑ i : Color, f.val (u ++ i :: []) = (2 * f.val []) * weight p u := by
    rw [f.property.2]
    ring
  simp only [total, Fin.sum_univ_four] at e ⊢
  exact e

theorem split (A B : Op p) :
    h.val (A * total p * B) = 2 * h.val A * h.val B := by
  change (A (total p (B h.start))).val [] = _
  rw [h.rank_one]
  change ((show Module.End ℝ (states p) from A) (_ • h.start)).val [] = _
  rw [map_smul]
  change 2 * h.val B * h.val A = _
  ring

end OneDependent

end
end TruthMines.FourColor
