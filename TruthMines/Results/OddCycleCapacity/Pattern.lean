module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
A zero entry in a pattern is a free coordinate. All fixed entries use the path
1,...,2k in the odd cycle. We will also add the single all-zero word separately.
-/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Results.OddCycleCapacity

structure Pattern (k d : ℕ) where
  val : Fin d → Fin (2*k+1)
  high : Prop
  low : Prop

namespace Pattern

variable {k d e : ℕ}

def Sep (p q : Pattern k d) : Prop :=
  ∃ i, 0 < (p.val i).val ∧ 0 < (q.val i).val ∧
    ((p.val i).val + 1 = (q.val i).val ∨ (q.val i).val + 1 = (p.val i).val)

def Hit (p : Pattern k d) : Prop :=
  ∃ i, (p.val i).val = 1 ∨ (p.val i).val = 2*k

theorem Sep.symm {p q : Pattern k d} (h : p.Sep q) : q.Sep p := by
  obtain ⟨i, h₁, h₂, h₃⟩ := h
  exact ⟨i,h₂,h₁,h₃.symm⟩

def cat (p : Pattern k d) (q : Pattern k e) : Pattern k (d+e) :=
  ⟨Fin.addCases p.val q.val, p.high, p.low⟩

theorem Sep.left {p p' : Pattern k d} (h : p.Sep p') (q q' : Pattern k e) :
    (cat p q).Sep (cat p' q') := by
  obtain ⟨i, hi⟩ := h
  exact ⟨Fin.castAdd e i, by simpa [cat] using hi⟩

theorem Sep.right {q q' : Pattern k e} (h : q.Sep q') (p p' : Pattern k d) :
    (cat p q).Sep (cat p' q') := by
  obtain ⟨i, hi⟩ := h
  exact ⟨Fin.natAdd d i, by simpa [cat] using hi⟩

theorem Hit.left {p : Pattern k d} (h : p.Hit) (q : Pattern k e) : (cat p q).Hit := by
  obtain ⟨i, hi⟩ := h
  exact ⟨Fin.castAdd e i, by simpa [cat] using hi⟩

theorem Hit.right {q : Pattern k e} (h : q.Hit) (p : Pattern k d) : (cat p q).Hit := by
  obtain ⟨i, hi⟩ := h
  exact ⟨Fin.natAdd d i, by simpa [cat] using hi⟩

def fixed (p : Pattern k d) : ℕ := ∑ i, if (p.val i).val = 0 then 0 else 1

def weight (p : Pattern k d) : ℝ := (1/2 : ℝ) ^ p.fixed

theorem weight_pos (p : Pattern k d) : 0 < p.weight := by unfold weight; positivity

theorem fixed_le (p : Pattern k d) : p.fixed ≤ d := by
  unfold fixed
  calc
    _ ≤ ∑ _ : Fin d, (1 : ℕ) := Finset.sum_le_sum fun i _ => by split <;> decide
    _ = _ := by simp

@[simp] theorem fixed_cat (p : Pattern k d) (q : Pattern k e) :
    (cat p q).fixed = p.fixed + q.fixed := by
  unfold fixed
  rw [Fin.sum_univ_add]
  simp [cat]

@[simp] theorem weight_cat (p : Pattern k d) (q : Pattern k e) :
    (cat p q).weight = p.weight * q.weight := by simp [weight, pow_add]

def blank (k d : ℕ) : Pattern k d := ⟨fun _ => 0, False, False⟩

@[simp] theorem fixed_blank : (blank k d).fixed = 0 := by simp [fixed, blank]
@[simp] theorem weight_blank : (blank k d).weight = 1 := by simp [weight]

def letter (k x : ℕ) : Pattern k 1 :=
  ⟨fun _ => ⟨x % (2*k+1), Nat.mod_lt _ (by omega)⟩, False, False⟩

theorem val_letter {x : ℕ} (h : x ≤ 2*k) (i : Fin 1) :
    ((letter k x).val i).val = x := Nat.mod_eq_of_lt (by omega)

theorem sep_letter {x y : ℕ} (hx : 0 < x ∧ x ≤ 2*k) (hy : 0 < y ∧ y ≤ 2*k)
    (h : x+1 = y ∨ y+1 = x) : (letter k x).Sep (letter k y) := by
  refine ⟨0, ?_⟩
  rw [val_letter hx.2, val_letter hy.2]
  exact ⟨hx.1,hy.1,h⟩

theorem hit_letter {x : ℕ} (h : x ≤ 2*k) (he : x = 1 ∨ x = 2*k) :
    (letter k x).Hit := ⟨0, by rwa [val_letter h]⟩

theorem fixed_letter {x : ℕ} (h : 0 < x ∧ x ≤ 2*k) : (letter k x).fixed = 1 := by
  simp [fixed, val_letter h.2, h.1.ne']

end Pattern
end TruthMines.Results.OddCycleCapacity
