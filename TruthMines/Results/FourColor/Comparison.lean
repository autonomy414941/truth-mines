module

public import TruthMines.Results.FourColor.Balance
public import Mathlib.Algebra.Ring.Prod

/-!
# Comparing a law to its image by a double transposition

At the first length where the two laws might differ, their difference
sums to zero over each letter separately. The two boundary equations
therefore make this difference vanish on *all* words with equal ends.
The argument eliminating the interior occurrences will also be used for
injectivity of the contraction.
-/

@[expose] public section


namespace TruthMines.Results.FourColor

open Finset

/-- A function summing to zero in each slot is determined by its values
on the words omitting any fixed letter. -/
theorem remove_letter (f : List Color → ℝ) (i : Color) (n : ℕ)
    (gap : ∀ u v : List Color, u.length + 1 + v.length = n →
      ∑ j : Color, f (u ++ j :: v) = 0)
    (avoidance : ∀ w : List Color, w.length = n → i ∉ w → f w = 0)
    (w : List Color) (hw : w.length = n) : f w = 0 := by
  suffices e : ∀ u v : List Color, u.length + v.length = n → i ∉ v → f (u ++ v) = 0 by
    simpa using e w [] (by simpa using hw) (by simp)
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro v hn hv
    exact avoidance v (by simpa using hn) hv
  | append_singleton u a ih =>
    intro v hn hv
    simp only [List.length_append, List.length_cons, List.length_nil] at hn
    simp only [List.append_assoc, List.singleton_append]
    by_cases hai : a = i
    · subst a
      have s := gap u v hn
      rw [← add_sum_erase _ _ (mem_univ i)] at s
      have z : ∑ j ∈ univ.erase i, f (u ++ j :: v) = 0 := by
        apply sum_eq_zero
        intro j hj
        have hji := (mem_erase.mp hj).1
        exact ih (j :: v) (by simp; omega) (by simp [Ne.symm hji, hv])
      rwa [z, add_zero] at s
    · exact ih (a :: v) (by simp; omega) (by simp [Ne.symm hai, hv])

/-- Swap both pairs in the given labeling. -/
def flipPairs (q : Labeling) : Labeling :=
  ((Equiv.swap 0 1).trans (Equiv.swap 2 3)).trans q

namespace Comparison
noncomputable section

/-- Each component evaluates the same formal word in one labeling. -/
abbrev Double (p : List Color → ℝ) := Op p × Op p

def atom (p : List Color → ℝ) (q : Labeling) (i : Color) : Double p :=
  (letter p (q i), letter p (flipPairs q i))

def block (p : List Color → ℝ) (q : Labeling) (w : List Color) : Double p :=
  (word p (w.map q), word p (w.map (flipPairs q)))

def test {p : List Color → ℝ} (h : OneDependent p) : Double p →+ ℝ where
  toFun X := h.val X.1 - h.val X.2
  map_zero' := by simp
  map_add' X Y := by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring

variable {p : List Color → ℝ} {q : Labeling} {h : OneDependent p}
  {m n k : ℕ} {X Y : Double p}

@[simp] theorem block_nil : block p q [] = 1 := rfl
@[simp] theorem block_cons (i w) : block p q (i :: w) = atom p q i * block p q w := rfl

@[simp] theorem block_append (u v) :
    block p q (u ++ v) = block p q u * block p q v := by
  simp only [block, List.map_append, word_append, Prod.mk_mul_mk]

/-- Additive span of the words at one degree. -/
inductive Span (p : List Color → ℝ) (q : Labeling) : ℕ → Double p → Prop
  | basic (w : List Color) : Span p q w.length (block p q w)
  | add {n : ℕ} {X Y : Double p} : Span p q n X → Span p q n Y → Span p q n (X + Y)
  | sub {n : ℕ} {X Y : Double p} : Span p q n X → Span p q n Y → Span p q n (X - Y)

theorem Span.one : Span p q 0 1 := .basic []

theorem Span.atom (i : Color) : Span p q 1 (Comparison.atom p q i) := by
  simpa using Span.basic (p := p) (q := q) [i]

theorem Span.mul (hx : Span p q m X) (hy : Span p q k Y) : Span p q (m+k) (X*Y) := by
  induction hx with
  | basic u =>
    induction hy with
    | basic v => simpa using Span.basic (p := p) (q := q) (u ++ v)
    | add _ _ h₁ h₂ => rw [mul_add]; exact h₁.add h₂
    | sub _ _ h₁ h₂ => rw [mul_sub]; exact h₁.sub h₂
  | add _ _ h₁ h₂ => rw [add_mul]; exact h₁.add h₂
  | sub _ _ h₁ h₂ => rw [sub_mul]; exact h₁.sub h₂

theorem Span.pow (hx : Span p q 1 X) (j : ℕ) : Span p q j (X ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact .one
  | succ j ih => rw [pow_succ]; exact ih.mul hx

/-- Agreement at lengths strictly below n. -/
def Short (h : OneDependent p) (q : Labeling) (n : ℕ) : Prop :=
  ∀ w : List Color, w.length < n → test h (block p q w) = 0

theorem Short.eq (s : Short h q n) (hx : Span p q m X) (hm : m < n) :
    h.val X.1 = h.val X.2 := by
  suffices test h X = 0 from sub_eq_zero.mp this
  induction hx with
  | basic w => exact s w hm
  | add _ _ h₁ h₂ => rw [map_add, h₁ hm, h₂ hm, add_zero]
  | sub _ _ h₁ h₂ => rw [map_sub, h₁ hm, h₂ hm, sub_zero]

def gapLetter (p : List Color → ℝ) : Double p := (total p, total p)

theorem sum_atom : (∑ i, atom p q i) = gapLetter p := by
  simp only [atom, Fin.sum_univ_four, Prod.mk_add_mk, gapLetter, total]
  have e (r : Labeling) := Equiv.sum_comp r (letter p)
  simp only [Fin.sum_univ_four] at e
  exact Prod.ext (e q) (e (flipPairs q))

theorem Short.gap (s : Short h q n) (hx : Span p q m X) (hy : Span p q k Y)
    (hn : m + 1 + k = n) : test h (X * gapLetter p * Y) = 0 := by
  change h.val (X.1 * total p * Y.1) - h.val (X.2 * total p * Y.2) = 0
  rw [h.split, h.split, s.eq hx (by omega), s.eq hy (by omega), sub_self]

private theorem Short.endpoint_basic (s : Short h q n) (i : Color) (w : List Color)
    (hn : w.length + 2 = n) : test h (atom p q i * block p q w * atom p q i) = 0 := by
  refine remove_letter (fun v => test h (atom p q i * block p q v * atom p q i)) i w.length
    ?_ ?_ w rfl
  · intro u v huv
    simp only [block_append, block_cons, ← mul_assoc, ← map_sum,
      ← sum_mul, ← mul_sum, sum_atom]
    rw [mul_assoc _ (block p q v)]
    exact s.gap ((Span.atom i).mul (.basic u)) ((Span.basic v).mul (.atom i)) (by omega)
  · intro v hv hi
    have e (r : Labeling) :
        h.val (letter p (r i) * word p (v.map r) * letter p (r i)) =
          h.val (letter p (r i) * word p (v.map r)) +
          h.val (word p (v.map r) * letter p (r i)) - h.val (word p (v.map r)) := by
      have b := h.boundary (r i) (v.map r) (by
        intro hr
        obtain ⟨j, hj, hj'⟩ := List.mem_map.mp hr
        exact hi (r.injective hj' ▸ hj))
      simp only [edge, sub_mul, mul_sub, one_mul, mul_one, map_sub] at b
      linarith
    have a := s.eq ((Span.atom i).mul (.basic v)) (by omega)
    have b := s.eq ((Span.basic v).mul (.atom i)) (by omega)
    have c := s.eq (Span.basic v) (by omega)
    simp only [test, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_mul, Prod.snd_mul,
      atom, block] at a b c ⊢
    rw [e q, e (flipPairs q), a, b, c, sub_self]

theorem Short.endpoint (s : Short h q n) (i : Color) (hx : Span p q m X)
    (hn : m + 2 = n) : test h (atom p q i * X * atom p q i) = 0 := by
  induction hx with
  | basic w => exact s.endpoint_basic i w hn
  | add _ _ h₁ h₂ => rw [mul_add, add_mul, map_add, h₁ hn, h₂ hn, add_zero]
  | sub _ _ h₁ h₂ => rw [mul_sub, sub_mul, map_sub, h₁ hn, h₂ hn, sub_zero]

end
end Comparison
end TruthMines.Results.FourColor
