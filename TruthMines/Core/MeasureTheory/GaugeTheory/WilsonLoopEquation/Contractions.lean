module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation.Operations

/-! # The exact contractions in the finite-N master loop equation

The diagonal insertion, all proper splits, and all mergers are obtained
from the special-unitary frame identities. The signed-square length
correction will follow by summation over the distinguished occurrence.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Matrix Finset
namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation

variable {N : ℕ} {L : Fin 4 → ℕ}

theorem sum_list_swap {A B : Type*} (l : List B) (s : Finset A) (f : A → B → ℂ) :
    (∑ a ∈ s, (l.map (f a)).sum) = (l.map fun b => ∑ a ∈ s, f a b).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [Finset.sum_add_distrib, ih]

private theorem sum_map_neg {A : Type*} (l : List A) (f : A → ℂ) :
    (l.map fun a => -f a).sum = -(l.map f).sum := by
  induction l <;> simp [*, add_comm]

private theorem cast_sum (l : List ℤ) : (l.sum : ℂ) =
    (l.map fun i : ℤ => (i : ℂ)).sum := by
  induction l <;> simp [*]

theorem cast_wordCharge_occurrences (e : Link4D L) (w : Word L) :
    (((occurrences w).map (fun c => (charge e c.letter : ℂ))).sum) = (wordCharge e w : ℂ) := by
  rw [← charge_occurrences e w, cast_sum, List.map_map]
  rfl

theorem cast_familyCharge_occurrences (e : Link4D L) (r : LoopFamily L) :
    ((occurrences r).map (fun q => (wordCharge e q.letter : ℂ))).sum =
      (familyCharge e r : ℂ) := by
  rw [familyCharge, cast_sum]
  simpa only [List.map_map, Function.comp_def] using congrArg
    (fun l : List (Word L) => (l.map fun w => (wordCharge e w : ℂ)).sum)
    (occurrences_letters r)

private theorem sum_same_all (hN : 0 < N) (U : GaugeConfig N L) (e : Link4D L)
    (w : Word L) (r : LoopFamily L) :
    (∑ a : Fin N × Fin N, (generator a * wordDerivative U e (generator a) w).trace /
      (N : ℂ) * familyCharacter U r) =
      -(N : ℂ) * ((occurrences w).map (fun d => (charge e d.letter : ℂ) *
        familyCharacter U (splitFamily d r))).sum +
      ((wordCharge e w : ℂ) / (N : ℂ)) * familyCharacter U (w :: r) := by
  simp_rw [markedDerivative, ← List.sum_map_mul_right]
  rw [sum_list_swap]
  have hd (d : LinkOccurrence L) (hd : d ∈ occurrences w) :
      (∑ a : Fin N × Fin N, (charge e d.letter : ℂ) *
        ((generator a * wordMatrix U (gapLeft d) * generator a * wordMatrix U (gapRight d)).trace /
          (N : ℂ)) * familyCharacter U r) =
      -(N : ℂ) * ((charge e d.letter : ℂ) * familyCharacter U (splitFamily d r)) +
      (charge e d.letter : ℂ) * (familyCharacter U (w :: r) / (N : ℂ)) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_sandwich_character hN,
      gap_concat, occurrence_word hd]
    simp only [splitFamily, familyCharacter_cons]
    ring
  rw [List.map_congr_left hd]
  rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_right,
    cast_wordCharge_occurrences]
  ring

private theorem rotatedMark_split (hN : 0 < N) (U : GaugeConfig N L)
    (c : LinkOccurrence L) (r : LoopFamily L) :
    familyCharacter U (splitFamily (rotatedMark c) r) = familyCharacter U (c.word :: r) := by
  have hc := wordCharacter_rotate U c
  cases h : c.letter.2
  · simp [rotate, gapLeft, gapRight, h] at hc
    simp [splitFamily, rotatedMark, gapLeft, gapRight, h, familyCharacter_cons,
      wordCharacter_nil hN, hc]
  · simp [rotate, gapLeft, gapRight, h] at hc
    simp [splitFamily, rotatedMark, gapLeft, gapRight, h, familyCharacter_cons,
      wordCharacter_nil hN, hc]

/-- Summing the marked-word derivative yields the self term, every proper split,
and the signed charge correction for the distinguished word. -/
theorem sum_same_derivative (hN : 0 < N) (U : GaugeConfig N L) (c : LinkOccurrence L)
    (r : LoopFamily L) :
    (∑ a : Fin N × Fin N, (generator a * wordDerivative U c.letter.1 (generator a) (rotate c)).trace /
      (N : ℂ) * familyCharacter U r) =
      -(N : ℂ) * (orientation c.letter.2 : ℂ) * familyCharacter U (c.word :: r) -
      (N : ℂ) * splitAt (familyCharacter U) c r +
      (wordCharge c.letter.1 c.word : ℂ) / (N : ℂ) * familyCharacter U (c.word :: r) := by
  rw [sum_same_all hN, charge_rotate, familyCharacter_cons U (rotate c), wordCharacter_rotate,
    ← familyCharacter_cons, occurrences_rotate, splitAt]
  cases h : c.letter.2 <;>
    simp [h, rotatedMark_letter, charge, rotatedMark_split hN, orientation] <;> ring

private theorem sum_cross_word (hN : 0 < N) (U : GaugeConfig N L)
    (c : LinkOccurrence L) (r : LoopFamily L) (q : Occurrence (Word L))
    (hq : q ∈ occurrences r) :
    (∑ a : Fin N × Fin N, markedCharacter U (generator a) (rotate c) *
      (characterDerivative U c.letter.1 (generator a) q.letter *
        familyCharacter U (q.pre ++ q.post))) =
      -(((occurrences q.letter).map (fun d => (charge c.letter.1 d.letter : ℂ) *
        familyCharacter U (mergeFamily c d q))).sum) / (N : ℂ) +
      (wordCharge c.letter.1 q.letter : ℂ) *
        (familyCharacter U (c.word :: r) / (N : ℂ)) := by
  simp only [characterDerivative, ← List.sum_map_mul_right, ← List.sum_map_mul_left]
  rw [sum_list_swap]
  have hd (d : LinkOccurrence L) (hd : d ∈ occurrences q.letter) :
      (∑ a : Fin N × Fin N, markedCharacter U (generator a) (rotate c) *
        ((charge c.letter.1 d.letter : ℂ) * markedCharacter U (generator a) (rotate d) *
          familyCharacter U (q.pre ++ q.post))) =
      -(charge c.letter.1 d.letter : ℂ) * familyCharacter U (mergeFamily c d q) / (N : ℂ) +
      (charge c.letter.1 d.letter : ℂ) * (familyCharacter U (c.word :: r) / (N : ℂ)) := by
    have hfac : wordCharacter U (rotate d) * familyCharacter U (q.pre ++ q.post) =
        familyCharacter U r := by
      rw [wordCharacter_rotate, occurrence_word hd, ← familyCharacter_remove, occurrence_word hq]
    calc
      _ = (charge c.letter.1 d.letter : ℂ) *
          (∑ a : Fin N × Fin N, markedCharacter U (generator a) (rotate c) *
            markedCharacter U (generator a) (rotate d)) * familyCharacter U (q.pre ++ q.post) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
      _ = _ := by
        rw [sum_marked_pair hN, wordCharacter_rotate, mergeFamily, familyCharacter_cons,
          familyCharacter_cons U c.word]
        linear_combination (charge c.letter.1 d.letter : ℂ) * wordCharacter U c.word /
          (N : ℂ) * hfac
  rw [List.map_congr_left hd, List.sum_map_add]
  simp only [neg_mul, sum_map_neg, div_eq_mul_inv, List.sum_map_mul_right,
    cast_wordCharge_occurrences]

/-- Sum of derivatives of all the other words: genuine signed cross-word merges
and the remaining signed charge correction. -/
theorem sum_cross_derivative (hN : 0 < N) (U : GaugeConfig N L) (c : LinkOccurrence L)
    (r : LoopFamily L) :
    (∑ a : Fin N × Fin N, markedCharacter U (generator a) (rotate c) *
      familyDerivative U c.letter.1 (generator a) r) =
      -mergeAt (familyCharacter U) c r / (N : ℂ) +
      (familyCharge c.letter.1 r : ℂ) / (N : ℂ) * familyCharacter U (c.word :: r) := by
  simp only [familyDerivative, ← List.sum_map_mul_left]
  rw [sum_list_swap]
  rw [List.map_congr_left (fun q hq => sum_cross_word hN U c r q hq), List.sum_map_add]
  simp only [mergeAt, div_eq_mul_inv, neg_mul, sum_map_neg, List.sum_map_mul_right]
  rw [cast_familyCharge_occurrences]
  ring


variable [∀ μ, NeZero (L μ)]

omit [∀ μ, NeZero (L μ)] in
private theorem re_weighted_sum (U : GaugeConfig N L) (e : Link4D L) (T : Mat N)
    (l : List (LinkOccurrence L)) :
    (((l.map (fun d => (charge e d.letter : ℂ) * markedCharacter U T (rotate d))).sum.re) : ℂ) =
      (l.map (fun d => (charge e d.letter : ℂ) * ((markedCharacter U T (rotate d)).re : ℂ))).sum := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp [List.map_cons, List.sum_cons, Complex.add_re, Complex.mul_re, ← ih]

/-- In complex form the Wilson force is the difference of the two directed
plaquette characters. This is the source of deformation and expansion. -/
theorem actionDerivative_complex (β : ℝ) (U : GaugeConfig N L) (e : Link4D L)
    (a : Fin N × Fin N) :
    (actionDerivative β U e (generator a) : ℂ) =
      -(β : ℂ) / 2 * ∑ p : Plaquette4D L,
        ((occurrences (plaquetteWord p)).map (fun d => (charge e d.letter : ℂ) *
          (markedCharacter U (generator a) (rotate d) -
            markedCharacter U (generator a) (FreeGroup.invRev (rotate d))))).sum := by
  unfold actionDerivative
  push_cast
  simp only [characterDerivative, re_weighted_sum, marked_re, div_eq_mul_inv,
    ← mul_assoc, List.sum_map_mul_right, ← Finset.sum_mul]
  ring

omit [∀ μ, NeZero (L μ)] in
private theorem sum_action_plaquette (hN : 0 < N) (U : GaugeConfig N L)
    (c : LinkOccurrence L) (r : LoopFamily L) (p : Plaquette4D L) :
    (∑ a : Fin N × Fin N, markedCharacter U (generator a) (rotate c) * familyCharacter U r *
      ((occurrences (plaquetteWord p)).map (fun d => (charge c.letter.1 d.letter : ℂ) *
        (markedCharacter U (generator a) (rotate d) -
          markedCharacter U (generator a) (FreeGroup.invRev (rotate d))))).sum) =
      ((occurrences (plaquetteWord p)).map (fun d => (charge c.letter.1 d.letter : ℂ) *
        (familyCharacter U (deformFamily c (FreeGroup.invRev (rotate d)) r) -
          familyCharacter U (deformFamily c (rotate d) r) +
          familyCharacter U (expandFamily c (rotate d) r) -
          familyCharacter U (expandFamily c (FreeGroup.invRev (rotate d)) r)))).sum / (N : ℂ) := by
  simp only [← List.sum_map_mul_left]
  rw [sum_list_swap]
  simp only [div_eq_mul_inv, ← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro d _
  calc
    _ = (charge c.letter.1 d.letter : ℂ) *
        ((∑ a : Fin N × Fin N, markedCharacter U (generator a) (rotate c) *
            markedCharacter U (generator a) (rotate d)) -
          (∑ a : Fin N × Fin N, markedCharacter U (generator a) (rotate c) *
            markedCharacter U (generator a) (FreeGroup.invRev (rotate d)))) *
        familyCharacter U r := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    _ = _ := by
      rw [sum_marked_pair hN, sum_marked_pair hN, wordCharacter_rotate]
      simp only [deformFamily, expandFamily, familyCharacter_cons, div_eq_mul_inv]
      ring

/-- The action contraction is exactly the deformation–expansion term of
the special-unitary equation, with the Wilson coupling normalization. -/
theorem sum_action_derivative (hN : 0 < N) (β : ℝ) (U : GaugeConfig N L)
    (c : LinkOccurrence L) (r : LoopFamily L) :
    (∑ a : Fin N × Fin N, (markedCharacter U (generator a) (rotate c) * familyCharacter U r) *
      (actionDerivative β U c.letter.1 (generator a) : ℂ)) =
      -(β : ℂ) / (2 * (N : ℂ)) * interactionAt (familyCharacter U) c r := by
  simp only [actionDerivative_complex, interactionAt]
  calc
    _ = -(β : ℂ) / 2 * ∑ p : Plaquette4D L, ∑ a : Fin N × Fin N,
        markedCharacter U (generator a) (rotate c) * familyCharacter U r *
          ((occurrences (plaquetteWord p)).map (fun d => (charge c.letter.1 d.letter : ℂ) *
          (markedCharacter U (generator a) (rotate d) -
            markedCharacter U (generator a) (FreeGroup.invRev (rotate d))))).sum := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    _ = _ := by
      simp_rw [sum_action_plaquette hN, ← Finset.sum_div]
      ring

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation
