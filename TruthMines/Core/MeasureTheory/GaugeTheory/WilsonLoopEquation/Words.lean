module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation.Frame
public import TruthMines.Core.MeasureTheory.GaugeTheory.PlaquetteIncidence
public import Mathlib.GroupTheory.FreeGroup.Basic

/-! # Signed Wilson words and ordered occurrences

Every cut records both its prefix and suffix. This preserves multiplicity
even for repeated or oppositely oriented links and for thin periodic tori.
The cyclic rotation uses the right logarithmic derivative convention. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Matrix
namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation
open WilsonGradient

variable {N : ℕ} {L : Fin 4 → ℕ}

/-- A marked occurrence in a finite word, represented by the two surrounding lists. -/
structure Occurrence (A : Type*) where
  pre : List A
  letter : A
  post : List A

namespace Occurrence

variable {A : Type*}

/-- The original word containing the occurrence. -/
def word (c : Occurrence A) : List A := c.pre ++ c.letter :: c.post

/-- Prefix an unmarked letter. -/
def prepend (a : A) (c : Occurrence A) : Occurrence A := ⟨a :: c.pre, c.letter, c.post⟩

/-- Append an unmarked word. -/
def append (c : Occurrence A) (w : List A) : Occurrence A := ⟨c.pre, c.letter, c.post ++ w⟩

end Occurrence

/-- All marked occurrences in order, not a set of letters. -/
def occurrences {A : Type*} : List A → List (Occurrence A)
  | [] => []
  | a :: w => ⟨[], a, w⟩ :: (occurrences w).map (Occurrence.prepend a)

theorem occurrences_letters {A : Type*} (w : List A) :
    (occurrences w).map Occurrence.letter = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [occurrences, List.map_map, Function.comp_def, Occurrence.prepend, ih]

theorem occurrence_word {A : Type*} {w : List A} {c : Occurrence A}
    (hc : c ∈ occurrences w) : c.word = w := by
  induction w generalizing c with
  | nil => simp [occurrences] at hc
  | cons a w ih =>
    simp only [occurrences, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨d,hd,rfl⟩
    · rfl
    · change a :: d.word = a :: w
      rw [ih hd]

theorem occurrences_append {A : Type*} (w v : List A) :
    occurrences (w ++ v) = (occurrences w).map (fun c => c.append v) ++
      (occurrences v).map (fun c => ⟨w ++ c.pre,c.letter,c.post⟩) := by
  induction w with
  | nil =>
    simp only [List.nil_append, occurrences, List.map_nil]
    rw [show (fun c : Occurrence A => (⟨c.pre,c.letter,c.post⟩ : Occurrence A)) = id by
      funext c; cases c; rfl, List.map_id]
  | cons a w ih =>
    simp only [List.cons_append, occurrences, ih, List.map_append, List.map_cons,
      List.map_map, Function.comp_def, Occurrence.prepend, Occurrence.append]

abbrev Word (L : Fin 4 → ℕ) := List (Link4D L × Bool)
abbrev LoopFamily (L : Fin 4 → ℕ) := List (Word L)
abbrev LinkOccurrence (L : Fin 4 → ℕ) := Occurrence (Link4D L × Bool)

/-- Sign of a directed occurrence relative to its native link. -/
def orientation (b : Bool) : ℤ := if b then 1 else -1

/-- Signed contribution of a letter to a specified link's charge. -/
def charge (e : Link4D L) (a : Link4D L × Bool) : ℤ :=
  if a.1 = e then orientation a.2 else 0

/-- Signed occurrence count, including all repeats and cancellations. -/
def wordCharge (e : Link4D L) (w : Word L) : ℤ :=
  (w.map (charge e)).sum

def familyCharge (e : Link4D L) (s : LoopFamily L) : ℤ :=
  (s.map (wordCharge e)).sum

theorem wordCharge_append (e : Link4D L) (w v : Word L) :
    wordCharge e (w ++ v) = wordCharge e w + wordCharge e v := by
  simp [wordCharge]

theorem charge_occurrences (e : Link4D L) (w : Word L) :
    ((occurrences w).map (fun c => charge e c.letter)).sum = wordCharge e w := by
  simpa only [wordCharge, List.map_map, Function.comp_def] using
    congrArg (fun l : List (Link4D L × Bool) => (l.map (charge e)).sum) (occurrences_letters w)

/-- The insertion gap before the generator in the right-action convention. -/
def gapLeft (c : LinkOccurrence L) : Word L :=
  if c.letter.2 then c.pre ++ [c.letter] else c.pre

/-- The insertion gap after the generator. -/
def gapRight (c : LinkOccurrence L) : Word L :=
  if c.letter.2 then c.post else c.letter :: c.post

theorem gap_concat (c : LinkOccurrence L) : gapLeft c ++ gapRight c = c.word := by
  cases h : c.letter.2 <;> simp [gapLeft, gapRight, Occurrence.word, h, List.append_assoc]

/-- The cyclic representative beginning immediately after the generator insertion. -/
def rotate (c : LinkOccurrence L) : Word L := gapRight c ++ gapLeft c

theorem charge_rotate (e : Link4D L) (c : LinkOccurrence L) :
    wordCharge e (rotate c) = wordCharge e c.word := by
  rw [rotate, wordCharge_append, add_comm, ← wordCharge_append, gap_concat]

/-- All occurrences other than the distinguished one after cyclic rotation.
The distinguished occurrence is last for positive orientation and first for negative. -/
def properRotatedOccurrences (c : LinkOccurrence L) : List (LinkOccurrence L) :=
  if c.letter.2 then (occurrences (c.post ++ c.pre)).map (fun d => d.append [c.letter])
  else (occurrences (c.post ++ c.pre)).map (Occurrence.prepend c.letter)

def rotatedMark (c : LinkOccurrence L) : LinkOccurrence L :=
  if c.letter.2 then ⟨c.post ++ c.pre, c.letter, []⟩ else ⟨[],c.letter,c.post ++ c.pre⟩

theorem rotatedMark_letter (c : LinkOccurrence L) : (rotatedMark c).letter = c.letter := by
  cases h : c.letter.2 <;> simp [rotatedMark,h]

theorem occurrences_rotate (c : LinkOccurrence L) :
    occurrences (rotate c) = if c.letter.2 then
      properRotatedOccurrences c ++ [rotatedMark c] else
      rotatedMark c :: properRotatedOccurrences c := by
  cases h : c.letter.2
  · simp [rotate, gapRight, gapLeft, h, occurrences, properRotatedOccurrences, rotatedMark]
  · have hr : rotate c = (c.post ++ c.pre) ++ [c.letter] := by
      simp [rotate, gapRight, gapLeft, h, List.append_assoc]
    rw [hr, occurrences_append]
    simp [h, properRotatedOccurrences, rotatedMark, occurrences]

theorem properRotated_mem (c d : LinkOccurrence L) (hd : d ∈ properRotatedOccurrences c) :
    d ∈ occurrences (rotate c) := by
  rw [occurrences_rotate]
  cases c.letter.2 <;> simp [hd]

/-- The standard four slots of a positively oriented elementary plaquette. -/
def plaquetteWord (p : Plaquette4D L) : Word L :=
    [(plaquetteEdge p 0,true),(plaquetteEdge p 1,true),
     (plaquetteEdge p 2,false),(plaquetteEdge p 3,false)]

/-- This is the existing free-group holonomy, used without a new path quotient. -/
abbrev wordMatrix (U : GaugeConfig N L) (w : Word L) : Mat N :=
  (FreeGroup.lift U (FreeGroup.mk w)).val

theorem wordMatrix_nil (U : GaugeConfig N L) : wordMatrix U [] = 1 := rfl

theorem wordMatrix_cons (U : GaugeConfig N L) (a : Link4D L × Bool) (w : Word L) :
    wordMatrix U (a :: w) =
      (cond a.2 (U a.1) (U a.1)⁻¹).val * wordMatrix U w := by
  simp only [wordMatrix, FreeGroup.lift_mk, List.map_cons, List.prod_cons]
  rfl

theorem wordMatrix_append (U : GaugeConfig N L) (w v : Word L) :
    wordMatrix U (w ++ v) = wordMatrix U w * wordMatrix U v := by
  unfold wordMatrix
  rw [← FreeGroup.mul_mk, map_mul]
  rfl

theorem wordMatrix_invRev (U : GaugeConfig N L) (w : Word L) :
    wordMatrix U (FreeGroup.invRev w) = (wordMatrix U w)ᴴ := by
  unfold wordMatrix
  rw [← FreeGroup.inv_mk, map_inv]
  rfl

theorem wordMatrix_plaquette (U : GaugeConfig N L) (p : Plaquette4D L) :
    wordMatrix U (plaquetteWord p) = (plaquetteHolonomy U p).val := by
  simp only [plaquetteWord, wordMatrix_cons, wordMatrix_nil]
  simp only [Bool.cond_true, Bool.cond_false, mul_one, plaquetteEdge]
  change (U (p.1.1,p.1.2.1)).val *
    ((U (shiftSite p.1.1 p.1.2.1,p.1.2.2)).val *
      (((U (shiftSite p.1.1 p.1.2.2,p.1.2.1))⁻¹).val * ((U (p.1.1,p.1.2.2))⁻¹).val)) =
    ((U (p.1.1,p.1.2.1)).val * (U (shiftSite p.1.1 p.1.2.1,p.1.2.2)).val) *
      ((U (shiftSite p.1.1 p.1.2.2,p.1.2.1))⁻¹).val * ((U (p.1.1,p.1.2.2))⁻¹).val
  simp only [Matrix.mul_assoc]

theorem continuous_wordMatrix (w : Word L) :
    Continuous (fun U : GaugeConfig N L => wordMatrix U w) := by
  suffices h : Continuous (fun U : GaugeConfig N L => FreeGroup.lift U (FreeGroup.mk w)) from
    h.subtype_val
  induction w with
  | nil => exact continuous_const
  | cons a w ih =>
    simp only [FreeGroup.lift_mk, List.map_cons, List.prod_cons] at ih ⊢
    apply Continuous.mul _ ih
    rcases a with ⟨e,b⟩
    cases b
    · exact (continuous_apply e).inv
    · exact continuous_apply e

/-- Normalized fundamental character of a native signed word. -/
def wordCharacter (U : GaugeConfig N L) (w : Word L) : ℂ :=
  (wordMatrix U w).trace / (N : ℂ)

/-- Product of normalized fundamental Wilson characters. -/
def familyCharacter (U : GaugeConfig N L) (s : LoopFamily L) : ℂ :=
  (s.map (wordCharacter U)).prod

theorem wordCharacter_rotate (U : GaugeConfig N L) (c : LinkOccurrence L) :
    wordCharacter U (rotate c) = wordCharacter U c.word := by
  rw [wordCharacter, rotate, wordMatrix_append, Matrix.trace_mul_comm,
    ← wordMatrix_append, gap_concat, wordCharacter]

theorem wordCharacter_nil (hN : 0 < N) (U : GaugeConfig N L) : wordCharacter U [] = 1 := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [wordCharacter, wordMatrix_nil, hn]

theorem familyCharacter_cons (U : GaugeConfig N L) (w : Word L) (s : LoopFamily L) :
    familyCharacter U (w :: s) = wordCharacter U w * familyCharacter U s := rfl

theorem familyCharacter_append (U : GaugeConfig N L) (s r : LoopFamily L) :
    familyCharacter U (s ++ r) = familyCharacter U s * familyCharacter U r := by
  simp [familyCharacter]

theorem familyCharacter_remove (U : GaugeConfig N L) (c : Occurrence (Word L)) :
    familyCharacter U c.word = wordCharacter U c.letter * familyCharacter U (c.pre ++ c.post) := by
  simp [Occurrence.word, familyCharacter_append, familyCharacter_cons, mul_left_comm]

theorem continuous_wordCharacter (w : Word L) :
    Continuous (fun U : GaugeConfig N L => wordCharacter U w) :=
  ((continuous_wordMatrix w).matrix_trace).div_const _

theorem continuous_familyCharacter (s : LoopFamily L) :
    Continuous (fun U : GaugeConfig N L => familyCharacter U s) := by
  induction s with
  | nil => exact continuous_const
  | cons w s ih => exact (continuous_wordCharacter w).mul ih

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation
