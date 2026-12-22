module

public import Mathlib.ModelTheory.Semantics
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Arithmetic expressions with partial field division

The syntax and its interpretation are Mathlib's first-order `Language.Term` and
`Term.realize`. Only the three binary operation symbols are specified here.
The original computation must be defined at **every** internal division, not
merely at its last denominator. A second, division-free interpretation keeps
two homogeneous coordinates in the supplied order.

Reference: R. P. Brent, *The parallel evaluation of general arithmetic
expressions*, J. ACM 21 (1974), 201–206, Sections 2–4.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression

open FirstOrder

/-- The paper's binary operation signature. Negative input constants may be
supplied as atoms; no extra unary or constant gates are part of this model. -/
inductive Op : ℕ → Type
  | plus : Op 2
  | times : Op 2
  | quot : Op 2

/-- Mathlib's first-order language for the chosen arithmetic operations. -/
def lang : Language := ⟨Op, fun _ => Empty⟩

/-- A standard first-order term, not a second expression datatype. -/
abbrev Term (V : Type*) := lang.Term V

/-- Interpret each binary node as the sum of its two leaf counts. -/
instance countStructure : lang.Structure ℕ where
  funMap := fun {_n} op xs => match op with
    | .plus | .times | .quot => xs 0 + xs 1
  RelMap := fun r => nomatch r

/-- The number of atom occurrences, even when names repeat. -/
def occurrences {V : Type*} (t : Term V) : ℕ := t.realize (fun _ => 1)

/-- Ordered projective-coordinate evaluation; no division is performed here. -/
def homogeneous {S : Type*} [Add S] [Mul S] :
    {n : ℕ} → Op n → (Fin n → S × S) → S × S
  | _, .plus, xs => ((xs 0).1 * (xs 1).2 + (xs 1).1 * (xs 0).2, (xs 0).2 * (xs 1).2)
  | _, .times, xs => ((xs 0).1 * (xs 1).1, (xs 0).2 * (xs 1).2)
  | _, .quot, xs => ((xs 0).1 * (xs 1).2, (xs 0).2 * (xs 1).1)

/-- The homogeneous-coordinate interpretation works before evaluating any atom. -/
instance coordinateStructure {S : Type*} [Add S] [Mul S] : lang.Structure (S × S) where
  funMap := homogeneous
  RelMap := fun r => nomatch r

/-- Homogeneous coordinates commute with every semiring homomorphism. -/
theorem map_coordinates {S T V : Type*} [Semiring S] [Semiring T] (h : S →+* T)
    (t : Term V) (v : V → S × S) :
    Prod.map h h (t.realize v) = t.realize (fun i => Prod.map h h (v i)) := by
  induction t with
  | var => rfl
  | func o ts ih =>
    change Prod.map h h (homogeneous o (fun i => (ts i).realize v)) =
      homogeneous o (fun i => (ts i).realize (fun a => Prod.map h h (v a)))
    rw [show (fun i => (ts i).realize (fun a => Prod.map h h (v a))) =
      (fun i => Prod.map h h ((ts i).realize v)) from funext (fun i => (ih i).symm)]
    cases o <;> simp only [homogeneous, Prod.map, map_mul, map_add]

variable {K : Type*} [Field K] [DecidableEq K]

/-- Direct execution of a supplied term, rejecting an undefined child or a zero divisor. -/
def checked : {n : ℕ} → Op n → (Fin n → Option K) → Option K
  | _, .plus, xs => do let x ← xs 0; let y ← xs 1; pure (x+y)
  | _, .times, xs => do let x ← xs 0; let y ← xs 1; pure (x*y)
  | _, .quot, xs => do let x ← xs 0; let y ← xs 1; if y=0 then none else pure (x/y)

/-- This partial semantics, not Lean's totalized division at zero, is the
source-language domain of the evaluation theorem. -/
instance checkedStructure : lang.Structure (Option K) where
  funMap := checked
  RelMap := fun r => nomatch r

/-- The denominator is nonzero and the coordinates represent the field value. -/
def Represents (r : K × K) (x : K) : Prop := r.2 ≠ 0 ∧ r.1 = x * r.2

private theorem local_sound {s : ℕ} (op : Op s) (x : Fin s → Option K)
    (v : Fin s → K × K) (h : ∀ i z, x i = some z → Represents (v i) z)
    {z : K} (hz : checked op x = some z) : Represents (homogeneous op v) z := by
  cases op with
  | plus =>
    cases ha : x 0 with
    | none => simp [checked, ha] at hz
    | some a =>
      cases hb : x 1 with
      | none => simp [checked, ha, hb] at hz
      | some b =>
        simp [checked, ha, hb] at hz
        obtain ⟨ha0, ha'⟩ := h 0 a ha
        obtain ⟨hb0, hb'⟩ := h 1 b hb
        refine ⟨mul_ne_zero ha0 hb0, ?_⟩
        change (v 0).1*(v 1).2 + (v 1).1*(v 0).2 = z*((v 0).2*(v 1).2)
        rw [←hz, ha', hb']; ring
  | times =>
    cases ha : x 0 with
    | none => simp [checked, ha] at hz
    | some a =>
      cases hb : x 1 with
      | none => simp [checked, ha, hb] at hz
      | some b =>
        simp [checked, ha, hb] at hz
        obtain ⟨ha0, ha'⟩ := h 0 a ha
        obtain ⟨hb0, hb'⟩ := h 1 b hb
        refine ⟨mul_ne_zero ha0 hb0, ?_⟩
        change (v 0).1*(v 1).1 = z*((v 0).2*(v 1).2)
        rw [←hz, ha', hb']; ring
  | quot =>
    cases ha : x 0 with
    | none => simp [checked, ha] at hz
    | some a =>
      cases hb : x 1 with
      | none => simp [checked, ha, hb] at hz
      | some b =>
        by_cases hbz : b = 0
        · simp [checked, ha, hb, hbz] at hz
        · simp [checked, ha, hb, hbz] at hz
          obtain ⟨ha0, ha'⟩ := h 0 a ha
          obtain ⟨hb0, hb'⟩ := h 1 b hb
          refine ⟨mul_ne_zero ha0 (hb' ▸ mul_ne_zero hbz hb0), ?_⟩
          change (v 0).1*(v 1).2 = z*((v 0).2*(v 1).1)
          rw [←hz, ha', hb']; field_simp

/-- On every input on which the original term is defined, the homogeneous
coordinates have nonzero denominator and represent its value. No converse is asserted. -/
theorem sound {V : Type*} (t : Term V) (η : V → K) :
    ∀ z, t.realize (fun i => some (η i)) = some z →
      Represents (t.realize (fun i => (η i, (1:K)))) z := by
  induction t with
  | var i => intro z hz; change some (η i) = some z at hz; simp only [Option.some.injEq] at hz
             exact ⟨one_ne_zero, by simpa using hz⟩
  | func op ts ih => intro z hz; exact local_sound op _ _ ih hz

end TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression
