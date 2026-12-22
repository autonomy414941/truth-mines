-- SPDX-License-Identifier: MIT
module

public import TruthMines.OneQuery.Program

/-!
# Language classes at polynomial scales

All tests and all verifiers are single uniform programs. A second query
may depend on the first answer. Both queries are counted separately from
the common background oracle. The PH presentation uses polynomial witness
projection and negation.
-/

@[expose] public section
namespace TruthMines.OneQuery
noncomputable section

open Classical

def compl {X : Shape} (L : Lang X) : Lang X := fun n x => ¬L n x

def project {X Y : Shape} (R : Lang (X ⊗ₛ Y)) : Lang X :=
  fun n x => ∃ y : El Y n, R n (x,y)

/-- The width of the witness register is fixed as part of the verifier. -/
def NP (A : Oracle) (X : Shape) (L : Lang X) :=
  ∃ W : Shape, ∃ v : Lang (X ⊗ₛ W), P A (X ⊗ₛ W) v ∧ L = project v

def CoNP (A : Oracle) (X : Shape) (L : Lang X) := NP A X (compl L)

/-- The two possible outputs of a one-query algorithm may coincide. Absorb
such a branch in the verifier by replacing the query by a constant false one. -/
def One (A : Oracle) (X : Shape) (L : Lang X) :=
  ∃ p q : Lang X, P A X p ∧ NP A X q ∧ ∀ n x, L n x ↔ (p n x ↔ ¬q n x)

def Two (A : Oracle) (X : Shape) (L : Lang X) :=
  ∃ q t f : Lang X, NP A X q ∧ One A X t ∧ One A X f ∧
    ∀ n x, L n x ↔ if q n x then t n x else f n x

def TwoToOne (A : Oracle) : Prop :=
  ∀ {X : Shape} {L : Lang X}, Two A X L → One A X L

inductive PH (A : Oracle) : (X : Shape) → Lang X → Prop where
  | basic {X L} : P A X L → PH A X L
  | neg {X L} : PH A X L → PH A X (compl L)
  | ex {X Y} {R : Lang (X ⊗ₛ Y)} : PH A (X ⊗ₛ Y) R → PH A X (project R)

def Flat (A : Oracle) := ∀ {X : Shape} {L : Lang X}, PH A X L → One A X L

/-- Random tapes consist only of fair bits, split into independent blocks. -/
inductive Fair : Shape → Prop where
  | tape (p : Bound) : Fair (bits p)
  | pair {X Y} : Fair X → Fair Y → Fair (X ⊗ₛ Y)
  | array {p X} : Fair X → Fair (.vec p X)

def Count {α : Type} [Fintype α] (event : α → Prop) : ℕ :=
  (Finset.univ.filter event).card

def Rare {α : Type} [Fintype α] (factor : ℕ) (event : α → Prop) :=
  factor * Count event ≤ Fintype.card α

def BPP (A : Oracle) (X : Shape) (L : Lang X) :=
  ∃ R, Fair R ∧ ∃ M : Lang (X ⊗ₛ R), P A (X ⊗ₛ R) M ∧
    ∀ n x, Rare 3 (fun r : El R n => ¬(M n (x,r) ↔ L n x))

def CoRP (A : Oracle) (X : Shape) (L : Lang X) :=
  ∃ R, Fair R ∧ ∃ M : Lang (X ⊗ₛ R), P A (X ⊗ₛ R) M ∧
    (∀ n x, L n x → ∀ r, M n (x,r)) ∧
    ∀ n x, ¬L n x → Rare 3 (fun r : El R n => M n (x,r))

/-- A tally language is evaluated at the scale alone. -/
def Split (A : Oracle) (X : Shape) (L : Lang X) :=
  ∃ (N C D : Lang X) (U : Lang .unit),
    NP A X N ∧ CoRP A X C ∧ P A X D ∧ CoNP A .unit U ∧
    (∀ n x, L n x ↔ N n x ∨ C n x ∨ (U n () ∧ D n x)) ∧
    (∀ n, U n () → ∀ x, D n x ↔ L n x)

/-- A total BPP language on pairs. Whenever the tally NP test has
a witness, *all* valid witnesses work. The randomized machine must
satisfy its error guarantee even away from the valid pairs. -/
def Certified (A : Oracle) (X : Shape) (L : Lang X) :=
  ∃ (W : Shape) (v : Lang W) (B : Lang (X ⊗ₛ W)) (F : Lang X),
    P A W v ∧ BPP A (X ⊗ₛ W) B ∧ One A X F ∧
    (∀ n x w, B n (x,w) ↔ v n w ∧ L n x) ∧
    (∀ n, (¬ ∃ w, v n w) → ∀ x, F n x ↔ L n x)

end
end TruthMines.OneQuery
