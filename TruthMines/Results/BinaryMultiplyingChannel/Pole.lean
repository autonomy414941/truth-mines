module

public import TruthMines.Results.BinaryMultiplyingChannel.Cycle

/-!
# Biasing the six-cycle by disclosures

From the left position and label disclose a distinguished position, called
the pole. The label counts are `|P|` for the pole and `|R|` for each of
the other two positions. If the right position is the pole, retain only
the labels in the image of an embedding from `S`. Both decisions are
local. Among the retained states there are three classes, depending on
whether neither, the right, or the left position is the pole.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Pole

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset
open scoped Classical

abbrev Stamp (P R : Type) := P ⊕ Bool × R

variable {P R S : Type}

def point (z : Fin 3 × Stamp P R) : Fin 3 :=
  match z.2 with
  | .inl _ => z.1
  | .inr a => dest (z.1, !a.1)

def flag (w : Cycle (Stamp P R)) : Fin 3 := point (cx w)

abbrev Chosen (P R : Type) (m : Fin 3) := {w : Cycle (Stamp P R) // flag w = m}

variable (e : S ↪ Stamp P R) (m : Fin 3)

def keep (w : Chosen P R m) : Bool :=
  decide ((cy w.val).1 ≠ m ∨ (cy w.val).2 ∈ Set.range e)

abbrev Retained := {w : Chosen P R m // keep e m w = true}

def left (z : Retained e m) := cx z.val.val
def right (z : Retained e m) := cy z.val.val

def off (z : Fin 3 × Stamp P R) : Bool := decide (z.1 ≠ m)

def ask (z : Retained e m) : Bool := off m (left e m z) && off m (right e m z)

theorem other : ∀ (m : Fin 3) (b : Bool), dest (m, b) ≠ m := by decide

theorem back : ∀ (m : Fin 3) (b : Bool), dest (dest (m, b), !b) = m := by decide

theorem around : ∀ (m : Fin 3) (b : Bool), dest (dest (m, b), b) = dest (m, !b) := by
  decide

private theorem first_eq : ∀ (i m : Fin 3) (b : Bool),
    dest (i, !b) = m → i = dest (m, b) := by decide

def neither (z : (Bool × R) × Stamp P R) : Retained e m :=
  ⟨⟨((dest (m, z.1.1), z.1.1), .inr z.1, z.2), back m z.1.1⟩,
    decide_eq_true (.inl (by
      change dest (dest (m, z.1.1), z.1.1) ≠ m
      rw [around]
      exact other _ _))⟩

def onlyRight (z : (Bool × R) × S) : Retained e m :=
  ⟨⟨((dest (m, z.1.1), !z.1.1), .inr z.1, e z.2), back m z.1.1⟩,
    decide_eq_true (.inr ⟨z.2, rfl⟩)⟩

def onlyLeft (z : (Bool × Stamp P R) × P) : Retained e m :=
  ⟨⟨((m, !z.1.1), .inl z.2, z.1.2), rfl⟩, decide_eq_true (.inl (other m _))⟩

theorem neither_inj : Function.Injective (neither e m) := by
  intro z w he
  have hh := congrArg (fun v : Retained e m ↦ v.val.val.2) he
  simp only [neither, Prod.mk.injEq, Sum.inr.injEq] at hh
  exact Prod.ext hh.1 hh.2

theorem right_inj : Function.Injective (onlyRight e m) := by
  intro z w he
  have hh := congrArg (fun v : Retained e m ↦ v.val.val.2) he
  simp only [onlyRight, Prod.mk.injEq, Sum.inr.injEq, e.injective.eq_iff] at hh
  exact Prod.ext hh.1 hh.2

theorem left_inj : Function.Injective (onlyLeft e m) := by
  rintro ⟨⟨b, u⟩, a⟩ ⟨⟨c, v⟩, d⟩ he
  have hh := congrArg (fun w : Retained e m ↦ w.val.val) he
  simp [onlyLeft] at hh ⊢
  tauto

theorem neither_yes (z : (Bool × R) × Stamp P R) : ask e m (neither e m z) = true := by
  simp [ask, neither, off, left, right, cx, cy, around, other]

theorem right_no (z : (Bool × R) × S) : ask e m (onlyRight e m z) = false := by
  simp [ask, onlyRight, off, right, cy, back]

theorem left_no (z : (Bool × Stamp P R) × P) : ask e m (onlyLeft e m z) = false := by
  simp [ask, onlyLeft, off, left, cx]

theorem neither_right (z : (Bool × R) × Stamp P R) :
    right e m (neither e m z) = (dest (m, !z.1.1), z.2) := by
  simp [neither, right, cy, around]

private def assemble :
    ((Bool × R) × Stamp P R) ⊕ ((Bool × R) × S) ⊕ ((Bool × Stamp P R) × P) → Retained e m :=
  Sum.elim (neither e m) (Sum.elim (onlyRight e m) (onlyLeft e m))

private theorem onto : Function.Surjective (assemble e m) := by
  rintro ⟨⟨⟨⟨i, b⟩, p | ⟨a, r⟩, v⟩, hi⟩, hk⟩
  · change i = m at hi
    subst i
    exact ⟨.inr (.inr (( !b, v), p)), by simp [assemble, onlyLeft]⟩
  · change dest (i, !a) = m at hi
    have hi' := first_eq i m a hi
    subst i
    by_cases h : b = a
    · subst b
      exact ⟨.inl ((a, r), v), rfl⟩
    · have h' : b = !a := by cases b <;> cases a <;> simp_all
      subst b
      have hh := of_decide_eq_true hk
      change dest (dest (m, a), !a) ≠ m ∨ v ∈ Set.range e at hh
      obtain ⟨s, rfl⟩ := hh.resolve_left (not_not.mpr (back _ _))
      exact ⟨.inr (.inl ((a, r), s)), rfl⟩

theorem size [Fintype P] [Fintype R] [Fintype S] :
    mass (Retained e m) ≤ 2 * (mass R * mass (Stamp P R) + mass R * mass S +
      mass (Stamp P R) * mass P) := by
  have hh := Nat.cast_le (α := ℝ) |>.mpr (Fintype.card_le_of_surjective _ (onto e m))
  refine hh.trans_eq ?_
  have hb : mass Bool = 2 := by simp [mass]
  change mass (((Bool × R) × Stamp P R) ⊕ ((Bool × R) × S) ⊕ ((Bool × Stamp P R) × P)) = _
  simp only [mass_sum, mass_prod, hb]
  ring

end TruthMines.BMC.Pole
