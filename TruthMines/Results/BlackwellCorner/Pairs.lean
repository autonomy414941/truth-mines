module

public import TruthMines.Results.BlackwellCorner.Frequency

/-!
# A pair with one right mark

Two positions are distinguished and the other positions are called poles.
The left marks either both distinguished positions, or one distinguished
position and one pole. When exactly one of these two marks is seen on
the right, an AND signals whether the left has a pole and the right
has a distinguished position.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel Finset Filter Real
open scoped Classical

namespace Pairs

abbrev Slot (M : Type) := Bool ⊕ M
abbrev Choice (M : Type) := Option (Bool × M)
abbrev Single (M : Type) := Choice M × Bool

variable {M : Type}

def order : Choice M → Equiv.Perm (Slot M)
  | none => Equiv.refl _
  | some (b,m) => Equiv.swap (.inl (!b)) (.inr m)

def pos (c : Choice M) (b : Bool) : Slot M := order c (.inl b)

@[simp] theorem pos_none (b : Bool) : pos (M := M) none b = .inl b := rfl

@[simp] theorem pos_good (b : Bool) (m : M) : pos (some (b,m)) b = .inl b := by
  apply Equiv.swap_apply_of_ne_of_ne _ (by simp)
  cases b <;> simp

@[simp] theorem pos_other (b : Bool) (m : M) : pos (some (b,m)) (!b) = .inr m :=
  Equiv.swap_apply_left _ _

def atPos (w : Single M) := pos w.1 w.2

theorem single_joint : Joint (Prod.fst : Single M → Choice M) atPos := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  obtain ⟨rfl,hb⟩ := Prod.mk.inj (show (i,pos i a) = (j,pos j b) from h)
  exact Prod.ext rfl (Sum.inl.inj ((order i).injective hb))

def query (w : Single M) : Bool := w.1.isSome && (atPos w).isLeft

variable [Fintype M] [Nonempty M]

omit [Nonempty M] in
theorem single_size : mass (Single M) = (2 * mass M + 1) * 2 := by
  simp [mass,Single,Choice]

private theorem forward :
    2 * ent (mass M) 1 ≤ info (query (M := M)) atPos := by
  let a (z : Bool × M) : Single M := (some z,z.1)
  let b (z : Bool × Unit) : Single M := (none,z.1)
  have he := info_learn query atPos a b Sum.inl
    (by intro i j h; exact Option.some.inj (congrArg Prod.fst h))
    (by intro i j h; exact Prod.ext (congrArg Prod.snd h) (Subsingleton.elim _ _))
    (by rintro ⟨i,m⟩; simp [a,query,atPos])
    (fun z ↦ rfl) (by rintro ⟨i,m⟩; simp [a,atPos]) (fun z ↦ rfl)
  simpa only [show mass Bool = 2 by simp [mass],show mass Unit = 1 by simp [mass]] using he

omit [Nonempty M] in
private theorem reverse :
    2 * mass M * (2 * log 2) ≤ info (query (M := M)) Prod.fst := by
  let a (z : (Bool × M) × Unit) : Single M := (some z.1,z.1.1)
  let b (z : (Bool × M) × Unit) : Single M := (some z.1,!z.1.1)
  have he := info_learn query Prod.fst a b some
    (by intro i j h; exact Prod.ext (Option.some.inj (congrArg Prod.fst h)) (Subsingleton.elim _ _))
    (by intro i j h; exact Prod.ext (Option.some.inj (congrArg Prod.fst h)) (Subsingleton.elim _ _))
    (by rintro ⟨⟨i,m⟩,_⟩; simp [a,query,atPos]) (by rintro ⟨⟨i,m⟩,_⟩; simp [b,query,atPos])
    (fun z ↦ rfl) (fun z ↦ rfl)
  rw [mass_prod,show mass Bool = 2 by simp [mass],show mass Unit = 1 by simp [mass],
    show ent 1 1 = 2 * log 2 by unfold ent; norm_num; ring] at he
  exact he

def ahead (m : ℝ) := ent m 1 / (2*m+1)

def back (m : ℝ) := 2*m / (2*m+1) * log 2

theorem single (P : Point) :
    Gain P (Prod.fst : Single M → Choice M) atPos 1 (ahead (mass M)) (back (mass M)) := by
  have hp := mass_pos M
  refine (ask P single_joint query Option.isSome Sum.isLeft (fun _ ↦ rfl)).mono le_rfl ?_ ?_
  · apply le_of_mul_le_mul_left _ (mass_pos (Single M))
    rw [Fintype.card_mul_expect,single_size,ahead,show (2 * mass M + 1) * 2 * (ent (mass M) 1 / (2 * mass M + 1))
      = 2 * ent (mass M) 1 by field_simp]
    exact forward
  · apply le_of_mul_le_mul_left _ (mass_pos (Single M))
    rw [Fintype.card_mul_expect,single_size,back,show (2 * mass M + 1) * 2 * (2*mass M / (2*mass M+1) * log 2)
      = 2 * mass M * (2 * log 2) by field_simp]
    exact reverse

end Pairs

end TruthMines.BMC.Corner
