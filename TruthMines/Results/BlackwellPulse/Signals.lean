module

public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.RateDefinitions

/-!
# Control words in a fixed-length exchange

One of the r-bit words is reserved for a stop signal. All other
words carry reverse data. The right terminal can select the
continuation by publicly announcing any r-bit word.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Pulse

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Feedback
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {A B C D : Type} {L r t k : ℕ}

theorem announce (w : B → Word Bool r)
    (f : Word Bool r → A → B → C) (g : Word Bool r → A → B → D)
    (h : ∀ s, Talk k (f s) (g s)) :
    Talk (r+k) (fun a b ↦ f (w b) a b) (fun a b ↦ g (w b) a b) := by
  induction r with
  | zero =>
    rw [zero_add]
    simp only [show ∀ b, w b = Fin.elim0 from fun _ ↦ Subsingleton.elim ..]
    exact h _
  | succ r ih =>
    let tail := fun b ↦ Fin.tail (α := fun _ ↦ Bool) (w b)
    let add (e : Bool) := Fin.cons (α := fun _ : Fin (r+1) ↦ Bool) e
    have hh (e : Bool) := ih tail (f ∘ add e) (g ∘ add e) (fun s ↦ h _)
    rw [Nat.succ_add]
    simpa [add,tail] using Talk.send (fun _ : A ↦ true) (fun b ↦ w b 0) _ _ hh

theorem transmit (A : Type) [Fintype B] [Nonempty B] (h : Fintype.card B ≤ 2^k) :
    Talk k (fun (_ : A) (b : B) ↦ b) (fun (_ : A) (b : B) ↦ b) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := B) (β := Word Bool k)
    (by simpa [Word])
  let d := Function.invFun e
  have hd : ∀ b, d (e b) = b := Function.leftInverse_invFun e.injective
  simpa [hd] using (talk_word k (fun _ : A ↦ fun _ ↦ true) e).post
    (fun _ ↦ d) (fun b _ ↦ b)

def stop (r : ℕ) : Word Bool r := fun _ ↦ false
abbrev Letter (r : ℕ) := {w : Word Bool r // w ≠ stop r}

theorem letter_card (r : ℕ) : Fintype.card (Letter r) = 2^r - 1 := by
  simp [Letter,Fintype.card_subtype_compl,Word]

instance [NeZero r] : Nonempty (Letter r) :=
  ⟨⟨fun _ ↦ true,fun h ↦ by simpa [stop] using congrFun h 0⟩⟩

abbrev Packet (L r : ℕ) := Word Bool L × Letter r
abbrev Stream (L r t : ℕ) := Word (Packet L r) t

def duration (L r t : ℕ) := t*(L+r)+r

theorem stream_bound (L r t : ℕ) :
    Fintype.card (Stream L r t × Letter r) ≤ 2^(duration L r t) := by
  simp only [Fintype.card_prod,Stream,Packet,Word,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,letter_card]
  rw [duration,pow_add,mul_comm t,pow_mul,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.sub_le ..)) _)
    (Nat.sub_le ..)

def mark (i : Fin L) : Word Bool L := fun j ↦ decide (j ≠ i)

theorem missed (i : Fin L) (w : Word Bool L) :
    output (mark i) w = w ↔ w i = false := by
  constructor
  · intro h
    simpa [output,mark] using (congrFun h i).symm
  intro hi
  funext j
  by_cases hj : j = i <;> simp [output,mark,hj,hi]

theorem reveal (i : Fin L) (w : Word Bool L) :
    Function.update (output (mark i) w) i true = w ↔ w i = true := by
  constructor
  · intro h
    simpa using (congrFun h i).symm
  intro hi
  funext j
  by_cases hj : j = i <;> simp [output,mark,hj,hi]

def locate [NeZero L] (p w : Word Bool L) : Fin L :=
  if h : ∃ i, p i ≠ w i then h.choose else 0

theorem found [NeZero L] (i : Fin L) (w : Word Bool L) (h : w i = true) :
    locate (output (mark i) w) w = i := by
  have he : ∃ j, output (mark i) w j ≠ w j := ⟨i,by simp [mark,output,h]⟩
  rw [locate,dite_eq_left he]
  have hu (j : Fin L) (hh : output (mark i) w j ≠ w j) : j = i := by
    simp [output,mark] at hh
    exact hh.2
  exact hu _ he.choose_spec


end TruthMines.BMC.Pulse
