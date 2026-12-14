module

public import TruthMines.BinaryMultiplyingChannel.Average

/-!
# Blackwell's binary multiplying channel

`Talk` describes deterministic, fixed-length feedback codes. At every use the
inputs are functions of the respective private data and the earlier common
outputs. A leaf has two local decoders. No auxiliary communication or shared
randomness is included in this definition.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset Filter

inductive Talk {A B C D : Type} : ℕ → (A → B → C) → (A → B → D) → Prop
  | done (f : A → C) (g : B → D) : Talk 0 (fun a _ ↦ f a) (fun _ b ↦ g b)
  | send {k : ℕ} (u : A → Bool) (v : B → Bool)
      (f : Bool → A → B → C) (g : Bool → A → B → D)
      (h : ∀ s, Talk k (f s) (g s)) :
      Talk (k + 1) (fun a b ↦ f (u a && v b) a b) (fun a b ↦ g (u a && v b) a b)

variable {A B C D E F X Y : Type} {k l : ℕ} {f : A → B → C} {g : A → B → D}

theorem Talk.pre (h : Talk k f g) (u : X → A) (v : Y → B) :
    Talk k (fun x y ↦ f (u x) (v y)) (fun x y ↦ g (u x) (v y)) := by
  induction h with
  | done p q => exact .done (p ∘ u) (q ∘ v)
  | send a b p q _ ih =>
    exact .send (a ∘ u) (b ∘ v) (fun s x y ↦ p s (u x) (v y))
      (fun s x y ↦ q s (u x) (v y)) ih

theorem Talk.post (h : Talk k f g) (u : A → C → E) (v : B → D → F) :
    Talk k (fun x y ↦ u x (f x y)) (fun x y ↦ v y (g x y)) := by
  induction h with
  | done p q => exact .done (fun x ↦ u x (p x)) (fun y ↦ v y (q y))
  | send a b p q _ ih =>
    exact .send a b (fun s x y ↦ u x (p s x y)) (fun s x y ↦ v y (q s x y)) ih

theorem Talk.thenDo (h : Talk k f g) {p : C → D → E} {q : C → D → F}
    (j : Talk l p q) :
    Talk (k + l) (fun a b ↦ p (f a b) (g a b)) (fun a b ↦ q (f a b) (g a b)) := by
  induction h with
  | done u v => rw [Nat.zero_add]; exact j.pre u v
  | @send k a b u v _ ih =>
    rw [Nat.succ_add]
    exact .send a b (fun s x y ↦ p (u s x y) (v s x y))
      (fun s x y ↦ q (u s x y) (v s x y)) ih

theorem Talk.parallel (h : Talk k f g) {p : A → B → E} {q : A → B → F}
    (j : Talk l p q) :
    Talk (k + l) (fun a b ↦ (f a b, p a b)) (fun a b ↦ (g a b, q a b)) :=
  (h.post Prod.mk Prod.mk).thenDo
    ((j.pre (Prod.fst : A × C → A) (Prod.fst : B × D → B)).post
      (fun x z ↦ (x.2, z)) (fun y z ↦ (y.2, z)))

abbrev Word (A : Type) (n : ℕ) := Fin n → A

/-- All the ANDs in a block are sent in sequence. -/
theorem talk_word (n : ℕ) (u : A → Word Bool n) (v : B → Word Bool n) :
    Talk n (fun a b i ↦ u a i && v b i) (fun a b i ↦ u a i && v b i) := by
  induction n with
  | zero =>
    convert Talk.done (A := A) (B := B) (fun _ ↦ (Fin.elim0 : Fin 0 → Bool))
      (fun _ ↦ (Fin.elim0 : Fin 0 → Bool)) using 1
  | succ n ih =>
    let w (s : Bool) (a : A) (b : B) : Word Bool (n + 1) :=
      Fin.cons s (fun i ↦ u a i.succ && v b i.succ)
    have h : Talk (n + 1) (fun a b ↦ w (u a 0 && v b 0) a b)
        (fun a b ↦ w (u a 0 && v b 0) a b) :=
      .send (fun a ↦ u a 0) (fun b ↦ v b 0) w w fun s ↦
        (ih (fun a i ↦ u a i.succ) (fun b i ↦ v b i.succ)).post
          (fun _ z ↦ Fin.cons (α := fun _ ↦ Bool) s z) (fun _ z ↦ Fin.cons (α := fun _ ↦ Bool) s z)
    convert h using 1 <;> funext a b i <;> cases i using Fin.cases <;> simp [w]

/-- Joint probability that at least one recipient decodes incorrectly.
The two inputs are independent and uniform. -/
def error [Fintype A] [Fintype B] (p : A → B → B) (q : A → B → A) : ℝ :=
  avg (fun a ↦ avg (fun b ↦ ind (p a b ≠ b ∨ q a b ≠ a)))

/-- Both senders have `m` independent uniform message bits. -/
def Code (m k : ℕ) (ε : ℝ) : Prop :=
  ∃ p q : Word Bool m → Word Bool m → Word Bool m, Talk k p q ∧ error p q ≤ ε

/-- An asymptotic upper bound in channel uses per message bit per terminal. -/
def TimeBound (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    ∃ k : ℕ, (k : ℝ) ≤ m * (r + ε) ∧ Code m k ε

theorem TimeBound.trivial : TimeBound 2 := by
  intro ε hε
  filter_upwards with m
  have hp := (talk_word m (id : Word Bool m → Word Bool m)
    (fun _ : Word Bool m ↦ fun _ ↦ true)).parallel
    (talk_word m (fun _ ↦ fun _ ↦ true) id)
  refine ⟨m + m, ?_, fun _ b ↦ b, fun a _ ↦ a, ?_, ?_⟩
  · push_cast
    nlinarith [(show (0 : ℝ) ≤ m by positivity)]
  · simpa using hp.post (fun _ v ↦ v.2) (fun _ v ↦ v.1)
  · simpa [error, ind] using hε.le

end TruthMines.BMC
