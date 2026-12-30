module

public import TruthMines.Core.InformationTheory.UniformExpectation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blackwell's Binary Multiplying Channel: Feedback Protocols and History Partitions

Defines deterministic, fixed-length adaptive feedback protocols (`Talk`) on Blackwell's binary
multiplying channel `Y = X₁ ∧ X₂`, together with protocol combinators (`Talk.pre`, `Talk.post`,
`Talk.thenDo`, `Talk.parallel`), block-transmission (`Word`, `talk_word`), joint uniform decoding
error (`error`), and the `History` sub-namespace of local input-history partitions (`part`, `freq`,
`sum_parts`, `sum_bits`, `extend`, `group`, `group_extend`) shared across converse and zero-error
bounding arguments.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

open Finset TruthMines.Core.InformationTheory.UniformAverage

/-- Deterministic fixed-length adaptive feedback protocol on the binary multiplying channel
`u a && v b`. At every step each sender picks a bit from its private message and the public
history; leaves carry local decoders. -/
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

/-- Fixed-length word over an alphabet `A`. -/
abbrev Word (A : Type) (n : ℕ) := Fin n → A

/-- Coordinatewise AND of two length-`n` binary words sent sequentially in `n` channel uses. -/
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

/-- Joint probability that at least one recipient decodes incorrectly under independent uniform
messages. -/
def error [Fintype A] [Fintype B] (p : A → B → B) (q : A → B → A) : ℝ :=
  Finset.expect univ (fun a ↦ Finset.expect univ (fun b ↦ ind (p a b ≠ b ∨ q a b ≠ a)))

namespace History

open scoped Classical

variable {A I : Type}

/-- Subset of `s` sending bit `d` under `u : A → Bool`. -/
def part (s : Finset A) (u : A → Bool) (d : Bool) : Finset A := s.filter fun a ↦ u a = d

/-- Fraction of elements in `s` sending `true` under `u`. -/
def freq (s : Finset A) (u : A → Bool) : ℝ := (part s u true).card / (s.card : ℝ)

theorem freq_nonneg (s : Finset A) (u : A → Bool) : 0 ≤ freq s u := by unfold freq; positivity

theorem freq_le (s : Finset A) (u : A → Bool) : freq s u ≤ 1 := by
  have hc : (part s u true).card ≤ s.card := card_filter_le ..
  rcases s.card.eq_zero_or_pos with h | h
  · simp [freq, h]
  · exact (div_le_iff₀ (by exact_mod_cast h : (0 : ℝ) < s.card)).mpr (by simpa)

theorem sum_parts (s : Finset A) (u : A → Bool) (f : A → ℝ) :
    (∑ a ∈ s, f a) = ∑ d : Bool, ∑ a ∈ part s u d, f a :=
  (sum_fiberwise s u f).symm

theorem sum_bits (s : Finset A) (u : A → Bool) (f : Bool → ℝ) :
    (∑ a ∈ s, f (u a)) = s.card * ((1 - freq s u) * f false + freq s u * f true) := by
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h]
  have hc : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr h
  have hd : ((part s u false).card : ℝ) + (part s u true).card = s.card := by
    have hh := sum_parts s u (fun _ ↦ 1)
    simpa [Fintype.sum_bool, add_comm] using hh.symm
  have hh (d : Bool) : (∑ a ∈ part s u d, f (u a)) = (part s u d).card * f d := by
    calc
      _ = ∑ _ ∈ part s u d, f d :=
        sum_congr rfl fun _ ha ↦ congrArg f (mem_filter.mp ha).2
      _ = _ := by simp [nsmul_eq_mul]
  rw [sum_parts s u, Fintype.sum_bool, hh, hh, eq_sub_iff_add_eq.mpr hd]
  unfold freq
  field_simp
  ring

/-- Append the next local input bit `u a` to the local history `i a`. -/
def extend (i : A → I) (u : A → Bool) (a : A) : I × Bool := (i a, u a)

variable [Fintype A]

/-- Fiber of messages sharing local input history `h`. -/
def group (i : A → I) (h : I) : Finset A := univ.filter fun a ↦ i a = h

theorem group_extend (i : A → I) (u : A → Bool) (h : I) (d : Bool) :
    group (extend i u) (h, d) = part (group i h) u d := by
  simp [group, extend, part, filter_filter]

end History

end TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
