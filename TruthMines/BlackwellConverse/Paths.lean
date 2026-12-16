module

public import TruthMines.BlackwellConverse.Moment

/-!
# Two Kraft inequalities along adaptive protocols

Fix the second message. The first terminal's sequence of inputs determines
the output path, since the second terminal can be simulated along it. Thus
the first terminal's own predictions give a Kraft bound on the correctly
decoded first messages. Separately, the second terminal can predict the
output path directly. Its prediction is free when it sends zero.

In the induction, `i` and `j` record local input histories. The common output
history is implicit in the current subtree. Only the own-input Kraft sum
requires a specified initial history of the first terminal.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Converse

open Finset Real
open scoped Classical

variable {A B I J : Type}

def kept (a guess : A) (z : ℝ) : ℝ := if guess = a then exp (-z) else 0

def Fits (s : Finset A) (guess : A → A) (z : A → ℝ) : Prop :=
  ∑ a ∈ s, kept a (guess a) (z a) ≤ 1

theorem Fits.stop (s : Finset A) (g : A) : Fits s (fun _ ↦ g) (fun _ ↦ 0) := by
  unfold Fits kept
  rw [sum_ite_eq]
  split <;> simp

private theorem Fits.restrict {s t : Finset A} {g : A → A} {z : A → ℝ}
    (h : Fits s g z) (ht : t ⊆ s) : Fits t g z := by
  apply le_trans _ h
  apply sum_le_sum_of_subset_of_nonneg ht
  intro a _ _
  unfold kept
  split <;> positivity

def Loss.Kraft (p : Loss) : Prop := exp (-p.zero) + exp (-p.one) ≤ 1

def Forecast.Kraft (p : Forecast) : Prop := p.own.Kraft ∧ p.recv.Kraft

private theorem Fits.splitInput {s : Finset A} {u : A → Bool} {p : Loss}
    (hp : p.Kraft) (guess : Bool → A → A) (z : Bool → A → ℝ) (cost : A → ℝ)
    (hc : ∀ a ∈ s, cost a = p.atBit (u a))
    (h : ∀ d, Fits (part s u d) (guess d) (z d)) :
    Fits s (fun a ↦ guess (u a) a) (fun a ↦ cost a + z (u a) a) := by
  unfold Fits
  rw [sum_parts s u]
  have hb (d : Bool) : (∑ a ∈ part s u d, kept a (guess (u a) a) (cost a + z (u a) a)) ≤
      exp (-(p.atBit d)) := by
    calc
      _ = exp (-(p.atBit d)) * ∑ a ∈ part s u d, kept a (guess d a) (z d a) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro a ha
        obtain ⟨ha, he⟩ := mem_filter.mp ha
        rw [hc a ha, he, kept, kept]
        split
        · rw [neg_add, exp_add]
        · rw [mul_zero]
      _ ≤ _ := mul_le_of_le_one_right (exp_pos _).le (h d)
  apply (sum_le_sum (fun d _ ↦ hb d)).trans
  rw [Fintype.sum_bool, add_comm]
  exact hp

structure Ledger (A B : Type) where
  own : A → B → ℝ
  recv : A → B → ℝ

def blank (A B : Type) : Ledger A B := ⟨fun _ _ ↦ 0, fun _ _ ↦ 0⟩

def advance (u : A → Bool) (v : B → Bool) (P : A → Forecast) (S : Bool → Ledger A B) :
    Ledger A B where
  own a b := (P a).own.atBit (u a) + (S (u a && v b)).own a b
  recv a b := listen (P a).recv (u a) (v b) + (S (u a && v b)).recv a b

def extend (i : A → I) (u : A → Bool) (a : A) : I × Bool := (i a, u a)

variable [Fintype A]

def group (i : A → I) (h : I) := univ.filter fun a ↦ i a = h

theorem group_extend (i : A → I) (u : A → Bool) (h : I) (d : Bool) :
    group (extend i u) (h, d) = part (group i h) u d := by
  simp [group, extend, part, filter_filter]

/-- Bounds for the two descriptions of the first message that are
available when the second message is fixed. -/
def Describes (i : A → I) (g : A → B → A) (S : Ledger A B) (T : Ledger B A) : Prop :=
  (∀ b h, Fits (group i h) (fun a ↦ g a b) (fun a ↦ S.own a b)) ∧
  ∀ b, Fits univ (fun a ↦ g a b) (T.recv b)

theorem describes_stop (i : A → I) (g : B → A) :
    Describes i (fun _ b ↦ g b) (blank A B) (blank B A) :=
  ⟨fun b _ ↦ Fits.stop _ (g b), fun b ↦ Fits.stop _ (g b)⟩

theorem describes_step_kraft {i : A → I} {j : B → J} {P : I → Forecast} {Q : J → Forecast}
    (hp : ∀ h, (P h).Kraft) (hq : ∀ k, (Q k).Kraft)
    (u : A → Bool) (v : B → Bool) (g : Bool → A → B → A)
    (S : Bool → Ledger A B) (T : Bool → Ledger B A)
    (h : ∀ d, Describes (extend i u) (g d) (S d) (T d)) :
    Describes i (fun a b ↦ g (u a && v b) a b)
      (advance u v (P ∘ i) S) (advance v u (Q ∘ j) T) := by
  constructor
  · intro b k
    apply Fits.splitInput (u := u) (hp k).1 (fun d a ↦ g (d && v b) a b)
      (fun d a ↦ (S (d && v b)).own a b) (fun a ↦ (P (i a)).own.atBit (u a))
    · intro a ha
      rw [(mem_filter.mp ha).2]
    · intro d
      rw [← group_extend]
      exact (h _).1 _ _
  · intro b
    cases hv : v b
    · simpa only [advance, listen, hv, Bool.and_false, Bool.false_and, Bool.false_eq_true,
        ite_false, zero_add] using (h false).2 b
    · simp only [advance, listen, hv, Bool.and_true, Bool.true_and, ite_true, Function.comp_apply]
      apply Fits.splitInput (u := u) (hq (j b)).2 (fun d a ↦ g d a b) (fun d ↦ (T d).recv b)
        (fun a ↦ (Q (j b)).recv.atBit (u a)) (fun _ _ ↦ rfl)
      exact fun d ↦ ((h d).2 b).restrict (subset_univ _)

theorem describes_step {i : A → I} {j : B → J} {P : I → Forecast} {Q : J → Forecast}
    (hp : ∀ h, (P h).Valid) (hq : ∀ k, (Q k).Valid)
    (u : A → Bool) (v : B → Bool) (g : Bool → A → B → A)
    (S : Bool → Ledger A B) (T : Bool → Ledger B A)
    (h : ∀ d, Describes (extend i u) (g d) (S d) (T d)) :
    Describes i (fun a b ↦ g (u a && v b) a b)
      (advance u v (P ∘ i) S) (advance v u (Q ∘ j) T) :=
  describes_step_kraft (P := P) (Q := Q)
    (fun h ↦ ⟨(hp h).1.kraft,(hp h).2.kraft⟩) (fun k ↦ ⟨(hq k).1.kraft,(hq k).2.kraft⟩)
    u v g S T h

end TruthMines.BMC.Converse
