module

public import TruthMines.Results.BinaryMultiplyingChannel.Exchange

/-!
# An independent source cannot have positive credit

Convert a code for a complete rectangle back into a binary code. Both
original directions of the paired task have the same number of equiprobable
messages. The conversion uses the binning lemma to avoid any divisibility
restriction on the side lengths.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset Filter Real
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {X Y : Type} [Fintype X] [Fintype Y]

private def pairEquiv (X Y : Type) (n : ℕ) :
    Twin (X × Y) n ≃ (Word X n × Word Y n) × (Word Y n × Word X n) where
  toFun z := (samples Prod.fst Prod.snd n z, samples Prod.snd Prod.fst n z)
  invFun z := (fun i ↦ (z.1.1 i, z.2.1 i), fun i ↦ (z.2.2 i, z.1.2 i))
  left_inv _ := rfl
  right_inv _ := rfl

theorem joint_rectangle (X Y : Type) :
    Joint (Prod.fst : X × Y → X) Prod.snd := fun _ _ h ↦ h

private theorem on_rectangle {k n : ℕ} {ε : ℝ}
    (h : Does (samples (Prod.fst : X × Y → X) Prod.snd n) (samples Prod.snd Prod.fst n)
      id id k ε) :
    ∃ (l : ℕ) (f : Word X n × Word Y n → Word Y n × Word X n → Word Y n × Word X n)
      (g : Word X n × Word Y n → Word Y n × Word X n → Word X n × Word Y n),
      l ≤ k ∧ Talk l f g ∧ error f g ≤ ε := by
  let e := pairEquiv X Y n
  have j := h.pull (uniform_equiv e.symm)
  obtain ⟨l, f, g, hl, ht, he⟩ := j.post
    (c := Prod.snd) (d := Prod.fst) (fun _ z ↦ (e z).2) (fun _ z ↦ (e z).1)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine ⟨l, f, g, hl, ht, ?_⟩
  rw [loss, avg_prod] at he
  exact he

private theorem word_card (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (k : ℕ) :
    exp (k * log (Fintype.card (X × Y))) =
    Fintype.card (Word X k × Word Y k) := by
  have hc : (0 : ℝ) < Fintype.card (X × Y) := by exact_mod_cast Fintype.card_pos
  rw [exp_nat_mul, exp_log hc]
  simp [Word, mul_pow]

private theorem binary_surprise :
    avg (surprise (id : Bool → Bool) (fun _ ↦ ())) = log 2 := by
  have h : Joint (id : Bool → Bool) (fun _ ↦ ()) := fun _ _ e ↦ congrArg Prod.fst e
  rw [h.surprise_eq]
  have e : logCount (fun _ : Bool ↦ ()) = fun _ ↦ log 2 := by
    funext w
    have hc : count (fun _ : Bool ↦ ()) () = 2 := by
      unfold count
      simp
    rw [logCount, hc]
    norm_num
  rw [e, avg_const]

variable [Nonempty X] [Nonempty Y]

private theorem rectangle_time (hpos : 0 < log (Fintype.card (X × Y))) :
    TimeBound (log 2 / log (Fintype.card (X × Y)) *
      cost (Prod.fst : X × Y → X) Prod.snd) := by
  intro ε hε
  obtain ⟨s, t, hs, ht, hround⟩ :=
    round_budget (div_nonneg ln2_pos.le hpos.le)
      (cost_nonneg (Prod.fst : X × Y → X) Prod.snd)
      (lt_add_of_pos_right _ hε)
  have he : avg (surprise (id : Bool → Bool) (fun _ ↦ ())) <
      s * log (Fintype.card (X × Y)) := by
    rw [binary_surprise]
    exact (div_lt_iff₀ hpos).mp hs
  have hδ : 0 < ε / 3 := by positivity
  filter_upwards [hround, short_lists _ _ he hδ,
    (scale_tendsto ((div_nonneg ln2_pos.le hpos.le).trans_lt hs)).eventually
      ((joint_rectangle X Y).optimal t ht _ hδ)] with m hm hL hn
  obtain ⟨k, hk, hh⟩ := hn
  let n := ⌈m * s⌉₊
  obtain ⟨l, f, g, hl, hfg, he⟩ := on_rectangle hh
  obtain ⟨L, hL⟩ := hL
  let T := L (fun _ ↦ ())
  obtain ⟨p, q, ht', hp⟩ := bin_talk hfg (id : Word Bool m → Word Bool m)
    (id : Word Bool m → Word Bool m) (fun _ ↦ T) (fun _ ↦ T)
  have hc : exp (m * (s * log (Fintype.card (X × Y)))) ≤
      Fintype.card (Word X n × Word Y n) := by
    rw [← word_card, exp_le_exp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hpos.le
  have hc' : exp (m * (s * log (Fintype.card (X × Y)))) ≤
      Fintype.card (Word Y n × Word X n) := by
    simpa only [Fintype.card_prod, mul_comm] using hc
  refine ⟨l, (Nat.cast_le.mpr hl).trans (hk.trans hm), _, _,
    ht'.pre (fun a ↦ (a, T)) (fun b ↦ (T, b)), ?_⟩
  exact hp.trans (le_trans (add_le_add (add_le_add (hL _ hc) (hL _ hc')) he)
    (by linarith))

omit [Nonempty X] [Nonempty Y] in
private theorem fst_count (z : X × Y) :
    count (Prod.fst : X × Y → X) z.1 = Fintype.card Y := by
  classical
  have hc : ({w : X × Y | w.1 = z.1} : Finset (X × Y)) =
      ({z.1} : Finset X) ×ˢ (univ : Finset Y) := by ext ⟨x, y⟩; simp [eq_comm]
  unfold count
  rw [hc]
  simp

omit [Nonempty X] [Nonempty Y] in
private theorem snd_count (z : X × Y) :
    count (Prod.snd : X × Y → Y) z.2 = Fintype.card X := by
  classical
  have hc : ({w : X × Y | w.2 = z.2} : Finset (X × Y)) =
      (univ : Finset X) ×ˢ ({z.2} : Finset Y) := by ext ⟨x, y⟩; simp [eq_comm]
  unfold count
  rw [hc]
  simp

theorem rectangle_credit (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] :
    credit (Prod.fst : X × Y → X) Prod.snd = 0 := by
  apply le_antisymm _ (joint_rectangle X Y).credit_nonneg
  have hfst : logCount (Prod.fst : X × Y → X) = fun _ ↦ log (Fintype.card Y) :=
    funext fun z ↦ by rw [logCount, fst_count z]
  have hsnd : logCount (Prod.snd : X × Y → Y) = fun _ ↦ log (Fintype.card X) :=
    funext fun z ↦ by rw [logCount, snd_count z]
  rw [credit, hfst, hsnd, avg_const, avg_const, add_comm, sub_nonpos]
  have hx : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hy : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← log_mul hx hy, ← Nat.cast_mul, ← Fintype.card_prod]
  rcases (log_natCast_nonneg (Fintype.card (X × Y))).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact cost_nonneg _ _
  have j := price_le (rectangle_time h)
  apply le_of_mul_le_mul_right _ ln2_pos
  calc
    _ = price * log 2 * log (Fintype.card (X × Y)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right j h.le).trans_eq (by field_simp)

end TruthMines.BMC
