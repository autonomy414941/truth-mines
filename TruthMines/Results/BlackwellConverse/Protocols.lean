module

public import TruthMines.Results.BlackwellConverse.Paths

/-!
# The simultaneous prediction argument for arbitrary feedback codes

The induction uses every pair of local history classes, including empty
classes. When the input pair is fixed, the output and hence the continuation
protocol are fixed. The two local histories are extended separately.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Converse

open Finset Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.History

variable {A B I J : Type} [Fintype A] [Fintype B] {w cap δ : ℝ}

def loss (w : ℝ) (S : Ledger A B) (T : Ledger B A) (a : A) (b : B) : ℝ :=
  (w * S.own a b + (1 - w) * S.recv a b) + (w * T.own b a + (1 - w) * T.recv b a)

def Moment (w cap δ : ℝ) (n : ℕ) (i : A → I) (j : B → J)
    (S : Ledger A B) (T : Ledger B A) : Prop :=
  ∀ h k, (∑ a ∈ group i h, ∑ b ∈ group j k, exp (δ * loss w S T a b)) ≤
    (group i h).card * ((group j k).card : ℝ) * exp (n * cumulant cap δ)

def chooseAt (rule : Rule w cap) (i : A → I) (u : A → Bool) (h : I) : Forecast :=
  rule.predict (freq (group i h) u)

theorem chooseAt_valid (rule : Rule w cap) (i : A → I) (u : A → Bool) (h : I) :
    (chooseAt rule i u h).Valid := rule.valid _ (freq_nonneg ..) (freq_le ..)

omit [Fintype A] [Fintype B] in
private theorem sum_pairs (s : Finset A) (t : Finset B) (u : A → Bool) (v : B → Bool)
    (f : A → B → ℝ) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) =
      ∑ d : Bool, ∑ e : Bool, ∑ a ∈ part s u d, ∑ b ∈ part t v e, f a b := by
  rw [sum_parts s u]
  apply sum_congr rfl
  intro d _
  rw [sum_comm (s := univ)]
  exact sum_congr rfl fun a _ ↦ sum_parts t v (f a)

private theorem moment_next (rule : Rule w cap) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hd : 0 ≤ δ) (hd' : 16 * δ ≤ 1) {n : ℕ} (i : A → I) (j : B → J)
    (u : A → Bool) (v : B → Bool) (S : Bool → Ledger A B) (T : Bool → Ledger B A)
    (ih : ∀ d, Moment w cap δ n (extend i u) (extend j v) (S d) (T d)) :
    Moment w cap δ (n+1) i j (advance u v (chooseAt rule i u ∘ i) S)
      (advance v u (chooseAt rule j v ∘ j) T) := by
  intro h k
  let s := group i h
  let t := group j k
  let p := chooseAt rule i u h
  let q := chooseAt rule j v k
  let L := loss w (advance u v (chooseAt rule i u ∘ i) S)
    (advance v u (chooseAt rule j v ∘ j) T)
  let future := exp (n * cumulant cap δ)
  have he (d e : Bool) (a : A) (ha : a ∈ part s u d) (b : B) (hb : b ∈ part t v e) :
      exp (δ * L a b) = exp (δ * cost w p q d e) *
        exp (δ * loss w (S (d && e)) (T (d && e)) a b) := by
    obtain ⟨ha, hua⟩ := mem_filter.mp ha
    obtain ⟨hb, hvb⟩ := mem_filter.mp hb
    have hi : i a = h := (mem_filter.mp ha).2
    have hj : j b = k := (mem_filter.mp hb).2
    rw [← exp_add]
    congr 1
    simp only [L, loss, advance, Function.comp_apply, hi, hj, hua, hvb, Bool.and_comm e d,
      cost, localCost, p, q]
    ring
  have hh (d e : Bool) :
      (∑ a ∈ part s u d, ∑ b ∈ part t v e, exp (δ * L a b)) ≤
      (∑ a ∈ part s u d, ∑ b ∈ part t v e, exp (δ * cost w p q (u a) (v b))) * future := by
    have ih' := ih (d && e) (h, d) (k, e)
    rw [group_extend, group_extend] at ih'
    calc
      _ = exp (δ * cost w p q d e) * ∑ a ∈ part s u d, ∑ b ∈ part t v e,
          exp (δ * loss w (S (d && e)) (T (d && e)) a b) := by
        simp only [mul_sum]
        exact sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ he d e a ha b hb
      _ ≤ exp (δ * cost w p q d e) *
          ((part s u d).card * ((part t v e).card : ℝ) * future) :=
        mul_le_mul_of_nonneg_left ih' (exp_pos _).le
      _ = (∑ _ ∈ part s u d, ∑ _ ∈ part t v e, exp (δ * cost w p q d e)) * future := by
        simp only [sum_const, nsmul_eq_mul]
        ring
      _ = _ := by
        congr 1
        exact sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ by
          rw [(mem_filter.mp ha).2, (mem_filter.mp hb).2]
  calc
    _ ≤ (∑ a ∈ s, ∑ b ∈ t, exp (δ * cost w p q (u a) (v b))) * future := by
      rw [sum_pairs (group i h) (group j k) u v, sum_pairs s t u v, sum_mul]
      exact sum_le_sum fun d _ ↦ by rw [sum_mul]; exact sum_le_sum fun e _ ↦ hh d e
    _ ≤ (s.card * (t.card : ℝ) * exp (cumulant cap δ)) * future :=
      mul_le_mul_of_nonneg_right (moment_step rule hw hw' hd hd' s t u v) (exp_pos _).le
    _ = _ := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, exp_add]
      unfold future s t
      ring

/-- All four log-loss processes coexist on one and the same code. -/
theorem ledgers (rule : Rule w cap) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hd : 0 ≤ δ) (hd' : 16 * δ ≤ 1) {n : ℕ} {f : A → B → B} {g : A → B → A}
    (talk : Talk n f g) (i : A → I) (j : B → J) :
    ∃ (S : Ledger A B) (T : Ledger B A),
      Describes i g S T ∧ Describes j (fun b a ↦ f a b) T S ∧ Moment w cap δ n i j S T := by
  induction talk generalizing I J with
  | done f g =>
    refine ⟨blank A B, blank B A, describes_stop i g, describes_stop j f, ?_⟩
    intro h k
    simp [loss, blank, nsmul_eq_mul]
  | send u v f g _ ih =>
    choose S T hs ht hm using fun d ↦ ih d (extend i u) (extend j v)
    refine ⟨_, _, ?_, ?_, moment_next rule hw hw' hd hd' i j u v S T hm⟩
    · exact describes_step (chooseAt_valid rule i u) (chooseAt_valid rule j v) u v g S T hs
    · have h := describes_step (j := i) (chooseAt_valid rule j v) (chooseAt_valid rule i u) v u
        (fun d b a ↦ f d a b) T S ht
      simpa only [Bool.and_comm] using h

end TruthMines.BMC.Converse
