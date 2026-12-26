module

public import TruthMines.Results.BlackwellConverse.Paths
public import TruthMines.Results.BlackwellCorner.Rates

/-!
# Support lines by one-sided input prediction

Fix the left message and a history of right inputs at the current
subtree. The right next bit has a known frequency. Predict it using
both that frequency and a separate receiver prediction independent
of the right history. In the forward direction use the right
receiver's prediction. A common inequality for these three losses
gives a support line for the operational region.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open Finset Filter Real
open scoped Classical

open Converse
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.History

structure Support (ν L C : ℝ) where
  left : Loss
  right : ℝ → Forecast
  left_ok : left.Kraft
  right_ok : ∀ b, 0 ≤ b → b ≤ 1 → (right b).Kraft
  bound : ∀ b, 0 ≤ b → b ≤ 1 → ∀ u : Bool,
    b * (right b).recv.atBit u + ν * (right b).own.mean b +
      (if u then L * left.mean b else 0) ≤ C

variable {ν L C : ℝ} {A B I J : Type}

def weighted (ν L : ℝ) (S : Ledger A B) (T : Ledger B A) (a : A) (b : B) :=
  T.recv b a + ν * T.own b a + L * S.recv a b

def positive (S : Ledger A B) := ∀ a b, 0 ≤ S.recv a b ∧ 0 ≤ S.own a b

theorem loss_nonneg {p : Loss} (h : p.Kraft) (b : Bool) : 0 ≤ p.atBit b := by
  unfold Loss.Kraft at h
  cases b
  · exact neg_nonpos.mp (exp_le_one_iff.mp
      (show exp (-p.zero) ≤ 1 by linarith [exp_pos (-p.one)]))
  · exact neg_nonpos.mp (exp_le_one_iff.mp
      (show exp (-p.one) ≤ 1 by linarith [exp_pos (-p.zero)]))

theorem positive_advance {S : Bool → Ledger A B} (h : ∀ d, positive (S d)) {P : A → Forecast}
    (hp : ∀ a, (P a).Kraft) (u : A → Bool) (v : B → Bool) :
    positive (advance u v P S) := by
  intro a b
  refine ⟨add_nonneg ?_ (h _ _ _).1,add_nonneg (loss_nonneg (hp a).1 _) (h _ _ _).2⟩
  unfold listen
  split
  · exact loss_nonneg (hp a).2 _
  · exact le_rfl

def fee (ν L : ℝ) (p : Loss) (q : Forecast) (u v : Bool) : ℝ :=
  listen q.recv v u + ν*q.own.atBit v + L*listen p u v

private theorem current (r : Support ν L C) (t : Finset B) (v : B → Bool) (u : Bool) :
    (∑ b ∈ t, fee ν L r.left (r.right (freq t v)) u (v b)) ≤ t.card * C := by
  rw [sum_bits t v (fee ν L r.left (r.right (freq t v)) u)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let x := freq t v
  refine le_trans (b := x * (r.right x).recv.atBit u + ν * (r.right x).own.mean x +
    (if u then L * r.left.mean x else 0)) ?_ (r.bound _ (freq_nonneg ..) (freq_le ..) u)
  unfold x
  cases u <;> simp [fee,listen,Loss.atBit,Loss.mean] <;> exact le_of_eq (by ring)

variable [Fintype B]

def bounded (ν L C : ℝ) (n : ℕ) (j : B → J) (S : Ledger A B) (T : Ledger B A) :=
  ∀ a z, (∑ b ∈ group j z, weighted ν L S T a b) ≤ (group j z).card * (n*C)

def chooseRight (r : Support ν L C) (j : B → J) (v : B → Bool) (z : J) :=
  r.right (freq (group j z) v)

def chooseLeft (r : Support ν L C) : Forecast := ⟨r.left,r.left⟩

private theorem next (r : Support ν L C) {n : ℕ} (j : B → J)
    (u : A → Bool) (v : B → Bool) (S : Bool → Ledger A B) (T : Bool → Ledger B A)
    (h : ∀ d, bounded ν L C n (extend j v) (S d) (T d)) :
    bounded ν L C (n+1) j (advance u v (fun _ ↦ chooseLeft r) S)
      (advance v u (chooseRight r j v ∘ j) T) := by
  intro a z
  let t := group j z
  let w (b : B) := weighted ν L (S (u a && v b)) (T (u a && v b)) a b
  have hw : (∑ b ∈ t, w b) ≤ ∑ _ ∈ t, (n:ℝ)*C := by
    rw [sum_parts t v w,sum_parts t v (fun _ ↦ (n:ℝ)*C)]
    apply sum_le_sum
    intro e _
    have ht := h (u a && e) a (z,e)
    rw [group_extend] at ht
    rw [sum_const,nsmul_eq_mul]
    refine le_trans (le_of_eq ?_) ht
    exact sum_congr rfl fun b hb ↦ by unfold w; rw [(mem_filter.mp hb).2]
  rw [sum_const,nsmul_eq_mul] at hw
  refine le_trans (b := ∑ b ∈ t, (fee ν L r.left (r.right (freq t v)) (u a) (v b) + w b))
    (le_of_eq ?_) ?_
  · apply sum_congr rfl
    intro b hb
    have he : j b = z := (mem_filter.mp hb).2
    simp only [weighted,advance,fee,w,Function.comp_apply,chooseLeft,chooseRight,he,t,
      Bool.and_comm (v b) (u a)]
    ring
  · rw [sum_add_distrib]
    apply (add_le_add (current r t v (u a)) hw).trans
    unfold t
    push_cast
    exact le_of_eq (by ring)

variable [Fintype A]

theorem prediction (r : Support ν L C) {n : ℕ} {f : A → B → B} {g : A → B → A}
    (talk : Talk n f g) (i : A → I) (j : B → J) :
    ∃ (S : Ledger A B) (T : Ledger B A),
      Describes i g S T ∧ Describes j (fun b a ↦ f a b) T S ∧ positive S ∧ positive T ∧
        bounded ν L C n j S T := by
  induction talk generalizing I J with
  | done f g =>
    refine ⟨blank A B,blank B A,describes_stop i g,describes_stop j f,?_,?_,?_⟩
    all_goals simp [blank,positive,bounded,weighted]
  | send u v f g _ ih =>
    choose S T hs ht h₁ h₂ hb using fun d ↦ ih d (extend i u) (extend j v)
    have hl (a : I) : (chooseLeft r).Kraft := ⟨r.left_ok,r.left_ok⟩
    have hr (b : J) : (chooseRight r j v b).Kraft := r.right_ok _ (freq_nonneg ..) (freq_le ..)
    refine ⟨_,_,?_,?_,?_,?_,next r j u v S T hb⟩
    · exact describes_step_kraft (P := fun _ ↦ chooseLeft r) (Q := chooseRight r j v)
        hl hr u v g S T hs
    · have h := describes_step_kraft (j := i) (P := chooseRight r j v) (Q := fun _ ↦ chooseLeft r)
        hr hl v u (fun d b a ↦ f d a b) T S ht
      simpa only [Bool.and_comm,Function.comp_def] using h
    · exact positive_advance h₁ (fun a ↦ hl (i a)) u v
    · exact positive_advance h₂ (fun b ↦ hr (j b)) v u

end TruthMines.BMC.Corner.Sharp
