module

public import TruthMines.RepeatChannel.Information
public import TruthMines.RepeatChannel.Duration

/-!
# Finite experiments, deterministic maps and product sampling
-/

@[expose] public section

namespace TruthMines.MultiTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel

variable {α β γ : Type} {P : Experiment α} {Q : Experiment β} {F : α → Experiment β}

def push (P : Experiment α) (f : α → β) := P.bind (fun a => Experiment.point (f a))

lemma eval_push (P : Experiment α) (f : α → β) (g : β → ℝ) :
    (push P f).E g = P.E (fun a => g (f a)) := rfl

lemma econgr {f g : α → ℝ} (h : ∀ a, 0 < P.mass a → f a = g a) : P.E f = P.E g :=
  le_antisymm (P.mono_mass fun a ha => (h a ha).le) (P.mono_mass fun a ha => (h a ha).ge)

lemma emul_right (P : Experiment α) (f : α → ℝ) (r : ℝ) :
    P.E (fun a => f a * r) = P.E f * r := by
  simp only [mul_comm _ r, P.mul]

lemma eneg (P : Experiment α) (f : α → ℝ) : P.E (fun a => -f a) = -P.E f := by
  simpa only [neg_one_mul] using P.mul (-1) f

lemma switch (P : Experiment α) (Q : Experiment β) (f : α → β → ℝ) :
    P.E (fun a => Q.E (f a)) = Q.E (fun b => P.E (fun a => f a b)) := by
  obtain ⟨s,hs⟩ := P.expand
  simp only [hs,Q.sum,Q.mul]

open scoped Classical in
lemma mass_push (P : Experiment α) (f : α → β) (b : β) :
    (push P f).mass b = P.E (fun a => if b = f a then 1 else 0) := rfl

lemma mass_bind (P : Experiment α) (F : α → Experiment β) (b : β) :
    (P.bind F).mass b = P.E (fun a => (F a).mass b) := rfl

lemma one_term (P : Experiment α) (g : α → ℝ) (h : ∀ a, 0 ≤ g a) (a : α) :
    P.mass a * g a ≤ P.E g := by
  rw [mul_comm, Experiment.mass, ← P.mul]
  apply P.mono
  intro b
  split
  · subst b
    simp
  simpa using h b

lemma push_pos {a : α} (ha : 0 < P.mass a) (f : α → β) :
    0 < (push P f).mass (f a) := by
  rw [mass_push]
  apply lt_of_lt_of_le _ (one_term _ _ (by intro b; split <;> norm_num) a)
  simpa

lemma bind_pos {a : α} {b : β} (ha : 0 < P.mass a) (hb : 0 < (F a).mass b) :
    0 < (P.bind F).mass b :=
  (mul_pos ha hb).trans_le (one_term P _ (fun x => (F x).mass_nonneg b) a)

lemma supported {g : α → ℝ} (h : 0 < P.E g) :
    ∃ a : α, 0 < P.mass a ∧ 0 < g a := by
  by_contra! h'
  have hu := P.mono_mass (f := g) (g := fun _ => 0) h'
  rw [P.const] at hu
  exact h.not_ge hu

lemma from_push {f : α → β} {b : β} (hb : 0 < (push P f).mass b) :
    ∃ a, 0 < P.mass a ∧ f a = b := by
  rw [mass_push] at hb
  obtain ⟨a,ha,he⟩ := supported hb
  split at he
  next h => exact ⟨a,ha,h.symm⟩
  exact False.elim (lt_irrefl _ he)

lemma from_bind {b : β} (hb : 0 < (P.bind F).mass b) :
    ∃ a, 0 < P.mass a ∧ 0 < (F a).mass b :=
  supported (show 0 < P.E (fun a => (F a).mass b) by exact hb)

def joint (P : Experiment α) (Q : Experiment β) :=
  P.bind fun a => push Q (Prod.mk a)

lemma eval_joint (P : Experiment α) (Q : Experiment β) (f : α × β → ℝ) :
    (joint P Q).E f = P.E (fun a => Q.E (fun b => f (a,b))) := rfl

lemma mass_joint (P : Experiment α) (Q : Experiment β) (a : α) (b : β) :
    (joint P Q).mass (a,b) = P.mass a * Q.mass b := by
  classical
  rw [joint,mass_bind,show P.mass a = P.E (fun c => if a = c then 1 else 0) by rfl,
    ← emul_right]
  apply congrArg P.E
  funext x
  rw [mass_push]
  by_cases h : a = x
  · subst x
    simp [Experiment.mass]
  simp [h]

lemma from_joint {a : α} {b : β} (h : 0 < (joint P Q).mass (a,b)) :
    0 < P.mass a ∧ 0 < Q.mass b := by
  rw [mass_joint] at h
  exact ⟨pos_of_mul_pos_left h (Q.mass_nonneg _),pos_of_mul_pos_right h (P.mass_nonneg _)⟩

end

end TruthMines.MultiTrace
