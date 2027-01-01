module

public import TruthMines.Core.InformationTheory.FiniteExperiment.Basic
public import TruthMines.Core.InformationTheory.FiniteEntropy

/-!
# Finite experiments and independent samples

Pushforwards, independent products, finite-type laws and independent
list samples, with their evaluation and positive-support identities.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.InformationTheory.FiniteExperiment

open Finset Real

section
variable {α β : Type}

def push (P : Experiment α) (f : α → β) := P.bind (fun a => Experiment.point (f a))

def joint (P : Experiment α) (Q : Experiment β) :=
  P.bind fun a => push Q (Prod.mk a)

def law [Fintype α] (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) :
    Experiment α where
  E f := ∑ a, p a * f a
  const c := (show TruthMines.Core.InformationTheory.Law α from ⟨p,hp,hs⟩).const c
  mono h := (show TruthMines.Core.InformationTheory.Law α from ⟨p,hp,hs⟩).mono
    (fun a _ => h a)
  add f g := (show TruthMines.Core.InformationTheory.Law α from ⟨p,hp,hs⟩).add f g
  mul c f := (show TruthMines.Core.InformationTheory.Law α from ⟨p,hp,hs⟩).mul c f
  finite := ⟨univ, fun f g h => by rw [funext fun a => h a (mem_univ _)]⟩


def fair (α : Type) [Fintype α] (h : 0 < Fintype.card α) : Experiment α :=
  law (fun _ => (Fintype.card α : ℝ)⁻¹) (by intro; positivity)
    (by rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)])

def sample (P : Experiment α) : ℕ → Experiment (List α)
  | 0 => .point []
  | n+1 => P.bind fun a => push (sample P n) (List.cons a)
end

section
variable {α β γ : Type} {P : Experiment α} {Q : Experiment β} {F : α → Experiment β}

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

section
variable {α β : Type} {n : ℕ}

@[simp] lemma law_mass [Fintype α] {p : α → ℝ} {hp : ∀ a, 0 ≤ p a}
    {hs : ∑ a, p a = 1} (a : α) : (law p hp hs).mass a = p a := by
  classical
  unfold Experiment.mass
  change (∑ b, p b * (if a = b then (1:ℝ) else 0)) = _
  simp [mul_ite]

lemma fair_mass [Fintype α] {h : 0 < Fintype.card α} (a : α) :
    (fair α h).mass a = (Fintype.card α : ℝ)⁻¹ := law_mass a

@[simp] lemma sample_nil (P : Experiment α) (f : List α → ℝ) : (sample P 0).E f = f [] := rfl

lemma sample_succ (P : Experiment α) (n : ℕ) (f : List α → ℝ) :
    (sample P (n+1)).E f = P.E (fun a => (sample P n).E (fun x => f (a::x))) := rfl

lemma sample_len {P : Experiment α} {x : List α} (h : 0 < (sample P n).mass x) :
    x.length = n := by
  induction n generalizing x with
  | zero =>
    cases x with
    | nil => rfl
    | cons a x => simp [sample, Experiment.mass] at h
  | succ n ih =>
    rw [sample] at h
    obtain ⟨a,_,he⟩ := from_bind h
    obtain ⟨y,hy,rfl⟩ := from_push he
    rw [List.length_cons,ih hy]

lemma sample_mass (P : Experiment α) (n : ℕ) (a : α) (x : List α) :
    (sample P (n+1)).mass (a::x) = P.mass a * (sample P n).mass x := by
  classical
  rw [sample, mass_bind, show P.mass a = P.E (fun b => if a = b then 1 else 0) by rfl,
    ← emul_right]
  apply congrArg P.E
  funext b
  rw [mass_push]
  by_cases h : a = b
  · subst b
    simp [Experiment.mass]
    congr 1
    funext y
    by_cases he : x = y <;> simp [he]
  simp [h]

lemma sample_split (P : Experiment α) (m n : ℕ) (f : List α → ℝ) :
    (sample P (m+n)).E f =
      (sample P m).E (fun x => (sample P n).E fun y => f (x ++ y)) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add,sample_succ,sample_succ]
    simp_rw [ih, List.cons_append]
end

end TruthMines.Core.InformationTheory.FiniteExperiment
