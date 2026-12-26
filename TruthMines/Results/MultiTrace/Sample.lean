module

public import TruthMines.Results.MultiTrace.Entropy

/-!
# Independent columns and independent blocks
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel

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

lemma sample_entropy (P : Experiment α) (n : ℕ) :
    entropy (sample P n) = n * entropy P := by
  induction n with
  | zero => simp [sample,entropy, Experiment.mass]
  | succ n ih =>
    have ht : entropy (sample P (n+1)) = entropy P + entropy (sample P n) := by
      unfold entropy
      rw [sample_succ]
      calc
        _ = P.E (fun a => (sample P n).E
            (fun x => -log (P.mass a) + -log ((sample P n).mass x))) := by
          apply econgr
          intro a ha
          apply econgr
          intro x hx
          rw [sample_mass, log_mul ha.ne' hx.ne', neg_add]
        _ = _ := by simp only [Experiment.add,Experiment.point_const]
    rw [ht, ih, Nat.cast_add, Nat.cast_one, add_mul,one_mul,add_comm]

lemma sample_split (P : Experiment α) (m n : ℕ) (f : List α → ℝ) :
    (sample P (m+n)).E f =
      (sample P m).E (fun x => (sample P n).E fun y => f (x ++ y)) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add,sample_succ,sample_succ]
    simp_rw [ih, List.cons_append]

end

end TruthMines.Results.MultiTrace
