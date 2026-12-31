module

public import TruthMines.Results.MultiTrace.Statement
public import TruthMines.Core.InformationTheory.FiniteExperiment.Sampling
public import TruthMines.Core.InformationTheory.FiniteEntropy

/-!
# Entropy of finitely supported experiments

Entropy, pushforward and code inequalities for arbitrary finite supports.
The Gibbs inequality is the native finite Law theorem restricted to the
actual support. Independent list sampling preserves the original entropy law.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.MultiTrace

open Finset Real TruthMines.Core.InformationTheory.FiniteExperiment

section
variable {α β : Type} {P Q : Experiment α}

lemma entropy_nn (P : Experiment α) : 0 ≤ entropy P :=
  P.nonneg fun a => neg_nonneg.mpr (log_nonpos (P.mass_nonneg a) (P.mass_le_one a))

lemma entropy_formula {P Q : Experiment α}
    (h : ∀ f : α → ℝ, P.E f = Q.E f) : entropy P = entropy Q := by
  have he (a : α) : P.mass a = Q.mass a := h _
  simp only [entropy,he,h]

lemma entropy_joint (P : Experiment α) (Q : Experiment β) :
    entropy (joint P Q) = entropy P + entropy Q := by
  unfold entropy
  rw [eval_joint]
  calc
    _ = P.E (fun a => Q.E fun b => -log (P.mass a) + -log (Q.mass b)) := by
      apply econgr
      intro a ha
      apply econgr
      intro b hb
      rw [mass_joint, log_mul ha.ne' hb.ne', neg_add]
    _ = _ := by simp only [Experiment.add, Experiment.point_const]

lemma entropy_push (P : Experiment α) (f : α → β) : entropy (push P f) ≤ entropy P := by
  classical
  unfold entropy
  rw [eval_push]
  apply P.mono_mass
  intro a ha
  apply neg_le_neg
  apply log_le_log ha
  rw [mass_push]
  exact (by simp : P.mass a ≤ P.mass a * (if f a = f a then (1:ℝ) else 0)).trans
    (one_term P (fun b => if f a = f b then 1 else 0) (fun b => by split <;> norm_num) a)

lemma weight_code {w : α → ℝ} (hw0 : ∀ a, 0 ≤ w a) (h : ∀ a, 0 < P.mass a → 0 < w a)
    (hw : ∀ s : Finset α, ∑ a ∈ s, w a ≤ 1) :
    entropy P ≤ P.E (fun a => -log (w a)) := by
  classical
  obtain ⟨s,hs⟩ := P.expand
  have ht : ∑ a ∈ s, P.mass a = 1 := by
    simpa only [Experiment.point_const,mul_one] using (hs (fun _ => 1)).symm
  let Q : TruthMines.Core.InformationTheory.Law ↥s :=
    ⟨fun a => P.mass a, fun a => P.mass_nonneg a, by simpa [Finset.sum_attach] using ht⟩
  have he := Q.gibbs (fun a => w a) (fun a => hw0 a)
    (by simpa [Finset.sum_attach] using hw s) (fun a ha => h a ha)
  rw [entropy,hs,hs]
  change (∑ a ∈ s.attach, P.mass a.val * -log (P.mass a.val)) ≤
    ∑ a ∈ s.attach, P.mass a.val * -log (w a.val) at he
  rw [Finset.sum_attach s (fun a => P.mass a * -log (P.mass a)),
    Finset.sum_attach s (fun a => P.mass a * -log (w a))] at he
  exact he


lemma sum_partial (P : Experiment α) (s : Finset α) (f : α → ℝ) (h : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s, P.mass a * f a ≤ P.E f := by
  classical
  obtain ⟨t,ht⟩ := P.expand
  rw [P.expand_on ht (show t ⊆ t ∪ s from subset_union_left)]
  exact sum_le_sum_of_subset_of_nonneg subset_union_right
    (fun a _ _ => mul_nonneg (P.mass_nonneg a) (h a))

lemma weighted_entropy {Z : ℝ} (hz : 0 < Z) (f : α → ℝ)
    (hp : ∀ a, 0 < P.mass a → 0 < Q.mass a)
    (h : Q.E (fun a => exp (f a)) ≤ Z) :
    entropy P + P.E f ≤ P.E (fun a => -log (Q.mass a)) + log Z := by
  let w (a : α) := Z⁻¹ * (Q.mass a * exp (f a))
  have he : entropy P ≤ P.E (fun a => -log (w a)) := by
    refine weight_code (w := w) (fun a => ?_) (fun a ha => ?_) (fun s => ?_)
    · exact mul_nonneg (by positivity) (mul_nonneg (Q.mass_nonneg _) (exp_pos _).le)
    · exact mul_pos (inv_pos.mpr hz) (mul_pos (hp a ha) (exp_pos _))
    unfold w
    rw [← mul_sum, inv_mul_eq_div, div_le_iff₀ hz,one_mul]
    exact (sum_partial Q s _ (fun _ => (exp_pos _).le)).trans h
  have ht : P.E (fun a => -log (w a)) =
      P.E (fun a => -log (Q.mass a) + log Z - f a) := by
    apply econgr
    intro a ha
    unfold w
    have hu := hp a ha
    rw [log_mul (inv_pos.mpr hz).ne' (mul_pos hu (exp_pos _)).ne',
      log_inv, log_mul hu.ne' (exp_pos _).ne', log_exp]
    ring
  rw [ht, P.sub, P.add, P.const] at he
  linarith only [he]

lemma cross_entropy (h : ∀ a, 0 < P.mass a → 0 < Q.mass a) :
    entropy P ≤ P.E (fun a => -log (Q.mass a)) := by
  simpa using weighted_entropy (P := P) zero_lt_one (fun _ => 0) h (by simp)

/-- The receiver can use a randomized guess of the omitted information. -/
lemma entropy_guess (P : Experiment α) (f : α → β) (G : β → Experiment α)
    (h : ∀ a, 0 < P.mass a → 0 < (G (f a)).mass a) :
    entropy P ≤ entropy (push P f) + P.E (fun a => -log ((G (f a)).mass a)) := by
  let T := push P f
  have hm (a : α) : T.mass (f a) * (G (f a)).mass a ≤ (T.bind G).mass a :=
    one_term T (fun b => (G b).mass a) (fun _ => Experiment.mass_nonneg _ _) _
  have hp (a : α) (ha : 0 < P.mass a) :
      0 < T.mass (f a) * (G (f a)).mass a := mul_pos (push_pos ha f) (h a ha)
  apply (cross_entropy (P := P) (Q := T.bind G)
    (fun a ha => (hp a ha).trans_le (hm a))).trans
  unfold entropy
  rw [eval_push, ← P.add]
  apply P.mono_mass
  intro a ha
  apply (neg_le_neg (log_le_log (hp a ha) (hm a))).trans
  rw [log_mul (push_pos ha f).ne' (h a ha).ne', neg_add]
end

section
variable {α : Type}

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
end

end TruthMines.Results.MultiTrace
