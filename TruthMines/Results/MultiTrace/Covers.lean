module

public import TruthMines.Results.MultiTrace.Statement
public import TruthMines.Core.InformationTheory.FiniteExperiment.Sampling

/-!
# Logarithmic cost of probabilistic guesses
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

variable {α β : Type} {P Q : Experiment α} {x : α} {c d : ℝ}

/-- Guessing x succeeds with probability at least exp(−c). -/
def Covers (P : Experiment α) (x : α) (c : ℝ) := exp (-c) ≤ P.mass x

lemma Covers.pos (h : Covers P x c) : 0 < P.mass x := (exp_pos _).trans_le h

lemma Covers.cost (h : Covers P x c) : -log (P.mass x) ≤ c := by
  have hh := log_le_log (exp_pos _) h
  rw [log_exp] at hh
  linarith

lemma Covers.relax (h : Covers P x c) (hcd : c ≤ d) : Covers P x d :=
  (exp_le_exp.mpr (neg_le_neg hcd)).trans h

lemma covers_point (x : α) : Covers (.point x) x 0 := by
  simp [Covers,Experiment.mass]

lemma Covers.bind {F : α → Experiment β} {y : β}
    (h : Covers P x c) (k : Covers (F x) y d) : Covers (P.bind F) y (c+d) := by
  rw [Covers,neg_add,exp_add,mass_bind]
  exact (mul_le_mul h k (exp_pos _).le (P.mass_nonneg _)).trans
    (one_term P _ (fun a => (F a).mass_nonneg _) x)

lemma Covers.map (f : α → β) (h : Covers P x c) : Covers (push P f) (f x) c := by
  simpa only [add_zero,push] using Covers.bind (F := fun a => Experiment.point (f a))
    h (covers_point (f x))

/-- Give one guess odds q to 1 against a general fallback. -/
def odds (q : ℕ) (P Q : Experiment α) : Experiment α :=
  .blend ((q:ℝ)+1)⁻¹ (by positivity)
    ((inv_le_one₀ (by positivity)).mpr (by simp)) P Q

lemma odds_mass (q : ℕ) (P Q : Experiment α) (x : α) :
    (odds q P Q).mass x = (q / ((q:ℝ)+1)) * P.mass x + ((q:ℝ)+1)⁻¹ * Q.mass x := by
  have he : 1 - ((q:ℝ)+1)⁻¹ = q / ((q:ℝ)+1) := by field_simp; ring
  rw [← he]
  rfl

lemma Covers.primary {q : ℕ} (hq : 0 < q) (Q : Experiment α) (h : Covers P x c) :
    Covers (odds q P Q) x (1/(q:ℝ)+c) := by
  rw [Covers,odds_mass,neg_add,exp_add,exp_neg]
  have he : (exp (1/(q:ℝ)))⁻¹ ≤ q / ((q:ℝ)+1) := by
    apply (inv_anti₀ (by positivity) (add_one_le_exp (1/(q:ℝ)))).trans
    exact le_of_eq (by field_simp; ring)
  exact (mul_le_mul he h (exp_pos _).le (by positivity)).trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (Q.mass_nonneg _)))

lemma Covers.fallback (q : ℕ) (P : Experiment α) (h : Covers Q x c) :
    Covers (odds q P Q) x (log ((q:ℝ)+1)+c) := by
  rw [Covers,odds_mass,neg_add,exp_add,exp_neg,exp_log (by positivity)]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
    (le_add_of_nonneg_left (mul_nonneg (by positivity) (P.mass_nonneg _)))

end

end TruthMines.Results.MultiTrace
