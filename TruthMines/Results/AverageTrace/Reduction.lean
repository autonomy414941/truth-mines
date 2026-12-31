module

public import TruthMines.Results.AverageTrace.Statement
public import TruthMines.Results.AverageTrace.Decode

/-!
# Finite reduction from average reconstruction to ordinary short experiments
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open TruthMines.Core.InformationTheory.UniformAverage (ind ind_nonneg ind_le_one)

/-- Average failure probability for a deterministic estimator, under iid fair
binary inputs and t conditionally independent reads. -/
lemma some_le {α : Type} {P : Experiment α} {f : α → ℝ} {a : ℝ} (h : P.E f ≤ a) :
    ∃ x, 0 < P.mass x ∧ f x ≤ a := by
  by_contra! hf
  let g := fun x => if 0 < P.mass x then f x - a else 1
  have hp : 0 < P.E g := P.pos fun x => by
    unfold g
    split
    next hx => exact sub_pos.mpr (hf x hx)
    norm_num
  have he : P.E g = P.E fun x => f x - a := econgr fun x hx => by simp [g,hx]
  rw [he,P.sub,P.const] at hp
  linarith

namespace Scale

variable {p : Parameter} (s : Scale p)

def error (n t : ℕ) :=
  ((↑(2*s.D+n:ℕ):ℝ)+1) * (s.b.missBound s.k (2*s.D+n) / s.eta) + s.testError n t

lemma risk_le (h : ¬ s.exceptional) (n t : ℕ) :
    ∃ decode : List Bits → Bits, risk p n t decode ≤ s.error n t := by
  have hh := s.b.atypical s.eta_pos s.hk (2*s.D+n)
  rw [prob,Marker.source_split] at hh
  obtain ⟨v,hv,he⟩ := some_le hh
  refine ⟨s.decoder v n t,?_⟩
  calc
    _ ≤ (source n).E (fun x => ind (¬ s.b.good s.k s.eta (v ++ x)) + s.testError n t) := by
      apply Experiment.mono_mass
      intro x hx
      by_cases hg : s.b.good s.k s.eta (v ++ x)
      · exact (s.test_error v (source_len hv) h (source_len hx) hg t).trans
          (le_add_of_nonneg_left (ind_nonneg _))
      rw [ind,ite_eq_left hg]
      exact (prob_le _ _).trans (le_add_of_nonneg_right (by unfold testError; positivity))
    _ ≤ _ := by
      rw [Experiment.add,Experiment.point_const]
      exact add_le_add_left he _

/-- No assumption about an oracle, a shift distribution supplied to the
decoder, or a computationally efficient algorithm. -/
theorem finite_reduction (n t : ℕ) :
    s.exceptional ∨ ∃ decode : List Bits → Bits, risk p n t decode ≤ s.error n t := by
  by_cases h : s.exceptional
  · exact .inl h
  exact .inr (s.risk_le h n t)

end Scale

end

end TruthMines.Results.AverageTrace
