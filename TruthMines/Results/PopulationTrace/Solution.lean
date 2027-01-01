module

public import TruthMines.Results.PopulationTrace.Statement
import TruthMines.Results.PopulationTrace.Samples

/-!
# Proofs for sparse population recovery from deletion traces
-/

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace TruthMines.Core.InformationTheory.DeletionChannel.Words

namespace TruthMines.Results.PopulationTrace

open Finset Real Filter AverageTrace CircularTrace
open scoped ComplexConjugate

/-- Uniform recovery of sparse populations using joint probabilities involving only
the output length and O(ℓ log³ n) bits. Even a dense distribution consistent with
the same approximate measurements must be close in total variation. -/
public theorem population_recovery : Claim.population_recovery := by
  intro p
  filter_upwards [horizon_eventually p] with n hn
  obtain ⟨R,hr⟩ := hn
  intro l hl ε hε hε'
  have h : Plan p n R (l+l) (log n) := ⟨hr,by omega⟩
  let k := R*(l+l)
  let δ := ε*exp (-(20*expense (l+l) (log n)))
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδ' : δ ≤ 2 := by
    have hh := Budget.scale_le h
    exact (mul_le_of_le_one_right hε.le (exp_le_one_iff.mpr (by linarith [h.pos]))).trans
      (by linarith)
  obtain ⟨m,hm,hm',ht⟩ := sample_budget h hε hε'
  obtain ⟨D,hd⟩ := consistent_exists p δ n k
  refine ⟨m,k,δ,D,hm,?_,?_,?_,hd,fun P hp => ?_⟩
  · convert hm' using 1
    unfold expense
    push_cast
    ring_nf
  · convert Budget.degree h using 1
    push_cast
    ring_nf
  · unfold δ expense
    push_cast
    ring_nf
  have hh (A : Table n k) (Q : Population n) (hf : Fits p P k δ A) (hg : Fits p Q k δ A) :
      tv P Q ≤ ε := (fits_close h hp le_rfl hδ hf hg).trans (Budget.accuracy h hε.le)
  refine ⟨hh,(prob_mono ?_).trans ((table_tail p P k hm hδ hδ').trans ht)⟩
  intro u _ hu hf
  exact hu.not_ge (hh _ _ hf (hd _ ⟨P,hf⟩))

end TruthMines.Results.PopulationTrace
