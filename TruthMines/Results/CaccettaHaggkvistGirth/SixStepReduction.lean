module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepNineGraph
public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepMixedRows

/-!
# An ordinary counterexample has a nonempty sinkless neutral layer

Neither a pure orbit nor a mixed sink remains as an alternative. The layer
returned below really is nonempty; the universal positive outdegree statement
is not satisfied by an empty layer.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep

variable {V : Type*} {D : Digraph V}

theorem neutral_nonempty (free : ¬ D.HasCycleAtMost 6) (anti : RowAntichain D)
    (v : V) (child : ∃ s,D.Adj v s) : ∃ a,D.nonAdjacentPair v a := by
  obtain ⟨s,vs⟩ := child
  have sa : ∃ a,D.Adj s a ∧ ¬ D.Adj v a := by
    by_contra! h
    have eq := anti s v h
    exact D.loopless v (eq ▸ vs)
  obtain ⟨a,sa,nva⟩ := sa
  exact ⟨a,fun eq => (within.edge vs).no_back free (by decide) (eq.symm ▸ sa),nva,
    ((within.edge vs).comp (within.edge sa)).no_back free (by decide)⟩

/-- From an arbitrary ordinary counterexample, not an assumed weighted model,
extract a nonempty sinkless neutral layer of a positively regular induced
counterexample, still with independence at most four and girth at least seven. -/
theorem ordinary_counterexample_has_sinkless [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj] {d : ℕ} (md : D.HasMinOutDegree d)
    (count : Fintype.card V≤6*d) (free : ¬ D.HasCycleAtMost 6) (ind : D.independenceAtMostFour) :
    ∃ S : Finset V, S.Nonempty ∧ Normalization.regularInducedWitness D S ∧
      let G := D.induce fun x => x∈S
      ¬ G.HasCycleAtMost 6 ∧ G.independenceAtMostFour ∧
        ∃ v, (∃ a,G.nonAdjacentPair v a) ∧
          ∀ a,G.nonAdjacentPair v a → ∃ b,G.nonAdjacentPair v b ∧ G.Adj a b := by
  classical
  obtain ⟨S,hS,reg,remaining⟩ := ordinary_counterexample_sinkless_or_mixed D md count free ind
  let G := D.induce fun x => x∈S
  letI : DecidableRel G.Adj := Normalization.inducedDecision D S
  have gf : ¬ G.HasCycleAtMost 6 := fun h => free (hasCycleAtMost_of_induce h)
  have gi := Normalization.alpha_four_induce ind S
  refine ⟨S,hS,reg,gf,gi,?_⟩
  obtain ⟨w,δ,dpos,pos,total,row,inj⟩ : Normalization.RegularWitness G := reg
  have anti := rowAntichain_of_weighted w pos row inj
  have child (v : S) : ∃ y,G.Adj v y := by
    by_contra! no
    have empty : G.outNeighbors v=∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (fun y hy => no y (mem_outNeighbors.mp hy))
    have z := row v
    rw [empty,Finset.sum_empty] at z
    omega
  rcases remaining with ⟨v,none⟩|⟨v,z,mixed⟩
  · refine ⟨v,neutral_nonempty gf anti v (child v),?_⟩
    intro a ha
    by_contra! no
    exact none ⟨a,ha,no⟩
  · exact (no_mixed_pair mixed gf anti gi w pos (fun x => (row x).ge) total).elim

end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep
