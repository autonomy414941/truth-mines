module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepHeptagonClean
public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepTransitivePackets

/-!
# Six-step Caccetta–Häggkvist at independence at most four

There are no auxiliary hypotheses on the graph. An ordinary counterexample
would induce a weighted regular one with a nonempty sinkless neutral layer.
A packed heptagon in that layer forces three consecutive full rows, which
reduce to the verified four-step theorem at independence at most three.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Heptagon.LayerFrame

variable {V : Type} [Fintype V] [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj] {v : V}

/-- The three graph-derived clean positions really give the whole ordinary
rows required by the compression theorem. -/
theorem impossible (G : LayerFrame D v) (free : ¬ D.HasCycleAtMost 6) (ind : D.independenceAtMostFour)
    (w : V → ℕ) (pos : ∀ x,0<w x) {d : ℕ} (hd : 0<d) (row : ∀ x,∑ y∈D.outNeighbors x,w y=d)
    (total : ∑ x,w x≤6*d) (inj : Function.Injective D.outNeighbors) : False := by
  have anti := rowAntichain_of_weighted w pos row inj
  have child : ∃ s,D.Adj v s := by
    by_contra! no
    have empty : D.outNeighbors v=∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (fun s hs => no s (mem_outNeighbors.mp hs))
    have z := row v
    rw [empty,Finset.sum_empty] at z
    omega
  obtain ⟨i,clean0,clean1,clean2⟩ := G.clean_three free anti w pos row total child
  have link := G.F.edge (i+1)
  have step2 : i+1+1=i+2 := by ring
  rw [step2] at link
  have diff : i≠i+2 := (show ∀ i : Index,i≠i+2 by decide) i
  apply no_three_consecutive_full_rows free ind w pos hd row total inj (G.F.edge i) link ((G.F.injective free).ne diff)
  · intro p xp y uy
    have h := mem_outNeighbors.mp uy
    exact mem_outNeighbors.mpr (G.consecutive_complete free ind
      (G.full_row free anti clean0.1 clean0.2 xp) (G.full_row free anti clean1.1 clean1.2 h) xp h)
  · intro p up y by'
    have h := mem_outNeighbors.mp by'
    have edge : D.Adj (G.F.f (i+1+1)) y := step2.symm ▸ h
    exact mem_outNeighbors.mpr (G.consecutive_complete free ind
      (G.full_row free anti clean1.1 clean1.2 up) (G.full_row free anti clean2.1 clean2.2 h) up edge)

end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Heptagon.LayerFrame
namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph

/-- Every finite nonempty digraph with independence at most four, minimum
outdegree d>0 and girth at least seven has at least 6d+1 vertices. -/
theorem sixStepIndependenceFour_verified : SixStepIndependenceFour := by
  intro V _ _ _ D _ d _ free ind md
  by_contra! count
  obtain ⟨S,_,reg,gf,gi,v,non,extend⟩ :=
    SixStep.ordinary_counterexample_has_sinkless D md count free ind
  let G := D.induce fun x => x∈S
  letI : DecidableRel G.Adj := SixStep.Normalization.inducedDecision D S
  obtain ⟨w,δ,dp,pos,total,rows,inj⟩ : SixStep.Normalization.RegularWitness G := reg
  obtain ⟨F⟩ := SixStep.Heptagon.from_sinkless gf gi non extend
  exact F.impossible gf gi w pos dp rows total inj

end TruthMines.Results.CaccettaHaggkvistGirth.Digraph
