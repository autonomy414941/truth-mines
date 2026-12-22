module

public import TruthMines.ShortLinkReconstruction.EndpointPropagation
public import TruthMines.ShortLinkReconstruction.Parity

/-!
# Integrating mod-two edge weights on a tree
-/

@[expose] public section

open Sym2
open scoped BigOperators

namespace TruthMines.ShortLinkReconstruction

/-- After one edge deletion, every vertex is still reachable from one of its
endpoints. The union of the two reachable classes is closed under all
original graph steps, including the edge that was deleted. -/
private theorem delete_edge_cover {X : Type*} (G : SimpleGraph X) (hG : G.Connected)
    (a b r : X) :
    (G.deleteEdges {s(a, b)}).Reachable a r ∨
      (G.deleteEdges {s(a, b)}).Reachable b r := by
  classical
  let D := G.deleteEdges {s(a, b)}
  let A (z : X) := D.Reachable a z ∨ D.Reachable b z
  have ha : A a := Or.inl SimpleGraph.Reachable.rfl
  have hb : A b := Or.inr SimpleGraph.Reachable.rfl
  have step : ∀ ⦃x y⦄, G.Adj x y → A x = A y := by
    intro x y h
    by_cases he : s(x, y) = s(a, b)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact propext ⟨fun _ => hb, fun _ => ha⟩
      · exact propext ⟨fun _ => ha, fun _ => hb⟩
    · have natStep : D.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨h, by simpa using he⟩
      have hf (h0 : A x) : A y := h0.elim
        (fun h0 => Or.inl (h0.trans natStep.reachable))
        (fun h0 => Or.inr (h0.trans natStep.reachable))
      have hr (h0 : A y) : A x := h0.elim
        (fun h0 => Or.inl (h0.trans natStep.symm.reachable))
        (fun h0 => Or.inr (h0.trans natStep.symm.reachable))
      exact propext ⟨hf, hr⟩
  change A r
  exact (constant_on_connected G hG A step a r) ▸ ha

/-- Sum weights over the edges separating the root from the given vertex. -/
noncomputable def treePotential {X : Type*} [Fintype X] (T : SimpleGraph X)
    (w : Sym2 X → ZMod 2) (r a : X) : ZMod 2 := by
  classical
  exact ∑ e ∈ T.edgeFinset, if (T.deleteEdges {e}).Reachable r a then 0 else w e

/-- The potential changes by the specified weight across each tree edge.
Only that edge separates its own endpoints. -/
theorem treePotential_adj {X : Type*} [Fintype X]
    (T : SimpleGraph X) (hT : T.IsTree) (w : Sym2 X → ZMod 2) (r : X)
    {a b : X} (hab : T.Adj a b) :
    treePotential T w r a + treePotential T w r b = w s(a, b) := by
  classical
  unfold treePotential
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ e ∈ T.edgeFinset, if e = s(a, b) then w e else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : e = s(a, b)
      · subst e
        let D := T.deleteEdges {s(a, b)}
        have sep : ¬ D.Reachable a b := SimpleGraph.isBridge_iff.mp
          (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hab)
        rcases delete_edge_cover T hT.connected a b r with har | hbr
        · have ha : D.Reachable r a := har.symm
          have hb : ¬ D.Reachable r b := fun hb => sep (har.trans hb)
          simp [ha, hb, D]
        · have hb : D.Reachable r b := hbr.symm
          have ha : ¬ D.Reachable r a := fun ha => sep (ha.symm.trans hbr.symm)
          simp [ha, hb, D]
      · let D := T.deleteEdges {e}
        have step : D.Adj a b := SimpleGraph.deleteEdges_adj.mpr
          ⟨hab, by simpa using (Ne.symm h)⟩
        by_cases ha : D.Reachable r a
        · have hb : D.Reachable r b := ha.trans step.reachable
          simp [ha, hb, h, D]
        · have hb : ¬ D.Reachable r b := fun hb => ha (hb.trans step.symm.reachable)
          simp [ha, hb, h, D, ← two_mul, show (2 : ZMod 2) = 0 by decide]
    _ = w s(a, b) := by
      simp [hab]

#print axioms treePotential_adj

end TruthMines.ShortLinkReconstruction
