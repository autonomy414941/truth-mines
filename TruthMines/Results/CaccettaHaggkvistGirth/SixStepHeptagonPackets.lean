module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepHeptagonExchange

/-!
# Lifting the packed heptagon back to the ambient graph

Only vertices of the neutral layer enjoy the three-neighbor condition and
single-input rule; short paths are constrained everywhere in the graph.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Heptagon

variable {V : Type*} {D : Digraph V} {v : V}

theorem neutral_layer_three (ind : D.independenceAtMostFour) (v : V) :
    (D.induce (D.nonAdjacentPair v)).noIndependentFour := by
  intro a b c d ab ac ad bc bd cd
  have lift {x y : {k // D.nonAdjacentPair v k}} (h : (D.induce (D.nonAdjacentPair v)).nonAdjacentPair x y) :
      D.nonAdjacentPair x.val y.val := ⟨fun eq => h.1 (Subtype.ext eq),h.2⟩
  let W := {x : V // neutralLayer D v a.val x}
  let H := D.induce (neutralLayer D v a.val)
  let bb : W := ⟨b.val,b.property,lift ab⟩
  let cc : W := ⟨c.val,c.property,lift ac⟩
  let dd : W := ⟨d.val,d.property,lift ad⟩
  have lift' (x y : W) (h : D.nonAdjacentPair x.val y.val) : H.nonAdjacentPair x y :=
    ⟨fun eq => h.1 (congrArg Subtype.val eq),h.2⟩
  exact neutralLayer_alpha_two a.property ind bb cc dd (lift' bb cc (lift bc)) (lift' bb dd (lift bd))
    (lift' cc dd (lift cd))

structure LayerFrame (D : Digraph V) [Fintype V] (v : V) where
  F : Frame D Finset.univ
  inside : ∀ i,D.nonAdjacentPair v (F.f i)
  sends : ∀ x,D.nonAdjacentPair v x → F.sends x
  one : ∀ x,D.nonAdjacentPair v x → ∀ i j,D.Adj (F.f i) x → D.Adj (F.f j) x → i=j
  cover : ∀ x,D.nonAdjacentPair v x → (∀ i,x≠F.f i) → ∀ r : Index,∃ t : Fin 3,F.adjacentAt x (r+2*t.val)
  third : ∀ x,D.nonAdjacentPair v x → (∀ i,x≠F.f i) → ∀ a b,∃ j,j≠a ∧ j≠b ∧ F.adjacentAt x j

theorem from_sinkless [Fintype V] (free : ¬ D.HasCycleAtMost 6) (ind : D.independenceAtMostFour)
    (non : ∃ a,D.nonAdjacentPair v a)
    (extend : ∀ a,D.nonAdjacentPair v a → ∃ b,D.nonAdjacentPair v b ∧ D.Adj a b) :
    Nonempty (LayerFrame D v) := by
  classical
  let H := D.induce (D.nonAdjacentPair v)
  let W := {a // D.nonAdjacentPair v a}
  obtain ⟨a,ha⟩ := non
  letI : Nonempty W := ⟨⟨a,ha⟩⟩
  have child (x : W) : ∃ b,H.Adj x b := by
    obtain ⟨b,hb,xb⟩ := extend x.val x.property
    exact ⟨⟨b,hb⟩,xb⟩
  have hf : ¬ H.HasCycleAtMost 6 := fun h => free (hasCycleAtMost_of_induce h)
  have hi := neutral_layer_three ind v
  obtain ⟨T,G,sends,one⟩ := packed_heptagon H hf hi child
  let F : Frame D Finset.univ := ⟨fun i => (G.f i).val,fun _ => Finset.mem_univ _,G.edge⟩
  refine ⟨⟨F,fun i => (G.f i).property,fun x hx => sends ⟨x,hx⟩,fun x hx => one ⟨x,hx⟩,?_,?_⟩⟩
  · intro x hx off r
    exact G.covers_three hf hi (x:=⟨x,hx⟩) (fun i eq => off i (congrArg Subtype.val eq)) r
  · intro x hx off b c
    exact G.third_neighbor hf hi (x:=⟨x,hx⟩) (fun i eq => off i (congrArg Subtype.val eq)) b c

namespace LayerFrame
variable [Fintype V] (G : LayerFrame D v)

theorem packet_outputs (free : ¬ D.HasCycleAtMost 6) {a : V} (ha : D.nonAdjacentPair v a) {i : Index}
    (ia : D.Adj (G.F.f i) a) : a=G.F.f (i+1) ∨
      ((∀ j,a≠G.F.f j) ∧ D.Adj a (G.F.f (i+1)) ∧ D.Adj a (G.F.f (i+2))) := by
  by_cases on : ∃ j,a=G.F.f j
  · obtain ⟨j,eq⟩ := on
    exact Or.inl (eq.trans (congrArg G.F.f ((G.F.arcs free i j).1 (eq ▸ ia))))
  · have off : ∀ j,a≠G.F.f j := fun j eq => on ⟨j,eq⟩
    have outside (k : Index) : ∃ j,j≠k ∧ D.Adj a (G.F.f j) := by
      obtain ⟨j,ji,jk,edge⟩ := G.third a ha off i k
      exact ⟨j,jk,edge.resolve_left (fun ja => ji (G.one a ha j i ja ia))⟩
    obtain ⟨j,n2,aj⟩ := outside (i+2)
    obtain ⟨k,n1,ak⟩ := outside (i+1)
    exact Or.inr ⟨off,(G.F.near_two free ia aj).resolve_right n2 ▸ aj,
      (G.F.near_two free ia ak).resolve_left n1 ▸ ak⟩

theorem unique_output_is_anchor (free : ¬ D.HasCycleAtMost 6) {a : V} (ha : D.nonAdjacentPair v a)
    (q : Index) (only : ∀ j,D.Adj a (G.F.f j) → j=q) : a=G.F.f (q-1) := by
  by_cases on : ∃ j,a=G.F.f j
  · obtain ⟨j,rfl⟩ := on
    have eq := only (j+1) (G.F.edge j)
    simpa [← eq]
  · exfalso
    have off : ∀ j,a≠G.F.f j := fun j eq => on ⟨j,eq⟩
    obtain ⟨r,rq,_,hit⟩ := G.third a ha off q q
    have ra := hit.resolve_right (fun e => rq (only r e))
    rcases G.packet_outputs free ha ra with eq|⟨_,a1,a2⟩
    · exact off _ eq
    · have ne : r+1≠r+2 := (show ∀ r : Index,r+1≠r+2 by decide) r
      exact ne ((only _ a1).trans (only _ a2).symm)

theorem packet_neutral (free : ¬ D.HasCycleAtMost 6) {a : V} (ha : D.nonAdjacentPair v a)
    {i : Index} (ia : D.Adj (G.F.f i) a) (k : Index) (k0 : k≠i) (k1 : k≠i+1) (k2 : k≠i+2) :
    D.nonAdjacentPair (G.F.f k) a := by
  refine ⟨?_,fun ka => k0 (G.one a ha k i ka ia),fun ak => (G.F.near_two free ia ak).elim k1 k2⟩
  intro eq
  exact k1 ((G.F.arcs free _ _).1 (eq.symm ▸ ia))

/-- Every point in one whole neutral-layer packet sends to every point of the
next. The three common independent vertices are the root and two neutral anchors. -/
theorem consecutive_complete (free : ¬ D.HasCycleAtMost 6) (ind : D.independenceAtMostFour)
    {i : Index} {a b : V} (ha : D.nonAdjacentPair v a) (hb : D.nonAdjacentPair v b)
    (ia : D.Adj (G.F.f i) a) (ib : D.Adj (G.F.f (i+1)) b) : D.Adj a b := by
  rcases G.packet_outputs free ha ia with eq|⟨_,one,_⟩
  · exact eq.symm ▸ ib
  · have tab : ∀ i k : Index,k=i+4 ∨ k=i+6 → k≠i ∧ k≠i+1 ∧ k≠i+2 ∧ k≠(i+1) ∧
          k≠(i+1)+1 ∧ k≠(i+1)+2 := by decide
    have apart (k : Index) (choice : k=i+4 ∨ k=i+6) :
        D.nonAdjacentPair (G.F.f k) a ∧ D.nonAdjacentPair (G.F.f k) b := by
      obtain ⟨n0,n1,n2,m0,m1,m2⟩ := tab i k choice
      exact ⟨G.packet_neutral free ha ia k n0 n1 n2,G.packet_neutral free hb ib k m0 m1 m2⟩
    obtain ⟨pa,pb⟩ := apart (i+4) (Or.inl rfl)
    obtain ⟨qa,qb⟩ := apart (i+6) (Or.inr rfl)
    have ns : ∀ i : Index, i+4≠i+6 ∧ i+6≠(i+4)+1 ∧ i+4≠(i+6)+1 := by decide
    obtain ⟨ne,nr,nl⟩ := ns i
    have pq : D.nonAdjacentPair (G.F.f (i+4)) (G.F.f (i+6)) :=
      ⟨(G.F.injective free).ne ne,fun e => nr ((G.F.arcs free _ _).1 e),fun e => nl ((G.F.arcs free _ _).1 e)⟩
    have ab : a≠b := fun e =>
      (show i≠i+1 from (show ∀ i : Index,i≠i+1 by decide) i) (G.one b hb i (i+1) (e ▸ ia) ib)
    have comp := comparable_against_three ind (G.inside (i+4)) ⟨G.inside (i+6),pq⟩ ⟨ha,pa⟩ qa ⟨hb,pb⟩ qb ab
    exact comp.resolve_right (((within.edge one).comp (within.edge ib)).no_back free (by decide))

end LayerFrame
end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Heptagon
