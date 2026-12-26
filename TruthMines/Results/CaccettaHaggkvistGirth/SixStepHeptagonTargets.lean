module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepHeptagonLayers

/-!
# Deriving the heptagon mask constraints from the actual first two layers
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Heptagon.LayerFrame

variable {V : Type*} [Fintype V] {D : Digraph V} {v : V} (G : LayerFrame D v)

private theorem anchor_child_not_origin (free : ¬ D.HasCycleAtMost 6) {s : V} (vs : D.Adj v s)
    {k : Index} (sk : D.Adj s (G.F.f k)) : ¬ G.origin k := by
  rintro ⟨h,kh,hv⟩
  exact (((within.edge vs).comp (within.edge sk)).comp (within.edge kh)).no_back free (by decide) hv

def hitsTriples : Prop := ∀ r : Index,∃ j : Fin 3,G.target (r+2*j.val)

/-- Each target either has no preceding origin, clusters with a neighboring
target, or comes from a pure sender that meets every stable triple. -/
theorem target_reason (free : ¬ D.HasCycleAtMost 6) {t : Index} (hit : G.target t) :
    ¬ G.origin (t-1) ∨ G.target (t-1) ∨ G.target (t+1) ∨ G.hitsTriples := by
  obtain ⟨s,a,vs,sa,ha,at'⟩ := hit
  have target {k : Index} (ak : D.Adj a (G.F.f k)) : G.target k := ⟨s,a,vs,sa,ha,ak⟩
  by_cases on : ∃ k,a=G.F.f k
  · obtain ⟨k,rfl⟩ := on
    have eq := (G.F.arcs free _ _).1 at'
    left
    simpa [eq] using G.anchor_child_not_origin free vs sa
  · have off (k : Index) : a≠G.F.f k := fun eq => on ⟨k,eq⟩
    by_cases marked : ∃ i,D.Adj (G.F.f i) a
    · obtain ⟨i,ia⟩ := marked
      rcases G.packet_outputs free ha ia with eq|⟨_,one,two⟩
      · exact (off _ eq).elim
      · rcases G.F.near_two free ia at' with rfl|rfl
        · exact Or.inr (Or.inr (Or.inl (by simpa only [show i+1+1=i+2 by ring] using target two)))
        · exact Or.inr (Or.inl (by simpa only [show i+2-1=i+1 by ring] using target one))
    · refine Or.inr (Or.inr (Or.inr ?_))
      intro r
      obtain ⟨t,edge⟩ := G.cover a ha off r
      exact ⟨t,target (edge.resolve_left (fun h => marked ⟨_,h⟩))⟩

def admissibleOrigin (i : Index) : Prop :=
  (G.target (i+2) ∧ ¬ G.origin (i+1)) ∨ (G.target (i+3) ∧ ¬ G.origin (i+2)) ∨
  (G.target (i+1) ∧ G.target (i+2)) ∨ (G.target (i+2) ∧ G.target (i+3))

/-- Every anchor with a first-layer child is a permissible origin. This uses
the actual off-cycle classifications, not an assumed mask admissibility. -/
theorem first_origin (free : ¬ D.HasCycleAtMost 6) (anti : RowAntichain D)
    {s : V} {i : Index} (is' : D.Adj (G.F.f i) s) (vs : D.Adj v s) : G.admissibleOrigin i := by
  obtain ⟨a,sa,ha⟩ := first_child free anti vs
  have target {k : Index} (ak : D.Adj a (G.F.f k)) : G.target k := ⟨s,a,vs,sa,ha,ak⟩
  have near {k : Index} (ak : D.Adj a (G.F.f k)) : k=i+1 ∨ k=i+2 ∨ k=i+3 :=
    G.F.near_three free is' sa ak
  by_cases on : ∃ k,a=G.F.f k
  · obtain ⟨k,rfl⟩ := on
    have next := target (G.F.edge k)
    have no := G.anchor_child_not_origin free vs sa
    rcases G.F.near_two free is' sa with rfl|rfl
    · exact Or.inl ⟨by simpa only [show i+1+1=i+2 by ring] using next,no⟩
    · exact Or.inr (Or.inl ⟨by simpa only [show i+2+1=i+3 by ring] using next,no⟩)
  · have off (k : Index) : a≠G.F.f k := fun eq => on ⟨k,eq⟩
    by_cases marked : ∃ k,D.Adj (G.F.f k) a
    · obtain ⟨k,ka⟩ := marked
      rcases G.packet_outputs free ha ka with eq|⟨_,one,two⟩
      · exact (off _ eq).elim
      · have tab : ∀ i k : Index,
            (k+1=i+1 ∨ k+1=i+2 ∨ k+1=i+3) → (k+2=i+1 ∨ k+2=i+2 ∨ k+2=i+3) → k=i ∨ k=i+1 := by decide
        rcases tab i k (near one) (near two) with rfl|rfl
        · exact Or.inr (Or.inr (Or.inl ⟨target one,target two⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by simpa only [show i+1+1=i+2 by ring] using target one,
          by simpa only [show i+1+2=i+3 by ring] using target two⟩))
    · have outside (b c : Index) : ∃ k,k≠b ∧ k≠c ∧ D.Adj a (G.F.f k) := by
        obtain ⟨k,kb,kc,e⟩ := G.third a ha off b c
        exact ⟨k,kb,kc,e.resolve_left (fun h => marked ⟨k,h⟩)⟩
      obtain ⟨k,k2,k3,ak⟩ := outside (i+2) (i+3)
      obtain ⟨j,j1,j3,aj⟩ := outside (i+1) (i+3)
      have k1 := (near ak).resolve_right (fun h => h.elim k2 k3)
      have j2 := ((near aj).resolve_left j1).resolve_right j3
      exact Or.inr (Or.inr (Or.inl ⟨k1 ▸ target ak,j2 ▸ target aj⟩))

/-- A clean index has its whole ordinary out-neighborhood inside the neutral layer. -/
theorem full_row (free : ¬ D.HasCycleAtMost 6) (anti : RowAntichain D) {i : Index}
    (noI : ¬ G.origin i) (noS : ¬ G.admissibleOrigin i) {a : V} (ia : D.Adj (G.F.f i) a) :
    D.nonAdjacentPair v a :=
  ⟨fun eq => (G.inside i).2.2 (eq.symm ▸ ia),
    fun va => noS (G.first_origin free anti ia va),fun av => noI ⟨a,ia,av⟩⟩

end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Heptagon.LayerFrame
