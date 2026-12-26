module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepHeptagonPackets

/-!
# First-layer capacities and the two marked origin rows
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Heptagon

variable {V : Type*} {D : Digraph V} {v : V}

theorem first_child (free : ¬ D.HasCycleAtMost 6) (anti : RowAntichain D) {s : V} (vs : D.Adj v s) :
    ∃ a,D.Adj s a ∧ D.nonAdjacentPair v a := by
  have dif : ∃ a,D.Adj s a ∧ ¬ D.Adj v a := by
    by_contra! all
    exact D.loopless v (anti s v all ▸ vs)
  obtain ⟨a,sa,nva⟩ := dif
  exact ⟨a,sa,fun eq => (within.edge vs).no_back free (by decide) (eq.symm ▸ sa),
    nva,((within.edge vs).comp (within.edge sa)).no_back free (by decide)⟩

namespace LayerFrame
variable [Fintype V] (G : LayerFrame D v)

def origin (i : Index) : Prop := ∃ h,D.Adj (G.F.f i) h ∧ D.Adj h v
def target (i : Index) : Prop := ∃ s a,D.Adj v s ∧ D.Adj s a ∧ D.nonAdjacentPair v a ∧ D.Adj a (G.F.f i)

theorem target_nonempty (free : ¬ D.HasCycleAtMost 6) (anti : RowAntichain D) (child : ∃ s,D.Adj v s) :
    ∃ i,G.target i := by
  obtain ⟨s,vs⟩ := child
  obtain ⟨a,sa,ha⟩ := first_child free anti vs
  obtain ⟨i,ai⟩ := G.sends a ha
  exact ⟨i,s,a,vs,sa,ha,ai⟩

theorem first_capacity [DecidableRel D.Adj] (free : ¬ D.HasCycleAtMost 6) (anti : RowAntichain D)
    {s : V} (vs : D.Adj v s) : (G.F.inputs s).card≤2 := by
  classical
  obtain ⟨a,sa,ha⟩ := first_child free anti vs
  obtain ⟨t,at'⟩ := G.sends a ha
  have near {i : Index} (is' : D.Adj (G.F.f i) s) : i=t-3 ∨ i=t-2 ∨ i=t-1 := by
    have tab : ∀ i t : Index,t=i+1 ∨ t=i+2 ∨ t=i+3 → i=t-3 ∨ i=t-2 ∨ i=t-1 := by decide
    exact tab _ _ (G.F.near_three free is' sa at')
  have notBoth (lo : D.Adj (G.F.f (t-3)) s) (hi : D.Adj (G.F.f (t-1)) s) : False := by
    have only (q : Index) (aq : D.Adj a (G.F.f q)) : q=t := by
      have tab : ∀ t q : Index,(q=(t-3)+1 ∨ q=(t-3)+2 ∨ q=(t-3)+3) →
          (q=(t-1)+1 ∨ q=(t-1)+2 ∨ q=(t-1)+3) → q=t := by decide
      exact tab _ _ (G.F.near_three free lo sa aq) (G.F.near_three free hi sa aq)
    have eq := G.unique_output_is_anchor free ha t only
    exact (within.edge hi).no_back free (by decide) (eq ▸ sa)
  by_cases lo : D.Adj (G.F.f (t-3)) s
  · have sub : G.F.inputs s ⊆ {t-3,t-2} := by
      intro j hj
      have edge := G.F.mem_inputs.mp hj
      rcases near edge with h|h|h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))
      · exact (notBoth lo (h ▸ edge)).elim
    have ne : t-3≠t-2 := (show ∀ t : Index,t-3≠t-2 by decide) t
    simpa [ne] using Finset.card_le_card sub
  · have sub : G.F.inputs s ⊆ {t-2,t-1} := by
      intro j hj
      have edge := G.F.mem_inputs.mp hj
      rcases near edge with h|h|h
      · exact (lo (h ▸ edge)).elim
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))
    have ne : t-2≠t-1 := (show ∀ t : Index,t-2≠t-1 by decide) t
    simpa [ne] using Finset.card_le_card sub

/-- Among the seven anchors at least two have outputs in the in-neighborhood
of the root. The added unit of column capacity on its first layer is exactly
one whole row mass, while the root's own positive mass is unavailable. -/
theorem two_origins [DecidableEq V] [DecidableRel D.Adj] (free : ¬ D.HasCycleAtMost 6) (anti : RowAntichain D)
    (w : V → ℕ) (pos : ∀ x,0<w x) {d : ℕ} (row : ∀ x,∑ y∈D.outNeighbors x,w y=d)
    (total : ∑ x,w x≤6*d) : ∃ i j,G.origin i ∧ G.origin j ∧ i≠j := by
  classical
  by_contra! single
  let rows := fun i : Index => D.outNeighbors (G.F.f i)
  have labels (y : V) : (Finset.univ.filter fun i : Index => y∈rows i)=G.F.inputs y := by
    ext i
    simp [rows]
  have zero : G.F.inputs v=∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun i hi => (G.inside i).2.2 (G.F.mem_inputs.mp hi))
  have other (y : V) (ne : y≠v) (nvy : ¬ D.Adj v y) : (G.F.inputs y).card≤1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have iy := G.F.mem_inputs.mp hi
    have jy := G.F.mem_inputs.mp hj
    by_cases yv : D.Adj y v
    · exact single i j ⟨y,iy,yv⟩ ⟨y,jy,yv⟩
    · exact G.one y ⟨ne.symm,nvy,yv⟩ i j iy jy
  let base := fun y => if y=v then 0 else w y
  let extra := fun y => if y∈D.outNeighbors v then w y else 0
  have bound (y : V) : (G.F.inputs y).card*w y≤base y+extra y := by
    by_cases atv : y=v
    · subst y; simp [zero,base,extra]
    · by_cases vy : D.Adj v y
      · have limit := Nat.mul_le_mul_right (w y) (G.first_capacity free anti vy)
        simpa [base,extra,atv,vy,two_mul] using limit
      · have limit := Nat.mul_le_mul_right (w y) (other y atv vy)
        simpa [base,extra,atv,vy] using limit
  have baseSum : (∑ y,base y)+w v=∑ y,w y := by
    have point (y : V) : base y+(if y=v then w v else 0)=w y := by by_cases eq : y=v <;> simp [base,eq]
    have tot := Finset.sum_congr (s₁:=Finset.univ) rfl (fun y _ => point y)
    simpa [Finset.sum_add_distrib] using tot
  have extraSum : ∑ y,extra y=d := by simpa [extra,Digraph.outNeighbors,← Finset.sum_filter] using row v
  have eq := column_mass_identity rows w
  have left : (∑ i : Index,∑ y∈rows i,w y)=7*d := by simp [rows,row,ZMod.card]
  rw [left] at eq
  simp only [labels] at eq
  have rhs := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => bound y)
  rw [Finset.sum_add_distrib,extraSum,← eq] at rhs
  have vp := pos v
  omega

theorem target_range (free : ¬ D.HasCycleAtMost 6) {i t : Index} (origin : G.origin i) (target : G.target t) :
    t≠i ∧ t≠i-1 := by
  obtain ⟨h,ih,hv⟩ := origin
  obtain ⟨s,a,vs,sa,_,at'⟩ := target
  have adv := G.F.advance free (l:=[h,v,s,a,G.F.f t]) ⟨ih,hv,vs,sa,at',rfl⟩ (by simp) (by simp)
  exact (show ∀ i t : Index,0<(t-i).val → (t-i).val≤5 → t≠i ∧ t≠i-1 by decide) i t adv.1 adv.2

end LayerFrame
end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Heptagon
