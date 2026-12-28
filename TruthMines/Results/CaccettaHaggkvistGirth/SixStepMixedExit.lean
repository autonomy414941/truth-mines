module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepMixedSpine

/-!
# Determining the direction of the mixed sink's exit

If the common-neutral sink returned to the first root in two steps, all
second-layer children of the first root would be distance-three starters.
The last such starter would have its whole row in the ordered neutral part.
Row-antichainness then collapses every first-layer row, contradicting the
original mixed pair. No equality of individual atom weights is assumed here.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep

variable {V : Type*} {D : Digraph V} {v z : V}

namespace MixedPair

variable (M : MixedPair D v z)
include M

theorem child_alternatives (free : ¬ D.HasCycleAtMost 6) (anti : RowAntichain D)
    {s y : V} (vs : D.Adj v s) (sy : D.Adj s y) : D.Adj v y ∨ neutralLayer D v z y := by
  by_cases vy : D.Adj v y
  · exact Or.inl vy
  · refine Or.inr (M.child_is_common_neutral free anti vs sy ⟨?_,vy,?_⟩)
    · intro eq
      exact (within.edge vs).no_back free (by decide) (eq.symm ▸ sy)
    · exact ((within.edge vs).comp (within.edge sy)).no_back free (by decide)

end MixedPair

namespace MixedSpine

variable (B : MixedSpine D v z)

theorem first_reaches_sink (M : MixedPair D v z) (free : ¬ D.HasCycleAtMost 6) (anti : RowAntichain D)
    {s : V} (vs : D.Adj v s) : within D 4 s B.e := by
  obtain ⟨a,sa,ha⟩ := M.has_common_neutral_child free anti vs
  exact (within.edge sa).comp (B.reaches a ha)

/-- In every mixed pair the common-neutral sink cannot reach the first root
in two steps. This is forced by the actual rows, rather than an exit choice. -/
theorem no_return_v [Fintype V] (M : MixedPair D v z) (free : ¬ D.HasCycleAtMost 6)
    (anti : RowAntichain D) (ind : D.independenceAtMostFour) {i : V} (ei : D.Adj B.e i) :
    ¬ D.Adj i v := by
  intro iv
  let T := fun a => neutralLayer D v z a ∧ ∃ s,D.Adj v s ∧ D.Adj s a
  have far (a : V) (ha : T a) : ¬ within D 2 a B.e := by
    obtain ⟨s,vs,sa⟩ := ha.2
    intro close
    exact ((((within.edge vs).comp (within.edge sa)).comp close).comp (within.edge ei)).no_back free (by decide) iv
  have geom (a : V) (ha : T a) := B.far_point ha.1 (far a ha)
  have inT (s : V) (vs : D.Adj v s) : ∃ a,D.Adj s a ∧ T a := by
    obtain ⟨a,edge,layer⟩ := M.has_common_neutral_child free anti vs
    exact ⟨a,edge,layer,s,vs,edge⟩
  obtain ⟨u,vu,zu⟩ := M.shared
  obtain ⟨a,_,ha⟩ := inT u vu
  obtain ⟨last,hl,lastAll⟩ := last_of_comparable free T ⟨a,ha⟩
    (fun x hx y hy => B.complete x (geom x hx).1 y (geom y hy).1)
  have vLast : within D 2 v last := by
    obtain ⟨s,vs,sl⟩ := hl.2
    exact (within.edge vs).comp (within.edge sl)
  obtain ⟨h,zh,hv⟩ := M.return_two anti
  have zLast : within D 4 z last := ((within.edge zh).comp (within.edge hv)).comp vLast
  have firstToLast (s : V) (vs : D.Adj v s) : within D 2 s last := by
    obtain ⟨t,st,ht⟩ := inT s vs
    rcases lastAll t ht with rfl|tl
    · exact (within.edge st).mono (by decide)
    · exact (within.edge st).comp (within.edge tl)
  have lastRow (y : V) (ly : D.Adj last y) : beforeSink D v z B.e y := by
    have va : D.nonAdjacentPair v y := by
      refine ⟨?_,fun vy => (firstToLast y vy).no_back free (by decide) ly,
        (vLast.comp (within.edge ly)).no_back free (by decide)⟩
      rintro rfl
      exact vLast.no_back free (by decide) ly
    have za : D.nonAdjacentPair z y := by
      refine ⟨?_,M.terminal _ va,(zLast.comp (within.edge ly)).no_back free (by decide)⟩
      rintro rfl
      exact zLast.no_back free (by decide) ly
    rcases B.split ⟨va,za⟩ with eq|k|c
    · exact (far last hl ((within.edge (eq ▸ ly)).mono (by decide))).elim
    · exact k
    · exact ((geom last hl).2.2 y c ly).elim
  have onlyT (t : V) (ht : T t) : t=last := by
    rcases lastAll t ht with eq|tl
    · exact eq
    · apply Eq.symm
      apply anti last t
      intro y ly
      have yk := lastRow y ly
      have path := (within.edge tl).comp (within.edge ly)
      have ne : t≠y := by
        rintro rfl
        exact (within.edge tl).no_back free (by decide) ly
      exact (B.complete t (geom t ht).1 y yk ne).resolve_right (path.no_back free (by decide))
  have all_hit (s : V) (vs : D.Adj v s) : D.Adj s last := by
    obtain ⟨t,st,ht⟩ := inT s vs
    exact onlyT t ht ▸ st
  have center (s : V) (vs : D.Adj v s) : neutralLayer D B.e B.b s := by
    have firstB : within D 2 s B.b := (within.edge (all_hit s vs)).comp (within.edge (geom last hl).2.1)
    have se : ¬ D.Adj s B.e := fun se => far B.e ⟨B.he,s,vs,se⟩ ((within.refl _).mono (by decide))
    have sb : ¬ D.Adj s B.b := fun sb => far B.b ⟨B.hb.1,s,vs,sb⟩
      ((within.edge B.bc).comp (within.edge B.hc.2))
    exact ⟨⟨fun eq => B.he.1.2.1 (eq.symm ▸ vs),(B.first_reaches_sink M free anti vs).no_back free (by decide),se⟩,
      ⟨fun eq => B.hb.1.1.2.1 (eq.symm ▸ vs),firstB.no_back free (by decide),sb⟩⟩
  obtain ⟨s,vs,terminal⟩ := neutral_subset_sink B.hb.2 free ind (D.Adj v) center ⟨u,vu⟩
  have single (t : V) (vt : D.Adj v t) : s=t := by
    apply anti s t
    intro y sy
    rcases M.child_alternatives free anti vs sy with vy|layer
    · exact (terminal y vy sy).elim
    · have eq := onlyT y ⟨layer,s,vs,sy⟩
      exact eq.symm ▸ all_hit t vt
  have eq := anti v z (fun y vy => (single y vy).symm.trans (single u vu) ▸ zu)
  exact M.neutral.1 eq

/-- Every full row output of e is neutral to v and points into z. -/
theorem exit_only_to_z [Fintype V] (M : MixedPair D v z) (free : ¬ D.HasCycleAtMost 6)
    (anti : RowAntichain D) (ind : D.independenceAtMostFour) {j : V} (ej : D.Adj B.e j) :
    D.nonAdjacentPair v j ∧ D.Adj j z := by
  have va : D.nonAdjacentPair v j := by
    refine ⟨?_,fun vj => (B.first_reaches_sink M free anti vj).no_back free (by decide) ej,
      B.no_return_v M free anti ind ej⟩
    intro eq
    exact B.he.1.2.2 (eq.symm ▸ ej)
  refine ⟨va,?_⟩
  by_contra jz
  have ne : z≠j := fun eq => B.he.2.2.2 (eq.symm ▸ ej)
  exact B.sink j ⟨va,ne,M.terminal _ va,jz⟩ ej

/-- The first root's full row is neutral to e. -/
theorem sink_neutral_first [Fintype V] (M : MixedPair D v z) (free : ¬ D.HasCycleAtMost 6)
    (anti : RowAntichain D) (ind : D.independenceAtMostFour) {s : V} (vs : D.Adj v s) :
    D.nonAdjacentPair B.e s := by
  obtain ⟨j,ej,_⟩ := M.sink_exit anti B.he B.sink
  have jz := (B.exit_only_to_z M free anti ind ej).2
  obtain ⟨i,zi,iv⟩ := M.return_two anti
  have path : within D 5 B.e s :=
    ((((within.edge ej).comp (within.edge jz)).comp (within.edge zi)).comp (within.edge iv)).comp (within.edge vs)
  exact ⟨fun eq => B.he.1.2.1 (eq.symm ▸ vs),(B.first_reaches_sink M free anti vs).no_back free (by decide),
    path.no_back free (by decide)⟩

end MixedSpine
end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep
