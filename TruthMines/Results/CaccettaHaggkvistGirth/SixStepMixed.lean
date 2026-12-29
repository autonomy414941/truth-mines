module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepNeutralPaths
public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepCompression

/-!
# The mixed pair and the unique common-neutral sink

Everything before the first choice of a mixed pair is kept separate. From a
real mixed pair, not an abstract distance pattern, we deduce existence and
uniqueness of the common-neutral sink and the exact distance of every child of
a common successor. All walks and induced subgraphs are those of the input graph.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep

variable {V : Type*} {D : Digraph V}

/-- Row inclusion is possible only between two copies of the same vertex. -/
def RowAntichain (D : Digraph V) : Prop :=
  ∀ p q, (∀ y, D.Adj p y → D.Adj q y) → p=q

theorem rowAntichain_of_weighted [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    (w : V → ℕ) (pos : ∀ t, 0<w t) {d : ℕ}
    (row : ∀ t, ∑ y ∈ D.outNeighbors t, w y = d) (inj : Function.Injective D.outNeighbors) :
    RowAntichain D := by
  intro p q inc
  apply inj
  exact AtomicNeck.positive_subset_mass_eq w pos
    (fun _ hy => mem_outNeighbors.mpr (inc _ (mem_outNeighbors.mp hy))) ((row p).trans (row q).symm)

/-- z is neutral to v, is a sink in the layer neutral to v, and shares a child with v. -/
structure MixedPair (D : Digraph V) (v z : V) : Prop where
  neutral : D.nonAdjacentPair v z
  terminal : ∀ y, D.nonAdjacentPair v y → ¬ D.Adj z y
  shared : ∃ u, D.Adj v u ∧ D.Adj z u

private theorem noClosedSix {x : V} {l : List V} (free : ¬ D.HasCycleAtMost 6)
    (hw : D.IsWalk x x l) (ne : l≠[]) (len : l.length≤6) : False := by
  obtain ⟨c,hc,hl⟩ := D.exists_isCycle_le_of_closedWalk rfl ne hw
  exact free ⟨c,hc,hl.trans len⟩

private theorem child_outside {a b : V} (anti : RowAntichain D) (ab : a≠b) :
    ∃ y, D.Adj a y ∧ ¬ D.Adj b y := by
  by_contra! h
  exact ab (anti a b h)

namespace MixedPair

variable {v z : V} (M : MixedPair D v z)
include M

theorem return_two (anti : RowAntichain D) : ∃ i, D.Adj z i ∧ D.Adj i v := by
  obtain ⟨i,zi,nvi⟩ := child_outside anti M.neutral.1.symm
  refine ⟨i,zi,?_⟩
  by_contra niv
  have vi : v≠i := fun eq => M.neutral.2.2 (eq ▸ zi)
  exact M.terminal i ⟨vi,nvi,niv⟩ zi

theorem child_is_common_neutral (free : ¬ D.HasCycleAtMost 6) (anti : RowAntichain D)
    {s a : V} (vs : D.Adj v s) (sa : D.Adj s a) (va : D.nonAdjacentPair v a) :
    neutralLayer D v z a := by
  obtain ⟨i,zi,iv⟩ := M.return_two anti
  refine ⟨va,?_,M.terminal _ va,?_⟩
  · rintro rfl
    exact noClosedSix free (show D.IsWalk z z [i,v,s,z] from ⟨zi,iv,vs,sa,rfl⟩) (by simp) (by simp)
  · intro az
    exact noClosedSix free (show D.IsWalk z z [i,v,s,a,z] from ⟨zi,iv,vs,sa,az,rfl⟩)
      (by simp) (by simp)

theorem has_common_neutral_child (free : ¬ D.HasCycleAtMost 6) (anti : RowAntichain D)
    {s : V} (vs : D.Adj v s) : ∃ a, D.Adj s a ∧ neutralLayer D v z a := by
  obtain ⟨a,sa,nva⟩ := child_outside anti (show s≠v by rintro rfl; exact D.loopless s vs)
  refine ⟨a,sa,M.child_is_common_neutral free anti vs sa ⟨?_,nva,?_⟩⟩
  · rintro rfl
    exact noClosedSix free (show D.IsWalk v v [s,v] from ⟨vs,sa,rfl⟩) (by simp) (by simp)
  · intro av
    exact noClosedSix free (show D.IsWalk v v [s,a,v] from ⟨vs,sa,av,rfl⟩) (by simp) (by simp)

/-- Every common-neutral sink reaches at least one of the two original roots in
two steps; the alternatives are derived from its actual out-neighborhood. -/
theorem sink_exit (anti : RowAntichain D) {e : V} (he : neutralLayer D v z e)
    (sink : ∀ y, neutralLayer D v z y → ¬ D.Adj e y) :
    ∃ i, D.Adj e i ∧ (D.Adj i v ∨ D.Adj i z) := by
  obtain ⟨i,ei,nvi⟩ := child_outside anti he.1.1.symm
  refine ⟨i,ei,?_⟩
  by_contra! no
  have vi : v≠i := fun eq => he.1.2.2 (eq ▸ ei)
  have zi : z≠i := fun eq => he.2.2.2 (eq ▸ ei)
  have a : D.nonAdjacentPair v i := ⟨vi,nvi,no.1⟩
  exact sink i ⟨a,zi,M.terminal i a,no.2⟩ ei

private theorem three_le_walk_to_sink (free : ¬ D.HasCycleAtMost 6) (anti : RowAntichain D)
    {u a e : V} (vu : D.Adj v u) (zu : D.Adj z u) (ua : D.Adj u a)
    (he : neutralLayer D v z e) (sink : ∀ y, neutralLayer D v z y → ¬ D.Adj e y)
    {l : List V} (walk : D.IsWalk a e l) : 3≤l.length := by
  obtain ⟨i,ei,exit⟩ := M.sink_exit anti he sink
  by_contra! small
  have close (r : V) (ru : D.Adj r u) (ir : D.Adj i r) : False := by
    have one : D.IsWalk r a [u,a] := ⟨ru,ua,rfl⟩
    have two : D.IsWalk e r [i,r] := ⟨ei,ir,rfl⟩
    exact noClosedSix free ((one.append walk).append two) (by simp) (by simp; omega)
  rcases exit with iv|iz
  · exact close v vu iv
  · exact close z zu iz

/-- The common neutral layer has a unique sink; every vertex reaches it within
three internal edges. Every internal child of a shared successor is at distance
exactly three. The no-shorter-path conclusion holds even in the ambient graph. -/
theorem unique_sink_exact_three [Fintype V] (free : ¬ D.HasCycleAtMost 6)
    (anti : RowAntichain D) (ind : D.independenceAtMostFour) :
    let H := D.induce (neutralLayer D v z)
    ∃ e : {a : V // neutralLayer D v z a},
      (∀ y, ¬ H.Adj e y) ∧
      (∀ f, (∀ y, ¬ H.Adj f y) → f=e) ∧
      (∀ a, ∃ l, l.length≤3 ∧ H.IsWalk a e l) ∧
      ∀ u, D.Adj v u → D.Adj z u → ∀ a, D.Adj u a.val →
        (∃ l, l.length=3 ∧ H.IsWalk a e l) ∧
        ∀ l, D.IsWalk a.val e.val l → 3≤l.length := by
  classical
  let W := {a : V // neutralLayer D v z a}
  let H := D.induce (neutralLayer D v z)
  obtain ⟨u,vu,zu⟩ := M.shared
  obtain ⟨a,ua,ha⟩ := M.has_common_neutral_child free anti vu
  let a0 : W := ⟨a,ha⟩
  obtain ⟨e,he,_⟩ := neutralLayer_reachable_sink M.neutral free ind a0
  have raw {f : W} (sf : ∀ y, ¬ H.Adj f y) :
      ∀ y, neutralLayer D v z y → ¬ D.Adj f.val y :=
    fun y hy => sf ⟨y,hy⟩
  have nonadj (f : W) (sf : ∀ y, ¬ H.Adj f y) : H.nonAdjacentPair a0 f := by
    have bound := fun {l : List V} (hl : D.IsWalk a f.val l) =>
      M.three_le_walk_to_sink free anti vu zu ua f.property (raw sf) hl
    refine ⟨?_,?_,sf a0⟩
    · intro eq
      have same : a=f.val := congrArg Subtype.val eq
      have bad := bound (l:=[]) (show D.IsWalk a f.val [] from same)
      simp at bad
    · intro af
      have bad := bound (l:=[f.val]) (show D.IsWalk a f.val [f.val] from ⟨af,rfl⟩)
      simp at bad
  have uniq (f : W) (hf : ∀ y, ¬ H.Adj f y) : f=e := by
    by_contra ne
    exact neutralLayer_alpha_two M.neutral ind a0 f e (nonadj f hf) (nonadj e he)
      ⟨ne,hf e,he f⟩
  have reaches (b : W) : ∃ l, l.length≤3 ∧ H.IsWalk b e l := by
    obtain ⟨e',he',h⟩ := neutralLayer_reachable_sink M.neutral free ind b
    have eq := uniq e' he'
    simpa [eq] using h
  refine ⟨e,he,uniq,reaches,?_⟩
  intro u' vu' zu' a' ua'
  have low := fun {l : List V} (hl : D.IsWalk a'.val e.val l) =>
    M.three_le_walk_to_sink free anti vu' zu' ua' e.property (raw he) hl
  obtain ⟨l,hl,walk⟩ := reaches a'
  have mapped := walk.map Subtype.val (fun _ _ h => h)
  have lo := low mapped
  simp only [List.length_map] at lo
  exact ⟨⟨l,by omega,walk⟩,fun _ h => low h⟩

end MixedPair
end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep
