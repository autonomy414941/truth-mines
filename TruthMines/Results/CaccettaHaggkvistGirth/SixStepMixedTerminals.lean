module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepMixedExit

/-!
# The two terminal choices in the mixed branch
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep

variable {V : Type*} {D : Digraph V} {v z : V}

theorem flip_neutral {x y : V} (h : D.nonAdjacentPair x y) : D.nonAdjacentPair y x :=
  ⟨h.1.symm,h.2.2,h.2.1⟩

/-- Vertices neutral to three fixed independent roots form a clique at alpha four. -/
theorem comparable_against_three (ind : D.independenceAtMostFour) {p q r x y : V}
    (pq : D.nonAdjacentPair p q) (hr : neutralLayer D p q r)
    (hx : neutralLayer D p q x) (rx : D.nonAdjacentPair r x)
    (hy : neutralLayer D p q y) (ry : D.nonAdjacentPair r y) (ne : x≠y) : D.Adj x y ∨ D.Adj y x := by
  by_contra! no
  let W := {a : V // neutralLayer D p q a}
  let G := D.induce (neutralLayer D p q)
  have lift (a b : W) (h : D.nonAdjacentPair a.val b.val) : G.nonAdjacentPair a b :=
    ⟨fun eq => h.1 (congrArg Subtype.val eq),h.2⟩
  let rr : W := ⟨r,hr⟩
  let xx : W := ⟨x,hx⟩
  let yy : W := ⟨y,hy⟩
  exact neutralLayer_alpha_two pq ind rr xx yy (lift rr xx rx) (lift rr yy ry) (lift xx yy ⟨ne,no⟩)

namespace MixedPair
variable (M : MixedPair D v z)
include M

theorem has_child (anti : RowAntichain D) (x : V) : ∃ y,D.Adj x y := by
  by_contra! none
  have eq (y : V) := anti x y (fun j h => (none j h).elim)
  exact M.neutral.1 ((eq v).symm.trans (eq z))

theorem unshared_first (anti : RowAntichain D) : ∃ r,D.Adj v r ∧ ¬ D.Adj z r := by
  by_contra! all
  exact M.neutral.1 (anti v z all)

end MixedPair

namespace MixedSpine

variable (B : MixedSpine D v z)

theorem common_to_b (M : MixedPair D v z) (free : ¬ D.HasCycleAtMost 6) (anti : RowAntichain D)
    {u : V} (vu : D.Adj v u) (zu : D.Adj z u) : within D 2 u B.b := by
  obtain ⟨a,ua,ha⟩ := M.has_common_neutral_child free anti vu
  exact (within.edge ua).comp (within.edge (B.common_child vu zu ha ua).2.1)

theorem roots_to_b (M : MixedPair D v z) (free : ¬ D.HasCycleAtMost 6) (anti : RowAntichain D) :
    within D 3 v B.b ∧ within D 3 z B.b := by
  obtain ⟨u,vu,zu⟩ := M.shared
  have ub := B.common_to_b M free anti vu zu
  exact ⟨(within.edge vu).comp ub,(within.edge zu).comp ub⟩

theorem unshared_layer [Fintype V] (M : MixedPair D v z) (free : ¬ D.HasCycleAtMost 6)
    (anti : RowAntichain D) (ind : D.independenceAtMostFour) {r : V}
    (vr : D.Adj v r) (nzr : ¬ D.Adj z r) : neutralLayer D z B.e r := by
  obtain ⟨i,zi,iv⟩ := M.return_two anti
  have zr : within D 3 z r := ((within.edge zi).comp (within.edge iv)).comp (within.edge vr)
  exact ⟨⟨fun eq => M.neutral.2.1 (eq.symm ▸ vr),nzr,zr.no_back free (by decide)⟩,
    B.sink_neutral_first M free anti ind vr⟩

structure ExitTerminal where
  j : V
  ej : D.Adj B.e j
  jz : D.Adj j z
  nv : D.nonAdjacentPair v j
  missJ : ∀ y,D.Adj B.e y → ¬ D.Adj j y
  missH : ∀ y,neutralLayer D v z y → ¬ D.Adj j y
  missS : ∀ s,D.Adj v s → ¬ D.Adj j s
  noSIn : ∀ s,D.Adj v s → ¬ D.Adj s j

theorem exit_terminal [Fintype V] (M : MixedPair D v z) (free : ¬ D.HasCycleAtMost 6)
    (anti : RowAntichain D) (ind : D.independenceAtMostFour) : Nonempty B.ExitTerminal := by
  obtain ⟨u,vu,zu⟩ := M.shared
  obtain ⟨a,ua,ha⟩ := M.has_common_neutral_child free anti vu
  obtain ⟨ak,ab,missC⟩ := B.common_child vu zu ha ua
  have z_a := (within.edge zu).comp (within.edge ua)
  have z_c := (z_a.comp (within.edge ab)).comp (within.edge B.bc)
  have ac : D.nonAdjacentPair a B.c :=
    ⟨fun eq => ak.2.2.2 (eq.symm ▸ B.hc.2),missC _ B.hc,
      ((within.edge ab).comp (within.edge B.bc)).no_back free (by decide)⟩
  have out {j : V} (ej : D.Adj B.e j) := B.exit_only_to_z M free anti ind ej
  have avoid {j h : V} (ej : D.Adj B.e j) (hh : neutralLayer D v z h) : ¬ D.Adj j h :=
    ((B.reaches h hh).comp (within.edge ej)).no_back free (by decide)
  have apart {h j : V} (hh : neutralLayer D v z h) (ej : D.Adj B.e j) (zh : within D 4 z h) :
      D.nonAdjacentPair h j := by
    have jz := (out ej).2
    exact ⟨fun eq => hh.2.2.2 (eq.symm ▸ jz),((within.edge jz).comp zh).no_back free (by decide),
      avoid ej hh⟩
  have cmp (j : V) (ej : D.Adj B.e j) (k : V) (ek : D.Adj B.e k) (ne : j≠k) :=
    comparable_against_three ind ha.1 ⟨B.hc.1.1,ac⟩ ⟨(out ej).1,apart ha ej (z_a.mono (by decide))⟩
      (apart B.hc.1 ej z_c) ⟨(out ek).1,apart ha ek (z_a.mono (by decide))⟩ (apart B.hc.1 ek z_c) ne
  obtain ⟨j,ej,last⟩ := last_of_comparable free (D.Adj B.e) (M.has_child anti B.e) cmp
  obtain ⟨nv,jz⟩ := out ej
  obtain ⟨i,zi,iv⟩ := M.return_two anti
  refine ⟨⟨j,ej,jz,nv,?_,fun _ hh => avoid ej hh,?_,?_⟩⟩
  · intro y ey
    rcases last y ey with rfl|yj
    · exact D.loopless _
    · exact (within.edge yj).no_back free (by decide)
  · intro s vs
    exact ((B.first_reaches_sink M free anti vs).comp (within.edge ej)).no_back free (by decide)
  · intro s vs
    exact ((((within.edge jz).comp (within.edge zi)).comp (within.edge iv)).comp (within.edge vs)).no_back free (by decide)

structure TailEndpoint where
  t : V
  ht : neutralLayer D z B.e t
  path : ∃ l : List {a : V // neutralLayer D z B.e a},l.length≤3 ∧
    (D.induce (neutralLayer D z B.e)).IsWalk ⟨B.b,B.hb.1.2,B.hb.2⟩ ⟨t,ht⟩ l
  sink : ∀ a,neutralLayer D z B.e a → ¬ D.Adj t a

theorem tail_endpoint [Fintype V] (free : ¬ D.HasCycleAtMost 6) (ind : D.independenceAtMostFour) :
    Nonempty B.TailEndpoint := by
  obtain ⟨t,sink,l,len,path⟩ := neutralLayer_reachable_sink B.he.2 free ind ⟨B.b,B.hb.1.2,B.hb.2⟩
  exact ⟨⟨t.val,t.property,⟨l,len,path⟩,fun a ha => sink ⟨a,ha⟩⟩⟩

namespace TailEndpoint

variable {B : MixedSpine D v z} (T : B.TailEndpoint)

theorem reaches : within D 3 B.b T.t := by
  obtain ⟨l,len,path⟩ := T.path
  exact ⟨l.map Subtype.val,by simpa using len,path.map Subtype.val (fun _ _ h => h)⟩

theorem location [Fintype V] (M : MixedPair D v z) (free : ¬ D.HasCycleAtMost 6)
    (anti : RowAntichain D) (ind : D.independenceAtMostFour) : T.t=B.b ∨ D.Adj v T.t := by
  by_cases vt : D.Adj v T.t
  · exact Or.inr vt
  have vv : neutralLayer D z B.e v := ⟨flip_neutral M.neutral,flip_neutral B.he.1⟩
  have tv := T.sink v vv
  have ne : v≠T.t := by
    obtain ⟨r,vr,nzr⟩ := M.unshared_first anti
    intro eq
    exact T.sink r (B.unshared_layer M free anti ind vr nzr) (eq ▸ vr)
  have tk : beforeSink D v z B.e T.t := ⟨⟨⟨ne,vt,tv⟩,T.ht.1⟩,T.ht.2⟩
  exact Or.inl ((B.last _ tk).resolve_right (T.sink B.b ⟨B.hb.1.2,B.hb.2⟩))

/-- The actual whole row of the short-path endpoint lies in C, the H-predecessors of e. -/
theorem outputs_into [Fintype V] (M : MixedPair D v z) (free : ¬ D.HasCycleAtMost 6)
    (anti : RowAntichain D) (ind : D.independenceAtMostFour) {p : V} (tp : D.Adj T.t p) :
    intoSink D v z B.e p := by
  have ns : ¬ D.Adj v p := by
    intro vp
    by_cases zp : D.Adj z p
    · exact ((B.common_to_b M free anti vp zp).comp T.reaches).no_back free (by decide) tp
    · exact T.sink p (B.unshared_layer M free anti ind vp zp) tp
  have ph : neutralLayer D v z p := by
    rcases T.location M free anti ind with eq|vt
    · have bp : D.Adj B.b p := eq ▸ tp
      obtain ⟨vb,zb⟩ := B.roots_to_b M free anti
      have va : D.nonAdjacentPair v p :=
        ⟨fun e => vb.no_back free (by decide) (e.symm ▸ bp),ns,(vb.comp (within.edge bp)).no_back free (by decide)⟩
      exact ⟨va,fun e => zb.no_back free (by decide) (e.symm ▸ bp),M.terminal _ va,
        (zb.comp (within.edge bp)).no_back free (by decide)⟩
    · exact (M.child_alternatives free anti vt tp).resolve_left ns
  rcases B.split ph with eq|k|into
  · exact (T.ht.2.2.2 (eq ▸ tp)).elim
  · exact (T.sink p ⟨k.1.2,k.2⟩ tp).elim
  · exact into

end TailEndpoint
end MixedSpine
end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep
