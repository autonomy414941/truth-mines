module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepMixedTerminals

/-!
# A seven-step endpoint check and the last endpoint-row vertex

At equality in the length estimate, three alternating positions of the
seven-step walk lie in a common neutral layer. No search for distinct
vertices is assumed: the short paths themselves force the needed
nonadjacencies, including distinctness.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep

variable {V : Type*} {D : Digraph V} {v z : V}

private theorem neutral_around {x p y : V} {n m : ℕ} (free : ¬ D.HasCycleAtMost 6)
    (xp : D.Adj x p) (py : within D n p y) (yx : within D m y x) (hn : n≤4) (hm : m≤5) :
    D.nonAdjacentPair x y := by
  refine ⟨?_,yx.no_back free hm,((within.edge xp).comp py).no_back free (by omega)⟩
  rintro rfl
  exact py.no_back free (by omega) xp

namespace MixedSpine.TailEndpoint

variable {B : MixedSpine D v z} (T : B.TailEndpoint)

/-- A point of the endpoint layer that equals b or feeds b cannot be reached
by three further arcs from t. The equality case is a chordless seven-walk
with an impossible stable triple in that layer. -/
theorem forbids_three_back (free : ¬ D.HasCycleAtMost 6) (ind : D.independenceAtMostFour)
    {k r s : V} (hk : neutralLayer D z B.e k) (kb : k=B.b ∨ D.Adj k B.b)
    (tr : D.Adj T.t r) (rs : D.Adj r s) (sk : D.Adj s k) : False := by
  rcases kb with rfl|kb
  · exact ((T.reaches.comp (within.edge tr)).comp (within.edge rs)).no_back free (by decide) sk
  obtain ⟨l,len,path⟩ := T.path
  have smallReject (small : l.length≤2) : False := by
    have bt : within D 2 B.b T.t :=
      ⟨l.map Subtype.val,by simpa using small,path.map Subtype.val (fun _ _ h => h)⟩
    exact ((((within.edge kb).comp bt).comp (within.edge tr)).comp (within.edge rs)).no_back free (by decide) sk
  by_cases small : l.length≤2
  · exact smallReject small
  have three : l.length=3 := by omega
  obtain ⟨p,q,endp,rfl⟩ := List.length_eq_three.mp three
  obtain ⟨bp,pq,qend,eq⟩ := path
  have qt : D.Adj q.val T.t := by
    have e : endp.val=T.t := congrArg Subtype.val eq
    exact e ▸ (show D.Adj q.val endp.val from qend)
  have bp' : D.Adj B.b p.val := bp
  have pq' : D.Adj p.val q.val := pq
  have kp := (within.edge kb).comp (within.edge bp')
  have pt := (within.edge pq').comp (within.edge qt)
  have tk := ((within.edge tr).comp (within.edge rs)).comp (within.edge sk)
  have kpn := neutral_around free kb (within.edge bp') (pt.comp tk) (by decide) (by decide)
  have ktn := neutral_around free kb ((within.edge bp').comp pt) tk (by decide) (by decide)
  have ptn := neutral_around free pq' (within.edge qt) (tk.comp kp) (by decide) (by decide)
  let W := {a : V // neutralLayer D z B.e a}
  let G := D.induce (neutralLayer D z B.e)
  have lift (a b : W) (h : D.nonAdjacentPair a.val b.val) : G.nonAdjacentPair a b :=
    ⟨fun eq => h.1 (congrArg Subtype.val eq),h.2⟩
  let kk : W := ⟨k,hk⟩
  let tt : W := ⟨T.t,T.ht⟩
  exact neutralLayer_alpha_two B.he.2 ind kk p tt (lift kk p kpn) (lift kk tt ktn) (lift p tt ptn)

structure PacketTerminal where
  c : V
  tc : D.Adj T.t c
  into : intoSink D v z B.e c
  missP : ∀ y,D.Adj T.t y → ¬ D.Adj c y
  vNear : within D 4 v c
  zNear : within D 4 z c

theorem packet_terminal [Fintype V] (M : MixedPair D v z) (free : ¬ D.HasCycleAtMost 6)
    (anti : RowAntichain D) (ind : D.independenceAtMostFour) : Nonempty T.PacketTerminal := by
  obtain ⟨u,vu,zu⟩ := M.shared
  obtain ⟨a,ua,ha⟩ := M.has_common_neutral_child free anti vu
  obtain ⟨ak,ab,avoid⟩ := B.common_child vu zu ha ua
  have apart {p : V} (tp : D.Adj T.t p) : D.nonAdjacentPair a p := by
    have pc := T.outputs_into M free anti ind tp
    exact ⟨fun e => ak.2.2.2 (e.symm ▸ pc.2),avoid p pc,
      (((within.edge ab).comp T.reaches).comp (within.edge tp)).no_back free (by decide)⟩
  have cmp (p : V) (tp : D.Adj T.t p) (q : V) (tq : D.Adj T.t q) (ne : p≠q) :=
    comparable_against_three ind M.neutral ha (T.outputs_into M free anti ind tp).1 (apart tp)
      (T.outputs_into M free anti ind tq).1 (apart tq) ne
  obtain ⟨c,tc,last⟩ := last_of_comparable free (D.Adj T.t) (M.has_child anti T.t) cmp
  have reaches : within D 4 v c ∧ within D 4 z c := by
    rcases T.location M free anti ind with eq|vt
    · have bc : D.Adj B.b c := eq ▸ tc
      obtain ⟨vb,zb⟩ := B.roots_to_b M free anti
      exact ⟨vb.comp (within.edge bc),zb.comp (within.edge bc)⟩
    · have vc := (within.edge vt).comp (within.edge tc)
      obtain ⟨i,zi,iv⟩ := M.return_two anti
      exact ⟨vc.mono (by decide),((within.edge zi).comp (within.edge iv)).comp vc⟩
  refine ⟨⟨c,tc,T.outputs_into M free anti ind tc,?_,reaches.1,reaches.2⟩⟩
  intro y ty
  rcases last y ty with rfl|yc
  · exact D.loopless _
  · exact (within.edge yc).no_back free (by decide)

namespace PacketTerminal

variable {T : B.TailEndpoint} (C : T.PacketTerminal)

theorem row_cases (M : MixedPair D v z) (free : ¬ D.HasCycleAtMost 6) {y : V} (cy : D.Adj C.c y) :
    D.Adj v y ∨ neutralLayer D v z y := by
  by_cases vy : D.Adj v y
  · exact Or.inl vy
  · have va : D.nonAdjacentPair v y :=
      ⟨fun eq => C.vNear.no_back free (by decide) (eq.symm ▸ cy),vy,
        (C.vNear.comp (within.edge cy)).no_back free (by decide)⟩
    exact Or.inr ⟨va,fun eq => C.zNear.no_back free (by decide) (eq.symm ▸ cy),M.terminal _ va,
      (C.zNear.comp (within.edge cy)).no_back free (by decide)⟩

theorem missK (free : ¬ D.HasCycleAtMost 6) {k : V} (hk : beforeSink D v z B.e k) : ¬ D.Adj C.c k := by
  have bc := T.reaches.comp (within.edge C.tc)
  rcases B.last k hk with rfl|kb
  · exact bc.no_back free (by decide)
  · exact ((within.edge kb).comp bc).no_back free (by decide)

theorem missU (M : MixedPair D v z) (free : ¬ D.HasCycleAtMost 6) (anti : RowAntichain D)
    (ind : D.independenceAtMostFour) {u : V} (vu : D.Adj v u) (zu : D.Adj z u) : ¬ D.Adj C.c u := by
  intro cu
  obtain ⟨a,ua,ha⟩ := M.has_common_neutral_child free anti vu
  obtain ⟨ak,ab,_⟩ := B.common_child vu zu ha ua
  exact T.forbids_three_back free ind ⟨ak.1.2,ak.2⟩ (Or.inr ab) C.tc cu ua

theorem first_child_into [Fintype V] (M : MixedPair D v z) (free : ¬ D.HasCycleAtMost 6)
    (anti : RowAntichain D) (ind : D.independenceAtMostFour) {y k : V}
    (cy : D.Adj C.c y) (vy : D.Adj v y) (yk : D.Adj y k) (hk : neutralLayer D v z k) :
    intoSink D v z B.e k := by
  rcases B.split hk with eq|kk|into
  · exact ((B.sink_neutral_first M free anti ind vy).2.2 (eq ▸ yk)).elim
  · exact (T.forbids_three_back free ind ⟨kk.1.2,kk.2⟩ (B.last k kk) C.tc cy yk).elim
  · exact into

end PacketTerminal
end MixedSpine.TailEndpoint
end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep
