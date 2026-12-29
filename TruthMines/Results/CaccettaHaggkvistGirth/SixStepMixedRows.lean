module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepMixedEndpoint
public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepFourteenGraph

/-!
# Six actual rows from a mixed pair
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep

variable {V : Type*} {D : Digraph V} {v z : V}

abbrev Separated (a b c d e f : Prop) : Prop :=
  (a → ¬(b ∨ c ∨ d ∨ e ∨ f)) ∧ (b → ¬(c ∨ d ∨ e ∨ f)) ∧
  (c → ¬(d ∨ e ∨ f)) ∧ (d → ¬(e ∨ f)) ∧ (e → ¬f)

private theorem six_unique : ∀ b : Fin 6 → Bool,
    Separated (b 0=true) (b 1=true) (b 2=true) (b 3=true) (b 4=true) (b 5=true) →
      ∀ i j,b i=true → b j=true → i=j := by decide

private theorem six_missing [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    (w : V → ℕ) {d : ℕ} (row : ∀ x,d≤∑ y∈D.outNeighbors x,w y) (total : ∑ x,w x≤6*d)
    (root a b c e f g : V) (pos : 0<w root)
    (sep : ∀ y,Separated (D.Adj a y) (D.Adj b y) (D.Adj c y) (D.Adj e y) (D.Adj f y) (D.Adj g y))
    (miss : ¬ (D.Adj a root ∨ D.Adj b root ∨ D.Adj c root ∨ D.Adj e root ∨ D.Adj f root ∨ D.Adj g root)) : False := by
  classical
  let src : Fin 6 → V := fun | 0 => a | 1 => b | 2 => c | 3 => e | 4 => f | _ => g
  have dis (i j : Fin 6) (y : V) (hi : D.Adj (src i) y) (hj : D.Adj (src j) y) : i=j := by
    let bits := fun i : Fin 6 => decide (D.Adj (src i) y)
    have good : Separated (bits 0=true) (bits 1=true) (bits 2=true) (bits 3=true) (bits 4=true) (bits 5=true) := by
      simpa [bits,src] using sep y
    exact six_unique bits good i j (by simpa only [bits,decide_eq_true_eq] using hi)
      (by simpa only [bits,decide_eq_true_eq] using hj)
  have missing (i : Fin 6) : ¬ D.Adj (src i) root := by
    fin_cases i
    · exact fun h => miss (Or.inl h)
    · exact fun h => miss (Or.inr (Or.inl h))
    · exact fun h => miss (Or.inr (Or.inr (Or.inl h)))
    · exact fun h => miss (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact fun h => miss (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact fun h => miss (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have bound := strict_mass_of_disjoint_rows (fun i => D.outNeighbors (src i)) w (fun i => row (src i))
    (fun i j y hi hj => dis i j y (mem_outNeighbors.mp hi) (mem_outNeighbors.mp hj))
    root (fun i hi => missing i (mem_outNeighbors.mp hi)) pos
  simpa [not_lt_of_ge total] using bound

namespace MixedPair
variable (M : MixedPair D v z)
include M

theorem second_cases {y : V} (zy : D.Adj z y) : D.Adj v y ∨ D.Adj y v := by
  by_contra! no
  exact M.terminal y ⟨fun eq => M.neutral.2.2 (eq.symm ▸ zy),no⟩ zy

end MixedPair

namespace MixedSpine
variable (B : MixedSpine D v z)

structure CommonTerminal where
  s : V
  vs : D.Adj v s
  zs : D.Adj z s
  missU : ∀ u,D.Adj v u → D.Adj z u → ¬ D.Adj s u

include B in
theorem common_terminal [Fintype V] (M : MixedPair D v z) (free : ¬ D.HasCycleAtMost 6)
    (anti : RowAntichain D) (ind : D.independenceAtMostFour) : Nonempty (CommonTerminal (D:=D) (v:=v) (z:=z)) := by
  let P := fun u => D.Adj v u ∧ D.Adj z u
  have layer (u : V) (hu : P u) : neutralLayer D B.b B.e u := by
    have near := B.common_to_b M free anti hu.1 hu.2
    have ub : ¬ D.Adj u B.b := fun hit => B.far u hu.1 hu.2 B.b B.hb.1 hit
      ((within.edge B.bc).comp (within.edge B.hc.2))
    exact ⟨⟨fun eq => B.hb.1.1.2.1 (eq.symm ▸ hu.1),near.no_back free (by decide),ub⟩,
      B.sink_neutral_first M free anti ind hu.1⟩
  obtain ⟨s,hs,last⟩ := neutral_subset_sink (flip_neutral B.hb.2) free ind P layer M.shared
  exact ⟨⟨s,hs.1,hs.2,fun u vu zu => last u ⟨vu,zu⟩⟩⟩

namespace CommonTerminal

variable (S : CommonTerminal (D:=D) (v:=v) (z:=z))

theorem row_cases (M : MixedPair D v z) (free : ¬ D.HasCycleAtMost 6) (anti : RowAntichain D)
    {y : V} (sy : D.Adj S.s y) : (D.Adj v y ∧ ¬ D.Adj z y) ∨ beforeSink D v z B.e y := by
  rcases M.child_alternatives free anti S.vs sy with vy|hy
  · exact Or.inl ⟨vy,fun zy => S.missU y vy zy sy⟩
  · exact Or.inr (B.common_child S.vs S.zs hy sy).1

theorem first_child_before [Fintype V] (M : MixedPair D v z) (free : ¬ D.HasCycleAtMost 6)
    (anti : RowAntichain D) (ind : D.independenceAtMostFour) (J : B.ExitTerminal)
    {y h : V} (sy : D.Adj S.s y) (vy : D.Adj v y) (yh : D.Adj y h) (hh : neutralLayer D v z h) :
    beforeSink D v z B.e h := by
  rcases B.split hh with eq|k|c
  · exact ((B.sink_neutral_first M free anti ind vy).2.2 (eq ▸ yh)).elim
  · exact k
  · have from_z := (((within.edge S.zs).comp (within.edge sy)).comp (within.edge yh)).comp (within.edge c.2)
    exact ((from_z.comp (within.edge J.ej)).no_back free (by decide) J.jz).elim

end CommonTerminal

variable {B : MixedSpine D v z} {T : B.TailEndpoint}

private theorem rows_s_c [Fintype V] (M : MixedPair D v z) (free : ¬ D.HasCycleAtMost 6)
    (anti : RowAntichain D) (ind : D.independenceAtMostFour) (J : B.ExitTerminal)
    (S : CommonTerminal (D:=D) (v:=v) (z:=z)) (C : T.PacketTerminal)
    {y : V} (sy : D.Adj S.s y) (cy : D.Adj C.c y) : False := by
  rcases S.row_cases B M free anti sy with first|k
  · obtain ⟨h,yh,hh⟩ := M.has_common_neutral_child free anti first.1
    have kin := S.first_child_before B M free anti ind J sy first.1 yh hh
    have out := C.first_child_into M free anti ind cy first.1 yh hh
    exact kin.2.2.2 out.2
  · exact C.missK free k cy

/-- If the row of the last exit vertex avoided the second root's predecessors
of the first, six disjoint full rows would omit the first root. -/
theorem forced_third_return [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    (M : MixedPair D v z) (free : ¬ D.HasCycleAtMost 6) (anti : RowAntichain D)
    (ind : D.independenceAtMostFour) (J : B.ExitTerminal) (T : B.TailEndpoint) (C : T.PacketTerminal)
    (S : CommonTerminal (D:=D) (v:=v) (z:=z))
    (w : V → ℕ) (pos : ∀ x,0<w x) {d : ℕ}
    (row : ∀ x,d≤∑ y∈D.outNeighbors x,w y) (total : ∑ x,w x≤6*d) :
    ∃ i,D.Adj J.j i ∧ D.Adj z i ∧ D.Adj i v := by
  by_contra! no
  apply six_missing w row total v B.e T.t J.j z S.s C.c (pos v)
  · intro y
    let H := neutralLayer D v z y
    have hnv : H → ¬ D.Adj v y := fun h => h.1.2.1
    have hnz : H → ¬ D.Adj z y := fun h => h.2.2.1
    have hbc : H → ¬ D.Adj y z := fun h => h.2.2.2
    have e1 (ey : D.Adj B.e y) : ¬ D.Adj v y ∧ D.Adj y z ∧ ¬ D.Adj z y := by
      obtain ⟨va,yz⟩ := B.exit_only_to_z M free anti ind ey
      exact ⟨va.2.1,yz,M.terminal _ va⟩
    have t1 (ty : D.Adj T.t y) : H ∧ D.Adj y B.e := T.outputs_into M free anti ind ty
    have j1 (jy : D.Adj J.j y) : ¬ D.Adj B.e y ∧ ¬ H ∧ ¬ D.Adj v y :=
      ⟨fun ey => J.missJ y ey jy,fun hy => J.missH y hy jy,fun vy => J.missS y vy jy⟩
    have z1 := fun zy : D.Adj z y => M.second_cases zy
    have s1 (sy : D.Adj S.s y) : (D.Adj v y ∧ ¬ D.Adj z y) ∨ (H ∧ ¬ D.Adj y B.e) :=
      (S.row_cases B M free anti sy).imp id (fun k => ⟨k.1,k.2.2.2⟩)
    have c1 (cy : D.Adj C.c y) : (D.Adj v y ∨ H) ∧ ¬ D.Adj T.t y ∧ ¬(D.Adj v y ∧ D.Adj z y) :=
      ⟨C.row_cases M free cy,fun ty => C.missP y ty cy,fun h => C.missU M free anti ind h.1 h.2 cy⟩
    have sc := fun sy cy => rows_s_c M free anti ind J S C (y:=y) sy cy
    have jz := no y
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro ey
      rintro (ty|jy|zy|sy|cy)
      · exact hbc (t1 ty).1 (e1 ey).2.1
      · exact (j1 jy).1 ey
      · exact (e1 ey).2.2 zy
      · exact (s1 sy).elim (fun h => (e1 ey).1 h.1) (fun h => hbc h.1 (e1 ey).2.1)
      · exact (c1 cy).1.elim ((e1 ey).1) (fun h => hbc h (e1 ey).2.1)
    · intro ty
      rintro (jy|zy|sy|cy)
      · exact (j1 jy).2.1 (t1 ty).1
      · exact hnz (t1 ty).1 zy
      · exact (s1 sy).elim (fun h => hnv (t1 ty).1 h.1) (fun h => h.2 (t1 ty).2)
      · exact (c1 cy).2.1 ty
    · intro jy
      rintro (zy|sy|cy)
      · exact (z1 zy).elim (j1 jy).2.2 (jz jy zy)
      · exact (s1 sy).elim (fun h => (j1 jy).2.2 h.1) (fun h => (j1 jy).2.1 h.1)
      · exact (c1 cy).1.elim (j1 jy).2.2 (j1 jy).2.1
    · intro zy
      rintro (sy|cy)
      · exact (s1 sy).elim (fun h => h.2 zy) (fun h => hnz h.1 zy)
      · exact (c1 cy).1.elim (fun vy => (c1 cy).2.2 ⟨vy,zy⟩) (fun h => hnz h zy)
    · exact sc
  · have hT : ¬ D.Adj T.t v := fun tv => (T.outputs_into M free anti ind tv).1.1.1 rfl
    have hS := (within.edge S.vs).no_back free (by decide)
    have hC := C.vNear.no_back free (by decide)
    exact fun bad => bad.elim B.he.1.2.2 (fun h => h.elim hT (fun h => h.elim J.nv.2.2
      (fun h => h.elim M.neutral.2.2 (fun h => h.elim hS hC))))

/-- Once the third-step return is known, every first-layer child in H lies in K.
The second set of six disjoint rows is now forced. -/
theorem no_mixed_rows [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    (M : MixedPair D v z) (free : ¬ D.HasCycleAtMost 6) (anti : RowAntichain D)
    (ind : D.independenceAtMostFour) (J : B.ExitTerminal) (T : B.TailEndpoint) (C : T.PacketTerminal)
    {i : V} (ji : D.Adj J.j i) (iv : D.Adj i v)
    (w : V → ℕ) (pos : ∀ x,0<w x) {d : ℕ}
    (row : ∀ x,d≤∑ y∈D.outNeighbors x,w y) (total : ∑ x,w x≤6*d) : False := by
  have back : within D 3 B.e v := ((within.edge J.ej).comp (within.edge ji)).comp (within.edge iv)
  have noInto {s p : V} (vs : D.Adj v s) (pc : intoSink D v z B.e p) : ¬ D.Adj s p :=
    (((within.edge pc.2).comp back).comp (within.edge vs)).no_back free (by decide)
  have firstK {s h : V} (vs : D.Adj v s) (sh : D.Adj s h) (hh : neutralLayer D v z h) :
      beforeSink D v z B.e h := by
    rcases B.split hh with eq|k|c
    · exact ((B.sink_neutral_first M free anti ind vs).2.2 (eq ▸ sh)).elim
    · exact k
    · exact (noInto vs c sh).elim
  have missesFirst {s : V} (vs : D.Adj v s) : ¬ D.Adj C.c s := by
    intro cs
    obtain ⟨h,sh,hh⟩ := M.has_common_neutral_child free anti vs
    exact noInto vs (C.first_child_into M free anti ind cs vs sh hh) sh
  have cj : D.nonAdjacentPair C.c J.j :=
    ⟨fun eq => C.into.1.2.2.2 (eq.symm ▸ J.jz),
      ((within.edge J.jz).comp C.zNear).no_back free (by decide),J.missH _ C.into.1⟩
  have layer (s : V) (vs : D.Adj v s) : neutralLayer D C.c J.j s :=
    ⟨⟨fun eq => C.into.1.1.2.1 (eq.symm ▸ vs),missesFirst vs,noInto vs C.into⟩,
     ⟨fun eq => J.nv.2.1 (eq.symm ▸ vs),J.missS s vs,J.noSIn s vs⟩⟩
  obtain ⟨s,vs,last⟩ := neutral_subset_sink cj free ind (D.Adj v) layer (M.has_child anti v)
  have sK {y : V} (sy : D.Adj s y) : beforeSink D v z B.e y := by
    rcases M.child_alternatives free anti vs sy with vy|hh
    · exact (last y vy sy).elim
    · exact firstK vs sy hh
  apply six_missing w row total v v B.e J.j T.t C.c s (pos v)
  · intro y
    let H := neutralLayer D v z y
    let K := beforeSink D v z B.e y
    have hnv : H → ¬ D.Adj v y := fun h => h.1.2.1
    have hnz : H → ¬ D.Adj y z := fun h => h.2.2.2
    have kH : K → H ∧ ¬ D.Adj y B.e := fun h => ⟨h.1,h.2.2.2⟩
    have ee (ey : D.Adj B.e y) : ¬ D.Adj v y ∧ D.Adj y z :=
      ⟨(B.exit_only_to_z M free anti ind ey).1.2.1,(B.exit_only_to_z M free anti ind ey).2⟩
    have jj (jy : D.Adj J.j y) : ¬ D.Adj v y ∧ ¬ D.Adj B.e y ∧ ¬ H :=
      ⟨fun vy => J.missS y vy jy,fun ey => J.missJ y ey jy,fun hy => J.missH y hy jy⟩
    have tt (ty : D.Adj T.t y) : H ∧ D.Adj y B.e := T.outputs_into M free anti ind ty
    have cc (cy : D.Adj C.c y) : H ∧ ¬ K ∧ ¬ D.Adj T.t y :=
      ⟨(C.row_cases M free cy).resolve_left (fun vy => missesFirst vy cy),
       fun hk => C.missK free hk cy,fun ty => C.missP y ty cy⟩
    have ss : D.Adj s y → K := sK
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro vy
      rintro (ey|jy|ty|cy|sy)
      · exact (ee ey).1 vy
      · exact (jj jy).1 vy
      · exact hnv (tt ty).1 vy
      · exact hnv (cc cy).1 vy
      · exact hnv (kH (ss sy)).1 vy
    · intro ey
      rintro (jy|ty|cy|sy)
      · exact (jj jy).2.1 ey
      · exact hnz (tt ty).1 (ee ey).2
      · exact hnz (cc cy).1 (ee ey).2
      · exact hnz (kH (ss sy)).1 (ee ey).2
    · intro jy
      rintro (ty|cy|sy)
      · exact (jj jy).2.2 (tt ty).1
      · exact (jj jy).2.2 (cc cy).1
      · exact (jj jy).2.2 (kH (ss sy)).1
    · intro ty
      rintro (cy|sy)
      · exact (cc cy).2.2 ty
      · exact (kH (ss sy)).2 (tt ty).2
    · exact fun cy sy => (cc cy).2.1 (ss sy)
  · have e0 := B.he.1.2.2
    have j0 := J.nv.2.2
    have t0 : ¬ D.Adj T.t v := fun tv => (T.outputs_into M free anti ind tv).1.1.1 rfl
    have c0 := C.vNear.no_back free (by decide)
    have s0 := (within.edge vs).no_back free (by decide)
    rintro (h|h|h|h|h|h)
    · exact D.loopless v h
    · exact e0 h
    · exact j0 h
    · exact t0 h
    · exact c0 h
    · exact s0 h

end MixedSpine

/-- No mixed pair can occur in an actual weighted counterexample with positive
atom masses and an antichain of whole out-neighborhoods. -/
theorem no_mixed_pair [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    (M : MixedPair D v z) (free : ¬ D.HasCycleAtMost 6) (anti : RowAntichain D)
    (ind : D.independenceAtMostFour) (w : V → ℕ) (pos : ∀ x,0<w x) {d : ℕ}
    (row : ∀ x,d≤∑ y∈D.outNeighbors x,w y) (total : ∑ x,w x≤6*d) : False := by
  obtain ⟨B⟩ := M.spine free anti ind
  obtain ⟨J⟩ := B.exit_terminal M free anti ind
  obtain ⟨T⟩ := B.tail_endpoint free ind
  obtain ⟨C⟩ := T.packet_terminal M free anti ind
  obtain ⟨S⟩ := B.common_terminal M free anti ind
  obtain ⟨i,ji,_,iv⟩ := MixedSpine.forced_third_return M free anti ind J T C S w pos row total
  exact MixedSpine.no_mixed_rows M free anti ind J T C ji iv w pos row total

end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep
