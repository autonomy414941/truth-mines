module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceBoundaries

/-!
# Cycles across a subdivided triangular annulus

The six boundary paths of a three-face orientable collar make two disjoint
triangular rims joined by three spokes. Both boundary cycles and the mixed
cycles across two spokes are formed in the ambient graph.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

theorem mixed_two_spoke_cycle {V : Type*} {G : SimpleGraph V} {a b a' b' c' : V}
    (p : G.Walk a b) (q : G.Walk b' c') (r : G.Walk c' a')
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath)
    (hsB : G.Adj b b') (hsA : G.Adj a' a) (hab : a ≠ b)
    (hpq : p.support.Disjoint q.support) (hpr : p.support.Disjoint r.support)
    (hqr : ∀ x ∈ q.support, x ∈ r.support → x = c')
    (hLen : 3 ≤ p.length + q.length + r.length + 2) :
    HasCycleLength G (p.length + q.length + r.length + 2) := by
  let q' := SimpleGraph.Walk.cons hsB q
  let r' := r.append hsA.toWalk
  have ha := p.start_mem_support
  have hb := p.end_mem_support
  have hq' : q'.IsPath := SimpleGraph.Walk.IsPath.mk'
    (List.nodup_cons.2 ⟨(List.disjoint_left.1 hpq) hb, hq.support_nodup⟩)
  have hrSep : r.support.Disjoint hsA.toWalk.support.tail := by
    rw [List.disjoint_left]
    intro x hx hy
    have hxa : x = a := List.mem_singleton.mp hy
    exact List.disjoint_left.1 hpr ha (hxa ▸ hx)
  have hr' : r'.IsPath :=
    (SimpleGraph.Walk.isPath_append r hsA.toWalk).2 ⟨hr, hsA.isPath_toWalk.tail, hrSep⟩
  have hpq' : ∀ x ∈ p.support, x ∈ q'.support → x = b := by
    intro x hx hxq
    change x ∈ b :: q.support at hxq
    exact (List.mem_cons.1 hxq).elim id (fun hh => False.elim (List.disjoint_left.1 hpq hx hh))
  have hrSupp : r'.support = r.support ++ [a] := by
    rw [show r' = r.append hsA.toWalk by rfl, SimpleGraph.Walk.support_append]
    rfl
  have hqr' : ∀ x ∈ q'.support, x ∈ r'.support → x = c' := by
    intro x hxq hxr
    change x ∈ b :: q.support at hxq
    rw [hrSupp, List.mem_append, List.mem_singleton] at hxr
    rcases List.mem_cons.1 hxq with rfl | hxq
    · rcases hxr with h | h
      · exact False.elim (List.disjoint_left.1 hpr hb h)
      · exact False.elim (hab h.symm)
    · rcases hxr with h | rfl
      · exact hqr _ hxq h
      · exact False.elim (List.disjoint_left.1 hpq ha hxq)
  have hrp' : ∀ x ∈ r'.support, x ∈ p.support → x = a := by
    intro x hxr hxp
    rw [hrSupp, List.mem_append, List.mem_singleton] at hxr
    exact hxr.elim (fun hh => False.elim (List.disjoint_left.1 hpr hxp hh)) id
  have hs : p.length + q'.length + r'.length = p.length + q.length + r.length + 2 := by
    change p.length + (q.length + 1) + (r.append hsA.toWalk).length = _
    rw [SimpleGraph.Walk.length_append]
    have hn : hsA.toWalk.length = 1 := rfl
    omega
  obtain ⟨w, hw, hwLen⟩ := three_arc_boundary p q' r' hp hq' hr' hpq' hqr' hrp' (hs.symm ▸ hLen)
  exact ⟨a, w, hw, hwLen.trans hs⟩

structure ThreeArcRim {V : Type*} (G : SimpleGraph V) where
  a : V
  b : V
  c : V
  p : G.Walk a b
  q : G.Walk b c
  r : G.Walk c a
  hp : p.IsPath
  hq : q.IsPath
  hr : r.IsPath
  hab : a ≠ b
  hbc : b ≠ c
  hca : c ≠ a
  hpos : 0 < p.length ∧ 0 < q.length ∧ 0 < r.length
  hpq : ∀ x ∈ p.support, x ∈ q.support → x = b
  hqr : ∀ x ∈ q.support, x ∈ r.support → x = c
  hrp : ∀ x ∈ r.support, x ∈ p.support → x = a

namespace ThreeArcRim

variable {V : Type*} {G : SimpleGraph V} (A : ThreeArcRim G)

def vertices : List V := A.p.support ++ A.q.support ++ A.r.support

theorem forms_cycle : HasCycleLength G (A.p.length + A.q.length + A.r.length) := by
  obtain ⟨h1, h2, h3⟩ := A.hpos
  obtain ⟨w, hw, hl⟩ := three_arc_boundary A.p A.q A.r A.hp A.hq A.hr A.hpq A.hqr A.hrp (by omega)
  exact ⟨A.a, w, hw, hl⟩

private theorem member_p {x : V} (h : x ∈ A.p.support) : x ∈ A.vertices := by
  simp [vertices, h]

private theorem member_q {x : V} (h : x ∈ A.q.support) : x ∈ A.vertices := by
  simp [vertices, h]

private theorem member_r {x : V} (h : x ∈ A.r.support) : x ∈ A.vertices := by
  simp [vertices, h]

theorem mixed_p {B : ThreeArcRim G}
    (hSep : A.vertices.Disjoint B.vertices) (ha : G.Adj A.a B.a) (hb : G.Adj A.b B.b) :
    HasCycleLength G (A.p.length + B.q.length + B.r.length + 2) := by
  have hpr : A.p.support.Disjoint B.r.support :=
    List.disjoint_left.2 (fun _ hx hy => List.disjoint_left.1 hSep (A.member_p hx) (B.member_r hy))
  have hpq : A.p.support.Disjoint B.q.support :=
    List.disjoint_left.2 (fun _ hx hy => List.disjoint_left.1 hSep (A.member_p hx) (B.member_q hy))
  have hpos := A.hpos.1
  exact mixed_two_spoke_cycle A.p B.q B.r A.hp B.hq B.hr hb ha.symm A.hab hpq hpr B.hqr (by omega)

theorem mixed_q {B : ThreeArcRim G}
    (hSep : A.vertices.Disjoint B.vertices) (hb : G.Adj A.b B.b) (hc : G.Adj A.c B.c) :
    HasCycleLength G (A.q.length + B.r.length + B.p.length + 2) := by
  have hpr : A.q.support.Disjoint B.p.support :=
    List.disjoint_left.2 (fun _ hx hy => List.disjoint_left.1 hSep (A.member_q hx) (B.member_p hy))
  have hpq : A.q.support.Disjoint B.r.support :=
    List.disjoint_left.2 (fun _ hx hy => List.disjoint_left.1 hSep (A.member_q hx) (B.member_r hy))
  have hpos := A.hpos.2.1
  exact mixed_two_spoke_cycle A.q B.r B.p A.hq B.hr B.hp hc hb.symm A.hbc hpq hpr B.hrp (by omega)

theorem seven_seven_six_rim_lengths {B : ThreeArcRim G}
    (hSep : A.vertices.Disjoint B.vertices) (ha : G.Adj A.a B.a) (hb : G.Adj A.b B.b)
    (hc : G.Adj A.c B.c)
    (hNo3 : ¬ HasCycleLength G 3) (hNo4 : ¬ HasCycleLength G 4) (hNo8 : ¬ HasCycleLength G 8)
    (h0 : A.p.length + B.p.length = 5) (h1 : A.q.length + B.q.length = 5)
    (h2 : A.r.length + B.r.length = 4) :
    (A.p.length = 1 ∧ A.q.length = 4 ∧ A.r.length = 2 ∧
      B.p.length = 4 ∧ B.q.length = 1 ∧ B.r.length = 2) ∨
    (A.p.length = 4 ∧ A.q.length = 1 ∧ A.r.length = 2 ∧
      B.p.length = 1 ∧ B.q.length = 4 ∧ B.r.length = 2) := by
  have hbound : ∀ n, 3 ≤ n → HasCycleLength G n → 5 ≤ n ∧ n ≠ 8 := by
    intro n hn hcy
    refine ⟨?_, fun he => hNo8 (he ▸ hcy)⟩
    by_contra hh
    have he : n = 3 ∨ n = 4 := by omega
    rcases he with rfl | rfl
    · exact hNo3 hcy
    · exact hNo4 hcy
  have hbad : ∀ n, HasCycleLength G n → n ≠ 4 ∧ n ≠ 8 := by
    intro n hn
    exact ⟨fun h => hNo4 (h ▸ hn), fun h => hNo8 (h ▸ hn)⟩
  obtain ⟨ha0, ha1, ha2⟩ := A.hpos
  obtain ⟨hb0, hb1, hb2⟩ := B.hpos
  refine seven_seven_six_annulus_arcs _ _ _ _ _ _ ⟨ha0, ha1, ha2, hb0, hb1, hb2⟩ h0 h1 h2
    (hbound _ (by omega) A.forms_cycle) (hbound _ (by omega) B.forms_cycle)
    (hbad _ (A.mixed_p hSep ha hb)) ?_ (hbad _ (B.mixed_p hSep.symm ha.symm hb.symm)) ?_
  · simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hbad _ (A.mixed_q hSep hb hc)
  · simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hbad _ (B.mixed_q hSep.symm hb.symm hc.symm)

end ThreeArcRim
end TruthMines.Results.TriangleFreeToroidalDyadicCycles
