module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepMixed

/-!
# The terminal spine of a mixed pair

Write H for the vertices neutral to both roots and e for the unique H-sink.
The part K of H neutral to e is a transitive clique with a last point b; some
b → c → e lies in H. Every H-child of a common successor feeds b, not c.
The proof below operates on the actual ambient graph throughout.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep

variable {V : Type*} {D : Digraph V}

def within (D : Digraph V) (n : ℕ) (x y : V) : Prop := ∃ l,l.length≤n ∧ D.IsWalk x y l

namespace within

theorem refl (x : V) : within D 0 x x := ⟨[],by simp,rfl⟩

theorem edge {x y : V} (e : D.Adj x y) : within D 1 x y := ⟨[y],by simp,⟨e,rfl⟩⟩

theorem comp {n m : ℕ} {x y z : V} (xy : within D n x y) (yz : within D m y z) :
    within D (n+m) x z := by
  obtain ⟨l,hl,p⟩ := xy
  obtain ⟨k,hk,q⟩ := yz
  exact ⟨l++k,by simp; omega,p.append q⟩

theorem mono {n m : ℕ} {x y : V} (xy : within D n x y) (hm : n≤m) : within D m x y := by
  obtain ⟨l,hl,p⟩ := xy
  exact ⟨l,hl.trans hm,p⟩

theorem no_back {n : ℕ} {x y : V} (xy : within D n x y) (free : ¬ D.HasCycleAtMost 6)
    (short : n≤5) : ¬ D.Adj y x := by
  intro back
  obtain ⟨l,hl,p⟩ := xy
  have w := p.append (show D.IsWalk y x [x] from ⟨back,rfl⟩)
  obtain ⟨c,hc,cl⟩ := D.exists_isCycle_le_of_closedWalk rfl (by simp) w
  exact free ⟨c,hc,cl.trans (by simp; omega)⟩

end within

/-- A convenient predicate version of the existing finite-clique last-point theorem. -/
theorem last_of_comparable [Fintype V] (free : ¬ D.HasCycleAtMost 6)
    (P : V → Prop) (ne : ∃ x,P x) (cmp : ∀ x,P x → ∀ y,P y → x≠y → D.Adj x y ∨ D.Adj y x) :
    ∃ b,P b ∧ ∀ x,P x → x=b ∨ D.Adj x b := by
  classical
  let T := Finset.univ.filter P
  have mem (x : V) : x∈T ↔ P x := by simp [T]
  obtain ⟨a,ha⟩ := ne
  obtain ⟨b,hb,last⟩ := Digraph.exists_last_in_clique (D:=D) (fun h => free (h.mono (by decide)))
    T ⟨a,(mem a).2 ha⟩ (fun x hx y hy => cmp x ((mem x).1 hx) y ((mem y).1 hy))
  exact ⟨b,(mem b).1 hb,fun x hx => last x ((mem x).2 hx)⟩

def beforeSink (D : Digraph V) (v z e k : V) : Prop :=
  neutralLayer D v z k ∧ D.nonAdjacentPair e k

def intoSink (D : Digraph V) (v z e k : V) : Prop :=
  neutralLayer D v z k ∧ D.Adj k e

structure MixedSpine (D : Digraph V) (v z : V) where
  e : V
  b : V
  c : V
  he : neutralLayer D v z e
  hb : beforeSink D v z e b
  hc : intoSink D v z e c
  bc : D.Adj b c
  sink : ∀ x,neutralLayer D v z x → ¬ D.Adj e x
  reaches : ∀ x,neutralLayer D v z x → within D 3 x e
  far : ∀ u,D.Adj v u → D.Adj z u → ∀ a,neutralLayer D v z a → D.Adj u a → ¬ within D 2 a e
  complete : ∀ k,beforeSink D v z e k → ∀ j,beforeSink D v z e j → k≠j → D.Adj k j ∨ D.Adj j k
  last : ∀ k,beforeSink D v z e k → k=b ∨ D.Adj k b

namespace MixedPair

variable {v z : V} (M : MixedPair D v z)
include M

/-- The extremal-distance branch points and its last K-point are obtained
from a mixed pair, not supplied as auxiliary geometry hypotheses. -/
theorem spine [Fintype V] (free : ¬ D.HasCycleAtMost 6) (anti : RowAntichain D)
    (ind : D.independenceAtMostFour) : Nonempty (MixedSpine D v z) := by
  classical
  let H := D.induce (neutralLayer D v z)
  let W := {x : V // neutralLayer D v z x}
  obtain ⟨e,sink,unique,reach,exact3⟩ := M.unique_sink_exact_three free anti ind
  have snk (x : V) (hx : neutralLayer D v z x) : ¬ D.Adj e.val x := sink ⟨x,hx⟩
  have far (u : V) (vu : D.Adj v u) (zu : D.Adj z u) (a : V)
      (ha : neutralLayer D v z a) (ua : D.Adj u a) : ¬ within D 2 a e.val := by
    rintro ⟨l,len,path⟩
    have lo := (exact3 u vu zu ⟨a,ha⟩ ua).2 l path
    omega
  have inK (a : V) (ha : neutralLayer D v z a) (dist : ¬ within D 2 a e.val) :
      beforeSink D v z e.val a := by
    refine ⟨ha,?_,snk a ha,fun ae => dist ((within.edge ae).mono (by decide))⟩
    intro eq
    exact dist (eq ▸ (within.refl (D:=D) e.val).mono (by decide))
  obtain ⟨u,vu,zu⟩ := M.shared
  obtain ⟨a,ua,ha⟩ := M.has_common_neutral_child free anti vu
  let K := beforeSink D v z e.val
  have cmp (x : V) (hx : K x) (y : V) (hy : K y) (ne : x≠y) : D.Adj x y ∨ D.Adj y x := by
    by_contra! no
    let xx : W := ⟨x,hx.1⟩
    let yy : W := ⟨y,hy.1⟩
    have lift (x y : W) (n : D.nonAdjacentPair x.val y.val) : H.nonAdjacentPair x y :=
      ⟨fun eq => n.1 (congrArg Subtype.val eq),n.2⟩
    exact neutralLayer_alpha_two M.neutral ind e xx yy (lift e xx hx.2)
      (lift e yy hy.2) (lift xx yy ⟨ne,no⟩)
  obtain ⟨b,hb,last⟩ := last_of_comparable free K ⟨a,inK a ha (far u vu zu a ha ua)⟩ cmp
  let bb : W := ⟨b,hb.1⟩
  have hasChild : ∃ c : W, H.Adj bb c := by
    by_contra! none
    have eq := unique bb none
    exact hb.2.1 (congrArg Subtype.val eq).symm
  obtain ⟨c,bc⟩ := hasChild
  have bce : D.Adj b c.val := bc
  have ce : D.Adj c.val e.val := by
    by_contra no
    have ec : e.val≠c.val := by rintro eq; exact hb.2.2.2 (eq ▸ bc)
    have ck : K c.val := ⟨c.property,ec,snk _ c.property,no⟩
    rcases last c.val ck with eq|back
    · rw [eq] at bce; exact D.loopless b bce
    · exact (within.edge back).no_back free (by decide) bc
  refine ⟨⟨e.val,b,c.val,e.property,hb,⟨c.property,ce⟩,bc,snk,?_,far,cmp,last⟩⟩
  intro x hx
  obtain ⟨l,le,walk⟩ := reach ⟨x,hx⟩
  exact ⟨l.map Subtype.val,by simpa using le,walk.map Subtype.val (fun _ _ h => h)⟩

end MixedPair

namespace MixedSpine

variable {v z : V} (B : MixedSpine D v z)

theorem split {x : V} (hx : neutralLayer D v z x) :
    x=B.e ∨ beforeSink D v z B.e x ∨ intoSink D v z B.e x := by
  by_cases eq : x=B.e
  · exact Or.inl eq
  by_cases edge : D.Adj x B.e
  · exact Or.inr (Or.inr ⟨hx,edge⟩)
  · exact Or.inr (Or.inl ⟨hx,Ne.symm eq,B.sink x hx,edge⟩)

theorem far_point {a : V} (ha : neutralLayer D v z a) (far : ¬ within D 2 a B.e) :
    beforeSink D v z B.e a ∧ D.Adj a B.b ∧ ∀ x,intoSink D v z B.e x → ¬ D.Adj a x := by
  have ak : beforeSink D v z B.e a := by
    rcases B.split ha with eq|h|h
    · exact (far (eq ▸ (within.refl (D:=D) a).mono (by decide))).elim
    · exact h
    · exact (far ((within.edge h.2).mono (by decide))).elim
  have bc := (within.edge B.bc).comp (within.edge B.hc.2)
  refine ⟨ak,(B.last a ak).resolve_left (fun eq => far (eq.symm ▸ bc)),?_⟩
  intro x hx ax
  exact far ((within.edge ax).comp (within.edge hx.2))

theorem common_child {u a : V} (vu : D.Adj v u) (zu : D.Adj z u) (ha : neutralLayer D v z a)
    (ua : D.Adj u a) : beforeSink D v z B.e a ∧ D.Adj a B.b ∧
      ∀ x,intoSink D v z B.e x → ¬ D.Adj a x :=
  B.far_point ha (B.far u vu zu a ha ua)

end MixedSpine
end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep
