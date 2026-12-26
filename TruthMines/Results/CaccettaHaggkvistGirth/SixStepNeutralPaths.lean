module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepIndependenceFour
public import TruthMines.Results.CaccettaHaggkvistGirth.RootedDeficit

/-!
# Routes to a sink in a common neutral layer

Two neutral roots leave independence at most two in their common neutral
layer. Such a layer is acyclic in girth at least seven. Moreover, every
vertex reaches some sink by at most three edges *inside that layer*.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep

variable {V : Type*} {D : Digraph V}

/-- In an acyclic digraph, a positive walk establishes distinct endpoints and
precludes an arc from its final vertex back to its initial one. -/
private theorem strict_walk {p q : V} {l : List V} (acyc : D.IsAcyclic)
    (h : D.IsWalk p q l) (hp : l≠[]) : p≠q ∧ ¬ D.Adj q p := by
  have reject {z : V} {k : List V} (w : D.IsWalk z z k) (ne : k≠[]) : False := by
    obtain ⟨c,hc,_⟩ := D.exists_isCycle_le_of_closedWalk rfl ne w
    exact acyc _ hc
  constructor
  · rintro rfl; exact reject h hp
  · intro e; exact reject (h.append (show D.IsWalk q p [p] from ⟨e,rfl⟩)) (by simp)

/-- A shortest path cannot use four edges: its positions 0,2,4 would form
an independent triple. This works in every acyclic alpha-two digraph. -/
theorem short_path_of_alpha_two (acyc : D.IsAcyclic) (ind : D.noIndependentThree)
    {x y : V} (reach : D.walkReaches x y) : ∃ l, l.length≤3 ∧ D.IsWalk x y l := by
  classical
  obtain ⟨l0,hw0⟩ := reach
  have ex : ∃ n : ℕ, ∃ l : List V, l.length=n ∧ D.IsWalk x y l := ⟨_,l0,rfl,hw0⟩
  obtain ⟨l,hlen,hw⟩ := Nat.find_spec ex
  have minimal (k : List V) (hk : D.IsWalk x y k) : l.length≤k.length :=
    hlen.trans_le (Nat.find_min' ex ⟨k,rfl,hk⟩)
  by_cases hsmall : l.length≤3
  · exact ⟨l,hsmall,hw⟩
  · exfalso
    rcases l with _|⟨p,l⟩
    · simp at hsmall
    rcases l with _|⟨q,l⟩
    · simp at hsmall
    rcases l with _|⟨r,l⟩
    · simp at hsmall
    rcases l with _|⟨s,l⟩
    · simp at hsmall
    obtain ⟨hxp,hpq,hqr,hrs,hsy⟩ := hw
    have xq := strict_walk acyc (show D.IsWalk x q [p,q] from ⟨hxp,hpq,rfl⟩) (by simp)
    have xs := strict_walk acyc (show D.IsWalk x s [p,q,r,s] from ⟨hxp,hpq,hqr,hrs,rfl⟩) (by simp)
    have qs := strict_walk acyc (show D.IsWalk q s [r,s] from ⟨hqr,hrs,rfl⟩) (by simp)
    apply ind x q s
    · refine ⟨xq.1,?_,xq.2⟩
      intro e
      have hh := minimal (q::r::s::l) ⟨e,hqr,hrs,hsy⟩
      simp at hh <;> omega
    · refine ⟨xs.1,?_,xs.2⟩
      intro e
      have hh := minimal (s::l) ⟨e,hsy⟩
      simp at hh <;> omega
    · refine ⟨qs.1,?_,qs.2⟩
      intro e
      have hh := minimal (p::q::s::l) ⟨hxp,hpq,e,hsy⟩
      simp at hh <;> omega

theorem acyclic_of_alpha_two (free : ¬ D.HasCycleAtMost 6) (ind : D.noIndependentThree) :
    D.IsAcyclic := by
  intro c hc
  exact free ((hasCycleAtMost_five_of_noIndependentThree ind ⟨c,hc⟩).mono (by decide))

/-- Every given vertex reaches *an actual sink of the entire graph*, not just
of a truncated search tree, by at most three edges. -/
theorem reachable_sink_alpha_two [Fintype V] (free : ¬ D.HasCycleAtMost 6)
    (ind : D.noIndependentThree) (x : V) : ∃ e : V, (∀ v, ¬ D.Adj e v) ∧
      ∃ l, l.length≤3 ∧ D.IsWalk x e l := by
  classical
  let W := {v : V // D.walkReaches x v}
  let H := D.induce (D.walkReaches x)
  let _ : Nonempty W := ⟨⟨x,[],rfl⟩⟩
  have acyc := acyclic_of_alpha_two free ind
  obtain ⟨e,he⟩ := H.exists_outDegree_eq_zero_of_isAcyclic (acyc.induce _)
  refine ⟨e.val,?_,short_path_of_alpha_two acyc ind e.property⟩
  intro p ep
  obtain ⟨l,hl⟩ := e.property
  let t : W := ⟨p,⟨l++[p],hl.append (show D.IsWalk e.val p [p] from ⟨ep,rfl⟩)⟩⟩
  have hpos := Finset.card_pos.mpr (show (H.outNeighbors e).Nonempty from
    ⟨t,mem_outNeighbors.mpr (show H.Adj e t from ep)⟩)
  change 0<H.outDegree e at hpos
  omega

/-- The common neutral layer of two distinct nonadjacent roots. -/
def neutralLayer (D : Digraph V) (p q : V) (v : V) : Prop :=
  D.nonAdjacentPair p v ∧ D.nonAdjacentPair q v

theorem neutralLayer_alpha_two {p q : V} (hpq : D.nonAdjacentPair p q)
    (h4 : D.independenceAtMostFour) :
    (D.induce (neutralLayer D p q)).noIndependentThree := by
  classical
  let W := {v : V // neutralLayer D p q v}
  let G := D.induce (neutralLayer D p q)
  have lift (v w : W) (h : G.nonAdjacentPair v w) : D.nonAdjacentPair v.val w.val :=
    ⟨fun he => h.1 (Subtype.ext he),h.2⟩
  intro a b c hab hac hbc
  have ab := lift a b hab
  have ac := lift a c hac
  have bc := lift b c hbc
  obtain ⟨pa,qa⟩ := a.property
  obtain ⟨pb,qb⟩ := b.property
  obtain ⟨pc,qc⟩ := c.property
  have bound := h4 ({p,q,a.val,b.val,c.val} : Finset V) (by
    intro u hu v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl|rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl|rfl <;>
      first | exact D.loopless _ | exact hpq.2.1 | exact hpq.2.2
            | exact pa.2.1 | exact pa.2.2 | exact pb.2.1 | exact pb.2.2
            | exact pc.2.1 | exact pc.2.2 | exact qa.2.1 | exact qa.2.2
            | exact qb.2.1 | exact qb.2.2 | exact qc.2.1 | exact qc.2.2
            | exact ab.2.1 | exact ab.2.2 | exact ac.2.1 | exact ac.2.2
            | exact bc.2.1 | exact bc.2.2)
  simp [hpq.1,pa.1,pb.1,pc.1,qa.1,qb.1,qc.1,ab.1,ac.1,bc.1] at bound

/-- The short path here lies entirely among vertices neutral to both roots. -/
theorem neutralLayer_reachable_sink [Fintype V] {p q : V} (hpq : D.nonAdjacentPair p q)
    (free : ¬ D.HasCycleAtMost 6) (h4 : D.independenceAtMostFour)
    (a : {v : V // neutralLayer D p q v}) :
    let G := D.induce (neutralLayer D p q)
    ∃ e, (∀ v, ¬ G.Adj e v) ∧ ∃ l, l.length≤3 ∧ G.IsWalk a e l := by
  classical
  exact reachable_sink_alpha_two (fun hc => free (hasCycleAtMost_of_induce hc))
    (neutralLayer_alpha_two hpq h4) a

/-- A subset of a common neutral layer also has independence at most two. -/
theorem neutral_subset_alpha_two {p q : V} (pq : D.nonAdjacentPair p q)
    (h4 : D.independenceAtMostFour) (P : V → Prop)
    (sub : ∀ a,P a → neutralLayer D p q a) : (D.induce P).noIndependentThree := by
  let f := fun x : {a // P a} => (⟨x.val,sub x.val x.property⟩ : {a // neutralLayer D p q a})
  have transfer {a b : {v // P v}} (h : (D.induce P).nonAdjacentPair a b) :
      (D.induce (neutralLayer D p q)).nonAdjacentPair (f a) (f b) :=
    ⟨fun he => h.1 (Subtype.ext (congrArg (fun z : {a // neutralLayer D p q a} => z.val) he)),h.2⟩
  intro a b c ab ac bc
  exact neutralLayer_alpha_two pq h4 (f a) (f b) (f c) (transfer ab) (transfer ac) (transfer bc)

theorem neutral_subset_sink [Fintype V] {p q : V} (pq : D.nonAdjacentPair p q)
    (free : ¬ D.HasCycleAtMost 6) (h4 : D.independenceAtMostFour) (P : V → Prop)
    (sub : ∀ a,P a → neutralLayer D p q a) (nonempty : ∃ a,P a) :
    ∃ t, P t ∧ ∀ a,P a → ¬ D.Adj t a := by
  classical
  obtain ⟨a,ha⟩ := nonempty
  have no : ¬ (D.induce P).HasCycleAtMost 6 := fun hc => free (hasCycleAtMost_of_induce hc)
  obtain ⟨e,he,_⟩ := reachable_sink_alpha_two no (neutral_subset_alpha_two pq h4 P sub) ⟨a,ha⟩
  exact ⟨e.val,e.property,fun y hy => he ⟨y,hy⟩⟩

end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep
