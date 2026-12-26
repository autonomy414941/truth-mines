/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Native vertex and edge counting for Wigner trace walks

The underlying graph of a cyclic word is the actual graph of its
distinct vertices and unordered traversed edges. Maximal vertex count
forces a tree and hence reversed traversals of each bridge. The same
argument for two cycles sharing an edge controls the covariance.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset Equiv
open scoped BigOperators

namespace TruthMines.Core.Probability.Wigner

variable {α β : Type*} [Fintype α] [Fintype β]

abbrev WalkVertex (x : α → β) := Set.range x

def walkVertex (x : α → β) (i : α) : WalkVertex x := ⟨x i,⟨i,rfl⟩⟩

theorem walkVertex_surjective (x : α → β) : Function.Surjective (walkVertex x) :=
  fun ⟨v,⟨i,hi⟩⟩ => ⟨i,Subtype.ext hi⟩

/-- The actual unordered edge, including a loop when successive vertices
coincide. Graph edges themselves exclude loops. -/
def walkEdge (γ : Equiv.Perm α) (x : α → β) (i : α) : Sym2 (WalkVertex x) :=
  s(walkVertex x i,walkVertex x (γ i))

def walkEdges (γ : Equiv.Perm α) (x : α → β) : Finset (Sym2 (WalkVertex x)) := by
  classical
  exact univ.image (walkEdge γ x)

def edgeFiber (γ : Equiv.Perm α) (x : α → β) (e : Sym2 (WalkVertex x)) : Finset α := by
  classical
  exact univ.filter (fun i => walkEdge γ x i=e)

def edgeMultiplicity (γ : Equiv.Perm α) (x : α → β) (e : Sym2 (WalkVertex x)) : ℕ :=
  (edgeFiber γ x e).card

theorem mem_edgeFiber (γ : Perm α) (x : α→β) (e : Sym2 (WalkVertex x)) (i : α) :
    i∈edgeFiber γ x e ↔ walkEdge γ x i=e := by
  classical
  simp [edgeFiber]

theorem mem_walkEdges_iff (γ : Perm α) (x : α→β) (e : Sym2 (WalkVertex x)) :
    e∈walkEdges γ x ↔ ∃ i,walkEdge γ x i=e := by
  classical
  simp [walkEdges]

theorem walkEdges_mem (γ : Equiv.Perm α) (x : α → β) (i : α) :
    walkEdge γ x i∈walkEdges γ x := by
  classical
  simp [walkEdges]

theorem walkEdge_eq_iff (γ : Equiv.Perm α) (x : α → β) (i j : α) :
    walkEdge γ x i=walkEdge γ x j ↔
      (x i=x j ∧ x (γ i)=x (γ j)) ∨ (x i=x (γ j) ∧ x (γ i)=x j) := by
  simp [walkEdge,walkVertex,Sym2.eq_iff]

/-- Summing the sizes of the actual fibers counts every directed step. -/
theorem sum_edgeMultiplicity (γ : Equiv.Perm α) (x : α → β) :
    ∑ e∈walkEdges γ x, edgeMultiplicity γ x e = Fintype.card α := by
  classical
  unfold walkEdges edgeMultiplicity edgeFiber
  rw [← Finset.card_eq_sum_card_image (walkEdge γ x) univ,card_univ]

theorem twice_edges_le (γ : Equiv.Perm α) (x : α → β)
    (h : ∀ e∈walkEdges γ x,2≤edgeMultiplicity γ x e) :
    2*(walkEdges γ x).card ≤ Fintype.card α := by
  calc
    2*(walkEdges γ x).card = ∑ e∈walkEdges γ x,(2:ℕ) := by simp [sum_const,mul_comm]
    _ ≤ ∑ e∈walkEdges γ x,edgeMultiplicity γ x e := sum_le_sum h
    _ = _ := sum_edgeMultiplicity γ x

theorem multiplicity_eq_two_of_max (γ : Equiv.Perm α) (x : α → β)
    (h : ∀ e∈walkEdges γ x,2≤edgeMultiplicity γ x e)
    (hmax : 2*(walkEdges γ x).card=Fintype.card α)
    (e : Sym2 (WalkVertex x)) (he : e∈walkEdges γ x) :
    edgeMultiplicity γ x e=2 := by
  classical
  have h₀ : ∑ e∈walkEdges γ x,(2:ℕ)=∑ e∈walkEdges γ x,edgeMultiplicity γ x e := by
    calc
      _ = 2*(walkEdges γ x).card := by simp [sum_const,mul_comm]
      _ = Fintype.card α := hmax
      _ = _ := (sum_edgeMultiplicity γ x).symm
  by_contra! hn
  have hlt := (h e he).lt_of_ne (Ne.symm hn)
  exact (ne_of_lt (sum_lt_sum h ⟨e,he,hlt⟩)) h₀

/-- The graph of the actual distinct vertices and actual traversed edges. -/
def walkGraph (γ : Equiv.Perm α) (x : α → β) : SimpleGraph (WalkVertex x) :=
  SimpleGraph.fromEdgeSet (Set.range (walkEdge γ x))

theorem walkGraph_step (γ : Equiv.Perm α) (x : α → β) (i : α) :
    (walkGraph γ x).Reachable (walkVertex x i) (walkVertex x (γ i)) := by
  by_cases h : walkVertex x i=walkVertex x (γ i)
  · rw [h]
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj
      (s:=Set.range (walkEdge γ x))).mpr ⟨⟨i,rfl⟩,h⟩)

theorem walkGraph_reachable_of_sameCycle (γ : Equiv.Perm α) (x : α → β) {i j : α}
    (h : γ.SameCycle i j) :
    (walkGraph γ x).Reachable (walkVertex x i) (walkVertex x j) := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact ih.trans (walkGraph_step γ x _)

theorem walkGraph_connected_of_cycle (γ : Equiv.Perm α) (x : α → β)
    (hne : Nonempty α) (h : ∀ i j : α,γ.SameCycle i j) : (walkGraph γ x).Connected := by
  obtain ⟨i⟩ := hne
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨walkVertex x i,?_⟩
  intro v
  obtain ⟨j,rfl⟩ := walkVertex_surjective x v
  exact walkGraph_reachable_of_sameCycle γ x (h i j)

/-- Two separate cycles which have a vertex in common are connected as
a combined graph. This includes two cycles sharing an unordered edge. -/
theorem walkGraph_connected_of_two (γ : Equiv.Perm α) (x : α → β)
    (i j : α) (hij : x i=x j)
    (h : ∀ k : α,γ.SameCycle i k ∨ γ.SameCycle j k) :
    (walkGraph γ x).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨walkVertex x i,?_⟩
  intro v
  obtain ⟨k,rfl⟩ := walkVertex_surjective x v
  rcases h k with hk|hk
  · exact walkGraph_reachable_of_sameCycle γ x hk
  · rw [show walkVertex x i=walkVertex x j from Subtype.ext hij]
    exact walkGraph_reachable_of_sameCycle γ x hk

theorem walkGraph_edge_subset (γ : Equiv.Perm α) (x : α → β) :
    (walkGraph γ x).edgeSet ⊆ ↑(walkEdges γ x) := by
  classical
  simp [walkGraph,walkEdges,SimpleGraph.edgeSet_fromEdgeSet]

theorem walkVertex_card_le (γ : Equiv.Perm α) (x : α → β)
    (hc : (walkGraph γ x).Connected) :
    Nat.card (WalkVertex x) ≤ (walkEdges γ x).card+1 := by
  classical
  letI : Fintype (WalkVertex x) := Fintype.ofFinite _
  letI : Fintype (walkGraph γ x).edgeSet := Fintype.ofFinite _
  let f : (walkGraph γ x).edgeSet → walkEdges γ x :=
    fun e => ⟨e.val,walkGraph_edge_subset γ x e.prop⟩
  have hi : Function.Injective f := fun a b h => Subtype.ext (congrArg (fun z : walkEdges γ x => z.val) h)
  have he := Fintype.card_le_of_injective f hi
  have h := hc.card_vert_le_card_edgeSet_add_one
  rw [Fintype.card_coe] at he
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  rw [Nat.card_eq_fintype_card]
  omega

/-- Equality in the vertex bound implies a tree; every traversed edge
is an actual (non-loop) edge. -/
theorem walkGraph_tree_of_max (γ : Equiv.Perm α) (x : α → β)
    (hc : (walkGraph γ x).Connected)
    (hmax : Nat.card (WalkVertex x) = (walkEdges γ x).card+1) :
    (walkGraph γ x).IsTree ∧ ∀ i,walkEdge γ x i∈(walkGraph γ x).edgeSet := by
  classical
  letI : Fintype (WalkVertex x) := Fintype.ofFinite _
  letI : Fintype (walkGraph γ x).edgeSet := Fintype.ofFinite _
  let f : (walkGraph γ x).edgeSet → walkEdges γ x :=
    fun e => ⟨e.val,walkGraph_edge_subset γ x e.prop⟩
  have hi : Function.Injective f := fun a b h => Subtype.ext (congrArg (fun z : walkEdges γ x => z.val) h)
  have he := Fintype.card_le_of_injective f hi
  have h := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  rw [Nat.card_eq_fintype_card] at hmax
  have hcard : Fintype.card (walkGraph γ x).edgeSet=Fintype.card (walkEdges γ x) := by
    simp only [Fintype.card_coe] at he ⊢
    omega
  have hs := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hcard⟩
  refine ⟨SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hc,?_⟩,?_⟩
  · rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,hmax,hcard,Fintype.card_coe]
  · intro i
    obtain ⟨e,he'⟩ := hs.surjective ⟨walkEdge γ x i,walkEdges_mem γ x i⟩
    have hval : e.val=walkEdge γ x i := congrArg Subtype.val he'
    exact hval ▸ e.prop

theorem walkGraph_step_avoid (γ : Equiv.Perm α) (x : α → β) (i : α)
    (e : Sym2 (WalkVertex x)) (hne : walkEdge γ x i≠e) :
    ((walkGraph γ x).deleteEdges {e}).Reachable (walkVertex x i) (walkVertex x (γ i)) := by
  by_cases h : walkVertex x i=walkVertex x (γ i)
  · rw [h]
  · apply SimpleGraph.Adj.reachable
    apply SimpleGraph.deleteEdges_adj.mpr
    exact ⟨(SimpleGraph.fromEdgeSet_adj (s:=Set.range (walkEdge γ x))).mpr
      ⟨⟨i,rfl⟩,h⟩,by simpa [walkEdge] using hne⟩

/-- A closed cycle containing a tree edge must traverse that edge in the
opposite direction as well. The map of positions allows either one trace
or one of the two cycles in a larger combined graph. The proof balances
the integer indicator of the component after deleting the bridge. -/
theorem walk_bridge_reverse (γ : Equiv.Perm α) (x : α → β)
    (ht : (walkGraph γ x).IsTree) {κ : Type*} [Fintype κ]
    (φ : κ→α) (δ : Equiv.Perm κ) (hφ : ∀ j,γ (φ j)=φ (δ j))
    (i : κ) (he : walkEdge γ x (φ i)∈(walkGraph γ x).edgeSet) :
    ∃ j : κ, x (φ j)=x (γ (φ i)) ∧ x (γ (φ j))=x (φ i) := by
  classical
  let u := walkVertex x (φ i)
  let v := walkVertex x (γ (φ i))
  let e := walkEdge γ x (φ i)
  let H := (walkGraph γ x).deleteEdges {e}
  have hAdj : (walkGraph γ x).Adj u v := by exact he
  have hbridge : (walkGraph γ x).IsBridge e :=
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic) hAdj
  have hsep : ¬ H.Reachable u v := hbridge
  let c (z : WalkVertex x) : ℤ := if H.Reachable u z then 1 else 0
  have cu : c u=1 := if_pos SimpleGraph.Reachable.rfl
  have cv : c v=0 := if_neg hsep
  let d (j : κ) : ℤ := c (walkVertex x (γ (φ j)))-c (walkVertex x (φ j))
  have hd : (∑ j,d j)=0 := by
    unfold d
    rw [sum_sub_distrib]
    simp_rw [hφ]
    rw [← Equiv.sum_comp δ (fun j => c (walkVertex x (φ j))),sub_self]
  have hdi : d i = -1 := by
    change c v-c u = _
    rw [cu,cv]
    norm_num
  by_contra! hn
  have hnpos (j : κ) : d j≤0 := by
    by_cases hej : walkEdge γ x (φ j)=e
    · rcases (walkEdge_eq_iff γ x (φ j) (φ i)).mp hej with hf|hr
      · unfold d
        rw [show walkVertex x (φ j)=u from Subtype.ext hf.1,
          show walkVertex x (γ (φ j))=v from Subtype.ext hf.2,cu,cv]
        norm_num
      · exact False.elim (hn j hr.1 hr.2)
    · have hr := walkGraph_step_avoid γ x (φ j) e hej
      have heq : H.Reachable u (walkVertex x (φ j)) ↔
          H.Reachable u (walkVertex x (γ (φ j))) :=
        ⟨fun h=>h.trans hr,fun h=>h.trans hr.symm⟩
      unfold d c
      rw [heq,sub_self]
  have hsum : (∑ j,d j)≤-1 := by
    rw [← sum_erase_add univ d (mem_univ i),hdi]
    have hx : (∑ j ∈ univ.erase i,d j) ≤ 0 := sum_nonpos (fun j _=>hnpos j)
    omega
  omega

/-- A uniform polynomial bound on assignments of a fixed finite set
of positions using at most v distinct vertices, obtained by factoring
through Fin v. -/
theorem small_image_card_le (N v : ℕ) (hN : 0<N) :
    Nat.card {x : α→Fin N // Nat.card (Set.range x)≤v} ≤
      v^(Fintype.card α)*N^v := by
  classical
  let Y := {x : α→Fin N // Nat.card (Set.range x)≤v}
  letI : Fintype Y := Fintype.ofFinite _
  let f : ((α→Fin v)×(Fin v→Fin N)) → Y := fun p =>
    ⟨p.2∘p.1,by
      letI : Fintype (Set.range (p.2∘p.1)) := Fintype.ofFinite _
      letI : Fintype (Set.range p.2) := Fintype.ofFinite _
      let g : Set.range (p.2∘p.1) → Set.range p.2 :=
        fun z => ⟨z.val,by obtain ⟨a,ha⟩ := z.prop; exact ⟨p.1 a,ha⟩⟩
      have hi : Function.Injective g := fun a b h => Subtype.ext (congrArg (fun z : Set.range p.2 => z.val) h)
      have h := (Fintype.card_le_of_injective g hi).trans (Fintype.card_range_le p.2)
      simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using h⟩
  have hf : Function.Surjective f := by
    intro x
    letI : Fintype (Set.range x.val) := Fintype.ofFinite _
    let q := Fintype.equivFin (Set.range x.val)
    have hb : Fintype.card (Set.range x.val) ≤ v := by
      simpa only [Nat.card_eq_fintype_card] using x.prop
    let a (i : α) : Fin v := ⟨(q (walkVertex x.val i)).val,
      (q (walkVertex x.val i)).isLt.trans_le hb⟩
    let b (j : Fin v) : Fin N := if hj : j.val<Fintype.card (Set.range x.val) then
      (q.symm ⟨j.val,hj⟩).val else ⟨0,hN⟩
    refine ⟨(a,b),Subtype.ext ?_⟩
    funext i
    change b (a i)=x.val i
    dsimp only [b,a]
    rw [dif_pos (q (walkVertex x.val i)).isLt]
    exact congrArg Subtype.val (q.symm_apply_apply (walkVertex x.val i))
  have h := Fintype.card_le_of_surjective f hf
  simpa [Y,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_prod] using h

end TruthMines.Core.Probability.Wigner
end
