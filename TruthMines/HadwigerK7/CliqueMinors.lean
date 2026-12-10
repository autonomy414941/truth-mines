module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.Basic

/-!
# Clique Minor Models, Connected-Bag Quotients, and Minor-Critical Reductions

Foundational graph-minor infrastructure on Mathlib's `SimpleGraph V` for chromatic bounds on
`K_7`-minor-free graphs—covering both Hadwiger's conjecture at `t = 7` (`6`-colorability of
`K_7`-minor-free graphs, equivalent to nonexistence of `7`-minor-critical `K_7`-minor-free graphs)
and the open relaxed `7`-colorability threshold studied by Rolek, Song, and Thomas
(`arXiv:2208.07335`, equivalent to nonexistence of `8`-minor-critical `K_7`-minor-free graphs):

1. `CliqueMinorModel G t` and `HasCliqueMinor G t`: standard connected-branch-set
   clique minor models using Mathlib's `(G.induce (branch i)).Connected`, with
   monotonicity under order, subgraph inclusion, induced subgraphs, cliques,
   equivalences, and vertex-cardinality bounds.
2. `bagQuotient G P` and `hasCliqueMinor_of_bagQuotient`: contracting pairwise-disjoint
   connected vertex bags `P : W → Set V` preserves `K_t`-minor-freeness; any clique
   minor of any spanning subgraph of `bagQuotient G P` lifts to a clique minor of `G`.
3. `IsMinorCritical G k` and `exists_minorCritical_of_not_colorable`: unconditional
   finite-descent theorem proving that every finite non-`(k - 1)`-colorable
   `K_r`-minor-free graph reduces to a finite `k`-minor-critical `K_r`-minor-free
   graph on `Fin n`, establishing exact equivalence between `(k - 1)`-colorability of
   `K_r`-minor-free graphs and absence of `k`-minor-critical `K_r`-minor-free graphs.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.HadwigerK7

open SimpleGraph

section InducedConnectedBridge

/-- Relation of single-step adjacency inside a vertex subset `S`. -/
def AdjInSet {V : Type*} (G : SimpleGraph V) (S : Set V) (u v : V) : Prop :=
  G.Adj u v ∧ u ∈ S ∧ v ∈ S

lemma adjInSet_symm {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : V}
    (h : AdjInSet G S u v) : AdjInSet G S v u :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

lemma reflTransGen_adjInSet_symm {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : V}
    (h : Relation.ReflTransGen (AdjInSet G S) u v) :
    Relation.ReflTransGen (AdjInSet G S) v u := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (adjInSet_symm hstep)).trans ih

lemma reflTransGen_adjInSet_mono {V : Type*} {G G' : SimpleGraph V} {S S' : Set V}
    (hG : G ≤ G') (hS : S ⊆ S') {u v : V}
    (h : Relation.ReflTransGen (AdjInSet G S) u v) :
    Relation.ReflTransGen (AdjInSet G' S') u v := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
      exact ih.tail ⟨hG hstep.1, hS hstep.2.1, hS hstep.2.2⟩

private lemma walk_induce_to_reflTransGen {V : Type*} {G : SimpleGraph V} {S : Set V}
    {a b : S} (p : (G.induce S).Walk a b) :
    Relation.ReflTransGen (AdjInSet G S) a.1 b.1 := by
  induction p with
  | nil => exact .refl
  | @cons x y z hxy _ ih =>
      exact (Relation.ReflTransGen.single ⟨hxy, x.2, y.2⟩).trans ih

/-- Standard Mathlib `(G.induce S).Connected` is equivalent to nonemptiness of `S`
together with `ReflTransGen` reachability through edges inside `S`. -/
theorem induce_connected_iff {V : Type*} (G : SimpleGraph V) (S : Set V) :
    (G.induce S).Connected ↔
      S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (AdjInSet G S) u v := by
  constructor
  · intro hC
    obtain ⟨⟨x₀, hx₀⟩⟩ := hC.nonempty
    refine ⟨⟨x₀, hx₀⟩, fun u hu v hv => ?_⟩
    obtain ⟨p⟩ := hC.preconnected ⟨u, hu⟩ ⟨v, hv⟩
    exact walk_induce_to_reflTransGen p
  · rintro ⟨⟨x₀, hx₀⟩, hreach⟩
    have : Nonempty S := ⟨⟨x₀, hx₀⟩⟩
    refine Connected.mk (fun a b => ?_)
    have haux : ∀ {x y : V}, Relation.ReflTransGen (AdjInSet G S) x y →
        ∀ (hx : x ∈ S) (hy : y ∈ S),
          (G.induce S).Reachable (Subtype.mk x hx) (Subtype.mk y hy) := by
      intro x y hxy
      induction hxy with
      | refl => intro hx _; exact Reachable.refl (Subtype.mk x hx)
      | @tail m z _ hmz ih =>
          intro hx hz
          have hadj : (G.induce S).Adj (Subtype.mk m hmz.2.1) (Subtype.mk z hz) := hmz.1
          exact (ih hx hmz.2.1).trans hadj.reachable
    exact haux (hreach a.1 a.2 b.1 b.2) a.2 b.2

/-- Convenient sufficient criterion for `(G.induce S).Connected` rooted at one anchor `x₀ ∈ S`. -/
theorem induce_connected_of_anchor {V : Type*} {G : SimpleGraph V} {S : Set V} {x₀ : V}
    (hx₀ : x₀ ∈ S) (hreach : ∀ u ∈ S, Relation.ReflTransGen (AdjInSet G S) x₀ u) :
    (G.induce S).Connected := by
  rw [induce_connected_iff]
  refine ⟨⟨x₀, hx₀⟩, fun u hu v hv => ?_⟩
  exact (reflTransGen_adjInSet_symm (hreach u hu)).trans (hreach v hv)

theorem induce_connected_singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected :=
  induce_connected_of_anchor (Set.mem_singleton v) (by
    intro u hu
    rcases Set.mem_singleton_iff.mp hu with rfl
    exact .refl)

theorem induce_connected_mono_graph {V : Type*} {G G' : SimpleGraph V} (hG : G ≤ G')
    {S : Set V} (hS : (G.induce S).Connected) : (G'.induce S).Connected := by
  rw [induce_connected_iff] at hS ⊢
  exact ⟨hS.1, fun u hu v hv => reflTransGen_adjInSet_mono hG Set.Subset.rfl (hS.2 u hu v hv)⟩

theorem induce_connected_union_of_adj {V : Type*} {G : SimpleGraph V} {S₁ S₂ : Set V}
    (h₁ : (G.induce S₁).Connected) (h₂ : (G.induce S₂).Connected)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ S₁) (hu₂ : u₂ ∈ S₂) (hadj : G.Adj u₁ u₂) :
    (G.induce (S₁ ∪ S₂)).Connected := by
  rw [induce_connected_iff] at h₁ h₂
  refine induce_connected_of_anchor (Set.mem_union_left S₂ hu₁) (fun w hw => ?_)
  rcases hw with hw₁ | hw₂
  · exact reflTransGen_adjInSet_mono le_rfl Set.subset_union_left (h₁.2 u₁ hu₁ w hw₁)
  · have hstep : Relation.ReflTransGen (AdjInSet G (S₁ ∪ S₂)) u₁ u₂ :=
      .single ⟨hadj, Set.mem_union_left S₂ hu₁, Set.mem_union_right S₁ hu₂⟩
    have htail : Relation.ReflTransGen (AdjInSet G (S₁ ∪ S₂)) u₂ w :=
      reflTransGen_adjInSet_mono le_rfl Set.subset_union_right (h₂.2 u₂ hu₂ w hw₂)
    exact hstep.trans htail

lemma reflTransGen_image_adjInSet {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ {a b : V}, G.Adj a b → H.Adj (f a) (f b))
    {T : Set V} {x y : V}
    (h : Relation.ReflTransGen (AdjInSet G T) x y) :
    Relation.ReflTransGen (AdjInSet H (f '' T)) (f x) (f y) := by
  induction h with
  | refl => exact .refl
  | @tail a b _ hstep ih =>
      exact ih.tail ⟨hf hstep.1, ⟨a, hstep.2.1, rfl⟩, ⟨b, hstep.2.2, rfl⟩⟩

end InducedConnectedBridge

section CliqueMinorModels

/-- A clique minor model of order `t` in a simple graph `G`: `t` pairwise-disjoint
nonempty connected branch sets with an edge of `G` between every distinct pair. -/
structure CliqueMinorModel {V : Type*} (G : SimpleGraph V) (t : ℕ) where
  branch : Fin t → Set V
  connected : ∀ i : Fin t, (G.induce (branch i)).Connected
  disjoint : Pairwise (fun i j => Disjoint (branch i) (branch j))
  adjacent : ∀ i j : Fin t, i ≠ j → ∃ u ∈ branch i, ∃ v ∈ branch j, G.Adj u v

/-- `HasCliqueMinor G t` means `G` contains `K_t` as a minor. -/
def HasCliqueMinor {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  Nonempty (CliqueMinorModel G t)

theorem CliqueMinorModel.branch_nonempty {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (M : CliqueMinorModel G t) (i : Fin t) : (M.branch i).Nonempty :=
  ((induce_connected_iff G (M.branch i)).mp (M.connected i)).1

theorem hasCliqueMinor_zero {V : Type*} (G : SimpleGraph V) : HasCliqueMinor G 0 :=
  ⟨{ branch := Fin.elim0
     connected := fun i => Fin.elim0 i
     disjoint := fun i => Fin.elim0 i
     adjacent := fun i => Fin.elim0 i }⟩

theorem hasCliqueMinor_mono_le {V : Type*} {G : SimpleGraph V} {s t : ℕ}
    (hst : s ≤ t) (h : HasCliqueMinor G t) : HasCliqueMinor G s := by
  rcases h with ⟨M⟩
  let emb : Fin s ↪ Fin t := Fin.castLEEmb hst
  exact ⟨{
    branch := fun i => M.branch (emb i)
    connected := fun i => M.connected (emb i)
    disjoint := fun i j hij => M.disjoint (emb.injective.ne hij)
    adjacent := fun i j hij => M.adjacent (emb i) (emb j) (emb.injective.ne hij)
  }⟩

theorem hasCliqueMinor_mono_graph {V : Type*} {G G' : SimpleGraph V} {t : ℕ}
    (hG : G ≤ G') (h : HasCliqueMinor G t) : HasCliqueMinor G' t := by
  rcases h with ⟨M⟩
  exact ⟨{
    branch := M.branch
    connected := fun i => induce_connected_mono_graph hG (M.connected i)
    disjoint := M.disjoint
    adjacent := fun i j hij => by
      obtain ⟨u, hu, v, hv, hadj⟩ := M.adjacent i j hij
      exact ⟨u, hu, v, hv, hG hadj⟩
  }⟩

theorem hasCliqueMinor_induce {V : Type*} {G : SimpleGraph V} {S : Set V} {t : ℕ}
    (h : HasCliqueMinor (G.induce S) t) : HasCliqueMinor G t := by
  rcases h with ⟨M⟩
  refine ⟨{
    branch := fun i => Subtype.val '' M.branch i
    connected := fun i => ?_
    disjoint := fun i j hij => Set.disjoint_image_of_injective Subtype.val_injective (M.disjoint hij)
    adjacent := fun i j hij => ?_
  }⟩
  · obtain ⟨⟨x₀, hx₀⟩, hreach⟩ := (induce_connected_iff (G.induce S) (M.branch i)).mp (M.connected i)
    refine induce_connected_of_anchor ⟨x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact reflTransGen_image_adjInSet Subtype.val (fun h => h) (hreach x₀ hx₀ y hy)
  · obtain ⟨u, hu, v, hv, hadj⟩ := M.adjacent i j hij
    exact ⟨u.1, ⟨u, hu, rfl⟩, v.1, ⟨v, hv, rfl⟩, hadj⟩

/-- Every `t`-clique in `G` yields a `K_t` minor with singleton branch sets. -/
theorem hasCliqueMinor_of_isNClique {V : Type*} {G : SimpleGraph V} {t : ℕ} {K : Finset V}
    (hK : G.IsNClique t K) : HasCliqueMinor G t := by
  classical
  have hcard : Fintype.card K = t := by
    rw [Fintype.card_coe]
    exact hK.card_eq
  let e : Fin t ≃ K := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨{
    branch := fun i => {(e i : V)}
    connected := fun i => induce_connected_singleton G (e i : V)
    disjoint := fun i j hij => Set.disjoint_singleton.mpr (fun hEq => hij (e.injective (Subtype.ext hEq)))
    adjacent := fun i j hij => by
      refine ⟨(e i : V), Set.mem_singleton _, (e j : V), Set.mem_singleton _, ?_⟩
      exact hK.isClique (e i).2 (e j).2 (fun hEq => hij (e.injective (Subtype.ext hEq)))
  }⟩

theorem hasCliqueMinor_completeGraph (t : ℕ) : HasCliqueMinor (⊤ : SimpleGraph (Fin t)) t := by
  apply hasCliqueMinor_of_isNClique (K := Finset.univ)
  refine ⟨?_, Finset.card_fin t⟩
  intro x _ y _ hxy
  exact hxy

theorem not_hasCliqueMinor_of_card_lt {V : Type*} [Fintype V] (G : SimpleGraph V) {t : ℕ}
    (hcard : Fintype.card V < t) : ¬ HasCliqueMinor G t := by
  rintro ⟨M⟩
  classical
  choose f hf using M.branch_nonempty
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.mp (M.disjoint hne) (hf i) (hij ▸ hf j)
  have hle : t ≤ Fintype.card V := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hinj
  omega

/-- Transport a clique minor across a graph equivalence `e : W ≃ V`. -/
theorem hasCliqueMinor_comap_equiv {V W : Type*} (G : SimpleGraph V) (e : W ≃ V) (t : ℕ) :
    HasCliqueMinor (G.comap e) t ↔ HasCliqueMinor G t := by
  constructor
  · rintro ⟨M⟩
    refine ⟨{
      branch := fun i => e '' M.branch i
      connected := fun i => ?_
      disjoint := fun i j hij => Set.disjoint_image_of_injective e.injective (M.disjoint hij)
      adjacent := fun i j hij => by
        obtain ⟨u, hu, v, hv, hadj⟩ := M.adjacent i j hij
        exact ⟨e u, ⟨u, hu, rfl⟩, e v, ⟨v, hv, rfl⟩, hadj⟩
    }⟩
    obtain ⟨⟨x₀, hx₀⟩, hreach⟩ := (induce_connected_iff (G.comap e) (M.branch i)).mp (M.connected i)
    refine induce_connected_of_anchor ⟨x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact reflTransGen_image_adjInSet e (fun h => h) (hreach x₀ hx₀ y hy)
  · rintro ⟨M⟩
    refine ⟨{
      branch := fun i => e.symm '' M.branch i
      connected := fun i => ?_
      disjoint := fun i j hij => Set.disjoint_image_of_injective e.symm.injective (M.disjoint hij)
      adjacent := fun i j hij => by
        obtain ⟨u, hu, v, hv, hadj⟩ := M.adjacent i j hij
        refine ⟨e.symm u, ⟨u, hu, rfl⟩, e.symm v, ⟨v, hv, rfl⟩, ?_⟩
        change G.Adj (e (e.symm u)) (e (e.symm v))
        simpa using hadj
    }⟩
    obtain ⟨⟨x₀, hx₀⟩, hreach⟩ := (induce_connected_iff G (M.branch i)).mp (M.connected i)
    refine induce_connected_of_anchor ⟨x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    refine reflTransGen_image_adjInSet e.symm (fun {a b} h => ?_) (hreach x₀ hx₀ y hy)
    change G.Adj (e (e.symm a)) (e (e.symm b))
    simpa using h

end CliqueMinorModels

section BagQuotientsAndCriticality

/-- The simple graph obtained by contracting/selecting a family of vertex bags
`P : W → Set V`: distinct indices `i ≠ j` are adjacent iff an edge of `G` joins
some vertex of `P i` to some vertex of `P j`. -/
def bagQuotient {V W : Type*} (G : SimpleGraph V) (P : W → Set V) : SimpleGraph W where
  Adj i j := i ≠ j ∧ ∃ u ∈ P i, ∃ v ∈ P j, G.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, hadj⟩ => ⟨hne.symm, v, hv, u, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Any connected set of bags in a spanning subgraph `H ≤ bagQuotient G P` lifts to a
connected union of bags in `G`. -/
theorem induce_connected_biUnion_of_quotient {V W : Type*} {G : SimpleGraph V}
    {P : W → Set V} {H : SimpleGraph W} (hH : H ≤ bagQuotient G P)
    {T : Set W} (hP : ∀ i ∈ T, (G.induce (P i)).Connected)
    (hT : (H.induce T).Connected) :
    (G.induce (⋃ i ∈ T, P i)).Connected := by
  obtain ⟨⟨i₀, hi₀⟩, hTreach⟩ := (induce_connected_iff H T).mp hT
  obtain ⟨⟨x₀, hx₀⟩, _⟩ := (induce_connected_iff G (P i₀)).mp (hP i₀ hi₀)
  have hx₀U : x₀ ∈ ⋃ i ∈ T, P i := Set.mem_biUnion hi₀ hx₀
  refine induce_connected_of_anchor hx₀U ?_
  intro y hy
  rcases Set.mem_iUnion₂.mp hy with ⟨j, hj, hyj⟩
  have hwalk := hTreach i₀ hi₀ j hj
  have hbagReach : ∀ {a b : W}, Relation.ReflTransGen (AdjInSet H T) a b →
      a ∈ T → b ∈ T → ∀ u ∈ P a, ∀ v ∈ P b,
        Relation.ReflTransGen (AdjInSet G (⋃ i ∈ T, P i)) u v := by
    intro a b hab
    induction hab with
    | refl =>
        intro ha _ u hu v hv
        have hPa := ((induce_connected_iff G (P a)).mp (hP a ha)).2 u hu v hv
        exact reflTransGen_adjInSet_mono le_rfl (Set.subset_biUnion_of_mem ha) hPa
    | @tail m c _ hstep ih =>
        intro ha hc u hu v hv
        obtain ⟨_, w₁, hw₁, w₂, hw₂, hadj⟩ := hH hstep.1
        have h₁ := ih ha hstep.2.1 u hu w₁ hw₁
        have h₂ : Relation.ReflTransGen (AdjInSet G (⋃ i ∈ T, P i)) w₁ w₂ :=
          .single ⟨hadj, Set.mem_biUnion hstep.2.1 hw₁, Set.mem_biUnion hc hw₂⟩
        have h₃ := reflTransGen_adjInSet_mono le_rfl (Set.subset_biUnion_of_mem hc)
          (((induce_connected_iff G (P c)).mp (hP c hc)).2 w₂ hw₂ v hv)
        exact (h₁.trans h₂).trans h₃
  exact hbagReach hwalk hi₀ hj x₀ hx₀ y hyj

/-- **Bag-Quotient Minor Lift Theorem**: If `P : W → Set V` is a pairwise-disjoint family
of connected bags in `G` and `H ≤ bagQuotient G P` has a `K_t` minor, then `G` has a
`K_t` minor. -/
theorem hasCliqueMinor_of_bagQuotient {V W : Type*} {G : SimpleGraph V}
    {P : W → Set V} (hConn : ∀ i : W, (G.induce (P i)).Connected)
    (hDisj : Pairwise (fun i j => Disjoint (P i) (P j)))
    {H : SimpleGraph W} (hH : H ≤ bagQuotient G P) {t : ℕ}
    (hMinor : HasCliqueMinor H t) : HasCliqueMinor G t := by
  rcases hMinor with ⟨M⟩
  refine ⟨{
    branch := fun a => ⋃ i ∈ M.branch a, P i
    connected := fun a =>
      induce_connected_biUnion_of_quotient hH (fun i _ => hConn i) (M.connected a)
    disjoint := fun a b hab => ?_
    adjacent := fun a b hab => ?_
  }⟩
  · refine Set.disjoint_iff.mpr ?_
    rintro x ⟨hxA, hxB⟩
    rcases Set.mem_iUnion₂.mp hxA with ⟨i, hiA, hxi⟩
    rcases Set.mem_iUnion₂.mp hxB with ⟨j, hjB, hxj⟩
    by_cases hij : i = j
    · subst hij
      exact Set.disjoint_left.mp (M.disjoint hab) hiA hjB
    · exact Set.disjoint_left.mp (hDisj hij) hxi hxj
  · obtain ⟨i, hiA, j, hjB, hadjH⟩ := M.adjacent a b hab
    obtain ⟨_, u, hu, v, hv, hadjG⟩ := hH hadjH
    exact ⟨u, Set.mem_biUnion hiA hu, v, Set.mem_biUnion hjB hv, hadjG⟩

/-- A finite graph `G` is `k`-minor-critical if `G` is not `(k - 1)`-colorable, every
proper spanning subgraph `G' < G` is `(k - 1)`-colorable, and every connected-bag
quotient on `m < |V|` pairwise-disjoint connected bags is `(k - 1)`-colorable. -/
structure IsMinorCritical {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop where
  not_colorable : ¬ G.Colorable (k - 1)
  edge_critical : ∀ G' : SimpleGraph V, G' < G → G'.Colorable (k - 1)
  quotient_critical :
    ∀ {m : ℕ}, m < Fintype.card V →
      ∀ (P : Fin m → Set V),
        (∀ i : Fin m, (G.induce (P i)).Connected) →
        Pairwise (fun i j => Disjoint (P i) (P j)) →
        (bagQuotient G P).Colorable (k - 1)

/-- Every proper induced subgraph `S ⊂ V` of a `k`-minor-critical graph is
`(k - 1)`-colorable (obtained via singleton bags on `S`). -/
theorem IsMinorCritical.induce_colorable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hCrit : IsMinorCritical G k) {S : Set V} [Fintype S]
    (hcard : Fintype.card S < Fintype.card V) :
    (G.induce S).Colorable (k - 1) := by
  classical
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let P : Fin (Fintype.card S) → Set V := fun i => {(e i : V)}
  have hConn : ∀ i, (G.induce (P i)).Connected := fun i => induce_connected_singleton G (e i : V)
  have hDisj : Pairwise (fun i j => Disjoint (P i) (P j)) := fun i j hij =>
    Set.disjoint_singleton.mpr (fun hEq => hij (e.injective (Subtype.ext hEq)))
  obtain ⟨c⟩ := hCrit.quotient_critical hcard P hConn hDisj
  refine ⟨Coloring.mk (fun s => c (e.symm s)) ?_⟩
  intro a b hab
  apply c.valid
  refine ⟨fun hEq => hab.ne (by simpa using congrArg e hEq), ?_⟩
  exact ⟨a.1, by simp [P], b.1, by simp [P], hab⟩

/-- Colorability transfers across `SimpleGraph.comap` along an equivalence. -/
theorem colorable_comap_equiv {V W : Type*} (G : SimpleGraph V) (e : W ≃ V) (c : ℕ) :
    (G.comap e).Colorable c ↔ G.Colorable c := by
  constructor
  · rintro ⟨col⟩
    refine ⟨Coloring.mk (fun v => col (e.symm v)) ?_⟩
    intro u v hadj
    apply col.valid
    change G.Adj (e (e.symm u)) (e (e.symm v))
    simpa using hadj
  · rintro ⟨col⟩
    exact ⟨Coloring.mk (fun w => col (e w)) (fun {_ _} h => col.valid h)⟩

/-- **Unconditional Finite Minor-Critical Descent Theorem**: Every finite graph `G`
that is not `(k - 1)`-colorable and has no `K_r` minor reduces to a finite
`k`-minor-critical graph `H` on `Fin n` (`n ≤ |V|`) that also has no `K_r` minor. -/
theorem exists_minorCritical_of_not_colorable {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k r : ℕ)
    (hNotCol : ¬ G.Colorable (k - 1)) (hNoMinor : ¬ HasCliqueMinor G r) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      n ≤ Fintype.card V ∧ IsMinorCritical H k ∧ ¬ HasCliqueMinor H r := by
  classical
  let n₀ := Fintype.card V
  let e₀ : Fin n₀ ≃ V := (Fintype.equivFin V).symm
  let H₀ : SimpleGraph (Fin n₀) := G.comap e₀
  have hNotCol₀ : ¬ H₀.Colorable (k - 1) := by
    rwa [colorable_comap_equiv]
  have hNoMinor₀ : ¬ HasCliqueMinor H₀ r := by
    rwa [hasCliqueMinor_comap_equiv]
  suffices hvert : ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      ¬ H.Colorable (k - 1) → ¬ HasCliqueMinor H r →
      ∃ (m : ℕ) (H' : SimpleGraph (Fin m)),
        m ≤ n ∧ IsMinorCritical H' k ∧ ¬ HasCliqueMinor H' r by
    exact hvert n₀ H₀ hNotCol₀ hNoMinor₀
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihn =>
    suffices hedge : ∀ (ec : ℕ) (H : SimpleGraph (Fin n)),
        H.edgeFinset.card = ec → ¬ H.Colorable (k - 1) → ¬ HasCliqueMinor H r →
        ∃ (m : ℕ) (H' : SimpleGraph (Fin m)),
          m ≤ n ∧ IsMinorCritical H' k ∧ ¬ HasCliqueMinor H' r by
      intro H hNC hNM
      exact hedge H.edgeFinset.card H rfl hNC hNM
    intro ec
    induction ec using Nat.strong_induction_on with
    | h ec ihe =>
      intro H hec hNC hNM
      by_cases hEdge : ∀ G' : SimpleGraph (Fin n), G' < H → G'.Colorable (k - 1)
      · by_cases hQuot : ∀ (m : ℕ), m < n →
            ∀ (P : Fin m → Set (Fin n)),
              (∀ i : Fin m, (H.induce (P i)).Connected) →
              Pairwise (fun i j => Disjoint (P i) (P j)) →
              (bagQuotient H P).Colorable (k - 1)
        · refine ⟨n, H, le_rfl, ⟨hNC, hEdge, ?_⟩, hNM⟩
          intro m hm P hC hD
          rw [Fintype.card_fin] at hm
          exact hQuot m hm P hC hD
        · simp only [not_forall] at hQuot
          rcases hQuot with ⟨m, hm, P, hC, hD, hQNC⟩
          let Q := bagQuotient H P
          have hQNM : ¬ HasCliqueMinor Q r :=
            fun hM => hNM (hasCliqueMinor_of_bagQuotient hC hD le_rfl hM)
          obtain ⟨m', H', hm', hCrit', hNM'⟩ := ihn m hm Q hQNC hQNM
          exact ⟨m', H', hm'.trans (Nat.le_of_lt hm), hCrit', hNM'⟩
      · simp only [not_forall] at hEdge
        rcases hEdge with ⟨G', hG'lt, hG'NC⟩
        have hG'NM : ¬ HasCliqueMinor G' r :=
          fun hM => hNM (hasCliqueMinor_mono_graph hG'lt.le hM)
        have hEdgesLt : G'.edgeFinset.card < ec := by
          subst hec
          apply Finset.card_lt_card
          rw [SimpleGraph.edgeFinset_ssubset_edgeFinset]
          exact hG'lt
        exact ihe G'.edgeFinset.card hEdgesLt G' rfl hG'NC hG'NM

/-- **Minor-Critical Equivalence for Hadwiger Colorability**: Every finite `K_r`-minor-free
graph on `Fin n` is `(k - 1)`-colorable if and only if every `k`-minor-critical
graph on `Fin n` contains a `K_r` minor. -/
theorem colorable_of_no_cliqueMinor_iff_minorCritical (k r : ℕ) :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ HasCliqueMinor G r → G.Colorable (k - 1)) ↔
    (∀ (n : ℕ) (H : SimpleGraph (Fin n)), IsMinorCritical H k → HasCliqueMinor H r) := by
  constructor
  · intro hAll n H hCrit
    by_contra hNo
    exact hCrit.not_colorable (hAll n H hNo)
  · intro hCritOnly n G hNo
    by_contra hNotCol
    obtain ⟨m, H, _, hCrit, hNoH⟩ := exists_minorCritical_of_not_colorable G k r hNotCol hNo
    exact hNoH (hCritOnly m H hCrit)

end BagQuotientsAndCriticality

end TruthMines.HadwigerK7
