module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TruthMines.Core.Probability.StatMech.BernoulliEvents

/-!
# Bernoulli bond percolation on a graph

Let `G` be a simple graph. Bernoulli bond percolation with parameter `p` is Mathlib's random set
of edges `setBer(G.edgeSet, p)`: every edge of `G` is open independently with probability `p`.

* `openGraph G ω`: the graph of open edges of the configuration `ω`;
* `ConnectedIn G ω S x y`: an open path from `x` to `y` with all vertices in `S`;
* `Escapes G ω T Λ x`: an open path in `T` from `x` to a vertex outside `Λ`;
* `cluster G ω x`, `theta G x p`, `criticalProbability G x`: the open cluster, the percolation
  probability, and the critical probability `sup {p | θ(p) = 0}`.

The file contains the elementary properties of clusters and determines finite sets of edges on which
these events depend, for finite `S` and `Λ`.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory unitInterval

variable {V : Type*} (G : SimpleGraph V)

/-- The graph of open edges. -/
def openGraph (ω : Set (Sym2 V)) : SimpleGraph V := G ⊓ SimpleGraph.fromEdgeSet ω

/-- There is an open path from `x` to `y` whose vertices all lie in `S`. -/
def ConnectedIn (ω : Set (Sym2 V)) (S : Set V) (x y : V) : Prop :=
  ∃ w : (openGraph G ω).Walk x y, ∀ z ∈ w.support, z ∈ S

/-- There is an open path in `T` from `x` to a vertex outside `Λ`. -/
def Escapes (ω : Set (Sym2 V)) (T Λ : Set V) (x : V) : Prop :=
  ∃ y ∉ Λ, ConnectedIn G ω T x y

/-- The open cluster of `x`. -/
def cluster (ω : Set (Sym2 V)) (x : V) : Set V := {y | (openGraph G ω).Reachable x y}

/-- The percolation probability: the probability that the open cluster of `x` is infinite. -/
noncomputable def theta (x : V) (p : I) : ℝ :=
  setBer(G.edgeSet, p).real {ω | (cluster G ω x).Infinite}

/-- The critical probability `sup {p | θ(p) = 0}`. -/
noncomputable def criticalProbability (x : V) : ℝ := sSup ((↑) '' {p : I | theta G x p = 0})

variable {G} {ω ω' : Set (Sym2 V)} {S T Λ C : Set V} {x y z : V}

@[simp]
theorem openGraph_adj : (openGraph G ω).Adj x y ↔ G.Adj x y ∧ s(x, y) ∈ ω := by
  simp only [openGraph, SimpleGraph.inf_adj, SimpleGraph.fromEdgeSet_adj]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, h.1.ne⟩⟩

/-! ## Open paths in a vertex set -/

theorem connectedIn_iff : ConnectedIn G ω S x y ↔
    x ∈ S ∧ Relation.ReflTransGen (fun a b ↦ (openGraph G ω).Adj a b ∧ b ∈ S) x y := by
  constructor
  · rintro ⟨w, hw⟩
    induction w with
    | nil => exact ⟨hw _ (by simp), .refl⟩
    | cons h w ih =>
      have := ih fun z hz ↦ hw z (by simp [hz])
      exact ⟨hw _ (by simp), .head ⟨h, this.1⟩ this.2⟩
  · rintro ⟨hx, h⟩
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨.nil, by simpa using hx⟩
    | head h _ ih =>
      obtain ⟨w, hw⟩ := ih h.2
      exact ⟨.cons h.1 w, by simpa using ⟨hx, hw⟩⟩

namespace ConnectedIn

theorem refl (hx : x ∈ S) : ConnectedIn G ω S x x := connectedIn_iff.2 ⟨hx, .refl⟩

theorem left_mem (h : ConnectedIn G ω S x y) : x ∈ S := (connectedIn_iff.1 h).1

theorem right_mem (h : ConnectedIn G ω S x y) : y ∈ S := by
  obtain ⟨w, hw⟩ := h
  exact hw _ w.end_mem_support

theorem trans (h₁ : ConnectedIn G ω S x y) (h₂ : ConnectedIn G ω S y z) :
    ConnectedIn G ω S x z :=
  connectedIn_iff.2 ⟨h₁.left_mem, (connectedIn_iff.1 h₁).2.trans (connectedIn_iff.1 h₂).2⟩

theorem of_adj (h : (openGraph G ω).Adj x y) (hx : x ∈ S) (hy : y ∈ S) :
    ConnectedIn G ω S x y :=
  connectedIn_iff.2 ⟨hx, .single ⟨h, hy⟩⟩

theorem mono (h : ConnectedIn G ω S x y) (hω : ω ⊆ ω') (hS : S ⊆ T) :
    ConnectedIn G ω' T x y :=
  connectedIn_iff.2 ⟨hS h.left_mem, (connectedIn_iff.1 h).2.lift id fun _ _ hab ↦
    ⟨openGraph_adj.2 ⟨(openGraph_adj.1 hab.1).1, hω (openGraph_adj.1 hab.1).2⟩, hS hab.2⟩⟩

/-- An open path stays open in `ω'` if `ω'` contains the edges it can use. -/
theorem transfer (h : ConnectedIn G ω S x y)
    (H : ∀ a b, ConnectedIn G ω S x a → ConnectedIn G ω S x b → G.Adj a b → s(a, b) ∈ ω →
      s(a, b) ∈ ω') : ConnectedIn G ω' S x y := by
  obtain ⟨hx, h'⟩ := connectedIn_iff.1 h
  clear h
  induction h' with
  | refl => exact .refl hx
  | @tail b c hab hbc ih =>
    have hb : ConnectedIn G ω S x b := connectedIn_iff.2 ⟨hx, hab⟩
    have hc := hb.trans (.of_adj hbc.1 hb.right_mem hbc.2)
    have hadj := openGraph_adj.1 hbc.1
    exact ih.trans (.of_adj (openGraph_adj.2 ⟨hadj.1, H b c hb hc hadj.1 hadj.2⟩)
      ih.right_mem hbc.2)

/-- A path from `C` to its complement has a last edge leaving `C`. -/
theorem exists_last_exit (h : ConnectedIn G ω T x y) (hx : x ∈ C) (hy : y ∉ C) :
    ∃ a ∈ C, ∃ b, (openGraph G ω).Adj a b ∧ ConnectedIn G ω Cᶜ b y := by
  have key : ConnectedIn G ω Cᶜ x y ∨
      ∃ a ∈ C, ∃ b, (openGraph G ω).Adj a b ∧ ConnectedIn G ω Cᶜ b y := by
    have h' := (connectedIn_iff.1 h).2
    clear h hx
    induction h' using Relation.ReflTransGen.head_induction_on with
    | refl => exact .inl (.refl hy)
    | @head a b hab _ ih =>
      refine ih.elim (fun hb ↦ ?_) .inr
      by_cases ha : a ∈ C
      · exact .inr ⟨a, ha, b, hab.1, hb⟩
      · exact .inl ((of_adj hab.1 ha hb.left_mem).trans hb)
  exact key.resolve_left fun h ↦ h.left_mem hx

/-- A path from `C` to its complement has a first edge leaving `C`. -/
theorem exists_first_exit (h : ConnectedIn G ω T x y) (hx : x ∈ C) (hy : y ∉ C) :
    ∃ a ∈ C, ∃ b ∈ T, b ∉ C ∧ (openGraph G ω).Adj a b ∧ ConnectedIn G ω T x a := by
  obtain ⟨hxT, h'⟩ := connectedIn_iff.1 h
  clear h
  induction h' with
  | refl => exact absurd hx hy
  | @tail b c hab hbc ih =>
    by_cases hb : b ∈ C
    · exact ⟨b, hb, c, hbc.2, hy, hbc.1, connectedIn_iff.2 ⟨hxT, hab⟩⟩
    · exact ih hb

end ConnectedIn

theorem connectedIn_univ : ConnectedIn G ω Set.univ x y ↔ (openGraph G ω).Reachable x y :=
  ⟨fun ⟨w, _⟩ ↦ ⟨w⟩, fun ⟨w⟩ ↦ ⟨w, fun _ _ ↦ trivial⟩⟩

theorem mem_cluster_iff : y ∈ cluster G ω x ↔ ConnectedIn G ω Set.univ x y :=
  connectedIn_univ.symm

/-! ## Clusters -/

theorem self_mem_cluster (ω : Set (Sym2 V)) (x : V) : x ∈ cluster G ω x :=
  SimpleGraph.Reachable.refl x

theorem mem_cluster_comm : y ∈ cluster G ω x ↔ x ∈ cluster G ω y :=
  ⟨SimpleGraph.Reachable.symm, SimpleGraph.Reachable.symm⟩

theorem mem_cluster_trans (hy : y ∈ cluster G ω x) (hz : z ∈ cluster G ω y) :
    z ∈ cluster G ω x :=
  SimpleGraph.Reachable.trans hy hz

theorem cluster_eq_of_mem (h : y ∈ cluster G ω x) : cluster G ω y = cluster G ω x :=
  Set.ext fun _ ↦ ⟨mem_cluster_trans h, mem_cluster_trans (mem_cluster_comm.1 h)⟩

theorem cluster_mono (h : ω ⊆ ω') (x : V) : cluster G ω x ⊆ cluster G ω' x :=
  fun _ hy ↦ mem_cluster_iff.2 ((mem_cluster_iff.1 hy).mono h subset_rfl)

theorem mem_cluster_of_adj (hy : y ∈ cluster G ω x) (h : G.Adj y z) (ho : s(y, z) ∈ ω) :
    z ∈ cluster G ω x :=
  mem_cluster_trans hy (openGraph_adj.2 ⟨h, ho⟩).reachable

/-- A set of vertices which contains `x` and is closed under open edges contains the cluster. -/
theorem cluster_subset {S : Set V} (hx : x ∈ S) (h : ∀ a ∈ cluster G ω x, a ∈ S →
    ∀ b, G.Adj a b → s(a, b) ∈ ω → b ∈ S) : cluster G ω x ⊆ S := by
  intro y hy
  obtain ⟨-, hy⟩ := connectedIn_iff.1 (mem_cluster_iff.1 hy)
  induction hy with
  | refl => exact hx
  | @tail b c hb hbc ih =>
    have hadj := openGraph_adj.1 hbc.1
    exact h b (mem_cluster_iff.2 (connectedIn_iff.2 ⟨trivial, hb⟩))
      (ih (mem_cluster_iff.2 (connectedIn_iff.2 ⟨trivial, hb⟩))) c hadj.1 hadj.2

/-- The cluster is determined by the edges which meet it. -/
theorem cluster_congr (h : ∀ a ∈ cluster G ω x, ∀ b, G.Adj a b → (s(a, b) ∈ ω ↔ s(a, b) ∈ ω')) :
    cluster G ω' x = cluster G ω x :=
  (cluster_subset (self_mem_cluster ω x) fun _ _ ha b hab ho ↦
    mem_cluster_of_adj ha hab ((h _ ha b hab).2 ho)).antisymm
  (cluster_subset (self_mem_cluster ω' x) fun a ha ha' b hab ho ↦
    mem_cluster_of_adj ha' hab ((h a ha b hab).1 ho))

/-- Opening the edge `s(x, z)` joins at most the clusters of `x` and `z`. -/
theorem cluster_insert_subset : cluster G (insert s(x, z) ω) x ⊆ cluster G ω x ∪ cluster G ω z := by
  refine cluster_subset (.inl (self_mem_cluster ω x)) fun a _ ha b hab ho ↦ ?_
  rcases ho with ho | ho
  · rcases Sym2.eq_iff.1 ho with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact .inr (self_mem_cluster ω b)
    · exact .inl (self_mem_cluster ω b)
  · exact ha.imp (mem_cluster_of_adj · hab ho) (mem_cluster_of_adj · hab ho)

/-- Points of a cluster are joined inside a large set of an exhaustion of the cluster. -/
theorem exists_connectedIn_of_mem_cluster {S : ℕ → Set V} (hS : Monotone S)
    (hcov : ∀ z ∈ cluster G ω x, ∃ n, z ∈ S n) (hy : y ∈ cluster G ω x) :
    ∃ n, ConnectedIn G ω (S n) x y := by
  refine cluster_subset (S := {y | ∃ n, ConnectedIn G ω (S n) x y}) ?_ (fun a ha h b hab ho ↦ ?_) hy
  · obtain ⟨n, hn⟩ := hcov x (self_mem_cluster ω x)
    exact ⟨n, .refl hn⟩
  · obtain ⟨n, hn⟩ := h
    obtain ⟨k, hk⟩ := hcov b (mem_cluster_of_adj ha hab ho)
    refine ⟨max n k, (hn.mono subset_rfl (hS (le_max_left n k))).trans
      (.of_adj (openGraph_adj.2 ⟨hab, ho⟩) (hS (le_max_left n k) hn.right_mem)
        (hS (le_max_right n k) hk))⟩

/-- An automorphism of the graph maps open paths to open paths. -/
theorem ConnectedIn.map (φ : G ≃g G) (h : ConnectedIn G (Sym2.map φ ⁻¹' ω) S x y)
    (hS : ∀ z ∈ S, φ z ∈ T) : ConnectedIn G ω T (φ x) (φ y) := by
  obtain ⟨hx, h⟩ := connectedIn_iff.1 h
  refine connectedIn_iff.2 ⟨hS x hx, h.lift φ fun a b hab ↦ ⟨?_, hS b hab.2⟩⟩
  have hadj := openGraph_adj.1 hab.1
  exact openGraph_adj.2 ⟨φ.map_adj_iff.2 hadj.1, hadj.2⟩

theorem mem_cluster_map (φ : G ≃g G) :
    φ y ∈ cluster G ω (φ x) ↔ y ∈ cluster G (Sym2.map φ ⁻¹' ω) x := by
  let ψ : openGraph G (Sym2.map φ ⁻¹' ω) ≃g openGraph G ω :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := by intro a b; simp [φ.map_adj_iff] }
  exact ψ.reachable_iff (u := x) (v := y)

/-- Automorphisms of the graph preserve the law of percolation. -/
theorem setBernoulli_preimage_automorphism (φ : G ≃g G) {A : Set (Set (Sym2 V))}
    (hA : MeasurableSet A) (p : I) :
    setBer(G.edgeSet, p) {ω | Sym2.map φ ⁻¹' ω ∈ A} = setBer(G.edgeSet, p) A :=
  setBernoulli_preimage_of_injective (Sym2.map.injective φ.injective)
    (fun e ↦ by induction e; simp [φ.map_adj_iff]) hA p

/-! ## Escape events -/

namespace Escapes

theorem mono (h : Escapes G ω T Λ x) (hω : ω ⊆ ω') (hS : T ⊆ S) : Escapes G ω' S Λ x :=
  let ⟨y, hy, hxy⟩ := h
  ⟨y, hy, hxy.mono hω hS⟩

theorem head (hxy : ConnectedIn G ω T x y) (h : Escapes G ω T Λ y) : Escapes G ω T Λ x :=
  let ⟨z, hz, hyz⟩ := h
  ⟨z, hz, hxy.trans hyz⟩

theorem mem (h : Escapes G ω T Λ x) : x ∈ T :=
  let ⟨_, _, hxy⟩ := h
  hxy.left_mem

/-- An escape survives in `ω'` if `ω'` contains the edges from `Λ` it can use. -/
theorem transfer (h : Escapes G ω T Λ x)
    (H : ∀ a ∈ Λ, ∀ b, G.Adj a b → s(a, b) ∈ ω → a ∈ T → Escapes G ω T Λ b → s(a, b) ∈ ω') :
    Escapes G ω' T Λ x := by
  obtain ⟨y, hy, hxy⟩ := h
  obtain ⟨hx, h'⟩ := connectedIn_iff.1 hxy
  clear hxy
  induction h' using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨y, hy, .refl hx⟩
  | @head a b hab hb ih =>
    by_cases ha : a ∈ Λ
    · have hadj := openGraph_adj.1 hab.1
      have := H a ha b hadj.1 hadj.2 hx ⟨y, hy, connectedIn_iff.2 ⟨hab.2, hb⟩⟩
      exact (ih hab.2).head (.of_adj (openGraph_adj.2 ⟨hadj.1, this⟩) hx hab.2)
    · exact ⟨a, ha, .refl hx⟩

end Escapes

/-- Connection events are increasing. -/
theorem isUpperSet_connectedIn : IsUpperSet {ω | ConnectedIn G ω S x y} :=
  fun _ _ hω h ↦ ConnectedIn.mono h hω subset_rfl

/-- Escape events are increasing. -/
theorem isUpperSet_escapes : IsUpperSet {ω | Escapes G ω T Λ x} :=
  fun _ _ hω h ↦ Escapes.mono h hω subset_rfl

/-! ## Dependence on finitely many edges -/

section Local

variable [G.LocallyFinite]

variable (G) in
open Classical in
/-- The edges of `G` with an endpoint in the finite set `Λ`. -/
noncomputable def edgesMeeting (Λ : Finset V) : Finset (Sym2 V) :=
  Λ.biUnion fun x ↦ G.incidenceFinset x

@[simp]
theorem mem_edgesMeeting {Λ : Finset V} {e : Sym2 V} :
    e ∈ edgesMeeting G Λ ↔ e ∈ G.edgeSet ∧ ∃ x ∈ Λ, x ∈ e := by
  classical
  simp only [edgesMeeting, Finset.mem_biUnion, SimpleGraph.mem_incidenceFinset,
    SimpleGraph.incidenceSet, Set.mem_ofPred_eq]
  exact ⟨fun ⟨x, h, he, hx⟩ ↦ ⟨he, x, h, hx⟩, fun ⟨he, x, h, hx⟩ ↦ ⟨x, h, he, hx⟩⟩

theorem edgesMeeting_subset (Λ : Finset V) : ↑(edgesMeeting G Λ) ⊆ G.edgeSet :=
  fun _ he ↦ (mem_edgesMeeting.1 he).1

/-- Escaping `Λ` inside `T` depends only on the edges in `T` which meet `Λ`. -/
theorem dependsOn_escapes (Λ : Finset V) (T : Set V) (x : V) :
    DependsOn (coordEvent {ω | Escapes G ω T Λ x})
      {e ∈ edgesMeeting G Λ | ∀ z ∈ e, z ∈ T} := by
  refine dependsOn_coordEvent_of_imp fun ω ω' H h ↦ ?_
  refine Escapes.transfer h fun a ha b hab hω haT hb ↦ (H _ ⟨?_, ?_⟩).1 hω
  · exact mem_edgesMeeting.2 ⟨hab, a, ha, by simp⟩
  · simpa using ⟨haT, hb.mem⟩

/-- Connection inside `S` depends only on the edges in `S`. -/
theorem dependsOn_connectedIn (S : Finset V) (x y : V) :
    DependsOn (coordEvent {ω | ConnectedIn G ω S x y})
      {e ∈ edgesMeeting G S | ∀ z ∈ e, z ∈ S} := by
  refine dependsOn_coordEvent_of_imp fun ω ω' H h ↦ ?_
  refine ConnectedIn.transfer h fun a b ha hb hab hω ↦ (H _ ⟨?_, ?_⟩).1 hω
  · exact mem_edgesMeeting.2 ⟨hab, a, ha.right_mem, by simp⟩
  · simpa using ⟨ha.right_mem, hb.right_mem⟩

theorem measurableSet_connectedIn (S : Finset V) (x y : V) :
    MeasurableSet {ω | ConnectedIn G ω S x y} :=
  measurableSet_of_dependsOn (F := edgesMeeting G S)
    ((dependsOn_connectedIn S x y).mono fun _ h ↦ h.1)

theorem measurableSet_escapes (Λ : Finset V) (T : Set V) (x : V) :
    MeasurableSet {ω | Escapes G ω T Λ x} :=
  measurableSet_of_dependsOn (F := edgesMeeting G Λ)
    ((dependsOn_escapes Λ T x).mono fun _ h ↦ h.1)

/-- The cluster of `x` in `S` is explored through edges in `S` which meet the cluster. -/
theorem dependsOn_clusterIn_eq (S : Finset V) (x : V) (C : Set V) (hx : x ∈ S) :
    DependsOn (coordEvent {ω | {y | ConnectedIn G ω S x y} = C})
      {e ∈ edgesMeeting G S | (∀ z ∈ e, z ∈ S) ∧ ∃ z ∈ e, z ∈ C} := by
  refine dependsOn_coordEvent_of_imp fun ω ω' H h ↦ ?_
  have h' : ∀ y, ConnectedIn G ω S x y ↔ y ∈ C := fun y ↦ Set.ext_iff.1 h y
  have key {a b : V} (ha : a ∈ C) (hb : b ∈ S) (hab : G.Adj a b) : s(a, b) ∈ ω ↔ s(a, b) ∈ ω' := by
    have haS : a ∈ (S : Set V) := ((h' a).2 ha).right_mem
    refine H _ ⟨mem_edgesMeeting.2 ⟨hab, a, haS, by simp⟩, ?_, a, by simp, ha⟩
    simpa using ⟨haS, hb⟩
  ext y
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · by_contra hyC
    obtain ⟨a, ha, b, hb, hbC, hab, -⟩ :=
      ConnectedIn.exists_first_exit hy ((h' x).1 (.refl hx)) hyC
    have hadj := openGraph_adj.1 hab
    have hxa := (h' a).2 ha
    exact hbC ((h' b).1 (hxa.trans (.of_adj
      (openGraph_adj.2 ⟨hadj.1, (key ha hb hadj.1).2 hadj.2⟩) hxa.right_mem hb)))
  · exact ((h' y).2 hy).transfer fun a b ha hb hab hω ↦
      (key ((h' a).1 ha) hb.right_mem hab).1 hω

/-- The set of vertices of `Λ` which do not escape `Λ` is explored through edges which are not
contained in it. -/
theorem dependsOn_nonescaping_eq (Λ : Finset V) (S : Set V) :
    DependsOn (coordEvent {ω | {x | x ∈ Λ ∧ ¬ Escapes G ω Set.univ Λ x} = S})
      {e ∈ edgesMeeting G Λ | ∃ z ∈ e, z ∉ S} := by
  refine dependsOn_coordEvent_of_imp fun ω ω' H h ↦ ?_
  have h' : ∀ x, (x ∈ Λ ∧ ¬ Escapes G ω Set.univ Λ x) ↔ x ∈ S := fun x ↦ Set.ext_iff.1 h x
  have hesc {x : V} (hx : Escapes G ω Set.univ Λ x) : x ∉ S := fun hS ↦ ((h' x).2 hS).2 hx
  have hω {x : V} (hx : Escapes G ω Set.univ Λ x) : Escapes G ω' Set.univ Λ x :=
    hx.transfer fun a ha b hab hω _ hb ↦
      (H _ ⟨mem_edgesMeeting.2 ⟨hab, a, ha, by simp⟩, b, by simp, hesc hb⟩).1 hω
  ext x
  refine ⟨fun hx ↦ (h' x).1 ⟨hx.1, fun h ↦ hx.2 (hω h)⟩, fun hx ↦ ⟨((h' x).2 hx).1, ?_⟩⟩
  rintro ⟨y, hy, hxy⟩
  have hyS : y ∉ S := fun hS ↦ hy ((h' y).2 hS).1
  obtain ⟨a, ha, b, -, hbS, hab, -⟩ := hxy.exists_first_exit hx hyS
  have hadj := openGraph_adj.1 hab
  have haΛ := (h' a).2 ha
  have hb : Escapes G ω Set.univ Λ b := by
    by_cases hbΛ : b ∈ Λ
    · by_contra hb
      exact hbS ((h' b).1 ⟨hbΛ, hb⟩)
    · exact ⟨b, hbΛ, .refl trivial⟩
  have hopen : s(a, b) ∈ ω :=
    (H _ ⟨mem_edgesMeeting.2 ⟨hadj.1, a, haΛ.1, by simp⟩, b, by simp, hbS⟩).2 hadj.2
  exact haΛ.2 (hb.head (.of_adj (openGraph_adj.2 ⟨hadj.1, hopen⟩) trivial trivial))

end Local

end TruthMines.Core.Probability.StatMech
