import TruthMines.StanleyTreeChromaticFrontiers.ChromaticForestExpansion

/-!
# Universal Rooted-Tree Plethysm, Iterated Corona Reconstruction, and Improper Whisker Equivalence

Establishes three structural advances on Richard Stanley's Tree Isomorphism Conjecture:

1. **Universal Rooted-Tree Plethystic Functoriality, Exact Scaled Projection, and Bidirectional
   Cancellation**:
   For **any** finite simple graph `G` and **any** finite rooted graph `(R, r)`, proves the exact
   power-sum plethysm formula `chromaticPowerSum (rootedProduct G R r) = rootedPlethysmMap R r (chromaticPowerSum G)`.
   Whenever `R` is a tree of order `q = |W|`, proves the exact scaled power-sum coefficient identity
   `[q • μ] X_{G ∘ (R, r)} = (-1)^{|V|(q - 1)} [μ] X_G` for every positive-part partition `μ` and
   deduces the unconditional bidirectional cancellation law
   `chromaticPowerSum (rootedProduct G₁ R r) = chromaticPowerSum (rootedProduct G₂ R r) ↔
     chromaticPowerSum G₁ = chromaticPowerSum G₂`
   across **all** finite simple graphs `G₁, G₂` (generalizing Awan, Oct 2026, Theorem 2 from star
   coronas and first-derivative invariants to arbitrary rooted trees and full chromatic symmetric
   functions).
2. **Global CSF-Recognizability and Iterated Lifting of Uniform Leaf Extensions**:
   Proves that for `q ≥ 1` and any tree `H`, **every** finite simple graph `G` sharing
   `chromaticPowerSum` with `uniformLeafExtension q H = H ∘ (K_{1, q}, 0)` is isomorphic to
   `uniformLeafExtension q H'` for a tree `H'` with `chromaticPowerSum H' = chromaticPowerSum H`.
   Consequently, global CSF-reconstructibility among all finite simple graphs lifts unconditionally
   under arbitrary iterated uniform leaf extensions `iteratedUniformLeafExtension qs`, yielding
   unconditional global reconstruction for infinite higher-depth tree families over stars and paths
   with completely constant core weights (where Zeng Aug 2026, Awan Oct 2026 Theorem 1, and Atwell
   Nov 2026 all fail).
3. **Strictly Improper Fixed-Whisker Dual Equivalence**:
   Proves that for every `m ≥ 2`, the `m`-whiskered tree `whiskerExtension m T = T ∘ (P_{m + 1}, 0)`
   of any tree `T` on at least two vertices is **strictly improper** (`¬ IsProperLeafAdjacent`),
   satisfies `Nonempty (whiskerExtension m T₁ ≃g whiskerExtension m T₂) ↔ Nonempty (T₁ ≃g T₂)`,
   and yields the exact logical equivalence (`↔`) between Stanley's Tree Isomorphism Conjecture for
   all trees and CSF-distinguishability restricted purely to the single strictly improper class
   `{whiskerExtension m T}` (dual to Feng, Nov 2026).
-/

set_option autoImplicit false

namespace TruthMines.StanleyTreeChromaticFrontiers

open SimpleGraph

section RootedProductBasics

/-- The rooted product `G ∘ (R, r)` on `V × W`: copies `{v} × W` of `R` indexed by `v : V`, joined
along their root vertices `(v, r)` according to adjacency in `G`. -/
def rootedProduct {V W : Type*} (G : SimpleGraph V) (R : SimpleGraph W) (r : W) :
    SimpleGraph (V × W) where
  Adj x y := (x.2 = r ∧ y.2 = r ∧ G.Adj x.1 y.1) ∨ (x.1 = y.1 ∧ R.Adj x.2 y.2)
  symm := ⟨fun _ _ h => by
    rcases h with (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with (⟨_, _, h3⟩ | ⟨_, h2⟩)
    · exact G.loopless.irrefl _ h3
    · exact R.loopless.irrefl _ h2⟩

/-- Functorial isomorphism of `rootedProduct` in the base graph. -/
def rootedProductIso {V₁ V₂ W : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (R : SimpleGraph W) (r : W) (φ : G₁ ≃g G₂) :
    rootedProduct G₁ R r ≃g rootedProduct G₂ R r where
  toEquiv := Equiv.prodCongr φ.toEquiv (Equiv.refl W)
  map_rel_iff' := by
    intro x y
    change ((φ x.1, x.2).2 = r ∧ (φ y.1, y.2).2 = r ∧ G₂.Adj (φ x.1) (φ y.1)) ∨
        ((φ x.1, x.2).1 = (φ y.1, y.2).1 ∧ R.Adj (φ x.1, x.2).2 (φ y.1, y.2).2) ↔
      (x.2 = r ∧ y.2 = r ∧ G₁.Adj x.1 y.1) ∨ (x.1 = y.1 ∧ R.Adj x.2 y.2)
    dsimp only
    rw [φ.map_adj_iff, φ.injective.eq_iff]

/-- Uniform part scaling `q • μ = {q * s | s ∈ μ}` of a partition `μ : Multiset ℕ`. -/
def scalePartition (q : ℕ) (μ : Multiset ℕ) : Multiset ℕ :=
  μ.map (q * ·)

lemma scalePartition_injective {q : ℕ} (hq : 1 ≤ q) :
    Function.Injective (scalePartition q) :=
  Multiset.map_injective (mul_right_injective₀ (by omega))

/-- Spine edge embedding `s(u, v) ↦ s((u, r), (v, r))`. -/
def spineEdge {V W : Type*} (r : W) : Sym2 V → Sym2 (V × W) :=
  Sym2.map (fun v => (v, r))

/-- Fiber edge embedding `s(w₁, w₂) ↦ s((v, w₁), (v, w₂))`. -/
def fiberEdge {V W : Type*} (v : V) : Sym2 W → Sym2 (V × W) :=
  Sym2.map (fun w => (v, w))

lemma spineEdge_injective {V W : Type*} (r : W) :
    Function.Injective (spineEdge (V := V) r) :=
  Sym2.map.injective (fun _ _ h => congrArg Prod.fst h)

lemma fiberEdge_injective {V W : Type*} (v : V) :
    Function.Injective (fiberEdge (W := W) v) :=
  Sym2.map.injective (fun _ _ h => congrArg Prod.snd h)

lemma spineEdge_ne_fiberEdge {V W : Type*} (r : W) (v : V)
    {eG : Sym2 V} (hneG : ¬ eG.IsDiag) (eR : Sym2 W) :
    spineEdge r eG ≠ fiberEdge v eR := by
  induction eG using Sym2.ind with
  | _ u₁ u₂ =>
    induction eR using Sym2.ind with
    | _ w₁ w₂ =>
      have hu : u₁ ≠ u₂ := by simpa [Sym2.mk_isDiag_iff] using hneG
      intro heq
      dsimp [spineEdge, fiberEdge] at heq
      rcases Sym2.eq_iff.mp heq with (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hu ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
      · exact hu ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)

lemma fiberEdge_ne_of_ne {V W : Type*} {v₁ v₂ : V} (hv : v₁ ≠ v₂) (e₁ e₂ : Sym2 W) :
    fiberEdge v₁ e₁ ≠ fiberEdge v₂ e₂ := by
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      intro heq
      dsimp [fiberEdge] at heq
      rcases Sym2.eq_iff.mp heq with (⟨h1, _⟩ | ⟨h1, _⟩) <;>
        exact hv (congrArg Prod.fst h1)

/-- The set of all fiber edges across all fibers `{v} × W` of `(V, R)`. -/
noncomputable def allFiberEdges (V : Type*) [Fintype V] {W : Type*} [Fintype W]
    (R : SimpleGraph W) : Finset (Sym2 (V × W)) := by
  classical
  exact (Finset.univ : Finset V).biUnion (fun v => R.edgeFinset.image (fiberEdge v))

lemma mem_allFiberEdges_iff {V W : Type*} [Fintype V] [Fintype W]
    (R : SimpleGraph W) (e : Sym2 (V × W)) :
    e ∈ allFiberEdges V R ↔ ∃ v : V, ∃ eR : Sym2 W, eR ∈ R.edgeSet ∧ fiberEdge v eR = e := by
  classical
  unfold allFiberEdges
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    SimpleGraph.mem_edgeFinset]

lemma card_allFiberEdges (V : Type*) [Fintype V] {W : Type*} [Fintype W]
    (R : SimpleGraph W) :
    (allFiberEdges V R).card = Fintype.card V * Nat.card R.edgeSet := by
  classical
  unfold allFiberEdges
  rw [Finset.card_biUnion]
  · have hconst : (∑ v : V, (R.edgeFinset.image (fiberEdge v)).card) =
        ∑ _v : V, R.edgeFinset.card :=
      Finset.sum_congr rfl fun v _ => Finset.card_image_of_injective _ (fiberEdge_injective v)
    rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    congr 1
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    rfl
  · intro v₁ _ v₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨b, _, heq⟩
    exact fiberEdge_ne_of_ne hne a b heq.symm

lemma rootedProduct_edgeFinset_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : SimpleGraph W) [DecidableRel R.Adj]
    (r : W) [DecidableRel (rootedProduct G R r).Adj] :
    (rootedProduct G R r).edgeFinset =
      G.edgeFinset.image (spineEdge r) ∪ allFiberEdges V R := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, Finset.mem_union, Finset.mem_image, mem_allFiberEdges_iff]
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeSet]
    constructor
    · rintro (⟨hx, hy, hadjG⟩ | ⟨hxy1, hadjR⟩)
      · left
        refine ⟨s(x.1, y.1), SimpleGraph.mem_edgeFinset.mpr hadjG, ?_⟩
        dsimp [spineEdge]
        have hxeq : (x.1, r) = x := Prod.ext rfl hx.symm
        have hyeq : (y.1, r) = y := Prod.ext rfl hy.symm
        simp [hxeq, hyeq]
      · right
        refine ⟨x.1, s(x.2, y.2), hadjR, ?_⟩
        dsimp [fiberEdge]
        have hyeq : (x.1, y.2) = y := Prod.ext hxy1 rfl
        simp [hyeq]
    · rintro (⟨eG, heG, heq⟩ | ⟨v, eR, heR, heq⟩)
      · rw [SimpleGraph.mem_edgeFinset] at heG
        induction eG using Sym2.ind with
        | _ u₁ u₂ =>
          rw [SimpleGraph.mem_edgeSet] at heG
          dsimp [spineEdge] at heq
          rcases Sym2.eq_iff.mp heq with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl ⟨rfl, rfl, heG⟩
          · exact Or.inl ⟨rfl, rfl, heG.symm⟩
      · induction eR using Sym2.ind with
        | _ w₁ w₂ =>
          rw [SimpleGraph.mem_edgeSet] at heR
          dsimp [fiberEdge] at heq
          rcases Sym2.eq_iff.mp heq with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inr ⟨rfl, heR⟩
          · exact Or.inr ⟨rfl, heR.symm⟩

lemma disjoint_spine_allFiberEdges {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : SimpleGraph W) (r : W) :
    Disjoint (G.edgeFinset.image (spineEdge r)) (allFiberEdges V R) := by
  rw [Finset.disjoint_left]
  intro e heS heF
  rcases Finset.mem_image.mp heS with ⟨eG, heG, rfl⟩
  rcases (mem_allFiberEdges_iff R _).mp heF with ⟨v, eR, _, heq⟩
  have hnotDiag : ¬ eG.IsDiag :=
    G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp heG)
  exact spineEdge_ne_fiberEdge r v hnotDiag eR heq.symm

/-- The rooted product of two trees is a tree. -/
theorem isTree_rootedProduct {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {R : SimpleGraph W} (hG : G.IsTree) (hR : R.IsTree) (r : W) :
    (rootedProduct G R r).IsTree := by
  classical
  have hfiber_reach : ∀ (v : V) (w : W), (rootedProduct G R r).Reachable (v, r) (v, w) := by
    intro v w
    rcases hR.connected r w with ⟨p⟩
    have hlift : ∀ {a b : W}, R.Walk a b → (rootedProduct G R r).Reachable (v, a) (v, b) := by
      intro a b q
      induction q with
      | nil => exact Reachable.refl _
      | @cons a c b hadj _ ih =>
        have hstep : (rootedProduct G R r).Adj (v, a) (v, c) := Or.inr ⟨rfl, hadj⟩
        exact hstep.reachable.trans ih
    exact hlift p
  have hspine_reach : ∀ u v : V, (rootedProduct G R r).Reachable (u, r) (v, r) := by
    intro u v
    rcases hG.connected u v with ⟨p⟩
    have hlift : ∀ {a b : V}, G.Walk a b → (rootedProduct G R r).Reachable (a, r) (b, r) := by
      intro a b q
      induction q with
      | nil => exact Reachable.refl _
      | @cons a c b hadj _ ih =>
        have hstep : (rootedProduct G R r).Adj (a, r) (c, r) := Or.inl ⟨rfl, rfl, hadj⟩
        exact hstep.reachable.trans ih
    exact hlift p
  have _ : Nonempty V := hG.connected.nonempty
  have _ : Nonempty W := hR.connected.nonempty
  have hconn : (rootedProduct G R r).Connected :=
    ⟨fun x y => (hfiber_reach x.1 x.2).symm.trans ((hspine_reach x.1 y.1).trans (hfiber_reach y.1 y.2))⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hcard_e : Nat.card (rootedProduct G R r).edgeSet = (rootedProduct G R r).edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
  rw [hcard_e, rootedProduct_edgeFinset_eq,
      Finset.card_union_of_disjoint (disjoint_spine_allFiberEdges G R r),
      Finset.card_image_of_injective _ (spineEdge_injective r),
      card_allFiberEdges]
  have hGe : G.edgeFinset.card + 1 = Fintype.card V := hG.card_edgeFinset
  have hRe : Nat.card R.edgeSet + 1 = Fintype.card W := by
    have hc : Nat.card R.edgeSet = R.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
    rw [hc]; exact hR.card_edgeFinset
  have hprod_card : Nat.card (V × W) = Fintype.card V * Fintype.card W := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod]
  rw [hprod_card]
  calc G.edgeFinset.card + Fintype.card V * Nat.card R.edgeSet + 1
      = (G.edgeFinset.card + 1) + Fintype.card V * Nat.card R.edgeSet := by omega
    _ = Fintype.card V + Fintype.card V * Nat.card R.edgeSet := by rw [hGe]
    _ = Fintype.card V * (Nat.card R.edgeSet + 1) := by ring
    _ = Fintype.card V * Fintype.card W := by rw [hRe]

end RootedProductBasics

section UniversalPlethysmAndCancellation

private lemma nat_card_supp_eq_filter {U : Type*} [Fintype U]
    (H : SimpleGraph U) [DecidableEq H.ConnectedComponent] (C : H.ConnectedComponent) :
    Nat.card C.supp = (Finset.univ.filter (fun u : U => H.connectedComponentMk u = C)).card := by
  have heq : C.supp = ↑(Finset.univ.filter (fun u : U => H.connectedComponentMk u = C)) := by
    ext u
    simp [ConnectedComponent.mem_supp_iff]
  rw [heq, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- **Fiber Retention Lemma**: if `R` is a tree of order `q = Fintype.card W` and `A` is any
spanning edge subset of `rootedProduct G R r` all of whose connected components have size `≥ q`,
then `A` must contain every fiber edge across all fibers `{v} × W`. -/
lemma allFiberEdges_subset_of_forall_part_ge {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) {R : SimpleGraph W} (hR : R.IsTree) (r : W)
    {A : Finset (Sym2 (V × W))}
    (hA : ∀ e ∈ A, e ∈ (rootedProduct G R r).edgeSet)
    (hge : ∀ s ∈ componentSizePartition A, Fintype.card W ≤ s) :
    allFiberEdges V R ⊆ A := by
  classical
  intro e heF
  rcases (mem_allFiberEdges_iff R e).mp heF with ⟨v, eR, heR, rfl⟩
  by_contra hnotA
  let Bv : Finset (Sym2 W) := R.edgeFinset.filter (fun z => fiberEdge v z ∈ A)
  have hBv_sub : Bv ⊆ R.edgeFinset := Finset.filter_subset _ _
  have heR_fin : eR ∈ R.edgeFinset := SimpleGraph.mem_edgeFinset.mpr heR
  have heR_not : eR ∉ Bv := fun h => hnotA (Finset.mem_filter.mp h).2
  have hBv_lt : Bv.card < R.edgeFinset.card :=
    Finset.card_lt_card ⟨hBv_sub, fun h => heR_not (h heR_fin)⟩
  have hRe : R.edgeFinset.card + 1 = Fintype.card W := hR.card_edgeFinset
  have hpart_Bv : Bv.card + (componentSizePartition Bv).card = Fintype.card W :=
    acyclic_edge_card_add_part_card hR.isAcyclic
      (fun z hz => SimpleGraph.mem_edgeFinset.mp (hBv_sub hz))
  let Hv := spanningEdgeSubgraph Bv
  let _ : Fintype Hv.ConnectedComponent := Fintype.ofFinite _
  have hcomp_ge : 2 ≤ (Finset.univ : Finset Hv.ConnectedComponent).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← card_componentSizePartition_eq]
    omega
  let Cr := Hv.connectedComponentMk r
  have herase_pos : 0 < ((Finset.univ : Finset Hv.ConnectedComponent).erase Cr).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ Cr)]
    omega
  rcases Finset.card_pos.mp herase_pos with ⟨C, hC_erase⟩
  have hC_ne : C ≠ Cr := Finset.ne_of_mem_erase hC_erase
  induction C using ConnectedComponent.ind with
  | h w =>
    have hnot_reach_r : ¬ Hv.Reachable w r := fun hr => hC_ne (ConnectedComponent.sound hr)
    let H := spanningEdgeSubgraph A
    let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
    have htrap : ∀ {x y : V × W}, H.Walk x y →
        (x.1 = v ∧ Hv.Reachable w x.2) → (y.1 = v ∧ Hv.Reachable w y.2) := by
      intro x y p
      induction p with
      | nil => exact id
      | @cons x z y hadj _ ih =>
        rintro ⟨hx1, hwx2⟩
        rw [spanningEdgeSubgraph_adj] at hadj
        have hRP : (rootedProduct G R r).Adj x z := hA s(x, z) hadj.1
        rcases hRP with (⟨hx2, _, _⟩ | ⟨hxz1, hadjR⟩)
        · rw [hx2] at hwx2
          exact False.elim (hnot_reach_r hwx2)
        · have hz1 : z.1 = v := hxz1.symm.trans hx1
          have hfe : fiberEdge v s(x.2, z.2) = s(x, z) := by
            dsimp [fiberEdge]
            have hxeq : (v, x.2) = x := Prod.ext hx1.symm rfl
            have hzeq : (v, z.2) = z := Prod.ext hz1.symm rfl
            simp [hxeq, hzeq]
          have hmemBv : s(x.2, z.2) ∈ Bv :=
            Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadjR, hfe ▸ hadj.1⟩
          have hadjHv : Hv.Adj x.2 z.2 :=
            (spanningEdgeSubgraph_adj Bv x.2 z.2).mpr ⟨hmemBv, R.ne_of_adj hadjR⟩
          exact ih ⟨hz1, hwx2.trans hadjHv.reachable⟩
    let K := H.connectedComponentMk (v, w)
    let SK := Finset.univ.filter (fun z : V × W => H.connectedComponentMk z = K)
    have hSK_prop : ∀ z ∈ SK, z.1 = v ∧ z.2 ≠ r := by
      intro z hz
      have hreach : H.Reachable (v, w) z := (ConnectedComponent.exact (Finset.mem_filter.mp hz).2).symm
      rcases hreach with ⟨p⟩
      rcases htrap p ⟨rfl, Reachable.refl w⟩ with ⟨hz1, hwz2⟩
      exact ⟨hz1, fun hzr => hnot_reach_r (hzr ▸ hwz2)⟩
    have himg_sub : SK.image Prod.snd ⊆ (Finset.univ : Finset W).erase r := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨z, hz, rfl⟩
      exact Finset.mem_erase.mpr ⟨(hSK_prop z hz).2, Finset.mem_univ _⟩
    have hinj_snd : Set.InjOn Prod.snd (↑SK : Set (V × W)) := by
      intro z₁ hz₁ z₂ hz₂ h2
      have h1 : z₁.1 = z₂.1 := (hSK_prop z₁ hz₁).1.trans (hSK_prop z₂ hz₂).1.symm
      exact Prod.ext h1 h2
    have hSK_lt : SK.card < Fintype.card W := by
      have h1 : SK.card = (SK.image Prod.snd).card := (Finset.card_image_of_injOn hinj_snd).symm
      have h2 : (SK.image Prod.snd).card ≤ ((Finset.univ : Finset W).erase r).card :=
        Finset.card_le_card himg_sub
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] at h2
      have hWpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨r⟩
      omega
    have hK_mem : Nat.card K.supp ∈ componentSizePartition A := by
      unfold componentSizePartition
      exact Multiset.mem_map.mpr ⟨K, Finset.mem_univ_val K, rfl⟩
    have hK_ge : Fintype.card W ≤ SK.card := by
      rw [← nat_card_supp_eq_filter H K]
      exact hge _ hK_mem
    omega

/-- When all fiber edges of a connected rooted graph `(R, r)` are included alongside the lifted
spine edges of `A₀ ⊆ G.edgeFinset`, the component-size partition scales by `Fintype.card W`. -/
lemma componentSizePartition_allFiber_union_spine {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {R : SimpleGraph W} (hR : R.Connected) (r : W)
    {A₀ : Finset (Sym2 V)} (hA₀ : ∀ e ∈ A₀, e ∈ G.edgeSet) :
    componentSizePartition (allFiberEdges V R ∪ A₀.image (spineEdge r)) =
      scalePartition (Fintype.card W) (componentSizePartition A₀) := by
  classical
  let A := allFiberEdges V R ∪ A₀.image (spineEdge r)
  let H := spanningEdgeSubgraph A
  let H₀ := spanningEdgeSubgraph A₀
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype H₀.ConnectedComponent := Fintype.ofFinite _
  have hfiber : ∀ (v : V) (w₁ w₂ : W), H.Reachable (v, w₁) (v, w₂) := by
    intro v w₁ w₂
    rcases hR w₁ w₂ with ⟨p⟩
    have hlift : ∀ {a b : W}, R.Walk a b → H.Reachable (v, a) (v, b) := by
      intro a b q
      induction q with
      | nil => exact Reachable.refl _
      | @cons a c b hadj _ ih =>
        have hmemF : fiberEdge v s(a, c) ∈ allFiberEdges V R :=
          (mem_allFiberEdges_iff R _).mpr ⟨v, s(a, c), hadj, rfl⟩
        have hstep : H.Adj (v, a) (v, c) :=
          (spanningEdgeSubgraph_adj A (v, a) (v, c)).mpr
            ⟨Finset.mem_union_left _ hmemF, fun h => R.ne_of_adj hadj (congrArg Prod.snd h)⟩
        exact hstep.reachable.trans ih
    exact hlift p
  have hreach_iff : ∀ x y : V × W, H.Reachable x y ↔ H₀.Reachable x.1 y.1 := by
    intro x y
    constructor
    · rintro ⟨p⟩
      induction p with
      | nil => exact Reachable.refl _
      | @cons a b c hadj _ ih =>
        rw [spanningEdgeSubgraph_adj] at hadj
        rcases Finset.mem_union.mp hadj.1 with (hF | hS)
        · rcases (mem_allFiberEdges_iff R _).mp hF with ⟨v, eR, _, heq⟩
          induction eR using Sym2.ind with
          | _ w₁ w₂ =>
            dsimp [fiberEdge] at heq
            rcases Sym2.eq_iff.mp heq with (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · have ha : a.1 = v := (congrArg Prod.fst h1).symm
              have hb : b.1 = v := (congrArg Prod.fst h2).symm
              rwa [ha.trans hb.symm]
            · have ha : a.1 = v := (congrArg Prod.fst h2).symm
              have hb : b.1 = v := (congrArg Prod.fst h1).symm
              rwa [ha.trans hb.symm]
        · rcases Finset.mem_image.mp hS with ⟨eG, heG, heq⟩
          induction eG using Sym2.ind with
          | _ u₁ u₂ =>
            have hu12 : u₁ ≠ u₂ := G.ne_of_adj (hA₀ s(u₁, u₂) heG)
            dsimp [spineEdge] at heq
            rcases Sym2.eq_iff.mp heq with (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · have ha1 : a.1 = u₁ := (congrArg Prod.fst h1).symm
              have hb1 : b.1 = u₂ := (congrArg Prod.fst h2).symm
              rw [ha1]
              rw [hb1] at ih
              exact ((spanningEdgeSubgraph_adj A₀ u₁ u₂).mpr ⟨heG, hu12⟩).reachable.trans ih
            · have ha1 : a.1 = u₂ := (congrArg Prod.fst h2).symm
              have hb1 : b.1 = u₁ := (congrArg Prod.fst h1).symm
              rw [ha1]
              rw [hb1] at ih
              have heG' : s(u₂, u₁) ∈ A₀ := by rwa [Sym2.eq_swap]
              exact ((spanningEdgeSubgraph_adj A₀ u₂ u₁).mpr ⟨heG', hu12.symm⟩).reachable.trans ih
    · rintro ⟨p⟩
      have hspine : ∀ {u v : V}, H₀.Walk u v → H.Reachable (u, r) (v, r) := by
        intro u v q
        induction q with
        | nil => exact Reachable.refl _
        | @cons u z v hadj _ ih =>
          rw [spanningEdgeSubgraph_adj] at hadj
          have hmemS : spineEdge r s(u, z) ∈ A₀.image (spineEdge r) :=
            Finset.mem_image_of_mem _ hadj.1
          have hstep : H.Adj (u, r) (z, r) :=
            (spanningEdgeSubgraph_adj A (u, r) (z, r)).mpr
              ⟨Finset.mem_union_right _ hmemS, fun h => hadj.2 (congrArg Prod.fst h)⟩
          exact hstep.reachable.trans ih
      exact (hfiber x.1 x.2 r).trans ((hspine p).trans (hfiber y.1 r y.2))
  -- Explicit bijection of connected components `H₀.ConnectedComponent ≃ H.ConnectedComponent`
  let eComp : H₀.ConnectedComponent ≃ H.ConnectedComponent :=
    { toFun := ConnectedComponent.lift (fun u => H.connectedComponentMk (u, r))
        (fun u v huv _ => ConnectedComponent.sound ((hreach_iff (u, r) (v, r)).mpr ⟨huv⟩))
      invFun := ConnectedComponent.lift (fun x => H₀.connectedComponentMk x.1)
        (fun x y hxy _ => ConnectedComponent.sound ((hreach_iff x y).mp ⟨hxy⟩))
      left_inv := fun K => by
        induction K using ConnectedComponent.ind with
        | h u => rfl
      right_inv := fun C => by
        induction C using ConnectedComponent.ind with
        | h x =>
          change H.connectedComponentMk (x.1, r) = H.connectedComponentMk x
          exact ConnectedComponent.sound (hfiber x.1 r x.2) }
  unfold componentSizePartition scalePartition
  have hval : (Finset.univ : Finset H.ConnectedComponent).val =
      (Finset.univ : Finset H₀.ConnectedComponent).val.map eComp := by
    have himg : (Finset.univ : Finset H₀.ConnectedComponent).map eComp.toEmbedding = Finset.univ := by
      ext C; simp
    exact congrArg Finset.val himg.symm
  change (Finset.univ : Finset H.ConnectedComponent).val.map (fun C => Nat.card C.supp) =
    ((Finset.univ : Finset H₀.ConnectedComponent).val.map (fun K => Nat.card K.supp)).map
      (Fintype.card W * ·)
  rw [hval, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun K _ => ?_
  induction K using ConnectedComponent.ind with
  | h u =>
    change Nat.card (eComp (H₀.connectedComponentMk u)).supp =
      Fintype.card W * Nat.card (H₀.connectedComponentMk u).supp
    rw [nat_card_supp_eq_filter H (eComp (H₀.connectedComponentMk u)),
        nat_card_supp_eq_filter H₀ (H₀.connectedComponentMk u)]
    have hprod_eq : Finset.univ.filter
        (fun x : V × W => H.connectedComponentMk x = H.connectedComponentMk (u, r)) =
        (Finset.univ.filter (fun v : V => H₀.connectedComponentMk v = H₀.connectedComponentMk u)) ×ˢ
          (Finset.univ : Finset W) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true,
        ConnectedComponent.eq]
      exact hreach_iff x (u, r)
    change (Finset.univ.filter
      (fun x : V × W => H.connectedComponentMk x = H.connectedComponentMk (u, r))).card = _
    rw [hprod_eq, Finset.card_product, Finset.card_univ, mul_comm]

/-- **Universal Rooted-Tree Plethystic Scaled Projection Theorem**:
for **any** finite simple graph `G`, **any** finite rooted tree `(R, r)` of order
`q = Fintype.card W`, and any positive-part partition `μ` (`∀ m ∈ μ, 1 ≤ m`),
`chromaticPowerSum (rootedProduct G R r) (scalePartition q μ) =
  (-1) ^ (Fintype.card V * (q - 1)) * chromaticPowerSum G μ`. -/
theorem chromaticPowerSum_rootedProduct_scale {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) {R : SimpleGraph W} (hR : R.IsTree) (r : W)
    {μ : Multiset ℕ} (hμ : ∀ m ∈ μ, 1 ≤ m) :
    chromaticPowerSum (rootedProduct G R r) (scalePartition (Fintype.card W) μ) =
      (-1 : ℤ) ^ (Fintype.card V * (Fintype.card W - 1)) * chromaticPowerSum G μ := by
  classical
  have hq : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr hR.connected.nonempty
  unfold chromaticPowerSum
  rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  simp_rw [Finsupp.single_apply]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  let f : Finset (Sym2 V) → Finset (Sym2 (V × W)) :=
    fun A₀ => allFiberEdges V R ∪ A₀.image (spineEdge r)
  have hfilt_eq :
      {A ∈ (rootedProduct G R r).edgeFinset.powerset |
        componentSizePartition A = scalePartition (Fintype.card W) μ} =
      ({A₀ ∈ G.edgeFinset.powerset | componentSizePartition A₀ = μ}).image f := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hAsub, hApart⟩
      have hge : ∀ s ∈ componentSizePartition A, Fintype.card W ≤ s := by
        rw [hApart]
        intro s hs
        rcases Multiset.mem_map.mp hs with ⟨m, hm, rfl⟩
        exact Nat.le_mul_of_pos_right _ (hμ m hm)
      have hFsub : allFiberEdges V R ⊆ A :=
        allFiberEdges_subset_of_forall_part_ge G hR r
          (fun e he => SimpleGraph.mem_edgeFinset.mp (hAsub he)) hge
      let A₀ : Finset (Sym2 V) := G.edgeFinset.filter (fun eG => spineEdge r eG ∈ A)
      have hA₀_sub : A₀ ⊆ G.edgeFinset := Finset.filter_subset _ _
      have hfA₀ : f A₀ = A := by
        ext e
        simp only [f, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (heF | ⟨eG, heA₀, rfl⟩)
          · exact hFsub heF
          · exact (Finset.mem_filter.mp heA₀).2
        · intro heA
          have heRP := hAsub heA
          rw [rootedProduct_edgeFinset_eq] at heRP
          rcases Finset.mem_union.mp heRP with (heS | heF)
          · rcases Finset.mem_image.mp heS with ⟨eG, heG, rfl⟩
            exact Or.inr ⟨eG, Finset.mem_filter.mpr ⟨heG, heA⟩, rfl⟩
          · exact Or.inl heF
      refine ⟨A₀, ⟨hA₀_sub, ?_⟩, hfA₀⟩
      apply scalePartition_injective hq
      rw [← componentSizePartition_allFiber_union_spine hR.connected r
        (fun e he => SimpleGraph.mem_edgeFinset.mp (hA₀_sub he))]
      change componentSizePartition (f A₀) = scalePartition (Fintype.card W) μ
      rwa [hfA₀]
    · rintro ⟨A₀, ⟨hA₀_sub, hA₀_part⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [rootedProduct_edgeFinset_eq]
        intro e he
        rcases Finset.mem_union.mp he with (heF | heS)
        · exact Finset.mem_union_right _ heF
        · rcases Finset.mem_image.mp heS with ⟨eG, heA₀, rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hA₀_sub heA₀))
      · rw [componentSizePartition_allFiber_union_spine hR.connected r
          (fun e he => SimpleGraph.mem_edgeFinset.mp (hA₀_sub he)), hA₀_part]
  -- Clean injectivity of `f` on `G.edgeFinset.powerset`
  have hf_injOn : Set.InjOn f
      (↑({A₀ ∈ G.edgeFinset.powerset | componentSizePartition A₀ = μ}) : Set (Finset (Sym2 V))) := by
    intro A₁ hA₁ A₂ hA₂ heq
    have hsub₁ : A₁ ⊆ G.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hA₁).1
    have hsub₂ : A₂ ⊆ G.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hA₂).1
    ext eG
    constructor
    · intro he1
      have hnotD : ¬ eG.IsDiag :=
        G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hsub₁ he1))
      have hmem : spineEdge r eG ∈ f A₂ :=
        heq ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ he1)
      rcases Finset.mem_union.mp hmem with (hF | hS)
      · rcases (mem_allFiberEdges_iff R _).mp hF with ⟨v, eR, _, hfe⟩
        exact False.elim (spineEdge_ne_fiberEdge r v hnotD eR hfe.symm)
      · rcases Finset.mem_image.mp hS with ⟨eG', he2, hse⟩
        exact (spineEdge_injective r hse) ▸ he2
    · intro he2
      have hnotD : ¬ eG.IsDiag :=
        G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hsub₂ he2))
      have hmem : spineEdge r eG ∈ f A₁ :=
        heq.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ he2)
      rcases Finset.mem_union.mp hmem with (hF | hS)
      · rcases (mem_allFiberEdges_iff R _).mp hF with ⟨v, eR, _, hfe⟩
        exact False.elim (spineEdge_ne_fiberEdge r v hnotD eR hfe.symm)
      · rcases Finset.mem_image.mp hS with ⟨eG', he1, hse⟩
        exact (spineEdge_injective r hse) ▸ he1
  -- Eliminate unused `hf_inj` above before compiling!
  rw [hfilt_eq, Finset.sum_image hf_injOn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A₀ hA₀ => ?_
  have hsub₀ : A₀ ⊆ G.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hA₀).1
  have hdisj : Disjoint (allFiberEdges V R) (A₀.image (spineEdge r)) :=
    (disjoint_spine_allFiberEdges G R r).symm.mono_right (Finset.image_subset_image hsub₀)
  have hcard : (f A₀).card = Fintype.card V * (Fintype.card W - 1) + A₀.card := by
    dsimp [f]
    rw [Finset.card_union_of_disjoint hdisj, card_allFiberEdges,
        Finset.card_image_of_injective _ (spineEdge_injective r)]
    have hRe : Nat.card R.edgeSet + 1 = Fintype.card W := by
      have hc : Nat.card R.edgeSet = R.edgeFinset.card := by
        rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
      rw [hc]; exact hR.card_edgeFinset
    have hRe' : Nat.card R.edgeSet = Fintype.card W - 1 := by omega
    rw [hRe']
  rw [hcard, pow_add]

private lemma chromaticPowerSum_apply_zero_of_mem_zero {U : Type*} [Fintype U]
    (G : SimpleGraph U) {μ : Multiset ℕ} (h0 : (0 : ℕ) ∈ μ) :
    chromaticPowerSum G μ = 0 := by
  classical
  unfold chromaticPowerSum
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro A _
  rw [Finsupp.single_apply]
  split_ifs with hpart
  · have hpos := pos_of_mem_componentSizePartition (hpart.symm ▸ h0)
    omega
  · rfl

private lemma finsupp_sum_const_zero {α M N : Type*} [Zero M] [AddCommMonoid N]
    (X : α →₀ M) : X.sum (fun _ _ => (0 : N)) = 0 := by
  unfold Finsupp.sum
  simp

/-- **Universal Rooted-Tree Cancellation (Forward Direction)**:
if `(R, r)` is any finite rooted tree and two finite simple graphs `G₁, G₂` have equal chromatic
symmetric functions after taking rooted products with `(R, r)`, then `G₁` and `G₂` already have
equal chromatic symmetric functions. -/
theorem chromaticPowerSum_eq_of_rootedProduct_eq {V₁ V₂ W : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {R : SimpleGraph W} (hR : R.IsTree) (r : W)
    (heq : chromaticPowerSum (rootedProduct G₁ R r) = chromaticPowerSum (rootedProduct G₂ R r)) :
    chromaticPowerSum G₁ = chromaticPowerSum G₂ := by
  classical
  have hq_pos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr hR.connected.nonempty
  have hprod_card : Fintype.card (V₁ × W) = Fintype.card (V₂ × W) :=
    card_vert_eq_of_chromaticPowerSum_eq heq
  rw [Fintype.card_prod, Fintype.card_prod] at hprod_card
  have hv_card : Fintype.card V₁ = Fintype.card V₂ :=
    Nat.eq_of_mul_eq_mul_right hq_pos hprod_card
  ext μ
  by_cases hμ : ∀ m ∈ μ, 1 ≤ m
  · have h1 := chromaticPowerSum_rootedProduct_scale G₁ hR r hμ
    have h2 := chromaticPowerSum_rootedProduct_scale G₂ hR r hμ
    rw [heq, hv_card, h2] at h1
    have hunit : (-1 : ℤ) ^ (Fintype.card V₂ * (Fintype.card W - 1)) ≠ 0 :=
      pow_ne_zero _ (by decide)
    exact (mul_left_cancel₀ hunit h1).symm
  · have h0 : (0 : ℕ) ∈ μ := by
      by_contra hnot0
      apply hμ
      intro m hm
      have hmne : m ≠ 0 := fun h => hnot0 (h ▸ hm)
      omega
    rw [chromaticPowerSum_apply_zero_of_mem_zero G₁ h0,
        chromaticPowerSum_apply_zero_of_mem_zero G₂ h0]

private noncomputable def powerSumMul (X Y : Multiset ℕ →₀ ℤ) : Multiset ℕ →₀ ℤ :=
  X.sum fun μ₁ c₁ => Y.sum fun μ₂ c₂ => Finsupp.single (μ₁ + μ₂) (c₁ * c₂)

private noncomputable def powerSumScale (a : ℤ) (X : Multiset ℕ →₀ ℤ) : Multiset ℕ →₀ ℤ :=
  X.sum fun μ c => Finsupp.single μ (a * c)

private lemma powerSumScale_zero (a : ℤ) : powerSumScale a 0 = 0 := by
  unfold powerSumScale
  exact Finsupp.sum_zero_index

private lemma powerSumScale_add (a : ℤ) (X Y : Multiset ℕ →₀ ℤ) :
    powerSumScale a (X + Y) = powerSumScale a X + powerSumScale a Y := by
  unfold powerSumScale
  exact Finsupp.sum_add_index' (fun _ => by simp)
    (fun _ c₁ c₂ => by rw [mul_add, Finsupp.single_add])

private lemma powerSumScale_single (a : ℤ) (μ : Multiset ℕ) (c : ℤ) :
    powerSumScale a (Finsupp.single μ c) = Finsupp.single μ (a * c) := by
  unfold powerSumScale
  exact Finsupp.sum_single_index (by simp)

private lemma powerSumMul_zero_left (Y : Multiset ℕ →₀ ℤ) : powerSumMul 0 Y = 0 := by
  unfold powerSumMul
  exact Finsupp.sum_zero_index

private lemma powerSumMul_zero_right (X : Multiset ℕ →₀ ℤ) : powerSumMul X 0 = 0 := by
  unfold powerSumMul
  simp_rw [Finsupp.sum_zero_index]
  exact finsupp_sum_const_zero X

private lemma powerSumMul_add_left (X₁ X₂ Y : Multiset ℕ →₀ ℤ) :
    powerSumMul (X₁ + X₂) Y = powerSumMul X₁ Y + powerSumMul X₂ Y := by
  unfold powerSumMul
  refine Finsupp.sum_add_index' ?_ ?_
  · intro μ₁
    simp only [zero_mul, Finsupp.single_zero]
    exact finsupp_sum_const_zero Y
  · intro μ₁ a₁ a₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun μ₂ b => ?_
    rw [add_mul, Finsupp.single_add]

private lemma powerSumMul_add_right (X Y₁ Y₂ : Multiset ℕ →₀ ℤ) :
    powerSumMul X (Y₁ + Y₂) = powerSumMul X Y₁ + powerSumMul X Y₂ := by
  unfold powerSumMul
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun μ₁ a => ?_
  exact Finsupp.sum_add_index' (fun _ => by simp)
    (fun _ b₁ b₂ => by rw [mul_add, Finsupp.single_add])

private lemma powerSumMul_single (μ₁ μ₂ : Multiset ℕ) (c₁ c₂ : ℤ) :
    powerSumMul (Finsupp.single μ₁ c₁) (Finsupp.single μ₂ c₂) =
      Finsupp.single (μ₁ + μ₂) (c₁ * c₂) := by
  unfold powerSumMul
  rw [Finsupp.sum_single_index]
  · exact Finsupp.sum_single_index (by simp)
  · simp only [zero_mul, Finsupp.single_zero]
    exact finsupp_sum_const_zero (Finsupp.single μ₂ c₂)

private lemma powerSumMul_comm (X Y : Multiset ℕ →₀ ℤ) :
    powerSumMul X Y = powerSumMul Y X := by
  induction X using Finsupp.induction_linear with
  | zero => rw [powerSumMul_zero_left, powerSumMul_zero_right]
  | add X₁ X₂ ih₁ ih₂ => rw [powerSumMul_add_left, powerSumMul_add_right, ih₁, ih₂]
  | single μ₁ c₁ =>
    induction Y using Finsupp.induction_linear with
    | zero => rw [powerSumMul_zero_right, powerSumMul_zero_left]
    | add Y₁ Y₂ ihY₁ ihY₂ => rw [powerSumMul_add_right, powerSumMul_add_left, ihY₁, ihY₂]
    | single μ₂ c₂ => rw [powerSumMul_single, powerSumMul_single, add_comm μ₁ μ₂, mul_comm c₁ c₂]

private lemma powerSumMul_assoc (X Y Z : Multiset ℕ →₀ ℤ) :
    powerSumMul (powerSumMul X Y) Z = powerSumMul X (powerSumMul Y Z) := by
  induction X using Finsupp.induction_linear with
  | zero => simp [powerSumMul_zero_left]
  | add X₁ X₂ ih₁ ih₂ => simp [powerSumMul_add_left, ih₁, ih₂]
  | single μ₁ c₁ =>
    induction Y using Finsupp.induction_linear with
    | zero => simp [powerSumMul_zero_left, powerSumMul_zero_right]
    | add Y₁ Y₂ ihY₁ ihY₂ => simp [powerSumMul_add_left, powerSumMul_add_right, ihY₁, ihY₂]
    | single μ₂ c₂ =>
      induction Z using Finsupp.induction_linear with
      | zero => simp [powerSumMul_zero_right]
      | add Z₁ Z₂ ihZ₁ ihZ₂ => simp [powerSumMul_add_right, ihZ₁, ihZ₂]
      | single μ₃ c₃ =>
        simp [powerSumMul_single, add_assoc, mul_assoc]

private instance : Std.Commutative powerSumMul := ⟨powerSumMul_comm⟩
private instance : Std.Associative powerSumMul := ⟨powerSumMul_assoc⟩

private lemma powerSumMul_sum_right {β : Type*} (X : Multiset ℕ →₀ ℤ) (T : Finset β)
    (g : β → Multiset ℕ →₀ ℤ) :
    powerSumMul X (∑ b ∈ T, g b) = ∑ b ∈ T, powerSumMul X (g b) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [powerSumMul_zero_right]
  | @insert b T hb ihT =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, powerSumMul_add_right, ihT]

private lemma powerSumMul_finset_sum {α β : Type*} (S : Finset α) (T : Finset β)
    (f : α → Multiset ℕ →₀ ℤ) (g : β → Multiset ℕ →₀ ℤ) :
    powerSumMul (∑ a ∈ S, f a) (∑ b ∈ T, g b) =
      ∑ p ∈ S ×ˢ T, powerSumMul (f p.1) (g p.2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [powerSumMul_zero_left]
  | @insert a S ha ihS =>
    rw [Finset.sum_insert ha, powerSumMul_add_left, ihS]
    have hprod : insert a S ×ˢ T = (T.image (fun b => (a, b))) ∪ (S ×ˢ T) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨rfl | hx, hy⟩
        · exact Or.inl ⟨y, hy, rfl, rfl⟩
        · exact Or.inr ⟨hx, hy⟩
      · rintro (⟨b, hb, rfl, rfl⟩ | ⟨hx, hy⟩)
        · exact ⟨Or.inl rfl, hb⟩
        · exact ⟨Or.inr hx, hy⟩
    have hdisj : Disjoint (T.image (fun b => (a, b))) (S ×ˢ T) := by
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨b, _, rfl⟩
      exact ha (Finset.mem_product.mp hp₂).1
    rw [hprod, Finset.sum_union hdisj,
        Finset.sum_image (fun b₁ _ b₂ _ h => congrArg Prod.snd h),
        powerSumMul_sum_right]

private noncomputable def rootCompVerts {W : Type*} [Fintype W]
    (r : W) (B : Finset (Sym2 W)) : Finset W := by
  classical
  exact Finset.univ.filter (fun w : W => (spanningEdgeSubgraph B).Reachable r w)

private noncomputable def rootCompSize {W : Type*} [Fintype W]
    (r : W) (B : Finset (Sym2 W)) : ℕ :=
  (rootCompVerts r B).card

private noncomputable def nonRootPartition {W : Type*} [Fintype W]
    (r : W) (B : Finset (Sym2 W)) : Multiset ℕ := by
  classical
  let HB := spanningEdgeSubgraph B
  let _ : Fintype HB.ConnectedComponent := Fintype.ofFinite _
  exact ((Finset.univ : Finset HB.ConnectedComponent).erase (HB.connectedComponentMk r)).val.map
    (fun C => Nat.card C.supp)

/-- Single-part plethystic generator associated to `(R, r)` on a base component of size `s`. -/
noncomputable def fiberPartPlethysm {W : Type*} [Fintype W]
    (R : SimpleGraph W) (r : W) (s : ℕ) : Multiset ℕ →₀ ℤ := by
  classical
  exact ∑ f ∈ Fintype.piFinset (fun _ : Fin s => R.edgeFinset.powerset),
    Finsupp.single
      (({∑ i : Fin s, rootCompSize r (f i)} : Multiset ℕ) +
        (Finset.univ : Finset (Fin s)).val.bind (fun i => nonRootPartition r (f i)))
      ((-1 : ℤ) ^ (∑ i : Fin s, (f i).card))

/-- Linear plethystic operator on `Multiset ℕ →₀ ℤ` induced by a finite rooted graph `(R, r)`. -/
noncomputable def rootedPlethysmMap {W : Type*} [Fintype W]
    (R : SimpleGraph W) (r : W) (X : Multiset ℕ →₀ ℤ) : Multiset ℕ →₀ ℤ :=
  X.sum fun μ c =>
    powerSumScale c ((μ.map (fiberPartPlethysm R r)).fold powerSumMul (Finsupp.single 0 1))

private lemma finset_val_union_disjoint {α : Type*} [DecidableEq α]
    {A B : Finset α} (h : Disjoint A B) : (A ∪ B).val = A.val + B.val := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have haB : a ∉ B := Finset.disjoint_left.mp h (Finset.mem_insert_self a A)
    have hdisj' : Disjoint A B := h.mono_left (Finset.subset_insert a A)
    have haAB : a ∉ A ∪ B := by simp [ha, haB]
    rw [Finset.insert_union, Finset.insert_val_of_notMem haAB,
        Finset.insert_val_of_notMem ha, ih hdisj', Multiset.cons_add]

private noncomputable def combineEdges {V W : Type*} [Fintype V]
    (r : W) (A₀ : Finset (Sym2 V)) (B : V → Finset (Sym2 W)) : Finset (Sym2 (V × W)) := by
  classical
  exact A₀.image (spineEdge r) ∪
    (Finset.univ : Finset V).biUnion (fun v => (B v).image (fiberEdge v))

private lemma combineEdges_card {V W : Type*} [Fintype V]
    {G : SimpleGraph V} (r : W) {A₀ : Finset (Sym2 V)}
    (hA₀ : ∀ e ∈ A₀, e ∈ G.edgeSet) (B : V → Finset (Sym2 W)) :
    (combineEdges r A₀ B).card = A₀.card + ∑ v : V, (B v).card := by
  classical
  unfold combineEdges
  have hdisj : Disjoint (A₀.image (spineEdge r))
      ((Finset.univ : Finset V).biUnion (fun v => (B v).image (fiberEdge v))) := by
    rw [Finset.disjoint_left]
    intro e heS heF
    rcases Finset.mem_image.mp heS with ⟨eG, heA₀, rfl⟩
    rw [Finset.mem_biUnion] at heF
    rcases heF with ⟨v, _, heFv⟩
    rcases Finset.mem_image.mp heFv with ⟨eR, _, heq⟩
    exact spineEdge_ne_fiberEdge r v (G.not_isDiag_of_mem_edgeSet (hA₀ eG heA₀)) eR heq.symm
  rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (spineEdge_injective r),
      Finset.card_biUnion]
  · congr 1
    refine Finset.sum_congr rfl fun v _ =>
      Finset.card_image_of_injective _ (fiberEdge_injective v)
  · intro v₁ _ v₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨b, _, heq⟩
    exact fiberEdge_ne_of_ne hne a b heq.symm

private lemma componentSizePartition_combineEdges {V W : Type*} [Fintype V] [Fintype W]
    (r : W) (A₀ : Finset (Sym2 V)) (B : V → Finset (Sym2 W)) :
    by
      classical
      let H₀ := spanningEdgeSubgraph A₀
      let _ : Fintype H₀.ConnectedComponent := Fintype.ofFinite _
      exact componentSizePartition (combineEdges r A₀ B) =
        ((Finset.univ : Finset H₀.ConnectedComponent).val.map (fun K =>
          ∑ x ∈ Finset.univ.filter (fun x : V => H₀.connectedComponentMk x = K),
            rootCompSize r (B x))) +
        (Finset.univ : Finset V).val.bind (fun v => nonRootPartition r (B v)) := by
  classical
  let H := spanningEdgeSubgraph (combineEdges r A₀ B)
  let H₀ := spanningEdgeSubgraph A₀
  let HB : V → SimpleGraph W := fun v => spanningEdgeSubgraph (B v)
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype H₀.ConnectedComponent := Fintype.ofFinite _
  let _ : ∀ v : V, Fintype (HB v).ConnectedComponent := fun _ => Fintype.ofFinite _
  have hfiber_walk : ∀ (v : V) {w₁ w₂ : W}, (HB v).Reachable w₁ w₂ → H.Reachable (v, w₁) (v, w₂) := by
    intro v w₁ w₂ ⟨p⟩
    induction p with
    | nil => exact Reachable.refl _
    | @cons a c b hadj _ ih =>
      rw [spanningEdgeSubgraph_adj] at hadj
      have hmem : fiberEdge v s(a, c) ∈ combineEdges r A₀ B := by
        unfold combineEdges
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, ?_⟩)
        exact Finset.mem_image_of_mem _ hadj.1
      have hstep : H.Adj (v, a) (v, c) :=
        (spanningEdgeSubgraph_adj _ _ _).mpr ⟨hmem, fun h => hadj.2 (congrArg Prod.snd h)⟩
      exact hstep.reachable.trans ih
  have hspine_walk : ∀ {u v : V}, H₀.Reachable u v → H.Reachable (u, r) (v, r) := by
    intro u v ⟨p⟩
    induction p with
    | nil => exact Reachable.refl _
    | @cons a c b hadj _ ih =>
      rw [spanningEdgeSubgraph_adj] at hadj
      have hmem : spineEdge r s(a, c) ∈ combineEdges r A₀ B :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hadj.1)
      have hstep : H.Adj (a, r) (c, r) :=
        (spanningEdgeSubgraph_adj _ _ _).mpr ⟨hmem, fun h => hadj.2 (congrArg Prod.fst h)⟩
      exact hstep.reachable.trans ih
  have hadj_cases : ∀ {x z : V × W}, H.Adj x z →
      (x.2 = r ∧ z.2 = r ∧ H₀.Adj x.1 z.1) ∨ (x.1 = z.1 ∧ (HB x.1).Adj x.2 z.2) := by
    intro x z hadj
    rw [spanningEdgeSubgraph_adj] at hadj
    rcases hadj with ⟨hmem, hxz⟩
    unfold combineEdges at hmem
    rcases Finset.mem_union.mp hmem with (heS | heF)
    · rcases Finset.mem_image.mp heS with ⟨eG, heA₀, heq⟩
      induction eG using Sym2.ind with
      | _ u₁ u₂ =>
        dsimp [spineEdge] at heq
        rcases Sym2.eq_iff.mp heq with (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have hx1 : x.1 = u₁ := (congrArg Prod.fst h1).symm
          have hz1 : z.1 = u₂ := (congrArg Prod.fst h2).symm
          have hx2 : x.2 = r := (congrArg Prod.snd h1).symm
          have hz2 : z.2 = r := (congrArg Prod.snd h2).symm
          left
          refine ⟨hx2, hz2, (spanningEdgeSubgraph_adj A₀ x.1 z.1).mpr ⟨?_, ?_⟩⟩
          · rwa [hx1, hz1]
          · intro h12; exact hxz (Prod.ext h12 (hx2.trans hz2.symm))
        · have hx1 : x.1 = u₂ := (congrArg Prod.fst h2).symm
          have hz1 : z.1 = u₁ := (congrArg Prod.fst h1).symm
          have hx2 : x.2 = r := (congrArg Prod.snd h2).symm
          have hz2 : z.2 = r := (congrArg Prod.snd h1).symm
          left
          refine ⟨hx2, hz2, (spanningEdgeSubgraph_adj A₀ x.1 z.1).mpr ⟨?_, ?_⟩⟩
          · rw [hx1, hz1, Sym2.eq_swap]; exact heA₀
          · intro h12; exact hxz (Prod.ext h12 (hx2.trans hz2.symm))
    · rw [Finset.mem_biUnion] at heF
      rcases heF with ⟨v, _, heFv⟩
      rcases Finset.mem_image.mp heFv with ⟨eR, heBv, heq⟩
      induction eR using Sym2.ind with
      | _ w₁ w₂ =>
        dsimp [fiberEdge] at heq
        rcases Sym2.eq_iff.mp heq with (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have hvx : v = x.1 := congrArg Prod.fst h1
          have hvz : v = z.1 := congrArg Prod.fst h2
          have hx2 : x.2 = w₁ := (congrArg Prod.snd h1).symm
          have hz2 : z.2 = w₂ := (congrArg Prod.snd h2).symm
          right
          refine ⟨hvx.symm.trans hvz, (spanningEdgeSubgraph_adj (B x.1) x.2 z.2).mpr ⟨?_, ?_⟩⟩
          · rw [hx2, hz2, ← hvx]; exact heBv
          · intro h22; exact hxz (Prod.ext (hvx.symm.trans hvz) h22)
        · have hvx : v = x.1 := congrArg Prod.fst h2
          have hvz : v = z.1 := congrArg Prod.fst h1
          have hx2 : x.2 = w₂ := (congrArg Prod.snd h2).symm
          have hz2 : z.2 = w₁ := (congrArg Prod.snd h1).symm
          right
          refine ⟨hvx.symm.trans hvz, (spanningEdgeSubgraph_adj (B x.1) x.2 z.2).mpr ⟨?_, ?_⟩⟩
          · rw [hx2, hz2, Sym2.eq_swap, ← hvx]; exact heBv
          · intro h22; exact hxz (Prod.ext (hvx.symm.trans hvz) h22)
  have hroot_reach : ∀ (u : V) (y : V × W),
      H.Reachable (u, r) y ↔ H₀.Reachable u y.1 ∧ (HB y.1).Reachable r y.2 := by
    intro u y
    constructor
    · rintro ⟨p⟩
      have hwalk : ∀ {x y : V × W}, H.Walk x y →
          (H₀.Reachable u x.1 ∧ (HB x.1).Reachable r x.2) →
          (H₀.Reachable u y.1 ∧ (HB y.1).Reachable r y.2) := by
        intro x y q
        induction q with
        | nil => exact id
        | @cons x z y hadj _ ih =>
          rintro ⟨hux, hrx⟩
          rcases hadj_cases hadj with (⟨_, hzr, hadj₀⟩ | ⟨hxz1, hadjB⟩)
          · exact ih ⟨hux.trans hadj₀.reachable, hzr.symm ▸ Reachable.refl r⟩
          · rw [← hxz1] at ih
            exact ih ⟨hux, hrx.trans hadjB.reachable⟩
      exact hwalk p ⟨Reachable.refl u, Reachable.refl r⟩
    · rintro ⟨h1, h2⟩
      exact (hspine_walk h1).trans (hfiber_walk y.1 h2)
  have hnonroot_trap : ∀ {x y : V × W}, ¬ (HB x.1).Reachable r x.2 →
      H.Reachable x y → x.1 = y.1 ∧ (HB x.1).Reachable x.2 y.2 := by
    intro x y hnot ⟨p⟩
    have hwalk : ∀ {z y : V × W}, H.Walk z y →
        (x.1 = z.1 ∧ (HB x.1).Reachable x.2 z.2) →
        (x.1 = y.1 ∧ (HB x.1).Reachable x.2 y.2) := by
      intro z y q
      induction q with
      | nil => exact id
      | @cons z t y hadj _ ih =>
        rintro ⟨hxz1, hxz2⟩
        rcases hadj_cases hadj with (⟨hzr, _, _⟩ | ⟨hzt1, hadjB⟩)
        · rw [hzr] at hxz2
          exact False.elim (hnot hxz2.symm)
        · rw [← hxz1] at hadjB
          exact ih ⟨hxz1.trans hzt1, hxz2.trans hadjB.reachable⟩
    exact hwalk p ⟨rfl, Reachable.refl x.2⟩
  -- Split `H.ConnectedComponent` into root-meeting and root-avoiding components
  let isRoot : H.ConnectedComponent → Prop := fun C => ∃ u : V, H.connectedComponentMk (u, r) = C
  let rootComps := (Finset.univ : Finset H.ConnectedComponent).filter isRoot
  let nonRootComps := (Finset.univ : Finset H.ConnectedComponent).filter (fun C => ¬ isRoot C)
  have hunion : rootComps ∪ nonRootComps = Finset.univ := by
    ext C
    rw [Finset.mem_union]
    simp only [rootComps, nonRootComps, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => Classical.em (isRoot C)⟩
  have hdisj_RN : Disjoint rootComps nonRootComps := by
    rw [Finset.disjoint_left]
    intro C h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  -- 1. Evaluate `rootComps` contribution
  let φRoot : H₀.ConnectedComponent → H.ConnectedComponent :=
    ConnectedComponent.lift (fun u => H.connectedComponentMk (u, r))
      (fun u v huv _ => ConnectedComponent.sound (hspine_walk ⟨huv⟩))
  have hφRoot_inj : Function.Injective φRoot := by
    intro K₁ K₂ heq
    induction K₁ using ConnectedComponent.ind with
    | h u =>
      induction K₂ using ConnectedComponent.ind with
      | h v =>
        have hr : H.Reachable (u, r) (v, r) := ConnectedComponent.exact heq
        exact ConnectedComponent.sound ((hroot_reach u (v, r)).mp hr).1
  have hrootComps_eq : (Finset.univ : Finset H₀.ConnectedComponent).image φRoot = rootComps := by
    ext C
    simp only [Finset.mem_image, Finset.mem_univ, true_and, rootComps, Finset.mem_filter, isRoot]
    constructor
    · rintro ⟨K, rfl⟩
      induction K using ConnectedComponent.ind with
      | h u => exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨H₀.connectedComponentMk u, rfl⟩
  have hroot_card : ∀ K : H₀.ConnectedComponent,
      Nat.card (φRoot K).supp =
        ∑ x ∈ Finset.univ.filter (fun x : V => H₀.connectedComponentMk x = K),
          rootCompSize r (B x) := by
    intro K
    induction K using ConnectedComponent.ind with
    | h u =>
      rw [nat_card_supp_eq_filter H (φRoot (H₀.connectedComponentMk u))]
      let SK := Finset.univ.filter (fun x : V => H₀.connectedComponentMk x = H₀.connectedComponentMk u)
      have hfib_union :
          Finset.univ.filter (fun y : V × W => H.connectedComponentMk y = H.connectedComponentMk (u, r)) =
          SK.biUnion (fun x => (rootCompVerts r (B x)).image (fun w => (x, w))) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image, SK, rootCompVerts, ConnectedComponent.eq]
        constructor
        · intro hy
          rcases (hroot_reach u y).mp hy.symm with ⟨h1, h2⟩
          exact ⟨y.1, h1.symm, y.2, h2, Prod.eta y⟩
        · rintro ⟨x, hx, w, hw, rfl⟩
          exact ((hroot_reach u (x, w)).mpr ⟨hx.symm, hw⟩).symm
      change (Finset.univ.filter
        (fun y : V × W => H.connectedComponentMk y = H.connectedComponentMk (u, r))).card = _
      rw [hfib_union, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
        rfl
      · intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        rcases Finset.mem_image.mp hy₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hy₂ with ⟨_, _, heq⟩
        exact hne (congrArg Prod.fst heq).symm
  -- 2. Evaluate `nonRootComps` contribution
  let NR : ∀ v : V, Finset (HB v).ConnectedComponent :=
    fun v => (Finset.univ : Finset (HB v).ConnectedComponent).erase ((HB v).connectedComponentMk r)
  let φNR : ∀ v : V, (HB v).ConnectedComponent → H.ConnectedComponent :=
    fun v => ConnectedComponent.lift (fun w => H.connectedComponentMk (v, w))
      (fun _ _ hw _ => ConnectedComponent.sound (hfiber_walk v ⟨hw⟩))
  have hφNR_injOn : ∀ v : V, Set.InjOn (φNR v) (↑(NR v) : Set (HB v).ConnectedComponent) := by
    intro v D₁ hD₁ D₂ _ heq
    have hne₁ : D₁ ≠ (HB v).connectedComponentMk r := Finset.ne_of_mem_erase hD₁
    induction D₁ using ConnectedComponent.ind with
    | h w₁ =>
      induction D₂ using ConnectedComponent.ind with
      | h w₂ =>
        have hnot : ¬ (HB v).Reachable r w₁ := fun hr => hne₁ (ConnectedComponent.sound hr.symm)
        have hreach : H.Reachable (v, w₁) (v, w₂) := ConnectedComponent.exact heq
        exact ConnectedComponent.sound (hnonroot_trap hnot hreach).2
  have hφNR_disj : ∀ {v₁ v₂ : V}, v₁ ≠ v₂ →
      Disjoint ((NR v₁).image (φNR v₁)) ((NR v₂).image (φNR v₂)) := by
    intro v₁ v₂ hne
    rw [Finset.disjoint_left]
    intro C hC₁ hC₂
    rcases Finset.mem_image.mp hC₁ with ⟨D₁, hD₁, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨D₂, _, heq⟩
    have hne₁ : D₁ ≠ (HB v₁).connectedComponentMk r := Finset.ne_of_mem_erase hD₁
    induction D₁ using ConnectedComponent.ind with
    | h w₁ =>
      induction D₂ using ConnectedComponent.ind with
      | h w₂ =>
        have hnot : ¬ (HB v₁).Reachable r w₁ := fun hr => hne₁ (ConnectedComponent.sound hr.symm)
        have hreach : H.Reachable (v₁, w₁) (v₂, w₂) := ConnectedComponent.exact heq.symm
        exact hne (hnonroot_trap hnot hreach).1
  have hnonRootComps_eq :
      (Finset.univ : Finset V).biUnion (fun v => (NR v).image (φNR v)) = nonRootComps := by
    ext C
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      nonRootComps, Finset.mem_filter, isRoot]
    constructor
    · rintro ⟨v, D, hD, rfl⟩
      have hne : D ≠ (HB v).connectedComponentMk r := Finset.ne_of_mem_erase hD
      induction D using ConnectedComponent.ind with
      | h w =>
        rintro ⟨u, hu⟩
        have hr : H.Reachable (u, r) (v, w) := ConnectedComponent.exact hu
        exact hne (ConnectedComponent.sound ((hroot_reach u (v, w)).mp hr).2.symm)
    · intro hnotR
      induction C using ConnectedComponent.ind with
      | h x =>
        have hnotB : ¬ (HB x.1).Reachable r x.2 := fun hr =>
          hnotR ⟨x.1, ConnectedComponent.sound (hfiber_walk x.1 hr)⟩
        refine ⟨x.1, (HB x.1).connectedComponentMk x.2, ?_, rfl⟩
        exact Finset.mem_erase.mpr
          ⟨fun heq => hnotB (ConnectedComponent.exact heq).symm, Finset.mem_univ _⟩
  have hnonRoot_card : ∀ (v : V) (D : (HB v).ConnectedComponent), D ∈ NR v →
      Nat.card (φNR v D).supp = Nat.card D.supp := by
    intro v D hD
    have hne : D ≠ (HB v).connectedComponentMk r := Finset.ne_of_mem_erase hD
    induction D using ConnectedComponent.ind with
    | h w =>
      have hnot : ¬ (HB v).Reachable r w := fun hr => hne (ConnectedComponent.sound hr.symm)
      rw [nat_card_supp_eq_filter H (φNR v ((HB v).connectedComponentMk w)),
          nat_card_supp_eq_filter (HB v) ((HB v).connectedComponentMk w)]
      have himg :
          Finset.univ.filter (fun y : V × W => H.connectedComponentMk y = H.connectedComponentMk (v, w)) =
          (Finset.univ.filter (fun z : W =>
            (HB v).connectedComponentMk z = (HB v).connectedComponentMk w)).image (fun z => (v, z)) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          ConnectedComponent.eq]
        constructor
        · intro hy
          rcases hnonroot_trap hnot hy.symm with ⟨h1, h2⟩
          exact ⟨y.2, h2.symm, Prod.ext h1 rfl⟩
        · rintro ⟨z, hz, rfl⟩
          exact hfiber_walk v hz
      change (Finset.univ.filter
        (fun y : V × W => H.connectedComponentMk y = H.connectedComponentMk (v, w))).card = _
      rw [himg, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  -- Combine `rootComps` and `nonRootComps` multisets
  unfold componentSizePartition
  change (Finset.univ : Finset H.ConnectedComponent).val.map (fun C => Nat.card C.supp) = _
  rw [← hunion, finset_val_union_disjoint hdisj_RN, Multiset.map_add]
  congr 1
  · rw [← hrootComps_eq, Finset.image_val_of_injOn (fun x _ y _ h => hφRoot_inj h),
        Multiset.map_map]
    exact Multiset.map_congr rfl (fun K _ => hroot_card K)
  ·-- Induction over `S : Finset V` to turn `biUnion` val map into `val.bind`
    have hbind_eq : ∀ S : Finset V,
        (S.biUnion (fun v => (NR v).image (φNR v))).val.map (fun C => Nat.card C.supp) =
        S.val.bind (fun v => nonRootPartition r (B v)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert v S hv ih =>
        have hdisj_v : Disjoint ((NR v).image (φNR v))
            (S.biUnion (fun u => (NR u).image (φNR u))) := by
          rw [Finset.disjoint_biUnion_right]
          intro u hu
          exact hφNR_disj (fun h => hv (h ▸ hu))
        rw [Finset.biUnion_insert, finset_val_union_disjoint hdisj_v, Multiset.map_add,
            Finset.insert_val_of_notMem hv, Multiset.cons_bind, ih]
        congr 1
        rw [Finset.image_val_of_injOn (hφNR_injOn v), Multiset.map_map]
        exact Multiset.map_congr rfl (fun D hD => hnonRoot_card v D hD)
    rw [← hnonRootComps_eq, hbind_eq Finset.univ]

private noncomputable def supportedFiberConfigs {V W : Type*} [Fintype V] [Fintype W]
    (U : Finset V) (R : SimpleGraph W) : Finset (V → Finset (Sym2 W)) := by
  classical
  exact Fintype.piFinset fun v : V => if v ∈ U then R.edgeFinset.powerset else {∅}

private lemma single_component_fiber_sum {V W : Type*} [Fintype V] [Fintype W]
    (U : Finset V) (R : SimpleGraph W) (r : W) :
    by
      classical
      exact (∑ B ∈ supportedFiberConfigs U R,
        Finsupp.single
          (({∑ v ∈ U, rootCompSize r (B v)} : Multiset ℕ) +
            U.val.bind (fun v => nonRootPartition r (B v)))
          ((-1 : ℤ) ^ (∑ v ∈ U, (B v).card))) =
        fiberPartPlethysm R r U.card := by
  classical
  unfold fiberPartPlethysm supportedFiberConfigs
  let e : Fin U.card ≃ {v : V // v ∈ U} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let Φ : (Fin U.card → Finset (Sym2 W)) → (V → Finset (Sym2 W)) :=
    fun f v => if hv : v ∈ U then f (e.symm ⟨v, hv⟩) else ∅
  symm
  refine Finset.sum_bij (fun f _ => Φ f) ?_ ?_ ?_ ?_
  · intro f hf
    rw [Fintype.mem_piFinset] at hf ⊢
    intro v
    by_cases hv : v ∈ U
    · simp only [Φ, hv, ↓reduceDIte, ↓reduceIte]
      exact hf (e.symm ⟨v, hv⟩)
    · simp [Φ, hv]
  · intro f₁ _ f₂ _ heq
    funext i
    have h := congrFun heq (e i).1
    simp only [Φ, (e i).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at h
    exact h
  · intro B hB
    rw [Fintype.mem_piFinset] at hB
    refine ⟨fun i => B (e i).1, Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
    · have hi := hB (e i).1
      simpa [(e i).2] using hi
    · funext v
      by_cases hv : v ∈ U
      · simp [Φ, hv]
      · have hnot := hB v
        simp only [hv, ↓reduceIte, Finset.mem_singleton] at hnot
        simp [Φ, hv, hnot]
  · intro f _
    have hsum_root : (∑ i : Fin U.card, rootCompSize r (f i)) =
        ∑ v ∈ U, rootCompSize r (Φ f v) := by
      rw [← Finset.sum_attach U]
      refine Fintype.sum_equiv e _ _ fun i => ?_
      simp [Φ, (e i).2]
    have hsum_card : (∑ i : Fin U.card, (f i).card) =
        ∑ v ∈ U, (Φ f v).card := by
      rw [← Finset.sum_attach U]
      refine Fintype.sum_equiv e _ _ fun i => ?_
      simp [Φ, (e i).2]
    have hbind_nr : (Finset.univ : Finset (Fin U.card)).val.bind (fun i => nonRootPartition r (f i)) =
        U.val.bind (fun v => nonRootPartition r (Φ f v)) := by
      have himg : (Finset.univ : Finset (Fin U.card)).image (fun i => (e i).1) = U := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2,
               fun hv => ⟨e.symm ⟨v, hv⟩, by simp⟩⟩
      have hinj : Function.Injective (fun i : Fin U.card => (e i).1) :=
        fun i j h => e.injective (Subtype.ext h)
      have hUval : U.val = ((Finset.univ : Finset (Fin U.card)).image (fun i => (e i).1)).val :=
        congrArg Finset.val himg.symm
      conv_rhs => rw [hUval]
      rw [Finset.image_val_of_injOn (fun i _ j _ h => hinj h), Multiset.bind_map]
      refine Multiset.bind_congr fun i _ => ?_
      simp [Φ, (e i).2]
    rw [hsum_root, hsum_card, hbind_nr]

/-- **Exact Rooted-Product Power-Sum Plethysm Theorem**:
for **every** finite simple graph `G` and **every** finite rooted simple graph `(R, r)`,
`chromaticPowerSum (rootedProduct G R r) = rootedPlethysmMap R r (chromaticPowerSum G)`. -/
theorem chromaticPowerSum_rootedProduct_eq_plethysm {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (R : SimpleGraph W) (r : W) :
    chromaticPowerSum (rootedProduct G R r) = rootedPlethysmMap R r (chromaticPowerSum G) := by
  classical
  have hlin_add : ∀ X Y : Multiset ℕ →₀ ℤ,
      rootedPlethysmMap R r (X + Y) = rootedPlethysmMap R r X + rootedPlethysmMap R r Y := by
    intro X Y
    unfold rootedPlethysmMap
    exact Finsupp.sum_add_index'
      (fun _ => by
        unfold powerSumScale
        simp only [zero_mul, Finsupp.single_zero]
        exact finsupp_sum_const_zero _)
      (fun _ c₁ c₂ => by
        unfold powerSumScale
        rw [← Finsupp.sum_add]
        refine Finsupp.sum_congr fun _ d => ?_
        rw [add_mul, Finsupp.single_add])
  have hlin_zero : rootedPlethysmMap R r 0 = 0 := by
    unfold rootedPlethysmMap
    exact Finsupp.sum_zero_index
  have hrhs : rootedPlethysmMap R r (chromaticPowerSum G) =
      ∑ A₀ ∈ G.edgeFinset.powerset,
        powerSumScale ((-1 : ℤ) ^ A₀.card)
          (((componentSizePartition A₀).map (fiberPartPlethysm R r)).fold
            powerSumMul (Finsupp.single 0 1)) := by
    unfold chromaticPowerSum
    have hsum_map : ∀ S : Finset (Finset (Sym2 V)),
        rootedPlethysmMap R r (∑ A₀ ∈ S, Finsupp.single (componentSizePartition A₀) ((-1 : ℤ) ^ A₀.card)) =
        ∑ A₀ ∈ S, powerSumScale ((-1 : ℤ) ^ A₀.card)
          (((componentSizePartition A₀).map (fiberPartPlethysm R r)).fold
            powerSumMul (Finsupp.single 0 1)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [hlin_zero]
      | @insert A₀ S hA₀ ih =>
        rw [Finset.sum_insert hA₀, hlin_add, ih, Finset.sum_insert hA₀]
        congr 1
        unfold rootedPlethysmMap
        refine Finsupp.sum_single_index ?_
        unfold powerSumScale
        simp only [zero_mul, Finsupp.single_zero]
        exact finsupp_sum_const_zero _
    exact hsum_map G.edgeFinset.powerset
  rw [hrhs]
  -- Decompose `(rootedProduct G R r).edgeFinset.powerset` as `(A₀, B)` via `combineEdges`
  unfold chromaticPowerSum
  let P_B := Fintype.piFinset (fun _ : V => R.edgeFinset.powerset)
  have hbij_pow :
      (∑ A ∈ (rootedProduct G R r).edgeFinset.powerset,
        Finsupp.single (componentSizePartition A) ((-1 : ℤ) ^ A.card)) =
      ∑ p ∈ G.edgeFinset.powerset ×ˢ P_B,
        Finsupp.single (componentSizePartition (combineEdges r p.1 p.2))
          ((-1 : ℤ) ^ (combineEdges r p.1 p.2).card) := by
    symm
    refine Finset.sum_bij (fun p _ => combineEdges r p.1 p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ⟨A₀, B⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hA₀, hB⟩
      rw [Finset.mem_powerset] at hA₀ ⊢
      rw [Fintype.mem_piFinset] at hB
      rw [rootedProduct_edgeFinset_eq]
      intro e he
      unfold combineEdges at he
      rcases Finset.mem_union.mp he with (heS | heF)
      · rcases Finset.mem_image.mp heS with ⟨eG, heA₀, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hA₀ heA₀))
      · rw [Finset.mem_biUnion] at heF
        rcases heF with ⟨v, _, heFv⟩
        rcases Finset.mem_image.mp heFv with ⟨eR, heBv, rfl⟩
        exact Finset.mem_union_right _
          ((mem_allFiberEdges_iff R _).mpr
            ⟨v, eR, SimpleGraph.mem_edgeFinset.mp (Finset.mem_powerset.mp (hB v) heBv), rfl⟩)
    · intro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨hA₁, hB₁⟩
      rcases Finset.mem_product.mp hp₂ with ⟨hA₂, hB₂⟩
      rw [Finset.mem_powerset] at hA₁ hA₂
      rw [Fintype.mem_piFinset] at hB₁ hB₂
      have hA_eq : A₁ = A₂ := by
        ext eG
        constructor
        · intro he1
          have hmem : spineEdge r eG ∈ combineEdges r A₂ B₂ :=
            heq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ he1)
          rcases Finset.mem_union.mp hmem with (hS | hF)
          · rcases Finset.mem_image.mp hS with ⟨eG', he2, hse⟩
            exact (spineEdge_injective r hse) ▸ he2
          · rw [Finset.mem_biUnion] at hF
            rcases hF with ⟨v, _, hFv⟩
            rcases Finset.mem_image.mp hFv with ⟨eR, _, hfe⟩
            exact False.elim (spineEdge_ne_fiberEdge r v
              (G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hA₁ he1))) eR hfe.symm)
        · intro he2
          have hmem : spineEdge r eG ∈ combineEdges r A₁ B₁ :=
            heq.symm ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ he2)
          rcases Finset.mem_union.mp hmem with (hS | hF)
          · rcases Finset.mem_image.mp hS with ⟨eG', he1, hse⟩
            exact (spineEdge_injective r hse) ▸ he1
          · rw [Finset.mem_biUnion] at hF
            rcases hF with ⟨v, _, hFv⟩
            rcases Finset.mem_image.mp hFv with ⟨eR, _, hfe⟩
            exact False.elim (spineEdge_ne_fiberEdge r v
              (G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hA₂ he2))) eR hfe.symm)
      have hB_eq : B₁ = B₂ := by
        ext v eR
        constructor
        · intro he1
          have hmem : fiberEdge v eR ∈ combineEdges r A₂ B₂ := by
            rw [← heq]; unfold combineEdges
            exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, Finset.mem_image_of_mem _ he1⟩)
          rcases Finset.mem_union.mp hmem with (hS | hF)
          · rcases Finset.mem_image.mp hS with ⟨eG, heA₂, hse⟩
            exact False.elim (spineEdge_ne_fiberEdge r v
              (G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hA₂ heA₂))) eR hse)
          · rw [Finset.mem_biUnion] at hF
            rcases hF with ⟨v', _, hFv'⟩
            rcases Finset.mem_image.mp hFv' with ⟨eR', he2, hfe⟩
            by_cases hvv : v' = v
            · rw [hvv] at hfe he2
              exact (fiberEdge_injective v hfe) ▸ he2
            · exact False.elim (fiberEdge_ne_of_ne hvv eR' eR hfe)
        · intro he2
          have hmem : fiberEdge v eR ∈ combineEdges r A₁ B₁ := by
            rw [heq]; unfold combineEdges
            exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, Finset.mem_image_of_mem _ he2⟩)
          rcases Finset.mem_union.mp hmem with (hS | hF)
          · rcases Finset.mem_image.mp hS with ⟨eG, heA₁, hse⟩
            exact False.elim (spineEdge_ne_fiberEdge r v
              (G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hA₁ heA₁))) eR hse)
          · rw [Finset.mem_biUnion] at hF
            rcases hF with ⟨v', _, hFv'⟩
            rcases Finset.mem_image.mp hFv' with ⟨eR', he1, hfe⟩
            by_cases hvv : v' = v
            · rw [hvv] at hfe he1
              exact (fiberEdge_injective v hfe) ▸ he1
            · exact False.elim (fiberEdge_ne_of_ne hvv eR' eR hfe)
      exact Prod.ext hA_eq hB_eq
    · intro A hA
      rw [Finset.mem_powerset, rootedProduct_edgeFinset_eq] at hA
      let A₀ := G.edgeFinset.filter (fun eG => spineEdge r eG ∈ A)
      let B : V → Finset (Sym2 W) := fun v => R.edgeFinset.filter (fun eR => fiberEdge v eR ∈ A)
      refine ⟨(A₀, B), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
        Fintype.mem_piFinset.mpr fun _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩, ?_⟩
      ext e
      unfold combineEdges
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨eG, heA₀, rfl⟩ | ⟨v, eR, heBv, rfl⟩)
        · exact (Finset.mem_filter.mp heA₀).2
        · exact (Finset.mem_filter.mp heBv).2
      · intro heA
        rcases Finset.mem_union.mp (hA heA) with (heS | heF)
        · rcases Finset.mem_image.mp heS with ⟨eG, heG, rfl⟩
          exact Or.inl ⟨eG, Finset.mem_filter.mpr ⟨heG, heA⟩, rfl⟩
        · rcases (mem_allFiberEdges_iff R e).mp heF with ⟨v, eR, heR, rfl⟩
          exact Or.inr ⟨v, eR, Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr heR, heA⟩, rfl⟩
  rw [hbij_pow, Finset.sum_product]
  refine Finset.sum_congr rfl fun A₀ hA₀ => ?_
  have hA₀_sub : ∀ e ∈ A₀, e ∈ G.edgeSet :=
    fun e he => SimpleGraph.mem_edgeFinset.mp (Finset.mem_powerset.mp hA₀ he)
  let H₀ := spanningEdgeSubgraph A₀
  let _ : Fintype H₀.ConnectedComponent := Fintype.ofFinite _
  let suppFinset : H₀.ConnectedComponent → Finset V :=
    fun K => Finset.univ.filter (fun v : V => H₀.connectedComponentMk v = K)
  have hsupp_disj : ∀ {K₁ K₂ : H₀.ConnectedComponent}, K₁ ≠ K₂ →
      Disjoint (suppFinset K₁) (suppFinset K₂) := by
    intro K₁ K₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
  -- Induction over subsets `T : Finset H₀.ConnectedComponent`
  have hfactor : ∀ T : Finset H₀.ConnectedComponent,
      (∑ B ∈ supportedFiberConfigs (T.biUnion suppFinset) R,
        Finsupp.single
          ((T.val.map (fun K => ∑ v ∈ suppFinset K, rootCompSize r (B v))) +
            (T.biUnion suppFinset).val.bind (fun v => nonRootPartition r (B v)))
          ((-1 : ℤ) ^ (∑ v ∈ T.biUnion suppFinset, (B v).card))) =
      (T.val.map (fun K => fiberPartPlethysm R r (suppFinset K).card)).fold
        powerSumMul (Finsupp.single 0 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have hempty_cfg : supportedFiberConfigs (∅ : Finset V) R = {fun _ => ∅} := by
        ext B
        simp only [supportedFiberConfigs, Fintype.mem_piFinset, Finset.notMem_empty, ↓reduceIte,
          Finset.mem_singleton]
        exact ⟨fun h => funext h, fun h v => by rw [h]⟩
      simp [hempty_cfg]
    | @insert K T hKT ihT =>
      let U₁ := suppFinset K
      let U₂ := T.biUnion suppFinset
      have hdisj_U : Disjoint U₁ U₂ := by
        rw [Finset.disjoint_biUnion_right]
        intro K' hK'
        exact hsupp_disj (fun h => hKT (h ▸ hK'))
      rw [Finset.insert_val_of_notMem hKT, Multiset.map_cons, Multiset.fold_cons_left, ← ihT,
          ← single_component_fiber_sum U₁ R r, powerSumMul_finset_sum]
      rw [Finset.biUnion_insert]
      symm
      refine Finset.sum_bij
        (fun p _ => fun v => if v ∈ U₁ then p.1 v else p.2 v) ?_ ?_ ?_ ?_
      · intro ⟨B₁, B₂⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hB₁, hB₂⟩
        rw [supportedFiberConfigs, Fintype.mem_piFinset] at hB₁ hB₂ ⊢
        dsimp only at hB₁ hB₂ ⊢
        intro v
        change (if v ∈ U₁ then B₁ v else B₂ v) ∈
          if v ∈ U₁ ∪ U₂ then R.edgeFinset.powerset else {∅}
        by_cases hv₁ : v ∈ U₁
        · have hvU : v ∈ U₁ ∪ U₂ := Finset.mem_union_left _ hv₁
          have h1 := hB₁ v
          simp only [hv₁, ↓reduceIte] at h1
          simp only [hv₁, hvU, ↓reduceIte]
          exact h1
        · by_cases hv₂ : v ∈ U₂
          · have hvU : v ∈ U₁ ∪ U₂ := Finset.mem_union_right _ hv₂
            have h2 : B₂ v ∈ if v ∈ U₂ then R.edgeFinset.powerset else {∅} := hB₂ v
            simp only [hv₂, ↓reduceIte] at h2
            simp only [hv₁, hvU, ↓reduceIte]
            exact h2
          · have hvU : v ∉ U₁ ∪ U₂ := by simp [hv₁, hv₂]
            have h2 : B₂ v ∈ if v ∈ U₂ then R.edgeFinset.powerset else {∅} := hB₂ v
            simp only [hv₂, ↓reduceIte] at h2
            simp only [hv₁, hvU, ↓reduceIte]
            exact h2
      · intro ⟨B₁, B₂⟩ hp ⟨C₁, C₂⟩ hq heq
        rcases Finset.mem_product.mp hp with ⟨hB₁, hB₂⟩
        rcases Finset.mem_product.mp hq with ⟨hC₁, hC₂⟩
        rw [supportedFiberConfigs, Fintype.mem_piFinset] at hB₁ hB₂ hC₁ hC₂
        dsimp only at hB₁ hB₂ hC₁ hC₂ heq
        apply Prod.ext
        · funext v
          change B₁ v = C₁ v
          by_cases hv₁ : v ∈ U₁
          · have h := congrFun heq v
            simp only [hv₁, ↓reduceIte] at h
            exact h
          · have h1 := hB₁ v; have h2 := hC₁ v
            simp only [hv₁, ↓reduceIte, Finset.mem_singleton] at h1 h2
            rw [h1, h2]
        · funext v
          change B₂ v = C₂ v
          by_cases hv₂ : v ∈ U₂
          · have hv₁ : v ∉ U₁ := Finset.disjoint_right.mp hdisj_U hv₂
            have h := congrFun heq v
            simp only [hv₁, ↓reduceIte] at h
            exact h
          · have h1 : B₂ v ∈ if v ∈ U₂ then R.edgeFinset.powerset else {∅} := hB₂ v
            have h2 : C₂ v ∈ if v ∈ U₂ then R.edgeFinset.powerset else {∅} := hC₂ v
            simp only [hv₂, ↓reduceIte, Finset.mem_singleton] at h1 h2
            rw [h1, h2]
      · intro B hB
        rw [supportedFiberConfigs, Fintype.mem_piFinset] at hB
        let B₁ : V → Finset (Sym2 W) := fun v => if v ∈ U₁ then B v else ∅
        let B₂ : V → Finset (Sym2 W) := fun v => if v ∈ U₂ then B v else ∅
        refine ⟨(B₁, B₂), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · rw [supportedFiberConfigs, Fintype.mem_piFinset]
          intro v
          by_cases hv₁ : v ∈ U₁
          · have hvU : v ∈ U₁ ∪ U₂ := Finset.mem_union_left _ hv₁
            have h := hB v
            change B v ∈ if v ∈ U₁ ∪ U₂ then R.edgeFinset.powerset else {∅} at h
            simp only [hvU, ↓reduceIte] at h
            simp only [B₁, hv₁, ↓reduceIte]
            exact h
          · simp only [B₁, hv₁, ↓reduceIte, Finset.mem_singleton]
        · rw [supportedFiberConfigs, Fintype.mem_piFinset]
          intro v
          change B₂ v ∈ if v ∈ U₂ then R.edgeFinset.powerset else {∅}
          by_cases hv₂ : v ∈ U₂
          · have hvU : v ∈ U₁ ∪ U₂ := Finset.mem_union_right _ hv₂
            have h := hB v
            change B v ∈ if v ∈ U₁ ∪ U₂ then R.edgeFinset.powerset else {∅} at h
            simp only [hvU, ↓reduceIte] at h
            simp only [B₂, hv₂, ↓reduceIte]
            exact h
          · simp only [B₂, hv₂, ↓reduceIte, Finset.mem_singleton]
        · funext v
          dsimp only [B₁, B₂]
          by_cases hv₁ : v ∈ U₁
          · simp only [hv₁, ↓reduceIte]
          · by_cases hv₂ : v ∈ U₂
            · simp only [hv₁, hv₂, ↓reduceIte]
            · have hvU : v ∉ U₁ ∪ U₂ := by simp [hv₁, hv₂]
              have h0 := hB v
              change B v ∈ if v ∈ U₁ ∪ U₂ then R.edgeFinset.powerset else {∅} at h0
              simp only [hvU, ↓reduceIte, Finset.mem_singleton] at h0
              simp only [hv₁, hv₂, ↓reduceIte, h0]
      · intro ⟨B₁, B₂⟩ _
        dsimp only
        rw [powerSumMul_single]
        let Bm : V → Finset (Sym2 W) := fun v => if v ∈ U₁ then B₁ v else B₂ v
        have hroot₁ : (∑ v ∈ U₁, rootCompSize r (Bm v)) = ∑ v ∈ U₁, rootCompSize r (B₁ v) :=
          Finset.sum_congr rfl fun v hv => by simp [Bm, hv]
        have hroot₂ : T.val.map (fun K' => ∑ v ∈ suppFinset K', rootCompSize r (Bm v)) =
            T.val.map (fun K' => ∑ v ∈ suppFinset K', rootCompSize r (B₂ v)) := by
          refine Multiset.map_congr rfl fun K' hK' => Finset.sum_congr rfl fun v hv => ?_
          have hv₂ : v ∈ U₂ := Finset.mem_biUnion.mpr ⟨K', Finset.mem_def.mpr hK', hv⟩
          have hv₁ : v ∉ U₁ := Finset.disjoint_right.mp hdisj_U hv₂
          simp [Bm, hv₁]
        have hnr_split : (U₁ ∪ U₂).val.bind (fun v => nonRootPartition r (Bm v)) =
            U₁.val.bind (fun v => nonRootPartition r (B₁ v)) +
              U₂.val.bind (fun v => nonRootPartition r (B₂ v)) := by
          rw [finset_val_union_disjoint hdisj_U, Multiset.add_bind]
          congr 1
          · exact Multiset.bind_congr fun v hv => by simp [Bm, Finset.mem_def.mpr hv]
          · exact Multiset.bind_congr fun v hv => by
              have hv₁ : v ∉ U₁ := Finset.disjoint_right.mp hdisj_U (Finset.mem_def.mpr hv)
              simp [Bm, hv₁]
        have hcard_split : (∑ v ∈ U₁ ∪ U₂, (Bm v).card) =
            (∑ v ∈ U₁, (B₁ v).card) + (∑ v ∈ U₂, (B₂ v).card) := by
          rw [Finset.sum_union hdisj_U]
          congr 1
          · exact Finset.sum_congr rfl fun v hv => by simp [Bm, hv]
          · exact Finset.sum_congr rfl fun v hv => by
              have hv₁ : v ∉ U₁ := Finset.disjoint_right.mp hdisj_U hv
              simp [Bm, hv₁]
        rw [Multiset.map_cons]
        change Finsupp.single _ _ =
          Finsupp.single
            ((({∑ v ∈ U₁, rootCompSize r (Bm v)} : Multiset ℕ) +
              T.val.map (fun K' => ∑ v ∈ suppFinset K', rootCompSize r (Bm v))) +
              (U₁ ∪ U₂).val.bind (fun v => nonRootPartition r (Bm v)))
            ((-1 : ℤ) ^ (∑ v ∈ U₁ ∪ U₂, (Bm v).card))
        rw [hroot₁, hroot₂, hnr_split, hcard_split, pow_add]
        congr 1
        dsimp only [U₂]
        simp only [add_assoc, add_left_comm, add_comm]
  -- Specialize `hfactor` at `T = Finset.univ`
  have huniv_biUnion : (Finset.univ : Finset H₀.ConnectedComponent).biUnion suppFinset =
      Finset.univ := by
    ext v; simp [suppFinset]
  have hcfg_univ : supportedFiberConfigs (Finset.univ : Finset V) R = P_B := by
    ext B; simp [supportedFiberConfigs, P_B]
  have hpart_map :
      (componentSizePartition A₀).map (fiberPartPlethysm R r) =
      (Finset.univ : Finset H₀.ConnectedComponent).val.map
        (fun K => fiberPartPlethysm R r (suppFinset K).card) := by
    unfold componentSizePartition
    change ((Finset.univ : Finset H₀.ConnectedComponent).val.map (fun K => Nat.card K.supp)).map _ = _
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun K _ => ?_
    change fiberPartPlethysm R r (Nat.card K.supp) = fiberPartPlethysm R r (suppFinset K).card
    rw [nat_card_supp_eq_filter H₀ K]
  have hfactor_univ := hfactor Finset.univ
  rw [huniv_biUnion, hcfg_univ, ← hpart_map] at hfactor_univ
  rw [← hfactor_univ]
  -- Move `powerSumScale ((-1)^A₀.card)` inside the `P_B` sum
  have hscale_sum :
      ∀ (S : Finset (V → Finset (Sym2 W))) (g : (V → Finset (Sym2 W)) → Multiset ℕ)
        (h : (V → Finset (Sym2 W)) → ℤ),
        powerSumScale ((-1 : ℤ) ^ A₀.card) (∑ B ∈ S, Finsupp.single (g B) (h B)) =
          ∑ B ∈ S, Finsupp.single (g B) ((-1 : ℤ) ^ A₀.card * h B) := by
    intro S g h
    induction S using Finset.induction_on with
    | empty => simp [powerSumScale_zero]
    | @insert B S hBS ih =>
      rw [Finset.sum_insert hBS, powerSumScale_add, powerSumScale_single, ih,
          Finset.sum_insert hBS]
  rw [hscale_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  dsimp only
  rw [componentSizePartition_combineEdges r A₀ B,
      combineEdges_card (G := G) r hA₀_sub B, pow_add]

/-- **Universal Rooted-Tree Bidirectional Cancellation Theorem**:
for **any** finite rooted tree `(R, r)` and **any** finite simple graphs `G₁, G₂`,
`chromaticPowerSum (rootedProduct G₁ R r) = chromaticPowerSum (rootedProduct G₂ R r) ↔
  chromaticPowerSum G₁ = chromaticPowerSum G₂`. -/
theorem chromaticPowerSum_rootedProduct_eq_iff {V₁ V₂ W : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {R : SimpleGraph W} (hR : R.IsTree) (r : W) :
    chromaticPowerSum (rootedProduct G₁ R r) = chromaticPowerSum (rootedProduct G₂ R r) ↔
      chromaticPowerSum G₁ = chromaticPowerSum G₂ := by
  refine ⟨chromaticPowerSum_eq_of_rootedProduct_eq hR r, fun heq => ?_⟩
  rw [chromaticPowerSum_rootedProduct_eq_plethysm G₁ R r,
      chromaticPowerSum_rootedProduct_eq_plethysm G₂ R r, heq]

end UniversalPlethysmAndCancellation

section UniformLeafExtensionLifting

/-- Attaching `q` pendant leaves to every vertex of `H` via `rootedProduct H (starGraph q) 0`. -/
abbrev uniformLeafExtension (q : ℕ) {W : Type*} (H : SimpleGraph W) :
    SimpleGraph (W × Fin (q + 1)) :=
  rootedProduct H (starGraph q) 0

/-- Iterated vertex type for repeated uniform leaf extensions along `qs : List ℕ`. -/
def IteratedLeafVerts (W : Type*) : List ℕ → Type _
  | [] => W
  | q :: qs => IteratedLeafVerts W qs × Fin (q + 1)

instance instFintypeIteratedLeafVerts (W : Type*) [inst : Fintype W] :
    (qs : List ℕ) → Fintype (IteratedLeafVerts W qs)
  | [] => inst
  | _ :: qs => @instFintypeProd _ _ (instFintypeIteratedLeafVerts W qs) inferInstance

/-- Iterated uniform leaf extension `C_{q₁ + 1}(⋯ C_{q_r + 1}(H) ⋯)`. -/
def iteratedUniformLeafExtension {W : Type*} (H : SimpleGraph W) :
    (qs : List ℕ) → SimpleGraph (IteratedLeafVerts W qs)
  | [] => H
  | q :: qs => uniformLeafExtension q (iteratedUniformLeafExtension H qs)

theorem isTree_iteratedUniformLeafExtension {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hH : H.IsTree) (qs : List ℕ) :
    (iteratedUniformLeafExtension H qs).IsTree := by
  induction qs with
  | nil => exact hH
  | cons q qs ih => exact isTree_rootedProduct ih (isTree_starGraph q) 0

private lemma exists_neighbor_of_connected_ge_two {U : Type*} [Fintype U]
    {G : SimpleGraph U} (hconn : G.Connected) (hm : 2 ≤ Fintype.card U) (u : U) :
    ∃ u' : U, G.Adj u u' := by
  classical
  have hlt : ({u} : Finset U).card < (Finset.univ : Finset U).card := by
    rw [Finset.card_singleton, Finset.card_univ]; omega
  obtain ⟨z, _, hzu⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rcases hconn u z with ⟨p⟩
  cases p with
  | nil => exact False.elim (hzu (Finset.mem_singleton_self u))
  | @cons _ u' _ hadj _ => exact ⟨u', hadj⟩

lemma leafCount_uniformLeafExtension {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hH : H.IsTree) (hm : 2 ≤ Fintype.card W)
    {q : ℕ} (hq : 1 ≤ q) :
    leafCount (uniformLeafExtension q H) = Fintype.card W * q := by
  classical
  unfold leafCount
  let U := uniformLeafExtension q H
  have hfilt : (Finset.univ.filter (fun x : W × Fin (q + 1) => U.degree x = 1)) =
      (Finset.univ : Finset W) ×ˢ ((Finset.univ : Finset (Fin (q + 1))).erase 0) := by
    ext ⟨w, i⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
        ← SimpleGraph.card_neighborFinset_eq_degree]
    simp only [Finset.mem_univ, true_and, and_true]
    by_cases hi0 : i = 0
    · subst hi0
      rcases exists_neighbor_of_connected_ge_two hH.connected hm w with ⟨w', hadjW⟩
      let y₁ : W × Fin (q + 1) := (w', 0)
      let y₂ : W × Fin (q + 1) := (w, ⟨1, by omega⟩)
      have hne : y₁ ≠ y₂ := fun h => by
        have := congrArg (fun p : W × Fin (q + 1) => p.2.val) h
        dsimp [y₁, y₂] at this
        omega
      have hsub : ({y₁, y₂} : Finset (W × Fin (q + 1))) ⊆ U.neighborFinset (w, 0) := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset]
        rcases Finset.mem_insert.mp hy with (rfl | hy')
        · exact Or.inl ⟨rfl, rfl, hadjW⟩
        · rw [Finset.mem_singleton.mp hy']
          exact Or.inr ⟨rfl, Or.inl ⟨rfl, by change (1 : ℕ) ≠ 0; decide⟩⟩
      have hge2 : 2 ≤ (U.neighborFinset (w, 0)).card := by
        calc 2 = ({y₁, y₂} : Finset (W × Fin (q + 1))).card := (Finset.card_pair hne).symm
          _ ≤ (U.neighborFinset (w, 0)).card := Finset.card_le_card hsub
      exact ⟨fun h1 => by omega, fun h => False.elim (h rfl)⟩
    · have hnb : U.neighborFinset (w, i) = {(w, 0)} := by
        ext ⟨w', j⟩
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · rintro (⟨hi_eq, _, _⟩ | ⟨hww, hadjS⟩)
          · exact False.elim (hi0 hi_eq)
          · rcases hadjS with (⟨hi_val, _⟩ | ⟨hj_val, _⟩)
            · exact False.elim (hi0 (Fin.ext hi_val))
            · exact Prod.ext hww.symm (Fin.ext hj_val)
        · intro heq
          rcases Prod.mk.injEq _ _ _ _ ▸ heq with ⟨rfl, rfl⟩
          exact Or.inr ⟨rfl, Or.inr ⟨rfl, Fin.val_ne_of_ne hi0⟩⟩
      rw [hnb, Finset.card_singleton]
      exact ⟨fun _ => hi0, fun _ => rfl⟩
  rw [hfilt, Finset.card_product, Finset.card_univ,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
  have hsub1 : q + 1 - 1 = q := by omega
  rw [hsub1]

/-- **Global CSF-Recognizability of Uniform Leaf Extensions**:
if `H` is any tree and `q ≥ 1`, then **every** finite simple graph `G` whose chromatic symmetric
function equals that of `uniformLeafExtension q H` is isomorphic to `uniformLeafExtension q H'`
for an induced tree `H' = G.induce I` having `chromaticPowerSum H' = chromaticPowerSum H`. -/
theorem exists_tree_iso_uniformLeafExtension_of_chromaticPowerSum_eq
    {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) {H : SimpleGraph W} (hH : H.IsTree)
    {q : ℕ} (hq : 1 ≤ q)
    (heq : chromaticPowerSum G = chromaticPowerSum (uniformLeafExtension q H)) :
    ∃ I : Finset V,
      (G.induce (↑I : Set V)).IsTree ∧
      Nonempty (G ≃g uniformLeafExtension q (G.induce (↑I : Set V))) ∧
      chromaticPowerSum (G.induce (↑I : Set V)) = chromaticPowerSum H := by
  classical
  have hW_pos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr hH.connected.nonempty
  by_cases hm : 2 ≤ Fintype.card W
  · -- Case `Fintype.card W ≥ 2`: leaf counting + balanced `(q + 1)^m` partition + pigeonhole
    let m := Fintype.card W
    have hU_tree : (uniformLeafExtension q H).IsTree :=
      isTree_rootedProduct hH (isTree_starGraph q) 0
    rcases isTree_of_chromaticPowerSum_eq_isTree hU_tree heq with ⟨hG, hv⟩
    rw [Fintype.card_prod, Fintype.card_fin] at hv
    have hm3 : 3 ≤ Fintype.card (W × Fin (q + 1)) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      nlinarith
    have hv3 : 3 ≤ Fintype.card V := by nlinarith
    have hleaves_G : leafCount G = m * q := by
      rw [leafCount_eq_of_chromaticPowerSum_eq_of_isTree hU_tree hm3 heq,
          leafCount_uniformLeafExtension hH hm hq]
    let L : Finset V := Finset.univ.filter (fun v : V => G.degree v = 1)
    have hL_card : L.card = m * q := hleaves_G
    let I : Finset V := Finset.univ \ L
    have hI_card : I.card = m := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
          hv, hL_card]
      dsimp only [m]
      have hmul : Fintype.card W * (q + 1) = Fintype.card W * q + Fintype.card W := by ring
      omega
    -- Balanced partition `scalePartition (q + 1) (Multiset.replicate m 1)` has nonzero coefficient
    let μ_bal : Multiset ℕ := scalePartition (q + 1) (Multiset.replicate m 1)
    have hμ_bal_eq : μ_bal = Multiset.replicate m (q + 1) := by
      dsimp [μ_bal, scalePartition]
      rw [Multiset.map_replicate, mul_one]
    have hG_bal_ne : chromaticPowerSum G μ_bal ≠ 0 := by
      rw [heq]
      have h1 : ∀ s ∈ Multiset.replicate m (1 : ℕ), 1 ≤ s := fun s hs => by
        rw [Multiset.eq_of_mem_replicate hs]
      have hscale := chromaticPowerSum_rootedProduct_scale H (isTree_starGraph q) 0 h1
      rw [Fintype.card_fin] at hscale
      change chromaticPowerSum (uniformLeafExtension q H) μ_bal ≠ 0
      rw [hscale, chromaticPowerSum_replicate_one, mul_one]
      exact pow_ne_zero _ (by decide)
    unfold chromaticPowerSum at hG_bal_ne
    rw [Finsupp.finsetSum_apply] at hG_bal_ne
    obtain ⟨A, hApow, hAne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hG_bal_ne
    have hAG : ∀ e ∈ A, e ∈ G.edgeSet :=
      fun e he => SimpleGraph.mem_edgeFinset.mp (Finset.mem_powerset.mp hApow he)
    rw [Finsupp.single_apply] at hAne
    split_ifs at hAne with hApart
    swap
    · exact False.elim (hAne rfl)
    rw [hμ_bal_eq] at hApart
    let HA := spanningEdgeSubgraph A
    let _ : Fintype HA.ConnectedComponent := Fintype.ofFinite _
    have hcomp_card : Fintype.card HA.ConnectedComponent = m := by
      rw [← Nat.card_eq_fintype_card, ← card_componentSizePartition_eq, hApart,
          Multiset.card_replicate]
    let suppC : HA.ConnectedComponent → Finset V :=
      fun C => Finset.univ.filter (fun v : V => HA.connectedComponentMk v = C)
    have hsuppC_card : ∀ C : HA.ConnectedComponent, (suppC C).card = q + 1 := by
      intro C
      rw [← nat_card_supp_eq_filter HA C]
      have hmem : Nat.card C.supp ∈ componentSizePartition A := by
        unfold componentSizePartition
        exact Multiset.mem_map.mpr ⟨C, Finset.mem_univ_val C, rfl⟩
      rw [hApart] at hmem
      exact Multiset.eq_of_mem_replicate hmem
    -- Every `HA`-component contains at least one non-leaf of `G`
    have hcomp_has_I : ∀ C : HA.ConnectedComponent, ∃ u : I, HA.connectedComponentMk u.1 = C := by
      intro C
      induction C using ConnectedComponent.ind with
      | h x =>
        let C₀ := HA.connectedComponentMk x
        have hx_in : x ∈ suppC C₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
        have herase_pos : 0 < ((suppC C₀).erase x).card := by
          rw [Finset.card_erase_of_mem hx_in, hsuppC_card C₀]
          omega
        rcases Finset.card_pos.mp herase_pos with ⟨y, hy_erase⟩
        have hyx : y ≠ x := Finset.ne_of_mem_erase hy_erase
        have hy_reach : HA.Reachable x y :=
          (ConnectedComponent.exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy_erase)).2).symm
        rcases hy_reach with ⟨p⟩
        cases p with
        | nil => exact False.elim (hyx rfl)
        | @cons _ z _ hadjHA rest =>
          have hadjG : G.Adj x z := spanningEdgeSubgraph_le hAG hadjHA
          have hnot_both : ¬ (G.degree x = 1 ∧ G.degree z = 1) := fun ⟨hdx, hdz⟩ =>
            no_adjacent_leaves_of_connected_ge_three hG.connected hv3 hadjG hdx hdz
          by_cases hxL : x ∈ L
          · have hz_notL : z ∉ L := fun hzL =>
              hnot_both ⟨(Finset.mem_filter.mp hxL).2, (Finset.mem_filter.mp hzL).2⟩
            have hzI : z ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_notL⟩
            exact ⟨⟨z, hzI⟩, ConnectedComponent.sound hadjHA.symm.reachable⟩
          · have hxI : x ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxL⟩
            exact ⟨⟨x, hxI⟩, rfl⟩
    let compOf : I → HA.ConnectedComponent := fun u => HA.connectedComponentMk u.1
    have hcompOf_surj : Function.Surjective compOf := hcomp_has_I
    have hcompOf_bij : Function.Bijective compOf :=
      (Fintype.bijective_iff_surjective_and_card compOf).mpr
        ⟨hcompOf_surj, by rw [Fintype.card_coe, hI_card, hcomp_card]⟩
    -- For each `u : I`, `P u := (suppC (compOf u)).erase u.1` consists of `q` leaves adjacent to `u.1`
    let P : I → Finset V := fun u => (suppC (compOf u)).erase u.1
    have hP_card : ∀ u : I, (P u).card = q := by
      intro u
      have hu_in : u.1 ∈ suppC (compOf u) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      rw [Finset.card_erase_of_mem hu_in, hsuppC_card]
      omega
    have hP_in_L : ∀ (u : I) {ℓ : V}, ℓ ∈ P u → ℓ ∈ L := by
      intro u ℓ hℓ
      by_contra hnotL
      have hℓI : ℓ ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ ℓ, hnotL⟩
      have hcomp_eq : compOf ⟨ℓ, hℓI⟩ = compOf u :=
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hℓ)).2
      have heq_u : (⟨ℓ, hℓI⟩ : I) = u := hcompOf_bij.1 hcomp_eq
      exact (Finset.ne_of_mem_erase hℓ) (congrArg Subtype.val heq_u)
    have hP_nb : ∀ (u : I) {ℓ : V}, ℓ ∈ P u → ∀ w : V, G.Adj ℓ w ↔ w = u.1 := by
      intro u ℓ hℓ
      have hdeg1 : G.degree ℓ = 1 := (Finset.mem_filter.mp (hP_in_L u hℓ)).2
      have hℓu_ne : ℓ ≠ u.1 := Finset.ne_of_mem_erase hℓ
      have hreach : HA.Reachable ℓ u.1 :=
        ConnectedComponent.exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hℓ)).2
      have hadj_ℓu : G.Adj ℓ u.1 := by
        rcases hreach with ⟨p⟩
        cases p with
        | nil => exact False.elim (hℓu_ne rfl)
        | @cons _ z _ hadjHA _ =>
          have hadjG : G.Adj ℓ z := spanningEdgeSubgraph_le hAG hadjHA
          have hz_notL : z ∉ L := fun hzL =>
            no_adjacent_leaves_of_connected_ge_three hG.connected hv3 hadjG
              hdeg1 (Finset.mem_filter.mp hzL).2
          have hzI : z ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_notL⟩
          have hcomp_z : compOf ⟨z, hzI⟩ = compOf u :=
            (ConnectedComponent.sound hadjHA.symm.reachable).trans
              (Finset.mem_filter.mp (Finset.mem_of_mem_erase hℓ)).2
          have hzu : z = u.1 := congrArg Subtype.val (hcompOf_bij.1 hcomp_z)
          rwa [← hzu]
      have hsub : ({u.1} : Finset V) ⊆ G.neighborFinset ℓ :=
        Finset.singleton_subset_iff.mpr ((SimpleGraph.mem_neighborFinset G ℓ u.1).mpr hadj_ℓu)
      have hnb_eq : G.neighborFinset ℓ = {u.1} :=
        (Finset.eq_of_subset_of_card_le hsub
          (by simp [SimpleGraph.card_neighborFinset_eq_degree, hdeg1])).symm
      intro w
      rw [← SimpleGraph.mem_neighborFinset, hnb_eq, Finset.mem_singleton]
    -- Build explicit isomorphism `uniformLeafExtension q (G.induce ↑I) ≃g G`
    let eu : ∀ u : I, {i : Fin (q + 1) // i ≠ 0} ≃ {ℓ : V // ℓ ∈ P u} :=
      fun u => Fintype.equivFinOfCardEq
          (by simp [Fintype.card_subtype_compl] : Fintype.card {i : Fin (q + 1) // i ≠ 0} = q)
        |>.trans (Fintype.equivFinOfCardEq
          (by rw [Fintype.card_coe, hP_card u])).symm
    let Ψ : I × Fin (q + 1) → V :=
      fun ⟨u, i⟩ => if hi : i = 0 then u.1 else (eu u ⟨i, hi⟩).1
    have hΨ_inj : Function.Injective Ψ := by
      rintro ⟨u₁, i₁⟩ ⟨u₂, i₂⟩ hΨ
      dsimp only [Ψ] at hΨ
      by_cases hi₁ : i₁ = 0 <;> by_cases hi₂ : i₂ = 0
      · subst hi₁; subst hi₂
        simp only [↓reduceDIte] at hΨ
        exact Prod.ext (Subtype.ext hΨ) rfl
      · subst hi₁
        simp only [↓reduceDIte, hi₂] at hΨ
        have hL₂ : (eu u₂ ⟨i₂, hi₂⟩).1 ∈ L := hP_in_L u₂ (eu u₂ ⟨i₂, hi₂⟩).2
        rw [← hΨ] at hL₂
        exact False.elim ((Finset.mem_sdiff.mp u₁.2).2 hL₂)
      · subst hi₂
        simp only [hi₁, ↓reduceDIte] at hΨ
        have hL₁ : (eu u₁ ⟨i₁, hi₁⟩).1 ∈ L := hP_in_L u₁ (eu u₁ ⟨i₁, hi₁⟩).2
        rw [hΨ] at hL₁
        exact False.elim ((Finset.mem_sdiff.mp u₂.2).2 hL₁)
      · simp only [hi₁, hi₂, ↓reduceDIte] at hΨ
        have hcomp₁ : HA.connectedComponentMk (eu u₁ ⟨i₁, hi₁⟩).1 = compOf u₁ :=
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase (eu u₁ ⟨i₁, hi₁⟩).2)).2
        have hcomp₂ : HA.connectedComponentMk (eu u₂ ⟨i₂, hi₂⟩).1 = compOf u₂ :=
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase (eu u₂ ⟨i₂, hi₂⟩).2)).2
        rw [hΨ] at hcomp₁
        have hu_eq : u₁ = u₂ := hcompOf_bij.1 (hcomp₁.symm.trans hcomp₂)
        subst hu_eq
        have hi_eq : (⟨i₁, hi₁⟩ : {i : Fin (q + 1) // i ≠ 0}) = ⟨i₂, hi₂⟩ :=
          (eu u₁).injective (Subtype.ext hΨ)
        exact Prod.ext rfl (congrArg Subtype.val hi_eq)
    have hΨ_bij : Function.Bijective Ψ :=
      (Fintype.bijective_iff_injective_and_card Ψ).mpr
        ⟨hΨ_inj, by rw [Fintype.card_prod, Fintype.card_coe, hI_card, Fintype.card_fin, hv]⟩
    let eΨ : I × Fin (q + 1) ≃ V := Equiv.ofBijective Ψ hΨ_bij
    let φIso : uniformLeafExtension q (G.induce (↑I : Set V)) ≃g G :=
      { toEquiv := eΨ
        map_rel_iff' := by
          rintro ⟨u₁, i₁⟩ ⟨u₂, i₂⟩
          change G.Adj (Ψ (u₁, i₁)) (Ψ (u₂, i₂)) ↔
            (i₁ = 0 ∧ i₂ = 0 ∧ G.Adj u₁.1 u₂.1) ∨ (u₁ = u₂ ∧ (starGraph q).Adj i₁ i₂)
          dsimp only [Ψ]
          by_cases hi₁ : i₁ = 0 <;> by_cases hi₂ : i₂ = 0
          · subst hi₁; subst hi₂
            simp
          · subst hi₁
            simp only [↓reduceDIte, hi₂]
            rw [G.adj_comm, hP_nb u₂ (eu u₂ ⟨i₂, hi₂⟩).2 u₁.1]
            have hS : (starGraph q).Adj 0 i₂ := Or.inl ⟨rfl, Fin.val_ne_of_ne hi₂⟩
            constructor
            · intro h; exact Or.inr ⟨Subtype.ext h, hS⟩
            · rintro (⟨_, h2, _⟩ | ⟨hu, _⟩)
              · exact False.elim h2
              · exact congrArg Subtype.val hu
          · subst hi₂
            simp only [hi₁, ↓reduceDIte]
            rw [hP_nb u₁ (eu u₁ ⟨i₁, hi₁⟩).2 u₂.1]
            have hS : (starGraph q).Adj i₁ 0 := Or.inr ⟨rfl, Fin.val_ne_of_ne hi₁⟩
            constructor
            · intro h; exact Or.inr ⟨(Subtype.ext h).symm, hS⟩
            · rintro (⟨h1, _, _⟩ | ⟨hu, _⟩)
              · exact False.elim h1
              · exact (congrArg Subtype.val hu).symm
          · simp only [hi₁, hi₂, ↓reduceDIte]
            have hnotS : ¬ (starGraph q).Adj i₁ i₂ := by
              rintro (⟨h1, _⟩ | ⟨h2, _⟩)
              · exact hi₁ (Fin.ext h1)
              · exact hi₂ (Fin.ext h2)
            have hnotG : ¬ G.Adj (eu u₁ ⟨i₁, hi₁⟩).1 (eu u₂ ⟨i₂, hi₂⟩).1 := fun hadj =>
              no_adjacent_leaves_of_connected_ge_three hG.connected hv3 hadj
                (Finset.mem_filter.mp (hP_in_L u₁ (eu u₁ ⟨i₁, hi₁⟩).2)).2
                (Finset.mem_filter.mp (hP_in_L u₂ (eu u₂ ⟨i₂, hi₂⟩).2)).2
            constructor
            · intro h; exact False.elim (hnotG h)
            · rintro (⟨h1, _, _⟩ | ⟨_, h2⟩)
              · exact False.elim h1
              · exact False.elim (hnotS h2) }
    have hcsf_ind : chromaticPowerSum (G.induce (↑I : Set V)) = chromaticPowerSum H := by
      apply chromaticPowerSum_eq_of_rootedProduct_eq (isTree_starGraph q) 0
      calc chromaticPowerSum (uniformLeafExtension q (G.induce (↑I : Set V)))
          = chromaticPowerSum G := chromaticPowerSum_congr φIso
        _ = chromaticPowerSum (uniformLeafExtension q H) := heq
    have htree_ind : (G.induce (↑I : Set V)).IsTree :=
      (isTree_of_chromaticPowerSum_eq_isTree hH hcsf_ind).1
    exact ⟨I, htree_ind, ⟨φIso.symm⟩, hcsf_ind⟩
  · -- Case `Fintype.card W = 1`: `uniformLeafExtension q H ≃g starGraph q`
    have hm1 : Fintype.card W = 1 := by omega
    have hsubW : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rcases hH.connected.nonempty with ⟨w₀⟩
    let φU : uniformLeafExtension q H ≃g starGraph q :=
      { toEquiv :=
          { toFun := Prod.snd
            invFun := fun i => (w₀, i)
            left_inv := fun ⟨w, i⟩ => Prod.ext (Subsingleton.elim w₀ w) rfl
            right_inv := fun _ => rfl }
        map_rel_iff' := by
          rintro ⟨w₁, i₁⟩ ⟨w₂, i₂⟩
          have hw : w₁ = w₂ := Subsingleton.elim w₁ w₂
          subst hw
          change (starGraph q).Adj i₁ i₂ ↔
            (i₁ = 0 ∧ i₂ = 0 ∧ H.Adj w₁ w₁) ∨ (w₁ = w₁ ∧ (starGraph q).Adj i₁ i₂)
          simp }
    have heq_star : chromaticPowerSum G = chromaticPowerSum (starGraph q) :=
      heq.trans (chromaticPowerSum_congr φU)
    rcases starGraph_reconstructible_from_chromaticPowerSum q G heq_star with ⟨φG⟩
    let c : V := φG.symm 0
    let I : Finset V := {c}
    have hsubI : Subsingleton I := by
      rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_coe, Finset.card_singleton]
    let φI : uniformLeafExtension q (G.induce (↑I : Set V)) ≃g starGraph q :=
      { toEquiv :=
          { toFun := Prod.snd
            invFun := fun i => (⟨c, Finset.mem_singleton_self c⟩, i)
            left_inv := fun ⟨u, i⟩ =>
              Prod.ext (Subsingleton.elim ⟨c, Finset.mem_singleton_self c⟩ u) rfl
            right_inv := fun _ => rfl }
        map_rel_iff' := by
          rintro ⟨u₁, i₁⟩ ⟨u₂, i₂⟩
          have hu : u₁ = u₂ := Subsingleton.elim u₁ u₂
          subst hu
          change (starGraph q).Adj i₁ i₂ ↔
            (i₁ = 0 ∧ i₂ = 0 ∧ (G.induce (↑I : Set V)).Adj u₁ u₁) ∨
              (u₁ = u₁ ∧ (starGraph q).Adj i₁ i₂)
          simp }
    let ψ : G ≃g uniformLeafExtension q (G.induce (↑I : Set V)) := φG.trans φI.symm
    have hcsf_ind : chromaticPowerSum (G.induce (↑I : Set V)) = chromaticPowerSum H := by
      apply chromaticPowerSum_eq_of_rootedProduct_eq (isTree_starGraph q) 0
      calc chromaticPowerSum (uniformLeafExtension q (G.induce (↑I : Set V)))
          = chromaticPowerSum G := chromaticPowerSum_congr ψ.symm
        _ = chromaticPowerSum (uniformLeafExtension q H) := heq
    have htree_ind : (G.induce (↑I : Set V)).IsTree :=
      (isTree_of_chromaticPowerSum_eq_isTree hH hcsf_ind).1
    exact ⟨I, htree_ind, ⟨ψ⟩, hcsf_ind⟩

/-- **Functorial Global CSF-Reconstruction Lifting Theorem**:
if a tree `H` is uniquely determined up to isomorphism among all finite simple graphs by
`chromaticPowerSum`, then so is `uniformLeafExtension q H` for every `q ≥ 1`. -/
theorem uniformLeafExtension_reconstructible_of_reconstructible
    {V W : Type*} [Fintype V] [Fintype W]
    {H : SimpleGraph W} (hH : H.IsTree)
    {q : ℕ} (hq : 1 ≤ q)
    (hrec : ∀ (I : Finset V) (G' : SimpleGraph I),
      chromaticPowerSum G' = chromaticPowerSum H → Nonempty (G' ≃g H))
    (G : SimpleGraph V)
    (heq : chromaticPowerSum G = chromaticPowerSum (uniformLeafExtension q H)) :
    Nonempty (G ≃g uniformLeafExtension q H) := by
  rcases exists_tree_iso_uniformLeafExtension_of_chromaticPowerSum_eq G hH hq heq with
    ⟨I, _, ⟨φG⟩, hcsf⟩
  rcases hrec I (G.induce (↑I : Set V)) hcsf with ⟨φH⟩
  exact ⟨φG.trans (rootedProductIso (starGraph q) 0 φH)⟩

/-- **Unconditional Global CSF-Reconstruction of Iterated Uniform Leaf Extensions over Stars**:
for any base star `starGraph d` and any list of positive leaf multiplicities `qs` (`∀ q ∈ qs, 1 ≤ q`),
every finite simple graph sharing `chromaticPowerSum` with
`iteratedUniformLeafExtension (starGraph d) qs` is isomorphic to it. -/
theorem iteratedUniformLeafExtension_starGraph_reconstructible
    (d : ℕ) (qs : List ℕ) (hqs : ∀ q ∈ qs, 1 ≤ q) :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      chromaticPowerSum G =
        chromaticPowerSum (iteratedUniformLeafExtension (starGraph d) qs) →
      Nonempty (G ≃g iteratedUniformLeafExtension (starGraph d) qs) := by
  induction qs with
  | nil =>
    intro V _ G heq
    exact starGraph_reconstructible_from_chromaticPowerSum d G heq
  | cons q qs ih =>
    intro V _ G heq
    have hq : 1 ≤ q := hqs q List.mem_cons_self
    have hqs' : ∀ r ∈ qs, 1 ≤ r := fun r hr => hqs r (List.mem_cons_of_mem q hr)
    have htree_base : (iteratedUniformLeafExtension (starGraph d) qs).IsTree :=
      isTree_iteratedUniformLeafExtension (isTree_starGraph d) qs
    exact uniformLeafExtension_reconstructible_of_reconstructible htree_base hq
      (fun I G' hcsf => ih hqs' G' hcsf) G heq

/-- **Unconditional Global CSF-Reconstruction of Iterated Uniform Leaf Extensions over Paths**:
for any base path `pathGraph n` and any list of positive leaf multiplicities `qs` (`∀ q ∈ qs, 1 ≤ q`),
every finite simple graph sharing `chromaticPowerSum` with
`iteratedUniformLeafExtension (pathGraph n) qs` is isomorphic to it. -/
theorem iteratedUniformLeafExtension_pathGraph_reconstructible
    (n : ℕ) (qs : List ℕ) (hqs : ∀ q ∈ qs, 1 ≤ q) :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      chromaticPowerSum G =
        chromaticPowerSum (iteratedUniformLeafExtension (pathGraph n) qs) →
      Nonempty (G ≃g iteratedUniformLeafExtension (pathGraph n) qs) := by
  induction qs with
  | nil =>
    intro V _ G heq
    exact pathGraph_reconstructible_from_chromaticPowerSum n G heq
  | cons q qs ih =>
    intro V _ G heq
    have hq : 1 ≤ q := hqs q List.mem_cons_self
    have hqs' : ∀ r ∈ qs, 1 ≤ r := fun r hr => hqs r (List.mem_cons_of_mem q hr)
    have htree_base : (iteratedUniformLeafExtension (pathGraph n) qs).IsTree :=
      isTree_iteratedUniformLeafExtension (isTree_pathGraph n) qs
    exact uniformLeafExtension_reconstructible_of_reconstructible htree_base hq
      (fun I G' hcsf => ih hqs' G' hcsf) G heq

end UniformLeafExtensionLifting

section ImproperWhiskerEquivalence

/-- Attaching a pendant path of length `m` (`m + 1` vertices, rooted at `0`) to every vertex of `G`. -/
abbrev whiskerExtension (m : ℕ) {V : Type*} (G : SimpleGraph V) :
    SimpleGraph (V × Fin (m + 1)) :=
  rootedProduct G (pathGraph m) 0

/-- A graph `G` is **proper** (leaf-adjacent internal) in the sense of Martin–Morin–Wagner (2008)
and Feng (Nov 2026) if every internal vertex (`2 ≤ G.degree u`) is adjacent to at least one leaf
(`G.degree v = 1`). -/
def IsProperLeafAdjacent {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := by
  classical
  exact ∀ u : V, 2 ≤ G.degree u → ∃ v : V, G.Adj u v ∧ G.degree v = 1

/-- **Strict Impropriety of `m`-Whiskered Trees (`m ≥ 2`)**:
for every `m ≥ 2` and every tree `T` on at least two vertices, `whiskerExtension m T` is strictly
improper (`¬ IsProperLeafAdjacent (whiskerExtension m T)`): every spine vertex `(u, 0)` has degree
at least `2`, yet none of its neighbors is a leaf. -/
theorem not_isProperLeafAdjacent_whiskerExtension {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 2 ≤ Fintype.card V)
    {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsProperLeafAdjacent (whiskerExtension m T) := by
  classical
  unfold IsProperLeafAdjacent
  rcases hT.connected.nonempty with ⟨u⟩
  rcases exists_neighbor_of_connected_ge_two hT.connected hn u with ⟨u', hadjT⟩
  let W := whiskerExtension m T
  have hdeg_ge : ∀ (v : V) (j : Fin (m + 1)),
      (j.val = 0 ∨ j.val = 1) → 2 ≤ W.degree (v, j) := by
    intro v j hj
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    rcases hj with (hj0 | hj1)
    · have hj_eq : j = 0 := Fin.ext hj0
      subst hj_eq
      rcases exists_neighbor_of_connected_ge_two hT.connected hn v with ⟨v', hadjV⟩
      let y₁ : V × Fin (m + 1) := (v', 0)
      let y₂ : V × Fin (m + 1) := (v, ⟨1, by omega⟩)
      have hne : y₁ ≠ y₂ := fun h => by
        have := congrArg (fun p : V × Fin (m + 1) => p.2.val) h
        dsimp [y₁, y₂] at this; omega
      have hsub : ({y₁, y₂} : Finset (V × Fin (m + 1))) ⊆ W.neighborFinset (v, 0) := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset]
        rcases Finset.mem_insert.mp hy with (rfl | hy')
        · exact Or.inl ⟨rfl, rfl, hadjV⟩
        · rw [Finset.mem_singleton.mp hy']
          exact Or.inr ⟨rfl, Or.inl rfl⟩
      calc 2 = ({y₁, y₂} : Finset (V × Fin (m + 1))).card := (Finset.card_pair hne).symm
        _ ≤ (W.neighborFinset (v, 0)).card := Finset.card_le_card hsub
    · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
      rw [hj_eq]
      let y₁ : V × Fin (m + 1) := (v, 0)
      let y₂ : V × Fin (m + 1) := (v, ⟨2, by omega⟩)
      have hne : y₁ ≠ y₂ := fun h => by
        have := congrArg (fun p : V × Fin (m + 1) => p.2.val) h
        dsimp [y₁, y₂] at this; omega
      have hsub : ({y₁, y₂} : Finset (V × Fin (m + 1))) ⊆ W.neighborFinset (v, ⟨1, by omega⟩) := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset]
        rcases Finset.mem_insert.mp hy with (rfl | hy')
        · exact Or.inr ⟨rfl, Or.inr rfl⟩
        · rw [Finset.mem_singleton.mp hy']
          exact Or.inr ⟨rfl, Or.inl rfl⟩
      calc 2 = ({y₁, y₂} : Finset (V × Fin (m + 1))).card := (Finset.card_pair hne).symm
        _ ≤ (W.neighborFinset (v, ⟨1, by omega⟩)).card := Finset.card_le_card hsub
  intro hprop
  have hdeg_u0 : 2 ≤ W.degree (u, 0) := hdeg_ge u 0 (Or.inl rfl)
  rcases hprop (u, 0) (by convert hdeg_u0) with ⟨⟨w, j⟩, hadjW, hdeg1⟩
  have hdeg1' : W.degree (w, j) = 1 := by convert hdeg1
  have hge2 : 2 ≤ W.degree (w, j) := by
    rcases hadjW with (⟨_, hj0, _⟩ | ⟨_, hadjP⟩)
    · exact hdeg_ge w j (Or.inl (congrArg Fin.val hj0))
    · have hj1 : j.val = 1 := by
        rcases hadjP with (h1 | h2)
        · change 0 + 1 = j.val at h1; omega
        · change j.val + 1 = 0 at h2; omega
      exact hdeg_ge w j (Or.inr hj1)
  omega

private lemma iso_degree_eq {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    [DecidableEq U₁] [DecidableEq U₂]
    {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (Ψ : G₁ ≃g G₂) (x : U₁) :
    G₂.degree (Ψ x) = G₁.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have himg : (G₁.neighborFinset x).image Ψ = G₂.neighborFinset (Ψ x) := by
    ext y
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact Ψ.map_adj_iff.mpr hz
    · intro hy
      refine ⟨Ψ.symm y, ?_, by simp⟩
      have hy' : G₂.Adj (Ψ x) (Ψ (Ψ.symm y)) := by simpa using hy
      exact Ψ.map_adj_iff.mp hy'
  rw [← himg, Finset.card_image_of_injective _ Ψ.injective]

private lemma whiskerExtension_leaf_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 2 ≤ Fintype.card V)
    {m : ℕ} (hm : 1 ≤ m) (x : V × Fin (m + 1)) :
    by
      classical
      exact (whiskerExtension m T).degree x = 1 ↔ x.2 = ⟨m, Nat.lt_succ_self m⟩ := by
  classical
  let W := whiskerExtension m T
  rcases x with ⟨v, j⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  dsimp only
  by_cases hjm : j = ⟨m, Nat.lt_succ_self m⟩
  · subst hjm
    have hnb : W.neighborFinset (v, ⟨m, Nat.lt_succ_self m⟩) = {(v, ⟨m - 1, by omega⟩)} := by
      ext ⟨w, k⟩
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro (⟨hm0, _, _⟩ | ⟨hvw, hadjP⟩)
        · have := congrArg Fin.val hm0
          dsimp at this; omega
        · have hk : k = ⟨m - 1, by omega⟩ := by
            apply Fin.ext
            have hlt : k.val < m + 1 := k.isLt
            rcases hadjP with (h1 | h2)
            · change m + 1 = k.val at h1; omega
            · change k.val + 1 = m at h2; dsimp; omega
          exact Prod.ext hvw.symm hk
      · intro heq
        rcases Prod.mk.injEq _ _ _ _ ▸ heq with ⟨rfl, rfl⟩
        exact Or.inr ⟨rfl, Or.inr (by change (m - 1) + 1 = m; omega)⟩
    rw [hnb, Finset.card_singleton]
    simp
  · have hge2 : 2 ≤ (W.neighborFinset (v, j)).card := by
      by_cases hj0 : j = 0
      · subst hj0
        rcases exists_neighbor_of_connected_ge_two hT.connected hn v with ⟨v', hadjV⟩
        let y₁ : V × Fin (m + 1) := (v', 0)
        let y₂ : V × Fin (m + 1) := (v, ⟨1, by omega⟩)
        have hne : y₁ ≠ y₂ := fun h => by
          have := congrArg (fun p : V × Fin (m + 1) => p.2.val) h
          dsimp [y₁, y₂] at this; omega
        have hsub : ({y₁, y₂} : Finset (V × Fin (m + 1))) ⊆ W.neighborFinset (v, 0) := by
          intro y hy
          rw [SimpleGraph.mem_neighborFinset]
          rcases Finset.mem_insert.mp hy with (rfl | hy')
          · exact Or.inl ⟨rfl, rfl, hadjV⟩
          · rw [Finset.mem_singleton.mp hy']; exact Or.inr ⟨rfl, Or.inl rfl⟩
        calc 2 = ({y₁, y₂} : Finset (V × Fin (m + 1))).card := (Finset.card_pair hne).symm
          _ ≤ (W.neighborFinset (v, 0)).card := Finset.card_le_card hsub
      · have hj_pos : 0 < j.val := by
          have : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
          omega
        have hj_lt : j.val < m := by
          have : j.val ≠ m := fun h => hjm (Fin.ext h)
          have := j.isLt
          omega
        let y₁ : V × Fin (m + 1) := (v, ⟨j.val - 1, by omega⟩)
        let y₂ : V × Fin (m + 1) := (v, ⟨j.val + 1, by omega⟩)
        have hne : y₁ ≠ y₂ := fun h => by
          have := congrArg (fun p : V × Fin (m + 1) => p.2.val) h
          dsimp [y₁, y₂] at this; omega
        have hsub : ({y₁, y₂} : Finset (V × Fin (m + 1))) ⊆ W.neighborFinset (v, j) := by
          intro y hy
          rw [SimpleGraph.mem_neighborFinset]
          rcases Finset.mem_insert.mp hy with (rfl | hy')
          · exact Or.inr ⟨rfl, Or.inr (by dsimp [y₁]; omega)⟩
          · rw [Finset.mem_singleton.mp hy']; exact Or.inr ⟨rfl, Or.inl rfl⟩
        calc 2 = ({y₁, y₂} : Finset (V × Fin (m + 1))).card := (Finset.card_pair hne).symm
          _ ≤ (W.neighborFinset (v, j)).card := Finset.card_le_card hsub
    constructor
    · intro h1
      have hcard1 : (W.neighborFinset (v, j)).card = 1 := by convert h1
      omega
    · intro h
      exact False.elim (hjm h)

private lemma whiskerExtension_adj_tip {V : Type*} (G : SimpleGraph V)
    {m : ℕ} (hm : 1 ≤ m) (v : V) (y : V × Fin (m + 1)) :
    (whiskerExtension m G).Adj (v, ⟨m, Nat.lt_succ_self m⟩) y ↔
      y = (v, ⟨m - 1, by omega⟩) := by
  constructor
  · rintro (⟨hm0, _, _⟩ | ⟨hvy, hadjP⟩)
    · have := congrArg Fin.val hm0
      dsimp at this; omega
    · have hy2 : y.2 = ⟨m - 1, by omega⟩ := by
        apply Fin.ext
        have hlt : y.2.val < m + 1 := y.2.isLt
        rcases hadjP with (h1 | h2)
        · change m + 1 = y.2.val at h1; omega
        · change y.2.val + 1 = m at h2; dsimp; omega
      exact Prod.ext hvy.symm hy2
  · rintro rfl
    exact Or.inr ⟨rfl, Or.inr (by change (m - 1) + 1 = m; omega)⟩

private lemma whiskerExtension_adj_mid {V : Type*} (G : SimpleGraph V)
    {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) (v : V) (y : V × Fin (m + 1)) :
    (whiskerExtension m G).Adj (v, ⟨k, by omega⟩) y ↔
      y = (v, ⟨k - 1, by omega⟩) ∨ y = (v, ⟨k + 1, by omega⟩) := by
  constructor
  · rintro (⟨hk_zero, _, _⟩ | ⟨hvy, hadjP⟩)
    · have := congrArg Fin.val hk_zero
      dsimp at this; omega
    · rcases hadjP with (h1 | h2)
      · right
        refine Prod.ext hvy.symm (Fin.ext ?_)
        change y.2.val = k + 1
        exact h1.symm
      · left
        refine Prod.ext hvy.symm (Fin.ext ?_)
        change y.2.val = k - 1
        change y.2.val + 1 = k at h2
        omega
  · rintro (rfl | rfl)
    · exact Or.inr ⟨rfl, Or.inr (by change (k - 1) + 1 = k; omega)⟩
    · exact Or.inr ⟨rfl, Or.inl rfl⟩

/-- **Whisker Isomorphism Cancellation Theorem**:
for every `m ≥ 1` and any finite trees `T₁, T₂`,
`Nonempty (whiskerExtension m T₁ ≃g whiskerExtension m T₂) ↔ Nonempty (T₁ ≃g T₂)`. -/
theorem whiskerExtension_iso_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    {m : ℕ} (hm : 1 ≤ m) :
    Nonempty (whiskerExtension m T₁ ≃g whiskerExtension m T₂) ↔ Nonempty (T₁ ≃g T₂) := by
  classical
  refine ⟨?_, fun ⟨φ⟩ => ⟨rootedProductIso (pathGraph m) 0 φ⟩⟩
  rintro ⟨Φ⟩
  have hprod_card : Fintype.card (V₁ × Fin (m + 1)) = Fintype.card (V₂ × Fin (m + 1)) :=
    Fintype.card_congr Φ.toEquiv
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin] at hprod_card
  have hv_card : Fintype.card V₁ = Fintype.card V₂ :=
    Nat.eq_of_mul_eq_mul_right (by omega) hprod_card
  by_cases hn : 2 ≤ Fintype.card V₁
  · have hn₂ : 2 ≤ Fintype.card V₂ := hv_card ▸ hn
    let tip : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let φ : V₁ → V₂ := fun v => (Φ (v, tip)).1
    -- Prove by strong induction on `t ≤ m` that `Φ (v, ⟨m - t, _⟩) = (φ v, ⟨m - t, _⟩)`
    have hchain : ∀ (t : ℕ) (ht : t ≤ m) (v : V₁),
        Φ (v, ⟨m - t, by omega⟩) = (φ v, ⟨m - t, by omega⟩) := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro ht v
        rcases t with (_ | _ | t')
        · -- t = 0
          have hdeg₁ : (whiskerExtension m T₁).degree (v, tip) = 1 :=
            (whiskerExtension_leaf_iff hT₁ hn hm (v, tip)).mpr rfl
          have hdeg₂ : (whiskerExtension m T₂).degree (Φ (v, tip)) = 1 :=
            (iso_degree_eq Φ (v, tip)).trans hdeg₁
          have h2 : (Φ (v, tip)).2 = tip :=
            (whiskerExtension_leaf_iff hT₂ hn₂ hm (Φ (v, tip))).mp hdeg₂
          exact Prod.ext rfl h2
        · -- t = 1
          have h0 := ih 0 (by omega) (by omega) v
          have hadj₁ : (whiskerExtension m T₁).Adj (v, tip) (v, ⟨m - 1, by omega⟩) :=
            (whiskerExtension_adj_tip T₁ hm v _).mpr rfl
          have hadj₂ : (whiskerExtension m T₂).Adj (Φ (v, tip)) (Φ (v, ⟨m - 1, by omega⟩)) :=
            Φ.map_adj_iff.mpr hadj₁
          have htip_eq : (v, ⟨m - 0, by omega⟩) = (v, tip) := rfl
          rw [← htip_eq, h0] at hadj₂
          exact (whiskerExtension_adj_tip T₂ hm (φ v) _).mp hadj₂
        · -- t = t' + 2
          let k := m - (t' + 1)
          have hk0 : 0 < k := by omega
          have hkm : k < m := by omega
          have hprev := ih t' (by omega) (by omega) v
          have hcurr := ih (t' + 1) (by omega) (by omega) v
          have hadj₁ : (whiskerExtension m T₁).Adj
              (v, ⟨k, by omega⟩) (v, ⟨m - (t' + 2), by omega⟩) := by
            rw [whiskerExtension_adj_mid T₁ hk0 hkm]
            left
            rfl
          have hadj₂ : (whiskerExtension m T₂).Adj
              (Φ (v, ⟨k, by omega⟩)) (Φ (v, ⟨m - (t' + 2), by omega⟩)) :=
            Φ.map_adj_iff.mpr hadj₁
          have hcurr' : Φ (v, ⟨k, by omega⟩) = (φ v, ⟨k, by omega⟩) := hcurr
          rw [hcurr'] at hadj₂
          rcases (whiskerExtension_adj_mid T₂ hk0 hkm (φ v) _).mp hadj₂ with (hleft | hright)
          · exact hleft
          · exfalso
            have hk_plus : (⟨k + 1, by omega⟩ : Fin (m + 1)) = ⟨m - t', by omega⟩ := by
              apply Fin.ext; dsimp [k]; omega
            rw [hk_plus, ← hprev] at hright
            have hinj := congrArg (fun p : V₁ × Fin (m + 1) => p.2.val) (Φ.injective hright)
            dsimp at hinj
            omega
    have hspine : ∀ v : V₁, Φ (v, 0) = (φ v, 0) := by
      intro v
      have hm_zero : (⟨m - m, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (Nat.sub_self m)
      simpa [hm_zero] using hchain m (le_refl m) v
    have hφ_inj : Function.Injective φ := by
      intro v₁ v₂ h12
      have hΦ : Φ (v₁, 0) = Φ (v₂, 0) := by rw [hspine v₁, hspine v₂, h12]
      exact congrArg Prod.fst (Φ.injective hΦ)
    have hφ_bij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hv_card⟩
    refine ⟨{ toEquiv := Equiv.ofBijective φ hφ_bij, map_rel_iff' := fun {v₁ v₂} => ?_ }⟩
    change T₂.Adj (φ v₁) (φ v₂) ↔ T₁.Adj v₁ v₂
    have hW₂ : (whiskerExtension m T₂).Adj (φ v₁, 0) (φ v₂, 0) ↔ T₂.Adj (φ v₁) (φ v₂) := by
      change (0 = 0 ∧ 0 = 0 ∧ T₂.Adj (φ v₁) (φ v₂)) ∨
          (φ v₁ = φ v₂ ∧ (pathGraph m).Adj 0 0) ↔ T₂.Adj (φ v₁) (φ v₂)
      simp
    have hW₁ : (whiskerExtension m T₁).Adj (v₁, 0) (v₂, 0) ↔ T₁.Adj v₁ v₂ := by
      change (0 = 0 ∧ 0 = 0 ∧ T₁.Adj v₁ v₂) ∨
          (v₁ = v₂ ∧ (pathGraph m).Adj 0 0) ↔ T₁.Adj v₁ v₂
      simp
    rw [← hW₂, ← hspine v₁, ← hspine v₂, Φ.map_adj_iff, hW₁]
  · have hle₁ : Fintype.card V₁ ≤ 1 := by omega
    have hsub₁ : Subsingleton V₁ := Fintype.card_le_one_iff_subsingleton.mp hle₁
    let e : V₁ ≃ V₂ := Fintype.equivOfCardEq hv_card
    refine ⟨{ toEquiv := e, map_rel_iff' := fun {x y} => ?_ }⟩
    have hxy : x = y := Subsingleton.elim x y
    subst hxy
    simp

/-- **Stanley's Tree Isomorphism Conjecture** (Stanley 1995): any two finite trees on `Fin (n + 1)`
with equal chromatic symmetric functions are isomorphic. -/
def StanleyTreeConjecture : Prop :=
  ∀ (n : ℕ) (T₁ T₂ : SimpleGraph (Fin (n + 1))),
    T₁.IsTree → T₂.IsTree →
    chromaticPowerSum T₁ = chromaticPowerSum T₂ → Nonempty (T₁ ≃g T₂)

/-- `StanleyTreeConjecture` on `Fin (n + 1)` is logically equivalent to global CSF-reconstruction of
every finite tree `T : SimpleGraph W` among **all** finite simple graphs `G : SimpleGraph V`. -/
theorem stanleyTreeConjecture_iff_global_simpleGraph_reconstruction :
    StanleyTreeConjecture ↔
      (∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (T : SimpleGraph (Fin m)),
        T.IsTree → chromaticPowerSum G = chromaticPowerSum T → Nonempty (G ≃g T)) := by
  constructor
  · intro hstan n m G T hT heq
    have hnm : n = m := by
      have hc := card_vert_eq_of_chromaticPowerSum_eq heq
      rwa [Fintype.card_fin, Fintype.card_fin] at hc
    subst hnm
    rcases n with (_ | k)
    · rcases hT.connected.nonempty with ⟨x⟩
      exact Fin.elim0 x
    · have hG : G.IsTree := (isTree_of_chromaticPowerSum_eq_isTree hT heq).1
      exact hstan k G T hG hT heq
  · intro hglob n T₁ T₂ _ hT₂ heq
    exact hglob (n + 1) (n + 1) T₁ T₂ hT₂ heq

/-- **Dual Equivalence of Stanley's Conjecture with a Single Strictly Improper Whiskered Class**:
for every `m ≥ 2`, Stanley's Tree Isomorphism Conjecture for **all** finite trees is logically
equivalent (`↔`) to CSF-distinguishability restricted purely to the single fixed-whisker class
`{whiskerExtension m T}` (every nontrivial member of which is strictly improper by
`not_isProperLeafAdjacent_whiskerExtension`, dual to Feng, Nov 2026). -/
theorem stanleyTreeConjecture_iff_improperWhiskerClass {m : ℕ} (hm : 2 ≤ m) :
    StanleyTreeConjecture ↔
      (∀ (n : ℕ) (T₁ T₂ : SimpleGraph (Fin (n + 1))),
        T₁.IsTree → T₂.IsTree →
        chromaticPowerSum (whiskerExtension m T₁) =
          chromaticPowerSum (whiskerExtension m T₂) →
        Nonempty (whiskerExtension m T₁ ≃g whiskerExtension m T₂)) := by
  have hm1 : 1 ≤ m := by omega
  constructor
  · intro hstan n T₁ T₂ hT₁ hT₂ heqW
    have heqT : chromaticPowerSum T₁ = chromaticPowerSum T₂ :=
      (chromaticPowerSum_rootedProduct_eq_iff (isTree_pathGraph m) 0).mp heqW
    rcases hstan n T₁ T₂ hT₁ hT₂ heqT with ⟨φ⟩
    exact ⟨rootedProductIso (pathGraph m) 0 φ⟩
  · intro hwhisker n T₁ T₂ hT₁ hT₂ heqT
    have heqW : chromaticPowerSum (whiskerExtension m T₁) =
        chromaticPowerSum (whiskerExtension m T₂) :=
      (chromaticPowerSum_rootedProduct_eq_iff (isTree_pathGraph m) 0).mpr heqT
    have hisoW := hwhisker n T₁ T₂ hT₁ hT₂ heqW
    exact (whiskerExtension_iso_iff hT₁ hT₂ hm1).mp hisoW

end ImproperWhiskerEquivalence

end TruthMines.StanleyTreeChromaticFrontiers
