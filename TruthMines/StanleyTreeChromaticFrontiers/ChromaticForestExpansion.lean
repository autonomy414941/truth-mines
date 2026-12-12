import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stanley's Chromatic Symmetric Function, Power-Sum Forest Expansion, and Global Tree Reconstruction

Develops the pure-kernel foundation for Richard Stanley's Tree Isomorphism Conjecture (*Advances in
Mathematics* **111** (1995), 166–194):

1. **Weighted Proper-Coloring Evaluation and Power-Sum Spanning-Subgraph Expansion**:
   Defines the true weighted proper-coloring sum `evalChromaticSymmetric G w` over Mathlib's
   `G.Coloring α` alongside the power-sum expansion `chromaticPowerSum G : Multiset ℕ →₀ ℤ` indexed
   by connected-component size partitions of spanning edge subsets `A ⊆ G.edgeFinset`, and proves
   Stanley's Theorem 2.5 (`evalChromaticSymmetric_eq_evalPowerSumBasis`) by inclusion–exclusion.
2. **Acyclic Euler Identity, Cancellation-Free Forest Layers, and Global Tree Rigidity**:
   Proves `|E(H)| + |π₀(H)| = |V|` for every finite acyclic graph `H`, deduces the sign-determined
   forest-count formula `chromaticPowerSum_apply_of_isTree`, and proves that **any** finite simple
   graph `G` sharing `chromaticPowerSum` with a tree `T` is itself a tree of the same order
   (`isTree_of_chromaticPowerSum_eq_isTree`).
3. **Leaf-Cut Extraction and Global Reconstruction of Star and Path Graphs**:
   Extracts vertex count, edge count, and leaf count (`n ≥ 3`) directly from `chromaticPowerSum`,
   proving that every star graph `starGraph d` and every path graph `pathGraph n` is uniquely
   determined up to isomorphism among **all** finite simple graphs by its chromatic symmetric
   function.
-/

set_option autoImplicit false

namespace TruthMines.StanleyTreeChromaticFrontiers

open SimpleGraph

section ChromaticDefinitions

/-- The spanning subgraph on `V` determined by a finite set of unordered edges `A`. -/
def spanningEdgeSubgraph {V : Type*} (A : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (↑A : Set (Sym2 V))

lemma spanningEdgeSubgraph_adj {V : Type*} (A : Finset (Sym2 V)) (u v : V) :
    (spanningEdgeSubgraph A).Adj u v ↔ s(u, v) ∈ A ∧ u ≠ v := by
  simp [spanningEdgeSubgraph, SimpleGraph.fromEdgeSet_adj]

lemma spanningEdgeSubgraph_le {V : Type*} {G : SimpleGraph V} {A : Finset (Sym2 V)} :
    (∀ e ∈ A, e ∈ G.edgeSet) → spanningEdgeSubgraph A ≤ G := by
  intro hA u v hadj
  rw [spanningEdgeSubgraph_adj] at hadj
  have he := hA s(u, v) hadj.1
  rwa [SimpleGraph.mem_edgeSet] at he

/-- The multiset of vertex cardinalities of the connected components of `spanningEdgeSubgraph A`. -/
noncomputable def componentSizePartition {V : Type*} [Fintype V]
    (A : Finset (Sym2 V)) : Multiset ℕ := by
  classical
  letI : Fintype (spanningEdgeSubgraph A).ConnectedComponent := Fintype.ofFinite _
  exact (Finset.univ : Finset (spanningEdgeSubgraph A).ConnectedComponent).val.map
    (fun C => Nat.card C.supp)

/-- Stanley's chromatic symmetric function expressed in the power-sum symmetric basis
`{p_μ}` (`Multiset ℕ →₀ ℤ`):
`X_G = ∑_{A ⊆ E(G)} (-1)^{|A|} p_{λ_G(A)}`. -/
noncomputable def chromaticPowerSum {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Multiset ℕ →₀ ℤ := by
  classical
  exact ∑ A ∈ G.edgeFinset.powerset,
    Finsupp.single (componentSizePartition A) ((-1 : ℤ) ^ A.card)

/-- Count of spanning edge subsets `A ⊆ E(G)` whose connected-component size multiset equals `μ`. -/
noncomputable def forestPartitionCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) (μ : Multiset ℕ) : ℕ := by
  classical
  exact {A ∈ G.edgeFinset.powerset | componentSizePartition A = μ}.card

/-- Weighted proper-coloring specialization of the chromatic symmetric function over a finite color
alphabet `α` with integer color weights `w : α → ℤ`:
`X_G(w) = ∑_{c : G.Coloring α} ∏_{v : V} w(c(v))`. -/
noncomputable def evalChromaticSymmetric {V α : Type*} [Fintype V] [Fintype α]
    (G : SimpleGraph V) (w : α → ℤ) : ℤ := by
  classical
  exact ∑ c : G.Coloring α, ∏ v : V, w (c v)

/-- Specialization of a power-sum expansion `X : Multiset ℕ →₀ ℤ` at color weights `w : α → ℤ`,
mapping each power-sum generator `p_s` to `∑_{a : α} w(a)^s`. -/
def evalPowerSumBasis {α : Type*} [Fintype α] (w : α → ℤ) (X : Multiset ℕ →₀ ℤ) : ℤ :=
  X.sum (fun μ coeff => coeff * (μ.map (fun s => ∑ a : α, w a ^ s)).prod)

theorem evalChromaticSymmetric_const_one {V α : Type*} [Fintype V] [Fintype α]
    (G : SimpleGraph V) :
    evalChromaticSymmetric G (fun _ : α => (1 : ℤ)) = (Nat.card (G.Coloring α) : ℤ) := by
  classical
  simp [evalChromaticSymmetric, Nat.card_eq_fintype_card]

end ChromaticDefinitions

section PowerSumTheorem

/-- An unordered edge `e : Sym2 V` is monochromatic under `f : V → α` if both endpoints receive the
same value. -/
def IsMonochromaticSym {V α : Type*} (f : V → α) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v => f u = f v, fun _ _ => propext eq_comm⟩

private lemma alternating_powerset_sum {E : Type*} [DecidableEq E] (S : Finset E) :
    (∑ A ∈ S.powerset, (-1 : ℤ) ^ A.card) = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hsplit : S.powerset =
        (S.erase x).powerset ∪ ((S.erase x).powerset.image (insert x)) := by
      ext A
      simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hAS
        by_cases hxA : x ∈ A
        · right
          refine ⟨A.erase x, ?_, Finset.insert_erase hxA⟩
          intro y hy
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, hAS (Finset.mem_of_mem_erase hy)⟩
        · left
          intro y hy
          exact Finset.mem_erase.mpr ⟨fun hxy => hxA (hxy ▸ hy), hAS hy⟩
      · rintro (hsub | ⟨B, hB, rfl⟩)
        · exact hsub.trans (Finset.erase_subset x S)
        · rw [Finset.insert_subset_iff]
          exact ⟨hx, hB.trans (Finset.erase_subset x S)⟩
    have hdisj : Disjoint (S.erase x).powerset ((S.erase x).powerset.image (insert x)) := by
      rw [Finset.disjoint_left]
      intro A hA hAim
      rcases Finset.mem_image.mp hAim with ⟨B, _, rfl⟩
      exact (Finset.mem_erase.mp (Finset.mem_powerset.mp hA (Finset.mem_insert_self x B))).1 rfl
    simp only [hS, ↓reduceIte]
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image]
    · have hcancel :
          (∑ B ∈ (S.erase x).powerset, (-1 : ℤ) ^ (insert x B).card) =
          -(∑ B ∈ (S.erase x).powerset, (-1 : ℤ) ^ B.card) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun B hB => ?_
        have hxB : x ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hB h)).1 rfl
        rw [Finset.card_insert_of_notMem hxB, pow_succ]
        ring
      rw [hcancel, add_neg_cancel]
    · intro B₁ hB₁ B₂ hB₂ heq
      have hx₁ : x ∉ B₁ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hB₁ h)).1 rfl
      have hx₂ : x ∉ B₂ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hB₂ h)).1 rfl
      calc B₁ = (insert x B₁).erase x := (Finset.erase_insert hx₁).symm
        _ = (insert x B₂).erase x := by rw [heq]
        _ = B₂ := Finset.erase_insert hx₂

private lemma card_supp_eq_card_filter {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableEq H.ConnectedComponent] (C : H.ConnectedComponent) :
    Nat.card C.supp = (Finset.univ.filter (fun v : V => H.connectedComponentMk v = C)).card := by
  have heq : C.supp = ↑(Finset.univ.filter (fun v : V => H.connectedComponentMk v = C)) := by
    ext v
    simp [ConnectedComponent.mem_supp_iff]
  rw [heq, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- **Stanley's Power-Sum Expansion Theorem (Stanley 1995, Theorem 2.5)**:
for every finite simple graph `G`, finite color alphabet `α`, and weight function `w : α → ℤ`,
the weighted sum over proper colorings `G.Coloring α` equals the evaluation of `chromaticPowerSum G`
at the power sums `p_s(w) = ∑_{a : α} w(a)^s`. -/
theorem evalChromaticSymmetric_eq_evalPowerSumBasis {V α : Type*} [Fintype V] [Fintype α]
    (G : SimpleGraph V) (w : α → ℤ) :
    evalChromaticSymmetric G w = evalPowerSumBasis w (chromaticPowerSum G) := by
  classical
  have hlin : ∀ X Y : Multiset ℕ →₀ ℤ,
      evalPowerSumBasis w (X + Y) = evalPowerSumBasis w X + evalPowerSumBasis w Y := by
    intro X Y
    unfold evalPowerSumBasis
    exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)
  have hzero : evalPowerSumBasis w 0 = 0 := by
    unfold evalPowerSumBasis
    exact Finsupp.sum_zero_index
  have hrhs : evalPowerSumBasis w (chromaticPowerSum G) =
      ∑ A ∈ G.edgeFinset.powerset,
        (-1 : ℤ) ^ A.card *
          ((componentSizePartition A).map (fun s => ∑ a : α, w a ^ s)).prod := by
    unfold chromaticPowerSum
    let φ : (Multiset ℕ →₀ ℤ) →+ ℤ :=
      { toFun := evalPowerSumBasis w
        map_zero' := hzero
        map_add' := hlin }
    change φ (∑ A ∈ G.edgeFinset.powerset, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    change evalPowerSumBasis w (Finsupp.single (componentSizePartition A) ((-1 : ℤ) ^ A.card)) = _
    unfold evalPowerSumBasis
    exact Finsupp.sum_single_index (by simp)
  rw [hrhs]
  have hlhs : evalChromaticSymmetric G w =
      ∑ f : V → α,
        (if ∀ ⦃u v : V⦄, G.Adj u v → f u ≠ f v then (1 : ℤ) else 0) * ∏ v : V, w (f v) := by
    unfold evalChromaticSymmetric
    let P : (V → α) → Prop := fun f => ∀ ⦃u v : V⦄, G.Adj u v → f u ≠ f v
    let hEquiv : G.Coloring α ≃ {f : V → α // P f} :=
      { toFun := fun c => ⟨fun v => c v, fun _ _ hadj => c.valid hadj⟩
        invFun := fun f => SimpleGraph.Coloring.mk f.1 (fun hadj => f.2 hadj)
        left_inv := fun c => by ext v; rfl
        right_inv := fun f => by ext v; rfl }
    calc (∑ c : G.Coloring α, ∏ v : V, w (c v))
        = ∑ f : {f : V → α // P f}, ∏ v : V, w (f.1 v) :=
            Fintype.sum_equiv hEquiv (fun c => ∏ v : V, w (c v))
              (fun f => ∏ v : V, w (f.1 v)) (fun _ => rfl)
      _ = ∑ f ∈ Finset.univ.filter P, ∏ v : V, w (f v) := by
            exact (Finset.sum_subtype (Finset.univ.filter P) (fun _ => by simp)
              (fun f => ∏ v, w (f v))).symm
      _ = ∑ f : V → α, (if P f then (1 : ℤ) else 0) * ∏ v : V, w (f v) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun f _ => ?_
            split_ifs <;> simp
  rw [hlhs]
  have hmono_ind : ∀ f : V → α,
      (if ∀ ⦃u v : V⦄, G.Adj u v → f u ≠ f v then (1 : ℤ) else 0) =
      ∑ A ∈ ({e ∈ G.edgeFinset | IsMonochromaticSym f e}).powerset, (-1 : ℤ) ^ A.card := by
    intro f
    rw [alternating_powerset_sum]
    have hempty : ({e ∈ G.edgeFinset | IsMonochromaticSym f e} = ∅) ↔
        (∀ ⦃u v : V⦄, G.Adj u v → f u ≠ f v) := by
      rw [Finset.eq_empty_iff_forall_notMem]
      constructor
      · intro h u v hadj hfv
        apply h s(u, v)
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact ⟨hadj, hfv⟩
      · intro h e he
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeSet] at he
          exact h he.1 he.2
    split_ifs with hp hq hq
    · rfl
    · exact False.elim (hq (hempty.mpr hp))
    · exact False.elim (hp (hempty.mp hq))
    · rfl
  simp_rw [hmono_ind, Finset.sum_mul]
  calc ∑ x : V → α, ∑ A ∈ ({e ∈ G.edgeFinset | IsMonochromaticSym x e}).powerset,
          (-1 : ℤ) ^ A.card * ∏ v : V, w (x v)
      = ∑ x : V → α, ∑ A ∈ G.edgeFinset.powerset,
          if A ⊆ {e ∈ G.edgeFinset | IsMonochromaticSym x e} then
            (-1 : ℤ) ^ A.card * ∏ v : V, w (x v)
          else 0 := by
        refine Fintype.sum_congr _ _ fun f => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext A
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun h => ⟨h.trans (Finset.filter_subset _ _), h⟩, fun h => h.2⟩
    _ = ∑ A ∈ G.edgeFinset.powerset, ∑ f : V → α,
          if A ⊆ {e ∈ G.edgeFinset | IsMonochromaticSym f e} then
            (-1 : ℤ) ^ A.card * ∏ v : V, w (f v)
          else 0 := Finset.sum_comm
    _ = ∑ A ∈ G.edgeFinset.powerset,
          (-1 : ℤ) ^ A.card *
            ((componentSizePartition A).map (fun s => ∑ a : α, w a ^ s)).prod := by
        refine Finset.sum_congr rfl fun A hA => ?_
        have hAG : A ⊆ G.edgeFinset := Finset.mem_powerset.mp hA
        let H := spanningEdgeSubgraph A
        let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
        have hconst_iff : ∀ f : V → α,
            (A ⊆ {e ∈ G.edgeFinset | IsMonochromaticSym f e}) ↔
            (∀ u v : V, H.Reachable u v → f u = f v) := by
          intro f
          constructor
          · intro hsub u v hr
            rcases hr with ⟨p⟩
            induction p with
            | nil => rfl
            | @cons x y _ hadj _ ih =>
              rw [spanningEdgeSubgraph_adj] at hadj
              have hmem := hsub hadj.1
              rw [Finset.mem_filter] at hmem
              exact (hmem.2 : f x = f y).trans ih
          · intro hr e he
            refine Finset.mem_filter.mpr ⟨hAG he, ?_⟩
            induction e using Sym2.ind with
            | _ u v =>
              by_cases huv : u = v
              · subst huv; rfl
              · have hadj : H.Adj u v := (spanningEdgeSubgraph_adj A u v).mpr ⟨he, huv⟩
                exact hr u v hadj.reachable
        simp_rw [hconst_iff]
        rw [← Finset.sum_filter]
        have hFactor :
            (Finset.univ.filter (fun f : V → α => ∀ u v : V, H.Reachable u v → f u = f v)) =
            Finset.univ.image (fun (g : H.ConnectedComponent → α) (v : V) =>
              g (H.connectedComponentMk v)) := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hf
            refine ⟨Quot.lift f (fun u v hr => hf u v hr), ?_⟩
            ext v; rfl
          · rintro ⟨g, rfl⟩ u v hr
            exact congrArg g (ConnectedComponent.sound hr)
        rw [hFactor, Finset.sum_image]
        · rw [← Finset.mul_sum]
          congr 1
          have hprod_comp : ∀ g : H.ConnectedComponent → α,
              (∏ v : V, w (g (H.connectedComponentMk v))) =
              ∏ C : H.ConnectedComponent, (w (g C)) ^ (Nat.card C.supp) := by
            intro g
            have huniv : (Finset.univ : Finset V) =
                (Finset.univ : Finset H.ConnectedComponent).biUnion
                  (fun C => Finset.univ.filter (fun v : V => H.connectedComponentMk v = C)) := by
              ext v
              simp
            conv_lhs => rw [huniv]
            rw [Finset.prod_biUnion]
            · refine Finset.prod_congr rfl fun C _ => ?_
              have hcongr :
                  (∏ x ∈ Finset.univ.filter (fun v : V => H.connectedComponentMk v = C),
                    w (g (H.connectedComponentMk x))) =
                  ∏ _x ∈ Finset.univ.filter (fun v : V => H.connectedComponentMk v = C),
                    w (g C) := by
                refine Finset.prod_congr rfl fun x hx => ?_
                rw [(Finset.mem_filter.mp hx).2]
              rw [hcongr, Finset.prod_const, card_supp_eq_card_filter]
            · intro C₁ _ C₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro x hx₁ hx₂
              exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
          simp_rw [hprod_comp]
          have hdist := (Fintype.prod_sum (fun (C : H.ConnectedComponent) (a : α) =>
            (w a) ^ (Nat.card C.supp))).symm
          rw [hdist]
          unfold componentSizePartition
          change (∏ C : H.ConnectedComponent, ∑ a : α, w a ^ Nat.card C.supp) =
            (((Finset.univ : Finset H.ConnectedComponent).val.map
              (fun C : H.ConnectedComponent => Nat.card C.supp)).map
              (fun s : ℕ => ∑ a : α, w a ^ s)).prod
          rw [Multiset.map_map]
          rfl
        · intro g₁ _ g₂ _ heq
          ext C
          induction C using ConnectedComponent.ind with
          | h v => exact congrFun heq v

/-- Evaluating `chromaticPowerSum G` at unit weights over `Fin c` recovers the Birkhoff–Whitney
chromatic polynomial `Nat.card (G.Coloring (Fin c))`. -/
theorem evalPowerSumBasis_unit_eq_card_coloring {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : ℕ) :
    evalPowerSumBasis (fun _ : Fin c => (1 : ℤ)) (chromaticPowerSum G) =
      (Nat.card (G.Coloring (Fin c)) : ℤ) := by
  rw [← evalChromaticSymmetric_eq_evalPowerSumBasis, evalChromaticSymmetric_const_one]

end PowerSumTheorem

section IsoAndTreeRigidity

lemma componentSizePartition_congr_iso {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (A : Finset (Sym2 V)) :
    by
      classical
      exact componentSizePartition (A.image (Sym2.map e)) = componentSizePartition A := by
  classical
  let H₁ := spanningEdgeSubgraph A
  let H₂ := spanningEdgeSubgraph (A.image (Sym2.map e))
  let φ : H₁ ≃g H₂ :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        simp only [H₁, H₂, spanningEdgeSubgraph_adj, Finset.mem_image, Ne, EmbeddingLike.apply_eq_iff_eq]
        constructor
        · rintro ⟨⟨z, hz, hze⟩, huv⟩
          have hz_eq : z = s(u, v) := by
            apply Sym2.map.injective e.injective
            simpa using hze
          exact ⟨hz_eq ▸ hz, huv⟩
        · rintro ⟨hmem, huv⟩
          exact ⟨⟨s(u, v), hmem, rfl⟩, huv⟩ }
  unfold componentSizePartition
  let _ : Fintype H₁.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype H₂.ConnectedComponent := Fintype.ofFinite _
  let hcomp : H₁.ConnectedComponent ≃ H₂.ConnectedComponent :=
    SimpleGraph.Iso.connectedComponentEquiv φ
  have hval : (Finset.univ : Finset H₂.ConnectedComponent).val =
      (Finset.univ : Finset H₁.ConnectedComponent).val.map hcomp := by
    have himg : (Finset.univ : Finset H₁.ConnectedComponent).map hcomp.toEmbedding = Finset.univ := by
      ext C
      simp
    exact congrArg Finset.val himg.symm
  change (Finset.univ : Finset H₂.ConnectedComponent).val.map (fun C => Nat.card C.supp) =
    (Finset.univ : Finset H₁.ConnectedComponent).val.map (fun C => Nat.card C.supp)
  rw [hval, Multiset.map_map]
  refine Multiset.map_congr rfl fun C _ => ?_
  change Nat.card (hcomp C).supp = Nat.card C.supp
  exact Nat.card_congr (ConnectedComponent.isoEquivSupp φ C).symm

/-- `chromaticPowerSum` is a graph-isomorphism invariant. -/
theorem chromaticPowerSum_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    chromaticPowerSum G = chromaticPowerSum H := by
  classical
  unfold chromaticPowerSum
  let f : Finset (Sym2 V) → Finset (Sym2 W) := fun A => A.image (Sym2.map φ.toEquiv)
  have hf_inj : Function.Injective f := by
    intro A₁ A₂ h
    ext z
    have hinj : Function.Injective (Sym2.map φ.toEquiv) := Sym2.map.injective φ.toEquiv.injective
    constructor
    · intro hz
      have : Sym2.map φ.toEquiv z ∈ f A₂ := h ▸ Finset.mem_image_of_mem _ hz
      rcases Finset.mem_image.mp this with ⟨w, hw, hwz⟩
      exact hinj hwz ▸ hw
    · intro hz
      have : Sym2.map φ.toEquiv z ∈ f A₁ := h.symm ▸ Finset.mem_image_of_mem _ hz
      rcases Finset.mem_image.mp this with ⟨w, hw, hwz⟩
      exact hinj hwz ▸ hw
  have hpow : H.edgeFinset.powerset = G.edgeFinset.powerset.image f := by
    ext B
    simp only [Finset.mem_powerset, Finset.mem_image]
    constructor
    · intro hBH
      refine ⟨B.image (Sym2.map φ.symm.toEquiv), ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
        have hwH := hBH hw
        rw [SimpleGraph.mem_edgeFinset] at hwH ⊢
        induction w using Sym2.ind with
        | _ x y =>
          rw [SimpleGraph.mem_edgeSet] at hwH
          change G.Adj (φ.symm x) (φ.symm y)
          exact (φ.symm.map_adj_iff).mpr hwH
      · ext w
        simp only [f, Finset.mem_image]
        constructor
        · rintro ⟨z, ⟨u, hu, rfl⟩, rfl⟩
          have : Sym2.map φ.toEquiv (Sym2.map φ.symm.toEquiv u) = u := by
            induction u using Sym2.ind with
            | _ x y => simp
          rwa [this]
        · intro hw
          refine ⟨Sym2.map φ.symm.toEquiv w, ⟨w, hw, rfl⟩, ?_⟩
          induction w using Sym2.ind with
          | _ x y => simp
    · rintro ⟨A, hAG, rfl⟩ w hw
      rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
      have hzG := hAG hz
      rw [SimpleGraph.mem_edgeFinset] at hzG ⊢
      induction z using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet] at hzG
        change H.Adj (φ x) (φ y)
        exact φ.map_adj_iff.mpr hzG
  rw [hpow, Finset.sum_image (fun A₁ _ A₂ _ h => hf_inj h)]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hcard : (f A).card = A.card :=
    Finset.card_image_of_injective A (Sym2.map.injective φ.toEquiv.injective)
  have hpart : componentSizePartition (f A) = componentSizePartition A :=
    componentSizePartition_congr_iso φ.toEquiv A
  rw [hcard, hpart]

lemma componentSizePartition_sum {V : Type*} [Fintype V] (A : Finset (Sym2 V)) :
    (componentSizePartition A).sum = Fintype.card V := by
  classical
  let H := spanningEdgeSubgraph A
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  unfold componentSizePartition
  change (∑ C : H.ConnectedComponent, Nat.card C.supp) = Fintype.card V
  simp_rw [card_supp_eq_card_filter]
  rw [← Finset.card_biUnion]
  · congr 1
    ext v
    simp
  · intro C₁ _ C₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)

lemma pos_of_mem_componentSizePartition {V : Type*} [Fintype V]
    {A : Finset (Sym2 V)} {s : ℕ} (hs : s ∈ componentSizePartition A) : 1 ≤ s := by
  classical
  let H := spanningEdgeSubgraph A
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  unfold componentSizePartition at hs
  rcases Multiset.mem_map.mp hs with ⟨C, _, rfl⟩
  rcases C.nonempty_supp with ⟨v, hv⟩
  rw [card_supp_eq_card_filter]
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v,
    (ConnectedComponent.mem_supp_iff C v).mp hv⟩⟩

lemma componentSizePartition_empty {V : Type*} [Fintype V] :
    componentSizePartition (∅ : Finset (Sym2 V)) = Multiset.replicate (Fintype.card V) 1 := by
  classical
  let H := spanningEdgeSubgraph (∅ : Finset (Sym2 V))
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hreach : ∀ u v : V, H.Reachable u v ↔ u = v := by
    intro u v
    constructor
    · rintro ⟨p⟩
      induction p with
      | nil => rfl
      | @cons x y _ hadj _ _ =>
        rw [spanningEdgeSubgraph_adj] at hadj
        exact False.elim (Finset.notMem_empty _ hadj.1)
    · rintro rfl; exact Reachable.refl _
  have heq_equiv : V ≃ H.ConnectedComponent :=
    { toFun := H.connectedComponentMk
      invFun := fun C => Classical.choose C.exists_rep
      left_inv := fun v => by
        have h := Classical.choose_spec (H.connectedComponentMk v).exists_rep
        exact (hreach _ _).mp (ConnectedComponent.exact h)
      right_inv := fun C => Classical.choose_spec C.exists_rep }
  have hcardC : ∀ C : H.ConnectedComponent, Nat.card C.supp = 1 := by
    intro C
    induction C using ConnectedComponent.ind with
    | h v =>
      rw [card_supp_eq_card_filter H (H.connectedComponentMk v)]
      have hfilt : Finset.univ.filter
          (fun x : V => H.connectedComponentMk x = H.connectedComponentMk v) = {v} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => (hreach x v).mp (ConnectedComponent.exact h), fun h => h ▸ rfl⟩
      rw [hfilt, Finset.card_singleton]
  unfold componentSizePartition
  change (Finset.univ : Finset H.ConnectedComponent).val.map (fun C => Nat.card C.supp) = _
  have hmap1 : (Finset.univ : Finset H.ConnectedComponent).val.map (fun C => Nat.card C.supp) =
      (Finset.univ : Finset H.ConnectedComponent).val.map (fun _ => 1) :=
    Multiset.map_congr rfl (fun C _ => hcardC C)
  rw [hmap1, Multiset.map_const']
  change Multiset.replicate (Finset.univ : Finset H.ConnectedComponent).card 1 = _
  rw [Finset.card_univ, ← Fintype.card_congr heq_equiv]

lemma spanningEdgeSubgraph_edgeSet_eq {V : Type*} {G : SimpleGraph V} {A : Finset (Sym2 V)}
    (hA : ∀ e ∈ A, e ∈ G.edgeSet) :
    (spanningEdgeSubgraph A).edgeSet = (↑A : Set (Sym2 V)) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, spanningEdgeSubgraph_adj, Finset.mem_coe]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have hG : G.Adj u v := hA s(u, v) h
    exact G.ne_of_adj hG

/-- **Euler Formula for Finite Forests**: every finite acyclic simple graph `H` on `V` satisfies
`Nat.card H.edgeSet + Nat.card H.ConnectedComponent = Fintype.card V`. -/
theorem acyclic_card_edges_add_components {V : Type*} [Fintype V]
    {H : SimpleGraph V} (hacyc : H.IsAcyclic) :
    Nat.card H.edgeSet + Nat.card H.ConnectedComponent = Fintype.card V := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  -- Partition vertices and edges of H by connected components
  have htree : ∀ C : H.ConnectedComponent,
      Nat.card C.toSimpleGraph.edgeSet + 1 = Nat.card C.supp := by
    intro C
    have hC : C.toSimpleGraph.IsTree := hacyc.isTree_connectedComponent C
    exact (SimpleGraph.isTree_iff_connected_and_card.mp hC).2
  have hsum_v : (∑ C : H.ConnectedComponent, Nat.card C.supp) = Fintype.card V := by
    simp_rw [card_supp_eq_card_filter]
    rw [← Finset.card_biUnion]
    · congr 1; ext v; simp
    · intro C₁ _ C₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  -- Map each edge of C.toSimpleGraph to an edge of H lying in C
  have hsum_e : (∑ C : H.ConnectedComponent, Nat.card C.toSimpleGraph.edgeSet) =
      Nat.card H.edgeSet := by
    have hcard_fin : Nat.card H.edgeSet = H.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
      rfl
    rw [hcard_fin]
    have hedge_part : H.edgeFinset =
        (Finset.univ : Finset H.ConnectedComponent).biUnion
          (fun C => H.edgeFinset.filter (fun e =>
            ∃ u v : V, e = s(u, v) ∧ H.connectedComponentMk u = C)) := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · intro he
        induction e using Sym2.ind with
        | _ u v => exact ⟨H.connectedComponentMk u, he, u, v, rfl, rfl⟩
      · rintro ⟨_, he, _⟩; exact he
    conv_rhs => rw [hedge_part]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun C _ => ?_
      -- Biject `C.toSimpleGraph.edgeSet` onto the filtered `Finset` of `H.edgeFinset`
      let S := H.edgeFinset.filter (fun e =>
        ∃ u v : V, e = s(u, v) ∧ H.connectedComponentMk u = C)
      have hbij : C.toSimpleGraph.edgeSet ≃ S :=
        { toFun := fun e =>
            ⟨Sym2.map Subtype.val e.1, by
              rcases e with ⟨e, he⟩
              induction e using Sym2.ind with
              | _ x y =>
                rw [SimpleGraph.mem_edgeSet] at he
                have hadjH : H.Adj x.1 y.1 := he
                refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadjH,
                  x.1, y.1, rfl,
                  (ConnectedComponent.mem_supp_iff C x.1).mp x.2⟩⟩
          invFun := fun ⟨e, heS⟩ =>
            ⟨Sym2.pmap (fun (v : V) (hv : v ∈ C.supp) => (⟨v, hv⟩ : C.supp)) e (by
              rcases Finset.mem_filter.mp heS with ⟨heH, u, v, heq, huC⟩
              subst heq
              rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heH
              have hvC : H.connectedComponentMk v = C :=
                (ConnectedComponent.sound heH.reachable).symm.trans huC
              intro z hz
              rcases Sym2.mem_iff.mp hz with (hzu | hzv)
              · rw [hzu]; exact (ConnectedComponent.mem_supp_iff C u).mpr huC
              · rw [hzv]; exact (ConnectedComponent.mem_supp_iff C v).mpr hvC), by
              rcases Finset.mem_filter.mp heS with ⟨heH, u, v, heq, huC⟩
              subst heq
              rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heH
              simp [Sym2.pmap_pair, SimpleGraph.mem_edgeSet, ConnectedComponent.toSimpleGraph_adj, heH]⟩
          left_inv := fun e => by
            rcases e with ⟨e, he⟩
            ext
            induction e using Sym2.ind with
            | _ x y => simp [Sym2.pmap_pair]
          right_inv := fun e => by
            rcases e with ⟨e, he⟩
            ext
            induction e using Sym2.ind with
            | _ x y => simp [Sym2.pmap_pair] }
      rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_coe]
    · intro C₁ _ C₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      rcases (Finset.mem_filter.mp he₁).2 with ⟨u₁, v₁, heq₁, hu₁⟩
      rcases (Finset.mem_filter.mp he₂).2 with ⟨u₂, v₂, heq₂, hu₂⟩
      have heH : e ∈ H.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he₁).1
      subst heq₁
      rw [SimpleGraph.mem_edgeSet] at heH
      rcases Sym2.eq_iff.mp heq₂ with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hne (hu₁.symm.trans hu₂)
      · have hconn : H.connectedComponentMk u₁ = H.connectedComponentMk v₁ :=
          ConnectedComponent.sound heH.reachable
        exact hne (hu₁.symm.trans (hconn.trans hu₂))
  have hcomp_card : (∑ _C : H.ConnectedComponent, (1 : ℕ)) = Nat.card H.ConnectedComponent := by
    simp [Nat.card_eq_fintype_card]
  calc Nat.card H.edgeSet + Nat.card H.ConnectedComponent
      = (∑ C : H.ConnectedComponent, Nat.card C.toSimpleGraph.edgeSet) +
        (∑ _C : H.ConnectedComponent, (1 : ℕ)) := by rw [hsum_e, hcomp_card]
    _ = ∑ C : H.ConnectedComponent, (Nat.card C.toSimpleGraph.edgeSet + 1) :=
        Finset.sum_add_distrib.symm
    _ = ∑ C : H.ConnectedComponent, Nat.card C.supp :=
        Finset.sum_congr rfl fun C _ => htree C
    _ = Fintype.card V := hsum_v

end IsoAndTreeRigidity

section TreeRigidityAndPaths

lemma card_componentSizePartition_eq {V : Type*} [Fintype V] (A : Finset (Sym2 V)) :
    (componentSizePartition A).card =
      Nat.card (spanningEdgeSubgraph A).ConnectedComponent := by
  classical
  let H := spanningEdgeSubgraph A
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  unfold componentSizePartition
  change ((Finset.univ : Finset H.ConnectedComponent).val.map _).card = _
  rw [Multiset.card_map, ← Finset.card_def, Finset.card_univ, Nat.card_eq_fintype_card]

lemma acyclic_edge_card_add_part_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hacyc : G.IsAcyclic) {A : Finset (Sym2 V)}
    (hA : ∀ e ∈ A, e ∈ G.edgeSet) :
    A.card + (componentSizePartition A).card = Fintype.card V := by
  have hsub : spanningEdgeSubgraph A ≤ G := spanningEdgeSubgraph_le hA
  have hacycA : (spanningEdgeSubgraph A).IsAcyclic := hacyc.anti hsub
  have heul := acyclic_card_edges_add_components hacycA
  have hedge : Nat.card (spanningEdgeSubgraph A).edgeSet = A.card := by
    rw [spanningEdgeSubgraph_edgeSet_eq hA, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [← hedge, card_componentSizePartition_eq]
  exact heul

/-- **Cancellation-Free Forest Expansion for Acyclic Graphs and Trees**:
for every finite acyclic graph `G` (in particular every tree) and partition `μ`,
`chromaticPowerSum G μ = (-1) ^ (|V| - |μ|) * forestPartitionCount G μ`. -/
theorem chromaticPowerSum_apply_of_isAcyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hacyc : G.IsAcyclic) (μ : Multiset ℕ) :
    chromaticPowerSum G μ =
      (-1 : ℤ) ^ (Fintype.card V - μ.card) * (forestPartitionCount G μ : ℤ) := by
  classical
  unfold chromaticPowerSum forestPartitionCount
  rw [Finsupp.finsetSum_apply]
  simp_rw [Finsupp.single_apply]
  rw [← Finset.sum_filter]
  have hconst :
      (∑ A ∈ {A ∈ G.edgeFinset.powerset | componentSizePartition A = μ},
        (-1 : ℤ) ^ A.card) =
      ∑ _A ∈ {A ∈ G.edgeFinset.powerset | componentSizePartition A = μ},
        (-1 : ℤ) ^ (Fintype.card V - μ.card) := by
    refine Finset.sum_congr rfl fun A hAf => ?_
    rcases Finset.mem_filter.mp hAf with ⟨hApow, hpart⟩
    have hsum := acyclic_edge_card_add_part_card hacyc
      (fun e he => SimpleGraph.mem_edgeFinset.mp ((Finset.mem_powerset.mp hApow) he))
    rw [hpart] at hsum
    have hcard : A.card = Fintype.card V - μ.card := by omega
    rw [hcard]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem chromaticPowerSum_apply_of_isTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (μ : Multiset ℕ) :
    chromaticPowerSum T μ =
      (-1 : ℤ) ^ (Fintype.card V - μ.card) * (forestPartitionCount T μ : ℤ) :=
  chromaticPowerSum_apply_of_isAcyclic hT.isAcyclic μ

lemma forestPartitionCount_eq_of_chromaticPowerSum_eq_of_isAcyclic
    {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsAcyclic) (hH : H.IsAcyclic)
    (hcard : Fintype.card V = Fintype.card W)
    (heq : chromaticPowerSum G = chromaticPowerSum H) (μ : Multiset ℕ) :
    forestPartitionCount G μ = forestPartitionCount H μ := by
  have h1 : chromaticPowerSum G μ = chromaticPowerSum H μ := congrArg (fun X => X μ) heq
  rw [chromaticPowerSum_apply_of_isAcyclic hG μ,
      chromaticPowerSum_apply_of_isAcyclic hH μ, ← hcard] at h1
  have hunit : (-1 : ℤ) ^ (Fintype.card V - μ.card) ≠ 0 :=
    pow_ne_zero _ (by decide)
  exact Int.ofNat.inj (mul_left_cancel₀ hunit h1)

lemma componentSizePartition_eq_replicate_one_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {A : Finset (Sym2 V)} (hA : ∀ e ∈ A, e ∈ G.edgeSet) :
    componentSizePartition A = Multiset.replicate (Fintype.card V) 1 ↔ A = ∅ := by
  classical
  constructor
  · intro hpart
    by_contra hne
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨e, he⟩
    have heG : e ∈ G.edgeSet := hA e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at heG
      have huv : u ≠ v := G.ne_of_adj heG
      let H := spanningEdgeSubgraph A
      let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
      have hadjH : H.Adj u v := (spanningEdgeSubgraph_adj A u v).mpr ⟨he, huv⟩
      let C := H.connectedComponentMk u
      have hvC : H.connectedComponentMk v = C := (ConnectedComponent.sound hadjH.reachable).symm
      have hge2 : 2 ≤ Nat.card C.supp := by
        rw [card_supp_eq_card_filter]
        have hsub : ({u, v} : Finset V) ⊆
            Finset.univ.filter (fun x : V => H.connectedComponentMk x = C) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with (hx_u | hxv)
          · rw [hx_u]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
          · rw [Finset.mem_singleton.mp hxv]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvC⟩
        calc 2 = ({u, v} : Finset V).card := (Finset.card_pair huv).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hmem : Nat.card C.supp ∈ componentSizePartition A := by
        unfold componentSizePartition
        exact Multiset.mem_map.mpr ⟨C, Finset.mem_univ_val C, rfl⟩
      rw [hpart] at hmem
      have heq1 : Nat.card C.supp = 1 := Multiset.eq_of_mem_replicate hmem
      omega
  · rintro rfl
    exact componentSizePartition_empty

theorem chromaticPowerSum_replicate_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    chromaticPowerSum G (Multiset.replicate (Fintype.card V) 1) = 1 := by
  classical
  unfold chromaticPowerSum
  rw [Finsupp.finsetSum_apply]
  simp_rw [Finsupp.single_apply]
  rw [← Finset.sum_filter]
  have hfilt : {A ∈ G.edgeFinset.powerset |
      componentSizePartition A = Multiset.replicate (Fintype.card V) 1} = {∅} := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨hAG, hpart⟩
      exact (componentSizePartition_eq_replicate_one_iff
        (fun e he => SimpleGraph.mem_edgeFinset.mp (hAG he))).mp hpart
    · rintro rfl
      exact ⟨Finset.empty_subset _, componentSizePartition_empty⟩
  rw [hfilt, Finset.sum_singleton]
  simp

/-- Any two finite simple graphs with equal `chromaticPowerSum` have the same number of vertices. -/
theorem card_vert_eq_of_chromaticPowerSum_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (heq : chromaticPowerSum G = chromaticPowerSum H) :
    Fintype.card V = Fintype.card W := by
  classical
  have hne : chromaticPowerSum G (Multiset.replicate (Fintype.card W) 1) ≠ 0 := by
    rw [heq, chromaticPowerSum_replicate_one]
    decide
  unfold chromaticPowerSum at hne
  rw [Finsupp.finsetSum_apply] at hne
  obtain ⟨A, _, hAne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finsupp.single_apply] at hAne
  split_ifs at hAne with hpart
  · have hsum := componentSizePartition_sum A
    rw [hpart, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
    exact hsum.symm
  · exact False.elim (hAne rfl)

/-- The single-edge probe partition `{2, 1, ..., 1}` of `n`. -/
def edgeProbePartition (n : ℕ) : Multiset ℕ :=
  2 ::ₘ Multiset.replicate (n - 2) 1

lemma componentSizePartition_eq_edgeProbePartition_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {A : Finset (Sym2 V)} (hA : ∀ e ∈ A, e ∈ G.edgeSet)
    (hn : 2 ≤ Fintype.card V) :
    componentSizePartition A = edgeProbePartition (Fintype.card V) ↔ A.card = 1 := by
  classical
  let H := spanningEdgeSubgraph A
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  constructor
  · intro hpart
    have hne : A ≠ ∅ := by
      rintro rfl
      rw [componentSizePartition_empty] at hpart
      have h2 : (2 : ℕ) ∈ Multiset.replicate (Fintype.card V) 1 := by
        rw [hpart]; exact Multiset.mem_cons_self 2 _
      have := Multiset.eq_of_mem_replicate h2
      omega
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨e₀, he₀⟩
    have he₀G : e₀ ∈ G.edgeSet := hA e₀ he₀
    refine Finset.card_eq_one.mpr ⟨e₀, ?_⟩
    ext e
    simp only [Finset.mem_singleton]
    refine ⟨fun he => ?_, fun h => h ▸ he₀⟩
    have heG : e ∈ G.edgeSet := hA e he
    induction e₀ using Sym2.ind with
    | _ u₀ v₀ =>
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet] at he₀G heG
        have huv₀ : u₀ ≠ v₀ := G.ne_of_adj he₀G
        have huv : u ≠ v := G.ne_of_adj heG
        have hadj₀ : H.Adj u₀ v₀ := (spanningEdgeSubgraph_adj A u₀ v₀).mpr ⟨he₀, huv₀⟩
        have hadj : H.Adj u v := (spanningEdgeSubgraph_adj A u v).mpr ⟨he, huv⟩
        let C₀ := H.connectedComponentMk u₀
        let C := H.connectedComponentMk u
        have hge₀ : 2 ≤ Nat.card C₀.supp := by
          rw [card_supp_eq_card_filter]
          calc 2 = ({u₀, v₀} : Finset V).card := (Finset.card_pair huv₀).symm
            _ ≤ _ := Finset.card_le_card fun z hz => by
                rcases Finset.mem_insert.mp hz with (hzu | hzv)
                · rw [hzu]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
                · rw [Finset.mem_singleton.mp hzv]
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (ConnectedComponent.sound hadj₀.reachable).symm⟩
        have hge : 2 ≤ Nat.card C.supp := by
          rw [card_supp_eq_card_filter]
          calc 2 = ({u, v} : Finset V).card := (Finset.card_pair huv).symm
            _ ≤ _ := Finset.card_le_card fun z hz => by
                rcases Finset.mem_insert.mp hz with (hzu | hzv)
                · rw [hzu]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
                · rw [Finset.mem_singleton.mp hzv]
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (ConnectedComponent.sound hadj.reachable).symm⟩
        have hC_eq : C = C₀ := by
          by_contra hCne
          have hsub : ({C, C₀} : Finset H.ConnectedComponent).val ⊆
              (Finset.univ : Finset H.ConnectedComponent).val := fun x _ => Finset.mem_univ_val x
          have hle_count :
              2 ≤ ((componentSizePartition A).filter (fun s => 2 ≤ s)).card := by
            unfold componentSizePartition
            have hmap_sub := Multiset.map_le_map (f := fun D : H.ConnectedComponent => Nat.card D.supp)
              (Finset.val_le_iff_val_subset.mpr hsub)
            have hfilt_le := Multiset.card_le_card (Multiset.filter_le_filter (fun s => 2 ≤ s) hmap_sub)
            have hpair_val : ({C, C₀} : Finset H.ConnectedComponent).val = C ::ₘ {C₀} :=
              Finset.insert_val_of_notMem (by simp [hCne])
            rw [hpair_val] at hfilt_le
            simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.filter_cons,
              hge, ↓reduceIte, Multiset.filter_singleton, hge₀] at hfilt_le
            exact hfilt_le
          rw [hpart] at hle_count
          unfold edgeProbePartition at hle_count
          rw [Multiset.filter_cons_of_pos _ (by omega),
              Multiset.filter_eq_nil.mpr (fun x hx => by
                have := Multiset.eq_of_mem_replicate hx; omega)] at hle_count
          simp at hle_count
        have hcard2 : Nat.card C₀.supp = 2 := by
          have hmem : Nat.card C₀.supp ∈ componentSizePartition A := by
            unfold componentSizePartition
            exact Multiset.mem_map.mpr ⟨C₀, Finset.mem_univ_val C₀, rfl⟩
          rw [hpart] at hmem
          rcases Multiset.mem_cons.mp hmem with (h2 | h1)
          · exact h2
          · have := Multiset.eq_of_mem_replicate h1; omega
        rw [card_supp_eq_card_filter] at hcard2
        have hpair_eq : ({u₀, v₀} : Finset V) =
            Finset.univ.filter (fun x : V => H.connectedComponentMk x = C₀) := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            rcases Finset.mem_insert.mp hz with (hzu | hzv)
            · rw [hzu]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
            · rw [Finset.mem_singleton.mp hzv]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (ConnectedComponent.sound hadj₀.reachable).symm⟩
          · rw [hcard2, Finset.card_pair huv₀]
        have hu_in : u ∈ ({u₀, v₀} : Finset V) := by
          rw [hpair_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hC_eq⟩
        have hv_in : v ∈ ({u₀, v₀} : Finset V) := by
          rw [hpair_eq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
            (ConnectedComponent.sound hadj.reachable).symm.trans hC_eq⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in
        rcases hu_in with (rfl | rfl) <;> rcases hv_in with (rfl | rfl)
        · exact False.elim (huv rfl)
        · rfl
        · exact Sym2.eq_swap
        · exact False.elim (huv rfl)
  · intro hcard1
    rcases Finset.card_eq_one.mp hcard1 with ⟨e₀, rfl⟩
    have he₀G : e₀ ∈ G.edgeSet := hA e₀ (Finset.mem_singleton_self e₀)
    induction e₀ using Sym2.ind with
    | _ u₀ v₀ =>
      rw [SimpleGraph.mem_edgeSet] at he₀G
      have huv₀ : u₀ ≠ v₀ := G.ne_of_adj he₀G
      have hacycH : H.IsAcyclic := by
        intro w p hp
        have hlen3 := hp.three_le_length
        have hsub_edges : p.edges.Nodup := hp.isTrail.edges_nodup
        have hmem_edges : ∀ e ∈ p.edges, e = s(u₀, v₀) := by
          intro e he
          induction e using Sym2.ind with
          | _ x y =>
            have hadj_e := p.adj_of_mem_edges he
            have hxy := (spanningEdgeSubgraph_adj {s(u₀, v₀)} x y).mp hadj_e
            exact Finset.mem_singleton.mp hxy.1
        have hlen_e : p.edges.length = p.length := p.length_edges
        cases hp_edges : p.edges with
        | nil =>
          rw [hp_edges] at hlen_e; simp at hlen_e; omega
        | cons e₁ rest =>
          cases rest with
          | nil =>
            rw [hp_edges] at hlen_e; simp at hlen_e; omega
          | cons e₂ rest' =>
            have he₁ : e₁ = s(u₀, v₀) := hmem_edges e₁ (by rw [hp_edges]; simp)
            have he₂ : e₂ = s(u₀, v₀) := hmem_edges e₂ (by rw [hp_edges]; simp)
            rw [hp_edges, List.nodup_cons] at hsub_edges
            exact hsub_edges.1 (by simp [he₁, he₂])
      have hcard_part : (componentSizePartition ({s(u₀, v₀)} : Finset (Sym2 V))).card =
          Fintype.card V - 1 := by
        have heul := acyclic_card_edges_add_components hacycH
        have hedge : Nat.card H.edgeSet = 1 := by
          rw [spanningEdgeSubgraph_edgeSet_eq (G := G) hA, Nat.card_coe_set_eq,
              Set.ncard_coe_finset, Finset.card_singleton]
        rw [card_componentSizePartition_eq]
        change Nat.card H.ConnectedComponent = Fintype.card V - 1
        omega
      let C₀ := H.connectedComponentMk u₀
      have hreach_single : ∀ x y : V, H.Reachable x y ↔
          x = y ∨ (x = u₀ ∧ y = v₀) ∨ (x = v₀ ∧ y = u₀) := by
        intro x y
        constructor
        · rintro ⟨p⟩
          induction p with
          | nil => left; rfl
          | @cons a b c hadj _ ih =>
            rw [spanningEdgeSubgraph_adj] at hadj
            have hab := Sym2.eq_iff.mp (Finset.mem_singleton.mp hadj.1)
            rcases hab with (⟨ha, hb⟩ | ⟨ha, hb⟩) <;>
              rcases ih with (hbc | ⟨hb', hc'⟩ | ⟨hb', hc'⟩) <;>
              (try subst ha; try subst hb; tauto)
        · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Reachable.refl _
          · exact ((spanningEdgeSubgraph_adj _ _ _).mpr ⟨Finset.mem_singleton_self _, huv₀⟩).reachable
          · exact ((spanningEdgeSubgraph_adj _ _ _).mpr
              ⟨by rw [Sym2.eq_swap]; exact Finset.mem_singleton_self _, huv₀.symm⟩).reachable
      have hC₀_card : Nat.card C₀.supp = 2 := by
        rw [card_supp_eq_card_filter]
        have hfilt : Finset.univ.filter (fun x : V => H.connectedComponentMk x = C₀) = {u₀, v₀} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          rw [ConnectedComponent.eq, hreach_single]
          have : ¬ (u₀ = v₀) := huv₀
          tauto
        rw [hfilt, Finset.card_pair huv₀]
      have hother_card : ∀ C : H.ConnectedComponent, C ≠ C₀ → Nat.card C.supp = 1 := by
        intro C hne
        induction C using ConnectedComponent.ind with
        | h w =>
          rw [card_supp_eq_card_filter H (H.connectedComponentMk w)]
          have hwu : w ≠ u₀ := fun h => hne (h ▸ rfl)
          have hwv : w ≠ v₀ := fun h => by
            apply hne
            rw [h, ConnectedComponent.eq, hreach_single]
            tauto
          have hfilt : Finset.univ.filter
              (fun x : V => H.connectedComponentMk x = H.connectedComponentMk w) = {w} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            rw [ConnectedComponent.eq, hreach_single]
            tauto
          rw [hfilt, Finset.card_singleton]
      unfold componentSizePartition edgeProbePartition
      have hins : insert C₀ (Finset.univ.erase C₀) = (Finset.univ : Finset H.ConnectedComponent) :=
        Finset.insert_erase (Finset.mem_univ C₀)
      have hval_split : (Finset.univ : Finset H.ConnectedComponent).val =
          C₀ ::ₘ ((Finset.univ.erase C₀).val) := by
        conv_lhs => rw [← hins]
        exact Finset.insert_val_of_notMem (Finset.notMem_erase C₀ Finset.univ)
      change (Finset.univ : Finset H.ConnectedComponent).val.map (fun C => Nat.card C.supp) = _
      rw [hval_split, Multiset.map_cons, hC₀_card]
      congr 1
      have hmap1 : (Finset.univ.erase C₀).val.map (fun C : H.ConnectedComponent => Nat.card C.supp) =
          (Finset.univ.erase C₀).val.map (fun _ => 1) :=
        Multiset.map_congr rfl fun C hC =>
          hother_card C (Finset.ne_of_mem_erase hC)
      rw [hmap1, Multiset.map_const']
      change Multiset.replicate (Finset.univ.erase C₀).card 1 = _
      have hcard_univ : (Finset.univ : Finset H.ConnectedComponent).card = Fintype.card V - 1 := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← card_componentSizePartition_eq]
        exact hcard_part
      rw [Finset.card_erase_of_mem (Finset.mem_univ C₀), hcard_univ]
      have hsub1 : Fintype.card V - 1 - 1 = Fintype.card V - 2 := by omega
      rw [hsub1]

theorem chromaticPowerSum_edgeProbePartition {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) :
    chromaticPowerSum G (edgeProbePartition (Fintype.card V)) = -(Nat.card G.edgeSet : ℤ) := by
  classical
  have hcard_e : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
  rw [hcard_e]
  unfold chromaticPowerSum
  rw [Finsupp.finsetSum_apply]
  simp_rw [Finsupp.single_apply]
  rw [← Finset.sum_filter]
  have hfilt : {A ∈ G.edgeFinset.powerset |
      componentSizePartition A = edgeProbePartition (Fintype.card V)} =
      G.edgeFinset.powersetCard 1 := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (componentSizePartition_eq_edgeProbePartition_iff
            (fun e he => SimpleGraph.mem_edgeFinset.mp (h1 he)) hn).mp h2⟩,
           fun ⟨h1, h2⟩ => ⟨h1, (componentSizePartition_eq_edgeProbePartition_iff
            (fun e he => SimpleGraph.mem_edgeFinset.mp (h1 he)) hn).mpr h2⟩⟩
  rw [hfilt]
  have hconst : (∑ A ∈ G.edgeFinset.powersetCard 1, (-1 : ℤ) ^ A.card) =
      ∑ _A ∈ G.edgeFinset.powersetCard 1, (-1 : ℤ) :=
    Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_powersetCard.mp hA).2]; ring
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Nat.choose_one_right, nsmul_eq_mul]
  ring

/-- Any two finite simple graphs with equal `chromaticPowerSum` have the same number of edges. -/
theorem card_edgeSet_eq_of_chromaticPowerSum_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (heq : chromaticPowerSum G = chromaticPowerSum H) :
    Nat.card G.edgeSet = Nat.card H.edgeSet := by
  classical
  have hv : Fintype.card V = Fintype.card W := card_vert_eq_of_chromaticPowerSum_eq heq
  by_cases hn : 2 ≤ Fintype.card V
  · have hnW : 2 ≤ Fintype.card W := hv ▸ hn
    have h1 := chromaticPowerSum_edgeProbePartition G hn
    have h2 := chromaticPowerSum_edgeProbePartition H hnW
    rw [heq, hv, h2] at h1
    omega
  · have hle1 : Fintype.card V ≤ 1 := by omega
    have hle1W : Fintype.card W ≤ 1 := by omega
    have hG0 : G.edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle1
        exact G.ne_of_adj he (Subsingleton.elim x y)
    have hH0 : H.edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hle1W
        exact H.ne_of_adj he (Subsingleton.elim x y)
    have hcG : Nat.card G.edgeSet = G.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
    have hcH : Nat.card H.edgeSet = H.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
    rw [hcG, hcH, hG0, hH0]
    simp

/-- **Global Tree Rigidity Theorem**: any finite simple graph `G` whose chromatic symmetric function
equals that of a tree `T` is itself a tree of the same order. -/
theorem isTree_of_chromaticPowerSum_eq_isTree {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {T : SimpleGraph W}
    (hT : T.IsTree) (heq : chromaticPowerSum G = chromaticPowerSum T) :
    G.IsTree ∧ Fintype.card V = Fintype.card W := by
  classical
  let _ : Fintype T.edgeSet := Fintype.ofFinite _
  have hv : Fintype.card V = Fintype.card W := card_vert_eq_of_chromaticPowerSum_eq heq
  have he : Nat.card G.edgeSet = Nat.card T.edgeSet := card_edgeSet_eq_of_chromaticPowerSum_eq heq
  have hW_nonempty : Nonempty W := hT.connected.nonempty
  have hW_pos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr hW_nonempty
  have hV_nonempty : Nonempty V := Fintype.card_pos_iff.mp (hv.symm ▸ hW_pos)
  have hT_edges : Nat.card T.edgeSet + 1 = Fintype.card W := by
    have hc : Nat.card T.edgeSet = T.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
    rw [hc]; exact hT.card_edgeFinset
  have hT_single : chromaticPowerSum T ({Fintype.card W} : Multiset ℕ) ≠ 0 := by
    rw [chromaticPowerSum_apply_of_isTree hT]
    have hpos : 1 ≤ forestPartitionCount T ({Fintype.card W} : Multiset ℕ) := by
      unfold forestPartitionCount
      refine Finset.card_pos.mpr ⟨T.edgeFinset, Finset.mem_filter.mpr ⟨by simp, ?_⟩⟩
      have hcard1 : (componentSizePartition T.edgeFinset).card = 1 := by
        have h := acyclic_edge_card_add_part_card hT.isAcyclic
          (fun e he => SimpleGraph.mem_edgeFinset.mp he)
        have hc : Nat.card T.edgeSet = T.edgeFinset.card := by
          rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
        omega
      rcases Multiset.card_eq_one.mp hcard1 with ⟨s, hs⟩
      have hsum := componentSizePartition_sum T.edgeFinset
      rw [hs, Multiset.sum_singleton] at hsum
      rw [hs, hsum]
    have hunit : (-1 : ℤ) ^ (Fintype.card W - ({Fintype.card W} : Multiset ℕ).card) ≠ 0 :=
      pow_ne_zero _ (by decide)
    exact mul_ne_zero hunit (by positivity)
  have hG_single : chromaticPowerSum G ({Fintype.card W} : Multiset ℕ) ≠ 0 := by
    rwa [heq]
  unfold chromaticPowerSum at hG_single
  rw [Finsupp.finsetSum_apply] at hG_single
  obtain ⟨A, hApow, hAne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hG_single
  rw [Finsupp.single_apply] at hAne
  split_ifs at hAne with hpartA
  · have hconnA : (spanningEdgeSubgraph A).Connected := by
      let H := spanningEdgeSubgraph A
      let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
      have hcardC : Fintype.card H.ConnectedComponent = 1 := by
        rw [← Nat.card_eq_fintype_card, ← card_componentSizePartition_eq, hpartA,
            Multiset.card_singleton]
      have hsubC : Subsingleton H.ConnectedComponent :=
        Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨fun u v => ?_⟩
      exact ConnectedComponent.exact
        (Subsingleton.elim (H.connectedComponentMk u) (H.connectedComponentMk v))
    have hconnG : G.Connected :=
      hconnA.mono (spanningEdgeSubgraph_le (fun e heA =>
        SimpleGraph.mem_edgeFinset.mp ((Finset.mem_powerset.mp hApow) heA)))
    have hG_tree : G.IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨hconnG, ?_⟩
      rw [he, hT_edges, Nat.card_eq_fintype_card, hv]
    exact ⟨hG_tree, hv⟩
  · exact False.elim (hAne rfl)

end TreeRigidityAndPaths

section LeavesStarsAndPaths

/-- Number of leaves (vertices of degree `1`) of a finite simple graph `G`. -/
noncomputable def leafCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v : V => G.degree v = 1)).card

lemma no_adjacent_leaves_of_connected_ge_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    {u v : V} (hadj : G.Adj u v) (hu : G.degree u = 1) (hv : G.degree v = 1) : False := by
  classical
  have huv : u ≠ v := G.ne_of_adj hadj
  have hnu : G.neighborFinset u = {v} := by
    have : ({v} : Finset V) ⊆ G.neighborFinset u :=
      Finset.singleton_subset_iff.mpr ((SimpleGraph.mem_neighborFinset G u v).mpr hadj)
    exact (Finset.eq_of_subset_of_card_le this
      (by simp [SimpleGraph.card_neighborFinset_eq_degree, hu])).symm
  have hnv : G.neighborFinset v = {u} := by
    have : ({u} : Finset V) ⊆ G.neighborFinset v :=
      Finset.singleton_subset_iff.mpr ((SimpleGraph.mem_neighborFinset G v u).mpr hadj.symm)
    exact (Finset.eq_of_subset_of_card_le this
      (by simp [SimpleGraph.card_neighborFinset_eq_degree, hv])).symm
  have hlt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_pair huv, Finset.card_univ]; omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rcases hconn u w with ⟨p⟩
  have hstep : ∀ {a b : V}, a ∈ ({u, v} : Finset V) → G.Adj a b → b ∈ ({u, v} : Finset V) := by
    intro a b ha hab
    rcases Finset.mem_insert.mp ha with (hau | hav)
    · rw [hau] at hab
      have hb : b ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u b).mpr hab
      rw [hnu] at hb
      simp [Finset.mem_singleton.mp hb]
    · rw [Finset.mem_singleton.mp hav] at hab
      have hb : b ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v b).mpr hab
      rw [hnv] at hb
      simp [Finset.mem_singleton.mp hb]
  have hwalk : ∀ {a b : V} (q : G.Walk a b), a ∈ ({u, v} : Finset V) → b ∈ ({u, v} : Finset V) := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y z hxy _ ih => exact fun hx => ih (hstep hx hxy)
  exact hw (hwalk p (by simp))

/-- **Exact Leaf-Count Extraction Theorem**: for every tree `T` on `n ≥ 3` vertices, the number of
spanning edge subsets with component-size partition `{n - 1, 1}` equals `leafCount T`. -/
theorem forestPartitionCount_leafCut_eq_leafCount {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    forestPartitionCount T ({Fintype.card V - 1, 1} : Multiset ℕ) = leafCount T := by
  classical
  unfold forestPartitionCount leafCount
  let leaves := Finset.univ.filter (fun v : V => T.degree v = 1)
  let cuts := {A ∈ T.edgeFinset.powerset |
    componentSizePartition A = ({Fintype.card V - 1, 1} : Multiset ℕ)}
  change cuts.card = leaves.card
  symm
  have huniq_nb : ∀ v ∈ leaves, ∃ u : V, T.neighborFinset v = {u} := by
    intro v hv
    have hdeg : (T.neighborFinset v).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact (Finset.mem_filter.mp hv).2
    exact Finset.card_eq_one.mp hdeg
  refine Finset.card_bij
    (fun v hv => T.edgeFinset.erase s(v, Classical.choose (huniq_nb v hv))) ?_ ?_ ?_
  · intro v hv
    let u := Classical.choose (huniq_nb v hv)
    have hnu : T.neighborFinset v = {u} := Classical.choose_spec (huniq_nb v hv)
    have hadj_vu : T.Adj v u :=
      (SimpleGraph.mem_neighborFinset T v u).mp (by rw [hnu]; simp)
    have he_mem : s(v, u) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj_vu
    let A := T.edgeFinset.erase s(v, u)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.erase_subset _ _), ?_⟩
    have hT_edges : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
    have hA_card : A.card = Fintype.card V - 2 := by
      rw [Finset.card_erase_of_mem he_mem]; omega
    have hpart_card : (componentSizePartition A).card = 2 := by
      have h := acyclic_edge_card_add_part_card (A := A) hT.isAcyclic
        (fun e (he : e ∈ A) => SimpleGraph.mem_edgeFinset.mp (Finset.mem_of_mem_erase he))
      omega
    let H := spanningEdgeSubgraph A
    let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
    let Cv := H.connectedComponentMk v
    have hCv_supp : Finset.univ.filter (fun x : V => H.connectedComponentMk x = Cv) = {v} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hx
        have hr : H.Reachable x v := ConnectedComponent.exact hx
        rcases hr.symm with ⟨p⟩
        cases p with
        | nil => rfl
        | @cons _ w _ hadjH _ =>
          rw [spanningEdgeSubgraph_adj] at hadjH
          have hmemT : s(v, w) ∈ T.edgeFinset := Finset.mem_of_mem_erase hadjH.1
          have hadjT : T.Adj v w := SimpleGraph.mem_edgeFinset.mp hmemT
          have hw_u : w = u := by
            have : w ∈ T.neighborFinset v := (SimpleGraph.mem_neighborFinset T v w).mpr hadjT
            rw [hnu] at this
            exact Finset.mem_singleton.mp this
          rw [hw_u] at hadjH
          exact False.elim ((Finset.notMem_erase s(v, u) T.edgeFinset) hadjH.1)
      · rintro rfl; rfl
    have hCv_card : Nat.card Cv.supp = 1 := by
      rw [card_supp_eq_card_filter, hCv_supp, Finset.card_singleton]
    have h1_mem : (1 : ℕ) ∈ componentSizePartition A := by
      unfold componentSizePartition
      exact Multiset.mem_map.mpr ⟨Cv, Finset.mem_univ_val Cv, hCv_card⟩
    rcases Multiset.exists_cons_of_mem h1_mem with ⟨rest, hrest⟩
    have hrest_card : rest.card = 1 := by
      have := congrArg Multiset.card hrest
      rw [hpart_card, Multiset.card_cons] at this
      omega
    rcases Multiset.card_eq_one.mp hrest_card with ⟨s, hs⟩
    have hsum := componentSizePartition_sum A
    rw [hrest, hs, Multiset.sum_cons, Multiset.sum_singleton] at hsum
    have hs_eq : s = Fintype.card V - 1 := by omega
    rw [hrest, hs, hs_eq]
    exact Multiset.pair_comm 1 (Fintype.card V - 1)
  · intro v₁ hv₁ v₂ hv₂ heq
    by_contra hne
    let u₁ := Classical.choose (huniq_nb v₁ hv₁)
    let u₂ := Classical.choose (huniq_nb v₂ hv₂)
    have hnu₁ : T.neighborFinset v₁ = {u₁} := Classical.choose_spec (huniq_nb v₁ hv₁)
    have hnu₂ : T.neighborFinset v₂ = {u₂} := Classical.choose_spec (huniq_nb v₂ hv₂)
    have hadj₁ : T.Adj v₁ u₁ := (SimpleGraph.mem_neighborFinset T v₁ u₁).mp (by rw [hnu₁]; simp)
    have he₁_mem : s(v₁, u₁) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj₁
    have he_eq : s(v₁, u₁) = s(v₂, u₂) := by
      by_contra hne_e
      have hmem : s(v₁, u₁) ∈ T.edgeFinset.erase s(v₂, u₂) :=
        Finset.mem_erase.mpr ⟨hne_e, he₁_mem⟩
      rw [← heq] at hmem
      exact (Finset.notMem_erase _ _) hmem
    rcases Sym2.eq_iff.mp he_eq with (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact hne h1
    · rw [h2] at hadj₁
      exact no_adjacent_leaves_of_connected_ge_three hT.connected hn hadj₁
        (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2
  · intro A hA
    rcases Finset.mem_filter.mp hA with ⟨hApow, hpart⟩
    have hAG : A ⊆ T.edgeFinset := Finset.mem_powerset.mp hApow
    have hT_edges : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
    have hA_card : A.card = T.edgeFinset.card - 1 := by
      have h := acyclic_edge_card_add_part_card hT.isAcyclic
        (fun e he => SimpleGraph.mem_edgeFinset.mp (hAG he))
      rw [hpart] at h
      simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton] at h
      omega
    have hsdiff_card : (T.edgeFinset \ A).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAG]; omega
    rcases Finset.card_eq_one.mp hsdiff_card with ⟨e₀, hsdiff⟩
    have hA_erase : A = T.edgeFinset.erase e₀ := by
      ext e
      simp only [Finset.mem_erase]
      constructor
      · intro he
        refine ⟨?_, hAG he⟩
        rintro rfl
        have : e ∈ T.edgeFinset \ A := by rw [hsdiff]; simp
        exact (Finset.mem_sdiff.mp this).2 he
      · rintro ⟨hne, heT⟩
        by_contra hnotA
        have : e ∈ T.edgeFinset \ A := Finset.mem_sdiff.mpr ⟨heT, hnotA⟩
        rw [hsdiff, Finset.mem_singleton] at this
        exact hne this
    let H := spanningEdgeSubgraph A
    let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
    have h1_mem : (1 : ℕ) ∈ componentSizePartition A := by rw [hpart]; simp
    unfold componentSizePartition at h1_mem
    rcases Multiset.mem_map.mp h1_mem with ⟨C, _, hC1⟩
    rw [card_supp_eq_card_filter] at hC1
    rcases Finset.card_eq_one.mp hC1 with ⟨v, hv_singleton⟩
    have hvC : H.connectedComponentMk v = C := by
      have : v ∈ Finset.univ.filter (fun x : V => H.connectedComponentMk x = C) := by
        rw [hv_singleton]; simp
      exact (Finset.mem_filter.mp this).2
    have hnb_sub : ∀ w ∈ T.neighborFinset v, s(v, w) = e₀ := by
      intro w hw
      have hadjT : T.Adj v w := (SimpleGraph.mem_neighborFinset T v w).mp hw
      by_contra hne_e₀
      have hmemA : s(v, w) ∈ A := by
        rw [hA_erase]
        exact Finset.mem_erase.mpr ⟨hne_e₀, SimpleGraph.mem_edgeFinset.mpr hadjT⟩
      have hadjH : H.Adj v w := (spanningEdgeSubgraph_adj A v w).mpr ⟨hmemA, T.ne_of_adj hadjT⟩
      have hwC : H.connectedComponentMk w = C :=
        (ConnectedComponent.sound hadjH.reachable).symm.trans hvC
      have hw_in : w ∈ ({v} : Finset V) := by
        rw [← hv_singleton]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwC⟩
      exact T.ne_of_adj hadjT (Finset.mem_singleton.mp hw_in).symm
    have hnb_nonempty : (T.neighborFinset v).Nonempty := by
      have hlt : ({v} : Finset V).card < (Finset.univ : Finset V).card := by
        rw [Finset.card_singleton, Finset.card_univ]; omega
      obtain ⟨z, _, hzv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      rcases hT.connected v z with ⟨p⟩
      cases p with
      | nil => exact False.elim (hzv (Finset.mem_singleton_self v))
      | @cons _ w _ hadj _ =>
        exact ⟨w, (SimpleGraph.mem_neighborFinset T v w).mpr hadj⟩
    rcases hnb_nonempty with ⟨u, hu⟩
    have hnu_eq : T.neighborFinset v = {u} := by
      ext w
      simp only [Finset.mem_singleton]
      refine ⟨fun hw => ?_, fun h => h ▸ hu⟩
      have h1 := (hnb_sub w hw).trans (hnb_sub u hu).symm
      rcases Sym2.eq_iff.mp h1 with (⟨_, hwu⟩ | ⟨hvu, _⟩)
      · exact hwu
      · exact False.elim (T.ne_of_adj ((SimpleGraph.mem_neighborFinset T v u).mp hu) hvu)
    have hv_leaf : v ∈ leaves := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnu_eq, Finset.card_singleton]
    refine ⟨v, hv_leaf, ?_⟩
    have hchoose : Classical.choose (huniq_nb v hv_leaf) = u := by
      have hspec := Classical.choose_spec (huniq_nb v hv_leaf)
      exact Finset.singleton_injective (hspec.symm.trans hnu_eq)
    rw [hchoose, hnb_sub u hu, hA_erase]

theorem leafCount_eq_of_chromaticPowerSum_eq_of_isTree {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {T : SimpleGraph W}
    (hT : T.IsTree) (hn : 3 ≤ Fintype.card W)
    (heq : chromaticPowerSum G = chromaticPowerSum T) :
    leafCount G = leafCount T := by
  rcases isTree_of_chromaticPowerSum_eq_isTree hT heq with ⟨hG, hv⟩
  have hnV : 3 ≤ Fintype.card V := hv.symm ▸ hn
  rw [← forestPartitionCount_leafCut_eq_leafCount hG hnV,
      ← forestPartitionCount_leafCut_eq_leafCount hT hn, hv]
  exact forestPartitionCount_eq_of_chromaticPowerSum_eq_of_isAcyclic
    hG.isAcyclic hT.isAcyclic hv heq _

/-- The `(d + 1)`-vertex star graph `K_{1, d}` on `Fin (d + 1)` with center `0`. -/
def starGraph (d : ℕ) : SimpleGraph (Fin (d + 1)) where
  Adj u v := (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact h2 h1⟩

theorem isTree_starGraph (d : ℕ) : (starGraph d).IsTree := by
  classical
  have hconn : (starGraph d).Connected := by
    refine ⟨fun u v => ?_⟩
    have h0 : ∀ x : Fin (d + 1), (starGraph d).Reachable 0 x := by
      intro x
      by_cases hx : x = 0
      · subst hx; exact Reachable.refl _
      · have hadj : (starGraph d).Adj 0 x := Or.inl ⟨rfl, Fin.val_ne_of_ne hx⟩
        exact hadj.reachable
    exact (h0 u).symm.trans (h0 v)
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hedge : (starGraph d).edgeFinset =
      (Finset.univ.erase (0 : Fin (d + 1))).image (fun i => s((0 : Fin (d + 1)), i)) := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
      and_true]
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet]
      constructor
      · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
        · have hu0 : u = 0 := Fin.ext hu
          subst hu0
          exact ⟨v, fun h => hv (congrArg Fin.val h), rfl⟩
        · have hv0 : v = 0 := Fin.ext hv
          subst hv0
          exact ⟨u, fun h => hu (congrArg Fin.val h), Sym2.eq_swap⟩
      · rintro ⟨i, hi0, heq⟩
        rcases Sym2.eq_iff.mp heq with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, Fin.val_ne_of_ne hi0⟩
        · exact Or.inr ⟨rfl, Fin.val_ne_of_ne hi0⟩
  have hcard_e : Nat.card (starGraph d).edgeSet = (starGraph d).edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
  rw [hcard_e, hedge, Finset.card_image_of_injective]
  · rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  · intro i j hij
    rcases Sym2.eq_iff.mp hij with (⟨_, h⟩ | ⟨h0i, h0j⟩)
    · exact h
    · exact h0j.trans h0i

lemma leafCount_starGraph {d : ℕ} (hd : 2 ≤ d) : leafCount (starGraph d) = d := by
  classical
  unfold leafCount
  have hfilt : (Finset.univ.filter (fun v : Fin (d + 1) => (starGraph d).degree v = 1)) =
      Finset.univ.erase (0 : Fin (d + 1)) := by
    ext v
    rw [Finset.mem_filter, Finset.mem_erase, ← SimpleGraph.card_neighborFinset_eq_degree]
    simp only [Finset.mem_univ, true_and, and_true]
    by_cases hv0 : v = 0
    · subst hv0
      have hnb0 : (starGraph d).neighborFinset 0 = Finset.univ.erase 0 := by
        ext x
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
        simp only [Finset.mem_univ, and_true]
        exact ⟨fun h => by
                 intro h0; subst h0
                 rcases h with (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx rfl,
               fun hx => Or.inl ⟨rfl, Fin.val_ne_of_ne hx⟩⟩
      rw [hnb0, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
      constructor
      · intro h; omega
      · intro h; exact False.elim (h rfl)
    · have hnbv : (starGraph d).neighborFinset v = {0} := by
        ext x
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · rintro (⟨hv, _⟩ | ⟨hx, _⟩)
          · exact False.elim (hv0 (Fin.ext hv))
          · exact Fin.ext hx
        · rintro rfl
          exact Or.inr ⟨rfl, Fin.val_ne_of_ne hv0⟩
      rw [hnbv, Finset.card_singleton]
      exact ⟨fun _ => hv0, fun _ => rfl⟩
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
  omega

/-- **Unconditional Global Reconstruction of Star Graphs**: every finite simple graph `G` with the
same chromatic symmetric function as `starGraph d` is isomorphic to `starGraph d`. -/
theorem starGraph_reconstructible_from_chromaticPowerSum {V : Type*} [Fintype V]
    (d : ℕ) (G : SimpleGraph V)
    (heq : chromaticPowerSum G = chromaticPowerSum (starGraph d)) :
    Nonempty (G ≃g starGraph d) := by
  classical
  rcases isTree_of_chromaticPowerSum_eq_isTree (isTree_starGraph d) heq with ⟨hG, hv⟩
  rw [Fintype.card_fin] at hv
  rcases d with (_ | _ | d')
  · -- d = 0: 1 vertex
    let e : V ≃ Fin 1 := Fintype.equivFinOfCardEq hv
    refine ⟨{ toEquiv := e, map_rel_iff' := fun {x y} => ?_ }⟩
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hxy : x = y := Subsingleton.elim x y
    subst hxy
    simp
  · -- d = 1: 2 vertices, 1 edge
    let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq hv
    refine ⟨{ toEquiv := e, map_rel_iff' := fun {x y} => ?_ }⟩
    by_cases hxy : x = y
    · subst hxy; simp
    · have hex : (starGraph 1).Adj (e x) (e y) := by
        have hne : (e x).val ≠ (e y).val := Fin.val_ne_of_ne (e.injective.ne hxy)
        have hlt_x : (e x).val < 2 := (e x).isLt
        have hlt_y : (e y).val < 2 := (e y).isLt
        unfold starGraph
        dsimp
        omega
      have hGxy : G.Adj x y := by
        rcases hG.connected x y with ⟨p⟩
        rcases p.toPath with ⟨q, hq⟩
        cases q with
        | nil => exact False.elim (hxy rfl)
        | @cons _ z _ hadj₁ rest =>
          cases rest with
          | nil => exact hadj₁
          | @cons _ w _ hadj₂ rest' =>
            have hnodup := hq.support_nodup
            have hlen : 3 ≤ (Walk.cons hadj₁ (Walk.cons hadj₂ rest')).support.length := by simp
            have hle := hnodup.length_le_card
            rw [hv] at hle
            omega
      exact ⟨fun _ => hGxy, fun _ => hex⟩
  · -- d' + 2 ≥ 2: `leafCount G = d' + 2`, so `Finset.univ \ leaves` is a singleton `{c}`
    have hd2 : 2 ≤ d' + 2 := by omega
    have hn3 : 3 ≤ Fintype.card (Fin (d' + 2 + 1)) := by rw [Fintype.card_fin]; omega
    have hleaves_card : leafCount G = d' + 2 := by
      rw [leafCount_eq_of_chromaticPowerSum_eq_of_isTree (isTree_starGraph (d' + 2)) hn3 heq,
          leafCount_starGraph hd2]
    let leaves := Finset.univ.filter (fun v : V => G.degree v = 1)
    have hl_eq : leaves.card = d' + 2 := hleaves_card
    have hsdiff : (Finset.univ \ leaves).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ]
      omega
    rcases Finset.card_eq_one.mp hsdiff with ⟨c, hc_eq⟩
    have hother_leaf : ∀ x : V, x ≠ c → x ∈ leaves := by
      intro x hxc
      by_contra hnot
      have : x ∈ Finset.univ \ leaves := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩
      rw [hc_eq, Finset.mem_singleton] at this
      exact hxc this
    have hadj_iff : ∀ x y : V, G.Adj x y ↔ (x = c ∧ y ≠ c) ∨ (y = c ∧ x ≠ c) := by
      intro x y
      constructor
      · intro hadj
        have hxy : x ≠ y := G.ne_of_adj hadj
        by_cases hxc : x = c
        · subst hxc; exact Or.inl ⟨rfl, hxy.symm⟩
        · by_cases hyc : y = c
          · subst hyc; exact Or.inr ⟨rfl, hxc⟩
          · exact False.elim (no_adjacent_leaves_of_connected_ge_three hG.connected (by omega) hadj
              (Finset.mem_filter.mp (hother_leaf x hxc)).2
              (Finset.mem_filter.mp (hother_leaf y hyc)).2)
      · have hconn_leaf : ∀ x : V, x ≠ c → G.Adj c x := by
          intro x hxc
          rcases hG.connected x c with ⟨p⟩
          cases p with
          | nil => exact False.elim (hxc rfl)
          | @cons _ z _ hadj₁ _ =>
            by_cases hzc : z = c
            · subst hzc; exact hadj₁.symm
            · exact False.elim (no_adjacent_leaves_of_connected_ge_three hG.connected (by omega) hadj₁
                (Finset.mem_filter.mp (hother_leaf x hxc)).2
                (Finset.mem_filter.mp (hother_leaf z hzc)).2)
        rintro (⟨rfl, hyc⟩ | ⟨rfl, hxc⟩)
        · exact hconn_leaf y hyc
        · exact (hconn_leaf x hxc).symm
    let eCompl : {x : V // x ≠ c} ≃ {i : Fin (d' + 2 + 1) // i ≠ 0} :=
      Fintype.equivFinOfCardEq
          (by simp [Fintype.card_subtype_compl, hv] : Fintype.card {x : V // x ≠ c} = d' + 2)
        |>.trans (Fintype.equivFinOfCardEq
          (by simp [Fintype.card_subtype_compl] :
            Fintype.card {i : Fin (d' + 2 + 1) // i ≠ 0} = d' + 2)).symm
    let e : V ≃ Fin (d' + 2 + 1) :=
      { toFun := fun x => if hx : x = c then 0 else (eCompl ⟨x, hx⟩).1
        invFun := fun i => if hi : i = 0 then c else (eCompl.symm ⟨i, hi⟩).1
        left_inv := fun x => by
          by_cases hx : x = c
          · subst hx; simp
          · simp only [hx, ↓reduceDIte]
            have hne0 : (eCompl ⟨x, hx⟩).1 ≠ 0 := (eCompl ⟨x, hx⟩).2
            simp [hne0]
        right_inv := fun i => by
          by_cases hi : i = 0
          · subst hi; simp
          · simp only [hi, ↓reduceDIte]
            have hnec : (eCompl.symm ⟨i, hi⟩).1 ≠ c := (eCompl.symm ⟨i, hi⟩).2
            simp [hnec] }
    have he0 : ∀ x : V, e x = 0 ↔ x = c := by
      intro x
      dsimp [e]
      by_cases hx : x = c
      · simp [hx]
      · simp [hx, (eCompl ⟨x, hx⟩).2]
    refine ⟨{ toEquiv := e, map_rel_iff' := fun {x y} => ?_ }⟩
    rw [hadj_iff]
    unfold starGraph
    dsimp
    simp only [Fin.val_eq_zero_iff, he0]

/-- The `(n + 1)`-vertex path graph `P_{n + 1}` on `Fin (n + 1)` with `n` edges connecting `i`
and `i + 1`. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin (n + 1)) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by omega⟩

theorem isTree_pathGraph (n : ℕ) : (pathGraph n).IsTree := by
  classical
  have hconn : (pathGraph n).Connected := by
    have h0 : ∀ k : ℕ, (hk : k < n + 1) → (pathGraph n).Reachable 0 ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact Reachable.refl 0
      | succ k ih =>
        intro hk
        have hadj : (pathGraph n).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := Or.inl rfl
        exact (ih (by omega)).trans hadj.reachable
    exact ⟨fun u v => (h0 u.val u.isLt).symm.trans (h0 v.val v.isLt)⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hedge : (pathGraph n).edgeFinset =
      (Finset.univ : Finset (Fin n)).image (fun i : Fin n => s(i.castSucc, i.succ)) := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image, Finset.mem_univ, true_and]
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet]
      constructor
      · rintro (huv | hvu)
        · refine ⟨⟨u.val, by omega⟩, ?_⟩
          have hu : (⟨u.val, by omega⟩ : Fin n).castSucc = u := Fin.ext rfl
          have hv : (⟨u.val, by omega⟩ : Fin n).succ = v := Fin.ext huv
          rw [hu, hv]
        · refine ⟨⟨v.val, by omega⟩, ?_⟩
          have hv : (⟨v.val, by omega⟩ : Fin n).castSucc = v := Fin.ext rfl
          have hu : (⟨v.val, by omega⟩ : Fin n).succ = u := Fin.ext hvu
          rw [hv, hu, Sym2.eq_swap]
      · rintro ⟨i, heq⟩
        rcases Sym2.eq_iff.mp heq with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr rfl
  have hcard_e : Nat.card (pathGraph n).edgeSet = (pathGraph n).edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
  rw [hcard_e, hedge, Finset.card_image_of_injective]
  · simp [Nat.card_eq_fintype_card]
  · intro i j hij
    rcases Sym2.eq_iff.mp hij with (⟨h1, _⟩ | ⟨h1, h2⟩)
    · exact Fin.castSucc_injective _ h1
    · have hi := congrArg Fin.val h1
      have hj := congrArg Fin.val h2
      simp only [Fin.val_castSucc, Fin.val_succ] at hi hj
      omega

lemma leafCount_pathGraph {n : ℕ} (hn : 2 ≤ n) : leafCount (pathGraph n) = 2 := by
  classical
  unfold leafCount
  let firstV : Fin (n + 1) := ⟨0, by omega⟩
  let lastV : Fin (n + 1) := ⟨n, by omega⟩
  have hne : firstV ≠ lastV := by
    intro h
    have := congrArg Fin.val h
    dsimp [firstV, lastV] at this
    omega
  have hfilt : (Finset.univ.filter (fun v : Fin (n + 1) => (pathGraph n).degree v = 1)) =
      {firstV, lastV} := by
    ext v
    rw [Finset.mem_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    by_cases hv0 : v = firstV
    · subst hv0
      have hnb : (pathGraph n).neighborFinset firstV = {⟨1, by omega⟩} := by
        ext x
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        change 0 + 1 = x.val ∨ x.val + 1 = 0 ↔ x = ⟨1, by omega⟩
        constructor
        · intro h; apply Fin.ext; change x.val = 1; omega
        · rintro rfl; left; rfl
      rw [hnb, Finset.card_singleton]
      simp
    · by_cases hvn : v = lastV
      · subst hvn
        have hnb : (pathGraph n).neighborFinset lastV = {⟨n - 1, by omega⟩} := by
          ext x
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          change n + 1 = x.val ∨ x.val + 1 = n ↔ x = ⟨n - 1, by omega⟩
          have hlt : x.val < n + 1 := x.isLt
          constructor
          · intro h; apply Fin.ext; change x.val = n - 1; omega
          · rintro rfl; right; change (n - 1) + 1 = n; omega
        rw [hnb, Finset.card_singleton]
        simp [hne.symm]
      · have hv_pos : 0 < v.val := by
          have : v.val ≠ 0 := fun h => hv0 (Fin.ext h)
          omega
        have hv_lt : v.val < n := by
          have : v.val ≠ n := fun h => hvn (Fin.ext h)
          have := v.isLt
          omega
        let prevV : Fin (n + 1) := ⟨v.val - 1, by omega⟩
        let nextV : Fin (n + 1) := ⟨v.val + 1, by omega⟩
        have hpn : prevV ≠ nextV := by
          intro h
          have := congrArg Fin.val h
          dsimp [prevV, nextV] at this
          omega
        have hsub : ({prevV, nextV} : Finset (Fin (n + 1))) ⊆ (pathGraph n).neighborFinset v := by
          intro x hx
          rw [SimpleGraph.mem_neighborFinset]
          rcases Finset.mem_insert.mp hx with (rfl | hx')
          · right; dsimp [prevV]; omega
          · rw [Finset.mem_singleton.mp hx']; left; rfl
        have hge2 : 2 ≤ ((pathGraph n).neighborFinset v).card := by
          calc 2 = ({prevV, nextV} : Finset (Fin (n + 1))).card := (Finset.card_pair hpn).symm
            _ ≤ ((pathGraph n).neighborFinset v).card := Finset.card_le_card hsub
        exact ⟨fun h => by omega, fun h => False.elim (h.elim hv0 hvn)⟩
  rw [hfilt, Finset.card_pair hne]

private lemma exists_two_neighbors_in_support_of_isPath {V : Type*} {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) {v : V}
    (hv : v ∈ p.support) (hva : v ≠ a) (hvb : v ≠ b) :
    ∃ x y : V, x ≠ y ∧ x ∈ p.support ∧ y ∈ p.support ∧ G.Adj v x ∧ G.Adj v y := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hv
    exact False.elim (hva hv)
  | @cons u c d hadj_uc q ih =>
    have hnodup := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnodup
    have hq_path : q.IsPath := hp.of_cons
    rw [Walk.support_cons, List.mem_cons] at hv
    rcases hv with (rfl | hvq)
    · exact False.elim (hva rfl)
    · by_cases hvc : v = c
      · subst hvc
        cases q with
        | nil => exact False.elim (hvb rfl)
        | @cons _ w _ hadj_cw r =>
          have hw_in : w ∈ (Walk.cons hadj_cw r).support := by
            rw [Walk.support_cons]
            exact List.mem_cons_of_mem _ (Walk.start_mem_support r)
          have huw : u ≠ w := fun h => hnodup.1 (h ▸ hw_in)
          refine ⟨u, w, huw, ?_, ?_, hadj_uc.symm, hadj_cw⟩
          · rw [Walk.support_cons]; exact List.mem_cons_self
          · rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hw_in
      · rcases ih hq_path hvq hvc hvb with ⟨x, y, hxy, hxq, hyq, hadjx, hadjy⟩
        refine ⟨x, y, hxy, ?_, ?_, hadjx, hadjy⟩
        · rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hxq
        · rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hyq

/-- **Unconditional Global Reconstruction of Path Graphs**: every finite simple graph `G` with the
same chromatic symmetric function as `pathGraph n` is isomorphic to `pathGraph n`. -/
theorem pathGraph_reconstructible_from_chromaticPowerSum {V : Type*} [Fintype V]
    (n : ℕ) (G : SimpleGraph V)
    (heq : chromaticPowerSum G = chromaticPowerSum (pathGraph n)) :
    Nonempty (G ≃g pathGraph n) := by
  classical
  rcases isTree_of_chromaticPowerSum_eq_isTree (isTree_pathGraph n) heq with ⟨hG, hv⟩
  rw [Fintype.card_fin] at hv
  rcases n with (_ | _ | n')
  · -- n = 0: 1 vertex
    let e : V ≃ Fin 1 := Fintype.equivFinOfCardEq hv
    refine ⟨{ toEquiv := e, map_rel_iff' := fun {x y} => ?_ }⟩
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hxy : x = y := Subsingleton.elim x y
    subst hxy
    simp
  · -- n = 1: 2 vertices, 1 edge, identical to `starGraph 1`
    let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq hv
    refine ⟨{ toEquiv := e, map_rel_iff' := fun {x y} => ?_ }⟩
    by_cases hxy : x = y
    · subst hxy; simp
    · have hex : (pathGraph 1).Adj (e x) (e y) := by
        have hne : (e x).val ≠ (e y).val := Fin.val_ne_of_ne (e.injective.ne hxy)
        have hlt_x : (e x).val < 2 := (e x).isLt
        have hlt_y : (e y).val < 2 := (e y).isLt
        unfold pathGraph
        dsimp
        omega
      have hGxy : G.Adj x y := by
        rcases hG.connected x y with ⟨p⟩
        rcases p.toPath with ⟨q, hq⟩
        cases q with
        | nil => exact False.elim (hxy rfl)
        | @cons _ z _ hadj₁ rest =>
          cases rest with
          | nil => exact hadj₁
          | @cons _ w _ hadj₂ rest' =>
            have hnodup := hq.support_nodup
            have hlen : 3 ≤ (Walk.cons hadj₁ (Walk.cons hadj₂ rest')).support.length := by simp
            have hle := hnodup.length_le_card
            rw [hv] at hle
            omega
      exact ⟨fun _ => hGxy, fun _ => hex⟩
  · -- n = n' + 2 ≥ 2: `leafCount G = 2`, and handshaking forces all non-leaves to have degree `2`
    let m := n' + 2
    have hm2 : 2 ≤ m := by omega
    have hn3 : 3 ≤ Fintype.card (Fin (m + 1)) := by rw [Fintype.card_fin]; omega
    have hleaves_card : leafCount G = 2 := by
      rw [leafCount_eq_of_chromaticPowerSum_eq_of_isTree (isTree_pathGraph m) hn3 heq,
          leafCount_pathGraph hm2]
    let leaves := Finset.univ.filter (fun v : V => G.degree v = 1)
    have hl_card : leaves.card = 2 := hleaves_card
    have hdeg_pos : ∀ v : V, 1 ≤ G.degree v := by
      intro v
      have hlt : ({v} : Finset V).card < (Finset.univ : Finset V).card := by
        rw [Finset.card_singleton, Finset.card_univ]; omega
      obtain ⟨w, _, hwv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      rcases hG.connected v w with ⟨p⟩
      cases p with
      | nil => exact False.elim (hwv (Finset.mem_singleton_self v))
      | @cons _ z _ hadj _ =>
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset G v z).mpr hadj⟩
    have hsum_deg : ∑ v : V, G.degree v = 2 * m := by
      have h1 := G.sum_degrees_eq_twice_card_edges
      have h2 : G.edgeFinset.card + 1 = Fintype.card V := hG.card_edgeFinset
      omega
    let nonleaves := Finset.univ \ leaves
    have hnonleaves_card : nonleaves.card = m - 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ]
      omega
    have hge2_nonleaf : ∀ v ∈ nonleaves, 2 ≤ G.degree v := by
      intro v hv_nl
      have hnot : G.degree v ≠ 1 := fun h1 =>
        (Finset.mem_sdiff.mp hv_nl).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩)
      have hpos := hdeg_pos v
      omega
    have hsplit_sum : (∑ v ∈ leaves, G.degree v) + (∑ v ∈ nonleaves, G.degree v) = 2 * m := by
      have hunion : leaves ∪ nonleaves = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hdisj : Disjoint leaves nonleaves := Finset.disjoint_sdiff
      rw [← Finset.sum_union hdisj, hunion]
      exact hsum_deg
    have hleaves_sum : ∑ v ∈ leaves, G.degree v = 2 := by
      have hc : ∑ v ∈ leaves, G.degree v = ∑ _v ∈ leaves, 1 :=
        Finset.sum_congr rfl (fun v hv_l => (Finset.mem_filter.mp hv_l).2)
      rw [hc, Finset.sum_const, hl_card, smul_eq_mul]
    have hnonleaves_sum : ∑ v ∈ nonleaves, G.degree v = ∑ _v ∈ nonleaves, 2 := by
      rw [Finset.sum_const, hnonleaves_card, smul_eq_mul]
      omega
    have hdeg_nonleaf : ∀ v ∈ nonleaves, G.degree v = 2 := by
      intro v hv_nl
      by_contra hne2
      have hgt2 : 2 < G.degree v := lt_of_le_of_ne (hge2_nonleaf v hv_nl) (Ne.symm hne2)
      have hlt_sum : (∑ _x ∈ nonleaves, 2) < ∑ x ∈ nonleaves, G.degree x :=
        Finset.sum_lt_sum (fun x hx => hge2_nonleaf x hx) ⟨v, hv_nl, hgt2⟩
      omega
    rcases Finset.card_eq_two.mp hl_card with ⟨a, b, hab, hleaves_eq⟩
    have ha_deg : G.degree a = 1 :=
      (Finset.mem_filter.mp (by rw [hleaves_eq]; simp : a ∈ leaves)).2
    have hb_deg : G.degree b = 1 :=
      (Finset.mem_filter.mp (by rw [hleaves_eq]; simp : b ∈ leaves)).2
    have hother_deg : ∀ v : V, v ≠ a → v ≠ b → G.degree v = 2 := by
      intro v hva hvb
      apply hdeg_nonleaf v
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩
      rw [hleaves_eq]
      simp [hva, hvb]
    -- Take the unique simple path `p` between the two leaves `a` and `b`
    rcases hG.connected a b with ⟨p₀⟩
    rcases p₀.toPath with ⟨p, hp⟩
    -- `p.support` is closed under `G.Adj`, hence contains every vertex of `G`
    have hclosed : ∀ v ∈ p.support, ∀ u : V, G.Adj v u → u ∈ p.support := by
      intro v hv_supp u hadj_vu
      by_cases hva : v = a
      · subst hva
        cases p with
        | nil => exact False.elim (hab rfl)
        | @cons _ w _ hadj_vw q =>
          have hsub : ({w} : Finset V) ⊆ G.neighborFinset v :=
            Finset.singleton_subset_iff.mpr ((SimpleGraph.mem_neighborFinset G v w).mpr hadj_vw)
          have hnb : G.neighborFinset v = {w} :=
            (Finset.eq_of_subset_of_card_le hsub
              (by simp [SimpleGraph.card_neighborFinset_eq_degree, ha_deg])).symm
          have huw : u = w := Finset.mem_singleton.mp
            (hnb ▸ (SimpleGraph.mem_neighborFinset G v u).mpr hadj_vu)
          rw [huw, Walk.support_cons]
          exact List.mem_cons_of_mem _ (Walk.start_mem_support q)
      · by_cases hvb : v = b
        · rw [hvb] at hadj_vu
          cases hprev : p.reverse with
          | nil => exact False.elim (hab rfl)
          | @cons _ w _ hadj_bw q =>
            have hsub : ({w} : Finset V) ⊆ G.neighborFinset b :=
              Finset.singleton_subset_iff.mpr ((SimpleGraph.mem_neighborFinset G b w).mpr hadj_bw)
            have hnb : G.neighborFinset b = {w} :=
              (Finset.eq_of_subset_of_card_le hsub
                (by simp [SimpleGraph.card_neighborFinset_eq_degree, hb_deg])).symm
            have huw : u = w := Finset.mem_singleton.mp
              (hnb ▸ (SimpleGraph.mem_neighborFinset G b u).mpr hadj_vu)
            have hw_rev : w ∈ p.support.reverse := by
              rw [← Walk.support_reverse, hprev, Walk.support_cons]
              exact List.mem_cons_of_mem _ (Walk.start_mem_support q)
            rw [huw]
            exact List.mem_reverse.mp hw_rev
        · rcases exists_two_neighbors_in_support_of_isPath p hp hv_supp hva hvb with
            ⟨x, y, hxy, hxs, hys, hadjx, hadjy⟩
          have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset v := by
            intro z hz
            rw [SimpleGraph.mem_neighborFinset]
            rcases Finset.mem_insert.mp hz with (rfl | hz')
            · exact hadjx
            · rw [Finset.mem_singleton.mp hz']; exact hadjy
          have hdeg2 : G.degree v = 2 := hother_deg v hva hvb
          have hnb : G.neighborFinset v = {x, y} :=
            (Finset.eq_of_subset_of_card_le hsub
              (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2, Finset.card_pair hxy])).symm
          have hu_xy : u ∈ ({x, y} : Finset V) :=
            hnb ▸ (SimpleGraph.mem_neighborFinset G v u).mpr hadj_vu
          rcases Finset.mem_insert.mp hu_xy with (rfl | hu_y)
          · exact hxs
          · rw [Finset.mem_singleton.mp hu_y]; exact hys
    have hall_supp : ∀ z : V, z ∈ p.support := by
      intro z
      rcases hG.connected a z with ⟨q⟩
      have hwalk : ∀ {x y : V} (r : G.Walk x y), x ∈ p.support → y ∈ p.support := by
        intro x y r
        induction r with
        | nil => exact id
        | @cons x w y hxw _ ih => exact fun hx => ih (hclosed x hx w hxw)
      exact hwalk q (Walk.start_mem_support p)
    have htoFinset : p.support.toFinset = Finset.univ := by
      ext z
      simp [hall_supp z]
    have hsupp_len : p.support.length = m + 1 := by
      rw [← List.toFinset_card_of_nodup hp.support_nodup, htoFinset, Finset.card_univ, hv]
    have hp_len : p.length = m := by
      have := p.length_support
      omega
    -- `i ↦ p.getVert i.val` is an isomorphism `pathGraph m ≃g G`
    let f : Fin (m + 1) → V := fun i => p.getVert i.val
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hi : i.val ≤ p.length := by omega
      have hj : j.val ≤ p.length := by omega
      dsimp only [f] at hij
      rw [p.getVert_eq_support_getElem hi, p.getVert_eq_support_getElem hj] at hij
      have hidx := (hp.support_nodup.getElem_inj_iff).mp hij
      exact Fin.ext hidx
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [Fintype.card_fin, hv]⟩
    let e : Fin (m + 1) ≃ V := Equiv.ofBijective f hf_bij
    have hadj_fwd : ∀ {i j : Fin (m + 1)}, (pathGraph m).Adj i j → G.Adj (e i) (e j) := by
      intro i j hij
      rcases hij with (hij1 | hji1)
      · have hlt : i.val < p.length := by omega
        have hstep : G.Adj (p.getVert i.val) (p.getVert (i.val + 1)) := p.adj_getVert_succ hlt
        change G.Adj (p.getVert i.val) (p.getVert j.val)
        rwa [hij1] at hstep
      · have hlt : j.val < p.length := by omega
        have hstep : G.Adj (p.getVert j.val) (p.getVert (j.val + 1)) := p.adj_getVert_succ hlt
        change G.Adj (p.getVert i.val) (p.getVert j.val)
        rw [← hji1]
        exact hstep.symm
    -- Image of `(pathGraph m).edgeFinset` under `Sym2.map e` has size `m = G.edgeFinset.card`
    have hedge_sub : (pathGraph m).edgeFinset.image (Sym2.map e) ⊆ G.edgeFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
      rw [SimpleGraph.mem_edgeFinset] at hw ⊢
      induction w using Sym2.ind with
      | _ i j => exact hadj_fwd hw
    have hedge_eq : (pathGraph m).edgeFinset.image (Sym2.map e) = G.edgeFinset := by
      apply Finset.eq_of_subset_of_card_le hedge_sub
      rw [Finset.card_image_of_injective _ (Sym2.map.injective e.injective)]
      have hpath_e : (pathGraph m).edgeFinset.card + 1 = Fintype.card (Fin (m + 1)) :=
        (isTree_pathGraph m).card_edgeFinset
      have hG_e : G.edgeFinset.card + 1 = Fintype.card V := hG.card_edgeFinset
      rw [Fintype.card_fin] at hpath_e
      omega
    let φ : pathGraph m ≃g G :=
      { toEquiv := e
        map_rel_iff' := fun {i j} => by
          refine ⟨fun h => ?_, hadj_fwd⟩
          have hmem : Sym2.map e s(i, j) ∈ G.edgeFinset :=
            SimpleGraph.mem_edgeFinset.mpr h
          rw [← hedge_eq, Finset.mem_image] at hmem
          rcases hmem with ⟨w, hw, hw_eq⟩
          have hwij : w = s(i, j) := Sym2.map.injective e.injective hw_eq
          subst hwij
          exact SimpleGraph.mem_edgeFinset.mp hw }
    exact ⟨φ.symm⟩

end LeavesStarsAndPaths

end TruthMines.StanleyTreeChromaticFrontiers
