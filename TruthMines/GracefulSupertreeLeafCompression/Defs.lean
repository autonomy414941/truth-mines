import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Fintype.Card

/-!
# Graceful Labelings, Alpha-Labelings, Range-Relaxed Span, and Graceful Supertree Embeddings

For a finite graph `G` with `M` edges, a **graceful labeling** (Rosa 1967, *β-valuation*; Golomb
1972) is a bijection `f : V → Fin (M + 1)` such that the induced absolute edge differences
`|f(u) - f(v)|` over `e ∈ E(G)` are pairwise distinct (equivalently, surject onto `{1, ..., M}`).
The **Ringel–Kotzig Graceful Tree Conjecture** (1963) asserts that every finite tree with `m`
edges admits a graceful labeling.

Two quantitative relaxations interpolate toward the conjecture for arbitrary `m`-edge trees `T`:
* **Range-relaxed graceful span** (`grac(T)`, Van Bussel 2002; Pereira–Singh–Arumugam 2015):
  the least `M` for which `T` admits an injective vertex labeling `f : V → {0, ..., M}` with
  pairwise distinct edge differences.
* **Graceful supertree size** (`s(T)`, Acharya 1982; Sethuraman–Ragukumar–Slater 2016/2017;
  Okechukwu `arXiv:2611.01340v1`, October 2026): the minimum number of edges `M` of a graceful
  tree `H` containing `T` as a subtree.

This module establishes the foundational definitions and structural reductions:
* Equivalence of edge-difference injectivity and `{1, ..., M}` surjectivity on `M`-edge graphs.
* The universal sandwich `m ≤ grac(T) ≤ s(T)` (`edgeCard_le_of_isRangeRelaxedGraceful` and
  `exists_rangeRelaxedGraceful_of_gracefulSupertree`, Okechukwu eq. (15)).
* Exact equivalence between the Graceful Tree Conjecture for `T` and `s(T) = m`
  (`hasGracefulSupertreeOfSize_iff_graceful_of_isTree`).
-/

set_option autoImplicit false

namespace TruthMines.GracefulSupertreeLeafCompression

/-- Induced absolute edge difference `|f(u) - f(v)|` on an unordered pair `e : Sym2 V`. -/
def edgeLabelDiff {V : Type*} (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => Nat.dist (f u) (f v), fun u v => Nat.dist_comm (f u) (f v)⟩

@[simp]
theorem edgeLabelDiff_mk {V : Type*} (f : V → ℕ) (u v : V) :
    edgeLabelDiff f s(u, v) = Nat.dist (f u) (f v) :=
  rfl

/-- A **range-relaxed graceful labeling** of `G` with span `M` (Van Bussel 2002): an injective
map `f : V → ℕ` taking values in `{0, ..., M}` whose induced edge differences are pairwise
distinct across `G.edgeSet`. -/
def IsRangeRelaxedGraceful {V : Type*} (G : SimpleGraph V) (M : ℕ) (f : V → ℕ) : Prop :=
  Function.Injective f ∧
    (∀ v : V, f v ≤ M) ∧
    Set.InjOn (edgeLabelDiff f) G.edgeSet

/-- A **graceful labeling** of a graph `G` with `M` edges: a bijection `f : V → Fin (M + 1)`
whose edge differences are pairwise distinct on `G.edgeSet` (and, when `|E(G)| = M`, exhaust
`{1, ..., M}`). -/
def IsGracefulLabeling {V : Type*} (G : SimpleGraph V) (M : ℕ) (f : V → Fin (M + 1)) : Prop :=
  Function.Bijective f ∧
    Set.InjOn (edgeLabelDiff (fun v => (f v).val)) G.edgeSet

/-- Rosa's **α-labeling** (bipartite-separated graceful labeling with threshold `a`): a graceful
labeling `f : V → Fin (M + 1)` such that every edge joins `{0, ..., a}` to `{a + 1, ..., M}`. -/
def IsAlphaGracefulLabeling {V : Type*} (G : SimpleGraph V) (M a : ℕ)
    (f : V → Fin (M + 1)) : Prop :=
  IsGracefulLabeling G M f ∧
    ∀ ⦃u v : V⦄, G.Adj u v →
      ((f u).val ≤ a ∧ a < (f v).val) ∨ ((f v).val ≤ a ∧ a < (f u).val)

/-- `T` embeds as a subtree of a graceful tree of `M` edges (`s(T) ≤ M`), where the construction is
free to choose the host vertex labels. -/
def HasGracefulSupertreeOfSize {V : Type*} (T : SimpleGraph V) (M : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W)
    (_ : DecidableRel H.Adj),
    H.IsTree ∧
      Fintype.card W = M + 1 ∧
      (∃ ι : V → W, Function.Injective ι ∧ ∀ ⦃u v : V⦄, T.Adj u v → H.Adj (ι u) (ι v)) ∧
      ∃ F : W → Fin (M + 1), IsGracefulLabeling H M F

/-- `T` equipped with a prescribed vertex labeling `f : V → ℕ` admits an in-span graceful supertree
completion of `M` edges whose host labeling agrees with `f` on every original vertex of `T`
(Okechukwu `arXiv:2611.01340v1`, §5, p. 9). -/
def HasPrescribedGracefulSupertreeOfSize {V : Type*} (T : SimpleGraph V) (M : ℕ)
    (f : V → ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W)
    (_ : DecidableRel H.Adj),
    H.IsTree ∧
      Fintype.card W = M + 1 ∧
      ∃ (ι : V → W) (F : W → Fin (M + 1)),
        Function.Injective ι ∧
        (∀ ⦃u v : V⦄, T.Adj u v → H.Adj (ι u) (ι v)) ∧
        IsGracefulLabeling H M F ∧
        ∀ v : V, (F (ι v)).val = f v

theorem hasGracefulSupertreeOfSize_of_prescribed {V : Type*} {T : SimpleGraph V} {M : ℕ}
    {f : V → ℕ} (h : HasPrescribedGracefulSupertreeOfSize T M f) :
    HasGracefulSupertreeOfSize T M := by
  rcases h with ⟨W, hFW, hDW, H, hDH, htree, hcard, ι, F, hι_inj, hι_adj, hF, _⟩
  exact ⟨W, hFW, hDW, H, hDH, htree, hcard, ⟨ι, hι_inj, hι_adj⟩, F, hF⟩

/-- `D` is the graph diameter of `G` (`max_{u, v} dist_G(u, v) = D`). -/
def IsGraphDiameter {V : Type*} (G : SimpleGraph V) (D : ℕ) : Prop :=
  (∃ u v : V, G.dist u v = D) ∧ ∀ u v : V, G.dist u v ≤ D

/-- A **caterpillar** is a tree containing a central path `spine` such that every vertex lies at
distance at most `1` from `spine`. -/
def IsCaterpillarGraph {V : Type*} (T : SimpleGraph V) : Prop :=
  T.IsTree ∧
    ∃ (k : ℕ) (spine : Fin (k + 1) → V),
      Function.Injective spine ∧
      (∀ i : Fin k, T.Adj (spine i.castSucc) (spine i.succ)) ∧
      ∀ v : V, ∃ i : Fin (k + 1), T.dist v (spine i) ≤ 1

/-- A **lobster** is a tree containing a central path `spine` such that every vertex lies at
distance at most `2` from `spine`. -/
def IsLobsterGraph {V : Type*} (T : SimpleGraph V) : Prop :=
  T.IsTree ∧
    ∃ (k : ℕ) (spine : Fin (k + 1) → V),
      Function.Injective spine ∧
      (∀ i : Fin k, T.Adj (spine i.castSucc) (spine i.succ)) ∧
      ∀ v : V, ∃ i : Fin (k + 1), T.dist v (spine i) ≤ 2

theorem isGracefulLabeling_of_alpha {V : Type*} {G : SimpleGraph V} {M a : ℕ}
    {f : V → Fin (M + 1)} (h : IsAlphaGracefulLabeling G M a f) :
    IsGracefulLabeling G M f :=
  h.1

theorem isRangeRelaxedGraceful_of_isGracefulLabeling {V : Type*} {G : SimpleGraph V} {M : ℕ}
    {f : V → Fin (M + 1)} (hf : IsGracefulLabeling G M f) :
    IsRangeRelaxedGraceful G M (fun v => (f v).val) := by
  refine ⟨fun u v huv => hf.1.1 (Fin.ext huv), fun v => Nat.le_of_lt_succ (f v).isLt, hf.2⟩

theorem edgeLabelDiff_pos_and_le_of_isRangeRelaxedGraceful {V : Type*} {G : SimpleGraph V}
    {M : ℕ} {f : V → ℕ} (hf : IsRangeRelaxedGraceful G M f) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    1 ≤ edgeLabelDiff f e ∧ edgeLabelDiff f e ≤ M := by
  rcases e with ⟨u, v⟩
  have hadj : G.Adj u v := he
  have hne : u ≠ v := hadj.ne
  have hfne : f u ≠ f v := fun h => hne (hf.1 h)
  have hu : f u ≤ M := hf.2.1 u
  have hv : f v ≤ M := hf.2.1 v
  simp only [edgeLabelDiff_mk, Nat.dist]
  omega

/-- Every graph admitting a range-relaxed graceful labeling of span `M` has at most `M` edges
(`m ≤ grac(G)`). -/
theorem edgeCard_le_of_isRangeRelaxedGraceful {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : ℕ} {f : V → ℕ}
    (hf : IsRangeRelaxedGraceful G M f) :
    G.edgeFinset.card ≤ M := by
  have hmaps : ∀ e ∈ G.edgeFinset, edgeLabelDiff f e ∈ Finset.Icc 1 M := by
    intro e he
    have he' : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
    have hb := edgeLabelDiff_pos_and_le_of_isRangeRelaxedGraceful hf he'
    exact Finset.mem_Icc.mpr hb
  have hinj : ∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset,
      edgeLabelDiff f e₁ = edgeLabelDiff f e₂ → e₁ = e₂ := by
    intro e₁ h₁ e₂ h₂ hEq
    exact hf.2.2 (SimpleGraph.mem_edgeFinset.mp h₁) (SimpleGraph.mem_edgeFinset.mp h₂) hEq
  have hcard := Finset.card_le_card_of_injOn (edgeLabelDiff f) hmaps hinj
  simpa [Nat.card_Icc] using hcard

/-- When `G` has `M` edges, a graceful labeling's edge differences exhaust `{1, ..., M}`
surjectively. -/
theorem mem_image_edgeLabelDiff_of_isGracefulLabeling {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : ℕ} {f : V → Fin (M + 1)}
    (hcard : G.edgeFinset.card = M) (hf : IsGracefulLabeling G M f)
    {d : ℕ} (hd1 : 1 ≤ d) (hdM : d ≤ M) :
    ∃ u v : V, G.Adj u v ∧ Nat.dist (f u).val (f v).val = d := by
  have hrr := isRangeRelaxedGraceful_of_isGracefulLabeling hf
  have hsub : G.edgeFinset.image (edgeLabelDiff (fun v => (f v).val)) ⊆ Finset.Icc 1 M := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
    exact Finset.mem_Icc.mpr
      (edgeLabelDiff_pos_and_le_of_isRangeRelaxedGraceful hrr (SimpleGraph.mem_edgeFinset.mp he))
  have hinj : Set.InjOn (edgeLabelDiff (fun v => (f v).val)) (G.edgeFinset : Set (Sym2 V)) := by
    intro e₁ h₁ e₂ h₂ hEq
    exact hf.2 (SimpleGraph.mem_edgeFinset.mp h₁) (SimpleGraph.mem_edgeFinset.mp h₂) hEq
  have himg_card :
      (G.edgeFinset.image (edgeLabelDiff (fun v => (f v).val))).card = (Finset.Icc 1 M).card := by
    rw [Finset.card_image_of_injOn hinj, hcard, Nat.card_Icc]
    omega
  have heq : G.edgeFinset.image (edgeLabelDiff (fun v => (f v).val)) = Finset.Icc 1 M :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq himg_card.symm)
  have hmem : d ∈ G.edgeFinset.image (edgeLabelDiff (fun v => (f v).val)) := by
    rw [heq]
    exact Finset.mem_Icc.mpr ⟨hd1, hdM⟩
  rcases Finset.mem_image.mp hmem with ⟨e, he, hde⟩
  rcases e with ⟨u, v⟩
  exact ⟨u, v, SimpleGraph.mem_edgeFinset.mp he, hde⟩

/-- Restricting a graceful supertree labeling of size `M` yields a range-relaxed graceful labeling
of span `M` (`grac(T) ≤ s(T)`, Okechukwu `arXiv:2611.01340v1`, eq. (15)). -/
theorem exists_rangeRelaxedGraceful_of_gracefulSupertree {V : Type*} {T : SimpleGraph V} {M : ℕ}
    (h : HasGracefulSupertreeOfSize T M) :
    ∃ f : V → ℕ, IsRangeRelaxedGraceful T M f := by
  rcases h with ⟨W, hFW, hDW, H, hDH, _, _, ⟨ι, hι_inj, hι_adj⟩, F, hF⟩
  refine ⟨fun v => (F (ι v)).val, ?_, ?_, ?_⟩
  · intro u v huv
    exact hι_inj (hF.1.1 (Fin.ext huv))
  · intro v
    exact Nat.le_of_lt_succ (F (ι v)).isLt
  · intro e₁ h₁ e₂ h₂ hEq
    rcases e₁ with ⟨u₁, v₁⟩
    rcases e₂ with ⟨u₂, v₂⟩
    have he₁ : s(ι u₁, ι v₁) ∈ H.edgeSet := hι_adj h₁
    have he₂ : s(ι u₂, ι v₂) ∈ H.edgeSet := hι_adj h₂
    have hEq' : edgeLabelDiff (fun w => (F w).val) s(ι u₁, ι v₁) =
        edgeLabelDiff (fun w => (F w).val) s(ι u₂, ι v₂) := hEq
    have hsym := hF.2 he₁ he₂ hEq'
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨hι_inj h1, hι_inj h2⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨hι_inj h1, hι_inj h2⟩)

/-- **Equivalence of the Graceful Tree Conjecture with `s(T) = m`**:
For a tree `T` on `m + 1` vertices (hence `m` edges), `T` embeds into a graceful supertree of
`m` edges if and only if `T` itself admits a graceful labeling. -/
theorem hasGracefulSupertreeOfSize_iff_graceful_of_isTree
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {m : ℕ} (hcardV : Fintype.card V = m + 1) :
    HasGracefulSupertreeOfSize T m ↔ ∃ f : V → Fin (m + 1), IsGracefulLabeling T m f := by
  constructor
  · rintro ⟨W, hFW, hDW, H, hDH, _, hcardW, ⟨ι, hι_inj, hι_adj⟩, F, hF⟩
    refine ⟨fun v => F (ι v), ?_, ?_⟩
    · have hι_bij : Function.Bijective ι := by
        rw [Fintype.bijective_iff_injective_and_card]
        exact ⟨hι_inj, hcardV.trans hcardW.symm⟩
      exact hF.1.comp hι_bij
    · intro e₁ h₁ e₂ h₂ hEq
      rcases e₁ with ⟨u₁, v₁⟩
      rcases e₂ with ⟨u₂, v₂⟩
      have he₁ : s(ι u₁, ι v₁) ∈ H.edgeSet := hι_adj h₁
      have he₂ : s(ι u₂, ι v₂) ∈ H.edgeSet := hι_adj h₂
      have hEq' : edgeLabelDiff (fun w => (F w).val) s(ι u₁, ι v₁) =
          edgeLabelDiff (fun w => (F w).val) s(ι u₂, ι v₂) := hEq
      have hsym := hF.2 he₁ he₂ hEq'
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨hι_inj h1, hι_inj h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨hι_inj h1, hι_inj h2⟩)
  · rintro ⟨f, hf⟩
    let eV : V ≃ Fin (m + 1) := Equiv.ofBijective f hf.1
    let H : SimpleGraph (Fin (m + 1)) := SimpleGraph.comap eV.symm T
    have hIso : T ≃g H :=
      { toEquiv := eV
        map_rel_iff' := by
          intro u v
          change T.Adj (eV.symm (eV u)) (eV.symm (eV v)) ↔ T.Adj u v
          simp }
    have hH_tree : H.IsTree := (SimpleGraph.Iso.isTree_iff hIso).mp hT
    classical
    refine ⟨Fin (m + 1), inferInstance, inferInstance, H, inferInstance,
      hH_tree, Fintype.card_fin (m + 1),
      ⟨eV, eV.injective, fun {_ _} h => by simpa [H] using h⟩,
      id, Function.bijective_id, ?_⟩
    intro e₁ h₁ e₂ h₂ hEq
    rcases e₁ with ⟨x₁, y₁⟩
    rcases e₂ with ⟨x₂, y₂⟩
    have ht₁ : s(eV.symm x₁, eV.symm y₁) ∈ T.edgeSet := h₁
    have ht₂ : s(eV.symm x₂, eV.symm y₂) ∈ T.edgeSet := h₂
    have hf_symm : ∀ z : Fin (m + 1), f (eV.symm z) = z := eV.apply_symm_apply
    have hEqT : edgeLabelDiff (fun v => (f v).val) s(eV.symm x₁, eV.symm y₁) =
        edgeLabelDiff (fun v => (f v).val) s(eV.symm x₂, eV.symm y₂) := by
      simpa [edgeLabelDiff_mk, hf_symm] using hEq
    have hsym := hf.2 ht₁ ht₂ hEqT
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨eV.symm.injective h1, eV.symm.injective h2⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨eV.symm.injective h1, eV.symm.injective h2⟩)

end TruthMines.GracefulSupertreeLeafCompression
