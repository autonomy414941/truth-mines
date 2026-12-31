/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.Linarith

/-!
# Closed Graph Theorems, Finite Products, and Berge's Maximum Theorem for Correspondences

This module develops the topological theory of correspondences `Φ : X → Set Y` directly on top of
Mathlib's `UpperHemicontinuousOn` and `LowerHemicontinuousOn` predicates:

1. **Closed Graph Theorems** (Aliprantis & Border, *Infinite Dimensional Analysis*, 3rd ed.,
   Theorems 17.10, 17.11, and 17.25):
   - `isClosed_graph_of_upperHemicontinuousOn` and
     `isClosed_graph_of_upperHemicontinuousOn_compact`: An upper hemicontinuous correspondence with
     closed values into a regular space (or compact values into a Hausdorff space) on a closed set
     has closed graph.
   - `upperHemicontinuousOn_inter_isClosed_graph`: Intersecting a compact-valued upper
     hemicontinuous correspondence with a closed-graph relation yields an upper hemicontinuous
     correspondence.
   - `upperHemicontinuousOn_of_isClosed_graph_subtype` and `upperHemicontinuousOn_of_isClosed_graph`:
     Conversely, a correspondence with closed graph taking values in a fixed compact set is upper
     hemicontinuous.
2. **Continuous Post-Composition and Finite Products** (Aliprantis & Border Theorem 17.28):
   - `upperHemicontinuousOn_image`: Post-composition with a continuous map preserves upper
     hemicontinuity.
   - `upperHemicontinuousOn_prod`, `generalized_tube_lemma_pi`, and `upperHemicontinuousOn_pi`:
     Finite Cartesian products of compact-valued upper hemicontinuous correspondences are upper
     hemicontinuous.
3. **Berge's Maximum Theorem** (`berge_maximum_theorem`; C. Berge, *Espaces Topologiques*, 1959,
   Ch. VI, §3; Aliprantis & Border Theorem 17.31; K. C. Border, *Fixed Point Theorems with
   Applications to Economics and Game Theory*, Ch. 12):
   - If `u : X × Y → ℝ` is continuous on `S ×ˢ Set.univ` and `Φ : X → Set Y` is both upper and
     lower hemicontinuous on `S` with nonempty compact values, then the optimal value function
     `optimalValue u Φ` is continuous on `S` and the argmax correspondence `argmaxCorrespondence u Φ`
     is upper hemicontinuous on `S` with nonempty compact values.

## References

* C. Berge, *Espaces Topologiques: Fonctions Multivoques*, Dunod, Paris (1959), Chapter VI, §3.
* C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis: A Hitchhiker's Guide*,
  3rd ed., Springer (2006), Chapter 17 (Theorems 17.10, 17.11, 17.25, 17.28, 17.31).
* K. C. Border, *Fixed Point Theorems with Applications to Economics and Game Theory*,
  Cambridge University Press (1985), Chapter 12.
-/

@[expose] public section

set_option autoImplicit false

open scoped Topology
open Filter Set

namespace TruthMines.Core.GameTheory.NashEquilibrium

section ClosedGraph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Closed Graph Theorem (regular codomain, Aliprantis & Border Theorem 17.10):**
If `S` is closed in `X`, `Y` is a regular space, and `F : X → Set Y` is upper hemicontinuous on `S`
with closed values on `S`, then the graph `{(x, y) | x ∈ S ∧ y ∈ F x}` is closed in `X × Y`. -/
theorem isClosed_graph_of_upperHemicontinuousOn [RegularSpace Y]
    {S : Set X} (hS : IsClosed S) {F : X → Set Y}
    (hF_uhc : UpperHemicontinuousOn F S) (hF_closed : ∀ x ∈ S, IsClosed (F x)) :
    IsClosed {p : X × Y | p.1 ∈ S ∧ p.2 ∈ F p.1} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨x, y⟩ hxy
  simp only [mem_compl_iff, mem_ofPred_eq, not_and] at hxy
  by_cases hx : x ∈ S
  · have hy : y ∉ F x := hxy hx
    obtain ⟨U, hU_nhds, V, hV_nhds, hUV⟩ :=
      Filter.disjoint_iff.mp (RegularSpace.regular (hF_closed x hx) hy)
    obtain ⟨U', hU'_open, hFx_U', hU'_sub⟩ := mem_nhdsSet_iff_exists.mp hU_nhds
    obtain ⟨V', hV'_sub, hV'_open, hy_V'⟩ := mem_nhds_iff.mp hV_nhds
    have h_ev : ∀ᶠ x' in 𝓝[S] x, F x' ⊆ U' :=
      UpperHemicontinuousOn.forall_isOpen hF_uhc x hx U' hU'_open hFx_U'
    rw [eventually_nhdsWithin_iff, eventually_nhds_iff] at h_ev
    obtain ⟨W, hW_prop, hW_open, hx_W⟩ := h_ev
    refine ⟨W ×ˢ V', ?_, hW_open.prod hV'_open, ⟨hx_W, hy_V'⟩⟩
    rintro ⟨x', y'⟩ ⟨hx'W, hy'V'⟩ ⟨hx'S, hy'F⟩
    exact hUV.notMem_of_mem_left (hU'_sub (hW_prop x' hx'W hx'S hy'F)) (hV'_sub hy'V')
  · refine ⟨Sᶜ ×ˢ univ, ?_, hS.isOpen_compl.prod isOpen_univ, ⟨hx, trivial⟩⟩
    rintro ⟨x', y'⟩ ⟨hx'S, -⟩ ⟨hx'S', -⟩
    exact hx'S hx'S'

/-- **Closed Graph Theorem (Hausdorff codomain with compact values):**
If `S` is closed in `X`, `Y` is Hausdorff, and `F : X → Set Y` is upper hemicontinuous on `S`
with compact values on `S`, then the graph `{(x, y) | x ∈ S ∧ y ∈ F x}` is closed in `X × Y`. -/
theorem isClosed_graph_of_upperHemicontinuousOn_compact [T2Space Y]
    {S : Set X} (hS : IsClosed S) {F : X → Set Y}
    (hF_uhc : UpperHemicontinuousOn F S) (hF_comp : ∀ x ∈ S, IsCompact (F x)) :
    IsClosed {p : X × Y | p.1 ∈ S ∧ p.2 ∈ F p.1} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨x, y⟩ hxy
  simp only [mem_compl_iff, mem_ofPred_eq, not_and] at hxy
  by_cases hx : x ∈ S
  · have hy : y ∉ F x := hxy hx
    obtain ⟨U, V, hU_open, hV_open, hFx_U, hy_V, hUV⟩ :=
      SeparatedNhds.of_isCompact_isCompact (hF_comp x hx) isCompact_singleton
        (disjoint_singleton_right.mpr hy)
    have h_ev : ∀ᶠ x' in 𝓝[S] x, F x' ⊆ U :=
      UpperHemicontinuousOn.forall_isOpen hF_uhc x hx U hU_open hFx_U
    rw [eventually_nhdsWithin_iff, eventually_nhds_iff] at h_ev
    obtain ⟨W, hW_prop, hW_open, hx_W⟩ := h_ev
    refine ⟨W ×ˢ V, ?_, hW_open.prod hV_open, ⟨hx_W, singleton_subset_iff.mp hy_V⟩⟩
    rintro ⟨x', y'⟩ ⟨hx'W, hy'V⟩ ⟨hx'S, hy'F⟩
    exact hUV.notMem_of_mem_left (hW_prop x' hx'W hx'S hy'F) hy'V
  · refine ⟨Sᶜ ×ˢ univ, ?_, hS.isOpen_compl.prod isOpen_univ, ⟨hx, trivial⟩⟩
    rintro ⟨x', y'⟩ ⟨hx'S, -⟩ ⟨hx'S', -⟩
    exact hx'S hx'S'

/-- **Intersection with a Closed Graph (Aliprantis & Border Theorem 17.25):**
If `Φ : X → Set Y` is upper hemicontinuous on `S` with compact values and `P : X → Y → Prop` has
closed graph in `S × Y`, then the restricted correspondence `x ↦ {y ∈ Φ x | P x y}` is upper
hemicontinuous on `S`. -/
theorem upperHemicontinuousOn_inter_isClosed_graph
    {S : Set X} {Φ : X → Set Y} (hΦ_uhc : UpperHemicontinuousOn Φ S)
    (hΦ_comp : ∀ x ∈ S, IsCompact (Φ x))
    {P : X → Y → Prop} (hP_closed : IsClosed {p : S × Y | P p.1.1 p.2}) :
    UpperHemicontinuousOn (fun x => {y ∈ Φ x | P x y}) S := by
  rw [upperHemicontinuousOn_iff_forall_isOpen]
  intro x₀ hx₀ U hU_open hsub
  set C : Set Y := Φ x₀ \ U
  have hC_comp : IsCompact C := (hΦ_comp x₀ hx₀).diff hU_open
  have hC_sub : ({⟨x₀, hx₀⟩} : Set S) ×ˢ C ⊆ {p : S × Y | P p.1.1 p.2}ᶜ := by
    rintro ⟨⟨x, hx⟩, y⟩ ⟨hx_eq, hyΦ, hyU⟩ hP
    simp only [mem_singleton_iff, Subtype.mk.injEq] at hx_eq
    subst hx_eq
    exact hyU (hsub ⟨hyΦ, hP⟩)
  obtain ⟨O, V, hO_open, hV_open, hx₀O, hCV, hOV⟩ :=
    generalized_tube_lemma isCompact_singleton hC_comp hP_closed.isOpen_compl hC_sub
  rw [isOpen_induced_iff] at hO_open
  obtain ⟨W, hW_open, hW_eq⟩ := hO_open
  have hx₀W : x₀ ∈ W := by
    have : (⟨x₀, hx₀⟩ : S) ∈ Subtype.val ⁻¹' W := hW_eq.symm ▸ singleton_subset_iff.mp hx₀O
    exact this
  have hΦ_sub_UV : Φ x₀ ⊆ U ∪ V := fun y hy => by
    by_cases hyU : y ∈ U
    · exact Or.inl hyU
    · exact Or.inr (hCV ⟨hy, hyU⟩)
  have h_ev_Φ : ∀ᶠ x in 𝓝[S] x₀, Φ x ⊆ U ∪ V :=
    UpperHemicontinuousOn.forall_isOpen hΦ_uhc x₀ hx₀ (U ∪ V) (hU_open.union hV_open) hΦ_sub_UV
  have h_ev_W : ∀ᶠ x in 𝓝[S] x₀, x ∈ W :=
    nhdsWithin_le_nhds (hW_open.mem_nhds hx₀W)
  filter_upwards [h_ev_Φ, h_ev_W, self_mem_nhdsWithin] with x hxΦ hxW hxS y ⟨hyΦ, hyP⟩
  rcases hxΦ hyΦ with hyU | hyV
  · exact hyU
  · exfalso
    have hxO : (⟨x, hxS⟩ : S) ∈ O := hW_eq ▸ hxW
    have hnotP : ¬ P x y := hOV (show ((⟨x, hxS⟩ : S), y) ∈ O ×ˢ V from ⟨hxO, hyV⟩)
    exact hnotP hyP

/-- **Converse Closed Graph Theorem on `S × Y` (Aliprantis & Border Theorem 17.11):**
If `F : X → Set Y` maps every `x ∈ S` into a fixed compact set `K ⊆ Y` and its graph
`{(x, y) : S × Y | y ∈ F x}` is closed in `S × Y`, then `F` is upper hemicontinuous on `S`. -/
theorem upperHemicontinuousOn_of_isClosed_graph_subtype
    {S : Set X} {K : Set Y} (hK : IsCompact K) {F : X → Set Y}
    (hF_sub : ∀ x ∈ S, F x ⊆ K)
    (hF_closed : IsClosed {p : S × Y | p.2 ∈ F p.1.1}) :
    UpperHemicontinuousOn F S := by
  have hconst_uhc : UpperHemicontinuousOn (fun _ : X => K) S := by
    rw [upperHemicontinuousOn_iff_forall_isOpen]
    intro x _ U _ hKU
    exact Filter.Eventually.of_forall (fun _ => hKU)
  have h := upperHemicontinuousOn_inter_isClosed_graph hconst_uhc (fun _ _ => hK) hF_closed
  rw [upperHemicontinuousOn_iff_forall_isOpen] at h ⊢
  intro x hx U hU hFxU
  have hFx_sub : {y ∈ K | y ∈ F x} ⊆ U := fun y hy => hFxU hy.2
  filter_upwards [h x hx U hU hFx_sub, self_mem_nhdsWithin] with x' hx' hx'S y hy
  exact hx' ⟨hF_sub x' hx'S hy, hy⟩

/-- **Converse Closed Graph Theorem in `X × Y` (Aliprantis & Border Theorem 17.11):**
If `F : X → Set Y` maps every `x ∈ S` into a fixed compact set `K ⊆ Y` and its graph
`{(x, y) : X × Y | x ∈ S ∧ y ∈ F x}` is closed in `X × Y`, then `F` is upper hemicontinuous on
`S`. -/
theorem upperHemicontinuousOn_of_isClosed_graph
    {S : Set X} {K : Set Y} (hK : IsCompact K) {F : X → Set Y}
    (hF_sub : ∀ x ∈ S, F x ⊆ K)
    (hF_closed : IsClosed {p : X × Y | p.1 ∈ S ∧ p.2 ∈ F p.1}) :
    UpperHemicontinuousOn F S := by
  refine upperHemicontinuousOn_of_isClosed_graph_subtype hK hF_sub ?_
  have hcont : Continuous (Prod.map (Subtype.val : S → X) (id : Y → Y)) :=
    continuous_subtype_val.prodMap continuous_id
  convert hF_closed.preimage hcont using 1
  ext ⟨⟨x, hx⟩, y⟩
  simp

end ClosedGraph

section Operations

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Post-composing an upper hemicontinuous correspondence with a continuous map preserves upper
hemicontinuity. -/
theorem upperHemicontinuousOn_image {S : Set X} {F : X → Set Y}
    (hF : UpperHemicontinuousOn F S) {g : Y → Z} (hg : Continuous g) :
    UpperHemicontinuousOn (fun x => g '' F x) S := by
  rw [upperHemicontinuousOn_iff_forall_isOpen] at hF ⊢
  intro x hx U hU hsub
  have h_ev := hF x hx (g ⁻¹' U) (hU.preimage hg) (image_subset_iff.mp hsub)
  filter_upwards [h_ev] with x' hx'
  exact image_subset_iff.mpr hx'

/-- Binary Cartesian product of two compact-valued upper hemicontinuous correspondences is upper
hemicontinuous. -/
theorem upperHemicontinuousOn_prod {S : Set X} {F : X → Set Y} {G : X → Set Z}
    (hF_uhc : UpperHemicontinuousOn F S) (hG_uhc : UpperHemicontinuousOn G S)
    (hF_comp : ∀ x ∈ S, IsCompact (F x)) (hG_comp : ∀ x ∈ S, IsCompact (G x)) :
    UpperHemicontinuousOn (fun x => F x ×ˢ G x) S := by
  rw [upperHemicontinuousOn_iff_forall_isOpen]
  intro x hx W hW hsub
  obtain ⟨U, V, hU_open, hV_open, hFx_U, hGx_V, hUV_W⟩ :=
    generalized_tube_lemma (hF_comp x hx) (hG_comp x hx) hW hsub
  filter_upwards [UpperHemicontinuousOn.forall_isOpen hF_uhc x hx U hU_open hFx_U,
    UpperHemicontinuousOn.forall_isOpen hG_uhc x hx V hV_open hGx_V] with x' hx'F hx'G
  exact (prod_mono hx'F hx'G).trans hUV_W

/-- **Finite-Product Generalized Tube Lemma (Wallace's Theorem for Finite Products):**
If `K i ⊆ Y i` is compact for every `i` in a finite index type `ι` and `W` is an open set in
`∀ i, Y i` containing `Set.univ.pi K`, then there exist open sets `U i ⊇ K i` such that
`Set.univ.pi U ⊆ W`. -/
theorem generalized_tube_lemma_pi {ι : Type*} [Fintype ι]
    {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
    {K : ∀ i, Set (Y i)} (hK : ∀ i, IsCompact (K i))
    {W : Set (∀ i, Y i)} (hW : IsOpen W) (hsub : Set.univ.pi K ⊆ W) :
    ∃ U : ∀ i, Set (Y i), (∀ i, IsOpen (U i)) ∧ (∀ i, K i ⊆ U i) ∧ Set.univ.pi U ⊆ W := by
  classical
  by_cases hne : ∀ i, (K i).Nonempty
  · choose x₀ hx₀ using hne
    suffices h : ∀ (s : Finset ι) (W : Set (∀ i, Y i)), IsOpen W →
        (∀ x y : ∀ i, Y i, (∀ i ∈ s, x i = y i) → (x ∈ W ↔ y ∈ W)) →
        (∀ x : ∀ i, Y i, (∀ i ∈ s, x i ∈ K i) → x ∈ W) →
        ∃ U : ∀ i, Set (Y i), (∀ i, IsOpen (U i)) ∧ (∀ i ∈ s, K i ⊆ U i) ∧
          (∀ x : ∀ i, Y i, (∀ i ∈ s, x i ∈ U i) → x ∈ W) by
      obtain ⟨U, hU_open, hU_sub, hU_W⟩ := h Finset.univ W hW
        (fun x y hxy => by
          have : x = y := funext fun i => hxy i (Finset.mem_univ i)
          rw [this])
        (fun x hx => hsub fun i _ => hx i (Finset.mem_univ i))
      exact ⟨U, hU_open, fun i => hU_sub i (Finset.mem_univ i),
        fun x hx => hU_W x fun i _ => hx i trivial⟩
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro W _ _ hW_sub
      exact ⟨fun _ => Set.univ, fun _ => isOpen_univ, fun _ hi => (Finset.notMem_empty _ hi).elim,
        fun x _ => hW_sub x fun _ hi => (Finset.notMem_empty _ hi).elim⟩
    | @insert a s ha ih =>
      intro W hW_open hW_dep hW_sub
      let φ : Y a × (∀ i, Y i) → ∀ i, Y i := fun p => Function.update p.2 a p.1
      have hφ_cont : Continuous φ := by
        refine continuous_pi fun i => ?_
        by_cases hia : i = a
        · subst hia
          simpa [φ] using continuous_fst
        · simpa [φ, hia, Function.comp_def] using (continuous_apply i).comp continuous_snd
      let K_rest : Set (∀ i, Y i) := Set.univ.pi fun i => if i ∈ s then K i else {x₀ i}
      have hK_rest_comp : IsCompact K_rest := by
        refine isCompact_univ_pi fun i => ?_
        split_ifs
        · exact hK i
        · exact isCompact_singleton
      have h_prod_sub : K a ×ˢ K_rest ⊆ φ ⁻¹' W := by
        rintro ⟨y, x⟩ ⟨hy, hx⟩
        apply hW_sub
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | his
        · simpa [φ] using hy
        · have hia : i ≠ a := fun h => ha (h ▸ his)
          have hxi := hx i trivial
          simpa [φ, hia, his] using hxi
      obtain ⟨Ua, W', hUa_open, hW'_open, hKa_Ua, hKrest_W', hUaW'⟩ :=
        generalized_tube_lemma (hK a) hK_rest_comp (hW_open.preimage hφ_cont) h_prod_sub
      let proj : (∀ i, Y i) → ∀ i, Y i := fun x i => if i ∈ s then x i else x₀ i
      have hproj_cont : Continuous proj := by
        refine continuous_pi fun i => ?_
        dsimp only [proj]
        split_ifs
        · exact continuous_apply i
        · exact continuous_const
      let Ws : Set (∀ i, Y i) := proj ⁻¹' W'
      have hWs_open : IsOpen Ws := hW'_open.preimage hproj_cont
      have hWs_dep : ∀ x y : ∀ i, Y i, (∀ i ∈ s, x i = y i) → (x ∈ Ws ↔ y ∈ Ws) := by
        intro x y hxy
        have hproj_eq : proj x = proj y := by
          funext i
          simp only [proj]
          split_ifs with his
          · exact hxy i his
          · rfl
        simp only [Ws, mem_preimage, hproj_eq]
      have hWs_sub : ∀ x : ∀ i, Y i, (∀ i ∈ s, x i ∈ K i) → x ∈ Ws := by
        intro x hx
        apply hKrest_W'
        intro i _
        simp only [proj]
        split_ifs with his
        · exact hx i his
        · exact mem_singleton _
      obtain ⟨U, hU_open, hU_sub, hU_Ws⟩ := ih Ws hWs_open hWs_dep hWs_sub
      refine ⟨Function.update U a Ua, ?_, ?_, ?_⟩
      · intro i
        by_cases hia : i = a
        · subst hia
          simpa using hUa_open
        · simpa [hia] using hU_open i
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | his
        · simpa using hKa_Ua
        · have hia : i ≠ a := fun h => ha (h ▸ his)
          simpa [hia] using hU_sub i his
      · intro x hx
        have hxa : x a ∈ Ua := by
          simpa using hx a (Finset.mem_insert_self a s)
        have hxs : ∀ i ∈ s, x i ∈ U i := by
          intro i his
          have hia : i ≠ a := fun h => ha (h ▸ his)
          simpa [hia] using hx i (Finset.mem_insert_of_mem his)
        have hxWs : proj x ∈ W' := hU_Ws x hxs
        have hupd_W : φ (x a, proj x) ∈ W := hUaW' ⟨hxa, hxWs⟩
        refine (hW_dep (φ (x a, proj x)) x ?_).mp hupd_W
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | his
        · simp [φ]
        · have hia : i ≠ a := fun h => ha (h ▸ his)
          simp [φ, proj, hia, his]
  · push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    refine ⟨fun i => if i = i₀ then ∅ else Set.univ, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      split_ifs
      · exact isOpen_empty
      · exact isOpen_univ
    · intro i
      dsimp only
      split_ifs with h
      · subst h
        simp [hi₀]
      · exact subset_univ _
    · intro x hx
      have := hx i₀ trivial
      simp at this

/-- **Finite Product of Compact-Valued Upper Hemicontinuous Correspondences
(Aliprantis & Border Theorem 17.28):**
If `ι` is finite and each `F i : X → Set (Y i)` is upper hemicontinuous on `S` with compact values
on `S`, then the product correspondence `x ↦ Set.univ.pi (fun i => F i x)` is upper
hemicontinuous on `S`. -/
theorem upperHemicontinuousOn_pi {ι : Type*} [Fintype ι]
    {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
    {S : Set X} {F : ∀ i, X → Set (Y i)}
    (hF_uhc : ∀ i, UpperHemicontinuousOn (F i) S)
    (hF_comp : ∀ i, ∀ x ∈ S, IsCompact (F i x)) :
    UpperHemicontinuousOn (fun x => Set.univ.pi fun i => F i x) S := by
  rw [upperHemicontinuousOn_iff_forall_isOpen]
  intro x hx W hW hsub
  obtain ⟨U, hU_open, hU_sub, hU_W⟩ :=
    generalized_tube_lemma_pi (fun i => hF_comp i x hx) hW hsub
  have h_ev : ∀ i, ∀ᶠ x' in 𝓝[S] x, F i x' ⊆ U i :=
    fun i => UpperHemicontinuousOn.forall_isOpen (hF_uhc i) x hx (U i) (hU_open i) (hU_sub i)
  have h_all : ∀ᶠ x' in 𝓝[S] x, ∀ i, F i x' ⊆ U i :=
    Filter.eventually_all.mpr h_ev
  filter_upwards [h_all] with x' hx' y hy
  exact hU_W fun i _ => hx' i (hy i trivial)

end Operations

section BergeMaximumTheorem

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The optimal value function `V(x) = sup_{y ∈ Φ(x)} u(x, y)` of a parametric optimization
problem with payoff `u : X × Y → ℝ` and constraint correspondence `Φ : X → Set Y`.

This equals the genuine supremum whenever `Φ x` is nonempty and `u (x, ·)` is bounded above on
`Φ x` (for example, when `Φ x` is nonempty and compact and `u (x, ·)` is continuous); outside that
domain Lean's junk-value convention for `Real.sSup` applies. -/
noncomputable def optimalValue (u : X × Y → ℝ) (Φ : X → Set Y) (x : X) : ℝ :=
  sSup (u '' ({x} ×ˢ Φ x))

/-- The argmax (maximizer) correspondence
`M(x) = {y ∈ Φ(x) | IsMaxOn (fun y' => u (x, y')) (Φ x) y}` (Border, *Fixed Point Theorems with
Applications to Economics and Game Theory*, §12; Aliprantis & Border §17.5). Using `IsMaxOn`
ensures `argmaxCorrespondence u Φ x` contains only genuine maximizers even when `u (x, ·)` is
unbounded above on `Φ x`. -/
def argmaxCorrespondence (u : X × Y → ℝ) (Φ : X → Set Y) (x : X) : Set Y :=
  {y ∈ Φ x | IsMaxOn (fun y' => u (x, y')) (Φ x) y}

omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma argmaxCorrespondence_subset (u : X × Y → ℝ) (Φ : X → Set Y) (x : X) :
    argmaxCorrespondence u Φ x ⊆ Φ x :=
  fun _ hy => hy.1

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- Every maximizer `y ∈ argmaxCorrespondence u Φ x` attains `optimalValue u Φ x`. -/
lemma optimalValue_eq_of_mem_argmaxCorrespondence {u : X × Y → ℝ} {Φ : X → Set Y} {x : X} {y : Y}
    (hy : y ∈ argmaxCorrespondence u Φ x) :
    optimalValue u Φ x = u (x, y) := by
  have hne : (u '' ({x} ×ˢ Φ x)).Nonempty := ⟨u (x, y), ⟨(x, y), ⟨rfl, hy.1⟩, rfl⟩⟩
  have hbdd : BddAbove (u '' ({x} ×ˢ Φ x)) := by
    refine ⟨u (x, y), ?_⟩
    rintro _ ⟨⟨x', y'⟩, ⟨hx', hy'⟩, rfl⟩
    simp only [mem_singleton_iff] at hx'
    subst hx'
    exact hy.2 hy'
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro _ ⟨⟨x', y'⟩, ⟨hx', hy'⟩, rfl⟩
    simp only [mem_singleton_iff] at hx'
    subst hx'
    exact hy.2 hy'
  · exact le_csSup hbdd ⟨(x, y), ⟨rfl, hy.1⟩, rfl⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- Under boundedness above of `u (x, ·)` on `Φ x`, membership in `argmaxCorrespondence u Φ x`
coincides with attaining `optimalValue u Φ x`. -/
lemma mem_argmaxCorrespondence_iff_eq_optimalValue {u : X × Y → ℝ} {Φ : X → Set Y} {x : X} {y : Y}
    (hbdd : BddAbove ((fun y' => u (x, y')) '' Φ x)) :
    y ∈ argmaxCorrespondence u Φ x ↔ y ∈ Φ x ∧ u (x, y) = optimalValue u Φ x := by
  have himg : u '' ({x} ×ˢ Φ x) = (fun y' => u (x, y')) '' Φ x := by
    ext r
    simp
  constructor
  · intro hy
    exact ⟨hy.1, (optimalValue_eq_of_mem_argmaxCorrespondence hy).symm⟩
  · rintro ⟨hyΦ, heq⟩
    refine ⟨hyΦ, fun y' hy' => ?_⟩
    show u (x, y') ≤ u (x, y)
    rw [heq, optimalValue, himg]
    exact le_csSup hbdd ⟨y', hy', rfl⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- Set-level supremum characterization of `argmaxCorrespondence` when `u (x, ·)` is bounded above
on `Φ x`. -/
lemma argmaxCorrespondence_eq_of_bddAbove {u : X × Y → ℝ} {Φ : X → Set Y} {x : X}
    (hbdd : BddAbove ((fun y' => u (x, y')) '' Φ x)) :
    argmaxCorrespondence u Φ x = {y ∈ Φ x | u (x, y) = optimalValue u Φ x} := by
  ext y
  exact mem_argmaxCorrespondence_iff_eq_optimalValue hbdd

lemma le_optimalValue_of_continuousOn
    {S : Set X} {u : X × Y → ℝ} (hu : ContinuousOn u (S ×ˢ Set.univ))
    {Φ : X → Set Y} {x : X} (hx : x ∈ S) (hΦ_comp : IsCompact (Φ x))
    {y : Y} (hy : y ∈ Φ x) :
    u (x, y) ≤ optimalValue u Φ x := by
  have hslice_cont : Continuous (fun y' : Y => u (x, y')) :=
    hu.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hx, trivial⟩)
  have himg_comp : IsCompact (u '' ({x} ×ˢ Φ x)) := by
    have : u '' ({x} ×ˢ Φ x) = (fun y' => u (x, y')) '' Φ x := by
      ext r
      simp
    rw [this]
    exact hΦ_comp.image hslice_cont
  exact le_csSup himg_comp.bddAbove ⟨(x, y), ⟨rfl, hy⟩, rfl⟩

lemma argmaxCorrespondence_nonempty_and_compact
    {S : Set X} {u : X × Y → ℝ} (hu : ContinuousOn u (S ×ˢ Set.univ))
    {Φ : X → Set Y} {x : X} (hx : x ∈ S)
    (hΦ_ne : (Φ x).Nonempty) (hΦ_comp : IsCompact (Φ x)) :
    (argmaxCorrespondence u Φ x).Nonempty ∧ IsCompact (argmaxCorrespondence u Φ x) := by
  have hslice_cont : Continuous (fun y' : Y => u (x, y')) :=
    hu.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hx, trivial⟩)
  obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := hΦ_comp.exists_isMaxOn hΦ_ne hslice_cont.continuousOn
  have hbdd : BddAbove ((fun y' : Y => u (x, y')) '' Φ x) :=
    (hΦ_comp.image hslice_cont).bddAbove
  refine ⟨⟨y₀, hy₀_mem, hy₀_max⟩, ?_⟩
  have heq : argmaxCorrespondence u Φ x =
      Φ x ∩ (fun y' : Y => u (x, y')) ⁻¹' {optimalValue u Φ x} := by
    rw [argmaxCorrespondence_eq_of_bddAbove hbdd]
    ext y
    simp
  rw [heq]
  exact hΦ_comp.inter_right (isClosed_singleton.preimage hslice_cont)

/-- **Berge's Maximum Theorem (Berge 1959; Aliprantis & Border Theorem 17.31, product-continuity
form):**
Let `X, Y` be topological spaces, `S ⊆ X`, `u : X × Y → ℝ` continuous on `S ×ˢ Set.univ` (continuity
on the product; continuity restricted solely to the graph of `Φ` is a separate refinement), and
`Φ : X → Set Y` a correspondence that is both upper and lower hemicontinuous on `S` with nonempty
compact values on `S`. Then:
1. For every `x ∈ S`, the maximizer set `argmaxCorrespondence u Φ x` is nonempty and compact.
2. The optimal value function `optimalValue u Φ` is continuous on `S`.
3. The maximizer correspondence `argmaxCorrespondence u Φ` is upper hemicontinuous on `S`. -/
theorem berge_maximum_theorem
    {S : Set X} {u : X × Y → ℝ} (hu : ContinuousOn u (S ×ˢ Set.univ))
    {Φ : X → Set Y}
    (hΦ_uhc : UpperHemicontinuousOn Φ S)
    (hΦ_lhc : LowerHemicontinuousOn Φ S)
    (hΦ_ne : ∀ x ∈ S, (Φ x).Nonempty)
    (hΦ_comp : ∀ x ∈ S, IsCompact (Φ x)) :
    (∀ x ∈ S, (argmaxCorrespondence u Φ x).Nonempty ∧ IsCompact (argmaxCorrespondence u Φ x)) ∧
      ContinuousOn (optimalValue u Φ) S ∧
      UpperHemicontinuousOn (argmaxCorrespondence u Φ) S := by
  have h_ne_comp :
      ∀ x ∈ S, (argmaxCorrespondence u Φ x).Nonempty ∧ IsCompact (argmaxCorrespondence u Φ x) :=
    fun x hx => argmaxCorrespondence_nonempty_and_compact hu hx (hΦ_ne x hx) (hΦ_comp x hx)
  have hu_sub : Continuous (fun p : S × Y => u (p.1.1, p.2)) :=
    hu.comp_continuous (continuous_subtype_val.prodMap continuous_id) (fun p => ⟨p.1.2, trivial⟩)
  have hV_cont : ContinuousOn (optimalValue u Φ) S := by
    intro x₀ hx₀
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    set M : ℝ := optimalValue u Φ x₀
    -- Upper semicontinuity of `optimalValue u Φ` at `x₀` within `S`
    have h_upper : ∀ᶠ x in 𝓝[S] x₀, optimalValue u Φ x < M + ε := by
      let W : Set (S × Y) := {p | u (p.1.1, p.2) < M + ε}
      have hW_open : IsOpen W := isOpen_Iio.preimage hu_sub
      have hW_sub : ({⟨x₀, hx₀⟩} : Set S) ×ˢ Φ x₀ ⊆ W := by
        rintro ⟨⟨x, hx⟩, y⟩ ⟨hx_eq, hyΦ⟩
        simp only [mem_singleton_iff, Subtype.mk.injEq] at hx_eq
        subst x
        have hle := le_optimalValue_of_continuousOn hu hx₀ (hΦ_comp x₀ hx₀) hyΦ
        show u (x₀, y) < M + ε
        linarith
      obtain ⟨O, V, hO_open, hV_open, hx₀O, hΦV, hOV⟩ :=
        generalized_tube_lemma isCompact_singleton (hΦ_comp x₀ hx₀) hW_open hW_sub
      rw [isOpen_induced_iff] at hO_open
      obtain ⟨G, hG_open, hG_eq⟩ := hO_open
      have hx₀G : x₀ ∈ G := by
        have : (⟨x₀, hx₀⟩ : S) ∈ Subtype.val ⁻¹' G := hG_eq.symm ▸ singleton_subset_iff.mp hx₀O
        exact this
      have h_ev_Φ : ∀ᶠ x in 𝓝[S] x₀, Φ x ⊆ V :=
        UpperHemicontinuousOn.forall_isOpen hΦ_uhc x₀ hx₀ V hV_open hΦV
      have h_ev_G : ∀ᶠ x in 𝓝[S] x₀, x ∈ G :=
        nhdsWithin_le_nhds (hG_open.mem_nhds hx₀G)
      filter_upwards [h_ev_Φ, h_ev_G, self_mem_nhdsWithin] with x hxΦ hxG hxS
      obtain ⟨y, hy⟩ := (h_ne_comp x hxS).1
      have hy_eq : optimalValue u Φ x = u (x, y) := optimalValue_eq_of_mem_argmaxCorrespondence hy
      have hxO : (⟨x, hxS⟩ : S) ∈ O := hG_eq ▸ hxG
      have hlt : u (x, y) < M + ε := hOV (show ((⟨x, hxS⟩ : S), y) ∈ O ×ˢ V from ⟨hxO, hxΦ hy.1⟩)
      linarith
    -- Lower semicontinuity of `optimalValue u Φ` at `x₀` within `S`
    have h_lower : ∀ᶠ x in 𝓝[S] x₀, M - ε < optimalValue u Φ x := by
      obtain ⟨y₀, hy₀⟩ := (h_ne_comp x₀ hx₀).1
      have hy₀Φ : y₀ ∈ Φ x₀ := hy₀.1
      have hy₀_eq : M = u (x₀, y₀) := optimalValue_eq_of_mem_argmaxCorrespondence hy₀
      have h_open : IsOpen {p : S × Y | M - ε < u (p.1.1, p.2)} := isOpen_Ioi.preimage hu_sub
      have h_mem : (⟨x₀, hx₀⟩, y₀) ∈ {p : S × Y | M - ε < u (p.1.1, p.2)} := by
        show M - ε < u (x₀, y₀)
        linarith
      rw [isOpen_prod_iff] at h_open
      obtain ⟨O, V, hO_open, hV_open, hx₀O, hy₀V, hOV⟩ := h_open ⟨x₀, hx₀⟩ y₀ h_mem
      rw [isOpen_induced_iff] at hO_open
      obtain ⟨G, hG_open, hG_eq⟩ := hO_open
      have hx₀G : x₀ ∈ G := by
        have : (⟨x₀, hx₀⟩ : S) ∈ Subtype.val ⁻¹' G := hG_eq.symm ▸ hx₀O
        exact this
      have h_ev_Φ : ∀ᶠ x in 𝓝[S] x₀, (Φ x ∩ V).Nonempty :=
        lowerHemicontinuousWithinAt_iff.mp (hΦ_lhc x₀ hx₀) V hV_open ⟨y₀, hy₀Φ, hy₀V⟩
      have h_ev_G : ∀ᶠ x in 𝓝[S] x₀, x ∈ G :=
        nhdsWithin_le_nhds (hG_open.mem_nhds hx₀G)
      filter_upwards [h_ev_Φ, h_ev_G, self_mem_nhdsWithin] with x ⟨y, hyΦ, hyV⟩ hxG hxS
      have hxO : (⟨x, hxS⟩ : S) ∈ O := hG_eq ▸ hxG
      have hgt : M - ε < u (x, y) := hOV (show ((⟨x, hxS⟩ : S), y) ∈ O ×ˢ V from ⟨hxO, hyV⟩)
      have hle := le_optimalValue_of_continuousOn hu hxS (hΦ_comp x hxS) hyΦ
      linarith
    filter_upwards [h_upper, h_lower] with x hup hlo
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hM_uhc : UpperHemicontinuousOn (argmaxCorrespondence u Φ) S := by
    have hV_sub : Continuous (fun p : S × Y => optimalValue u Φ p.1.1) :=
      (hV_cont.comp_continuous continuous_subtype_val (fun x => x.2)).comp continuous_fst
    have hG_closed : IsClosed {p : S × Y | u (p.1.1, p.2) = optimalValue u Φ p.1.1} :=
      isClosed_eq hu_sub hV_sub
    have hinter_uhc : UpperHemicontinuousOn
        (fun x => {y ∈ Φ x | u (x, y) = optimalValue u Φ x}) S :=
      upperHemicontinuousOn_inter_isClosed_graph hΦ_uhc hΦ_comp hG_closed
    have hEqOn : ∀ x ∈ S, argmaxCorrespondence u Φ x = {y ∈ Φ x | u (x, y) = optimalValue u Φ x} := by
      intro x hx
      have hslice : Continuous (fun y' : Y => u (x, y')) :=
        hu.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hx, trivial⟩)
      exact argmaxCorrespondence_eq_of_bddAbove ((hΦ_comp x hx).image hslice).bddAbove
    rw [upperHemicontinuousOn_iff_forall_isOpen] at hinter_uhc ⊢
    intro x hx U hU hsub
    have h_ev := hinter_uhc x hx U hU (hEqOn x hx ▸ hsub)
    filter_upwards [h_ev, self_mem_nhdsWithin] with x' hx' hx'S
    rwa [hEqOn x' hx'S]
  exact ⟨h_ne_comp, hV_cont, hM_uhc⟩

end BergeMaximumTheorem

end TruthMines.Core.GameTheory.NashEquilibrium
