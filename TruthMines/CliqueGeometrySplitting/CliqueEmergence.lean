module

public import TruthMines.CliqueGeometrySplitting.PointRegularGeometry
public import TruthMines.CliqueGeometrySplitting.ConfigRefinement
public import Mathlib.Logic.Relation

/-!
# Finite Multi-Color Clique-Geometry Emergence on Arbitrary-Rank Coherent Configurations

Self-contained finite proof of `pcc_emergent_pointRegularCliqueGeometry` (giving an explicit,
non-asymptotic upgrade of Sun & Wilmes, `arXiv:1510.02195`, Theorem 2.4 and
Corollary 7.17 (extended abstract in *STOC 2015*), covering the entire asymptotic high-`λ` regime `ρ = o(n^{2/3})`,
`λ_i = Ω(√n)` including growing point-degree families such as `m = ⌊q^{0.3}⌋` parallel classes in
an affine plane of order `q`):

1. **Local Clique Partitions (`64 * ρ * μ ≤ lam_min ^ 2`)**:
   Markov's inequality on local non-edges combined with inclusion-exclusion inside `N_G(x) ∩ 𝔛_i(u)`
   partitions each constituent neighborhood `𝔛_i(u)` into pairwise disjoint maximal local cliques of
   size `≥ 15 * λ_i / 16 + 2`.
2. **Symmetric/Asymmetric Multi-Color Stitching Without `n_min` Lower Bounds**:
   Breaking symmetry between `n_ℓ ≤ n_j` and `n_j < n_ℓ` via triple counting on the larger color and
   pigeonhole + `> μ` common-neighbor closure across local cliques proves that every maximal clique
   `K` of `G(𝔛)` of size `> 7 * lam_min / 8 + 1` is an exact stray-free union of full local cliques
   around every `u ∈ K`, forming a partial linear space on `G(𝔛)`.
3. **`μ`-Free Geometric Off-Line Bound and Exact Integer Point-Degree Pinning
   (`8 * ρ ^ 3 ≤ lam_min ^ 4`)**:
   Once the partial linear space is established, off-line common neighbors of `u` and `x ∈ K \ {u}`
   are bounded by `(deg_L u - 1) * (deg_L x - 1)` independently of `μ`, pinning both per-color
   multiplicities `m_i = (n_i + λ_i) / (λ_i + 1)` and global point degree `m ≥ 2` across all `u ∈ V`
   without assuming automorphism transitivity.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.CliqueGeometrySplitting

open scoped BigOperators

/-! ## Homogeneous and Primitive Coherent Configurations -/

/-- A homogeneous coherent configuration of arbitrary rank `|C|` on finite vertex set `V`
(Higman 1969; Weisfeiler–Leman 1968; Sun–Wilmes *STOC 2015* §1). Oriented colors
(`transpose e ≠ e`) are permitted. -/
structure HomogeneousCoherentConfig (V C : Type*) [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] extends EdgeConfig V C where
  color_surj : ∀ e : C, ∃ u v : V, color u v = e
  p : C → C → C → ℕ
  coherent : ∀ {u v : V} {i : C} (j k : C), color u v = i →
    (Finset.univ.filter (fun w => color u w = j ∧ color w v = k)).card = p i j k

/-- A primitive coherent configuration (PCC) of rank `|C| ≥ 3`: every non-diagonal constituent
digraph is strongly connected. -/
structure PrimitiveCoherentConfig (V C : Type*) [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] extends HomogeneousCoherentConfig V C where
  rank_ge_three : 3 ≤ Fintype.card C
  primitive : ∀ e : C, e ≠ diagColor → ∀ u v : V,
    Relation.ReflTransGen (fun x y => color x y = e) u v

namespace HomogeneousCoherentConfig

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- Constituent out-degree `n_e = p^0_{e, e^*}` of color `e`. -/
def valency (cfg : HomogeneousCoherentConfig V C) (e : C) : ℕ :=
  cfg.p cfg.diagColor e (cfg.transpose e)

/-- Out-neighborhood `𝔛_e(u) = {v : V | cfg.color u v = e}` of vertex `u` in color `e`. -/
def fiber (cfg : HomogeneousCoherentConfig V C) (u : V) (e : C) : Finset V :=
  Finset.univ.filter (fun v => cfg.color u v = e)

/-- Set `J` of nondominant colors relative to a chosen reference color `domColor` (any symmetric
non-diagonal color is permitted in the theorems below, generalizing Sun & Wilmes's choice of a
maximum-valency color when `ρ < |V| / 2`). -/
def nondomColors (cfg : HomogeneousCoherentConfig V C) (domColor : C) : Finset C :=
  (Finset.univ.erase cfg.diagColor).erase domColor

/-- Nondominant degree `ρ = ∑_{e ∈ J} n_e`. -/
def nondomDeg (cfg : HomogeneousCoherentConfig V C) (domColor : C) : ℕ :=
  ∑ e ∈ cfg.nondomColors domColor, cfg.valency e

/-- Parameter `μ = ∑_{j, k ∈ J} p^{domColor}_{j, k}`: common nondominant neighborhood size of any
dominant-colored vertex pair. -/
def domMu (cfg : HomogeneousCoherentConfig V C) (domColor : C) : ℕ :=
  ∑ j ∈ cfg.nondomColors domColor, ∑ k ∈ cfg.nondomColors domColor, cfg.p domColor j k

/-- Parameter `λ_i = ∑_{k ∈ J} p^i_{i, k}`: degree of the graph induced by `G(𝔛)` on `𝔛_i(u)`
(Sun & Wilmes, `arXiv:1510.02195`, §2). -/
def nondomLambda (cfg : HomogeneousCoherentConfig V C) (domColor i : C) : ℕ :=
  ∑ k ∈ cfg.nondomColors domColor, cfg.p i i k

lemma transpose_involutive (cfg : HomogeneousCoherentConfig V C) (e : C) :
    cfg.transpose (cfg.transpose e) = e := by
  rcases cfg.color_surj e with ⟨u, v, huv⟩
  have h1 := cfg.color_symm u v
  have h2 := cfg.color_symm v u
  rw [huv] at h1
  rw [h1] at h2
  exact h2.symm.trans huv

lemma transpose_diagColor (cfg : HomogeneousCoherentConfig V C) :
    cfg.transpose cfg.diagColor = cfg.diagColor := by
  rcases cfg.color_surj cfg.diagColor with ⟨u, v, huv⟩
  have hEq : u = v := (cfg.color_diag_iff u v).1 huv
  subst hEq
  have hd := cfg.color_symm u u
  rw [(cfg.color_diag_iff u u).2 rfl] at hd
  exact hd.symm

lemma diagColor_not_mem_nondomColors (cfg : HomogeneousCoherentConfig V C) (domColor : C) :
    cfg.diagColor ∉ cfg.nondomColors domColor := by
  simp [nondomColors]

lemma mem_nondomColors_iff (cfg : HomogeneousCoherentConfig V C) (domColor e : C) :
    e ∈ cfg.nondomColors domColor ↔ e ≠ domColor ∧ e ≠ cfg.diagColor := by
  simp [nondomColors]

lemma nondomColors_transpose_mem (cfg : HomogeneousCoherentConfig V C) {domColor : C}
    (hDomSymm : cfg.transpose domColor = domColor) {e : C}
    (he : e ∈ cfg.nondomColors domColor) :
    cfg.transpose e ∈ cfg.nondomColors domColor := by
  rw [cfg.mem_nondomColors_iff] at he ⊢
  refine ⟨?_, ?_⟩
  · intro hEq
    apply he.1
    rw [← cfg.transpose_involutive e, hEq, hDomSymm]
  · intro hEq
    apply he.2
    rw [← cfg.transpose_involutive e, hEq, cfg.transpose_diagColor]

/-- The undirected nondominant graph `G(𝔛)` of `cfg` relative to symmetric `domColor`. -/
def nondominantGraph (cfg : HomogeneousCoherentConfig V C) (domColor : C)
    (hDomSymm : cfg.transpose domColor = domColor) : SimpleGraph V :=
  cfg.toEdgeConfig.colorUnionGraph (cfg.nondomColors domColor)
    (cfg.diagColor_not_mem_nondomColors domColor)
    (fun _ he => cfg.nondomColors_transpose_mem hDomSymm he)

instance instDecidableAdjNondominantGraph (cfg : HomogeneousCoherentConfig V C) (domColor : C)
    (hDomSymm : cfg.transpose domColor = domColor) :
    DecidableRel (cfg.nondominantGraph domColor hDomSymm).Adj :=
  fun u v => inferInstanceAs (Decidable (cfg.color u v ∈ cfg.nondomColors domColor))

lemma nondominantGraph_adj_iff (cfg : HomogeneousCoherentConfig V C) (domColor : C)
    (hDomSymm : cfg.transpose domColor = domColor) (u v : V) :
    (cfg.nondominantGraph domColor hDomSymm).Adj u v ↔ cfg.color u v ∈ cfg.nondomColors domColor :=
  Iff.rfl

lemma not_nondominantGraph_adj_iff (cfg : HomogeneousCoherentConfig V C) {domColor : C}
    (hDomSymm : cfg.transpose domColor = domColor) {u v : V} (hne : u ≠ v) :
    ¬ (cfg.nondominantGraph domColor hDomSymm).Adj u v ↔ cfg.color u v = domColor := by
  rw [cfg.nondominantGraph_adj_iff, cfg.mem_nondomColors_iff]
  have hnot_diag : cfg.color u v ≠ cfg.diagColor := fun h => hne ((cfg.color_diag_iff u v).1 h)
  tauto

lemma card_fiber (cfg : HomogeneousCoherentConfig V C) (u : V) (e : C) :
    (cfg.fiber u e).card = cfg.valency e := by
  have huu : cfg.color u u = cfg.diagColor := (cfg.color_diag_iff u u).2 rfl
  have hcoh := cfg.coherent e (cfg.transpose e) huu
  have hEq : Finset.univ.filter (fun w => cfg.color u w = e ∧ cfg.color w u = cfg.transpose e) =
      cfg.fiber u e := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, fiber]
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [cfg.color_symm u w, h]⟩⟩
  dsimp [valency]
  rw [← hcoh, hEq]

lemma valency_pos (cfg : HomogeneousCoherentConfig V C) (e : C) : 1 ≤ cfg.valency e := by
  rcases cfg.color_surj e with ⟨u, v, huv⟩
  rw [← cfg.card_fiber u e]
  exact Finset.one_le_card.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, huv⟩⟩

lemma valency_diagColor (cfg : HomogeneousCoherentConfig V C) [Nonempty V] :
    cfg.valency cfg.diagColor = 1 := by
  obtain ⟨u⟩ := ‹Nonempty V›
  rw [← cfg.card_fiber u cfg.diagColor]
  have hEq : cfg.fiber u cfg.diagColor = {u} := by
    ext v
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      cfg.color_diag_iff, eq_comm]
  rw [hEq, Finset.card_singleton]

lemma card_V_eq_one_add_dom_add_nondom (cfg : HomogeneousCoherentConfig V C) [Nonempty V]
    {domColor : C} (hDomNe : domColor ≠ cfg.diagColor) :
    Fintype.card V = 1 + cfg.valency domColor + cfg.nondomDeg domColor := by
  obtain ⟨u⟩ := ‹Nonempty V›
  have hpart : (Finset.univ : Finset V).card = ∑ e : C, (cfg.fiber u e).card := by
    have hunion : (Finset.univ : Finset V) = Finset.univ.biUnion (cfg.fiber u) := by
      ext v; simp [fiber]
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset C) : Set C) (cfg.fiber u) := by
      intro e₁ _ e₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [fiber, Finset.mem_filter] at hv₁ hv₂
      exact hne (hv₁.2.symm.trans hv₂.2)
    conv_lhs => rw [hunion]
    rw [Finset.card_biUnion hdisj]
  simp_rw [cfg.card_fiber] at hpart
  have hdiag_mem : cfg.diagColor ∈ (Finset.univ : Finset C) := Finset.mem_univ _
  have hdom_mem : domColor ∈ (Finset.univ : Finset C).erase cfg.diagColor :=
    Finset.mem_erase.2 ⟨hDomNe, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hdiag_mem, ← Finset.add_sum_erase _ _ hdom_mem] at hpart
  dsimp [nondomDeg, nondomColors]
  rw [cfg.valency_diagColor, Finset.card_univ] at hpart
  omega

lemma card_nondominantGraph_neighborFinset (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor) (u : V) :
    ((cfg.nondominantGraph domColor hDomSymm).neighborFinset u).card = cfg.nondomDeg domColor := by
  let G := cfg.nondominantGraph domColor hDomSymm
  have hEq : G.neighborFinset u = (cfg.nondomColors domColor).biUnion (cfg.fiber u) := by
    ext v
    rw [G.mem_neighborFinset]
    simp [G, nondominantGraph, EdgeConfig.colorUnionGraph, fiber]
  have hdisj : Set.PairwiseDisjoint (cfg.nondomColors domColor : Set C) (cfg.fiber u) := by
    intro e₁ _ e₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [fiber, Finset.mem_filter] at hv₁ hv₂
    exact hne (hv₁.2.symm.trans hv₂.2)
  rw [hEq, Finset.card_biUnion hdisj]
  dsimp [nondomDeg]
  exact Finset.sum_congr rfl fun e _ => cfg.card_fiber u e

lemma card_common_neighbors_of_domColor (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    {u v : V} (huv : cfg.color u v = domColor) :
    ((cfg.nondominantGraph domColor hDomSymm).neighborFinset u ∩
      (cfg.nondominantGraph domColor hDomSymm).neighborFinset v).card = cfg.domMu domColor := by
  let G := cfg.nondominantGraph domColor hDomSymm
  let J := cfg.nondomColors domColor
  have hEq : G.neighborFinset u ∩ G.neighborFinset v =
      (J ×ˢ J).biUnion (fun p =>
        Finset.univ.filter (fun w => cfg.color u w = p.1 ∧ cfg.color w v = p.2)) := by
    ext w
    simp only [Finset.mem_inter, G.mem_neighborFinset,
      Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨huw, hvw⟩
      have hwv : cfg.color w v ∈ J := by
        rw [cfg.color_symm v w]
        exact cfg.nondomColors_transpose_mem hDomSymm hvw
      exact ⟨(cfg.color u w, cfg.color w v), ⟨huw, hwv⟩, rfl, rfl⟩
    · rintro ⟨⟨j, k⟩, ⟨hj, hk⟩, rfl, hwk⟩
      have hvw : cfg.color v w ∈ J := by
        rw [cfg.color_symm w v, hwk]
        exact cfg.nondomColors_transpose_mem hDomSymm hk
      exact ⟨hj, hvw⟩
  have hdisj : Set.PairwiseDisjoint ((J ×ˢ J : Finset (C × C)) : Set (C × C))
      (fun p => Finset.univ.filter (fun w => cfg.color u w = p.1 ∧ cfg.color w v = p.2)) := by
    intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_filter] at hw₁ hw₂
    exact hne (Prod.ext (hw₁.2.1.symm.trans hw₂.2.1) (hw₁.2.2.symm.trans hw₂.2.2))
  rw [hEq, Finset.card_biUnion hdisj, Finset.sum_product]
  dsimp [domMu, J]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  exact cfg.coherent j k huv

/-- Exact finite walk-counting bound `n_1 * μ ≤ ρ * (ρ - 1)` for any homogeneous coherent
configuration and any symmetric non-diagonal reference color `domColor`, sharpening the `n_1 * μ ≤ ρ^2`
bound proved under `n_1 ≥ |V| / 2` in Sun & Wilmes (`arXiv:1510.02195`, Lemma 5.15; used for
asymptotic estimates in Proposition 7.8). -/
theorem dom_valency_mul_mu_le (cfg : HomogeneousCoherentConfig V C) [Nonempty V]
    {domColor : C} (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor) :
    cfg.valency domColor * cfg.domMu domColor ≤
      cfg.nondomDeg domColor * (cfg.nondomDeg domColor - 1) := by
  obtain ⟨u⟩ := ‹Nonempty V›
  let G := cfg.nondominantGraph domColor hDomSymm
  let D := cfg.fiber u domColor
  let N := G.neighborFinset u
  have hL : ∑ v ∈ D, (G.neighborFinset v ∩ N).card =
      cfg.valency domColor * cfg.domMu domColor := by
    have hEach : ∀ v ∈ D, (G.neighborFinset v ∩ N).card = cfg.domMu domColor := by
      intro v hv
      have huv : cfg.color u v = domColor := (Finset.mem_filter.1 hv).2
      rw [Finset.inter_comm]
      exact cfg.card_common_neighbors_of_domColor hDomSymm huv
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, cfg.card_fiber u domColor]
  have hSwap : ∑ v ∈ D, (G.neighborFinset v ∩ N).card =
      ∑ w ∈ N, (G.neighborFinset w ∩ D).card := by
    have h1 : ∀ v : V, (G.neighborFinset v ∩ N).card =
        ∑ w ∈ N, (if G.Adj v w then 1 else 0) := by
      intro v
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter]
      simp [G.mem_neighborFinset]
    have h2 : ∀ w : V, (G.neighborFinset w ∩ D).card =
        ∑ v ∈ D, (if G.Adj v w then 1 else 0) := by
      intro w
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter]
      simp [G.mem_neighborFinset, G.adj_comm]
    simp_rw [h1, h2]
    exact Finset.sum_comm
  have hR : ∑ w ∈ N, (G.neighborFinset w ∩ D).card ≤
      cfg.nondomDeg domColor * (cfg.nondomDeg domColor - 1) := by
    have hEach : ∀ w ∈ N, (G.neighborFinset w ∩ D).card ≤ cfg.nondomDeg domColor - 1 := by
      intro w hw
      have hu_in_Nw : u ∈ G.neighborFinset w :=
        (G.mem_neighborFinset w u).2 ((G.mem_neighborFinset u w).1 hw).symm
      have hu_not_D : u ∉ D := by
        intro huD
        have : cfg.color u u = domColor := (Finset.mem_filter.1 huD).2
        rw [(cfg.color_diag_iff u u).2 rfl] at this
        exact hDomNe this.symm
      have hSub : G.neighborFinset w ∩ D ⊆ (G.neighborFinset w).erase u := by
        intro z hz
        rcases Finset.mem_inter.1 hz with ⟨hzw, hzD⟩
        exact Finset.mem_erase.2 ⟨fun hEq => hu_not_D (hEq ▸ hzD), hzw⟩
      calc
        (G.neighborFinset w ∩ D).card ≤ ((G.neighborFinset w).erase u).card :=
          Finset.card_le_card hSub
        _ = (G.neighborFinset w).card - 1 := Finset.card_erase_of_mem hu_in_Nw
        _ = cfg.nondomDeg domColor - 1 := by
          rw [cfg.card_nondominantGraph_neighborFinset hDomSymm w]
    calc
      ∑ w ∈ N, (G.neighborFinset w ∩ D).card
          ≤ ∑ _w ∈ N, (cfg.nondomDeg domColor - 1) := Finset.sum_le_sum hEach
      _ = N.card * (cfg.nondomDeg domColor - 1) := by simp
      _ = cfg.nondomDeg domColor * (cfg.nondomDeg domColor - 1) := by
        rw [cfg.card_nondominantGraph_neighborFinset hDomSymm u]
  rw [← hL, hSwap]
  exact hR

lemma card_local_neighbors_eq_nondomLambda (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    {u x : V} {i : C} (hux : cfg.color u x = i) :
    ((cfg.nondominantGraph domColor hDomSymm).neighborFinset x ∩ cfg.fiber u i).card =
      cfg.nondomLambda domColor i := by
  let G := cfg.nondominantGraph domColor hDomSymm
  let J := cfg.nondomColors domColor
  have hEq : G.neighborFinset x ∩ cfg.fiber u i =
      J.biUnion (fun k => Finset.univ.filter (fun w => cfg.color u w = i ∧ cfg.color w x = k)) := by
    ext w
    simp only [Finset.mem_inter, G.mem_neighborFinset, fiber,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hxw, huw⟩
      have hwx : cfg.color w x ∈ J := by
        rw [cfg.color_symm x w]
        exact cfg.nondomColors_transpose_mem hDomSymm hxw
      exact ⟨cfg.color w x, hwx, huw, rfl⟩
    · rintro ⟨k, hk, huw, hwx⟩
      have hxw : cfg.color x w ∈ J := by
        rw [cfg.color_symm w x, hwx]
        exact cfg.nondomColors_transpose_mem hDomSymm hk
      exact ⟨hxw, huw⟩
  have hdisj : Set.PairwiseDisjoint (J : Set C)
      (fun k => Finset.univ.filter (fun w => cfg.color u w = i ∧ cfg.color w x = k)) := by
    intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_filter] at hw₁ hw₂
    exact hne (hw₁.2.2.symm.trans hw₂.2.2)
  rw [hEq, Finset.card_biUnion hdisj]
  dsimp [nondomLambda, J]
  exact Finset.sum_congr rfl fun k _ => cfg.coherent i k hux

lemma cross_nondom_count_eq (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    {u x : V} {i j : C} (hux : cfg.color u x = i) :
    ((cfg.nondominantGraph domColor hDomSymm).neighborFinset x ∩ cfg.fiber u j).card =
      ∑ k ∈ cfg.nondomColors domColor, cfg.p i j k := by
  let G := cfg.nondominantGraph domColor hDomSymm
  let J := cfg.nondomColors domColor
  have hEq : G.neighborFinset x ∩ cfg.fiber u j =
      J.biUnion (fun k => Finset.univ.filter (fun w => cfg.color u w = j ∧ cfg.color w x = k)) := by
    ext w
    simp only [Finset.mem_inter, G.mem_neighborFinset, fiber,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hxw, huw⟩
      have hwx : cfg.color w x ∈ J := by
        rw [cfg.color_symm x w]
        exact cfg.nondomColors_transpose_mem hDomSymm hxw
      exact ⟨cfg.color w x, hwx, huw, rfl⟩
    · rintro ⟨k, hk, huw, hwx⟩
      have hxw : cfg.color x w ∈ J := by
        rw [cfg.color_symm w x, hwx]
        exact cfg.nondomColors_transpose_mem hDomSymm hk
      exact ⟨hxw, huw⟩
  have hdisj : Set.PairwiseDisjoint (J : Set C)
      (fun k => Finset.univ.filter (fun w => cfg.color u w = j ∧ cfg.color w x = k)) := by
    intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_filter] at hw₁ hw₂
    exact hne (hw₁.2.2.symm.trans hw₂.2.2)
  rw [hEq, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun k _ => cfg.coherent j k hux

lemma nondomLambda_lt_valency (cfg : HomogeneousCoherentConfig V C) [Nonempty V]
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    (i : C) :
    cfg.nondomLambda domColor i < cfg.valency i := by
  obtain ⟨u⟩ := ‹Nonempty V›
  have hpos : 0 < (cfg.fiber u i).card := by
    rw [cfg.card_fiber u i]; exact cfg.valency_pos i
  rcases Finset.card_pos.1 hpos with ⟨x, hx⟩
  have hux : cfg.color u x = i := (Finset.mem_filter.1 hx).2
  rw [← cfg.card_local_neighbors_eq_nondomLambda hDomSymm hux, ← cfg.card_fiber u i]
  let G := cfg.nondominantGraph domColor hDomSymm
  have hSub : G.neighborFinset x ∩ cfg.fiber u i ⊆ (cfg.fiber u i).erase x := by
    intro w hw
    rcases Finset.mem_inter.1 hw with ⟨hxw, hwu⟩
    have hne : w ≠ x := ((G.mem_neighborFinset x w).1 hxw).ne.symm
    exact Finset.mem_erase.2 ⟨hne, hwu⟩
  calc
    (G.neighborFinset x ∩ cfg.fiber u i).card ≤ ((cfg.fiber u i).erase x).card :=
      Finset.card_le_card hSub
    _ < (cfg.fiber u i).card := Finset.card_erase_lt_of_mem hx

/-! ### Basic Clique-Closure Observation (`Observation 4.3` of Sun–Wilmes) -/

/-- `K` is a clique in `G`. -/
def IsGraphClique {W : Type*} (G : SimpleGraph W) (K : Finset W) : Prop :=
  ∀ ⦃x y : W⦄, x ∈ K → y ∈ K → x ≠ y → G.Adj x y

/-- `K` is a maximal clique of `G` inside an ambient vertex subset `U`. -/
def IsMaximalCliqueIn {W : Type*} (G : SimpleGraph W) (U K : Finset W) : Prop :=
  K ⊆ U ∧ IsGraphClique G K ∧ ∀ z ∈ U, z ∉ K → ∃ w ∈ K, ¬ G.Adj z w

lemma exists_maximalCliqueIn_superset {W : Type*} [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (U K₀ : Finset W)
    (hSub₀ : K₀ ⊆ U) (hCliq₀ : IsGraphClique G K₀) :
    ∃ K : Finset W, K₀ ⊆ K ∧ IsMaximalCliqueIn G U K := by
  classical
  let cands := U.powerset.filter (fun K => K₀ ⊆ K ∧ IsGraphClique G K)
  have hmem₀ : K₀ ∈ cands :=
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSub₀, Finset.Subset.refl _, hCliq₀⟩
  rcases cands.exists_max_image Finset.card ⟨K₀, hmem₀⟩ with ⟨K, hKc, hMax⟩
  rcases Finset.mem_filter.1 hKc with ⟨hKP, hK₀K, hKCliq⟩
  have hKU : K ⊆ U := Finset.mem_powerset.1 hKP
  refine ⟨K, hK₀K, hKU, hKCliq, fun z hzU hzNot => ?_⟩
  by_contra hAllAdj
  have hAdjAll : ∀ w ∈ K, G.Adj z w := fun w hwK => by
    by_contra hna
    exact hAllAdj ⟨w, hwK, hna⟩
  have hInsSub : insert z K ⊆ U := Finset.insert_subset_iff.2 ⟨hzU, hKU⟩
  have hInsCliq : IsGraphClique G (insert z K) := by
    intro a b ha hb hne
    rcases Finset.mem_insert.1 ha with rfl | haK <;>
      rcases Finset.mem_insert.1 hb with rfl | hbK
    · exact False.elim (hne rfl)
    · exact hAdjAll b hbK
    · exact (hAdjAll a haK).symm
    · exact hKCliq haK hbK hne
  have hInsMem : insert z K ∈ cands :=
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hInsSub,
      hK₀K.trans (Finset.subset_insert z K), hInsCliq⟩
  have hle := hMax (insert z K) hInsMem
  rw [Finset.card_insert_of_notMem hzNot] at hle
  omega

/-- Fundamental clique-closure observation (Sun & Wilmes *STOC 2015*, Observation 4.3): if `K` is a
clique in `G(𝔛)` and `z ∉ K` has strictly more than `μ` neighbors in `K`, then `z` is adjacent to
every vertex of `K`. -/
lemma clique_subset_neighborFinset_of_gt_mu (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    {K : Finset V} (hK : IsGraphClique (cfg.nondominantGraph domColor hDomSymm) K)
    {z : V} (hz : z ∉ K)
    (hgt : cfg.domMu domColor <
      ((cfg.nondominantGraph domColor hDomSymm).neighborFinset z ∩ K).card) :
    K ⊆ (cfg.nondominantGraph domColor hDomSymm).neighborFinset z := by
  let G := cfg.nondominantGraph domColor hDomSymm
  intro v hvK
  rw [G.mem_neighborFinset]
  by_contra hNotAdj
  have hzv_ne : z ≠ v := fun hEq => hz (hEq ▸ hvK)
  have hDom : cfg.color z v = domColor :=
    (cfg.not_nondominantGraph_adj_iff hDomSymm hzv_ne).1 hNotAdj
  have hMuEq := cfg.card_common_neighbors_of_domColor hDomSymm hDom
  have hSub : G.neighborFinset z ∩ K ⊆ G.neighborFinset z ∩ G.neighborFinset v := by
    intro w hw
    rcases Finset.mem_inter.1 hw with ⟨hzw, hwK⟩
    have hwv_ne : v ≠ w := fun hEq => hNotAdj (hEq ▸ (G.mem_neighborFinset z w).1 hzw)
    exact Finset.mem_inter.2 ⟨hzw, (G.mem_neighborFinset v w).2 (hK hvK hwK hwv_ne)⟩
  have hle := Finset.card_le_card hSub
  rw [hMuEq] at hle
  dsimp [G] at hle
  omega

end HomogeneousCoherentConfig

/-! ## Finite Multi-Color Clique-Geometry Emergence Proof -/

section EmergenceProof

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- Distinct maximal local cliques inside `𝔛_I(u)` intersect in at most `μ - 1` vertices. -/
private lemma local_maximal_cliques_inter_lt_mu (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    (u : V) (I : Finset C)
    (hISub : I ⊆ cfg.nondomColors domColor)
    {D₁ D₂ : Finset V}
    (hD₁ : HomogeneousCoherentConfig.IsMaximalCliqueIn
      (cfg.nondominantGraph domColor hDomSymm)
      (I.biUnion (cfg.fiber u)) D₁)
    (hD₂ : HomogeneousCoherentConfig.IsMaximalCliqueIn
      (cfg.nondominantGraph domColor hDomSymm)
      (I.biUnion (cfg.fiber u)) D₂)
    (hne : D₁ ≠ D₂) :
    (D₁ ∩ D₂).card < cfg.domMu domColor := by
  let G := cfg.nondominantGraph domColor hDomSymm
  have hNotSub : ¬ (D₁ ⊆ D₂) := by
    intro hSub12
    apply hne
    refine Finset.Subset.antisymm hSub12 ?_
    intro z hz2
    by_contra hzNot1
    rcases hD₁.2.2 z (hD₂.1 hz2) hzNot1 with ⟨w, hw1, hna⟩
    have hzw_ne : z ≠ w := fun h => hzNot1 (h ▸ hw1)
    exact hna (hD₂.2.1 hz2 (hSub12 hw1) hzw_ne)
  rcases Finset.not_subset.1 hNotSub with ⟨v, hv1, hvNot2⟩
  by_contra hge
  have hge_mu : cfg.domMu domColor ≤ (D₁ ∩ D₂).card := not_lt.1 hge
  have hu_not_U : u ∉ I.biUnion (cfg.fiber u) := by
    intro hmem
    rcases Finset.mem_biUnion.1 hmem with ⟨e, heI, huF⟩
    have hue : cfg.color u u = e := (Finset.mem_filter.1 huF).2
    rw [(cfg.color_diag_iff u u).2 rfl] at hue
    exact cfg.diagColor_not_mem_nondomColors domColor (hue ▸ hISub heI)
  have hu_not_D₂ : u ∉ D₂ := fun h => hu_not_U (hD₂.1 h)
  have hv_not_ins : v ∉ insert u D₂ := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨fun hvu => hu_not_U (hvu ▸ hD₁.1 hv1), hvNot2⟩
  have hInsCliq : HomogeneousCoherentConfig.IsGraphClique G (insert u D₂) := by
    intro a b ha hb hneAB
    have huAdj : ∀ w ∈ I.biUnion (cfg.fiber u), G.Adj u w := by
      intro w hw
      rcases Finset.mem_biUnion.1 hw with ⟨e, heI, hwF⟩
      rw [cfg.nondominantGraph_adj_iff, (Finset.mem_filter.1 hwF).2]
      exact hISub heI
    rcases Finset.mem_insert.1 ha with rfl | ha2 <;>
      rcases Finset.mem_insert.1 hb with rfl | hb2
    · exact False.elim (hneAB rfl)
    · exact huAdj b (hD₂.1 hb2)
    · exact (huAdj a (hD₂.1 ha2)).symm
    · exact hD₂.2.1 ha2 hb2 hneAB
  have hSubN : insert u (D₁ ∩ D₂) ⊆ G.neighborFinset v ∩ insert u D₂ := by
    intro w hw
    rcases Finset.mem_insert.1 hw with hwu | hw12
    · subst w
      have huv : G.Adj u v := by
        rcases Finset.mem_biUnion.1 (hD₁.1 hv1) with ⟨e, heI, hvF⟩
        rw [cfg.nondominantGraph_adj_iff, (Finset.mem_filter.1 hvF).2]
        exact hISub heI
      exact Finset.mem_inter.2 ⟨(G.mem_neighborFinset v u).2 huv.symm, Finset.mem_insert_self u D₂⟩
    · rcases Finset.mem_inter.1 hw12 with ⟨hw1, hw2⟩
      have hvw_ne : v ≠ w := fun h => hvNot2 (h ▸ hw2)
      exact Finset.mem_inter.2 ⟨(G.mem_neighborFinset v w).2 (hD₁.2.1 hv1 hw1 hvw_ne),
        Finset.mem_insert_of_mem hw2⟩
  have hu_not_inter : u ∉ D₁ ∩ D₂ := fun h => hu_not_D₂ (Finset.mem_inter.1 h).2
  have hCardGt : cfg.domMu domColor < (G.neighborFinset v ∩ insert u D₂).card := by
    have := Finset.card_le_card hSubN
    rw [Finset.card_insert_of_notMem hu_not_inter] at this
    omega
  have hAll := cfg.clique_subset_neighborFinset_of_gt_mu hDomSymm hInsCliq hv_not_ins hCardGt
  rcases hD₂.2.2 v (hD₁.1 hv1) hvNot2 with ⟨w, hw2, hna⟩
  exact hna ((G.mem_neighborFinset v w).1 (hAll (Finset.mem_insert_of_mem hw2)))

/-- Markov + inclusion-exclusion local clique existence: under `64 * n_i * μ ≤ λ_i ^ 2` and
`32 ≤ λ_i`, every vertex `x ∈ 𝔛_i(u)` lies in a maximal local clique `D` of `G(𝔛)[𝔛_i(u)]` of size
`|D| ≥ 15 * λ_i / 16 + 2`. -/
private lemma exists_large_local_clique (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    (hMuPos : 1 ≤ cfg.domMu domColor)
    {u x : V} {i : C} (hi : i ∈ cfg.nondomColors domColor) (hx : x ∈ cfg.fiber u i)
    (hLam32 : 32 ≤ cfg.nondomLambda domColor i)
    (hThresh : 64 * cfg.valency i * cfg.domMu domColor ≤ (cfg.nondomLambda domColor i) ^ 2) :
    ∃ D : Finset V,
      x ∈ D ∧
      HomogeneousCoherentConfig.IsMaximalCliqueIn
        (cfg.nondominantGraph domColor hDomSymm) (cfg.fiber u i) D ∧
      15 * cfg.nondomLambda domColor i / 16 + 2 ≤ D.card := by
  classical
  let G := cfg.nondominantGraph domColor hDomSymm
  let U := cfg.fiber u i
  let lam := cfg.nondomLambda domColor i
  let ni := cfg.valency i
  let mu := cfg.domMu domColor
  have hux : cfg.color u x = i := (Finset.mem_filter.1 hx).2
  let S := G.neighborFinset x ∩ U
  have hScard : S.card = lam := cfg.card_local_neighbors_eq_nondomLambda hDomSymm hux
  have hx_not_S : x ∉ S := fun h =>
    G.loopless.irrefl x ((G.mem_neighborFinset x x).1 (Finset.mem_inter.1 h).1)
  let R := U \ insert x S
  have hInsSubU : insert x S ⊆ U :=
    Finset.insert_subset_iff.2 ⟨hx, Finset.inter_subset_right⟩
  have hRcard : R.card + (lam + 1) = ni := by
    have h1 := Finset.card_sdiff_add_card_eq_card hInsSubU
    rw [Finset.card_insert_of_notMem hx_not_S, hScard, cfg.card_fiber u i] at h1
    exact h1
  have hlam_lt_ni : lam < ni := by omega
  have h64mu_lt_lam : 64 * mu < lam := by
    have : 64 * lam * mu < 64 * ni * mu := by nlinarith
    nlinarith
  let bad : V → ℕ := fun y => (S \ insert y (G.neighborFinset y ∩ S)).card
  have hBadEq : ∀ y ∈ S, bad y = (G.neighborFinset y ∩ R).card := by
    intro y hyS
    have hyU : y ∈ U := (Finset.mem_inter.1 hyS).2
    have huy : cfg.color u y = i := (Finset.mem_filter.1 hyU).2
    have hy_deg : (G.neighborFinset y ∩ U).card = lam :=
      cfg.card_local_neighbors_eq_nondomLambda hDomSymm huy
    have hx_in_NyU : x ∈ G.neighborFinset y ∩ U :=
      Finset.mem_inter.2 ⟨(G.mem_neighborFinset y x).2
        ((G.mem_neighborFinset x y).1 (Finset.mem_inter.1 hyS).1).symm, hx⟩
    have hPart : G.neighborFinset y ∩ U =
        insert x ((G.neighborFinset y ∩ S) ∪ (G.neighborFinset y ∩ R)) := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union, R, Finset.mem_sdiff]
      constructor
      · rintro ⟨hyw, hwU⟩
        by_cases hwx : w = x
        · exact Or.inl hwx
        · by_cases hwS : w ∈ S
          · exact Or.inr (Or.inl ⟨hyw, hwS⟩)
          · exact Or.inr (Or.inr ⟨hyw, hwU, by simp [hwx, hwS]⟩)
      · rintro (rfl | ⟨hyw, hwS⟩ | ⟨hyw, hwU, _⟩)
        · exact ⟨(Finset.mem_inter.1 hx_in_NyU).1, hx⟩
        · exact ⟨hyw, (Finset.mem_inter.1 hwS).2⟩
        · exact ⟨hyw, hwU⟩
    have hx_not_union : x ∉ (G.neighborFinset y ∩ S) ∪ (G.neighborFinset y ∩ R) := by
      simp [hx_not_S, R]
    have hDisjSR : Disjoint (G.neighborFinset y ∩ S) (G.neighborFinset y ∩ R) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hw2).2).2
        (Finset.mem_insert_of_mem (Finset.mem_inter.1 hw1).2)
    have hSumLam : 1 + (G.neighborFinset y ∩ S).card + (G.neighborFinset y ∩ R).card = lam := by
      rw [← hy_deg, hPart, Finset.card_insert_of_notMem hx_not_union,
        Finset.card_union_of_disjoint hDisjSR]
      omega
    have hy_not_NyS : y ∉ G.neighborFinset y ∩ S := fun h =>
      G.loopless.irrefl y ((G.mem_neighborFinset y y).1 (Finset.mem_inter.1 h).1)
    have hInsSubS : insert y (G.neighborFinset y ∩ S) ⊆ S :=
      Finset.insert_subset_iff.2 ⟨hyS, Finset.inter_subset_right⟩
    have hBadCard := Finset.card_sdiff_add_card_eq_card hInsSubS
    rw [Finset.card_insert_of_notMem hy_not_NyS, hScard] at hBadCard
    dsimp [bad]
    omega
  have hSumBad_lt : ∑ y ∈ S, bad y < ni * mu := by
    have hSwap : ∑ y ∈ S, (G.neighborFinset y ∩ R).card =
        ∑ z ∈ R, (G.neighborFinset z ∩ S).card := by
      have h1 : ∀ y : V, (G.neighborFinset y ∩ R).card =
          ∑ z ∈ R, (if G.Adj y z then 1 else 0) := by
        intro y
        rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
        refine Finset.sum_congr rfl fun z _ => by simp [G.mem_neighborFinset]
      have h2 : ∀ z : V, (G.neighborFinset z ∩ S).card =
          ∑ y ∈ S, (if G.Adj y z then 1 else 0) := by
        intro z
        rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
        refine Finset.sum_congr rfl fun y _ => by simp [G.mem_neighborFinset, G.adj_comm]
      simp_rw [h1, h2]
      exact Finset.sum_comm
    have hEachR : ∀ z ∈ R, (G.neighborFinset z ∩ S).card ≤ mu - 1 := by
      intro z hzR
      rcases Finset.mem_sdiff.1 hzR with ⟨hzU, hzNot⟩
      have hzx_ne : x ≠ z := fun h => hzNot (h ▸ Finset.mem_insert_self x S)
      have hNotAdj_xz : ¬ G.Adj x z := fun h =>
        hzNot (Finset.mem_insert_of_mem (Finset.mem_inter.2 ⟨(G.mem_neighborFinset x z).2 h, hzU⟩))
      have hDom_xz : cfg.color x z = domColor :=
        (cfg.not_nondominantGraph_adj_iff hDomSymm hzx_ne).1 hNotAdj_xz
      have hMuEq := cfg.card_common_neighbors_of_domColor hDomSymm hDom_xz
      have hu_in_CN : u ∈ G.neighborFinset x ∩ G.neighborFinset z := by
        have hux_adj : G.Adj u x := by rw [cfg.nondominantGraph_adj_iff, hux]; exact hi
        have huz_adj : G.Adj u z := by
          rw [cfg.nondominantGraph_adj_iff, (Finset.mem_filter.1 hzU).2]; exact hi
        exact Finset.mem_inter.2
          ⟨(G.mem_neighborFinset x u).2 hux_adj.symm, (G.mem_neighborFinset z u).2 huz_adj.symm⟩
      have hu_not_S : u ∉ S := by
        intro huS
        have : cfg.color u u = i := (Finset.mem_filter.1 (Finset.mem_inter.1 huS).2).2
        rw [(cfg.color_diag_iff u u).2 rfl] at this
        exact cfg.diagColor_not_mem_nondomColors domColor (this ▸ hi)
      have hSub : G.neighborFinset z ∩ S ⊆ (G.neighborFinset x ∩ G.neighborFinset z).erase u := by
        intro w hw
        rcases Finset.mem_inter.1 hw with ⟨hzw, hwS⟩
        exact Finset.mem_erase.2 ⟨fun hEq => hu_not_S (hEq ▸ hwS),
          Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hwS).1, hzw⟩⟩
      calc
        (G.neighborFinset z ∩ S).card ≤ ((G.neighborFinset x ∩ G.neighborFinset z).erase u).card :=
          Finset.card_le_card hSub
        _ = mu - 1 := by rw [Finset.card_erase_of_mem hu_in_CN, hMuEq]
    calc
      ∑ y ∈ S, bad y = ∑ y ∈ S, (G.neighborFinset y ∩ R).card := Finset.sum_congr rfl hBadEq
      _ = ∑ z ∈ R, (G.neighborFinset z ∩ S).card := hSwap
      _ ≤ ∑ _z ∈ R, (mu - 1) := Finset.sum_le_sum hEachR
      _ = R.card * (mu - 1) := by simp
      _ < ni * mu := by
        have hR_lt : R.card < ni := by omega
        have hle1 : R.card * (mu - 1) ≤ R.card * mu := Nat.mul_le_mul_left _ (Nat.sub_le mu 1)
        have hlt2 : R.card * mu < ni * mu := Nat.mul_lt_mul_of_pos_right hR_lt (by omega)
        exact lt_of_le_of_lt hle1 hlt2
  let Sgood := S.filter (fun y => 4 * bad y ≤ lam)
  let Sbad := S.filter (fun y => lam < 4 * bad y)
  have hGoodBadCard : Sgood.card + Sbad.card = lam := by
    have hdisj : Disjoint Sgood Sbad := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have h1 := (Finset.mem_filter.1 hy1).2
      have h2 := (Finset.mem_filter.1 hy2).2
      omega
    have hunion : Sgood ∪ Sbad = S := by
      ext y
      simp only [Sgood, Sbad, Finset.mem_union, Finset.mem_filter]
      by_cases h : 4 * bad y ≤ lam <;> simp [h, not_le.1]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hScard]
  have hBadCard_bound : 16 * Sbad.card < lam := by
    have h1 : (lam + 1) * Sbad.card ≤ 4 * ∑ y ∈ Sbad, bad y := by
      calc
        (lam + 1) * Sbad.card = ∑ _y ∈ Sbad, (lam + 1) := by simp [mul_comm]
        _ ≤ ∑ y ∈ Sbad, (4 * bad y) :=
          Finset.sum_le_sum fun y hy => (Finset.mem_filter.1 hy).2
        _ = 4 * ∑ y ∈ Sbad, bad y := (Finset.mul_sum ..).symm
    have h2 : ∑ y ∈ Sbad, bad y ≤ ∑ y ∈ S, bad y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    have h3 : 16 * (lam + 1) * Sbad.card < 64 * ni * mu := by nlinarith
    have h4 : 16 * (lam + 1) * Sbad.card < lam * (lam + 1) := by nlinarith
    have h4' : (16 * Sbad.card) * (lam + 1) < lam * (lam + 1) := by linarith
    exact (Nat.mul_lt_mul_right (by omega)).1 h4'
  have hGoodCard_lb : 15 * lam / 16 + 1 ≤ Sgood.card := by omega
  have hCliqGood : HomogeneousCoherentConfig.IsGraphClique G (insert x Sgood) := by
    intro a b ha hb hneAB
    rcases Finset.mem_insert.1 ha with rfl | haG <;>
      rcases Finset.mem_insert.1 hb with rfl | hbG
    · exact False.elim (hneAB rfl)
    · exact (G.mem_neighborFinset a b).1 (Finset.mem_inter.1 (Finset.mem_filter.1 hbG).1).1
    · exact ((G.mem_neighborFinset b a).1 (Finset.mem_inter.1 (Finset.mem_filter.1 haG).1).1).symm
    · by_contra hNotAdj
      have haS : a ∈ S := (Finset.mem_filter.1 haG).1
      have hbS : b ∈ S := (Finset.mem_filter.1 hbG).1
      have habad : 4 * bad a ≤ lam := (Finset.mem_filter.1 haG).2
      have hbbad : 4 * bad b ≤ lam := (Finset.mem_filter.1 hbG).2
      let Aa := insert a (G.neighborFinset a ∩ S)
      let Ab := insert b (G.neighborFinset b ∩ S)
      have haSub : Aa ⊆ S := Finset.insert_subset_iff.2 ⟨haS, Finset.inter_subset_right⟩
      have hbSub : Ab ⊆ S := Finset.insert_subset_iff.2 ⟨hbS, Finset.inter_subset_right⟩
      have haCard : bad a + Aa.card = lam := by
        have := Finset.card_sdiff_add_card_eq_card haSub
        rwa [hScard] at this
      have hbCard : bad b + Ab.card = lam := by
        have := Finset.card_sdiff_add_card_eq_card hbSub
        rwa [hScard] at this
      have hUnionCard : (Aa ∪ Ab).card ≤ lam := by
        rw [← hScard]
        exact Finset.card_le_card (Finset.union_subset haSub hbSub)
      have hInterCard : lam - bad a - bad b ≤ (Aa ∩ Ab).card := by
        have hIE := Finset.card_union_add_card_inter Aa Ab
        omega
      have hInterSubCN : insert u (insert x (Aa ∩ Ab)) ⊆ G.neighborFinset a ∩ G.neighborFinset b := by
        intro w hw
        rcases Finset.mem_insert.1 hw with hwu | hw'
        · subst w
          have hua : G.Adj u a := by
            rw [cfg.nondominantGraph_adj_iff, (Finset.mem_filter.1 (Finset.mem_inter.1 haS).2).2]
            exact hi
          have hub : G.Adj u b := by
            rw [cfg.nondominantGraph_adj_iff, (Finset.mem_filter.1 (Finset.mem_inter.1 hbS).2).2]
            exact hi
          exact Finset.mem_inter.2
            ⟨(G.mem_neighborFinset a u).2 hua.symm, (G.mem_neighborFinset b u).2 hub.symm⟩
        · rcases Finset.mem_insert.1 hw' with hwx | hwAB
          · subst w
            exact Finset.mem_inter.2
              ⟨(G.mem_neighborFinset a x).2 ((G.mem_neighborFinset x a).1 (Finset.mem_inter.1 haS).1).symm,
               (G.mem_neighborFinset b x).2 ((G.mem_neighborFinset x b).1 (Finset.mem_inter.1 hbS).1).symm⟩
          · rcases Finset.mem_inter.1 hwAB with ⟨hwa, hwb⟩
            have hwa' : w ∈ G.neighborFinset a ∩ S := by
              rcases Finset.mem_insert.1 hwa with hwa_eq | h'
              · subst w
                rcases Finset.mem_insert.1 hwb with hwb_eq | h''
                · exact False.elim (hneAB hwb_eq)
                · exact False.elim (hNotAdj ((G.mem_neighborFinset b a).1 (Finset.mem_inter.1 h'').1).symm)
              · exact h'
            have hwb' : w ∈ G.neighborFinset b ∩ S := by
              rcases Finset.mem_insert.1 hwb with hwb_eq | h'
              · subst w
                exact False.elim (hNotAdj ((G.mem_neighborFinset a b).1 (Finset.mem_inter.1 hwa').1))
              · exact h'
            exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hwa').1, (Finset.mem_inter.1 hwb').1⟩
      have hu_not_U : u ∉ U := by
        intro huU
        have : cfg.color u u = i := (Finset.mem_filter.1 huU).2
        rw [(cfg.color_diag_iff u u).2 rfl] at this
        exact cfg.diagColor_not_mem_nondomColors domColor (this ▸ hi)
      have hu_ne_x : u ≠ x := fun h => hu_not_U (h ▸ hx)
      have hx_not_AB : x ∉ Aa ∩ Ab := fun h => hx_not_S (haSub (Finset.mem_inter.1 h).1)
      have hu_not_ins : u ∉ insert x (Aa ∩ Ab) := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hu_ne_x, fun h => hu_not_U ((Finset.mem_inter.1 (haSub (Finset.mem_inter.1 h).1)).2)⟩
      have hDomAB : cfg.color a b = domColor :=
        (cfg.not_nondominantGraph_adj_iff hDomSymm hneAB).1 hNotAdj
      have hMuAB := cfg.card_common_neighbors_of_domColor hDomSymm hDomAB
      have hCardLe := Finset.card_le_card hInterSubCN
      rw [Finset.card_insert_of_notMem hu_not_ins, Finset.card_insert_of_notMem hx_not_AB,
        hMuAB] at hCardLe
      omega
  have hInsSubU' : insert x Sgood ⊆ U :=
    Finset.insert_subset_iff.2 ⟨hx, (Finset.filter_subset _ _).trans Finset.inter_subset_right⟩
  have hx_not_Sgood : x ∉ Sgood := fun h => hx_not_S (Finset.mem_filter.1 h).1
  rcases HomogeneousCoherentConfig.exists_maximalCliqueIn_superset G U (insert x Sgood)
      hInsSubU' hCliqGood with ⟨D, hSubD, hMaxD⟩
  refine ⟨D, hSubD (Finset.mem_insert_self x Sgood), hMaxD, ?_⟩
  have hInsCard : (insert x Sgood).card = Sgood.card + 1 :=
    Finset.card_insert_of_notMem hx_not_Sgood
  have hLeD := Finset.card_le_card hSubD
  omega

/-- The canonical `{i}`-local clique partition of `𝔛_i(u)`: maximal cliques of `G(𝔛)[𝔛_i(u)]` of
size `> 3 * λ_i / 4`. -/
noncomputable def localCliques (cfg : HomogeneousCoherentConfig V C)
    (domColor : C) (hDomSymm : cfg.transpose domColor = domColor) (u : V) (i : C) :
    Finset (Finset V) := by
  classical
  exact (cfg.fiber u i).powerset.filter (fun D =>
    HomogeneousCoherentConfig.IsMaximalCliqueIn
      (cfg.nondominantGraph domColor hDomSymm) (cfg.fiber u i) D ∧
    3 * cfg.nondomLambda domColor i < 4 * D.card)

lemma localCliques_partition (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    (hMuPos : 1 ≤ cfg.domMu domColor) (u : V) {i : C} (hi : i ∈ cfg.nondomColors domColor)
    (hLam32 : 32 ≤ cfg.nondomLambda domColor i)
    (hThresh : 64 * cfg.valency i * cfg.domMu domColor ≤ (cfg.nondomLambda domColor i) ^ 2) :
    (∀ D ∈ localCliques cfg domColor hDomSymm u i,
      HomogeneousCoherentConfig.IsMaximalCliqueIn
        (cfg.nondominantGraph domColor hDomSymm) (cfg.fiber u i) D ∧
      15 * cfg.nondomLambda domColor i / 16 + 2 ≤ D.card) ∧
    Set.PairwiseDisjoint (localCliques cfg domColor hDomSymm u i : Set (Finset V)) id ∧
    (localCliques cfg domColor hDomSymm u i).biUnion id = cfg.fiber u i ∧
    15 * cfg.nondomLambda domColor i * (localCliques cfg domColor hDomSymm u i).card <
      16 * cfg.valency i := by
  classical
  let G := cfg.nondominantGraph domColor hDomSymm
  let P := localCliques cfg domColor hDomSymm u i
  let lam := cfg.nondomLambda domColor i
  let ni := cfg.valency i
  let mu := cfg.domMu domColor
  have hlam_lt_ni : lam < ni := by
    have : Nonempty V := ⟨u⟩
    exact cfg.nondomLambda_lt_valency hDomSymm i
  have h64mu_lt_lam : 64 * mu < lam := by
    have : 64 * lam * mu < 64 * ni * mu := by nlinarith
    nlinarith
  have hCover : ∀ x ∈ cfg.fiber u i,
      ∃ D ∈ P, x ∈ D ∧ 15 * lam / 16 + 2 ≤ D.card := by
    intro x hx
    rcases exists_large_local_clique cfg hDomSymm hMuPos hi hx hLam32 hThresh
      with ⟨D, hxD, hMaxD, hCardD⟩
    have hDP : D ∈ P := by
      unfold P localCliques
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hMaxD.1, hMaxD, ?_⟩
      omega
    exact ⟨D, hDP, hxD, hCardD⟩
  have hDisj : Set.PairwiseDisjoint (P : Set (Finset V)) id := by
    intro D₁ hD₁ D₂ hD₂ hne12
    change Disjoint D₁ D₂
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    unfold P localCliques at hD₁ hD₂
    rcases Finset.mem_filter.1 hD₁ with ⟨_, hMax1, hGt1⟩
    rcases Finset.mem_filter.1 hD₂ with ⟨_, hMax2, hGt2⟩
    have hInterLt := local_maximal_cliques_inter_lt_mu cfg hDomSymm u {i}
      (Finset.singleton_subset_iff.2 hi)
      (by simpa using hMax1) (by simpa using hMax2) hne12
    have hux : cfg.color u x = i := (Finset.mem_filter.1 (hMax1.1 hx1)).2
    have hDeg := cfg.card_local_neighbors_eq_nondomLambda hDomSymm hux
    have hSubNx : (D₁ ∪ D₂).erase x ⊆ G.neighborFinset x ∩ cfg.fiber u i := by
      intro w hw
      rcases Finset.mem_erase.1 hw with ⟨hwx, hwU⟩
      rcases Finset.mem_union.1 hwU with hw1 | hw2
      · exact Finset.mem_inter.2
          ⟨(G.mem_neighborFinset x w).2 (hMax1.2.1 hx1 hw1 hwx.symm), hMax1.1 hw1⟩
      · exact Finset.mem_inter.2
          ⟨(G.mem_neighborFinset x w).2 (hMax2.2.1 hx2 hw2 hwx.symm), hMax2.1 hw2⟩
    have hCardLe := (Finset.card_le_card hSubNx).trans (le_of_eq hDeg)
    have hx_in_U : x ∈ D₁ ∪ D₂ := Finset.mem_union.2 (Or.inl hx1)
    rw [Finset.card_erase_of_mem hx_in_U] at hCardLe
    have hIE := Finset.card_union_add_card_inter D₁ D₂
    omega
  have hBiUnion : P.biUnion id = cfg.fiber u i := by
    ext x
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨D, hDP, hxD⟩
      unfold P localCliques at hDP
      exact (Finset.mem_filter.1 hDP).2.1.1 hxD
    · intro hx
      rcases hCover x hx with ⟨D, hDP, hxD, _⟩
      exact ⟨D, hDP, hxD⟩
  have hAllLarge : ∀ D ∈ P,
      HomogeneousCoherentConfig.IsMaximalCliqueIn G (cfg.fiber u i) D ∧
      15 * lam / 16 + 2 ≤ D.card := by
    intro D hDP
    unfold P localCliques at hDP
    rcases Finset.mem_filter.1 hDP with ⟨_, hMaxD, hGt⟩
    have hDpos : 0 < D.card := by omega
    rcases Finset.card_pos.1 hDpos with ⟨x, hxD⟩
    rcases hCover x (hMaxD.1 hxD) with ⟨D', hD'P, hxD', hCardD'⟩
    have hEq : D = D' := by
      by_contra hne
      exact Finset.disjoint_left.1 (hDisj hDP hD'P hne) hxD hxD'
    exact ⟨hMaxD, hEq ▸ hCardD'⟩
  have hCountBound : 15 * lam * P.card < 16 * ni := by
    have hSumEq : ∑ D ∈ P, D.card = ni := by
      dsimp [ni]
      rw [← cfg.card_fiber u i, ← hBiUnion, Finset.card_biUnion hDisj]
      rfl
    have hPpos : 1 ≤ P.card := by
      have hposF : 0 < (cfg.fiber u i).card := by
        rw [cfg.card_fiber u i]; exact cfg.valency_pos i
      rcases Finset.card_pos.1 hposF with ⟨x, hx⟩
      rcases hCover x hx with ⟨D, hDP, _, _⟩
      exact Finset.one_le_card.2 ⟨D, hDP⟩
    have hSumLB : P.card * (15 * lam / 16 + 2) ≤ ni := by
      calc
        P.card * (15 * lam / 16 + 2) = ∑ _D ∈ P, (15 * lam / 16 + 2) := by simp
        _ ≤ ∑ D ∈ P, D.card := Finset.sum_le_sum fun D hD => (hAllLarge D hD).2
        _ = ni := hSumEq
    have hDiv : 15 * lam < 16 * (15 * lam / 16 + 2) := by omega
    have hMul := Nat.mul_lt_mul_of_pos_left hDiv (show 0 < P.card by omega)
    nlinarith
  exact ⟨hAllLarge, hDisj, hBiUnion, hCountBound⟩

/-- Triple-counting bound between two nondominant fibers `𝔛_a(u)` and `𝔛_b(u)` (finite form of
Sun & Wilmes Lemma 4.6). -/
private lemma triple_count_bound (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    (u : V) {a b : C}
    {γ : ℕ} (hγ : ∀ z ∈ cfg.fiber u b,
      ((cfg.nondominantGraph domColor hDomSymm).neighborFinset z ∩ cfg.fiber u a).card = γ) :
    cfg.valency b * (γ * (γ - (cfg.nondomLambda domColor a + 1))) ≤
      (cfg.valency a) ^ 2 * cfg.domMu domColor := by
  classical
  let G := cfg.nondominantGraph domColor hDomSymm
  let Fa := cfg.fiber u a
  let Fb := cfg.fiber u b
  let T := (Fb ×ˢ (Fa ×ˢ Fa)).filter (fun t : V × V × V =>
    t.2.1 ≠ t.2.2 ∧ ¬ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2)
  have hLower : cfg.valency b * (γ * (γ - (cfg.nondomLambda domColor a + 1))) ≤ T.card := by
    have hFibZ : ∀ z ∈ Fb,
        γ * (γ - (cfg.nondomLambda domColor a + 1)) ≤
          ((Fa ×ˢ Fa).filter (fun p : V × V =>
            p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ G.Adj z p.1 ∧ G.Adj z p.2)).card := by
      intro z hz
      let Az := G.neighborFinset z ∩ Fa
      have hAz : Az.card = γ := hγ z hz
      have hSub : (Az.biUnion (fun x =>
          (Az \ insert x (G.neighborFinset x ∩ Fa)).map
            ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩)) ⊆
          (Fa ×ˢ Fa).filter (fun p : V × V =>
            p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ G.Adj z p.1 ∧ G.Adj z p.2) := by
        intro p hp
        rcases Finset.mem_biUnion.1 hp with ⟨x, hxAz, hpm⟩
        rcases Finset.mem_map.1 hpm with ⟨y, hyDiff, rfl⟩
        rcases Finset.mem_sdiff.1 hyDiff with ⟨hyAz, hyNot⟩
        rcases Finset.mem_inter.1 hxAz with ⟨hzx, hxFa⟩
        rcases Finset.mem_inter.1 hyAz with ⟨hzy, hyFa⟩
        have hxy_ne : x ≠ y := fun h => hyNot (h ▸ Finset.mem_insert_self x _)
        have hxy_na : ¬ G.Adj x y := fun h =>
          hyNot (Finset.mem_insert_of_mem (Finset.mem_inter.2 ⟨(G.mem_neighborFinset x y).2 h, hyFa⟩))
        exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hxFa, hyFa⟩,
          hxy_ne, hxy_na, (G.mem_neighborFinset z x).1 hzx, (G.mem_neighborFinset z y).1 hzy⟩
      have hpdisj : Set.PairwiseDisjoint (Az : Set V)
          (fun x => (Az \ insert x (G.neighborFinset x ∩ Fa)).map
            ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        rcases Finset.mem_map.1 hp₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_map.1 hp₂ with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm
      calc
        γ * (γ - (cfg.nondomLambda domColor a + 1))
            = ∑ _x ∈ Az, (γ - (cfg.nondomLambda domColor a + 1)) := by
              rw [Finset.sum_const, smul_eq_mul, hAz]
        _ ≤ ∑ x ∈ Az, ((Az \ insert x (G.neighborFinset x ∩ Fa)).map
              ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩).card := by
          refine Finset.sum_le_sum fun x hxAz => ?_
          rw [Finset.card_map]
          have hxFa : x ∈ Fa := (Finset.mem_inter.1 hxAz).2
          have hux : cfg.color u x = a := (Finset.mem_filter.1 hxFa).2
          have hLamX := cfg.card_local_neighbors_eq_nondomLambda hDomSymm hux
          have hInsCard : (insert x (G.neighborFinset x ∩ Fa)).card ≤
              cfg.nondomLambda domColor a + 1 :=
            (Finset.card_insert_le _ _).trans (by rw [hLamX])
          have hDiff := Finset.card_sdiff (s := insert x (G.neighborFinset x ∩ Fa)) (t := Az)
          have hInterLe : (insert x (G.neighborFinset x ∩ Fa) ∩ Az).card ≤
              cfg.nondomLambda domColor a + 1 :=
            (Finset.card_le_card Finset.inter_subset_left).trans hInsCard
          rw [hAz] at hDiff
          omega
        _ = (Az.biUnion (fun x => (Az \ insert x (G.neighborFinset x ∩ Fa)).map
              ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩)).card :=
          (Finset.card_biUnion hpdisj).symm
        _ ≤ _ := Finset.card_le_card hSub
    have hT_eq : T.card = ∑ z ∈ Fb,
        ((Fa ×ˢ Fa).filter (fun p : V × V =>
          p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ G.Adj z p.1 ∧ G.Adj z p.2)).card := by
      have hBi : T = Fb.biUnion (fun z =>
          ((Fa ×ˢ Fa).filter (fun p : V × V =>
            p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ G.Adj z p.1 ∧ G.Adj z p.2)).map
            ⟨fun p => (z, p), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨z, x, y⟩
        simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨⟨hz, hxy⟩, hrest⟩
          exact ⟨z, hz, (x, y), ⟨hxy, hrest⟩, rfl⟩
        · rintro ⟨z', hz', ⟨x', y'⟩, ⟨hxy', hrest'⟩, hEq⟩
          rcases Prod.mk.inj hEq with ⟨rfl, hpair⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          exact ⟨⟨hz', hxy'⟩, hrest'⟩
      have hdisj : Set.PairwiseDisjoint (Fb : Set V)
          (fun z => ((Fa ×ˢ Fa).filter (fun p : V × V =>
            p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ G.Adj z p.1 ∧ G.Adj z p.2)).map
            ⟨fun p => (z, p), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        intro z₁ _ z₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        rcases Finset.mem_map.1 ht₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_map.1 ht₂ with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm
      rw [hBi, Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun z _ => Finset.card_map _
    rw [hT_eq]
    calc
      cfg.valency b * (γ * (γ - (cfg.nondomLambda domColor a + 1)))
          = ∑ _z ∈ Fb, (γ * (γ - (cfg.nondomLambda domColor a + 1))) := by
            rw [Finset.sum_const, smul_eq_mul, cfg.card_fiber u b]
      _ ≤ _ := Finset.sum_le_sum hFibZ
  have hUpper : T.card ≤ (cfg.valency a) ^ 2 * cfg.domMu domColor := by
    let Pbad := (Fa ×ˢ Fa).filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)
    have hSub : T ⊆ Pbad.biUnion (fun p =>
        (G.neighborFinset p.1 ∩ G.neighborFinset p.2).map
          ⟨fun z => (z, p), fun _ _ h => (Prod.mk.inj h).1⟩) := by
      intro ⟨z, x, y⟩ ht
      rcases Finset.mem_filter.1 ht with ⟨hmem, hne, hna, hzx, hzy⟩
      rcases Finset.mem_product.1 hmem with ⟨_, hxyFa⟩
      refine Finset.mem_biUnion.2 ⟨(x, y), Finset.mem_filter.2 ⟨hxyFa, hne, hna⟩, ?_⟩
      exact Finset.mem_map.2 ⟨z, Finset.mem_inter.2
        ⟨(G.mem_neighborFinset x z).2 hzx.symm, (G.mem_neighborFinset y z).2 hzy.symm⟩, rfl⟩
    calc
      T.card ≤ ∑ p ∈ Pbad, ((G.neighborFinset p.1 ∩ G.neighborFinset p.2).map
            ⟨fun z => (z, p), fun _ _ h => (Prod.mk.inj h).1⟩).card :=
        (Finset.card_le_card hSub).trans Finset.card_biUnion_le
      _ = ∑ p ∈ Pbad, cfg.domMu domColor := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.card_map]
        rcases Finset.mem_filter.1 hp with ⟨_, hne, hna⟩
        exact cfg.card_common_neighbors_of_domColor hDomSymm
          ((cfg.not_nondominantGraph_adj_iff hDomSymm hne).1 hna)
      _ = Pbad.card * cfg.domMu domColor := by simp
      _ ≤ (Fa ×ˢ Fa).card * cfg.domMu domColor :=
        Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
      _ = (cfg.valency a) ^ 2 * cfg.domMu domColor := by
        rw [Finset.card_product, cfg.card_fiber u a, sq]
  exact hLower.trans hUpper

/-- Set of emergent global lines of `G(𝔛)`: maximal cliques of `G(𝔛)` on `V` of size strictly
greater than `7 * lam_min / 8 + 1`. -/
noncomputable def emergentLines (cfg : HomogeneousCoherentConfig V C)
    (domColor : C) (hDomSymm : cfg.transpose domColor = domColor) (lam_min : ℕ) :
    Finset (Finset V) := by
  classical
  exact (Finset.univ : Finset V).powerset.filter (fun K =>
    HomogeneousCoherentConfig.IsMaximalCliqueIn
      (cfg.nondominantGraph domColor hDomSymm) Finset.univ K ∧
    7 * lam_min / 8 + 1 < K.card)

/-- Cross-fiber clique completion: if `A ∈ localCliques u a` (`a ≠ b` in `J`) and every vertex of
`𝔛_a(u)` has at least `15 * λ_b / 16 + 2` neighbors in `𝔛_b(u)`, then there exists a local clique
`Dstar ∈ localCliques u b` completely adjacent to `A`. -/
private lemma exists_complete_cross_localClique (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    {lam_min : ℕ}
    (hMuPos : 1 ≤ cfg.domMu domColor)
    (hLamMin : 32 ≤ lam_min)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (hLocal : 64 * cfg.nondomDeg domColor * cfg.domMu domColor ≤ lam_min ^ 2)
    (u : V) {a b : C} (ha : a ∈ cfg.nondomColors domColor) (hb : b ∈ cfg.nondomColors domColor)
    (hab : a ≠ b)
    {A : Finset V} (hAP : A ∈ localCliques cfg domColor hDomSymm u a)
    (hCrossLB : 15 * cfg.nondomLambda domColor b / 16 + 2 ≤
      ∑ k ∈ cfg.nondomColors domColor, cfg.p a b k) :
    ∃ Dstar ∈ localCliques cfg domColor hDomSymm u b,
      ∀ z ∈ A, ∀ x ∈ Dstar, (cfg.nondominantGraph domColor hDomSymm).Adj z x := by
  classical
  let G := cfg.nondominantGraph domColor hDomSymm
  let J := cfg.nondomColors domColor
  let rho := cfg.nondomDeg domColor
  let mu := cfg.domMu domColor
  let lam_a := cfg.nondomLambda domColor a
  let lam_b := cfg.nondomLambda domColor b
  have hla_min : lam_min ≤ lam_a := hLamLB a ha
  have hlb_min : lam_min ≤ lam_b := hLamLB b hb
  have hThresh_a : 64 * cfg.valency a * mu ≤ lam_a ^ 2 := by
    have hva : cfg.valency a ≤ rho :=
      Finset.single_le_sum (f := cfg.valency) (fun _ _ => Nat.zero_le _) ha
    calc
      64 * cfg.valency a * mu ≤ 64 * rho * mu :=
        Nat.mul_le_mul_right mu (Nat.mul_le_mul_left 64 hva)
      _ ≤ lam_min ^ 2 := hLocal
      _ ≤ lam_a ^ 2 := Nat.pow_le_pow_left hla_min 2
  have hThresh_b : 64 * cfg.valency b * mu ≤ lam_b ^ 2 := by
    have hvb : cfg.valency b ≤ rho :=
      Finset.single_le_sum (f := cfg.valency) (fun _ _ => Nat.zero_le _) hb
    calc
      64 * cfg.valency b * mu ≤ 64 * rho * mu :=
        Nat.mul_le_mul_right mu (Nat.mul_le_mul_left 64 hvb)
      _ ≤ lam_min ^ 2 := hLocal
      _ ≤ lam_b ^ 2 := Nat.pow_le_pow_left hlb_min 2
  have hPartA := localCliques_partition cfg hDomSymm hMuPos u ha
    (hLamMin.trans hla_min) hThresh_a
  have hPartB := localCliques_partition cfg hDomSymm hMuPos u hb
    (hLamMin.trans hlb_min) hThresh_b
  have hMaxA := (hPartA.1 A hAP).1
  have hACard := (hPartA.1 A hAP).2
  have hDisjFib : Disjoint (cfg.fiber u a) (cfg.fiber u b) := by
    rw [Finset.disjoint_left]
    intro v hva hvb
    exact hab ((Finset.mem_filter.1 hva).2.symm.trans (Finset.mem_filter.1 hvb).2)
  let α := ∑ k ∈ J, cfg.p a b k
  have hα_eq : ∀ z ∈ cfg.fiber u a, (G.neighborFinset z ∩ cfg.fiber u b).card = α :=
    fun z hz => cfg.cross_nondom_count_eq hDomSymm (Finset.mem_filter.1 hz).2
  have hEachZ_has_Db : ∀ z ∈ A,
      ∃ D_z ∈ localCliques cfg domColor hDomSymm u b, D_z ⊆ G.neighborFinset z := by
    intro z hzA
    by_contra hNo
    have hSmall : ∀ D ∈ localCliques cfg domColor hDomSymm u b,
        (G.neighborFinset z ∩ D).card ≤ mu - 1 := by
      intro D hD
      have hNotSub : ¬ (D ⊆ G.neighborFinset z) := fun hS => hNo ⟨D, hD, hS⟩
      have hMaxD := (hPartB.1 D hD).1
      have hz_not_D : z ∉ D := fun hzD =>
        Finset.disjoint_left.1 hDisjFib (hMaxA.1 hzA) (hMaxD.1 hzD)
      have hu_not_D : u ∉ D := by
        intro huD
        have : cfg.color u u = b := (Finset.mem_filter.1 (hMaxD.1 huD)).2
        rw [(cfg.color_diag_iff u u).2 rfl] at this
        exact cfg.diagColor_not_mem_nondomColors domColor (this ▸ hb)
      have hz_not_ins : z ∉ insert u D := by
        simp only [Finset.mem_insert, not_or]
        refine ⟨fun hzu => ?_, hz_not_D⟩
        have : cfg.color u u = a := (Finset.mem_filter.1 (hMaxA.1 (hzu ▸ hzA))).2
        rw [(cfg.color_diag_iff u u).2 rfl] at this
        exact cfg.diagColor_not_mem_nondomColors domColor (this ▸ ha)
      have hInsCliq : HomogeneousCoherentConfig.IsGraphClique G (insert u D) := by
        intro x₁ x₂ hx₁ hx₂ hne
        rcases Finset.mem_insert.1 hx₁ with hx₁u | hx₁D <;>
          rcases Finset.mem_insert.1 hx₂ with hx₂u | hx₂D
        · exact False.elim (hne (hx₁u.trans hx₂u.symm))
        · subst x₁
          rw [cfg.nondominantGraph_adj_iff, (Finset.mem_filter.1 (hMaxD.1 hx₂D)).2]; exact hb
        · subst x₂
          exact (by
            rw [cfg.nondominantGraph_adj_iff, (Finset.mem_filter.1 (hMaxD.1 hx₁D)).2]
            exact hb : G.Adj u x₁).symm
        · exact hMaxD.2.1 hx₁D hx₂D hne
      by_contra hgt
      have huz : G.Adj u z := by
        rw [cfg.nondominantGraph_adj_iff, (Finset.mem_filter.1 (hMaxA.1 hzA)).2]; exact ha
      have hSubIns : insert u (G.neighborFinset z ∩ D) ⊆ G.neighborFinset z ∩ insert u D := by
        intro q hq
        rcases Finset.mem_insert.1 hq with hqu | hqD
        · subst q
          exact Finset.mem_inter.2
            ⟨(G.mem_neighborFinset z u).2 huz.symm, Finset.mem_insert_self u D⟩
        · exact Finset.mem_inter.2
            ⟨(Finset.mem_inter.1 hqD).1, Finset.mem_insert_of_mem (Finset.mem_inter.1 hqD).2⟩
      have hu_not_inter : u ∉ G.neighborFinset z ∩ D :=
        fun h => hu_not_D (Finset.mem_inter.1 h).2
      have hGtMu : mu < (G.neighborFinset z ∩ insert u D).card := by
        have := Finset.card_le_card hSubIns
        rw [Finset.card_insert_of_notMem hu_not_inter] at this
        omega
      have hAll := cfg.clique_subset_neighborFinset_of_gt_mu hDomSymm hInsCliq hz_not_ins hGtMu
      exact hNotSub ((Finset.subset_insert u D).trans hAll)
    have hSubBi : G.neighborFinset z ∩ cfg.fiber u b ⊆
        (localCliques cfg domColor hDomSymm u b).biUnion (fun D => G.neighborFinset z ∩ D) := by
      intro q hq
      rcases Finset.mem_inter.1 hq with ⟨hzq, hqF⟩
      rw [← hPartB.2.2.1, Finset.mem_biUnion] at hqF
      rcases hqF with ⟨D, hDP, hqD⟩
      exact Finset.mem_biUnion.2 ⟨D, hDP, Finset.mem_inter.2 ⟨hzq, hqD⟩⟩
    have hCardUB : α ≤ (localCliques cfg domColor hDomSymm u b).card * (mu - 1) := by
      rw [← hα_eq z (hMaxA.1 hzA)]
      calc
        (G.neighborFinset z ∩ cfg.fiber u b).card
            ≤ ∑ D ∈ localCliques cfg domColor hDomSymm u b, (G.neighborFinset z ∩ D).card :=
              (Finset.card_le_card hSubBi).trans Finset.card_biUnion_le
        _ ≤ ∑ _D ∈ localCliques cfg domColor hDomSymm u b, (mu - 1) :=
          Finset.sum_le_sum hSmall
        _ = (localCliques cfg domColor hDomSymm u b).card * (mu - 1) := by simp
    have hCntB := hPartB.2.2.2
    have h1 : 60 * (15 * lam_b * (localCliques cfg domColor hDomSymm u b).card) * mu <
        60 * (16 * cfg.valency b) * mu :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hCntB (by omega)) hMuPos
    have h2 : 900 * lam_b * ((localCliques cfg domColor hDomSymm u b).card * mu) <
        15 * lam_b ^ 2 := by nlinarith [hThresh_b]
    have h3 : (localCliques cfg domColor hDomSymm u b).card * (mu - 1) ≤
        (localCliques cfg domColor hDomSymm u b).card * mu :=
      Nat.mul_le_mul_left _ (Nat.sub_le mu 1)
    have hα16 : 15 * lam_b < 16 * α := by
      change 15 * lam_b / 16 + 2 ≤ α at hCrossLB
      omega
    nlinarith [hlb_min, hLamMin]
  have hExistsDstar : ∃ Dstar ∈ localCliques cfg domColor hDomSymm u b,
      mu ≤ (A.filter (fun z => Dstar ⊆ G.neighborFinset z)).card := by
    by_contra hNoStar
    have hCoverA : A ⊆ (localCliques cfg domColor hDomSymm u b).biUnion
        (fun D => A.filter (fun z => D ⊆ G.neighborFinset z)) := by
      intro z hzA
      rcases hEachZ_has_Db z hzA with ⟨Dz, hDz, hSubz⟩
      exact Finset.mem_biUnion.2 ⟨Dz, hDz, Finset.mem_filter.2 ⟨hzA, hSubz⟩⟩
    have hAUB : A.card ≤ (localCliques cfg domColor hDomSymm u b).card * (mu - 1) := by
      calc
        A.card ≤ ∑ D ∈ localCliques cfg domColor hDomSymm u b,
            (A.filter (fun z => D ⊆ G.neighborFinset z)).card :=
          (Finset.card_le_card hCoverA).trans Finset.card_biUnion_le
        _ ≤ ∑ _D ∈ localCliques cfg domColor hDomSymm u b, (mu - 1) := by
          refine Finset.sum_le_sum fun D hD => ?_
          have : ¬ (mu ≤ (A.filter (fun z => D ⊆ G.neighborFinset z)).card) :=
            fun hge => hNoStar ⟨D, hD, hge⟩
          omega
        _ = (localCliques cfg domColor hDomSymm u b).card * (mu - 1) := by simp
    have hCntB := hPartB.2.2.2
    have hvb : cfg.valency b ≤ rho :=
      Finset.single_le_sum (f := cfg.valency) (fun _ _ => Nat.zero_le _) hb
    have h1 : 15 * lam_min * (localCliques cfg domColor hDomSymm u b).card < 16 * rho := by
      calc
        15 * lam_min * (localCliques cfg domColor hDomSymm u b).card
            ≤ 15 * lam_b * (localCliques cfg domColor hDomSymm u b).card :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15 hlb_min)
        _ < 16 * cfg.valency b := hCntB
        _ ≤ 16 * rho := Nat.mul_le_mul_left 16 hvb
    have h2 : 900 * lam_min * ((localCliques cfg domColor hDomSymm u b).card * mu) <
        15 * lam_min ^ 2 := by nlinarith [hLocal]
    have h3 : (localCliques cfg domColor hDomSymm u b).card * (mu - 1) ≤
        (localCliques cfg domColor hDomSymm u b).card * mu :=
      Nat.mul_le_mul_left _ (Nat.sub_le mu 1)
    have hA16 : 15 * lam_min < 16 * A.card := by
      have : 15 * lam_min / 16 ≤ 15 * lam_a / 16 :=
        Nat.div_le_div_right (c := 16) (Nat.mul_le_mul_left 15 hla_min)
      omega
    nlinarith [hLamMin]
  rcases hExistsDstar with ⟨Dstar, hDstarP, hDstarMu⟩
  have hMaxStar := (hPartB.1 Dstar hDstarP).1
  refine ⟨Dstar, hDstarP, fun z hzA x hxB => ?_⟩
  have hzx_ne : z ≠ x := fun h =>
    Finset.disjoint_left.1 hDisjFib (hMaxA.1 hzA) (h ▸ hMaxStar.1 hxB)
  by_contra hNotAdj
  have hDom : cfg.color z x = domColor :=
    (cfg.not_nondominantGraph_adj_iff hDomSymm hzx_ne).1 hNotAdj
  have hMuEq := cfg.card_common_neighbors_of_domColor hDomSymm hDom
  have huz : G.Adj u z := by
    rw [cfg.nondominantGraph_adj_iff, (Finset.mem_filter.1 (hMaxA.1 hzA)).2]; exact ha
  have hux : G.Adj u x := by
    rw [cfg.nondominantGraph_adj_iff, (Finset.mem_filter.1 (hMaxStar.1 hxB)).2]; exact hb
  let S0 := (A.filter (fun z₀ => Dstar ⊆ G.neighborFinset z₀)).erase z
  have hz_not_filt : z ∉ A.filter (fun z₀ => Dstar ⊆ G.neighborFinset z₀) := by
    intro hmem
    exact hNotAdj ((G.mem_neighborFinset z x).1 ((Finset.mem_filter.1 hmem).2 hxB))
  have hS0_card : mu ≤ S0.card := by
    dsimp [S0]; rwa [Finset.erase_eq_of_notMem hz_not_filt]
  have hu_not_S0 : u ∉ S0 := by
    intro huS0
    have huF : u ∈ cfg.fiber u a :=
      hMaxA.1 (Finset.mem_filter.1 (Finset.erase_subset _ _ huS0)).1
    have : cfg.color u u = a := (Finset.mem_filter.1 huF).2
    rw [(cfg.color_diag_iff u u).2 rfl] at this
    exact cfg.diagColor_not_mem_nondomColors domColor (this ▸ ha)
  have hSubCN : insert u S0 ⊆ G.neighborFinset z ∩ G.neighborFinset x := by
    intro q hq
    rcases Finset.mem_insert.1 hq with hqu | hq0
    · subst q
      exact Finset.mem_inter.2
        ⟨(G.mem_neighborFinset z u).2 huz.symm, (G.mem_neighborFinset x u).2 hux.symm⟩
    · rcases Finset.mem_erase.1 hq0 with ⟨hqz, hqf⟩
      rcases Finset.mem_filter.1 hqf with ⟨hqA, hBsub⟩
      exact Finset.mem_inter.2
        ⟨(G.mem_neighborFinset z q).2 (hMaxA.2.1 hzA hqA hqz.symm),
         (G.mem_neighborFinset x q).2 ((G.mem_neighborFinset q x).1 (hBsub hxB)).symm⟩
  have hle := Finset.card_le_card hSubCN
  rw [Finset.card_insert_of_notMem hu_not_S0, hMuEq] at hle
  omega

/-- Stray-free decomposition of every emergent global line `K ∈ emergentLines` around any `u ∈ K`. -/
lemma emergentLine_stray_free (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    {lam_min : ℕ}
    (hMuPos : 1 ≤ cfg.domMu domColor)
    (hLamMin : 32 ≤ lam_min)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (hLocal : 64 * cfg.nondomDeg domColor * cfg.domMu domColor ≤ lam_min ^ 2)
    {K : Finset V} (hK : K ∈ emergentLines cfg domColor hDomSymm lam_min)
    {u : V} (huK : u ∈ K) :
    (15 * lam_min / 16 + 2 ≤ K.card) ∧
    (∀ i ∈ cfg.nondomColors domColor, ∀ D ∈ localCliques cfg domColor hDomSymm u i,
      (K ∩ D).Nonempty → D ⊆ K) := by
  classical
  let G := cfg.nondominantGraph domColor hDomSymm
  let J := cfg.nondomColors domColor
  let rho := cfg.nondomDeg domColor
  let mu := cfg.domMu domColor
  unfold emergentLines at hK
  rcases Finset.mem_filter.1 hK with ⟨_, hMaxK, hCardK⟩
  have hThresh_i : ∀ i ∈ J, 64 * cfg.valency i * mu ≤ (cfg.nondomLambda domColor i) ^ 2 := by
    intro i hi
    have hvi : cfg.valency i ≤ rho :=
      Finset.single_le_sum (f := cfg.valency) (fun _ _ => Nat.zero_le _) hi
    calc
      64 * cfg.valency i * mu ≤ 64 * rho * mu :=
        Nat.mul_le_mul_right mu (Nat.mul_le_mul_left 64 hvi)
      _ ≤ lam_min ^ 2 := hLocal
      _ ≤ (cfg.nondomLambda domColor i) ^ 2 := Nat.pow_le_pow_left (hLamLB i hi) 2
  have hPart_i : ∀ i ∈ J,
      (∀ D ∈ localCliques cfg domColor hDomSymm u i,
        HomogeneousCoherentConfig.IsMaximalCliqueIn G (cfg.fiber u i) D ∧
        15 * cfg.nondomLambda domColor i / 16 + 2 ≤ D.card) ∧
      Set.PairwiseDisjoint (localCliques cfg domColor hDomSymm u i : Set (Finset V)) id ∧
      (localCliques cfg domColor hDomSymm u i).biUnion id = cfg.fiber u i ∧
      15 * cfg.nondomLambda domColor i * (localCliques cfg domColor hDomSymm u i).card <
        16 * cfg.valency i :=
    fun i hi => localCliques_partition cfg hDomSymm hMuPos u hi
      (hLamMin.trans (hLamLB i hi)) (hThresh_i i hi)
  have hSubOrSmall : ∀ i ∈ J, ∀ D ∈ localCliques cfg domColor hDomSymm u i,
      D ⊆ K ∨ (K ∩ D).card < mu := by
    intro i hi D hD
    by_cases hSub : D ⊆ K
    · exact Or.inl hSub
    · refine Or.inr ?_
      rcases Finset.not_subset.1 hSub with ⟨z, hzD, hzNotK⟩
      by_contra hge
      have hge_mu : mu ≤ (K ∩ D).card := not_lt.1 hge
      have hMaxD := ((hPart_i i hi).1 D hD).1
      have hu_not_D : u ∉ D := by
        intro huD
        have : cfg.color u u = i := (Finset.mem_filter.1 (hMaxD.1 huD)).2
        rw [(cfg.color_diag_iff u u).2 rfl] at this
        exact cfg.diagColor_not_mem_nondomColors domColor (this ▸ hi)
      have hu_not_KD : u ∉ K ∩ D := fun h => hu_not_D (Finset.mem_inter.1 h).2
      have hInsSub : insert u (K ∩ D) ⊆ G.neighborFinset z ∩ K := by
        intro w hw
        rcases Finset.mem_insert.1 hw with hwu | hwKD
        · subst w
          have huz : G.Adj u z := by
            rw [cfg.nondominantGraph_adj_iff, (Finset.mem_filter.1 (hMaxD.1 hzD)).2]; exact hi
          exact Finset.mem_inter.2 ⟨(G.mem_neighborFinset z u).2 huz.symm, huK⟩
        · rcases Finset.mem_inter.1 hwKD with ⟨hwK, hwD⟩
          have hzw_ne : z ≠ w := fun h => hzNotK (h ▸ hwK)
          exact Finset.mem_inter.2 ⟨(G.mem_neighborFinset z w).2 (hMaxD.2.1 hzD hwD hzw_ne), hwK⟩
      have hCardGt : mu < (G.neighborFinset z ∩ K).card := by
        have := Finset.card_le_card hInsSub
        rw [Finset.card_insert_of_notMem hu_not_KD] at this
        omega
      have hAll := cfg.clique_subset_neighborFinset_of_gt_mu hDomSymm hMaxK.2.1 hzNotK hCardGt
      rcases hMaxK.2.2 z (Finset.mem_univ z) hzNotK with ⟨w, hwK, hna⟩
      exact hna ((G.mem_neighborFinset z w).1 (hAll hwK))
  let allD := J.biUnion (fun i => localCliques cfg domColor hDomSymm u i)
  have hAllD_card : 15 * lam_min * allD.card ≤ 16 * rho := by
    calc
      15 * lam_min * allD.card
          ≤ 15 * lam_min * ∑ i ∈ J, (localCliques cfg domColor hDomSymm u i).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ i ∈ J, 15 * lam_min * (localCliques cfg domColor hDomSymm u i).card :=
        Finset.mul_sum ..
      _ ≤ ∑ i ∈ J, 15 * cfg.nondomLambda domColor i *
            (localCliques cfg domColor hDomSymm u i).card := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15 (hLamLB i hi))
      _ ≤ ∑ i ∈ J, 16 * cfg.valency i :=
        Finset.sum_le_sum fun i hi => le_of_lt (hPart_i i hi).2.2.2
      _ = 16 * rho := (Finset.mul_sum ..).symm
  have hK_erase_sub : K.erase u ⊆ allD.biUnion id := by
    intro w hw
    rcases Finset.mem_erase.1 hw with ⟨hwu, hwK⟩
    have huw : G.Adj u w := hMaxK.2.1 huK hwK hwu.symm
    have hi : cfg.color u w ∈ J := huw
    have hwF : w ∈ cfg.fiber u (cfg.color u w) := Finset.mem_filter.2 ⟨Finset.mem_univ w, rfl⟩
    rw [← (hPart_i _ hi).2.2.1, Finset.mem_biUnion] at hwF
    rcases hwF with ⟨D, hDP, hwD⟩
    exact Finset.mem_biUnion.2 ⟨D, Finset.mem_biUnion.2 ⟨cfg.color u w, hi, hDP⟩, hwD⟩
  have hExistsFull : ∃ j ∈ J, ∃ D₁ ∈ localCliques cfg domColor hDomSymm u j, D₁ ⊆ K := by
    by_contra hNone
    have hSmallAll : ∀ D ∈ allD, (K ∩ D).card ≤ mu - 1 := by
      intro D hD
      rcases Finset.mem_biUnion.1 hD with ⟨i, hi, hDP⟩
      rcases hSubOrSmall i hi D hDP with hSub | hLt
      · exact False.elim (hNone ⟨i, hi, D, hDP, hSub⟩)
      · omega
    have hCoverKD : K.erase u ⊆ allD.biUnion (fun D => K ∩ D) := by
      intro w hw
      rcases Finset.mem_biUnion.1 (hK_erase_sub hw) with ⟨D, hD, hwD⟩
      exact Finset.mem_biUnion.2 ⟨D, hD, Finset.mem_inter.2 ⟨(Finset.mem_erase.1 hw).2, hwD⟩⟩
    have hCardEr : (K.erase u).card ≤ allD.card * (mu - 1) := by
      calc
        (K.erase u).card ≤ ∑ D ∈ allD, (K ∩ D).card :=
          (Finset.card_le_card hCoverKD).trans Finset.card_biUnion_le
        _ ≤ ∑ _D ∈ allD, (mu - 1) := Finset.sum_le_sum hSmallAll
        _ = allD.card * (mu - 1) := by simp
    have hStraySmall : 60 * (allD.card * (mu - 1)) ≤ lam_min := by
      have h1 : 60 * (15 * lam_min * allD.card) * mu ≤ 60 * (16 * rho) * mu :=
        Nat.mul_le_mul_right mu (Nat.mul_le_mul_left 60 hAllD_card)
      have h3 : 900 * lam_min * (allD.card * mu) ≤ 15 * lam_min ^ 2 := by nlinarith [hLocal]
      have h4 : allD.card * (mu - 1) ≤ allD.card * mu := Nat.mul_le_mul_left _ (Nat.sub_le mu 1)
      nlinarith [hLamMin]
    rw [Finset.card_erase_of_mem huK] at hCardEr
    omega
  rcases hExistsFull with ⟨j, hjJ, D₁, hD₁P, hD₁SubK⟩
  have hCardLB : 15 * lam_min / 16 + 2 ≤ K.card := by
    have hu_not_D₁ : u ∉ D₁ := by
      intro huD₁
      have : cfg.color u u = j := (Finset.mem_filter.1 (((hPart_i j hjJ).1 D₁ hD₁P).1.1 huD₁)).2
      rw [(cfg.color_diag_iff u u).2 rfl] at this
      exact cfg.diagColor_not_mem_nondomColors domColor (this ▸ hjJ)
    have hInsSub : insert u D₁ ⊆ K := Finset.insert_subset_iff.2 ⟨huK, hD₁SubK⟩
    have hD₁Card := ((hPart_i j hjJ).1 D₁ hD₁P).2
    have hLamJ := hLamLB j hjJ
    have h1 := Finset.card_le_card hInsSub
    rw [Finset.card_insert_of_notMem hu_not_D₁] at h1
    have hdiv_mono : 15 * lam_min / 16 ≤ 15 * cfg.nondomLambda domColor j / 16 :=
      Nat.div_le_div_right (c := 16) (Nat.mul_le_mul_left 15 hLamJ)
    omega
  refine ⟨hCardLB, ?_⟩
  have hCrossAdj : ∀ ℓ ∈ J, ∀ D' ∈ localCliques cfg domColor hDomSymm u ℓ,
      (K ∩ D').Nonempty → ∀ z' ∈ D', ∀ x ∈ D₁, z' ≠ x → G.Adj z' x := by
    intro ℓ hℓJ D' hD'P hKD'
    rcases hKD' with ⟨w, hwKD'⟩
    rcases Finset.mem_inter.1 hwKD' with ⟨hwK, hwD'⟩
    by_cases hjℓ : ℓ = j
    · subst hjℓ
      have hEqD : D' = D₁ := by
        by_contra hneD
        have hMax' := ((hPart_i ℓ hℓJ).1 D' hD'P).1
        have hMax1 := ((hPart_i ℓ hℓJ).1 D₁ hD₁P).1
        have hwNot1 : w ∉ D₁ := fun hw1 =>
          Finset.disjoint_left.1 ((hPart_i ℓ hℓJ).2.1 hD'P hD₁P hneD) hwD' hw1
        rcases hMax1.2.2 w (hMax'.1 hwD') hwNot1 with ⟨x, hx1, hna⟩
        have hwx_ne : w ≠ x := fun h => hwNot1 (h ▸ hx1)
        exact hna (hMaxK.2.1 hwK (hD₁SubK hx1) hwx_ne)
      subst hEqD
      intro z' hz' x hx hne
      exact ((hPart_i ℓ hℓJ).1 D' hD'P).1.2.1 hz' hx hne
    · have hDisjFib : Disjoint (cfg.fiber u ℓ) (cfg.fiber u j) := by
        rw [Finset.disjoint_left]
        intro v hvℓ hvj
        exact hjℓ ((Finset.mem_filter.1 hvℓ).2.symm.trans (Finset.mem_filter.1 hvj).2)
      have hMax' := ((hPart_i ℓ hℓJ).1 D' hD'P).1
      have hMax1 := ((hPart_i j hjJ).1 D₁ hD₁P).1
      have hD'Card := ((hPart_i ℓ hℓJ).1 D' hD'P).2
      have hD₁Card := ((hPart_i j hjJ).1 D₁ hD₁P).2
      let lam_j := cfg.nondomLambda domColor j
      let lam_ℓ := cfg.nondomLambda domColor ℓ
      let α := ∑ k ∈ J, cfg.p ℓ j k
      have hα_eq : ∀ z ∈ cfg.fiber u ℓ, (G.neighborFinset z ∩ cfg.fiber u j).card = α :=
        fun z hz => cfg.cross_nondom_count_eq hDomSymm (Finset.mem_filter.1 hz).2
      have hD₁_sub_Nw : D₁ ⊆ G.neighborFinset w ∩ cfg.fiber u j := by
        intro x hx1
        have hwx_ne : w ≠ x := fun h =>
          Finset.disjoint_left.1 hDisjFib (hMax'.1 hwD') (h ▸ hMax1.1 hx1)
        exact Finset.mem_inter.2 ⟨(G.mem_neighborFinset w x).2 (hMaxK.2.1 hwK (hD₁SubK hx1) hwx_ne),
          hMax1.1 hx1⟩
      have hα_lb : 15 * lam_j / 16 + 2 ≤ α := by
        rw [← hα_eq w (hMax'.1 hwD')]
        exact hD₁Card.trans (Finset.card_le_card hD₁_sub_Nw)
      rcases exists_complete_cross_localClique cfg hDomSymm hMuPos hLamMin hLamLB hLocal
          u hℓJ hjJ hjℓ hD'P hα_lb with ⟨Dstar, hDstarP, hAllD'_Dstar⟩
      have hMaxStar := ((hPart_i j hjJ).1 Dstar hDstarP).1
      by_cases hValCmp : cfg.valency j < cfg.valency ℓ
      · have hTriple := triple_count_bound cfg hDomSymm u (a := j) (b := ℓ) hα_eq
        have hEqStar1 : Dstar = D₁ := by
          by_contra hneStar
          have hDisjS1 : Disjoint Dstar D₁ := (hPart_i j hjJ).2.1 hDstarP hD₁P hneStar
          have hSubBoth : Dstar ∪ D₁ ⊆ G.neighborFinset w ∩ cfg.fiber u j := by
            refine Finset.union_subset ?_ hD₁_sub_Nw
            intro x hxs
            exact Finset.mem_inter.2
              ⟨(G.mem_neighborFinset w x).2 (hAllD'_Dstar w hwD' x hxs), hMaxStar.1 hxs⟩
          have hα_big : 2 * (15 * lam_j / 16 + 2) ≤ α := by
            rw [← hα_eq w (hMax'.1 hwD')]
            have h1 := Finset.card_le_card hSubBoth
            rw [Finset.card_union_of_disjoint hDisjS1] at h1
            have hCardS := ((hPart_i j hjJ).1 Dstar hDstarP).2
            omega
          have hThreshJ := hThresh_i j hjJ
          have hMul : cfg.valency ℓ * (64 * (α * (α - (lam_j + 1)))) ≤
              cfg.valency ℓ * lam_j ^ 2 := by
            calc
              cfg.valency ℓ * (64 * (α * (α - (lam_j + 1))))
                  = 64 * (cfg.valency ℓ * (α * (α - (lam_j + 1)))) := by ring
              _ ≤ 64 * ((cfg.valency j) ^ 2 * mu) := Nat.mul_le_mul_left 64 hTriple
              _ = cfg.valency j * (64 * cfg.valency j * mu) := by ring
              _ ≤ cfg.valency j * lam_j ^ 2 := Nat.mul_le_mul_left _ hThreshJ
              _ ≤ cfg.valency ℓ * lam_j ^ 2 := Nat.mul_le_mul_right _ (le_of_lt hValCmp)
          have hValPos : 0 < cfg.valency ℓ := cfg.valency_pos ℓ
          have h64α : 64 * (α * (α - (lam_j + 1))) ≤ lam_j ^ 2 :=
            (Nat.mul_le_mul_left_iff hValPos).1 hMul
          have hlj32 : 32 ≤ lam_j := hLamMin.trans (hLamLB j hjJ)
          have hSub16 : 13 * lam_j ≤ 16 * (α - (lam_j + 1)) := by omega
          have hα8 : 15 * lam_j ≤ 8 * α := by omega
          nlinarith
        subst hEqStar1
        intro z' hz' x hx _
        exact hAllD'_Dstar z' hz' x hx
      · have hDstarPos : 0 < Dstar.card := by
          have := ((hPart_i j hjJ).1 Dstar hDstarP).2; omega
        rcases Finset.card_pos.1 hDstarPos with ⟨x₀, hx₀Star⟩
        let β := ∑ k ∈ J, cfg.p j ℓ k
        have hβ_eq : ∀ x ∈ cfg.fiber u j, (G.neighborFinset x ∩ cfg.fiber u ℓ).card = β :=
          fun x hx => cfg.cross_nondom_count_eq hDomSymm (Finset.mem_filter.1 hx).2
        have hD'_sub_Nx₀ : D' ⊆ G.neighborFinset x₀ ∩ cfg.fiber u ℓ := by
          intro z hz'
          exact Finset.mem_inter.2
            ⟨(G.mem_neighborFinset x₀ z).2 (hAllD'_Dstar z hz' x₀ hx₀Star).symm, hMax'.1 hz'⟩
        have hβ_lb : 15 * lam_ℓ / 16 + 2 ≤ β := by
          rw [← hβ_eq x₀ (hMaxStar.1 hx₀Star)]
          exact hD'Card.trans (Finset.card_le_card hD'_sub_Nx₀)
        rcases exists_complete_cross_localClique cfg hDomSymm hMuPos hLamMin hLamLB hLocal
            u hjJ hℓJ (Ne.symm hjℓ) hD₁P hβ_lb with ⟨Dstar2, hDstar2P, hAllD₁_Dstar2⟩
        have hMaxStar2 := ((hPart_i ℓ hℓJ).1 Dstar2 hDstar2P).1
        have hEqD' : D' = Dstar2 := by
          by_contra hneD'
          have hw_not_s2 : w ∉ Dstar2 := fun hws2 =>
            Finset.disjoint_left.1 ((hPart_i ℓ hℓJ).2.1 hD'P hDstar2P hneD') hwD' hws2
          rcases hMaxStar2.2.2 w (hMax'.1 hwD') hw_not_s2 with ⟨z₂, hz₂, hna⟩
          have hwz₂_ne : w ≠ z₂ := fun h => hw_not_s2 (h ▸ hz₂)
          have hDom_wz₂ : cfg.color w z₂ = domColor :=
            (cfg.not_nondominantGraph_adj_iff hDomSymm hwz₂_ne).1 hna
          have hMuEq := cfg.card_common_neighbors_of_domColor hDomSymm hDom_wz₂
          have hu_not_D₁ : u ∉ D₁ := by
            intro hu1
            have : cfg.color u u = j := (Finset.mem_filter.1 (hMax1.1 hu1)).2
            rw [(cfg.color_diag_iff u u).2 rfl] at this
            exact cfg.diagColor_not_mem_nondomColors domColor (this ▸ hjJ)
          have hInsD1_sub : insert u D₁ ⊆ G.neighborFinset w ∩ G.neighborFinset z₂ := by
            intro q hq
            rcases Finset.mem_insert.1 hq with hqu | hq1
            · subst q
              have huw : G.Adj u w := by
                rw [cfg.nondominantGraph_adj_iff, (Finset.mem_filter.1 (hMax'.1 hwD')).2]; exact hℓJ
              have huz₂ : G.Adj u z₂ := by
                rw [cfg.nondominantGraph_adj_iff, (Finset.mem_filter.1 (hMaxStar2.1 hz₂)).2]; exact hℓJ
              exact Finset.mem_inter.2
                ⟨(G.mem_neighborFinset w u).2 huw.symm, (G.mem_neighborFinset z₂ u).2 huz₂.symm⟩
            · have hwx_ne : w ≠ q := fun h =>
                Finset.disjoint_left.1 hDisjFib (hMax'.1 hwD') (h ▸ hMax1.1 hq1)
              exact Finset.mem_inter.2
                ⟨(G.mem_neighborFinset w q).2 (hMaxK.2.1 hwK (hD₁SubK hq1) hwx_ne),
                 (G.mem_neighborFinset z₂ q).2 (hAllD₁_Dstar2 q hq1 z₂ hz₂).symm⟩
          have hle := Finset.card_le_card hInsD1_sub
          rw [Finset.card_insert_of_notMem hu_not_D₁, hMuEq] at hle
          have h64mu : 64 * mu < lam_j := by
            have hlt : lam_j < cfg.valency j := by
              have : Nonempty V := ⟨u⟩
              exact cfg.nondomLambda_lt_valency hDomSymm j
            nlinarith [hThresh_i j hjJ]
          omega
        subst hEqD'
        intro z' hz' x hx _
        exact (hAllD₁_Dstar2 x hx z' hz').symm
  intro i hi D hD hKD
  by_contra hNotSub
  rcases Finset.not_subset.1 hNotSub with ⟨z, hzD, hzNotK⟩
  rcases hMaxK.2.2 z (Finset.mem_univ z) hzNotK with ⟨y, hyK, hna_zy⟩
  have hzy_ne : z ≠ y := fun h => hzNotK (h ▸ hyK)
  have hu_not_D₁ : u ∉ D₁ := by
    intro hu1
    have : cfg.color u u = j := (Finset.mem_filter.1 (((hPart_i j hjJ).1 D₁ hD₁P).1.1 hu1)).2
    rw [(cfg.color_diag_iff u u).2 rfl] at this
    exact cfg.diagColor_not_mem_nondomColors domColor (this ▸ hjJ)
  have huz : G.Adj u z := by
    rw [cfg.nondominantGraph_adj_iff, (Finset.mem_filter.1 (((hPart_i i hi).1 D hD).1.1 hzD)).2]
    exact hi
  by_cases hyu : y = u
  · subst hyu; exact hna_zy huz.symm
  · have hy_er : y ∈ K.erase u := Finset.mem_erase.2 ⟨hyu, hyK⟩
    rcases Finset.mem_biUnion.1 (hK_erase_sub hy_er) with ⟨D₂, hD₂A, hyD₂⟩
    rcases Finset.mem_biUnion.1 hD₂A with ⟨i₂, hi₂, hD₂P⟩
    have hKD₂ : (K ∩ D₂).Nonempty := ⟨y, Finset.mem_inter.2 ⟨hyK, hyD₂⟩⟩
    have hDom_zy : cfg.color z y = domColor :=
      (cfg.not_nondominantGraph_adj_iff hDomSymm hzy_ne).1 hna_zy
    have hMuEq := cfg.card_common_neighbors_of_domColor hDomSymm hDom_zy
    let C0 := insert u ((D₁.erase z).erase y)
    have hSubCN : C0 ⊆ G.neighborFinset z ∩ G.neighborFinset y := by
      intro q hq
      rcases Finset.mem_insert.1 hq with hqu | hq1
      · subst q
        exact Finset.mem_inter.2
          ⟨(G.mem_neighborFinset z u).2 huz.symm,
           (G.mem_neighborFinset y u).2 (hMaxK.2.1 hyK huK hyu)⟩
      · have hqy : q ≠ y := (Finset.mem_erase.1 hq1).1
        have hqz : q ≠ z := (Finset.mem_erase.1 (Finset.mem_erase.1 hq1).2).1
        have hqD₁ : q ∈ D₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hq1).2).2
        exact Finset.mem_inter.2
          ⟨(G.mem_neighborFinset z q).2 (hCrossAdj i hi D hD hKD z hzD q hqD₁ hqz.symm),
           (G.mem_neighborFinset y q).2 (hCrossAdj i₂ hi₂ D₂ hD₂P hKD₂ y hyD₂ q hqD₁ hqy.symm)⟩
    have hu_not_er : u ∉ (D₁.erase z).erase y := fun h =>
      hu_not_D₁ (Finset.erase_subset _ _ (Finset.erase_subset _ _ h))
    have hErCard : D₁.card - 2 ≤ ((D₁.erase z).erase y).card := by
      have hlb1 : D₁.card - 1 ≤ (D₁.erase z).card := Finset.pred_card_le_card_erase
      have hlb2 : (D₁.erase z).card - 1 ≤ ((D₁.erase z).erase y).card :=
        Finset.pred_card_le_card_erase
      omega
    have hD₁Card := ((hPart_i j hjJ).1 D₁ hD₁P).2
    have hlj_min := hLamLB j hjJ
    have hD₁_min : 15 * lam_min / 16 + 2 ≤ D₁.card := by
      have := Nat.div_le_div_right (c := 16) (Nat.mul_le_mul_left 15 hlj_min)
      omega
    have h64mu : 64 * mu < lam_min := by
      have hlt : lam_min < rho := by
        have : Nonempty V := ⟨u⟩
        calc
          lam_min ≤ cfg.nondomLambda domColor i := hLamLB i hi
          _ < cfg.valency i := cfg.nondomLambda_lt_valency hDomSymm i
          _ ≤ rho := Finset.single_le_sum (f := cfg.valency) (fun _ _ => Nat.zero_le _) hi
      nlinarith [hLocal]
    have hle := Finset.card_le_card hSubCN
    dsimp [C0] at hle
    rw [Finset.card_insert_of_notMem hu_not_er, hMuEq] at hle
    omega

end EmergenceProof

/-! ## Partial-Linear-Space Structure and Exact Integer Point-Degree Pinning -/

section GeometryPinning

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

lemma emergentLines_card_ge (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    {lam_min : ℕ}
    (hMuPos : 1 ≤ cfg.domMu domColor)
    (hLamMin : 32 ≤ lam_min)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (hLocal : 64 * cfg.nondomDeg domColor * cfg.domMu domColor ≤ lam_min ^ 2)
    {K : Finset V} (hK : K ∈ emergentLines cfg domColor hDomSymm lam_min) :
    15 * lam_min / 16 + 2 ≤ K.card := by
  classical
  have hKpos : 0 < K.card := by
    have := (Finset.mem_filter.1 hK).2.2
    omega
  rcases Finset.card_pos.1 hKpos with ⟨u, huK⟩
  exact (emergentLine_stray_free cfg hDomSymm hMuPos hLamMin hLamLB hLocal hK huK).1

lemma emergentLines_pair_inter_le_one (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    {lam_min : ℕ}
    (hMuPos : 1 ≤ cfg.domMu domColor)
    (hLamMin : 32 ≤ lam_min)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (hLocal : 64 * cfg.nondomDeg domColor * cfg.domMu domColor ≤ lam_min ^ 2)
    {K₁ K₂ : Finset V}
    (hK₁ : K₁ ∈ emergentLines cfg domColor hDomSymm lam_min)
    (hK₂ : K₂ ∈ emergentLines cfg domColor hDomSymm lam_min)
    (hne : K₁ ≠ K₂) :
    (K₁ ∩ K₂).card ≤ 1 := by
  classical
  let G := cfg.nondominantGraph domColor hDomSymm
  let J := cfg.nondomColors domColor
  let mu := cfg.domMu domColor
  by_contra hgt
  have h1lt : 1 < (K₁ ∩ K₂).card := by omega
  rcases Finset.one_lt_card.1 h1lt with ⟨u, hu12, v, hv12, huv_ne⟩
  rcases Finset.mem_inter.1 hu12 with ⟨hu1, hu2⟩
  rcases Finset.mem_inter.1 hv12 with ⟨hv1, hv2⟩
  have hMax1 := (Finset.mem_filter.1 hK₁).2.1
  have hMax2 := (Finset.mem_filter.1 hK₂).2.1
  have huv_adj : G.Adj u v := hMax1.2.1 hu1 hv1 huv_ne
  let i := cfg.color u v
  have hiJ : i ∈ J := (cfg.nondominantGraph_adj_iff domColor hDomSymm u v).1 huv_adj
  have hvF : v ∈ cfg.fiber u i := Finset.mem_filter.2 ⟨Finset.mem_univ v, rfl⟩
  have hThresh_i : 64 * cfg.valency i * mu ≤ (cfg.nondomLambda domColor i) ^ 2 := by
    have hvi : cfg.valency i ≤ cfg.nondomDeg domColor :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hiJ
    calc
      64 * cfg.valency i * mu ≤ 64 * cfg.nondomDeg domColor * mu :=
        Nat.mul_le_mul_right mu (Nat.mul_le_mul_left 64 hvi)
      _ ≤ lam_min ^ 2 := hLocal
      _ ≤ (cfg.nondomLambda domColor i) ^ 2 := Nat.pow_le_pow_left (hLamLB i hiJ) 2
  have hPart := localCliques_partition cfg hDomSymm hMuPos u hiJ
    (hLamMin.trans (hLamLB i hiJ)) hThresh_i
  have hvBi : v ∈ (localCliques cfg domColor hDomSymm u i).biUnion id := by
    rwa [hPart.2.2.1]
  rcases Finset.mem_biUnion.1 hvBi with ⟨D, hDP, hvD⟩
  have hDSub1 : D ⊆ K₁ :=
    (emergentLine_stray_free cfg hDomSymm hMuPos hLamMin hLamLB hLocal hK₁ hu1).2
      i hiJ D hDP ⟨v, Finset.mem_inter.2 ⟨hv1, hvD⟩⟩
  have hDSub2 : D ⊆ K₂ :=
    (emergentLine_stray_free cfg hDomSymm hMuPos hLamMin hLamLB hLocal hK₂ hu2).2
      i hiJ D hDP ⟨v, Finset.mem_inter.2 ⟨hv2, hvD⟩⟩
  have hDSub12 : D ⊆ K₁ ∩ K₂ := Finset.subset_inter hDSub1 hDSub2
  have hNotSub : ¬ K₁ ⊆ K₂ := by
    intro hSub
    have hNotSub2 : ¬ K₂ ⊆ K₁ := fun hSub2 => hne (Finset.Subset.antisymm hSub hSub2)
    rcases Finset.not_subset.1 hNotSub2 with ⟨z, hz2, hzNot1⟩
    rcases hMax1.2.2 z (Finset.mem_univ z) hzNot1 with ⟨w, hw1, hna⟩
    have hzw_ne : z ≠ w := fun h => hzNot1 (h ▸ hw1)
    exact hna (hMax2.2.1 hz2 (hSub hw1) hzw_ne)
  rcases Finset.not_subset.1 hNotSub with ⟨w, hw1, hwNot2⟩
  rcases hMax2.2.2 w (Finset.mem_univ w) hwNot2 with ⟨z, hz2, hna_wz⟩
  have hwz_ne : w ≠ z := fun h => hwNot2 (h ▸ hz2)
  have hzNot1 : z ∉ K₁ := fun hz1 => hna_wz (hMax1.2.1 hw1 hz1 hwz_ne)
  have hDom_wz : cfg.color w z = domColor :=
    (cfg.not_nondominantGraph_adj_iff hDomSymm hwz_ne).1 hna_wz
  have hMuEq := cfg.card_common_neighbors_of_domColor hDomSymm hDom_wz
  have hSubCN : K₁ ∩ K₂ ⊆ G.neighborFinset w ∩ G.neighborFinset z := by
    intro q hq
    rcases Finset.mem_inter.1 hq with ⟨hq1, hq2⟩
    have hqw : w ≠ q := fun h => hwNot2 (h ▸ hq2)
    have hqz : z ≠ q := fun h => hzNot1 (h ▸ hq1)
    exact Finset.mem_inter.2
      ⟨(G.mem_neighborFinset w q).2 (hMax1.2.1 hw1 hq1 hqw),
       (G.mem_neighborFinset z q).2 (hMax2.2.1 hz2 hq2 hqz)⟩
  have hCardLe := (Finset.card_le_card hDSub12).trans (Finset.card_le_card hSubCN)
  rw [hMuEq] at hCardLe
  have hDCard := (hPart.1 D hDP).2
  have hli := hLamLB i hiJ
  have h64mu : 64 * mu < cfg.nondomLambda domColor i := by
    have : Nonempty V := ⟨u⟩
    have hlt := cfg.nondomLambda_lt_valency hDomSymm i
    nlinarith [hThresh_i]
  omega

lemma exists_emergentLine_of_localClique (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    {lam_min : ℕ}
    (hMuPos : 1 ≤ cfg.domMu domColor)
    (hLamMin : 32 ≤ lam_min)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (hLocal : 64 * cfg.nondomDeg domColor * cfg.domMu domColor ≤ lam_min ^ 2)
    (u : V) {i : C} (hi : i ∈ cfg.nondomColors domColor)
    {D : Finset V} (hD : D ∈ localCliques cfg domColor hDomSymm u i) :
    ∃ K ∈ emergentLines cfg domColor hDomSymm lam_min, u ∈ K ∧ D ⊆ K := by
  classical
  let G := cfg.nondominantGraph domColor hDomSymm
  have hThresh_i : 64 * cfg.valency i * cfg.domMu domColor ≤ (cfg.nondomLambda domColor i) ^ 2 := by
    have hvi : cfg.valency i ≤ cfg.nondomDeg domColor :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    calc
      64 * cfg.valency i * cfg.domMu domColor ≤
          64 * cfg.nondomDeg domColor * cfg.domMu domColor :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hvi)
      _ ≤ lam_min ^ 2 := hLocal
      _ ≤ (cfg.nondomLambda domColor i) ^ 2 := Nat.pow_le_pow_left (hLamLB i hi) 2
  have hPart := localCliques_partition cfg hDomSymm hMuPos u hi
    (hLamMin.trans (hLamLB i hi)) hThresh_i
  have hMaxD := (hPart.1 D hD).1
  have hCardD := (hPart.1 D hD).2
  have hu_not_D : u ∉ D := by
    intro huD
    have : cfg.color u u = i := (Finset.mem_filter.1 (hMaxD.1 huD)).2
    rw [(cfg.color_diag_iff u u).2 rfl] at this
    exact cfg.diagColor_not_mem_nondomColors domColor (this ▸ hi)
  have hInsCliq : HomogeneousCoherentConfig.IsGraphClique G (insert u D) := by
    intro a b ha hb hne
    rcases Finset.mem_insert.1 ha with hau | haD <;>
      rcases Finset.mem_insert.1 hb with hbu | hbD
    · exact False.elim (hne (hau.trans hbu.symm))
    · subst a
      rw [cfg.nondominantGraph_adj_iff, (Finset.mem_filter.1 (hMaxD.1 hbD)).2]; exact hi
    · subst b
      exact (by
        rw [cfg.nondominantGraph_adj_iff, (Finset.mem_filter.1 (hMaxD.1 haD)).2]
        exact hi : G.Adj u a).symm
    · exact hMaxD.2.1 haD hbD hne
  rcases HomogeneousCoherentConfig.exists_maximalCliqueIn_superset G Finset.univ (insert u D)
      (Finset.subset_univ _) hInsCliq with ⟨K, hSubK, hMaxK⟩
  have hKCard : 7 * lam_min / 8 + 1 < K.card := by
    have h1 := Finset.card_le_card hSubK
    rw [Finset.card_insert_of_notMem hu_not_D] at h1
    have h2 : 15 * lam_min / 16 ≤ 15 * cfg.nondomLambda domColor i / 16 :=
      Nat.div_le_div_right (Nat.mul_le_mul_left 15 (hLamLB i hi))
    omega
  refine ⟨K, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ K), hMaxK, hKCard⟩,
    hSubK (Finset.mem_insert_self u D), (Finset.subset_insert u D).trans hSubK⟩

lemma emergentLines_adj_iff (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    {lam_min : ℕ}
    (hMuPos : 1 ≤ cfg.domMu domColor)
    (hLamMin : 32 ≤ lam_min)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (hLocal : 64 * cfg.nondomDeg domColor * cfg.domMu domColor ≤ lam_min ^ 2)
    {u v : V} (hne : u ≠ v) :
    (cfg.nondominantGraph domColor hDomSymm).Adj u v ↔
      ∃ K ∈ emergentLines cfg domColor hDomSymm lam_min, u ∈ K ∧ v ∈ K := by
  classical
  let G := cfg.nondominantGraph domColor hDomSymm
  constructor
  · intro huv
    let i := cfg.color u v
    have hi : i ∈ cfg.nondomColors domColor :=
      (cfg.nondominantGraph_adj_iff domColor hDomSymm u v).1 huv
    have hThresh_i : 64 * cfg.valency i * cfg.domMu domColor ≤ (cfg.nondomLambda domColor i) ^ 2 := by
      have hvi : cfg.valency i ≤ cfg.nondomDeg domColor :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      calc
        64 * cfg.valency i * cfg.domMu domColor ≤
            64 * cfg.nondomDeg domColor * cfg.domMu domColor :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hvi)
        _ ≤ lam_min ^ 2 := hLocal
        _ ≤ (cfg.nondomLambda domColor i) ^ 2 := Nat.pow_le_pow_left (hLamLB i hi) 2
    have hPart := localCliques_partition cfg hDomSymm hMuPos u hi
      (hLamMin.trans (hLamLB i hi)) hThresh_i
    have hvF : v ∈ cfg.fiber u i := Finset.mem_filter.2 ⟨Finset.mem_univ v, rfl⟩
    rw [← hPart.2.2.1] at hvF
    rcases Finset.mem_biUnion.1 hvF with ⟨D, hDP, hvD⟩
    rcases exists_emergentLine_of_localClique cfg hDomSymm hMuPos hLamMin hLamLB hLocal u hi hDP
      with ⟨K, hK, huK, hDK⟩
    exact ⟨K, hK, huK, hDK hvD⟩
  · rintro ⟨K, hK, huK, hvK⟩
    exact (Finset.mem_filter.1 hK).2.1.2.1 huK hvK hne

lemma emergentLine_inter_fiber_mem_localCliques (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    {lam_min : ℕ}
    (hMuPos : 1 ≤ cfg.domMu domColor)
    (hLamMin : 32 ≤ lam_min)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (hLocal : 64 * cfg.nondomDeg domColor * cfg.domMu domColor ≤ lam_min ^ 2)
    {K : Finset V} (hK : K ∈ emergentLines cfg domColor hDomSymm lam_min)
    {u : V} (huK : u ∈ K) {i : C} (hi : i ∈ cfg.nondomColors domColor)
    (hNon : (K ∩ cfg.fiber u i).Nonempty) :
    K ∩ cfg.fiber u i ∈ localCliques cfg domColor hDomSymm u i ∧
    15 * cfg.nondomLambda domColor i / 16 + 2 ≤ (K ∩ cfg.fiber u i).card ∧
    (K ∩ cfg.fiber u i).card ≤ cfg.nondomLambda domColor i + 1 := by
  classical
  let G := cfg.nondominantGraph domColor hDomSymm
  have hThresh_i : 64 * cfg.valency i * cfg.domMu domColor ≤ (cfg.nondomLambda domColor i) ^ 2 := by
    have hvi : cfg.valency i ≤ cfg.nondomDeg domColor :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    calc
      64 * cfg.valency i * cfg.domMu domColor ≤
          64 * cfg.nondomDeg domColor * cfg.domMu domColor :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hvi)
      _ ≤ lam_min ^ 2 := hLocal
      _ ≤ (cfg.nondomLambda domColor i) ^ 2 := Nat.pow_le_pow_left (hLamLB i hi) 2
  have hPart := localCliques_partition cfg hDomSymm hMuPos u hi
    (hLamMin.trans (hLamLB i hi)) hThresh_i
  rcases hNon with ⟨x, hxKF⟩
  rcases Finset.mem_inter.1 hxKF with ⟨hxK, hxF⟩
  have hxBi : x ∈ (localCliques cfg domColor hDomSymm u i).biUnion id := by
    rwa [hPart.2.2.1]
  rcases Finset.mem_biUnion.1 hxBi with ⟨D, hDP, hxD⟩
  have hDK : D ⊆ K :=
    (emergentLine_stray_free cfg hDomSymm hMuPos hLamMin hLamLB hLocal hK huK).2
      i hi D hDP ⟨x, Finset.mem_inter.2 ⟨hxK, hxD⟩⟩
  have hMaxD := (hPart.1 D hDP).1
  have hMaxK := (Finset.mem_filter.1 hK).2.1
  have hEq : K ∩ cfg.fiber u i = D := by
    apply Finset.Subset.antisymm
    · intro y hyKF
      rcases Finset.mem_inter.1 hyKF with ⟨hyK, hyF⟩
      by_contra hyNotD
      rcases hMaxD.2.2 y hyF hyNotD with ⟨w, hwD, hna⟩
      have hyw_ne : y ≠ w := fun h => hyNotD (h ▸ hwD)
      exact hna (hMaxK.2.1 hyK (hDK hwD) hyw_ne)
    · exact Finset.subset_inter hDK hMaxD.1
  rw [hEq]
  refine ⟨hDP, (hPart.1 D hDP).2, ?_⟩
  have hSub : D.erase x ⊆ G.neighborFinset x ∩ cfg.fiber u i := by
    intro y hy
    rcases Finset.mem_erase.1 hy with ⟨hyx, hyD⟩
    exact Finset.mem_inter.2
      ⟨(G.mem_neighborFinset x y).2 (hMaxD.2.1 hxD hyD hyx.symm), hMaxD.1 hyD⟩
  change x ∈ D at hxD
  have hle := Finset.card_le_card hSub
  rw [Finset.card_erase_of_mem hxD,
      cfg.card_local_neighbors_eq_nondomLambda hDomSymm (Finset.mem_filter.1 hxF).2] at hle
  have hpos : 1 ≤ D.card := Finset.one_le_card.2 ⟨x, hxD⟩
  omega

lemma card_linesThrough_inter_fiber_eq (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    {lam_min : ℕ}
    (hMuPos : 1 ≤ cfg.domMu domColor)
    (hLamMin : 32 ≤ lam_min)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (hLocal : 64 * cfg.nondomDeg domColor * cfg.domMu domColor ≤ lam_min ^ 2)
    (u : V) {i : C} (hi : i ∈ cfg.nondomColors domColor) :
    (((emergentLines cfg domColor hDomSymm lam_min).filter (fun K => u ∈ K)).filter
        (fun K => (K ∩ cfg.fiber u i).Nonempty)).card =
      (localCliques cfg domColor hDomSymm u i).card := by
  classical
  let L := emergentLines cfg domColor hDomSymm lam_min
  let Lu_i := (L.filter (fun K => u ∈ K)).filter (fun K => (K ∩ cfg.fiber u i).Nonempty)
  refine Finset.card_bij (fun K _ => K ∩ cfg.fiber u i) ?_ ?_ ?_
  · intro K hK
    rcases Finset.mem_filter.1 hK with ⟨hKu, hNon⟩
    rcases Finset.mem_filter.1 hKu with ⟨hKL, huK⟩
    exact (emergentLine_inter_fiber_mem_localCliques cfg hDomSymm hMuPos hLamMin hLamLB hLocal
      hKL huK hi hNon).1
  · intro K₁ hK₁ K₂ hK₂ hEq
    rcases Finset.mem_filter.1 hK₁ with ⟨hK₁u, hNon₁⟩
    rcases Finset.mem_filter.1 hK₁u with ⟨hK₁L, huK₁⟩
    rcases Finset.mem_filter.1 hK₂ with ⟨hK₂u, _⟩
    rcases Finset.mem_filter.1 hK₂u with ⟨hK₂L, huK₂⟩
    rcases hNon₁ with ⟨x, hx₁⟩
    have hx₂ : x ∈ K₂ ∩ cfg.fiber u i := hEq ▸ hx₁
    have hxu : u ≠ x := by
      intro hux
      subst hux
      have : cfg.color u u = i := (Finset.mem_filter.1 (Finset.mem_inter.1 hx₁).2).2
      rw [(cfg.color_diag_iff u u).2 rfl] at this
      exact cfg.diagColor_not_mem_nondomColors domColor (this ▸ hi)
    by_contra hne
    have hle := emergentLines_pair_inter_le_one cfg hDomSymm hMuPos hLamMin hLamLB hLocal
      hK₁L hK₂L hne
    have hPair : ({u, x} : Finset V) ⊆ K₁ ∩ K₂ := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_inter.2 ⟨huK₁, huK₂⟩
      · exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx₁).1, (Finset.mem_inter.1 hx₂).1⟩
    have h2 := Finset.card_le_card hPair
    rw [Finset.card_pair hxu] at h2
    omega
  · intro D hD
    rcases exists_emergentLine_of_localClique cfg hDomSymm hMuPos hLamMin hLamLB hLocal u hi hD
      with ⟨K, hKL, huK, hDK⟩
    have hThresh_i : 64 * cfg.valency i * cfg.domMu domColor ≤ (cfg.nondomLambda domColor i) ^ 2 := by
      have hvi : cfg.valency i ≤ cfg.nondomDeg domColor :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      calc
        64 * cfg.valency i * cfg.domMu domColor ≤
            64 * cfg.nondomDeg domColor * cfg.domMu domColor :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hvi)
        _ ≤ lam_min ^ 2 := hLocal
        _ ≤ (cfg.nondomLambda domColor i) ^ 2 := Nat.pow_le_pow_left (hLamLB i hi) 2
    have hPart := localCliques_partition cfg hDomSymm hMuPos u hi
      (hLamMin.trans (hLamLB i hi)) hThresh_i
    have hDF : D ⊆ cfg.fiber u i := (hPart.1 D hD).1.1
    have hDpos : 0 < D.card := by
      have := (hPart.1 D hD).2; omega
    rcases Finset.card_pos.1 hDpos with ⟨x, hxD⟩
    have hNon : (K ∩ cfg.fiber u i).Nonempty :=
      ⟨x, Finset.mem_inter.2 ⟨hDK hxD, hDF hxD⟩⟩
    have hKmem : K ∈ Lu_i :=
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hKL, huK⟩, hNon⟩
    have hKFmem := (emergentLine_inter_fiber_mem_localCliques cfg hDomSymm hMuPos hLamMin hLamLB
      hLocal hKL huK hi hNon).1
    have hEqD : K ∩ cfg.fiber u i = D := by
      by_contra hne
      exact Finset.disjoint_left.1 (hPart.2.1 hKFmem hD hne)
        (Finset.mem_inter.2 ⟨hDK hxD, hDF hxD⟩) hxD
    exact ⟨K, hKmem, hEqD⟩

lemma fifteen_mul_lam_mul_linesThrough_lt (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    {lam_min : ℕ}
    (hJ : (cfg.nondomColors domColor).Nonempty)
    (hMuPos : 1 ≤ cfg.domMu domColor)
    (hLamMin : 32 ≤ lam_min)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (hLocal : 64 * cfg.nondomDeg domColor * cfg.domMu domColor ≤ lam_min ^ 2)
    (u : V) :
    1 ≤ ((emergentLines cfg domColor hDomSymm lam_min).filter (fun K => u ∈ K)).card ∧
    15 * lam_min * ((emergentLines cfg domColor hDomSymm lam_min).filter (fun K => u ∈ K)).card <
      16 * cfg.nondomDeg domColor := by
  classical
  let G := cfg.nondominantGraph domColor hDomSymm
  let L := emergentLines cfg domColor hDomSymm lam_min
  let Lu := L.filter (fun K => u ∈ K)
  have hPos : 1 ≤ Lu.card := by
    rcases hJ with ⟨i, hi⟩
    have hFpos : 0 < (cfg.fiber u i).card := by
      rw [cfg.card_fiber u i]; exact cfg.valency_pos i
    rcases Finset.card_pos.1 hFpos with ⟨v, hv⟩
    have huv : G.Adj u v := by
      rw [cfg.nondominantGraph_adj_iff, (Finset.mem_filter.1 hv).2]; exact hi
    rcases (emergentLines_adj_iff cfg hDomSymm hMuPos hLamMin hLamLB hLocal huv.ne).1 huv
      with ⟨K, hKL, huK, _⟩
    exact Finset.one_le_card.2 ⟨K, Finset.mem_filter.2 ⟨hKL, huK⟩⟩
  have hDisj : Set.PairwiseDisjoint (Lu : Set (Finset V)) (fun K => K.erase u) := by
    intro K₁ hK₁ K₂ hK₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_erase.1 hv₁ with ⟨hvu, hvK₁⟩
    have hvK₂ := (Finset.mem_erase.1 hv₂).2
    rcases Finset.mem_filter.1 hK₁ with ⟨hK₁L, huK₁⟩
    rcases Finset.mem_filter.1 hK₂ with ⟨hK₂L, huK₂⟩
    have hle := emergentLines_pair_inter_le_one cfg hDomSymm hMuPos hLamMin hLamLB hLocal
      hK₁L hK₂L hne
    have hSub : ({u, v} : Finset V) ⊆ K₁ ∩ K₂ := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_inter.2 ⟨huK₁, huK₂⟩
      · exact Finset.mem_inter.2 ⟨hvK₁, hvK₂⟩
    have h2 := Finset.card_le_card hSub
    rw [Finset.card_pair hvu.symm] at h2
    omega
  have hSubN : Lu.biUnion (fun K => K.erase u) ⊆ G.neighborFinset u := by
    intro v hv
    rcases Finset.mem_biUnion.1 hv with ⟨K, hKu, hvEr⟩
    rcases Finset.mem_filter.1 hKu with ⟨hKL, huK⟩
    rcases Finset.mem_erase.1 hvEr with ⟨hvu, hvK⟩
    exact (G.mem_neighborFinset u v).2
      ((emergentLines_adj_iff cfg hDomSymm hMuPos hLamMin hLamLB hLocal hvu.symm).2
        ⟨K, hKL, huK, hvK⟩)
  have hCardLB : Lu.card * (15 * lam_min / 16 + 1) ≤ cfg.nondomDeg domColor := by
    calc
      Lu.card * (15 * lam_min / 16 + 1)
          = ∑ _K ∈ Lu, (15 * lam_min / 16 + 1) := by simp
      _ ≤ ∑ K ∈ Lu, (K.erase u).card := by
        refine Finset.sum_le_sum fun K hKu => ?_
        rcases Finset.mem_filter.1 hKu with ⟨hKL, huK⟩
        have hKC := emergentLines_card_ge cfg hDomSymm hMuPos hLamMin hLamLB hLocal hKL
        rw [Finset.card_erase_of_mem huK]
        omega
      _ = (Lu.biUnion (fun K => K.erase u)).card := (Finset.card_biUnion hDisj).symm
      _ ≤ (G.neighborFinset u).card := Finset.card_le_card hSubN
      _ = cfg.nondomDeg domColor := cfg.card_nondominantGraph_neighborFinset hDomSymm u
  have hDiv : 15 * lam_min < 16 * (15 * lam_min / 16 + 1) := by omega
  have hMul := Nat.mul_lt_mul_of_pos_left hDiv (show 0 < Lu.card by omega)
  exact ⟨hPos, by nlinarith⟩

lemma offline_common_neighbors_le (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    {lam_min : ℕ}
    (hMuPos : 1 ≤ cfg.domMu domColor)
    (hLamMin : 32 ≤ lam_min)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (hLocal : 64 * cfg.nondomDeg domColor * cfg.domMu domColor ≤ lam_min ^ 2)
    {K : Finset V} (hK : K ∈ emergentLines cfg domColor hDomSymm lam_min)
    {u x : V} (huK : u ∈ K) (hxK : x ∈ K) (hux : u ≠ x) :
    (((cfg.nondominantGraph domColor hDomSymm).neighborFinset u ∩
      (cfg.nondominantGraph domColor hDomSymm).neighborFinset x) \ K).card ≤
      (((emergentLines cfg domColor hDomSymm lam_min).filter (fun L' => u ∈ L')).card - 1) *
      (((emergentLines cfg domColor hDomSymm lam_min).filter (fun L' => x ∈ L')).card - 1) := by
  classical
  let G := cfg.nondominantGraph domColor hDomSymm
  let L := emergentLines cfg domColor hDomSymm lam_min
  let Lu := (L.filter (fun L' => u ∈ L')).erase K
  let Lx := (L.filter (fun L' => x ∈ L')).erase K
  have hSub : ((G.neighborFinset u ∩ G.neighborFinset x) \ K) ⊆
      (Lu ×ˢ Lx).biUnion (fun p => p.1 ∩ p.2) := by
    intro y hy
    rcases Finset.mem_sdiff.1 hy with ⟨hyCN, hyNotK⟩
    rcases Finset.mem_inter.1 hyCN with ⟨hyu, hyx⟩
    have huy_adj : G.Adj u y := (G.mem_neighborFinset u y).1 hyu
    have hxy_adj : G.Adj x y := (G.mem_neighborFinset x y).1 hyx
    rcases (emergentLines_adj_iff cfg hDomSymm hMuPos hLamMin hLamLB hLocal huy_adj.ne).1 huy_adj
      with ⟨Ku, hKuL, huKu, hyKu⟩
    rcases (emergentLines_adj_iff cfg hDomSymm hMuPos hLamMin hLamLB hLocal hxy_adj.ne).1 hxy_adj
      with ⟨Kx, hKxL, hxKx, hyKx⟩
    have hKu_ne : Ku ≠ K := fun h => hyNotK (h ▸ hyKu)
    have hKx_ne : Kx ≠ K := fun h => hyNotK (h ▸ hyKx)
    exact Finset.mem_biUnion.2
      ⟨(Ku, Kx), Finset.mem_product.2
        ⟨Finset.mem_erase.2 ⟨hKu_ne, Finset.mem_filter.2 ⟨hKuL, huKu⟩⟩,
         Finset.mem_erase.2 ⟨hKx_ne, Finset.mem_filter.2 ⟨hKxL, hxKx⟩⟩⟩,
       Finset.mem_inter.2 ⟨hyKu, hyKx⟩⟩
  have hEachLe : ∀ p ∈ Lu ×ˢ Lx, (p.1 ∩ p.2).card ≤ 1 := by
    rintro ⟨Ku, Kx⟩ hp
    rcases Finset.mem_product.1 hp with ⟨hKu, hKx⟩
    rcases Finset.mem_erase.1 hKu with ⟨hKu_neK, hKuF⟩
    rcases Finset.mem_filter.1 hKuF with ⟨hKuL, huKu⟩
    rcases Finset.mem_erase.1 hKx with ⟨_, hKxF⟩
    rcases Finset.mem_filter.1 hKxF with ⟨hKxL, hxKx⟩
    have hKu_ne_Kx : Ku ≠ Kx := by
      intro hEq
      have hxKu : x ∈ Ku := hEq ▸ hxKx
      have hle := emergentLines_pair_inter_le_one cfg hDomSymm hMuPos hLamMin hLamLB hLocal
        hKuL hK hKu_neK
      have hPair : ({u, x} : Finset V) ⊆ Ku ∩ K := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.2 ⟨huKu, huK⟩
        · exact Finset.mem_inter.2 ⟨hxKu, hxK⟩
      have h2 := Finset.card_le_card hPair
      rw [Finset.card_pair hux] at h2
      dsimp at hle h2
      omega
    exact emergentLines_pair_inter_le_one cfg hDomSymm hMuPos hLamMin hLamLB hLocal
      hKuL hKxL hKu_ne_Kx
  have hKu_mem : K ∈ L.filter (fun L' => u ∈ L') := Finset.mem_filter.2 ⟨hK, huK⟩
  have hKx_mem : K ∈ L.filter (fun L' => x ∈ L') := Finset.mem_filter.2 ⟨hK, hxK⟩
  calc
    (((G.neighborFinset u ∩ G.neighborFinset x) \ K)).card
        ≤ ∑ p ∈ Lu ×ˢ Lx, (p.1 ∩ p.2).card :=
          (Finset.card_le_card hSub).trans Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ Lu ×ˢ Lx, 1 := Finset.sum_le_sum hEachLe
    _ = Lu.card * Lx.card := by simp [Finset.card_product]
    _ = ((L.filter (fun L' => u ∈ L')).card - 1) *
        ((L.filter (fun L' => x ∈ L')).card - 1) := by
      rw [Finset.card_erase_of_mem hKu_mem, Finset.card_erase_of_mem hKx_mem]

lemma card_localCliques_eq (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    {lam_min : ℕ}
    (hMuPos : 1 ≤ cfg.domMu domColor)
    (hLamMin : 32 ≤ lam_min)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (hLocal : 64 * cfg.nondomDeg domColor * cfg.domMu domColor ≤ lam_min ^ 2)
    (hDeg : 8 * (cfg.nondomDeg domColor) ^ 3 ≤ lam_min ^ 4)
    (u : V) {i : C} (hi : i ∈ cfg.nondomColors domColor) :
    (localCliques cfg domColor hDomSymm u i).card =
      (cfg.valency i + cfg.nondomLambda domColor i) /
        (cfg.nondomLambda domColor i + 1) := by
  classical
  let G := cfg.nondominantGraph domColor hDomSymm
  let L := emergentLines cfg domColor hDomSymm lam_min
  let P := localCliques cfg domColor hDomSymm u i
  let lam_i := cfg.nondomLambda domColor i
  let n_i := cfg.valency i
  let rho := cfg.nondomDeg domColor
  have hvi_le : n_i ≤ rho :=
    Finset.single_le_sum (f := cfg.valency) (fun _ _ => Nat.zero_le _) hi
  have hli_ge : lam_min ≤ lam_i := hLamLB i hi
  have hThresh_i : 64 * n_i * cfg.domMu domColor ≤ lam_i ^ 2 := by
    calc
      64 * n_i * cfg.domMu domColor ≤ 64 * rho * cfg.domMu domColor :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hvi_le)
      _ ≤ lam_min ^ 2 := hLocal
      _ ≤ lam_i ^ 2 := Nat.pow_le_pow_left hli_ge 2
  have hPart := localCliques_partition cfg hDomSymm hMuPos u hi
    (hLamMin.trans hli_ge) hThresh_i
  have hSumD : ∑ D ∈ P, D.card = n_i := by
    dsimp [n_i]
    rw [← cfg.card_fiber u i, ← hPart.2.2.1, Finset.card_biUnion hPart.2.1]
    rfl
  have hD_Bounds : ∀ D ∈ P,
      D.card ≤ lam_i + 1 ∧
      225 * lam_min ^ 2 * ((lam_i + 1) - D.card) ≤ 256 * rho ^ 2 := by
    intro D hDP
    rcases exists_emergentLine_of_localClique cfg hDomSymm hMuPos hLamMin hLamLB hLocal u hi hDP
      with ⟨K, hKL, huK, hDK⟩
    have hDF : D ⊆ cfg.fiber u i := (hPart.1 D hDP).1.1
    have hDpos : 0 < D.card := by
      have := (hPart.1 D hDP).2; omega
    rcases Finset.card_pos.1 hDpos with ⟨x, hxD⟩
    have hNon : (K ∩ cfg.fiber u i).Nonempty := ⟨x, Finset.mem_inter.2 ⟨hDK hxD, hDF hxD⟩⟩
    have hKF := emergentLine_inter_fiber_mem_localCliques cfg hDomSymm hMuPos hLamMin hLamLB
      hLocal hKL huK hi hNon
    have hEqD : K ∩ cfg.fiber u i = D := by
      by_contra hne
      exact Finset.disjoint_left.1 (hPart.2.1 hKF.1 hDP hne)
        (Finset.mem_inter.2 ⟨hDK hxD, hDF hxD⟩) hxD
    have hDle : D.card ≤ lam_i + 1 := hEqD ▸ hKF.2.2
    have hux_ne : u ≠ x := by
      intro hEq
      subst hEq
      have : cfg.color u u = i := (Finset.mem_filter.1 (hDF hxD)).2
      rw [(cfg.color_diag_iff u u).2 rfl] at this
      exact cfg.diagColor_not_mem_nondomColors domColor (this ▸ hi)
    have hDerSub : D.erase x ⊆ G.neighborFinset x ∩ cfg.fiber u i := by
      intro y hy
      rcases Finset.mem_erase.1 hy with ⟨hyx, hyD⟩
      exact Finset.mem_inter.2
        ⟨(G.mem_neighborFinset x y).2 ((hPart.1 D hDP).1.2.1 hxD hyD hyx.symm), hDF hyD⟩
    have hDiffSub : (G.neighborFinset x ∩ cfg.fiber u i) \ (D.erase x) ⊆
        (G.neighborFinset u ∩ G.neighborFinset x) \ K := by
      intro y hy
      rcases Finset.mem_sdiff.1 hy with ⟨hyNF, hyNotDer⟩
      rcases Finset.mem_inter.1 hyNF with ⟨hyx, hyF⟩
      have hy_ne_x : y ≠ x := ((G.mem_neighborFinset x y).1 hyx).ne.symm
      have hyNotD : y ∉ D := fun hyD => hyNotDer (Finset.mem_erase.2 ⟨hy_ne_x, hyD⟩)
      have hyNotK : y ∉ K := fun hyK => hyNotD (hEqD ▸ Finset.mem_inter.2 ⟨hyK, hyF⟩)
      have huy : G.Adj u y := by
        rw [cfg.nondominantGraph_adj_iff, (Finset.mem_filter.1 hyF).2]; exact hi
      exact Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨(G.mem_neighborFinset u y).2 huy, hyx⟩, hyNotK⟩
    have hDiffCard : ((G.neighborFinset x ∩ cfg.fiber u i) \ (D.erase x)).card =
        (lam_i + 1) - D.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card hDerSub
      rw [cfg.card_local_neighbors_eq_nondomLambda hDomSymm (Finset.mem_filter.1 (hDF hxD)).2,
          Finset.card_erase_of_mem hxD] at h1
      omega
    have hOff := offline_common_neighbors_le cfg hDomSymm hMuPos hLamMin hLamLB hLocal
      hKL huK (hDK hxD) hux_ne
    have hGapLe : (lam_i + 1) - D.card ≤
        ((L.filter (fun L' => u ∈ L')).card) * ((L.filter (fun L' => x ∈ L')).card) := by
      calc
        (lam_i + 1) - D.card
            = ((G.neighborFinset x ∩ cfg.fiber u i) \ (D.erase x)).card := hDiffCard.symm
        _ ≤ ((G.neighborFinset u ∩ G.neighborFinset x) \ K).card := Finset.card_le_card hDiffSub
        _ ≤ ((L.filter (fun L' => u ∈ L')).card - 1) *
            ((L.filter (fun L' => x ∈ L')).card - 1) := hOff
        _ ≤ ((L.filter (fun L' => u ∈ L')).card) * ((L.filter (fun L' => x ∈ L')).card) :=
          Nat.mul_le_mul (Nat.sub_le _ 1) (Nat.sub_le _ 1)
    have hDegU := (fifteen_mul_lam_mul_linesThrough_lt cfg hDomSymm ⟨i, hi⟩ hMuPos hLamMin
      hLamLB hLocal u).2
    have hDegX := (fifteen_mul_lam_mul_linesThrough_lt cfg hDomSymm ⟨i, hi⟩ hMuPos hLamMin
      hLamLB hLocal x).2
    refine ⟨hDle, ?_⟩
    calc
      225 * lam_min ^ 2 * ((lam_i + 1) - D.card)
          ≤ 225 * lam_min ^ 2 *
              (((L.filter (fun L' => u ∈ L')).card) * ((L.filter (fun L' => x ∈ L')).card)) :=
            Nat.mul_le_mul_left _ hGapLe
      _ = (15 * lam_min * (L.filter (fun L' => u ∈ L')).card) *
          (15 * lam_min * (L.filter (fun L' => x ∈ L')).card) := by ring
      _ ≤ (16 * rho) * (16 * rho) := Nat.mul_le_mul (le_of_lt hDegU) (le_of_lt hDegX)
      _ = 256 * rho ^ 2 := by ring
  have hAddEq : n_i + ∑ D ∈ P, ((lam_i + 1) - D.card) = P.card * (lam_i + 1) := by
    rw [← hSumD, ← Finset.sum_add_distrib]
    calc
      ∑ D ∈ P, (D.card + ((lam_i + 1) - D.card))
          = ∑ _D ∈ P, (lam_i + 1) := by
            refine Finset.sum_congr rfl fun D hDP => ?_
            have := (hD_Bounds D hDP).1
            omega
      _ = P.card * (lam_i + 1) := by simp
  have hSumGap : 225 * lam_min ^ 2 * (P.card * (lam_i + 1) - n_i) ≤ P.card * (256 * rho ^ 2) := by
    have hEqGap : P.card * (lam_i + 1) - n_i = ∑ D ∈ P, ((lam_i + 1) - D.card) := by omega
    rw [hEqGap, Finset.mul_sum]
    calc
      ∑ D ∈ P, 225 * lam_min ^ 2 * ((lam_i + 1) - D.card)
          ≤ ∑ _D ∈ P, 256 * rho ^ 2 := Finset.sum_le_sum fun D hDP => (hD_Bounds D hDP).2
      _ = P.card * (256 * rho ^ 2) := by simp
  have hGapLt : P.card * (lam_i + 1) - n_i < lam_i + 1 := by
    have hRhoPos : 0 < rho := by
      have := cfg.valency_pos i; omega
    have hCnt := hPart.2.2.2
    have h1 : 15 * lam_i * (225 * lam_min ^ 2 * (P.card * (lam_i + 1) - n_i)) ≤
        (15 * lam_i * P.card) * (256 * rho ^ 2) := by
      calc
        15 * lam_i * (225 * lam_min ^ 2 * (P.card * (lam_i + 1) - n_i))
            ≤ 15 * lam_i * (P.card * (256 * rho ^ 2)) := Nat.mul_le_mul_left _ hSumGap
        _ = (15 * lam_i * P.card) * (256 * rho ^ 2) := by ring
    have h2 : (15 * lam_i * P.card) * (256 * rho ^ 2) < 4096 * rho ^ 3 := by
      have hlt : (15 * lam_i * P.card) * (256 * rho ^ 2) < (16 * n_i) * (256 * rho ^ 2) :=
        Nat.mul_lt_mul_of_pos_right hCnt (by positivity)
      have hle : (16 * n_i) * (256 * rho ^ 2) ≤ 4096 * rho ^ 3 := by
        calc
          (16 * n_i) * (256 * rho ^ 2) ≤ (16 * rho) * (256 * rho ^ 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hvi_le)
          _ = 4096 * rho ^ 3 := by ring
      exact lt_of_lt_of_le hlt hle
    have h3 : 4096 * rho ^ 3 ≤ 512 * (lam_i * lam_min ^ 2 * (lam_i + 1)) := by
      calc
        4096 * rho ^ 3 = 512 * (8 * rho ^ 3) := by ring
        _ ≤ 512 * lam_min ^ 4 := Nat.mul_le_mul_left 512 hDeg
        _ = 512 * (lam_min * lam_min ^ 2 * lam_min) := by ring
        _ ≤ 512 * (lam_i * lam_min ^ 2 * (lam_i + 1)) := by
          refine Nat.mul_le_mul_left 512 (Nat.mul_le_mul ?_ (by omega))
          exact Nat.mul_le_mul_right (lam_min ^ 2) hli_ge
    by_contra hge
    have hle_gap : lam_i + 1 ≤ P.card * (lam_i + 1) - n_i := by omega
    have h4 : 3375 * (lam_i * lam_min ^ 2 * (lam_i + 1)) ≤
        15 * lam_i * (225 * lam_min ^ 2 * (P.card * (lam_i + 1) - n_i)) := by
      calc
        3375 * (lam_i * lam_min ^ 2 * (lam_i + 1))
            = 15 * lam_i * (225 * lam_min ^ 2 * (lam_i + 1)) := by ring
        _ ≤ 15 * lam_i * (225 * lam_min ^ 2 * (P.card * (lam_i + 1) - n_i)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle_gap)
    have hPosTerm : 0 < lam_i * lam_min ^ 2 * (lam_i + 1) := by
      have : 0 < lam_i := by omega
      positivity
    nlinarith
  have hLow : P.card * (lam_i + 1) ≤ n_i + lam_i := by omega
  have hHigh : n_i + lam_i < (P.card + 1) * (lam_i + 1) := by
    have : (P.card + 1) * (lam_i + 1) = P.card * (lam_i + 1) + (lam_i + 1) := by ring
    omega
  change P.card = (n_i + lam_i) / (lam_i + 1)
  apply le_antisymm
  · exact (Nat.le_div_iff_mul_le (by omega)).2 hLow
  · have hlt : (n_i + lam_i) / (lam_i + 1) < P.card + 1 :=
      (Nat.div_lt_iff_lt_mul (by omega)).2 hHigh
    omega

lemma emergentLine_meets_color_iff (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    {lam_min : ℕ}
    (hMuPos : 1 ≤ cfg.domMu domColor)
    (hLamMin : 32 ≤ lam_min)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (hLocal : 64 * cfg.nondomDeg domColor * cfg.domMu domColor ≤ lam_min ^ 2)
    (hDeg : 8 * (cfg.nondomDeg domColor) ^ 3 ≤ lam_min ^ 4)
    {K : Finset V} (hK : K ∈ emergentLines cfg domColor hDomSymm lam_min)
    {u : V} (huK : u ∈ K)
    {i j : C} (hi : i ∈ cfg.nondomColors domColor) (hj : j ∈ cfg.nondomColors domColor)
    (hNon_i : (K ∩ cfg.fiber u i).Nonempty) :
    (K ∩ cfg.fiber u j).Nonempty ↔
      15 * cfg.nondomLambda domColor j / 16 + 1 ≤
        ∑ k ∈ cfg.nondomColors domColor, cfg.p i j k := by
  classical
  let G := cfg.nondominantGraph domColor hDomSymm
  let L := emergentLines cfg domColor hDomSymm lam_min
  let rho := cfg.nondomDeg domColor
  rcases hNon_i with ⟨x, hxKF⟩
  rcases Finset.mem_inter.1 hxKF with ⟨hxK, hxF⟩
  have hux_color : cfg.color u x = i := (Finset.mem_filter.1 hxF).2
  have hux_ne : u ≠ x := by
    intro hEq
    subst hEq
    rw [(cfg.color_diag_iff u u).2 rfl] at hux_color
    exact cfg.diagColor_not_mem_nondomColors domColor (hux_color ▸ hi)
  constructor
  · intro hNon_j
    have hKFj := emergentLine_inter_fiber_mem_localCliques cfg hDomSymm hMuPos hLamMin hLamLB
      hLocal hK huK hj hNon_j
    have hMaxK := (Finset.mem_filter.1 hK).2.1
    have hSub : (K ∩ cfg.fiber u j).erase x ⊆ G.neighborFinset x ∩ cfg.fiber u j := by
      intro y hy
      rcases Finset.mem_erase.1 hy with ⟨hyx, hyKF⟩
      rcases Finset.mem_inter.1 hyKF with ⟨hyK, hyF⟩
      exact Finset.mem_inter.2 ⟨(G.mem_neighborFinset x y).2 (hMaxK.2.1 hxK hyK hyx.symm), hyF⟩
    have hle := Finset.card_le_card hSub
    rw [cfg.cross_nondom_count_eq hDomSymm hux_color] at hle
    have hEr : (K ∩ cfg.fiber u j).card - 1 ≤ ((K ∩ cfg.fiber u j).erase x).card :=
      Finset.pred_card_le_card_erase
    have hCard := hKFj.2.1
    omega
  · intro hSumLB
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hSub : G.neighborFinset x ∩ cfg.fiber u j ⊆
        (G.neighborFinset u ∩ G.neighborFinset x) \ K := by
      intro y hy
      rcases Finset.mem_inter.1 hy with ⟨hyx, hyF⟩
      have huy : G.Adj u y := by
        rw [cfg.nondominantGraph_adj_iff, (Finset.mem_filter.1 hyF).2]; exact hj
      have hyNotK : y ∉ K := fun hyK => by
        have : y ∈ (∅ : Finset V) := hEmpty ▸ Finset.mem_inter.2 ⟨hyK, hyF⟩
        exact Finset.notMem_empty y this
      exact Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨(G.mem_neighborFinset u y).2 huy, hyx⟩, hyNotK⟩
    have hOff := offline_common_neighbors_le cfg hDomSymm hMuPos hLamMin hLamLB hLocal
      hK huK hxK hux_ne
    have hCardLe : 15 * lam_min / 16 + 1 ≤
        (L.filter (fun L' => u ∈ L')).card * (L.filter (fun L' => x ∈ L')).card := by
      have hlj : 15 * lam_min / 16 + 1 ≤ 15 * cfg.nondomLambda domColor j / 16 + 1 := by
        have := Nat.div_le_div_right (c := 16) (Nat.mul_le_mul_left 15 (hLamLB j hj))
        omega
      calc
        15 * lam_min / 16 + 1 ≤ ∑ k ∈ cfg.nondomColors domColor, cfg.p i j k := hlj.trans hSumLB
        _ = (G.neighborFinset x ∩ cfg.fiber u j).card :=
          (cfg.cross_nondom_count_eq hDomSymm hux_color).symm
        _ ≤ ((G.neighborFinset u ∩ G.neighborFinset x) \ K).card := Finset.card_le_card hSub
        _ ≤ ((L.filter (fun L' => u ∈ L')).card - 1) *
            ((L.filter (fun L' => x ∈ L')).card - 1) := hOff
        _ ≤ (L.filter (fun L' => u ∈ L')).card * (L.filter (fun L' => x ∈ L')).card :=
          Nat.mul_le_mul (Nat.sub_le _ 1) (Nat.sub_le _ 1)
    have hDegU := (fifteen_mul_lam_mul_linesThrough_lt cfg hDomSymm ⟨i, hi⟩ hMuPos hLamMin
      hLamLB hLocal u).2
    have hDegX := (fifteen_mul_lam_mul_linesThrough_lt cfg hDomSymm ⟨i, hi⟩ hMuPos hLamMin
      hLamLB hLocal x).2
    have h1 : 225 * lam_min ^ 2 * (15 * lam_min / 16 + 1) < 256 * rho ^ 2 := by
      have hle1 : 225 * lam_min ^ 2 * (15 * lam_min / 16 + 1) ≤
          (15 * lam_min * (L.filter (fun L' => u ∈ L')).card) *
          (15 * lam_min * (L.filter (fun L' => x ∈ L')).card) := by
        calc
          225 * lam_min ^ 2 * (15 * lam_min / 16 + 1)
              ≤ 225 * lam_min ^ 2 *
                  ((L.filter (fun L' => u ∈ L')).card * (L.filter (fun L' => x ∈ L')).card) :=
                Nat.mul_le_mul_left _ hCardLe
          _ = (15 * lam_min * (L.filter (fun L' => u ∈ L')).card) *
              (15 * lam_min * (L.filter (fun L' => x ∈ L')).card) := by ring
      have hRhoPos : 0 < rho := by
        have := cfg.valency_pos i
        have := Finset.single_le_sum (f := cfg.valency) (fun _ _ => Nat.zero_le _) hi
        omega
      have hlt2 : (15 * lam_min * (L.filter (fun L' => u ∈ L')).card) *
          (15 * lam_min * (L.filter (fun L' => x ∈ L')).card) < (16 * rho) * (16 * rho) := by
        calc
          (15 * lam_min * (L.filter (fun L' => u ∈ L')).card) *
              (15 * lam_min * (L.filter (fun L' => x ∈ L')).card)
              ≤ (15 * lam_min * (L.filter (fun L' => u ∈ L')).card) * (16 * rho) :=
                Nat.mul_le_mul_left _ (le_of_lt hDegX)
          _ < (16 * rho) * (16 * rho) :=
            Nat.mul_lt_mul_of_pos_right hDegU (by omega)
      linarith [show (16 * rho) * (16 * rho) = 256 * rho ^ 2 by ring]
    have hLamLtRho : lam_min < rho := by
      have : Nonempty V := ⟨u⟩
      calc
        lam_min ≤ cfg.nondomLambda domColor i := hLamLB i hi
        _ < cfg.valency i := cfg.nondomLambda_lt_valency hDomSymm i
        _ ≤ rho := Finset.single_le_sum (f := cfg.valency) (fun _ _ => Nat.zero_le _) hi
    have h8Rho2 : 8 * rho ^ 2 < lam_min ^ 3 := by
      have hMul : (8 * rho ^ 2) * lam_min < lam_min ^ 3 * lam_min := by
        calc
          (8 * rho ^ 2) * lam_min < (8 * rho ^ 2) * rho :=
            Nat.mul_lt_mul_of_pos_left hLamLtRho (by omega)
          _ = 8 * rho ^ 3 := by ring
          _ ≤ lam_min ^ 4 := hDeg
          _ = lam_min ^ 3 * lam_min := by ring
      exact Nat.lt_of_mul_lt_mul_right hMul
    have h15 : 15 * lam_min < 16 * (15 * lam_min / 16 + 1) := by omega
    nlinarith

/-- Color-stitching equivalence class of `i ∈ J`: nondominant colors `j ∈ J` meeting the same
emergent lines as `i`. -/
def stitchedColorClass (cfg : HomogeneousCoherentConfig V C)
    (domColor : C) (i : C) : Finset C :=
  (cfg.nondomColors domColor).filter (fun j =>
    15 * cfg.nondomLambda domColor j / 16 + 1 ≤
      ∑ k ∈ cfg.nondomColors domColor, cfg.p i j k)

/-- Nondominant colors actually appearing on line `K` around vertex `u`. -/
noncomputable def lineColorsAt (cfg : HomogeneousCoherentConfig V C)
    (domColor : C) (u : V) (K : Finset V) : Finset C := by
  classical
  exact (cfg.nondomColors domColor).filter (fun j => (K ∩ cfg.fiber u j).Nonempty)

lemma lineColorsAt_eq_stitchedColorClass (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    {lam_min : ℕ}
    (hMuPos : 1 ≤ cfg.domMu domColor)
    (hLamMin : 32 ≤ lam_min)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (hLocal : 64 * cfg.nondomDeg domColor * cfg.domMu domColor ≤ lam_min ^ 2)
    (hDeg : 8 * (cfg.nondomDeg domColor) ^ 3 ≤ lam_min ^ 4)
    {K : Finset V} (hK : K ∈ emergentLines cfg domColor hDomSymm lam_min)
    {u : V} (huK : u ∈ K) {i : C} (hi : i ∈ lineColorsAt cfg domColor u K) :
    lineColorsAt cfg domColor u K = stitchedColorClass cfg domColor i := by
  classical
  unfold lineColorsAt at hi
  rcases Finset.mem_filter.1 hi with ⟨hiJ, hNon_i⟩
  ext j
  simp only [lineColorsAt, stitchedColorClass, Finset.mem_filter]
  constructor
  · rintro ⟨hjJ, hNon_j⟩
    exact ⟨hjJ, (emergentLine_meets_color_iff cfg hDomSymm hMuPos hLamMin hLamLB hLocal hDeg
      hK huK hiJ hjJ hNon_i).1 hNon_j⟩
  · rintro ⟨hjJ, hGe⟩
    exact ⟨hjJ, (emergentLine_meets_color_iff cfg hDomSymm hMuPos hLamMin hLamLB hLocal hDeg
      hK huK hiJ hjJ hNon_i).2 hGe⟩

lemma self_mem_stitchedColorClass (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} {lam_min : ℕ}
    (hLamMin : 32 ≤ lam_min)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    {i : C} (hi : i ∈ cfg.nondomColors domColor) :
    i ∈ stitchedColorClass cfg domColor i := by
  simp only [stitchedColorClass, Finset.mem_filter]
  refine ⟨hi, ?_⟩
  change 15 * cfg.nondomLambda domColor i / 16 + 1 ≤ cfg.nondomLambda domColor i
  have := hLamMin.trans (hLamLB i hi)
  omega

lemma lineColorsAt_mem_classes (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    {lam_min : ℕ}
    (hMuPos : 1 ≤ cfg.domMu domColor)
    (hLamMin : 32 ≤ lam_min)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (hLocal : 64 * cfg.nondomDeg domColor * cfg.domMu domColor ≤ lam_min ^ 2)
    (hDeg : 8 * (cfg.nondomDeg domColor) ^ 3 ≤ lam_min ^ 4)
    {K : Finset V} (hK : K ∈ emergentLines cfg domColor hDomSymm lam_min)
    {u : V} (huK : u ∈ K) :
    lineColorsAt cfg domColor u K ∈
      (cfg.nondomColors domColor).image (stitchedColorClass cfg domColor) := by
  classical
  have hKCard := emergentLines_card_ge cfg hDomSymm hMuPos hLamMin hLamLB hLocal hK
  have hErPos : 0 < (K.erase u).card := by
    rw [Finset.card_erase_of_mem huK]; omega
  rcases Finset.card_pos.1 hErPos with ⟨v, hvEr⟩
  rcases Finset.mem_erase.1 hvEr with ⟨hvu, hvK⟩
  have huv_adj : (cfg.nondominantGraph domColor hDomSymm).Adj u v :=
    (Finset.mem_filter.1 hK).2.1.2.1 huK hvK hvu.symm
  let i := cfg.color u v
  have hiJ : i ∈ cfg.nondomColors domColor :=
    (cfg.nondominantGraph_adj_iff domColor hDomSymm u v).1 huv_adj
  have hiLC : i ∈ lineColorsAt cfg domColor u K := by
    unfold lineColorsAt
    exact Finset.mem_filter.2 ⟨hiJ, ⟨v, Finset.mem_inter.2 ⟨hvK,
      Finset.mem_filter.2 ⟨Finset.mem_univ v, rfl⟩⟩⟩⟩
  rw [lineColorsAt_eq_stitchedColorClass cfg hDomSymm hMuPos hLamMin hLamLB hLocal hDeg hK huK hiLC]
  exact Finset.mem_image_of_mem _ hiJ

lemma card_linesThrough_class_eq (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    {lam_min : ℕ}
    (hMuPos : 1 ≤ cfg.domMu domColor)
    (hLamMin : 32 ≤ lam_min)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (hLocal : 64 * cfg.nondomDeg domColor * cfg.domMu domColor ≤ lam_min ^ 2)
    (hDeg : 8 * (cfg.nondomDeg domColor) ^ 3 ≤ lam_min ^ 4)
    (u : V) {i : C} (hi : i ∈ cfg.nondomColors domColor) :
    (((emergentLines cfg domColor hDomSymm lam_min).filter (fun K => u ∈ K)).filter
        (fun K => lineColorsAt cfg domColor u K = stitchedColorClass cfg domColor i)).card =
      (cfg.valency i + cfg.nondomLambda domColor i) /
        (cfg.nondomLambda domColor i + 1) := by
  classical
  let L := emergentLines cfg domColor hDomSymm lam_min
  let Lu := L.filter (fun K => u ∈ K)
  have hFilterEq : Lu.filter (fun K => lineColorsAt cfg domColor u K = stitchedColorClass cfg domColor i) =
      Lu.filter (fun K => (K ∩ cfg.fiber u i).Nonempty) := by
    ext K
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hKu, hEq⟩
      refine ⟨hKu, ?_⟩
      have hiMem : i ∈ lineColorsAt cfg domColor u K :=
        hEq ▸ self_mem_stitchedColorClass cfg hLamMin hLamLB hi
      unfold lineColorsAt at hiMem
      exact (Finset.mem_filter.1 hiMem).2
    · rintro ⟨hKu, hNon⟩
      rcases Finset.mem_filter.1 hKu with ⟨hKL, huK⟩
      have hiMem : i ∈ lineColorsAt cfg domColor u K := by
        unfold lineColorsAt
        exact Finset.mem_filter.2 ⟨hi, hNon⟩
      exact ⟨Finset.mem_filter.2 ⟨hKL, huK⟩,
        lineColorsAt_eq_stitchedColorClass cfg hDomSymm hMuPos hLamMin hLamLB hLocal hDeg
          hKL huK hiMem⟩
  rw [hFilterEq,
      card_linesThrough_inter_fiber_eq cfg hDomSymm hMuPos hLamMin hLamLB hLocal u hi,
      card_localCliques_eq cfg hDomSymm hMuPos hLamMin hLamLB hLocal hDeg u hi]

lemma card_linesThrough_eq (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomSymm : cfg.transpose domColor = domColor)
    {lam_min : ℕ}
    (hMuPos : 1 ≤ cfg.domMu domColor)
    (hLamMin : 32 ≤ lam_min)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (hLocal : 64 * cfg.nondomDeg domColor * cfg.domMu domColor ≤ lam_min ^ 2)
    (hDeg : 8 * (cfg.nondomDeg domColor) ^ 3 ≤ lam_min ^ 4)
    (u v : V) :
    ((emergentLines cfg domColor hDomSymm lam_min).filter (fun K => u ∈ K)).card =
    ((emergentLines cfg domColor hDomSymm lam_min).filter (fun K => v ∈ K)).card := by
  classical
  let L := emergentLines cfg domColor hDomSymm lam_min
  let Classes := (cfg.nondomColors domColor).image (stitchedColorClass cfg domColor)
  have hDecomp : ∀ w : V,
      (L.filter (fun K => w ∈ K)).card =
        ∑ cl ∈ Classes,
          ((L.filter (fun K => w ∈ K)).filter (fun K => lineColorsAt cfg domColor w K = cl)).card := by
    intro w
    have hBi : L.filter (fun K => w ∈ K) =
        Classes.biUnion (fun cl =>
          (L.filter (fun K => w ∈ K)).filter (fun K => lineColorsAt cfg domColor w K = cl)) := by
      ext K
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hKw
        exact ⟨lineColorsAt cfg domColor w K,
          lineColorsAt_mem_classes cfg hDomSymm hMuPos hLamMin hLamLB hLocal hDeg hKw.1 hKw.2,
          hKw, rfl⟩
      · rintro ⟨_, _, hKw, _⟩
        exact hKw
    have hDisj : Set.PairwiseDisjoint (Classes : Set (Finset C))
        (fun cl => (L.filter (fun K => w ∈ K)).filter
          (fun K => lineColorsAt cfg domColor w K = cl)) := by
      intro cl₁ _ cl₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro K h₁ h₂
      exact hne ((Finset.mem_filter.1 h₁).2.symm.trans (Finset.mem_filter.1 h₂).2)
    have hCard := Finset.card_biUnion hDisj
    rw [← hBi] at hCard
    exact hCard
  rw [hDecomp u, hDecomp v]
  refine Finset.sum_congr rfl fun cl hcl => ?_
  rcases Finset.mem_image.1 hcl with ⟨i, hi, rfl⟩
  rw [card_linesThrough_class_eq cfg hDomSymm hMuPos hLamMin hLamLB hLocal hDeg u hi,
      card_linesThrough_class_eq cfg hDomSymm hMuPos hLamMin hLamLB hLocal hDeg v hi]

end GeometryPinning

/-! ## Main Emergence Theorem for Primitive Coherent Configurations -/

namespace PrimitiveCoherentConfig

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

lemma nondomColors_nonempty (cfg : PrimitiveCoherentConfig V C) (domColor : C) :
    (cfg.nondomColors domColor).Nonempty := by
  have h1 : 2 ≤ ((Finset.univ : Finset C).erase cfg.diagColor).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have := cfg.rank_ge_three
    omega
  have h2 : 1 ≤ (cfg.nondomColors domColor).card := by
    unfold HomogeneousCoherentConfig.nondomColors
    by_cases hmem : domColor ∈ (Finset.univ : Finset C).erase cfg.diagColor
    · rw [Finset.card_erase_of_mem hmem]; omega
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  exact Finset.card_pos.1 (by omega)

lemma one_le_domMu (cfg : PrimitiveCoherentConfig V C)
    {domColor : C} (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor) :
    1 ≤ cfg.domMu domColor := by
  classical
  let G := cfg.nondominantGraph domColor hDomSymm
  rcases cfg.nondomColors_nonempty domColor with ⟨i, hi⟩
  have hi_ne_diag : i ≠ cfg.diagColor := (cfg.mem_nondomColors_iff domColor i).1 hi |>.2
  have hLiftPath : ∀ x w : V,
      Relation.ReflTransGen (fun x y => cfg.color x y = i) x w →
      Relation.ReflTransGen G.Adj x w := by
    intro x w hP
    induction hP with
    | refl => exact Relation.ReflTransGen.refl
    | @tail y z _ hyz ih =>
      refine Relation.ReflTransGen.tail ih ?_
      rw [cfg.nondominantGraph_adj_iff, hyz]; exact hi
  rcases cfg.color_surj domColor with ⟨a, b, hab⟩
  have hab_ne : a ≠ b := fun hEq => hDomNe ((cfg.color_diag_iff a b).2 hEq ▸ hab).symm
  have hab_na : ¬ G.Adj a b := (cfg.not_nondominantGraph_adj_iff hDomSymm hab_ne).2 hab
  have hPathG : Relation.ReflTransGen G.Adj a b :=
    hLiftPath a b (cfg.primitive i hi_ne_diag a b)
  have hTwoStep : ∀ {x z : V}, Relation.ReflTransGen G.Adj x z → x ≠ z → ¬ G.Adj x z →
      ∃ p q r : V, G.Adj p q ∧ G.Adj q r ∧ p ≠ r ∧ ¬ G.Adj p r := by
    intro x z hxz
    induction hxz using Relation.ReflTransGen.head_induction_on with
    | refl => intro hne; exact False.elim (hne rfl)
    | @head x y hxy _ ih =>
      intro hxz_ne hxz_na
      have hyz_ne : y ≠ z := fun hEq => hxz_na (hEq ▸ hxy)
      by_cases hyz : G.Adj y z
      · exact ⟨x, y, z, hxy, hyz, hxz_ne, hxz_na⟩
      · exact ih hyz_ne hyz
  rcases hTwoStep hPathG hab_ne hab_na with ⟨p, q, r, hpq, hqr, hpr_ne, hpr_na⟩
  have hDom_pr : cfg.color p r = domColor :=
    (cfg.not_nondominantGraph_adj_iff hDomSymm hpr_ne).1 hpr_na
  rw [← cfg.card_common_neighbors_of_domColor hDomSymm hDom_pr]
  exact Finset.one_le_card.2
    ⟨q, Finset.mem_inter.2 ⟨(G.mem_neighborFinset p q).2 hpq, (G.mem_neighborFinset r q).2 hqr.symm⟩⟩

end PrimitiveCoherentConfig

/-- Finite non-asymptotic multi-color clique-geometry emergence and exact integer point-regularity
for primitive coherent configurations of arbitrary rank (covering the full asymptotic Sun–Wilmes
high-`λ` regime `ρ = o(n^{2/3})`, `λ_i = Ω(√n)` including growing point-degree families):
under `32 ≤ lam_min`, `64 * ρ * μ ≤ lam_min ^ 2`, and `8 * ρ ^ 3 ≤ lam_min ^ 4`, `emergentLines`
forms an exact `PointRegularCliqueGeometry` on `G(𝔛)` with constant integer point-degree `m ≥ 2`,
minimum line size `t_min = 15 * lam_min / 16 + 2 ≥ 2 * m ^ 2 + 3`, and full color coverage on
every line whenever `m = 2`. -/
theorem pcc_emergent_pointRegularCliqueGeometry
    {V C : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype C] [DecidableEq C]
    (cfg : PrimitiveCoherentConfig V C) (domColor : C)
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    {lam_min : ℕ}
    (hLamMin : 32 ≤ lam_min)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (hLocal : 64 * cfg.nondomDeg domColor * cfg.domMu domColor ≤ lam_min ^ 2)
    (hDeg : 8 * (cfg.nondomDeg domColor) ^ 3 ≤ lam_min ^ 4) :
    ∃ (m : ℕ)
      (geom : PointRegularCliqueGeometry
        (cfg.nondominantGraph domColor hDomSymm) m (15 * lam_min / 16 + 2)),
      geom.lines = emergentLines cfg.toHomogeneousCoherentConfig domColor hDomSymm lam_min ∧
      2 ≤ m ∧
      2 * m ^ 2 + 3 ≤ 15 * lam_min / 16 + 2 ∧
      (m = 2 → ∀ K ∈ geom.lines, ∀ u ∈ K, ∀ i ∈ cfg.nondomColors domColor,
        15 * cfg.nondomLambda domColor i / 16 + 2 ≤ (K ∩ cfg.fiber u i).card ∧
        (K ∩ cfg.fiber u i).card ≤ cfg.nondomLambda domColor i + 1) := by
  classical
  obtain ⟨u₀⟩ := ‹Nonempty V›
  let hcfg := cfg.toHomogeneousCoherentConfig
  let G := hcfg.nondominantGraph domColor hDomSymm
  let L := emergentLines hcfg domColor hDomSymm lam_min
  have hJ : (hcfg.nondomColors domColor).Nonempty := cfg.nondomColors_nonempty domColor
  have hMuPos : 1 ≤ hcfg.domMu domColor := cfg.one_le_domMu hDomNe hDomSymm
  let m := (L.filter (fun K => u₀ ∈ K)).card
  have hm_eq : ∀ u : V, (L.filter (fun K => u ∈ K)).card = m :=
    fun u => card_linesThrough_eq hcfg hDomSymm hMuPos hLamMin hLamLB hLocal hDeg u u₀
  let geom : PointRegularCliqueGeometry G m (15 * lam_min / 16 + 2) :=
    { lines := L
      line_card_ge := fun _ hK =>
        emergentLines_card_ge hcfg hDomSymm hMuPos hLamMin hLamLB hLocal hK
      pair_inter_le_one := fun _ _ h₁ h₂ hne =>
        emergentLines_pair_inter_le_one hcfg hDomSymm hMuPos hLamMin hLamLB hLocal h₁ h₂ hne
      adj_iff_mem_line := fun _ _ hne =>
        emergentLines_adj_iff hcfg hDomSymm hMuPos hLamMin hLamLB hLocal hne
      point_deg := hm_eq }
  have hm_pos : 1 ≤ m :=
    (fifteen_mul_lam_mul_linesThrough_lt hcfg hDomSymm hJ hMuPos hLamMin hLamLB hLocal u₀).1
  have hm_ne_one : m ≠ 1 := by
    intro hm1
    rcases hJ with ⟨i, hi⟩
    have hi_ne_diag : i ≠ cfg.diagColor := (hcfg.mem_nondomColors_iff domColor i).1 hi |>.2
    have hK₀ : ∃ K₀ ∈ L, u₀ ∈ K₀ := by
      have : 0 < (L.filter (fun K => u₀ ∈ K)).card := by omega
      rcases Finset.card_pos.1 this with ⟨K₀, hK₀⟩
      exact ⟨K₀, (Finset.mem_filter.1 hK₀).1, (Finset.mem_filter.1 hK₀).2⟩
    rcases hK₀ with ⟨K₀, hK₀L, hu₀K₀⟩
    have hAllInK₀ : ∀ v : V, v ∈ K₀ := by
      intro v
      have hPath := cfg.primitive i hi_ne_diag u₀ v
      induction hPath with
      | refl => exact hu₀K₀
      | @tail x y _ hxy ih =>
        have hxy_adj : G.Adj x y := by
          rw [hcfg.nondominantGraph_adj_iff, hxy]; exact hi
        rcases (geom.adj_iff_mem_line hxy_adj.ne).1 hxy_adj with ⟨K', hK'L, hxK', hyK'⟩
        have hCardX : (L.filter (fun K => x ∈ K)).card = 1 := (hm_eq x).trans hm1
        have hEqK : K' = K₀ := by
          rcases Finset.card_eq_one.1 hCardX with ⟨Kstar, hKstar⟩
          have h1 : K' ∈ ({Kstar} : Finset (Finset V)) :=
            hKstar ▸ Finset.mem_filter.2 ⟨hK'L, hxK'⟩
          have h2 : K₀ ∈ ({Kstar} : Finset (Finset V)) :=
            hKstar ▸ Finset.mem_filter.2 ⟨hK₀L, ih⟩
          rw [Finset.mem_singleton] at h1 h2
          exact h1.trans h2.symm
        exact hEqK ▸ hyK'
    rcases cfg.color_surj domColor with ⟨a, b, hab⟩
    have hab_ne : a ≠ b := fun hEq => hDomNe ((cfg.color_diag_iff a b).2 hEq ▸ hab).symm
    have hab_na : ¬ G.Adj a b := (hcfg.not_nondominantGraph_adj_iff hDomSymm hab_ne).2 hab
    exact hab_na ((Finset.mem_filter.1 hK₀L).2.1.2.1 (hAllInK₀ a) (hAllInK₀ b) hab_ne)
  have hm_ge2 : 2 ≤ m := by omega
  have hQuadBound : 2 * m ^ 2 + 3 ≤ 15 * lam_min / 16 + 2 := by
    have h15m := (fifteen_mul_lam_mul_linesThrough_lt hcfg hDomSymm hJ hMuPos hLamMin
      hLamLB hLocal u₀).2
    change 15 * lam_min * m < 16 * hcfg.nondomDeg domColor at h15m
    rcases hJ with ⟨i₀, hi₀⟩
    have hLamLtRho : lam_min < hcfg.nondomDeg domColor := by
      calc
        lam_min ≤ hcfg.nondomLambda domColor i₀ := hLamLB i₀ hi₀
        _ < hcfg.valency i₀ := hcfg.nondomLambda_lt_valency hDomSymm i₀
        _ ≤ hcfg.nondomDeg domColor := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi₀
    have hRhoPos : 0 < hcfg.nondomDeg domColor := by omega
    have h8Rho2 : 8 * (hcfg.nondomDeg domColor) ^ 2 < lam_min ^ 3 := by
      have hMul : (8 * (hcfg.nondomDeg domColor) ^ 2) * lam_min < lam_min ^ 3 * lam_min := by
        calc
          (8 * (hcfg.nondomDeg domColor) ^ 2) * lam_min
              < (8 * (hcfg.nondomDeg domColor) ^ 2) * hcfg.nondomDeg domColor :=
                Nat.mul_lt_mul_of_pos_left hLamLtRho (by positivity)
          _ = 8 * (hcfg.nondomDeg domColor) ^ 3 := by ring
          _ ≤ lam_min ^ 4 := hDeg
          _ = lam_min ^ 3 * lam_min := by ring
      exact Nat.lt_of_mul_lt_mul_right hMul
    have hSq : 225 * lam_min ^ 2 * m ^ 2 < 256 * (hcfg.nondomDeg domColor) ^ 2 := by
      have hMul : (15 * lam_min * m) * (15 * lam_min * m) <
          (16 * hcfg.nondomDeg domColor) * (16 * hcfg.nondomDeg domColor) := by
        calc
          (15 * lam_min * m) * (15 * lam_min * m)
              ≤ (15 * lam_min * m) * (16 * hcfg.nondomDeg domColor) :=
                Nat.mul_le_mul_left _ (le_of_lt h15m)
          _ < (16 * hcfg.nondomDeg domColor) * (16 * hcfg.nondomDeg domColor) :=
            Nat.mul_lt_mul_of_pos_right h15m (by omega)
      linarith [show (15 * lam_min * m) * (15 * lam_min * m) = 225 * lam_min ^ 2 * m ^ 2 by ring,
                show (16 * hcfg.nondomDeg domColor) * (16 * hcfg.nondomDeg domColor) =
                  256 * (hcfg.nondomDeg domColor) ^ 2 by ring]
    have h225m2 : 225 * m ^ 2 < 32 * lam_min := by
      have hMul : (225 * m ^ 2) * lam_min ^ 2 < (32 * lam_min) * lam_min ^ 2 := by
        calc
          (225 * m ^ 2) * lam_min ^ 2 = 225 * lam_min ^ 2 * m ^ 2 := by ring
          _ < 256 * (hcfg.nondomDeg domColor) ^ 2 := hSq
          _ = 32 * (8 * (hcfg.nondomDeg domColor) ^ 2) := by ring
          _ < 32 * lam_min ^ 3 := Nat.mul_lt_mul_of_pos_left h8Rho2 (by omega)
          _ = (32 * lam_min) * lam_min ^ 2 := by ring
      exact Nat.lt_of_mul_lt_mul_right hMul
    omega
  refine ⟨m, geom, rfl, hm_ge2, hQuadBound, ?_⟩
  intro hm2
  let Classes := (hcfg.nondomColors domColor).image (stitchedColorClass hcfg domColor)
  let classMult : Finset C → ℕ := fun cl =>
    (((L.filter (fun K => u₀ ∈ K)).filter (fun K => lineColorsAt hcfg domColor u₀ K = cl))).card
  have hSumMult : ∑ cl ∈ Classes, classMult cl = 2 := by
    have hBi : L.filter (fun K => u₀ ∈ K) =
        Classes.biUnion (fun cl =>
          (L.filter (fun K => u₀ ∈ K)).filter (fun K => lineColorsAt hcfg domColor u₀ K = cl)) := by
      ext K
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hKu
        exact ⟨lineColorsAt hcfg domColor u₀ K,
          lineColorsAt_mem_classes hcfg hDomSymm hMuPos hLamMin hLamLB hLocal hDeg hKu.1 hKu.2,
          hKu, rfl⟩
      · rintro ⟨_, _, hKu, _⟩; exact hKu
    have hDisj : Set.PairwiseDisjoint (Classes : Set (Finset C))
        (fun cl => (L.filter (fun K => u₀ ∈ K)).filter
          (fun K => lineColorsAt hcfg domColor u₀ K = cl)) := by
      intro cl₁ _ cl₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro K h₁ h₂
      exact hne ((Finset.mem_filter.1 h₁).2.symm.trans (Finset.mem_filter.1 h₂).2)
    have hCard := Finset.card_biUnion hDisj
    rw [← hBi] at hCard
    exact hCard.symm.trans hm2
  have hMultPos : ∀ cl ∈ Classes, 1 ≤ classMult cl := by
    intro cl hcl
    rcases Finset.mem_image.1 hcl with ⟨i, hi, rfl⟩
    dsimp [classMult]
    rw [card_linesThrough_class_eq hcfg hDomSymm hMuPos hLamMin hLamLB hLocal hDeg u₀ hi,
        ← card_localCliques_eq hcfg hDomSymm hMuPos hLamMin hLamLB hLocal hDeg u₀ hi]
    have hFpos : 0 < (hcfg.fiber u₀ i).card := by
      rw [hcfg.card_fiber u₀ i]; exact hcfg.valency_pos i
    rcases Finset.card_pos.1 hFpos with ⟨v, hv⟩
    have hvi : hcfg.valency i ≤ hcfg.nondomDeg domColor :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    have hThresh_i : 64 * hcfg.valency i * hcfg.domMu domColor ≤
        (hcfg.nondomLambda domColor i) ^ 2 := by
      calc
        64 * hcfg.valency i * hcfg.domMu domColor ≤
            64 * hcfg.nondomDeg domColor * hcfg.domMu domColor :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hvi)
        _ ≤ lam_min ^ 2 := hLocal
        _ ≤ (hcfg.nondomLambda domColor i) ^ 2 := Nat.pow_le_pow_left (hLamLB i hi) 2
    have hPart := localCliques_partition hcfg hDomSymm hMuPos u₀ hi
      (hLamMin.trans (hLamLB i hi)) hThresh_i
    rw [← hPart.2.2.1] at hv
    rcases Finset.mem_biUnion.1 hv with ⟨D, hDP, _⟩
    exact Finset.one_le_card.2 ⟨D, hDP⟩
  have hNoMultOne : ∀ cl ∈ Classes, classMult cl ≠ 1 := by
    intro cl₁ hcl₁ hEq1
    have hAllOne : ∀ cl ∈ Classes, classMult cl = 1 := by
      intro cl hcl
      by_cases hEq : cl = cl₁
      · exact hEq ▸ hEq1
      · have hEr : cl ∈ Classes.erase cl₁ := Finset.mem_erase.2 ⟨hEq, hcl⟩
        have hSumEr : ∑ c ∈ Classes.erase cl₁, classMult c = 1 := by
          have := Finset.add_sum_erase Classes classMult hcl₁
          omega
        have hLe : classMult cl ≤ 1 := by
          rw [← hSumEr]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hEr
        have hGe := hMultPos cl hcl
        omega
    have hClassesCard : Classes.card = 2 := by
      have : ∑ cl ∈ Classes, classMult cl = ∑ _cl ∈ Classes, 1 :=
        Finset.sum_congr rfl fun cl hcl => hAllOne cl hcl
      rw [hSumMult, Finset.sum_const, smul_eq_mul, mul_one] at this
      exact this.symm
    have hAtMostOneOnLine : ∀ K ∈ L, ∀ cl ∈ Classes,
        (K.filter (fun x => lineColorsAt hcfg domColor x K = cl)).card ≤ 1 := by
      intro K hKL cl hcl
      by_contra hgt1
      have h1lt : 1 < (K.filter (fun x => lineColorsAt hcfg domColor x K = cl)).card := by omega
      rcases Finset.one_lt_card.1 h1lt with ⟨a₁, ha₁, a₂, ha₂, ha_ne⟩
      rcases Finset.mem_filter.1 ha₁ with ⟨ha₁K, hLC₁⟩
      rcases Finset.mem_filter.1 ha₂ with ⟨ha₂K, hLC₂⟩
      have ha_adj : G.Adj a₁ a₂ := (Finset.mem_filter.1 hKL).2.1.2.1 ha₁K ha₂K ha_ne
      let j := cfg.color a₁ a₂
      have hjJ : j ∈ hcfg.nondomColors domColor :=
        (hcfg.nondominantGraph_adj_iff domColor hDomSymm a₁ a₂).1 ha_adj
      have hj_ne_diag : j ≠ cfg.diagColor := (hcfg.mem_nondomColors_iff domColor j).1 hjJ |>.2
      have hj_in_cl : j ∈ cl := by
        rw [← hLC₁]
        unfold lineColorsAt
        exact Finset.mem_filter.2 ⟨hjJ, ⟨a₂, Finset.mem_inter.2 ⟨ha₂K,
          Finset.mem_filter.2 ⟨Finset.mem_univ a₂, rfl⟩⟩⟩⟩
      have hjt_in_cl : cfg.transpose j ∈ cl := by
        rw [← hLC₂]
        unfold lineColorsAt
        have ha₂₁ : cfg.color a₂ a₁ = cfg.transpose j := cfg.color_symm a₁ a₂
        exact Finset.mem_filter.2 ⟨hcfg.nondomColors_transpose_mem hDomSymm hjJ,
          ⟨a₁, Finset.mem_inter.2 ⟨ha₁K,
            Finset.mem_filter.2 ⟨Finset.mem_univ a₁, ha₂₁⟩⟩⟩⟩
      have hcl_eq_j : cl = stitchedColorClass hcfg domColor j := by
        have := lineColorsAt_eq_stitchedColorClass hcfg hDomSymm hMuPos hLamMin hLamLB hLocal hDeg
          hKL ha₁K (hLC₁.symm ▸ hj_in_cl)
        exact hLC₁.symm.trans this
      have hcl_eq_jt : cl = stitchedColorClass hcfg domColor (cfg.transpose j) := by
        have := lineColorsAt_eq_stitchedColorClass hcfg hDomSymm hMuPos hLamMin hLamLB hLocal hDeg
          hKL ha₂K (hLC₂.symm ▸ hjt_in_cl)
        exact hLC₂.symm.trans this
      have hUniqueAt : ∀ z : V,
          (((L.filter (fun L' => z ∈ L')).filter
            (fun L' => lineColorsAt hcfg domColor z L' = cl))).card = 1 := by
        intro z
        rw [hcl_eq_j, card_linesThrough_class_eq hcfg hDomSymm hMuPos hLamMin hLamLB hLocal hDeg z hjJ,
            ← card_linesThrough_class_eq hcfg hDomSymm hMuPos hLamMin hLamLB hLocal hDeg u₀ hjJ,
            ← hcl_eq_j]
        exact hAllOne cl hcl
      have hAllInK : ∀ z : V, z ∈ K ∧ lineColorsAt hcfg domColor z K = cl := by
        intro z
        have hPath := cfg.primitive j hj_ne_diag a₁ z
        induction hPath with
        | refl => exact ⟨ha₁K, hLC₁⟩
        | @tail x y _ hxy ih =>
          have hxy_adj : G.Adj x y := by
            rw [hcfg.nondominantGraph_adj_iff, hxy]; exact hjJ
          rcases (geom.adj_iff_mem_line hxy_adj.ne).1 hxy_adj with ⟨K', hK'L, hxK', hyK'⟩
          have hj_xK' : j ∈ lineColorsAt hcfg domColor x K' := by
            unfold lineColorsAt
            exact Finset.mem_filter.2 ⟨hjJ, ⟨y, Finset.mem_inter.2 ⟨hyK',
              Finset.mem_filter.2 ⟨Finset.mem_univ y, hxy⟩⟩⟩⟩
          have hLC_xK' : lineColorsAt hcfg domColor x K' = cl :=
            (lineColorsAt_eq_stitchedColorClass hcfg hDomSymm hMuPos hLamMin hLamLB hLocal hDeg
              hK'L hxK' hj_xK').trans hcl_eq_j.symm
          have hjt_yK' : cfg.transpose j ∈ lineColorsAt hcfg domColor y K' := by
            unfold lineColorsAt
            have hyx : cfg.color y x = cfg.transpose j := by rw [cfg.color_symm x y, hxy]
            exact Finset.mem_filter.2 ⟨hcfg.nondomColors_transpose_mem hDomSymm hjJ,
              ⟨x, Finset.mem_inter.2 ⟨hxK',
                Finset.mem_filter.2 ⟨Finset.mem_univ x, hyx⟩⟩⟩⟩
          have hLC_yK' : lineColorsAt hcfg domColor y K' = cl :=
            (lineColorsAt_eq_stitchedColorClass hcfg hDomSymm hMuPos hLamMin hLamLB hLocal hDeg
              hK'L hyK' hjt_yK').trans hcl_eq_jt.symm
          have hEqK : K' = K := by
            rcases Finset.card_eq_one.1 (hUniqueAt x) with ⟨Kstar, hKstar⟩
            have h1 : K' ∈ ({Kstar} : Finset (Finset V)) :=
              hKstar ▸ Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hK'L, hxK'⟩, hLC_xK'⟩
            have h2 : K ∈ ({Kstar} : Finset (Finset V)) :=
              hKstar ▸ Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hKL, ih.1⟩, ih.2⟩
            rw [Finset.mem_singleton] at h1 h2
            exact h1.trans h2.symm
          exact ⟨hEqK ▸ hyK', hEqK ▸ hLC_yK'⟩
      rcases cfg.color_surj domColor with ⟨w₁, w₂, hw⟩
      have hw_ne : w₁ ≠ w₂ := fun hEq => hDomNe ((cfg.color_diag_iff w₁ w₂).2 hEq ▸ hw).symm
      have hw_na : ¬ G.Adj w₁ w₂ := (hcfg.not_nondominantGraph_adj_iff hDomSymm hw_ne).2 hw
      exact hw_na ((Finset.mem_filter.1 hKL).2.1.2.1 (hAllInK w₁).1 (hAllInK w₂).1 hw_ne)
    have hK₀ : ∃ K₀ ∈ L, u₀ ∈ K₀ := by
      have : 0 < (L.filter (fun K => u₀ ∈ K)).card := by omega
      rcases Finset.card_pos.1 this with ⟨K₀, hK₀⟩
      exact ⟨K₀, (Finset.mem_filter.1 hK₀).1, (Finset.mem_filter.1 hK₀).2⟩
    rcases hK₀ with ⟨K₀, hK₀L, _⟩
    have hSubBi : K₀ ⊆ Classes.biUnion
        (fun cl => K₀.filter (fun x => lineColorsAt hcfg domColor x K₀ = cl)) := by
      intro x hxK₀
      exact Finset.mem_biUnion.2 ⟨lineColorsAt hcfg domColor x K₀,
        lineColorsAt_mem_classes hcfg hDomSymm hMuPos hLamMin hLamLB hLocal hDeg hK₀L hxK₀,
        Finset.mem_filter.2 ⟨hxK₀, rfl⟩⟩
    have hK₀Le2 : K₀.card ≤ 2 := by
      calc
        K₀.card ≤ ∑ cl ∈ Classes,
            (K₀.filter (fun x => lineColorsAt hcfg domColor x K₀ = cl)).card :=
          (Finset.card_le_card hSubBi).trans Finset.card_biUnion_le
        _ ≤ ∑ _cl ∈ Classes, 1 := Finset.sum_le_sum (hAtMostOneOnLine K₀ hK₀L)
        _ = Classes.card := by simp
        _ = 2 := hClassesCard
    have hK₀Ge := emergentLines_card_ge hcfg hDomSymm hMuPos hLamMin hLamLB hLocal hK₀L
    omega
  have hAllMultTwo : ∀ i ∈ hcfg.nondomColors domColor,
      classMult (stitchedColorClass hcfg domColor i) = 2 := by
    intro i hi
    have hMem : stitchedColorClass hcfg domColor i ∈ Classes := Finset.mem_image_of_mem _ hi
    have hGe2 : 2 ≤ classMult (stitchedColorClass hcfg domColor i) := by
      have h1 := hMultPos _ hMem
      have h2 := hNoMultOne _ hMem
      omega
    have hLe2 : classMult (stitchedColorClass hcfg domColor i) ≤ 2 := by
      rw [← hSumMult]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hMem
    omega
  intro K hKL u huK i hi
  have hAllLinesMeet : ((L.filter (fun L' => u ∈ L')).filter
      (fun L' => (L' ∩ hcfg.fiber u i).Nonempty)) = L.filter (fun L' => u ∈ L') := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    rw [hm_eq u, hm2,
        card_linesThrough_inter_fiber_eq hcfg hDomSymm hMuPos hLamMin hLamLB hLocal u hi,
        card_localCliques_eq hcfg hDomSymm hMuPos hLamMin hLamLB hLocal hDeg u hi,
        ← card_linesThrough_class_eq hcfg hDomSymm hMuPos hLamMin hLamLB hLocal hDeg u₀ hi]
    exact le_of_eq (hAllMultTwo i hi).symm
  have hKu : K ∈ L.filter (fun L' => u ∈ L') := Finset.mem_filter.2 ⟨hKL, huK⟩
  rw [← hAllLinesMeet] at hKu
  have hNon : (K ∩ hcfg.fiber u i).Nonempty := (Finset.mem_filter.1 hKu).2
  have hKF := emergentLine_inter_fiber_mem_localCliques hcfg hDomSymm hMuPos hLamMin hLamLB
    hLocal hKL huK hi hNon
  exact ⟨hKF.2.1, hKF.2.2⟩

end TruthMines.CliqueGeometrySplitting
