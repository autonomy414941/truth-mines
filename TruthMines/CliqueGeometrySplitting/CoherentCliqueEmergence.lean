module

public import TruthMines.CliqueGeometrySplitting.CliqueEmergence
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ZMod.Basic

/-!
# Unified High-`λ` Splitting Dichotomy and Packaging Corollaries for Arbitrary-Rank PCCs

Completes the finite, non-asymptotic classification and 1-dimensional naive-refinement splitting
dichotomy for arbitrary-rank primitive coherent configurations under `32 ≤ lam_min`,
`64 * ρ * μ ≤ lam_min ^ 2` (or its `μ`-free form `64 * ρ ^ 3 ≤ (|V| - 1 - ρ) * lam_min ^ 2`), and
`8 * ρ ^ 3 ≤ lam_min ^ 4` (covering growing point-degree families such as `m = ⌊q^{0.3}⌋` parallel
classes in an affine plane of order `q`):

1. **`m = 2` Rank Bound (`|J|^2 ≤ μ ≤ 4`)**:
   Whenever the emergent `PointRegularCliqueGeometry` on `G(𝔛)` has `m = 2` lines through every
   vertex, every line meets every nondominant fiber `𝔛_i(u)` in at least `15 * λ_i / 16 + 2 ≥ 32`
   vertices, forcing `1 ≤ p^{domColor}_{i, j}` for all `i, j ∈ J` and `|J|^2 ≤ μ ≤ 4` (`|J| ∈ {1, 2}`).
2. **Rank-3 (`|J| = 1`) Exceptional Line-Graph Classification (`T(s)` and `L_2(s)`)**:
   When `m = 2` and `|J| = 1`, all emergent lines have a common size `t ∈ {λ + 1, λ + 2}`, giving
   the rank-3 line-graph exceptions `G(𝔛) ≃g triangularGraph s` (`t = λ + 1`) or
   `G(𝔛) ≃g squareLatticeGraph t` (`t = λ + 2`) (cf. Sun & Wilmes, `arXiv:1510.02195`,
   Theorem 2.5(a)).
3. **Rank-4 (`|J| = 2`) Asymmetric Oriented-`T(s)` Logarithmic Splitting**:
   When `m = 2` and `|J| = 2`, `μ = 4` forces every two distinct lines to intersect (`G(𝔛) ≃g T(s)`),
   checking all 3 opposite pairings on the 6-vertex octahedron forces `J = {c₁, c₁^*}` with
   `c₁^* ≠ c₁`, and monochromatic triangle double counting (`p^i_{i, i^*} = p^i_{i, i} = p^i_{i^*, i}`)
   splits the configuration under `cfgWlColor` in at most `24 * (⌊ln |V|⌋ + 1)` pins (giving a
   finite proof of Sun & Wilmes, `arXiv:1510.02195`, Theorem 2.5(b) and Lemma 3.5, which handles
   any regular-tournament line orientation of `T(s)` without needing to rule out its existence).
4. **Unified High-`λ` Dichotomy (`pcc_high_lambda_dichotomy`, `pcc_high_lambda_dichotomy_of_nondomDeg`,
   and `ConfigAut` corollary `pcc_high_lambda_card_aut_dichotomy`)**:
   Exempting the rank-3 `T(s)` and `L_2(s)` families, splits every qualifying PCC within
   `pccHighLambdaPinBound |V| lam_min = O((1 + |V| / lam_min^2)^4 log |V|)` pins. In the dense
   regime `lam_min = Ω(√|V|)` with `m ≥ 3` cliques per vertex, this improves the
   `O(|V|^{1/4} (log |V|)^{1/2})` good-triple bound of Sun & Wilmes (`arXiv:1510.02195`,
   Lemma 3.4(b) and Section 9, Lemmas 9.2 and 9.4) to `O(log |V|)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.CliqueGeometrySplitting

open scoped BigOperators

/-! ## Classical Exceptional Line-Graph Families `T(s)` and `L_2(s)` -/

/-- The triangular graph `T(s) = J(s, 2)`: vertices are 2-element subsets of `Fin s`, adjacent iff
they intersect in 1 element. -/
def triangularGraph (s : ℕ) : SimpleGraph { A : Finset (Fin s) // A.card = 2 } where
  Adj A B := (A.1 ∩ B.1).card = 1
  symm := ⟨fun _ _ h => by rwa [Finset.inter_comm]⟩
  loopless := ⟨fun A h => by
    rw [Finset.inter_self, A.2] at h
    cases h⟩

/-- The square lattice graph `L_2(s) = H(2, s)`: vertices are `Fin s × Fin s`, adjacent iff
distinct and agreeing in row or column. -/
def squareLatticeGraph (s : ℕ) : SimpleGraph (Fin s × Fin s) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr h2.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `G` belongs to the two rank-3 line-graph Cameron exception families `T(s)` or `L_2(s)`. -/
def IsTriangularOrSquareLattice {V : Type*} (G : SimpleGraph V) : Prop :=
  (∃ s : ℕ, 3 ≤ s ∧ Nonempty (G ≃g triangularGraph s)) ∨
    (∃ s : ℕ, 2 ≤ s ∧ Nonempty (G ≃g squareLatticeGraph s))

/-- Explicit parameter-dependent individualization budget
`max (cliqueGeomPinBound n (15 * lam_min / 16 + 2)) (24 * (⌊ln n⌋ + 1))`
(`= O((1 + n / lam_min^2)^4 log n)` in general, and `O(log n)` when `lam_min = Ω(√n)`) governing
both the `m ≥ 3` multi-type clique-geometry branch and the `m = 2` rank-4 asymmetric branch. -/
noncomputable def pccHighLambdaPinBound (n lam_min : ℕ) : ℕ :=
  max (cliqueGeomPinBound n (15 * lam_min / 16 + 2))
    (24 * (Nat.floor (Real.log (n : ℝ)) + 1))

/-! ## `m = 2` Point-Regular Geometry Infrastructure -/

section MTwoGeometry

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {t_min : ℕ}

/-- When `m = 2`, for every `u ∈ C` (`C ∈ geom.lines`), there is a unique second line in
`geom.lines` passing through `u`. -/
private noncomputable def otherLine (geom : PointRegularCliqueGeometry G 2 t_min)
    {C : Finset V} (hC : C ∈ geom.lines) {u : V} (hu : u ∈ C) : Finset V := by
  classical
  have hmem : C ∈ geom.linesThrough u := (geom.mem_linesThrough_iff).2 ⟨hC, hu⟩
  have hcard1 : ((geom.linesThrough u).erase C).card = 1 := by
    rw [Finset.card_erase_of_mem hmem, geom.card_linesThrough u]
  exact Classical.choose (Finset.card_eq_one.1 hcard1)

private lemma otherLine_erase_eq (geom : PointRegularCliqueGeometry G 2 t_min)
    {C : Finset V} (hC : C ∈ geom.lines) {u : V} (hu : u ∈ C) :
    (geom.linesThrough u).erase C = {otherLine geom hC hu} := by
  classical
  have hmem : C ∈ geom.linesThrough u := (geom.mem_linesThrough_iff).2 ⟨hC, hu⟩
  have hcard1 : ((geom.linesThrough u).erase C).card = 1 := by
    rw [Finset.card_erase_of_mem hmem, geom.card_linesThrough u]
  exact Classical.choose_spec (Finset.card_eq_one.1 hcard1)

private lemma otherLine_spec (geom : PointRegularCliqueGeometry G 2 t_min)
    {C : Finset V} (hC : C ∈ geom.lines) {u : V} (hu : u ∈ C) :
    otherLine geom hC hu ∈ geom.lines ∧
    u ∈ otherLine geom hC hu ∧
    otherLine geom hC hu ≠ C ∧
    geom.linesThrough u = {C, otherLine geom hC hu} := by
  classical
  have hEr := otherLine_erase_eq geom hC hu
  have hInEr : otherLine geom hC hu ∈ (geom.linesThrough u).erase C := by
    rw [hEr]; exact Finset.mem_singleton_self _
  rcases Finset.mem_erase.1 hInEr with ⟨hne, hLT⟩
  rcases (geom.mem_linesThrough_iff).1 hLT with ⟨hMem, huMem⟩
  have hC_LT : C ∈ geom.linesThrough u := (geom.mem_linesThrough_iff).2 ⟨hC, hu⟩
  have hPair : geom.linesThrough u = {C, otherLine geom hC hu} := by
    rw [← Finset.insert_erase hC_LT, hEr]
  exact ⟨hMem, huMem, hne, hPair⟩

private lemma neighborFinset_eq_union_of_m_two [DecidableRel G.Adj]
    (geom : PointRegularCliqueGeometry G 2 t_min)
    {C : Finset V} (hC : C ∈ geom.lines) {u : V} (hu : u ∈ C) :
    G.neighborFinset u = (C.erase u) ∪ ((otherLine geom hC hu).erase u) ∧
    Disjoint (C.erase u) ((otherLine geom hC hu).erase u) := by
  classical
  rcases otherLine_spec geom hC hu with ⟨hO, huO, hOneC, hLT⟩
  refine ⟨?_, ?_⟩
  · ext v
    simp only [G.mem_neighborFinset, Finset.mem_union, Finset.mem_erase]
    constructor
    · intro huv
      rcases (geom.adj_iff_mem_line huv.ne).1 huv with ⟨K, hKL, huK, hvK⟩
      have hK_LT : K ∈ geom.linesThrough u := (geom.mem_linesThrough_iff).2 ⟨hKL, huK⟩
      rw [hLT, Finset.mem_insert, Finset.mem_singleton] at hK_LT
      rcases hK_LT with rfl | rfl
      · exact Or.inl ⟨huv.ne.symm, hvK⟩
      · exact Or.inr ⟨huv.ne.symm, hvK⟩
    · rintro (⟨hvu, hvC⟩ | ⟨hvu, hvO⟩)
      · exact (geom.adj_iff_mem_line (Ne.symm hvu)).2 ⟨C, hC, hu, hvC⟩
      · exact (geom.adj_iff_mem_line (Ne.symm hvu)).2 ⟨otherLine geom hC hu, hO, huO, hvO⟩
  · rw [Finset.disjoint_left]
    intro v hvC hvO
    rcases Finset.mem_erase.1 hvC with ⟨hvu, hvC'⟩
    have hvO' := (Finset.mem_erase.1 hvO).2
    exact hOneC (geom.eq_of_mem_of_mem hO hC (Ne.symm hvu) huO hvO' hu hvC')

private lemma card_neighbors_on_otherLine_le_one [DecidableRel G.Adj]
    (geom : PointRegularCliqueGeometry G 2 t_min)
    {C : Finset V} (hC : C ∈ geom.lines) {u x : V} (hu : u ∈ C) (hx : x ∈ C.erase u) :
    (G.neighborFinset x ∩ ((otherLine geom hC hu).erase u)).card ≤ 1 := by
  classical
  rcases Finset.mem_erase.1 hx with ⟨hxu, hxC⟩
  rcases otherLine_spec geom hC hu with ⟨hOu, huOu, hOu_neC, _⟩
  rcases otherLine_spec geom hC hxC with ⟨hOx, hxOx, hOx_neC, hLTx⟩
  have hOx_ne_Ou : otherLine geom hC hxC ≠ otherLine geom hC hu := by
    intro hEq
    have hxOu : x ∈ otherLine geom hC hu := hEq ▸ hxOx
    exact hOu_neC (geom.eq_of_mem_of_mem hOu hC (Ne.symm hxu) huOu hxOu hu hxC)
  have hSub : G.neighborFinset x ∩ ((otherLine geom hC hu).erase u) ⊆
      otherLine geom hC hxC ∩ otherLine geom hC hu := by
    intro y hy
    rcases Finset.mem_inter.1 hy with ⟨hxyN, hyEr⟩
    rcases Finset.mem_erase.1 hyEr with ⟨hyu, hyOu⟩
    have hxy : G.Adj x y := (G.mem_neighborFinset x y).1 hxyN
    rcases (geom.adj_iff_mem_line hxy.ne).1 hxy with ⟨K, hKL, hxK, hyK⟩
    have hK_LT : K ∈ geom.linesThrough x := (geom.mem_linesThrough_iff).2 ⟨hKL, hxK⟩
    rw [hLTx, Finset.mem_insert, Finset.mem_singleton] at hK_LT
    rcases hK_LT with rfl | rfl
    · exfalso
      exact hOu_neC (geom.eq_of_mem_of_mem hOu hC (Ne.symm hyu) huOu hyOu hu hyK)
    · exact Finset.mem_inter.2 ⟨hyK, hyOu⟩
  exact (Finset.card_le_card hSub).trans (geom.pair_inter_le_one hOx hOu hOx_ne_Ou)

private lemma card_line_eq_lines_card_sub_one
    (geom : PointRegularCliqueGeometry G 2 t_min)
    (hAllInter : ∀ A ∈ geom.lines, ∀ B ∈ geom.lines, A ≠ B → (A ∩ B).Nonempty)
    {K : Finset V} (hK : K ∈ geom.lines) :
    K.card = geom.lines.card - 1 := by
  classical
  have hBij : K.card = (geom.lines.erase K).card := by
    refine Finset.card_bij (fun u hu => otherLine geom hK hu) ?_ ?_ ?_
    · intro u hu
      rcases otherLine_spec geom hK hu with ⟨hO, _, hne, _⟩
      exact Finset.mem_erase.2 ⟨hne, hO⟩
    · intro u₁ hu₁ u₂ hu₂ hEq
      by_contra hneU
      rcases otherLine_spec geom hK hu₁ with ⟨hO₁, hu₁O, hneK, _⟩
      have hu₂O : u₂ ∈ otherLine geom hK hu₁ := hEq ▸ (otherLine_spec geom hK hu₂).2.1
      exact hneK (geom.eq_of_mem_of_mem hO₁ hK hneU hu₁O hu₂O hu₁ hu₂)
    · intro A hA
      rcases Finset.mem_erase.1 hA with ⟨hAneK, hAL⟩
      rcases hAllInter K hK A hAL hAneK.symm with ⟨u, huKA⟩
      rcases Finset.mem_inter.1 huKA with ⟨huK, huA⟩
      refine ⟨u, huK, ?_⟩
      have hA_er : A ∈ (geom.linesThrough u).erase K :=
        Finset.mem_erase.2 ⟨hAneK, (geom.mem_linesThrough_iff).2 ⟨hAL, huA⟩⟩
      rw [otherLine_erase_eq geom hK huK, Finset.mem_singleton] at hA_er
      exact hA_er.symm
  rw [hBij, Finset.card_erase_of_mem hK]

private lemma iso_triangularGraph_of_all_lines_intersect
    (geom : PointRegularCliqueGeometry G 2 t_min)
    (hAllInter : ∀ A ∈ geom.lines, ∀ B ∈ geom.lines, A ≠ B → (A ∩ B).Nonempty) :
    Nonempty (G ≃g triangularGraph geom.lines.card) := by
  classical
  let s := geom.lines.card
  let Lsub := { L : Finset V // L ∈ geom.lines }
  have hCardSub : Fintype.card Lsub = s := Fintype.card_coe geom.lines
  let eL : Lsub ≃ Fin s := Fintype.equivOfCardEq (by rw [hCardSub, Fintype.card_fin])
  let emb : Lsub ↪ Fin s := eL.toEmbedding
  let toSubSet : V → Finset Lsub := fun u =>
    geom.lines.attach.filter (fun L => u ∈ L.1)
  have hCardToSub : ∀ u : V, (toSubSet u).card = 2 := by
    intro u
    have hBij : (toSubSet u).card = (geom.linesThrough u).card := by
      refine Finset.card_bij (fun L _ => L.1) ?_ ?_ ?_
      · intro L hL
        rcases Finset.mem_filter.1 hL with ⟨_, huL⟩
        exact (geom.mem_linesThrough_iff).2 ⟨L.2, huL⟩
      · intro L₁ _ L₂ _ hEq
        exact Subtype.ext hEq
      · intro K hK
        rcases (geom.mem_linesThrough_iff).1 hK with ⟨hKL, huK⟩
        exact ⟨⟨K, hKL⟩, Finset.mem_filter.2 ⟨Finset.mem_attach _ _, huK⟩, rfl⟩
    rw [hBij, geom.card_linesThrough u]
  let φ : V → { A : Finset (Fin s) // A.card = 2 } := fun u =>
    ⟨(toSubSet u).map emb, by rw [Finset.card_map, hCardToSub u]⟩
  have hInterSubCard : ∀ u v : V,
      ((φ u).1 ∩ (φ v).1).card = (geom.linesThrough u ∩ geom.linesThrough v).card := by
    intro u v
    dsimp [φ]
    rw [← Finset.map_inter, Finset.card_map]
    refine Finset.card_bij (fun L _ => L.1) ?_ ?_ ?_
    · intro L hL
      rcases Finset.mem_inter.1 hL with ⟨hLu, hLv⟩
      exact Finset.mem_inter.2
        ⟨(geom.mem_linesThrough_iff).2 ⟨L.2, (Finset.mem_filter.1 hLu).2⟩,
         (geom.mem_linesThrough_iff).2 ⟨L.2, (Finset.mem_filter.1 hLv).2⟩⟩
    · intro L₁ _ L₂ _ hEq
      exact Subtype.ext hEq
    · intro K hK
      rcases Finset.mem_inter.1 hK with ⟨hKu, hKv⟩
      rcases (geom.mem_linesThrough_iff).1 hKu with ⟨hKL, huK⟩
      have hvK := ((geom.mem_linesThrough_iff).1 hKv).2
      exact ⟨⟨K, hKL⟩, Finset.mem_inter.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_attach _ _, huK⟩,
         Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hvK⟩⟩, rfl⟩
  have hInj : Function.Injective φ := by
    intro u v hEq
    by_contra hne
    have hle := geom.card_linesThrough_inter_le_one hne
    have h2 : ((φ u).1 ∩ (φ v).1).card = 2 := by
      rw [congrArg Subtype.val hEq, Finset.inter_self, (φ v).2]
    rw [hInterSubCard u v] at h2
    omega
  have hSurj : Function.Surjective φ := by
    rintro ⟨A, hA2⟩
    rcases Finset.card_eq_two.1 hA2 with ⟨i₁, i₂, hi_ne, rfl⟩
    let L₁ := eL.symm i₁
    let L₂ := eL.symm i₂
    have hL_ne : L₁.1 ≠ L₂.1 := fun h => hi_ne (by
      have hSubEq : L₁ = L₂ := Subtype.ext h
      simpa [L₁, L₂] using congrArg eL hSubEq)
    rcases hAllInter L₁.1 L₁.2 L₂.1 L₂.2 hL_ne with ⟨u, hu12⟩
    rcases Finset.mem_inter.1 hu12 with ⟨hu1, hu2⟩
    refine ⟨u, Subtype.ext ?_⟩
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with hj1 | hj2
      · subst j
        dsimp [φ, toSubSet, emb]
        exact Finset.mem_map.2 ⟨L₁, Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hu1⟩,
          eL.apply_symm_apply i₁⟩
      · subst j
        dsimp [φ, toSubSet, emb]
        exact Finset.mem_map.2 ⟨L₂, Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hu2⟩,
          eL.apply_symm_apply i₂⟩
    · rw [(φ u).2, Finset.card_pair hi_ne]
  let eqv : V ≃ { A : Finset (Fin s) // A.card = 2 } :=
    Equiv.ofBijective φ ⟨hInj, hSurj⟩
  refine ⟨{
    toEquiv := eqv
    map_rel_iff' := ?_
  }⟩
  intro u v
  change ((φ u).1 ∩ (φ v).1).card = 1 ↔ G.Adj u v
  rw [hInterSubCard u v]
  constructor
  · intro hCard1
    have hne : u ≠ v := by
      intro hEq; subst hEq
      rw [Finset.inter_self, geom.card_linesThrough u] at hCard1
      cases hCard1
    by_contra hNotAdj
    rw [geom.linesThrough_inter_eq_empty_of_not_adj hne hNotAdj, Finset.card_empty] at hCard1
    cases hCard1
  · intro hAdj
    rw [geom.linesThrough_inter_eq_of_adj hAdj, Finset.card_singleton]

end MTwoGeometry


/-! ## `m = 2` Rank Bound and Rank-3 (`|J| = 1`) Line-Graph Classification -/

section MTwoClassification

variable {V C : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype C] [DecidableEq C]

omit [Nonempty V] in
private lemma domMu_le_four_of_m_two
    (cfg : PrimitiveCoherentConfig V C) {domColor : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    {t_min : ℕ}
    (geom : PointRegularCliqueGeometry (cfg.nondominantGraph domColor hDomSymm) 2 t_min) :
    cfg.domMu domColor ≤ 4 := by
  classical
  let G := cfg.nondominantGraph domColor hDomSymm
  rcases cfg.color_surj domColor with ⟨x, y, hxy⟩
  have hxy_ne : x ≠ y := fun hEq => hDomNe ((cfg.color_diag_iff x y).2 hEq ▸ hxy).symm
  have hxy_na : ¬ G.Adj x y := (cfg.not_nondominantGraph_adj_iff hDomSymm hxy_ne).2 hxy
  rw [← cfg.card_common_neighbors_of_domColor hDomSymm hxy]
  let P := geom.linesThrough x ×ˢ geom.linesThrough y
  have hSub : G.neighborFinset x ∩ G.neighborFinset y ⊆ P.biUnion (fun p => p.1 ∩ p.2) := by
    intro z hz
    rcases Finset.mem_inter.1 hz with ⟨hxzN, hyzN⟩
    have hxz : G.Adj x z := (G.mem_neighborFinset x z).1 hxzN
    have hyz : G.Adj y z := (G.mem_neighborFinset y z).1 hyzN
    rcases (geom.adj_iff_mem_line hxz.ne).1 hxz with ⟨Ax, hAx, hxAx, hzAx⟩
    rcases (geom.adj_iff_mem_line hyz.ne).1 hyz with ⟨Ay, hAy, hyAy, hzAy⟩
    exact Finset.mem_biUnion.2 ⟨(Ax, Ay), Finset.mem_product.2
      ⟨(geom.mem_linesThrough_iff).2 ⟨hAx, hxAx⟩,
       (geom.mem_linesThrough_iff).2 ⟨hAy, hyAy⟩⟩,
      Finset.mem_inter.2 ⟨hzAx, hzAy⟩⟩
  have hEachLe : ∀ p ∈ P, (p.1 ∩ p.2).card ≤ 1 := by
    rintro ⟨Ax, Ay⟩ hp
    rcases Finset.mem_product.1 hp with ⟨hAxLT, hAyLT⟩
    have hneL : Ax ≠ Ay := by
      intro hEq
      have hIn : Ax ∈ geom.linesThrough x ∩ geom.linesThrough y :=
        Finset.mem_inter.2 ⟨hAxLT, hEq ▸ hAyLT⟩
      rw [geom.linesThrough_inter_eq_empty_of_not_adj hxy_ne hxy_na] at hIn
      exact Finset.notMem_empty Ax hIn
    exact geom.pair_inter_le_one
      ((geom.mem_linesThrough_iff).1 hAxLT).1
      ((geom.mem_linesThrough_iff).1 hAyLT).1 hneL
  calc
    (G.neighborFinset x ∩ G.neighborFinset y).card
        ≤ ∑ p ∈ P, (p.1 ∩ p.2).card := (Finset.card_le_card hSub).trans Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ P, 1 := Finset.sum_le_sum hEachLe
    _ = P.card := by simp
    _ = 4 := by
      dsimp [P]
      rw [Finset.card_product, geom.card_linesThrough x, geom.card_linesThrough y]

private lemma one_le_p_domColor_of_m_two
    (cfg : PrimitiveCoherentConfig V C) {domColor : C}
    (hDomSymm : cfg.transpose domColor = domColor)
    {lam_min : ℕ} (hLamMin : 32 ≤ lam_min)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (geom : PointRegularCliqueGeometry
      (cfg.nondominantGraph domColor hDomSymm) 2 (15 * lam_min / 16 + 2))
    (hFibers : ∀ K ∈ geom.lines, ∀ u ∈ K, ∀ i ∈ cfg.nondomColors domColor,
      15 * cfg.nondomLambda domColor i / 16 + 2 ≤ (K ∩ cfg.fiber u i).card ∧
      (K ∩ cfg.fiber u i).card ≤ cfg.nondomLambda domColor i + 1)
    {i j : C} (hi : i ∈ cfg.nondomColors domColor) (hj : j ∈ cfg.nondomColors domColor) :
    1 ≤ cfg.p domColor i j := by
  classical
  obtain ⟨u⟩ := ‹Nonempty V›
  let G := cfg.nondominantGraph domColor hDomSymm
  have hLTu : 0 < (geom.linesThrough u).card := by rw [geom.card_linesThrough u]; omega
  rcases Finset.card_pos.1 hLTu with ⟨C₁, hC₁LT⟩
  rcases (geom.mem_linesThrough_iff).1 hC₁LT with ⟨hC₁, huC₁⟩
  let C₂ := otherLine geom hC₁ huC₁
  rcases otherLine_spec geom hC₁ huC₁ with ⟨hC₂, huC₂, hC₂_ne_C₁, _⟩
  have hit : cfg.transpose i ∈ cfg.nondomColors domColor :=
    cfg.nondomColors_transpose_mem hDomSymm hi
  have hC₁_it := (hFibers C₁ hC₁ u huC₁ (cfg.transpose i) hit).1
  have hPos₁ : 0 < (C₁ ∩ cfg.fiber u (cfg.transpose i)).card := by omega
  rcases Finset.card_pos.1 hPos₁ with ⟨x, hx₁⟩
  rcases Finset.mem_inter.1 hx₁ with ⟨hxC₁, hxFit⟩
  have hxu : x ≠ u := by
    intro hEq; subst hEq
    have : cfg.color x x = cfg.transpose i := (Finset.mem_filter.1 hxFit).2
    rw [(cfg.color_diag_iff x x).2 rfl] at this
    exact cfg.diagColor_not_mem_nondomColors domColor (this ▸ hit)
  have hx_er : x ∈ C₁.erase u := Finset.mem_erase.2 ⟨hxu, hxC₁⟩
  have hAdjLe1 : (G.neighborFinset x ∩ (C₂.erase u)).card ≤ 1 :=
    card_neighbors_on_otherLine_le_one geom hC₁ huC₁ hx_er
  have hC₂_j_sub : C₂ ∩ cfg.fiber u j ⊆ C₂.erase u := by
    intro y hy
    rcases Finset.mem_inter.1 hy with ⟨hyC₂, hyFj⟩
    have hyu : y ≠ u := by
      intro hEq; subst hEq
      have : cfg.color y y = j := (Finset.mem_filter.1 hyFj).2
      rw [(cfg.color_diag_iff y y).2 rfl] at this
      exact cfg.diagColor_not_mem_nondomColors domColor (this ▸ hj)
    exact Finset.mem_erase.2 ⟨hyu, hyC₂⟩
  have hAdjSubLe1 : (G.neighborFinset x ∩ (C₂ ∩ cfg.fiber u j)).card ≤ 1 :=
    (Finset.card_le_card (Finset.inter_subset_inter_left hC₂_j_sub)).trans hAdjLe1
  have hC₂_j_card : 2 ≤ (C₂ ∩ cfg.fiber u j).card := by
    have := (hFibers C₂ hC₂ u huC₂ j hj).1
    have := hLamMin.trans (hLamLB j hj)
    omega
  have hDiffPos : 0 < ((C₂ ∩ cfg.fiber u j) \ (G.neighborFinset x ∩ (C₂ ∩ cfg.fiber u j))).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_right (s₁ := G.neighborFinset x) (s₂ := C₂ ∩ cfg.fiber u j))
    omega
  rcases Finset.card_pos.1 hDiffPos with ⟨y, hyDiff⟩
  rcases Finset.mem_sdiff.1 hyDiff with ⟨hyC₂j, hyNotNx⟩
  have hy_na : ¬ G.Adj x y := fun hxy =>
    hyNotNx (Finset.mem_inter.2 ⟨(G.mem_neighborFinset x y).2 hxy, hyC₂j⟩)
  have hy_er : y ∈ C₂.erase u := hC₂_j_sub hyC₂j
  have hxy_ne : x ≠ y := fun hEq =>
    Finset.disjoint_left.1 (neighborFinset_eq_union_of_m_two geom hC₁ huC₁).2 hx_er (hEq ▸ hy_er)
  have hDom_xy : cfg.color x y = domColor :=
    (cfg.not_nondominantGraph_adj_iff hDomSymm hxy_ne).1 hy_na
  rw [← cfg.coherent i j hDom_xy]
  have hxu_col : cfg.color x u = i := by
    rw [cfg.color_symm u x, (Finset.mem_filter.1 hxFit).2, cfg.transpose_involutive]
  have huy_col : cfg.color u y = j := (Finset.mem_filter.1 (Finset.mem_inter.1 hyC₂j).2).2
  exact Finset.one_le_card.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hxu_col, huy_col⟩⟩

private lemma rank_three_m_two_isTriangularOrSquareLattice
    (cfg : PrimitiveCoherentConfig V C) {domColor : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    {lam_min : ℕ} (hLamMin : 32 ≤ lam_min)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (geom : PointRegularCliqueGeometry
      (cfg.nondominantGraph domColor hDomSymm) 2 (15 * lam_min / 16 + 2))
    (hJ1 : (cfg.nondomColors domColor).card = 1) :
    Fintype.card C = 3 ∧
      IsTriangularOrSquareLattice (cfg.nondominantGraph domColor hDomSymm) := by
  classical
  let G := cfg.nondominantGraph domColor hDomSymm
  have hCardC : Fintype.card C = 3 := by
    have h1 : cfg.diagColor ∈ (Finset.univ : Finset C) := Finset.mem_univ _
    have h2 : domColor ∈ (Finset.univ : Finset C).erase cfg.diagColor :=
      Finset.mem_erase.2 ⟨hDomNe, Finset.mem_univ _⟩
    have hJeq : cfg.nondomColors domColor = ((Finset.univ : Finset C).erase cfg.diagColor).erase domColor := rfl
    have hc1 := Finset.card_erase_of_mem h2
    have hc2 := Finset.card_erase_of_mem h1
    rw [← hJeq, hJ1, hc2, Finset.card_univ] at hc1
    have := cfg.rank_ge_three
    omega
  refine ⟨hCardC, ?_⟩
  rcases Finset.card_eq_one.1 hJ1 with ⟨c₁, hJ_eq⟩
  have hc₁J : c₁ ∈ cfg.nondomColors domColor := by rw [hJ_eq]; exact Finset.mem_singleton_self c₁
  have hc₁_ne_diag : c₁ ≠ cfg.diagColor := (cfg.mem_nondomColors_iff domColor c₁).1 hc₁J |>.2
  let lam := cfg.nondomLambda domColor c₁
  have hlam32 : 32 ≤ lam := hLamMin.trans (hLamLB c₁ hc₁J)
  have hFiberEqN : ∀ u : V, cfg.fiber u c₁ = G.neighborFinset u := by
    intro u
    ext v
    simp only [HomogeneousCoherentConfig.fiber, Finset.mem_filter, Finset.mem_univ, true_and,
      G.mem_neighborFinset]
    change cfg.color u v = c₁ ↔ cfg.color u v ∈ cfg.nondomColors domColor
    rw [hJ_eq, Finset.mem_singleton]
  -- Every line `K ∈ geom.lines` has size `lam + 1` or `lam + 2`, and the number of cross-neighbors
  -- from any `x ∈ K \ {u}` into `(otherLine u) \ {u}` is `(lam + 2) - K.card`.
  have hLineLocal : ∀ {K : Finset V} (hK : K ∈ geom.lines) {u : V} (hu : u ∈ K)
      {x : V} (hx : x ∈ K.erase u),
      (K.card - 2) + (G.neighborFinset x ∩ ((otherLine geom hK hu).erase u)).card = lam ∧
      (K.card = lam + 1 ∨ K.card = lam + 2) := by
    intro K hK u hu x hx
    rcases Finset.mem_erase.1 hx with ⟨hxu, hxK⟩
    rcases neighborFinset_eq_union_of_m_two geom hK hu with ⟨hNu, hDisjU⟩
    have hux_col : cfg.color u x = c₁ := by
      have : x ∈ cfg.fiber u c₁ := by
        rw [hFiberEqN u]
        exact (G.mem_neighborFinset u x).2 ((geom.adj_iff_mem_line hxu.symm).2 ⟨K, hK, hu, hxK⟩)
      exact (Finset.mem_filter.1 this).2
    have hLamEq : (G.neighborFinset x ∩ G.neighborFinset u).card = lam := by
      rw [← hFiberEqN u]
      exact cfg.card_local_neighbors_eq_nondomLambda hDomSymm hux_col
    have hSplit : G.neighborFinset x ∩ G.neighborFinset u =
        (G.neighborFinset x ∩ (K.erase u)) ∪
        (G.neighborFinset x ∩ ((otherLine geom hK hu).erase u)) := by
      rw [hNu, Finset.inter_union_distrib_left]
    have hDisjInter : Disjoint (G.neighborFinset x ∩ (K.erase u))
        (G.neighborFinset x ∩ ((otherLine geom hK hu).erase u)) :=
      Finset.disjoint_of_subset_right Finset.inter_subset_right
        (Finset.disjoint_of_subset_left Finset.inter_subset_right hDisjU)
    have hOnLine : G.neighborFinset x ∩ (K.erase u) = (K.erase u).erase x := by
      ext y
      simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_erase]
      constructor
      · rintro ⟨hxy, hyu, hyK⟩
        exact ⟨hxy.ne.symm, hyu, hyK⟩
      · rintro ⟨hyx, hyu, hyK⟩
        exact ⟨(geom.adj_iff_mem_line hyx.symm).2 ⟨K, hK, hxK, hyK⟩, hyu, hyK⟩
    have hKge := geom.line_card_ge K hK
    have hOnCard : ((K.erase u).erase x).card = K.card - 2 := by
      rw [Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hu]
      omega
    have hSumEq : (K.card - 2) +
        (G.neighborFinset x ∩ ((otherLine geom hK hu).erase u)).card = lam := by
      rw [← hLamEq, hSplit, Finset.card_union_of_disjoint hDisjInter, hOnLine, hOnCard]
    have hCrossLe1 := card_neighbors_on_otherLine_le_one geom hK hu hx
    dsimp [G] at hCrossLe1 hSumEq
    refine ⟨hSumEq, ?_⟩
    omega
  -- Two lines sharing a vertex `u` have equal cardinality (by symmetry of cross-edges).
  have hAdjLinesEqCard : ∀ {C : Finset V} (hC : C ∈ geom.lines) {u : V} (hu : u ∈ C),
      (otherLine geom hC hu).card = C.card := by
    intro C hC u hu
    let C' := otherLine geom hC hu
    rcases otherLine_spec geom hC hu with ⟨hC', huC', hC'_ne_C, hLTu⟩
    have hOtherSymm : otherLine geom hC' huC' = C := by
      have hC_in_er : C ∈ (geom.linesThrough u).erase C' :=
        Finset.mem_erase.2 ⟨hC'_ne_C.symm, (geom.mem_linesThrough_iff).2 ⟨hC, hu⟩⟩
      rw [otherLine_erase_eq geom hC' huC', Finset.mem_singleton] at hC_in_er
      exact hC_in_er.symm
    have hCge := geom.line_card_ge C hC
    have hC'ge := geom.line_card_ge C' hC'
    have hErC_pos : 0 < (C.erase u).card := by rw [Finset.card_erase_of_mem hu]; omega
    have hErC'_pos : 0 < (C'.erase u).card := by
      dsimp [C'] at hC'ge ⊢; rw [Finset.card_erase_of_mem huC']; omega
    rcases Finset.card_pos.1 hErC_pos with ⟨x₀, hx₀⟩
    rcases Finset.card_pos.1 hErC'_pos with ⟨z₀, hz₀⟩
    rcases (hLineLocal hC hu hx₀).2 with hC1 | hC2 <;>
      rcases (hLineLocal hC' huC' hz₀).2 with hC'1 | hC'2
    · omega
    · have h1 := (hLineLocal hC hu hx₀).1
      have hPos : 0 < (G.neighborFinset x₀ ∩ (C'.erase u)).card := by
        dsimp [C'] at h1 ⊢; omega
      rcases Finset.card_pos.1 hPos with ⟨y, hy⟩
      rcases Finset.mem_inter.1 hy with ⟨hxyN, hyEr⟩
      have h2 := (hLineLocal hC' huC' hyEr).1
      rw [hOtherSymm] at h2
      have hZero : (G.neighborFinset y ∩ (C.erase u)).card = 0 := by
        omega
      have hx₀In : x₀ ∈ G.neighborFinset y ∩ (C.erase u) :=
        Finset.mem_inter.2 ⟨(G.mem_neighborFinset y x₀).2 ((G.mem_neighborFinset x₀ y).1 hxyN).symm, hx₀⟩
      have := Finset.one_le_card.2 ⟨x₀, hx₀In⟩
      omega
    · have h1 := (hLineLocal hC' huC' hz₀).1
      rw [hOtherSymm] at h1
      have hPos : 0 < (G.neighborFinset z₀ ∩ (C.erase u)).card := by
        omega
      rcases Finset.card_pos.1 hPos with ⟨x, hx⟩
      rcases Finset.mem_inter.1 hx with ⟨hzxN, hxEr⟩
      have h2 := (hLineLocal hC hu hxEr).1
      have hZero : (G.neighborFinset x ∩ (C'.erase u)).card = 0 := by
        dsimp [C'] at h2 ⊢; omega
      have hz₀In : z₀ ∈ G.neighborFinset x ∩ (C'.erase u) :=
        Finset.mem_inter.2 ⟨(G.mem_neighborFinset x z₀).2 ((G.mem_neighborFinset z₀ x).1 hzxN).symm, hz₀⟩
      have := Finset.one_le_card.2 ⟨z₀, hz₀In⟩
      omega
    · omega
  -- Hence all lines across `V` have the same cardinality `t ∈ {lam + 1, lam + 2}`.
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hLTu₀_pos : 0 < (geom.linesThrough u₀).card := by rw [geom.card_linesThrough u₀]; omega
  rcases Finset.card_pos.1 hLTu₀_pos with ⟨R₀, hR₀LT⟩
  rcases (geom.mem_linesThrough_iff).1 hR₀LT with ⟨hR₀, hu₀R₀⟩
  let t := R₀.card
  have ht_ge32 : 32 ≤ t := by
    have := geom.line_card_ge R₀ hR₀; omega
  have hAllCardEq : ∀ K ∈ geom.lines, K.card = t := by
    have hVertexSame : ∀ v : V, ∀ K ∈ geom.lines, v ∈ K → K.card = t := by
      intro v
      have hPath := cfg.primitive c₁ hc₁_ne_diag u₀ v
      induction hPath with
      | refl =>
        intro K hK hu₀K
        have hK_LT : K ∈ geom.linesThrough u₀ := (geom.mem_linesThrough_iff).2 ⟨hK, hu₀K⟩
        rw [(otherLine_spec geom hR₀ hu₀R₀).2.2.2, Finset.mem_insert, Finset.mem_singleton] at hK_LT
        rcases hK_LT with rfl | rfl
        · rfl
        · exact hAdjLinesEqCard hR₀ hu₀R₀
      | @tail x y _ hxy ih =>
        intro K hK hyK
        have hxy_adj : G.Adj x y := by rw [cfg.nondominantGraph_adj_iff, hxy]; exact hc₁J
        rcases (geom.adj_iff_mem_line hxy_adj.ne).1 hxy_adj with ⟨Lxy, hLxy, hxL, hyL⟩
        have hLxy_card : Lxy.card = t := ih Lxy hLxy hxL
        have hK_LT : K ∈ geom.linesThrough y := (geom.mem_linesThrough_iff).2 ⟨hK, hyK⟩
        rw [(otherLine_spec geom hLxy hyL).2.2.2, Finset.mem_insert, Finset.mem_singleton] at hK_LT
        rcases hK_LT with rfl | rfl
        · exact hLxy_card
        · exact (hAdjLinesEqCard hLxy hyL).trans hLxy_card
    intro K hK
    have hKpos : 0 < K.card := by have := geom.line_card_ge K hK; omega
    rcases Finset.card_pos.1 hKpos with ⟨v, hvK⟩
    exact hVertexSame v K hK hvK
  have ht_cases : t = lam + 1 ∨ t = lam + 2 := by
    have hEr_pos : 0 < (R₀.erase u₀).card := by rw [Finset.card_erase_of_mem hu₀R₀]; omega
    rcases Finset.card_pos.1 hEr_pos with ⟨x₀, hx₀⟩
    exact (hLineLocal hR₀ hu₀R₀ hx₀).2
  rcases ht_cases with ht1 | ht2
  · -- Subcase 3a: `t = lam + 1` → every two distinct lines intersect → `G ≃g T(s)`.
    refine Or.inl ?_
    have hStepInter : ∀ {C : Finset V} (hC : C ∈ geom.lines) {A B : Finset V}
        (hA : A ∈ geom.lines) (hB : B ∈ geom.lines),
        (A ∩ C).Nonempty → (C ∩ B).Nonempty → (A ∩ B).Nonempty := by
      intro C hC A B hA hB hAC hCB
      rcases hAC with ⟨x, hxAC⟩
      rcases Finset.mem_inter.1 hxAC with ⟨hxA, hxC⟩
      rcases hCB with ⟨u, huCB⟩
      rcases Finset.mem_inter.1 huCB with ⟨huC, huB⟩
      by_cases hxu : x = u
      · exact ⟨x, Finset.mem_inter.2 ⟨hxA, hxu ▸ huB⟩⟩
      · by_cases hAC_eq : A = C
        · exact hAC_eq ▸ ⟨u, Finset.mem_inter.2 ⟨huC, huB⟩⟩
        · by_cases hBC_eq : B = C
          · exact hBC_eq ▸ ⟨x, Finset.mem_inter.2 ⟨hxA, hxC⟩⟩
          · have hA_eq : A = otherLine geom hC hxC := by
              have hIn : A ∈ (geom.linesThrough x).erase C :=
                Finset.mem_erase.2 ⟨hAC_eq, (geom.mem_linesThrough_iff).2 ⟨hA, hxA⟩⟩
              rw [otherLine_erase_eq geom hC hxC, Finset.mem_singleton] at hIn
              exact hIn
            have hB_eq : B = otherLine geom hC huC := by
              have hIn : B ∈ (geom.linesThrough u).erase C :=
                Finset.mem_erase.2 ⟨hBC_eq, (geom.mem_linesThrough_iff).2 ⟨hB, huB⟩⟩
              rw [otherLine_erase_eq geom hC huC, Finset.mem_singleton] at hIn
              exact hIn
            have hx_er : x ∈ C.erase u := Finset.mem_erase.2 ⟨hxu, hxC⟩
            have hLoc := (hLineLocal hC huC hx_er).1
            rw [hAllCardEq C hC, ht1] at hLoc
            have hPos : 0 < (G.neighborFinset x ∩ ((otherLine geom hC huC).erase u)).card := by omega
            rcases Finset.card_pos.1 hPos with ⟨y, hy⟩
            rcases Finset.mem_inter.1 hy with ⟨hxyN, hyEr⟩
            rcases Finset.mem_erase.1 hyEr with ⟨hyu, hyOu⟩
            have hxy : G.Adj x y := (G.mem_neighborFinset x y).1 hxyN
            rcases (geom.adj_iff_mem_line hxy.ne).1 hxy with ⟨K, hKL, hxK, hyK⟩
            have hK_LT : K ∈ geom.linesThrough x := (geom.mem_linesThrough_iff).2 ⟨hKL, hxK⟩
            rw [(otherLine_spec geom hC hxC).2.2.2, Finset.mem_insert, Finset.mem_singleton] at hK_LT
            rcases hK_LT with rfl | hKO
            · exfalso
              exact (otherLine_spec geom hC huC).2.2.1
                (geom.eq_of_mem_of_mem (otherLine_spec geom hC huC).1 hC (Ne.symm hyu)
                  (otherLine_spec geom hC huC).2.1 hyOu huC hyK)
            · exact ⟨y, Finset.mem_inter.2 ⟨hA_eq ▸ hKO ▸ hyK, hB_eq ▸ hyOu⟩⟩
    have hAllInter : ∀ A ∈ geom.lines, ∀ B ∈ geom.lines, A ≠ B → (A ∩ B).Nonempty := by
      intro A hA B hB _
      have hApos : 0 < A.card := by rw [hAllCardEq A hA]; omega
      have hBpos : 0 < B.card := by rw [hAllCardEq B hB]; omega
      rcases Finset.card_pos.1 hApos with ⟨va, hvaA⟩
      rcases Finset.card_pos.1 hBpos with ⟨vb, hvbB⟩
      have hWalk : ∀ {w : V}, Relation.ReflTransGen (fun x y => cfg.color x y = c₁) va w →
          ∀ Lw ∈ geom.lines, w ∈ Lw → (A ∩ Lw).Nonempty := by
        intro w hP
        induction hP with
        | refl =>
          intro Lw _ hvaLw
          exact ⟨va, Finset.mem_inter.2 ⟨hvaA, hvaLw⟩⟩
        | @tail x y _ hxy ih =>
          intro Lw hLw hyLw
          have hxy_adj : G.Adj x y := by rw [cfg.nondominantGraph_adj_iff, hxy]; exact hc₁J
          rcases (geom.adj_iff_mem_line hxy_adj.ne).1 hxy_adj with ⟨Lxy, hLxy, hxL, hyL⟩
          have h1 := ih Lxy hLxy hxL
          exact hStepInter hLxy hA hLw h1 ⟨y, Finset.mem_inter.2 ⟨hyL, hyLw⟩⟩
      exact hWalk (cfg.primitive c₁ hc₁_ne_diag va vb) B hB hvbB
    have hs_ge3 : 3 ≤ geom.lines.card := by
      have := geom.one_add_mul_card_le_lines_card hR₀
      rw [hAllCardEq R₀ hR₀] at this
      omega
    exact ⟨geom.lines.card, hs_ge3, iso_triangularGraph_of_all_lines_intersect geom hAllInter⟩
  · -- Subcase 3b: `t = lam + 2` → grid of `t` columns and `t` rows → `G ≃g L_2(t)`.
    refine Or.inr ?_
    have hNoCross : ∀ {A : Finset V} (hA : A ∈ geom.lines) {u : V} (hu : u ∈ A)
        {x y : V}, x ∈ A.erase u → y ∈ (otherLine geom hA hu).erase u →
        x ≠ y ∧ ¬ G.Adj x y := by
      intro A hA u hu x y hx hy
      have hne : x ≠ y := fun hEq =>
        Finset.disjoint_left.1 (neighborFinset_eq_union_of_m_two geom hA hu).2 hx (hEq ▸ hy)
      refine ⟨hne, fun hxy => ?_⟩
      have hLoc := (hLineLocal hA hu hx).1
      rw [hAllCardEq A hA, ht2] at hLoc
      have hZero : (G.neighborFinset x ∩ ((otherLine geom hA hu).erase u)).card = 0 := by omega
      have hyIn : y ∈ G.neighborFinset x ∩ ((otherLine geom hA hu).erase u) :=
        Finset.mem_inter.2 ⟨(G.mem_neighborFinset x y).2 hxy, hy⟩
      have := Finset.one_le_card.2 ⟨y, hyIn⟩
      omega
    let K₀ := otherLine geom hR₀ hu₀R₀
    rcases otherLine_spec geom hR₀ hu₀R₀ with ⟨hK₀, hu₀K₀, hK₀_ne_R₀, _⟩
    let colLine : (x : V) → x ∈ R₀ → Finset V := fun _ hx => otherLine geom hR₀ hx
    let rowLine : (y : V) → y ∈ K₀ → Finset V := fun _ hy => otherLine geom hK₀ hy
    have hColU₀ : colLine u₀ hu₀R₀ = K₀ := rfl
    have hRowU₀ : rowLine u₀ hu₀K₀ = R₀ := by
      have hIn : R₀ ∈ (geom.linesThrough u₀).erase K₀ :=
        Finset.mem_erase.2 ⟨hK₀_ne_R₀.symm, (geom.mem_linesThrough_iff).2 ⟨hR₀, hu₀R₀⟩⟩
      rw [otherLine_erase_eq geom hK₀ hu₀K₀, Finset.mem_singleton] at hIn
      exact hIn.symm
    have hColDisj : ∀ {x₁ x₂ : V} (hx₁ : x₁ ∈ R₀) (hx₂ : x₂ ∈ R₀),
        x₁ ≠ x₂ → Disjoint (colLine x₁ hx₁) (colLine x₂ hx₂) := by
      intro x₁ x₂ hx₁ hx₂ hne
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rcases otherLine_spec geom hR₀ hx₁ with ⟨hC₁, hx₁C₁, hC₁_ne, _⟩
      rcases otherLine_spec geom hR₀ hx₂ with ⟨hC₂, hx₂C₂, _, _⟩
      have hwx₁ : w ≠ x₁ := by
        intro hEq; subst hEq
        exact (otherLine_spec geom hR₀ hx₂).2.2.1
          (geom.eq_of_mem_of_mem hC₂ hR₀ hne hw₂ hx₂C₂ hx₁ hx₂)
      have hwx₂ : w ≠ x₂ := by
        intro hEq; subst hEq
        exact hC₁_ne (geom.eq_of_mem_of_mem hC₁ hR₀ hne hx₁C₁ hw₁ hx₁ hx₂)
      have hx₂_er : x₂ ∈ R₀.erase x₁ := Finset.mem_erase.2 ⟨hne.symm, hx₂⟩
      have hw_er₁ : w ∈ (colLine x₁ hx₁).erase x₁ := Finset.mem_erase.2 ⟨hwx₁, hw₁⟩
      have hAdj_x₂w : G.Adj x₂ w :=
        (geom.adj_iff_mem_line hwx₂.symm).2 ⟨colLine x₂ hx₂, hC₂, hx₂C₂, hw₂⟩
      exact (hNoCross hR₀ hx₁ hx₂_er hw_er₁).2 hAdj_x₂w
    have hRowDisj : ∀ {y₁ y₂ : V} (hy₁ : y₁ ∈ K₀) (hy₂ : y₂ ∈ K₀),
        y₁ ≠ y₂ → Disjoint (rowLine y₁ hy₁) (rowLine y₂ hy₂) := by
      intro y₁ y₂ hy₁ hy₂ hne
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rcases otherLine_spec geom hK₀ hy₁ with ⟨hL₁, hy₁L₁, hL₁_ne, _⟩
      rcases otherLine_spec geom hK₀ hy₂ with ⟨hL₂, hy₂L₂, _, _⟩
      have hwy₁ : w ≠ y₁ := by
        intro hEq; subst hEq
        exact (otherLine_spec geom hK₀ hy₂).2.2.1
          (geom.eq_of_mem_of_mem hL₂ hK₀ hne hw₂ hy₂L₂ hy₁ hy₂)
      have hwy₂ : w ≠ y₂ := by
        intro hEq; subst hEq
        exact hL₁_ne (geom.eq_of_mem_of_mem hL₁ hK₀ hne hy₁L₁ hw₁ hy₁ hy₂)
      have hy₂_er : y₂ ∈ K₀.erase y₁ := Finset.mem_erase.2 ⟨hne.symm, hy₂⟩
      have hw_er₁ : w ∈ (rowLine y₁ hy₁).erase y₁ := Finset.mem_erase.2 ⟨hwy₁, hw₁⟩
      have hAdj_y₂w : G.Adj y₂ w :=
        (geom.adj_iff_mem_line hwy₂.symm).2 ⟨rowLine y₂ hy₂, hL₂, hy₂L₂, hw₂⟩
      exact (hNoCross hK₀ hy₁ hy₂_er hw_er₁).2 hAdj_y₂w
    have hColNeRow : ∀ {x y : V} (hx : x ∈ R₀) (hy : y ∈ K₀),
        colLine x hx ≠ rowLine y hy := by
      intro x y hx hy hEq
      by_cases hxu : x = u₀
      · subst hxu
        exact (otherLine_spec geom hK₀ hy).2.2.1 hEq.symm
      · by_cases hyu : y = u₀
        · subst hyu
          rw [hRowU₀] at hEq
          exact (otherLine_spec geom hR₀ hx).2.2.1 hEq
        · have hx_er : x ∈ R₀.erase u₀ := Finset.mem_erase.2 ⟨hxu, hx⟩
          have hy_er : y ∈ K₀.erase u₀ := Finset.mem_erase.2 ⟨hyu, hy⟩
          rcases hNoCross hR₀ hu₀R₀ hx_er hy_er with ⟨hxy_ne, hxy_na⟩
          have hyIn : y ∈ colLine x hx := hEq ▸ (otherLine_spec geom hK₀ hy).2.1
          exact hxy_na ((geom.adj_iff_mem_line hxy_ne).2
            ⟨colLine x hx, (otherLine_spec geom hR₀ hx).1,
             (otherLine_spec geom hR₀ hx).2.1, hyIn⟩)
    -- For every `x ∈ R₀ \ {u₀}` and `y ∈ K₀ \ {u₀}`, `domMu = 1 + |colLine x ∩ rowLine y|`.
    have hMuFormula : ∀ {x y : V} (hx : x ∈ R₀.erase u₀) (hy : y ∈ K₀.erase u₀),
        cfg.domMu domColor =
          1 + (colLine x (Finset.mem_erase.1 hx).2 ∩
               rowLine y (Finset.mem_erase.1 hy).2).card := by
      intro x y hx_er hy_er
      have hxR : x ∈ R₀ := (Finset.mem_erase.1 hx_er).2
      have hyK : y ∈ K₀ := (Finset.mem_erase.1 hy_er).2
      have hxu : x ≠ u₀ := (Finset.mem_erase.1 hx_er).1
      have hyu : y ≠ u₀ := (Finset.mem_erase.1 hy_er).1
      rcases hNoCross hR₀ hu₀R₀ hx_er hy_er with ⟨hxy_ne, hxy_na⟩
      have hDom_xy : cfg.color x y = domColor :=
        (cfg.not_nondominantGraph_adj_iff hDomSymm hxy_ne).1 hxy_na
      rw [← cfg.card_common_neighbors_of_domColor hDomSymm hDom_xy]
      have hCN_eq : G.neighborFinset x ∩ G.neighborFinset y =
          insert u₀ (colLine x hxR ∩ rowLine y hyK) := by
        ext w
        simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_insert]
        constructor
        · rintro ⟨hxw, hyw⟩
          by_cases hwu : w = u₀
          · exact Or.inl hwu
          · refine Or.inr ⟨?_, ?_⟩
            · rcases (neighborFinset_eq_union_of_m_two geom hR₀ hxR) with ⟨hNx, _⟩
              have hwNx : w ∈ G.neighborFinset x := (G.mem_neighborFinset x w).2 hxw
              rw [hNx, Finset.mem_union] at hwNx
              rcases hwNx with hwR | hwC
              · exfalso
                have hw_er : w ∈ R₀.erase u₀ := Finset.mem_erase.2 ⟨hwu, (Finset.mem_erase.1 hwR).2⟩
                exact (hNoCross hR₀ hu₀R₀ hw_er hy_er).2 hyw.symm
              · exact (Finset.mem_erase.1 hwC).2
            · rcases (neighborFinset_eq_union_of_m_two geom hK₀ hyK) with ⟨hNy, _⟩
              have hwNy : w ∈ G.neighborFinset y := (G.mem_neighborFinset y w).2 hyw
              rw [hNy, Finset.mem_union] at hwNy
              rcases hwNy with hwK | hwL
              · exfalso
                have hw_er : w ∈ K₀.erase u₀ := Finset.mem_erase.2 ⟨hwu, (Finset.mem_erase.1 hwK).2⟩
                exact (hNoCross hR₀ hu₀R₀ hx_er hw_er).2 hxw
              · exact (Finset.mem_erase.1 hwL).2
        · rintro (rfl | ⟨hwC, hwL⟩)
          · exact ⟨(geom.adj_iff_mem_line hxu).2 ⟨R₀, hR₀, hxR, hu₀R₀⟩,
                   (geom.adj_iff_mem_line hyu).2 ⟨K₀, hK₀, hyK, hu₀K₀⟩⟩
          · have hwx : w ≠ x := fun hEq =>
              hxy_na ((geom.adj_iff_mem_line hxy_ne).2
                ⟨rowLine y hyK, (otherLine_spec geom hK₀ hyK).1,
                 hEq ▸ hwL, (otherLine_spec geom hK₀ hyK).2.1⟩)
            have hwy : w ≠ y := fun hEq =>
              hxy_na ((geom.adj_iff_mem_line hxy_ne).2
                ⟨colLine x hxR, (otherLine_spec geom hR₀ hxR).1,
                 (otherLine_spec geom hR₀ hxR).2.1, hEq ▸ hwC⟩)
            exact ⟨(geom.adj_iff_mem_line hwx.symm).2
                     ⟨colLine x hxR, (otherLine_spec geom hR₀ hxR).1,
                      (otherLine_spec geom hR₀ hxR).2.1, hwC⟩,
                   (geom.adj_iff_mem_line hwy.symm).2
                     ⟨rowLine y hyK, (otherLine_spec geom hK₀ hyK).1,
                      (otherLine_spec geom hK₀ hyK).2.1, hwL⟩⟩
      have hu₀_not : u₀ ∉ colLine x hxR ∩ rowLine y hyK := by
        intro hmem
        exact Finset.disjoint_left.1 (hColDisj hxR hu₀R₀ hxu) (Finset.mem_inter.1 hmem).1
          (otherLine_spec geom hR₀ hu₀R₀).2.1
      rw [hCN_eq, Finset.card_insert_of_notMem hu₀_not]
      omega
    -- Double-count edges between `G.neighborFinset u₀` and `cfg.fiber u₀ domColor`.
    have hDomCount : cfg.valency domColor * cfg.domMu domColor = 2 * (t - 1) ^ 2 ∧
        cfg.nondomDeg domColor = 2 * (t - 1) := by
      rcases neighborFinset_eq_union_of_m_two geom hR₀ hu₀R₀ with ⟨hNu₀, hDisj₀⟩
      have hDegEq : cfg.nondomDeg domColor = 2 * (t - 1) := by
        rw [← cfg.card_nondominantGraph_neighborFinset hDomSymm u₀, hNu₀,
            Finset.card_union_of_disjoint hDisj₀,
            Finset.card_erase_of_mem hu₀R₀, Finset.card_erase_of_mem hu₀K₀,
            hAllCardEq R₀ hR₀, hAllCardEq K₀ hK₀]
        omega
      let D := cfg.fiber u₀ domColor
      let N₀ := G.neighborFinset u₀
      have hL : ∑ z ∈ D, (G.neighborFinset z ∩ N₀).card =
          cfg.valency domColor * cfg.domMu domColor := by
        have hEach : ∀ z ∈ D, (G.neighborFinset z ∩ N₀).card = cfg.domMu domColor := by
          intro z hz
          rw [Finset.inter_comm]
          exact cfg.card_common_neighbors_of_domColor hDomSymm (Finset.mem_filter.1 hz).2
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, cfg.card_fiber u₀ domColor]
      have hSwap : ∑ z ∈ D, (G.neighborFinset z ∩ N₀).card =
          ∑ q ∈ N₀, (G.neighborFinset q ∩ D).card := by
        have h1 : ∀ z : V, (G.neighborFinset z ∩ N₀).card =
            ∑ q ∈ N₀, (if G.Adj z q then 1 else 0) := by
          intro z
          rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
          refine Finset.sum_congr rfl fun q _ => by simp [G.mem_neighborFinset]
        have h2 : ∀ q : V, (G.neighborFinset q ∩ D).card =
            ∑ z ∈ D, (if G.Adj z q then 1 else 0) := by
          intro q
          rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
          refine Finset.sum_congr rfl fun z _ => by simp [G.mem_neighborFinset, G.adj_comm]
        simp_rw [h1, h2]
        exact Finset.sum_comm
      have hEachQ : ∀ q ∈ N₀, (G.neighborFinset q ∩ D).card = t - 1 := by
        intro q hqN
        change q ∈ (cfg.nondominantGraph domColor hDomSymm).neighborFinset u₀ at hqN
        rw [hNu₀, Finset.mem_union] at hqN
        rcases hqN with hqR | hqK
        · have hqR₀ : q ∈ R₀ := (Finset.mem_erase.1 hqR).2
          have hqu₀ : q ≠ u₀ := (Finset.mem_erase.1 hqR).1
          have hEq : G.neighborFinset q ∩ D = (colLine q hqR₀).erase q := by
            ext z
            simp only [Finset.mem_inter, G.mem_neighborFinset, HomogeneousCoherentConfig.fiber,
              Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, D]
            constructor
            · rintro ⟨hqz, hDom_uz⟩
              rcases neighborFinset_eq_union_of_m_two geom hR₀ hqR₀ with ⟨hNq, _⟩
              have hzNq : z ∈ G.neighborFinset q := (G.mem_neighborFinset q z).2 hqz
              rw [hNq, Finset.mem_union] at hzNq
              rcases hzNq with hzR | hzC
              · exfalso
                have hzu₀ : u₀ ≠ z := fun hEq => hDomNe ((cfg.color_diag_iff u₀ z).2 hEq ▸ hDom_uz).symm
                have hAdj_uz : G.Adj u₀ z :=
                  (geom.adj_iff_mem_line hzu₀).2 ⟨R₀, hR₀, hu₀R₀, (Finset.mem_erase.1 hzR).2⟩
                exact (cfg.not_nondominantGraph_adj_iff hDomSymm hzu₀).2 hDom_uz hAdj_uz
              · exact Finset.mem_erase.1 hzC
            · rintro ⟨hzq, hzC⟩
              have hAdj_qz : G.Adj q z :=
                (geom.adj_iff_mem_line hzq.symm).2
                  ⟨colLine q hqR₀, (otherLine_spec geom hR₀ hqR₀).1,
                   (otherLine_spec geom hR₀ hqR₀).2.1, hzC⟩
              have hzu₀ : u₀ ≠ z := fun hEq =>
                Finset.disjoint_left.1 (hColDisj hqR₀ hu₀R₀ hqu₀) (hEq ▸ hzC)
                  (otherLine_spec geom hR₀ hu₀R₀).2.1
              have hna_uz : ¬ G.Adj u₀ z := by
                intro hAdj_uz
                have hzN₀ : z ∈ G.neighborFinset u₀ := (G.mem_neighborFinset u₀ z).2 hAdj_uz
                rw [hNu₀, Finset.mem_union] at hzN₀
                rcases hzN₀ with hzR | hzK
                · have hColEq : colLine q hqR₀ = R₀ :=
                    geom.eq_of_mem_of_mem (otherLine_spec geom hR₀ hqR₀).1 hR₀ hzq.symm
                      (otherLine_spec geom hR₀ hqR₀).2.1 hzC hqR₀ (Finset.mem_erase.1 hzR).2
                  exact (otherLine_spec geom hR₀ hqR₀).2.2.1 hColEq
                · exact (hNoCross hR₀ hu₀R₀ hqR hzK).2 hAdj_qz
              exact ⟨hAdj_qz, (cfg.not_nondominantGraph_adj_iff hDomSymm hzu₀).1 hna_uz⟩
          rw [hEq, Finset.card_erase_of_mem (otherLine_spec geom hR₀ hqR₀).2.1,
              hAllCardEq (colLine q hqR₀) (otherLine_spec geom hR₀ hqR₀).1]
        · have hqK₀ : q ∈ K₀ := (Finset.mem_erase.1 hqK).2
          have hqu₀ : q ≠ u₀ := (Finset.mem_erase.1 hqK).1
          have hEq : G.neighborFinset q ∩ D = (rowLine q hqK₀).erase q := by
            ext z
            simp only [Finset.mem_inter, G.mem_neighborFinset, HomogeneousCoherentConfig.fiber,
              Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, D]
            constructor
            · rintro ⟨hqz, hDom_uz⟩
              rcases neighborFinset_eq_union_of_m_two geom hK₀ hqK₀ with ⟨hNq, _⟩
              have hzNq : z ∈ G.neighborFinset q := (G.mem_neighborFinset q z).2 hqz
              rw [hNq, Finset.mem_union] at hzNq
              rcases hzNq with hzK | hzL
              · exfalso
                have hzu₀ : u₀ ≠ z := fun hEq => hDomNe ((cfg.color_diag_iff u₀ z).2 hEq ▸ hDom_uz).symm
                have hAdj_uz : G.Adj u₀ z :=
                  (geom.adj_iff_mem_line hzu₀).2 ⟨K₀, hK₀, hu₀K₀, (Finset.mem_erase.1 hzK).2⟩
                exact (cfg.not_nondominantGraph_adj_iff hDomSymm hzu₀).2 hDom_uz hAdj_uz
              · exact Finset.mem_erase.1 hzL
            · rintro ⟨hzq, hzL⟩
              have hAdj_qz : G.Adj q z :=
                (geom.adj_iff_mem_line hzq.symm).2
                  ⟨rowLine q hqK₀, (otherLine_spec geom hK₀ hqK₀).1,
                   (otherLine_spec geom hK₀ hqK₀).2.1, hzL⟩
              have hzu₀ : u₀ ≠ z := fun hEq =>
                Finset.disjoint_left.1 (hRowDisj hqK₀ hu₀K₀ hqu₀) (hEq ▸ hzL)
                  (otherLine_spec geom hK₀ hu₀K₀).2.1
              have hna_uz : ¬ G.Adj u₀ z := by
                intro hAdj_uz
                have hzN₀ : z ∈ G.neighborFinset u₀ := (G.mem_neighborFinset u₀ z).2 hAdj_uz
                rw [hNu₀, Finset.mem_union] at hzN₀
                rcases hzN₀ with hzR | hzK
                · exact (hNoCross hR₀ hu₀R₀ hzR hqK).2 hAdj_qz.symm
                · have hRowEq : rowLine q hqK₀ = K₀ :=
                    geom.eq_of_mem_of_mem (otherLine_spec geom hK₀ hqK₀).1 hK₀ hzq.symm
                      (otherLine_spec geom hK₀ hqK₀).2.1 hzL hqK₀ (Finset.mem_erase.1 hzK).2
                  exact (otherLine_spec geom hK₀ hqK₀).2.2.1 hRowEq
              exact ⟨hAdj_qz, (cfg.not_nondominantGraph_adj_iff hDomSymm hzu₀).1 hna_uz⟩
          rw [hEq, Finset.card_erase_of_mem (otherLine_spec geom hK₀ hqK₀).2.1,
              hAllCardEq (rowLine q hqK₀) (otherLine_spec geom hK₀ hqK₀).1]
      refine ⟨?_, hDegEq⟩
      rw [← hL, hSwap, Finset.sum_congr rfl hEachQ, Finset.sum_const, smul_eq_mul,
          cfg.card_nondominantGraph_neighborFinset hDomSymm u₀, hDegEq]
      ring
    have hErR_pos : 0 < (R₀.erase u₀).card := by rw [Finset.card_erase_of_mem hu₀R₀]; omega
    have hErK_pos : 0 < (K₀.erase u₀).card := by
      rw [Finset.card_erase_of_mem hu₀K₀, hAllCardEq K₀ hK₀]; omega
    rcases Finset.card_pos.1 hErR_pos with ⟨x₁, hx₁⟩
    rcases Finset.card_pos.1 hErK_pos with ⟨y₁, hy₁⟩
    have hMuLe2 : cfg.domMu domColor ≤ 2 := by
      rw [hMuFormula hx₁ hy₁]
      have hle := geom.pair_inter_le_one
        (otherLine_spec geom hR₀ (Finset.mem_erase.1 hx₁).2).1
        (otherLine_spec geom hK₀ (Finset.mem_erase.1 hy₁).2).1
        (hColNeRow (Finset.mem_erase.1 hx₁).2 (Finset.mem_erase.1 hy₁).2)
      dsimp [colLine, rowLine]
      omega
    have hSumLines : geom.lines.card * t = Fintype.card V * 2 := by
      have h1 := geom.sum_line_card_eq
      rw [Finset.sum_congr rfl (fun K hK => hAllCardEq K hK), Finset.sum_const, smul_eq_mul] at h1
      exact h1
    have hCardVEq : Fintype.card V = 1 + cfg.valency domColor + 2 * (t - 1) := by
      rw [cfg.card_V_eq_one_add_dom_add_nondom hDomNe, hDomCount.2]
    have hMuEq2 : cfg.domMu domColor = 2 := by
      have hMuPos := cfg.one_le_domMu hDomNe hDomSymm
      by_contra hne2
      have hMu1 : cfg.domMu domColor = 1 := by omega
      have hValDom : cfg.valency domColor = 2 * (t - 1) ^ 2 := by
        have := hDomCount.1; rw [hMu1, mul_one] at this; exact this
      have h2V : geom.lines.card * t = t * (4 * t - 4) + 2 := by
        rw [hCardVEq, hValDom] at hSumLines
        zify [show 1 ≤ t by omega, show 4 ≤ 4 * t by omega] at hSumLines ⊢
        linarith
      have hMod : (geom.lines.card * t) % t = (t * (4 * t - 4) + 2) % t :=
        congrArg (· % t) h2V
      rw [Nat.mul_mod_left, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 < t)] at hMod
      omega
    have hCardV_t2 : Fintype.card V = t ^ 2 := by
      have hValDom : cfg.valency domColor = (t - 1) ^ 2 := by
        have := hDomCount.1; rw [hMuEq2] at this; omega
      rw [hCardVEq, hValDom]
      zify [show 1 ≤ t by omega]
      ring
    have hColRowCard1 : ∀ (x : V) (hx : x ∈ R₀) (y : V) (hy : y ∈ K₀),
        (colLine x hx ∩ rowLine y hy).card = 1 := by
      intro x hx y hy
      have hLe : (colLine x hx ∩ rowLine y hy).card ≤ 1 :=
        geom.pair_inter_le_one
          (otherLine_spec geom hR₀ hx).1 (otherLine_spec geom hK₀ hy).1 (hColNeRow hx hy)
      by_cases hxu : x = u₀
      · subst x
        have hSub : ({y} : Finset V) ⊆ K₀ ∩ rowLine y hy :=
          Finset.singleton_subset_iff.2 (Finset.mem_inter.2 ⟨hy, (otherLine_spec geom hK₀ hy).2.1⟩)
        have hGe : 1 ≤ (colLine u₀ hx ∩ rowLine y hy).card := by
          simpa [colLine, K₀] using Finset.card_le_card hSub
        omega
      · by_cases hyu : y = u₀
        · subst y
          have hSub : ({x} : Finset V) ⊆ colLine x hx ∩ R₀ :=
            Finset.singleton_subset_iff.2 (Finset.mem_inter.2 ⟨(otherLine_spec geom hR₀ hx).2.1, hx⟩)
          have hGe : 1 ≤ (colLine x hx ∩ rowLine u₀ hy).card := by
            have hEqR : rowLine u₀ hy = R₀ := hRowU₀
            simpa [hEqR] using Finset.card_le_card hSub
          omega
        · have hF := hMuFormula (Finset.mem_erase.2 ⟨hxu, hx⟩) (Finset.mem_erase.2 ⟨hyu, hy⟩)
          omega
    -- Construct the explicit isomorphism `squareLatticeGraph t ≃g G`.
    let eR : Fin t ≃ { x : V // x ∈ R₀ } :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hAllCardEq R₀ hR₀])
    let eK : Fin t ≃ { y : V // y ∈ K₀ } :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hAllCardEq K₀ hK₀])
    let gridPt : Fin t × Fin t → V := fun p =>
      Classical.choose (Finset.card_eq_one.1
        (hColRowCard1 (eR p.1).1 (eR p.1).2 (eK p.2).1 (eK p.2).2))
    have hGridMem : ∀ p : Fin t × Fin t,
        gridPt p ∈ colLine (eR p.1).1 (eR p.1).2 ∧
        gridPt p ∈ rowLine (eK p.2).1 (eK p.2).2 := by
      intro p
      have hSpec := Classical.choose_spec (Finset.card_eq_one.1
        (hColRowCard1 (eR p.1).1 (eR p.1).2 (eK p.2).1 (eK p.2).2))
      have hIn : gridPt p ∈ colLine (eR p.1).1 (eR p.1).2 ∩ rowLine (eK p.2).1 (eK p.2).2 := by
        rw [hSpec]; exact Finset.mem_singleton_self _
      exact Finset.mem_inter.1 hIn
    have hGridInj : Function.Injective gridPt := by
      intro p q hEq
      rcases hGridMem p with ⟨hpC, hpR⟩
      rcases hGridMem q with ⟨hqC, hqR⟩
      rw [hEq] at hpC hpR
      have h1 : p.1 = q.1 := by
        by_contra hne1
        have hSubNe : (eR p.1).1 ≠ (eR q.1).1 := fun h =>
          hne1 (eR.injective (Subtype.ext h))
        exact Finset.disjoint_left.1 (hColDisj (eR p.1).2 (eR q.1).2 hSubNe) hpC hqC
      have h2 : p.2 = q.2 := by
        by_contra hne2
        have hSubNe : (eK p.2).1 ≠ (eK q.2).1 := fun h =>
          hne2 (eK.injective (Subtype.ext h))
        exact Finset.disjoint_left.1 (hRowDisj (eK p.2).2 (eK q.2).2 hSubNe) hpR hqR
      exact Prod.ext h1 h2
    have hGridBij : Function.Bijective gridPt :=
      (Fintype.bijective_iff_injective_and_card gridPt).2 ⟨hGridInj, by
        rw [Fintype.card_prod, Fintype.card_fin, hCardV_t2, sq]⟩
    let eqv : Fin t × Fin t ≃ V := Equiv.ofBijective gridPt hGridBij
    have hIso : squareLatticeGraph t ≃g G :=
      { toEquiv := eqv
        map_rel_iff' := by
          intro p q
          change G.Adj (gridPt p) (gridPt q) ↔ p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2)
          constructor
          · intro hAdj
            have hpq_ne : p ≠ q := fun h => hAdj.ne (congrArg gridPt h)
            refine ⟨hpq_ne, ?_⟩
            rcases (geom.adj_iff_mem_line hAdj.ne).1 hAdj with ⟨L, hLL, hpL, hqL⟩
            rcases hGridMem p with ⟨hpC, hpR⟩
            rcases hGridMem q with ⟨hqC, hqR⟩
            have hPairSub : ({colLine (eR p.1).1 (eR p.1).2,
                              rowLine (eK p.2).1 (eK p.2).2} : Finset (Finset V)) =
                geom.linesThrough (gridPt p) := by
              apply Finset.eq_of_subset_of_card_le
              · intro M hM
                simp only [Finset.mem_insert, Finset.mem_singleton] at hM
                rcases hM with rfl | rfl
                · exact (geom.mem_linesThrough_iff).2
                    ⟨(otherLine_spec geom hR₀ (eR p.1).2).1, hpC⟩
                · exact (geom.mem_linesThrough_iff).2
                    ⟨(otherLine_spec geom hK₀ (eK p.2).2).1, hpR⟩
              · rw [geom.card_linesThrough (gridPt p),
                    Finset.card_pair (hColNeRow (eR p.1).2 (eK p.2).2)]
            have hL_in : L ∈ geom.linesThrough (gridPt p) :=
              (geom.mem_linesThrough_iff).2 ⟨hLL, hpL⟩
            rw [← hPairSub, Finset.mem_insert, Finset.mem_singleton] at hL_in
            rcases hL_in with rfl | rfl
            · refine Or.inl ?_
              by_contra hne1
              have hSubNe : (eR p.1).1 ≠ (eR q.1).1 := fun h =>
                hne1 (eR.injective (Subtype.ext h))
              exact Finset.disjoint_left.1 (hColDisj (eR p.1).2 (eR q.1).2 hSubNe) hqL hqC
            · refine Or.inr ?_
              by_contra hne2
              have hSubNe : (eK p.2).1 ≠ (eK q.2).1 := fun h =>
                hne2 (eK.injective (Subtype.ext h))
              exact Finset.disjoint_left.1 (hRowDisj (eK p.2).2 (eK q.2).2 hSubNe) hqL hqR
          · rintro ⟨hpq_ne, hEq1 | hEq2⟩
            · have hneV : gridPt p ≠ gridPt q := fun h => hpq_ne (hGridInj h)
              refine (geom.adj_iff_mem_line hneV).2
                ⟨colLine (eR p.1).1 (eR p.1).2, (otherLine_spec geom hR₀ (eR p.1).2).1,
                 (hGridMem p).1, ?_⟩
              rw [hEq1]; exact (hGridMem q).1
            · have hneV : gridPt p ≠ gridPt q := fun h => hpq_ne (hGridInj h)
              refine (geom.adj_iff_mem_line hneV).2
                ⟨rowLine (eK p.2).1 (eK p.2).2, (otherLine_spec geom hK₀ (eK p.2).2).1,
                 (hGridMem p).2, ?_⟩
              rw [hEq2]; exact (hGridMem q).2 }
    exact ⟨t, by omega, ⟨hIso.symm⟩⟩

end MTwoClassification


/-! ## Rank-4 (`m = 2, |J| = 2`) Asymmetric Oriented-`T(s)` Logarithmic Splitting -/

section MTwoRankFourSplitting

variable {V C : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype C] [LinearOrder C]

private lemma rank_four_m_two_exists_discrete_pins
    (cfg : PrimitiveCoherentConfig V C) {domColor : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    {lam_min : ℕ} (hLamMin : 32 ≤ lam_min)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (geom : PointRegularCliqueGeometry
      (cfg.nondominantGraph domColor hDomSymm) 2 (15 * lam_min / 16 + 2))
    (hFibers : ∀ K ∈ geom.lines, ∀ u ∈ K, ∀ i ∈ cfg.nondomColors domColor,
      15 * cfg.nondomLambda domColor i / 16 + 2 ≤ (K ∩ cfg.fiber u i).card ∧
      (K ∩ cfg.fiber u i).card ≤ cfg.nondomLambda domColor i + 1)
    (hJ2 : (cfg.nondomColors domColor).card = 2) :
    ∃ pins : List V,
      pins.length ≤ 24 * (Nat.floor (Real.log (Fintype.card V : ℝ)) + 1) ∧
      IsDiscrete (cfgWlColor cfg.toEdgeConfig pins) := by
  classical
  let G := cfg.nondominantGraph domColor hDomSymm
  let J := cfg.nondomColors domColor
  -- Substep 4.1: `domMu = 4` and `p domColor i j = 1` for all `i, j ∈ J`.
  have hP1_ge1 : ∀ i ∈ J, ∀ j ∈ J, 1 ≤ cfg.p domColor i j :=
    fun _ hi _ hj => one_le_p_domColor_of_m_two cfg hDomSymm hLamMin hLamLB geom hFibers hi hj
  have hMuLe4 : cfg.domMu domColor ≤ 4 :=
    domMu_le_four_of_m_two cfg hDomNe hDomSymm geom
  have hMuGe4 : 4 ≤ cfg.domMu domColor := by
    dsimp [HomogeneousCoherentConfig.domMu]
    calc
      4 = J.card * J.card := by rw [hJ2]
      _ = ∑ _i ∈ J, ∑ _j ∈ J, 1 := by simp [J]
      _ ≤ ∑ i ∈ J, ∑ j ∈ J, cfg.p domColor i j :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hP1_ge1 i hi j hj
  have hMuEq4 : cfg.domMu domColor = 4 := le_antisymm hMuLe4 hMuGe4
  have hP1_eq1 : ∀ i ∈ J, ∀ j ∈ J, cfg.p domColor i j = 1 := by
    intro i₀ hi₀ j₀ hj₀
    by_contra hne1
    have hge2 : 2 ≤ cfg.p domColor i₀ j₀ := by
      have := hP1_ge1 i₀ hi₀ j₀ hj₀; omega
    have hlt_inner : ∑ _j ∈ J, 1 < ∑ j ∈ J, cfg.p domColor i₀ j :=
      Finset.sum_lt_sum (fun j hj => hP1_ge1 i₀ hi₀ j hj) ⟨j₀, hj₀, by omega⟩
    have hlt_outer : ∑ _i ∈ J, ∑ _j ∈ J, 1 < ∑ i ∈ J, ∑ j ∈ J, cfg.p domColor i j :=
      Finset.sum_lt_sum
        (fun i hi => Finset.sum_le_sum fun j hj => hP1_ge1 i hi j hj)
        ⟨i₀, hi₀, hlt_inner⟩
    have hSum1 : (∑ _i ∈ J, ∑ _j ∈ J, 1) = 4 := by simp [J, hJ2]
    change (∑ _i ∈ J, ∑ _j ∈ J, 1) < cfg.domMu domColor at hlt_outer
    omega
  -- Substep 4.2: Every two distinct lines intersect (`G ≃ T(s)` and `|K| = s - 1`).
  have hAllInter : ∀ A ∈ geom.lines, ∀ B ∈ geom.lines, A ≠ B → (A ∩ B).Nonempty := by
    intro A hA B hB hAB
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hAge := geom.line_card_ge A hA
    have hBge := geom.line_card_ge B hB
    have hApos : 0 < A.card := by omega
    rcases Finset.card_pos.1 hApos with ⟨x, hxA⟩
    have hxNotB : x ∉ B := fun hxB => by
      have : x ∈ (∅ : Finset V) := hEmpty ▸ Finset.mem_inter.2 ⟨hxA, hxB⟩
      exact Finset.notMem_empty x this
    have hNxB_le2 : (G.neighborFinset x ∩ B).card ≤ 2 := geom.card_neighbors_on_line_le hB hxNotB
    have hDiffPos : 0 < (B \ (G.neighborFinset x ∩ B)).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card
        (Finset.inter_subset_right (s₁ := G.neighborFinset x) (s₂ := B))
      omega
    rcases Finset.card_pos.1 hDiffPos with ⟨y, hyDiff⟩
    rcases Finset.mem_sdiff.1 hyDiff with ⟨hyB, hyNotNx⟩
    have hxy_ne : x ≠ y := fun hEq => hxNotB (hEq ▸ hyB)
    have hxy_na : ¬ G.Adj x y := fun hAdj =>
      hyNotNx (Finset.mem_inter.2 ⟨(G.mem_neighborFinset x y).2 hAdj, hyB⟩)
    have hDom_xy : cfg.color x y = domColor :=
      (cfg.not_nondominantGraph_adj_iff hDomSymm hxy_ne).1 hxy_na
    have hCN4 : (G.neighborFinset x ∩ G.neighborFinset y).card = 4 :=
      (cfg.card_common_neighbors_of_domColor hDomSymm hDom_xy).trans hMuEq4
    let P := (geom.linesThrough x ×ˢ geom.linesThrough y).erase (A, B)
    have hAB_mem : (A, B) ∈ geom.linesThrough x ×ˢ geom.linesThrough y :=
      Finset.mem_product.2 ⟨(geom.mem_linesThrough_iff).2 ⟨hA, hxA⟩,
                            (geom.mem_linesThrough_iff).2 ⟨hB, hyB⟩⟩
    have hSubP : G.neighborFinset x ∩ G.neighborFinset y ⊆ P.biUnion (fun p => p.1 ∩ p.2) := by
      intro z hz
      rcases Finset.mem_inter.1 hz with ⟨hxzN, hyzN⟩
      have hxz : G.Adj x z := (G.mem_neighborFinset x z).1 hxzN
      have hyz : G.Adj y z := (G.mem_neighborFinset y z).1 hyzN
      rcases (geom.adj_iff_mem_line hxz.ne).1 hxz with ⟨Ax, hAx, hxAx, hzAx⟩
      rcases (geom.adj_iff_mem_line hyz.ne).1 hyz with ⟨Ay, hAy, hyAy, hzAy⟩
      have hneAB : (Ax, Ay) ≠ (A, B) := by
        intro hEq
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        have : z ∈ (∅ : Finset V) := hEmpty ▸ Finset.mem_inter.2 ⟨hzAx, hzAy⟩
        exact Finset.notMem_empty z this
      exact Finset.mem_biUnion.2 ⟨(Ax, Ay), Finset.mem_erase.2 ⟨hneAB, Finset.mem_product.2
        ⟨(geom.mem_linesThrough_iff).2 ⟨hAx, hxAx⟩,
         (geom.mem_linesThrough_iff).2 ⟨hAy, hyAy⟩⟩⟩,
        Finset.mem_inter.2 ⟨hzAx, hzAy⟩⟩
    have hEachLe1 : ∀ p ∈ P, (p.1 ∩ p.2).card ≤ 1 := by
      rintro ⟨Ax, Ay⟩ hp
      rcases Finset.mem_product.1 (Finset.mem_erase.1 hp).2 with ⟨hAxLT, hAyLT⟩
      have hneL : Ax ≠ Ay := by
        intro hEq
        have hIn : Ax ∈ geom.linesThrough x ∩ geom.linesThrough y :=
          Finset.mem_inter.2 ⟨hAxLT, hEq ▸ hAyLT⟩
        rw [geom.linesThrough_inter_eq_empty_of_not_adj hxy_ne hxy_na] at hIn
        exact Finset.notMem_empty Ax hIn
      exact geom.pair_inter_le_one
        ((geom.mem_linesThrough_iff).1 hAxLT).1
        ((geom.mem_linesThrough_iff).1 hAyLT).1 hneL
    have hPcard : P.card = 3 := by
      dsimp [P]
      rw [Finset.card_erase_of_mem hAB_mem, Finset.card_product,
          geom.card_linesThrough x, geom.card_linesThrough y]
    have hLe3 : (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 3 := by
      calc
        (G.neighborFinset x ∩ G.neighborFinset y).card
            ≤ ∑ p ∈ P, (p.1 ∩ p.2).card := (Finset.card_le_card hSubP).trans Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ P, 1 := Finset.sum_le_sum hEachLe1
        _ = P.card := by simp
        _ = 3 := hPcard
    omega
  let s := geom.lines.card
  have hLineCard : ∀ K ∈ geom.lines, K.card = s - 1 :=
    fun _ hK => card_line_eq_lines_card_sub_one geom hAllInter hK
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hLTu₀_pos : 0 < (geom.linesThrough u₀).card := by rw [geom.card_linesThrough u₀]; omega
  rcases Finset.card_pos.1 hLTu₀_pos with ⟨C₀, hC₀LT⟩
  rcases (geom.mem_linesThrough_iff).1 hC₀LT with ⟨hC₀, hu₀C₀⟩
  have hs_ge33 : 33 ≤ s := by
    have h1 := geom.line_card_ge C₀ hC₀
    rw [hLineCard C₀ hC₀] at h1
    omega
  have hAdjCNCard : ∀ {u v : V}, G.Adj u v →
      (G.neighborFinset u ∩ G.neighborFinset v).card = s - 2 := by
    intro u v hAdj
    let K := geom.lineOfAdj hAdj
    have hK : K ∈ geom.lines := geom.lineOfAdj_mem hAdj
    have huK : u ∈ K := geom.left_mem_lineOfAdj hAdj
    have hvK : v ∈ K := geom.right_mem_lineOfAdj hAdj
    let Ou := otherLine geom hK huK
    let Ov := otherLine geom hK hvK
    rcases otherLine_spec geom hK huK with ⟨hOu, huOu, hOu_neK, _⟩
    rcases otherLine_spec geom hK hvK with ⟨hOv, hvOv, hOv_neK, _⟩
    have hOu_ne_Ov : Ou ≠ Ov := by
      intro hEq
      have hvOu : v ∈ Ou := hEq ▸ hvOv
      exact hOu_neK (geom.eq_of_mem_of_mem hOu hK hAdj.ne huOu hvOu huK hvK)
    rcases hAllInter Ou hOu Ov hOv hOu_ne_Ov with ⟨w₀, hw₀In⟩
    rcases Finset.mem_inter.1 hw₀In with ⟨hw₀Ou, hw₀Ov⟩
    have hw₀NotK : w₀ ∉ K := by
      intro hw₀K
      by_cases hwu : w₀ = u
      · subst w₀
        exact hOv_neK (geom.eq_of_mem_of_mem hOv hK hAdj.ne.symm hvOv hw₀Ov hvK huK)
      · exact hOu_neK (geom.eq_of_mem_of_mem hOu hK hwu hw₀Ou huOu hw₀K huK)
    have hCN_eq : G.neighborFinset u ∩ G.neighborFinset v = insert w₀ ((K.erase u).erase v) := by
      ext q
      simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨huq, hvq⟩
        by_cases hqK : q ∈ K
        · exact Or.inr ⟨hvq.ne.symm, huq.ne.symm, hqK⟩
        · refine Or.inl ?_
          rcases neighborFinset_eq_union_of_m_two geom hK huK with ⟨hNu, _⟩
          rcases neighborFinset_eq_union_of_m_two geom hK hvK with ⟨hNv, _⟩
          have hqNu : q ∈ G.neighborFinset u := (G.mem_neighborFinset u q).2 huq
          have hqNv : q ∈ G.neighborFinset v := (G.mem_neighborFinset v q).2 hvq
          rw [hNu, Finset.mem_union] at hqNu
          rw [hNv, Finset.mem_union] at hqNv
          have hqOu : q ∈ Ou := by
            rcases hqNu with h1 | h2
            · exact False.elim (hqK (Finset.mem_erase.1 h1).2)
            · exact (Finset.mem_erase.1 h2).2
          have hqOv : q ∈ Ov := by
            rcases hqNv with h1 | h2
            · exact False.elim (hqK (Finset.mem_erase.1 h1).2)
            · exact (Finset.mem_erase.1 h2).2
          by_contra hqw₀
          have h2 : 2 ≤ (Ou ∩ Ov).card := by
            have hPair : ({q, w₀} : Finset V) ⊆ Ou ∩ Ov := by
              intro r hr
              simp only [Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with rfl | rfl
              · exact Finset.mem_inter.2 ⟨hqOu, hqOv⟩
              · exact Finset.mem_inter.2 ⟨hw₀Ou, hw₀Ov⟩
            have := Finset.card_le_card hPair
            rwa [Finset.card_pair hqw₀] at this
          have hle1 : (Ou ∩ Ov).card ≤ 1 := geom.pair_inter_le_one hOu hOv hOu_ne_Ov
          omega
      · rintro (hqw₀ | ⟨hqv, hqu, hqK⟩)
        · subst q
          have hwu : u ≠ w₀ := fun h => hw₀NotK (h ▸ huK)
          have hwv : v ≠ w₀ := fun h => hw₀NotK (h ▸ hvK)
          exact ⟨(geom.adj_iff_mem_line hwu).2 ⟨Ou, hOu, huOu, hw₀Ou⟩,
                 (geom.adj_iff_mem_line hwv).2 ⟨Ov, hOv, hvOv, hw₀Ov⟩⟩
        · exact ⟨(geom.adj_iff_mem_line hqu.symm).2 ⟨K, hK, huK, hqK⟩,
                 (geom.adj_iff_mem_line hqv.symm).2 ⟨K, hK, hvK, hqK⟩⟩
    have hw₀_not_er : w₀ ∉ (K.erase u).erase v := fun h =>
      hw₀NotK (Finset.erase_subset _ _ (Finset.erase_subset _ _ h))
    have hv_er : v ∈ K.erase u := Finset.mem_erase.2 ⟨hAdj.ne.symm, hvK⟩
    rw [hCN_eq, Finset.card_insert_of_notMem hw₀_not_er,
        Finset.card_erase_of_mem hv_er, Finset.card_erase_of_mem huK, hLineCard K hK]
    omega
  -- Substep 4.3: `J = {c₁, c₂}` cannot be symmetric; hence `c₂ = cfg.transpose c₁` (`c₁^* ≠ c₁`).
  rcases Finset.card_eq_two.1 hJ2 with ⟨c₁, c₂, hc12_ne, hJ_eq⟩
  have hc₁J : c₁ ∈ J := by change c₁ ∈ cfg.nondomColors domColor; rw [hJ_eq]; simp
  have hc₂J : c₂ ∈ J := by change c₂ ∈ cfg.nondomColors domColor; rw [hJ_eq]; simp
  have hNotSym₁ : cfg.transpose c₁ ≠ c₁ := by
    intro hSym₁
    have hSym₂ : cfg.transpose c₂ = c₂ := by
      have hMem₂ : cfg.transpose c₂ ∈ J := cfg.nondomColors_transpose_mem hDomSymm hc₂J
      change cfg.transpose c₂ ∈ cfg.nondomColors domColor at hMem₂
      rw [hJ_eq, Finset.mem_insert, Finset.mem_singleton] at hMem₂
      rcases hMem₂ with hEq1 | hEq2
      · exfalso
        apply hc12_ne
        rw [← cfg.transpose_involutive c₂, hEq1, hSym₁]
      · exact hEq2
    have hColSymm : ∀ p q : V, cfg.color p q = cfg.color q p := by
      intro p q
      by_cases hpq : p = q
      · subst p; rfl
      · by_cases hAdj : G.Adj p q
        · have hMem : cfg.color p q ∈ J := hAdj
          change cfg.color p q ∈ cfg.nondomColors domColor at hMem
          rw [hJ_eq, Finset.mem_insert, Finset.mem_singleton] at hMem
          rcases hMem with h1 | h2
          · rw [cfg.color_symm p q, h1, hSym₁]
          · rw [cfg.color_symm p q, h2, hSym₂]
        · have hDom : cfg.color p q = domColor :=
            (cfg.not_nondominantGraph_adj_iff hDomSymm hpq).1 hAdj
          rw [cfg.color_symm p q, hDom, hDomSymm]
    have hUniqueWitness : ∀ {a b : V} (hab : cfg.color a b = domColor)
        {i j : C} (hi : i ∈ J) (hj : j ∈ J) {q₁ q₂ : V},
        cfg.color a q₁ = i → cfg.color q₁ b = j →
        cfg.color a q₂ = i → cfg.color q₂ b = j → q₁ = q₂ := by
      intro a b hab i j hi hj q₁ q₂ h1a h1b h2a h2b
      by_contra hneQ
      have hCoh := cfg.coherent i j hab
      rw [hP1_eq1 i hi j hj] at hCoh
      have hPair : ({q₁, q₂} : Finset V) ⊆
          Finset.univ.filter (fun q => cfg.color a q = i ∧ cfg.color q b = j) := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1a, h1b⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2a, h2b⟩
      have h2 := Finset.card_le_card hPair
      rw [Finset.card_pair hneQ, hCoh] at h2
      omega
    have hForceC₂ : ∀ {a b q₁ q₂ r : V} (hab : cfg.color a b = domColor),
        q₁ ≠ q₂ →
        cfg.color a q₁ = c₁ → G.Adj b q₁ →
        cfg.color a q₂ = c₁ → G.Adj b q₂ →
        G.Adj a r → G.Adj b r → r ≠ q₁ → r ≠ q₂ →
        cfg.color a r = c₂ := by
      intro a b q₁ q₂ r hab hq12 ha1 hb1 ha2 hb2 har hbr hr1 hr2
      have hMemR : cfg.color a r ∈ J := har
      change cfg.color a r ∈ cfg.nondomColors domColor at hMemR
      rw [hJ_eq, Finset.mem_insert, Finset.mem_singleton] at hMemR
      rcases hMemR with hrc₁ | hrc₂
      · exfalso
        have hq₁b : cfg.color q₁ b ∈ J := by rw [hColSymm]; exact hb1
        have hq₂b : cfg.color q₂ b ∈ J := by rw [hColSymm]; exact hb2
        have hrb : cfg.color r b ∈ J := by rw [hColSymm]; exact hbr
        change _ ∈ cfg.nondomColors domColor at hq₁b hq₂b hrb
        rw [hJ_eq, Finset.mem_insert, Finset.mem_singleton] at hq₁b hq₂b hrb
        rcases hrb with hrb1 | hrb2
        · rcases hq₁b with h11 | h12
          · exact hr1 (hUniqueWitness hab hc₁J hc₁J hrc₁ hrb1 ha1 h11)
          · rcases hq₂b with h21 | h22
            · exact hr2 (hUniqueWitness hab hc₁J hc₁J hrc₁ hrb1 ha2 h21)
            · exact hq12 (hUniqueWitness hab hc₁J hc₂J ha1 h12 ha2 h22)
        · rcases hq₁b with h11 | h12
          · rcases hq₂b with h21 | h22
            · exact hq12 (hUniqueWitness hab hc₁J hc₁J ha1 h11 ha2 h21)
            · exact hr2 (hUniqueWitness hab hc₁J hc₂J hrc₁ hrb2 ha2 h22)
          · exact hr1 (hUniqueWitness hab hc₁J hc₂J hrc₁ hrb2 ha1 h12)
      · exact hrc₂
    rcases cfg.color_surj domColor with ⟨u, v, huv⟩
    have huv_ne : u ≠ v := fun hEq => hDomNe ((cfg.color_diag_iff u v).2 hEq ▸ huv).symm
    have huv_na : ¬ G.Adj u v := (cfg.not_nondominantGraph_adj_iff hDomSymm huv_ne).2 huv
    have hEx : ∀ i ∈ J, ∀ j ∈ J, ∃ q : V, cfg.color u q = i ∧ cfg.color q v = j := by
      intro i hi j hj
      have hPos : 0 < (Finset.univ.filter (fun q => cfg.color u q = i ∧ cfg.color q v = j)).card := by
        rw [cfg.coherent i j huv, hP1_eq1 i hi j hj]; omega
      rcases Finset.card_pos.1 hPos with ⟨q, hq⟩
      exact ⟨q, (Finset.mem_filter.1 hq).2⟩
    rcases hEx c₁ hc₁J c₁ hc₁J with ⟨w, huw, hwv⟩
    rcases hEx c₁ hc₁J c₂ hc₂J with ⟨x, hux, hxv⟩
    rcases hEx c₂ hc₂J c₁ hc₁J with ⟨y, huy, hyv⟩
    rcases hEx c₂ hc₂J c₂ hc₂J with ⟨z, huz, hzv⟩
    have hwx_ne : w ≠ x := fun h => hc12_ne (hwv.symm.trans (h ▸ hxv))
    have hwy_ne : w ≠ y := fun h => hc12_ne (huw.symm.trans (h ▸ huy))
    have hwz_ne : w ≠ z := fun h => hc12_ne (huw.symm.trans (h ▸ huz))
    have hxy_ne : x ≠ y := fun h => hc12_ne (hux.symm.trans (h ▸ huy))
    have hxz_ne : x ≠ z := fun h => hc12_ne (hux.symm.trans (h ▸ huz))
    have hyz_ne : y ≠ z := fun h => hc12_ne (hyv.symm.trans (h ▸ hzv))
    have hInCN : ∀ {q : V}, cfg.color u q ∈ J → cfg.color q v ∈ J →
        q ∈ G.neighborFinset u ∩ G.neighborFinset v := by
      intro q h1 h2
      have hqv : G.Adj v q := by rw [cfg.nondominantGraph_adj_iff, hColSymm v q]; exact h2
      exact Finset.mem_inter.2 ⟨(G.mem_neighborFinset u q).2 h1, (G.mem_neighborFinset v q).2 hqv⟩
    have hwCN := hInCN (huw ▸ hc₁J) (hwv ▸ hc₁J)
    have hxCN := hInCN (hux ▸ hc₁J) (hxv ▸ hc₂J)
    have hyCN := hInCN (huy ▸ hc₂J) (hyv ▸ hc₁J)
    have hzCN := hInCN (huz ▸ hc₂J) (hzv ▸ hc₂J)
    have hCNEq4 : G.neighborFinset u ∩ G.neighborFinset v = {w, x, y, z} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact hwCN
        · exact hxCN
        · exact hyCN
        · exact hzCN
      · rw [(cfg.card_common_neighbors_of_domColor hDomSymm huv).trans hMuEq4]
        rw [Finset.card_insert_of_notMem (by simp [hwx_ne, hwy_ne, hwz_ne]),
            Finset.card_insert_of_notMem (by simp [hxy_ne, hxz_ne]),
            Finset.card_pair hyz_ne]
    -- Identify the 4-line grid `{L_u, L'_u}` × `{L_v, L'_v}` giving opposite non-adjacent pairs.
    rcases (geom.adj_iff_mem_line ((G.mem_neighborFinset u w).1 (Finset.mem_inter.1 hwCN).1).ne).1
      ((G.mem_neighborFinset u w).1 (Finset.mem_inter.1 hwCN).1) with ⟨Lu, hLu, huLu, hwLu⟩
    rcases (geom.adj_iff_mem_line ((G.mem_neighborFinset v w).1 (Finset.mem_inter.1 hwCN).2).ne).1
      ((G.mem_neighborFinset v w).1 (Finset.mem_inter.1 hwCN).2) with ⟨Lv, hLv, hvLv, hwLv⟩
    let Lu' := otherLine geom hLu huLu
    let Lv' := otherLine geom hLv hvLv
    rcases otherLine_spec geom hLu huLu with ⟨hLu', huLu', hLu'_ne, hLTu_pair⟩
    rcases otherLine_spec geom hLv hvLv with ⟨hLv', hvLv', hLv'_ne, hLTv_pair⟩
    have hDisjUV_LT : geom.linesThrough u ∩ geom.linesThrough v = ∅ :=
      geom.linesThrough_inter_eq_empty_of_not_adj huv_ne huv_na
    have hLineNe : ∀ A ∈ geom.linesThrough u, ∀ B ∈ geom.linesThrough v, A ≠ B := by
      intro A hA B hB hEq
      have : A ∈ (∅ : Finset (Finset V)) := hDisjUV_LT ▸ Finset.mem_inter.2 ⟨hA, hEq ▸ hB⟩
      exact Finset.notMem_empty A this
    have hLu_LT : Lu ∈ geom.linesThrough u := (geom.mem_linesThrough_iff).2 ⟨hLu, huLu⟩
    have hLu'_LT : Lu' ∈ geom.linesThrough u := (geom.mem_linesThrough_iff).2 ⟨hLu', huLu'⟩
    have hLv_LT : Lv ∈ geom.linesThrough v := (geom.mem_linesThrough_iff).2 ⟨hLv, hvLv⟩
    have hLv'_LT : Lv' ∈ geom.linesThrough v := (geom.mem_linesThrough_iff).2 ⟨hLv', hvLv'⟩
    rcases hAllInter Lu' hLu' Lv' hLv' (hLineNe Lu' hLu'_LT Lv' hLv'_LT) with ⟨w', hw'In⟩
    rcases Finset.mem_inter.1 hw'In with ⟨hw'Lu', hw'Lv'⟩
    have hw'_ne_u : u ≠ w' := by
      intro hEq; subst w'
      have : Lv' ∈ (∅ : Finset (Finset V)) :=
        hDisjUV_LT ▸ Finset.mem_inter.2 ⟨(geom.mem_linesThrough_iff).2 ⟨hLv', hw'Lv'⟩, hLv'_LT⟩
      exact Finset.notMem_empty Lv' this
    have hw'_ne_v : v ≠ w' := by
      intro hEq; subst w'
      have : Lu' ∈ (∅ : Finset (Finset V)) :=
        hDisjUV_LT ▸ Finset.mem_inter.2 ⟨hLu'_LT, (geom.mem_linesThrough_iff).2 ⟨hLu', hw'Lu'⟩⟩
      exact Finset.notMem_empty Lu' this
    have hw'CN : w' ∈ G.neighborFinset u ∩ G.neighborFinset v :=
      Finset.mem_inter.2
        ⟨(G.mem_neighborFinset u w').2 ((geom.adj_iff_mem_line hw'_ne_u).2 ⟨Lu', hLu', huLu', hw'Lu'⟩),
         (G.mem_neighborFinset v w').2 ((geom.adj_iff_mem_line hw'_ne_v).2 ⟨Lv', hLv', hvLv', hw'Lv'⟩)⟩
    have hLTw : geom.linesThrough w = {Lu, Lv} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro M hM
        simp only [Finset.mem_insert, Finset.mem_singleton] at hM
        rcases hM with rfl | rfl
        · exact (geom.mem_linesThrough_iff).2 ⟨hLu, hwLu⟩
        · exact (geom.mem_linesThrough_iff).2 ⟨hLv, hwLv⟩
      · rw [geom.card_linesThrough w, Finset.card_pair (hLineNe Lu hLu_LT Lv hLv_LT)]
    have hLTw' : geom.linesThrough w' = {Lu', Lv'} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro M hM
        simp only [Finset.mem_insert, Finset.mem_singleton] at hM
        rcases hM with rfl | rfl
        · exact (geom.mem_linesThrough_iff).2 ⟨hLu', hw'Lu'⟩
        · exact (geom.mem_linesThrough_iff).2 ⟨hLv', hw'Lv'⟩
      · rw [geom.card_linesThrough w', Finset.card_pair (hLineNe Lu' hLu'_LT Lv' hLv'_LT)]
    have hww'_ne : w ≠ w' := by
      intro hEq
      have hIn : Lu ∈ ({Lu', Lv'} : Finset (Finset V)) :=
        hLTw' ▸ hEq ▸ (geom.mem_linesThrough_iff).2 ⟨hLu, hwLu⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hIn
      rcases hIn with h1 | h2
      · exact hLu'_ne h1.symm
      · exact hLineNe Lu hLu_LT Lv' hLv'_LT h2
    have hww'_na : ¬ G.Adj w w' := by
      intro hAdj
      rcases (geom.adj_iff_mem_line hww'_ne).1 hAdj with ⟨M, hML, hwM, hw'M⟩
      have h1 : M ∈ ({Lu, Lv} : Finset (Finset V)) :=
        hLTw ▸ (geom.mem_linesThrough_iff).2 ⟨hML, hwM⟩
      have h2 : M ∈ ({Lu', Lv'} : Finset (Finset V)) :=
        hLTw' ▸ (geom.mem_linesThrough_iff).2 ⟨hML, hw'M⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with hM1 | hM1 <;> rcases h2 with hEq | hEq
      · exact hLu'_ne (hM1.symm.trans hEq).symm
      · exact hLineNe Lu hLu_LT Lv' hLv'_LT (hM1.symm.trans hEq)
      · exact hLineNe Lu' hLu'_LT Lv hLv_LT (hM1.symm.trans hEq).symm
      · exact hLv'_ne (hM1.symm.trans hEq).symm
    have hDom_ww' : cfg.color w w' = domColor :=
      (cfg.not_nondominantGraph_adj_iff hDomSymm hww'_ne).1 hww'_na
    -- Every `q ∈ {w, x, y, z} \ {w, w'}` is `G`-adjacent to both `w` and `w'`, and the two remaining
    -- vertices `{p₁, p₂} = {w, x, y, z} \ {w, w'}` are non-adjacent to each other!
    have hOtherAdjWW' : ∀ {q : V}, q ∈ ({w, x, y, z} : Finset V) → q ≠ w → q ≠ w' →
        G.Adj w q ∧ G.Adj w' q := by
      intro q hq4 hqw hqw'
      have hqCN : q ∈ G.neighborFinset u ∩ G.neighborFinset v := hCNEq4 ▸ hq4
      have huq : G.Adj u q := (G.mem_neighborFinset u q).1 (Finset.mem_inter.1 hqCN).1
      have hvq : G.Adj v q := (G.mem_neighborFinset v q).1 (Finset.mem_inter.1 hqCN).2
      rcases (geom.adj_iff_mem_line huq.ne).1 huq with ⟨Au, hAu, huAu, hqAu⟩
      rcases (geom.adj_iff_mem_line hvq.ne).1 hvq with ⟨Bv, hBv, hvBv, hqBv⟩
      have hAu_in : Au ∈ ({Lu, Lu'} : Finset (Finset V)) :=
        hLTu_pair ▸ (geom.mem_linesThrough_iff).2 ⟨hAu, huAu⟩
      have hBv_in : Bv ∈ ({Lv, Lv'} : Finset (Finset V)) :=
        hLTv_pair ▸ (geom.mem_linesThrough_iff).2 ⟨hBv, hvBv⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hAu_in hBv_in
      rcases hAu_in with hAu0 | hAu' <;> rcases hBv_in with hBv0 | hBv'
      · subst Au; subst Bv
        exfalso
        exact hLineNe Lu hLu_LT Lv hLv_LT
          (geom.eq_of_mem_of_mem hLu hLv hqw.symm hwLu hqAu hwLv hqBv)
      · subst Au; subst Bv
        exact ⟨(geom.adj_iff_mem_line hqw.symm).2 ⟨Lu, hLu, hwLu, hqAu⟩,
               (geom.adj_iff_mem_line hqw'.symm).2 ⟨Lv', hLv', hw'Lv', hqBv⟩⟩
      · subst Au; subst Bv
        exact ⟨(geom.adj_iff_mem_line hqw.symm).2 ⟨Lv, hLv, hwLv, hqBv⟩,
               (geom.adj_iff_mem_line hqw'.symm).2 ⟨Lu', hLu', hw'Lu', hqAu⟩⟩
      · subst Au; subst Bv
        exfalso
        exact hLineNe Lu' hLu'_LT Lv' hLv'_LT
          (geom.eq_of_mem_of_mem hLu' hLv' hqw'.symm hw'Lu' hqAu hw'Lv' hqBv)
    have hRemDom : ∀ {p₁ p₂ : V},
        p₁ ∈ ({w, x, y, z} : Finset V) → p₂ ∈ ({w, x, y, z} : Finset V) →
        p₁ ≠ p₂ → p₁ ≠ w → p₁ ≠ w' → p₂ ≠ w → p₂ ≠ w' →
        cfg.color p₁ p₂ = domColor := by
      intro p₁ p₂ hp₁ hp₂ hp12 hp1w hp1w' hp2w hp2w'
      refine (cfg.not_nondominantGraph_adj_iff hDomSymm hp12).1 (fun hAdj12 => ?_)
      have hCN12 := hAdjCNCard hAdj12
      -- Look: `p₁` and `p₂` cannot share a line in `{Lu, Lu', Lv, Lv'}`!
      rcases (geom.adj_iff_mem_line hp12).1 hAdj12 with ⟨M, hML, hp₁M, hp₂M⟩
      have hp₁CN : p₁ ∈ G.neighborFinset u ∩ G.neighborFinset v := hCNEq4 ▸ hp₁
      have hp₂CN : p₂ ∈ G.neighborFinset u ∩ G.neighborFinset v := hCNEq4 ▸ hp₂
      have hLT_eq : ∀ {q : V} (hqCN : q ∈ G.neighborFinset u ∩ G.neighborFinset v),
          ∃ Au ∈ ({Lu, Lu'} : Finset (Finset V)), ∃ Bv ∈ ({Lv, Lv'} : Finset (Finset V)),
            geom.linesThrough q = {Au, Bv} := by
        intro q hqCN
        have huq : G.Adj u q := (G.mem_neighborFinset u q).1 (Finset.mem_inter.1 hqCN).1
        have hvq : G.Adj v q := (G.mem_neighborFinset v q).1 (Finset.mem_inter.1 hqCN).2
        rcases (geom.adj_iff_mem_line huq.ne).1 huq with ⟨Au, hAu, huAu, hqAu⟩
        rcases (geom.adj_iff_mem_line hvq.ne).1 hvq with ⟨Bv, hBv, hvBv, hqBv⟩
        have hAuLT : Au ∈ geom.linesThrough u := (geom.mem_linesThrough_iff).2 ⟨hAu, huAu⟩
        have hBvLT : Bv ∈ geom.linesThrough v := (geom.mem_linesThrough_iff).2 ⟨hBv, hvBv⟩
        refine ⟨Au, hLTu_pair ▸ hAuLT, Bv, hLTv_pair ▸ hBvLT, ?_⟩
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro L' hL'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hL'
          rcases hL' with rfl | rfl
          · exact (geom.mem_linesThrough_iff).2 ⟨hAu, hqAu⟩
          · exact (geom.mem_linesThrough_iff).2 ⟨hBv, hqBv⟩
        · rw [geom.card_linesThrough q, Finset.card_pair (hLineNe Au hAuLT Bv hBvLT)]
      rcases hLT_eq hp₁CN with ⟨A₁, hA₁, B₁, hB₁, hLT₁⟩
      rcases hLT_eq hp₂CN with ⟨A₂, hA₂, B₂, hB₂, hLT₂⟩
      have hM1 : M ∈ ({A₁, B₁} : Finset (Finset V)) :=
        hLT₁ ▸ (geom.mem_linesThrough_iff).2 ⟨hML, hp₁M⟩
      have hM2 : M ∈ ({A₂, B₂} : Finset (Finset V)) :=
        hLT₂ ▸ (geom.mem_linesThrough_iff).2 ⟨hML, hp₂M⟩
      -- If `M = A₁`, then `M ∈ linesThrough u`, so `M ≠ B₂` and hence `M = A₂`, meaning `{u, p₁, p₂} ⊆ M`:
      -- check who lies on `M ∈ {Lu, Lu', Lv, Lv'}`! `M` already contains `u` (or `v`) AND `w` (or `w'`) AND `p₁` AND `p₂`?
      -- Wait: `Lu` contains ONLY `{u, w, Lu ∩ Lv'}` among `{u, v, w, w', p₁, p₂}` — ONLY ONE of `{p₁, p₂}`!
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA₁ hB₁ hA₂ hB₂ hM1 hM2
      have hM_4 : M = Lu ∨ M = Lu' ∨ M = Lv ∨ M = Lv' := by
        rcases hM1 with rfl | rfl
        · rcases hA₁ with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        · rcases hB₁ with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
      -- Every line in `{Lu, Lu'}` meets `{Lv, Lv'}` in at most 2 points total (`M ∩ Lv` and `M ∩ Lv'`),
      -- one of which is `w` or `w'`, so `M` cannot contain BOTH `p₁` and `p₂`!
      rcases hM_4 with hM_eq | hM_eq | hM_eq | hM_eq
      · subst M
        have hInLv' : ∀ {q : V}, q ∈ Lu → q ∈ G.neighborFinset v → q ≠ w → q ∈ Lv' := by
          intro q hqLu hqNv hqw
          have hvq : G.Adj v q := (G.mem_neighborFinset v q).1 hqNv
          rcases (geom.adj_iff_mem_line hvq.ne).1 hvq with ⟨Bv, hBv, hvBv, hqBv⟩
          have hBv_in : Bv ∈ ({Lv, Lv'} : Finset (Finset V)) :=
            hLTv_pair ▸ (geom.mem_linesThrough_iff).2 ⟨hBv, hvBv⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hBv_in
          rcases hBv_in with hBv0 | hBv0
          · subst Bv
            exfalso
            exact hLineNe Lu hLu_LT Lv hLv_LT
              (geom.eq_of_mem_of_mem hLu hLv hqw.symm hwLu hqLu hwLv hqBv)
          · subst Bv; exact hqBv
        have h1 := hInLv' hp₁M (Finset.mem_inter.1 hp₁CN).2 hp1w
        have h2 := hInLv' hp₂M (Finset.mem_inter.1 hp₂CN).2 hp2w
        exact hLineNe Lu hLu_LT Lv' hLv'_LT
          (geom.eq_of_mem_of_mem hLu hLv' hp12 hp₁M hp₂M h1 h2)
      · subst M
        have hInLv : ∀ {q : V}, q ∈ Lu' → q ∈ G.neighborFinset v → q ≠ w' → q ∈ Lv := by
          intro q hqLu' hqNv hqw'
          have hvq : G.Adj v q := (G.mem_neighborFinset v q).1 hqNv
          rcases (geom.adj_iff_mem_line hvq.ne).1 hvq with ⟨Bv, hBv, hvBv, hqBv⟩
          have hBv_in : Bv ∈ ({Lv, Lv'} : Finset (Finset V)) :=
            hLTv_pair ▸ (geom.mem_linesThrough_iff).2 ⟨hBv, hvBv⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hBv_in
          rcases hBv_in with hBv0 | hBv0
          · subst Bv; exact hqBv
          · subst Bv
            exfalso
            exact hLineNe Lu' hLu'_LT Lv' hLv'_LT
              (geom.eq_of_mem_of_mem hLu' hLv' hqw'.symm hw'Lu' hqLu' hw'Lv' hqBv)
        have h1 := hInLv hp₁M (Finset.mem_inter.1 hp₁CN).2 hp1w'
        have h2 := hInLv hp₂M (Finset.mem_inter.1 hp₂CN).2 hp2w'
        exact hLineNe Lu' hLu'_LT Lv hLv_LT
          (geom.eq_of_mem_of_mem hLu' hLv hp12 hp₁M hp₂M h1 h2)
      · subst M
        have hInLu' : ∀ {q : V}, q ∈ Lv → q ∈ G.neighborFinset u → q ≠ w → q ∈ Lu' := by
          intro q hqLv hqNu hqw
          have huq : G.Adj u q := (G.mem_neighborFinset u q).1 hqNu
          rcases (geom.adj_iff_mem_line huq.ne).1 huq with ⟨Au, hAu, huAu, hqAu⟩
          have hAu_in : Au ∈ ({Lu, Lu'} : Finset (Finset V)) :=
            hLTu_pair ▸ (geom.mem_linesThrough_iff).2 ⟨hAu, huAu⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hAu_in
          rcases hAu_in with hAu0 | hAu0
          · subst Au
            exfalso
            exact hLineNe Lu hLu_LT Lv hLv_LT
              (geom.eq_of_mem_of_mem hLu hLv hqw.symm hwLu hqAu hwLv hqLv)
          · subst Au; exact hqAu
        have h1 := hInLu' hp₁M (Finset.mem_inter.1 hp₁CN).1 hp1w
        have h2 := hInLu' hp₂M (Finset.mem_inter.1 hp₂CN).1 hp2w
        exact hLineNe Lu' hLu'_LT Lv hLv_LT
          (geom.eq_of_mem_of_mem hLu' hLv hp12 h1 h2 hp₁M hp₂M)
      · subst M
        have hInLu : ∀ {q : V}, q ∈ Lv' → q ∈ G.neighborFinset u → q ≠ w' → q ∈ Lu := by
          intro q hqLv' hqNu hqw'
          have huq : G.Adj u q := (G.mem_neighborFinset u q).1 hqNu
          rcases (geom.adj_iff_mem_line huq.ne).1 huq with ⟨Au, hAu, huAu, hqAu⟩
          have hAu_in : Au ∈ ({Lu, Lu'} : Finset (Finset V)) :=
            hLTu_pair ▸ (geom.mem_linesThrough_iff).2 ⟨hAu, huAu⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hAu_in
          rcases hAu_in with hAu0 | hAu0
          · subst Au; exact hqAu
          · subst Au
            exfalso
            exact hLineNe Lu' hLu'_LT Lv' hLv'_LT
              (geom.eq_of_mem_of_mem hLu' hLv' hqw'.symm hw'Lu' hqAu hw'Lv' hqLv')
        have h1 := hInLu hp₁M (Finset.mem_inter.1 hp₁CN).1 hp1w'
        have h2 := hInLu hp₂M (Finset.mem_inter.1 hp₂CN).1 hp2w'
        exact hLineNe Lu hLu_LT Lv' hLv'_LT
          (geom.eq_of_mem_of_mem hLu hLv' hp12 h1 h2 hp₁M hp₂M)
    -- Now dispatch the 3 possibilities `w' ∈ {x, y, z}`!
    have hw'4 : w' ∈ ({w, x, y, z} : Finset V) := hCNEq4 ▸ hw'CN
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw'4
    have hu_ne_w : u ≠ w := by
      intro hEq; subst hEq
      have : cfg.color u u = c₁ := huw
      rw [(cfg.color_diag_iff u u).2 rfl] at this
      exact cfg.diagColor_not_mem_nondomColors domColor (this ▸ hc₁J)
    have hv_ne_w : v ≠ w := by
      intro hEq; subst hEq
      have : cfg.color v v = c₁ := hwv
      rw [(cfg.color_diag_iff v v).2 rfl] at this
      exact cfg.diagColor_not_mem_nondomColors domColor (this ▸ hc₁J)
    rcases hw'4 with hEqW | hEqX | hEqY | hEqZ
    · exact hww'_ne hEqW.symm
    · -- Case A: `w' = x`, `{p₁, p₂} = {y, z}` (`cfg.color y z = domColor`).
      subst w'
      have hDom_yz : cfg.color y z = domColor :=
        hRemDom (by simp) (by simp) hyz_ne hwy_ne.symm hxy_ne.symm hwz_ne.symm hxz_ne.symm
      have hAdj_wz := hOtherAdjWW' (q := z) (by simp) hwz_ne.symm hxz_ne.symm
      have hAdj_xu : G.Adj x u := ((G.mem_neighborFinset u x).1 (Finset.mem_inter.1 hxCN).1).symm
      have hAdj_xv : G.Adj x v := ((G.mem_neighborFinset v x).1 (Finset.mem_inter.1 hxCN).2).symm
      have hCol_wz : cfg.color w z = c₂ :=
        hForceC₂ hDom_ww' huv_ne
          (by rw [hColSymm]; exact huw) hAdj_xu
          hwv hAdj_xv
          hAdj_wz.1 hAdj_wz.2
          (fun hEq => by
            subst z
            have : cfg.color u u = c₂ := huz
            rw [(cfg.color_diag_iff u u).2 rfl] at this
            exact cfg.diagColor_not_mem_nondomColors domColor (this ▸ hc₂J))
          (fun hEq => by
            subst z
            have : cfg.color v v = c₂ := hzv
            rw [(cfg.color_diag_iff v v).2 rfl] at this
            exact cfg.diagColor_not_mem_nondomColors domColor (this ▸ hc₂J))
      have hAdj_wy := hOtherAdjWW' (q := y) (by simp) hwy_ne.symm hxy_ne.symm
      have hCol_wy : cfg.color w y = c₂ :=
        hForceC₂ hDom_ww' huv_ne
          (by rw [hColSymm]; exact huw) hAdj_xu
          hwv hAdj_xv
          hAdj_wy.1 hAdj_wy.2
          (fun hEq => by
            subst y
            have : cfg.color u u = c₂ := huy
            rw [(cfg.color_diag_iff u u).2 rfl] at this
            exact cfg.diagColor_not_mem_nondomColors domColor (this ▸ hc₂J))
          (fun hEq => by
            subst y
            have : cfg.color v v = c₁ := hyv
            rw [(cfg.color_diag_iff v v).2 rfl] at this
            exact cfg.diagColor_not_mem_nondomColors domColor (this ▸ hc₁J))
      exact hu_ne_w (hUniqueWitness hDom_yz hc₂J hc₂J
        (by rw [hColSymm]; exact huy) huz
        (by rw [hColSymm]; exact hCol_wy) hCol_wz)
    · -- Case B: `w' = y`, `{p₁, p₂} = {x, z}` (`cfg.color x z = domColor`).
      subst w'
      have hDom_xz : cfg.color x z = domColor :=
        hRemDom (by simp) (by simp) hxz_ne hwx_ne.symm hxy_ne hwz_ne.symm hyz_ne.symm
      have hAdj_yu : G.Adj y u := ((G.mem_neighborFinset u y).1 (Finset.mem_inter.1 hyCN).1).symm
      have hAdj_yv : G.Adj y v := ((G.mem_neighborFinset v y).1 (Finset.mem_inter.1 hyCN).2).symm
      have hAdj_wx := hOtherAdjWW' (q := x) (by simp) hwx_ne.symm hxy_ne
      have hAdj_wz := hOtherAdjWW' (q := z) (by simp) hwz_ne.symm hyz_ne.symm
      have hCol_wx : cfg.color w x = c₂ :=
        hForceC₂ hDom_ww' huv_ne
          (by rw [hColSymm]; exact huw) hAdj_yu
          hwv hAdj_yv
          hAdj_wx.1 hAdj_wx.2
          (fun hEq => by
            subst x
            have : cfg.color u u = c₁ := hux
            rw [(cfg.color_diag_iff u u).2 rfl] at this
            exact cfg.diagColor_not_mem_nondomColors domColor (this ▸ hc₁J))
          (fun hEq => by
            subst x
            have : cfg.color v v = c₂ := hxv
            rw [(cfg.color_diag_iff v v).2 rfl] at this
            exact cfg.diagColor_not_mem_nondomColors domColor (this ▸ hc₂J))
      have hCol_wz : cfg.color w z = c₂ :=
        hForceC₂ hDom_ww' huv_ne
          (by rw [hColSymm]; exact huw) hAdj_yu
          hwv hAdj_yv
          hAdj_wz.1 hAdj_wz.2
          (fun hEq => by
            subst z
            have : cfg.color u u = c₂ := huz
            rw [(cfg.color_diag_iff u u).2 rfl] at this
            exact cfg.diagColor_not_mem_nondomColors domColor (this ▸ hc₂J))
          (fun hEq => by
            subst z
            have : cfg.color v v = c₂ := hzv
            rw [(cfg.color_diag_iff v v).2 rfl] at this
            exact cfg.diagColor_not_mem_nondomColors domColor (this ▸ hc₂J))
      exact hv_ne_w (hUniqueWitness hDom_xz hc₂J hc₂J
        hxv (by rw [hColSymm]; exact hzv)
        (by rw [hColSymm]; exact hCol_wx) hCol_wz)
    · -- Case C: `w' = z`, `cfg.color w z = domColor`, `u` and `v` both give `(c₁, c₂)`!
      subst w'
      exact huv_ne (hUniqueWitness hDom_ww' hc₁J hc₂J
        (by rw [hColSymm]; exact huw) huz
        hwv (by rw [hColSymm]; exact hzv))
  have hc₂_eq_tr : c₂ = cfg.transpose c₁ := by
    have hMem : cfg.transpose c₁ ∈ J := cfg.nondomColors_transpose_mem hDomSymm hc₁J
    change cfg.transpose c₁ ∈ cfg.nondomColors domColor at hMem
    rw [hJ_eq, Finset.mem_insert, Finset.mem_singleton] at hMem
    rcases hMem with h1 | h2
    · exact False.elim (hNotSym₁ h1)
    · exact h2.symm
  have hc₁_eq_tr : c₁ = cfg.transpose c₂ := by
    rw [hc₂_eq_tr, cfg.transpose_involutive]
  -- Substep 4.4: Monochromatic `c₁`-triangle double counting and `> |K| / 3` distinguisher bound.
  have hTriEq : cfg.p c₁ c₁ c₂ = cfg.p c₁ c₁ c₁ ∧ cfg.p c₁ c₂ c₁ = cfg.p c₁ c₁ c₁ := by
    let T₃ := ((Finset.univ ×ˢ Finset.univ) ×ˢ Finset.univ).filter
      (fun t : (V × V) × V =>
        cfg.color t.1.1 t.1.2 = c₁ ∧ cfg.color t.1.1 t.2 = c₁ ∧ cfg.color t.1.2 t.2 = c₁)
    let E₁ := (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V => cfg.color p.1 p.2 = c₁)
    have hE₁_card : E₁.card = Fintype.card V * cfg.valency c₁ := by
      have hBi : E₁ = (Finset.univ : Finset V).biUnion
          (fun u => (cfg.fiber u c₁).map ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨u, v⟩
        simp only [E₁, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and,
          Finset.mem_biUnion, Finset.mem_map, HomogeneousCoherentConfig.fiber]
        refine ⟨fun h => ⟨u, v, h, rfl⟩, fun ⟨_, _, h, hEq⟩ => ?_⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact h
      have hDisj : Set.PairwiseDisjoint ((Finset.univ : Finset V) : Set V)
          (fun u => (cfg.fiber u c₁).map ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        rcases Finset.mem_map.1 hp₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_map.1 hp₂ with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm
      rw [hBi, Finset.card_biUnion hDisj]
      simp [cfg.card_fiber]
    have hE₁_pos : 0 < Fintype.card V * cfg.valency c₁ :=
      Nat.mul_pos Fintype.card_pos (cfg.valency_pos c₁)
    -- Way 1: group `T₃` by `(u, v) ∈ E₁`.
    have hWay1 : T₃.card = (Fintype.card V * cfg.valency c₁) * cfg.p c₁ c₁ c₂ := by
      have hBi : T₃ = E₁.biUnion (fun p =>
          (Finset.univ.filter (fun w => cfg.color p.1 w = c₁ ∧ cfg.color w p.2 = c₂)).map
            ⟨fun w => (p, w), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨⟨u, v⟩, w⟩
        simp only [T₃, E₁, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self,
          true_and, Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨huv, huw, hvw⟩
          have hwv : cfg.color w v = c₂ := by rw [cfg.color_symm v w, hvw, ← hc₂_eq_tr]
          exact ⟨(u, v), huv, w, ⟨huw, hwv⟩, rfl⟩
        · rintro ⟨⟨u', v'⟩, huv', w', ⟨huw', hwv'⟩, hEq⟩
          rcases Prod.mk.inj hEq with ⟨hp, hw_eq⟩
          rcases Prod.mk.inj hp with ⟨hu_eq, hv_eq⟩
          subst u'; subst v'; subst w'
          have hvw : cfg.color v w = c₁ := by rw [cfg.color_symm w v, hwv', ← hc₁_eq_tr]
          exact ⟨huv', huw', hvw⟩
      have hDisj : Set.PairwiseDisjoint (E₁ : Set (V × V))
          (fun p => (Finset.univ.filter (fun w => cfg.color p.1 w = c₁ ∧ cfg.color w p.2 = c₂)).map
            ⟨fun w => (p, w), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        intro p₁ _ p₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        rcases Finset.mem_map.1 ht₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_map.1 ht₂ with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm
      rw [hBi, Finset.card_biUnion hDisj]
      have hEach : ∀ p ∈ E₁,
          ((Finset.univ.filter (fun w => cfg.color p.1 w = c₁ ∧ cfg.color w p.2 = c₂)).map
            ⟨fun w => (p, w), fun _ _ h => (Prod.mk.inj h).2⟩).card = cfg.p c₁ c₁ c₂ := by
        intro p hp
        rw [Finset.card_map]
        exact cfg.coherent c₁ c₂ (Finset.mem_filter.1 hp).2
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, hE₁_card]
    -- Way 2: group `T₃` by `(u, w) ∈ E₁`.
    have hWay2 : T₃.card = (Fintype.card V * cfg.valency c₁) * cfg.p c₁ c₁ c₁ := by
      have hBi : T₃ = E₁.biUnion (fun p =>
          (Finset.univ.filter (fun v => cfg.color p.1 v = c₁ ∧ cfg.color v p.2 = c₁)).map
            ⟨fun v => ((p.1, v), p.2), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).2⟩) := by
        ext ⟨⟨u, v⟩, w⟩
        simp only [T₃, E₁, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self,
          true_and, Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨huv, huw, hvw⟩
          exact ⟨(u, w), huw, v, ⟨huv, hvw⟩, rfl⟩
        · rintro ⟨⟨u', w'⟩, huw', v', ⟨huv', hvw'⟩, hEq⟩
          rcases Prod.mk.inj hEq with ⟨hp, rfl⟩
          rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          exact ⟨huv', huw', hvw'⟩
      have hDisj : Set.PairwiseDisjoint (E₁ : Set (V × V))
          (fun p => (Finset.univ.filter (fun v => cfg.color p.1 v = c₁ ∧ cfg.color v p.2 = c₁)).map
            ⟨fun v => ((p.1, v), p.2), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).2⟩) := by
        intro p₁ _ p₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        rcases Finset.mem_map.1 ht₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_map.1 ht₂ with ⟨_, _, hEq⟩
        rcases Prod.mk.inj hEq with ⟨hp, h2⟩
        exact hne (Prod.ext (Prod.mk.inj hp).1.symm h2.symm)
      rw [hBi, Finset.card_biUnion hDisj]
      have hEach : ∀ p ∈ E₁,
          ((Finset.univ.filter (fun v => cfg.color p.1 v = c₁ ∧ cfg.color v p.2 = c₁)).map
            ⟨fun v => ((p.1, v), p.2), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).2⟩).card =
            cfg.p c₁ c₁ c₁ := by
        intro p hp
        rw [Finset.card_map]
        exact cfg.coherent c₁ c₁ (Finset.mem_filter.1 hp).2
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, hE₁_card]
    -- Way 3: group `T₃` by `(v, w) ∈ E₁`.
    have hWay3 : T₃.card = (Fintype.card V * cfg.valency c₁) * cfg.p c₁ c₂ c₁ := by
      have hBi : T₃ = E₁.biUnion (fun p =>
          (Finset.univ.filter (fun u => cfg.color p.1 u = c₂ ∧ cfg.color u p.2 = c₁)).map
            ⟨fun u => ((u, p.1), p.2), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).1⟩) := by
        ext ⟨⟨u, v⟩, w⟩
        simp only [T₃, E₁, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self,
          true_and, Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨huv, huw, hvw⟩
          have hvu : cfg.color v u = c₂ := by rw [cfg.color_symm u v, huv, ← hc₂_eq_tr]
          exact ⟨(v, w), hvw, u, ⟨hvu, huw⟩, rfl⟩
        · rintro ⟨⟨v', w'⟩, hvw', u', ⟨hvu', huw'⟩, hEq⟩
          rcases Prod.mk.inj hEq with ⟨hp, rfl⟩
          rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          have huv : cfg.color u' v' = c₁ := by rw [cfg.color_symm v' u', hvu', ← hc₁_eq_tr]
          exact ⟨huv, huw', hvw'⟩
      have hDisj : Set.PairwiseDisjoint (E₁ : Set (V × V))
          (fun p => (Finset.univ.filter (fun u => cfg.color p.1 u = c₂ ∧ cfg.color u p.2 = c₁)).map
            ⟨fun u => ((u, p.1), p.2), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).1⟩) := by
        intro p₁ _ p₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        rcases Finset.mem_map.1 ht₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_map.1 ht₂ with ⟨_, _, hEq⟩
        rcases Prod.mk.inj hEq with ⟨hp, h2⟩
        exact hne (Prod.ext (Prod.mk.inj hp).2.symm h2.symm)
      rw [hBi, Finset.card_biUnion hDisj]
      have hEach : ∀ p ∈ E₁,
          ((Finset.univ.filter (fun u => cfg.color p.1 u = c₂ ∧ cfg.color u p.2 = c₁)).map
            ⟨fun u => ((u, p.1), p.2), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).1⟩).card =
            cfg.p c₁ c₂ c₁ := by
        intro p hp
        rw [Finset.card_map]
        exact cfg.coherent c₂ c₁ (Finset.mem_filter.1 hp).2
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, hE₁_card]
    exact ⟨Nat.eq_of_mul_eq_mul_left hE₁_pos (hWay1.symm.trans hWay2),
           Nat.eq_of_mul_eq_mul_left hE₁_pos (hWay3.symm.trans hWay2)⟩
  have hThreeP_le : 3 * cfg.p c₁ c₁ c₁ ≤ s - 2 := by
    rcases cfg.color_surj c₁ with ⟨u, v, huv⟩
    have huv_adj : G.Adj u v := by rw [cfg.nondominantGraph_adj_iff, huv]; exact hc₁J
    rw [← hAdjCNCard huv_adj]
    let S₁₁ := Finset.univ.filter (fun w => cfg.color u w = c₁ ∧ cfg.color w v = c₁)
    let S₁₂ := Finset.univ.filter (fun w => cfg.color u w = c₁ ∧ cfg.color w v = c₂)
    let S₂₁ := Finset.univ.filter (fun w => cfg.color u w = c₂ ∧ cfg.color w v = c₁)
    have hDisj12 : Disjoint S₁₁ S₁₂ := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact hc12_ne ((Finset.mem_filter.1 h1).2.2.symm.trans (Finset.mem_filter.1 h2).2.2)
    have hDisj_21 : Disjoint (S₁₁ ∪ S₁₂) S₂₁ := by
      rw [Finset.disjoint_left]
      intro w h12 h21
      rcases Finset.mem_union.1 h12 with h1 | h2
      · exact hc12_ne ((Finset.mem_filter.1 h1).2.1.symm.trans (Finset.mem_filter.1 h21).2.1)
      · exact hc12_ne ((Finset.mem_filter.1 h2).2.1.symm.trans (Finset.mem_filter.1 h21).2.1)
    have hSubCN : (S₁₁ ∪ S₁₂) ∪ S₂₁ ⊆ G.neighborFinset u ∩ G.neighborFinset v := by
      intro w hw
      have hBoth : cfg.color u w ∈ J ∧ cfg.color w v ∈ J := by
        rcases Finset.mem_union.1 hw with h12 | h21
        · rcases Finset.mem_union.1 h12 with h1 | h2
          · exact ⟨(Finset.mem_filter.1 h1).2.1 ▸ hc₁J, (Finset.mem_filter.1 h1).2.2 ▸ hc₁J⟩
          · exact ⟨(Finset.mem_filter.1 h2).2.1 ▸ hc₁J, (Finset.mem_filter.1 h2).2.2 ▸ hc₂J⟩
        · exact ⟨(Finset.mem_filter.1 h21).2.1 ▸ hc₂J, (Finset.mem_filter.1 h21).2.2 ▸ hc₁J⟩
      have hvw : G.Adj v w := by
        rw [cfg.nondominantGraph_adj_iff, cfg.color_symm w v]
        exact cfg.nondomColors_transpose_mem hDomSymm hBoth.2
      exact Finset.mem_inter.2 ⟨(G.mem_neighborFinset u w).2 hBoth.1, (G.mem_neighborFinset v w).2 hvw⟩
    have hLe := Finset.card_le_card hSubCN
    rw [Finset.card_union_of_disjoint hDisj_21, Finset.card_union_of_disjoint hDisj12,
        cfg.coherent c₁ c₁ huv, cfg.coherent c₁ c₂ huv, cfg.coherent c₂ c₁ huv,
        hTriEq.1, hTriEq.2] at hLe
    omega
  have hSameLe : ∀ {K : Finset V} (hK : K ∈ geom.lines) {u v : V}
      (hu : u ∈ K) (hv : v ∈ K) (hne : u ≠ v),
      3 * (K.filter (fun w => cfg.color w u = cfg.color w v)).card ≤ 2 * K.card := by
    intro K hK u v hu hv hne
    have hHelper : ∀ {a b : V}, a ∈ K → b ∈ K → cfg.color a b = c₁ →
        (K.filter (fun w => cfg.color w a = cfg.color w b)).card ≤ 2 * cfg.p c₁ c₁ c₁ := by
      intro a b ha hb hab
      let A₁ := Finset.univ.filter (fun w => cfg.color a w = c₂ ∧ cfg.color w b = c₁)
      let A₂ := Finset.univ.filter (fun w => cfg.color a w = c₁ ∧ cfg.color w b = c₂)
      have hSub : K.filter (fun w => cfg.color w a = cfg.color w b) ⊆ A₁ ∪ A₂ := by
        intro w hw
        rcases Finset.mem_filter.1 hw with ⟨hwK, hwEq⟩
        have hwa : w ≠ a := by
          intro hEq; subst w
          rw [(cfg.color_diag_iff a a).2 rfl] at hwEq
          exact cfg.diagColor_not_mem_nondomColors domColor (hwEq.symm ▸ hab ▸ hc₁J)
        have hAdj_wa : G.Adj w a := (geom.adj_iff_mem_line hwa).2 ⟨K, hK, hwK, ha⟩
        have hMem : cfg.color w a ∈ J := hAdj_wa
        change cfg.color w a ∈ cfg.nondomColors domColor at hMem
        rw [hJ_eq, Finset.mem_insert, Finset.mem_singleton] at hMem
        rcases hMem with hc1 | hc2
        · refine Finset.mem_union.2 (Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ w, ?_, ?_⟩))
          · rw [cfg.color_symm w a, hc1, ← hc₂_eq_tr]
          · rwa [← hwEq]
        · refine Finset.mem_union.2 (Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ w, ?_, ?_⟩))
          · rw [cfg.color_symm w a, hc2, ← hc₁_eq_tr]
          · rwa [← hwEq]
      calc
        (K.filter (fun w => cfg.color w a = cfg.color w b)).card
            ≤ (A₁ ∪ A₂).card := Finset.card_le_card hSub
        _ ≤ A₁.card + A₂.card := Finset.card_union_le A₁ A₂
        _ = cfg.p c₁ c₂ c₁ + cfg.p c₁ c₁ c₂ := by
          rw [cfg.coherent c₂ c₁ hab, cfg.coherent c₁ c₂ hab]
        _ = 2 * cfg.p c₁ c₁ c₁ := by rw [hTriEq.1, hTriEq.2]; ring
    have hAdj : G.Adj u v := (geom.adj_iff_mem_line hne).2 ⟨K, hK, hu, hv⟩
    have hMem : cfg.color u v ∈ J := hAdj
    change cfg.color u v ∈ cfg.nondomColors domColor at hMem
    rw [hJ_eq, Finset.mem_insert, Finset.mem_singleton] at hMem
    have hBound : (K.filter (fun w => cfg.color w u = cfg.color w v)).card ≤ 2 * cfg.p c₁ c₁ c₁ := by
      rcases hMem with huv1 | huv2
      · exact hHelper hu hv huv1
      · have hvu1 : cfg.color v u = c₁ := by rw [cfg.color_symm u v, huv2, ← hc₁_eq_tr]
        have hEqF : K.filter (fun w => cfg.color w u = cfg.color w v) =
            K.filter (fun w => cfg.color w v = cfg.color w u) := by
          ext w; simp [eq_comm]
        rw [hEqF]
        exact hHelper hv hu hvu1
    rw [hLineCard K hK]
    omega
  -- Substep 4.5: Deterministic greedy pair-splitting on any line `K ∈ geom.lines`.
  let L_log : ℕ := Nat.floor (Real.log (Fintype.card V : ℝ)) + 1
  have hL_pos : 1 ≤ L_log := Nat.succ_le_succ (Nat.zero_le _)
  have hGreedyLine : ∀ {K : Finset V} (hK : K ∈ geom.lines),
      ∃ lpins : List V,
        lpins.length ≤ 2 + 6 * L_log ∧
        (∃ a b : V, a ∈ K ∧ b ∈ K ∧ a ≠ b ∧ a ∈ lpins ∧ b ∈ lpins) ∧
        (∀ u ∈ K, ∀ v ∈ K, u ≠ v → ∃ w ∈ lpins, cfg.color w u ≠ cfg.color w v) := by
    intro K hK
    have hKcard : K.card = s - 1 := hLineCard K hK
    have hK1lt : 1 < K.card := by omega
    rcases Finset.one_lt_card.1 hK1lt with ⟨a₀, ha₀K, b₀, hb₀K, hab₀_ne⟩
    let R₀ := (K ×ˢ K).filter (fun p : V × V => p.1 ≠ p.2)
    have hStep : ∀ R : Finset (V × V), R ⊆ R₀ →
        ∃ w ∈ K, 3 * (R.filter (fun p => cfg.color w p.1 = cfg.color w p.2)).card ≤ 2 * R.card := by
      intro R hRSub
      have hSumLe : ∑ w ∈ K, 3 * (R.filter (fun p => cfg.color w p.1 = cfg.color w p.2)).card ≤
          K.card * (2 * R.card) := by
        have hSwap : ∑ w ∈ K, (R.filter (fun p => cfg.color w p.1 = cfg.color w p.2)).card =
            ∑ p ∈ R, (K.filter (fun w => cfg.color w p.1 = cfg.color w p.2)).card := by
          simp_rw [Finset.card_filter]
          exact Finset.sum_comm
        rw [← Finset.mul_sum, hSwap, Finset.mul_sum]
        calc
          ∑ p ∈ R, 3 * (K.filter (fun w => cfg.color w p.1 = cfg.color w p.2)).card
              ≤ ∑ _p ∈ R, 2 * K.card := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hp0 := hRSub hp
                rcases Finset.mem_filter.1 hp0 with ⟨hpKK, hpNe⟩
                rcases Finset.mem_product.1 hpKK with ⟨hp1, hp2⟩
                exact hSameLe hK hp1 hp2 hpNe
          _ = R.card * (2 * K.card) := by simp
          _ = K.card * (2 * R.card) := by ring
      rcases K.exists_min_image
        (fun w => 3 * (R.filter (fun p => cfg.color w p.1 = cfg.color w p.2)).card) ⟨a₀, ha₀K⟩
        with ⟨wmin, hwminK, hMin⟩
      refine ⟨wmin, hwminK, ?_⟩
      have hLB : K.card * (3 * (R.filter (fun p => cfg.color wmin p.1 = cfg.color wmin p.2)).card) ≤
          ∑ w ∈ K, 3 * (R.filter (fun p => cfg.color w p.1 = cfg.color w p.2)).card := by
        calc
          K.card * (3 * (R.filter (fun p => cfg.color wmin p.1 = cfg.color wmin p.2)).card)
              = ∑ _w ∈ K, 3 * (R.filter (fun p => cfg.color wmin p.1 = cfg.color wmin p.2)).card := by simp
          _ ≤ ∑ w ∈ K, 3 * (R.filter (fun p => cfg.color w p.1 = cfg.color w p.2)).card :=
            Finset.sum_le_sum hMin
      exact Nat.le_of_mul_le_mul_left (hLB.trans hSumLe) (by omega : 0 < K.card)
    have hIter : ∀ t : ℕ, ∃ gpins : List V,
        gpins.length = t ∧
        3 ^ t * (R₀.filter (fun p => ∀ w ∈ gpins, cfg.color w p.1 = cfg.color w p.2)).card ≤
          2 ^ t * R₀.card := by
      intro t
      induction t with
      | zero =>
        refine ⟨[], rfl, ?_⟩
        simp
      | succ m ih =>
        rcases ih with ⟨gpins, hlen, hbound⟩
        let Rm := R₀.filter (fun p => ∀ w ∈ gpins, cfg.color w p.1 = cfg.color w p.2)
        rcases hStep Rm (Finset.filter_subset _ _) with ⟨w, _, hwBound⟩
        refine ⟨w :: gpins, by simp [hlen], ?_⟩
        have hEqFilt : R₀.filter (fun p => ∀ q ∈ w :: gpins, cfg.color q p.1 = cfg.color q p.2) =
            Rm.filter (fun p => cfg.color w p.1 = cfg.color w p.2) := by
          ext p
          simp only [Rm, Finset.mem_filter, List.mem_cons, forall_eq_or_imp]
          tauto
        rw [hEqFilt]
        calc
          3 ^ (m + 1) * (Rm.filter (fun p => cfg.color w p.1 = cfg.color w p.2)).card
              = 3 ^ m * (3 * (Rm.filter (fun p => cfg.color w p.1 = cfg.color w p.2)).card) := by ring
          _ ≤ 3 ^ m * (2 * Rm.card) := Nat.mul_le_mul_left _ hwBound
          _ = 2 * (3 ^ m * Rm.card) := by ring
          _ ≤ 2 * (2 ^ m * R₀.card) := Nat.mul_le_mul_left 2 hbound
          _ = 2 ^ (m + 1) * R₀.card := by ring
    rcases hIter (6 * L_log) with ⟨gpins, hglen, hgbound⟩
    have hEmpty : R₀.filter (fun p => ∀ w ∈ gpins, cfg.color w p.1 = cfg.color w p.2) = ∅ := by
      let Rt := R₀.filter (fun p => ∀ w ∈ gpins, cfg.color w p.1 = cfg.color w p.2)
      have hRt_zero : Rt.card = 0 := by
        have hCardV_ge2 : 2 ≤ Fintype.card V := by
          have := Finset.card_le_univ K; omega
        have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
        have hn2_pos : (0 : ℝ) < ((Fintype.card V : ℝ) ^ 2) := by positivity
        have hR0_le_n2 : (R₀.card : ℝ) ≤ ((Fintype.card V : ℝ) ^ 2) := by
          have hSubU : R₀ ⊆ Finset.univ ×ˢ Finset.univ :=
            (Finset.filter_subset _ _).trans
              (Finset.product_subset_product (Finset.subset_univ K) (Finset.subset_univ K))
          have hNat : R₀.card ≤ (Fintype.card V) ^ 2 := by
            calc
              R₀.card ≤ (Finset.univ ×ˢ (Finset.univ : Finset V)).card := Finset.card_le_card hSubU
              _ = (Fintype.card V) ^ 2 := by simp [sq]
          exact_mod_cast hNat
        have hRealBound : (Rt.card : ℝ) ≤ ((2 : ℝ) / 3) ^ (6 * L_log) * (R₀.card : ℝ) := by
          have hCast : ((3 : ℝ) ^ (6 * L_log)) * (Rt.card : ℝ) ≤
              ((2 : ℝ) ^ (6 * L_log)) * (R₀.card : ℝ) := by exact_mod_cast hgbound
          have h3pos : (0 : ℝ) < (3 : ℝ) ^ (6 * L_log) := by positivity
          rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ h3pos]
          linarith
        have h23_exp : ((2 : ℝ) / 3) ≤ Real.exp (- (1 / 3 : ℝ)) := by
          linarith [Real.add_one_le_exp (- (1 / 3 : ℝ))]
        have hPowExp : ((2 : ℝ) / 3) ^ (6 * L_log) ≤ Real.exp (- (2 * (L_log : ℝ))) := by
          calc
            ((2 : ℝ) / 3) ^ (6 * L_log) ≤ (Real.exp (- (1 / 3 : ℝ))) ^ (6 * L_log) :=
              pow_le_pow_left₀ (by positivity) h23_exp (6 * L_log)
            _ = Real.exp (((6 * L_log : ℕ) : ℝ) * (- (1 / 3 : ℝ))) :=
              (Real.exp_nat_mul (- (1 / 3 : ℝ)) (6 * L_log)).symm
            _ = Real.exp (- (2 * (L_log : ℝ))) := by
              congr 1
              rw [Nat.cast_mul, Nat.cast_ofNat]
              ring
        have hLogLt : Real.log ((Fintype.card V : ℝ) ^ 2) < 2 * (L_log : ℝ) := by
          have h1 : Real.log (Fintype.card V : ℝ) < (L_log : ℝ) := by
            dsimp [L_log]
            rw [Nat.cast_add, Nat.cast_one]
            exact Nat.lt_floor_add_one _
          rw [Real.log_pow, Nat.cast_ofNat]
          linarith
        have hExpLt : Real.exp (- (2 * (L_log : ℝ))) < 1 / ((Fintype.card V : ℝ) ^ 2) := by
          calc
            Real.exp (- (2 * (L_log : ℝ)))
                < Real.exp (- Real.log ((Fintype.card V : ℝ) ^ 2)) :=
                  Real.exp_lt_exp.2 (by linarith)
            _ = (Real.exp (Real.log ((Fintype.card V : ℝ) ^ 2)))⁻¹ := Real.exp_neg _
            _ = 1 / ((Fintype.card V : ℝ) ^ 2) := by rw [Real.exp_log hn2_pos, one_div]
        have hRt_lt1 : (Rt.card : ℝ) < 1 := by
          calc
            (Rt.card : ℝ) ≤ ((2 : ℝ) / 3) ^ (6 * L_log) * (R₀.card : ℝ) := hRealBound
            _ ≤ Real.exp (- (2 * (L_log : ℝ))) * ((Fintype.card V : ℝ) ^ 2) :=
              mul_le_mul hPowExp hR0_le_n2 (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _))
            _ < (1 / ((Fintype.card V : ℝ) ^ 2)) * ((Fintype.card V : ℝ) ^ 2) :=
              mul_lt_mul_of_pos_right hExpLt hn2_pos
            _ = 1 := one_div_mul_cancel (ne_of_gt hn2_pos)
        by_contra hRt_ne0
        have hRt_ge1 : (1 : ℝ) ≤ (Rt.card : ℝ) := by
          exact Nat.one_le_cast.2 (Nat.pos_of_ne_zero hRt_ne0)
        linarith
      exact Finset.card_eq_zero.1 hRt_zero
    refine ⟨a₀ :: b₀ :: gpins, ?_, ?_, ?_⟩
    · simp [hglen]; omega
    · exact ⟨a₀, b₀, ha₀K, hb₀K, hab₀_ne, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · intro u huK v hvK huv_ne
      by_contra hAllEq
      have hAllEq' : ∀ w ∈ a₀ :: b₀ :: gpins, cfg.color w u = cfg.color w v :=
        fun w hw => Classical.not_not.1 (fun hne => hAllEq ⟨w, hw, hne⟩)
      have hInRt : (u, v) ∈ R₀.filter (fun p => ∀ w ∈ gpins, cfg.color w p.1 = cfg.color w p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨huK, hvK⟩, huv_ne⟩,
          fun w hw => hAllEq' w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))⟩
      rw [hEmpty] at hInRt
      exact Finset.notMem_empty _ hInRt
  -- Pick two distinct lines `C₀ ≠ C₁` and combine their greedy pin lists.
  let C₁ := otherLine geom hC₀ hu₀C₀
  rcases otherLine_spec geom hC₀ hu₀C₀ with ⟨hC₁, _, hC₁_ne_C₀, _⟩
  rcases hGreedyLine hC₀ with ⟨pins₀, hlen₀, ⟨a₀, b₀, ha₀C₀, hb₀C₀, hab₀, ha₀M, hb₀M⟩, hDist₀⟩
  rcases hGreedyLine hC₁ with ⟨pins₁, hlen₁, ⟨a₁, b₁, ha₁C₁, hb₁C₁, hab₁, ha₁M, hb₁M⟩, hDist₁⟩
  let pins := pins₀ ++ pins₁
  have hPinsLen : pins.length ≤ 24 * L_log := by
    dsimp [pins]
    rw [List.length_append]
    omega
  refine ⟨pins, hPinsLen, ?_⟩
  let χ := cfgWlColor cfg.toEdgeConfig pins
  have hStCfg : IsConfigStable cfg.toEdgeConfig χ := cfgWlColor_stable cfg.toEdgeConfig pins
  have hStG : @IsGraphStable V ℕ _ _ G (cfg.instDecidableAdjNondominantGraph domColor hDomSymm) χ := by
    have hInstEq : cfg.instDecidableAdjNondominantGraph domColor hDomSymm =
        (fun a b => Classical.propDecidable
          ((cfg.toEdgeConfig.colorUnionGraph J
            (cfg.diagColor_not_mem_nondomColors domColor)
            (fun _ he => cfg.nondomColors_transpose_mem hDomSymm he)).Adj a b)) :=
      Subsingleton.elim _ _
    dsimp only [G, HomogeneousCoherentConfig.nondominantGraph, J]
    rw [hInstEq]
    exact isGraphStable_of_isConfigStable cfg.toEdgeConfig (cfg.nondomColors domColor)
      (cfg.diagColor_not_mem_nondomColors domColor)
      (fun _ he => cfg.nondomColors_transpose_mem hDomSymm he) hStCfg
  have hQuadG : 2 * 2 ^ 2 + 3 ≤ 15 * lam_min / 16 + 2 := by omega
  have hSplitLine : ∀ {K : Finset V} (hK : K ∈ geom.lines)
      {a b : V} (haK : a ∈ K) (hbK : b ∈ K) (hab : a ≠ b)
      (haP : a ∈ pins) (hbP : b ∈ pins)
      (hDist : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ∃ w ∈ pins, cfg.color w u ≠ cfg.color w v),
      IsVisible χ K ∧ ∀ u ∈ K, IsSingleton χ u := by
    intro K hK a b haK hbK hab haP hbP hDist
    have hAdjAB : G.Adj a b := (geom.adj_iff_mem_line hab).2 ⟨K, hK, haK, hbK⟩
    have hKEq : K = geom.lineOfAdj hAdjAB := geom.lineOfAdj_unique hAdjAB hK haK hbK
    have hVisK : IsVisible χ K := by
      rw [hKEq]
      exact geom.isVisible_lineOfAdj_of_isSingleton (by decide : 1 ≤ 2) hQuadG hStG
        (cfgWlColor_isSingleton_of_mem cfg.toEdgeConfig haP)
        (cfgWlColor_isSingleton_of_mem cfg.toEdgeConfig hbP) hAdjAB
    refine ⟨hVisK, fun u huK v huv_col => ?_⟩
    have hvK : v ∈ K := (hVisK u v huv_col.symm).1 huK
    by_contra huv_ne
    rcases hDist u huK v hvK (Ne.symm huv_ne) with ⟨w, hwP, hwColNe⟩
    have huw_ne_vw : cfg.color u w ≠ cfg.color v w := by
      intro hEq
      apply hwColNe
      rw [cfg.color_symm u w, cfg.color_symm v w, hEq]
    have hVisW : IsVisible χ ({w} : Finset V) :=
      isVisible_singleton_of_isSingleton (cfgWlColor_isSingleton_of_mem cfg.toEdgeConfig hwP)
    have hEqCnt := hStCfg u v huv_col.symm (cfg.color u w) ({w} : Finset V) hVisW
    have hL1 : (({w} : Finset V).filter (fun q => cfg.color u q = cfg.color u w)).card = 1 := by
      have : ({w} : Finset V).filter (fun q => cfg.color u q = cfg.color u w) = {w} := by simp
      rw [this, Finset.card_singleton]
    have hR0 : (({w} : Finset V).filter (fun q => cfg.color v q = cfg.color u w)).card = 0 := by
      have : ({w} : Finset V).filter (fun q => cfg.color v q = cfg.color u w) = ∅ := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl
        exact huw_ne_vw.symm
      rw [this, Finset.card_empty]
    omega
  have hC₀_vis_sing := hSplitLine hC₀ ha₀C₀ hb₀C₀ hab₀
    (List.mem_append_left _ ha₀M) (List.mem_append_left _ hb₀M)
    (fun u hu v hv hne => by
      rcases hDist₀ u hu v hv hne with ⟨w, hw, hneC⟩
      exact ⟨w, List.mem_append_left _ hw, hneC⟩)
  have hC₁_vis_sing := hSplitLine hC₁ ha₁C₁ hb₁C₁ hab₁
    (List.mem_append_right _ ha₁M) (List.mem_append_right _ hb₁M)
    (fun u hu v hv hne => by
      rcases hDist₁ u hu v hv hne with ⟨w, hw, hneC⟩
      exact ⟨w, List.mem_append_right _ hw, hneC⟩)
  have hAllLinesVis : ∀ K ∈ geom.lines, IsVisible χ K := by
    intro K hK
    by_cases hKC₀ : K = C₀
    · exact hKC₀ ▸ hC₀_vis_sing.1
    · by_cases hKC₁ : K = C₁
      · exact hKC₁ ▸ hC₁_vis_sing.1
      · rcases hAllInter K hK C₀ hC₀ hKC₀ with ⟨x₀, hx₀In⟩
        rcases Finset.mem_inter.1 hx₀In with ⟨hx₀K, hx₀C₀⟩
        rcases hAllInter K hK C₁ hC₁ hKC₁ with ⟨x₁, hx₁In⟩
        rcases Finset.mem_inter.1 hx₁In with ⟨hx₁K, hx₁C₁⟩
        have hx01_ne : x₀ ≠ x₁ := by
          intro hEq; subst x₁
          have hSub3 : ({C₀, C₁, K} : Finset (Finset V)) ⊆ geom.linesThrough x₀ := by
            intro M hM
            simp only [Finset.mem_insert, Finset.mem_singleton] at hM
            rcases hM with rfl | rfl | rfl
            · exact (geom.mem_linesThrough_iff).2 ⟨hC₀, hx₀C₀⟩
            · exact (geom.mem_linesThrough_iff).2 ⟨hC₁, hx₁C₁⟩
            · exact (geom.mem_linesThrough_iff).2 ⟨hK, hx₀K⟩
          have hC₀_ne_C₁ : C₀ ≠ C₁ := fun h => hC₁_ne_C₀ h.symm
          have h3 := Finset.card_le_card hSub3
          rw [geom.card_linesThrough x₀,
              Finset.card_insert_of_notMem (by simp [hC₀_ne_C₁, Ne.symm hKC₀]),
              Finset.card_pair (Ne.symm hKC₁)] at h3
          omega
        have hAdj01 : G.Adj x₀ x₁ := (geom.adj_iff_mem_line hx01_ne).2 ⟨K, hK, hx₀K, hx₁K⟩
        have hKEq : K = geom.lineOfAdj hAdj01 := geom.lineOfAdj_unique hAdj01 hK hx₀K hx₁K
        rw [hKEq]
        exact geom.isVisible_lineOfAdj_of_isSingleton (by decide : 1 ≤ 2) hQuadG hStG
          (hC₀_vis_sing.2 x₀ hx₀C₀) (hC₁_vis_sing.2 x₁ hx₁C₁) hAdj01
  intro u v huv_col
  by_contra huv_ne
  have hSubLT : geom.linesThrough u ⊆ geom.linesThrough v := by
    intro K hKu
    rcases (geom.mem_linesThrough_iff).1 hKu with ⟨hKL, huK⟩
    exact (geom.mem_linesThrough_iff).2 ⟨hKL, ((hAllLinesVis K hKL) u v huv_col).1 huK⟩
  have hInterEq : geom.linesThrough u ∩ geom.linesThrough v = geom.linesThrough u :=
    Finset.inter_eq_left.2 hSubLT
  have hle := geom.card_linesThrough_inter_le_one huv_ne
  rw [hInterEq, geom.card_linesThrough u] at hle
  omega

end MTwoRankFourSplitting

/-! ## Main High-`λ` Splitting and Automorphism Dichotomy Theorems -/

/-- Unified High-`λ` Primitive Coherent Configuration Splitting Dichotomy (with `domColor` allowed
to be any symmetric non-diagonal color): every primitive coherent configuration `cfg` of arbitrary
rank `|C| ≥ 3` satisfying `32 ≤ lam_min`, `64 * ρ * μ ≤ lam_min ^ 2`, and `8 * ρ ^ 3 ≤ lam_min ^ 4`
either is a rank-3 `T(s)` or `L_2(s)` line-graph exception (`|C| = 3` and
`IsTriangularOrSquareLattice`), or splits completely into discrete singletons under 1-dimensional
naive vertex refinement `cfgWlColor` after individualizing at most
`pccHighLambdaPinBound |V| lam_min = O((1 + |V| / lam_min^2)^4 log |V|)` vertices. When
`lam_min = Ω(√|V|)` and `m ≥ 3`, this improves the `O(|V|^{1/4} (log |V|)^{1/2})` individualization
bound of Sun & Wilmes (`arXiv:1510.02195`, Theorem 2.4, Lemma 3.4(b), and Section 9) to `O(log |V|)`
while unifying it with finite proofs of the `m = 2` classification (`arXiv:1510.02195`,
Theorem 2.5 and Lemma 3.5). -/
theorem pcc_high_lambda_dichotomy
    {V C : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype C] [LinearOrder C]
    (cfg : PrimitiveCoherentConfig V C) (domColor : C)
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    {lam_min : ℕ}
    (hLamMin : 32 ≤ lam_min)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (hLocal : 64 * cfg.nondomDeg domColor * cfg.domMu domColor ≤ lam_min ^ 2)
    (hDeg : 8 * (cfg.nondomDeg domColor) ^ 3 ≤ lam_min ^ 4) :
    (Fintype.card C = 3 ∧
      IsTriangularOrSquareLattice (cfg.nondominantGraph domColor hDomSymm)) ∨
    ∃ pins : List V,
      pins.length ≤ pccHighLambdaPinBound (Fintype.card V) lam_min ∧
      IsDiscrete (cfgWlColor cfg.toEdgeConfig pins) := by
  classical
  rcases pcc_emergent_pointRegularCliqueGeometry cfg domColor hDomNe hDomSymm hLamMin
      hLamLB hLocal hDeg with ⟨m, geom, _, hm_ge2, hQuad, hm2_fibers⟩
  by_cases hm3 : 3 ≤ m
  · refine Or.inr ?_
    rcases pointRegularCliqueGeometry_exists_discrete_pins
        (cfg.nondominantGraph domColor hDomSymm) geom hm3 hQuad with ⟨pins, hlen, hDiscG⟩
    refine ⟨pins, hlen.trans (Nat.le_max_left _ _), ?_⟩
    have hRef := cfgWlColor_refines_wlColor_colorUnionGraph cfg.toEdgeConfig
      (cfg.nondomColors domColor) (cfg.diagColor_not_mem_nondomColors domColor)
      (fun _ he => cfg.nondomColors_transpose_mem hDomSymm he) pins
    intro u v hEq
    apply hDiscG
    have hInstEq : cfg.instDecidableAdjNondominantGraph domColor hDomSymm =
        (fun a b => Classical.propDecidable
          ((cfg.toEdgeConfig.colorUnionGraph (cfg.nondomColors domColor)
            (cfg.diagColor_not_mem_nondomColors domColor)
            (fun _ he => cfg.nondomColors_transpose_mem hDomSymm he)).Adj a b)) :=
      Subsingleton.elim _ _
    dsimp only [HomogeneousCoherentConfig.nondominantGraph]
    rw [hInstEq]
    exact hRef u v hEq
  · have hm2 : m = 2 := by omega
    subst hm2
    have hFibers := hm2_fibers rfl
    let J := cfg.nondomColors domColor
    have hJpos : 1 ≤ J.card := Finset.one_le_card.2 (cfg.nondomColors_nonempty domColor)
    have hJsq : J.card * J.card ≤ 4 := by
      calc
        J.card * J.card = ∑ _i ∈ J, ∑ _j ∈ J, 1 := by simp [J]
        _ ≤ ∑ i ∈ J, ∑ j ∈ J, cfg.p domColor i j :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
            one_le_p_domColor_of_m_two cfg hDomSymm hLamMin hLamLB geom hFibers hi hj
        _ = cfg.domMu domColor := rfl
        _ ≤ 4 := domMu_le_four_of_m_two cfg hDomNe hDomSymm geom
    have hJle2 : J.card ≤ 2 := by nlinarith
    by_cases hJ1 : J.card = 1
    · exact Or.inl (rank_three_m_two_isTriangularOrSquareLattice cfg hDomNe hDomSymm
        hLamMin hLamLB geom hJ1)
    · have hJ2 : J.card = 2 := by omega
      refine Or.inr ?_
      rcases rank_four_m_two_exists_discrete_pins cfg hDomNe hDomSymm hLamMin hLamLB
          geom hFibers hJ2 with ⟨pins, hlen, hDisc⟩
      exact ⟨pins, hlen.trans (Nat.le_max_right _ _), hDisc⟩

/-- Direct automorphism-bound corollary of `pcc_high_lambda_dichotomy`: either `cfg` is a rank-3
`T(s)` or `L_2(s)` exception, or `|ConfigAut(cfg)| ≤ |V|^(pccHighLambdaPinBound |V| lam_min)`
(which is quasipolynomial `|V|^{O(log |V|)}` when `lam_min = Ω(√|V|)`). -/
theorem pcc_high_lambda_card_aut_dichotomy
    {V C : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype C] [LinearOrder C]
    (cfg : PrimitiveCoherentConfig V C) (domColor : C)
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    {lam_min : ℕ}
    (hLamMin : 32 ≤ lam_min)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (hLocal : 64 * cfg.nondomDeg domColor * cfg.domMu domColor ≤ lam_min ^ 2)
    (hDeg : 8 * (cfg.nondomDeg domColor) ^ 3 ≤ lam_min ^ 4) :
    (Fintype.card C = 3 ∧
      IsTriangularOrSquareLattice (cfg.nondominantGraph domColor hDomSymm)) ∨
    Nat.card (ConfigAut cfg.toEdgeConfig) ≤
      (Fintype.card V) ^ pccHighLambdaPinBound (Fintype.card V) lam_min := by
  rcases pcc_high_lambda_dichotomy cfg domColor hDomNe hDomSymm hLamMin hLamLB hLocal hDeg with
    hExc | ⟨pins, hlen, hDisc⟩
  · exact Or.inl hExc
  · refine Or.inr ?_
    calc
      Nat.card (ConfigAut cfg.toEdgeConfig) ≤ (Fintype.card V) ^ pins.length :=
        card_configAut_le_pow_of_isDiscrete cfg.toEdgeConfig hDisc
      _ ≤ (Fintype.card V) ^ pccHighLambdaPinBound (Fintype.card V) lam_min :=
        Nat.pow_le_pow_right Fintype.card_pos hlen


/-- `μ`-free high-`λ` splitting dichotomy (covering the asymptotic parameter regime
`ρ = o(|V|^{2/3})` and `λ_i = Ω(√|V|)` of Sun & Wilmes, `arXiv:1510.02195`, Theorem 2.4,
Theorem 2.5, Lemma 3.4(b), and Lemma 3.5): combining our finite sharpening `dom_valency_mul_mu_le`
(`n_1 * μ ≤ ρ * (ρ - 1)`, sharpening Lemma 5.15 / Proposition 7.8 of `arXiv:1510.02195`) with
`64 * ρ ^ 3 ≤ (|V| - 1 - ρ) * lam_min ^ 2` discharges `64 * ρ * μ ≤ lam_min ^ 2`, yielding either
the rank-3 `T(s)` / `L_2(s)` exception or discrete `cfgWlColor` splitting within
`pccHighLambdaPinBound |V| lam_min` pins. -/
theorem pcc_high_lambda_dichotomy_of_nondomDeg
    {V C : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype C] [LinearOrder C]
    (cfg : PrimitiveCoherentConfig V C) (domColor : C)
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    {lam_min : ℕ}
    (hLamMin : 32 ≤ lam_min)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (hSubDom : 64 * (cfg.nondomDeg domColor) ^ 3 ≤
      (Fintype.card V - 1 - cfg.nondomDeg domColor) * lam_min ^ 2)
    (hDeg : 8 * (cfg.nondomDeg domColor) ^ 3 ≤ lam_min ^ 4) :
    (Fintype.card C = 3 ∧
      IsTriangularOrSquareLattice (cfg.nondominantGraph domColor hDomSymm)) ∨
    ∃ pins : List V,
      pins.length ≤ pccHighLambdaPinBound (Fintype.card V) lam_min ∧
      IsDiscrete (cfgWlColor cfg.toEdgeConfig pins) := by
  have hCard := cfg.card_V_eq_one_add_dom_add_nondom hDomNe
  have hDomVal : Fintype.card V - 1 - cfg.nondomDeg domColor = cfg.valency domColor := by omega
  have hProp44 := cfg.dom_valency_mul_mu_le hDomNe hDomSymm
  have hSq : cfg.nondomDeg domColor * (cfg.nondomDeg domColor - 1) ≤
      (cfg.nondomDeg domColor) ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hMul : cfg.valency domColor * (64 * cfg.nondomDeg domColor * cfg.domMu domColor) ≤
      cfg.valency domColor * lam_min ^ 2 := by
    calc
      cfg.valency domColor * (64 * cfg.nondomDeg domColor * cfg.domMu domColor)
        = 64 * cfg.nondomDeg domColor * (cfg.valency domColor * cfg.domMu domColor) := by ring
      _ ≤ 64 * cfg.nondomDeg domColor * (cfg.nondomDeg domColor) ^ 2 :=
        Nat.mul_le_mul_left _ (hProp44.trans hSq)
      _ = 64 * (cfg.nondomDeg domColor) ^ 3 := by ring
      _ ≤ (Fintype.card V - 1 - cfg.nondomDeg domColor) * lam_min ^ 2 := hSubDom
      _ = cfg.valency domColor * lam_min ^ 2 := by rw [hDomVal]
  have hLocal : 64 * cfg.nondomDeg domColor * cfg.domMu domColor ≤ lam_min ^ 2 :=
    Nat.le_of_mul_le_mul_left hMul (cfg.valency_pos domColor)
  exact pcc_high_lambda_dichotomy cfg domColor hDomNe hDomSymm hLamMin hLamLB hLocal hDeg

/-! ## Explicit Rank-4 Primitive Coherent Configuration Satisfiability Witness Family -/

/-- Vertex carrier `(ℤ / (2k + 1)ℤ)²` for the rank-4 Rook–Bishop coherent configuration family. -/
abbrev RookBishopVertex (k : ℕ) : Type :=
  ZMod (2 * k + 1) × ZMod (2 * k + 1)

/-- Pair coloring on `(ℤ / (2k + 1)ℤ)²` with `4` colors:
`0` (diagonal), `1` (horizontal/vertical Rook lines), `2` (diagonal/anti-diagonal Bishop lines),
and `3` (non-Queen complement). -/
def rookBishopColor {k : ℕ} (u v : RookBishopVertex k) : Fin 4 :=
  if u = v then 0
  else if u.1 = v.1 ∨ u.2 = v.2 then 1
  else if u.1 + u.2 = v.1 + v.2 ∨ u.1 - u.2 = v.1 - v.2 then 2
  else 3

private def rbSwapColor : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 3

/-- Explicit intersection numbers `p^c_{i, j}` of the rank-4 Rook–Bishop configuration on
`(ℤ / (2k + 1)ℤ)²` for `k ≥ 2`. -/
def rookBishopP (k : ℕ) (c i j : Fin 4) : ℕ :=
  match c.1, i.1, j.1 with
  | 0, 0, 0 => 1
  | 0, 1, 1 => 4 * k
  | 0, 2, 2 => 4 * k
  | 0, 3, 3 => 4 * k * (k - 1)
  | 1, 0, 1 => 1
  | 1, 1, 0 => 1
  | 1, 1, 1 => 2 * k - 1
  | 1, 1, 2 => 2
  | 1, 2, 1 => 2
  | 1, 2, 2 => 2
  | 1, 1, 3 => 2 * k - 2
  | 1, 3, 1 => 2 * k - 2
  | 1, 2, 3 => 4 * k - 4
  | 1, 3, 2 => 4 * k - 4
  | 1, 3, 3 => (2 * k - 2) * (2 * k - 3)
  | 2, 0, 2 => 1
  | 2, 2, 0 => 1
  | 2, 2, 2 => 2 * k - 1
  | 2, 2, 1 => 2
  | 2, 1, 2 => 2
  | 2, 1, 1 => 2
  | 2, 2, 3 => 2 * k - 2
  | 2, 3, 2 => 2 * k - 2
  | 2, 1, 3 => 4 * k - 4
  | 2, 3, 1 => 4 * k - 4
  | 2, 3, 3 => (2 * k - 2) * (2 * k - 3)
  | 3, 0, 3 => 1
  | 3, 3, 0 => 1
  | 3, 1, 1 => 2
  | 3, 1, 2 => 4
  | 3, 2, 1 => 4
  | 3, 2, 2 => 2
  | 3, 1, 3 => 4 * k - 6
  | 3, 3, 1 => 4 * k - 6
  | 3, 2, 3 => 4 * k - 6
  | 3, 3, 2 => 4 * k - 6
  | 3, 3, 3 => 4 * k * (k - 1) - (8 * k - 11)
  | _, _, _ => 0

private lemma rb_inv_two (k : ℕ) :
    ((k : ZMod (2 * k + 1)) + 1) * (2 : ZMod (2 * k + 1)) = 1 := by
  have h0 : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) = 0 := ZMod.natCast_self (2 * k + 1)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h0
  linear_combination h0

private lemma rb_two_mul_eq_zero {k : ℕ} {x : ZMod (2 * k + 1)} (h : 2 * x = 0) : x = 0 := by
  calc
    x = 1 * x := (one_mul x).symm
    _ = (((k : ZMod (2 * k + 1)) + 1) * 2) * x := by rw [rb_inv_two k]
    _ = ((k : ZMod (2 * k + 1)) + 1) * (2 * x) := by ring
    _ = 0 := by rw [h, mul_zero]

private lemma rb_rook_bishop_disj {k : ℕ} {u v : RookBishopVertex k} (huv : u ≠ v)
    (hR : u.1 = v.1 ∨ u.2 = v.2) :
    ¬ (u.1 + u.2 = v.1 + v.2 ∨ u.1 - u.2 = v.1 - v.2) := by
  rcases hR with hx | hy <;> rintro (hs | hd)
  · exact huv (Prod.ext hx (by linear_combination hs - hx))
  · exact huv (Prod.ext hx (by linear_combination hx - hd))
  · exact huv (Prod.ext (by linear_combination hs - hy) hy)
  · exact huv (Prod.ext (by linear_combination hd + hy) hy)

private lemma rookBishopColor_eq_zero_iff {k : ℕ} {u v : RookBishopVertex k} :
    rookBishopColor u v = 0 ↔ u = v := by
  unfold rookBishopColor
  by_cases huv : u = v
  · simp [huv]
  · split_ifs <;> simp [huv]

private lemma rookBishopColor_eq_one_iff {k : ℕ} {u v : RookBishopVertex k} :
    rookBishopColor u v = 1 ↔ u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2) := by
  unfold rookBishopColor
  by_cases huv : u = v
  · simp [huv]
  · by_cases hR : u.1 = v.1 ∨ u.2 = v.2
    · simp [huv, hR]
    · split_ifs <;> simp [huv, hR]

private lemma rookBishopColor_eq_two_iff {k : ℕ} {u v : RookBishopVertex k} :
    rookBishopColor u v = 2 ↔
      u ≠ v ∧ (u.1 + u.2 = v.1 + v.2 ∨ u.1 - u.2 = v.1 - v.2) := by
  unfold rookBishopColor
  by_cases huv : u = v
  · simp [huv]
  · by_cases hR : u.1 = v.1 ∨ u.2 = v.2
    · have hnB := rb_rook_bishop_disj huv hR
      simp [huv, hR, hnB]
    · by_cases hB : u.1 + u.2 = v.1 + v.2 ∨ u.1 - u.2 = v.1 - v.2 <;>
        simp [huv, hR, hB]

private lemma rookBishopColor_eq_three_iff {k : ℕ} {u v : RookBishopVertex k} :
    rookBishopColor u v = 3 ↔
      u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ u.1 + u.2 ≠ v.1 + v.2 ∧ u.1 - u.2 ≠ v.1 - v.2 := by
  unfold rookBishopColor
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hR : u.1 = v.1 ∨ u.2 = v.2
    · simp only [huv, ↓reduceIte, hR]
      tauto
    · by_cases hB : u.1 + u.2 = v.1 + v.2 ∨ u.1 - u.2 = v.1 - v.2
      · simp only [huv, ↓reduceIte, hR, hB]
        tauto
      · simp only [huv, ↓reduceIte, hR, hB]
        tauto

private def rbRotEquiv (k : ℕ) : RookBishopVertex k ≃ RookBishopVertex k where
  toFun p := (p.1 + p.2, p.1 - p.2)
  invFun p := (((k : ZMod (2 * k + 1)) + 1) * (p.1 + p.2),
    ((k : ZMod (2 * k + 1)) + 1) * (p.1 - p.2))
  left_inv p := by
    rcases p with ⟨x, y⟩
    ext <;> dsimp
    · calc
        ((k : ZMod (2 * k + 1)) + 1) * ((x + y) + (x - y))
          = (((k : ZMod (2 * k + 1)) + 1) * 2) * x := by ring
        _ = x := by rw [rb_inv_two k, one_mul]
    · calc
        ((k : ZMod (2 * k + 1)) + 1) * ((x + y) - (x - y))
          = (((k : ZMod (2 * k + 1)) + 1) * 2) * y := by ring
        _ = y := by rw [rb_inv_two k, one_mul]
  right_inv p := by
    rcases p with ⟨s, d⟩
    ext <;> dsimp
    · calc
        ((k : ZMod (2 * k + 1)) + 1) * (s + d) + ((k : ZMod (2 * k + 1)) + 1) * (s - d)
          = (((k : ZMod (2 * k + 1)) + 1) * 2) * s := by ring
        _ = s := by rw [rb_inv_two k, one_mul]
    · calc
        ((k : ZMod (2 * k + 1)) + 1) * (s + d) - ((k : ZMod (2 * k + 1)) + 1) * (s - d)
          = (((k : ZMod (2 * k + 1)) + 1) * 2) * d := by ring
        _ = d := by rw [rb_inv_two k, one_mul]

private lemma rookBishopColor_symm {k : ℕ} (u v : RookBishopVertex k) :
    rookBishopColor v u = rookBishopColor u v := by
  unfold rookBishopColor
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := Ne.symm huv
    have h1 : (v.1 = u.1 ∨ v.2 = u.2) ↔ (u.1 = v.1 ∨ u.2 = v.2) := by simp [eq_comm]
    have h2 : (v.1 + v.2 = u.1 + u.2 ∨ v.1 - v.2 = u.1 - u.2) ↔
        (u.1 + u.2 = v.1 + v.2 ∨ u.1 - u.2 = v.1 - v.2) := by simp [eq_comm]
    simp only [huv, hvu, h1, h2]

private lemma rookBishopColor_sub_right {k : ℕ} (u v d : RookBishopVertex k) :
    rookBishopColor (u - d) (v - d) = rookBishopColor u v := by
  unfold rookBishopColor
  have h0 : u - d = v - d ↔ u = v := sub_left_inj
  have h1 : ((u - d).1 = (v - d).1 ∨ (u - d).2 = (v - d).2) ↔ (u.1 = v.1 ∨ u.2 = v.2) := by
    simp only [Prod.fst_sub, Prod.snd_sub, sub_left_inj]
  have h2 : ((u - d).1 + (u - d).2 = (v - d).1 + (v - d).2 ∨
      (u - d).1 - (u - d).2 = (v - d).1 - (v - d).2) ↔
      (u.1 + u.2 = v.1 + v.2 ∨ u.1 - u.2 = v.1 - v.2) := by
    simp only [Prod.fst_sub, Prod.snd_sub]
    constructor <;> rintro (h | h)
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)
  simp only [h0, h1, h2]

private lemma rookBishopColor_swap {k : ℕ} (u v : RookBishopVertex k) :
    rookBishopColor u.swap v.swap = rookBishopColor u v := by
  unfold rookBishopColor
  have h0 : u.swap = v.swap ↔ u = v := (Equiv.prodComm _ _).injective.eq_iff
  have h1 : (u.swap.1 = v.swap.1 ∨ u.swap.2 = v.swap.2) ↔ (u.1 = v.1 ∨ u.2 = v.2) := or_comm
  have h2 : (u.swap.1 + u.swap.2 = v.swap.1 + v.swap.2 ∨
      u.swap.1 - u.swap.2 = v.swap.1 - v.swap.2) ↔
      (u.1 + u.2 = v.1 + v.2 ∨ u.1 - u.2 = v.1 - v.2) := by
    dsimp only [Prod.swap]
    constructor <;> rintro (h | h)
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination -h)
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination -h)
  simp only [h0, h1, h2]

private lemma rookBishopColor_rot {k : ℕ} (u v : RookBishopVertex k) :
    rookBishopColor (rbRotEquiv k u) (rbRotEquiv k v) = rbSwapColor (rookBishopColor u v) := by
  have h0 : rbRotEquiv k u = rbRotEquiv k v ↔ u = v := (rbRotEquiv k).injective.eq_iff
  have h1 : ((rbRotEquiv k u).1 = (rbRotEquiv k v).1 ∨
      (rbRotEquiv k u).2 = (rbRotEquiv k v).2) ↔
      (u.1 + u.2 = v.1 + v.2 ∨ u.1 - u.2 = v.1 - v.2) := Iff.rfl
  have h2 : ((rbRotEquiv k u).1 + (rbRotEquiv k u).2 = (rbRotEquiv k v).1 + (rbRotEquiv k v).2 ∨
      (rbRotEquiv k u).1 - (rbRotEquiv k u).2 = (rbRotEquiv k v).1 - (rbRotEquiv k v).2) ↔
      (u.1 = v.1 ∨ u.2 = v.2) := by
    dsimp [rbRotEquiv]
    constructor
    · rintro (h | h)
      · left
        have : 2 * (u.1 - v.1) = 0 := by linear_combination h
        exact sub_eq_zero.1 (rb_two_mul_eq_zero this)
      · right
        have : 2 * (u.2 - v.2) = 0 := by linear_combination h
        exact sub_eq_zero.1 (rb_two_mul_eq_zero this)
    · rintro (h | h)
      · exact Or.inl (by linear_combination 2 * h)
      · exact Or.inr (by linear_combination 2 * h)
  unfold rookBishopColor
  by_cases huv : u = v
  · simp [huv, rbSwapColor]
  · have hrotNe : rbRotEquiv k u ≠ rbRotEquiv k v := mt h0.1 huv
    by_cases hR : u.1 = v.1 ∨ u.2 = v.2
    · have hnB := rb_rook_bishop_disj huv hR
      simp [huv, hrotNe, h1, h2, hR, hnB, rbSwapColor]
    · by_cases hB : u.1 + u.2 = v.1 + v.2 ∨ u.1 - u.2 = v.1 - v.2
      · simp [huv, hrotNe, h1, hR, hB, rbSwapColor]
      · simp [huv, hrotNe, h1, h2, hR, hB, rbSwapColor]

private def rbCount {k : ℕ} (u v : RookBishopVertex k) (i j : Fin 4) : ℕ :=
  (Finset.univ.filter (fun w => rookBishopColor u w = i ∧ rookBishopColor w v = j)).card

private lemma rbCount_sub {k : ℕ} (u v : RookBishopVertex k) (i j : Fin 4) :
    rbCount u v i j = rbCount 0 (v - u) i j := by
  unfold rbCount
  refine Finset.card_bij (fun w _ => w - u) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    have h1 := rookBishopColor_sub_right u w u
    rw [sub_self] at h1
    have h2 := rookBishopColor_sub_right w v u
    exact ⟨Finset.mem_univ _, h1.trans hw.2.1, h2.trans hw.2.2⟩
  · intro w₁ _ w₂ _ hEq
    exact sub_left_inj.1 hEq
  · intro z hz
    refine ⟨z + u, ?_, add_sub_cancel_right z u⟩
    rw [Finset.mem_filter] at hz ⊢
    have h1 := rookBishopColor_sub_right u (z + u) u
    rw [sub_self, add_sub_cancel_right] at h1
    have h2 := rookBishopColor_sub_right (z + u) v u
    rw [add_sub_cancel_right] at h2
    exact ⟨Finset.mem_univ _, h1.symm.trans hz.2.1, h2.symm.trans hz.2.2⟩

private lemma rbCount_zero_comm {k : ℕ} (v : RookBishopVertex k) (i j : Fin 4) :
    rbCount 0 v j i = rbCount 0 v i j := by
  have hSubSymm : ∀ x : RookBishopVertex k,
      rookBishopColor 0 (v - x) = rookBishopColor x v ∧
      rookBishopColor (v - x) v = rookBishopColor 0 x := by
    intro x
    refine ⟨?_, ?_⟩
    · have h := rookBishopColor_sub_right x v x
      rwa [sub_self] at h
    · rw [rookBishopColor_symm v (v - x)]
      have h := rookBishopColor_sub_right v (v - x) (v - x)
      rw [sub_sub_cancel, sub_self, rookBishopColor_symm 0 x] at h
      exact h.symm
  unfold rbCount
  refine Finset.card_bij (fun w _ => v - w) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨Finset.mem_univ _, (hSubSymm w).1.trans hw.2.2, (hSubSymm w).2.trans hw.2.1⟩
  · intro w₁ _ w₂ _ hEq
    exact sub_right_inj.1 hEq
  · intro z hz
    refine ⟨v - z, ?_, sub_sub_cancel v z⟩
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ _, (hSubSymm z).1.trans hz.2.2, (hSubSymm z).2.trans hz.2.1⟩

private lemma rbCount_zero_swap {k : ℕ} (v : RookBishopVertex k) (i j : Fin 4) :
    rbCount 0 v.swap i j = rbCount 0 v i j := by
  have h0 : (0 : RookBishopVertex k).swap = 0 := rfl
  unfold rbCount
  refine Finset.card_bij (fun w _ => w.swap) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    have h1 := rookBishopColor_swap (0 : RookBishopVertex k) w.swap
    rw [h0, Prod.swap_swap] at h1
    have h2 := rookBishopColor_swap w.swap v
    rw [Prod.swap_swap] at h2
    exact ⟨Finset.mem_univ _, h1.symm.trans hw.2.1, h2.symm.trans hw.2.2⟩
  · intro w₁ _ w₂ _ hEq
    exact (Equiv.prodComm _ _).injective hEq
  · intro z hz
    refine ⟨z.swap, ?_, Prod.swap_swap z⟩
    rw [Finset.mem_filter] at hz ⊢
    have h1 := rookBishopColor_swap (0 : RookBishopVertex k) z
    rw [h0] at h1
    have h2 := rookBishopColor_swap z v
    exact ⟨Finset.mem_univ _, h1.trans hz.2.1, h2.trans hz.2.2⟩

private lemma rbCount_zero_rot {k : ℕ} (v : RookBishopVertex k) (i j : Fin 4) :
    rbCount 0 (rbRotEquiv k v) (rbSwapColor i) (rbSwapColor j) = rbCount 0 v i j := by
  have hSwapInj : Function.Injective rbSwapColor := by
    intro a b h
    fin_cases a <;> fin_cases b <;> cases h <;> rfl
  have hRot0 : rbRotEquiv k 0 = 0 := by ext <;> simp [rbRotEquiv]
  unfold rbCount
  refine Finset.card_bij (fun w _ => (rbRotEquiv k).symm w) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    have h1 := rookBishopColor_rot (0 : RookBishopVertex k) ((rbRotEquiv k).symm w)
    rw [hRot0, Equiv.apply_symm_apply] at h1
    have h2 := rookBishopColor_rot ((rbRotEquiv k).symm w) v
    rw [Equiv.apply_symm_apply] at h2
    exact ⟨Finset.mem_univ _, hSwapInj (h1.symm.trans hw.2.1), hSwapInj (h2.symm.trans hw.2.2)⟩
  · intro w₁ _ w₂ _ hEq
    exact (rbRotEquiv k).symm.injective hEq
  · intro z hz
    refine ⟨rbRotEquiv k z, ?_, (rbRotEquiv k).symm_apply_apply z⟩
    rw [Finset.mem_filter] at hz ⊢
    have h1 := rookBishopColor_rot (0 : RookBishopVertex k) z
    rw [hRot0] at h1
    have h2 := rookBishopColor_rot z v
    exact ⟨Finset.mem_univ _, h1.trans (congrArg rbSwapColor hz.2.1),
      h2.trans (congrArg rbSwapColor hz.2.2)⟩

private lemma rbCount_sum_right {k : ℕ} (v : RookBishopVertex k) (i : Fin 4) :
    rbCount 0 v i 0 + rbCount 0 v i 1 + rbCount 0 v i 2 + rbCount 0 v i 3 =
      (Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = i)).card := by
  have hEq : Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = i) =
      (Finset.univ : Finset (Fin 4)).biUnion (fun j =>
        Finset.univ.filter (fun w => rookBishopColor 0 w = i ∧ rookBishopColor w v = j)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, exists_eq_right']
  have hDisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))
      (fun j => Finset.univ.filter
        (fun w : RookBishopVertex k => rookBishopColor 0 w = i ∧ rookBishopColor w v = j)) := by
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rw [Finset.mem_filter] at hw₁ hw₂
    exact hne (hw₁.2.2.symm.trans hw₂.2.2)
  rw [hEq, Finset.card_biUnion hDisj, Fin.sum_univ_four]
  rfl

private lemma rbFiber0_card {k : ℕ} (hk : 1 ≤ k) (i : Fin 4) :
    (Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = i)).card =
      rookBishopP k 0 i i := by
  have h0 : (Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = 0)).card = 1 := by
    have hEq : Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = 0) = {0} := by
      ext w
      rw [Finset.mem_filter, Finset.mem_singleton, rookBishopColor_eq_zero_iff]
      simp [eq_comm]
    rw [hEq, Finset.card_singleton]
  have h1 : (Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = 1)).card = 4 * k := by
    let S₁ : Finset (RookBishopVertex k) :=
      ((Finset.univ : Finset (ZMod (2 * k + 1))).erase 0).map
        ⟨fun x => (x, 0), fun _ _ h => (Prod.mk.inj h).1⟩
    let S₂ : Finset (RookBishopVertex k) :=
      ((Finset.univ : Finset (ZMod (2 * k + 1))).erase 0).map
        ⟨fun y => (0, y), fun _ _ h => (Prod.mk.inj h).2⟩
    have hEq : Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = 1) =
        S₁ ∪ S₂ := by
      ext ⟨x, y⟩
      rw [Finset.mem_filter, Finset.mem_union, rookBishopColor_eq_one_iff]
      simp only [S₁, S₂, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_erase,
        and_true, Prod.fst_zero, Prod.snd_zero]
      constructor
      · rintro ⟨hne, hx | hy⟩
        · right
          have hy : y ≠ 0 := fun h => hne (Prod.ext hx h.symm)
          exact ⟨y, hy, Prod.ext hx rfl⟩
        · left
          have hx : x ≠ 0 := fun h => hne (Prod.ext h.symm hy)
          exact ⟨x, hx, Prod.ext rfl hy⟩
      · rintro (⟨a, ha, hEqP⟩ | ⟨a, ha, hEqP⟩)
        · rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
          exact ⟨fun h => ha (Prod.mk.inj h).1.symm, Or.inr rfl⟩
        · rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
          exact ⟨fun h => ha (Prod.mk.inj h).2.symm, Or.inl rfl⟩
    have hDisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [S₁, S₂, Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true] at hp₁ hp₂
      rcases hp₁ with ⟨x, hx, rfl⟩
      rcases hp₂ with ⟨_, _, hEqP⟩
      exact hx (Prod.mk.inj hEqP).1.symm
    rw [hEq, Finset.card_union_of_disjoint hDisj]
    simp only [S₁, S₂, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
    omega
  have h2 : (Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = 2)).card = 4 * k := by
    have hRot0 : rbRotEquiv k 0 = 0 := by ext <;> simp [rbRotEquiv]
    have hBij : (Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = 2)).card =
        (Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = 1)).card := by
      refine Finset.card_bij (fun w _ => rbRotEquiv k w) ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_filter] at hw ⊢
        have hr := rookBishopColor_rot (0 : RookBishopVertex k) w
        rw [hRot0, hw.2] at hr
        exact ⟨Finset.mem_univ _, hr⟩
      · intro w₁ _ w₂ _ hEq
        exact (rbRotEquiv k).injective hEq
      · intro z hz
        refine ⟨(rbRotEquiv k).symm z, ?_, (rbRotEquiv k).apply_symm_apply z⟩
        rw [Finset.mem_filter] at hz ⊢
        have hr := rookBishopColor_rot (0 : RookBishopVertex k) ((rbRotEquiv k).symm z)
        rw [hRot0, Equiv.apply_symm_apply, hz.2] at hr
        refine ⟨Finset.mem_univ _, ?_⟩
        generalize rookBishopColor 0 ((rbRotEquiv k).symm z) = c at hr
        fin_cases c <;> first | rfl | cases hr
    rw [hBij, h1]
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · have hUniv : (Finset.univ : Finset (RookBishopVertex k)).card =
        ∑ j : Fin 4, (Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = j)).card := by
      have hPart : (Finset.univ : Finset (RookBishopVertex k)) =
          (Finset.univ : Finset (Fin 4)).biUnion
            (fun j => Finset.univ.filter (fun w => rookBishopColor 0 w = j)) := by
        ext w; simp [Finset.mem_filter]
      have hDisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))
          (fun j => Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = j)) := by
        intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        rw [Finset.mem_filter] at hw₁ hw₂
        exact hne (hw₁.2.symm.trans hw₂.2)
      nth_rw 1 [hPart]
      exact Finset.card_biUnion hDisj
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card, Fin.sum_univ_four] at hUniv
    change (2 * k + 1) * (2 * k + 1) = _ at hUniv
    rw [h0, h1, h2] at hUniv
    change (Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = 3)).card =
      rookBishopP k 0 3 3
    simp [rookBishopP]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hSub : m + 1 - 1 = m := by omega
    rw [hSub]
    nlinarith

private lemma rbCount_zero_left {k : ℕ} (v : RookBishopVertex k) (j : Fin 4) :
    rbCount 0 v 0 j = if rookBishopColor 0 v = j then 1 else 0 := by
  unfold rbCount
  by_cases hj : rookBishopColor 0 v = j
  · have hEq : Finset.univ.filter
        (fun w : RookBishopVertex k => rookBishopColor 0 w = 0 ∧ rookBishopColor w v = j) = {0} := by
      ext w
      rw [Finset.mem_filter, Finset.mem_singleton, rookBishopColor_eq_zero_iff]
      constructor
      · rintro ⟨_, hw, _⟩; exact hw.symm
      · rintro rfl; exact ⟨Finset.mem_univ _, rfl, hj⟩
    simp only [hj, ↓reduceIte, hEq, Finset.card_singleton]
  · have hEq : Finset.univ.filter
        (fun w : RookBishopVertex k => rookBishopColor 0 w = 0 ∧ rookBishopColor w v = j) = ∅ := by
      ext w
      rw [Finset.mem_filter, rookBishopColor_eq_zero_iff]
      simp only [Finset.notMem_empty, iff_false, not_and]
      intro _ hw
      subst hw
      exact hj
    simp only [hj, ↓reduceIte, hEq, Finset.card_empty]

private lemma rbCount_horiz {k : ℕ} (hk : 2 ≤ k) {a : ZMod (2 * k + 1)} (ha : a ≠ 0)
    (i j : Fin 4) :
    rbCount 0 (a, 0) i j = rookBishopP k 1 i j := by
  have hk1 : 1 ≤ k := by omega
  have hColV : rookBishopColor (0 : RookBishopVertex k) (a, 0) = 1 :=
    rookBishopColor_eq_one_iff.2 ⟨fun h => ha (Prod.mk.inj h).1.symm, Or.inr rfl⟩
  have h0j : ∀ d : Fin 4, rbCount 0 (a, 0) 0 d = if 1 = d then 1 else 0 := by
    intro d; rw [rbCount_zero_left, hColV]
  have hi0 : ∀ d : Fin 4, rbCount 0 (a, 0) d 0 = if 1 = d then 1 else 0 := by
    intro d; rw [← rbCount_zero_comm, h0j]
  have h11 : rbCount 0 (a, 0) 1 1 = 2 * k - 1 := by
    unfold rbCount
    let S : Finset (RookBishopVertex k) :=
      (((Finset.univ : Finset (ZMod (2 * k + 1))).erase 0).erase a).map
        ⟨fun x => (x, 0), fun _ _ h => (Prod.mk.inj h).1⟩
    have hEq : Finset.univ.filter
        (fun w : RookBishopVertex k => rookBishopColor 0 w = 1 ∧ rookBishopColor w (a, 0) = 1) = S := by
      ext ⟨x, y⟩
      rw [Finset.mem_filter, rookBishopColor_eq_one_iff, rookBishopColor_eq_one_iff]
      simp only [S, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_erase,
        and_true, Prod.fst_zero, Prod.snd_zero]
      constructor
      · rintro ⟨⟨hne0, hx0 | hy0⟩, ⟨hnea, hxa | hya⟩⟩
        · exact False.elim (ha (hx0.trans hxa).symm)
        · exact False.elim (hne0 (Prod.ext hx0 hya.symm))
        · exact False.elim (hnea (Prod.ext hxa hy0.symm))
        · refine ⟨x, ⟨fun h => hnea (Prod.ext h hya), fun h => hne0 (Prod.ext h.symm hy0)⟩,
            Prod.ext rfl hy0⟩
      · rintro ⟨z, ⟨hza, hz0⟩, hEqP⟩
        rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
        exact ⟨⟨fun h => hz0 (Prod.mk.inj h).1.symm, Or.inr rfl⟩,
          ⟨fun h => hza (Prod.mk.inj h).1, Or.inr rfl⟩⟩
    have haMem : a ∈ (Finset.univ : Finset (ZMod (2 * k + 1))).erase 0 :=
      Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩
    rw [hEq]
    simp only [S, Finset.card_map, Finset.card_erase_of_mem haMem,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  have h12 : rbCount 0 (a, 0) 1 2 = 2 := by
    unfold rbCount
    have hNeNeg : (0, a) ≠ ((0, -a) : RookBishopVertex k) := by
      intro h
      have hEq : a = -a := (Prod.mk.inj h).2
      have h2a : 2 * a = 0 := by linear_combination hEq
      exact ha (rb_two_mul_eq_zero h2a)
    have hEq : Finset.univ.filter
        (fun w : RookBishopVertex k => rookBishopColor 0 w = 1 ∧ rookBishopColor w (a, 0) = 2) =
        {(0, a), (0, -a)} := by
      ext ⟨x, y⟩
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        rookBishopColor_eq_one_iff, rookBishopColor_eq_two_iff]
      simp only [Finset.mem_univ, true_and, Prod.fst_zero, Prod.snd_zero]
      constructor
      · rintro ⟨⟨_, hx0 | hy0⟩, ⟨hnea, hs | hd⟩⟩
        · have hx : x = 0 := hx0.symm
          subst hx
          left
          exact Prod.ext rfl (by linear_combination hs)
        · have hx : x = 0 := hx0.symm
          subst hx
          right
          exact Prod.ext rfl (by linear_combination -hd)
        · have hy : y = 0 := hy0.symm
          subst hy
          exact False.elim (rb_rook_bishop_disj hnea (Or.inr rfl) (Or.inl hs))
        · have hy : y = 0 := hy0.symm
          subst hy
          exact False.elim (rb_rook_bishop_disj hnea (Or.inr rfl) (Or.inr hd))
      · rintro (hEqP | hEqP)
        · rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
          refine ⟨⟨fun h => ha (Prod.mk.inj h).2.symm, Or.inl rfl⟩,
            ⟨fun h => ha (Prod.mk.inj h).2, Or.inl (by ring)⟩⟩
        · rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
          have hna : -a ≠ 0 := neg_ne_zero.2 ha
          refine ⟨⟨fun h => hna (Prod.mk.inj h).2.symm, Or.inl rfl⟩,
            ⟨fun h => ha (Prod.mk.inj h).1.symm, Or.inr (by ring)⟩⟩
    rw [hEq, Finset.card_pair hNeNeg]
  have h21 : rbCount 0 (a, 0) 2 1 = 2 := (rbCount_zero_comm (a, 0) 1 2).trans h12
  have h22 : rbCount 0 (a, 0) 2 2 = 2 := by
    unfold rbCount
    let h : ZMod (2 * k + 1) := ((k : ZMod (2 * k + 1)) + 1) * a
    have h2h : 2 * h = a := by
      dsimp [h]
      calc
        2 * (((k : ZMod (2 * k + 1)) + 1) * a)
          = (((k : ZMod (2 * k + 1)) + 1) * 2) * a := by ring
        _ = a := by rw [rb_inv_two k, one_mul]
    have hh0 : h ≠ 0 := fun h0 => ha (by rw [← h2h, h0, mul_zero])
    have hha : h ≠ a := fun hEq => hh0 (by linear_combination h2h - hEq)
    have hNeNeg : (h, h) ≠ ((h, -h) : RookBishopVertex k) := by
      intro hEq
      have : 2 * h = 0 := by linear_combination (Prod.mk.inj hEq).2
      exact ha (h2h.symm.trans this)
    have hEq : Finset.univ.filter
        (fun w : RookBishopVertex k => rookBishopColor 0 w = 2 ∧ rookBishopColor w (a, 0) = 2) =
        {(h, h), (h, -h)} := by
      ext ⟨x, y⟩
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        rookBishopColor_eq_two_iff, rookBishopColor_eq_two_iff]
      simp only [Finset.mem_univ, true_and, Prod.fst_zero, Prod.snd_zero]
      constructor
      · rintro ⟨⟨_, hs0 | hd0⟩, ⟨_, hsa | hda⟩⟩
        · exact False.elim (ha (by linear_combination -hsa - hs0))
        · right
          have hx2 : 2 * x = 2 * h := by linear_combination hda - hs0 - h2h
          have hx : x = h := sub_eq_zero.1 (rb_two_mul_eq_zero (by linear_combination hx2))
          exact Prod.ext hx (by linear_combination -hs0 - hx)
        · left
          have hx2 : 2 * x = 2 * h := by linear_combination hsa - hd0 - h2h
          have hx : x = h := sub_eq_zero.1 (rb_two_mul_eq_zero (by linear_combination hx2))
          exact Prod.ext hx (by linear_combination hx + hd0)
        · exact False.elim (ha (by linear_combination -hda - hd0))
      · rintro (hEqP | hEqP)
        · rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
          refine ⟨⟨fun h0 => hh0 (Prod.mk.inj h0).1.symm, Or.inr (by ring)⟩,
            ⟨fun h0 => hha (Prod.mk.inj h0).1, Or.inl (by linear_combination h2h)⟩⟩
        · rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
          refine ⟨⟨fun h0 => hh0 (Prod.mk.inj h0).1.symm, Or.inl (by ring)⟩,
            ⟨fun h0 => hha (Prod.mk.inj h0).1, Or.inr (by linear_combination h2h)⟩⟩
    rw [hEq, Finset.card_pair hNeNeg]
  have h13 : rbCount 0 (a, 0) 1 3 = 2 * k - 2 := by
    have hSum := rbCount_sum_right (a, 0) 1
    rw [rbFiber0_card hk1 1, hi0 1, h11, h12] at hSum
    simp [rookBishopP] at hSum
    omega
  have h31 : rbCount 0 (a, 0) 3 1 = 2 * k - 2 := (rbCount_zero_comm (a, 0) 1 3).trans h13
  have h23 : rbCount 0 (a, 0) 2 3 = 4 * k - 4 := by
    have hSum := rbCount_sum_right (a, 0) 2
    rw [rbFiber0_card hk1 2, hi0 2, h21, h22] at hSum
    simp [rookBishopP] at hSum
    omega
  have h32 : rbCount 0 (a, 0) 3 2 = 4 * k - 4 := (rbCount_zero_comm (a, 0) 2 3).trans h23
  have h33 : rbCount 0 (a, 0) 3 3 = (2 * k - 2) * (2 * k - 3) := by
    have hSum := rbCount_sum_right (a, 0) 3
    rw [rbFiber0_card hk1 3, hi0 3, h31, h32] at hSum
    simp [rookBishopP] at hSum
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hs1 : 2 * (m + 2) - 2 = 2 * m + 2 := by omega
    have hs2 : 4 * (m + 2) - 4 = 4 * m + 4 := by omega
    have hs3 : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
    have hs4 : m + 2 - 1 = m + 1 := by omega
    rw [hs1, hs2, hs4] at hSum
    rw [hs1, hs3]
    nlinarith
  fin_cases i <;> fin_cases j
  · exact h0j 0
  · exact h0j 1
  · exact h0j 2
  · exact h0j 3
  · exact hi0 1
  · exact h11
  · exact h12
  · exact h13
  · exact hi0 2
  · exact h21
  · exact h22
  · exact h23
  · exact hi0 3
  · exact h31
  · exact h32
  · exact h33

private lemma rbCount_dom {k : ℕ} (hk : 2 ≤ k) {v : RookBishopVertex k}
    (hv : rookBishopColor 0 v = 3) (i j : Fin 4) :
    rbCount 0 v i j = rookBishopP k 3 i j := by
  have hk1 : 1 ≤ k := by omega
  have h0j : ∀ d : Fin 4, rbCount 0 v 0 d = if 3 = d then 1 else 0 := by
    intro d; rw [rbCount_zero_left, hv]
  have hi0 : ∀ d : Fin 4, rbCount 0 v d 0 = if 3 = d then 1 else 0 := by
    intro d; rw [← rbCount_zero_comm, h0j]
  have h11_gen : ∀ z : RookBishopVertex k, rookBishopColor 0 z = 3 → rbCount 0 z 1 1 = 2 := by
    rintro ⟨a, b⟩ hab
    have hcond := rookBishopColor_eq_three_iff.1 hab
    rcases hcond with ⟨ha, hb, _, _⟩
    have ha0 : a ≠ 0 := Ne.symm ha
    have hb0 : b ≠ 0 := Ne.symm hb
    have hNe : ((0, b) : RookBishopVertex k) ≠ (a, 0) := fun h => ha0 (Prod.mk.inj h).1.symm
    unfold rbCount
    have hEq : Finset.univ.filter
        (fun w : RookBishopVertex k => rookBishopColor 0 w = 1 ∧ rookBishopColor w (a, b) = 1) =
        {(0, b), (a, 0)} := by
      ext ⟨x, y⟩
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        rookBishopColor_eq_one_iff, rookBishopColor_eq_one_iff]
      simp only [Finset.mem_univ, true_and, Prod.fst_zero, Prod.snd_zero]
      constructor
      · rintro ⟨⟨_, hx0 | hy0⟩, ⟨_, hxa | hyb⟩⟩
        · exact False.elim (ha0 (hxa.symm.trans hx0.symm))
        · left; exact Prod.ext hx0.symm hyb
        · right; exact Prod.ext hxa hy0.symm
        · exact False.elim (hb0 (hyb.symm.trans hy0.symm))
      · rintro (hEqP | hEqP)
        · rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
          exact ⟨⟨fun h => hb0 (Prod.mk.inj h).2.symm, Or.inl rfl⟩,
            ⟨fun h => ha0 (Prod.mk.inj h).1.symm, Or.inr rfl⟩⟩
        · rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
          exact ⟨⟨fun h => ha0 (Prod.mk.inj h).1.symm, Or.inr rfl⟩,
            ⟨fun h => hb0 (Prod.mk.inj h).2.symm, Or.inl rfl⟩⟩
    rw [hEq, Finset.card_pair hNe]
  have h11 : rbCount 0 v 1 1 = 2 := h11_gen v hv
  have h22 : rbCount 0 v 2 2 = 2 := by
    have hRot0 : rbRotEquiv k 0 = 0 := by ext <;> simp [rbRotEquiv]
    have hvRot : rookBishopColor 0 (rbRotEquiv k v) = 3 := by
      have hr := rookBishopColor_rot (0 : RookBishopVertex k) v
      rw [hRot0, hv] at hr
      exact hr
    have hEqRot := rbCount_zero_rot v 2 2
    dsimp [rbSwapColor] at hEqRot
    exact hEqRot.symm.trans (h11_gen (rbRotEquiv k v) hvRot)
  have h12 : rbCount 0 v 1 2 = 4 := by
    rcases v with ⟨a, b⟩
    rcases rookBishopColor_eq_three_iff.1 hv with ⟨ha, hb, hs, hd⟩
    simp only [Prod.fst_zero, Prod.snd_zero, add_zero, sub_zero] at ha hb hs hd
    have ha0 : a ≠ 0 := Ne.symm ha
    have hb0 : b ≠ 0 := Ne.symm hb
    have hs0 : a + b ≠ 0 := Ne.symm hs
    have hd0 : a - b ≠ 0 := Ne.symm hd
    have hba0 : b - a ≠ 0 := fun h => hd0 (by linear_combination -h)
    unfold rbCount
    let p₁ : RookBishopVertex k := (0, a + b)
    let p₂ : RookBishopVertex k := (0, b - a)
    let p₃ : RookBishopVertex k := (a + b, 0)
    let p₄ : RookBishopVertex k := (a - b, 0)
    have hEq : Finset.univ.filter
        (fun w : RookBishopVertex k => rookBishopColor 0 w = 1 ∧ rookBishopColor w (a, b) = 2) =
        {p₁, p₂, p₃, p₄} := by
      ext ⟨x, y⟩
      rw [Finset.mem_filter, rookBishopColor_eq_one_iff, rookBishopColor_eq_two_iff]
      simp only [p₁, p₂, p₃, p₄, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.fst_zero, Prod.snd_zero]
      constructor
      · rintro ⟨⟨_, hx0 | hy0⟩, ⟨_, habs | habd⟩⟩
        · have hx : x = 0 := hx0.symm
          subst hx
          exact Or.inl (Prod.ext rfl (by linear_combination habs))
        · have hx : x = 0 := hx0.symm
          subst hx
          exact Or.inr (Or.inl (Prod.ext rfl (by linear_combination -habd)))
        · have hy : y = 0 := hy0.symm
          subst hy
          exact Or.inr (Or.inr (Or.inl (Prod.ext (by linear_combination habs) rfl)))
        · have hy : y = 0 := hy0.symm
          subst hy
          exact Or.inr (Or.inr (Or.inr (Prod.ext (by linear_combination habd) rfl)))
      · rintro (hEqP | hEqP | hEqP | hEqP)
        · rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
          exact ⟨⟨fun h => hs0 (Prod.mk.inj h).2.symm, Or.inl rfl⟩,
            ⟨fun h => ha0 (Prod.mk.inj h).1.symm, Or.inl (by ring)⟩⟩
        · rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
          exact ⟨⟨fun h => hba0 (Prod.mk.inj h).2.symm, Or.inl rfl⟩,
            ⟨fun h => ha0 (Prod.mk.inj h).1.symm, Or.inr (by ring)⟩⟩
        · rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
          exact ⟨⟨fun h => hs0 (Prod.mk.inj h).1.symm, Or.inr rfl⟩,
            ⟨fun h => hb0 (Prod.mk.inj h).2.symm, Or.inl (by ring)⟩⟩
        · rcases Prod.mk.inj hEqP with ⟨rfl, rfl⟩
          exact ⟨⟨fun h => hd0 (Prod.mk.inj h).1.symm, Or.inr rfl⟩,
            ⟨fun h => hb0 (Prod.mk.inj h).2.symm, Or.inr (by ring)⟩⟩
    have hn12 : p₁ ≠ p₂ := fun h => ha0 (rb_two_mul_eq_zero (by linear_combination (Prod.mk.inj h).2))
    have hn13 : p₁ ≠ p₃ := fun h => hs0 (Prod.mk.inj h).1.symm
    have hn14 : p₁ ≠ p₄ := fun h => hd0 (Prod.mk.inj h).1.symm
    have hn23 : p₂ ≠ p₃ := fun h => hs0 (Prod.mk.inj h).1.symm
    have hn24 : p₂ ≠ p₄ := fun h => hd0 (Prod.mk.inj h).1.symm
    have hn34 : p₃ ≠ p₄ := fun h => hb0 (rb_two_mul_eq_zero (by linear_combination (Prod.mk.inj h).1))
    rw [hEq]
    have hm1 : p₁ ∉ ({p₂, p₃, p₄} : Finset _) := by simp [hn12, hn13, hn14]
    have hm2 : p₂ ∉ ({p₃, p₄} : Finset _) := by simp [hn23, hn24]
    rw [Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2, Finset.card_pair hn34]
  have h21 : rbCount 0 v 2 1 = 4 := (rbCount_zero_comm v 1 2).trans h12
  have h13 : rbCount 0 v 1 3 = 4 * k - 6 := by
    have hSum := rbCount_sum_right v 1
    rw [rbFiber0_card hk1 1, hi0 1, h11, h12] at hSum
    simp [rookBishopP] at hSum
    omega
  have h31 : rbCount 0 v 3 1 = 4 * k - 6 := (rbCount_zero_comm v 1 3).trans h13
  have h23 : rbCount 0 v 2 3 = 4 * k - 6 := by
    have hSum := rbCount_sum_right v 2
    rw [rbFiber0_card hk1 2, hi0 2, h21, h22] at hSum
    simp [rookBishopP] at hSum
    omega
  have h32 : rbCount 0 v 3 2 = 4 * k - 6 := (rbCount_zero_comm v 2 3).trans h23
  have h33 : rbCount 0 v 3 3 = 4 * k * (k - 1) - (8 * k - 11) := by
    have hSum := rbCount_sum_right v 3
    rw [rbFiber0_card hk1 3, hi0 3, h31, h32] at hSum
    simp [rookBishopP] at hSum
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hs1 : m + 2 - 1 = m + 1 := by omega
    have hs2 : 4 * (m + 2) - 6 = 4 * m + 2 := by omega
    have hs3 : 8 * (m + 2) - 11 = 8 * m + 5 := by omega
    rw [hs1, hs2] at hSum
    rw [hs1, hs3]
    omega
  fin_cases i <;> fin_cases j
  · exact h0j 0
  · exact h0j 1
  · exact h0j 2
  · exact h0j 3
  · exact hi0 1
  · exact h11
  · exact h12
  · exact h13
  · exact hi0 2
  · exact h21
  · exact h22
  · exact h23
  · exact hi0 3
  · exact h31
  · exact h32
  · exact h33

private lemma rbCount_eq_rookBishopP {k : ℕ} (hk : 2 ≤ k)
    (u v : RookBishopVertex k) (i j : Fin 4) :
    rbCount u v i j = rookBishopP k (rookBishopColor u v) i j := by
  have hColSub : rookBishopColor 0 (v - u) = rookBishopColor u v := by
    have h := rookBishopColor_sub_right u v u
    rwa [sub_self] at h
  rw [rbCount_sub u v i j, ← hColSub]
  generalize hzDef : v - u = z
  generalize hc : rookBishopColor 0 z = c
  fin_cases c
  · have hz : z = 0 := (rookBishopColor_eq_zero_iff.1 hc).symm
    subst hz
    by_cases hij : i = j
    · subst hij
      have hEq : Finset.univ.filter
          (fun w : RookBishopVertex k => rookBishopColor 0 w = i ∧ rookBishopColor w 0 = i) =
          Finset.univ.filter (fun w : RookBishopVertex k => rookBishopColor 0 w = i) := by
        ext w
        rw [Finset.mem_filter, Finset.mem_filter, rookBishopColor_symm w 0, and_self]
      change (Finset.univ.filter _).card = rookBishopP k 0 i i
      rw [hEq, rbFiber0_card (by omega) i]
    · have hEq : Finset.univ.filter
          (fun w : RookBishopVertex k => rookBishopColor 0 w = i ∧ rookBishopColor w 0 = j) = ∅ := by
        ext w
        rw [Finset.mem_filter, rookBishopColor_symm w 0]
        simp only [Finset.notMem_empty, iff_false, not_and]
        intro _ hi hj
        exact hij (hi.symm.trans hj)
      change (Finset.univ.filter _).card = rookBishopP k 0 i j
      rw [hEq, Finset.card_empty]
      fin_cases i <;> fin_cases j <;> simp at hij <;> rfl
  · rcases rookBishopColor_eq_one_iff.1 hc with ⟨hne0, hx0 | hy0⟩
    · have hz2 : z.2 ≠ 0 := fun h => hne0 (Prod.ext hx0 h.symm)
      have hSwapEq : z.swap = (z.2, 0) := Prod.ext rfl hx0.symm
      rw [← rbCount_zero_swap z i j, hSwapEq]
      exact rbCount_horiz hk hz2 i j
    · have hz1 : z.1 ≠ 0 := fun h => hne0 (Prod.ext h.symm hy0)
      have hzEq : z = (z.1, 0) := Prod.ext rfl hy0.symm
      rw [hzEq]
      exact rbCount_horiz hk hz1 i j
  · have hRot0 : rbRotEquiv k 0 = 0 := by ext <;> simp [rbRotEquiv]
    have hcRot : rookBishopColor 0 (rbRotEquiv k z) = 1 := by
      have hr := rookBishopColor_rot (0 : RookBishopVertex k) z
      rw [hRot0, hc] at hr
      exact hr
    have hP2 : rookBishopP k 2 i j = rookBishopP k 1 (rbSwapColor i) (rbSwapColor j) := by
      fin_cases i <;> fin_cases j <;> rfl
    change rbCount 0 z i j = rookBishopP k 2 i j
    rw [← rbCount_zero_rot z i j, hP2]
    rcases rookBishopColor_eq_one_iff.1 hcRot with ⟨hne0, hx0 | hy0⟩
    · have hz2 : (rbRotEquiv k z).2 ≠ 0 := fun h => hne0 (Prod.ext hx0 h.symm)
      have hSwapEq : (rbRotEquiv k z).swap = ((rbRotEquiv k z).2, 0) := Prod.ext rfl hx0.symm
      rw [← rbCount_zero_swap (rbRotEquiv k z), hSwapEq]
      exact rbCount_horiz hk hz2 (rbSwapColor i) (rbSwapColor j)
    · have hz1 : (rbRotEquiv k z).1 ≠ 0 := fun h => hne0 (Prod.ext h.symm hy0)
      have hzEq : rbRotEquiv k z = ((rbRotEquiv k z).1, 0) := Prod.ext rfl hy0.symm
      rw [hzEq]
      exact rbCount_horiz hk hz1 (rbSwapColor i) (rbSwapColor j)
  · exact rbCount_dom hk hc i j

/-- Explicit rank-4 (`|C| = 4`, two symmetric nondominant colors `J = {1, 2}`) primitive
coherent configuration on `(ℤ / (2k + 1)ℤ)²` for every `k ≥ 2` (`|V| = (2k + 1)²`). -/
def rookBishopPCC (k : ℕ) (hk : 2 ≤ k) :
    PrimitiveCoherentConfig (RookBishopVertex k) (Fin 4) where
  color := rookBishopColor
  diagColor := 0
  color_diag_iff _ _ := by exact rookBishopColor_eq_zero_iff
  transpose := id
  color_symm u v := by exact rookBishopColor_symm u v
  color_surj e := by
    have h10 : (1 : ZMod (2 * k + 1)) ≠ 0 := by
      intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv
      omega
    have h20 : (2 : ZMod (2 * k + 1)) ≠ 0 :=
      fun h => h10 (rb_two_mul_eq_zero (by simpa using h))
    have h30 : (3 : ZMod (2 * k + 1)) ≠ 0 := by
      intro h
      have hcast : ((3 : ℕ) : ZMod (2 * k + 1)) = 0 := by norm_num; exact h
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
      omega
    fin_cases e
    · exact ⟨0, 0, rookBishopColor_eq_zero_iff.2 rfl⟩
    · exact ⟨0, (1, 0), rookBishopColor_eq_one_iff.2
        ⟨fun h => h10 (Prod.mk.inj h).1.symm, Or.inr rfl⟩⟩
    · exact ⟨0, (1, 1), rookBishopColor_eq_two_iff.2
        ⟨fun h => h10 (Prod.mk.inj h).1.symm, Or.inr (by simp)⟩⟩
    · refine ⟨0, (1, 2), rookBishopColor_eq_three_iff.2 ?_⟩
      simp only [Prod.fst_zero, Prod.snd_zero, add_zero, sub_zero]
      refine ⟨Ne.symm h10, Ne.symm h20, ?_, ?_⟩
      · intro h; exact h30 (by linear_combination -h)
      · intro h; exact h10 (by linear_combination h)
  p := rookBishopP k
  coherent {u v i} j l huv := by
    rw [← huv]
    exact rbCount_eq_rookBishopP hk u v j l
  rank_ge_three := by decide
  primitive e he u v := by
    have hRookConn : ∀ a b : RookBishopVertex k,
        Relation.ReflTransGen (fun x y => rookBishopColor x y = 1) a b := by
      intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
      have hStep1 : Relation.ReflTransGen (fun x y => rookBishopColor x y = 1) (x₁, y₁) (x₂, y₁) := by
        by_cases hx : x₁ = x₂
        · subst hx; exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single
            (rookBishopColor_eq_one_iff.2 ⟨fun h => hx (Prod.mk.inj h).1, Or.inr rfl⟩)
      have hStep2 : Relation.ReflTransGen (fun x y => rookBishopColor x y = 1) (x₂, y₁) (x₂, y₂) := by
        by_cases hy : y₁ = y₂
        · subst hy; exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single
            (rookBishopColor_eq_one_iff.2 ⟨fun h => hy (Prod.mk.inj h).2, Or.inl rfl⟩)
      exact hStep1.trans hStep2
    fin_cases e
    · exact False.elim (he rfl)
    · exact hRookConn u v
    · have hPull : ∀ {a b : RookBishopVertex k},
          Relation.ReflTransGen (fun x y => rookBishopColor x y = 1) a b →
          Relation.ReflTransGen (fun x y => rookBishopColor x y = 2)
            ((rbRotEquiv k).symm a) ((rbRotEquiv k).symm b) := by
        intro a b hRel
        induction hRel with
        | refl => exact Relation.ReflTransGen.refl
        | @tail y z _ hyz ih =>
          refine ih.tail ?_
          have hr := rookBishopColor_rot ((rbRotEquiv k).symm y) ((rbRotEquiv k).symm z)
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hyz] at hr
          generalize rookBishopColor ((rbRotEquiv k).symm y) ((rbRotEquiv k).symm z) = c at hr
          fin_cases c <;> first | rfl | cases hr
      simpa using hPull (hRookConn (rbRotEquiv k u) (rbRotEquiv k v))
    · by_cases huv : u = v
      · subst huv; exact Relation.ReflTransGen.refl
      · have hPos : 1 ≤ rbCount u v 3 3 := by
          rw [rbCount_eq_rookBishopP hk u v 3 3]
          generalize hc : rookBishopColor u v = c
          fin_cases c
          · exact False.elim (huv (rookBishopColor_eq_zero_iff.1 hc))
          · simp [rookBishopP]
            obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
            have hs1 : 2 * (m + 2) - 2 = 2 * m + 2 := by omega
            have hs2 : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
            rw [hs1, hs2]; nlinarith
          · simp [rookBishopP]
            obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
            have hs1 : 2 * (m + 2) - 2 = 2 * m + 2 := by omega
            have hs2 : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
            rw [hs1, hs2]; nlinarith
          · change 1 ≤ rookBishopP k 3 3 3
            simp [rookBishopP]
            obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
            have hs1 : m + 2 - 1 = m + 1 := by omega
            rw [hs1]
            have hle : 8 * (m + 2) ≤ 4 * (m + 2) * (m + 1) + 10 := by nlinarith
            omega
        rcases Finset.card_pos.1 hPos with ⟨w, hw⟩
        rw [Finset.mem_filter] at hw
        exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hw.2.1) hw.2.2

/-- Rank-4 satisfiability witness for `pcc_high_lambda_dichotomy` and
`pcc_high_lambda_dichotomy_of_nondomDeg`: for every `k ≥ 2050` (`q = 2k + 1 ≥ 4101`), the rank-4
primitive coherent configuration `rookBishopPCC k` satisfies all hypotheses of
`pcc_high_lambda_dichotomy_of_nondomDeg` (`|C| = 4`, `ρ = 8k`, `|V| = (2k + 1)²`,
`λ_1 = λ_2 = 2k + 1`) and splits completely into discrete singletons under 1-dimensional naive
vertex refinement `cfgWlColor` within `pccHighLambdaPinBound ((2k + 1)²) (2k + 1)`
individualizations (`= O(log k)` since `lam_min = 2k + 1 = √|V|`). -/
theorem rookBishopPCC_exists_discrete_pins (k : ℕ) (hk : 2050 ≤ k) :
    ∃ pins : List (RookBishopVertex k),
      pins.length ≤ pccHighLambdaPinBound ((2 * k + 1) ^ 2) (2 * k + 1) ∧
      IsDiscrete (cfgWlColor (rookBishopPCC k (by omega)).toEdgeConfig pins) := by
  let cfg := rookBishopPCC k (by omega)
  have hDiag : cfg.diagColor = 0 := rfl
  have hTrans : cfg.transpose 3 = 3 := rfl
  have hDomNe : (3 : Fin 4) ≠ cfg.diagColor := by rw [hDiag]; decide
  have hCardV : Fintype.card (RookBishopVertex k) = (2 * k + 1) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  have hJ : cfg.nondomColors 3 = ({1, 2} : Finset (Fin 4)) := by
    unfold HomogeneousCoherentConfig.nondomColors
    rw [hDiag]
    decide
  have hDeg : cfg.nondomDeg 3 = 8 * k := by
    unfold HomogeneousCoherentConfig.nondomDeg HomogeneousCoherentConfig.valency
    rw [hJ]
    have h12 : (1 : Fin 4) ∉ ({2} : Finset (Fin 4)) := by decide
    rw [Finset.sum_insert h12, Finset.sum_singleton]
    change rookBishopP k 0 1 1 + rookBishopP k 0 2 2 = 8 * k
    simp [rookBishopP]
    omega
  have hLamLB : ∀ i ∈ cfg.nondomColors 3, 2 * k + 1 ≤ cfg.nondomLambda 3 i := by
    intro i hi
    rw [hJ] at hi
    unfold HomogeneousCoherentConfig.nondomLambda
    rw [hJ]
    have h12 : (1 : Fin 4) ∉ ({2} : Finset (Fin 4)) := by decide
    rcases Finset.mem_insert.1 hi with rfl | hi2
    · rw [Finset.sum_insert h12, Finset.sum_singleton]
      change 2 * k + 1 ≤ rookBishopP k 1 1 1 + rookBishopP k 1 1 2
      simp [rookBishopP]; omega
    · rw [Finset.mem_singleton.1 hi2, Finset.sum_insert h12, Finset.sum_singleton]
      change 2 * k + 1 ≤ rookBishopP k 2 2 1 + rookBishopP k 2 2 2
      simp [rookBishopP]; omega
  have hSubDom : 64 * (cfg.nondomDeg 3) ^ 3 ≤
      (Fintype.card (RookBishopVertex k) - 1 - cfg.nondomDeg 3) * (2 * k + 1) ^ 2 := by
    rw [hCardV, hDeg]
    have hSub : (2 * k + 1) ^ 2 - 1 - 8 * k = 4 * k * (k - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hs : m + 1 - 1 = m := by omega
      rw [hs]
      have : 1 + 8 * (m + 1) + 4 * (m + 1) * m = (2 * (m + 1) + 1) ^ 2 := by ring
      omega
    rw [hSub]
    calc
      64 * (8 * k) ^ 3 = (8192 * k) * (4 * k ^ 2) := by ring
      _ ≤ (4 * k * (k - 1)) * (2 * k + 1) ^ 2 := by
        refine Nat.mul_le_mul ?_ (by nlinarith)
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 2050 := ⟨k - 2050, by omega⟩
        have hs : m + 2050 - 1 = m + 2049 := by omega
        rw [hs]
        nlinarith
  have hDeg4 : 8 * (cfg.nondomDeg 3) ^ 3 ≤ (2 * k + 1) ^ 4 := by
    rw [hDeg]
    calc
      8 * (8 * k) ^ 3 = (1024 * k) * (4 * k ^ 2) := by ring
      _ ≤ (2 * k + 1) ^ 2 * (2 * k + 1) ^ 2 :=
        Nat.mul_le_mul (by nlinarith) (by nlinarith)
      _ = (2 * k + 1) ^ 4 := by ring
  rcases pcc_high_lambda_dichotomy_of_nondomDeg cfg 3 hDomNe hTrans (by omega)
      hLamLB hSubDom hDeg4 with ⟨hRank3, _⟩ | ⟨pins, hlen, hDisc⟩
  · exfalso
    have : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
    omega
  · rw [hCardV] at hlen
    exact ⟨pins, hlen, hDisc⟩


end TruthMines.CliqueGeometrySplitting
