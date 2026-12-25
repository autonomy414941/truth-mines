module

public import TruthMines.Results.PolytopeInvariants.Statement
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.CompleteLattice.Basic

/-!
# Free-Sum Rank of Centered Convex Polytopes (`arXiv:2611.36446v1`, Question 3.13)

Resolves Question 3.13 of Zhuang He, *Toric Fano pairs with relatively large sum of Picard ranks*,
`arXiv:2611.36446v1` (26 Nov 2026):

> Are there other nontrivial numerical invariants `f` on convex polytopes such that for all convex
> polytopes `P, Q` with the origin in their interior,
> 1. `f (P ⊕ Q) = f P + f Q` (free sum),
> 2. `f (P × Q) = 1` unless `dim P = dim Q = 1` (Cartesian product),
> 3. `f (P * Q) = 1` (free join)?

We answer **yes** by defining the **free-sum rank** `freeSumRank P : ℕ` of a full-dimensional
centered convex polytope `P ⊂ ℝ^d` as the maximum `k` such that `ℝ^d` decomposes as an internal
direct sum of `k` nontrivial subspaces whose union contains the vertex set `V(P)`.

We prove:
- `freeSumRank_mapLinearEquiv`: `freeSumRank` is invariant under every linear isomorphism.
- `freeSumRank_freeSum`: `freeSumRank (P ⊕ Q) = freeSumRank P + freeSumRank Q` (`d ≥ 1, e ≥ 1`).
- `freeSumRank_cartProd`: `freeSumRank (P × Q) = 1` whenever `d ≥ 1, e ≥ 1` and `¬ (d = 1 ∧ e = 1)`.
- `freeSumRank_cartProd_unitInterval`: `freeSumRank (I₁ × I₁) = 2` at `d = e = 1`.
- `freeSumRank_freeJoin`: `freeSumRank (P * Q) = 1` for all `d ≥ 1, e ≥ 1`.
- `freeSumRank_crossPolytope`: `freeSumRank (crossPolytope d) = d` for all `d ≥ 1` (surjective onto
  `ℕ_{≥ 1}`).
- `freeSumRank_pentagon`: a centered 2D pentagon has `5` vertices (`|V| - 2 = 3`) and
  `freeSumRank = 1`, distinguishing `freeSumRank` from both Picard rank `ρ` and facet complexity
  `ρ'`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.PolytopeInvariants

/-- A positive-dimensional convex polytope in `ℝ^d` containing `0` in its interior, represented by
its finite vertex set `verts` satisfying:
- `0 ∉ verts` (in particular `CenteredPolytope 0` is empty);
- `span ℝ verts = ⊤` (full-dimensional);
- `0` is a strictly positive convex combination of `verts` (`0 ∈ int(conv verts)`);
- every `v ∈ verts` is strictly exposed by a linear functional `φ` (hence every element of `verts`
  is a genuine extreme vertex of `conv(verts)`, so `verts` is uniquely determined by the convex
  polytope itself). -/
theorem isCompl_range_inl_inr (d e : ℕ) :
    IsCompl (LinearMap.range (inlVec d e)) (LinearMap.range (inrVec d e)) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff]
    ext z
    simp only [Submodule.mem_inf, LinearMap.mem_range, Submodule.mem_bot]
    constructor
    · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
      have hx : x = 0 := by
        have := congrArg (fstVec d e) hy
        simpa using this.symm
      simp [hx]
    · rintro rfl
      exact ⟨⟨0, map_zero _⟩, ⟨0, map_zero _⟩⟩
  · rw [codisjoint_iff]
    ext z
    simp only [Submodule.mem_sup, LinearMap.mem_range, Submodule.mem_top, iff_true]
    exact ⟨inlVec d e (fstVec d e z), ⟨fstVec d e z, rfl⟩,
      inrVec d e (sndVec d e z), ⟨sndVec d e z, rfl⟩, (vec_decomp d e z).symm⟩

/-- Every full-dimensional centered polytope in `ℝ^d` has at least `d + 1` vertices. -/
theorem CenteredPolytope.card_verts_ge {d : ℕ} (P : CenteredPolytope d) : d + 1 ≤ P.verts.card := by
  obtain ⟨w, hw_pos, hw_sum, hw_zero⟩ := P.strict_pos_zero
  by_contra hlt
  push Not at hlt
  have hle : P.verts.card ≤ d := by omega
  have hfin : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  have hge : d ≤ P.verts.card := by
    have h1 := finrank_span_le_card (R := ℝ) (s := (P.verts : Set (Fin d → ℝ)))
    rw [P.span_eq_top, finrank_top, hfin, Set.toFinset_card] at h1
    simpa using h1
  have heq : P.verts.card = d := le_antisymm hle hge
  -- Since `span ℝ verts = ⊤` and `verts.card = finrank ℝ (Fin d → ℝ)`, `verts` is linearly independent.
  have hli : LinearIndependent ℝ (fun v : P.verts => (v : Fin d → ℝ)) := by
    have hsp : Submodule.span ℝ (Set.range (fun v : P.verts => (v : Fin d → ℝ))) = ⊤ := by
      simpa [Subtype.range_coe_subtype] using P.span_eq_top
    have hcard : Fintype.card P.verts = Module.finrank ℝ (Fin d → ℝ) := by
      rw [Fintype.card_coe, heq, hfin]
    exact linearIndependent_of_top_le_span_of_card_eq_finrank hsp.ge hcard
  have hsum_sub : ∑ v : P.verts, w v.1 • (v : Fin d → ℝ) = 0 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach P.verts (fun v => w v • v)]
    exact hw_zero
  have hw0 : ∀ v : P.verts, w v.1 = 0 := Fintype.linearIndependent_iff.mp hli (fun v => w v.1) hsum_sub
  have hsum0 : ∑ v ∈ P.verts, w v = 0 := by
    refine Finset.sum_eq_zero ?_
    intro v hv
    exact hw0 ⟨v, hv⟩
  linarith

section FreeSumRankDef

/-- `P` admits a free-sum decomposition into `k` nontrivial independent subspaces covering `P.verts`. -/
def HasFreeSumDecomp {d : ℕ} (P : CenteredPolytope d) (k : ℕ) : Prop :=
  ∃ U : Fin k → Submodule ℝ (Fin d → ℝ),
    (∀ i, U i ≠ ⊥) ∧
    iSup U = ⊤ ∧
    iSupIndep U ∧
    ∀ v ∈ P.verts, ∃ i, v ∈ U i

/-- **Free-sum rank** `r_⊕(P)`: maximum number of nontrivial independent subspaces whose union
covers `P.verts` and whose direct sum is `ℝ^d`. -/
noncomputable def freeSumRank {d : ℕ} (P : CenteredPolytope d) : ℕ :=
  sSup { k : ℕ | HasFreeSumDecomp P k }

theorem hasFreeSumDecomp_le_dim {d k : ℕ} {P : CenteredPolytope d}
    (h : HasFreeSumDecomp P k) : k ≤ d := by
  obtain ⟨U, hne, _, hindep, _⟩ := h
  have hex : ∀ i : Fin k, ∃ v : Fin d → ℝ, v ∈ U i ∧ v ≠ 0 := by
    intro i
    by_contra hall
    push Not at hall
    apply hne i
    rw [eq_bot_iff]
    intro v hv
    exact (Submodule.mem_bot ℝ).mpr (hall v hv)
  choose v hvU hv0 using hex
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hci : c i • v i ∈ U i := Submodule.smul_mem (U i) (c i) (hvU i)
    have hrest : ∑ j ∈ Finset.univ.erase i, c j • v j ∈ ⨆ (j : Fin k) (_ : j ≠ i), U j := by
      refine Submodule.sum_mem _ fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      exact le_iSup₂ (f := fun m _ => U m) j hji (Submodule.smul_mem _ _ (hvU j))
    have hsplit : c i • v i + ∑ j ∈ Finset.univ.erase i, c j • v j = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun j => c j • v j) (Finset.mem_univ i)]
      exact hc
    have hneg : c i • v i = -(∑ j ∈ Finset.univ.erase i, c j • v j) :=
      eq_neg_of_add_eq_zero_left hsplit
    have hdisj := hindep i
    rw [disjoint_iff] at hdisj
    have h0 : c i • v i = 0 := by
      have : c i • v i ∈ U i ⊓ ⨆ (j : Fin k) (_ : j ≠ i), U j :=
        ⟨hci, hneg ▸ Submodule.neg_mem _ hrest⟩
      rwa [hdisj, Submodule.mem_bot] at this
    exact (smul_eq_zero.mp h0).resolve_right (hv0 i)
  have hcard := hli.fintype_card_le_finrank
  simpa [Fintype.card_fin, Module.finrank_fin_fun] using hcard

theorem hasFreeSumDecomp_one {d : ℕ} (hd : 1 ≤ d) (P : CenteredPolytope d) :
    HasFreeSumDecomp P 1 := by
  refine ⟨fun _ => ⊤, ?_, ?_, ?_, ?_⟩
  · intro _ hbot
    have hfin := congrArg (fun S : Submodule ℝ (Fin d → ℝ) => Module.finrank ℝ S) hbot
    simp at hfin
    omega
  · simp
  · rw [iSupIndep_def]
    intro i
    have hbot : (⨆ (j : Fin 1) (_ : j ≠ i), (⊤ : Submodule ℝ (Fin d → ℝ))) = ⊥ := by
      rw [eq_bot_iff]
      exact iSup₂_le fun j hj => (hj (Subsingleton.elim j i)).elim
    rw [hbot]
    exact disjoint_bot_right
  · intro v _
    exact ⟨0, trivial⟩

theorem bddAbove_hasFreeSumDecomp {d : ℕ} (P : CenteredPolytope d) :
    BddAbove { k : ℕ | HasFreeSumDecomp P k } :=
  ⟨d, fun _ hk => hasFreeSumDecomp_le_dim hk⟩

theorem one_le_freeSumRank {d : ℕ} (hd : 1 ≤ d) (P : CenteredPolytope d) :
    1 ≤ freeSumRank P :=
  le_csSup (bddAbove_hasFreeSumDecomp P) (hasFreeSumDecomp_one hd P)

theorem freeSumRank_le_dim {d : ℕ} (P : CenteredPolytope d) :
    freeSumRank P ≤ d := by
  by_cases hne : ({ k : ℕ | HasFreeSumDecomp P k }).Nonempty
  · exact csSup_le hne (fun _ hk => hasFreeSumDecomp_le_dim hk)
  · simp [freeSumRank, Set.not_nonempty_iff_eq_empty.mp hne]

theorem hasFreeSumDecomp_freeSumRank {d : ℕ} (hd : 1 ≤ d) (P : CenteredPolytope d) :
    HasFreeSumDecomp P (freeSumRank P) :=
  Nat.sSup_mem ⟨1, hasFreeSumDecomp_one hd P⟩ (bddAbove_hasFreeSumDecomp P)

/-- `freeSumRank` is invariant under every linear isomorphism. -/
theorem freeSumRank_mapLinearEquiv {d d' : ℕ} (P : CenteredPolytope d)
    (e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d' → ℝ)) :
    freeSumRank (P.mapLinearEquiv e) = freeSumRank P := by
  have hset : { k : ℕ | HasFreeSumDecomp (P.mapLinearEquiv e) k } =
      { k : ℕ | HasFreeSumDecomp P k } := by
    ext k
    constructor
    · rintro ⟨U, hne, htop, hindep, hcov⟩
      let V : Fin k → Submodule ℝ (Fin d → ℝ) := fun i => (U i).comap e.toLinearMap
      refine ⟨V, ?_, ?_, ?_, ?_⟩
      · intro i hbot
        apply hne i
        ext y
        simp only [Submodule.mem_bot]
        constructor
        · intro hy
          have hmem : e.symm y ∈ V i := by simpa [V] using hy
          rw [hbot, Submodule.mem_bot] at hmem
          have := congrArg e hmem
          simpa using this
        · rintro rfl; exact Submodule.zero_mem _
      · rw [eq_top_iff]
        intro x _
        have hmem : e x ∈ ⨆ i, U i := by rw [htop]; trivial
        have hmap : ⨆ i, V i = (⨆ i, U i).comap e.toLinearMap := by
          apply le_antisymm
          · exact iSup_le fun i => Submodule.comap_mono (le_iSup U i)
          · intro a ha
            have : e a ∈ (⨆ i, V i).map e.toLinearMap := by
              rw [Submodule.map_iSup]
              have hEq : ∀ i, (V i).map e.toLinearMap = U i := fun i => by
                ext y; simp [V]
              simpa [hEq] using ha
            obtain ⟨b, hb, hbe⟩ := this
            exact (e.injective hbe) ▸ hb
        rw [hmap]
        exact hmem
      · rw [iSupIndep_def] at hindep ⊢
        intro i
        rw [disjoint_iff]
        ext x
        simp only [Submodule.mem_inf, Submodule.mem_bot]
        constructor
        · rintro ⟨hx1, hx2⟩
          have he1 : e x ∈ U i := hx1
          have he2 : e x ∈ ⨆ (j : Fin k) (_ : j ≠ i), U j := by
            have hle : (⨆ (j : Fin k) (_ : j ≠ i), V j) ≤
                (⨆ (j : Fin k) (_ : j ≠ i), U j).comap e.toLinearMap :=
              iSup₂_le fun j hj => Submodule.comap_mono (le_iSup₂ (f := fun j _ => U j) j hj)
            exact hle hx2
          have h0 : e x = 0 := by
            have hdisj := hindep i
            rw [disjoint_iff] at hdisj
            have : e x ∈ U i ⊓ ⨆ (j : Fin k) (_ : j ≠ i), U j := ⟨he1, he2⟩
            rwa [hdisj, Submodule.mem_bot] at this
          exact e.injective (by simpa using h0)
        · rintro rfl; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
      · intro v hv
        obtain ⟨i, hi⟩ := hcov (e v) (Finset.mem_image_of_mem _ hv)
        exact ⟨i, hi⟩
    · rintro ⟨U, hne, htop, hindep, hcov⟩
      let V : Fin k → Submodule ℝ (Fin d' → ℝ) := fun i => (U i).map e.toLinearMap
      refine ⟨V, ?_, ?_, ?_, ?_⟩
      · intro i hbot
        apply hne i
        ext x
        simp only [Submodule.mem_bot]
        constructor
        · intro hx
          have hmem : e x ∈ V i := Submodule.mem_map_of_mem hx
          rw [hbot, Submodule.mem_bot] at hmem
          exact e.injective (by simpa using hmem)
        · rintro rfl; exact Submodule.zero_mem _
      · rw [← Submodule.map_iSup, htop]
        ext y
        simp only [Submodule.mem_map, Submodule.mem_top, true_and, iff_true]
        exact ⟨e.symm y, e.apply_symm_apply y⟩
      · rw [iSupIndep_def] at hindep ⊢
        intro i
        rw [disjoint_iff]
        ext y
        simp only [Submodule.mem_inf, Submodule.mem_bot]
        constructor
        · rintro ⟨⟨x1, hx1, rfl⟩, hy2⟩
          have hmap : (⨆ (j : Fin k) (_ : j ≠ i), V j) =
              (⨆ (j : Fin k) (_ : j ≠ i), U j).map e.toLinearMap := by
            simp [V, Submodule.map_iSup]
          rw [hmap] at hy2
          obtain ⟨x2, hx2, hxe⟩ := hy2
          have hEq : x2 = x1 := e.injective hxe
          subst hEq
          have hdisj := hindep i
          rw [disjoint_iff] at hdisj
          have h0 : x2 = 0 := by
            have : x2 ∈ U i ⊓ ⨆ (j : Fin k) (_ : j ≠ i), U j := ⟨hx1, hx2⟩
            rwa [hdisj, Submodule.mem_bot] at this
          simp [h0]
        · rintro rfl; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
      · intro y hy
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨i, hi⟩ := hcov v hv
        exact ⟨i, Submodule.mem_map_of_mem hi⟩
  simp [freeSumRank, hset]

/-- Splitting a `k ≥ 2` decomposition into two nontrivial complementary subspaces covering `P.verts`. -/
theorem exists_compl_of_hasFreeSumDecomp {d k : ℕ} {P : CenteredPolytope d}
    (hk : 2 ≤ k) (h : HasFreeSumDecomp P k) :
    ∃ U W : Submodule ℝ (Fin d → ℝ),
      U ≠ ⊥ ∧ W ≠ ⊥ ∧ IsCompl U W ∧ ∀ v ∈ P.verts, v ∈ U ∨ v ∈ W := by
  obtain ⟨F, hne, htop, hindep, hcov⟩ := h
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have h10 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  let U : Submodule ℝ (Fin d → ℝ) := F i0
  let W : Submodule ℝ (Fin d → ℝ) := ⨆ (j : Fin k) (_ : j ≠ i0), F j
  refine ⟨U, W, hne i0, ?_, ?_, ?_⟩
  · intro hWbot
    apply hne i1
    rw [eq_bot_iff, ← hWbot]
    exact le_iSup₂ (f := fun j _ => F j) i1 h10
  · rw [isCompl_iff]
    refine ⟨hindep i0, ?_⟩
    rw [codisjoint_iff]
    apply le_antisymm le_top
    rw [← htop, iSup_le_iff]
    intro j
    by_cases hj : j = i0
    · subst hj; exact le_sup_left
    · exact le_trans (le_iSup₂ (f := fun i _ => F i) j hj) le_sup_right
  · intro v hv
    obtain ⟨j, hj⟩ := hcov v hv
    by_cases hj0 : j = i0
    · subst hj0; exact Or.inl hj
    · exact Or.inr (le_iSup₂ (f := fun i _ => F i) j hj0 hj)

end FreeSumRankDef

section Property1FreeSum

/-- **Property (1) of Question 3.13**: `freeSumRank (P ⊕ Q) = freeSumRank P + freeSumRank Q`. -/
theorem freeSumRank_freeSum {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e)
    (P : CenteredPolytope d) (Q : CenteredPolytope e) :
    freeSumRank (freeSum P Q) = freeSumRank P + freeSumRank Q := by
  apply le_antisymm
  · -- Upper bound: any decomposition `U : Fin k → Submodule` of `P ⊕ Q` refines into `P`-parts and `Q`-parts.
    set k := freeSumRank (freeSum P Q)
    have hk : HasFreeSumDecomp (freeSum P Q) k := hasFreeSumDecomp_freeSumRank (by omega) (freeSum P Q)
    obtain ⟨U, hne, htop, hindep, hcov⟩ := hk
    let L : Submodule ℝ (Fin (d + e) → ℝ) := LinearMap.range (inlVec d e)
    let R : Submodule ℝ (Fin (d + e) → ℝ) := LinearMap.range (inrVec d e)
    have hLR : IsCompl L R := isCompl_range_inl_inr d e
    -- Every `U i` is generated by its vertices from `P` and `Q`, hence splits as `(U i ⊓ L) ⊔ (U i ⊓ R)`.
    have hsplit : ∀ i : Fin k, U i = (U i ⊓ L) ⊔ (U i ⊓ R) := by
      intro i
      apply le_antisymm
      · -- Show `U i ≤ (U i ⊓ L) ⊔ (U i ⊓ R)` by showing `⊤ ≤ ⨆ j, ((U j ⊓ L) ⊔ (U j ⊓ R))` and using independence.
        let B : Fin k → Submodule ℝ (Fin (d + e) → ℝ) := fun j => (U j ⊓ L) ⊔ (U j ⊓ R)
        have hBle : ∀ j, B j ≤ U j := fun j => sup_le inf_le_left inf_le_left
        have hBtop : ⨆ j, B j = ⊤ := by
          rw [eq_top_iff, ← (freeSum P Q).span_eq_top, Submodule.span_le]
          intro v hv
          obtain ⟨j, hj⟩ := hcov v (Finset.mem_coe.mp hv)
          refine le_iSup B j ?_
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hv1 | hv2
          · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv1
            exact Submodule.mem_sup_left ⟨hj, ⟨p, rfl⟩⟩
          · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv2
            exact Submodule.mem_sup_right ⟨hj, ⟨q, rfl⟩⟩
        intro x hx
        have hx_sup : x ∈ ⨆ j, B j := by rw [hBtop]; trivial
        -- Decompose `x = b_i + y` with `b_i ∈ B i` and `y ∈ ⨆ j ≠ i, B j`.
        have hdecomp : ⨆ j, B j = B i ⊔ ⨆ (j : Fin k) (_ : j ≠ i), B j := by
          apply le_antisymm
          · rw [iSup_le_iff]
            intro j
            by_cases hj : j = i
            · subst hj; exact le_sup_left
            · exact le_trans (le_iSup₂ (f := fun m _ => B m) j hj) le_sup_right
          · exact sup_le (le_iSup B i) (iSup₂_le fun j _ => le_iSup B j)
        rw [hdecomp, Submodule.mem_sup] at hx_sup
        obtain ⟨b, hb, y, hy, hby⟩ := hx_sup
        have hyU : y ∈ ⨆ (j : Fin k) (_ : j ≠ i), U j :=
          (iSup₂_le fun j hj => le_trans (hBle j) (le_iSup₂ (f := fun m _ => U m) j hj)) hy
        have hsub : x - b ∈ U i := Submodule.sub_mem _ hx (hBle i hb)
        have hsub_eq : x - b = y := by rw [← hby]; abel
        have hy0 : y = 0 := by
          have hdisj := hindep i
          rw [disjoint_iff] at hdisj
          have : y ∈ U i ⊓ ⨆ (j : Fin k) (_ : j ≠ i), U j := ⟨hsub_eq ▸ hsub, hyU⟩
          rwa [hdisj, Submodule.mem_bot] at this
        have hxb : x = b := by rw [← hby, hy0, add_zero]
        exact hxb ▸ hb
      · exact sup_le inf_le_left inf_le_left
    -- Collect indices where the `P`-part (resp. `Q`-part) is nontrivial.
    classical
    let SP : Finset (Fin k) := Finset.univ.filter (fun i => U i ⊓ L ≠ ⊥)
    let SQ : Finset (Fin k) := Finset.univ.filter (fun i => U i ⊓ R ≠ ⊥)
    have hcover_idx : ∀ i : Fin k, i ∈ SP ∨ i ∈ SQ := by
      intro i
      by_contra hneither
      push Not at hneither
      simp only [SP, SQ, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hneither
      apply hne i
      rw [hsplit i, hneither.1, hneither.2, bot_sup_eq]
    have hk_le : k ≤ SP.card + SQ.card := by
      calc k = (Finset.univ : Finset (Fin k)).card := by simp
        _ ≤ (SP ∪ SQ).card := Finset.card_le_card (fun i _ => Finset.mem_union.mpr (hcover_idx i))
        _ ≤ SP.card + SQ.card := Finset.card_union_le SP SQ
    -- `SP` gives a `HasFreeSumDecomp P SP.card`.
    have hP_le : SP.card ≤ freeSumRank P := by
      apply le_csSup (bddAbove_hasFreeSumDecomp P)
      let eP : Fin SP.card ≃ SP := (Fintype.equivFinOfCardEq (Fintype.card_coe SP)).symm
      let UP : Fin SP.card → Submodule ℝ (Fin d → ℝ) :=
        fun j => (U (eP j).1).comap (inlVec d e)
      refine ⟨UP, ?_, ?_, ?_, ?_⟩
      · intro j hbot
        have hneL : U (eP j).1 ⊓ L ≠ ⊥ := (Finset.mem_filter.mp (eP j).2).2
        apply hneL
        rw [eq_bot_iff]
        rintro z ⟨hzU, ⟨p, rfl⟩⟩
        have hp : p ∈ UP j := hzU
        rw [hbot, Submodule.mem_bot] at hp
        simp [hp]
      · rw [eq_top_iff, ← P.span_eq_top, Submodule.span_le]
        intro p hp
        obtain ⟨i, hi⟩ := hcov (inlVec d e p) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
        have hiSP : i ∈ SP := by
          simp only [SP, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hbot
          have hmem : inlVec d e p ∈ U i ⊓ L := ⟨hi, ⟨p, rfl⟩⟩
          rw [hbot, Submodule.mem_bot] at hmem
          exact P.zero_not_mem ((inlVec_injective d e (hmem.trans (map_zero _).symm)) ▸ hp)
        let j : Fin SP.card := eP.symm ⟨i, hiSP⟩
        have hj : (eP j).1 = i := by simp [j]
        exact le_iSup UP j (by simpa [UP, hj] using hi)
      · rw [iSupIndep_def]
        intro j
        rw [disjoint_iff]
        ext p
        simp only [Submodule.mem_inf, Submodule.mem_bot]
        constructor
        · rintro ⟨hp1, hp2⟩
          have h1 : inlVec d e p ∈ U (eP j).1 := hp1
          have h2 : inlVec d e p ∈ ⨆ (i : Fin k) (_ : i ≠ (eP j).1), U i := by
            have hle : (⨆ (j' : Fin SP.card) (_ : j' ≠ j), UP j') ≤
                (⨆ (i : Fin k) (_ : i ≠ (eP j).1), U i).comap (inlVec d e) := by
              refine iSup₂_le fun j' hj' => ?_
              have hne_idx : (eP j').1 ≠ (eP j).1 := fun h => hj' (eP.injective (Subtype.ext h))
              exact Submodule.comap_mono (le_iSup₂ (f := fun i _ => U i) (eP j').1 hne_idx)
            exact hle hp2
          have hdisj := hindep (eP j).1
          rw [disjoint_iff] at hdisj
          have h0 : inlVec d e p = 0 := by
            have : inlVec d e p ∈ U (eP j).1 ⊓ ⨆ (i : Fin k) (_ : i ≠ (eP j).1), U i := ⟨h1, h2⟩
            rwa [hdisj, Submodule.mem_bot] at this
          exact inlVec_injective d e (by simpa using h0)
        · rintro rfl; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
      · intro p hp
        obtain ⟨i, hi⟩ := hcov (inlVec d e p) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
        have hiSP : i ∈ SP := by
          simp only [SP, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hbot
          have hmem : inlVec d e p ∈ U i ⊓ L := ⟨hi, ⟨p, rfl⟩⟩
          rw [hbot, Submodule.mem_bot] at hmem
          exact P.zero_not_mem ((inlVec_injective d e (hmem.trans (map_zero _).symm)) ▸ hp)
        refine ⟨eP.symm ⟨i, hiSP⟩, ?_⟩
        simpa [UP] using hi
    -- Symmetrically, `SQ` gives `SQ.card ≤ freeSumRank Q`.
    have hQ_le : SQ.card ≤ freeSumRank Q := by
      apply le_csSup (bddAbove_hasFreeSumDecomp Q)
      let eQ : Fin SQ.card ≃ SQ := (Fintype.equivFinOfCardEq (Fintype.card_coe SQ)).symm
      let UQ : Fin SQ.card → Submodule ℝ (Fin e → ℝ) :=
        fun j => (U (eQ j).1).comap (inrVec d e)
      refine ⟨UQ, ?_, ?_, ?_, ?_⟩
      · intro j hbot
        have hneR : U (eQ j).1 ⊓ R ≠ ⊥ := (Finset.mem_filter.mp (eQ j).2).2
        apply hneR
        rw [eq_bot_iff]
        rintro z ⟨hzU, ⟨q, rfl⟩⟩
        have hq : q ∈ UQ j := hzU
        rw [hbot, Submodule.mem_bot] at hq
        simp [hq]
      · rw [eq_top_iff, ← Q.span_eq_top, Submodule.span_le]
        intro q hq
        obtain ⟨i, hi⟩ := hcov (inrVec d e q) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
        have hiSQ : i ∈ SQ := by
          simp only [SQ, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hbot
          have hmem : inrVec d e q ∈ U i ⊓ R := ⟨hi, ⟨q, rfl⟩⟩
          rw [hbot, Submodule.mem_bot] at hmem
          exact Q.zero_not_mem ((inrVec_injective d e (hmem.trans (map_zero _).symm)) ▸ hq)
        let j : Fin SQ.card := eQ.symm ⟨i, hiSQ⟩
        have hj : (eQ j).1 = i := by simp [j]
        exact le_iSup UQ j (by simpa [UQ, hj] using hi)
      · rw [iSupIndep_def]
        intro j
        rw [disjoint_iff]
        ext q
        simp only [Submodule.mem_inf, Submodule.mem_bot]
        constructor
        · rintro ⟨hq1, hq2⟩
          have h1 : inrVec d e q ∈ U (eQ j).1 := hq1
          have h2 : inrVec d e q ∈ ⨆ (i : Fin k) (_ : i ≠ (eQ j).1), U i := by
            have hle : (⨆ (j' : Fin SQ.card) (_ : j' ≠ j), UQ j') ≤
                (⨆ (i : Fin k) (_ : i ≠ (eQ j).1), U i).comap (inrVec d e) := by
              refine iSup₂_le fun j' hj' => ?_
              have hne_idx : (eQ j').1 ≠ (eQ j).1 := fun h => hj' (eQ.injective (Subtype.ext h))
              exact Submodule.comap_mono (le_iSup₂ (f := fun i _ => U i) (eQ j').1 hne_idx)
            exact hle hq2
          have hdisj := hindep (eQ j).1
          rw [disjoint_iff] at hdisj
          have h0 : inrVec d e q = 0 := by
            have : inrVec d e q ∈ U (eQ j).1 ⊓ ⨆ (i : Fin k) (_ : i ≠ (eQ j).1), U i := ⟨h1, h2⟩
            rwa [hdisj, Submodule.mem_bot] at this
          exact inrVec_injective d e (by simpa using h0)
        · rintro rfl; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
      · intro q hq
        obtain ⟨i, hi⟩ := hcov (inrVec d e q) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
        have hiSQ : i ∈ SQ := by
          simp only [SQ, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hbot
          have hmem : inrVec d e q ∈ U i ⊓ R := ⟨hi, ⟨q, rfl⟩⟩
          rw [hbot, Submodule.mem_bot] at hmem
          exact Q.zero_not_mem ((inrVec_injective d e (hmem.trans (map_zero _).symm)) ▸ hq)
        refine ⟨eQ.symm ⟨i, hiSQ⟩, ?_⟩
        simpa [UQ] using hi
    omega
  · -- Lower bound: concatenate optimal decompositions of `P` and `Q`.
    obtain ⟨UP, hUP_ne, hUP_top, hUP_indep, hUP_cov⟩ := hasFreeSumDecomp_freeSumRank hd P
    obtain ⟨UQ, hUQ_ne, hUQ_top, hUQ_indep, hUQ_cov⟩ := hasFreeSumDecomp_freeSumRank he Q
    apply le_csSup (bddAbove_hasFreeSumDecomp (freeSum P Q))
    let F : Fin (freeSumRank P + freeSumRank Q) → Submodule ℝ (Fin (d + e) → ℝ) :=
      Fin.addCases (fun i => (UP i).map (inlVec d e)) (fun j => (UQ j).map (inrVec d e))
    refine ⟨F, ?_, ?_, ?_, ?_⟩
    · intro idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · simp only [F, Fin.addCases_left]
        intro hbot
        apply hUP_ne i
        rw [eq_bot_iff]
        intro x hx
        have hmem : inlVec d e x ∈ (UP i).map (inlVec d e) := Submodule.mem_map_of_mem hx
        rw [hbot, Submodule.mem_bot] at hmem
        exact (Submodule.mem_bot ℝ).mpr (inlVec_injective d e (hmem.trans (map_zero _).symm))
      · simp only [F, Fin.addCases_right]
        intro hbot
        apply hUQ_ne j
        rw [eq_bot_iff]
        intro y hy
        have hmem : inrVec d e y ∈ (UQ j).map (inrVec d e) := Submodule.mem_map_of_mem hy
        rw [hbot, Submodule.mem_bot] at hmem
        exact (Submodule.mem_bot ℝ).mpr (inrVec_injective d e (hmem.trans (map_zero _).symm))
    · rw [eq_top_iff]
      intro z _
      rw [vec_decomp d e z]
      apply Submodule.add_mem
      · have hx : fstVec d e z ∈ ⨆ i, UP i := by rw [hUP_top]; trivial
        have hmap : inlVec d e (fstVec d e z) ∈ ⨆ i, (UP i).map (inlVec d e) := by
          rw [← Submodule.map_iSup]
          exact Submodule.mem_map_of_mem hx
        have hle : (⨆ i, (UP i).map (inlVec d e)) ≤ ⨆ m, F m :=
          iSup_le fun i => by
            simpa [F, Fin.addCases_left] using le_iSup F (Fin.castAdd (freeSumRank Q) i)
        exact hle hmap
      · have hy : sndVec d e z ∈ ⨆ j, UQ j := by rw [hUQ_top]; trivial
        have hmap : inrVec d e (sndVec d e z) ∈ ⨆ j, (UQ j).map (inrVec d e) := by
          rw [← Submodule.map_iSup]
          exact Submodule.mem_map_of_mem hy
        have hle : (⨆ j, (UQ j).map (inrVec d e)) ≤ ⨆ m, F m :=
          iSup_le fun j => by
            simpa [F, Fin.addCases_right] using le_iSup F (Fin.natAdd (freeSumRank P) j)
        exact hle hmap
    · rw [iSupIndep_def]
      intro idx
      rw [disjoint_iff]
      ext z
      simp only [Submodule.mem_inf, Submodule.mem_bot]
      constructor
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
        · rintro ⟨hz1, hz2⟩
          simp only [F, Fin.addCases_left] at hz1
          obtain ⟨x, hx, rfl⟩ := hz1
          have hle : (⨆ (m : Fin (freeSumRank P + freeSumRank Q))
              (_ : m ≠ Fin.castAdd (freeSumRank Q) i), F m) ≤
              ((⨆ (i' : Fin (freeSumRank P)) (_ : i' ≠ i), UP i').map (inlVec d e)) ⊔
                LinearMap.range (inrVec d e) := by
            refine iSup₂_le fun m => Fin.addCases (fun i' hne_m => ?_) (fun j' _ => ?_) m
            · have hi' : i' ≠ i := fun h => hne_m (by rw [h])
              simp only [F, Fin.addCases_left]
              exact le_trans (Submodule.map_mono (le_iSup₂ (f := fun a _ => UP a) i' hi')) le_sup_left
            · simp only [F, Fin.addCases_right]
              rintro w ⟨y, _, hy⟩
              exact Submodule.mem_sup_right ⟨y, hy⟩
          have hmem := hle hz2
          rw [Submodule.mem_sup] at hmem
          obtain ⟨_, ⟨x', hx', rfl⟩, _, ⟨y, rfl⟩, hxy⟩ := hmem
          have hx_eq : x' = x := by
            have := congrArg (fstVec d e) hxy
            simpa using this
          subst hx_eq
          have hdisj := hUP_indep i
          rw [disjoint_iff] at hdisj
          have hx0 : x' = 0 := by
            have : x' ∈ UP i ⊓ ⨆ (i' : Fin (freeSumRank P)) (_ : i' ≠ i), UP i' := ⟨hx, hx'⟩
            rwa [hdisj, Submodule.mem_bot] at this
          simp [hx0]
        · rintro ⟨hz1, hz2⟩
          simp only [F, Fin.addCases_right] at hz1
          obtain ⟨y, hy, rfl⟩ := hz1
          have hle : (⨆ (m : Fin (freeSumRank P + freeSumRank Q))
              (_ : m ≠ Fin.natAdd (freeSumRank P) j), F m) ≤
              LinearMap.range (inlVec d e) ⊔
                ((⨆ (j' : Fin (freeSumRank Q)) (_ : j' ≠ j), UQ j').map (inrVec d e)) := by
            refine iSup₂_le fun m => Fin.addCases (fun i' _ => ?_) (fun j' hne_m => ?_) m
            · simp only [F, Fin.addCases_left]
              rintro w ⟨x, _, hx⟩
              exact Submodule.mem_sup_left ⟨x, hx⟩
            · have hj' : j' ≠ j := fun h => hne_m (by rw [h])
              simp only [F, Fin.addCases_right]
              exact le_trans (Submodule.map_mono (le_iSup₂ (f := fun a _ => UQ a) j' hj')) le_sup_right
          have hmem := hle hz2
          rw [Submodule.mem_sup] at hmem
          obtain ⟨_, ⟨x, rfl⟩, _, ⟨y', hy', rfl⟩, hxy⟩ := hmem
          have hy_eq : y' = y := by
            have := congrArg (sndVec d e) hxy
            simpa using this
          subst hy_eq
          have hdisj := hUQ_indep j
          rw [disjoint_iff] at hdisj
          have hy0 : y' = 0 := by
            have : y' ∈ UQ j ⊓ ⨆ (j' : Fin (freeSumRank Q)) (_ : j' ≠ j), UQ j' := ⟨hy, hy'⟩
            rwa [hdisj, Submodule.mem_bot] at this
          simp [hy0]
      · rintro rfl; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    · intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz1
        obtain ⟨i, hi⟩ := hUP_cov p hp
        refine ⟨Fin.castAdd (freeSumRank Q) i, ?_⟩
        simp only [F, Fin.addCases_left]
        exact Submodule.mem_map_of_mem hi
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz2
        obtain ⟨j, hj⟩ := hUQ_cov q hq
        refine ⟨Fin.natAdd (freeSumRank P) j, ?_⟩
        simp only [F, Fin.addCases_right]
        exact Submodule.mem_map_of_mem hj

end Property1FreeSum

section Property2CartProd

private theorem cartProd_no_monochrome_row {d e : ℕ}
    (P : CenteredPolytope d) (Q : CenteredPolytope e)
    (he : 1 ≤ e)
    (U W : Submodule ℝ (Fin (d + e) → ℝ)) (hW : W ≠ ⊥) (hUW : IsCompl U W)
    (hcov : ∀ p ∈ P.verts, ∀ q ∈ Q.verts, Fin.append p q ∈ U ∨ Fin.append p q ∈ W)
    (p₀ : Fin d → ℝ) (_hp₀ : p₀ ∈ P.verts)
    (hrow : ∀ q ∈ Q.verts, Fin.append p₀ q ∈ U) : False := by
  obtain ⟨wQ, _, hwQ_sum, hwQ_zero⟩ := Q.strict_pos_zero
  -- `(p₀, 0) ∈ U` since `0 = ∑ wQ q • q`.
  have hp0_mem : inlVec d e p₀ ∈ U := by
    have hcomb : ∑ q ∈ Q.verts, wQ q • Fin.append p₀ q = inlVec d e p₀ := by
      calc ∑ q ∈ Q.verts, wQ q • Fin.append p₀ q
          = ∑ q ∈ Q.verts, (wQ q • inlVec d e p₀ + inrVec d e (wQ q • q)) := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [← inlVec_add_inrVec, smul_add, map_smul]
        _ = (∑ q ∈ Q.verts, wQ q) • inlVec d e p₀ + inrVec d e (∑ q ∈ Q.verts, wQ q • q) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_smul, map_sum]
        _ = inlVec d e p₀ := by rw [hwQ_sum, one_smul, hwQ_zero, map_zero, add_zero]
    rw [← hcomb]
    exact Submodule.sum_mem U fun q hq => Submodule.smul_mem U _ (hrow q hq)
  -- Hence `(0, q) ∈ U` for every `q ∈ Q.verts`.
  have hq_mem : ∀ q ∈ Q.verts, inrVec d e q ∈ U := by
    intro q hq
    have heq : inrVec d e q = Fin.append p₀ q - inlVec d e p₀ := by
      rw [← inlVec_add_inrVec, add_sub_cancel_left]
    rw [heq]
    exact Submodule.sub_mem U (hrow q hq) hp0_mem
  -- Pick two distinct `q₁ ≠ q₂ ∈ Q.verts` (exists since `Q.verts.card ≥ e + 1 ≥ 2`).
  have hcardQ : 2 ≤ Q.verts.card := by have := Q.card_verts_ge; omega
  obtain ⟨q₁, hq₁, q₂, hq₂, hq12⟩ := Finset.one_lt_card.mp (by omega : 1 < Q.verts.card)
  have hdiffU : inrVec d e (q₂ - q₁) ∈ U := by
    rw [map_sub]; exact Submodule.sub_mem U (hq_mem q₂ hq₂) (hq_mem q₁ hq₁)
  -- Show EVERY `(p, q) ∈ P.verts × Q.verts` lies in `U`.
  have hallU : ∀ p ∈ P.verts, ∀ q ∈ Q.verts, Fin.append p q ∈ U := by
    intro p hp
    have hpq1U : Fin.append p q₁ ∈ U := by
      rcases hcov p hp q₁ hq₁ with hU | hW1
      · exact hU
      · exfalso
        have hstep : Fin.append p q₂ = Fin.append p q₁ + inrVec d e (q₂ - q₁) := by
          rw [← inlVec_add_inrVec, ← inlVec_add_inrVec, map_sub]; abel
        rcases hcov p hp q₂ hq₂ with hU2 | hW2
        · have hpq1_in_U : Fin.append p q₁ ∈ U := by
            have : Fin.append p q₁ = Fin.append p q₂ - inrVec d e (q₂ - q₁) := by
              rw [hstep]; abel
            rw [this]; exact Submodule.sub_mem U hU2 hdiffU
          have h0 : Fin.append p q₁ = 0 := by
            have hdisj := hUW.disjoint
            rw [disjoint_iff] at hdisj
            have : Fin.append p q₁ ∈ U ⊓ W := ⟨hpq1_in_U, hW1⟩
            rwa [hdisj, Submodule.mem_bot] at this
          have hp0 : p = 0 := by
            have := congrArg (fstVec d e) h0
            rw [← inlVec_add_inrVec] at this; simpa using this
          exact P.zero_not_mem (hp0 ▸ hp)
        · have hdiffW : inrVec d e (q₂ - q₁) ∈ W := by
            have : inrVec d e (q₂ - q₁) = Fin.append p q₂ - Fin.append p q₁ := by
              rw [hstep]; abel
            rw [this]; exact Submodule.sub_mem W hW2 hW1
          have h0 : inrVec d e (q₂ - q₁) = 0 := by
            have hdisj := hUW.disjoint
            rw [disjoint_iff] at hdisj
            have : inrVec d e (q₂ - q₁) ∈ U ⊓ W := ⟨hdiffU, hdiffW⟩
            rwa [hdisj, Submodule.mem_bot] at this
          have hsub0 : q₂ - q₁ = 0 := inrVec_injective d e (by simpa using h0)
          exact hq12 (sub_eq_zero.mp hsub0).symm
    intro q hq
    have heq : Fin.append p q = Fin.append p q₁ + inrVec d e (q - q₁) := by
      rw [← inlVec_add_inrVec, ← inlVec_add_inrVec, map_sub]; abel
    rw [heq]
    exact Submodule.add_mem U hpq1U (by rw [map_sub]; exact Submodule.sub_mem U (hq_mem q hq) (hq_mem q₁ hq₁))
  -- Therefore `U = ⊤`, contradicting `W ≠ ⊥`.
  have hUtop : U = ⊤ := by
    rw [eq_top_iff, ← (cartProd P Q).span_eq_top, Submodule.span_le]
    intro z hz
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
    exact hallU p hp q hq
  apply hW
  have hdisj := hUW.disjoint
  rw [hUtop, disjoint_iff, top_inf_eq] at hdisj
  exact hdisj

private theorem cartProd_indecomp_of_left_ge_two {d e : ℕ} (hd : 2 ≤ d) (he : 1 ≤ e)
    (P : CenteredPolytope d) (Q : CenteredPolytope e) :
    freeSumRank (cartProd P Q) = 1 := by
  apply le_antisymm _ (one_le_freeSumRank (by omega) (cartProd P Q))
  by_contra hgt
  push Not at hgt
  have hge2 : 2 ≤ freeSumRank (cartProd P Q) := by omega
  obtain ⟨U, W, hU_ne, hW_ne, hUW, hcov_raw⟩ :=
    exists_compl_of_hasFreeSumDecomp hge2 (hasFreeSumDecomp_freeSumRank (by omega) (cartProd P Q))
  have hcov : ∀ p ∈ P.verts, ∀ q ∈ Q.verts, Fin.append p q ∈ U ∨ Fin.append p q ∈ W := by
    intro p hp q hq
    exact hcov_raw (Fin.append p q) (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)
  -- No row `{p} × Q` is monochrome in `U` or in `W`.
  have hno_rowU : ∀ p ∈ P.verts, ¬ ∀ q ∈ Q.verts, Fin.append p q ∈ U :=
    fun p hp h => cartProd_no_monochrome_row P Q he U W hW_ne hUW hcov p hp h
  have hno_rowW : ∀ p ∈ P.verts, ¬ ∀ q ∈ Q.verts, Fin.append p q ∈ W :=
    fun p hp h => cartProd_no_monochrome_row P Q he W U hU_ne hUW.symm
      (fun a ha b hb => (hcov a ha b hb).symm) p hp h
  -- Symmetry swap `swapEquiv : ℝ^(d+e) ≃ₗ ℝ^(e+d)` gives no monochrome column `P × {q}` either.
  let swapEquiv : (Fin (d + e) → ℝ) ≃ₗ[ℝ] (Fin (e + d) → ℝ) :=
    { toFun := fun z => Fin.append (sndVec d e z) (fstVec d e z)
      invFun := fun z => Fin.append (sndVec e d z) (fstVec e d z)
      map_add' := fun x y => by
        rw [← inlVec_add_inrVec, ← inlVec_add_inrVec, ← inlVec_add_inrVec]
        simp [map_add]; abel
      map_smul' := fun c x => by
        rw [← inlVec_add_inrVec, ← inlVec_add_inrVec]
        simp [map_smul, smul_add]
      left_inv := fun z => by
        dsimp only
        rw [← inlVec_add_inrVec]
        have h1 : sndVec e d (Fin.append (sndVec d e z) (fstVec d e z)) = fstVec d e z := by
          rw [← inlVec_add_inrVec]; simp
        have h2 : fstVec e d (Fin.append (sndVec d e z) (fstVec d e z)) = sndVec d e z := by
          rw [← inlVec_add_inrVec]; simp
        rw [h1, h2]
        exact (vec_decomp d e z).symm
      right_inv := fun z => by
        dsimp only
        rw [← inlVec_add_inrVec]
        have h1 : sndVec d e (Fin.append (sndVec e d z) (fstVec e d z)) = fstVec e d z := by
          rw [← inlVec_add_inrVec]; simp
        have h2 : fstVec d e (Fin.append (sndVec e d z) (fstVec e d z)) = sndVec e d z := by
          rw [← inlVec_add_inrVec]; simp
        rw [h1, h2]
        exact (vec_decomp e d z).symm }
  have hswap_app : ∀ p q, swapEquiv (Fin.append p q) = Fin.append q p := by
    intro p q
    change Fin.append (sndVec d e (Fin.append p q)) (fstVec d e (Fin.append p q)) = Fin.append q p
    have h1 : sndVec d e (Fin.append p q) = q := by rw [← inlVec_add_inrVec]; simp
    have h2 : fstVec d e (Fin.append p q) = p := by rw [← inlVec_add_inrVec]; simp
    rw [h1, h2]
  have hno_colU : ∀ q ∈ Q.verts, ¬ ∀ p ∈ P.verts, Fin.append p q ∈ U := by
    intro q hq hcol
    let U' : Submodule ℝ (Fin (e + d) → ℝ) := U.map swapEquiv.toLinearMap
    let W' : Submodule ℝ (Fin (e + d) → ℝ) := W.map swapEquiv.toLinearMap
    have hW'_ne : W' ≠ ⊥ := by
      intro hbot
      apply hW_ne
      rw [eq_bot_iff]
      intro z hz
      have hmem : swapEquiv z ∈ W' := Submodule.mem_map_of_mem hz
      rw [hbot, Submodule.mem_bot] at hmem
      exact (Submodule.mem_bot ℝ).mpr (swapEquiv.injective (hmem.trans (map_zero _).symm))
    have hU'W' : IsCompl U' W' := by
      rw [isCompl_iff]
      constructor
      · rw [disjoint_iff]; ext y; simp only [Submodule.mem_inf, Submodule.mem_bot, U', W', Submodule.mem_map]
        constructor
        · rintro ⟨⟨x1, hx1, rfl⟩, ⟨x2, hx2, hxe⟩⟩
          have : x2 = x1 := swapEquiv.injective hxe
          subst this
          have h0 : x2 = 0 := by
            have hd := hUW.disjoint; rw [disjoint_iff] at hd
            have : x2 ∈ U ⊓ W := ⟨hx1, hx2⟩
            rwa [hd, Submodule.mem_bot] at this
          simp [h0]
        · rintro rfl; exact ⟨⟨0, Submodule.zero_mem _, map_zero _⟩, ⟨0, Submodule.zero_mem _, map_zero _⟩⟩
      · rw [codisjoint_iff, ← Submodule.map_sup, hUW.sup_eq_top]
        ext y; simp only [Submodule.mem_map, Submodule.mem_top, true_and, iff_true]
        exact ⟨swapEquiv.symm y, swapEquiv.apply_symm_apply y⟩
    apply cartProd_no_monochrome_row Q P (by omega) U' W' hW'_ne hU'W'
    · intro b hb a ha
      rcases hcov a ha b hb with h1 | h2
      · exact Or.inl ⟨Fin.append a b, h1, hswap_app a b⟩
      · exact Or.inr ⟨Fin.append a b, h2, hswap_app a b⟩
    · exact hq
    · intro p hp
      exact ⟨Fin.append p q, hcol p hp, hswap_app p q⟩
  -- Now split on `Q.verts.card = 2` vs `Q.verts.card ≥ 3`.
  have hcardP : 3 ≤ P.verts.card := by have := P.card_verts_ge; omega
  have hcardQ : 2 ≤ Q.verts.card := by have := Q.card_verts_ge; omega
  by_cases hQ2 : Q.verts.card = 2
  · obtain ⟨q₁, q₂, hq12, hQeq⟩ := Finset.card_eq_two.mp hQ2
    have hq₁ : q₁ ∈ Q.verts := by rw [hQeq]; simp
    have hq₂ : q₂ ∈ Q.verts := by rw [hQeq]; simp
    -- Every `p ∈ P.verts` has `(p, q₁) ∈ U` XOR `(p, q₁) ∈ W`, and the opposite for `q₂`.
    classical
    let PU : Finset (Fin d → ℝ) := P.verts.filter (fun p => Fin.append p q₁ ∈ U)
    let PW : Finset (Fin d → ℝ) := P.verts.filter (fun p => Fin.append p q₁ ∈ W)
    have hPsub : P.verts ⊆ PU ∪ PW := by
      intro p hp
      rcases hcov p hp q₁ hq₁ with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h2⟩)
    have hcard_sum : 3 ≤ PU.card + PW.card :=
      le_trans hcardP (le_trans (Finset.card_le_card hPsub) (Finset.card_union_le PU PW))
    have hpair : ∀ (S : Finset (Fin d → ℝ)) (A B : Submodule ℝ (Fin (d + e) → ℝ)),
        Disjoint A B →
        (∀ p ∈ S, Fin.append p q₁ ∈ A ∧ Fin.append p q₂ ∈ B) → S.card ≤ 1 := by
      intro S A B hAB hS
      rw [Finset.card_le_one]
      intro p₁ hp₁ p₂ hp₂
      have hA : inlVec d e (p₁ - p₂) ∈ A := by
        have heq : inlVec d e (p₁ - p₂) = Fin.append p₁ q₁ - Fin.append p₂ q₁ := by
          rw [← inlVec_add_inrVec, ← inlVec_add_inrVec, map_sub]; abel
        rw [heq]; exact Submodule.sub_mem A (hS p₁ hp₁).1 (hS p₂ hp₂).1
      have hB : inlVec d e (p₁ - p₂) ∈ B := by
        have heq : inlVec d e (p₁ - p₂) = Fin.append p₁ q₂ - Fin.append p₂ q₂ := by
          rw [← inlVec_add_inrVec, ← inlVec_add_inrVec, map_sub]; abel
        rw [heq]; exact Submodule.sub_mem B (hS p₁ hp₁).2 (hS p₂ hp₂).2
      rw [disjoint_iff] at hAB
      have h0 : inlVec d e (p₁ - p₂) = 0 := by
        have : inlVec d e (p₁ - p₂) ∈ A ⊓ B := ⟨hA, hB⟩
        rwa [hAB, Submodule.mem_bot] at this
      exact sub_eq_zero.mp (inlVec_injective d e (by simpa using h0))
    have hPU_le : PU.card ≤ 1 := by
      refine hpair PU U W hUW.disjoint fun p hp => ?_
      obtain ⟨hpP, hpU⟩ := Finset.mem_filter.mp hp
      refine ⟨hpU, ?_⟩
      rcases hcov p hpP q₂ hq₂ with hU2 | hW2
      · exfalso
        apply hno_rowU p hpP
        intro q hq
        rw [hQeq, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact hpU
        · exact hU2
      · exact hW2
    have hPW_le : PW.card ≤ 1 := by
      refine hpair PW W U hUW.disjoint.symm fun p hp => ?_
      obtain ⟨hpP, hpW⟩ := Finset.mem_filter.mp hp
      refine ⟨hpW, ?_⟩
      rcases hcov p hpP q₂ hq₂ with hU2 | hW2
      · exact hU2
      · exfalso
        apply hno_rowW p hpP
        intro q hq
        rw [hQeq, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact hpW
        · exact hW2
    omega
  · -- Case `Q.verts.card ≥ 3`: pick `p₁ ∈ P.verts`; by pigeonhole two `q₁ ≠ q₂ ∈ Q.verts` share `U` or `W`.
    have hcardQ3 : 3 ≤ Q.verts.card := by omega
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < P.verts.card)
    classical
    let QU : Finset (Fin e → ℝ) := Q.verts.filter (fun q => Fin.append p₁ q ∈ U)
    let QW : Finset (Fin e → ℝ) := Q.verts.filter (fun q => Fin.append p₁ q ∈ W)
    have hQsub : Q.verts ⊆ QU ∪ QW := by
      intro q hq
      rcases hcov p₁ hp₁ q hq with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h2⟩)
    have hsumQ : 3 ≤ QU.card + QW.card :=
      le_trans hcardQ3 (le_trans (Finset.card_le_card hQsub) (Finset.card_union_le QU QW))
    have hcol_contra : ∀ (A B : Submodule ℝ (Fin (d + e) → ℝ)),
        Disjoint A B →
        (∀ p ∈ P.verts, ∀ q ∈ Q.verts, Fin.append p q ∈ A ∨ Fin.append p q ∈ B) →
        (∀ q ∈ Q.verts, ¬ ∀ p ∈ P.verts, Fin.append p q ∈ A) →
        ∀ q₁ ∈ Q.verts, ∀ q₂ ∈ Q.verts, q₁ ≠ q₂ →
        Fin.append p₁ q₁ ∈ A → Fin.append p₁ q₂ ∈ A → False := by
      intro A B hAB hcovAB hnoColA q₁ hq₁ q₂ hq₂ hq12 h1A h2A
      have hdiffA : inrVec d e (q₂ - q₁) ∈ A := by
        have heq : inrVec d e (q₂ - q₁) = Fin.append p₁ q₂ - Fin.append p₁ q₁ := by
          rw [← inlVec_add_inrVec, ← inlVec_add_inrVec, map_sub]; abel
        rw [heq]; exact Submodule.sub_mem A h2A h1A
      apply hnoColA q₁ hq₁
      intro p hp
      rcases hcovAB p hp q₁ hq₁ with hA | hB1
      · exact hA
      · exfalso
        have hstep : Fin.append p q₂ = Fin.append p q₁ + inrVec d e (q₂ - q₁) := by
          rw [← inlVec_add_inrVec, ← inlVec_add_inrVec, map_sub]; abel
        rcases hcovAB p hp q₂ hq₂ with hA2 | hB2
        · have hpq1A : Fin.append p q₁ ∈ A := by
            have : Fin.append p q₁ = Fin.append p q₂ - inrVec d e (q₂ - q₁) := by rw [hstep]; abel
            rw [this]; exact Submodule.sub_mem A hA2 hdiffA
          rw [disjoint_iff] at hAB
          have h0 : Fin.append p q₁ = 0 := by
            have : Fin.append p q₁ ∈ A ⊓ B := ⟨hpq1A, hB1⟩
            rwa [hAB, Submodule.mem_bot] at this
          have hp0 : p = 0 := by
            have := congrArg (fstVec d e) h0
            rw [← inlVec_add_inrVec] at this; simpa using this
          exact P.zero_not_mem (hp0 ▸ hp)
        · have hdiffB : inrVec d e (q₂ - q₁) ∈ B := by
            have : inrVec d e (q₂ - q₁) = Fin.append p q₂ - Fin.append p q₁ := by rw [hstep]; abel
            rw [this]; exact Submodule.sub_mem B hB2 hB1
          rw [disjoint_iff] at hAB
          have h0 : inrVec d e (q₂ - q₁) = 0 := by
            have : inrVec d e (q₂ - q₁) ∈ A ⊓ B := ⟨hdiffA, hdiffB⟩
            rwa [hAB, Submodule.mem_bot] at this
          exact hq12 (sub_eq_zero.mp (inrVec_injective d e (by simpa using h0))).symm
    have hno_colW : ∀ q ∈ Q.verts, ¬ ∀ p ∈ P.verts, Fin.append p q ∈ W := by
      intro q hq hcol
      let W' : Submodule ℝ (Fin (e + d) → ℝ) := W.map swapEquiv.toLinearMap
      let U' : Submodule ℝ (Fin (e + d) → ℝ) := U.map swapEquiv.toLinearMap
      have hU'_ne : U' ≠ ⊥ := by
        intro hbot
        apply hU_ne
        rw [eq_bot_iff]
        intro z hz
        have hmem : swapEquiv z ∈ U' := Submodule.mem_map_of_mem hz
        rw [hbot, Submodule.mem_bot] at hmem
        exact (Submodule.mem_bot ℝ).mpr (swapEquiv.injective (hmem.trans (map_zero _).symm))
      have hW'U' : IsCompl W' U' := by
        rw [isCompl_iff]
        constructor
        · rw [disjoint_iff]; ext y; simp only [Submodule.mem_inf, Submodule.mem_bot, U', W', Submodule.mem_map]
          constructor
          · rintro ⟨⟨x1, hx1, rfl⟩, ⟨x2, hx2, hxe⟩⟩
            have : x2 = x1 := swapEquiv.injective hxe
            subst this
            have h0 : x2 = 0 := by
              have hd := hUW.disjoint.symm; rw [disjoint_iff] at hd
              have : x2 ∈ W ⊓ U := ⟨hx1, hx2⟩
              rwa [hd, Submodule.mem_bot] at this
            simp [h0]
          · rintro rfl; exact ⟨⟨0, Submodule.zero_mem _, map_zero _⟩, ⟨0, Submodule.zero_mem _, map_zero _⟩⟩
        · rw [codisjoint_iff, ← Submodule.map_sup, hUW.symm.sup_eq_top]
          ext y; simp only [Submodule.mem_map, Submodule.mem_top, true_and, iff_true]
          exact ⟨swapEquiv.symm y, swapEquiv.apply_symm_apply y⟩
      apply cartProd_no_monochrome_row Q P (by omega) W' U' hU'_ne hW'U'
      · intro b hb a ha
        rcases hcov a ha b hb with h1 | h2
        · exact Or.inr ⟨Fin.append a b, h1, hswap_app a b⟩
        · exact Or.inl ⟨Fin.append a b, h2, hswap_app a b⟩
      · exact hq
      · intro p hp
        exact ⟨Fin.append p q, hcol p hp, hswap_app p q⟩
    by_cases hQU2 : 2 ≤ QU.card
    · obtain ⟨q₁, hq₁, q₂, hq₂, hq12⟩ := Finset.one_lt_card.mp (by omega : 1 < QU.card)
      exact hcol_contra U W hUW.disjoint hcov hno_colU q₁ (Finset.mem_filter.mp hq₁).1
        q₂ (Finset.mem_filter.mp hq₂).1 hq12
        (Finset.mem_filter.mp hq₁).2 (Finset.mem_filter.mp hq₂).2
    · have hQW2 : 2 ≤ QW.card := by omega
      obtain ⟨q₁, hq₁, q₂, hq₂, hq12⟩ := Finset.one_lt_card.mp (by omega : 1 < QW.card)
      exact hcol_contra W U hUW.disjoint.symm (fun a ha b hb => (hcov a ha b hb).symm)
        hno_colW q₁ (Finset.mem_filter.mp hq₁).1 q₂ (Finset.mem_filter.mp hq₂).1 hq12
        (Finset.mem_filter.mp hq₁).2 (Finset.mem_filter.mp hq₂).2

/-- **Property (2) of Question 3.13**: `freeSumRank (P × Q) = 1` whenever `dim P ≥ 1`, `dim Q ≥ 1`,
and `¬ (dim P = 1 ∧ dim Q = 1)`. -/
theorem freeSumRank_cartProd {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (hne11 : ¬ (d = 1 ∧ e = 1))
    (P : CenteredPolytope d) (Q : CenteredPolytope e) :
    freeSumRank (cartProd P Q) = 1 := by
  by_cases hd2 : 2 ≤ d
  · exact cartProd_indecomp_of_left_ge_two hd2 he P Q
  · have he2 : 2 ≤ e := by omega
    let swapEquiv : (Fin (e + d) → ℝ) ≃ₗ[ℝ] (Fin (d + e) → ℝ) :=
      { toFun := fun z => Fin.append (sndVec e d z) (fstVec e d z)
        invFun := fun z => Fin.append (sndVec d e z) (fstVec d e z)
        map_add' := fun x y => by
          rw [← inlVec_add_inrVec, ← inlVec_add_inrVec, ← inlVec_add_inrVec]
          simp [map_add]; abel
        map_smul' := fun c x => by
          rw [← inlVec_add_inrVec, ← inlVec_add_inrVec]
          simp [map_smul, smul_add]
        left_inv := fun z => by
          dsimp only
          rw [← inlVec_add_inrVec]
          have h1 : sndVec d e (Fin.append (sndVec e d z) (fstVec e d z)) = fstVec e d z := by
            rw [← inlVec_add_inrVec]; simp
          have h2 : fstVec d e (Fin.append (sndVec e d z) (fstVec e d z)) = sndVec e d z := by
            rw [← inlVec_add_inrVec]; simp
          rw [h1, h2]
          exact (vec_decomp e d z).symm
        right_inv := fun z => by
          dsimp only
          rw [← inlVec_add_inrVec]
          have h1 : sndVec e d (Fin.append (sndVec d e z) (fstVec d e z)) = fstVec d e z := by
            rw [← inlVec_add_inrVec]; simp
          have h2 : fstVec e d (Fin.append (sndVec d e z) (fstVec d e z)) = sndVec d e z := by
            rw [← inlVec_add_inrVec]; simp
          rw [h1, h2]
          exact (vec_decomp d e z).symm }
    have hswap_app : ∀ q p, swapEquiv (Fin.append q p) = Fin.append p q := by
      intro q p
      change Fin.append (sndVec e d (Fin.append q p)) (fstVec e d (Fin.append q p)) = Fin.append p q
      have h1 : sndVec e d (Fin.append q p) = p := by rw [← inlVec_add_inrVec]; simp
      have h2 : fstVec e d (Fin.append q p) = q := by rw [← inlVec_add_inrVec]; simp
      rw [h1, h2]
    have hverts : ((cartProd Q P).mapLinearEquiv swapEquiv).verts = (cartProd P Q).verts := by
      ext z
      simp only [CenteredPolytope.mapLinearEquiv, cartProd, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨_, ⟨⟨q, p⟩, ⟨hq, hp⟩, rfl⟩, rfl⟩
        exact ⟨(p, q), ⟨hp, hq⟩, (hswap_app q p).symm⟩
      · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
        exact ⟨Fin.append q p, ⟨(q, p), ⟨hq, hp⟩, rfl⟩, hswap_app q p⟩
    have hEq : freeSumRank (cartProd P Q) = freeSumRank ((cartProd Q P).mapLinearEquiv swapEquiv) := by
      unfold freeSumRank HasFreeSumDecomp
      rw [hverts]
    rw [hEq, freeSumRank_mapLinearEquiv]
    exact cartProd_indecomp_of_left_ge_two he2 hd Q P

end Property2CartProd

section Property3FreeJoin

/-- **Property (3) of Question 3.13**: `freeSumRank (P * Q) = 1` for all `dim P ≥ 1`, `dim Q ≥ 1`. -/
theorem freeSumRank_freeJoin {d e : ℕ} (P : CenteredPolytope d) (Q : CenteredPolytope e) :
    freeSumRank (freeJoin P Q) = 1 := by
  apply le_antisymm _ (one_le_freeSumRank (by omega) (freeJoin P Q))
  by_contra hgt
  push Not at hgt
  have hge2 : 2 ≤ freeSumRank (freeJoin P Q) := by omega
  obtain ⟨U, W, hU_ne, hW_ne, hUW, hcov⟩ :=
    exists_compl_of_hasFreeSumDecomp hge2 (hasFreeSumDecomp_freeSumRank (by omega) (freeJoin P Q))
  classical
  obtain ⟨wP, hwP_pos, hwP_sum, hwP_zero⟩ := P.strict_pos_zero
  obtain ⟨wQ, hwQ_pos, hwQ_sum, hwQ_zero⟩ := Q.strict_pos_zero
  let AU : Finset (Fin d → ℝ) := P.verts.filter (fun p => joinLeft d e p ∈ U)
  let AW : Finset (Fin d → ℝ) := P.verts.filter (fun p => joinLeft d e p ∉ U)
  let BU : Finset (Fin e → ℝ) := Q.verts.filter (fun q => joinRight d e q ∈ U)
  let BW : Finset (Fin e → ℝ) := Q.verts.filter (fun q => joinRight d e q ∉ U)
  have hAW_mem : ∀ p ∈ AW, joinLeft d e p ∈ W := by
    intro p hp
    obtain ⟨hpP, hpnotU⟩ := Finset.mem_filter.mp hp
    rcases hcov (joinLeft d e p) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hpP)) with h1 | h2
    · exact (hpnotU h1).elim
    · exact h2
  have hBW_mem : ∀ q ∈ BW, joinRight d e q ∈ W := by
    intro q hq
    obtain ⟨hqQ, hqnotU⟩ := Finset.mem_filter.mp hq
    rcases hcov (joinRight d e q) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hqQ)) with h1 | h2
    · exact (hqnotU h1).elim
    · exact h2
  let xU : Fin (d + e + 1) → ℝ := ∑ p ∈ AU, wP p • joinLeft d e p
  let xW : Fin (d + e + 1) → ℝ := ∑ p ∈ AW, wP p • joinLeft d e p
  let yU : Fin (d + e + 1) → ℝ := ∑ q ∈ BU, wQ q • joinRight d e q
  let yW : Fin (d + e + 1) → ℝ := ∑ q ∈ BW, wQ q • joinRight d e q
  have hxU_mem : xU ∈ U := Submodule.sum_mem U fun p hp =>
    Submodule.smul_mem U _ (Finset.mem_filter.mp hp).2
  have hyU_mem : yU ∈ U := Submodule.sum_mem U fun q hq =>
    Submodule.smul_mem U _ (Finset.mem_filter.mp hq).2
  have hxW_mem : xW ∈ W := Submodule.sum_mem W fun p hp =>
    Submodule.smul_mem W _ (hAW_mem p hp)
  have hyW_mem : yW ∈ W := Submodule.sum_mem W fun q hq =>
    Submodule.smul_mem W _ (hBW_mem q hq)
  have hx_sum : xU + xW = -joinAxis d e := by
    have hsplit := Finset.sum_filter_add_sum_filter_not P.verts (fun p => joinLeft d e p ∈ U)
      (fun p => wP p • joinLeft d e p)
    change xU + xW = -joinAxis d e
    rw [show xU + xW = ∑ p ∈ P.verts, wP p • joinLeft d e p from hsplit]
    calc ∑ p ∈ P.verts, wP p • joinLeft d e p
        = ∑ p ∈ P.verts, (snocZero (d + e) (inlVec d e (wP p • p)) - wP p • joinAxis d e) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [joinLeft_eq, smul_sub, map_smul, map_smul]
      _ = snocZero (d + e) (inlVec d e (∑ p ∈ P.verts, wP p • p)) -
            (∑ p ∈ P.verts, wP p) • joinAxis d e := by
            rw [Finset.sum_sub_distrib, map_sum, map_sum, ← Finset.sum_smul]
      _ = -joinAxis d e := by rw [hwP_zero, map_zero, map_zero, zero_sub, hwP_sum, one_smul]
  have hy_sum : yU + yW = joinAxis d e := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Q.verts (fun q => joinRight d e q ∈ U)
      (fun q => wQ q • joinRight d e q)
    change yU + yW = joinAxis d e
    rw [show yU + yW = ∑ q ∈ Q.verts, wQ q • joinRight d e q from hsplit]
    calc ∑ q ∈ Q.verts, wQ q • joinRight d e q
        = ∑ q ∈ Q.verts, (snocZero (d + e) (inrVec d e (wQ q • q)) + wQ q • joinAxis d e) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [joinRight_eq, smul_add, map_smul, map_smul]
      _ = snocZero (d + e) (inrVec d e (∑ q ∈ Q.verts, wQ q • q)) +
            (∑ q ∈ Q.verts, wQ q) • joinAxis d e := by
            rw [Finset.sum_add_distrib, map_sum, map_sum, ← Finset.sum_smul]
      _ = joinAxis d e := by rw [hwQ_zero, map_zero, map_zero, zero_add, hwQ_sum, one_smul]
  have hxy_zero : (xU + yU) + (xW + yW) = 0 := by
    calc (xU + yU) + (xW + yW) = (xU + xW) + (yU + yW) := by abel
      _ = -joinAxis d e + joinAxis d e := by rw [hx_sum, hy_sum]
      _ = 0 := neg_add_cancel _
  -- Since `xU + yU ∈ U`, `xW + yW ∈ W`, and `U ∩ W = ⊥`, we get `xU + yU = 0`.
  have hU_zero : xU + yU = 0 := by
    have hneg : xU + yU = -(xW + yW) := eq_neg_of_add_eq_zero_left hxy_zero
    have hmemW : xU + yU ∈ W := by
      rw [hneg]; exact Submodule.neg_mem W (Submodule.add_mem W hxW_mem hyW_mem)
    have hdisj := hUW.disjoint
    rw [disjoint_iff] at hdisj
    have : xU + yU ∈ U ⊓ W := ⟨Submodule.add_mem U hxU_mem hyU_mem, hmemW⟩
    rwa [hdisj, Submodule.mem_bot] at this
  -- Extract the `ℝ^d` part of `xU + yU = 0`: `yU` has zero `ℝ^d` part, so `∑_{p ∈ AU} wP p • p = 0`.
  have hAU_vec : ∑ p ∈ AU, wP p • p = 0 := by
    funext i
    have hi := congrArg (fun z : Fin (d + e + 1) → ℝ => z (Fin.castAdd e i).castSucc) hU_zero
    have hxU_i : xU (Fin.castAdd e i).castSucc = (∑ p ∈ AU, wP p • p) i := by
      simp [xU, joinLeft, Fin.snoc_castSucc, inlVec, Fin.append_left, Finset.sum_apply]
    have hyU_i : yU (Fin.castAdd e i).castSucc = 0 := by
      simp [yU, joinRight, Fin.snoc_castSucc, inrVec, Fin.append_left, Finset.sum_apply]
    simpa [hxU_i, hyU_i] using hi
  -- Hence `xU = -(∑_{p ∈ AU} wP p) • joinAxis d e` and `xW = -(∑_{p ∈ AW} wP p) • joinAxis d e`.
  let s : ℝ := ∑ p ∈ AU, wP p
  have hxU_eq : xU = (-s) • joinAxis d e := by
    calc xU = ∑ p ∈ AU, (snocZero (d + e) (inlVec d e (wP p • p)) - wP p • joinAxis d e) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [joinLeft_eq, smul_sub, map_smul, map_smul]
      _ = snocZero (d + e) (inlVec d e (∑ p ∈ AU, wP p • p)) - s • joinAxis d e := by
              rw [Finset.sum_sub_distrib, map_sum, map_sum, ← Finset.sum_smul]
      _ = (-s) • joinAxis d e := by rw [hAU_vec, map_zero, map_zero, zero_sub, neg_smul]
  have hxW_eq : xW = (-(1 - s)) • joinAxis d e := by
    have : xW = -joinAxis d e - xU := eq_sub_of_add_eq' hx_sum
    rw [this, hxU_eq]
    rw [← neg_one_smul ℝ (joinAxis d e), ← sub_smul]
    congr 1
    ring
  -- Also `s = ∑_{q ∈ BU} wQ q` from the last coordinate of `xU + yU = 0`.
  have hs_eq_BU : s = ∑ q ∈ BU, wQ q := by
    have hl := congrArg (fun z : Fin (d + e + 1) → ℝ => z (Fin.last (d + e))) hU_zero
    have hxU_l : xU (Fin.last (d + e)) = -s := by
      rw [hxU_eq]; simp [joinAxis, Fin.snoc_last]
    have hyU_l : yU (Fin.last (d + e)) = ∑ q ∈ BU, wQ q := by
      simp [yU, joinRight, Fin.snoc_last, Finset.sum_apply]
    simp only [Pi.add_apply, Pi.zero_apply, hxU_l, hyU_l] at hl
    linarith
  have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun p hp => le_of_lt (hwP_pos p (Finset.mem_filter.mp hp).1)
  have hs_le_one : s ≤ 1 := by
    rw [← hwP_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p hp _ => le_of_lt (hwP_pos p hp))
  by_cases hs0 : s = 0
  · -- `s = 0` implies `AU = ∅` and `BU = ∅`, so all vertices lie in `W`, forcing `W = ⊤` and `U = ⊥`.
    have hAU_empty : AU = ∅ := by
      by_contra hne
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hpos : 0 < wP p := hwP_pos p (Finset.mem_filter.mp hp).1
      have hle : wP p ≤ s := Finset.single_le_sum
        (fun a ha => le_of_lt (hwP_pos a (Finset.mem_filter.mp ha).1)) hp
      linarith
    have hBU_empty : BU = ∅ := by
      by_contra hne
      obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hpos : 0 < wQ q := hwQ_pos q (Finset.mem_filter.mp hq).1
      have hle : wQ q ≤ ∑ b ∈ BU, wQ b := Finset.single_le_sum
        (fun b hb => le_of_lt (hwQ_pos b (Finset.mem_filter.mp hb).1)) hq
      linarith
    have hWtop : W = ⊤ := by
      rw [eq_top_iff, ← (freeJoin P Q).span_eq_top, Submodule.span_le]
      intro z hz
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hz1 | hz2
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz1
        have hpnotU : joinLeft d e p ∉ U := by
          intro hU
          have : p ∈ AU := Finset.mem_filter.mpr ⟨hp, hU⟩
          rw [hAU_empty] at this; exact Finset.notMem_empty _ this
        exact hAW_mem p (Finset.mem_filter.mpr ⟨hp, hpnotU⟩)
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz2
        have hqnotU : joinRight d e q ∉ U := by
          intro hU
          have : q ∈ BU := Finset.mem_filter.mpr ⟨hq, hU⟩
          rw [hBU_empty] at this; exact Finset.notMem_empty _ this
        exact hBW_mem q (Finset.mem_filter.mpr ⟨hq, hqnotU⟩)
    apply hU_ne
    have hdisj := hUW.disjoint
    rw [hWtop, disjoint_iff, inf_top_eq] at hdisj
    exact hdisj
  · by_cases hs1 : s = 1
    · -- `s = 1` implies `AW = ∅` and `BW = ∅`, so all vertices lie in `U`, forcing `U = ⊤` and `W = ⊥`.
      have hAW_sum : ∑ p ∈ AW, wP p = 0 := by
        have hsplit := Finset.sum_filter_add_sum_filter_not P.verts (fun p => joinLeft d e p ∈ U) wP
        change s + ∑ p ∈ AW, wP p = ∑ p ∈ P.verts, wP p at hsplit
        linarith
      have hBW_sum : ∑ q ∈ BW, wQ q = 0 := by
        have hsplit := Finset.sum_filter_add_sum_filter_not Q.verts (fun q => joinRight d e q ∈ U) wQ
        change (∑ q ∈ BU, wQ q) + ∑ q ∈ BW, wQ q = ∑ q ∈ Q.verts, wQ q at hsplit
        linarith
      have hUtop : U = ⊤ := by
        rw [eq_top_iff, ← (freeJoin P Q).span_eq_top, Submodule.span_le]
        intro z hz
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hz1 | hz2
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz1
          by_contra hnotU
          have hpAW : p ∈ AW := Finset.mem_filter.mpr ⟨hp, hnotU⟩
          have hle : wP p ≤ ∑ a ∈ AW, wP a := Finset.single_le_sum
            (fun a ha => le_of_lt (hwP_pos a (Finset.mem_filter.mp ha).1)) hpAW
          linarith [hwP_pos p hp]
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz2
          by_contra hnotU
          have hqBW : q ∈ BW := Finset.mem_filter.mpr ⟨hq, hnotU⟩
          have hle : wQ q ≤ ∑ b ∈ BW, wQ b := Finset.single_le_sum
            (fun b hb => le_of_lt (hwQ_pos b (Finset.mem_filter.mp hb).1)) hqBW
          linarith [hwQ_pos q hq]
      apply hW_ne
      have hdisj := hUW.disjoint
      rw [hUtop, disjoint_iff, top_inf_eq] at hdisj
      exact hdisj
    · -- `0 < s < 1`: `joinAxis d e` lies in both `U` and `W`, contradicting `U ∩ W = ⊥`.
      have haxisU : joinAxis d e ∈ U := by
        have hsmul : (-s)⁻¹ • xU ∈ U := Submodule.smul_mem U _ hxU_mem
        rw [hxU_eq, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hs0), one_smul] at hsmul
        exact hsmul
      have haxisW : joinAxis d e ∈ W := by
        have h1ms : -(1 - s) ≠ 0 := by intro h; apply hs1; linarith
        have hsmul : (-(1 - s))⁻¹ • xW ∈ W := Submodule.smul_mem W _ hxW_mem
        rw [hxW_eq, smul_smul, inv_mul_cancel₀ h1ms, one_smul] at hsmul
        exact hsmul
      have hdisj := hUW.disjoint
      rw [disjoint_iff] at hdisj
      have h0 : joinAxis d e = 0 := by
        have : joinAxis d e ∈ U ⊓ W := ⟨haxisU, haxisW⟩
        rwa [hdisj, Submodule.mem_bot] at this
      have hl := congrArg (fun z : Fin (d + e + 1) → ℝ => z (Fin.last (d + e))) h0
      simp [joinAxis, Fin.snoc_last] at hl

end Property3FreeJoin

section NontrivialityExamples

/-- Standard `d`-dimensional cross-polytope `conv(±e_1, ..., ±e_d) ⊂ ℝ^d`. -/
noncomputable def crossPolytope (d : ℕ) (hd : 1 ≤ d) : CenteredPolytope d where
  verts := (Finset.univ.image (fun i : Fin d => Pi.single i (1 : ℝ))) ∪
           (Finset.univ.image (fun i : Fin d => Pi.single i (-1 : ℝ)))
  zero_not_mem := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨fun i h => ?_, fun i h => ?_⟩
    · have := congrArg (fun f : Fin d → ℝ => f i) h; norm_num at this
    · have := congrArg (fun f : Fin d → ℝ => f i) h; norm_num at this
  span_eq_top := by
    rw [eq_top_iff]
    intro z _
    have hz : z = ∑ i : Fin d, z i • Pi.single i (1 : ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hz]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simp
  strict_pos_zero := by
    have hdisj : Disjoint (Finset.univ.image (fun i : Fin d => Pi.single i (1 : ℝ)))
        (Finset.univ.image (fun i : Fin d => Pi.single i (-1 : ℝ))) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hz2
      have := congrArg (fun f : Fin d → ℝ => f i) hj
      by_cases hij : i = j
      · subst hij; norm_num at this
      · simp [hij] at this
    have hinj1 : Function.Injective (fun i : Fin d => Pi.single i (1 : ℝ)) := by
      intro i j hij
      by_contra hne
      have := congrArg (fun f : Fin d → ℝ => f i) hij
      simp [hne] at this
    have hinj2 : Function.Injective (fun i : Fin d => Pi.single i (-1 : ℝ)) := by
      intro i j hij
      by_contra hne
      have := congrArg (fun f : Fin d → ℝ => f i) hij
      simp [hne] at this
    have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
    refine ⟨fun _ => (2 * (d : ℝ))⁻¹, fun _ _ => inv_pos.mpr hd_pos, ?_, ?_⟩
    · rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hinj1 h),
        Finset.sum_image (fun a _ b _ h => hinj2 h)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    · rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hinj1 h),
        Finset.sum_image (fun a _ b _ h => hinj2 h)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      funext j
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
  exposed := by
    intro v hv
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i, fun u hu hne => ?_⟩
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hji : j ≠ i := fun h => hne (by rw [h])
        simp [LinearMap.proj_apply, hji.symm]
      · by_cases hji : i = j
        · subst hji; simp [LinearMap.proj_apply]
        · simp [LinearMap.proj_apply, hji]
    · refine ⟨-LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i, fun u hu hne => ?_⟩
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · by_cases hji : i = j
        · subst hji; simp [LinearMap.proj_apply]
        · simp [LinearMap.proj_apply, hji]
      · have hji : j ≠ i := fun h => hne (by rw [h])
        simp [LinearMap.proj_apply, hji.symm]

/-- `freeSumRank (crossPolytope d) = d` for all `d ≥ 1` (surjective onto `ℕ_{≥ 1}`). -/
theorem freeSumRank_crossPolytope (d : ℕ) (hd : 1 ≤ d) :
    freeSumRank (crossPolytope d hd) = d := by
  apply le_antisymm (freeSumRank_le_dim _)
  apply le_csSup (bddAbove_hasFreeSumDecomp _)
  let U : Fin d → Submodule ℝ (Fin d → ℝ) := fun i => Submodule.span ℝ {Pi.single i (1 : ℝ)}
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro i hbot
    have hmem : Pi.single i (1 : ℝ) ∈ U i := Submodule.subset_span (Set.mem_singleton _)
    rw [hbot, Submodule.mem_bot] at hmem
    have := congrArg (fun f : Fin d → ℝ => f i) hmem
    norm_num at this
  · rw [eq_top_iff]
    intro z _
    have hz : z = ∑ i : Fin d, z i • Pi.single i (1 : ℝ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hz]
    exact Submodule.sum_mem _ fun i _ => le_iSup U i (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  · rw [iSupIndep_def]
    intro i
    rw [disjoint_iff]
    ext z
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    constructor
    · rintro ⟨hz1, hz2⟩
      have hcoord : z i = 0 := by
        have hle : (⨆ (j : Fin d) (_ : j ≠ i), U j) ≤
            LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) := by
          refine iSup₂_le fun j hj => Submodule.span_le.mpr ?_
          rintro _ rfl
          simp [LinearMap.mem_ker, hj.symm]
        exact hle hz2
      rw [Submodule.mem_span_singleton] at hz1
      obtain ⟨c, rfl⟩ := hz1
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hcoord
      simp [hcoord]
    · rintro rfl; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  · intro v hv
    simp only [crossPolytope, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨i, Submodule.subset_span rfl⟩
    · refine ⟨i, ?_⟩
      have heq : Pi.single i (-1 : ℝ) = (-1 : ℝ) • Pi.single i (1 : ℝ) := by
        funext j; by_cases h : j = i <;> simp [h]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- At `d = e = 1`, `freeSumRank (I₁ × I₁) = 2` (confirming the exception in Property (2)). -/
theorem freeSumRank_cartProd_unitInterval :
    freeSumRank (cartProd unitIntervalPoly unitIntervalPoly) = 2 := by
  apply le_antisymm (freeSumRank_le_dim _)
  apply le_csSup (bddAbove_hasFreeSumDecomp _)
  let U : Fin 2 → Submodule ℝ (Fin 2 → ℝ) :=
    ![Submodule.span ℝ {![1, 1]}, Submodule.span ℝ {![1, -1]}]
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro i hbot
    fin_cases i
    · have hmem : (![1, 1] : Fin 2 → ℝ) ∈ U 0 := Submodule.subset_span rfl
      simp only [Fin.zero_eta] at hbot
      rw [hbot, Submodule.mem_bot] at hmem
      have := congrArg (fun f : Fin 2 → ℝ => f 0) hmem; norm_num at this
    · have hmem : (![1, -1] : Fin 2 → ℝ) ∈ U 1 := Submodule.subset_span rfl
      simp only [Fin.mk_one] at hbot
      rw [hbot, Submodule.mem_bot] at hmem
      have := congrArg (fun f : Fin 2 → ℝ => f 0) hmem; norm_num at this
  · rw [eq_top_iff]
    intro z _
    have hz : z = ((z 0 + z 1) / 2) • (![1, 1] : Fin 2 → ℝ) +
                  ((z 0 - z 1) / 2) • (![1, -1] : Fin 2 → ℝ) := by
      funext j; fin_cases j <;> simp <;> ring
    rw [hz]
    exact Submodule.add_mem _
      (le_iSup U 0 (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      (le_iSup U 1 (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  · rw [iSupIndep_def]
    intro i
    rw [disjoint_iff]
    ext z
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    constructor
    · rintro ⟨hz1, hz2⟩
      fin_cases i
      · have hzU1 : z ∈ U 1 := by
          have hle : (⨆ (j : Fin 2) (_ : j ≠ 0), U j) ≤ U 1 := by
            refine iSup₂_le fun j hj => ?_
            fin_cases j
            · exact (hj rfl).elim
            · exact le_rfl
          exact hle hz2
        dsimp [U] at hz1 hzU1
        rw [Submodule.mem_span_singleton] at hz1 hzU1
        obtain ⟨a, ha⟩ := hz1
        obtain ⟨b, hb⟩ := hzU1
        have h0 := congrArg (fun f : Fin 2 → ℝ => f 0) (ha.trans hb.symm)
        have h1 := congrArg (fun f : Fin 2 → ℝ => f 1) (ha.trans hb.symm)
        simp at h0 h1
        have ha0 : a = 0 := by linarith
        rw [← ha, ha0, zero_smul]
      · have hzU0 : z ∈ U 0 := by
          have hle : (⨆ (j : Fin 2) (_ : j ≠ 1), U j) ≤ U 0 := by
            refine iSup₂_le fun j hj => ?_
            fin_cases j
            · exact le_rfl
            · exact (hj rfl).elim
          exact hle hz2
        dsimp [U] at hz1 hzU0
        rw [Submodule.mem_span_singleton] at hz1 hzU0
        obtain ⟨a, ha⟩ := hz1
        obtain ⟨b, hb⟩ := hzU0
        have h0 := congrArg (fun f : Fin 2 → ℝ => f 0) (ha.trans hb.symm)
        have h1 := congrArg (fun f : Fin 2 → ℝ => f 1) (ha.trans hb.symm)
        simp at h0 h1
        have ha0 : a = 0 := by linarith
        rw [← ha, ha0, zero_smul]
    · rintro rfl; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  · intro z hz
    simp only [cartProd, unitIntervalPoly, Finset.mem_image, Finset.mem_product,
      Finset.mem_insert, Finset.mem_singleton] at hz
    obtain ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩ := hz
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · refine ⟨0, Submodule.mem_span_singleton.mpr ⟨1, ?_⟩⟩
      funext i; fin_cases i <;> simp [Fin.append, Fin.addCases]
    · refine ⟨1, Submodule.mem_span_singleton.mpr ⟨1, ?_⟩⟩
      funext i; fin_cases i <;> simp [Fin.append, Fin.addCases]
    · refine ⟨1, Submodule.mem_span_singleton.mpr ⟨-1, ?_⟩⟩
      funext i; fin_cases i <;> simp [Fin.append, Fin.addCases]
    · refine ⟨0, Submodule.mem_span_singleton.mpr ⟨-1, ?_⟩⟩
      funext i; fin_cases i <;> simp [Fin.append, Fin.addCases]

theorem pentagonPoly_card : pentagonPoly.verts.card = 5 := by
  have h01 : (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := by intro h; have := congrArg (fun f => f 0) h; norm_num at this
  have h02 : (![1, 0] : Fin 2 → ℝ) ≠ ![-1, 1] := by intro h; have := congrArg (fun f => f 0) h; norm_num at this
  have h03 : (![1, 0] : Fin 2 → ℝ) ≠ ![-1, -1] := by intro h; have := congrArg (fun f => f 0) h; norm_num at this
  have h04 : (![1, 0] : Fin 2 → ℝ) ≠ ![1, -1] := by intro h; have := congrArg (fun f => f 1) h; norm_num at this
  have h12 : (![0, 1] : Fin 2 → ℝ) ≠ ![-1, 1] := by intro h; have := congrArg (fun f => f 0) h; norm_num at this
  have h13 : (![0, 1] : Fin 2 → ℝ) ≠ ![-1, -1] := by intro h; have := congrArg (fun f => f 0) h; norm_num at this
  have h14 : (![0, 1] : Fin 2 → ℝ) ≠ ![1, -1] := by intro h; have := congrArg (fun f => f 0) h; norm_num at this
  have h23 : (![-1, 1] : Fin 2 → ℝ) ≠ ![-1, -1] := by intro h; have := congrArg (fun f => f 1) h; norm_num at this
  have h24 : (![-1, 1] : Fin 2 → ℝ) ≠ ![1, -1] := by intro h; have := congrArg (fun f => f 0) h; norm_num at this
  have h34 : (![-1, -1] : Fin 2 → ℝ) ≠ ![1, -1] := by intro h; have := congrArg (fun f => f 0) h; norm_num at this
  simp [pentagonPoly, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]

theorem freeSumRank_pentagon : freeSumRank pentagonPoly = 1 := by
  apply le_antisymm _ (one_le_freeSumRank (by omega) pentagonPoly)
  by_contra hgt
  push Not at hgt
  obtain ⟨U, W, hU_ne, hW_ne, hUW, hcov⟩ :=
    exists_compl_of_hasFreeSumDecomp (by omega : 2 ≤ freeSumRank pentagonPoly)
      (hasFreeSumDecomp_freeSumRank (by omega) pentagonPoly)
  -- Any two linearly independent vectors of `ℝ²` cannot both lie in a proper subspace (`U` or `W`).
  have hproper : ∀ (A B : Submodule ℝ (Fin 2 → ℝ)), B ≠ ⊥ → IsCompl A B →
      ∀ u v : Fin 2 → ℝ, u ∈ A → v ∈ A → u 0 * v 1 - u 1 * v 0 = 0 := by
    intro A B hB hAB u v hu hv
    by_contra hdet
    have hAtop : A = ⊤ := by
      rw [eq_top_iff]
      intro z _
      let D := u 0 * v 1 - u 1 * v 0
      have hz : z = ((z 0 * v 1 - z 1 * v 0) / D) • u + ((u 0 * z 1 - u 1 * z 0) / D) • v := by
        funext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
          field_simp [D, hdet] <;> ring
      rw [hz]
      exact Submodule.add_mem A (Submodule.smul_mem A _ hu) (Submodule.smul_mem A _ hv)
    apply hB
    have hd := hAB.disjoint
    rw [hAtop, disjoint_iff, top_inf_eq] at hd
    exact hd
  -- The three pairwise linearly independent vertices `(1,0)`, `(0,1)`, `(-1,-1)` must be split into `U` and `W`;
  -- by pigeonhole two of them lie in the same proper subspace, contradiction!
  have h1 : (![1, 0] : Fin 2 → ℝ) ∈ U ∨ (![1, 0] : Fin 2 → ℝ) ∈ W := hcov _ (by simp [pentagonPoly])
  have h2 : (![0, 1] : Fin 2 → ℝ) ∈ U ∨ (![0, 1] : Fin 2 → ℝ) ∈ W := hcov _ (by simp [pentagonPoly])
  have h3 : (![-1, -1] : Fin 2 → ℝ) ∈ U ∨ (![-1, -1] : Fin 2 → ℝ) ∈ W := hcov _ (by simp [pentagonPoly])
  rcases h1 with h1U | h1W <;> rcases h2 with h2U | h2W <;> rcases h3 with h3U | h3W
  · have := hproper U W hW_ne hUW ![1, 0] ![0, 1] h1U h2U; norm_num at this
  · have := hproper U W hW_ne hUW ![1, 0] ![0, 1] h1U h2U; norm_num at this
  · have := hproper U W hW_ne hUW ![1, 0] ![-1, -1] h1U h3U; norm_num at this
  · have := hproper W U hU_ne hUW.symm ![0, 1] ![-1, -1] h2W h3W; norm_num at this
  · have := hproper U W hW_ne hUW ![0, 1] ![-1, -1] h2U h3U; norm_num at this
  · have := hproper W U hU_ne hUW.symm ![1, 0] ![-1, -1] h1W h3W; norm_num at this
  · have := hproper W U hU_ne hUW.symm ![1, 0] ![0, 1] h1W h2W; norm_num at this
  · have := hproper W U hU_ne hUW.symm ![1, 0] ![0, 1] h1W h2W; norm_num at this

end NontrivialityExamples

end TruthMines.Results.PolytopeInvariants
