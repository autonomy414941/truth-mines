/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.MetricSpace.ProperSpace
import TruthMines.Core.Topology.BrouwerDegree.BrouwerDegree
import TruthMines.Core.Topology.InvarianceOfDomain.ProductFormula

/-!
# Brouwer's Invariance of Domain and Invariance of Dimension

This module proves **Brouwer's Invariance of Domain Theorem** and **Brouwer's Invariance of
Dimension Theorem** (Brouwer 1911; Fonseca–Gangbo, Theorem 3.30;
Deimling, Chapter 1, Section 5.3; Outerelo–Ruiz, Chapter IV, Section 7), deduced directly from Leray's product
formula (`ProductFormula.lean`) and Tietze extension.

## Main results

- `isOpen_image_of_continuousOn_injOn`: Brouwer's Invariance of Domain for continuous injective
  maps on open subsets of `EuclideanSpace ℝ (Fin n)` (for all `n : ℕ`).
- `isOpen_range_of_continuous_injective`, `isOpenMap_of_continuous_injective`,
  `isOpenEmbedding_of_continuous_injective`: global open-map and open-embedding consequences.
- `isOpen_image_of_continuousOn_injOn_finDim`, `isOpenMap_of_continuous_injective_finDim`,
  `isOpenEmbedding_of_continuous_injective_finDim`: versions for arbitrary finite-dimensional
  real normed spaces.
- `eq_of_homeomorph_open_euclidean`, `eq_of_homeomorph_euclidean`: Brouwer's Invariance of
  Dimension for `EuclideanSpace ℝ (Fin m)` and `EuclideanSpace ℝ (Fin n)`.
- `finrank_eq_of_homeomorph_open`, `finrank_eq_of_homeomorph`: Invariance of Dimension for
  finite-dimensional real normed spaces.
- `topological_manifold_finrank_eq`: topological invariance of dimension for manifolds
  (`ChartedSpace`) modeled on finite-dimensional real normed spaces.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Topology.InvarianceOfDomain

open Set Metric Bornology
open TruthMines.Core.Topology.BrouwerDegree

/-! ### Brouwer's Invariance of Domain in `EuclideanSpace ℝ (Fin n)` -/

/-- **Brouwer's Invariance of Domain**: if `U ⊆ EuclideanSpace ℝ (Fin n)` is open and
`f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` is continuous and injective on `U`,
then `f '' U` is open. -/
theorem isOpen_image_of_continuousOn_injOn {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cont : ContinuousOn f U) (hf_inj : Set.InjOn f U) :
    IsOpen (f '' U) := by
  classical
  rw [isOpen_iff_forall_mem_open]
  rintro y₀ ⟨x₀, hx₀U, rfl⟩
  -- Pick a closed ball around x₀ inside U
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
  let r' : ℝ := r / 2
  have hr'_pos : 0 < r' := half_pos hr_pos
  have hcl_sub_U : Metric.closedBall x₀ r' ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball x₀ r'
  have hB_open : IsOpen B := isOpen_ball
  have hB_bdd : IsBounded B := isBounded_ball
  have hx₀B : x₀ ∈ B := mem_ball_self hr'_pos
  have hclB_sub_U : closure B ⊆ U :=
    closure_ball_subset_closedBall.trans hcl_sub_U
  have hclB_compact : IsCompact (closure B) := hB_bdd.isCompact_closure
  have hf_clB_cont : ContinuousOn f (closure B) := hf_cont.mono hclB_sub_U
  have hf_clB_inj : Set.InjOn f (closure B) := hf_inj.mono hclB_sub_U
  -- Construct a continuous inverse of f on compact f '' closure B, then extend via Tietze
  let eEquiv : closure B ≃ f '' closure B := Equiv.Set.imageOfInjOn f (closure B) hf_clB_inj
  have he_cont : Continuous eEquiv := by
    refine Continuous.subtype_mk ?_ _
    exact hf_clB_cont.domRestrict
  have : CompactSpace (closure B) := isCompact_iff_compactSpace.mp hclB_compact
  let eHomeo : closure B ≃ₜ f '' closure B := he_cont.homeoOfEquivCompactToT2
  let g₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => if hy : y ∈ f '' closure B then (eHomeo.symm ⟨y, hy⟩).1 else 0
  have hg₀_cont : ContinuousOn g₀ (f '' closure B) := by
    have hcont_sub : Continuous (fun y : f '' closure B => (eHomeo.symm y).1) :=
      continuous_subtype_val.comp eHomeo.symm.continuous
    rw [continuousOn_iff_continuous_domRestrict]
    refine hcont_sub.congr fun y => ?_
    change (eHomeo.symm y).1 = g₀ y.1
    simp only [g₀, dite_eq_left_of_eq_true (eq_true y.2)]
  have hf_clB_compact : IsCompact (f '' closure B) :=
    hclB_compact.image_of_continuousOn hf_clB_cont
  obtain ⟨G, hG_cont, hG_eq⟩ :=
    exists_continuous_eqOn_of_isClosed hf_clB_compact.isClosed hg₀_cont
  have hGf_id : ∀ x ∈ closure B, G (f x) = x := by
    intro x hx
    have hfx_mem : f x ∈ f '' closure B := ⟨x, hx, rfl⟩
    rw [hG_eq hfx_mem]
    simp only [g₀, dite_eq_left_of_eq_true (eq_true hfx_mem)]
    have heq : (⟨f x, hfx_mem⟩ : f '' closure B) = eHomeo ⟨x, hx⟩ := rfl
    rw [heq, eHomeo.symm_apply_apply]
  -- f x₀ is disjoint from f '' frontier B
  have hfx₀_not_fr : f x₀ ∉ f '' frontier B := by
    rintro ⟨x, hxfr, hfx⟩
    have hxcl : x ∈ closure B := frontier_subset_closure hxfr
    have hxx₀ : x = x₀ := hf_clB_inj hxcl (subset_closure hx₀B) hfx
    subst hxx₀
    have hx2 := hxfr.2
    rw [hB_open.interior_eq] at hx2
    exact hx2 hx₀B
  have hf_frB_compact : IsCompact (f '' frontier B) :=
    (hclB_compact.of_isClosed_subset isClosed_frontier frontier_subset_closure).image_of_continuousOn
      (hf_clB_cont.mono frontier_subset_closure)
  -- W is the open connected component of (f '' frontier B)ᶜ containing f x₀
  let W : Set (EuclideanSpace ℝ (Fin n)) := connectedComponentIn (f '' frontier B)ᶜ (f x₀)
  have hW_open : IsOpen W := hf_frB_compact.isClosed.isOpen_compl.connectedComponentIn
  have hfx₀_W : f x₀ ∈ W := mem_connectedComponentIn hfx₀_not_fr
  -- Compute deg(G ∘ f, B, x₀) = deg(id, B, x₀) = 1
  have hx₀_not_fr : x₀ ∉ (G ∘ f) '' frontier B := by
    rintro ⟨x, hxfr, hGfx⟩
    simp only [Function.comp] at hGfx
    rw [hGf_id x (frontier_subset_closure hxfr)] at hGfx
    subst hGfx
    have hx2 := hxfr.2
    rw [hB_open.interior_eq] at hx2
    exact hx2 hx₀B
  have hdeg_one : brouwerDegree (G ∘ f) B x₀ = 1 := by
    have heq : brouwerDegree (G ∘ f) B x₀ = brouwerDegree id B x₀ :=
      brouwerDegree_eq_of_eqOn_frontier hB_open hB_bdd
        (hG_cont.comp_continuousOn hf_clB_cont) continuous_id.continuousOn hx₀_not_fr
        (fun x hx => hGf_id x (frontier_subset_closure hx))
    rw [heq, brouwerDegree_id_of_mem hB_open hB_bdd hx₀B]
  -- Every y ∈ f '' closure B with G y = x₀ equals f x₀
  have hG_pre : ∀ y ∈ f '' closure B, G y = x₀ → y = f x₀ := by
    rintro y ⟨x, hxcl, rfl⟩ hGfx
    have hx : x = x₀ := by rw [← hGf_id x hxcl]; exact hGfx
    rw [hx]
  -- W must be bounded, else Leray with S = ∅ gives 1 = 0
  have hW_bdd : IsBounded W := by
    by_contra hunbdd
    have hzero : brouwerDegree (G ∘ f) B x₀ = 0 :=
      brouwerDegree_comp_eq_zero_of_no_bounded_component hB_open hB_bdd hf_clB_cont hG_cont
        hx₀_not_fr (fun y hy hGy => by rw [hG_pre y hy hGy]; exact hunbdd)
    omega
  -- Apply Leray's single-component formula on W
  have hprod : brouwerDegree (G ∘ f) B x₀ = brouwerDegree G W x₀ * brouwerDegree f B (f x₀) :=
    brouwerDegree_comp_of_single_component hB_open hB_bdd hf_clB_cont hG_cont hx₀_not_fr
      ⟨f x₀, hfx₀_not_fr, rfl⟩ hW_bdd hfx₀_W
      (fun y hy hGy _ => by rw [hG_pre y hy hGy]; exact hfx₀_W)
  have hdeg_ne : brouwerDegree f B (f x₀) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    omega
  -- Hence W ⊆ f '' B ⊆ f '' U
  have hW_sub : W ⊆ f '' U :=
    (connectedComponentIn_subset_image_of_brouwerDegree_ne_zero hB_open hB_bdd hf_clB_cont
      hfx₀_not_fr hdeg_ne).trans (image_mono (subset_closure.trans hclB_sub_U))
  exact ⟨W, hW_sub, hW_open, hfx₀_W⟩

/-- A continuous injective map `ℝⁿ → ℝⁿ` has open range. -/
theorem isOpen_range_of_continuous_injective {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    IsOpen (Set.range f) := by
  rw [← Set.image_univ]
  exact isOpen_image_of_continuousOn_injOn isOpen_univ hf_cont.continuousOn hf_inj.injOn

/-- A continuous injective map `ℝⁿ → ℝⁿ` is an open map. -/
theorem isOpenMap_of_continuous_injective {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    IsOpenMap f :=
  fun _ hU => isOpen_image_of_continuousOn_injOn hU hf_cont.continuousOn hf_inj.injOn

/-- A continuous injective map `ℝⁿ → ℝⁿ` is an open embedding. -/
theorem isOpenEmbedding_of_continuous_injective {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    Topology.IsOpenEmbedding f :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hf_cont hf_inj
    (isOpenMap_of_continuous_injective hf_cont hf_inj)

/-! ### Finite-dimensional real normed spaces -/

private lemma exists_continuousLinearEquiv_euclidean (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Nonempty (E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := by
  let b := Module.finBasis ℝ E
  let e₁ : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := b.equivFun
  let e₂ : (Fin (Module.finrank ℝ E) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm.toLinearEquiv
  exact ⟨(e₁.trans e₂).toContinuousLinearEquiv⟩

/-- **Brouwer's Invariance of Domain** for arbitrary finite-dimensional real normed spaces:
if `U ⊆ E` is open and `f : E → E` is continuous and injective on `U`, then `f '' U` is open. -/
theorem isOpen_image_of_continuousOn_injOn_finDim {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → E}
    (hf_cont : ContinuousOn f U) (hf_inj : Set.InjOn f U) :
    IsOpen (f '' U) := by
  obtain ⟨e⟩ := exists_continuousLinearEquiv_euclidean E
  let U' : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := e.symm ⁻¹' U
  have hU' : IsOpen U' := hU.preimage e.symm.continuous
  let f' : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun x => e (f (e.symm x))
  have hf'_cont : ContinuousOn f' U' :=
    e.continuous.comp_continuousOn (hf_cont.comp e.symm.continuous.continuousOn (mapsTo_preimage _ _))
  have hf'_inj : Set.InjOn f' U' := by
    intro x hx y hy hxy
    have hfx : f (e.symm x) = f (e.symm y) := e.injective hxy
    have hexy : e.symm x = e.symm y := hf_inj hx hy hfx
    exact e.symm.injective hexy
  have hopen' : IsOpen (f' '' U') := isOpen_image_of_continuousOn_injOn hU' hf'_cont hf'_inj
  have heq : f '' U = e ⁻¹' (f' '' U') := by
    ext y
    constructor
    · rintro ⟨x, hxU, rfl⟩
      refine ⟨e x, ?_, ?_⟩
      · simpa [U'] using hxU
      · simp [f']
    · rintro ⟨x', hx'U', hfx'⟩
      refine ⟨e.symm x', hx'U', ?_⟩
      exact e.injective hfx'
  rw [heq]
  exact hopen'.preimage e.continuous

/-- A continuous injective self-map of a finite-dimensional real normed space is an open map. -/
theorem isOpenMap_of_continuous_injective_finDim {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    IsOpenMap f :=
  fun _ hU => isOpen_image_of_continuousOn_injOn_finDim hU hf_cont.continuousOn hf_inj.injOn

/-- A continuous injective self-map of a finite-dimensional real normed space is an open
embedding. -/
theorem isOpenEmbedding_of_continuous_injective_finDim {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    Topology.IsOpenEmbedding f :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hf_cont hf_inj
    (isOpenMap_of_continuous_injective_finDim hf_cont hf_inj)

/-! ### Brouwer's Invariance of Dimension -/

private lemma not_lt_of_homeomorph_open_euclidean {m n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV_open : IsOpen V) (hU_ne : U.Nonempty)
    (φ : U ≃ₜ V) (hmn : m < n) : False := by
  classical
  -- Standard continuous linear embedding ι : ℝᵐ → ℝⁿ padding with zeros
  let ι : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) :=
    fun x => WithLp.toLp 2 (fun j : Fin n => if hj : j.val < m then x ⟨j.val, hj⟩ else 0)
  have hι_cont : Continuous ι := by
    refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
    by_cases hj : j.val < m
    · simp only [hj, ↓reduceDIte]
      exact (EuclideanSpace.proj (⟨j.val, hj⟩ : Fin m)).continuous
    · simp only [hj, ↓reduceDIte]
      exact continuous_const
  have hι_inj : Function.Injective ι := by
    intro x y hxy
    ext i
    have hi : (ι x) ⟨i.val, lt_trans i.isLt hmn⟩ = (ι y) ⟨i.val, lt_trans i.isLt hmn⟩ :=
      congr_arg (fun v => v ⟨i.val, lt_trans i.isLt hmn⟩) hxy
    simpa [ι, i.isLt] using hi
  -- Define continuous injective map f : V → ℝⁿ by ι ∘ φ.symm
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => if hy : y ∈ V then ι (φ.symm ⟨y, hy⟩).1 else 0
  have hf_cont : ContinuousOn f V := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont_sub : Continuous (fun y : V => ι (φ.symm y).1) :=
      hι_cont.comp (continuous_subtype_val.comp φ.symm.continuous)
    refine hcont_sub.congr fun y => ?_
    change ι (φ.symm y).1 = f y.1
    simp [f, y.2]
  have hf_inj : Set.InjOn f V := by
    intro y₁ hy₁ y₂ hy₂ heq
    simp only [f, dite_eq_left_of_eq_true (eq_true hy₁), dite_eq_left_of_eq_true (eq_true hy₂)] at heq
    have hsub : (φ.symm ⟨y₁, hy₁⟩ : U) = φ.symm ⟨y₂, hy₂⟩ :=
      Subtype.ext (hι_inj heq)
    exact congr_arg Subtype.val (φ.symm.injective hsub)
  -- By Invariance of Domain, f '' V is open in ℝⁿ
  have hopen : IsOpen (f '' V) := isOpen_image_of_continuousOn_injOn hV_open hf_cont hf_inj
  obtain ⟨u₀, hu₀U⟩ := hU_ne
  let v₀ : V := φ ⟨u₀, hu₀U⟩
  have hz₀_mem : f v₀.1 ∈ f '' V := ⟨v₀.1, v₀.2, rfl⟩
  obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp hopen (f v₀.1) hz₀_mem
  -- Perturb along orthonormal basis vector j_m (whose coordinate vanishes on range ι)
  let j_m : Fin n := ⟨m, hmn⟩
  let e_m : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ j_m
  have he_m_norm : ‖e_m‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 j_m
  have he_m_coord : e_m j_m = 1 := by simp [e_m]
  let z₁ : EuclideanSpace ℝ (Fin n) := f v₀.1 + (ε / 2) • e_m
  have hz₁_ball : z₁ ∈ Metric.ball (f v₀.1) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z₁ - f v₀.1 = (ε / 2) • e_m := by simp [z₁]
    rw [hsub, norm_smul, Real.norm_of_nonneg (half_pos hε_pos).le, he_m_norm, mul_one]
    linarith
  obtain ⟨v₁, hv₁V, hv₁_eq⟩ := hball_sub hz₁_ball
  -- Coordinate j_m of f v is 0 for every v ∈ V, contradicting z₁ j_m = ε / 2 > 0
  have hcoord_zero : ∀ v ∈ V, (f v) j_m = 0 := by
    intro v hv
    simp [f, hv, ι, j_m]
  have h1 : z₁ j_m = 0 := by rw [← hv₁_eq]; exact hcoord_zero v₁ hv₁V
  have h2 : z₁ j_m = ε / 2 := by
    simp [z₁, hcoord_zero v₀.1 v₀.2, he_m_coord]
  linarith

/-- **Brouwer's Invariance of Dimension** for nonempty open subsets of Euclidean spaces:
if nonempty open sets `U ⊆ EuclideanSpace ℝ (Fin m)` and `V ⊆ EuclideanSpace ℝ (Fin n)` are
homeomorphic, then `m = n`. -/
theorem eq_of_homeomorph_open_euclidean {m n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {V : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hV_open : IsOpen V) (hU_ne : U.Nonempty)
    (h : Nonempty (U ≃ₜ V)) : m = n := by
  obtain ⟨φ⟩ := h
  have hV_ne : V.Nonempty := by
    obtain ⟨u, hu⟩ := hU_ne
    exact ⟨(φ ⟨u, hu⟩).1, (φ ⟨u, hu⟩).2⟩
  rcases lt_trichotomy m n with hlt | heq | hgt
  · exact (not_lt_of_homeomorph_open_euclidean hV_open hU_ne φ hlt).elim
  · exact heq
  · exact (not_lt_of_homeomorph_open_euclidean hU_open hV_ne φ.symm hgt).elim

/-- **Brouwer's Invariance of Dimension** for Euclidean spaces:
if `EuclideanSpace ℝ (Fin m) ≃ₜ EuclideanSpace ℝ (Fin n)`, then `m = n`. -/
theorem eq_of_homeomorph_euclidean {m n : ℕ}
    (h : Nonempty (EuclideanSpace ℝ (Fin m) ≃ₜ EuclideanSpace ℝ (Fin n))) : m = n := by
  obtain ⟨φ⟩ := h
  have hU_ne : (Set.univ : Set (EuclideanSpace ℝ (Fin m))).Nonempty := ⟨0, trivial⟩
  let φ' : (Set.univ : Set (EuclideanSpace ℝ (Fin m))) ≃ₜ
      (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
    (Homeomorph.Set.univ _).trans (φ.trans (Homeomorph.Set.univ _).symm)
  exact eq_of_homeomorph_open_euclidean isOpen_univ isOpen_univ hU_ne ⟨φ'⟩

/-- **Brouwer's Invariance of Dimension** for nonempty open subsets of finite-dimensional real
normed spaces: if `U ⊆ E` and `V ⊆ F` are homeomorphic nonempty open sets, then
`Module.finrank ℝ E = Module.finrank ℝ F`. -/
theorem finrank_eq_of_homeomorph_open {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} {V : Set F}
    (hU_open : IsOpen U) (hV_open : IsOpen V) (hU_ne : U.Nonempty)
    (h : Nonempty (U ≃ₜ V)) :
    Module.finrank ℝ E = Module.finrank ℝ F := by
  obtain ⟨φ⟩ := h
  obtain ⟨eE⟩ := exists_continuousLinearEquiv_euclidean E
  obtain ⟨eF⟩ := exists_continuousLinearEquiv_euclidean F
  let U' : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := eE.symm ⁻¹' U
  let V' : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) := eF.symm ⁻¹' V
  have hU'_open : IsOpen U' := hU_open.preimage eE.symm.continuous
  have hV'_open : IsOpen V' := hV_open.preimage eF.symm.continuous
  have hU'_ne : U'.Nonempty := by
    obtain ⟨u, hu⟩ := hU_ne
    exact ⟨eE u, by simp [U', hu]⟩
  let hE : U' ≃ₜ U :=
    { toFun := fun x => ⟨eE.symm x.1, x.2⟩
      invFun := fun u => ⟨eE u.1, by simp [U', u.2]⟩
      left_inv := fun x => Subtype.ext (eE.apply_symm_apply x.1)
      right_inv := fun u => Subtype.ext (eE.symm_apply_apply u.1)
      continuous_toFun := (eE.symm.continuous.comp continuous_subtype_val).subtype_mk (fun x => x.2)
      continuous_invFun :=
        (eE.continuous.comp continuous_subtype_val).subtype_mk (fun u => by simp [U', u.2]) }
  let hF : V ≃ₜ V' :=
    { toFun := fun v => ⟨eF v.1, by simp [V', v.2]⟩
      invFun := fun y => ⟨eF.symm y.1, y.2⟩
      left_inv := fun v => Subtype.ext (eF.symm_apply_apply v.1)
      right_inv := fun y => Subtype.ext (eF.apply_symm_apply y.1)
      continuous_toFun :=
        (eF.continuous.comp continuous_subtype_val).subtype_mk (fun v => by simp [V', v.2])
      continuous_invFun := (eF.symm.continuous.comp continuous_subtype_val).subtype_mk (fun y => y.2) }
  exact eq_of_homeomorph_open_euclidean hU'_open hV'_open hU'_ne ⟨hE.trans (φ.trans hF)⟩

/-- **Brouwer's Invariance of Dimension** for finite-dimensional real normed spaces:
if `E ≃ₜ F`, then `Module.finrank ℝ E = Module.finrank ℝ F`. -/
theorem finrank_eq_of_homeomorph {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (h : Nonempty (E ≃ₜ F)) :
    Module.finrank ℝ E = Module.finrank ℝ F := by
  obtain ⟨φ⟩ := h
  let φ' : (Set.univ : Set E) ≃ₜ (Set.univ : Set F) :=
    (Homeomorph.Set.univ E).trans (φ.trans (Homeomorph.Set.univ F).symm)
  exact finrank_eq_of_homeomorph_open isOpen_univ isOpen_univ ⟨0, trivial⟩ ⟨φ'⟩

/-- **Topological invariance of manifold dimension**: if a nonempty topological space `M` admits
`ChartedSpace` atlases modeled on finite-dimensional real normed spaces `E` and `F`, then
`Module.finrank ℝ E = Module.finrank ℝ F`. -/
theorem topological_manifold_finrank_eq {M E F : Type*}
    [TopologicalSpace M] [Nonempty M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace E M] [ChartedSpace F M] :
    Module.finrank ℝ E = Module.finrank ℝ F := by
  obtain ⟨p⟩ := ‹Nonempty M›
  let cE := chartAt E p
  let cF := chartAt F p
  let W : Set M := cE.source ∩ cF.source
  have hW_open : IsOpen W := cE.open_source.inter cF.open_source
  have hpW : p ∈ W := ⟨mem_chart_source E p, mem_chart_source F p⟩
  let U : Set E := cE.target ∩ cE.symm ⁻¹' W
  let V : Set F := cF.target ∩ cF.symm ⁻¹' W
  have hU_open : IsOpen U := cE.isOpen_inter_preimage_symm hW_open
  have hV_open : IsOpen V := cF.isOpen_inter_preimage_symm hW_open
  have hU_ne : U.Nonempty := by
    refine ⟨cE p, cE.map_source hpW.1, ?_⟩
    change cE.symm (cE p) ∈ W
    rw [cE.left_inv hpW.1]
    exact hpW
  let φ : U ≃ₜ V :=
    { toFun := fun u =>
        ⟨cF (cE.symm u.1), by
          refine ⟨cF.map_source u.2.2.2, ?_⟩
          change cF.symm (cF (cE.symm u.1)) ∈ W
          rw [cF.left_inv u.2.2.2]
          exact u.2.2⟩
      invFun := fun v =>
        ⟨cE (cF.symm v.1), by
          refine ⟨cE.map_source v.2.2.1, ?_⟩
          change cE.symm (cE (cF.symm v.1)) ∈ W
          rw [cE.left_inv v.2.2.1]
          exact v.2.2⟩
      left_inv := fun u => by
        apply Subtype.ext
        change cE (cF.symm (cF (cE.symm u.1))) = u.1
        rw [cF.left_inv u.2.2.2, cE.right_inv u.2.1]
      right_inv := fun v => by
        apply Subtype.ext
        change cF (cE.symm (cE (cF.symm v.1))) = v.1
        rw [cE.left_inv v.2.2.1, cF.right_inv v.2.1]
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have h1 : Continuous (fun u : U => cE.symm u.1) :=
          cE.continuousOn_symm.comp_continuous continuous_subtype_val (fun u => u.2.1)
        exact cF.continuousOn.comp_continuous h1 (fun u => u.2.2.2)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have h1 : Continuous (fun v : V => cF.symm v.1) :=
          cF.continuousOn_symm.comp_continuous continuous_subtype_val (fun v => v.2.1)
        exact cE.continuousOn.comp_continuous h1 (fun v => v.2.2.1) }
  exact finrank_eq_of_homeomorph_open hU_open hV_open hU_ne ⟨φ⟩

end TruthMines.Core.Topology.InvarianceOfDomain
