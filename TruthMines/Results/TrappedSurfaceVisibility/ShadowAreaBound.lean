module

public import TruthMines.Results.TrappedSurfaceVisibility.JacobiFocusing
public import TruthMines.Results.TrappedSurfaceVisibility.ExteriorCensorship
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Local Hitting-Patch Implicit Function Theorem and Incoming-Sheet Causal-Shadow Area Bound

This module proves **Clause 1** of `Claim.trappedSurfaceVisibility`
(`trapped_surface_shadow_area_bound`) together with the unconditional corollary of **Clause 2**
(`cauchy_exterior_strip_censorship_of_ncc`):

1. **Local Hitting-Patch Implicit Function Theorem (`exists_local_hitting_patch`):**
   Around every hit tuple `(x₀, s₀, y₀, τ₀)` (`x₀ ∈ F.U_S`, `0 < s₀`, `(x₀, s₀) ∈ F.rayDomain D hs σ`,
   `(y₀, τ₀) ∈ sheetDomain N.τ_end`, `F.rayMap D hs σ (x₀, s₀) = N.Φ (y₀, τ₀)`), transversality
   `g(v_end, K_q) < 0` (`null_ray_transverse_to_sheet`) and spacelike nondegeneracy of the cuts of
   `N` make the `4`-variable fiber differential `(δs, δy, δτ) ↦ δs • v_end - (d_y N.Φ δy + δτ • K_q)`
   a linear isomorphism onto `T_{q₀} M`, yielding an open core neighborhood `x₀ ∈ U_core ⊆ K_patch
   ⊆ U_patch ⊆ F.U_S`, an open hit neighborhood `O_hit ∋ (s₀, y₀, τ₀)`, and smooth functions
   `(s_hit, y_hit, τ_hit)` on `U_patch` uniquely parameterizing all local hits in `U_core × O_hit`.
2. **Universal Incoming-Sheet Bulk Causal-Shadow Area Bound (`trapped_surface_shadow_area_bound`):**
   Combining first arrival on `frontier (J^+(S)) \ S` (`firstArrival_spec`), `S`-orthogonal
   maximizing null generator extraction (`exists_maximizing_null_normal_to_frontier`), single-hit
   uniqueness (`single_hit_along_future_null_ray`), two-leg Jacobi `gramDet2` non-expansion
   (`two_leg_hitting_patch_gramDet2_le`), and countable compact patch disjointification yields
   `Area(B_end ∩ J^+(S)) ≤ 2 Area(S) < ⊤` with no requirement of affine completeness or conformal
   completion and allowing arbitrary caustics, focal points, cut points, and creases on `∂J^+(S)`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle FiberBundle MeasureTheory
open scoped Manifold ContDiff Topology BigOperators ENNReal

namespace TruthMines.Results.TrappedSurfaceVisibility

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow

local notation "I₄" => 𝓘(ℝ, V₄)
local notation "I₂" => 𝓘(ℝ, V₂)
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

/-! ### 1. Topological Exhaustion and Block-Triangular Linear Equivalence Helpers -/

/-- Any open subset `U_open ⊆ e_S.source` of a `2`-manifold chart domain is a monotone countable
union of compact subsets `C : ℕ → Set S`. -/
private lemma open_subset_chart_eq_iUnion_compact
    {S : Type*} [TopologicalSpace S]
    (e_S : OpenPartialHomeomorph S V₂)
    {U_open : Set S} (hU : IsOpen U_open) (hsub : U_open ⊆ e_S.source) :
    ∃ C : ℕ → Set S,
      (∀ r : ℕ, IsCompact (C r)) ∧
      (∀ r : ℕ, C r ⊆ U_open) ∧
      Monotone C ∧
      (⋃ r : ℕ, C r) = U_open := by
  classical
  let V_open : Set V₂ := e_S.target ∩ e_S.symm ⁻¹' U_open
  have hV_open : IsOpen V_open :=
    e_S.continuousOn_symm.isOpen_inter_preimage e_S.open_target hU
  let F_r : ℕ → Set V₂ := fun r =>
    if V_openᶜ.Nonempty then
      Metric.closedBall (0 : V₂) r ∩ {z : V₂ | ((r : ℝ) + 1)⁻¹ ≤ Metric.infDist z V_openᶜ}
    else
      Metric.closedBall (0 : V₂) r
  have hF_comp : ∀ r : ℕ, IsCompact (F_r r) := by
    intro r
    dsimp only [F_r]
    split_ifs with hne
    · exact (isCompact_closedBall (0 : V₂) r).inter_right
        (isClosed_le continuous_const (Metric.continuous_infDist_pt V_openᶜ))
    · exact isCompact_closedBall (0 : V₂) r
  have hF_sub : ∀ r : ℕ, F_r r ⊆ V_open := by
    intro r z hz
    dsimp only [F_r] at hz
    split_ifs at hz with hne
    · have hpos : 0 < Metric.infDist z V_openᶜ :=
        lt_of_lt_of_le (by positivity) hz.2
      have hnot : z ∉ closure V_openᶜ :=
        (Metric.infDist_pos_iff_notMem_closure hne).mpr hpos
      rw [hV_open.isClosed_compl.closure_eq] at hnot
      exact Set.notMem_compl_iff.mp hnot
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
      rw [hne]; trivial
  have hF_mono : Monotone F_r := by
    intro r₁ r₂ hr z hz
    have hr_cast : (r₁ : ℝ) ≤ (r₂ : ℝ) := Nat.cast_le.mpr hr
    dsimp only [F_r] at hz ⊢
    split_ifs at hz ⊢ with hne
    · refine ⟨Metric.closedBall_subset_closedBall hr_cast hz.1, ?_⟩
      exact le_trans (inv_anti₀ (by positivity : (0 : ℝ) < (r₁ : ℝ) + 1) (by linarith)) hz.2
    · exact Metric.closedBall_subset_closedBall hr_cast hz
  have hF_union : (⋃ r : ℕ, F_r r) = V_open := by
    ext z; constructor
    · intro hz; obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hz; exact hF_sub r hr
    · intro hzV
      dsimp only [F_r]
      by_cases hne : V_openᶜ.Nonempty
      · have hnot : z ∉ closure V_openᶜ := by
          rw [hV_open.isClosed_compl.closure_eq]; exact fun hc => hc hzV
        have hpos : 0 < Metric.infDist z V_openᶜ :=
          (Metric.infDist_pos_iff_notMem_closure hne).mp hnot
        obtain ⟨r₁, hr₁⟩ := exists_nat_ge ‖z‖
        obtain ⟨r₂, hr₂⟩ := exists_nat_gt (Metric.infDist z V_openᶜ)⁻¹
        let r := max r₁ r₂
        refine Set.mem_iUnion.mpr ⟨r, ?_⟩
        simp only [hne, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right]
          exact le_trans hr₁ (Nat.cast_le.mpr (le_max_left r₁ r₂))
        · have hlt : (Metric.infDist z V_openᶜ)⁻¹ < (r : ℝ) + 1 := by
            have h1 : (r₂ : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (le_max_right r₁ r₂)
            linarith
          exact (inv_le_comm₀ (by positivity) hpos).mpr hlt.le
      · obtain ⟨r, hr⟩ := exists_nat_ge ‖z‖
        refine Set.mem_iUnion.mpr ⟨r, ?_⟩
        simp only [hne, ↓reduceIte, Metric.mem_closedBall, dist_zero_right]
        exact hr
  let C : ℕ → Set S := fun r => e_S.symm '' F_r r
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro r
    exact (hF_comp r).image_of_continuousOn
      (e_S.continuousOn_symm.mono fun z hz => (hF_sub r hz).1)
  · intro r x hx
    rcases hx with ⟨z, hz, rfl⟩
    exact (hF_sub r hz).2
  · intro r₁ r₂ hr
    exact Set.image_mono (hF_mono hr)
  · ext x; constructor
    · intro hx
      obtain ⟨r, ⟨z, hz, rfl⟩⟩ := Set.mem_iUnion.mp hx
      exact (hF_sub r hz).2
    · intro hxU
      have hzV : e_S x ∈ V_open :=
        ⟨e_S.map_source (hsub hxU), by change e_S.symm (e_S x) ∈ U_open; rwa [e_S.left_inv (hsub hxU)]⟩
      rw [← hF_union] at hzV
      obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hzV
      exact Set.mem_iUnion.mpr ⟨r, ⟨e_S x, hr, e_S.left_inv (hsub hxU)⟩⟩

/-- Intersecting a compact set `K` with the preimage of a closed set `Z` under a map continuous on
`K` yields a compact set. -/
private lemma isCompact_inter_preimage_of_continuousOn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} (hK : IsCompact K) {φ : X → Y} (hφ : ContinuousOn φ K)
    {Z : Set Y} (hZ : IsClosed Z) :
    IsCompact (K ∩ φ ⁻¹' Z) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcl : IsClosed ((K.domRestrict φ) ⁻¹' Z) :=
    hZ.preimage (continuousOn_iff_continuous_domRestrict.mp hφ)
  have himg : ((↑) : K → X) '' ((K.domRestrict φ) ⁻¹' Z) = K ∩ φ ⁻¹' Z := by
    ext x; constructor
    · rintro ⟨⟨x, hxK⟩, hxZ, rfl⟩; exact ⟨hxK, hxZ⟩
    · rintro ⟨hxK, hxZ⟩; exact ⟨⟨x, hxK⟩, hxZ, rfl⟩
  rw [← himg]
  exact hcl.isCompact.image continuous_subtype_val

/-- Explicit `ℝ`-linear isomorphism `(ℝ × (V₂ × ℝ)) ≃ₗ[ℝ] V₄`. -/
private def param4LinearEquivV4 : (ℝ × (V₂ × ℝ)) ≃ₗ[ℝ] V₄ where
  toFun := fun w => WithLp.toLp 2 ![w.1, w.2.1 0, w.2.1 1, w.2.2]
  map_add' := fun w₁ w₂ => by
    ext i; fin_cases i <;> simp
  map_smul' := fun c w => by
    ext i; fin_cases i <;> simp
  invFun := fun u => (u 0, (WithLp.toLp 2 ![u 1, u 2], u 3))
  left_inv := fun ⟨a, ⟨v, b⟩⟩ => by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    ext j; fin_cases j <;> rfl
  right_inv := fun u => by
    ext i; fin_cases i <;> rfl

/-- Any block-triangular continuous linear map `(δz, δw) ↦ (δz, L_S δz + L_w δw)` on
`V₂ × (ℝ × (V₂ × ℝ)) → V₂ × V₄` whose fiber block `L_w : (ℝ × (V₂ × ℝ)) →L[ℝ] V₄` is injective
upgrades to a `ContinuousLinearEquiv`. -/
private def blockTriangularEquiv
    (L_S : V₂ →L[ℝ] V₄) (L_w : (ℝ × (V₂ × ℝ)) →L[ℝ] V₄)
    (hLw_inj : Function.Injective L_w) :
    (V₂ × (ℝ × (V₂ × ℝ))) ≃L[ℝ] (V₂ × V₄) := by
  let endo : V₄ →ₗ[ℝ] V₄ := L_w.toLinearMap.comp param4LinearEquivV4.symm.toLinearMap
  have hendo_inj : Function.Injective endo :=
    hLw_inj.comp param4LinearEquivV4.symm.injective
  let e_endo : V₄ ≃ₗ[ℝ] V₄ := LinearEquiv.ofInjectiveEndo endo hendo_inj
  let e_w_lin : (ℝ × (V₂ × ℝ)) ≃ₗ[ℝ] V₄ := param4LinearEquivV4.trans e_endo
  have he_w_apply : ∀ w : ℝ × (V₂ × ℝ), e_w_lin w = L_w w := fun w => by
    change L_w (param4LinearEquivV4.symm (param4LinearEquivV4 w)) = L_w w
    rw [param4LinearEquivV4.symm_apply_apply]
  let e_w : (ℝ × (V₂ × ℝ)) ≃L[ℝ] V₄ := e_w_lin.toContinuousLinearEquiv
  have he_w_coe : ∀ w : ℝ × (V₂ × ℝ), e_w w = L_w w := he_w_apply
  let π₁_dom := ContinuousLinearMap.fst ℝ V₂ (ℝ × (V₂ × ℝ))
  let π₂_dom := ContinuousLinearMap.snd ℝ V₂ (ℝ × (V₂ × ℝ))
  let T_fwd : (V₂ × (ℝ × (V₂ × ℝ))) →L[ℝ] (V₂ × V₄) :=
    π₁_dom.prod (L_S.comp π₁_dom + L_w.comp π₂_dom)
  let π₁_cod := ContinuousLinearMap.fst ℝ V₂ V₄
  let π₂_cod := ContinuousLinearMap.snd ℝ V₂ V₄
  let T_inv : (V₂ × V₄) →L[ℝ] (V₂ × (ℝ × (V₂ × ℝ))) :=
    π₁_cod.prod (e_w.symm.toContinuousLinearMap.comp (π₂_cod - L_S.comp π₁_cod))
  refine ContinuousLinearEquiv.equivOfInverse T_fwd T_inv ?_ ?_
  · intro ⟨z, w⟩
    refine Prod.ext rfl ?_
    change e_w.symm ((L_S z + L_w w) - L_S z) = w
    rw [add_sub_cancel_left, ← he_w_coe w, e_w.symm_apply_apply]
  · intro ⟨z, u⟩
    refine Prod.ext rfl ?_
    change L_S z + L_w (e_w.symm (u - L_S z)) = u
    rw [← he_w_coe (e_w.symm (u - L_S z)), e_w.apply_symm_apply, add_sub_cancel]

/-! ### 2. Local Hitting-Patch Implicit Function Theorem -/

/-- **Local Hitting-Patch Implicit Function Theorem (`exists_local_hitting_patch`):**
around any transverse hit `(x₀, s₀, y₀, τ₀)` (`x₀ ∈ F.U_S`, `0 < s₀`, `(x₀, s₀) ∈ F.rayDomain D hs σ`,
`(y₀, τ₀) ∈ sheetDomain N.τ_end`, `F.rayMap D hs σ (x₀, s₀) = N.Φ (y₀, τ₀)`), there exist nested
sets `x₀ ∈ U_core ⊆ K_patch ⊆ U_patch ⊆ F.U_S` (`U_core` and `U_patch` open, `K_patch` compact),
an open neighborhood `O_hit ⊆ ℝ × (B₀ × ℝ)` of `(s₀, (y₀, τ₀))`, and smooth maps
`s_hit : S → ℝ`, `y_hit : S → B₀`, `τ_hit : S → ℝ` on `U_patch` solving
`F.rayMap D hs σ (x, s_hit x) = N.Φ (y_hit x, τ_hit x)` with `0 < s_hit x` and uniquely
parameterizing all hits in `U_core × O_hit`. -/
theorem exists_local_hitting_patch
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    {W : WeaklyFutureTrappedSurface g T D S}
    (F : LocalNullNormalFrame W) (σ : Bool)
    {B₀ : Type*} [TopologicalSpace B₀] [T2Space B₀] [SecondCountableTopology B₀]
    [SigmaCompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀]
    [ChartedSpace V₂ B₀] [IsManifold I₂ ∞ B₀]
    (N : AchronalIncomingNullSheet g T D (Set.range W.ι) B₀)
    {x₀ : S} (hx₀ : x₀ ∈ F.U_S)
    {s₀ : ℝ} (hs₀_pos : 0 < s₀) (hs₀_dom : (x₀, s₀) ∈ F.rayDomain D hs σ)
    {y₀ : B₀} {τ₀ : ℝ} (hdom_N : (y₀, τ₀) ∈ sheetDomain N.τ_end)
    (hhit : F.rayMap D hs σ (x₀, s₀) = N.Φ (y₀, τ₀)) :
    ∃ (U_patch K_patch U_core : Set S) (O_hit : Set (ℝ × (B₀ × ℝ)))
      (s_hit : S → ℝ) (y_hit : S → B₀) (τ_hit : S → ℝ),
      IsOpen U_patch ∧ IsCompact K_patch ∧ IsOpen U_core ∧ IsOpen O_hit ∧
      x₀ ∈ U_core ∧ U_core ⊆ K_patch ∧ K_patch ⊆ U_patch ∧ U_patch ⊆ F.U_S ∧
      (s₀, (y₀, τ₀)) ∈ O_hit ∧
      ContMDiffOn I₂ 𝓘(ℝ, ℝ) ∞ s_hit U_patch ∧
      ContMDiffOn I₂ I₂ ∞ y_hit U_patch ∧
      ContMDiffOn I₂ 𝓘(ℝ, ℝ) ∞ τ_hit U_patch ∧
      (∀ x ∈ U_patch,
        0 < s_hit x ∧
        (x, s_hit x) ∈ F.rayDomain D hs σ ∧
        (y_hit x, τ_hit x) ∈ N.U_sheet ∧
        F.rayMap D hs σ (x, s_hit x) = N.Φ (y_hit x, τ_hit x)) ∧
      (∀ x ∈ U_core, ∀ s : ℝ, ∀ y : B₀, ∀ τ : ℝ,
        (s, (y, τ)) ∈ O_hit →
        F.rayMap D hs σ (x, s) = N.Φ (y, τ) →
          s = s_hit x ∧ y = y_hit x ∧ τ = τ_hit x) := by
  let q₀ : M := N.Φ (y₀, τ₀)
  have hq₀_ray : F.rayMap D hs σ (x₀, s₀) = q₀ := hhit
  have hq_U : (y₀, τ₀) ∈ N.U_sheet := N.domain_sub hdom_N
  let e_S := F.e_S
  have he_S : e_S ∈ IsManifold.maximalAtlas I₂ ∞ S := F.mem_atlas_S
  have hx₀_src : x₀ ∈ e_S.source := F.sub_chart_S hx₀
  let z_S₀ : V₂ := e_S x₀
  have hzS₀_tgt : z_S₀ ∈ e_S.target := e_S.map_source hx₀_src
  let e_B := chartAt V₂ y₀
  have he_B : e_B ∈ IsManifold.maximalAtlas I₂ ∞ B₀ := IsManifold.chart_mem_maximalAtlas y₀
  have hy₀_src : y₀ ∈ e_B.source := mem_chart_source V₂ y₀
  let z_B₀ : V₂ := e_B y₀
  have hzB₀_tgt : z_B₀ ∈ e_B.target := e_B.map_source hy₀_src
  let e_M := chartAt V₄ q₀
  have he_M : e_M ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas q₀
  have hq₀_M : q₀ ∈ e_M.source := mem_chart_source V₄ q₀
  -- Local chart expression `R_loc` of `F.rayMap D hs σ`
  have ⟨hray_open, hray_sm⟩ := F.isOpen_and_smoothOn_rayMap D hs σ
  let W_R0 : Set (V₂ × ℝ) :=
    (e_S.target ×ˢ Set.univ) ∩
      (fun p : V₂ × ℝ => (e_S.symm p.1, p.2)) ⁻¹' F.rayDomain D hs σ
  have hWR0_open : IsOpen W_R0 := by
    have hcs : ContinuousOn (fun p : V₂ × ℝ => (e_S.symm p.1, p.2)) (e_S.target ×ˢ Set.univ) :=
      (e_S.continuousOn_symm.comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd
    exact hcs.isOpen_inter_preimage (e_S.open_target.prod isOpen_univ) hray_open
  have hRsym_sm : ContMDiffOn 𝓘(ℝ, V₂ × ℝ) I₄ ∞
      (fun p : V₂ × ℝ => F.rayMap D hs σ (e_S.symm p.1, p.2)) W_R0 := by
    intro p hp
    have hfst_p : ContMDiffAt 𝓘(ℝ, V₂ × ℝ) I₂ ∞ Prod.fst p :=
      contDiff_fst.contDiffAt.contMDiffAt
    have hsnd_p : ContMDiffAt 𝓘(ℝ, V₂ × ℝ) 𝓘(ℝ, ℝ) ∞ Prod.snd p :=
      contDiff_snd.contDiffAt.contMDiffAt
    have hsym_at : ContMDiffAt 𝓘(ℝ, V₂ × ℝ) (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) ∞
        (fun p' : V₂ × ℝ => (e_S.symm p'.1, p'.2)) p :=
      ((contMDiffAt_symm_of_mem_maximalAtlas he_S hp.1.1).comp p hfst_p).prodMk hsnd_p
    exact ((hray_sm.contMDiffAt (hray_open.mem_nhds hp.2)).comp p hsym_at).contMDiffWithinAt
  let W_R : Set (V₂ × ℝ) :=
    W_R0 ∩ (fun p : V₂ × ℝ => F.rayMap D hs σ (e_S.symm p.1, p.2)) ⁻¹' e_M.source
  have hWR_open : IsOpen W_R :=
    hRsym_sm.continuousOn.isOpen_inter_preimage hWR0_open e_M.open_source
  let R_loc : V₂ × ℝ → V₄ := fun p => e_M (F.rayMap D hs σ (e_S.symm p.1, p.2))
  have hRloc_sm : ContDiffOn ℝ ∞ R_loc W_R := by
    intro p hp
    have h1 := hRsym_sm.contMDiffAt (hWR0_open.mem_nhds hp.1)
    have h2 := contMDiffAt_of_mem_maximalAtlas he_M hp.2
    exact (h2.comp p h1).contDiffAt.contDiffWithinAt
  have hp₀_WR : (z_S₀, s₀) ∈ W_R := by
    refine ⟨⟨⟨hzS₀_tgt, trivial⟩, ?_⟩, ?_⟩
    · change (e_S.symm (e_S x₀), s₀) ∈ F.rayDomain D hs σ
      rw [e_S.left_inv hx₀_src]; exact hs₀_dom
    · change F.rayMap D hs σ (e_S.symm (e_S x₀), s₀) ∈ e_M.source
      rw [e_S.left_inv hx₀_src, hq₀_ray]; exact hq₀_M
  -- Local chart expression `Φ_loc` of `N.Φ`
  let W_Φ0 : Set (V₂ × ℝ) :=
    (e_B.target ×ˢ Set.univ) ∩ (fun q : V₂ × ℝ => (e_B.symm q.1, q.2)) ⁻¹' N.U_sheet
  have hWΦ0_open : IsOpen W_Φ0 := by
    have hcs : ContinuousOn (fun q : V₂ × ℝ => (e_B.symm q.1, q.2)) (e_B.target ×ˢ Set.univ) :=
      (e_B.continuousOn_symm.comp continuousOn_fst fun q hq => hq.1).prodMk continuousOn_snd
    exact hcs.isOpen_inter_preimage (e_B.open_target.prod isOpen_univ) N.isOpen_U
  have hΦsym_sm : ContMDiffOn 𝓘(ℝ, V₂ × ℝ) I₄ ∞
      (fun q : V₂ × ℝ => N.Φ (e_B.symm q.1, q.2)) W_Φ0 := by
    intro q hq
    have hfst_q : ContMDiffAt 𝓘(ℝ, V₂ × ℝ) I₂ ∞ Prod.fst q :=
      contDiff_fst.contDiffAt.contMDiffAt
    have hsnd_q : ContMDiffAt 𝓘(ℝ, V₂ × ℝ) 𝓘(ℝ, ℝ) ∞ Prod.snd q :=
      contDiff_snd.contDiffAt.contMDiffAt
    have hsym_at : ContMDiffAt 𝓘(ℝ, V₂ × ℝ) (ModelWithCorners.prod I₂ 𝓘(ℝ, ℝ)) ∞
        (fun q' : V₂ × ℝ => (e_B.symm q'.1, q'.2)) q :=
      ((contMDiffAt_symm_of_mem_maximalAtlas he_B hq.1.1).comp q hfst_q).prodMk hsnd_q
    exact ((N.smooth_Φ.contMDiffAt (N.isOpen_U.mem_nhds hq.2)).comp q hsym_at).contMDiffWithinAt
  let W_Φ : Set (V₂ × ℝ) :=
    W_Φ0 ∩ (fun q : V₂ × ℝ => N.Φ (e_B.symm q.1, q.2)) ⁻¹' e_M.source
  have hWΦ_open : IsOpen W_Φ :=
    hΦsym_sm.continuousOn.isOpen_inter_preimage hWΦ0_open e_M.open_source
  let Φ_loc : V₂ × ℝ → V₄ := fun q => e_M (N.Φ (e_B.symm q.1, q.2))
  have hΦloc_sm : ContDiffOn ℝ ∞ Φ_loc W_Φ := by
    intro q hq
    have h1 := hΦsym_sm.contMDiffAt (hWΦ0_open.mem_nhds hq.1)
    have h2 := contMDiffAt_of_mem_maximalAtlas he_M hq.2
    exact (h2.comp q h1).contDiffAt.contDiffWithinAt
  have hq₀_WΦ : (z_B₀, τ₀) ∈ W_Φ := by
    refine ⟨⟨⟨hzB₀_tgt, trivial⟩, ?_⟩, ?_⟩
    · change (e_B.symm (e_B y₀), τ₀) ∈ N.U_sheet
      rw [e_B.left_inv hy₀_src]; exact hq_U
    · change N.Φ (e_B.symm (e_B y₀), τ₀) ∈ e_M.source
      rw [e_B.left_inv hy₀_src]; exact hq₀_M
  -- Combined `6`-dimensional IFT map `Ψ : V₂ × (ℝ × (V₂ × ℝ)) → V₂ × V₄`
  let π₁ := ContinuousLinearMap.fst ℝ V₂ (ℝ × (V₂ × ℝ))
  let π₂ := ContinuousLinearMap.snd ℝ V₂ (ℝ × (V₂ × ℝ))
  let π_s := ContinuousLinearMap.fst ℝ ℝ (V₂ × ℝ)
  let π_Φ_w := ContinuousLinearMap.snd ℝ ℝ (V₂ × ℝ)
  let π_R : (V₂ × (ℝ × (V₂ × ℝ))) →L[ℝ] (V₂ × ℝ) := π₁.prod (π_s.comp π₂)
  let π_Φ : (V₂ × (ℝ × (V₂ × ℝ))) →L[ℝ] (V₂ × ℝ) := π_Φ_w.comp π₂
  let W_dom : Set (V₂ × (ℝ × (V₂ × ℝ))) := π_R ⁻¹' W_R ∩ π_Φ ⁻¹' W_Φ
  have hWdom_open : IsOpen W_dom :=
    (hWR_open.preimage π_R.continuous).inter (hWΦ_open.preimage π_Φ.continuous)
  let a₀ : V₂ × (ℝ × (V₂ × ℝ)) := (z_S₀, (s₀, (z_B₀, τ₀)))
  have ha₀_Wdom : a₀ ∈ W_dom := ⟨hp₀_WR, hq₀_WΦ⟩
  let Ψ : (V₂ × (ℝ × (V₂ × ℝ))) → (V₂ × V₄) :=
    fun a => (a.1, R_loc (π_R a) - Φ_loc (π_Φ a))
  have hΨ_on : ContDiffOn ℝ ∞ Ψ W_dom :=
    π₁.contDiff.contDiffOn.prodMk
      ((hRloc_sm.comp π_R.contDiff.contDiffOn fun _ ha => ha.1).sub
        (hΦloc_sm.comp π_Φ.contDiff.contDiffOn fun _ ha => ha.2))
  have hΨ_a₀ : Ψ a₀ = (z_S₀, 0) := by
    refine Prod.ext rfl ?_
    change e_M (F.rayMap D hs σ (e_S.symm (e_S x₀), s₀)) -
      e_M (N.Φ (e_B.symm (e_B y₀), τ₀)) = 0
    rw [e_S.left_inv hx₀_src, e_B.left_inv hy₀_src, hq₀_ray, sub_self]
  -- Exact Fréchet derivative of `Ψ` at `a₀` and injectivity of its `4`-variable fiber block `L_w`
  let DR : (V₂ × ℝ) →L[ℝ] V₄ := fderiv ℝ R_loc (z_S₀, s₀)
  let DΦ : (V₂ × ℝ) →L[ℝ] V₄ := fderiv ℝ Φ_loc (z_B₀, τ₀)
  have hR_fd : HasFDerivAt R_loc DR (z_S₀, s₀) :=
    ((hRloc_sm.contDiffAt (hWR_open.mem_nhds hp₀_WR)).differentiableAt (by simp)).hasFDerivAt
  have hΦ_fd : HasFDerivAt Φ_loc DΦ (z_B₀, τ₀) :=
    ((hΦloc_sm.contDiffAt (hWΦ_open.mem_nhds hq₀_WΦ)).differentiableAt (by simp)).hasFDerivAt
  let L_S : V₂ →L[ℝ] V₄ := DR.comp (ContinuousLinearMap.inl ℝ V₂ ℝ)
  let L_w : (ℝ × (V₂ × ℝ)) →L[ℝ] V₄ :=
    (DR.comp (ContinuousLinearMap.inr ℝ V₂ ℝ)).comp π_s - DΦ.comp π_Φ_w
  have hLw_inj : Function.Injective L_w := by
    let u₀ := TotalSpace.mk' V₄ (W.ι x₀) (F.ν_sheet σ x₀)
    let γ_ray := maximalGeodesic D hs u₀
    let v_end : TangentSpace I₄ q₀ :=
      show TangentSpace I₄ q₀ from (curveVelocity (I := I₄) γ_ray s₀ : V₄)
    let K_q : TangentSpace I₄ q₀ :=
      curveVelocity (I := I₄) (fun τ' => N.Φ (y₀, τ')) τ₀
    have hnn₀ : IsFutureNullNormal g T W.ι x₀ (F.ν_sheet σ x₀) := F.is_null_normal σ x₀ hx₀
    have htrans := null_ray_transverse_to_sheet T D hcompat hs N ⟨x₀, rfl⟩
      hnn₀.1 hnn₀.2.1 hnn₀.2.2.1 hs₀_pos hs₀_dom.2 hdom_N hhit
    have hpair_neg : g.form q₀ v_end K_q < 0 := htrans.2.2
    have heM_at : ContMDiffAt I₄ I₄ ∞ e_M q₀ := contMDiffAt_of_mem_maximalAtlas he_M hq₀_M
    -- Identify `DR (0, 1)` with `mfderiv I₄ I₄ e_M q₀ v_end`
    have hDR_vel : DR ((0 : V₂), (1 : ℝ)) = mfderiv I₄ I₄ e_M q₀ v_end := by
      have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ γ_ray s₀ :=
        (maximalGeodesic_spec D hs u₀).1.1.contMDiffAt
          ((geodesicTimeDomain_open D hs u₀).mem_nhds hs₀_dom.2)
      have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₄) (I'' := I₄)
        (g := (e_M : M → V₄)) (f := γ_ray) s₀
        (by change MDifferentiableAt I₄ I₄ (e_M : M → V₄) (F.rayMap D hs σ (x₀, s₀))
            rw [hq₀_ray]; exact heM_at.mdifferentiableAt (by simp))
        (hγ_at.mdifferentiableAt (by simp)) (1 : ℝ)
      have hfn : ((e_M : M → V₄) ∘ γ_ray) = fun s => R_loc (z_S₀, s) := by
        funext s; change e_M (γ_ray s) = e_M (F.rayMap D hs σ (e_S.symm (e_S x₀), s))
        rw [e_S.left_inv hx₀_src]; rfl
      have hline : HasDerivAt (fun s : ℝ => (z_S₀, s)) ((0 : V₂), (1 : ℝ)) s₀ :=
        (hasDerivAt_const s₀ z_S₀).prodMk (hasDerivAt_id s₀)
      have hder : mfderiv 𝓘(ℝ, ℝ) I₄ ((e_M : M → V₄) ∘ γ_ray) s₀ (1 : ℝ) =
          DR ((0 : V₂), (1 : ℝ)) := by
        rw [mfderiv_eq_fderiv, hfn]
        exact (hR_fd.comp_hasDerivAt s₀ hline).deriv
      have hrhs : mfderiv I₄ I₄ (e_M : M → V₄) (γ_ray s₀)
          (mfderiv 𝓘(ℝ, ℝ) I₄ γ_ray s₀ (1 : ℝ)) = mfderiv I₄ I₄ e_M q₀ v_end := by
        have hpt : γ_ray s₀ = q₀ := hq₀_ray
        change mfderiv I₄ I₄ (e_M : M → V₄) (γ_ray s₀) (curveVelocity (I := I₄) γ_ray s₀) = _
        revert hpt
        change ∀ hpt : γ_ray s₀ = q₀,
          mfderiv I₄ I₄ (e_M : M → V₄) (γ_ray s₀) (curveVelocity (I := I₄) γ_ray s₀) =
            mfderiv I₄ I₄ e_M q₀
              (show TangentSpace I₄ q₀ from (curveVelocity (I := I₄) γ_ray s₀ : V₄))
        generalize γ_ray s₀ = p_pt, (curveVelocity (I := I₄) γ_ray s₀ : V₄) = v_pt
        intro hpt; subst hpt; rfl
      exact hder.symm.trans (hc.trans hrhs)
    -- Identify `DΦ (0, 1)` with `mfderiv I₄ I₄ e_M q₀ K_q`
    have hDΦ_vel : DΦ ((0 : V₂), (1 : ℝ)) = mfderiv I₄ I₄ e_M q₀ K_q := by
      have hΦ_sl : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (fun τ => N.Φ (y₀, τ)) τ₀ :=
        (N.smooth_Φ.contMDiffAt (N.isOpen_U.mem_nhds hq_U)).comp τ₀
          (contMDiffAt_const.prodMk contMDiffAt_id)
      have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₄) (I'' := I₄)
        (g := (e_M : M → V₄)) (f := fun τ => N.Φ (y₀, τ)) τ₀
        (heM_at.mdifferentiableAt (by simp)) (hΦ_sl.mdifferentiableAt (by simp)) (1 : ℝ)
      have hfn : ((e_M : M → V₄) ∘ fun τ => N.Φ (y₀, τ)) = fun τ => Φ_loc (z_B₀, τ) := by
        funext τ; change e_M (N.Φ (y₀, τ)) = e_M (N.Φ (e_B.symm (e_B y₀), τ))
        rw [e_B.left_inv hy₀_src]
      have hline : HasDerivAt (fun τ : ℝ => (z_B₀, τ)) ((0 : V₂), (1 : ℝ)) τ₀ :=
        (hasDerivAt_const τ₀ z_B₀).prodMk (hasDerivAt_id τ₀)
      have hder : mfderiv 𝓘(ℝ, ℝ) I₄ ((e_M : M → V₄) ∘ fun τ => N.Φ (y₀, τ)) τ₀ (1 : ℝ) =
          DΦ ((0 : V₂), (1 : ℝ)) := by
        rw [mfderiv_eq_fderiv, hfn]
        exact (hΦ_fd.comp_hasDerivAt τ₀ hline).deriv
      exact hder.symm.trans hc
    -- Identify `DΦ (δz_B, 0)` with `mfderiv I₄ I₄ e_M q₀ (mfderiv I₂ I₄ (fun y => N.Φ (y, τ₀)) y₀ δy)`
    have hDΦ_tan : ∀ δz_B : V₂, ∃ δy : TangentSpace I₂ y₀,
        DΦ (δz_B, (0 : ℝ)) =
          mfderiv I₄ I₄ e_M q₀ (mfderiv I₂ I₄ (fun y => N.Φ (y, τ₀)) y₀ δy) ∧
        (δy = 0 → δz_B = 0) := by
      intro δz_B
      let lin_B : ℝ → V₂ := fun ε => z_B₀ + ε • δz_B
      have hlin_cd : ContDiff ℝ ∞ lin_B :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      have hlin_0 : lin_B 0 = z_B₀ := by simp [lin_B]
      have hlin_der : HasDerivAt lin_B δz_B 0 := by
        simpa [lin_B] using ((hasDerivAt_id (0 : ℝ)).smul_const δz_B).const_add z_B₀
      let γ_B : ℝ → B₀ := fun ε => e_B.symm (lin_B ε)
      have hγB_0 : γ_B 0 = y₀ := by
        change e_B.symm (lin_B 0) = y₀
        rw [hlin_0]; exact e_B.left_inv hy₀_src
      have hγB_at : ContMDiffAt 𝓘(ℝ, ℝ) I₂ ∞ γ_B 0 :=
        (contMDiffAt_symm_of_mem_maximalAtlas he_B (by rw [hlin_0]; exact hzB₀_tgt)).comp 0
          hlin_cd.contDiffAt.contMDiffAt
      let δy : TangentSpace I₂ y₀ :=
        show TangentSpace I₂ y₀ from (curveVelocity (I := I₂) γ_B 0 : V₂)
      have hΦ_cut : ContMDiffAt I₂ I₄ ∞ (fun y => N.Φ (y, τ₀)) y₀ :=
        (N.smooth_Φ.contMDiffAt (N.isOpen_U.mem_nhds hq_U)).comp y₀
          (contMDiffAt_id.prodMk contMDiffAt_const)
      let one_r : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
      have hc1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₂) (I'' := I₄)
        (g := (e_M : M → V₄) ∘ fun y => N.Φ (y, τ₀)) (f := γ_B) 0
        (by rw [hγB_0]; exact (heM_at.comp y₀ hΦ_cut).mdifferentiableAt (by simp))
        (hγB_at.mdifferentiableAt (by simp)) one_r
      have hc2 := mfderiv_comp_apply (I := I₂) (I' := I₄) (I'' := I₄)
        (g := (e_M : M → V₄)) (f := fun y => N.Φ (y, τ₀)) y₀
        (heM_at.mdifferentiableAt (by simp)) (hΦ_cut.mdifferentiableAt (by simp)) δy
      have hpt_cast : mfderiv I₂ I₄ ((e_M : M → V₄) ∘ fun y => N.Φ (y, τ₀)) (γ_B 0)
          (mfderiv 𝓘(ℝ, ℝ) I₂ γ_B 0 one_r) =
          mfderiv I₂ I₄ ((e_M : M → V₄) ∘ fun y => N.Φ (y, τ₀)) y₀ δy := by
        have h0 := hγB_0
        change mfderiv I₂ I₄ ((e_M : M → V₄) ∘ fun y => N.Φ (y, τ₀)) (γ_B 0)
            (curveVelocity (I := I₂) γ_B 0) = _
        revert h0
        change ∀ h0 : γ_B 0 = y₀,
          mfderiv I₂ I₄ ((e_M : M → V₄) ∘ fun y => N.Φ (y, τ₀)) (γ_B 0)
            (curveVelocity (I := I₂) γ_B 0) =
          mfderiv I₂ I₄ ((e_M : M → V₄) ∘ fun y => N.Φ (y, τ₀)) y₀
            (show TangentSpace I₂ y₀ from (curveVelocity (I := I₂) γ_B 0 : V₂))
        generalize γ_B 0 = y_pt, (curveVelocity (I := I₂) γ_B 0 : V₂) = w_pt
        intro h0; subst h0; rfl
      have hline : HasDerivAt (fun ε : ℝ => (lin_B ε, τ₀)) (δz_B, (0 : ℝ)) 0 :=
        hlin_der.prodMk (hasDerivAt_const 0 τ₀)
      have hΦ_fd0 : HasFDerivAt Φ_loc DΦ (lin_B 0, τ₀) := by
        rw [hlin_0]; exact hΦ_fd
      have hder : mfderiv 𝓘(ℝ, ℝ) I₄ (((e_M : M → V₄) ∘ fun y => N.Φ (y, τ₀)) ∘ γ_B) 0 one_r =
          DΦ (δz_B, (0 : ℝ)) := by
        rw [mfderiv_eq_fderiv]
        exact (hΦ_fd0.comp_hasDerivAt 0 hline).deriv
      refine ⟨δy, hder.symm.trans (hc1.trans (hpt_cast.trans hc2)), ?_⟩
      intro hδy0
      have heB_at : ContMDiffAt I₂ I₂ ∞ e_B y₀ := contMDiffAt_of_mem_maximalAtlas he_B hy₀_src
      have hc_B := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I₂) (I'' := I₂)
        (g := (e_B : B₀ → V₂)) (f := γ_B) 0
        (by rw [hγB_0]; exact heB_at.mdifferentiableAt (by simp))
        (hγB_at.mdifferentiableAt (by simp)) one_r
      have hpt_B : mfderiv I₂ I₂ (e_B : B₀ → V₂) (γ_B 0) (mfderiv 𝓘(ℝ, ℝ) I₂ γ_B 0 one_r) =
          mfderiv I₂ I₂ (e_B : B₀ → V₂) y₀ δy := by
        have h0 := hγB_0
        change mfderiv I₂ I₂ (e_B : B₀ → V₂) (γ_B 0) (curveVelocity (I := I₂) γ_B 0) = _
        revert h0
        change ∀ h0 : γ_B 0 = y₀,
          mfderiv I₂ I₂ (e_B : B₀ → V₂) (γ_B 0) (curveVelocity (I := I₂) γ_B 0) =
          mfderiv I₂ I₂ (e_B : B₀ → V₂) y₀
            (show TangentSpace I₂ y₀ from (curveVelocity (I := I₂) γ_B 0 : V₂))
        generalize γ_B 0 = y_pt, (curveVelocity (I := I₂) γ_B 0 : V₂) = w_pt
        intro h0; subst h0; rfl
      have hev_B : ((e_B : B₀ → V₂) ∘ γ_B) =ᶠ[𝓝 (0 : ℝ)] lin_B := by
        filter_upwards [hlin_cd.continuous.continuousAt.preimage_mem_nhds
          (e_B.open_target.mem_nhds (by rw [hlin_0]; exact hzB₀_tgt))] with ε hε
        exact e_B.right_inv hε
      have hder_B : mfderiv 𝓘(ℝ, ℝ) I₂ ((e_B : B₀ → V₂) ∘ γ_B) 0 one_r = δz_B := by
        rw [mfderiv_eq_fderiv]
        exact (hlin_der.congr_of_eventuallyEq hev_B).deriv
      have hzero_rhs : mfderiv I₂ I₂ (e_B : B₀ → V₂) y₀ δy = 0 := by rw [hδy0, map_zero]
      exact hder_B.symm.trans (hc_B.trans (hpt_B.trans hzero_rhs))
    -- Now prove `Function.Injective L_w` via linearity (`L_w w = 0 → w = 0`)
    intro w₁ w₂ hLw_eq
    have hLw0 : L_w (w₁ - w₂) = 0 := by rw [map_sub, hLw_eq, sub_self]
    suffices hsub0 : w₁ - w₂ = 0 from sub_eq_zero.mp hsub0
    rcases h : w₁ - w₂ with ⟨δs, ⟨δz_B, δτ⟩⟩
    rw [h] at hLw0
    obtain ⟨δy, hDΦ_z, hδy_inj⟩ := hDΦ_tan δz_B
    let de_M := mfderiv I₄ I₄ e_M q₀
    have hDR_s : DR ((0 : V₂), δs) = de_M (δs • v_end) := by
      have hsm : ((0 : V₂), δs) = δs • ((0 : V₂), (1 : ℝ)) := by ext <;> simp
      rw [hsm, map_smul, hDR_vel]
      exact (de_M.map_smul δs v_end).symm
    have hDΦ_decomp : DΦ (δz_B, δτ) =
        de_M (mfderiv I₂ I₄ (fun y => N.Φ (y, τ₀)) y₀ δy + δτ • K_q) := by
      have hsp : (δz_B, δτ) = (δz_B, (0 : ℝ)) + δτ • ((0 : V₂), (1 : ℝ)) := by ext <;> simp
      rw [hsp, map_add, map_smul, hDΦ_z, hDΦ_vel]
      change de_M _ + δτ • de_M K_q = _
      rw [← de_M.map_smul δτ K_q, ← de_M.map_add]
    have hpush_eq : mfderiv I₄ I₄ e_M q₀ (δs • v_end) =
        mfderiv I₄ I₄ e_M q₀ (mfderiv I₂ I₄ (fun y => N.Φ (y, τ₀)) y₀ δy + δτ • K_q) := by
      change DR ((0 : V₂), δs) - DΦ (δz_B, δτ) = 0 at hLw0
      rw [hDR_s, hDΦ_decomp] at hLw0
      exact sub_eq_zero.mp hLw0
    have htan_eq : δs • v_end =
        mfderiv I₂ I₄ (fun y => N.Φ (y, τ₀)) y₀ δy + δτ • K_q :=
      (AtlasChart.deriv_invertible e_M he_M hq₀_M).injective hpush_eq
    have horth_K : g.form q₀ (mfderiv I₂ I₄ (fun y => N.Φ (y, τ₀)) y₀ δy) K_q = 0 :=
      N.orthogonal_cuts (y₀, τ₀) hq_U δy
    have hnull_K : g.form q₀ K_q K_q = 0 := (N.future_null_vel (y₀, τ₀) hq_U).2.2
    have hne_K : K_q ≠ 0 := (N.future_null_vel (y₀, τ₀) hq_U).1
    have hδs0 : δs = 0 := by
      have hp := congrArg (fun v => g.form q₀ v K_q) htan_eq
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        horth_K, hnull_K, mul_zero, add_zero] at hp
      exact (mul_eq_zero.mp hp).resolve_right hpair_neg.ne
    rw [hδs0, zero_smul] at htan_eq
    have hδy0 : δy = 0 := by
      by_contra hne_y
      have hpos := N.spacelike_cuts (y₀, τ₀) hq_U δy hne_y
      have hp := congrArg (fun v => g.form q₀ (mfderiv I₂ I₄ (fun y => N.Φ (y, τ₀)) y₀ δy) v) htan_eq
      simp only [map_zero, map_add, map_smul, smul_eq_mul, horth_K, mul_zero, add_zero] at hp
      exact hpos.ne hp
    have hδz0 : δz_B = 0 := hδy_inj hδy0
    rw [hδy0, map_zero, zero_add] at htan_eq
    have hδτ0 : δτ = 0 := (smul_eq_zero.mp htan_eq.symm).resolve_right hne_K
    rw [hδs0, hδz0, hδτ0]; rfl
  -- Assemble the `ContinuousLinearEquiv` derivative `T_equiv` of `Ψ` at `a₀`
  let T_equiv : (V₂ × (ℝ × (V₂ × ℝ))) ≃L[ℝ] (V₂ × V₄) :=
    blockTriangularEquiv L_S L_w hLw_inj
  have hΨ_cd : ContDiffAt ℝ ∞ Ψ a₀ := hΨ_on.contDiffAt (hWdom_open.mem_nhds ha₀_Wdom)
  have hΨ_fd : HasFDerivAt Ψ (T_equiv : (V₂ × (ℝ × (V₂ × ℝ))) →L[ℝ] (V₂ × V₄)) a₀ := by
    have h1 : HasFDerivAt (fun a : V₂ × (ℝ × (V₂ × ℝ)) => a.1) π₁ a₀ := π₁.hasFDerivAt
    have h2 : HasFDerivAt (fun a => R_loc (π_R a) - Φ_loc (π_Φ a))
        (DR.comp π_R - DΦ.comp π_Φ) a₀ :=
      (hR_fd.comp a₀ π_R.hasFDerivAt).sub (hΦ_fd.comp a₀ π_Φ.hasFDerivAt)
    have hprod : HasFDerivAt Ψ (π₁.prod (DR.comp π_R - DΦ.comp π_Φ)) a₀ := h1.prodMk h2
    have hclm_eq : (T_equiv : (V₂ × (ℝ × (V₂ × ℝ))) →L[ℝ] (V₂ × V₄)) =
        π₁.prod (DR.comp π_R - DΦ.comp π_Φ) := by
      apply ContinuousLinearMap.ext
      rintro ⟨δz, ⟨δs, ⟨δz_B, δτ⟩⟩⟩
      refine Prod.ext rfl ?_
      change L_S δz + (DR ((0 : V₂), δs) - DΦ (δz_B, δτ)) =
        DR (δz, δs) - DΦ (δz_B, δτ)
      have hsplit : (δz, δs) = (δz, (0 : ℝ)) + ((0 : V₂), δs) := by ext <;> simp
      change DR (δz, (0 : ℝ)) + (DR ((0 : V₂), δs) - DΦ (δz_B, δτ)) = _
      rw [hsplit, map_add, add_sub_assoc]
    rwa [hclm_eq]
  -- Apply `ContDiffAt.toOpenPartialHomeomorph` and upgrade `Θ.symm` to `ContDiffOn` on an open target
  let Θ : OpenPartialHomeomorph (V₂ × (ℝ × (V₂ × ℝ))) (V₂ × V₄) :=
    hΨ_cd.toOpenPartialHomeomorph Ψ hΨ_fd (by simp)
  have hΘ_coe : (Θ : (V₂ × (ℝ × (V₂ × ℝ))) → (V₂ × V₄)) = Ψ :=
    ContDiffAt.toOpenPartialHomeomorph_coe hΨ_cd hΨ_fd (by simp)
  have ha₀_Θ : a₀ ∈ Θ.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source hΨ_cd hΨ_fd (by simp)
  have h_inv_nhds : { a : V₂ × (ℝ × (V₂ × ℝ)) |
      ∃ e : (V₂ × (ℝ × (V₂ × ℝ))) ≃L[ℝ] (V₂ × V₄),
        (e : (V₂ × (ℝ × (V₂ × ℝ))) →L[ℝ] (V₂ × V₄)) = fderiv ℝ Ψ a } ∈ 𝓝 a₀ := by
    have hnhd := T_equiv.nhds
    rw [← hΨ_fd.fderiv] at hnhd
    exact (hΨ_cd.fderiv_right (m := 1) (by simp)).continuousAt.preimage_mem_nhds hnhd
  have hpos_open : IsOpen { a : V₂ × (ℝ × (V₂ × ℝ)) | 0 < a.2.1 } :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have h_full_nhds : (W_dom ∩ Θ.source ∩ { a : V₂ × (ℝ × (V₂ × ℝ)) | 0 < a.2.1 }) ∩
      { a | ∃ e : (V₂ × (ℝ × (V₂ × ℝ))) ≃L[ℝ] (V₂ × V₄),
        (e : (V₂ × (ℝ × (V₂ × ℝ))) →L[ℝ] (V₂ × V₄)) = fderiv ℝ Ψ a } ∈ 𝓝 a₀ :=
    Filter.inter_mem
      (((hWdom_open.inter Θ.open_source).inter hpos_open).mem_nhds
        ⟨⟨ha₀_Wdom, ha₀_Θ⟩, hs₀_pos⟩)
      h_inv_nhds
  obtain ⟨W_inv, hWinv_sub, hWinv_open, ha₀_Winv⟩ := mem_nhds_iff.mp h_full_nhds
  let V_tgt : Set (V₂ × V₄) := Θ.target ∩ Θ.symm ⁻¹' W_inv
  have hVtgt_open : IsOpen V_tgt := Θ.isOpen_inter_preimage_symm hWinv_open
  have hb₀_Vtgt : (z_S₀, (0 : V₄)) ∈ V_tgt := by
    have himg : Θ a₀ = (z_S₀, (0 : V₄)) := by rw [hΘ_coe]; exact hΨ_a₀
    refine ⟨?_, ?_⟩
    · rw [← himg]; exact Θ.map_source ha₀_Θ
    · change Θ.symm (z_S₀, (0 : V₄)) ∈ W_inv
      rw [← himg, Θ.left_inv ha₀_Θ]; exact ha₀_Winv
  have hΘsymm_sm : ContDiffOn ℝ ∞ Θ.symm V_tgt := by
    intro b hb
    obtain ⟨⟨⟨h_wdom, _⟩, _⟩, e_b, he_b⟩ := hWinv_sub hb.2
    have hcd_b : ContDiffAt ℝ ∞ Θ (Θ.symm b) := by
      rw [hΘ_coe]; exact hΨ_on.contDiffAt (hWdom_open.mem_nhds h_wdom)
    have hfd_b : HasFDerivAt Θ (e_b : (V₂ × (ℝ × (V₂ × ℝ))) →L[ℝ] (V₂ × V₄)) (Θ.symm b) := by
      have hd := (hcd_b.differentiableAt (by simp)).hasFDerivAt
      rw [hΘ_coe] at hd ⊢
      rwa [← he_b] at hd
    exact (Θ.contDiffAt_symm hb.1 hfd_b hcd_b).contDiffWithinAt
  -- Shrink to a product box `U_z1 ×ˢ O_w ⊆ W_inv` and nested balls around `z_S₀`
  obtain ⟨U_z1, O_w0, hUz1_open, hOw0_open, hzS₀_Uz1, hw₀_Ow0, hprod_Winv⟩ :=
    isOpen_prod_iff.mp hWinv_open z_S₀ (s₀, (z_B₀, τ₀)) ha₀_Winv
  let O_w : Set (ℝ × (V₂ × ℝ)) := O_w0 ∩ (Ioi (0 : ℝ) ×ˢ (e_B.target ×ˢ Set.univ))
  have hOw_open : IsOpen O_w :=
    hOw0_open.inter (isOpen_Ioi.prod (e_B.open_target.prod isOpen_univ))
  have hw₀_Ow : (s₀, (z_B₀, τ₀)) ∈ O_w := ⟨hw₀_Ow0, hs₀_pos, hzB₀_tgt, trivial⟩
  let inl_V : V₂ → V₂ × V₄ := fun z => (z, (0 : V₄))
  have hinl_cd : ContDiff ℝ ∞ inl_V := contDiff_id.prodMk contDiff_const
  let V_S_open : Set V₂ := e_S.target ∩ e_S.symm ⁻¹' F.U_S
  have hVS_open : IsOpen V_S_open :=
    e_S.continuousOn_symm.isOpen_inter_preimage e_S.open_target F.isOpen_U
  let U_z2 : Set V₂ := (U_z1 ∩ V_S_open) ∩ inl_V ⁻¹' V_tgt
  have hUz2_open : IsOpen U_z2 :=
    (hUz1_open.inter hVS_open).inter (hVtgt_open.preimage hinl_cd.continuous)
  have hzS₀_Uz2 : z_S₀ ∈ U_z2 :=
    ⟨⟨hzS₀_Uz1, hzS₀_tgt, by change e_S.symm (e_S x₀) ∈ F.U_S; rwa [e_S.left_inv hx₀_src]⟩,
      hb₀_Vtgt⟩
  obtain ⟨ε_r, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp hUz2_open z_S₀ hzS₀_Uz2
  let r_x : ℝ := ε_r / 2
  have hrx_pos : 0 < r_x := half_pos hε_pos
  have hcball_Uz2 : Metric.closedBall z_S₀ r_x ⊆ U_z2 :=
    (Metric.closedBall_subset_ball (half_lt_self hε_pos)).trans hball_sub
  let r_half : ℝ := r_x / 2
  have hrhalf_pos : 0 < r_half := half_pos hrx_pos
  have hrhalf_lt : r_half < r_x := half_lt_self hrx_pos
  -- Define `U_patch`, `K_patch`, `U_core`, `O_hit`, and `(s_hit, y_hit, τ_hit)`
  let U_patch : Set S := F.U_S ∩ e_S ⁻¹' Metric.ball z_S₀ r_x
  have hUpatch_open : IsOpen U_patch :=
    (e_S.continuousOn.mono F.sub_chart_S).isOpen_inter_preimage F.isOpen_U Metric.isOpen_ball
  let K_patch : Set S := e_S.symm '' Metric.closedBall z_S₀ r_half
  have hcb_half_sub : Metric.closedBall z_S₀ r_half ⊆ U_z2 :=
    (Metric.closedBall_subset_ball hrhalf_lt).trans (Metric.ball_subset_closedBall.trans hcball_Uz2)
  have hKpatch_comp : IsCompact K_patch :=
    (isCompact_closedBall z_S₀ r_half).image_of_continuousOn
      (e_S.continuousOn_symm.mono fun z hz => (hcb_half_sub hz).1.2.1)
  let U_core : Set S := F.U_S ∩ e_S ⁻¹' Metric.ball z_S₀ r_half
  have hUcore_open : IsOpen U_core :=
    (e_S.continuousOn.mono F.sub_chart_S).isOpen_inter_preimage F.isOpen_U Metric.isOpen_ball
  have hx₀_Ucore : x₀ ∈ U_core :=
    ⟨hx₀, by change e_S x₀ ∈ Metric.ball z_S₀ r_half; exact Metric.mem_ball_self hrhalf_pos⟩
  have hUcore_K : U_core ⊆ K_patch := by
    intro x hx
    exact ⟨e_S x, Metric.ball_subset_closedBall hx.2, e_S.left_inv (F.sub_chart_S hx.1)⟩
  have hK_Upatch : K_patch ⊆ U_patch := by
    rintro _ ⟨z, hz, rfl⟩
    have hz_u2 := hcb_half_sub hz
    refine ⟨hz_u2.1.2.2, ?_⟩
    change e_S (e_S.symm z) ∈ Metric.ball z_S₀ r_x
    rw [e_S.right_inv hz_u2.1.2.1]
    exact Metric.closedBall_subset_ball hrhalf_lt hz
  have hUpatch_US : U_patch ⊆ F.U_S := fun _ hx => hx.1
  let O_dom_B : Set (ℝ × (B₀ × ℝ)) := Set.univ ×ˢ (e_B.source ×ˢ Set.univ)
  have hOdomB_open : IsOpen O_dom_B := isOpen_univ.prod (e_B.open_source.prod isOpen_univ)
  let φ_B : (ℝ × (B₀ × ℝ)) → (ℝ × (V₂ × ℝ)) := fun q => (q.1, (e_B q.2.1, q.2.2))
  have hφB_cont : ContinuousOn φ_B O_dom_B :=
    continuousOn_fst.prodMk
      ((e_B.continuousOn.comp (continuous_fst.comp continuous_snd).continuousOn fun q hq => hq.2.1).prodMk
        (continuous_snd.comp continuous_snd).continuousOn)
  let O_hit : Set (ℝ × (B₀ × ℝ)) := O_dom_B ∩ φ_B ⁻¹' O_w
  have hOhit_open : IsOpen O_hit := hφB_cont.isOpen_inter_preimage hOdomB_open hOw_open
  have hpt_Ohit : (s₀, (y₀, τ₀)) ∈ O_hit := ⟨⟨trivial, hy₀_src, trivial⟩, hw₀_Ow⟩
  let g_coord : V₂ → ℝ × (V₂ × ℝ) := fun z => (Θ.symm (inl_V z)).2
  have hg_sm : ContDiffOn ℝ ∞ g_coord U_z2 :=
    contDiff_snd.comp_contDiffOn (hΘsymm_sm.comp hinl_cd.contDiffOn fun _ hz => hz.2)
  let s_hit : S → ℝ := fun x => (g_coord (e_S x)).1
  let y_hit : S → B₀ := fun x => e_B.symm (g_coord (e_S x)).2.1
  let τ_hit : S → ℝ := fun x => (g_coord (e_S x)).2.2
  have heS_maps_U2 : MapsTo e_S U_patch U_z2 := fun x hx =>
    hcball_Uz2 (Metric.ball_subset_closedBall hx.2)
  have heS_sm_Up : ContMDiffOn I₂ I₂ ∞ (e_S : S → V₂) U_patch := fun x hx =>
    (contMDiffAt_of_mem_maximalAtlas he_S (F.sub_chart_S hx.1)).contMDiffWithinAt
  have hs_sm : ContMDiffOn I₂ 𝓘(ℝ, ℝ) ∞ s_hit U_patch :=
    (contDiff_fst.comp_contDiffOn hg_sm).contMDiffOn.comp heS_sm_Up heS_maps_U2
  have hgy_sm : ContDiffOn ℝ ∞ (fun z => (g_coord z).2.1) U_z2 :=
    (contDiff_fst.comp contDiff_snd).comp_contDiffOn hg_sm
  have hgy_maps : MapsTo (fun z => (g_coord z).2.1) U_z2 e_B.target := by
    intro z hz
    have hWinv_z : Θ.symm (inl_V z) ∈ W_inv := hz.2.2
    exact (hWinv_sub hWinv_z).1.1.1.2.1.1.1
  have heBsymm_sm : ContMDiffOn I₂ I₂ ∞ (e_B.symm : V₂ → B₀) e_B.target := fun z hz =>
    (contMDiffAt_symm_of_mem_maximalAtlas he_B hz).contMDiffWithinAt
  have hy_sm : ContMDiffOn I₂ I₂ ∞ y_hit U_patch :=
    (heBsymm_sm.comp hgy_sm.contMDiffOn hgy_maps).comp heS_sm_Up heS_maps_U2
  have hτ_sm : ContMDiffOn I₂ 𝓘(ℝ, ℝ) ∞ τ_hit U_patch :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn hg_sm).contMDiffOn.comp
      heS_sm_Up heS_maps_U2
  refine ⟨U_patch, K_patch, U_core, O_hit, s_hit, y_hit, τ_hit,
    hUpatch_open, hKpatch_comp, hUcore_open, hOhit_open,
    hx₀_Ucore, hUcore_K, hK_Upatch, hUpatch_US, hpt_Ohit,
    hs_sm, hy_sm, hτ_sm, ?_, ?_⟩
  · intro x hx
    have hz_U2 : e_S x ∈ U_z2 := heS_maps_U2 hx
    have hb_V : inl_V (e_S x) ∈ V_tgt := hz_U2.2
    let a_sol := Θ.symm (inl_V (e_S x))
    have ha_Winv : a_sol ∈ W_inv := hb_V.2
    obtain ⟨⟨⟨ha_Wdom, _⟩, hs_pos_a⟩, _⟩ := hWinv_sub ha_Winv
    have hΘ_sol : Ψ a_sol = (e_S x, (0 : V₄)) := by
      rw [← hΘ_coe]; exact Θ.right_inv hb_V.1
    have ha1_eq : a_sol.1 = e_S x := congrArg Prod.fst hΘ_sol
    have hsub_eq : R_loc (π_R a_sol) = Φ_loc (π_Φ a_sol) :=
      sub_eq_zero.mp (congrArg Prod.snd hΘ_sol)
    have hx_src : x ∈ e_S.source := F.sub_chart_S hx.1
    have hs_pos_x : 0 < s_hit x := hs_pos_a
    have hray_dom_x : (x, s_hit x) ∈ F.rayDomain D hs σ := by
      have hr := ha_Wdom.1.1.2
      change (e_S.symm a_sol.1, a_sol.2.1) ∈ F.rayDomain D hs σ at hr
      rwa [ha1_eq, e_S.left_inv hx_src] at hr
    have hsheet_dom_x : (y_hit x, τ_hit x) ∈ N.U_sheet := ha_Wdom.2.1.2
    have hray_M : F.rayMap D hs σ (x, s_hit x) ∈ e_M.source := by
      have hm := ha_Wdom.1.2
      change F.rayMap D hs σ (e_S.symm a_sol.1, a_sol.2.1) ∈ e_M.source at hm
      rwa [ha1_eq, e_S.left_inv hx_src] at hm
    have hΦ_M : N.Φ (y_hit x, τ_hit x) ∈ e_M.source := ha_Wdom.2.2
    have heM_eq : e_M (F.rayMap D hs σ (x, s_hit x)) = e_M (N.Φ (y_hit x, τ_hit x)) := by
      change e_M (F.rayMap D hs σ (e_S.symm a_sol.1, a_sol.2.1)) =
        e_M (N.Φ (y_hit x, τ_hit x)) at hsub_eq
      rwa [ha1_eq, e_S.left_inv hx_src] at hsub_eq
    exact ⟨hs_pos_x, hray_dom_x, hsheet_dom_x, e_M.injOn hray_M hΦ_M heM_eq⟩
  · intro x hx s y τ h_ohit h_eq
    have hx_Up : x ∈ U_patch := hK_Upatch (hUcore_K hx)
    have hx_src : x ∈ e_S.source := F.sub_chart_S hx.1
    have hy_src : y ∈ e_B.source := h_ohit.1.2.1
    have hz_U1 : e_S x ∈ U_z1 := (heS_maps_U2 hx_Up).1.1
    let a_cand : V₂ × (ℝ × (V₂ × ℝ)) := (e_S x, (s, (e_B y, τ)))
    have ha_Winv : a_cand ∈ W_inv := hprod_Winv ⟨hz_U1, h_ohit.2.1⟩
    have ha_Θ : a_cand ∈ Θ.source := (hWinv_sub ha_Winv).1.1.2
    have hΘ_cand : Θ a_cand = inl_V (e_S x) := by
      rw [hΘ_coe]
      refine Prod.ext rfl ?_
      change e_M (F.rayMap D hs σ (e_S.symm (e_S x), s)) -
        e_M (N.Φ (e_B.symm (e_B y), τ)) = 0
      rw [e_S.left_inv hx_src, e_B.left_inv hy_src, h_eq, sub_self]
    have hinv_eq : a_cand = Θ.symm (inl_V (e_S x)) := by
      rw [← hΘ_cand, Θ.left_inv ha_Θ]
    have hw_eq : (s, (e_B y, τ)) = g_coord (e_S x) := congrArg Prod.snd hinv_eq
    have hs_eq : s = s_hit x := congrArg Prod.fst hw_eq
    have hy_chart_eq : e_B y = (g_coord (e_S x)).2.1 :=
      congrArg (fun p => p.2.1) hw_eq
    have hy_eq : y = y_hit x := by
      change y = e_B.symm (g_coord (e_S x)).2.1
      rw [← hy_chart_eq, e_B.left_inv hy_src]
    have hτ_eq : τ = τ_hit x := congrArg (fun p => p.2.2) hw_eq
    exact ⟨hs_eq, hy_eq, hτ_eq⟩

/-! ### 3. Single-Branch Compact-Base Area Contraction and Universal Shadow Area Bound -/

/-- Branch-restricted hit shadow on `B₀` generated by rays of sheet `σ` of `F_loc` starting on a
subset `Q ⊆ F_loc.U_S` and hitting `N` on `J^+(S) \ I^+(S)`. -/
private def branchHitSet
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    (W : WeaklyFutureTrappedSurface g T D S)
    (F_loc : LocalNullNormalFrame W) (σ : Bool)
    {B₀ : Type*} [TopologicalSpace B₀] [T2Space B₀] [SecondCountableTopology B₀]
    [SigmaCompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀]
    [ChartedSpace V₂ B₀] [IsManifold I₂ ∞ B₀]
    (N : AchronalIncomingNullSheet g T D (Set.range W.ι) B₀)
    (Q : Set S) : Set B₀ :=
  { y : B₀ | ∃ (x : S) (s τ : ℝ),
      x ∈ Q ∧ 0 < s ∧ (x, s) ∈ F_loc.rayDomain D hs σ ∧
      (y, τ) ∈ sheetDomain N.τ_end ∧
      F_loc.rayMap D hs σ (x, s) = N.Φ (y, τ) ∧
      N.Φ (y, τ) ∈ T.causalFuture (Set.range W.ι) ∧
      N.Φ (y, τ) ∉ T.chronologicalFuture (Set.range W.ι) }

/-- For a fixed local null-normal frame `F_loc`, branch `σ : Bool`, and compact subset
`Q ⊆ F_loc.U_S`, the end-cut induced area of `branchHitSet D hs W F_loc σ N Q` is bounded above by
`inducedAreaMeasure g W.ι Q`. -/
private lemma single_branch_compact_shadow_area_le
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    (hgh : IsGloballyHyperbolic T)
    (hncc : SatisfiesNullConvergence g D hs ht)
    {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
    [SecondCountableTopology S] [SigmaCompactSpace S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    {W : WeaklyFutureTrappedSurface g T D S}
    (F_loc : LocalNullNormalFrame W) (σ : Bool)
    {B₀ : Type*} [TopologicalSpace B₀] [T2Space B₀] [SecondCountableTopology B₀]
    [SigmaCompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀]
    [ChartedSpace V₂ B₀] [IsManifold I₂ ∞ B₀]
    (N : AchronalIncomingNullSheet g T D (Set.range W.ι) B₀)
    {Q : Set S} (hQ_comp : IsCompact Q) (hQ_sub : Q ⊆ F_loc.U_S) :
    inducedAreaMeasure g N.endCut (branchHitSet D hs W F_loc σ N Q) ≤
      inducedAreaMeasure g W.ι Q := by
  classical
  let HitSet : Set (S × (ℝ × (B₀ × ℝ))) :=
    { p | p.1 ∈ Q ∧ 0 < p.2.1 ∧ (p.1, p.2.1) ∈ F_loc.rayDomain D hs σ ∧
        p.2.2 ∈ sheetDomain N.τ_end ∧
        F_loc.rayMap D hs σ (p.1, p.2.1) = N.Φ p.2.2 ∧
        N.Φ p.2.2 ∈ T.causalFuture (Set.range W.ι) ∧
        N.Φ p.2.2 ∉ T.chronologicalFuture (Set.range W.ι) }
  by_cases hHit_ne : HitSet.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hHit_ne
    have : Nonempty B₀ := ⟨p₀.2.2.1⟩
    have h_ift : ∀ p ∈ HitSet,
        ∃ (U_patch K_patch U_core : Set S) (O_hit : Set (ℝ × (B₀ × ℝ)))
          (s_hit : S → ℝ) (y_hit : S → B₀) (τ_hit : S → ℝ),
          IsOpen U_patch ∧ IsCompact K_patch ∧ IsOpen U_core ∧ IsOpen O_hit ∧
          p.1 ∈ U_core ∧ U_core ⊆ K_patch ∧ K_patch ⊆ U_patch ∧ U_patch ⊆ F_loc.U_S ∧
          p.2 ∈ O_hit ∧
          ContMDiffOn I₂ 𝓘(ℝ, ℝ) ∞ s_hit U_patch ∧
          ContMDiffOn I₂ I₂ ∞ y_hit U_patch ∧
          ContMDiffOn I₂ 𝓘(ℝ, ℝ) ∞ τ_hit U_patch ∧
          (∀ x ∈ U_patch,
            0 < s_hit x ∧
            (x, s_hit x) ∈ F_loc.rayDomain D hs σ ∧
            (y_hit x, τ_hit x) ∈ N.U_sheet ∧
            F_loc.rayMap D hs σ (x, s_hit x) = N.Φ (y_hit x, τ_hit x)) ∧
          (∀ x ∈ U_core, ∀ s : ℝ, ∀ y : B₀, ∀ τ : ℝ,
            (s, (y, τ)) ∈ O_hit →
            F_loc.rayMap D hs σ (x, s) = N.Φ (y, τ) →
              s = s_hit x ∧ y = y_hit x ∧ τ = τ_hit x) := by
      rintro ⟨x₀, ⟨s₀, ⟨y₀, τ₀⟩⟩⟩ hp
      exact exists_local_hitting_patch D hcompat hs F_loc σ N (hQ_sub hp.1)
        hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
    choose! U_patch K_patch U_core O_hit s_hit y_hit τ_hit hpatch using h_ift
    let V_nhd : (S × (ℝ × (B₀ × ℝ))) → Set (S × (ℝ × (B₀ × ℝ))) :=
      fun p => U_core p ×ˢ O_hit p
    have hV_mem : ∀ p ∈ HitSet, V_nhd p ∈ 𝓝[HitSet] p := by
      intro p hp
      have hp_spec := hpatch p hp
      have hopen : IsOpen (V_nhd p) := hp_spec.2.2.1.prod hp_spec.2.2.2.1
      have hmem : p ∈ V_nhd p := ⟨hp_spec.2.2.2.2.1, hp_spec.2.2.2.2.2.2.2.2.1⟩
      exact nhdsWithin_le_nhds (hopen.mem_nhds hmem)
    obtain ⟨t_sub, ht_sub, ht_cnt, ht_cov⟩ :=
      TopologicalSpace.countable_cover_nhdsWithin hV_mem
    let t' : Set (S × (ℝ × (B₀ × ℝ))) := insert p₀ t_sub
    have ht'_sub : t' ⊆ HitSet := Set.insert_subset hp₀ ht_sub
    have ht'_cnt : t'.Countable := ht_cnt.insert p₀
    have ht'_ne : t'.Nonempty := Set.insert_nonempty p₀ t_sub
    obtain ⟨p_seq, hp_range⟩ := ht'_cnt.exists_eq_range ht'_ne
    have hp_mem : ∀ k : ℕ, p_seq k ∈ HitSet := fun k =>
      ht'_sub (hp_range ▸ Set.mem_range_self k)
    have hHit_cov : HitSet ⊆ ⋃ k : ℕ, V_nhd (p_seq k) := by
      intro p hp
      have hcov := ht_cov hp
      rw [Set.mem_iUnion₂] at hcov
      obtain ⟨q, hqt, hpV⟩ := hcov
      have hqt' : q ∈ Set.range p_seq := by
        rw [← hp_range]; exact Or.inr hqt
      obtain ⟨k, rfl⟩ := hqt'
      exact Set.mem_iUnion.mpr ⟨k, hpV⟩
    -- Closed frontier slice `F_front = J^+(S) \ I^+(S)` and compact patch Domains `C k`
    let F_front : Set M :=
      T.causalFuture (Set.range W.ι) ∩ (T.chronologicalFuture (Set.range W.ι))ᶜ
    have hF_closed : IsClosed F_front := by
      have hJ_cl : IsClosed (T.causalFuture (Set.range W.ι)) :=
        isClosed_causalFuture_of_isCompact hgh (isCompact_range W.smooth_ι.continuous)
      have hI_op : IsOpen (T.chronologicalFuture (Set.range W.ι)) := by
        rw [T.chronologicalFuture_eq_interior_causalFuture]; exact isOpen_interior
      exact hJ_cl.inter hI_op.isClosed_compl
    let U_k : ℕ → Set S := fun k => U_patch (p_seq k)
    let K_k : ℕ → Set S := fun k => K_patch (p_seq k)
    let s_k : ℕ → S → ℝ := fun k => s_hit (p_seq k)
    let y_k : ℕ → S → B₀ := fun k => y_hit (p_seq k)
    let τ_k : ℕ → S → ℝ := fun k => τ_hit (p_seq k)
    let C_k : ℕ → Set S := fun k =>
      (((K_k k ∩ Q) ∩ { x : S | (0 : ℝ) ≤ τ_k k x }) ∩
        { x : S | (0 : ℝ) ≤ N.τ_end (y_k k x) - τ_k k x }) ∩
        (fun x : S => N.Φ (y_k k x, τ_k k x)) ⁻¹' F_front
    have hCk_comp : ∀ k : ℕ, IsCompact (C_k k) := by
      intro k
      have hk := hpatch (p_seq k) (hp_mem k)
      have hKk_comp : IsCompact (K_k k) := hk.2.1
      have hKk_Uk : K_k k ⊆ U_k k := hk.2.2.2.2.2.2.1
      have hyk_sm : ContMDiffOn I₂ I₂ ∞ (y_k k) (U_k k) := hk.2.2.2.2.2.2.2.2.2.2.1
      have hτk_sm : ContMDiffOn I₂ 𝓘(ℝ, ℝ) ∞ (τ_k k) (U_k k) := hk.2.2.2.2.2.2.2.2.2.2.2.1
      have hsol_k := hk.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hK0 : IsCompact (K_k k ∩ Q) := hKk_comp.inter_right hQ_comp.isClosed
      have hsub0 : K_k k ∩ Q ⊆ U_k k := fun x hx => hKk_Uk hx.1
      have hK1 : IsCompact ((K_k k ∩ Q) ∩ { x : S | (0 : ℝ) ≤ τ_k k x }) :=
        isCompact_inter_preimage_of_continuousOn hK0 (hτk_sm.continuousOn.mono hsub0) isClosed_Ici
      have hsub1 : (K_k k ∩ Q) ∩ { x : S | (0 : ℝ) ≤ τ_k k x } ⊆ U_k k :=
        fun x hx => hsub0 hx.1
      have hcont_diff : ContinuousOn (fun x : S => N.τ_end (y_k k x) - τ_k k x)
          ((K_k k ∩ Q) ∩ { x : S | (0 : ℝ) ≤ τ_k k x }) :=
        (N.smooth_τ.continuous.comp_continuousOn (hyk_sm.continuousOn.mono hsub1)).sub
          (hτk_sm.continuousOn.mono hsub1)
      have hK2 : IsCompact ((((K_k k ∩ Q) ∩ { x : S | (0 : ℝ) ≤ τ_k k x }) ∩
          { x : S | (0 : ℝ) ≤ N.τ_end (y_k k x) - τ_k k x })) :=
        isCompact_inter_preimage_of_continuousOn hK1 hcont_diff isClosed_Ici
      have hsub2 : (((K_k k ∩ Q) ∩ { x : S | (0 : ℝ) ≤ τ_k k x }) ∩
          { x : S | (0 : ℝ) ≤ N.τ_end (y_k k x) - τ_k k x }) ⊆ U_k k :=
        fun x hx => hsub1 hx.1
      have hcont_Φ : ContinuousOn (fun x : S => N.Φ (y_k k x, τ_k k x))
          ((((K_k k ∩ Q) ∩ { x : S | (0 : ℝ) ≤ τ_k k x }) ∩
            { x : S | (0 : ℝ) ≤ N.τ_end (y_k k x) - τ_k k x })) :=
        N.smooth_Φ.continuousOn.comp
          ((hyk_sm.continuousOn.mono hsub2).prodMk (hτk_sm.continuousOn.mono hsub2))
          fun x hx => (hsol_k x (hsub2 hx)).2.2.1
      exact isCompact_inter_preimage_of_continuousOn hK2 hcont_Φ hF_closed
    have hCk_sub_Q : ∀ k : ℕ, C_k k ⊆ Q := fun k x hx => hx.1.1.1.2
    have hCk_sub_Kk : ∀ k : ℕ, C_k k ⊆ K_k k := fun k x hx => hx.1.1.1.1
    -- Every `y ∈ branchHitSet` lies in `⋃ k : ℕ, y_k k '' C_k k`
    have hcov_H : branchHitSet D hs W F_loc σ N Q ⊆ ⋃ k : ℕ, y_k k '' C_k k := by
      intro y hy
      rcases hy with ⟨x, s, τ, hxQ, hs_pos, hs_dom, hdom_N, hhit, hJ, hnotI⟩
      have hp_Hit : (x, (s, (y, τ))) ∈ HitSet :=
        ⟨hxQ, hs_pos, hs_dom, hdom_N, hhit, hJ, hnotI⟩
      obtain ⟨k, hxk_core, h_ohit⟩ := Set.mem_iUnion.mp (hHit_cov hp_Hit)
      have hk := hpatch (p_seq k) (hp_mem k)
      have huniq := hk.2.2.2.2.2.2.2.2.2.2.2.2.2 x hxk_core s y τ h_ohit hhit
      have hx_Kk : x ∈ K_k k := hk.2.2.2.2.2.1 hxk_core
      have hx_Ck : x ∈ C_k k := by
        refine ⟨⟨⟨⟨hx_Kk, hxQ⟩, ?_⟩, ?_⟩, ?_⟩
        · change 0 ≤ τ_hit (p_seq k) x; rw [← huniq.2.2]; exact hdom_N.1
        · change 0 ≤ N.τ_end (y_hit (p_seq k) x) - τ_hit (p_seq k) x
          rw [← huniq.2.1, ← huniq.2.2]; exact sub_nonneg.mpr hdom_N.2
        · change N.Φ (y_hit (p_seq k) x, τ_hit (p_seq k) x) ∈ F_front
          rw [← huniq.2.1, ← huniq.2.2]; exact ⟨hJ, hnotI⟩
      exact Set.mem_iUnion.mpr ⟨k, ⟨x, hx_Ck, huniq.2.1.symm⟩⟩
    -- Single-ray uniqueness across patches: if `x ∈ C_k k₁ ∩ C_k k₂`, then `y_k k₁ x = y_k k₂ x`
    have hyk_agree : ∀ {k₁ k₂ : ℕ} {x : S}, x ∈ C_k k₁ → x ∈ C_k k₂ → y_k k₁ x = y_k k₂ x := by
      intro k₁ k₂ x hx₁ hx₂
      have hk₁ := hpatch (p_seq k₁) (hp_mem k₁)
      have hk₂ := hpatch (p_seq k₂) (hp_mem k₂)
      have hx_Uk₁ : x ∈ U_k k₁ := hk₁.2.2.2.2.2.2.1 (hCk_sub_Kk k₁ hx₁)
      have hx_Uk₂ : x ∈ U_k k₂ := hk₂.2.2.2.2.2.2.1 (hCk_sub_Kk k₂ hx₂)
      have hx_US : x ∈ F_loc.U_S := hQ_sub (hCk_sub_Q k₁ hx₁)
      have hnn_x := F_loc.is_null_normal σ x hx_US
      have hsol₁ := hk₁.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx_Uk₁
      have hsol₂ := hk₂.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx_Uk₂
      have hdom₁ : (y_k k₁ x, τ_k k₁ x) ∈ sheetDomain N.τ_end :=
        ⟨hx₁.1.1.2, sub_nonneg.mp hx₁.1.2⟩
      have hdom₂ : (y_k k₂ x, τ_k k₂ x) ∈ sheetDomain N.τ_end :=
        ⟨hx₂.1.1.2, sub_nonneg.mp hx₂.1.2⟩
      exact (single_hit_along_future_null_ray T D hcompat ht hs hgh N ⟨x, rfl⟩
        hnn_x.1 hnn_x.2.1 hnn_x.2.2.1
        hsol₁.1 hsol₂.1 hsol₁.2.1.2 hsol₂.2.1.2 hdom₁ hdom₂ hsol₁.2.2.2 hsol₂.2.2.2).2.1
    -- Disjointify `C_k k` into `C'_k k = C_k k \ ⋃ j < k, C_k j` and exhaust each `C'_k k` by compacts
    let C'_k : ℕ → Set S := fun k => C_k k \ ⋃ j ∈ Finset.range k, C_k j
    have h_fin_eq : ∀ n : ℕ,
        (⋃ k ∈ Finset.range n, y_k k '' C_k k) =
          (⋃ k ∈ Finset.range n, y_k k '' C'_k k) := by
      intro n
      ext y; constructor
      · intro hy
        rw [Set.mem_iUnion₂] at hy
        obtain ⟨k, hk_n, x, hx_k, rfl⟩ := hy
        have hex : ∃ m : ℕ, x ∈ C_k m := ⟨k, hx_k⟩
        let k₀ := Nat.find hex
        have hk₀_le : k₀ ≤ k := Nat.find_min' hex hx_k
        have hk₀_n : k₀ ∈ Finset.range n :=
          Finset.mem_range.mpr (lt_of_le_of_lt hk₀_le (Finset.mem_range.mp hk_n))
        have hx_k₀ : x ∈ C_k k₀ := Nat.find_spec hex
        have hx_not_prev : x ∉ ⋃ j ∈ Finset.range k₀, C_k j := by
          intro hprev
          rw [Set.mem_iUnion₂] at hprev
          obtain ⟨j, hj, hxj⟩ := hprev
          exact Nat.find_min hex (Finset.mem_range.mp hj) hxj
        have hy_eq : y_k k₀ x = y_k k x := hyk_agree hx_k₀ hx_k
        rw [Set.mem_iUnion₂]
        exact ⟨k₀, hk₀_n, ⟨x, ⟨hx_k₀, hx_not_prev⟩, hy_eq⟩⟩
      · intro hy
        rw [Set.mem_iUnion₂] at hy ⊢
        obtain ⟨k, hk_n, x, hx, rfl⟩ := hy
        exact ⟨k, hk_n, ⟨x, hx.1, rfl⟩⟩
    have hD_ex : ∀ k : ℕ, ∃ D : ℕ → Set S,
        (∀ q : ℕ, IsCompact (D q)) ∧
        (∀ q : ℕ, D q ⊆ C'_k k) ∧
        Monotone D ∧
        (⋃ q : ℕ, D q) = C'_k k := by
      intro k
      let U'_k : Set S := F_loc.U_S \ ⋃ j ∈ Finset.range k, C_k j
      have hprev_cl : IsClosed (⋃ j ∈ Finset.range k, C_k j) :=
        (Finset.range k).finite_toSet.isClosed_biUnion fun j _ => (hCk_comp j).isClosed
      have hU'k_open : IsOpen U'_k := F_loc.isOpen_U.sdiff hprev_cl
      have hU'k_src : U'_k ⊆ F_loc.e_S.source := fun x hx => F_loc.sub_chart_S hx.1
      obtain ⟨E_q, hEq_comp, hEq_sub, hEq_mono, hEq_union⟩ :=
        open_subset_chart_eq_iUnion_compact F_loc.e_S hU'k_open hU'k_src
      refine ⟨fun q => C_k k ∩ E_q q, ?_, ?_, ?_, ?_⟩
      · intro q
        exact (hCk_comp k).inter_right (hEq_comp q).isClosed
      · intro q x hx
        exact ⟨hx.1, (hEq_sub q hx.2).2⟩
      · intro q₁ q₂ hq x hx
        exact ⟨hx.1, hEq_mono hq hx.2⟩
      · ext x; constructor
        · intro hx
          obtain ⟨q, hxq⟩ := Set.mem_iUnion.mp hx
          exact ⟨hxq.1, (hEq_sub q hxq.2).2⟩
        · intro hx
          have hx_U' : x ∈ U'_k := ⟨hQ_sub (hCk_sub_Q k hx.1), hx.2⟩
          rw [← hEq_union] at hx_U'
          obtain ⟨q, hxq⟩ := Set.mem_iUnion.mp hx_U'
          exact Set.mem_iUnion.mpr ⟨q, ⟨hx.1, hxq⟩⟩
    choose D_kq hD_comp hD_sub hD_mono hD_union using hD_ex
    -- Single-patch area contraction on every compact `D_kq k q`
    have h_patch_le : ∀ (k q : ℕ),
        inducedAreaMeasure g N.endCut (y_k k '' D_kq k q) ≤
          inducedAreaMeasure g W.ι (D_kq k q) := by
      intro k q
      have hk := hpatch (p_seq k) (hp_mem k)
      have hUk_open : IsOpen (U_k k) := hk.1
      have hKk_Uk : K_k k ⊆ U_k k := hk.2.2.2.2.2.2.1
      have hUk_US : U_k k ⊆ F_loc.U_S := hk.2.2.2.2.2.2.2.1
      have hsk_sm : ContMDiffOn I₂ 𝓘(ℝ, ℝ) ∞ (s_k k) (U_k k) := hk.2.2.2.2.2.2.2.2.2.1
      have hyk_sm : ContMDiffOn I₂ I₂ ∞ (y_k k) (U_k k) := hk.2.2.2.2.2.2.2.2.2.2.1
      have hτk_sm : ContMDiffOn I₂ 𝓘(ℝ, ℝ) ∞ (τ_k k) (U_k k) := hk.2.2.2.2.2.2.2.2.2.2.2.1
      have hsol_k := hk.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hD_Uk : D_kq k q ⊆ U_k k :=
        fun x hx => hKk_Uk (hCk_sub_Kk k (hD_sub k q hx).1)
      refine inducedAreaMeasure_image_compact_le g W.ι W.smooth_ι W.spacelike
        N.endCut N.smooth_endCut N.spacelike_endCut
        hUk_open hyk_sm (hD_comp k q) hD_Uk ?_
      intro x hx u₀ u₁
      have hx_Ck : x ∈ C_k k := (hD_sub k q hx).1
      have hx_Uk : x ∈ U_k k := hD_Uk hx
      have hx_US : x ∈ F_loc.U_S := hUk_US hx_Uk
      have hsol_x := hsol_k x hx_Uk
      have hs_md : MDifferentiableAt I₂ 𝓘(ℝ, ℝ) (s_k k) x :=
        (hsk_sm.contMDiffAt (hUk_open.mem_nhds hx_Uk)).mdifferentiableAt (by simp)
      have hy_md : MDifferentiableAt I₂ I₂ (y_k k) x :=
        (hyk_sm.contMDiffAt (hUk_open.mem_nhds hx_Uk)).mdifferentiableAt (by simp)
      have hτ_md : MDifferentiableAt I₂ 𝓘(ℝ, ℝ) (τ_k k) x :=
        (hτk_sm.contMDiffAt (hUk_open.mem_nhds hx_Uk)).mdifferentiableAt (by simp)
      have hτ_Icc : τ_k k x ∈ Icc (0 : ℝ) (N.τ_end (y_k k x)) :=
        ⟨hx_Ck.1.1.2, sub_nonneg.mp hx_Ck.1.2⟩
      have hnot_chron : F_loc.rayMap D hs σ (x, s_k k x) ∉
          T.chronologicalFuture (Set.range W.ι) := by
        rw [hsol_x.2.2.2]; exact hx_Ck.2.2
      have hhit_ev : (fun x' => F_loc.rayMap D hs σ (x', s_k k x')) =ᶠ[𝓝 x]
          fun x' => N.Φ (y_k k x', τ_k k x') := by
        filter_upwards [hUk_open.mem_nhds hx_Uk] with x' hx'
        exact (hsol_k x' hx').2.2.2
      exact two_leg_hitting_patch_gramDet2_le D hcompat ht hs hncc F_loc σ N hx_US
        hs_md hy_md hτ_md hsol_x.1.le hsol_x.2.1 hτ_Icc hnot_chron hhit_ev u₀ u₁
    -- Finite-`n` area bound via monotone continuity in `q : ℕ`
    have h_fin_le : ∀ n : ℕ,
        inducedAreaMeasure g N.endCut (⋃ k ∈ Finset.range n, y_k k '' C_k k) ≤
          inducedAreaMeasure g W.ι Q := by
      intro n
      rw [h_fin_eq n]
      let B_nq : ℕ → Set B₀ := fun q => ⋃ k ∈ Finset.range n, y_k k '' D_kq k q
      have hB_mono : Monotone B_nq := by
        intro q₁ q₂ hq
        exact Set.biUnion_mono Subset.rfl fun k _ => Set.image_mono (hD_mono k hq)
      have hB_union : (⋃ q : ℕ, B_nq q) = ⋃ k ∈ Finset.range n, y_k k '' C'_k k := by
        ext y; simp only [B_nq, Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨q, k, hkn, x, hxq, rfl⟩
          exact ⟨k, hkn, x, (hD_sub k q) hxq, rfl⟩
        · rintro ⟨k, hkn, x, hx_C', rfl⟩
          rw [← hD_union k] at hx_C'
          obtain ⟨q, hxq⟩ := Set.mem_iUnion.mp hx_C'
          exact ⟨q, k, hkn, x, hxq, rfl⟩
      rw [← hB_union, hB_mono.measure_iUnion]
      refine iSup_le fun q => ?_
      have hD_disj : Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) (fun k => D_kq k q) := by
        intro k₁ _ k₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
        · intro x hx₁ hx₂
          exact (hD_sub k₂ q hx₂).2
            (Set.mem_iUnion₂.mpr ⟨k₁, Finset.mem_range.mpr hlt, (hD_sub k₁ q hx₁).1⟩)
        · exact (hne rfl).elim
        · intro x hx₁ hx₂
          exact (hD_sub k₁ q hx₁).2
            (Set.mem_iUnion₂.mpr ⟨k₂, Finset.mem_range.mpr hgt, (hD_sub k₂ q hx₂).1⟩)
      calc inducedAreaMeasure g N.endCut (B_nq q)
          ≤ ∑ k ∈ Finset.range n, inducedAreaMeasure g N.endCut (y_k k '' D_kq k q) :=
            measure_biUnion_finset_le (Finset.range n) (fun k => y_k k '' D_kq k q)
        _ ≤ ∑ k ∈ Finset.range n, inducedAreaMeasure g W.ι (D_kq k q) :=
            Finset.sum_le_sum fun k _ => h_patch_le k q
        _ = inducedAreaMeasure g W.ι (⋃ k ∈ Finset.range n, D_kq k q) :=
            (measure_biUnion_finset hD_disj fun k _ => (hD_comp k q).isClosed.measurableSet).symm
        _ ≤ inducedAreaMeasure g W.ι Q := by
            apply measure_mono
            intro x hx
            rw [Set.mem_iUnion₂] at hx
            obtain ⟨k, _, hxk⟩ := hx
            exact hCk_sub_Q k (hD_sub k q hxk).1
    -- Pass `n → ∞` via monotone continuity from below
    let A_n : ℕ → Set B₀ := fun n => ⋃ k ∈ Finset.range n, y_k k '' C_k k
    have hA_mono : Monotone A_n := fun n₁ n₂ hn =>
      Set.biUnion_mono (Finset.range_mono hn) fun _ _ => Subset.rfl
    have hA_union : (⋃ n : ℕ, A_n n) = ⋃ k : ℕ, y_k k '' C_k k := by
      ext y; simp only [A_n, Set.mem_iUnion, Finset.mem_range, exists_prop]
      exact ⟨fun ⟨_, k, _, hy⟩ => ⟨k, hy⟩, fun ⟨k, hy⟩ => ⟨k + 1, k, Nat.lt_succ_self k, hy⟩⟩
    calc inducedAreaMeasure g N.endCut (branchHitSet D hs W F_loc σ N Q)
        ≤ inducedAreaMeasure g N.endCut (⋃ k : ℕ, y_k k '' C_k k) := measure_mono hcov_H
      _ = inducedAreaMeasure g N.endCut (⋃ n : ℕ, A_n n) := by rw [hA_union]
      _ = ⨆ n : ℕ, inducedAreaMeasure g N.endCut (A_n n) := hA_mono.measure_iUnion
      _ ≤ inducedAreaMeasure g W.ι Q := iSup_le h_fin_le
  · have hempty : branchHitSet D hs W F_loc σ N Q = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro y hy
      rcases hy with ⟨x, s, τ, hxQ, hs_pos, hs_dom, hdom_N, hhit, hJ, hnotI⟩
      exact hHit_ne ⟨(x, (s, (y, τ))), ⟨hxQ, hs_pos, hs_dom, hdom_N, hhit, hJ, hnotI⟩⟩
    rw [hempty, measure_empty]
    exact zero_le

/-- **Clause 1 of `Claim.trappedSurfaceVisibility` — Universal Incoming-Sheet Bulk Causal-Shadow
Area Bound (`trapped_surface_shadow_area_bound`):**
in any globally hyperbolic 4D smooth time-oriented Lorentzian spacetime `(M, g)` satisfying
`SatisfiesNullConvergence g D hs ht`, for any compact boundaryless weakly future trapped spacelike
`2`-surface `S` and any smooth embedded achronal incoming null sheet `N ⊂ M \ S` starting outside
`J^+(S)` with nonpositive initial null expansion,
`Area(S) < ⊤` and `Area(B_end ∩ J^+(S)) ≤ 2 Area(S)`. -/
theorem trapped_surface_shadow_area_bound.{u, v, w}
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    (hgh : IsGloballyHyperbolic T)
    (hncc : SatisfiesNullConvergence g D hs ht)
    {S : Type v} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
    [SecondCountableTopology S] [SigmaCompactSpace S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    (W : WeaklyFutureTrappedSurface g T D S)
    {B₀ : Type w} [TopologicalSpace B₀] [T2Space B₀] [SecondCountableTopology B₀]
    [SigmaCompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀]
    [ChartedSpace V₂ B₀] [IsManifold I₂ ∞ B₀]
    (N : AchronalIncomingNullSheet g T D (Set.range W.ι) B₀) :
    inducedAreaMeasure g W.ι Set.univ < ⊤ ∧
    inducedAreaMeasure g N.endCut {y : B₀ | N.endCut y ∈ T.causalFuture (Set.range W.ι)} ≤
      2 * inducedAreaMeasure g W.ι Set.univ := by
  classical
  refine ⟨inducedAreaMeasure_univ_lt_top g W.ι W.smooth_ι W.spacelike, ?_⟩
  -- Cover compact `S` by finitely many `LocalNullNormalFrame`s and disjointify into Borel sets `P i`
  choose F_pt hF_pt using exists_local_future_null_normal_frame W
  obtain ⟨t_fin, ht_cover⟩ := isCompact_univ.elim_finite_subcover (fun x => (F_pt x).U_S)
    (fun x => (F_pt x).isOpen_U) (fun x _ => Set.mem_iUnion.mpr ⟨x, hF_pt x⟩)
  let m := t_fin.card
  let eqv : Fin m ≃ t_fin := (Finset.equivFin t_fin).symm
  let F : Fin m → LocalNullNormalFrame W := fun i => F_pt (eqv i).1
  let P : Fin m → Set S := fun i =>
    (F i).U_S \ ⋃ j : {j : Fin m // j < i}, (F j.1).U_S
  have hP_meas : ∀ i : Fin m, MeasurableSet (P i) := by
    intro i
    exact (F i).isOpen_U.measurableSet.diff
      (MeasurableSet.iUnion fun j => (F j.1).isOpen_U.measurableSet)
  have hP_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)) P := by
    intro i₁ _ i₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · intro x hx₁ hx₂
      exact hx₂.2 (Set.mem_iUnion.mpr ⟨⟨i₁, hlt⟩, hx₁.1⟩)
    · exact (hne rfl).elim
    · intro x hx₁ hx₂
      exact hx₁.2 (Set.mem_iUnion.mpr ⟨⟨i₂, hgt⟩, hx₂.1⟩)
  have hP_union : (⋃ i ∈ (Finset.univ : Finset (Fin m)), P i) = Set.univ := by
    ext x; constructor
    · intro _; trivial
    · intro _
      have hcov := ht_cover (Set.mem_univ x)
      rw [Set.mem_iUnion₂] at hcov
      obtain ⟨p, hp_t, hxp⟩ := hcov
      let S_hit : Finset (Fin m) := Finset.univ.filter fun i => x ∈ (F i).U_S
      have hS_ne : S_hit.Nonempty := by
        refine ⟨eqv.symm ⟨p, hp_t⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        dsimp [F]; rw [Equiv.apply_symm_apply]; exact hxp
      let i₀ := S_hit.min' hS_ne
      have hi₀_U : x ∈ (F i₀).U_S := (Finset.mem_filter.mp (Finset.min'_mem S_hit hS_ne)).2
      rw [Set.mem_iUnion₂]
      refine ⟨i₀, Finset.mem_univ i₀, ⟨hi₀_U, ?_⟩⟩
      intro hprev
      obtain ⟨⟨j, hj_lt⟩, hxj⟩ := Set.mem_iUnion.mp hprev
      exact not_le_of_gt hj_lt
        (Finset.min'_le S_hit j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩))
  -- Monotone compact exhaustion `Q i : ℕ → Set S` of each `P i`
  have hC_ex : ∀ i : Fin m, ∃ C : ℕ → Set S,
      (∀ r : ℕ, IsCompact (C r)) ∧
      (∀ r : ℕ, C r ⊆ (F i).U_S) ∧
      Monotone C ∧
      (⋃ r : ℕ, C r) = (F i).U_S :=
    fun i => open_subset_chart_eq_iUnion_compact (F i).e_S (F i).isOpen_U (F i).sub_chart_S
  choose C_U hCU_comp hCU_sub hCU_mono hCU_union using hC_ex
  let Q : Fin m → ℕ → Set S := fun i r =>
    C_U i r \ ⋃ j : {j : Fin m // j < i}, (F j.1).U_S
  have hQ_comp : ∀ (i : Fin m) (r : ℕ), IsCompact (Q i r) := by
    intro i r
    exact (hCU_comp i r).diff (isOpen_iUnion fun j => (F j.1).isOpen_U)
  have hQ_sub_P : ∀ (i : Fin m) (r : ℕ), Q i r ⊆ P i := fun i r x hx =>
    ⟨hCU_sub i r hx.1, hx.2⟩
  have hQ_sub_U : ∀ (i : Fin m) (r : ℕ), Q i r ⊆ (F i).U_S := fun i r x hx =>
    hCU_sub i r hx.1
  have hQ_mono : ∀ i : Fin m, Monotone (Q i) := fun i r₁ r₂ hr x hx =>
    ⟨hCU_mono i hr hx.1, hx.2⟩
  have hQ_union : ∀ i : Fin m, (⋃ r : ℕ, Q i r) = P i := by
    intro i
    ext x; constructor
    · intro hx
      obtain ⟨r, hxr⟩ := Set.mem_iUnion.mp hx
      exact hQ_sub_P i r hxr
    · intro hxP
      have hxU : x ∈ (F i).U_S := hxP.1
      rw [← hCU_union i] at hxU
      obtain ⟨r, hxr⟩ := Set.mem_iUnion.mp hxU
      exact Set.mem_iUnion.mpr ⟨r, ⟨hxr, hxP.2⟩⟩
  -- Global decomposition of `{y : B₀ | N.endCut y ∈ J^+(S)}` into `⋃ i, ⋃ σ, ⋃ r, branchHitSet ... (Q i r)`
  have hS_comp : IsCompact (Set.range W.ι) := isCompact_range W.smooth_ι.continuous
  have hJ_closed : IsClosed (T.causalFuture (Set.range W.ι)) :=
    isClosed_causalFuture_of_isCompact hgh hS_comp
  have h_shadow_cov :
      {y : B₀ | N.endCut y ∈ T.causalFuture (Set.range W.ι)} ⊆
        ⋃ i ∈ (Finset.univ : Finset (Fin m)),
          (⋃ r : ℕ, branchHitSet D hs W (F i) false N (Q i r)) ∪
          (⋃ r : ℕ, branchHitSet D hs W (F i) true N (Q i r)) := by
    intro y hy
    obtain ⟨hτ_pos, _, hdom_N, hq_front, hq_not_S⟩ := firstArrival_spec hgh hS_comp N hy
    let τ_star := firstArrivalTime N y
    let q := N.Φ (y, τ_star)
    have hq_J : q ∈ T.causalFuture (Set.range W.ι) := by
      rw [← hJ_closed.closure_eq]
      exact frontier_subset_closure hq_front
    have hq_not_I : q ∉ T.chronologicalFuture (Set.range W.ι) := by
      rw [T.chronologicalFuture_eq_interior_causalFuture]
      exact hq_front.2
    obtain ⟨x₀, ν₀, hν₀_nn, hν₀_exp, hexp_q, _⟩ :=
      exists_maximizing_null_normal_to_frontier D hcompat ht hs hgh W hq_front hq_not_S
    have hx₀_univ : x₀ ∈ ⋃ i ∈ (Finset.univ : Finset (Fin m)), P i := by
      rw [hP_union]; trivial
    rw [Set.mem_iUnion₂] at hx₀_univ
    obtain ⟨i, _, hx₀_Pi⟩ := hx₀_univ
    rw [← hQ_union i] at hx₀_Pi
    obtain ⟨r, hx₀_Q⟩ := Set.mem_iUnion.mp hx₀_Pi
    have hx₀_U : x₀ ∈ (F i).U_S := hQ_sub_U i r hx₀_Q
    obtain ⟨σ, a, ha_pos, hν₀_eq⟩ := (F i).exhausts x₀ hx₀_U ν₀ hν₀_nn
    let u_base := TotalSpace.mk' V₄ (W.ι x₀) ((F i).ν_sheet σ x₀)
    have hscale_eq : scaleVector a u_base = TotalSpace.mk' V₄ (W.ι x₀) ν₀ := by
      change TotalSpace.mk' V₄ (W.ι x₀) (a • (F i).ν_sheet σ x₀) = _
      rw [← hν₀_eq]
    have ha_dom : a ∈ geodesicTimeDomain D hs u_base :=
      (exponentialDomain_scale_iff D hs u_base a).mp (by rwa [hscale_eq])
    have hray_q : (F i).rayMap D hs σ (x₀, a) = q := by
      change maximalGeodesic D hs u_base a = q
      rw [← (exponential_radial D hs u_base ha_dom).2, hscale_eq, hexp_q]
    have hy_branch : y ∈ ⋃ r' : ℕ, branchHitSet D hs W (F i) σ N (Q i r') :=
      Set.mem_iUnion.mpr ⟨r, ⟨x₀, a, τ_star, hx₀_Q, ha_pos, ⟨hx₀_U, ha_dom⟩,
        hdom_N, hray_q, hq_J, hq_not_I⟩⟩
    rw [Set.mem_iUnion₂]
    refine ⟨i, Finset.mem_univ i, ?_⟩
    cases σ
    · exact Or.inl hy_branch
    · exact Or.inr hy_branch
  -- Bound each `(i, σ)` branch over `r : ℕ`, sum over `σ ∈ {false, true}` and `i : Fin m`
  have h_branch_i : ∀ (i : Fin m) (σ : Bool),
      inducedAreaMeasure g N.endCut (⋃ r : ℕ, branchHitSet D hs W (F i) σ N (Q i r)) ≤
        inducedAreaMeasure g W.ι (P i) := by
    intro i σ
    have hH_mono : Monotone (fun r => branchHitSet D hs W (F i) σ N (Q i r)) := by
      intro r₁ r₂ hr y hy
      rcases hy with ⟨x, s, τ, hxQ, hs_pos, hs_dom, hdom_N, hhit, hJ, hnotI⟩
      exact ⟨x, s, τ, hQ_mono i hr hxQ, hs_pos, hs_dom, hdom_N, hhit, hJ, hnotI⟩
    rw [hH_mono.measure_iUnion]
    refine iSup_le fun r => ?_
    exact (single_branch_compact_shadow_area_le D hcompat ht hs hgh hncc (F i) σ N
      (hQ_comp i r) (hQ_sub_U i r)).trans (measure_mono (hQ_sub_P i r))
  calc inducedAreaMeasure g N.endCut {y : B₀ | N.endCut y ∈ T.causalFuture (Set.range W.ι)}
      ≤ inducedAreaMeasure g N.endCut
          (⋃ i ∈ (Finset.univ : Finset (Fin m)),
            (⋃ r : ℕ, branchHitSet D hs W (F i) false N (Q i r)) ∪
            (⋃ r : ℕ, branchHitSet D hs W (F i) true N (Q i r))) :=
        measure_mono h_shadow_cov
    _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin m)),
          inducedAreaMeasure g N.endCut
            ((⋃ r : ℕ, branchHitSet D hs W (F i) false N (Q i r)) ∪
             (⋃ r : ℕ, branchHitSet D hs W (F i) true N (Q i r))) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin m)),
          2 * inducedAreaMeasure g W.ι (P i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc inducedAreaMeasure g N.endCut
              ((⋃ r : ℕ, branchHitSet D hs W (F i) false N (Q i r)) ∪
               (⋃ r : ℕ, branchHitSet D hs W (F i) true N (Q i r)))
            ≤ inducedAreaMeasure g N.endCut (⋃ r : ℕ, branchHitSet D hs W (F i) false N (Q i r)) +
                inducedAreaMeasure g N.endCut (⋃ r : ℕ, branchHitSet D hs W (F i) true N (Q i r)) :=
              measure_union_le _ _
          _ ≤ inducedAreaMeasure g W.ι (P i) + inducedAreaMeasure g W.ι (P i) :=
              add_le_add (h_branch_i i false) (h_branch_i i true)
          _ = 2 * inducedAreaMeasure g W.ι (P i) := (two_mul _).symm
    _ = 2 * ∑ i ∈ (Finset.univ : Finset (Fin m)), inducedAreaMeasure g W.ι (P i) :=
        (Finset.mul_sum _ _ _).symm
    _ = 2 * inducedAreaMeasure g W.ι (⋃ i ∈ (Finset.univ : Finset (Fin m)), P i) := by
        rw [measure_biUnion_finset hP_disj fun i _ => hP_meas i]
    _ = 2 * inducedAreaMeasure g W.ι Set.univ := by rw [hP_union]

/-- **Unconditional Clause 2 of `Claim.trappedSurfaceVisibility`
(`cauchy_exterior_strip_censorship_of_ncc`):**
combines `trapped_surface_shadow_area_bound` (Clause 1) with `cauchy_exterior_strip_censorship` to
yield the quantitative `O(Area(S) / R_n)` retardation-width deficit and uniform-margin asymptotic
exterior invisibility across any `S`-independent `CauchyExteriorStripFamily`. -/
theorem cauchy_exterior_strip_censorship_of_ncc.{u, v, w}
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation g)
    (D : CovariantDerivative I₄ V₄ (TangentSpace I₄ : M → Type _))
    (hcompat : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ D.toFun U)
    (hgh : IsGloballyHyperbolic T)
    (hncc : SatisfiesNullConvergence g D hs ht)
    (A_cauchy : Set M)
    (hA_ach : CauchySplitting.Achronal T A_cauchy)
    (hA_cau : T.IsCauchyOn A_cauchy Set.univ)
    {B₀ : Type w} [TopologicalSpace B₀] [T2Space B₀] [SecondCountableTopology B₀]
    [SigmaCompactSpace B₀] [MeasurableSpace B₀] [BorelSpace B₀]
    [ChartedSpace V₂ B₀] [IsManifold I₂ ∞ B₀]
    (F : CauchyExteriorStripFamily g T D A_cauchy B₀)
    {S : Type v} [TopologicalSpace S] [T2Space S] [CompactSpace S] [Nonempty S]
    [SecondCountableTopology S] [SigmaCompactSpace S] [MeasurableSpace S] [BorelSpace S]
    [ChartedSpace V₂ S] [IsManifold I₂ ∞ S]
    (W : WeaklyFutureTrappedSurface g T D S) :
    let c₀ := stripTimeScale F.c_lapse F.C_met F.C_shift
    let C₀ := stripAreaConst F.r_ang F.c_lapse F.c_met F.C_met
    let A_S := (inducedAreaMeasure g W.ι Set.univ).toReal
    0 < c₀ ∧ 0 < C₀ ∧
    (∀ᶠ n in atTop, ∀ u_p ∈ Icc (F.u_minus n) (F.u_plus n),
      F.χ n (u_p, F.R n, 0) ∈ T.causalFuture (Set.range W.ι) →
        F.R n * min (F.u_plus n - u_p) (c₀ * F.R n) ≤ C₀ * A_S) ∧
    (∀ Δu : ℝ, 0 < Δu → ∀ᶠ n in atTop, ∀ u_p ∈ Icc (F.u_minus n) (F.u_plus n),
      Δu ≤ F.u_plus n - u_p →
        F.χ n (u_p, F.R n, 0) ∉ T.causalFuture (Set.range W.ι)) :=
  cauchy_exterior_strip_censorship g T D hgh W
    (fun N => trapped_surface_shadow_area_bound g T D hcompat ht hs hgh hncc W N)
    A_cauchy hA_ach hA_cau F

end TruthMines.Results.TrappedSurfaceVisibility
