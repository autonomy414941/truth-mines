/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.LocallyConstant.Basic
public import TruthMines.Core.Geometry.Frobenius.Distribution
public import TruthMines.Core.Geometry.Frobenius.FrobeniusTheorem
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TruthMines.Core.Analysis.MatrixSmoothness.Basic
import TruthMines.Core.Geometry.CommutingFlows.FlowLieDerivative

/-!
# Local Integral Manifolds, 3-Way Frobenius Equivalence, and Slice Uniqueness

This module completes **J. M. Lee, Theorem 19.12** (full three-way equivalence between
involutivity, integrability by local integral manifolds, and complete integrability by flat
coordinate charts) and proves the connected in-chart single-slice containment part of **Proposition 19.16** (constancy
of transverse coordinates and single-slice containment for connected integral manifolds and integral
curves lying in a flat chart; not the countable decomposition of `H ∩ U` into relatively open
embedded pieces), on both real Banach spaces and
boundaryless smooth Banach manifolds (*Introduction to Smooth Manifolds*, 2nd ed., GTM 218,
Springer, 2013, Chapter 19).

## Main results

* **Local integral manifolds from flat charts**:
  `IsFlatChartOn.isLocalIntegralManifoldOn_slice`,
  `IsFlatChartOnManifold.isLocalIntegralManifoldOnManifold_slice`,
  `exists_local_integral_manifold_banach`, `exists_local_integral_manifold_manifold`.
* **Integrability implies involutivity** (via symmetry of second derivatives along a local
  integral manifold): `IsIntegrableOn.isInvolutiveOn`,
  `IsIntegrableOnManifold.isInvolutiveOnManifold`, `IsIntegrable.isInvolutive`.
* **Full 3-way Frobenius Theorem (Lee, Thm. 19.12)**:
  `frobenius_theorem_tfae_banach`, `frobenius_theorem_tfae_manifold_on`,
  `frobenius_theorem_tfae_manifold`.
* **Constancy of transverse coordinates & local slice uniqueness (Lee, Prop. 19.16)**:
  `flatChart_snd_const_of_tangent_curve_banach`, `flatChart_snd_const_of_tangent_map_banach`,
  `integral_manifold_subset_slice_banach`, `const_of_mfderiv_eq_zero`,
  `flatChart_snd_const_of_tangent_curve_manifold`, `flatChart_snd_const_of_tangent_map_manifold`,
  `integral_manifold_subset_slice_manifold`.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TruthMines.Core.Geometry.Frobenius

set_option autoImplicit false

private theorem const_of_hasDerivAt_zero {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {s : Set ℝ} (hs : IsPreconnected s) {g : ℝ → K}
    (hg : ∀ t ∈ s, HasDerivAt g 0 t) :
    ∀ t₁ ∈ s, ∀ t₂ ∈ s, g t₁ = g t₂ := by
  intro t₁ ht₁ t₂ ht₂
  by_cases h12 : t₁ = t₂
  · rw [h12]
  · have hconv : Convex ℝ s := hs.convex
    have hseg : uIcc t₁ t₂ ⊆ s := by
      rw [← segment_eq_uIcc]
      exact hconv.segment_subset ht₁ ht₂
    have hlt : min t₁ t₂ < max t₁ t₂ := min_lt_max.mpr h12
    have huniq : UniqueDiffOn ℝ (uIcc t₁ t₂) := uniqueDiffOn_Icc hlt
    have hf0 : ∀ t ∈ uIcc t₁ t₂, fderivWithin ℝ g (uIcc t₁ t₂) t = 0 := by
      intro t ht
      have h1 := ((hg t (hseg ht)).hasFDerivAt.hasFDerivWithinAt).fderivWithin (huniq t ht)
      exact h1.trans (by ext; simp)
    exact (convex_uIcc t₁ t₂).is_const_of_fderivWithin_eq_zero
      (fun t ht => (hg t (hseg ht)).differentiableAt.differentiableWithinAt)
      hf0 left_mem_uIcc right_mem_uIcc

section BanachIntegralManifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every constant-transverse slice `t ↦ φ.symm (t, c)` of a flat chart `φ` with product target
`Ω ×ˢ W` is a local `k`-dimensional integral manifold of `D`, and its image is precisely the
slice `{x ∈ φ.source | (φ x).2 = c}`. -/
theorem IsFlatChartOn.isLocalIntegralManifoldOn_slice
    {D : E → Submodule ℝ E} {k : ℕ} {U : Set E}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {φ : OpenPartialHomeomorph E ((Fin k → ℝ) × K)}
    (hflat : IsFlatChartOn D k U φ) {Ω : Set (Fin k → ℝ)} {W : Set K}
    (hΩ : IsOpen Ω) (htgt : φ.target = Ω ×ˢ W) {c : K} (hc : c ∈ W) :
    IsLocalIntegralManifoldOn D k U (fun t => φ.symm (t, c)) Ω ∧
    (fun t => φ.symm (t, c)) '' Ω = {x ∈ φ.source | (φ x).2 = c} := by
  let ι : (Fin k → ℝ) → E := fun t => φ.symm (t, c)
  have hmaps_tgt : ∀ t ∈ Ω, (t, c) ∈ φ.target := fun t ht => by rw [htgt]; exact ⟨ht, hc⟩
  have hι_src : ∀ t ∈ Ω, ι t ∈ φ.source := fun t ht => φ.map_target (hmaps_tgt t ht)
  have hι_cd : ContDiffOn ℝ ∞ ι Ω :=
    hflat.2.2.1.comp (contDiffOn_id.prodMk contDiffOn_const) hmaps_tgt
  have hι_fderiv : ∀ t ∈ Ω, fderiv ℝ ι t =
      (fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (t, c)).comp
        (ContinuousLinearMap.inl ℝ (Fin k → ℝ) K) := by
    intro t ht
    have h1 : HasFDerivAt (fun s : Fin k → ℝ => (s, c))
        (ContinuousLinearMap.inl ℝ (Fin k → ℝ) K) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const c t)
    have h2 : HasFDerivAt (φ.symm : (Fin k → ℝ) × K → E)
        (fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (t, c)) (t, c) :=
      (hflat.2.2.1.contDiffAt (φ.open_target.mem_nhds (hmaps_tgt t ht))).differentiableAt
        (by simp) |>.hasFDerivAt
    exact (h2.comp t h1).fderiv
  constructor
  · refine ⟨hΩ, hι_cd, fun t ht => hflat.1 (hι_src t ht), ?_, ?_, ?_⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := congrArg φ heq
      rw [φ.right_inv (hmaps_tgt t₁ ht₁), φ.right_inv (hmaps_tgt t₂ ht₂)] at h1
      exact congrArg Prod.fst h1
    · intro t ht v₁ v₂ hv
      rw [hι_fderiv t ht] at hv
      have hR := hflat.fderiv_comp_fderiv_symm (hι_src t ht)
      rw [φ.right_inv (hmaps_tgt t ht)] at hR
      have h1 := congrArg (fderiv ℝ (φ : E → (Fin k → ℝ) × K) (ι t)) hv
      change ((fderiv ℝ (φ : E → (Fin k → ℝ) × K) (ι t)).comp
          (fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (t, c))) (v₁, 0) =
        ((fderiv ℝ (φ : E → (Fin k → ℝ) × K) (ι t)).comp
          (fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (t, c))) (v₂, 0) at h1
      rw [hR] at h1
      exact congrArg Prod.fst h1
    · intro t ht
      rw [hflat.2.2.2 (ι t) (hι_src t ht), φ.right_inv (hmaps_tgt t ht)]
      ext v
      constructor
      · rintro ⟨a, rfl⟩
        rw [hι_fderiv t ht, Submodule.mem_span_range_iff_exists_fun]
        refine ⟨a, ?_⟩
        have ha : (∑ i : Fin k, a i • (Pi.single i (1 : ℝ), (0 : K))) = (a, 0) := by
          apply Prod.ext
          · ext j; rw [Prod.fst_sum, Finset.sum_apply]; simp [Pi.single_apply]
          · rw [Prod.snd_sum]; simp
        calc ∑ i : Fin k, a i • fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (t, c) (Pi.single i 1, 0)
            = fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (t, c)
                (∑ i : Fin k, a i • (Pi.single i (1 : ℝ), (0 : K))) := by
              rw [map_sum]; refine Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
          _ = fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (t, c) (a, 0) := by rw [ha]
      · intro hv
        rw [Submodule.mem_span_range_iff_exists_fun] at hv
        rcases hv with ⟨a, rfl⟩
        refine ⟨a, ?_⟩
        rw [hι_fderiv t ht]
        have ha : (a, (0 : K)) = ∑ i : Fin k, a i • (Pi.single i (1 : ℝ), (0 : K)) := by
          apply Prod.ext
          · ext j; rw [Prod.fst_sum, Finset.sum_apply]; simp [Pi.single_apply]
          · rw [Prod.snd_sum]; simp
        change fderiv ℝ (φ.symm : (Fin k → ℝ) × K → E) (t, c) (a, 0) = _
        rw [ha, map_sum]
        refine Finset.sum_congr rfl fun i _ => map_smul _ _ _
  · ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨hι_src t ht, by simp [φ.right_inv (hmaps_tgt t ht)]⟩
    · rintro ⟨hx_src, hx_snd⟩
      have hqt : φ x ∈ Ω ×ˢ W := by rw [← htgt]; exact φ.map_source hx_src
      refine ⟨(φ x).1, hqt.1, ?_⟩
      change φ.symm ((φ x).1, c) = x
      rw [← hx_snd, Prod.mk.eta, φ.left_inv hx_src]

/-- Every completely integrable distribution on `U ⊆ E` is integrable on `U`. -/
theorem IsCompletelyIntegrableOn.isIntegrableOn {D : E → Submodule ℝ E} {k : ℕ} {U : Set E}
    (hci : IsCompletelyIntegrableOn D k U) :
    IsIntegrableOn D k U := by
  intro x₀ hx₀
  obtain ⟨K, φ, η, W, hη, _, h0W, hx₀_src, hφx₀, htgt, hflat⟩ := hci x₀ hx₀
  let Ω : Set (Fin k → ℝ) := Set.pi Set.univ fun _ : Fin k => Ioo (-η) η
  have hΩ_open : IsOpen Ω := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have h0Ω : (0 : Fin k → ℝ) ∈ Ω := fun _ _ => ⟨neg_lt_zero.mpr hη, hη⟩
  have hslice := (hflat.isLocalIntegralManifoldOn_slice hΩ_open htgt h0W).1
  refine ⟨Ω, fun t => φ.symm (t, 0), h0Ω, ?_, hslice⟩
  dsimp only
  rw [← hφx₀, φ.left_inv hx₀_src]

/-- **Core symmetry-of-second-derivatives lemma**: if `ι : Ω → E` is a local `C^∞` integral
manifold of `D` through `x₀ = ι 0` and `X, Y` are smooth local sections of `D` on an open
neighborhood `W` of `x₀`, then `[X, Y] x₀ ∈ D x₀`. -/
theorem lieBracket_mem_of_local_integral_manifold_at
    {D : E → Submodule ℝ E} {k : ℕ} {U W : Set E} {x₀ : E}
    {Ω : Set (Fin k → ℝ)} {ι : (Fin k → ℝ) → E}
    (hW : IsOpen W) (hx₀_W : x₀ ∈ W)
    (h0Ω : (0 : Fin k → ℝ) ∈ Ω) (hι0 : ι 0 = x₀)
    (hι : IsLocalIntegralManifoldOn D k U ι Ω)
    {X Y : E → E} (hX : ContDiffOn ℝ ∞ X W) (hY : ContDiffOn ℝ ∞ Y W)
    (hX_mem : ∀ x ∈ W, X x ∈ D x) (hY_mem : ∀ x ∈ W, Y x ∈ D x) :
    VectorField.lieBracket ℝ X Y x₀ ∈ D x₀ := by
  rcases hι with ⟨hΩ_open, hι_cd, _, _, hι_inj, hι_range⟩
  let Ω₁ : Set (Fin k → ℝ) := Ω ∩ ι ⁻¹' W
  have hΩ₁_open : IsOpen Ω₁ := hι_cd.continuousOn.isOpen_inter_preimage hΩ_open hW
  have h0Ω₁ : (0 : Fin k → ℝ) ∈ Ω₁ := ⟨h0Ω, by simpa [hι0] using hx₀_W⟩
  -- Build Hahn–Banach dual functionals for the basis `e_j = dι_0 (Pi.single j 1)` of `D x₀`.
  have he0_ind : LinearIndependent ℝ (fun j : Fin k => fderiv ℝ ι 0 (Pi.single j 1)) := by
    have hpi : LinearIndependent ℝ (fun j : Fin k => Pi.single j (1 : ℝ)) := by
      have h := (Pi.basisFun ℝ (Fin k)).linearIndependent
      convert h using 1
      funext j
      simp [Pi.basisFun_apply]
    exact hpi.map' (fderiv ℝ ι 0).toLinearMap (LinearMap.ker_eq_bot.mpr (hι_inj 0 h0Ω))
  obtain ⟨ℓ, hℓ⟩ := CommutingFlows.exists_dual_family he0_ind
  let A : (Fin k → ℝ) → Matrix (Fin k) (Fin k) ℝ :=
    fun t => Matrix.of fun i j => ℓ i (fderiv ℝ ι t (Pi.single j 1))
  have hι_fderiv_cd : ContDiffOn ℝ ∞ (fderiv ℝ ι) Ω :=
    ContDiffOn.fderiv_of_isOpen hι_cd hΩ_open (by simp)
  have hA_cd : ∀ i j : Fin k, ContDiffOn ℝ ∞ (fun t => A t i j) Ω := fun i j =>
    (ℓ i).contDiff.comp_contDiffOn (hι_fderiv_cd.clm_apply contDiffOn_const)
  have hdet_cd : ContDiffOn ℝ ∞ (fun t => (A t).det) Ω := fun t ht =>
    (Analysis.MatrixSmoothness.contDiffAt_det
      (fun r s => (hA_cd r s).contDiffAt (hΩ_open.mem_nhds ht))).contDiffWithinAt
  have hA0 : A 0 = 1 := by
    ext i j
    simp [A, hℓ, Matrix.one_apply]
  have hdet0 : (A 0).det ≠ 0 := by rw [hA0, Matrix.det_one]; exact one_ne_zero
  let Ω₂ : Set (Fin k → ℝ) := Ω₁ ∩ {t | (A t).det ≠ 0}
  have hΩ₂_open : IsOpen Ω₂ :=
    (hdet_cd.continuousOn.mono inter_subset_left).isOpen_inter_preimage hΩ₁_open isOpen_ne
  have h0Ω₂ : (0 : Fin k → ℝ) ∈ Ω₂ := ⟨h0Ω₁, hdet0⟩
  have hdet_Ω₂ : ∀ t ∈ Ω₂, (A t).det ≠ 0 := fun _ ht => ht.2
  -- Define smooth pulled-back vector fields `Xb, Yb : (Fin k → ℝ) → (Fin k → ℝ)` on `Ω₂`.
  let pullVec : (E → E) → (Fin k → ℝ) → (Fin k → ℝ) :=
    fun Z t j => ∑ i : Fin k, (A t)⁻¹ j i * ℓ i (Z (ι t))
  let Xb := pullVec X
  let Yb := pullVec Y
  have hpull_cd : ∀ {Z : E → E}, ContDiffOn ℝ ∞ Z W → ContDiffOn ℝ ∞ (pullVec Z) Ω₂ := by
    intro Z hZ
    rw [contDiffOn_pi]
    intro j
    refine ContDiffOn.sum fun i _ => ?_
    have hinv_cd : ContDiffOn ℝ ∞ (fun t => (A t)⁻¹ j i) Ω₂ := fun t ht =>
      (Analysis.MatrixSmoothness.contDiffAt_inv_entry
        (fun r s => (hA_cd r s).contDiffAt (hΩ_open.mem_nhds ht.1.1))
        (hdet_Ω₂ t ht) j i).contDiffWithinAt
    have hZι : ContDiffOn ℝ ∞ (fun t => ℓ i (Z (ι t))) Ω₂ :=
      (ℓ i).contDiff.comp_contDiffOn
        (hZ.comp (hι_cd.mono (inter_subset_left.trans inter_subset_left)) fun t ht => ht.1.2)
    exact hinv_cd.mul hZι
  have hpull_eq : ∀ {Z : E → E}, (∀ x ∈ W, Z x ∈ D x) →
      ∀ t ∈ Ω₂, fderiv ℝ ι t (pullVec Z t) = Z (ι t) := by
    intro Z hZ_mem t ht
    have hmem : Z (ι t) ∈ LinearMap.range (fderiv ℝ ι t).toLinearMap := by
      rw [hι_range t ht.1.1]; exact hZ_mem (ι t) ht.1.2
    rcases hmem with ⟨v, hv⟩
    have hv' : fderiv ℝ ι t v = Z (ι t) := hv
    have hv_sum : v = ∑ j : Fin k, v j • Pi.single j (1 : ℝ) := by
      ext j; rw [Finset.sum_apply]; simp [Pi.single_apply]
    have hdv : fderiv ℝ ι t v = ∑ j : Fin k, v j • fderiv ℝ ι t (Pi.single j 1) := by
      conv_lhs => rw [hv_sum]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
    have hAv : (A t).mulVec v = fun i => ℓ i (Z (ι t)) := by
      ext i
      rw [← hv', hdv, map_sum]
      simp [Matrix.mulVec, dotProduct, A, map_smul, smul_eq_mul, mul_comm]
    have hinv := Matrix.nonsing_inv_mul (A t) (isUnit_iff_ne_zero.mpr (hdet_Ω₂ t ht))
    have hveq : pullVec Z t = v := by
      calc pullVec Z t = (A t)⁻¹.mulVec (fun i => ℓ i (Z (ι t))) := by
            ext j; simp [pullVec, Matrix.mulVec, dotProduct]
        _ = (A t)⁻¹.mulVec ((A t).mulVec v) := by rw [hAv]
        _ = ((A t)⁻¹ * A t).mulVec v := Matrix.mulVec_mulVec v (A t)⁻¹ (A t)
        _ = (1 : Matrix (Fin k) (Fin k) ℝ).mulVec v := by rw [hinv]
        _ = v := Matrix.one_mulVec v
    rw [hveq, hv']
  have hXb_cd : ContDiffOn ℝ ∞ Xb Ω₂ := hpull_cd hX
  have hYb_cd : ContDiffOn ℝ ∞ Yb Ω₂ := hpull_cd hY
  -- Differentiate `Z ∘ ι = fun t => fderiv ℝ ι t (Zb t)` at `t = 0`.
  have hchain : ∀ {Z : E → E} {Zb : (Fin k → ℝ) → (Fin k → ℝ)},
      ContDiffOn ℝ ∞ Z W → ContDiffOn ℝ ∞ Zb Ω₂ →
      (∀ t ∈ Ω₂, fderiv ℝ ι t (Zb t) = Z (ι t)) →
      ∀ u : Fin k → ℝ,
        fderiv ℝ Z x₀ (fderiv ℝ ι 0 u) =
          (fderiv ℝ (fderiv ℝ ι) 0 u) (Zb 0) + fderiv ℝ ι 0 (fderiv ℝ Zb 0 u) := by
    intro Z Zb hZ hZb hrel u
    have hι_diff : HasFDerivAt ι (fderiv ℝ ι 0) 0 :=
      (hι_cd.contDiffAt (hΩ_open.mem_nhds h0Ω)).differentiableAt (by simp) |>.hasFDerivAt
    have hZ_diff : HasFDerivAt Z (fderiv ℝ Z x₀) (ι 0) := by
      rw [hι0]
      exact (hZ.contDiffAt (hW.mem_nhds hx₀_W)).differentiableAt (by simp) |>.hasFDerivAt
    have hLHS : HasFDerivAt (fun t => Z (ι t)) ((fderiv ℝ Z x₀).comp (fderiv ℝ ι 0)) 0 :=
      hZ_diff.comp 0 hι_diff
    have hF_diff : HasFDerivAt (fderiv ℝ ι) (fderiv ℝ (fderiv ℝ ι) 0) 0 :=
      (hι_fderiv_cd.contDiffAt (hΩ_open.mem_nhds h0Ω)).differentiableAt (by simp) |>.hasFDerivAt
    have hZb_diff : HasFDerivAt Zb (fderiv ℝ Zb 0) 0 :=
      (hZb.contDiffAt (hΩ₂_open.mem_nhds h0Ω₂)).differentiableAt (by simp) |>.hasFDerivAt
    have hRHS : HasFDerivAt (fun t => fderiv ℝ ι t (Zb t))
        ((fderiv ℝ (fderiv ℝ ι) 0).flip (Zb 0) + (fderiv ℝ ι 0).comp (fderiv ℝ Zb 0)) 0 := by
      simpa [add_comm] using hF_diff.clm_apply hZb_diff
    have hev : (fun t => Z (ι t)) =ᶠ[𝓝 0] fun t => fderiv ℝ ι t (Zb t) :=
      Filter.eventuallyEq_of_mem (hΩ₂_open.mem_nhds h0Ω₂) fun t ht => (hrel t ht).symm
    have heq := (hLHS.congr_of_eventuallyEq hev.symm).unique hRHS
    have happ := congrFun (congrArg DFunLike.coe heq) u
    simpa [ContinuousLinearMap.flip_apply] using happ
  have hY_chain := hchain hY hYb_cd (hpull_eq hY_mem) (Xb 0)
  have hX_chain := hchain hX hXb_cd (hpull_eq hX_mem) (Yb 0)
  have hsymm : (fderiv ℝ (fderiv ℝ ι) 0 (Xb 0)) (Yb 0) =
      (fderiv ℝ (fderiv ℝ ι) 0 (Yb 0)) (Xb 0) :=
    ((hι_cd.contDiffAt (hΩ_open.mem_nhds h0Ω)).isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField])).eq (Xb 0) (Yb 0)
  have hX0 : fderiv ℝ ι 0 (Xb 0) = X x₀ := by simpa [hι0] using hpull_eq hX_mem 0 h0Ω₂
  have hY0 : fderiv ℝ ι 0 (Yb 0) = Y x₀ := by simpa [hι0] using hpull_eq hY_mem 0 h0Ω₂
  have hbr_eq : VectorField.lieBracket ℝ X Y x₀ =
      fderiv ℝ ι 0 (VectorField.lieBracket ℝ Xb Yb 0) := by
    rw [VectorField.lieBracket, ← hX0, ← hY0, hY_chain, hX_chain, hsymm,
      VectorField.lieBracket, map_sub]
    abel
  rw [hbr_eq, ← hι0, ← hι_range 0 h0Ω]
  exact ⟨VectorField.lieBracket ℝ Xb Yb 0, rfl⟩

/-- **Integrable implies Involutive (Banach space)** (Lee, Ch. 19, Theorem 19.12):
if through every point of `U ⊆ E` there passes a local `k`-dimensional integral manifold of `D`,
then `D` is involutive on `U`. -/
theorem IsIntegrableOn.isInvolutiveOn {D : E → Submodule ℝ E} {k : ℕ} {U : Set E}
    (hint : IsIntegrableOn D k U) :
    IsInvolutiveOn D U := by
  intro W hW hWU X Y hX hY hX_mem hY_mem x₀ hx₀
  obtain ⟨Ω, ι, h0Ω, hι0, hι⟩ := hint x₀ (hWU hx₀)
  exact lieBracket_mem_of_local_integral_manifold_at hW hx₀ h0Ω hι0 hι hX hY hX_mem hY_mem

/-- **Full 3-Way Frobenius Theorem (Banach space)** (Lee, *Introduction to Smooth Manifolds*,
2nd ed., Ch. 19, Theorem 19.12):

For a smooth rank-`k` distribution `D` on `U ⊆ E` (with `E` a real Banach space), the following
three conditions are equivalent:
1. `D` is involutive on `U`;
2. `D` is integrable of rank `k` on `U` (a local `k`-dimensional integral manifold passes through
   every point of `U`);
3. `D` is completely integrable of rank `k` on `U` (a flat coordinate chart exists around every
   point of `U`). -/
theorem frobenius_theorem_tfae_banach [CompleteSpace E] {D : E → Submodule ℝ E} {k : ℕ} {U : Set E}
    (hD : IsSmoothDistributionOn D k U) :
    List.TFAE [IsInvolutiveOn D U, IsIntegrableOn D k U, IsCompletelyIntegrableOn D k U] := by
  tfae_have 1 → 3 := (frobenius_theorem_banach hD).mp
  tfae_have 3 → 2 := IsCompletelyIntegrableOn.isIntegrableOn
  tfae_have 2 → 1 := IsIntegrableOn.isInvolutiveOn
  tfae_finish

/-- **Existence of Local `k`-Dimensional Integral Manifolds (Banach space)** (Lee, Ch. 19,
Theorem 19.12): through every `x₀ ∈ U` of a smooth rank-`k` involutive distribution `D`, there
passes an injective `C^∞` immersed `k`-dimensional integral manifold on an open cube centered at `0`. -/
theorem exists_local_integral_manifold_banach [CompleteSpace E] {D : E → Submodule ℝ E} {k : ℕ}
    {U : Set E} {x₀ : E} (hx₀ : x₀ ∈ U)
    (hD : IsSmoothDistributionOn D k U) (hinv : IsInvolutiveOn D U) :
    ∃ (η : ℝ) (ι : (Fin k → ℝ) → E),
      0 < η ∧ ι 0 = x₀ ∧
      IsLocalIntegralManifoldOn D k U ι (Set.pi Set.univ fun _ : Fin k => Ioo (-η) η) := by
  obtain ⟨_, φ, η, W, hη, _, h0W, hx₀_src, hφx₀, htgt, hflat⟩ :=
    exists_flat_chart_of_involutive hx₀ hD hinv
  have hΩ_open : IsOpen (Set.pi Set.univ fun _ : Fin k => Ioo (-η) η) :=
    isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  refine ⟨η, fun t => φ.symm (t, 0), hη, ?_,
    (hflat.isLocalIntegralManifoldOn_slice hΩ_open htgt h0W).1⟩
  dsimp only
  rw [← hφx₀, φ.left_inv hx₀_src]

/-- **Constancy of Transverse Coordinates for Tangent Curves (Banach space)** (Lee, Prop. 19.16):
every differentiable curve `γ : ℝ → E` on a connected subset `s ⊆ ℝ` that remains inside a flat
chart `φ.source` and is everywhere tangent to `D` has constant transverse coordinate
`t ↦ (φ (γ t)).2`. -/
theorem flatChart_snd_const_of_tangent_curve_banach
    {D : E → Submodule ℝ E} {k : ℕ} {U : Set E}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {φ : OpenPartialHomeomorph E ((Fin k → ℝ) × K)}
    (hflat : IsFlatChartOn D k U φ) {s : Set ℝ} (hs : IsPreconnected s)
    {γ : ℝ → E} (hγ_diff : ∀ t ∈ s, DifferentiableAt ℝ γ t)
    (hγ_src : Set.MapsTo γ s φ.source)
    (hγ_tan : ∀ t ∈ s, deriv γ t ∈ D (γ t)) :
    ∀ t₁ ∈ s, ∀ t₂ ∈ s, (φ (γ t₁)).2 = (φ (γ t₂)).2 := by
  refine const_of_hasDerivAt_zero hs fun t ht => ?_
  have h1 : HasDerivAt γ (deriv γ t) t := (hγ_diff t ht).hasDerivAt
  have h2 : HasFDerivAt (φ : E → (Fin k → ℝ) × K)
      (fderiv ℝ (φ : E → (Fin k → ℝ) × K) (γ t)) (γ t) :=
    (hflat.2.1.contDiffAt (φ.open_source.mem_nhds (hγ_src ht))).differentiableAt
      (by simp) |>.hasFDerivAt
  have h3 : HasDerivAt (fun r => (φ (γ r)).2)
      ((fderiv ℝ (φ : E → (Fin k → ℝ) × K) (γ t) (deriv γ t)).2) t :=
    (((ContinuousLinearMap.snd ℝ (Fin k → ℝ) K).hasFDerivAt (x := φ (γ t))).comp
      (γ t) h2).comp_hasDerivAt t h1
  have h0 : (fderiv ℝ (φ : E → (Fin k → ℝ) × K) (γ t) (deriv γ t)).2 = 0 :=
    (hflat.mem_iff_fderiv_snd_eq_zero (hγ_src ht) (deriv γ t)).mp (hγ_tan t ht)
  rwa [h0] at h3

/-- **Constancy of Transverse Coordinates for Tangent Maps (Banach space)** (Lee, Prop. 19.16):
every differentiable map `f : F → E` from a connected open set `S` in a normed space `F` into a
flat chart `φ.source` whose differential maps into `D` has constant transverse coordinate
`p ↦ (φ (f p)).2` on `S`. -/
theorem flatChart_snd_const_of_tangent_map_banach
    {D : E → Submodule ℝ E} {k : ℕ} {U : Set E}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {φ : OpenPartialHomeomorph E ((Fin k → ℝ) × K)}
    (hflat : IsFlatChartOn D k U φ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set F} (hS_open : IsOpen S) (hS_conn : IsPreconnected S)
    {f : F → E} (hf_diff : ∀ p ∈ S, DifferentiableAt ℝ f p)
    (hf_src : Set.MapsTo f S φ.source)
    (hf_tan : ∀ p ∈ S, ∀ v : F, fderiv ℝ f p v ∈ D (f p)) :
    ∀ p₁ ∈ S, ∀ p₂ ∈ S, (φ (f p₁)).2 = (φ (f p₂)).2 := by
  let g : F → K := fun p => (φ (f p)).2
  have hg_fderiv : ∀ p ∈ S, HasFDerivAt g (0 : F →L[ℝ] K) p := by
    intro p hp
    have h1 : HasFDerivAt f (fderiv ℝ f p) p := (hf_diff p hp).hasFDerivAt
    have h2 : HasFDerivAt (φ : E → (Fin k → ℝ) × K)
        (fderiv ℝ (φ : E → (Fin k → ℝ) × K) (f p)) (f p) :=
      (hflat.2.1.contDiffAt (φ.open_source.mem_nhds (hf_src hp))).differentiableAt
        (by simp) |>.hasFDerivAt
    have h3 : HasFDerivAt g
        (((ContinuousLinearMap.snd ℝ (Fin k → ℝ) K).comp
          (fderiv ℝ (φ : E → (Fin k → ℝ) × K) (f p))).comp (fderiv ℝ f p)) p :=
      (((ContinuousLinearMap.snd ℝ (Fin k → ℝ) K).hasFDerivAt (x := φ (f p))).comp
        (f p) h2).comp p h1
    have h0 : ((ContinuousLinearMap.snd ℝ (Fin k → ℝ) K).comp
        (fderiv ℝ (φ : E → (Fin k → ℝ) × K) (f p))).comp (fderiv ℝ f p) = 0 := by
      ext v
      exact (hflat.mem_iff_fderiv_snd_eq_zero (hf_src hp) (fderiv ℝ f p v)).mp (hf_tan p hp v)
    rwa [h0] at h3
  exact fun p₁ hp₁ p₂ hp₂ =>
    hS_open.is_const_of_fderiv_eq_zero hS_conn
      (fun p hp => (hg_fderiv p hp).differentiableAt.differentiableWithinAt)
      (fun p hp => (hg_fderiv p hp).fderiv) hp₁ hp₂

/-- **Local Slice Uniqueness (Banach space)** (connected in-chart single-slice part of Lee, Ch. 19, Proposition 19.16):
if a connected differentiable map `f : S → φ.source` tangent to `D` passes through `x₀ = f p₀`
in a flat chart `φ` with product target `Ω ×ˢ W`, then `f '' S` is contained in the single
coordinate slice `t ↦ φ.symm (t, (φ x₀).2)`. -/
theorem integral_manifold_subset_slice_banach
    {D : E → Submodule ℝ E} {k : ℕ} {U : Set E}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {φ : OpenPartialHomeomorph E ((Fin k → ℝ) × K)}
    (hflat : IsFlatChartOn D k U φ) {Ω : Set (Fin k → ℝ)} {W : Set K}
    (htgt : φ.target = Ω ×ˢ W)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set F} (hS_open : IsOpen S) (hS_conn : IsPreconnected S)
    {f : F → E} (hf_diff : ∀ p ∈ S, DifferentiableAt ℝ f p)
    (hf_src : Set.MapsTo f S φ.source)
    (hf_tan : ∀ p ∈ S, ∀ v : F, fderiv ℝ f p v ∈ D (f p))
    {p₀ : F} (hp₀ : p₀ ∈ S) :
    f '' S ⊆ (fun t => φ.symm (t, (φ (f p₀)).2)) '' Ω := by
  rintro _ ⟨p, hp, rfl⟩
  have hconst := flatChart_snd_const_of_tangent_map_banach hflat hS_open hS_conn
    hf_diff hf_src hf_tan p hp p₀ hp₀
  have hqt : φ (f p) ∈ Ω ×ˢ W := by rw [← htgt]; exact φ.map_source (hf_src hp)
  refine ⟨(φ (f p)).1, hqt.1, ?_⟩
  dsimp only
  rw [← hconst, Prod.mk.eta, φ.left_inv (hf_src hp)]

end BanachIntegralManifolds

section ManifoldIntegralManifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless]

omit [CompleteSpace E] [IsManifold I ∞ M] [I.Boundaryless] in
/-- Every constant-transverse slice `t ↦ ψ.symm (t, c)` of a flat chart `ψ` on `M` with product
target `Ω ×ˢ W` is a local `k`-dimensional integral manifold of `D`, and its image is precisely
`{x ∈ ψ.source | (ψ x).2 = c}`. -/
theorem IsFlatChartOnManifold.isLocalIntegralManifoldOnManifold_slice
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ} {U : Set M}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {ψ : OpenPartialHomeomorph M ((Fin k → ℝ) × K)}
    (hflat : IsFlatChartOnManifold I D k U ψ) {Ω : Set (Fin k → ℝ)} {W : Set K}
    (hΩ : IsOpen Ω) (htgt : ψ.target = Ω ×ˢ W) {c : K} (hc : c ∈ W) :
    IsLocalIntegralManifoldOnManifold I D k U (fun t => ψ.symm (t, c)) Ω ∧
    (fun t => ψ.symm (t, c)) '' Ω = {x ∈ ψ.source | (ψ x).2 = c} := by
  let ι : (Fin k → ℝ) → M := fun t => ψ.symm (t, c)
  have hmaps_tgt : ∀ t ∈ Ω, (t, c) ∈ ψ.target := fun t ht => by rw [htgt]; exact ⟨ht, hc⟩
  have hι_src : ∀ t ∈ Ω, ι t ∈ ψ.source := fun t ht => ψ.map_target (hmaps_tgt t ht)
  have hpair_cm : ContMDiffOn 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, (Fin k → ℝ) × K) ∞
      (fun t : Fin k → ℝ => (t, c)) Ω :=
    contMDiffOn_iff_contDiffOn.mpr (contDiffOn_id.prodMk contDiffOn_const)
  have hι_cm : ContMDiffOn 𝓘(ℝ, Fin k → ℝ) I ∞ ι Ω :=
    hflat.2.2.1.comp hpair_cm hmaps_tgt
  have hι_mfderiv : ∀ t ∈ Ω, mfderiv 𝓘(ℝ, Fin k → ℝ) I ι t =
      (mfderiv 𝓘(ℝ, (Fin k → ℝ) × K) I (ψ.symm : (Fin k → ℝ) × K → M) (t, c)).comp
        (ContinuousLinearMap.inl ℝ (Fin k → ℝ) K) := by
    intro t ht
    have h1 : HasMFDerivAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, (Fin k → ℝ) × K)
        (fun s : Fin k → ℝ => (s, c)) t (ContinuousLinearMap.inl ℝ (Fin k → ℝ) K) :=
      ((hasFDerivAt_id t).prodMk (hasFDerivAt_const c t)).hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, (Fin k → ℝ) × K) I
        (ψ.symm : (Fin k → ℝ) × K → M) (t, c)
        (mfderiv 𝓘(ℝ, (Fin k → ℝ) × K) I (ψ.symm : (Fin k → ℝ) × K → M) (t, c)) :=
      ((hflat.2.2.1.contMDiffAt (ψ.open_target.mem_nhds (hmaps_tgt t ht))).mdifferentiableAt
        (by simp)).hasMFDerivAt
    exact (h2.comp t h1).mfderiv
  constructor
  · refine ⟨hΩ, hι_cm, fun t ht => hflat.1 (hι_src t ht), ?_, ?_, ?_⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := congrArg ψ heq
      rw [ψ.right_inv (hmaps_tgt t₁ ht₁), ψ.right_inv (hmaps_tgt t₂ ht₂)] at h1
      exact congrArg Prod.fst h1
    · intro t ht v₁ v₂ hv
      rw [hι_mfderiv t ht] at hv
      have hR := hflat.mfderiv_comp_mfderiv_symm (hmaps_tgt t ht)
      have h1 := congrArg
        (mfderiv I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (ι t)) hv
      change ((mfderiv I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (ψ.symm (t, c))).comp
          (mfderiv 𝓘(ℝ, (Fin k → ℝ) × K) I (ψ.symm : (Fin k → ℝ) × K → M) (t, c))) (v₁, 0) =
        ((mfderiv I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (ψ.symm (t, c))).comp
          (mfderiv 𝓘(ℝ, (Fin k → ℝ) × K) I (ψ.symm : (Fin k → ℝ) × K → M) (t, c))) (v₂, 0) at h1
      rw [hR] at h1
      exact congrArg Prod.fst h1
    · intro t ht
      let dψs : ((Fin k → ℝ) × K) →L[ℝ] TangentSpace I (ψ.symm (t, c)) :=
        mfderiv 𝓘(ℝ, (Fin k → ℝ) × K) I (ψ.symm : (Fin k → ℝ) × K → M) (t, c)
      rw [hflat.2.2.2 (t, c) (hmaps_tgt t ht)]
      ext v
      constructor
      · rintro ⟨a, rfl⟩
        rw [hι_mfderiv t ht, Submodule.mem_span_range_iff_exists_fun]
        refine ⟨a, ?_⟩
        have ha : (∑ i : Fin k, a i • (Pi.single i (1 : ℝ), (0 : K))) = (a, 0) := by
          apply Prod.ext
          · ext j
            rw [Prod.fst_sum, Finset.sum_apply, Finset.sum_eq_single j]
            · simp
            · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
            · simp
          · rw [Prod.snd_sum]; simp
        change ∑ i : Fin k, a i • dψs (Pi.single i 1, 0) = dψs (a, 0)
        calc ∑ i : Fin k, a i • dψs (Pi.single i 1, 0)
            = dψs (∑ i : Fin k, a i • (Pi.single i (1 : ℝ), (0 : K))) := by
              rw [map_sum]; refine Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
          _ = dψs (a, 0) := congrArg dψs ha
      · intro hv
        rw [Submodule.mem_span_range_iff_exists_fun] at hv
        rcases hv with ⟨a, rfl⟩
        refine ⟨a, ?_⟩
        rw [hι_mfderiv t ht]
        have ha : (a, (0 : K)) = ∑ i : Fin k, a i • (Pi.single i (1 : ℝ), (0 : K)) := by
          apply Prod.ext
          · ext j
            rw [Prod.fst_sum, Finset.sum_apply, Finset.sum_eq_single j]
            · simp
            · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
            · simp
          · rw [Prod.snd_sum]; simp
        change dψs (a, 0) = ∑ i : Fin k, a i • dψs (Pi.single i 1, 0)
        rw [ha, map_sum]
        refine Finset.sum_congr rfl fun i _ => map_smul _ _ _
  · ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨hι_src t ht, by simp [ψ.right_inv (hmaps_tgt t ht)]⟩
    · rintro ⟨hx_src, hx_snd⟩
      have hqt : ψ x ∈ Ω ×ˢ W := by rw [← htgt]; exact ψ.map_source hx_src
      refine ⟨(ψ x).1, hqt.1, ?_⟩
      change ψ.symm ((ψ x).1, c) = x
      rw [← hx_snd, Prod.mk.eta, ψ.left_inv hx_src]

omit [CompleteSpace E] [IsManifold I ∞ M] [I.Boundaryless] in
/-- Every completely integrable distribution on `U ⊆ M` is integrable on `U`. -/
theorem IsCompletelyIntegrableOnManifold.isIntegrableOnManifold
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ} {U : Set M}
    (hci : IsCompletelyIntegrableOnManifold I D k U) :
    IsIntegrableOnManifold I D k U := by
  intro x₀ hx₀
  obtain ⟨K, ψ, η, W, hη, _, h0W, hx₀_src, hψx₀, htgt, hflat⟩ := hci x₀ hx₀
  let Ω : Set (Fin k → ℝ) := Set.pi Set.univ fun _ : Fin k => Ioo (-η) η
  have hΩ_open : IsOpen Ω := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have h0Ω : (0 : Fin k → ℝ) ∈ Ω := fun _ _ => ⟨neg_lt_zero.mpr hη, hη⟩
  have hslice := (hflat.isLocalIntegralManifoldOnManifold_slice hΩ_open htgt h0W).1
  refine ⟨Ω, fun t => ψ.symm (t, 0), h0Ω, ?_, hslice⟩
  dsimp only
  rw [← hψx₀, ψ.left_inv hx₀_src]

omit [CompleteSpace E] [IsManifold I ∞ M] [I.Boundaryless] in
/-- Every completely integrable distribution on `M` is integrable on `M`. -/
theorem IsCompletelyIntegrable.isIntegrable
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ}
    (hci : IsCompletelyIntegrable I D k) :
    IsIntegrable I D k :=
  hci.isIntegrableOnManifold

/-- **Integrable implies Involutive (Smooth Manifold, open subset)** (Lee, Ch. 19, Thm. 19.12):
if through every point of `U ⊆ M` there passes a local `k`-dimensional integral manifold of `D`,
then `D` is involutive on `U`. -/
theorem IsIntegrableOnManifold.isInvolutiveOnManifold
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ} {U : Set M}
    (hint : IsIntegrableOnManifold I D k U) :
    IsInvolutiveOnManifold I D U := by
  intro W hW hWU X Y hX hY hX_mem hY_mem x₀ hx₀
  obtain ⟨Ω, ι, h0Ω, hι0, hΩ_open, hι_cm, _, hι_inj_pts, hι_inj, hι_range⟩ :=
    hint x₀ (hWU hx₀)
  let c := extChartAt I x₀
  have hrange : range I = Set.univ := I.range_eq_univ
  have hc_src : x₀ ∈ c.source := mem_extChartAt_source x₀
  have hc_src_open : IsOpen c.source := isOpen_extChartAt_source x₀
  have hc_tgt_open : IsOpen c.target := by
    rw [extChartAt_target, hrange, inter_univ]
    exact (chartAt H x₀).open_target.preimage I.continuous_symm
  let B_W : Set E := c.target ∩ c.symm ⁻¹' (W ∩ c.source)
  have hBW_open : IsOpen B_W :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage hc_tgt_open (hW.inter hc_src_open)
  have hcx₀_BW : c x₀ ∈ B_W :=
    ⟨mem_extChartAt_target x₀, by simpa [c.left_inv hc_src] using ⟨hx₀, hc_src⟩⟩
  let Ω' : Set (Fin k → ℝ) := Ω ∩ ι ⁻¹' (W ∩ c.source)
  have hΩ'_open : IsOpen Ω' :=
    hι_cm.continuousOn.isOpen_inter_preimage hΩ_open (hW.inter hc_src_open)
  have h0Ω' : (0 : Fin k → ℝ) ∈ Ω' := ⟨h0Ω, by simpa [hι0] using ⟨hx₀, hc_src⟩⟩
  let pull : ((x : M) → TangentSpace I x) → E → E :=
    fun Z u => (VectorField.mpullback 𝓘(ℝ, E) I c.symm Z u : E)
  let X_loc : E → E := pull X
  let Y_loc : E → E := pull Y
  have hX_loc_cd : ContDiffOn ℝ ∞ X_loc B_W := contDiffOn_mpullback_extChartAt_symm hW hX
  have hY_loc_cd : ContDiffOn ℝ ∞ Y_loc B_W := contDiffOn_mpullback_extChartAt_symm hW hY
  have hchart_inv : ∀ u ∈ B_W,
      (mfderiv 𝓘(ℝ, E) I c.symm u).IsInvertible ∧
      (mfderiv I 𝓘(ℝ, E) c (c.symm u)).IsInvertible ∧
      mfderiv I 𝓘(ℝ, E) c (c.symm u) = (mfderiv 𝓘(ℝ, E) I c.symm u).inverse :=
    fun u hu => TruthMines.Core.Geometry.CommutingFlows.extChartAt_mfderiv_inv x₀ hu.1
  have hpull_eq : ∀ (Z : (x : M) → TangentSpace I x) (u : E), u ∈ B_W →
      pull Z u = (mfderiv I 𝓘(ℝ, E) c (c.symm u) (Z (c.symm u)) : E) := by
    intro Z u hu
    show (VectorField.mpullback 𝓘(ℝ, E) I c.symm Z u : E) = _
    rw [VectorField.mpullback_apply, ← (hchart_inv u hu).2.2]
    rfl
  have hmf_inv_left : ∀ u ∈ B_W, ∀ v : TangentSpace I (c.symm u),
      mfderiv 𝓘(ℝ, E) I c.symm u (mfderiv I 𝓘(ℝ, E) c (c.symm u) v) = v := by
    intro u hu v
    obtain ⟨e, he⟩ := (hchart_inv u hu).1
    rw [(hchart_inv u hu).2.2, ← he, ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply v
  -- Define pulled-back distribution `D_loc u := map (mfderiv c (c.symm u)) (D (c.symm u))` on `B_W`.
  let D_loc : E → Submodule ℝ E := fun u =>
    Submodule.map (mfderiv I 𝓘(ℝ, E) c (c.symm u)).toLinearMap (D (c.symm u))
  have hX_loc_mem : ∀ u ∈ B_W, X_loc u ∈ D_loc u := fun u hu => by
    dsimp only [X_loc, D_loc]
    rw [hpull_eq X u hu]
    exact ⟨X (c.symm u), hX_mem (c.symm u) hu.2.1, rfl⟩
  have hY_loc_mem : ∀ u ∈ B_W, Y_loc u ∈ D_loc u := fun u hu => by
    dsimp only [Y_loc, D_loc]
    rw [hpull_eq Y u hu]
    exact ⟨Y (c.symm u), hY_mem (c.symm u) hu.2.1, rfl⟩
  -- Pull `ι` into `E` via `ι_loc := c ∘ ι`.
  let ι_loc : (Fin k → ℝ) → E := fun t => c (ι t)
  have hι_loc_maps : Set.MapsTo ι_loc Ω' B_W := fun t ht =>
    ⟨c.map_source ht.2.2, by simpa [ι_loc, c.left_inv ht.2.2] using ht.2⟩
  have hι_loc_cd : ContDiffOn ℝ ∞ ι_loc Ω' := by
    have hcm : ContMDiffOn 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ∞ ι_loc Ω' :=
      (contMDiffOn_extChartAt (I := I) (x := x₀)).comp (hι_cm.mono inter_subset_left)
        fun t ht => by
          have h := ht.2.2
          rwa [extChartAt_source] at h
    exact contMDiffOn_iff_contDiffOn.mp hcm
  have hι_loc_fderiv : ∀ t ∈ Ω',
      (fderiv ℝ ι_loc t : (Fin k → ℝ) →L[ℝ] E) =
        (mfderiv I 𝓘(ℝ, E) c (ι t)).comp (mfderiv 𝓘(ℝ, Fin k → ℝ) I ι t) := by
    intro t ht
    have h1 : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) I ι t :=
      (hι_cm.contMDiffAt (hΩ_open.mem_nhds ht.1)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt I 𝓘(ℝ, E) c (ι t) :=
      mdifferentiableAt_extChartAt (by
        have h := ht.2.2
        rwa [extChartAt_source] at h)
    have hcomp := (h2.hasMFDerivAt.comp t h1.hasMFDerivAt).mfderiv
    rw [mfderiv_eq_fderiv] at hcomp
    exact hcomp
  have hι_loc_int : IsLocalIntegralManifoldOn D_loc k B_W ι_loc Ω' := by
    refine ⟨hΩ'_open, hι_loc_cd, hι_loc_maps, ?_, ?_, ?_⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := congrArg c.symm heq
      rw [c.left_inv ht₁.2.2, c.left_inv ht₂.2.2] at h1
      exact hι_inj_pts ht₁.1 ht₂.1 h1
    · intro t ht v₁ v₂ hv
      rw [hι_loc_fderiv t ht] at hv
      have hinj_c : Function.Injective (mfderiv I 𝓘(ℝ, E) c (ι t)) := by
        have h := Function.LeftInverse.injective (hmf_inv_left (ι_loc t) (hι_loc_maps ht))
        rwa [c.left_inv ht.2.2] at h
      exact hι_inj t ht.1 (hinj_c hv)
    · intro t ht
      have hleft : c.symm (ι_loc t) = ι t := c.left_inv ht.2.2
      dsimp only [D_loc]
      rw [hleft, ← hι_range t ht.1, hι_loc_fderiv t ht]
      exact LinearMap.range_comp _ _
  have hbr_loc : VectorField.lieBracket ℝ X_loc Y_loc (c x₀) ∈ D_loc (c x₀) :=
    lieBracket_mem_of_local_integral_manifold_at hBW_open hcx₀_BW h0Ω' (by simp [ι_loc, hι0])
      hι_loc_int hX_loc_cd hY_loc_cd hX_loc_mem hY_loc_mem
  have : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by simp [minSmoothness_of_isRCLikeNormedField])
  have hXd : MDifferentiableAt I I.tangent (T% X) (c.symm (c x₀)) := by
    rw [c.left_inv hc_src]
    exact (hX.contMDiffAt (hW.mem_nhds hx₀)).mdifferentiableAt (by simp)
  have hYd : MDifferentiableAt I I.tangent (T% Y) (c.symm (c x₀)) := by
    rw [c.left_inv hc_src]
    exact (hY.contMDiffAt (hW.mem_nhds hx₀)).mdifferentiableAt (by simp)
  have hnat : pull (VectorField.mlieBracket I X Y) (c x₀) =
      VectorField.lieBracket ℝ X_loc Y_loc (c x₀) := by
    have h1 := VectorField.mpullback_mlieBracket (I := 𝓘(ℝ, E)) (I' := I) hXd hYd
      ((contMDiffWithinAt_extChartAt_symm_range (I := I) (n := ∞) x₀ (mem_extChartAt_target x₀)).contMDiffAt
        (by rw [hrange]; exact Filter.univ_mem))
      (by simp [minSmoothness_of_isRCLikeNormedField])
    have h2 := congrFun (VectorField.mlieBracketWithin_eq_lieBracketWithin
      (𝕜 := ℝ) (E := E) (V := VectorField.mpullback 𝓘(ℝ, E) I c.symm X)
      (W := VectorField.mpullback 𝓘(ℝ, E) I c.symm Y) (s := univ)) (c x₀)
    rw [VectorField.mlieBracketWithin_univ] at h2
    have h3 := congrFun (VectorField.lieBracketWithin_univ (𝕜 := ℝ) (V := X_loc) (W := Y_loc)) (c x₀)
    exact (congrArg id h1).trans (h2.trans h3)
  rw [← hnat, hpull_eq _ (c x₀) hcx₀_BW] at hbr_loc
  rcases hbr_loc with ⟨v, hvD, hveq⟩
  have hinj_c : Function.Injective (mfderiv I 𝓘(ℝ, E) c (c.symm (c x₀))) :=
    Function.LeftInverse.injective (hmf_inv_left (c x₀) hcx₀_BW)
  have hv_eq : v = VectorField.mlieBracket I X Y (c.symm (c x₀)) := hinj_c hveq
  rw [c.left_inv hc_src] at hv_eq hvD
  rwa [← hv_eq]

/-- **Integrable implies Involutive (Smooth Manifold)** (Lee, Ch. 19, Thm. 19.12). -/
theorem IsIntegrable.isInvolutive
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ}
    (hint : IsIntegrable I D k) :
    IsInvolutive I D :=
  hint.isInvolutiveOnManifold

/-- **Full 3-Way Frobenius Theorem (Smooth Manifold, open subset)** (Lee, Ch. 19, Thm. 19.12). -/
theorem frobenius_theorem_tfae_manifold_on
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ} {U : Set M}
    (hD : IsSmoothDistributionOnManifold I D k U) :
    List.TFAE [IsInvolutiveOnManifold I D U, IsIntegrableOnManifold I D k U,
      IsCompletelyIntegrableOnManifold I D k U] := by
  tfae_have 1 → 3 := (frobenius_theorem_manifold_on hD).mp
  tfae_have 3 → 2 := IsCompletelyIntegrableOnManifold.isIntegrableOnManifold
  tfae_have 2 → 1 := IsIntegrableOnManifold.isInvolutiveOnManifold
  tfae_finish

/-- **Full 3-Way Frobenius Theorem (Boundaryless Smooth Banach Manifold)**
(Lee, *Introduction to Smooth Manifolds*, 2nd ed., Ch. 19, Theorem 19.12):

For a smooth rank-`k` distribution `D` on a boundaryless smooth Banach manifold `M`, the following
three conditions are equivalent:
1. `D` is involutive;
2. `D` is integrable of rank `k` (a local `k`-dimensional integral manifold passes through every
   point of `M`);
3. `D` is completely integrable of rank `k` (a flat coordinate chart exists around every point). -/
theorem frobenius_theorem_tfae_manifold
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ}
    (hD : IsSmoothDistribution I D k) :
    List.TFAE [IsInvolutive I D, IsIntegrable I D k, IsCompletelyIntegrable I D k] :=
  frobenius_theorem_tfae_manifold_on hD

/-- **Existence of Local `k`-Dimensional Integral Manifolds (Smooth Manifold)** (Lee, Ch. 19,
Theorem 19.12): through every `x₀ ∈ U` of a smooth rank-`k` involutive distribution `D`, there
passes an injective `C^∞` immersed `k`-dimensional integral manifold on an open cube centered at `0`. -/
theorem exists_local_integral_manifold_manifold
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ} {U : Set M} {x₀ : M}
    (hx₀ : x₀ ∈ U)
    (hD : IsSmoothDistributionOnManifold I D k U)
    (hinv : IsInvolutiveOnManifold I D U) :
    ∃ (η : ℝ) (ι : (Fin k → ℝ) → M),
      0 < η ∧ ι 0 = x₀ ∧
      IsLocalIntegralManifoldOnManifold I D k U ι
        (Set.pi Set.univ fun _ : Fin k => Ioo (-η) η) := by
  obtain ⟨_, ψ, η, W, hη, _, h0W, hx₀_src, hψx₀, htgt, hflat⟩ :=
    exists_flat_chart_manifold_of_involutive hx₀ hD hinv
  have hΩ_open : IsOpen (Set.pi Set.univ fun _ : Fin k => Ioo (-η) η) :=
    isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  refine ⟨η, fun t => ψ.symm (t, 0), hη, ?_,
    (hflat.isLocalIntegralManifoldOnManifold_slice hΩ_open htgt h0W).1⟩
  dsimp only
  rw [← hψx₀, ψ.left_inv hx₀_src]

end ManifoldIntegralManifolds

section ManifoldSliceUniqueness

/-- On a boundaryless `C^1` manifold `N`, any differentiable map `g : N → K` into a real normed
space whose manifold derivative vanishes on a connected open set `S ⊆ N` is constant on `S`. -/
theorem const_of_mfderiv_eq_zero
    {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {S : Set N} (hS_open : IsOpen S) (hS_conn : IsPreconnected S)
    {g : N → K} (hg_diff : ∀ p ∈ S, MDifferentiableAt IN 𝓘(ℝ, K) g p)
    (hg_zero : ∀ p ∈ S, mfderiv IN 𝓘(ℝ, K) g p = 0) :
    ∀ p₁ ∈ S, ∀ p₂ ∈ S, g p₁ = g p₂ := by
  -- Show `g ∘ Subtype.val : S → K` is locally constant.
  have hloc : IsLocallyConstant (fun p : S => g p.1) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro ⟨p, hp⟩
    let c := extChartAt IN p
    have hrange : range IN = Set.univ := IN.range_eq_univ
    have hc_src : p ∈ c.source := mem_extChartAt_source p
    have hc_src_open : IsOpen c.source := isOpen_extChartAt_source p
    have hc_tgt_open : IsOpen c.target := by
      rw [extChartAt_target, hrange, inter_univ]
      exact (chartAt HN p).open_target.preimage IN.continuous_symm
    let B : Set EN := c.target ∩ c.symm ⁻¹' (S ∩ c.source)
    have hB_open : IsOpen B :=
      (continuousOn_extChartAt_symm p).isOpen_inter_preimage hc_tgt_open (hS_open.inter hc_src_open)
    have hcp_B : c p ∈ B :=
      ⟨mem_extChartAt_target p, by simpa [c.left_inv hc_src] using ⟨hp, hc_src⟩⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hB_open (c p) hcp_B
    have hgb_diff : ∀ u ∈ Metric.ball (c p) r, DifferentiableAt ℝ (g ∘ c.symm) u := by
      intro u hu
      have huB : u ∈ B := hball hu
      have hsymm_md : MDifferentiableAt 𝓘(ℝ, EN) IN c.symm u := by
        have h1 := mdifferentiableWithinAt_extChartAt_symm (I := IN) (x := p) huB.1
        rw [hrange, mdifferentiableWithinAt_univ] at h1
        exact h1
      exact ((hg_diff (c.symm u) huB.2.1).comp u hsymm_md).differentiableAt
    have hgb_zero : ∀ u ∈ Metric.ball (c p) r, fderiv ℝ (g ∘ c.symm) u = 0 := by
      intro u hu
      have huB : u ∈ B := hball hu
      have hsymm_md : MDifferentiableAt 𝓘(ℝ, EN) IN c.symm u := by
        have h1 := mdifferentiableWithinAt_extChartAt_symm (I := IN) (x := p) huB.1
        rw [hrange, mdifferentiableWithinAt_univ] at h1
        exact h1
      have hcomp := ((hg_diff (c.symm u) huB.2.1).hasMFDerivAt.comp u hsymm_md.hasMFDerivAt).mfderiv
      rw [mfderiv_eq_fderiv, hg_zero (c.symm u) huB.2.1, ContinuousLinearMap.zero_comp] at hcomp
      exact hcomp
    have hconst_ball : ∀ u ∈ Metric.ball (c p) r, g (c.symm u) = g p := by
      intro u hu
      have h := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (c p) r).isPreconnected
        (fun v hv => (hgb_diff v hv).differentiableWithinAt) hgb_zero hu (Metric.mem_ball_self hr)
      simpa [c.left_inv hc_src] using h
    let V : Set N := (c.source ∩ c ⁻¹' Metric.ball (c p) r) ∩ S
    have hV_open : IsOpen V :=
      ((continuousOn_extChartAt p).isOpen_inter_preimage hc_src_open Metric.isOpen_ball).inter hS_open
    have hpV : p ∈ V := ⟨⟨hc_src, Metric.mem_ball_self hr⟩, hp⟩
    have hV_nhds : (Subtype.val ⁻¹' V : Set S) ∈ 𝓝 (⟨p, hp⟩ : S) :=
      (hV_open.preimage continuous_subtype_val).mem_nhds hpV
    filter_upwards [hV_nhds] with ⟨q, hq⟩ hqV
    have h := hconst_ball (c q) hqV.1.2
    simpa [c.left_inv hqV.1.1] using h
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS_conn
  intro p₁ hp₁ p₂ hp₂
  exact hloc.apply_eq_of_isPreconnected isPreconnected_univ
    (Set.mem_univ ⟨p₁, hp₁⟩) (Set.mem_univ ⟨p₂, hp₂⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Constancy of Transverse Coordinates for Tangent Curves (Smooth Manifold)** (Lee, Prop. 19.16):
every differentiable curve `γ : ℝ → M` on a connected subset `s ⊆ ℝ` that stays in a flat chart
`ψ.source` and has velocity in `D (γ t)` has constant transverse coordinate `t ↦ (ψ (γ t)).2`. -/
theorem flatChart_snd_const_of_tangent_curve_manifold
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ} {U : Set M}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {ψ : OpenPartialHomeomorph M ((Fin k → ℝ) × K)}
    (hflat : IsFlatChartOnManifold I D k U ψ) {s : Set ℝ} (hs : IsPreconnected s)
    {γ : ℝ → M} (hγ_diff : ∀ t ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hγ_src : Set.MapsTo γ s ψ.source)
    (hγ_tan : ∀ t ∈ s, mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) ∈ D (γ t)) :
    ∀ t₁ ∈ s, ∀ t₂ ∈ s, (ψ (γ t₁)).2 = (ψ (γ t₂)).2 := by
  refine const_of_hasDerivAt_zero hs fun t ht => ?_
  have hψ_md : MDifferentiableAt I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (γ t) :=
    (hflat.2.1.contMDiffAt (ψ.open_source.mem_nhds (hγ_src ht))).mdifferentiableAt (by simp)
  have hcomp := hψ_md.hasMFDerivAt.comp t (hγ_diff t ht).hasMFDerivAt
  let dψγ : ℝ →L[ℝ] ((Fin k → ℝ) × K) :=
    (mfderiv I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (γ t)).comp
      (mfderiv 𝓘(ℝ, ℝ) I γ t)
  have hfderiv : HasFDerivAt (fun r => ψ (γ r)) dψγ t := hcomp.hasFDerivAt
  have h3 : HasDerivAt (fun r => (ψ (γ r)).2) ((dψγ 1).2) t :=
    hfderiv.hasDerivAt.snd
  have h0 : (dψγ 1).2 = 0 :=
    (hflat.mem_iff_mfderiv_snd_eq_zero (hγ_src ht) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))).mp (hγ_tan t ht)
  rwa [h0] at h3

/-- **Constancy of Transverse Coordinates for Tangent Maps (Smooth Manifold)** (Lee, Prop. 19.16):
every differentiable map `f : N → M` from a connected open subset `S` of a boundaryless `C^1`
manifold `N` into a flat chart `ψ.source` whose differential maps into `D` has constant
transverse coordinate `p ↦ (ψ (f p)).2` on `S`. -/
theorem flatChart_snd_const_of_tangent_map_manifold
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ} {U : Set M}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {ψ : OpenPartialHomeomorph M ((Fin k → ℝ) × K)}
    (hflat : IsFlatChartOnManifold I D k U ψ)
    {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
    {S : Set N} (hS_open : IsOpen S) (hS_conn : IsPreconnected S)
    {f : N → M} (hf_diff : ∀ p ∈ S, MDifferentiableAt IN I f p)
    (hf_src : Set.MapsTo f S ψ.source)
    (hf_tan : ∀ p ∈ S, ∀ v : TangentSpace IN p, mfderiv IN I f p v ∈ D (f p)) :
    ∀ p₁ ∈ S, ∀ p₂ ∈ S, (ψ (f p₁)).2 = (ψ (f p₂)).2 := by
  let g : N → K := fun p => (ψ (f p)).2
  have hg_hasMF : ∀ p ∈ S,
      MDifferentiableAt IN 𝓘(ℝ, K) g p ∧ mfderiv IN 𝓘(ℝ, K) g p = 0 := by
    intro p hp
    have hψ_md : MDifferentiableAt I 𝓘(ℝ, (Fin k → ℝ) × K) (ψ : M → (Fin k → ℝ) × K) (f p) :=
      (hflat.2.1.contMDiffAt (ψ.open_source.mem_nhds (hf_src hp))).mdifferentiableAt (by simp)
    have h1 := hψ_md.hasMFDerivAt.comp p (hf_diff p hp).hasMFDerivAt
    have h2 := ((ContinuousLinearMap.snd ℝ (Fin k → ℝ) K).hasFDerivAt
      (x := ψ (f p))).hasMFDerivAt.comp p h1
    refine ⟨h2.mdifferentiableAt, h2.mfderiv.trans ?_⟩
    ext v
    exact (hflat.mem_iff_mfderiv_snd_eq_zero (hf_src hp) (mfderiv IN I f p v)).mp (hf_tan p hp v)
  exact const_of_mfderiv_eq_zero hS_open hS_conn
    (fun p hp => (hg_hasMF p hp).1) (fun p hp => (hg_hasMF p hp).2)

/-- **Local Slice Uniqueness (Smooth Manifold)** (connected in-chart single-slice part of Lee, Ch. 19, Proposition 19.16):
if a connected differentiable map `f : S → ψ.source` from a boundaryless `C^1` manifold `N`
tangent to `D` passes through `f p₀` inside a flat chart `ψ` with product target `Ω ×ˢ W`, then
`f '' S` is contained in the single coordinate slice `t ↦ ψ.symm (t, (ψ (f p₀)).2)`. -/
theorem integral_manifold_subset_slice_manifold
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} {k : ℕ} {U : Set M}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {ψ : OpenPartialHomeomorph M ((Fin k → ℝ) × K)}
    (hflat : IsFlatChartOnManifold I D k U ψ) {Ω : Set (Fin k → ℝ)} {W : Set K}
    (htgt : ψ.target = Ω ×ˢ W)
    {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
    {S : Set N} (hS_open : IsOpen S) (hS_conn : IsPreconnected S)
    {f : N → M} (hf_diff : ∀ p ∈ S, MDifferentiableAt IN I f p)
    (hf_src : Set.MapsTo f S ψ.source)
    (hf_tan : ∀ p ∈ S, ∀ v : TangentSpace IN p, mfderiv IN I f p v ∈ D (f p))
    {p₀ : N} (hp₀ : p₀ ∈ S) :
    f '' S ⊆ (fun t => ψ.symm (t, (ψ (f p₀)).2)) '' Ω := by
  rintro _ ⟨p, hp, rfl⟩
  have hconst := flatChart_snd_const_of_tangent_map_manifold hflat hS_open hS_conn
    hf_diff hf_src hf_tan p hp p₀ hp₀
  have hqt : ψ (f p) ∈ Ω ×ˢ W := by rw [← htgt]; exact ψ.map_source (hf_src hp)
  refine ⟨(ψ (f p)).1, hqt.1, ?_⟩
  dsimp only
  rw [← hconst, Prod.mk.eta, ψ.left_inv (hf_src hp)]

end ManifoldSliceUniqueness

end TruthMines.Core.Geometry.Frobenius
