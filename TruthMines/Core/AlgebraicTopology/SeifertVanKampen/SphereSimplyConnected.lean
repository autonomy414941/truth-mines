/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TruthMines.Core.AlgebraicTopology.SeifertVanKampen.Pushout

/-!
# Simple Connectedness of Spheres and Punctured Euclidean Spaces

This module applies the Seifert–van Kampen theorem (`simplyConnectedSpace_of_open_cover`) together
with Mathlib's stereographic projection (`stereographic`) to establish two classical landmark
applications missing from Mathlib (Hatcher, *Algebraic Topology*, §1.1, Prop. 1.14; Munkres,
*Topology*, §59, Thm. 59.3 and §70):

* `simplyConnectedSpace_sphere`: for any finite-dimensional real inner product space `E` with
  `3 ≤ Module.finrank ℝ E`, center `c : E`, and radius `0 < r`, the sphere `Metric.sphere c r`
  is simply connected (`SimplyConnectedSpace (Metric.sphere c r)`).
* `simplyConnectedSpace_unitSphere_euclidean`: specialization to the standard unit sphere
  `S^{n + 2} = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1`.
* `simplyConnectedSpace_compl_singleton`: for `3 ≤ Module.finrank ℝ E` and any `x₀ : E`, the
  punctured space `({x₀}ᶜ : Set E)` is simply connected (via radial deformation retraction onto
  `Metric.sphere x₀ 1`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.AlgebraicTopology.SeifertVanKampen

open Set Metric
open scoped unitInterval RealInnerProductSpace ContinuousMap

section SphereApplications

/-- Centering and rescaling homeomorphism `Metric.sphere c r ≃ₜ Metric.sphere (0 : E) 1` for
`0 < r` in any real normed space `E`. -/
noncomputable def homeomorphUnitSphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) {r : ℝ} (hr : 0 < r) :
    Metric.sphere c r ≃ₜ Metric.sphere (0 : E) 1 where
  toFun x := ⟨r⁻¹ • (x.1 - c), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have hx : ‖x.1 - c‖ = r := by simpa [dist_eq_norm] using mem_sphere.mp x.2
    rw [hx, inv_mul_cancel₀ hr.ne']⟩
  invFun y := ⟨c + r • y.1, by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have hy : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
    rw [hy, mul_one]⟩
  left_inv x := by
    apply Subtype.ext
    simp [smul_smul, mul_inv_cancel₀ hr.ne']
  right_inv y := by
    apply Subtype.ext
    simp [smul_smul, inv_mul_cancel₀ hr.ne']
  continuous_toFun :=
    (continuous_const.smul (continuous_subtype_val.sub continuous_const)).subtype_mk _
  continuous_invFun :=
    (continuous_const.add (continuous_const.smul continuous_subtype_val)).subtype_mk _

/-- **Simple connectedness of the unit sphere** (Hatcher, *Algebraic Topology*, §1.1, Prop. 1.14;
Munkres, *Topology*, §59, Thm. 59.3): in any finite-dimensional real inner product space `E` with
`3 ≤ Module.finrank ℝ E`, the unit sphere `Metric.sphere (0 : E) 1` is simply connected. -/
theorem simplyConnectedSpace_unitSphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : 3 ≤ Module.finrank ℝ E) :
    SimplyConnectedSpace (Metric.sphere (0 : E) 1) := by
  have hpos : 0 < Module.finrank ℝ E := lt_of_lt_of_le (by norm_num) hdim
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  let v : E := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hv_ne0 : v ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hv; exact zero_ne_one hv
  have hv_neg : ‖-v‖ = 1 := by simpa using hv
  let north : Metric.sphere (0 : E) 1 := ⟨v, by simp [hv]⟩
  let south : Metric.sphere (0 : E) 1 := -north
  have hns : north ≠ south := by
    intro h
    have hval : v = -v := congrArg Subtype.val h
    have : (2 : ℝ) • v = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hval
    exact hv_ne0 ((smul_eq_zero.mp this).resolve_left (by norm_num))
  let U : Set (Metric.sphere (0 : E) 1) := {north}ᶜ
  let V : Set (Metric.sphere (0 : E) 1) := {south}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton
  have hV : IsOpen V := isOpen_compl_singleton
  have hUV : U ∪ V = Set.univ := by
    ext x
    simp only [U, V, mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
    by_cases hx : x = north
    · right; rw [hx]; exact hns
    · left; exact hx
  -- `U` is homeomorphic to `(ℝ ∙ v)ᗮ` via stereographic projection, hence contractible and simply connected.
  have hU_sc : SimplyConnectedSpace U := by
    let eU : U ≃ₜ (ℝ ∙ v)ᗮ :=
      (stereographic hv).toHomeomorphSourceTarget.trans (Homeomorph.Set.univ ((ℝ ∙ v)ᗮ))
    have : SimplyConnectedSpace (ℝ ∙ v)ᗮ := SimplyConnectedSpace.ofContractible _
    exact eU.toHomotopyEquiv.simplyConnectedSpace
  -- `V` is homeomorphic to `(ℝ ∙ (-v))ᗮ` via stereographic projection from `-v`, hence simply connected.
  have hV_sc : SimplyConnectedSpace V := by
    have hsrc : (stereographic hv_neg).source = V := by
      have hneg : (⟨-v, by simp [hv_neg]⟩ : Metric.sphere (0 : E) 1) = south :=
        Subtype.ext rfl
      simp [V, hneg]
    let eV : V ≃ₜ (ℝ ∙ (-v))ᗮ :=
      (Homeomorph.setCongr hsrc.symm).trans
        ((stereographic hv_neg).toHomeomorphSourceTarget.trans (Homeomorph.Set.univ ((ℝ ∙ (-v))ᗮ)))
    have : SimplyConnectedSpace (ℝ ∙ (-v))ᗮ := SimplyConnectedSpace.ofContractible _
    exact eV.toHomotopyEquiv.simplyConnectedSpace
  -- `U ∩ V` is the stereographic image of `(ℝ ∙ v)ᗮ \ {0}`, which is path-connected since `2 ≤ finrank (ℝ ∙ v)ᗮ`.
  have hrank : 1 < Module.rank ℝ (ℝ ∙ v)ᗮ := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    have hspan : Module.finrank ℝ (ℝ ∙ v) = 1 := finrank_span_singleton hv_ne0
    have hfin : 2 ≤ Module.finrank ℝ (ℝ ∙ v)ᗮ := by omega
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (by omega : 1 < Module.finrank ℝ (ℝ ∙ v)ᗮ)
  have hpc_compl : IsPathConnected ({(0 : (ℝ ∙ v)ᗮ)}ᶜ : Set (ℝ ∙ v)ᗮ) :=
    isPathConnected_compl_singleton_of_one_lt_rank hrank 0
  have himage : (stereographic hv).symm '' ({(0 : (ℝ ∙ v)ᗮ)}ᶜ : Set (ℝ ∙ v)ᗮ) = U ∩ V := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, ?_⟩
      · exact (stereographic hv).map_target (mem_univ y)
      · intro hxs
        have hy0 : y = 0 := by
          have h1 := (stereographic hv).right_inv (mem_univ y)
          rw [hxs] at h1
          have h2 : stereographic hv south = 0 := stereographic_apply_neg north
          exact h1.symm.trans h2
        exact hy hy0
    · rintro ⟨hxU, hxV⟩
      refine ⟨stereographic hv x, ?_, (stereographic hv).left_inv hxU⟩
      intro h0
      apply hxV
      have hsouthU : south ∈ (stereographic hv).source := by
        simp [south, north, hns.symm]
      have h1 : (stereographic hv).symm (stereographic hv x) = x :=
        (stereographic hv).left_inv hxU
      have h2 : (stereographic hv).symm (stereographic hv south) = south :=
        (stereographic hv).left_inv hsouthU
      have h3 : stereographic hv south = 0 := stereographic_apply_neg north
      rw [h0] at h1
      rw [h3] at h2
      exact h1.symm.trans h2
  have hconn : IsPathConnected (U ∩ V) := by
    rw [← himage]
    exact hpc_compl.image (isOpenEmbedding_stereographic_symm hv).continuous
  exact simplyConnectedSpace_of_open_cover hU hV hUV hconn

/-- **Simple connectedness of any sphere `Metric.sphere c r` (`r > 0`)** in a finite-dimensional
real inner product space `E` with `3 ≤ Module.finrank ℝ E`. -/
theorem simplyConnectedSpace_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : 3 ≤ Module.finrank ℝ E) (c : E) {r : ℝ} (hr : 0 < r) :
    SimplyConnectedSpace (Metric.sphere c r) :=
  have : SimplyConnectedSpace (Metric.sphere (0 : E) 1) := simplyConnectedSpace_unitSphere hdim
  (homeomorphUnitSphere c hr).toHomotopyEquiv.simplyConnectedSpace

/-- Specialization to the standard unit sphere `S^{n + 2} ⊆ ℝ^{n + 3}`. -/
theorem simplyConnectedSpace_unitSphere_euclidean (n : ℕ) :
    SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) :=
  simplyConnectedSpace_unitSphere (by simp)

/-- Radial homotopy equivalence between the punctured space `({x₀}ᶜ : Set E)` and the unit sphere
`Metric.sphere x₀ 1` centered at `x₀`. -/
noncomputable def homotopyEquivComplSingletonSphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x₀ : E) :
    ({x₀}ᶜ : Set E) ≃ₕ Metric.sphere x₀ 1 :=
  let f : C(({x₀}ᶜ : Set E), Metric.sphere x₀ 1) :=
    ⟨fun x => ⟨x₀ + ‖x.1 - x₀‖⁻¹ • (x.1 - x₀), by
      have hne : x.1 - x₀ ≠ 0 := sub_ne_zero.mpr x.2
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩,
      by
        refine (continuous_const.add ?_).subtype_mk _
        have hsub : Continuous (fun x : ({x₀}ᶜ : Set E) => x.1 - x₀) :=
          continuous_subtype_val.sub continuous_const
        have hne : ∀ x : ({x₀}ᶜ : Set E), ‖x.1 - x₀‖ ≠ 0 := fun x =>
          norm_ne_zero_iff.mpr (sub_ne_zero.mpr x.2)
        exact ((hsub.norm.inv₀ hne).smul hsub)⟩
  let g : C(Metric.sphere x₀ 1, ({x₀}ᶜ : Set E)) :=
    ⟨fun y => ⟨y.1, by
      intro h
      have hy : dist y.1 x₀ = 1 := mem_sphere.mp y.2
      rw [h, dist_self] at hy
      exact zero_ne_one hy⟩,
      continuous_subtype_val.subtype_mk _⟩
  { toFun := f
    invFun := g
    left_inv := by
      refine ⟨{
        toFun := fun p => ⟨x₀ + (((1 - (p.1 : ℝ)) * ‖p.2.1 - x₀‖⁻¹ + (p.1 : ℝ)) • (p.2.1 - x₀)), by
          have hne : p.2.1 - x₀ ≠ 0 := sub_ne_zero.mpr p.2.2
          have hpos : 0 < (1 - (p.1 : ℝ)) * ‖p.2.1 - x₀‖⁻¹ + (p.1 : ℝ) := by
            have hnorm : 0 < ‖p.2.1 - x₀‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hne)
            by_cases ht : (p.1 : ℝ) = 0
            · rw [ht]; linarith
            · have htpos : 0 < (p.1 : ℝ) := lt_of_le_of_ne (unitInterval.nonneg p.1) (Ne.symm ht)
              have h1 : 0 ≤ (1 - (p.1 : ℝ)) * ‖p.2.1 - x₀‖⁻¹ :=
                mul_nonneg (unitInterval.one_sub_nonneg p.1) hnorm.le
              linarith
          intro heq
          have hsmul : ((1 - (p.1 : ℝ)) * ‖p.2.1 - x₀‖⁻¹ + (p.1 : ℝ)) • (p.2.1 - x₀) = 0 := by
            simpa using congrArg (fun z => z - x₀) heq
          exact hne ((smul_eq_zero.mp hsmul).resolve_left hpos.ne')⟩
        continuous_toFun := by
          refine (continuous_const.add ?_).subtype_mk _
          have ht : Continuous (fun p : I × ({x₀}ᶜ : Set E) => (p.1 : ℝ)) :=
            continuous_subtype_val.comp continuous_fst
          have hsub : Continuous (fun p : I × ({x₀}ᶜ : Set E) => p.2.1 - x₀) :=
            (continuous_subtype_val.comp continuous_snd).sub continuous_const
          have hne : ∀ p : I × ({x₀}ᶜ : Set E), ‖p.2.1 - x₀‖ ≠ 0 := fun p =>
            norm_ne_zero_iff.mpr (sub_ne_zero.mpr p.2.2)
          exact (((continuous_const.sub ht).mul (hsub.norm.inv₀ hne)).add ht).smul hsub
        map_zero_left := fun x => by
          apply Subtype.ext
          simp [f, g]
        map_one_left := fun x => by
          apply Subtype.ext
          simp
      }⟩
    right_inv := by
      have heq : f.comp g = ContinuousMap.id (Metric.sphere x₀ 1) := by
        ext y
        have hy : ‖y.1 - x₀‖ = 1 := by simpa [dist_eq_norm] using mem_sphere.mp y.2
        simp [f, g, hy]
      rw [heq] }

/-- **Simple connectedness of punctured space `E \ {x₀}`** for any finite-dimensional real inner
product space `E` with `3 ≤ Module.finrank ℝ E` and any `x₀ : E`. -/
theorem simplyConnectedSpace_compl_singleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E) (x₀ : E) :
    SimplyConnectedSpace ({x₀}ᶜ : Set E) :=
  have : SimplyConnectedSpace (Metric.sphere x₀ 1) :=
    simplyConnectedSpace_sphere hdim x₀ zero_lt_one
  (homotopyEquivComplSingletonSphere x₀).simplyConnectedSpace

end SphereApplications

end TruthMines.Core.AlgebraicTopology.SeifertVanKampen
