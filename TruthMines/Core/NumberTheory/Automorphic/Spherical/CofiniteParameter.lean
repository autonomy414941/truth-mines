/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.AdelicParameter
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral

/-! # Almost-everywhere unramifiedness from strong continuity

Single-place integral elements tend uniformly to the identity as the place
escapes finite sets. Averaging the orbit of one nonzero vector over the
local hyperspecial subgroup then yields a nonzero fixed vector. -/

@[expose] public noncomputable section

set_option autoImplicit false
open Filter Topology MeasureTheory TopologicalSpace Set
open scoped RestrictedProduct
namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open TruthMines.Core.NumberTheory.Arith

variable {K E : Type*} [Field K] [NumberField K] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {n : ℕ}

theorem tendsto_hyperspecial_single (k : ∀ v : FinPlace K, Hyperspecial n v) :
    Tendsto (fun v => placeGLEmbed n (.fin v) (k v)) cofinite (𝓝 1) := by
  classical
  let e := adelicGLRestrictedProductEquiv n K
  let f : FinPlace K → RestrictedAdelicGL n K := fun v =>
    RestrictedProduct.mulSingleMonoidHom (G := PlaceGL n) (placeGLSubgroup n) (.fin v) (k v)
  have h : Tendsto f cofinite (𝓝 1) := by
    apply (RProd.tendsto_iff (fun w => by
      cases w with
      | inf u => rw [placeGLSubgroup_inf, Subgroup.coe_top]; exact isOpen_univ
      | fin u => simpa only [placeGLSubgroup_fin] using finitePlaceIntegralSubgroup_isOpen n u)).mpr
    refine ⟨fun w => ?_, Set.univ, univ_mem, ?_⟩
    · have he : ∀ᶠ v : FinPlace K in cofinite, w ≠ Place.fin v := by
        cases w with
        | inf u => exact .of_forall fun _ => by simp
        | fin u =>
          filter_upwards [(Set.finite_singleton u).compl_mem_cofinite] with v hv
          exact fun h => hv (Place.fin.inj h).symm
      apply tendsto_const_nhds.congr'
      filter_upwards [he] with v hv
      simp [f, RestrictedProduct.mulSingleMonoidHom_apply,
        RestrictedProduct.mulSingle_eq_of_ne (G := PlaceGL n) (placeGLSubgroup n) _ hv]
    · refine .of_forall fun v w _ => ?_
      by_cases hw : w = Place.fin v
      · subst w; simp [f, RestrictedProduct.mulSingleMonoidHom_apply]
      · simp [f, RestrictedProduct.mulSingleMonoidHom_apply,
          RestrictedProduct.mulSingle_eq_of_ne (G := PlaceGL n) (placeGLSubgroup n) _ hw]
  have he1 : e.symm.toHomeomorph 1 = 1 := e.symm.map_one
  have ht := (e.symm.continuous.tendsto 1).comp h
  rw [he1] at ht
  exact ht

omit [CompleteSpace E] in
/-- Eventually, every element of the whole hyperspecial group at the moving
place acts within the prescribed tolerance on a fixed vector. -/
theorem eventually_uniform_hyperspecial (ρ : AdelicGL n K →* (E →L[ℂ] E))
    (x : E) (hx : Continuous fun g => ρ g x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v : FinPlace K in cofinite, ∀ k : Hyperspecial n v,
      ‖ρ (placeGLEmbed n (.fin v) k) x - x‖ < ε := by
  classical
  let k (v : FinPlace K) : Hyperspecial n v :=
    if h : ∃ k : Hyperspecial n v, ¬ ‖ρ (placeGLEmbed n (.fin v) k) x - x‖ < ε
    then h.choose else 1
  have ht : Tendsto (fun v => ρ (placeGLEmbed n (.fin v) (k v)) x) cofinite (𝓝 x) := by
    simpa only [Function.comp_def, map_one, one_apply_eq_self] using
      (hx.tendsto 1).comp (tendsto_hyperspecial_single k)
  have he := ht (Metric.ball_mem_nhds x hε)
  filter_upwards [he] with v hv
  have hv' : ‖ρ (placeGLEmbed n (.fin v) (k v)) x - x‖ < ε := by
    simpa only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using hv
  by_contra! hn
  have hbad : ∃ u : Hyperspecial n v, ¬ ‖ρ (placeGLEmbed n (.fin v) u) x - x‖ < ε := by
    obtain ⟨u,hu⟩ := hn
    exact ⟨u, not_lt.mpr hu⟩
  exact hbad.choose_spec (by simpa only [k, dite_eq_left hbad] using hv')

/-- Strong continuity provides a nonzero fixed vector at almost every
finite place. No admissibility or global restricted tensor decomposition is needed. -/
theorem eventually_nontrivial_hyperspecial [Nontrivial E]
    (ρ : AdelicGL n K →* (E →L[ℂ] E))
    (hcont : ∀ x : E, Continuous fun g => ρ g x) :
    ∀ᶠ v : FinPlace K in cofinite,
      Nontrivial (hilbertFixed (ρ.comp (placeGLEmbed n (.fin v))) (Hyperspecial n v)) := by
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  filter_upwards [eventually_uniform_hyperspecial ρ x (hcont x) (half_pos hnorm)] with v hv
  let H := Hyperspecial n v
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp (finitePlaceIntegralSubgroup_isCompact n v)
  let _ : MeasurableSpace H := borel H
  let _ : BorelSpace H := ⟨rfl⟩
  let μ := Measure.haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ : PositiveCompacts H)
  let _ : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let j := placeGLEmbed n (.fin v)
  let f (k : H) : E := ρ (j k.val) x
  have hf : Continuous f := (hcont x).comp ((continuous_placeGLEmbed n (.fin v)).comp continuous_subtype_val)
  have hfi : Integrable f μ := by
    simpa only [integrableOn_univ] using (hf.continuousOn.integrableOn_compact (μ := μ) isCompact_univ)
  let y := ∫ k, f k ∂μ
  have hy (k : H) : ρ (j k.val) y = y := by
    rw [show ρ (j k.val) y = ∫ h, ρ (j k.val) (f h) ∂μ from
      ((ρ (j k.val)).integral_comp_comm hfi).symm]
    have he (h : H) : ρ (j k.val) (f h) = f (k*h) := by
      change ρ (j k.val) (ρ (j h.val) x) = ρ (j (k.val * h.val)) x
      rw [map_mul, map_mul]
      rfl
    simp only [he, integral_mul_left_eq_self, y]
  have hn : y ≠ 0 := by
    intro hzero
    have hb := norm_integral_le_of_norm_le_const (μ := μ) (f := fun k : H => f k - x)
      (.of_forall fun k => (hv k).le)
    have hi : (∫ k, f k - x ∂μ) = y - x := by
      rw [integral_sub hfi (integrable_const x), integral_const]
      simp [y]
    rw [hi,hzero,zero_sub,norm_neg] at hb
    have hs : ‖x‖ ≤ ‖x‖ / 2 := by simpa using hb
    linarith
  let w : hilbertFixed (ρ.comp j) H := ⟨y,hy⟩
  exact ⟨⟨w,0,fun h => hn (congrArg Subtype.val h)⟩⟩

/-- A strongly continuous irreducible unitary adelic representation, in every positive
rank, has a unique intrinsic unordered Satake parameter at almost every finite place.
Both unramifiedness and the eigenvalue condition for every actual spherical Hecke
operator are conclusions. -/
theorem eventually_existsUnique_adelicSatakeParameter [Nontrivial E]
    (ρ : AdelicGL (n+1) K →* (E →L[ℂ] E))
    (hcont : ∀ x : E, Continuous fun g => ρ g x)
    (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    (hρ : ∀ x : E, x ≠ 0 →
      (Submodule.span ℂ (Set.range fun g : AdelicGL (n+1) K => ρ g x)).topologicalClosure = ⊤) :
    ∀ᶠ v : FinPlace K in cofinite,
      Nontrivial (hilbertFixed (ρ.comp (placeGLEmbed (n+1) (.fin v))) (Hyperspecial (n+1) v)) ∧
      ∃! a : SatakeParameter (n+1), IsAdelicSatakeParameter ρ v a := by
  filter_upwards [eventually_nontrivial_hyperspecial ρ hcont] with v hv
  let _ := hv
  exact ⟨hv, existsUnique_adelicSatakeParameter ρ hu hρ v⟩

end TruthMines.Core.NumberTheory.Automorphic.Spherical
