/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingAdaptedVacuum5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing
namespace ReslicingOrbitChart

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    {C : AffineClockChart S g Ω₁ Ω₂} {T : ReslicingGeodesicTube C}
    (B : ReslicingOrbitChart T)

def radialPath (S : CompactT2HorizonShell3) (q : Vec4) (r : ℝ) : Vec5 :=
  embed4_5 0 (radialRay S r q)

def radialVelocity (S : CompactT2HorizonShell3) (q : Vec4) : Vec5 := embed4_5 0 (S.gradR4 q)

lemma radialPath_deriv (q : Vec4) (r : ℝ) :
    HasDerivAt (radialPath S q) (radialVelocity S q) r := by
  refine hasDerivAt_vec5_of_coords fun i => ?_
  fin_cases i
  · exact hasDerivAt_const _ _
  · change HasDerivAt (fun s : ℝ => q 0+s*S.gradR4 q 0) (S.gradR4 q 0) r
    simpa only [id_eq,one_mul] using ((hasDerivAt_id r).mul_const (S.gradR4 q 0)).const_add (q 0)
  · change HasDerivAt (fun s : ℝ => q 1+s*S.gradR4 q 1) (S.gradR4 q 1) r
    simpa only [id_eq,one_mul] using ((hasDerivAt_id r).mul_const (S.gradR4 q 1)).const_add (q 1)
  · change HasDerivAt (fun s : ℝ => q 2+s*S.gradR4 q 2) (S.gradR4 q 2) r
    simpa only [id_eq,one_mul] using ((hasDerivAt_id r).mul_const (S.gradR4 q 2)).const_add (q 2)
  · change HasDerivAt (fun s : ℝ => q 3+s*S.gradR4 q 3) (S.gradR4 q 3) r
    simpa only [id_eq,one_mul] using ((hasDerivAt_id r).mul_const (S.gradR4 q 3)).const_add (q 3)

lemma radialPath_source {q : Vec4} (hq : q∈S.crossSectionSet3) {r : ℝ}
    (hr : r∈Ioo (-B.ε) B.ε) : radialPath S q r∈B.source := by
  have hr0 : r∈Ioo (-S.r₀) S.r₀ :=
    ⟨by linarith [hr.1,B.ε_le,S.hr₀],by linarith [hr.2,B.ε_le,S.hr₀]⟩
  change proj4 (embed4_5 0 (radialRay S r q))∈B.spatialSource
  rw [proj4_embed4_5]
  exact ⟨radialRay_mem S hq hr0,by
    change |S.r_fn (radialRay S r q)| < B.ε
    have he : S.r_fn (radialRay S r q)=r := S.ray_r_fn q hq.1 hq.2 r hr0
    rw [he]
    exact abs_lt.mpr hr⟩

lemma radialPath_direction {q : Vec4} (hq : q∈S.crossSectionSet3) {r : ℝ}
    (hr : r∈Ioo (-B.ε) B.ε) : S.radialDir5 (radialPath S q r)=radialVelocity S q := by
  have hr0 : r∈Ioo (-S.r₀) S.r₀ :=
    ⟨by linarith [hr.1,B.ε_le,S.hr₀],by linarith [hr.2,B.ε_le,S.hr₀]⟩
  unfold radialPath radialVelocity CompactT2HorizonShell3.radialDir5
  rw [proj4_embed4_5]
  exact congr_arg (embed4_5 0) (S.gradR4_ray_eq hq.1 hq.2 hr0)

lemma radialPath_forward {q : Vec4} (hq : q∈S.crossSectionSet3) {r : ℝ}
    (hr : r∈Ioo (-B.ε) B.ε) : B.forward (radialPath S q r)=T.base (r,q) := by
  have hr0 : r∈Ioo (-S.r₀) S.r₀ :=
    ⟨by linarith [hr.1,B.ε_le,S.hr₀],by linarith [hr.2,B.ε_le,S.hr₀]⟩
  unfold forward stationaryQuotient5 radialPath
  rw [embed4_5_zero,proj4_embed4_5,neg_zero,zero_mul,zero_mul,rotT2_4_zero,stationaryFlow5_zero]
  unfold ReslicingGeodesicTube.tube0
  have he : S.r_fn (radialRay S r q)=r := S.ray_r_fn q hq.1 hq.2 r hr0
  rw [he,retractSection_radialRay S hq hr0]

lemma radialPath_forward_deriv (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) {r : ℝ} (hr : r∈Ioo (-B.ε) B.ε) :
    fderiv ℝ B.forward (radialPath S q r) (radialVelocity S q)=
      (T.φ r (initialNullPhase C q)).2 := by
  have hd := ((B.forward_smooth D).contDiffAt (B.source_open.mem_nhds (B.radialPath_source hq hr))).differentiableAt (by simp)
  have h := hd.hasFDerivAt.comp_hasDerivAt r (radialPath_deriv (S:=S) q r)
  have he : (B.forward ∘ radialPath S q)=ᶠ[𝓝 r] fun t => T.base (t,q) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    exact B.radialPath_forward hq ht
  have ht : r∈Ioo (-T.δ) T.δ := ⟨by linarith [hr.1,B.ε_time,T.δ_pos],by linarith [hr.2,B.ε_time,T.δ_pos]⟩
  exact (h.congr_of_eventuallyEq he.symm).unique (T.base_velocity (T.section_subset_frontDomain hq) ht)

lemma radialPath_forward_acceleration (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) {r : ℝ} (hr : r∈Ioo (-B.ε) B.ε) :
    HasDerivAt (fun t => fderiv ℝ B.forward (radialPath S q t) (radialVelocity S q))
      (-connectionVector5 g (B.forward (radialPath S q r))
        (fderiv ℝ B.forward (radialPath S q r) (radialVelocity S q))
        (fderiv ℝ B.forward (radialPath S q r) (radialVelocity S q))) r := by
  have ht : r∈Ioo (-T.δ) T.δ := ⟨by linarith [hr.1,B.ε_time,T.δ_pos],by linarith [hr.2,B.ε_time,T.δ_pos]⟩
  have h := T.base_acceleration (T.section_subset_frontDomain hq) ht
  have he : (fun t => fderiv ℝ B.forward (radialPath S q t) (radialVelocity S q))=ᶠ[𝓝 r]
      fun t => (T.φ t (initialNullPhase C q)).2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    exact B.radialPath_forward_deriv D hq ht
  rw [B.radialPath_forward hq hr,B.radialPath_forward_deriv D hq hr]
  exact h.congr_of_eventuallyEq he

lemma radialPath_null (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) {r : ℝ} (hr : r∈Ioo (-B.ε) B.ε) :
    quadForm5 (B.adaptedMetric (radialPath S q r)) (radialVelocity S q)=0 := by
  let E := fun t => quadForm5 (g (T.base (t,q))) (T.φ t (initialNullPhase C q)).2
  let J := Ioo (-T.δ) T.δ
  have hq' := T.section_subset_frontDomain hq
  have h0 : (0:ℝ)∈J := ⟨by linarith [T.δ_pos],T.δ_pos⟩
  have hd : ∀ t∈J, HasDerivAt E 0 t := fun t ht =>
    geodesicEnergy_hasDerivAt_zero D.vacuum (T.base_mem hq' ht) (T.base_velocity hq' ht) (T.base_acceleration hq' ht)
  have hconst : ∀ t∈J, E t=E 0 :=
    fun t ht => isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t ht).deriv) ht h0
  have hz : E 0=0 := by
    unfold E
    rw [T.base_zero hq',T.zero _ hq'.2]
    exact (nullTransverse5_properties D C.w_smooth C.w_radial C.w_drift (C.frontPoint_horizon hq)).1
  have hr' : r∈J := ⟨by linarith [hr.1,B.ε_time,T.δ_pos],by linarith [hr.2,B.ε_time,T.δ_pos]⟩
  have hs := ((B.forward_smooth D).contDiffAt (B.source_open.mem_nhds (B.radialPath_source hq hr))).differentiableAt (by simp)
  unfold quadForm5 adaptedMetric
  rw [bilinForm5_pullback hs,B.radialPath_forward hq hr,B.radialPath_forward_deriv D hq hr]
  exact (hconst r hr').trans hz

end ReslicingOrbitChart
end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
