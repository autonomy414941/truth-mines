/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingFullOrbitChart5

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

lemma quotient_horizon (_B : ReslicingOrbitChart T) {x : Vec5} (hx : x∈S.horizonSet5) :
    stationaryQuotient5 Ω₁ Ω₂ x∈S.crossSectionSet3 :=
  crossSection_rot S hx _ _

lemma stationaryFlow5_horizon (_B : ReslicingOrbitChart T) (s : ℝ) {x : Vec5} (hx : x∈S.horizonSet5) :
    stationaryFlow5 Ω₁ Ω₂ s x∈S.horizonSet5 := crossSection_rot S hx _ _

lemma forward_horizon_expr {x : Vec5} (hx : x∈S.horizonSet5) :
    B.forward x=stationaryFlow5 Ω₁ Ω₂ (x 0) (C.frontPoint (stationaryQuotient5 Ω₁ Ω₂ x)) := by
  unfold forward
  rw [T.tube0_initial (B.quotient_horizon hx)]

lemma forward_horizon {x : Vec5} (hx : x∈S.horizonSet5) : B.forward x∈S.horizonSet5 := by
  rw [B.forward_horizon_expr hx]
  exact B.stationaryFlow5_horizon _ (C.frontPoint_horizon (B.quotient_horizon hx))

lemma forward_horizon_clock {x : Vec5} (hx : x∈S.horizonSet5) :
    clock5 C.w Ω₁ Ω₂ (B.forward x)=x 0 := by
  rw [B.forward_horizon_expr hx,clock5_stationary,
    C.frontPoint_clock_zero (section_subset_smallerNativeShell S (B.quotient_horizon hx)),zero_add]

lemma forward_horizon_proj {x : Vec5} (hx : x∈S.horizonSet5) : proj4 (B.forward x)=proj4 x := by
  rw [B.forward_horizon_expr hx]
  simp only [stationaryFlow5,proj4_embed4_5,C.frontPoint_proj,stationaryQuotient5,←rotT2_4_add]
  rw [show x 0*Ω₁+-(x 0)*Ω₁=0 by ring,show x 0*Ω₂+-(x 0)*Ω₂=0 by ring,rotT2_4_zero]

lemma horizon_in_image {y : Vec5} (hy : y∈S.horizonSet5) :
    ∃ x∈S.horizonSet5, B.forward x=y := by
  let t := clock5 C.w Ω₁ Ω₂ y
  let x := embed4_5 t (proj4 y)
  have hx : x∈S.horizonSet5 := by simpa [x,CompactT2HorizonShell3.horizonSet5] using hy
  refine ⟨x,hx,?_⟩
  have hp := B.forward_horizon_proj hx
  have hclock := B.forward_horizon_clock hx
  have hy' : y∈clockDomain5 S := section_subset_smallerNativeShell S hy
  have h1 : affineClock C.w Ω₁ Ω₂ (B.forward x 0) (proj4 y)=t := by
    change affineClock C.w Ω₁ Ω₂ (B.forward x 0) (proj4 (B.forward x))=x 0 at hclock
    rw [hp,show proj4 x=proj4 y from proj4_embed4_5 _ _,show x 0=t from embed4_5_zero _ _] at hclock
    exact hclock
  have h2 : affineClock C.w Ω₁ Ω₂ (y 0) (proj4 y)=t := rfl
  have hu := (affineClock_orderIso C.w_smooth C.w_radial C.w_drift hy').1.injective (h1.trans h2.symm)
  have hsp : proj4 (B.forward x)=proj4 y := hp.trans (proj4_embed4_5 _ _)
  calc
    B.forward x=embed4_5 (B.forward x 0) (proj4 (B.forward x)) := (embed4_5_proj4 _).symm
    _ = y := by rw [hu,hsp,embed4_5_proj4]

lemma horizon_subset_target : S.horizonSet5⊆B.target := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := B.horizon_in_image hy
  exact B.forward_maps (B.horizon_subset_source hx)

lemma inverse_horizon {y : Vec5} (hy : y∈S.horizonSet5) : B.inverse y∈S.horizonSet5 := by
  obtain ⟨x,hx,rfl⟩ := B.horizon_in_image hy
  rw [B.full_left_inv (B.horizon_subset_source hx)]
  exact hx

/-- Along each preserved generator the genuine old time derivative scales
strictly positively by the reciprocal derivative of the affine clock. -/
lemma forward_generator_deriv (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec5} (hx : x∈S.horizonSet5) :
    fderiv ℝ B.forward x (horizonNullGen5 x)=
      (clockScale C.w Ω₁ Ω₂ (B.forward x))⁻¹ • horizonNullGen5 (B.forward x) := by
  let q := proj4 x
  let u := x 0
  let ℓ := fun t : ℝ => embed4_5 t q
  have hℓu : ℓ u=x := embed4_5_proj4 x
  have hℓH (t : ℝ) : ℓ t∈S.horizonSet5 := by simpa [ℓ,q,CompactT2HorizonShell3.horizonSet5] using hx
  have hℓ : HasDerivAt ℓ (horizonNullGen5 x) u := by
    have he : ℓ=fun t => embed4_5 0 q+t • basisVec5 0 := by
      funext t
      ext i; fin_cases i <;> simp [ℓ,embed4_5,mkVec5,basisVec5,EuclideanSpace.single]
    rw [he]
    have h := (hasDerivAt_id u).smul_const (basisVec5 0)
    rw [one_smul] at h
    exact h.const_add (embed4_5 0 q)
  have hd : DifferentiableAt ℝ B.forward (ℓ u) := by
    rw [hℓu]
    exact ((B.forward_smooth D).contDiffAt (B.source_open.mem_nhds (B.horizon_subset_source hx))).differentiableAt (by simp)
  have hpath := hd.hasFDerivAt.comp_hasDerivAt u hℓ
  rw [hℓu] at hpath
  let V := fderiv ℝ B.forward x (horizonNullGen5 x)
  have hpath' : HasDerivAt (fun t => B.forward (ℓ t)) V u := hpath
  have hproj := spatialProj45CLM.hasFDerivAt.comp_hasDerivAt u hpath'
  have he : (fun t => spatialProj45CLM (B.forward (ℓ t)))=fun _ => q := by
    funext t; rw [spatialProj45CLM_apply,B.forward_horizon_proj (hℓH t)]
    exact proj4_embed4_5 _ _
  change HasDerivAt (fun t => spatialProj45CLM (B.forward (ℓ t))) _ u at hproj
  rw [he] at hproj
  have hp : proj4 V=0 := by rw [←spatialProj45CLM_apply]; exact hproj.unique (hasDerivAt_const _ _)
  have hv : V=V 0 • horizonNullGen5 (B.forward x) := by
    rw [←embed4_5_proj4 V,hp]
    ext i; fin_cases i <;> simp [embed4_5,horizonNullGen5,basisVec5,mkVec5,EuclideanSpace.single]
  have hx' : B.forward x∈clockDomain5 S := section_subset_smallerNativeShell S (B.forward_horizon hx)
  have hc : DifferentiableAt ℝ (clock5 C.w Ω₁ Ω₂) (B.forward (ℓ u)) := by
    rw [hℓu]
    exact ((clock5_smooth C.w_smooth Ω₁ Ω₂).contDiffAt ((clockDomain5_open S).mem_nhds hx')).differentiableAt (by simp)
  have hclock := hc.hasFDerivAt.comp_hasDerivAt u hpath'
  rw [hℓu] at hclock
  have he' : (fun t => clock5 C.w Ω₁ Ω₂ (B.forward (ℓ t)))=id := funext fun t =>
    (B.forward_horizon_clock (hℓH t)).trans (embed4_5_zero _ _)
  change HasDerivAt (fun t => clock5 C.w Ω₁ Ω₂ (B.forward (ℓ t))) _ u at hclock
  rw [he'] at hclock
  have hval : clockCovector5 C.w Ω₁ Ω₂ (B.forward x) V=1 := hclock.unique (hasDerivAt_id u)
  rw [hv,map_smul,smul_eq_mul] at hval
  change V 0*clockScale C.w Ω₁ Ω₂ (B.forward x)=1 at hval
  have hV : V 0=(clockScale C.w Ω₁ Ω₂ (B.forward x))⁻¹ := (eq_inv_of_mul_eq_one_left hval)
  change V=_
  rw [hv,hV]

end ReslicingOrbitChart
end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
