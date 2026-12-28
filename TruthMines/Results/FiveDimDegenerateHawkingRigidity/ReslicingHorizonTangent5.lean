/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingAdaptedVacuum5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    {C : AffineClockChart S g Ω₁ Ω₂} {T : ReslicingGeodesicTube C}

/-- Every genuine hypersurface tangent admits an ambient smooth path on
the whole compact horizon, even at the rotation axes. -/
lemma exists_horizon_tangent_path {x v : Vec5} (hx : x∈S.horizonSet5)
    (hv : radialCovector5 S x v=0) :
    ∃ γ : ℝ→Vec5, γ 0=x ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), γ t∈S.horizonSet5 := by
  let q := proj4 x
  let w := proj4 v
  let ℓ := fun t : ℝ => q+t • w
  let γ := fun t : ℝ => embed4_5 (x 0+t*v 0) (retractSection S (ℓ t))
  have hq : q∈S.crossSectionSet3 := hx
  have hℓ0 : ℓ 0=q := by simp [ℓ]
  have hℓ : HasDerivAt ℓ w 0 := by
    have h := (hasDerivAt_id (0:ℝ)).smul_const w
    rw [one_smul] at h
    exact h.const_add q
  have hR : DifferentiableAt ℝ (retractSection S) (ℓ 0) := by
    rw [hℓ0]
    exact ((retractSection_smooth S).contDiffAt (S.isOpen_shell.mem_nhds hq.1)).differentiableAt (by simp)
  have hh := hR.hasFDerivAt.comp_hasDerivAt 0 hℓ
  rw [hℓ0,retractSection_initial_deriv S hq] at hh
  have hw : tangentProj4CLM S q w=w := tangentProj4CLM_fixed S (by
    rw [radialCovector5_eval hx.1] at hv
    exact hv)
  rw [hw] at hh
  refine ⟨γ,?_,?_,?_⟩
  · unfold γ
    rw [hℓ0,retractSection_eq_self S hq,zero_mul,add_zero,embed4_5_proj4]
  · apply hasDerivAt_vec5_of_coords
    intro i
    fin_cases i
    · change HasDerivAt (fun t : ℝ => x 0+t*v 0) (v 0) 0
      simpa only [id_eq,one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const (v 0)).const_add (x 0)
    all_goals
      first
      | exact (proj4CLM 0).hasFDerivAt.comp_hasDerivAt 0 hh
      | exact (proj4CLM 1).hasFDerivAt.comp_hasDerivAt 0 hh
      | exact (proj4CLM 2).hasFDerivAt.comp_hasDerivAt 0 hh
      | exact (proj4CLM 3).hasFDerivAt.comp_hasDerivAt 0 hh
  · have hmem : ∀ᶠ t in 𝓝 (0:ℝ), ℓ t∈S.U_shell :=
      hℓ.continuousAt.preimage_mem_nhds (by rw [hℓ0]; exact S.isOpen_shell.mem_nhds hq.1)
    filter_upwards [hmem] with t ht
    change proj4 (γ t)∈S.crossSectionSet3
    unfold γ
    rw [proj4_embed4_5]
    exact retractSection_mem S ht

namespace ReslicingOrbitChart

variable (B : ReslicingOrbitChart T)

lemma forward_tangent_deriv (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x v : Vec5} (hx : x∈S.horizonSet5) (hv : radialCovector5 S x v=0) :
    let y := B.forward x
    let w := fderiv ℝ B.forward x v
    proj4 w=proj4 v ∧ radialCovector5 S y w=0 ∧ clockCovector5 C.w Ω₁ Ω₂ y w=v 0 := by
  obtain ⟨γ,hγ0,hγ,hH⟩ := exists_horizon_tangent_path hx hv
  let y := B.forward x
  let w := fderiv ℝ B.forward x v
  have hd : DifferentiableAt ℝ B.forward (γ 0) := by
    rw [hγ0]
    exact ((B.forward_smooth D).contDiffAt (B.source_open.mem_nhds (B.horizon_subset_source hx))).differentiableAt (by simp)
  have hh := hd.hasFDerivAt.comp_hasDerivAt 0 hγ
  rw [hγ0] at hh
  have hp := spatialProj45CLM.hasFDerivAt.comp_hasDerivAt 0 hh
  have hJ := spatialProj45CLM.hasFDerivAt.comp_hasDerivAt 0 hγ
  have he : (fun t => spatialProj45CLM (B.forward (γ t)))=ᶠ[𝓝 (0:ℝ)]
      fun t => spatialProj45CLM (γ t) := by
    filter_upwards [hH] with t ht
    rw [spatialProj45CLM_apply,spatialProj45CLM_apply,B.forward_horizon_proj ht]
  have hproj : proj4 w=proj4 v := by
    rw [←spatialProj45CLM_apply,←spatialProj45CLM_apply]
    exact (hp.congr_of_eventuallyEq he.symm).unique hJ
  have hrad : radialCovector5 S y w=0 := by
    rw [radialCovector5_eval (B.forward_horizon hx).1,B.forward_horizon_proj hx,hproj,
      ←radialCovector5_eval hx.1]
    exact hv
  have hy : y∈clockDomain5 S := section_subset_smallerNativeShell S (B.forward_horizon hx)
  have hc : DifferentiableAt ℝ (clock5 C.w Ω₁ Ω₂) (B.forward (γ 0)) := by
    rw [hγ0]
    exact ((clock5_smooth C.w_smooth Ω₁ Ω₂).contDiffAt ((clockDomain5_open S).mem_nhds hy)).differentiableAt (by simp)
  have hclock := hc.hasFDerivAt.comp_hasDerivAt 0 hh
  rw [hγ0] at hclock
  have he' : (fun t => clock5 C.w Ω₁ Ω₂ (B.forward (γ t)))=ᶠ[𝓝 (0:ℝ)] fun t => γ t 0 := by
    filter_upwards [hH] with t ht
    exact B.forward_horizon_clock ht
  exact ⟨hproj,hrad,(hclock.congr_of_eventuallyEq he'.symm).unique
    ((proj5CLM 0).hasFDerivAt.comp_hasDerivAt (0:ℝ) hγ)⟩

lemma forward_tangent_metric (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x u v : Vec5} (hx : x∈S.horizonSet5) (hu : radialCovector5 S x u=0)
    (hv : radialCovector5 S x v=0) :
    bilinForm5 (B.adaptedMetric x) u v=bilinForm5 (g (B.forward x))
      (embed4_5 0 (proj4 u)) (embed4_5 0 (proj4 v)) := by
  -- The clock change adds only multiples of the null normal to the tangent vectors.
  let y := B.forward x
  let p := fderiv ℝ B.forward x u
  let q := fderiv ℝ B.forward x v
  have hu' := B.forward_tangent_deriv D hx hu
  have hv' := B.forward_tangent_deriv D hx hv
  have hs := (D.vacuum.lorentzian y (B.forward_horizon hx).1).isSymm
  have hnull (a : Vec5) (ha : radialCovector5 S y a=0) : bilinForm5 (g y) (horizonNullGen5 y) a=0 := by
    rw [horizon_null_covector D (B.forward_horizon hx),ha]
  have hpd : p=p 0 • horizonNullGen5 y+embed4_5 0 (proj4 u) := by
    rw [←hu'.1]
    rw [←embed4_5_proj4 p]
    ext i; fin_cases i <;> simp [embed4_5,horizonNullGen5,basisVec5,mkVec5,EuclideanSpace.single] <;> rfl
  have hqd : q=q 0 • horizonNullGen5 y+embed4_5 0 (proj4 v) := by
    rw [←hv'.1]
    rw [←embed4_5_proj4 q]
    ext i; fin_cases i <;> simp [embed4_5,horizonNullGen5,basisVec5,mkVec5,EuclideanSpace.single] <;> rfl
  have hd := ((B.forward_smooth D).contDiffAt (B.source_open.mem_nhds (B.horizon_subset_source hx))).differentiableAt (by simp)
  unfold adaptedMetric
  rw [bilinForm5_pullback hd]
  change bilinForm5 (g y) p q=_
  conv_lhs => rw [hpd,bilinForm5_add_left,bilinForm5_smul_left,hnull q hv'.2.1,mul_zero,zero_add,
    bilinForm5_symm hs _,hqd,bilinForm5_add_left,bilinForm5_smul_left]
  have hn : bilinForm5 (g y) (horizonNullGen5 y) (embed4_5 0 (proj4 u))=0 := by
    apply hnull
    rw [radialCovector5_eval (B.forward_horizon hx).1,proj4_embed4_5,B.forward_horizon_proj hx,
      ←radialCovector5_eval hx.1]
    exact hu
  rw [hn,mul_zero,zero_add,bilinForm5_symm hs]

end ReslicingOrbitChart
end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
