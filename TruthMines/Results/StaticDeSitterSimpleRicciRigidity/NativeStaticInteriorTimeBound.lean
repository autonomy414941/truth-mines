/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticInteriorFlow
public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticSturmTimeBound
public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticUnitLineLapseRate

/-! # Finite conformal interior time for the genuine eigenline flow

The native oriented double cover represents the signed local unit
line. Its lifted lapse rate is smooth by genuine sheets, and has the
correct conformal-time derivative. Applying positive Sturm comparison
to each finite interval of the actual maximal interior flow gives a
uniform bound on its admitted time-domain diameter, without assuming
complete flow or existence of a boundary endpoint.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldFlow

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
variable (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
local notation "C" => StaticEigenlineCover S hgap
local notation "A" => StaticInterior C
local notation "P" => proj S hgap
local notation "r" => staticWeylScale S hgap

/-- The actual signed original lapse rate on the oriented cover. -/
def coverUnitLineLapseRate (z : C) : ℝ := mvfderiv I3 S.V (P z) (vec S hgap z)

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem coverUnitLineLapseRate_smooth :
    ContMDiff I3 𝓘(ℝ,ℝ) ∞ (coverUnitLineLapseRate S hgap) := by
  intro z
  obtain ⟨U,nu,e,hU,hze,_,hnu,_,_,hm,hvec⟩ := exists_local_smooth_sheet S hgap z
  have hs := (staticUnitLineLapseRate_smoothOn S hU nu hnu (P z) (hm hze)).contMDiffAt
    (hU.mem_nhds (hm hze))
  apply (hs.comp z (proj_smooth S hgap z)).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hze] with w hw
  change mvfderiv I3 S.V (P w) (vec S hgap w) = mvfderiv I3 S.V (P w) (nu (P w))
  rw [hvec w hw]

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Exact original lapse derivative in conformal time. -/
theorem coverOriginalLapse_rate (z : C) :
    mvfderiv I3 (S.V ∘ P) z (conformalLine S hgap z) =
      coverUnitLineLapseRate S hgap z/r (P z) := by
  rw [mvfderiv_comp_apply z ((S.V_smooth (P z)).mdifferentiableAt (by simp))
    ((proj_smooth S hgap z).mdifferentiableAt (by simp)),conformalLine_push,map_smul]
  change (r (P z))⁻¹*coverUnitLineLapseRate S hgap z=_
  rw [div_eq_mul_inv,mul_comm]

/-- The lifted original lapse rate has the required signed derivative,
with the genuinely nonnegative tilt term left in the inequality. -/
theorem coverUnitLineLapseRate_derivative_le (z : C) (hz : z∈I3.interior C) :
    mvfderiv I3 (coverUnitLineLapseRate S hgap) z (conformalLine S hgap z) ≤
      -(S.Λ/3)*S.V (P z)/r (P z) := by
  obtain ⟨U,nu,e,hU,hze,_,hnu,hn,he,hm,hvec⟩ := exists_local_smooth_sheet S hgap z
  have hEq : coverUnitLineLapseRate S hgap =ᶠ[𝓝 z] staticUnitLineLapseRate S nu ∘ P := by
    filter_upwards [e.open_source.mem_nhds hze] with w hw
    change mvfderiv I3 S.V (P w) (vec S hgap w) = mvfderiv I3 S.V (P w) (nu (P w))
    rw [hvec w hw]
  have hs := (staticUnitLineLapseRate_smoothOn S hU nu hnu (P z) (hm hze)).contMDiffAt
    (hU.mem_nhds (hm hze))
  rw [show mvfderiv I3 (coverUnitLineLapseRate S hgap) z =
      mvfderiv I3 (staticUnitLineLapseRate S nu ∘ P) z from hEq.mfderiv_eq,
    mvfderiv_comp_apply z (hs.mdifferentiableAt (by simp))
      ((proj_smooth S hgap z).mdifferentiableAt (by simp)),conformalLine_push,hvec z hze,map_smul]
  rw [staticUnitLineLapseRate_derivative S hgap hU nu hnu
    (fun q hq=>⟨hn q hq,he q hq⟩) (hm hze)]
  have hp : P z∈I3.interior M := by rw [cover_interior_eq] at hz; exact hz
  have hV := S.V_pos_interior _ hp
  have hr := staticWeylScale_pos S hgap (P z)
  have ht := staticTilt_nonneg S hgap nu (P z)
  change (r (P z))⁻¹*(-S.V (P z)*(r (P z)^3+S.Λ/3+staticTilt S hgap nu (P z))) ≤_
  have hC : 0≤r (P z)^3+staticTilt S hgap nu (P z) := add_nonneg (pow_nonneg hr.le _) ht
  have hM := mul_nonneg (mul_nonneg (inv_nonneg.mpr hr.le) hV.le) hC
  simp only [div_eq_mul_inv]
  nlinarith only [hM]

/-- Actual positive lapse and derivative hypotheses of Sturm comparison
on every admitted interval of the native maximal interior flow. -/
theorem interiorFlow_sturm_data (p : A) (t : ℝ) (ht : t∈timeDomain S hgap p) :
    let γ := coverTrajectory S hgap p
    let u := S.V ∘ P ∘ γ
    let v := coverUnitLineLapseRate S hgap ∘ γ
    let ρ := r ∘ P ∘ γ
    0<u t ∧ 0<ρ t ∧ HasDerivAt u (v t/ρ t) t ∧
      HasDerivAt v (deriv v t) t ∧ deriv v t≤ -(S.Λ/3)*u t/ρ t := by
  let γ := coverTrajectory S hgap p
  let u := S.V ∘ P ∘ γ
  let v := coverUnitLineLapseRate S hgap ∘ γ
  let ρ := r ∘ P ∘ γ
  have hJ : IsOpen (timeDomain S hgap p) :=
    (interiorFlow S hgap).open_domain.preimage (continuous_id.prodMk continuous_const)
  have hγ := (coverTrajectory_smooth S hgap p t ht).contMDiffAt (hJ.mem_nhds ht)
  have hγd := hγ.mdifferentiableAt (by simp)
  have hγv := coverTrajectory_integral S hgap p t ht
  have hγi : γ t∈I3.interior C := StaticInterior.val_mem _
  have hpi : P (γ t)∈I3.interior M := by rw [cover_interior_eq] at hγi; exact hγi
  have hu : DifferentiableAt ℝ u t :=
    (((S.V_smooth.comp (proj_smooth S hgap)) (γ t)).comp t hγ).contDiffAt.differentiableAt (by simp)
  have hv : DifferentiableAt ℝ v t :=
    (((coverUnitLineLapseRate_smooth S hgap) (γ t)).comp t hγ).contDiffAt.differentiableAt (by simp)
  have hu' : deriv u t=v t/ρ t := by
    have hdu : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) u t (1:ℝ) : ℝ)=deriv u t := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ u t 1=deriv u t
      exact fderiv_apply_one_eq_deriv
    rw [← hdu]
    change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ((S.V ∘ P) ∘ γ) t (1:ℝ)=_
    rw [mfderiv_comp_apply t (((S.V_smooth.comp (proj_smooth S hgap)) (γ t)).mdifferentiableAt (by simp)) hγd,
      hγv]
    change mvfderiv I3 (S.V ∘ P) (γ t) (conformalLine S hgap (γ t))=_
    rw [coverOriginalLapse_rate]
    rfl
  have hv' : deriv v t≤ -(S.Λ/3)*u t/ρ t := by
    have hdv : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) v t (1:ℝ) : ℝ)=deriv v t := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ v t 1=deriv v t
      exact fderiv_apply_one_eq_deriv
    have hE : deriv v t=mvfderiv I3 (coverUnitLineLapseRate S hgap) (γ t) (conformalLine S hgap (γ t)) := by
      rw [← hdv]
      change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (coverUnitLineLapseRate S hgap ∘ γ) t (1:ℝ)=_
      rw [mfderiv_comp_apply t ((coverUnitLineLapseRate_smooth S hgap (γ t)).mdifferentiableAt (by simp)) hγd,hγv]
      rfl
    rw [hE]
    exact coverUnitLineLapseRate_derivative_le S hgap (γ t) hγi
  exact ⟨S.V_pos_interior _ hpi,staticWeylScale_pos S hgap _,hu' ▸ hu.hasDerivAt,hv.hasDerivAt,hv'⟩

/-- A single positive bound works for the actual finite time-domain
diameter from every interior starting point, in both time directions. -/
theorem interiorFlow_timeDomain_diameter :
    ∃ R : ℝ, 0<R ∧ (∀ q : M,r q≤R) ∧
      ∀ (p : A) (s t : ℝ), s∈timeDomain S hgap p → t∈timeDomain S hgap p →
        |t-s|<Real.pi*R/min (S.Λ/3) 1 := by
  have hK := isCompact_univ.image (staticWeylScale_smooth S hgap).continuous
  have hbd : BddAbove (range r) := by simpa only [image_univ] using hK.bddAbove
  obtain ⟨R₀,hR₀⟩ := hbd
  let R := max R₀ 1
  have hR : 0<R := zero_lt_one.trans_le (le_max_right _ _)
  have hbound (q : M) : r q≤R := (hR₀ (mem_range_self q)).trans (le_max_left _ _)
  refine ⟨R,hR,hbound,?_⟩
  have hshort (p : A) (a b : ℝ) (ha : a∈timeDomain S hgap p) (hb : b∈timeDomain S hgap p)
      (hab : a≤b) : b-a<Real.pi*R/min (S.Λ/3) 1 := by
    let γ := coverTrajectory S hgap p
    let u := S.V ∘ P ∘ γ
    let v := coverUnitLineLapseRate S hgap ∘ γ
    let ρ := r ∘ P ∘ γ
    apply positive_sturm_conformal_time_bound hab (by linarith [S.hΛ]) hR u v ρ (deriv v)
    intro t ht
    have ht' : t∈timeDomain S hgap p := (interiorFlow S hgap).interval p |>.out ha hb ht
    obtain ⟨hu,hr,hu',hv',hB⟩ := interiorFlow_sturm_data S hgap p t ht'
    exact ⟨hu,hr,hbound _,hu',hv',hB⟩
  intro p s t hs ht
  rcases le_total s t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hshort p s t hs ht h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact hshort p t s ht hs h

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity.StaticEigenlineCover
