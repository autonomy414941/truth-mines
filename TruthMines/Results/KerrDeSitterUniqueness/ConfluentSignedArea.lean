/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentSignedRootCurve
import Mathlib.Tactic

/-! # Actual quartic and oriented horizon area along the signed curve

The quartic extends through d=0 by genuine smoothness. The area is
strictly decreasing on the signed parameter interval, with its exact
nonzero derivative at confluence, and admits compact interior windows
above the cold lower bound.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real
open scoped ContDiff Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.FixedSpinAreaLevels.MassBranches.SeparationInverse
variable {Λ J : ℝ} {K : FixedSpinAreaLevels Λ J} {B : K.MassBranches} (S : B.SeparationInverse)
local notation "H" => fixedSpinAreaMassSq Λ J

theorem signed_quartic_factor {d : ℝ} (hd : d∈B.signedDomain) (r : ℝ) :
    kdsDeltaRScalar Λ (S.signedKerrMass d) (S.signedAngular d) r =
      (d^2-(r-S.signedMidpoint d)^2)*(Λ/3)*(r-S.signedInner d)*
        (r+S.signedInner d+2*S.signedMidpoint d) := by
  have hnonzero (e:ℝ) (he:e∈B.signedDomain) (hne:e≠0) :
      kdsDeltaRScalar Λ (S.signedKerrMass e) (S.signedAngular e) r =
      (e^2-(r-S.signedMidpoint e)^2)*(Λ/3)*(r-S.signedInner e)*
        (r+S.signedInner e+2*S.signedMidpoint e) := by
    obtain ⟨P,hL,_,hM,ha,hm,hb,hc⟩:=S.signed_model_at he hne
    have h := Radial.delta_factor P r
    rw [hL,hM,ha,hm,hb,hc] at h
    rw [h,←sq_abs e]
    ring
  by_cases h : d=0
  · subst d
    let f:=fun e=>kdsDeltaRScalar Λ (S.signedKerrMass e) (S.signedAngular e) r
    let g:=fun e=>(e^2-(r-S.signedMidpoint e)^2)*(Λ/3)*(r-S.signedInner e)*
        (r+S.signedInner e+2*S.signedMidpoint e)
    have hs:= (S.signedMidpoint_smooth_at hd).continuousAt
    have hm:= (S.signedInner_smooth_at hd).continuousAt
    have ha:= (S.signedAngular_smooth_at hd).continuousAt
    have hM:= (S.signedKerrMass_smooth_at hd).continuousAt
    have hf : ContinuousAt f 0 := by unfold f kdsDeltaRScalar; fun_prop
    have hg : ContinuousAt g 0 := by unfold g; fun_prop
    have ev : f =ᶠ[𝓝[≠] (0:ℝ)] g := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (show 0∈B.signedDomain from hd)),
        self_mem_nhdsWithin] with e he he'
      exact hnonzero e he he'
    exact tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.mono_left nhdsWithin_le_nhds)
      (hg.tendsto.mono_left nhdsWithin_le_nhds) ev
  · exact hnonzero d hd h

def leftAreaRadius (d:ℝ) : ℝ :=
  ((S.signedMidpoint d-d)^2+(S.signedAngular d)^2)/kdsXiScalar Λ (S.signedAngular d)

theorem signedXi_pos (d:ℝ) : 0<kdsXiScalar Λ (S.signedAngular d) := by
  unfold kdsXiScalar
  positivity [K.lambdaPos]

theorem leftAreaRadius_smooth_at {d : ℝ} (hd : d∈B.signedDomain) :
    ContDiffAt ℝ ∞ S.leftAreaRadius d := by
  have hs:=S.signedMidpoint_smooth_at hd
  have ha:=S.signedAngular_smooth_at hd
  exact (((hs.sub contDiffAt_id).pow 2).add (ha.pow 2)).div
    (contDiffAt_const.add (contDiffAt_const.mul (ha.pow 2))) (S.signedXi_pos d).ne'

theorem leftAreaRadius_positive_branch {d : ℝ} (hd : d∈B.separationInterval) :
    S.leftAreaRadius d=B.black (S.level d) := by
  have hv:=S.mem hd
  have hp:=K.mass_pos hv
  have hsep:=S.eq _ hd
  have hlevel : S.signedLevel d=S.level d := by simp [signedLevel,abs_of_nonneg hd.1]
  have hmid : S.signedMidpoint d-d=B.blackRadius (S.level d) := by
    rw [signedMidpoint,hlevel]
    unfold MassBranches.separation at hsep
    linarith
  unfold leftAreaRadius signedAngular signedPhysicalMass
  rw [hmid,hlevel]
  exact fixedSpinRadius_area K.lambdaPos (sqrt_pos.mpr hp) (B.areas_physical hv).2.1.1
    ((B.black_eq _ hv).trans (sq_sqrt hp.le).symm)

theorem leftAreaRadius_negative_branch {d : ℝ} (hd : -d∈B.separationInterval) :
    S.leftAreaRadius d=B.cosm (S.level (-d)) := by
  have hv:=S.mem hd
  have hp:=K.mass_pos hv
  have hsep:=S.eq _ hd
  have hlevel : S.signedLevel d=S.level (-d) := by simp [signedLevel,abs_of_nonpos (neg_nonneg.mp hd.1)]
  have hmid : S.signedMidpoint d-d=B.cosmRadius (S.level (-d)) := by
    rw [signedMidpoint,hlevel]
    unfold MassBranches.separation at hsep
    linarith
  unfold leftAreaRadius signedAngular signedPhysicalMass
  rw [hmid,hlevel]
  exact fixedSpinRadius_area K.lambdaPos (sqrt_pos.mpr hp) (B.areas_physical hv).2.2.1
    ((B.cosm_eq _ hv).trans (sq_sqrt hp.le).symm)

theorem leftAreaRadius_zero : S.leftAreaRadius 0=K.n := by
  rw [S.leftAreaRadius_positive_branch (show (0:ℝ)∈B.separationInterval from ⟨le_rfl,B.coldSeparation_pos.le⟩),
    S.zero_eq,B.endpoint_n_black]

theorem leftAreaRadius_cold : S.leftAreaRadius B.coldSeparation=K.c := by
  rw [S.leftAreaRadius_positive_branch (show B.coldSeparation∈B.separationInterval from
    ⟨B.coldSeparation_pos.le,le_rfl⟩),S.cold_eq,B.endpoint_c_black]

theorem leftAreaRadius_positive_continuous : ContinuousOn S.leftAreaRadius B.separationInterval :=
  (B.black_continuous.comp S.continuous S.mem).congr (fun _ hd=>S.leftAreaRadius_positive_branch hd)

theorem positive_window_cutoff {a : ℝ} (ha : K.c<a) :
    ∃d0∈B.interiorSeparationInterval,S.leftAreaRadius d0<a := by
  let q:ℝ := (K.c+min a K.n)/2
  have hq : K.c<q := by dsimp [q]; linarith [lt_min ha K.c_lt_n]
  have hq' : q<min a K.n := by dsimp [q]; linarith [lt_min ha K.c_lt_n]
  obtain ⟨d,hd,e⟩:=intermediate_value_Icc' B.coldSeparation_pos.le S.leftAreaRadius_positive_continuous
    (show q∈Icc (S.leftAreaRadius B.coldSeparation) (S.leftAreaRadius 0) by
      rw [S.leftAreaRadius_cold,S.leftAreaRadius_zero]
      exact ⟨hq.le,hq'.le.trans (min_le_right _ _)⟩)
  refine ⟨d,⟨lt_of_le_of_ne hd.1 ?_,lt_of_le_of_ne hd.2 ?_⟩,e.trans_lt (hq'.trans_le (min_le_left _ _))⟩
  · intro he
    rw [←he,S.leftAreaRadius_zero] at e
    exact (hq'.trans_le (min_le_right _ _)).ne e.symm
  · intro he
    rw [he,S.leftAreaRadius_cold] at e
    exact hq.ne e

private theorem derivative_even_zero {f:ℝ→ℝ} (hd : DifferentiableAt ℝ f 0)
    (he : ∀x,f (-x)=f x) : HasDerivAt f 0 0 := by
  have hn : HasDerivAt (fun x:ℝ=>-x) (-1) 0 := (hasDerivAt_id (0:ℝ)).neg
  have h' : HasDerivAt f (deriv f 0) (-(0:ℝ)) := by simpa using hd.hasDerivAt
  have dh := h'.comp (0:ℝ) hn
  have e : (f ∘ (fun x:ℝ=>-x))=f := funext he
  rw [e,mul_neg_one] at dh
  have h0 : deriv f 0=0 := by linarith [hd.hasDerivAt.unique dh]
  simpa [h0] using hd.hasDerivAt

theorem leftAreaRadius_derivative_zero :
    HasDerivAt S.leftAreaRadius (-(2*S.signedMidpoint 0)/kdsXiScalar Λ (S.signedAngular 0)) 0 := by
  have hd := B.signedDomain_zero
  have hs := derivative_even_zero ((S.signedMidpoint_smooth_at hd).differentiableAt (by simp))
    (fun d=>(S.signed_curves_even d).2.1)
  have ha := derivative_even_zero ((S.signedAngular_smooth_at hd).differentiableAt (by simp))
    (fun d=>(S.signed_curves_even d).2.2.2.1)
  have hd := (((hs.fun_sub (hasDerivAt_id 0)).pow 2).add (ha.pow 2)).div
    (((ha.pow 2).const_mul (Λ/3)).const_add 1) (S.signedXi_pos 0).ne'
  convert hd using 1
  · ext x
    simp [leftAreaRadius,kdsXiScalar]
  · simp [kdsXiScalar]
    field_simp [show 1+Λ/3*(S.signedAngular 0)^2≠0 from (S.signedXi_pos 0).ne']

theorem leftAreaRadius_derivative_neg {d : ℝ} (hd : d∈B.signedDomain) :
    deriv S.leftAreaRadius d<0 := by
  rcases lt_trichotomy d 0 with h|h|h
  · have hd' : -d∈B.interiorSeparationInterval := by
      exact ⟨neg_pos.mpr h,by linarith [hd.1]⟩
    have hnear : ∀ᶠ t in 𝓝 d, -t∈B.interiorSeparationInterval :=
      (continuous_neg.continuousAt : ContinuousAt (fun t:ℝ=>-t) d).tendsto
        (isOpen_Ioo.mem_nhds hd')
    have he : S.leftAreaRadius =ᶠ[𝓝 d] (fun t=>B.cosm (S.level (-t))) :=
      hnear.mono (fun _ ht=>S.leftAreaRadius_negative_branch (Ioo_subset_Icc_self ht))
    have hn : HasDerivAt (fun t:ℝ=>-t) (-1) d := (hasDerivAt_id d).neg
    have hs := (S.smooth_at hd').2.comp d hn
    have hh := (B.cosm_smooth_at (S.interior_mem hd')).2.comp d hs
    rw [(hh.congr_of_eventuallyEq he).deriv]
    exact mul_neg_of_neg_of_pos (inv_lt_zero.mpr (K.rate_neg_cosmological
      (B.cosm_mem_open (S.interior_mem hd'))))
      (mul_pos_of_neg_of_neg (inv_lt_zero.mpr (B.separation_derivative_neg (S.interior_mem hd'))) (by norm_num))
  · subst d
    rw [S.leftAreaRadius_derivative_zero.deriv]
    have hp : 0<S.signedMidpoint 0 := by
      have hi:=S.signedInner_pos B.signedDomain_zero
      have h':=S.signedInner_lt_leftmost B.signedDomain_zero
      simpa using hi.trans h'
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (S.signedXi_pos 0)
  · have hd' : d∈B.interiorSeparationInterval := ⟨h,hd.2⟩
    have hnear : ∀ᶠ t in 𝓝 d,t∈B.interiorSeparationInterval := isOpen_Ioo.mem_nhds hd'
    have he : S.leftAreaRadius =ᶠ[𝓝 d] (fun t=>B.black (S.level t)) :=
      hnear.mono (fun _ ht=>S.leftAreaRadius_positive_branch (Ioo_subset_Icc_self ht))
    have hh := (B.black_smooth_at (S.interior_mem hd')).2.comp d (S.smooth_at hd').2
    rw [(hh.congr_of_eventuallyEq he).deriv]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (K.rate_pos_blackHole
      (B.black_mem_open (S.interior_mem hd'))))
      (inv_lt_zero.mpr (B.separation_derivative_neg (S.interior_mem hd')))

theorem leftAreaRadius_strictAnti : StrictAntiOn S.leftAreaRadius B.signedDomain := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) (fun d hd=>
    (S.leftAreaRadius_smooth_at hd).continuousAt.continuousWithinAt)
  intro d hd
  rw [interior_Ioo] at hd
  exact S.leftAreaRadius_derivative_neg hd

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.FixedSpinAreaLevels.MassBranches.SeparationInverse
end
