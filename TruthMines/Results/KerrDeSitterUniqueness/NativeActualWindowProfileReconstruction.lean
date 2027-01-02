/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLocalWindowProfileCoefficients
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualInteriorAxialHolder
import Mathlib.Tactic

/-! Actual primitive profile reconstruction in the four physical chart
types. The density is normalized at the same true center as in the H
data. The regular axial logarithm yields the original v₀ and the
density/exponential ratio yields the normalized lapse or regular
lapse coefficient. Only the given local Hölder norms are used.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Topology NNReal ContDiff
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

variable {m:ℕ}{α:ℝ≥0}

private theorem windowCoord_le {r:ℝ}{x:E₂}(hx:x∈closedBall 0 r)(i:Fin 2):|x i|≤r:=
  (microscopic_coordinate_abs_le x i).trans (by simpa only [mem_closedBall,dist_zero_right] using hx)

private theorem origin_mem {r:ℝ}(hr:0<r):(0:E₂)∈closedBall 0 r:=by simpa using hr.le

private theorem window_angle_range {δ d r:ℝ}(_hδ:0<δ)(hd:δ≤d)(hd':d≤Real.pi-δ)
    (hr:r≤δ/2){x:E₂}(hx:x∈closedBall 0 r)(i:Fin 2):
    d+x i∈Icc (δ/2) (Real.pi-δ/2):=by
  have h:=abs_le.mp (windowCoord_le hx i)
  exact ⟨by linarith,by linarith⟩

private theorem window_angle_sin_pos {δ d r:ℝ}(hδ:0<δ)(hd:δ≤d)(hd':d≤Real.pi-δ)
    (hr:r≤δ/2){x:E₂}(hx:x∈closedBall 0 r)(i:Fin 2):0<Real.sin (d+x i):=by
  have h:=window_angle_range hδ hd hd' hr hx i
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])

private theorem sineRatio_small_pos {s:ℝ}(hs:|s|≤1/4):0<sineRatio s:=by
  rw [←cornerPositiveSineRatio_eq hs]
  exact cornerPositiveSineRatio_pos s

private theorem exists_axisReciprocal_uniform (hm:0<m)(hα:α≤1)(i:Fin 2):
    ∃C≥0,∀r:ℝ,r≤1/8 → LocalWindowHolderRep m α (fun x=>(sineRatio (x i))⁻¹) r C:=by
  obtain ⟨C,hC,HC⟩:=exists_localWindow_sineRatioReciprocal_uniform hm hα i
    (D:=1) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro r hr
  have H:=HC 1 r (by norm_num) (by linarith) (fun x hx=>by
    rw [one_mul];exact (windowCoord_le hx i).trans (by linarith))
  simpa only [one_mul] using H

private theorem exists_angleReciprocal_uniform (hm:0<m)(hα:α≤1)(i:Fin 2)
    {δ:ℝ}(hδ:0<δ):
    ∃C≥0,∀d r:ℝ,δ≤d → d≤Real.pi-δ → r≤δ/2 → r≤1 →
      LocalWindowHolderRep m α (fun x=>(Real.sin (d+x i))⁻¹) r C:=by
  obtain ⟨C,hC,HC⟩:=exists_localWindow_sinReciprocal_uniform hm hα i
    (B:=Real.pi) (D:=1) Real.pi_pos.le (by norm_num) (δ:=δ/2) (by positivity)
  refine ⟨C,hC,?_⟩
  intro d r hd hd' hr hr1
  have H:=HC d 1 r (by rw [abs_of_nonneg (hδ.le.trans hd)];linarith)
    (by norm_num) hr1 (fun x hx=>by
      rw [one_mul];exact window_angle_range hδ hd hd' hr hx i)
  simpa only [one_mul] using H

private theorem normal_scaled_small {μ μmin r:ℝ}(hμmin:0<μmin)(hμ:μmin≤μ)(hr:r≤μmin/8)
    {x:E₂}(hx:x∈closedBall 0 r):
    |x 0/μ|≤1/4:=by
  have hμ0:=hμmin.trans_le hμ
  rw [abs_div,abs_of_pos hμ0,div_le_iff₀ hμ0]
  linarith [windowCoord_le hx 0]

private theorem exists_scaledRatioReciprocal_uniform (hm:0<m)(hα:α≤1){μmin:ℝ}(hμmin:0<μmin):
    ∃C≥0,∀μ r:ℝ,μmin≤μ → r≤μmin/8 → r≤1 →
      LocalWindowHolderRep m α (fun x=>(sineRatio (x 0/μ))⁻¹) r C:=by
  obtain ⟨C,hC,HC⟩:=exists_localWindow_sineRatioReciprocal_uniform hm hα 0
    (D:=μmin⁻¹) (by positivity)
  refine ⟨C,hC,?_⟩
  intro μ r hμ hr hr1
  have hμ0:=hμmin.trans_le hμ
  have hInv:|μ⁻¹| ≤ μmin⁻¹:=by
    rw [abs_of_nonneg (inv_nonneg.mpr hμ0.le)]
    exact (inv_le_inv₀ hμ0 hμmin).2 hμ
  have H:=HC μ⁻¹ r hInv hr1 (fun x hx=>by
    rw [mul_comm,←div_eq_mul_inv];exact normal_scaled_small hμmin hμ hr hx)
  exact H.congr (fun x _=>by
    change (sineRatio (μ⁻¹*x 0))⁻¹=(sineRatio (x 0/μ))⁻¹
    rw [mul_comm,←div_eq_mul_inv])

-- The normalization constants cancel exactly, not by a comparison.
private theorem normalized_exp_product_eq (p v u:E₂ → ℝ)(x:E₂)
    (hp:p x=u x*Real.exp (v x))(hp0:p 0=u 0*Real.exp (v 0))(hu:u 0≠0):
    densityNormalizedAt p 0 x*Real.exp (v 0-v x)=u x/u 0:=by
  rw [densityNormalizedAt,hp,hp0,Real.exp_sub]
  field_simp [Real.exp_ne_zero,hu]

private theorem normalized_weighted_exp_product_eq (p v u:E₂ → ℝ)(k a:ℝ)(x:E₂)
    (hp:p x=k*a*u x*Real.exp (v x))(hp0:p 0=k*u 0*Real.exp (v 0))
    (hk:k≠0)(ha:a≠0)(hu:u 0≠0):
    densityNormalizedAt p 0 x*Real.exp (v 0-v x)*a⁻¹=u x/u 0:=by
  rw [densityNormalizedAt,hp,hp0,Real.exp_sub]
  field_simp [Real.exp_ne_zero,hk,ha,hu]

/-- Actual ordinary-axis v₀ and center-normalized U on the same signed
normal-first physical chart. The center is in the genuine open
longitudinal interval; the angular axis itself is included. -/
theorem axisPhysicalWindow_profile_reconstruction_uniform (hm:0<m)(hα:α≤1){N:ℝ}(hN:0≤N):
    ∃C≥0,∀(S:Space)(north:Bool)(c r:ℝ),0<r → r≤1/8 → r<c → c+r<S.μ*Real.pi →
      let A:=axisPhysicalOrbit S north c∘euclideanPlane
      let q:=densityNormalizedAt (axisPhysicalDensityProfile S north c∘euclideanPlane) 0
      let v:=axisPhysicalVLog S north c∘euclideanPlane
      LocalWindowHolderRep m α q r N → LocalWindowHolderRep m α v r N →
      LocalWindowHolderRep m α (S.v₀∘A) r C∧
      LocalWindowHolderRep m α (fun x=>S.U (A x)/S.U (A 0)) r C:=by
  obtain ⟨B,hB,HB⟩:=exists_localWindow_density_exp_reconstruction_uniform hm hα hN
  obtain ⟨D,hD,HD⟩:=exists_axisReciprocal_uniform (m:=m) hm hα 0
  let C:=max ((4:ℝ)*2^m*B*D) B
  refine ⟨C,by positivity,?_⟩
  intro S north c r hr hr8 hc hc'
  dsimp only
  let A:=axisPhysicalOrbit S north c∘euclideanPlane
  let p:=axisPhysicalDensityProfile S north c∘euclideanPlane
  let q:=densityNormalizedAt p 0
  let v:=axisPhysicalVLog S north c∘euclideanPlane
  change LocalWindowHolderRep m α q r N → LocalWindowHolderRep m α v r N →
    LocalWindowHolderRep m α (S.v₀∘A) r C∧
    LocalWindowHolderRep m α (fun x=>S.U (A x)/S.U (A 0)) r C
  intro hq hv
  obtain ⟨hE,hL⟩:=HB q v r hr.le hq hv
  have hR:=HD r hr8
  have hs(x:E₂)(hx:x∈closedBall 0 r):|x 0|≤1/4:=(windowCoord_le hx 0).trans (by linarith)
  have he(x:E₂)(hx:x∈closedBall 0 r):Real.exp (v x)=sineRatio (x 0)*S.v₀ (A x):=by
    change Real.exp (Real.log (cornerPositiveSineRatio (x 0)*S.v₀ (A x)))=_
    rw [Real.exp_log (mul_pos (cornerPositiveSineRatio_pos _) (vProfile_pos S _)),
      cornerPositiveSineRatio_eq (hs x hx)]
  have hp(x:E₂)(hx:x∈closedBall 0 r):p x=S.U (A x)*Real.exp (v x):=by
    rw [he x hx]
    change sineRatio (x 0)*S.U (A x)*S.v₀ (A x)=_
    ring
  have hu:0<S.U (A 0):=by
    have hA:(A 0).1=c/S.μ:=by simp [A,axisPhysicalOrbit_coords,euclideanPlane_apply]
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
    rw [hA]
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (div_pos (by linarith) S.μ_pos)
      ((div_lt_iff₀ S.μ_pos).2 (by linarith [hc',mul_comm S.μ Real.pi]))) (uProfile_pos S _)
  refine ⟨((hE.mul hR hα).congr (fun x hx=>?_)).mono le_rfl (le_max_left _ _),
    (hL.congr (fun x hx=>?_)).mono le_rfl (le_max_right _ _)⟩
  · rw [he x hx,Function.comp_apply]
    field_simp [(sineRatio_small_pos (hs x hx)).ne']
  · exact normalized_exp_product_eq p v (S.U∘A) x (hp x hx) (hp 0 (origin_mem hr)) hu.ne'

/-- Actual interior v₀ and center-normalized U, with the same local
angular cutoff as the admitted regular axial logarithm. -/
theorem interiorPhysicalWindow_profile_reconstruction_uniform (hm:0<m)(hα:α≤1)
    {N δ:ℝ}(hN:0≤N)(hδ:0<δ):
    ∃C≥0,∀(S:Space)(c:E₂)(r r0:ℝ),0<r → r≤1/8 → 2*r≤r0 → r≤δ/2 →
      δ≤c 0 → c 0≤Real.pi-δ → r<c 1 → c 1+r<S.μ*Real.pi →
      let A:=interiorAxialChart S c
      let q:=densityNormalizedAt (interiorAxialDensity S c) 0
      let v:=interiorAxialVLog S c r0
      LocalWindowHolderRep m α q r N → LocalWindowHolderRep m α v r N →
      LocalWindowHolderRep m α (S.v₀∘A) r C∧
      LocalWindowHolderRep m α (fun x=>S.U (A x)/S.U (A 0)) r C:=by
  obtain ⟨B,hB,HB⟩:=exists_localWindow_density_exp_reconstruction_uniform hm hα hN
  obtain ⟨D,hD,HD⟩:=exists_angleReciprocal_uniform (m:=m) hm hα 0 hδ
  let C:=max ((4:ℝ)*2^m*B*D) B
  refine ⟨C,by positivity,?_⟩
  intro S c r r0 hr hr8 hrr0 hrδ hd hd' hc hc'
  dsimp only
  let A:=interiorAxialChart S c
  let p:=interiorAxialDensity S c
  let q:=densityNormalizedAt p 0
  let v:=interiorAxialVLog S c r0
  change LocalWindowHolderRep m α q r N → LocalWindowHolderRep m α v r N →
    LocalWindowHolderRep m α (S.v₀∘A) r C∧
    LocalWindowHolderRep m α (fun x=>S.U (A x)/S.U (A 0)) r C
  intro hq hv
  obtain ⟨hE,hL⟩:=HB q v r hr.le hq hv
  have hR:=HD (c 0) r hd hd' hrδ (by linarith)
  have hr0:0<r0:=by linarith
  have he(x:E₂)(hx:x∈closedBall 0 r):Real.exp (v x)=Real.sin (c 0+x 0)*S.v₀ (A x):=by
    have hx':|x 0|≤r0:=(windowCoord_le hx 0).trans (by linarith)
    change Real.exp (Real.log (horizonPositiveSine (c 0) r0 (x 0)*S.v₀ (A x)))=_
    rw [horizonPositiveSine_eq hr0 hx',Real.exp_log
      (mul_pos (window_angle_sin_pos hδ hd hd' hrδ hx 0) (vProfile_pos S _))]
  have hp(x:E₂)(hx:x∈closedBall 0 r):p x=S.U (A x)*Real.exp (v x):=by
    rw [he x hx]
    change S.U (A x)*S.V (A x)=_
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
    have ha:(A x).2=c 0+x 0:=by
      unfold A interiorAxialChart
      rw [nativeOpenAxisNormalChart_coords]
      simp [PiLp.add_apply,add_comm]
    rw [ha]
  have hu:0<S.U (A 0):=by
    have hA:(A 0).1=c 1/S.μ:=by
      unfold A interiorAxialChart
      rw [nativeOpenAxisNormalChart_coords];simp
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
    rw [hA]
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (div_pos (by linarith) S.μ_pos)
      ((div_lt_iff₀ S.μ_pos).2 (by linarith [hc',mul_comm S.μ Real.pi]))) (uProfile_pos S _)
  refine ⟨((hE.mul hR hα).congr (fun x hx=>?_)).mono le_rfl (le_max_left _ _),
    (hL.congr (fun x hx=>?_)).mono le_rfl (le_max_right _ _)⟩
  · rw [he x hx,Function.comp_apply]
    field_simp [(window_angle_sin_pos hδ hd hd' hrδ hx 0).ne']
  · exact normalized_exp_product_eq p v (S.U∘A) x (hp x hx) (hp 0 (origin_mem hr)) hu.ne'

/-- Actual corner v₀ and the center-normalized regular lapse u₀.
The modulus floor makes the true regular horizon sine-ratio
coefficient uniformly bounded at every admitted scale. -/
theorem cornerPhysicalWindow_profile_reconstruction_uniform (hm:0<m)(hα:α≤1)
    {N μmin:ℝ}(hN:0≤N)(hμmin:0<μmin):
    ∃C≥0,∀(S:Space)(right north:Bool)(r:ℝ),0<r → r≤1/8 → μmin≤S.μ → r≤μmin/8 →
      let A:=cornerPhysicalOrbit S right north∘euclideanPlane
      let q:=densityNormalizedAt (cornerPhysicalDensityProfile S right north∘euclideanPlane) 0
      let v:=cornerPhysicalVLog S right north∘euclideanPlane
      LocalWindowHolderRep m α q r N → LocalWindowHolderRep m α v r N →
      LocalWindowHolderRep m α (S.v₀∘A) r C∧
      LocalWindowHolderRep m α (fun x=>S.u₀ (A x)/S.u₀ (A 0)) r C:=by
  obtain ⟨B,hB,HB⟩:=exists_localWindow_density_exp_reconstruction_uniform hm hα hN
  obtain ⟨D,hD,HD⟩:=exists_axisReciprocal_uniform (m:=m) hm hα 1
  obtain ⟨E,hE,HE⟩:=exists_scaledRatioReciprocal_uniform (m:=m) hm hα hμmin
  let C:=max ((4:ℝ)*2^m*B*D) ((4:ℝ)*2^m*B*E)
  refine ⟨C,by positivity,?_⟩
  intro S right north r hr hr8 hμ hrμ
  dsimp only
  let A:=cornerPhysicalOrbit S right north∘euclideanPlane
  let p:=cornerPhysicalDensityProfile S right north∘euclideanPlane
  let q:=densityNormalizedAt p 0
  let v:=cornerPhysicalVLog S right north∘euclideanPlane
  change LocalWindowHolderRep m α q r N → LocalWindowHolderRep m α v r N →
    LocalWindowHolderRep m α (S.v₀∘A) r C∧
    LocalWindowHolderRep m α (fun x=>S.u₀ (A x)/S.u₀ (A 0)) r C
  intro hq hv
  obtain ⟨hV,hL⟩:=HB q v r hr.le hq hv
  have hR:=HD r hr8
  have hX:=HE S.μ r hμ hrμ (by linarith)
  have hs(x:E₂)(hx:x∈closedBall 0 r):|x 1|≤1/4:=(windowCoord_le hx 1).trans (by linarith)
  have he(x:E₂)(hx:x∈closedBall 0 r):Real.exp (v x)=sineRatio (x 1)*S.v₀ (A x):=by
    change Real.exp (Real.log (cornerPositiveSineRatio (x 1)*S.v₀ (A x)))=_
    rw [Real.exp_log (mul_pos (cornerPositiveSineRatio_pos _) (vProfile_pos S _)),
      cornerPositiveSineRatio_eq (hs x hx)]
  have hp(x:E₂)(hx:x∈closedBall 0 r):
      p x=S.μ⁻¹*sineRatio (x 0/S.μ)*S.u₀ (A x)*Real.exp (v x):=by
    rw [he x hx]
    change S.μ⁻¹*sineRatio (x 0/S.μ)*sineRatio (x 1)*S.u₀ (A x)*S.v₀ (A x)=_
    ring
  have hp0:p 0=S.μ⁻¹*S.u₀ (A 0)*Real.exp (v 0):=by
    rw [hp 0 (origin_mem hr)]
    simp [sineRatio_zero]
  refine ⟨((hV.mul hR hα).congr (fun x hx=>?_)).mono le_rfl (le_max_left _ _),
    ((hL.mul hX hα).congr (fun x hx=>?_)).mono le_rfl (le_max_right _ _)⟩
  · rw [he x hx,Function.comp_apply]
    field_simp [(sineRatio_small_pos (hs x hx)).ne']
  · exact normalized_weighted_exp_product_eq p v (S.u₀∘A) S.μ⁻¹ (sineRatio (x 0/S.μ)) x
      (hp x hx) hp0 (inv_ne_zero S.μ_pos.ne')
      (sineRatio_small_pos (normal_scaled_small hμmin hμ hrμ hx)).ne' (uProfile_pos S _).ne'

/-- Actual open-horizon v₀ and center-normalized u₀, with the genuine
inward horizon normal, translated angular coordinate and existing
local logarithm cutoff. -/
theorem horizonPhysicalWindow_profile_reconstruction_uniform (hm:0<m)(hα:α≤1)
    {N μmin δ:ℝ}(hN:0≤N)(hμmin:0<μmin)(hδ:0<δ):
    ∃C≥0,∀(S:Space)(right:Bool)(d r r0:ℝ),0<r → r≤1/8 → 2*r≤r0 → r≤δ/2 →
      δ≤d → d≤Real.pi-δ → μmin≤S.μ → r≤μmin/8 →
      let A:=horizonTranslatedOrbit S right d∘euclideanPlane
      let q:=densityNormalizedAt (horizonTranslatedDensity S right d∘euclideanPlane) 0
      let v:=horizonTranslatedVLog S right d r0∘euclideanPlane
      LocalWindowHolderRep m α q r N → LocalWindowHolderRep m α v r N →
      LocalWindowHolderRep m α (S.v₀∘A) r C∧
      LocalWindowHolderRep m α (fun x=>S.u₀ (A x)/S.u₀ (A 0)) r C:=by
  obtain ⟨B,hB,HB⟩:=exists_localWindow_density_exp_reconstruction_uniform hm hα hN
  obtain ⟨D,hD,HD⟩:=exists_angleReciprocal_uniform (m:=m) hm hα 1 hδ
  obtain ⟨E,hE,HE⟩:=exists_scaledRatioReciprocal_uniform (m:=m) hm hα hμmin
  let C:=max ((4:ℝ)*2^m*B*D) ((4:ℝ)*2^m*B*E)
  refine ⟨C,by positivity,?_⟩
  intro S right d r r0 hr hr8 hrr0 hrδ hd hd' hμ hrμ
  dsimp only
  let A:=horizonTranslatedOrbit S right d∘euclideanPlane
  let p:=horizonTranslatedDensity S right d∘euclideanPlane
  let q:=densityNormalizedAt p 0
  let v:=horizonTranslatedVLog S right d r0∘euclideanPlane
  change LocalWindowHolderRep m α q r N → LocalWindowHolderRep m α v r N →
    LocalWindowHolderRep m α (S.v₀∘A) r C∧
    LocalWindowHolderRep m α (fun x=>S.u₀ (A x)/S.u₀ (A 0)) r C
  intro hq hv
  obtain ⟨hV,hL⟩:=HB q v r hr.le hq hv
  have hR:=HD d r hd hd' hrδ (by linarith)
  have hX:=HE S.μ r hμ hrμ (by linarith)
  have hr0:0<r0:=by linarith
  have he(x:E₂)(hx:x∈closedBall 0 r):Real.exp (v x)=Real.sin (d+x 1)*S.v₀ (A x):=by
    change Real.exp (Real.log (horizonPositiveSine d r0 (x 1)*S.v₀ (A x)))=_
    rw [horizonPositiveSine_eq hr0 ((windowCoord_le hx 1).trans (by linarith)),
      Real.exp_log (mul_pos (window_angle_sin_pos hδ hd hd' hrδ hx 1) (vProfile_pos S _))]
  have hp(x:E₂)(hx:x∈closedBall 0 r):
      p x=S.μ⁻¹*sineRatio (x 0/S.μ)*S.u₀ (A x)*Real.exp (v x):=by
    rw [he x hx]
    change S.μ⁻¹*sineRatio (x 0/S.μ)*S.u₀ (A x)*S.V (A x)=_
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
    change S.μ⁻¹*sineRatio (x 0/S.μ)*S.u₀ (A x)*
      (Real.sin (d+x 1)*S.v₀ (A x))=_
    rfl
  have hp0:p 0=S.μ⁻¹*S.u₀ (A 0)*Real.exp (v 0):=by
    rw [hp 0 (origin_mem hr)]
    simp [sineRatio_zero]
  refine ⟨((hV.mul hR hα).congr (fun x hx=>?_)).mono le_rfl (le_max_left _ _),
    ((hL.mul hX hα).congr (fun x hx=>?_)).mono le_rfl (le_max_right _ _)⟩
  · rw [he x hx,Function.comp_apply]
    field_simp [(window_angle_sin_pos hδ hd hd' hrδ hx 1).ne']
  · exact normalized_weighted_exp_product_eq p v (S.u₀∘A) S.μ⁻¹ (sineRatio (x 0/S.μ)) x
      (hp x hx) hp0 (inv_ne_zero S.μ_pos.ne')
      (sineRatio_small_pos (normal_scaled_small hμmin hμ hrμ hx)).ne' (uProfile_pos S _).ne'

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
