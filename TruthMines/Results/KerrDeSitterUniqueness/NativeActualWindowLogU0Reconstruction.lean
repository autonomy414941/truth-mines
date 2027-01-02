/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualWindowProfileReconstruction
import all TruthMines.Results.KerrDeSitterUniqueness.NativeActualWindowProfileReconstruction
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLocalWindowProfileCoefficients
import all TruthMines.Results.KerrDeSitterUniqueness.NativeUnitWindowHigherSourceAlgebra
import Mathlib.Tactic

/-! The actual logarithm of the center-normalized regular lapse u₀.
The physical density normalization and logarithm of the regular
axial field cancel at their common chart center. The remaining
horizontal sine correction is on its real compact angular interval;
the horizon correction is the real even sine ratio. All modulus
bounds and margins are explicit inputs, not conclusions. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped NNReal Topology ContDiff
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

variable {m:ℕ}{α:ℝ≥0}

private theorem local_rep_constant {d r N:ℝ}(hd:|d|≤N):
    LocalWindowHolderRep m α (fun _=>d) r N:=by
  let U:BoundedHolder E₂ ℝ m α:=BoundedHolder.const d
  refine ⟨U,?_,?_⟩
  · intro x _;simp [U]
  · change ‖(BoundedHolder.const (E:=E₂) (m:=m) (α:=α) d)‖≤N
    rw [BoundedHolder.norm_const,Real.norm_eq_abs];exact hd

/-- The actual logarithm of the normalized density-exponential ratio.
The center value is controlled by the representative on the same ball. -/
private theorem exists_localWindow_density_log_reconstruction_uniform (hm:0<m)(hα:α≤1)
    {a N:ℝ}(ha:0<a)(hN:0≤N):
    ∃C≥0,∀(q v:E₂ → ℝ)(r:ℝ),0<r →
      LocalWindowHolderRep m α q r N → LocalWindowHolderRep m α v r N →
      (∀x∈closedBall 0 r,a≤q x) →
      LocalWindowHolderRep m α (fun x=>Real.log (q x)+v 0-v x) r C:=by
  obtain ⟨B,hB,HB⟩:=exists_localWindowHolderRep_log_uniform hm hα ha hN (b:=N)
  refine ⟨B+N+N,by positivity,?_⟩
  intro q v r hr hq hv hpos
  have hQ:=HB q r hq (fun x hx=>⟨hpos x hx,(abs_le.mp (local_rep_value hq hx)).2⟩)
  have hV:LocalWindowHolderRep m α (fun _=>v 0) r N:=
    local_rep_constant (local_rep_value hv (origin_mem hr))
  have Hqv:LocalWindowHolderRep m α (fun x=>Real.log (q x)+v 0) r (B+N):=
    rep_add (m:=m) (α:=α) (K:=closedBall 0 r) hQ hV
  exact Hqv.sub hv

/-- Uniform same-order log of the true even horizon sine ratio. -/
private theorem exists_localWindow_scaledLogRatio_uniform (hm:0<m)(hα:α≤1)
    {μmin:ℝ}(hμmin:0<μmin):
    ∃C≥0,∀μ r:ℝ,μmin≤μ → r≤μmin/8 → r≤1 →
      LocalWindowHolderRep m α (fun x=>Real.log (sineRatio (x 0/μ))) r C:=by
  obtain ⟨A,hA,HA⟩:=exists_local_affine_coordinate_uniform (m:=m) hα 0
    (B:=0) (D:=μmin⁻¹) (by norm_num) (by positivity)
  have hF:ContDiff ℝ ∞ (fun s:ℝ=>Real.log (cornerPositiveSineRatio s)):=
    cornerPositiveSineRatio_smooth.log (fun s=>(cornerPositiveSineRatio_pos s).ne')
  obtain ⟨C,hC,HC⟩:=exists_local_real_comp_uniform hm hα hA (a:= -(1/4)) (b:=1/4)
    isOpen_univ (subset_univ _) _ hF.contDiffOn
  refine ⟨C,hC,?_⟩
  intro μ r hμ hr hr1
  have hμ0:=hμmin.trans_le hμ
  have hInv:|μ⁻¹|≤μmin⁻¹:=by
    rw [abs_of_nonneg (inv_nonneg.mpr hμ0.le)]
    exact (inv_le_inv₀ hμ0 hμmin).2 hμ
  have HR:=HA 0 μ⁻¹ r (by simp) hInv hr1
  have H:=HC _ r HR (fun x hx=>by
    rw [zero_add,mul_comm,←div_eq_mul_inv]
    exact abs_le.mp (normal_scaled_small hμmin hμ hr hx))
  refine H.congr (fun x hx=>?_ )
  change Real.log (cornerPositiveSineRatio (0+μ⁻¹*x 0))=_
  rw [zero_add,mul_comm,←div_eq_mul_inv,cornerPositiveSineRatio_eq (normal_scaled_small hμmin hμ hr hx)]

/-- The actual translated physical longitudinal coordinate lies in the
fixed compact positive angular interval, with both modulus bounds
explicit. -/
private theorem horizontal_compact_angle {η μmin μmax μ c r:ℝ}
    (hη:0<η)(hμmin:0<μmin)(_hμmax:0<μmax)(hμ:μmin≤μ)(hμ':μ≤μmax)
    (hc:η≤c)(hc':c+η≤μ*Real.pi)(hr:r≤η/2){x:E₂}(hx:x∈closedBall 0 r):
    (c+x 1)/μ∈Icc ((η/2)/μmax) (Real.pi-(η/2)/μmax):=by
  have hμ0:=hμmin.trans_le hμ
  have hcoord:=abs_le.mp (windowCoord_le hx 1)
  have hmin:(η/2)/μmax≤(η/2)/μ:=div_le_div_of_nonneg_left (by positivity) hμ0 hμ'
  have hlo:η/2≤c+x 1:=by linarith
  have hhi:c+x 1+η/2≤Real.pi*μ:=by linarith [mul_comm μ Real.pi]
  have H:(c+x 1+η/2)/μ≤Real.pi:=(div_le_iff₀ hμ0).2 hhi
  rw [add_div] at H
  exact ⟨hmin.trans (div_le_div_of_nonneg_right hlo hμ0.le),by linarith⟩

private theorem horizontal_angle_sin_pos {η μmin μmax μ c r:ℝ}
    (hη:0<η)(hμmin:0<μmin)(hμmax:0<μmax)(hμ:μmin≤μ)(hμ':μ≤μmax)
    (hc:η≤c)(hc':c+η≤μ*Real.pi)(hr:r≤η/2){x:E₂}(hx:x∈closedBall 0 r):
    0<Real.sin ((c+x 1)/μ):=by
  obtain ⟨hlo,hhi⟩:=horizontal_compact_angle hη hμmin hμmax hμ hμ' hc hc' hr hx
  have he:0<(η/2)/μmax:=by positivity
  exact Real.sin_pos_of_pos_of_lt_pi (he.trans_le hlo) (hhi.trans_lt (sub_lt_self _ he))

/-- Uniform horizontal finite-horizon sine correction to the normalized
regular lapse in translated axis and interior charts. -/
private theorem exists_localWindow_horizontalLogCorrection_uniform (hm:0<m)(hα:α≤1)
    {η μmin μmax:ℝ}(hη:0<η)(hμmin:0<μmin)(hμmax:0<μmax):
    ∃C≥0,∀μ c r:ℝ,μmin≤μ → μ≤μmax → η≤c → c+η≤μ*Real.pi →
      0<r → r≤η/2 → r≤1 →
      LocalWindowHolderRep m α
        (fun x=>Real.log (Real.sin (c/μ))-Real.log (Real.sin ((c+x 1)/μ))) r C:=by
  obtain ⟨A,hA,HA⟩:=exists_local_affine_coordinate_uniform (m:=m) hα 1
    (B:=Real.pi) (D:=μmin⁻¹) Real.pi_pos.le (by positivity)
  let ε:ℝ:=(η/2)/μmax
  have hε:0<ε:=by dsimp [ε];positivity
  have hF:ContDiffOn ℝ ∞ (fun s:ℝ=>Real.log (Real.sin s)) (Ioo 0 Real.pi):=
    Real.contDiff_sin.contDiffOn.log (fun s hs=>(Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).ne')
  have hsub:Icc ε (Real.pi-ε)⊆Ioo 0 Real.pi:=fun x hx=>
    ⟨hε.trans_le hx.1,hx.2.trans_lt (sub_lt_self _ hε)⟩
  obtain ⟨D,hD,HD⟩:=exists_local_real_comp_uniform hm hα hA isOpen_Ioo hsub _ hF
  refine ⟨2*D,by positivity,?_⟩
  intro μ c r hμ hμ' hc hc' hr hrη hr1
  have hμ0:=hμmin.trans_le hμ
  have hInv:|μ⁻¹|≤μmin⁻¹:=by
    rw [abs_of_nonneg (inv_nonneg.mpr hμ0.le)]
    exact (inv_le_inv₀ hμ0 hμmin).2 hμ
  have hd:|c/μ|≤Real.pi:=by
    rw [abs_of_nonneg (div_nonneg (hη.le.trans hc) hμ0.le),div_le_iff₀ hμ0]
    linarith [mul_comm μ Real.pi]
  have H:=HA (c/μ) μ⁻¹ r hd hInv hr1
  have hAeq(x:E₂):c/μ+μ⁻¹*x 1=(c+x 1)/μ:=by rw [add_div,mul_comm,←div_eq_mul_inv]
  have G:=HD _ r H (fun x hx=>by rw [hAeq];exact horizontal_compact_angle hη hμmin hμmax hμ hμ' hc hc' hrη hx)
  have hG:LocalWindowHolderRep m α (fun x=>Real.log (Real.sin ((c+x 1)/μ))) r D:=
    G.congr (fun x _=>by rw [Function.comp_apply,hAeq])
  have h0:|Real.log (Real.sin (c/μ))|≤D:=by
    simpa using local_rep_value hG (origin_mem hr)
  have H0:LocalWindowHolderRep m α (fun _=>Real.log (Real.sin (c/μ))) r D:=local_rep_constant h0
  exact (H0.sub hG).mono le_rfl (by linarith)

-- Exact logarithmic ratio identity, with all factors kept positive
-- wherever a logarithm is split.
private theorem normalized_weighted_log_formula (p v u:E₂ → ℝ)(k a a0:ℝ)(x:E₂)
    (hp:p x=k*a*u x*Real.exp (v x))(hp0:p 0=k*a0*u 0*Real.exp (v 0))
    (hk:k≠0)(ha:0<a)(ha0:0<a0)(hu:u 0≠0)(hq:0<densityNormalizedAt p 0 x):
    Real.log (u x/u 0)=Real.log (densityNormalizedAt p 0 x)+v 0-v x+
      (Real.log a0-Real.log a):=by
  have H:densityNormalizedAt p 0 x*Real.exp (v 0-v x)*a0/a=u x/u 0:=by
    rw [densityNormalizedAt,hp,hp0,Real.exp_sub]
    field_simp [Real.exp_ne_zero,hk,ha.ne',ha0.ne',hu]
  rw [←H,Real.log_div (mul_ne_zero (mul_ne_zero hq.ne' (Real.exp_ne_zero _)) ha0.ne') ha.ne',
    Real.log_mul (mul_ne_zero hq.ne' (Real.exp_ne_zero _)) ha0.ne',
    Real.log_mul hq.ne' (Real.exp_ne_zero _),Real.log_exp]
  ring

/-- Actual ordinary-axis log of the normalized regular lapse, with
the positive horizontal sine correction in the admitted finite
physical interval. -/
theorem axisPhysicalWindow_logU0Ratio_uniform (hm:0<m)(hα:α≤1)
    {N a η μmin μmax:ℝ}(hN:0≤N)(ha:0<a)(hη:0<η)(hμmin:0<μmin)(hμmax:0<μmax):
    ∃C≥0,∀(S:Space)(north:Bool)(c r:ℝ),0<r → r≤1/8 → r≤η/2 →
      μmin≤S.μ → S.μ≤μmax → η≤c → c+η≤S.μ*Real.pi →
      let A:=axisPhysicalOrbit S north c∘euclideanPlane
      let q:=densityNormalizedAt (axisPhysicalDensityProfile S north c∘euclideanPlane) 0
      let v:=axisPhysicalVLog S north c∘euclideanPlane
      LocalWindowHolderRep m α q r N → LocalWindowHolderRep m α v r N →
      (∀x∈closedBall 0 r,a≤q x) →
      LocalWindowHolderRep m α (fun x=>Real.log (S.u₀ (A x)/S.u₀ (A 0))) r C:=by
  obtain ⟨B,hB,HB⟩:=exists_localWindow_density_log_reconstruction_uniform hm hα ha hN
  obtain ⟨D,hD,HD⟩:=exists_localWindow_horizontalLogCorrection_uniform (m:=m) hm hα hη hμmin hμmax
  refine ⟨B+D,by positivity,?_⟩
  intro S north c r hr hr8 hrη hμ hμ' hc hc'
  dsimp only
  let A:=axisPhysicalOrbit S north c∘euclideanPlane
  let p:=axisPhysicalDensityProfile S north c∘euclideanPlane
  let q:=densityNormalizedAt p 0
  let v:=axisPhysicalVLog S north c∘euclideanPlane
  change LocalWindowHolderRep m α q r N → LocalWindowHolderRep m α v r N →
    (∀x∈closedBall 0 r,a≤q x) →
    LocalWindowHolderRep m α (fun x=>Real.log (S.u₀ (A x)/S.u₀ (A 0))) r (B+D)
  intro hq hv hpos
  have H:=HB q v r hr hq hv hpos
  have G:=HD S.μ c r hμ hμ' hc hc' hr hrη (by linarith)
  have he(x:E₂)(hx:x∈closedBall 0 r):Real.exp (v x)=sineRatio (x 0)*S.v₀ (A x):=by
    change Real.exp (Real.log (cornerPositiveSineRatio (x 0)*S.v₀ (A x)))=_
    rw [Real.exp_log (mul_pos (cornerPositiveSineRatio_pos _) (vProfile_pos S _)),
      cornerPositiveSineRatio_eq ((windowCoord_le hx 0).trans (by linarith))]
  have hp(x:E₂)(hx:x∈closedBall 0 r):
      p x=1*Real.sin ((c+x 1)/S.μ)*S.u₀ (A x)*Real.exp (v x):=by
    rw [he x hx]
    change sineRatio (x 0)*S.U (A x)*S.v₀ (A x)=_
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
    have hA:(A x).1=(c+x 1)/S.μ:=by
      change (axisPhysicalOrbit S north c (euclideanPlane x)).1=_
      rw [axisPhysicalOrbit_coords,euclideanPlane_apply]
    rw [hA];ring
  have hp0:p 0=1*Real.sin (c/S.μ)*S.u₀ (A 0)*Real.exp (v 0):=by
    simpa using hp 0 (origin_mem hr)
  have Hsum:LocalWindowHolderRep m α (fun x=>Real.log (q x)+v 0-v x+
      (Real.log (Real.sin (c/S.μ))-Real.log (Real.sin ((c+x 1)/S.μ)))) r (B+D):=
    rep_add (m:=m) (α:=α) (K:=closedBall 0 r) H G
  refine Hsum.congr ?_
  intro x hx
  have hs:=horizontal_angle_sin_pos hη hμmin hμmax hμ hμ' hc hc' hrη hx
  have hs0:0<Real.sin (c/S.μ):=by
    simpa using horizontal_angle_sin_pos hη hμmin hμmax hμ hμ' hc hc' hrη (origin_mem hr)
  exact (normalized_weighted_log_formula p v (S.u₀∘A) 1 _ _ x
    (hp x hx) hp0 one_ne_zero hs hs0 (uProfile_pos S _).ne' (ha.trans_le (hpos x hx))).symm

/-- The analogous actual interior log ratio, preserving the same
angular cutoff and true physical longitudinal margins. -/
theorem interiorPhysicalWindow_logU0Ratio_uniform (hm:0<m)(hα:α≤1)
    {N a η μmin μmax δ:ℝ}(hN:0≤N)(ha:0<a)(hη:0<η)(hμmin:0<μmin)(hμmax:0<μmax)(hδ:0<δ):
    ∃C≥0,∀(S:Space)(c:E₂)(r r0:ℝ),0<r → r≤1/8 → r≤η/2 → 2*r≤r0 →
      r≤δ/2 → δ≤c 0 → c 0≤Real.pi-δ →
      μmin≤S.μ → S.μ≤μmax → η≤c 1 → c 1+η≤S.μ*Real.pi →
      let A:=interiorAxialChart S c
      let q:=densityNormalizedAt (interiorAxialDensity S c) 0
      let v:=interiorAxialVLog S c r0
      LocalWindowHolderRep m α q r N → LocalWindowHolderRep m α v r N →
      (∀x∈closedBall 0 r,a≤q x) →
      LocalWindowHolderRep m α (fun x=>Real.log (S.u₀ (A x)/S.u₀ (A 0))) r C:=by
  obtain ⟨B,hB,HB⟩:=exists_localWindow_density_log_reconstruction_uniform hm hα ha hN
  obtain ⟨D,hD,HD⟩:=exists_localWindow_horizontalLogCorrection_uniform (m:=m) hm hα hη hμmin hμmax
  refine ⟨B+D,by positivity,?_⟩
  intro S c r r0 hr hr8 hrη hrr0 hrδ hd hd' hμ hμ' hc hc'
  dsimp only
  let A:=interiorAxialChart S c
  let p:=interiorAxialDensity S c
  let q:=densityNormalizedAt p 0
  let v:=interiorAxialVLog S c r0
  change LocalWindowHolderRep m α q r N → LocalWindowHolderRep m α v r N →
    (∀x∈closedBall 0 r,a≤q x) →
    LocalWindowHolderRep m α (fun x=>Real.log (S.u₀ (A x)/S.u₀ (A 0))) r (B+D)
  intro hq hv hpos
  have H:=HB q v r hr hq hv hpos
  have G:=HD S.μ (c 1) r hμ hμ' hc hc' hr hrη (by linarith)
  have hr0:0<r0:=by linarith
  have he(x:E₂)(hx:x∈closedBall 0 r):Real.exp (v x)=S.V (A x):=by
    have hvpos:0<S.V (A x):=by
      unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
      have hA:(A x).2=c 0+x 0:=by
        unfold A interiorAxialChart
        rw [nativeOpenAxisNormalChart_coords];simp [PiLp.add_apply,add_comm]
      rw [hA]
      exact mul_pos (window_angle_sin_pos hδ hd hd' hrδ hx 0) (vProfile_pos S _)
    change Real.exp (interiorAxialVLog S c r0 x)=_
    rw [interiorAxialVLog_eq S c hr0 ((windowCoord_le hx 0).trans (by linarith)),
      Real.exp_log hvpos]
  have hp(x:E₂)(hx:x∈closedBall 0 r):
      p x=1*Real.sin ((c 1+x 1)/S.μ)*S.u₀ (A x)*Real.exp (v x):=by
    rw [he x hx]
    change S.U (A x)*S.V (A x)=_
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
    have hA:(A x).1=(c 1+x 1)/S.μ:=by
      unfold A interiorAxialChart
      rw [nativeOpenAxisNormalChart_coords];simp [PiLp.add_apply,add_comm]
    rw [hA,one_mul]
  have hp0:p 0=1*Real.sin (c 1/S.μ)*S.u₀ (A 0)*Real.exp (v 0):=by
    simpa using hp 0 (origin_mem hr)
  have Hsum:LocalWindowHolderRep m α (fun x=>Real.log (q x)+v 0-v x+
      (Real.log (Real.sin (c 1/S.μ))-Real.log (Real.sin ((c 1+x 1)/S.μ)))) r (B+D):=
    rep_add (m:=m) (α:=α) (K:=closedBall 0 r) H G
  refine Hsum.congr ?_
  intro x hx
  have hs:=horizontal_angle_sin_pos hη hμmin hμmax hμ hμ' hc hc' hrη hx
  have hs0:0<Real.sin (c 1/S.μ):=by
    simpa using horizontal_angle_sin_pos hη hμmin hμmax hμ hμ' hc hc' hrη (origin_mem hr)
  exact (normalized_weighted_log_formula p v (S.u₀∘A) 1 _ _ x
    (hp x hx) hp0 one_ne_zero hs hs0 (uProfile_pos S _).ne' (ha.trans_le (hpos x hx))).symm

/-- The actual signed corner log of the center-normalized regular
lapse. Only the true modulus floor is needed for the regular radial
sine-ratio correction here. -/
theorem cornerPhysicalWindow_logU0Ratio_uniform (hm:0<m)(hα:α≤1)
    {N a μmin:ℝ}(hN:0≤N)(ha:0<a)(hμmin:0<μmin):
    ∃C≥0,∀(S:Space)(right north:Bool)(r:ℝ),0<r → r≤1/8 → μmin≤S.μ → r≤μmin/8 →
      let A:=cornerPhysicalOrbit S right north∘euclideanPlane
      let q:=densityNormalizedAt (cornerPhysicalDensityProfile S right north∘euclideanPlane) 0
      let v:=cornerPhysicalVLog S right north∘euclideanPlane
      LocalWindowHolderRep m α q r N → LocalWindowHolderRep m α v r N →
      (∀x∈closedBall 0 r,a≤q x) →
      LocalWindowHolderRep m α (fun x=>Real.log (S.u₀ (A x)/S.u₀ (A 0))) r C:=by
  obtain ⟨B,hB,HB⟩:=exists_localWindow_density_log_reconstruction_uniform hm hα ha hN
  obtain ⟨D,hD,HD⟩:=exists_localWindow_scaledLogRatio_uniform (m:=m) hm hα hμmin
  refine ⟨B+D,by positivity,?_⟩
  intro S right north r hr hr8 hμ hrμ
  dsimp only
  let A:=cornerPhysicalOrbit S right north∘euclideanPlane
  let p:=cornerPhysicalDensityProfile S right north∘euclideanPlane
  let q:=densityNormalizedAt p 0
  let v:=cornerPhysicalVLog S right north∘euclideanPlane
  change LocalWindowHolderRep m α q r N → LocalWindowHolderRep m α v r N →
    (∀x∈closedBall 0 r,a≤q x) →
    LocalWindowHolderRep m α (fun x=>Real.log (S.u₀ (A x)/S.u₀ (A 0))) r (B+D)
  intro hq hv hpos
  have H:=HB q v r hr hq hv hpos
  have G:=HD S.μ r hμ hrμ (by linarith)
  have he(x:E₂)(hx:x∈closedBall 0 r):Real.exp (v x)=sineRatio (x 1)*S.v₀ (A x):=by
    change Real.exp (Real.log (cornerPositiveSineRatio (x 1)*S.v₀ (A x)))=_
    rw [Real.exp_log (mul_pos (cornerPositiveSineRatio_pos _) (vProfile_pos S _)),
      cornerPositiveSineRatio_eq ((windowCoord_le hx 1).trans (by linarith))]
  have hp(x:E₂)(hx:x∈closedBall 0 r):
      p x=S.μ⁻¹*sineRatio (x 0/S.μ)*S.u₀ (A x)*Real.exp (v x):=by
    rw [he x hx]
    change S.μ⁻¹*sineRatio (x 0/S.μ)*sineRatio (x 1)*S.u₀ (A x)*S.v₀ (A x)=_
    ring
  have hp0:p 0=S.μ⁻¹*1*S.u₀ (A 0)*Real.exp (v 0):=by
    rw [hp 0 (origin_mem hr)]
    simp [sineRatio_zero]
  refine (H.sub G).congr ?_
  intro x hx
  have h:=normalized_weighted_log_formula p v (S.u₀∘A) S.μ⁻¹ (sineRatio (x 0/S.μ)) 1 x
    (hp x hx) hp0 (inv_ne_zero S.μ_pos.ne') (sineRatio_small_pos (normal_scaled_small hμmin hμ hrμ hx))
    one_pos (uProfile_pos S _).ne' (ha.trans_le (hpos x hx))
  simpa only [Real.log_one,sub_eq_add_neg,zero_add,Function.comp_apply,q] using h.symm

/-- The actual open-horizon log normalized u₀, with the same angular
cutoff as the physical H data and true center at the horizon. -/
theorem horizonPhysicalWindow_logU0Ratio_uniform (hm:0<m)(hα:α≤1)
    {N a μmin δ:ℝ}(hN:0≤N)(ha:0<a)(hμmin:0<μmin)(hδ:0<δ):
    ∃C≥0,∀(S:Space)(right:Bool)(d r r0:ℝ),0<r → r≤1/8 → 2*r≤r0 → r≤δ/2 →
      δ≤d → d≤Real.pi-δ → μmin≤S.μ → r≤μmin/8 →
      let A:=horizonTranslatedOrbit S right d∘euclideanPlane
      let q:=densityNormalizedAt (horizonTranslatedDensity S right d∘euclideanPlane) 0
      let v:=horizonTranslatedVLog S right d r0∘euclideanPlane
      LocalWindowHolderRep m α q r N → LocalWindowHolderRep m α v r N →
      (∀x∈closedBall 0 r,a≤q x) →
      LocalWindowHolderRep m α (fun x=>Real.log (S.u₀ (A x)/S.u₀ (A 0))) r C:=by
  obtain ⟨B,hB,HB⟩:=exists_localWindow_density_log_reconstruction_uniform hm hα ha hN
  obtain ⟨D,hD,HD⟩:=exists_localWindow_scaledLogRatio_uniform (m:=m) hm hα hμmin
  refine ⟨B+D,by positivity,?_⟩
  intro S right d r r0 hr hr8 hrr0 hrδ hd hd' hμ hrμ
  dsimp only
  let A:=horizonTranslatedOrbit S right d∘euclideanPlane
  let p:=horizonTranslatedDensity S right d∘euclideanPlane
  let q:=densityNormalizedAt p 0
  let v:=horizonTranslatedVLog S right d r0∘euclideanPlane
  change LocalWindowHolderRep m α q r N → LocalWindowHolderRep m α v r N →
    (∀x∈closedBall 0 r,a≤q x) →
    LocalWindowHolderRep m α (fun x=>Real.log (S.u₀ (A x)/S.u₀ (A 0))) r (B+D)
  intro hq hv hpos
  have H:=HB q v r hr hq hv hpos
  have G:=HD S.μ r hμ hrμ (by linarith)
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
  have hp0:p 0=S.μ⁻¹*1*S.u₀ (A 0)*Real.exp (v 0):=by
    rw [hp 0 (origin_mem hr)];simp [sineRatio_zero]
  refine (H.sub G).congr ?_
  intro x hx
  have h:=normalized_weighted_log_formula p v (S.u₀∘A) S.μ⁻¹ (sineRatio (x 0/S.μ)) 1 x
    (hp x hx) hp0 (inv_ne_zero S.μ_pos.ne') (sineRatio_small_pos (normal_scaled_small hμmin hμ hrμ hx))
    one_pos (uProfile_pos S _).ne' (ha.trans_le (hpos x hx))
  simpa only [Real.log_one,sub_eq_add_neg,zero_add,Function.comp_apply,q] using h.symm

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
