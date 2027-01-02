/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitPhysicalSignedConformal
public import TruthMines.Results.KerrDeSitterUniqueness.NativeSignedSigmaSourceNineHalves
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFlatLiftGradientGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisHorizonAxialProduct3
import Mathlib.Tactic

/-! # Genuine signed packed unit physical data

The two coordinate orders are the literal physical and normal-first
meridians. In the latter order the regular lapse and axial logarithms
exchange their source slots together with the active radial flags.
This gives the actual smoothness, positivity, normal zero traces and
almost-everywhere signed scalar equation needed by the generic
conformal source estimate. No uniform norm or regularity bound is
inferred.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- The actual coordinate packing, optionally exchanging the two
physical coordinates. -/
def unitPhysicalPackedCoords (swap:Bool):E₂→L[ℝ]OrbitPlane:=
  if swap then (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).prod
    (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)) else euclideanPlane

def unitPhysicalPackedIndex (swap:Bool)(k:Fin 2):Fin 2:=
  if swap then (if k=0 then 1 else 0) else k

theorem unitPhysicalPackedCoords_apply (swap:Bool)(z:E₂):
    unitPhysicalPackedCoords swap z=
      (z (unitPhysicalPackedIndex swap 0),z (unitPhysicalPackedIndex swap 1)):=by
  cases swap <;> rfl

theorem unitPhysicalPacked_partial (swap:Bool){f:OrbitPlane→ℝ}{z:E₂}
    (hf:DifferentiableAt ℝ f (unitPhysicalPackedCoords swap z))(k:Fin 2):
    partialDeriv k (f∘unitPhysicalPackedCoords swap) z=
      orbD (unitPhysicalPackedIndex swap k) f (unitPhysicalPackedCoords swap z):=by
  unfold partialDeriv orbD
  rw [(hf.hasFDerivAt.comp z (unitPhysicalPackedCoords swap).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply]
  congr 1
  cases swap <;> fin_cases k <;> rfl

private theorem unitPhysicalPacked_laplacian (swap:Bool){f:OrbitPlane→ℝ}{z:E₂}
    (hf:ContDiffAt ℝ ∞ f (unitPhysicalPackedCoords swap z)):
    Δ (f∘unitPhysicalPackedCoords swap) z=
      conformalLaplacian 1 f (unitPhysicalPackedCoords swap z):=by
  let P:=unitPhysicalPackedCoords swap
  have hs:ContDiffAt ℝ ∞ (f∘P) z:=hf.comp z P.contDiff.contDiffAt
  have H(k:Fin 2):partialDeriv k (partialDeriv k (f∘P)) z=
      orbD (unitPhysicalPackedIndex swap k) (orbD (unitPhysicalPackedIndex swap k) f) (P z):=by
    have E:partialDeriv k (f∘P)=ᶠ[𝓝 z] orbD (unitPhysicalPackedIndex swap k) f∘P:=by
      filter_upwards [P.continuous.continuousAt.tendsto.eventually
        (((hf.of_le (by simp:(1:ℕ∞ω)≤(∞:ℕ∞ω))).eventually (by norm_num)).mono
          fun _ h=>h.differentiableAt (by norm_num))] with w hw
      exact unitPhysicalPacked_partial swap hw k
    have hdi:ContDiffAt ℝ ∞ (orbD (unitPhysicalPackedIndex swap k) f) (P z):=
      (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    change fderiv ℝ (partialDeriv k (f∘P)) z (stdBasis k)=_
    rw [E.fderiv_eq]
    exact unitPhysicalPacked_partial swap (hdi.differentiableAt (by simp)) k
  rw [euclidean_laplacian_eq_partial_sum hs,Fin.sum_univ_two,H 0,H 1]
  change _=1⁻¹^2*orbD 0 (orbD 0 f) (P z)+orbD 1 (orbD 1 f) (P z)
  cases swap <;> norm_num [unitPhysicalPackedIndex];ring

private theorem packed_in_signed_box {R:ℝ}(swap:Bool){z:E₂}(hz:z∈ball 0 (2*R)):
    unitPhysicalPackedCoords swap z∈unitPhysicalSignedBox R:=by
  have H(k:Fin 2):|z k|<2*R:=
    (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z k : |z k|≤‖z‖).trans_lt
      (mem_ball_zero_iff.mp hz)
  rw [unitPhysicalPackedCoords_apply]
  exact ⟨by simpa [mem_Ioo,neg_mul] using abs_lt.mp (H (unitPhysicalPackedIndex swap 0)),
    by simpa [mem_Ioo,neg_mul] using abs_lt.mp (H (unitPhysicalPackedIndex swap 1))⟩

private theorem packed_sigma_source_eq (swap i j:Bool)(a e K:OrbitPlane→ℝ)(z:E₂)
    (ha:DifferentiableAt ℝ a (unitPhysicalPackedCoords swap z))
    (he:DifferentiableAt ℝ e (unitPhysicalPackedCoords swap z)):
    let P:=unitPhysicalPackedCoords swap
    let v:=(if swap then e else a)∘P
    let ell:=(if swap then a else e)∘P
    planarSignedSigmaSource (if swap then j else i) (if swap then i else j) v ell (K∘P) z=
      K (P z)+conformalDot 1 e a (P z)+
        (if i then orbD 0 a (P z)/(P z).1 else 0)+(if j then orbD 1 e (P z)/(P z).2 else 0):=by
  intro P v ell
  have Dv(k:Fin 2):partialDeriv k (a∘P) z=orbD (unitPhysicalPackedIndex swap k) a (P z):=
    unitPhysicalPacked_partial swap ha k
  have De(k:Fin 2):partialDeriv k (e∘P) z=orbD (unitPhysicalPackedIndex swap k) e (P z):=
    unitPhysicalPacked_partial swap he k
  cases swap
  · unfold planarSignedSigmaSource
    change K (P z)+(∑k:Fin 2,partialDeriv k (e∘P) z*partialDeriv k (a∘P) z)+
      (if i then partialDeriv 0 (a∘P) z/z 0 else 0)+(if j then partialDeriv 1 (e∘P) z/z 1 else 0)=_
    rw [Fin.sum_univ_two,Dv 0,Dv 1,De 0,De 1]
    change _=K (P z)+((1:ℝ)⁻¹^2*(orbD 0 e (P z)*orbD 0 a (P z))+
      orbD 1 e (P z)*orbD 1 a (P z))+_+_
    norm_num [unitPhysicalPackedIndex]
    rw [show (P z).1=z 0 from rfl,show (P z).2=z 1 from rfl]
  · unfold planarSignedSigmaSource
    change K (P z)+(∑k:Fin 2,partialDeriv k (a∘P) z*partialDeriv k (e∘P) z)+
      (if j then partialDeriv 0 (e∘P) z/z 0 else 0)+(if i then partialDeriv 1 (a∘P) z/z 1 else 0)=_
    rw [Fin.sum_univ_two,Dv 0,Dv 1,De 0,De 1]
    change _=K (P z)+((1:ℝ)⁻¹^2*(orbD 0 e (P z)*orbD 0 a (P z))+
      orbD 1 e (P z)*orbD 1 a (P z))+_+_
    norm_num [unitPhysicalPackedIndex]
    rw [show (P z).1=z 1 from rfl,show (P z).2=z 0 from rfl]
    ring

private theorem unitPhysical_packed_signed_equation (S:Space)(T:GlobalTwist S)
    (i j right north swap:Bool)(c d:ℝ){R:ℝ}
    (hm:UnitPhysicalSignedMargins S i j c d R):
    let P:=unitPhysicalPackedCoords swap
    let v:=(if swap then unitPhysicalLambdaLog S i j right north c d else
      unitPhysicalVLog S i j right north c d)∘P
    let ell:=(if swap then unitPhysicalVLog S i j right north c d else
      unitPhysicalLambdaLog S i j right north c d)∘P
    let u:=S.a∘unitPhysicalChart S i j right north c d∘P
    let Tkin:=twistEnergy S T∘unitPhysicalChart S i j right north c d∘P
    ∀ᵐ z ∂volume.restrict (ball 0 R),Δ u z=
      planarSignedSigmaSource (if swap then j else i) (if swap then i else j) v ell Tkin z:=by
  intro P v ell u Tkin
  let A:=unitPhysicalChart S i j right north c d
  let e:=unitPhysicalLambdaLog S i j right north c d
  let a:=unitPhysicalVLog S i j right north c d
  have hR:0<R:=hm.1
  have eS:ContDiffOn ℝ ∞ e (unitPhysicalSignedBox R):=
    (unitPhysicalLapseFactor_smooth S i j right north c d).contDiffOn.log
      (fun p hp=>(unitPhysical_signed_factor_pos S i j right north c d hm hp).1.ne')
  have aS:ContDiffOn ℝ ∞ a (unitPhysicalSignedBox R):=
    (unitPhysicalAxialFactor_smooth S i j right north c d).contDiffOn.log
      (fun p hp=>(unitPhysical_signed_factor_pos S i j right north c d hm hp).2.ne')
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (euclidean_coordinate_ae_ne_zero_all (0:Fin 2)),
    ae_restrict_of_ae (euclidean_coordinate_ae_ne_zero_all (1:Fin 2))] with z hz hz0 hz1
  have hp:P z∈unitPhysicalSignedBox R:=packed_in_signed_box swap (ball_subset_ball (by linarith : R≤2*R) hz)
  have hp0:(P z).1≠0:=by
    cases swap
    · exact hz0
    · exact hz1
  have hp1:(P z).2≠0:=by
    cases swap
    · exact hz1
    · exact hz0
  have ha:DifferentiableAt ℝ a (P z):=
    (aS.contDiffAt ((unitPhysical_signed_box_open R).mem_nhds hp)).differentiableAt (by simp)
  have he:DifferentiableAt ℝ e (P z):=
    (eS.contDiffAt ((unitPhysical_signed_box_open R).mem_nhds hp)).differentiableAt (by simp)
  calc
    Δ u z=conformalLaplacian 1 (S.a∘A) (P z):=
      by
        exact unitPhysicalPacked_laplacian swap (f:=S.a∘A) (z:=z)
          ((S.a_smooth.comp (unitPhysicalChart_smooth S i j right north c d)).contDiffAt)
    _=unitPhysicalSignedSigmaSource S T i j right north c d (P z):=
      by
        exact unitPhysical_signed_conformal_equation S T i j right north c d hm hp (fun _=>hp0) (fun _=>hp1)
    _=planarSignedSigmaSource (if swap then j else i) (if swap then i else j) v ell Tkin z:=
      by
        exact (packed_sigma_source_eq swap i j a e (twistEnergy S T∘A) z ha he).symm

/-- The actual local signed fields, with the regular logarithms
listed in the order of their divided source slots. -/
structure UnitPhysicalSignedPackedData (R:ℝ)(i j:Bool)(q v ell u Tkin:E₂→ℝ):Prop where
  density_smooth : ContDiffOn ℝ ∞ q (ball 0 (2*R))
  density_positive : ∀z∈ball 0 (2*R),0<q z
  axial_smooth : ContDiffOn ℝ ∞ v (ball 0 (2*R))
  lapse_smooth : ContDiffOn ℝ ∞ ell (ball 0 (2*R))
  sigma_smooth : ContDiff ℝ ∞ u
  log_density_eq : ∀z∈ball 0 (2*R),Real.log (q z)=ell z+v z
  normalX_zero : i=true→∀z∈closedBall 0 R,z 0=0→partialDeriv 0 v z=0
  normalY_zero : j=true→∀z∈closedBall 0 R,z 1=0→partialDeriv 1 ell z=0
  equation : ∀ᵐ z ∂volume.restrict (ball 0 R),Δ u z=planarSignedSigmaSource i j v ell Tkin z

/-- The literal signed fields of any one of the four chart types.
The normal-first order swaps both coordinate and regular-log source
slots, so the only divided term at an ordinary axis is the inward
derivative of the actual regular lapse. -/
theorem unitPhysical_packed_signed_data (S:Space)(T:GlobalTwist S)
    (i j right north swap:Bool)(c d:ℝ){R:ℝ}
    (hm:UnitPhysicalSignedMargins S i j c d R):
    let P:=unitPhysicalPackedCoords swap
    let q:=unitPhysicalQ S i j right north c d∘P
    let v:=(if swap then unitPhysicalLambdaLog S i j right north c d else
      unitPhysicalVLog S i j right north c d)∘P
    let ell:=(if swap then unitPhysicalVLog S i j right north c d else
      unitPhysicalLambdaLog S i j right north c d)∘P
    let u:=S.a∘unitPhysicalChart S i j right north c d∘P
    let Tkin:=twistEnergy S T∘unitPhysicalChart S i j right north c d∘P
    UnitPhysicalSignedPackedData R (if swap then j else i) (if swap then i else j) q v ell u Tkin:=by
  intro P q v ell u Tkin
  have hR:0<R:=hm.1
  let A:=unitPhysicalChart S i j right north c d
  let U:=unitPhysicalLapseFactor S i j right north c d
  let V:=unitPhysicalAxialFactor S i j right north c d
  let e:=unitPhysicalLambdaLog S i j right north c d
  let a:=unitPhysicalVLog S i j right north c d
  have hPos(p:OrbitPlane)(hp:p∈unitPhysicalSignedBox R):0<U p∧0<V p:=
    unitPhysical_signed_factor_pos S i j right north c d hm hp
  have eS:ContDiffOn ℝ ∞ e (unitPhysicalSignedBox R):=
    (unitPhysicalLapseFactor_smooth S i j right north c d).contDiffOn.log
      (fun p hp=>(hPos p hp).1.ne')
  have aS:ContDiffOn ℝ ∞ a (unitPhysicalSignedBox R):=
    (unitPhysicalAxialFactor_smooth S i j right north c d).contDiffOn.log
      (fun p hp=>(hPos p hp).2.ne')
  have eAt(p:OrbitPlane)(hp:p∈unitPhysicalSignedBox R):DifferentiableAt ℝ e p:=
    (eS.contDiffAt ((unitPhysical_signed_box_open R).mem_nhds hp)).differentiableAt (by simp)
  have aAt(p:OrbitPlane)(hp:p∈unitPhysicalSignedBox R):DifferentiableAt ℝ a p:=
    (aS.contDiffAt ((unitPhysical_signed_box_open R).mem_nhds hp)).differentiableAt (by simp)
  have hP:MapsTo P (ball 0 (2*R)) (unitPhysicalSignedBox R):=fun _ hz=>packed_in_signed_box swap hz
  have hsub:closedBall (0:E₂) R⊆ball 0 (2*R):=closedBall_subset_ball (by linarith)
  have hQ:ContDiffOn ℝ ∞ q (ball 0 (2*R)):=
    ((unitPhysicalQ_smooth S i j right north c d).comp P.contDiff).contDiffOn
  have hQpos(z:E₂)(hz:z∈ball 0 (2*R)):0<q z:=
    mul_pos (hPos (P z) (hP hz)).1 (hPos (P z) (hP hz)).2
  have hU:ContDiff ℝ ∞ u:=S.a_smooth.comp
    ((unitPhysicalChart_smooth S i j right north c d).comp P.contDiff)
  have hEa:ContDiffOn ℝ ∞ (e∘P) (ball 0 (2*R)):=
    eS.comp P.contDiff.contDiffOn hP
  have hVa:ContDiffOn ℝ ∞ (a∘P) (ball 0 (2*R)):=
    aS.comp P.contDiff.contDiffOn hP
  have hv:ContDiffOn ℝ ∞ v (ball 0 (2*R)):=by
    cases swap
    · exact hVa
    · exact hEa
  have hell:ContDiffOn ℝ ∞ ell (ball 0 (2*R)):=by
    cases swap
    · exact hEa
    · exact hVa
  have hlog(z:E₂)(hz:z∈ball 0 (2*R)):Real.log (q z)=ell z+v z:=by
    have hpos:=hPos (P z) (hP hz)
    change Real.log (U (P z)*V (P z))=_
    rw [Real.log_mul hpos.1.ne' hpos.2.ne']
    cases swap
    · rfl
    · change _=Real.log (V (P z))+Real.log (U (P z))
      ring
  have hX:(if swap then j else i)=true→∀z∈closedBall 0 R,z 0=0→partialDeriv 0 v z=0:=by
    cases swap
    · intro hi z hz hz0
      have hi':i=true:=hi
      subst i
      have hp:=hP (hsub hz)
      have hV0:0<unitPhysicalAxialFactor S true j right north c d (0,z 1):=by
        simpa [P,V,unitPhysicalPackedCoords_apply,unitPhysicalPackedIndex,hz0] using (hPos (P z) hp).2
      change partialDeriv 0 (a∘unitPhysicalPackedCoords false) z=0
      rw [unitPhysicalPacked_partial false (aAt _ hp)]
      change orbD 0 a (z 0,z 1)=0
      rw [hz0]
      exact unitPhysical_signed_logV_normal_zero S j right north c d hV0
    · intro hj z hz hz0
      have hj':j=true:=hj
      subst j
      have hp:=hP (hsub hz)
      have hL0:0<unitPhysicalLapseFactor S i true right north c d (z 1,0):=by
        simpa [P,unitPhysicalPackedCoords_apply,unitPhysicalPackedIndex,hz0] using (hPos (P z) hp).1
      change partialDeriv 0 (e∘unitPhysicalPackedCoords true) z=0
      rw [unitPhysicalPacked_partial true (eAt _ hp)]
      change orbD 1 e (z 1,z 0)=0
      rw [hz0]
      exact unitPhysical_signed_logLambda_normal_zero S i right north c d hL0
  have hY:(if swap then i else j)=true→∀z∈closedBall 0 R,z 1=0→partialDeriv 1 ell z=0:=by
    cases swap
    · intro hj z hz hz1
      have hj':j=true:=hj
      subst j
      have hp:=hP (hsub hz)
      have hL0:0<unitPhysicalLapseFactor S i true right north c d (z 0,0):=by
        simpa [P,unitPhysicalPackedCoords_apply,unitPhysicalPackedIndex,hz1] using (hPos (P z) hp).1
      change partialDeriv 1 (e∘unitPhysicalPackedCoords false) z=0
      rw [unitPhysicalPacked_partial false (eAt _ hp)]
      change orbD 1 e (z 0,z 1)=0
      rw [hz1]
      exact unitPhysical_signed_logLambda_normal_zero S i right north c d hL0
    · intro hi z hz hz1
      have hi':i=true:=hi
      subst i
      have hp:=hP (hsub hz)
      have hV0:0<unitPhysicalAxialFactor S true j right north c d (0,z 0):=by
        simpa [P,unitPhysicalPackedCoords_apply,unitPhysicalPackedIndex,hz1] using (hPos (P z) hp).2
      change partialDeriv 1 (a∘unitPhysicalPackedCoords true) z=0
      rw [unitPhysicalPacked_partial true (aAt _ hp)]
      change orbD 0 a (z 1,z 0)=0
      rw [hz1]
      exact unitPhysical_signed_logV_normal_zero S j right north c d hV0
  exact ⟨hQ,hQpos,hv,hell,hU,hlog,hX,hY,
    unitPhysical_packed_signed_equation S T i j right north swap c d hm⟩

/-- Replace only by genuine equalities on the open signed disk;
the normal derivatives and scalar weak equation use the same germs. -/
theorem UnitPhysicalSignedPackedData.congr_fields {R:ℝ}{i j:Bool}
    {q v ell u Tkin q' v' ell' u' Tkin':E₂→ℝ}
    (h:UnitPhysicalSignedPackedData R i j q v ell u Tkin)(hR:0<R)
    (hq:EqOn q q' (ball 0 (2*R)))(hv:EqOn v v' (ball 0 (2*R)))
    (he:EqOn ell ell' (ball 0 (2*R)))(hu:u=u')(hT:Tkin=Tkin'):
    UnitPhysicalSignedPackedData R i j q' v' ell' u' Tkin':=by
  subst u'
  subst Tkin'
  have hsub:closedBall (0:E₂) R⊆ball 0 (2*R):=closedBall_subset_ball (by linarith)
  have hdv(z:E₂)(hz:z∈ball 0 (2*R))(k:Fin 2):partialDeriv k v z=partialDeriv k v' z:=by
    have hb:∀ᶠ x in 𝓝 z, x∈ball 0 (2*R):=isOpen_ball.mem_nhds hz
    have H:v=ᶠ[𝓝 z]v':=hb.mono (fun _ hy=>hv hy)
    unfold partialDeriv
    rw [H.fderiv_eq]
  have hde(z:E₂)(hz:z∈ball 0 (2*R))(k:Fin 2):partialDeriv k ell z=partialDeriv k ell' z:=by
    have hb:∀ᶠ x in 𝓝 z, x∈ball 0 (2*R):=isOpen_ball.mem_nhds hz
    have H:ell=ᶠ[𝓝 z]ell':=hb.mono (fun _ hy=>he hy)
    unfold partialDeriv
    rw [H.fderiv_eq]
  refine ⟨h.density_smooth.congr (fun z hz=>(hq hz).symm),
    (fun z hz=>hq hz ▸ h.density_positive z hz),
    h.axial_smooth.congr (fun z hz=>(hv hz).symm),
    h.lapse_smooth.congr (fun z hz=>(he hz).symm),h.sigma_smooth,?_,?_,?_,?_⟩
  · intro z hz
    rw [←hq hz,←hv hz,←he hz]
    exact h.log_density_eq z hz
  · intro hi z hz hz0
    rw [←hdv z (hsub hz) 0]
    exact h.normalX_zero hi z hz hz0
  · intro hj z hz hz1
    rw [←hde z (hsub hz) 1]
    exact h.normalY_zero hj z hz hz1
  · filter_upwards [h.equation,ae_restrict_mem measurableSet_ball] with z hEq hz
    have hz':z∈ball (0:E₂) (2*R):=hsub (ball_subset_closedBall hz)
    rw [hEq]
    unfold planarSignedSigmaSource
    simp_rw [hdv z hz',hde z hz']

/-- Literal corner profile with physical longitudinal coordinate
first, as used by the actual double-radial estimates. -/
theorem cornerPhysical_signed_sigma_data (S:Space)(T:GlobalTwist S)
    (right north:Bool){R:ℝ}(hR:0<R)(hRx:2*R<S.μ*Real.pi)(hRy:2*R≤1/4):
    let q:=cornerPhysicalDensityProfile S right north∘euclideanPlane
    let v:=cornerPhysicalVLog S right north∘euclideanPlane
    let ell:=fun z=>Real.log (q z)-v z
    let u:=S.a∘cornerPhysicalOrbit S right north∘euclideanPlane
    let Tkin:=twistEnergy S T∘cornerPhysicalOrbit S right north∘euclideanPlane
    UnitPhysicalSignedPackedData R true true q v ell u Tkin:=by
  intro q v ell u Tkin
  have hm:UnitPhysicalSignedMargins S true true 0 0 R:=⟨hR,hRx,(show 2*R<Real.pi by linarith [Real.pi_gt_three])⟩
  let P:=unitPhysicalPackedCoords false
  let A:=unitPhysicalChart S true true right north 0 0
  let Q:=unitPhysicalQ S true true right north 0 0∘P
  let V:=unitPhysicalVLog S true true right north 0 0∘P
  let E:=unitPhysicalLambdaLog S true true right north 0 0∘P
  let U:=S.a∘A∘P
  let W:=twistEnergy S T∘A∘P
  have H:UnitPhysicalSignedPackedData R true true Q V E U W:=
    unitPhysical_packed_signed_data S T true true right north false 0 0 hm
  have hA(z:E₂):A (P z)=cornerPhysicalOrbit S right north (euclideanPlane z):=by
    rw [show A=unitPhysicalChart S true true right north 0 0 from rfl,
      unitPhysicalChart_coords,cornerPhysicalOrbit_coords]
    rfl
  have hq:EqOn Q q (ball 0 (2*R)):=fun z _=>unitPhysicalQ_corner S right north 0 0 (P z)
  have hv:EqOn V v (ball 0 (2*R)):=by
    intro z hz
    have hy:|z 1|≤1/4:=
      ((by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z (1:Fin 2) : |z 1|≤‖z‖).trans
        (mem_ball_zero_iff.mp hz).le).trans hRy
    exact (cornerPhysicalVLog_eq S right north 0 0 (p:=euclideanPlane z) hy).symm
  have he:EqOn E ell (ball 0 (2*R)):=by
    intro z hz
    change E z=Real.log (q z)-v z
    rw [←hq hz,←hv hz,H.log_density_eq z hz]
    ring
  have hu:U=u:=funext fun z=>congrArg S.a (hA z)
  have hT:W=Tkin:=funext fun z=>congrArg (twistEnergy S T) (hA z)
  exact H.congr_fields hR hq hv he hu hT

/-- Literal ordinary-axis normal-first profile. The regular lapse
occupies the first divided source slot after the true swap. -/
theorem axisPhysical_signed_sigma_data (S:Space)(T:GlobalTwist S)
    (north:Bool)(c:ℝ){R:ℝ}(hR:0<R)(hc:2*R<c)(hc':c+2*R<S.μ*Real.pi)
    (hRy:2*R≤1/4):
    let q:=axisPhysicalDensityProfile S north c∘euclideanPlane
    let v:=axisPhysicalVLog S north c∘euclideanPlane
    let ell:=fun z=>Real.log (q z)-v z
    let u:=S.a∘axisPhysicalOrbit S north c∘euclideanPlane
    let Tkin:=twistEnergy S T∘axisPhysicalOrbit S north c∘euclideanPlane
    UnitPhysicalSignedPackedData R true false q ell v u Tkin:=by
  intro q v ell u Tkin
  have hm:UnitPhysicalSignedMargins S false true c 0 R:=⟨hR,⟨hc,hc'⟩,(show 2*R<Real.pi by linarith [Real.pi_gt_three])⟩
  let P:=unitPhysicalPackedCoords true
  let A:=unitPhysicalChart S false true false north c 0
  let Q:=unitPhysicalQ S false true false north c 0∘P
  let V:=unitPhysicalVLog S false true false north c 0∘P
  let E:=unitPhysicalLambdaLog S false true false north c 0∘P
  let U:=S.a∘A∘P
  let W:=twistEnergy S T∘A∘P
  have H:UnitPhysicalSignedPackedData R true false Q E V U W:=
    unitPhysical_packed_signed_data S T false true false north true c 0 hm
  have hA(z:E₂):A (P z)=axisPhysicalOrbit S north c (euclideanPlane z):=by
    rw [show A=unitPhysicalChart S false true false north c 0 from rfl,
      unitPhysicalChart_coords,axisPhysicalOrbit_coords]
    rfl
  have hq:EqOn Q q (ball 0 (2*R)):=fun z _=>unitPhysicalQ_axis S false north c 0 (P z)
  have hv:EqOn V v (ball 0 (2*R)):=by
    intro z hz
    have hy:|z 0|≤1/4:=
      ((by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z (0:Fin 2) : |z 0|≤‖z‖).trans
        (mem_ball_zero_iff.mp hz).le).trans hRy
    exact (axisPhysicalVLog_eq S north c (p:=euclideanPlane z) hy).symm
  have he:EqOn E ell (ball 0 (2*R)):=by
    intro z hz
    change E z=Real.log (q z)-v z
    rw [←hq hz,←hv hz,H.log_density_eq z hz]
    ring
  have hu:U=u:=funext fun z=>congrArg S.a (hA z)
  have hT:W=Tkin:=funext fun z=>congrArg (twistEnergy S T) (hA z)
  exact H.congr_fields hR hq he hv hu hT

/-- Literal ordinary-horizon normal-first profile, away from both
angular axes. The cutoff version of the axial logarithm agrees
with its genuine physical germ on the signed disk. -/
theorem horizonPhysical_signed_sigma_data (S:Space)(T:GlobalTwist S)
    (right:Bool){d r0 R:ℝ}(hR:0<R)(hr0:0<r0)
    (hRx:2*R<S.μ*Real.pi)(hRy:2*R≤r0)(hd:r0<d)(hd':d+r0<Real.pi):
    let q:=horizonTranslatedDensity S right d∘euclideanPlane
    let v:=horizonTranslatedVLog S right d r0∘euclideanPlane
    let ell:=fun z=>Real.log (q z)-v z
    let u:=S.a∘horizonTranslatedOrbit S right d∘euclideanPlane
    let Tkin:=twistEnergy S T∘horizonTranslatedOrbit S right d∘euclideanPlane
    UnitPhysicalSignedPackedData R true false q v ell u Tkin:=by
  intro q v ell u Tkin
  have hm:UnitPhysicalSignedMargins S true false 0 d R:=
    ⟨hR,hRx,⟨hRy.trans_lt hd,by linarith⟩⟩
  let P:=unitPhysicalPackedCoords false
  let A:=unitPhysicalChart S true false right false 0 d
  let Q:=unitPhysicalQ S true false right false 0 d∘P
  let V:=unitPhysicalVLog S true false right false 0 d∘P
  let E:=unitPhysicalLambdaLog S true false right false 0 d∘P
  let U:=S.a∘A∘P
  let W:=twistEnergy S T∘A∘P
  have H:UnitPhysicalSignedPackedData R true false Q V E U W:=
    unitPhysical_packed_signed_data S T true false right false false 0 d hm
  have hA(z:E₂):A (P z)=horizonTranslatedOrbit S right d (euclideanPlane z):=by
    rw [show A=unitPhysicalChart S true false right false 0 d from rfl,unitPhysicalChart_coords]
    rfl
  have hq:EqOn Q q (ball 0 (2*R)):=fun z _=>unitPhysicalQ_horizon S right false 0 d (P z)
  have hv:EqOn V v (ball 0 (2*R)):=by
    intro z hz
    have hy:|z 1|≤r0:=
      ((by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z (1:Fin 2) : |z 1|≤‖z‖).trans
        (mem_ball_zero_iff.mp hz).le).trans hRy
    exact (horizonTranslatedVLog_eq S right hr0 (p:=euclideanPlane z) hy).symm
  have he:EqOn E ell (ball 0 (2*R)):=by
    intro z hz
    change E z=Real.log (q z)-v z
    rw [←hq hz,←hv hz,H.log_density_eq z hz]
    ring
  have hu:U=u:=funext fun z=>congrArg S.a (hA z)
  have hT:W=Tkin:=funext fun z=>congrArg (twistEnergy S T) (hA z)
  exact H.congr_fields hR hq hv he hu hT

/-- Literal interior translation of the normal-first physical
meridian. There are no divided normal contributions. -/
theorem interiorPhysical_signed_sigma_data (S:Space)(T:GlobalTwist S)
    (c d:ℝ){R:ℝ}(hR:0<R)(hc:2*R<c)(hc':c+2*R<S.μ*Real.pi)
    (hd:2*R<d)(hd':d+2*R<Real.pi):
    let A:=fun z:E₂=>axisPhysicalOrbit S true c (d+z 0,z 1)
    let q:=fun z=>S.U (A z)*S.V (A z)
    let v:=fun z=>Real.log (S.V (A z))
    let ell:=fun z=>Real.log (q z)-v z
    let u:=S.a∘A
    let Tkin:=twistEnergy S T∘A
    UnitPhysicalSignedPackedData R false false q ell v u Tkin:=by
  intro A q v ell u Tkin
  have hm:UnitPhysicalSignedMargins S false false c d R:=⟨hR,⟨hc,hc'⟩,⟨hd,hd'⟩⟩
  let P:=unitPhysicalPackedCoords true
  let A0:=unitPhysicalChart S false false false true c d
  let Q:=unitPhysicalQ S false false false true c d∘P
  let V:=unitPhysicalVLog S false false false true c d∘P
  let E:=unitPhysicalLambdaLog S false false false true c d∘P
  let U:=S.a∘A0∘P
  let W:=twistEnergy S T∘A0∘P
  have H:UnitPhysicalSignedPackedData R false false Q E V U W:=
    unitPhysical_packed_signed_data S T false false false true true c d hm
  have hA(z:E₂):A0 (P z)=A z:=by
    rw [show A0=unitPhysicalChart S false false false true c d from rfl,unitPhysicalChart_coords]
    change ((c+z 1)/S.μ,d+z 0)=axisPhysicalOrbit S true c (d+z 0,z 1)
    rw [axisPhysicalOrbit_coords]
    rfl
  have hq:EqOn Q q (ball 0 (2*R)):=by
    intro z _
    change unitPhysicalQ S false false false true c d (P z)=S.U (A z)*S.V (A z)
    unfold unitPhysicalQ unitPhysicalLapseFactor unitPhysicalAxialFactor
    rw [show unitPhysicalChart S false false false true c d (P z)=A z from hA z]
    rfl
  have hv:EqOn V v (ball 0 (2*R)):=by
    intro z _
    change unitPhysicalVLog S false false false true c d (P z)=Real.log (S.V (A z))
    unfold unitPhysicalVLog unitPhysicalAxialFactor
    rw [show unitPhysicalChart S false false false true c d (P z)=A z from hA z]
    rfl
  have he:EqOn E ell (ball 0 (2*R)):=by
    intro z hz
    change E z=Real.log (q z)-v z
    rw [←hq hz,←hv hz,H.log_density_eq z hz]
    ring
  have hu:U=u:=funext fun z=>congrArg S.a (hA z)
  have hT:W=Tkin:=funext fun z=>congrArg (twistEnergy S T) (hA z)
  exact H.congr_fields hR hq he hv hu hT

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
