/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentRawModelProfiles
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationIsometryArea
import Mathlib.Tactic

/-! Actual evaluation of the smooth raw fields in the native model charts.
The omitted lapse factor is |d| for a distinct horizon pair, and the
inverse square root of the radial factor at confluence. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Real
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.FixedSpinAreaLevels.MassBranches.SeparationInverse.CurveClockFamily
variable {Λ J : ℝ} {K : FixedSpinAreaLevels Λ J} {B : K.MassBranches}
variable {S:B.SeparationInverse} (C:S.CurveClockFamily)

def signedKerrPoint (d:ℝ) (p:OrbitPlane) : OrbitPlane :=
  if 0<d then p else HorizonReversal.orbitRev p

theorem signedKerrPoint_snd (d:ℝ) (p:OrbitPlane) : (signedKerrPoint d p).2=p.2 := by
  by_cases h:0<d <;> simp [signedKerrPoint,h,HorizonReversal.orbitRev]

theorem raw_kerr_profiles (P:SubextremalKerrDeSitterParams)
    (R:RadialClock P) (D:Kerr.AngleClock P)
    {d:ℝ} (hd:d∈B.signedDomain) (hne:d≠0)
    (hl:P.Λ=Λ) (hM:P.M=S.signedKerrMass d) (ha:P.a^2=(S.signedAngular d)^2)
    (hm:P.r_m=S.signedInner d)
    (hb:P.r_b=S.signedMidpoint d-|d|) (hc:P.r_c=S.signedMidpoint d+|d|) :
    C.inverseModulus d=(Kerr.μ P R D)⁻¹ ∧ ∀p:OrbitPlane,
    let q:=signedKerrPoint d p
    |d| *C.rawUHat (d,p)=Kerr.u₀ P R D q ∧
    C.rawV (d,p)=Kerr.v₀ P R D q ∧
    C.rawConformal (d,p)=Kerr.a P R D q ∧
    Kerr.komarPrimitive (C.rawR (d,p)) (C.rawSpin (d,p)) (C.rawU (d,p)) =
      Kerr.komarPrimitive (Kerr.r P R q) P.a (Kerr.u P D q) := by
  have H : C.radialScale d=clockScale R ∧ ∀p:OrbitPlane,
      C.rawR (d,p)=Kerr.r P R (signedKerrPoint d p) ∧
      |d| *C.rawRadialHat (d,p)=Radial.rootQuot P R (signedKerrPoint d p).1 := by
    rcases lt_or_gt_of_ne hne with hn|hp
    · have e:=C.radial_negative_match P R hd hn hl hm
        (by rw [hb,abs_of_neg hn]; ring) (by rw [hc,abs_of_neg hn]; ring)
      refine ⟨e.1,fun p=>?_⟩
      simpa [rawR,rawRadialHat,Kerr.r,signedKerrPoint,not_lt.mpr hn.le,
        HorizonReversal.orbitRev,abs_of_neg hn] using e.2 p.1
    · have e:=C.radial_positive_match P R hd hp hl hm
        (by simpa [abs_of_pos hp] using hb) (by simpa [abs_of_pos hp] using hc)
      refine ⟨e.1,fun p=>?_⟩
      simpa [rawR,rawRadialHat,Kerr.r,signedKerrPoint,hp,abs_of_pos hp] using e.2 p.1
  obtain ⟨hscale,hpolar⟩:=C.polar_kerr_match P D hd hl ha
  refine ⟨?_,fun p=>?_⟩
  · rw [inverseModulus,H.1,hscale,Kerr.μ,inv_div]
  let q:=signedKerrPoint d p
  have hq:q.2=p.2:=signedKerrPoint_snd d p
  obtain ⟨hr,hhat⟩:=H.2 p
  change C.rawR (d,p)=Kerr.r P R q at hr
  change |d| *C.rawRadialHat (d,p)=Radial.rootQuot P R q.1 at hhat
  have hu:C.rawU (d,p)=Kerr.u P D q := by
    change C.polarValue (d,p.2)=Polar.u D q.2
    rw [hq]; exact (hpolar p.2).1
  have hquot:C.rawPolarQuot (d,p)=Polar.quotient D q.2 := by
    rw [hq]; exact (hpolar p.2).2
  have hspin:(C.rawSpin (d,p))^2=P.a^2 := ha.symm
  have hxi:C.rawXi (d,p)=Kerr.xi P := by
    unfold rawXi Kerr.xi kdsXiScalar
    rw [hl,hspin]
  have hsum:C.rawRadiusSum (d,p)=Kerr.R P R q := by
    unfold rawRadiusSum Kerr.R
    rw [hr,hspin]
  have hsig:C.rawSigma (d,p)=Kerr.sig P R D q := by
    unfold rawSigma Kerr.sig
    rw [hr,hu,hspin]
  have hdu:C.rawDeltaU (d,p)=Kerr.Δu P D q := by
    unfold rawDeltaU Kerr.Δu Polar.δ
    change 1+Λ/3*C.rawSpin (d,p)^2*C.rawU (d,p)^2 =
      1+(P.Λ/3)*P.a^2*(Kerr.u P D q)^2
    rw [hu,hspin,hl]
  have hdr:C.rawDeltaR (d,p)=Kerr.Δr P R q := by
    unfold rawDeltaR Kerr.Δr kdsDeltaRScalar
    rw [hM,hl,hr,hspin]
  have hA:C.rawA (d,p)=Kerr.A P R D q := by
    unfold rawA Kerr.A
    rw [hsum,hdu,hspin,hu,hdr]
  refine ⟨?_,?_,?_,?_⟩
  · unfold rawUHat Kerr.u₀
    rw [hdu,hsig,hxi,hA,←hhat]
    ring
  · unfold rawV Kerr.v₀
    rw [hquot,hA,hxi,hsig]
  · unfold rawConformal Kerr.a
    rw [hscale,hsig]
  · unfold Kerr.komarPrimitive
    rw [hr,hu,hspin]

theorem raw_nariai_profiles (Q:KerrNariaiParams) (D:Nariai.AngleClock Q)
    (hl:Q.Λ=Λ) (hj:Q.komarAngularMomentum=|J|) :
    C.inverseModulus 0=(Nariai.μ Q D)⁻¹ ∧ ∀p:OrbitPlane,
    (sqrt (Nariai.factorB Q))⁻¹*C.rawUHat (0,p)=Nariai.u₀ Q D p ∧
    C.rawV (0,p)=Nariai.v₀ Q D p ∧
    C.rawConformal (0,p)=Nariai.a Q D p ∧
    Kerr.komarPrimitive (C.rawR (0,p)) (C.rawSpin (0,p)) (C.rawU (0,p)) =
      Kerr.komarPrimitive (sqrt (Nariai.radiusSq Q)) (Q.s_p*sqrt (Nariai.radiusSq Q)) (Polar.u D p.2) := by
  obtain ⟨hmid,ha,hxi0,_⟩:=S.nariai_match Q hl hj
  obtain ⟨hrs,hradial⟩:=C.nariai_radial_match Q hl hj
  obtain ⟨hps,hpolar⟩:=C.nariai_polar_match Q D hl hj
  have hrr:sqrt (Nariai.radiusSq Q)^2=Nariai.radiusSq Q:=sq_sqrt (Nariai.radiusSq_pos Q).le
  have hB:=sqrt_pos.mpr (Nariai.factorB_pos Q)
  refine ⟨?_,fun p=>?_⟩
  · rw [inverseModulus,hrs,hps,Nariai.μ,inv_inv,div_inv_eq_mul]
  have hr:C.rawR (0,p)=sqrt (Nariai.radiusSq Q):=(hradial p.1).1
  have hhat:C.rawRadialHat (0,p)=sqrt (Nariai.factorB Q):=(hradial p.1).2
  have hu:C.rawU (0,p)=Polar.u D p.2:=(hpolar p.2).1
  have hquot:C.rawPolarQuot (0,p)=Polar.quotient D p.2:=(hpolar p.2).2
  have hspin:(C.rawSpin (0,p))^2=Q.s_p^2*Nariai.radiusSq Q:=ha
  have hxi:C.rawXi (0,p)=Nariai.xi Q:=hxi0
  have hsum:C.rawRadiusSum (0,p)=Nariai.R Q := by
    unfold rawRadiusSum Nariai.R Nariai.spinSq
    rw [hr,hrr,hspin]
    ring
  have hsig:C.rawSigma (0,p)=Nariai.sig Q D p.2 := by
    unfold rawSigma Nariai.sig Nariai.spinSq Nariai.u
    rw [hr,hrr,hspin,hu]
    ring
  have hdu:C.rawDeltaU (0,p)=Nariai.Δu Q D p.2 := by
    unfold rawDeltaU Nariai.Δu Polar.δ
    rw [hspin,hu]
    have e:Λ/3*Nariai.radiusSq Q=Nariai.polConst Q := by
      unfold Nariai.radiusSq Nariai.polConst
      rw [hl]
      have hp := K.lambdaPos.ne'
      have hd:3+Nariai.spinSq Q≠0 := by unfold Nariai.spinSq; positivity
      field_simp [hp,hd]
    calc
      _ = 1+(Λ/3*Nariai.radiusSq Q)*Q.s_p^2*(Polar.u D p.2)^2 := by ring
      _ = 1+Nariai.polConst Q*Q.s_p^2*(Polar.u D p.2)^2 := congrArg (fun c:ℝ=>1+c*Q.s_p^2*(Polar.u D p.2)^2) e
  have hdr:C.rawDeltaR (0,p)=0 := by
    unfold rawDeltaR rawSpin
    rw [S.signed_quartic_factor B.signedDomain_zero,hr,←hmid]
    ring
  have hA:C.rawA (0,p)=(Nariai.R Q)^2*Nariai.Δu Q D p.2 := by
    unfold rawA
    rw [hsum,hdu,hdr,mul_zero,sub_zero]
  have hAs:sqrt (C.rawA (0,p))=Nariai.R Q*sqrt (Nariai.Δu Q D p.2) := by
    rw [hA,sqrt_mul (sq_nonneg _),sqrt_sq (Nariai.R_pos Q).le]
  refine ⟨?_,?_,?_,?_⟩
  · unfold rawUHat Nariai.u₀ Nariai.uP
    rw [hhat,hdu,hsig,hxi,hAs]
    have hdu0:=sqrt_pos.mpr (Nariai.Δu_pos Q D p.2)
    have hxi0:=Nariai.xi_pos Q
    have hR:=Nariai.R_pos Q
    field_simp [hB.ne',hdu0.ne',hxi0.ne',hR.ne']
  · unfold rawV Nariai.v₀ Nariai.vP
    rw [hquot,hAs,hxi,hsig]
    ring
  · unfold rawConformal Nariai.a Nariai.aP
    rw [hps,hsig]
  · unfold Kerr.komarPrimitive
    rw [hr,hu,hspin,mul_pow,hrr]

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.FixedSpinAreaLevels.MassBranches.SeparationInverse.CurveClockFamily
end
