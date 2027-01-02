/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentCurveClockFamily
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! Actual evaluations of the signed clock family. For d<0 the radial
clock is the true reflected native clock; at zero it is constant speed.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Real
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization

theorem clock_profiles_eq_of_speed_eq {f g:ℝ→ℝ} {m M m' M':ℝ}
    (C:Clock f m M) (D:Clock g m' M') (h:∀x,f x=g x) :
    clockScale C=clockScale D ∧ (∀x,clockAngle C x=clockAngle D x) ∧
      ∀x,clockSineQuot C x=clockSineQuot D x := by
  have e:f=g:=funext h
  subst g
  have hT:=clock_time_unique C D
  have hc:clockScale C=clockScale D := by simp [clockScale,hT]
  have ha (x:ℝ) : clockAngle C x=clockAngle D x := by
    apply C.time.injective
    change C.time (C.time.symm (clockScale C*x))=C.time (D.time.symm (clockScale D*x))
    rw [C.time.apply_symm_apply,hT,D.time.apply_symm_apply,hc]
  exact ⟨hc,ha,fun x=>by simp [clockSineQuot,hc,ha]⟩

namespace FixedSpinAreaLevels.MassBranches.SeparationInverse.CurveClockFamily
variable {Λ J : ℝ} {K : FixedSpinAreaLevels Λ J} {B : K.MassBranches}
variable {S:B.SeparationInverse} (C:S.CurveClockFamily)

def radialRootHat (z:OrbitPlane) : ℝ := C.radialQuot z*S.signedRadialSpeed (z.1,C.radialAngle z)

theorem radialRootHat_pos {z:OrbitPlane} (hz:z.1∈B.signedDomain) :
    0<C.radialRootHat z :=
  mul_pos (C.radial_data.2.2.2 z ⟨hz,mem_univ _⟩) (S.signedRadialSpeed_pos (z:=(z.1,C.radialAngle z)) hz)

theorem radialRootHat_smooth :
    ContDiffOn ℝ ∞ C.radialRootHat (B.signedDomain×ˢ (univ:Set ℝ)) :=
  C.radial_data.2.2.1.mul (S.signedRadialSpeed_smooth.comp
    (contDiff_fst.contDiffOn.prodMk C.radial_data.2.1) (fun _ hz=>⟨hz.1,mem_univ _⟩))

theorem radial_positive_match (P:SubextremalKerrDeSitterParams) (R:RadialClock P)
    {d:ℝ} (hd:d∈B.signedDomain) (_hp:0<d)
    (hl:P.Λ=Λ) (hm:P.r_m=S.signedInner d)
    (hb:P.r_b=S.signedMidpoint d-d) (hc:P.r_c=S.signedMidpoint d+d) :
    C.radialScale d=clockScale R ∧ ∀x,C.radialValue (d,x)=Radial.r P R x ∧
      d*C.radialRootHat (d,x)=Radial.rootQuot P R x := by
  have hspeed(t:ℝ) : extendedClockSpeed B.signedDomain S.signedRadialSpeed (d,t)=Radial.speed P t := by
    simp [extendedClockSpeed,hd,SeparationInverse.signedRadialSpeed,SeparationInverse.rawSignedRadius,
      Radial.speed,angleSpeed,angleR,hl,hm,hb,hc]
    congr 1
    ring
  obtain ⟨hscale,hangle,hquot⟩:=clock_profiles_eq_of_speed_eq (C.radial d) R hspeed
  have ha(x:ℝ):C.radialAngle (d,x)=clockAngle R x := hangle x
  have hq(x:ℝ):C.radialQuot (d,x)=clockSineQuot R x := hquot x
  refine ⟨hscale,fun x=>⟨?_,?_⟩⟩
  · simp [radialValue,SeparationInverse.rawSignedRadius,Radial.r,ha,hb,hc,angleR]
    ring
  · unfold radialRootHat Radial.rootQuot
    simp only [ha,hq]
    have e:=hspeed (clockAngle R x)
    simp only [extendedClockSpeed,hd,ite_true] at e
    rw [e]
    have hsep : (P.r_c-P.r_b)/2=d := by rw [hb,hc]; ring
    rw [hsep]
    ring

theorem radial_negative_match (P:SubextremalKerrDeSitterParams) (R:RadialClock P)
    {d:ℝ} (hd:d∈B.signedDomain) (_hn:d<0)
    (hl:P.Λ=Λ) (hm:P.r_m=S.signedInner d)
    (hb:P.r_b=S.signedMidpoint d+d) (hc:P.r_c=S.signedMidpoint d-d) :
    C.radialScale d=clockScale R ∧ ∀x,C.radialValue (d,x)=Radial.r P R (π-x) ∧
      (-d)*C.radialRootHat (d,x)=Radial.rootQuot P R (π-x) := by
  have hspeed(t:ℝ) : extendedClockSpeed B.signedDomain S.signedRadialSpeed (d,t)=Radial.speed P (π-t) := by
    simp [extendedClockSpeed,hd,SeparationInverse.signedRadialSpeed,SeparationInverse.rawSignedRadius,
      Radial.speed,angleSpeed,angleR,hl,hm,hb,hc,cos_pi_sub]
    congr 1
    ring
  obtain ⟨hscale,hangle,hquot⟩:=clock_reflected_speed_pair R (C.radial d) hspeed
  have ha(x:ℝ):C.radialAngle (d,x)=π-clockAngle R (π-x) := hangle x
  have hq(x:ℝ):C.radialQuot (d,x)=clockSineQuot R (π-x) := hquot x
  refine ⟨hscale,fun x=>⟨?_,?_⟩⟩
  · simp [radialValue,SeparationInverse.rawSignedRadius,Radial.r,ha,hb,hc,angleR,cos_pi_sub]
    ring
  · unfold radialRootHat Radial.rootQuot
    simp only [ha,hq]
    have e:=hspeed (π-clockAngle R (π-x))
    simp only [extendedClockSpeed,hd,ite_true,sub_sub_cancel] at e
    rw [e]
    have hsep : (P.r_c-P.r_b)/2= -d := by rw [hb,hc]; ring
    rw [hsep]
    ring

theorem polar_kerr_match (P:SubextremalKerrDeSitterParams) (D:Kerr.AngleClock P)
    {d:ℝ} (hd:d∈B.signedDomain) (hl:P.Λ=Λ)
    (ha:P.a^2=(S.signedAngular d)^2) :
    C.polarScale d=clockScale D ∧ ∀y,C.polarValue (d,y)=Polar.u D y ∧
      C.polarQuot (d,y)=Polar.quotient D y := by
  have hspeed(t:ℝ) : extendedClockSpeed B.signedDomain S.signedPolarSpeed (d,t)=polarSpeed (P.Λ/3) P.a t := by
    simp [extendedClockSpeed,hd,SeparationInverse.signedPolarSpeed,polarSpeed,hl,ha]
  obtain ⟨hscale,hangle,hquot⟩:=clock_profiles_eq_of_speed_eq (C.polar d) D hspeed
  exact ⟨hscale,fun y=>⟨congrArg cos (hangle y),hquot y⟩⟩

theorem nariai_radial_match (Q:KerrNariaiParams) (hl:Q.Λ=Λ) (hj:Q.komarAngularMomentum=|J|) :
    C.radialScale 0=(sqrt (Nariai.factorB Q))⁻¹ ∧ ∀x,
      C.radialValue (0,x)=sqrt (Nariai.radiusSq Q) ∧ C.radialRootHat (0,x)=sqrt (Nariai.factorB Q) := by
  obtain ⟨hR,ha,hxi,hB⟩:=S.nariai_match Q hl hj
  have hspeed(t:ℝ):extendedClockSpeed B.signedDomain S.signedRadialSpeed (0,t)=sqrt (Nariai.factorB Q) := by
    have h0:=B.signedDomain_zero
    simp [extendedClockSpeed,h0,SeparationInverse.signedRadialSpeed,SeparationInverse.rawSignedRadius,
      show S.signedMidpoint 0+S.signedInner 0+2*S.signedMidpoint 0=
        3*S.signedMidpoint 0+S.signedInner 0 by ring,hB]
  obtain ⟨hT,hscale,hangle,hquot⟩:=clock_constant_speed (C.radial 0)
    (sqrt_pos.mpr (Nariai.factorB_pos Q)) hspeed
  have hq(x:ℝ):C.radialQuot (0,x)=1 := hquot x
  refine ⟨hscale,fun x=>⟨?_,?_⟩⟩
  · simp [radialValue,SeparationInverse.rawSignedRadius,hR]
  · unfold radialRootHat
    rw [hq,one_mul]
    simpa [extendedClockSpeed,B.signedDomain_zero] using hspeed (C.radialAngle (0,x))

theorem nariai_polar_match (Q:KerrNariaiParams) (D:Nariai.AngleClock Q)
    (hl:Q.Λ=Λ) (hj:Q.komarAngularMomentum=|J|) :
    C.polarScale 0=clockScale D ∧ ∀y,
      C.polarValue (0,y)=Polar.u D y ∧ C.polarQuot (0,y)=Polar.quotient D y := by
  obtain ⟨hR,ha,hxi,hB⟩:=S.nariai_match Q hl hj
  have hA : Λ/3*(S.signedAngular 0)^2=Nariai.polConst Q*Q.s_p^2 := by
    rw [ha]
    unfold Nariai.radiusSq Nariai.polConst
    rw [hl]
    have hΛ:=K.lambdaPos
    have hden:3+Nariai.spinSq Q≠0 := by unfold Nariai.spinSq; positivity
    field_simp [hΛ.ne',hden]
  have hspeed(t:ℝ):extendedClockSpeed B.signedDomain S.signedPolarSpeed (0,t)=
      polarSpeed (Nariai.polConst Q) Q.s_p t := by
    simp [extendedClockSpeed,B.signedDomain_zero,SeparationInverse.signedPolarSpeed,polarSpeed,hA]
  obtain ⟨hscale,hangle,hquot⟩:=clock_profiles_eq_of_speed_eq (C.polar 0) D hspeed
  exact ⟨hscale,fun y=>⟨congrArg cos (hangle y),hquot y⟩⟩

end FixedSpinAreaLevels.MassBranches.SeparationInverse.CurveClockFamily
end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
end
