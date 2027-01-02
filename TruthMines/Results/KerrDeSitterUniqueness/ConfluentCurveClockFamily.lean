/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentNariaiMatch
public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentClockOrientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! The physical signed curve supplies genuinely positive radial and
polar speeds on the whole parameter interval, including d=0. The
parameter-dependent clock theorem gives the actual joint clocks. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.FixedSpinAreaLevels.MassBranches.SeparationInverse
variable {Λ J : ℝ} {K : FixedSpinAreaLevels Λ J} {B : K.MassBranches} (S : B.SeparationInverse)

def rawSignedRadius (z:OrbitPlane) : ℝ := S.signedMidpoint z.1-z.1*cos z.2
def signedRadialSpeed (z:OrbitPlane) : ℝ :=
  sqrt ((Λ/3)*(S.rawSignedRadius z-S.signedInner z.1)*
    (S.rawSignedRadius z+S.signedInner z.1+2*S.signedMidpoint z.1))
def signedPolarSpeed (z:OrbitPlane) : ℝ :=
  sqrt (1+(Λ/3)*(S.signedAngular z.1)^2*(cos z.2)^2)

theorem rawSignedRadius_lower (z : OrbitPlane) :
    S.signedMidpoint z.1-|z.1|≤S.rawSignedRadius z := by
  have h : z.1*cos z.2≤|z.1| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
  unfold rawSignedRadius
  linarith

theorem rawSignedRadius_inner_lt {z : OrbitPlane} (hz:z.1∈B.signedDomain) :
    S.signedInner z.1<S.rawSignedRadius z :=
  (S.signedInner_lt_leftmost hz).trans_le (S.rawSignedRadius_lower z)

theorem rawSignedRadius_pos {z : OrbitPlane} (hz:z.1∈B.signedDomain) :
    0<S.rawSignedRadius z := (S.signedInner_pos hz).trans (S.rawSignedRadius_inner_lt hz)

theorem signedMidpoint_pos {d : ℝ} (hd:d∈B.signedDomain) : 0<S.signedMidpoint d := by
  have h:=S.signedInner_lt_leftmost hd
  linarith [S.signedInner_pos hd,abs_nonneg d]

theorem signedRadialSpeed_pos {z : OrbitPlane} (hz:z.1∈B.signedDomain) :
    0<S.signedRadialSpeed z := by
  unfold signedRadialSpeed
  apply sqrt_pos.mpr
  exact mul_pos (mul_pos (by positivity [K.lambdaPos]) (sub_pos.mpr (S.rawSignedRadius_inner_lt hz)))
    (by linarith [S.rawSignedRadius_pos hz,S.signedInner_pos hz,S.signedMidpoint_pos hz])

theorem signedPolarSpeed_pos (z:OrbitPlane) : 0<S.signedPolarSpeed z := by
  unfold signedPolarSpeed
  positivity [K.lambdaPos]

theorem rawSignedRadius_smooth :
    ContDiffOn ℝ ∞ S.rawSignedRadius (B.signedDomain×ˢ (univ:Set ℝ)) := by
  have hs : ContDiffOn ℝ ∞ (fun z:OrbitPlane=>S.signedMidpoint z.1) (B.signedDomain×ˢ (univ:Set ℝ)) := S.signed_curves_smooth.2.1.comp contDiff_fst.contDiffOn
    (fun _ hz=>hz.1)
  exact hs.sub (contDiff_fst.mul (contDiff_cos.comp contDiff_snd)).contDiffOn

theorem signedRadialSpeed_smooth :
    ContDiffOn ℝ ∞ S.signedRadialSpeed (B.signedDomain×ˢ (univ:Set ℝ)) := by
  have hr := S.rawSignedRadius_smooth
  have hi : ContDiffOn ℝ ∞ (fun z:OrbitPlane=>S.signedInner z.1) (B.signedDomain×ˢ (univ:Set ℝ)) := S.signed_curves_smooth.2.2.1.comp contDiff_fst.contDiffOn (fun _ hz=>hz.1)
  have hs : ContDiffOn ℝ ∞ (fun z:OrbitPlane=>S.signedMidpoint z.1) (B.signedDomain×ˢ (univ:Set ℝ)) := S.signed_curves_smooth.2.1.comp contDiff_fst.contDiffOn (fun _ hz=>hz.1)
  refine ((contDiffOn_const.mul (hr.sub hi)).mul ((hr.add hi).add (contDiffOn_const.mul hs))).sqrt ?_
  intro z hz
  exact (mul_pos (mul_pos (by positivity [K.lambdaPos]) (sub_pos.mpr (S.rawSignedRadius_inner_lt hz.1)))
    (by linarith [S.rawSignedRadius_pos hz.1,S.signedInner_pos hz.1,S.signedMidpoint_pos hz.1])).ne'

theorem signedPolarSpeed_smooth :
    ContDiffOn ℝ ∞ S.signedPolarSpeed (B.signedDomain×ˢ (univ:Set ℝ)) := by
  have ha : ContDiffOn ℝ ∞ (fun z:OrbitPlane=>S.signedAngular z.1) (B.signedDomain×ˢ (univ:Set ℝ)) := S.signed_curves_smooth.2.2.2.1.comp contDiff_fst.contDiffOn (fun _ hz=>hz.1)
  exact (contDiffOn_const.add ((contDiffOn_const.mul (ha.pow 2)).mul
    ((contDiff_cos.comp contDiff_snd).pow 2).contDiffOn)).sqrt (fun z _=>by positivity [K.lambdaPos])

theorem radialSpeed_even_zero (d t:ℝ) : S.signedRadialSpeed (d,-t)=S.signedRadialSpeed (d,t) := by
  simp [signedRadialSpeed,rawSignedRadius]
theorem radialSpeed_even_pi (d t:ℝ) : S.signedRadialSpeed (d,2*π-t)=S.signedRadialSpeed (d,t) := by
  simp [signedRadialSpeed,rawSignedRadius,cos_two_pi_sub]
theorem polarSpeed_even_zero (d t:ℝ) : S.signedPolarSpeed (d,-t)=S.signedPolarSpeed (d,t) := by
  simp [signedPolarSpeed]
theorem polarSpeed_even_pi (d t:ℝ) : S.signedPolarSpeed (d,2*π-t)=S.signedPolarSpeed (d,t) := by
  simp [signedPolarSpeed,cos_two_pi_sub]

structure CurveClockFamily where
  mR : ℝ→ℝ
  MR : ℝ→ℝ
  mP : ℝ→ℝ
  MP : ℝ→ℝ
  radial : ∀d,Clock (fun x=>extendedClockSpeed B.signedDomain S.signedRadialSpeed (d,x)) (mR d) (MR d)
  polar : ∀d,Clock (fun x=>extendedClockSpeed B.signedDomain S.signedPolarSpeed (d,x)) (mP d) (MP d)

theorem curveClockFamily_exists : Nonempty S.CurveClockFamily := by
  obtain ⟨mr,Mr,⟨cr⟩⟩:=exists_parametric_clocks S.signedRadialSpeed_smooth
    (fun _ hz=>S.signedRadialSpeed_pos hz.1)
    (fun d _ t=>S.radialSpeed_even_zero d t) (fun d _ t=>S.radialSpeed_even_pi d t)
  obtain ⟨mp,Mp,⟨cp⟩⟩:=exists_parametric_clocks S.signedPolarSpeed_smooth
    (fun z _=>S.signedPolarSpeed_pos z)
    (fun d _ t=>S.polarSpeed_even_zero d t) (fun d _ t=>S.polarSpeed_even_pi d t)
  exact ⟨⟨mr,Mr,mp,Mp,cr,cp⟩⟩

private theorem extendedClock_smooth_data {f : OrbitPlane→ℝ} {m M:ℝ→ℝ}
    (C:∀d,Clock (fun x=>extendedClockSpeed B.signedDomain f (d,x)) (m d) (M d))
    (hf:ContDiffOn ℝ ∞ f (B.signedDomain×ˢ (univ:Set ℝ)))
    (hp:∀z∈B.signedDomain×ˢ (univ:Set ℝ),0<f z)
    (he:∀d∈B.signedDomain,∀x,f (d,-x)=f (d,x))
    (hr:∀d∈B.signedDomain,∀x,f (d,2*π-x)=f (d,x)) :
    ContDiffOn ℝ ∞ (parametricClockScale C) B.signedDomain ∧
      ContDiffOn ℝ ∞ (parametricClockAngle C) (B.signedDomain×ˢ (univ:Set ℝ)) ∧
      ContDiffOn ℝ ∞ (parametricClockQuot C) (B.signedDomain×ˢ (univ:Set ℝ)) ∧
      ∀z∈B.signedDomain×ˢ (univ:Set ℝ),0<parametricClockQuot C z := by
  have hI : IsOpen B.signedDomain := isOpen_Ioo
  have hs:=extendedClockSpeed_on hf
  have hspos(z:OrbitPlane)(hz:z∈B.signedDomain×ˢ (univ:Set ℝ)):
      0<extendedClockSpeed B.signedDomain f z := by
    simpa [extendedClockSpeed,hz.1] using hp z hz
  have hse(d:ℝ)(hd:d∈B.signedDomain)(x:ℝ):
      extendedClockSpeed B.signedDomain f (d,-x)=extendedClockSpeed B.signedDomain f (d,x) := by
    simp [extendedClockSpeed,hd,he d hd x]
  have hsr(d:ℝ)(hd:d∈B.signedDomain)(x:ℝ):
      extendedClockSpeed B.signedDomain f (d,2*π-x)=extendedClockSpeed B.signedDomain f (d,x) := by
    simp [extendedClockSpeed,hd,hr d hd x]
  exact ⟨parametricClockScale_smooth C hI hs hspos,
    parametricClockAngle_smooth C hI hs hspos,
    parametricClockQuot_smooth C hI hs hspos hse hsr,
    fun _ hz=>parametricClockQuot_positive C hz.1 hspos hse hsr⟩

namespace CurveClockFamily
variable {S} (C:S.CurveClockFamily)

def radialScale : ℝ→ℝ := parametricClockScale C.radial
def polarScale : ℝ→ℝ := parametricClockScale C.polar
def radialAngle : OrbitPlane→ℝ := parametricClockAngle C.radial
def polarAngle : OrbitPlane→ℝ := parametricClockAngle C.polar
def radialQuot : OrbitPlane→ℝ := parametricClockQuot C.radial
def polarQuot : OrbitPlane→ℝ := parametricClockQuot C.polar

theorem radial_data :
    ContDiffOn ℝ ∞ C.radialScale B.signedDomain ∧
      ContDiffOn ℝ ∞ C.radialAngle (B.signedDomain×ˢ (univ:Set ℝ)) ∧
      ContDiffOn ℝ ∞ C.radialQuot (B.signedDomain×ˢ (univ:Set ℝ)) ∧
      ∀z∈B.signedDomain×ˢ (univ:Set ℝ),0<C.radialQuot z :=
  extendedClock_smooth_data C.radial S.signedRadialSpeed_smooth
    (fun _ hz=>S.signedRadialSpeed_pos hz.1)
    (fun d _ t=>S.radialSpeed_even_zero d t) (fun d _ t=>S.radialSpeed_even_pi d t)

theorem polar_data :
    ContDiffOn ℝ ∞ C.polarScale B.signedDomain ∧
      ContDiffOn ℝ ∞ C.polarAngle (B.signedDomain×ˢ (univ:Set ℝ)) ∧
      ContDiffOn ℝ ∞ C.polarQuot (B.signedDomain×ˢ (univ:Set ℝ)) ∧
      ∀z∈B.signedDomain×ˢ (univ:Set ℝ),0<C.polarQuot z :=
  extendedClock_smooth_data C.polar S.signedPolarSpeed_smooth
    (fun z _=>S.signedPolarSpeed_pos z)
    (fun d _ t=>S.polarSpeed_even_zero d t) (fun d _ t=>S.polarSpeed_even_pi d t)

theorem radialScale_pos (d:ℝ) : 0<C.radialScale d := clockScale_pos (C.radial d)
theorem polarScale_pos (d:ℝ) : 0<C.polarScale d := clockScale_pos (C.polar d)

def radialValue (z:OrbitPlane) : ℝ := S.rawSignedRadius (z.1,C.radialAngle z)
def polarValue (z:OrbitPlane) : ℝ := cos (C.polarAngle z)

theorem radialValue_pos {z:OrbitPlane} (hz:z.1∈B.signedDomain) : 0<C.radialValue z :=
  S.rawSignedRadius_pos (z:=(z.1,C.radialAngle z)) hz

theorem radialValue_smooth :
    ContDiffOn ℝ ∞ C.radialValue (B.signedDomain×ˢ (univ:Set ℝ)) :=
  S.rawSignedRadius_smooth.comp (contDiff_fst.contDiffOn.prodMk C.radial_data.2.1)
    (fun _ hz=>⟨hz.1,mem_univ _⟩)

theorem polarValue_smooth :
    ContDiffOn ℝ ∞ C.polarValue (B.signedDomain×ˢ (univ:Set ℝ)) :=
  contDiff_cos.comp_contDiffOn C.polar_data.2.1

theorem polarQuot_factor {z:OrbitPlane} (hz:z.1∈B.signedDomain) :
    sin (C.polarAngle z)=sin z.2*C.polarQuot z :=
  clockSineQuot_factor (C.polar z.1)
    (fun t=>by simp [extendedClockSpeed,hz,S.polarSpeed_even_zero])
    (fun t=>by simp [extendedClockSpeed,hz,S.polarSpeed_even_pi]) z.2

theorem polarQuot_sq {z:OrbitPlane} (hz:z.1∈B.signedDomain) :
    (sin z.2)^2*(C.polarQuot z)^2=1-(C.polarValue z)^2 := by
  rw [←mul_pow,←C.polarQuot_factor hz]
  unfold polarValue
  linarith [sin_sq_add_cos_sq (C.polarAngle z)]

theorem radialQuot_factor {z:OrbitPlane} (hz:z.1∈B.signedDomain) :
    sin (C.radialAngle z)=sin z.2*C.radialQuot z :=
  clockSineQuot_factor (C.radial z.1)
    (fun t=>by simp [extendedClockSpeed,hz,S.radialSpeed_even_zero])
    (fun t=>by simp [extendedClockSpeed,hz,S.radialSpeed_even_pi]) z.2

def inverseModulus (d:ℝ) : ℝ := C.polarScale d/C.radialScale d
theorem inverseModulus_pos (d:ℝ) : 0<C.inverseModulus d :=
  div_pos (C.polarScale_pos d) (C.radialScale_pos d)
theorem inverseModulus_smooth : ContDiffOn ℝ ∞ C.inverseModulus B.signedDomain :=
  C.polar_data.1.div C.radial_data.1 (fun d _=>(C.radialScale_pos d).ne')

end CurveClockFamily
end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.FixedSpinAreaLevels.MassBranches.SeparationInverse
end
