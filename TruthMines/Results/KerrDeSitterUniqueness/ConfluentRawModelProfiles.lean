/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentCurveClockMatch
public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentModelRegularTwist
import all TruthMines.Results.KerrDeSitterUniqueness.RegularTwistProfile
import Mathlib.Tactic

/-! # The true joint raw regular model fields

The singular scalar |d| in the lapse is omitted before taking its
logarithm. All four raw fields are jointly smooth as ordinary functions
on the whole signed interval times the reflected coordinate plane.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization

theorem clock_cos_at_axis {f:ℝ→ℝ} {m M:ℝ} (C:Clock f m M)
    (he:∀x,f (-x)=f x) (hr:∀x,f (2*π-x)=f x) {y:ℝ} (hy:sin y=0) :
    cos (clockAngle C y)=cos y := by
  let F:=fun p:OrbitPlane=>cos (clockAngle C p.2)-cos p.2
  have hF:IsReflectedEven2D F := by
    intro x t
    simp [F,clockAngle_reflect_zero C he,clockAngle_reflect_pi C hr,cos_two_pi_sub]
  exact sub_eq_zero.mp (periodic_axis_zero hF
    (fun x=>by simp [F,clockAngle_zero]) (fun x=>by simp [F,clockAngle_pi]) (0,y) hy)

namespace FixedSpinAreaLevels.MassBranches.SeparationInverse.CurveClockFamily
variable {Λ J : ℝ} {K : FixedSpinAreaLevels Λ J} {B : K.MassBranches}
variable {S:B.SeparationInverse} (C:S.CurveClockFamily)

abbrev CurvePoint := ℝ×OrbitPlane
abbrev jointDomain := B.signedDomain×ˢ (univ:Set OrbitPlane)

def rawR (z:CurvePoint) : ℝ := C.radialValue (z.1,z.2.1)
def rawU (z:CurvePoint) : ℝ := C.polarValue (z.1,z.2.2)
def rawSpin (_C:S.CurveClockFamily) (z:CurvePoint) : ℝ := S.signedAngular z.1
def rawXi (z:CurvePoint) : ℝ := kdsXiScalar Λ (C.rawSpin z)
def rawRadiusSum (z:CurvePoint) : ℝ := (C.rawR z)^2+(C.rawSpin z)^2
def rawSigma (z:CurvePoint) : ℝ := (C.rawR z)^2+(C.rawSpin z)^2*(C.rawU z)^2
def rawDeltaU (z:CurvePoint) : ℝ := 1+(Λ/3)*(C.rawSpin z)^2*(C.rawU z)^2
def rawDeltaR (z:CurvePoint) : ℝ :=
  kdsDeltaRScalar Λ (S.signedKerrMass z.1) (C.rawSpin z) (C.rawR z)
def rawA (z:CurvePoint) : ℝ :=
  (C.rawRadiusSum z)^2*C.rawDeltaU z-(C.rawSpin z)^2*(1-(C.rawU z)^2)*C.rawDeltaR z
def rawRadialHat (z:CurvePoint) : ℝ := C.radialRootHat (z.1,z.2.1)
def rawPolarQuot (z:CurvePoint) : ℝ := C.polarQuot (z.1,z.2.2)

def rawUHat (z:CurvePoint) : ℝ :=
  C.rawRadialHat z*sqrt (C.rawDeltaU z)*sqrt (C.rawSigma z)/
    (C.rawXi z*sqrt (C.rawA z))
def rawV (z:CurvePoint) : ℝ :=
  C.rawPolarQuot z*sqrt (C.rawA z)/(C.rawXi z*sqrt (C.rawSigma z))
def rawConformal (z:CurvePoint) : ℝ := log (C.polarScale z.1*sqrt (C.rawSigma z))
def rawRhoLog (z:CurvePoint) : ℝ := log (C.rawUHat z)+log (C.rawV z)
def rawAxialLog (z:CurvePoint) : ℝ := log (C.rawV z)
def rawZ (z:CurvePoint) : ℝ := polarCosDifference C.polarValue C.polarQuot (z.1,z.2.2)
def rawW (z:CurvePoint) : ℝ :=
  -J*C.rawZ z*(3*(1+(C.rawPolarQuot z)^2)+(sin z.2.2)^2*(C.rawZ z)^2)-
    2*J*(C.rawSpin z)^2*C.rawU z*(C.rawPolarQuot z)^4/C.rawSigma z

def rawFields : Fin 4→CurvePoint→ℝ := ![C.rawRhoLog,C.rawAxialLog,C.rawConformal,C.rawW]

theorem rawR_pos {z:CurvePoint} (hz:z∈jointDomain (B:=B)) : 0<C.rawR z :=
  C.radialValue_pos (z:=(z.1,z.2.1)) hz.1
theorem rawXi_pos (z:CurvePoint) : 0<C.rawXi z := S.signedXi_pos z.1
theorem rawRadiusSum_pos {z:CurvePoint} (hz:z∈jointDomain (B:=B)) : 0<C.rawRadiusSum z :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos (C.rawR_pos hz)) (sq_nonneg _)
theorem rawSigma_pos {z:CurvePoint} (hz:z∈jointDomain (B:=B)) : 0<C.rawSigma z :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos (C.rawR_pos hz)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
theorem rawDeltaU_pos (z:CurvePoint) : 0<C.rawDeltaU z := by
  unfold rawDeltaU
  positivity [K.lambdaPos]

theorem rawA_identity (z:CurvePoint) :
    C.rawA z=C.rawRadiusSum z*C.rawXi z*C.rawSigma z+
      2*S.signedKerrMass z.1*C.rawR z*(C.rawSpin z)^2*(1-(C.rawU z)^2) := by
  unfold rawA rawRadiusSum rawXi rawSigma rawDeltaR rawDeltaU kdsDeltaRScalar kdsXiScalar
  ring

theorem rawA_pos {z:CurvePoint} (hz:z∈jointDomain (B:=B)) : 0<C.rawA z := by
  rw [C.rawA_identity]
  have hM : 0<S.signedKerrMass z.1 := by
    unfold signedKerrMass fixedSpinMass kdsXiScalar
    positivity [S.signedPhysicalMass_pos hz.1,K.lambdaPos]
  have hU : 0≤1-(C.rawU z)^2 := by
    unfold rawU polarValue
    linarith [sin_sq_add_cos_sq (C.polarAngle (z.1,z.2.2)),sq_nonneg (sin (C.polarAngle (z.1,z.2.2)))]
  exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (C.rawRadiusSum_pos hz) (C.rawXi_pos z)) (C.rawSigma_pos hz))
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM.le) (C.rawR_pos hz).le) (sq_nonneg _)) hU)

theorem rawRadialHat_pos {z:CurvePoint} (hz:z∈jointDomain (B:=B)) : 0<C.rawRadialHat z :=
  C.radialRootHat_pos (z:=(z.1,z.2.1)) hz.1
theorem rawPolarQuot_pos {z:CurvePoint} (hz:z∈jointDomain (B:=B)) : 0<C.rawPolarQuot z :=
  C.polar_data.2.2.2 _ ⟨hz.1,mem_univ _⟩

theorem rawUHat_pos {z:CurvePoint} (hz:z∈jointDomain (B:=B)) : 0<C.rawUHat z := by
  unfold rawUHat
  exact div_pos (mul_pos (mul_pos (C.rawRadialHat_pos hz) (sqrt_pos.mpr (C.rawDeltaU_pos z)))
    (sqrt_pos.mpr (C.rawSigma_pos hz))) (mul_pos (C.rawXi_pos z) (sqrt_pos.mpr (C.rawA_pos hz)))

theorem rawV_pos {z:CurvePoint} (hz:z∈jointDomain (B:=B)) : 0<C.rawV z := by
  unfold rawV
  exact div_pos (mul_pos (C.rawPolarQuot_pos hz) (sqrt_pos.mpr (C.rawA_pos hz)))
    (mul_pos (C.rawXi_pos z) (sqrt_pos.mpr (C.rawSigma_pos hz)))

theorem rawR_smooth : ContDiffOn ℝ ∞ C.rawR (jointDomain (B:=B)) :=
  C.radialValue_smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun z:CurvePoint=>(z.1,z.2.1))).contDiffOn
    (fun _ hz=>⟨hz.1,mem_univ _⟩)

theorem rawU_smooth : ContDiffOn ℝ ∞ C.rawU (jointDomain (B:=B)) :=
  C.polarValue_smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun z:CurvePoint=>(z.1,z.2.2))).contDiffOn
    (fun _ hz=>⟨hz.1,mem_univ _⟩)

theorem rawSpin_smooth : ContDiffOn ℝ ∞ C.rawSpin (jointDomain (B:=B)) :=
  S.signed_curves_smooth.2.2.2.1.comp contDiff_fst.contDiffOn (fun _ hz=>hz.1)

theorem rawXi_smooth : ContDiffOn ℝ ∞ C.rawXi (jointDomain (B:=B)) :=
  contDiffOn_const.add (contDiffOn_const.mul (C.rawSpin_smooth.pow 2))

theorem rawRadiusSum_smooth : ContDiffOn ℝ ∞ C.rawRadiusSum (jointDomain (B:=B)) :=
  (C.rawR_smooth.pow 2).add (C.rawSpin_smooth.pow 2)

theorem rawSigma_smooth : ContDiffOn ℝ ∞ C.rawSigma (jointDomain (B:=B)) :=
  (C.rawR_smooth.pow 2).add ((C.rawSpin_smooth.pow 2).mul (C.rawU_smooth.pow 2))

theorem rawDeltaU_smooth : ContDiffOn ℝ ∞ C.rawDeltaU (jointDomain (B:=B)) :=
  contDiffOn_const.add ((contDiffOn_const.mul (C.rawSpin_smooth.pow 2)).mul (C.rawU_smooth.pow 2))

theorem rawDeltaR_smooth : ContDiffOn ℝ ∞ C.rawDeltaR (jointDomain (B:=B)) := by
  have hM : ContDiffOn ℝ ∞ (fun z:CurvePoint=>S.signedKerrMass z.1) (jointDomain (B:=B)) :=
    S.signed_curves_smooth.2.2.2.2.comp contDiff_fst.contDiffOn (fun _ hz=>hz.1)
  exact (C.rawRadiusSum_smooth.mul (contDiffOn_const.sub (contDiffOn_const.mul (C.rawR_smooth.pow 2)))).sub
    ((contDiffOn_const.mul hM).mul C.rawR_smooth)

theorem rawA_smooth : ContDiffOn ℝ ∞ C.rawA (jointDomain (B:=B)) :=
  ((C.rawRadiusSum_smooth.pow 2).mul C.rawDeltaU_smooth).sub
    (((C.rawSpin_smooth.pow 2).mul (contDiffOn_const.sub (C.rawU_smooth.pow 2))).mul C.rawDeltaR_smooth)

theorem rawRadialHat_smooth : ContDiffOn ℝ ∞ C.rawRadialHat (jointDomain (B:=B)) :=
  C.radialRootHat_smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun z:CurvePoint=>(z.1,z.2.1))).contDiffOn
    (fun _ hz=>⟨hz.1,mem_univ _⟩)

theorem rawPolarQuot_smooth : ContDiffOn ℝ ∞ C.rawPolarQuot (jointDomain (B:=B)) :=
  C.polar_data.2.2.1.comp (by fun_prop : ContDiff ℝ ∞ (fun z:CurvePoint=>(z.1,z.2.2))).contDiffOn
    (fun _ hz=>⟨hz.1,mem_univ _⟩)

theorem rawUHat_smooth : ContDiffOn ℝ ∞ C.rawUHat (jointDomain (B:=B)) :=
  ((C.rawRadialHat_smooth.mul (C.rawDeltaU_smooth.sqrt (fun z _=>(C.rawDeltaU_pos z).ne'))).mul
    (C.rawSigma_smooth.sqrt (fun _ hz=>(C.rawSigma_pos hz).ne'))).div
    (C.rawXi_smooth.mul (C.rawA_smooth.sqrt (fun _ hz=>(C.rawA_pos hz).ne')))
    (fun z hz=>mul_ne_zero (C.rawXi_pos z).ne' (sqrt_pos.mpr (C.rawA_pos hz)).ne')

theorem rawV_smooth : ContDiffOn ℝ ∞ C.rawV (jointDomain (B:=B)) :=
  (C.rawPolarQuot_smooth.mul (C.rawA_smooth.sqrt (fun _ hz=>(C.rawA_pos hz).ne'))).div
    (C.rawXi_smooth.mul (C.rawSigma_smooth.sqrt (fun _ hz=>(C.rawSigma_pos hz).ne')))
    (fun z hz=>mul_ne_zero (C.rawXi_pos z).ne' (sqrt_pos.mpr (C.rawSigma_pos hz)).ne')

theorem rawConformal_smooth : ContDiffOn ℝ ∞ C.rawConformal (jointDomain (B:=B)) :=
  ((C.polar_data.1.comp contDiff_fst.contDiffOn (fun _ hz=>hz.1)).mul
    (C.rawSigma_smooth.sqrt (fun _ hz=>(C.rawSigma_pos hz).ne'))).log
    (fun z hz=>mul_ne_zero (C.polarScale_pos z.1).ne' (sqrt_pos.mpr (C.rawSigma_pos hz)).ne')

theorem rawAxialLog_smooth : ContDiffOn ℝ ∞ C.rawAxialLog (jointDomain (B:=B)) :=
  C.rawV_smooth.log (fun _ hz=>(C.rawV_pos hz).ne')

theorem rawRhoLog_smooth : ContDiffOn ℝ ∞ C.rawRhoLog (jointDomain (B:=B)) :=
  (C.rawUHat_smooth.log (fun _ hz=>(C.rawUHat_pos hz).ne')).add C.rawAxialLog_smooth

theorem polarAxis_value {z:OrbitPlane} (hz:z.1∈B.signedDomain) (hy:sin z.2=0) :
    C.polarValue z=cos z.2 :=
  clock_cos_at_axis (C.polar z.1)
    (fun x=>by simp [extendedClockSpeed,hz,S.polarSpeed_even_zero])
    (fun x=>by simp [extendedClockSpeed,hz,S.polarSpeed_even_pi]) hy

theorem rawZ_smooth : ContDiffOn ℝ ∞ C.rawZ (jointDomain (B:=B)) := by
  have hI:IsOpen (B.signedDomain×ˢ (univ:Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have H:ContDiffOn ℝ ∞ (polarCosDifference C.polarValue C.polarQuot) (B.signedDomain×ˢ (univ:Set ℝ)) := by
    intro z hz
    have hn := hI.mem_nhds hz
    exact (polarCosDifference_smoothAt
      (C.polarValue_smooth.contDiffAt hn) (C.polar_data.2.2.1.contDiffAt hn)
      ((show ∀ᶠ w in 𝓝 z,w∈B.signedDomain×ˢ (univ:Set ℝ) from hn).mono
        (fun w hw=>C.polarQuot_sq hw.1)) (C.polarAxis_value hz.1)).contDiffWithinAt
  exact H.comp (by fun_prop : ContDiff ℝ ∞ (fun z:CurvePoint=>(z.1,z.2.2))).contDiffOn (fun _ hz=>⟨hz.1,mem_univ _⟩)

theorem rawW_smooth : ContDiffOn ℝ ∞ C.rawW (jointDomain (B:=B)) := by
  have hs : ContDiffOn ℝ ∞ (fun z:CurvePoint=>sin z.2.2) (jointDomain (B:=B)) :=
    (contDiff_sin.comp contDiff_snd.snd).contDiffOn
  exact ((contDiffOn_const.mul C.rawZ_smooth).mul
    ((contDiffOn_const.mul (contDiffOn_const.add (C.rawPolarQuot_smooth.pow 2))).add
      ((hs.pow 2).mul (C.rawZ_smooth.pow 2)))).sub
    ((((contDiffOn_const.mul (C.rawSpin_smooth.pow 2)).mul C.rawU_smooth).mul
      (C.rawPolarQuot_smooth.pow 4)).div C.rawSigma_smooth (fun _ hz=>(C.rawSigma_pos hz).ne'))

theorem rawFields_joint_smooth (i:Fin 4) :
    ContDiffOn ℝ ∞ (C.rawFields i) (jointDomain (B:=B)) := by
  fin_cases i
  · exact C.rawRhoLog_smooth
  · exact C.rawAxialLog_smooth
  · exact C.rawConformal_smooth
  · exact C.rawW_smooth

theorem rawTwist_factor {d:ℝ} (hd:d∈B.signedDomain) (p:OrbitPlane) :
    -2*J*Kerr.komarPrimitive (C.rawR (d,p)) (C.rawSpin (d,p)) (C.rawU (d,p)) =
      referenceTwist J p+(sin p.2)^4*C.rawW (d,p) := by
  exact confluentTwistW_factor J (fun p=>C.rawR (d,p)) (fun p=>C.rawSpin (d,p))
    (fun p=>C.rawU (d,p)) (fun p=>C.rawPolarQuot (d,p))
    (fun p=>C.polarQuot_sq (z:=(d,p.2)) hd)
    (fun p hp=>C.polarAxis_value (z:=(d,p.2)) hd hp)
    (fun p=>(C.rawSigma_pos (z:=(d,p)) ⟨hd,mem_univ _⟩).ne') p

end FixedSpinAreaLevels.MassBranches.SeparationInverse.CurveClockFamily
end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
end
