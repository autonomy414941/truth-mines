/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerFullPhysicalCV
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-! # The exact physical image of the full logarithmic corner tail

The true physical map sends the closed angular sector and a
logarithmic time half-line exactly onto the corresponding closed
quadrant punctured at the physical corner, with outer radius
r₀ exp(-T₀). The reverse map is constructed using the positive
actual radius and the ordinary inverse cosine. The two regular
edges and the outer radius are included; the corner itself is
excluded. No assertion concerning other collars is made.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def logCornerPhysicalTailDomain (T₀:ℝ):Set E₂:=
  {z|T₀≤z 0∧z 1∈Icc (0:ℝ) (Real.pi/2)}

def logCornerSignedPhysicalX (S:Space)(left:Bool)(x:E₂):ℝ:=
  logCornerSign left*(x 0-S.μ*logCornerSide left)

def logCornerSignedPhysicalY (north:Bool)(x:E₂):ℝ:=
  logCornerSign north*(x 1-logCornerSide north)

def logCornerPhysicalQuarterRegion (S:Space)(left north:Bool)(r0 T₀:ℝ):Set E₂:=
  {x|let X:=logCornerSignedPhysicalX S left x
     let Y:=logCornerSignedPhysicalY north x
     0≤X∧0≤Y∧0<X^2+Y^2∧X^2+Y^2≤(r0*Real.exp (-T₀))^2}

theorem logCornerPhysicalTailDomain_measurable (T₀:ℝ):
    MeasurableSet (logCornerPhysicalTailDomain T₀):=by
  change MeasurableSet (((fun z:E₂=>z 0) ⁻¹' Ici T₀)∩((fun z:E₂=>z 1) ⁻¹' Icc 0 (Real.pi/2)))
  exact ((EuclideanSpace.proj (0:Fin 2)).continuous.measurable measurableSet_Ici).inter
    ((EuclideanSpace.proj (1:Fin 2)).continuous.measurable measurableSet_Icc)

theorem logCornerPhysicalTailDomain_subset (T₀:ℝ):
    logCornerPhysicalTailDomain T₀⊆logCornerFullSector:=fun _ h=>h.2

private theorem logCornerSignedPhysicalX_continuous (S:Space)(left:Bool):
    Continuous (logCornerSignedPhysicalX S left):=
  continuous_const.mul ((EuclideanSpace.proj (0:Fin 2)).continuous.sub continuous_const)

private theorem logCornerSignedPhysicalY_continuous (north:Bool):
    Continuous (logCornerSignedPhysicalY north):=
  continuous_const.mul ((EuclideanSpace.proj (1:Fin 2)).continuous.sub continuous_const)

theorem logCornerPhysicalQuarterRegion_measurable (S:Space)(left north:Bool)(r0 T₀:ℝ):
    MeasurableSet (logCornerPhysicalQuarterRegion S left north r0 T₀):=by
  let X:=logCornerSignedPhysicalX S left
  let Y:=logCornerSignedPhysicalY north
  let R:=fun x=>X x^2+Y x^2
  have hc:Continuous R:=((logCornerSignedPhysicalX_continuous S left).pow 2).add
    ((logCornerSignedPhysicalY_continuous north).pow 2)
  change MeasurableSet ((X⁻¹' Ici 0)∩((Y⁻¹' Ici 0)∩((R⁻¹' Ioi 0)∩(R⁻¹' Iic ((r0*Real.exp (-T₀))^2)))))
  exact ((logCornerSignedPhysicalX_continuous S left).measurable measurableSet_Ici).inter
    (((logCornerSignedPhysicalY_continuous north).measurable measurableSet_Ici).inter
      ((hc.measurable measurableSet_Ioi).inter (hc.measurable measurableSet_Iic)))

theorem logCornerPhysicalMap_signed_offsets (S:Space)(left north:Bool)(r0:ℝ)(z:E₂):
    logCornerSignedPhysicalX S left (logCornerPhysicalMap S left north r0 z)=
      logCornerX r0 (euclideanPlane z)∧
    logCornerSignedPhysicalY north (logCornerPhysicalMap S left north r0 z)=
      logCornerY r0 (euclideanPlane z):=by
  unfold logCornerSignedPhysicalX logCornerSignedPhysicalY
  rw [(logCornerPhysicalMap_coords S left north r0 z).1,
    (logCornerPhysicalMap_coords S left north r0 z).2]
  constructor
  · cases left <;> simp [logCornerSign,logCornerSide]
  · cases north <;> simp [logCornerSign,logCornerSide]

/-- The exact physical image, including the two edges and the
outer radius but excluding the corner point itself. -/
theorem logCornerPhysicalMap_tail_image_eq (S:Space)(left north:Bool){r0:ℝ}(hr:0<r0)(T₀:ℝ):
    logCornerPhysicalMap S left north r0 '' logCornerPhysicalTailDomain T₀=
      logCornerPhysicalQuarterRegion S left north r0 T₀:=by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    have H:=logCornerPhysicalMap_signed_offsets S left north r0 z
    change 0≤logCornerSignedPhysicalX S left (logCornerPhysicalMap S left north r0 z)∧
      0≤logCornerSignedPhysicalY north (logCornerPhysicalMap S left north r0 z)∧
      0<(logCornerSignedPhysicalX S left (logCornerPhysicalMap S left north r0 z))^2+
        (logCornerSignedPhysicalY north (logCornerPhysicalMap S left north r0 z))^2∧
      (logCornerSignedPhysicalX S left (logCornerPhysicalMap S left north r0 z))^2+
        (logCornerSignedPhysicalY north (logCornerPhysicalMap S left north r0 z))^2≤
          (r0*Real.exp (-T₀))^2
    rw [H.1,H.2,logCornerRadius_sq]
    have hp:0<logCornerRadius r0 (euclideanPlane z):=logCornerRadius_pos hr _
    have hθ:z 1∈Icc (0:ℝ) (Real.pi/2):=hz.2
    have hcos:0≤Real.cos (z 1):=Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩
    have hsin:0≤Real.sin (z 1):=Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
    have hrad:logCornerRadius r0 (euclideanPlane z)≤r0*Real.exp (-T₀):=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hz.1)) hr.le
    refine ⟨mul_nonneg hp.le hcos,mul_nonneg hp.le hsin,by positivity,?_⟩
    exact pow_le_pow_left₀ hp.le hrad 2
  · intro hx
    let X:=logCornerSignedPhysicalX S left x
    let Y:=logCornerSignedPhysicalY north x
    change 0≤X∧0≤Y∧0<X^2+Y^2∧X^2+Y^2≤(r0*Real.exp (-T₀))^2 at hx
    let r:=Real.sqrt (X^2+Y^2)
    have hrp:0<r:=Real.sqrt_pos.2 hx.2.2.1
    have hr2:r^2=X^2+Y^2:=Real.sq_sqrt hx.2.2.1.le
    have hrle:r≤r0*Real.exp (-T₀):=by
      have H:=Real.sqrt_le_sqrt hx.2.2.2
      rw [Real.sqrt_sq_eq_abs,abs_of_pos (mul_pos hr (Real.exp_pos _))] at H
      exact H
    let t:=Real.log (r0/r)
    have ht:T₀≤t:=by
      have H:=mul_le_mul_of_nonneg_right hrle (Real.exp_pos T₀).le
      rw [Real.exp_neg,show r0*(Real.exp T₀)⁻¹*Real.exp T₀=r0 by
        field_simp [Real.exp_ne_zero]] at H
      exact (Real.le_log_iff_exp_le (div_pos hr hrp)).2 ((le_div_iff₀ hrp).2 (by simpa [mul_comm] using H))
    let θ:=Real.arccos (X/r)
    have hratio:X/r∈Icc (0:ℝ) 1:=by
      refine ⟨div_nonneg hx.1 hrp.le,(div_le_one hrp).2 ?_⟩
      nlinarith only [hr2,hx.1,hrp.le,sq_nonneg Y]
    have hθ:θ∈Icc (0:ℝ) (Real.pi/2):=
      ⟨Real.arccos_nonneg _,Real.arccos_le_pi_div_two.mpr hratio.1⟩
    have hcos:Real.cos θ=X/r:=Real.cos_arccos (by linarith [hratio.1]) hratio.2
    have hs:0≤Real.sin θ:=Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
    have hX:r*Real.cos θ=X:=by rw [hcos];field_simp [hrp.ne']
    have hY:r*Real.sin θ=Y:=by
      apply (sq_eq_sq₀ (mul_nonneg hrp.le hs) hx.2.1).mp
      have E:=congrArg (r^2*·) (Real.sin_sq_add_cos_sq θ)
      have F:=congrArg (·^2) hX
      nlinarith only [E,F,hr2]
    let z:=microscopicEuclidean (t,θ)
    have hz:euclideanPlane z=(t,θ):=microscopicEuclidean_plane _
    have hzD:z∈logCornerPhysicalTailDomain T₀:=by
      change T₀≤z 0∧z 1∈Icc (0:ℝ) (Real.pi/2)
      change T₀≤t∧θ∈Icc (0:ℝ) (Real.pi/2)
      exact ⟨ht,hθ⟩
    have hR:logCornerRadius r0 (euclideanPlane z)=r:=by
      rw [hz]
      change r0*Real.exp (-Real.log (r0/r))=r
      rw [Real.exp_neg,Real.exp_log (div_pos hr hrp)]
      field_simp [hr.ne',hrp.ne']
    have hCX:logCornerX r0 (euclideanPlane z)=X:=by
      unfold logCornerX
      rw [hR,hz]
      exact hX
    have hCY:logCornerY r0 (euclideanPlane z)=Y:=by
      unfold logCornerY
      rw [hR,hz]
      exact hY
    refine ⟨z,hzD,?_⟩
    ext i
    fin_cases i
    · change logCornerPhysicalMap S left north r0 z 0=x 0
      rw [(logCornerPhysicalMap_coords S left north r0 z).1,hCX]
      dsimp [X,logCornerSignedPhysicalX]
      cases left <;> simp [logCornerSign,logCornerSide] <;> ring
    · change logCornerPhysicalMap S left north r0 z 1=x 1
      rw [(logCornerPhysicalMap_coords S left north r0 z).2,hCY]
      dsimp [Y,logCornerSignedPhysicalY]
      cases north <;> simp [logCornerSign,logCornerSide] <;> ring

/-- The specialized physical quarter-region integral is exactly
the corresponding full logarithmic tail integral. -/
theorem logCornerPhysicalQuarterRegion_expThreeSigma_integral (S:Space)(left north:Bool)
    {r0:ℝ}(hr:0<r0)(T₀:ℝ):
    (∫x in logCornerPhysicalQuarterRegion S left north r0 T₀,Real.exp (3*S.a (physicalTargetPoint S x)))=
      ∫z in logCornerPhysicalTailDomain T₀,(logCornerRadius r0 (euclideanPlane z))⁻¹*
        Real.exp (3*logCornerSigma S left north r0 (euclideanPlane z)):=by
  rw [←logCornerPhysicalMap_tail_image_eq S left north hr T₀]
  exact logCornerPhysicalMap_expThreeSigma_integral S left north hr
    (logCornerPhysicalTailDomain_measurable T₀) (logCornerPhysicalTailDomain_subset T₀)

theorem logCornerPhysicalQuarterRegion_expThreeSigma_integrableOn_iff (S:Space)(left north:Bool)
    {r0:ℝ}(hr:0<r0)(T₀:ℝ):
    IntegrableOn (fun x=>Real.exp (3*S.a (physicalTargetPoint S x)))
      (logCornerPhysicalQuarterRegion S left north r0 T₀) volume↔
      IntegrableOn (fun z=>(logCornerRadius r0 (euclideanPlane z))⁻¹*
        Real.exp (3*logCornerSigma S left north r0 (euclideanPlane z)))
        (logCornerPhysicalTailDomain T₀) volume:=by
  rw [←logCornerPhysicalMap_tail_image_eq S left north hr T₀]
  exact logCornerPhysicalMap_expThreeSigma_integrableOn_iff S left north hr
    (logCornerPhysicalTailDomain_measurable T₀) (logCornerPhysicalTailDomain_subset T₀)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
