/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedMeasure
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicLapseLocalMass
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWeakMollification
public import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-! # Actual angular folding and Euclidean angular reflections

The fold has period twice the strip width. All local coordinate
changes are the actual Lebesgue-measure-preserving affine maps.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Function Filter
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

def angularReflect (e:ℝ) : Plane ≃ᵐ Plane :=
  (microscopicMeasureEquiv.symm.trans (cornerThetaReflectEquiv e)).trans microscopicMeasureEquiv

theorem angularReflect_coords (e:ℝ)(z:Plane) :
    (angularReflect e z) 0=z 0 ∧ (angularReflect e z) 1=2*e-z 1 := by
  constructor <;> rfl

theorem angularReflect_symm (e:ℝ) : (angularReflect e).symm=angularReflect e := by
  ext z i
  rfl

theorem angularReflect_smooth (e:ℝ) : ContDiff ℝ ∞ (angularReflect e : Plane→Plane) :=
  microscopicEuclidean_smooth.comp ((cornerThetaReflect_smooth e).comp euclideanPlane.contDiff)

theorem angularReflect_preserving (e:ℝ) :
    MeasurePreserving (angularReflect e) volume volume :=
  microscopicMeasureEquiv_preserving.comp
    ((cornerThetaReflect_preserving e).comp microscopicMeasureEquiv_preserving.symm)

theorem angularReflect_laplacian (e:ℝ){f:Plane→ℝ}(hf:ContDiff ℝ ∞ f)(z:Plane):
    Laplacian.laplacian (f∘angularReflect e) z=Laplacian.laplacian f (angularReflect e z) := by
  let g:=f∘microscopicEuclidean
  have hg:ContDiff ℝ ∞ g:=hf.comp microscopicEuclidean_smooth
  change Laplacian.laplacian ((g∘cornerThetaReflect e)∘euclideanPlane) z=_
  rw [cornerPacked_laplacian ((hg.comp (cornerThetaReflect_smooth e)).contDiffAt),
    cornerThetaReflect_laplacian e hg.contDiffAt,
    microscopicEuclidean_conformalLaplacian hf]
  rfl

def foldedAngle (ell θ:ℝ):ℝ :=
  let m:ℝ := (2*ell)*Int.fract (θ/(2*ell))
  min m (2*ell-m)

theorem foldedAngle_measurable (ell:ℝ) : Measurable (foldedAngle ell) := by
  have hm : Measurable (fun θ:ℝ => (2*ell)*Int.fract (θ/(2*ell))) :=
    measurable_const.mul (measurable_fract.comp (measurable_id.div_const _))
  exact hm.min (measurable_const.sub hm)

theorem foldedAngle_add_period {ell:ℝ}(h:0<ell)(θ:ℝ)(n:ℤ) :
    foldedAngle ell (θ+(n:ℝ)*(2*ell))=foldedAngle ell θ := by
  have hp : (2*ell)≠0 := by positivity
  have he : (θ+(n:ℝ)*(2*ell))/(2*ell)=θ/(2*ell)+n := by field_simp
  simp only [foldedAngle, he, Int.fract_add_intCast]

theorem foldedAngle_neg (ell θ:ℝ) : foldedAngle ell (-θ)=foldedAngle ell θ := by
  simp only [foldedAngle,neg_div]
  by_cases hz : Int.fract (θ/(2*ell))=0
  · rw [hz,(Int.fract_neg_eq_zero).mpr hz]
  · rw [Int.fract_neg hz]
    have h : 2*ell*(1-Int.fract (θ/(2*ell)))=2*ell-2*ell*Int.fract (θ/(2*ell)) := by ring
    rw [h,sub_sub_cancel,min_comm]

theorem foldedAngle_reflect {ell:ℝ}(h:0<ell)(θ:ℝ) :
    foldedAngle ell (2*ell-θ)=foldedAngle ell θ := by
  have hp:=foldedAngle_add_period h (-θ) 1
  have he : 2*ell-θ = -θ+(1:ℝ)*(2*ell) := by ring
  rw [he]
  simpa only [Int.cast_one] using hp.trans (foldedAngle_neg ell θ)

theorem foldedAngle_principal {ell θ:ℝ}(h:0<ell)(hθ:θ∈Icc 0 ell) :
    foldedAngle ell θ=θ := by
  have hp : 0<2*ell := by linarith
  have hf : Int.fract (θ/(2*ell))=θ/(2*ell) :=
    Int.fract_eq_self.mpr ⟨div_nonneg hθ.1 hp.le,(div_lt_iff₀ hp).mpr (by linarith [hθ.2])⟩
  unfold foldedAngle
  rw [hf, mul_div_cancel₀ _ hp.ne']
  exact min_eq_left (by linarith [hθ.2])

theorem foldedAngle_second {ell θ:ℝ}(h:0<ell)(hθ:θ∈Icc ell (2*ell)) :
    foldedAngle ell θ=2*ell-θ := by
  rw [←foldedAngle_reflect h θ]
  exact foldedAngle_principal h ⟨by linarith [hθ.2],by linarith [hθ.1]⟩

def evenPeriodicFold (ell:ℝ)(v:Plane→ℝ)(z:Plane):ℝ :=
  v (microscopicEuclidean (z 0,foldedAngle ell (z 1)))

theorem evenPeriodicFold_measurable (ell:ℝ){v:Plane→ℝ}(hv:Measurable v) :
    Measurable (evenPeriodicFold ell v) := by
  exact hv.comp (microscopicEuclidean_smooth.continuous.measurable.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable.prodMk
      ((foldedAngle_measurable ell).comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).measurable)))

theorem evenPeriodicFold_principal {ell:ℝ}(h:0<ell)(v:Plane→ℝ)(z:Plane)
    (hz:z 1∈Icc 0 ell) : evenPeriodicFold ell v z=v z := by
  unfold evenPeriodicFold
  rw [foldedAngle_principal h hz]
  exact congrArg v (microscopicEuclidean_leftInv z)

theorem evenPeriodicFold_reflect {ell:ℝ}(h:0<ell)(v:Plane→ℝ)(z:Plane) :
    evenPeriodicFold ell v (angularReflect ell z)=evenPeriodicFold ell v z := by
  unfold evenPeriodicFold
  rw [(angularReflect_coords ell z).1,(angularReflect_coords ell z).2,foldedAngle_reflect h]

theorem evenPeriodicFold_second {ell:ℝ}(h:0<ell)(v:Plane→ℝ)(z:Plane)
    (hz:z 1∈Icc ell (2*ell)) : evenPeriodicFold ell v z=v (angularReflect ell z) := by
  unfold evenPeriodicFold
  rw [foldedAngle_second h hz]
  rfl

theorem evenPeriodicFold_shift {ell:ℝ}(h:0<ell)(v:Plane→ℝ)(z:Plane)(n:ℤ) :
    evenPeriodicFold ell v (horizonAffine 0 ((n:ℝ)*(2*ell)) false z)=evenPeriodicFold ell v z := by
  unfold evenPeriodicFold
  have he:=horizonAffine_coords 0 ((n:ℝ)*(2*ell)) false z
  simp only [Bool.false_eq_true,ite_false,zero_add] at he
  rw [he.1,he.2,add_comm ((n:ℝ)*(2*ell)),foldedAngle_add_period h]

theorem evenPeriodicFold_period {ell:ℝ}(h:0<ell)(v:Plane→ℝ)(z:Plane):
    evenPeriodicFold ell v (z+(2*ell)•stdBasis 1)=evenPeriodicFold ell v z := by
  have he : z+(2*ell)•stdBasis 1=horizonAffine 0 (((1:ℤ):ℝ)*(2*ell)) false z := by
    ext i
    rw [Int.cast_one,one_mul]
    have H:=horizonAffine_coords 0 (2*ell) false z
    fin_cases i
    · change _=(horizonAffine 0 (2*ell) false z) 0
      rw [H.1]
      simp [stdBasis]
    · change _=(horizonAffine 0 (2*ell) false z) 1
      rw [H.2]
      simp [stdBasis,add_comm]
  rw [he]
  exact evenPeriodicFold_shift h v z 1

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
