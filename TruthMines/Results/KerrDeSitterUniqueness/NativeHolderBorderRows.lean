/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEvenHolderAlgebra
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFamilyAxisRates
import Mathlib.Tactic

/-! # The four genuine scalar boundary rows of the bordered map

Both axis conditions are actual point evaluations. Normalization
uses the actual rectangle integral, and the horizon area uses the
actual weighted meridian integral of the pointwise exponential.
All are smooth on the same Banach space as the regular scalar map. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 700000
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology Interval Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "H" => EvenPeriodic2 m α

private theorem weightedMeridian_continuous (x:ℝ)(u:H):
    Continuous (fun y:ℝ=>Real.sin y*u (x,y)):=
  Real.continuous_sin.mul (u.contDiff.continuous.comp (continuous_const.prodMk continuous_id))

def weightedMeridianCLM (x:ℝ):H→L[ℝ]ℝ:=
  ({toFun:=fun u=>∫y in (0:ℝ)..Real.pi,Real.sin y*u (x,y)
    map_add':=by
      intro u v
      change (∫y in (0:ℝ)..Real.pi,Real.sin y*(u+v) (x,y))=_
      simp only [EvenPeriodic2.add_apply,mul_add]
      exact intervalIntegral.integral_add
        ((weightedMeridian_continuous x u).intervalIntegrable _ _)
        ((weightedMeridian_continuous x v).intervalIntegrable _ _)
    map_smul':=by
      intro c u
      change (∫y in (0:ℝ)..Real.pi,Real.sin y*(c•u) (x,y))=_
      simp only [EvenPeriodic2.smul_apply,smul_eq_mul]
      rw [show (fun y=>Real.sin y*(c*u (x,y)))=fun y=>c*(Real.sin y*u (x,y)) by
        funext y;ring,intervalIntegral.integral_const_mul]
      rfl}:H→ₗ[ℝ]ℝ).mkContinuous Real.pi (by
      intro u
      have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=Real.pi)
        (C:=‖u‖) (f:=fun y=>Real.sin y*u (x,y)) (fun y hy=>by
          rw [norm_mul,Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_sin y,Real.sin_le_one y⟩)
            (norm_nonneg (u (x,y)))).trans (by simp only [one_mul];exact u.val.norm_apply_le (x,y)))
      simpa [abs_of_nonneg Real.pi_pos.le,mul_comm] using h)

@[simp] theorem weightedMeridianCLM_apply (x:ℝ)(u:H):
    weightedMeridianCLM x u=∫y in (0:ℝ)..Real.pi,Real.sin y*u (x,y):=rfl

private theorem rectangle_integrable (u:H):IntegrableOn u closedOrbitRect2:=
  u.contDiff.continuous.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

def rectangleIntegralCLM:H→L[ℝ]ℝ:=by
  let μ:=volume.restrict (closedOrbitRect2:Set (ℝ×ℝ))
  letI:IsFiniteMeasure μ:=⟨by
    change (volume.restrict closedOrbitRect2) univ<⊤
    rw [Measure.restrict_apply_univ]
    exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top⟩
  let L:H→ₗ[ℝ]ℝ:=
    { toFun:=fun u=>(∫p in closedOrbitRect2,u p)
      map_add':=by
        intro u v
        change (∫p in closedOrbitRect2,(u+v) p)=_
        simp only [EvenPeriodic2.add_apply]
        exact integral_add (rectangle_integrable u) (rectangle_integrable v)
      map_smul':=by
        intro c u
        change (∫p in closedOrbitRect2,(c•u) p)=_
        simp only [EvenPeriodic2.smul_apply,smul_eq_mul]
        exact integral_const_mul c u }
  refine boundedMap (E₀:=H) (F₀:=ℝ) L (μ.real univ) ?_
  intro u
  have h:=norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun p=>u p)
    (C:=‖u‖) (Eventually.of_forall fun p=>u.val.norm_apply_le p)
  change ‖∫ p, u p ∂μ‖≤μ.real univ*‖u‖
  rw [mul_comm]
  exact h

@[simp] theorem rectangleIntegralCLM_apply (u:H):
    rectangleIntegralCLM u=∫p in closedOrbitRect2,u p:=by
  unfold rectangleIntegralCLM
  rw [boundedMap_apply]
  rfl

def holderHorizonArea (ha:α≤1)(x:ℝ)(a b:H):ℝ:=
  2*Real.pi*weightedMeridianCLM x (evenExp ha (a+b))

theorem holderHorizonArea_apply (ha:α≤1)(x:ℝ)(a b:H):
    holderHorizonArea ha x a b=2*Real.pi*∫y in (0:ℝ)..Real.pi,
      Real.sin y*Real.exp (a (x,y)+b (x,y)):=by
  unfold holderHorizonArea
  simp only [weightedMeridianCLM_apply,evenExp_apply,EvenPeriodic2.add_apply]

theorem holderHorizonArea_smooth (ha:α≤1)(x:ℝ):
    ContDiff ℝ ∞ (fun z:H×H=>holderHorizonArea ha x z.1 z.2):=
  contDiff_const.mul ((weightedMeridianCLM (m:=m) (α:=α) x).contDiff.comp
    ((evenExp_smooth (m:=m) (α:=α) ha).comp (contDiff_fst.add contDiff_snd)))

/-- In order: north axis, south axis, normalization, prescribed left
horizon area. The modulus and auxiliary directions do not enter
these scalar rows. -/
def holderBoundaryRows (ha:α≤1)(r₀:H)(z:(Fin 4→H)×ℝ):Fin 4→ℝ:=
  ![evenEval (Real.pi/2,0) (z.1 1-z.1 2),
    evenEval (Real.pi/2,Real.pi) (z.1 1-z.1 2),
    rectangleIntegralCLM (z.1 0-r₀),
    holderHorizonArea ha 0 (z.1 1) (z.1 2)-z.2]

theorem holderBoundaryRows_smooth (ha:α≤1)(r₀:H):ContDiff ℝ ∞ (holderBoundaryRows ha r₀):=by
  have U(i:Fin 4):ContDiff ℝ ∞ (fun z:(Fin 4→H)×ℝ=>z.1 i):=
    (contDiff_apply ℝ _ i).comp contDiff_fst
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (evenEval (m:=m) (α:=α) _).contDiff.comp ((U 1).sub (U 2))
  · exact (evenEval (m:=m) (α:=α) _).contDiff.comp ((U 1).sub (U 2))
  · exact (rectangleIntegralCLM (m:=m) (α:=α)).contDiff.comp ((U 0).sub contDiff_const)
  · exact ((holderHorizonArea_smooth (m:=m) (α:=α) ha 0).comp ((U 1).prodMk (U 2))).sub contDiff_snd

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
