/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanHarmonicMean
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic

/-! # Actual radial powers for the Newton kernel estimates

The ordinary Lebesgue radial integral is reduced to the native Haar
polar formula. Both near-zero and exterior power weights have their
exact moments; translation and reflection preserve these measures.
These are the quantitative inputs to the sharp-order Lp near/far
estimate, not assumed kernel estimates.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ENNReal NNReal
open TruthMines.Core.MeasureTheory.SphereMeasure

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

variable {n:ℕ}

/-- The actual Euclidean radial power restricted to a measurable
set of positive radial coordinates. -/
def radialPower (s:Set ℝ)(b:ℝ)(x:Euclidean n):ℝ:=
  s.indicator (fun t=>t^b) ‖x‖

theorem radialPower_nonneg (s:Set ℝ)(b:ℝ)(x:Euclidean n):
    0≤radialPower s b x:=by
  unfold radialPower
  by_cases hx:‖x‖∈s <;> simp [hx,Real.rpow_nonneg (norm_nonneg x)]

theorem radialPower_measurable {s:Set ℝ}(hs:MeasurableSet s)(b:ℝ):
    Measurable (radialPower (n:=n) s b):=
  ((measurable_id.pow_const b).indicator hs).comp continuous_norm.measurable

private theorem radialPower_weight_eq (hn:0<n)(s:Set ℝ)(b t:ℝ)(ht:0<t):
    t^(n-1)*s.indicator (fun x=>x^b) t=s.indicator (fun x=>x^((n:ℝ)-1+b)) t:=by
  by_cases H:t∈s
  · rw [indicator_of_mem H,indicator_of_mem H,←Real.rpow_natCast,←Real.rpow_add ht,
      Nat.cast_sub (Nat.succ_le_iff.mpr hn),Nat.cast_one]
  · simp [H]

/-- Radial integrability, via the literal native Haar polar density. -/
theorem radialPower_integrable_iff (hn:0<n){s:Set ℝ}(hs:MeasurableSet s)(hsub:s⊆Ioi 0)(b:ℝ):
    Integrable (radialPower (n:=n) s b) volume↔
      IntegrableOn (fun t:ℝ=>t^((n:ℝ)-1+b)) s volume:=by
  let :Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  let :Nontrivial (Euclidean n):=inferInstance
  unfold radialPower
  rw [integrable_fun_norm_addHaar (volume:Measure (Euclidean n))
    (f:=s.indicator (fun t=>t^b))]
  simp only [show Module.finrank ℝ (Euclidean n)=n by simp,smul_eq_mul]
  have E:EqOn (fun t:ℝ=>t^(n-1)*s.indicator (fun x=>x^b) t)
      (s.indicator (fun x=>x^((n:ℝ)-1+b))) (Ioi (0:ℝ)):=
    fun t ht=>radialPower_weight_eq hn s b t ht
  rw [integrableOn_congr_fun (μ:=volume) E measurableSet_Ioi]
  rw [IntegrableOn,integrable_indicator_iff hs,IntegrableOn,Measure.restrict_restrict hs,
    inter_eq_left.mpr hsub]
  rfl

/-- The real radial-power integral with the exact physical surface
mass multiplier. No proxy volume is used. -/
theorem radialPower_integral (hn:0<n){s:Set ℝ}(hs:MeasurableSet s)(hsub:s⊆Ioi 0)(b:ℝ):
    (∫x:Euclidean n,radialPower s b x)=
      euclideanSurfaceMass n*(∫t in s,t^((n:ℝ)-1+b)):=by
  let :Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  let :Nontrivial (Euclidean n):=inferInstance
  unfold radialPower
  rw [integral_fun_norm_addHaar (volume:Measure (Euclidean n)) (s.indicator (fun t=>t^b))]
  simp only [show Module.finrank ℝ (Euclidean n)=n by simp,nsmul_eq_mul,smul_eq_mul]
  have H:(∫t in Ioi (0:ℝ),t^(n-1)*s.indicator (fun x=>x^b) t)=
      ∫t in Ioi (0:ℝ),s.indicator (fun x=>x^((n:ℝ)-1+b)) t:=
    setIntegral_congr_fun measurableSet_Ioi fun t ht=>radialPower_weight_eq hn s b t ht
  rw [H,integral_indicator hs,Measure.restrict_restrict hs,inter_eq_left.mpr hsub]
  unfold euclideanSurfaceMass
  rw [Measure.toSphere_real_apply_univ,show Module.finrank ℝ (Euclidean n)=n by simp]
  ring

/-- The exact near-zero power moment, excluding only the null center. -/
theorem radialPower_inner (hn:0<n){r b:ℝ}(hr:0<r)(hb:0<(n:ℝ)+b):
    Integrable (radialPower (n:=n) (Ioo 0 r) b)∧
      (∫x:Euclidean n,radialPower (Ioo 0 r) b x)=
        euclideanSurfaceMass n*(r^((n:ℝ)+b)/((n:ℝ)+b)):=by
  have hsub:Ioo (0:ℝ) r⊆Ioi 0:=fun _ hx=>hx.1
  have he:-1<(n:ℝ)-1+b:=by linarith
  refine ⟨(radialPower_integrable_iff hn measurableSet_Ioo hsub b).2
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hr).mpr he),?_⟩
  rw [radialPower_integral hn measurableSet_Ioo hsub b,
    setIntegral_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le hr.le,
    integral_rpow (Or.inl he)]
  rw [show (n:ℝ)-1+b+1=(n:ℝ)+b by ring,Real.zero_rpow hb.ne',sub_zero]

/-- The exact exterior radial-power moment. Equality at the lower
radius does not affect the ordinary integral. -/
theorem radialPower_outer (hn:0<n){r b:ℝ}(hr:0<r)(hb:(n:ℝ)+b<0):
    Integrable (radialPower (n:=n) (Ici r) b)∧
      (∫x:Euclidean n,radialPower (Ici r) b x)=
        euclideanSurfaceMass n*(r^((n:ℝ)+b)/(-((n:ℝ)+b))):=by
  have hsub:Ici r⊆Ioi (0:ℝ):=fun _ hx=>hr.trans_le hx
  have he:(n:ℝ)-1+b< -1:=by linarith
  refine ⟨?_,?_⟩
  · apply (radialPower_integrable_iff hn measurableSet_Ici hsub b).2
    rw [IntegrableOn,Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    exact integrableOn_Ioi_rpow_of_lt he hr
  · rw [radialPower_integral hn measurableSet_Ici hsub b,
      setIntegral_congr_set Ioi_ae_eq_Ici.symm,integral_Ioi_rpow_of_lt he hr]
    rw [show (n:ℝ)-1+b+1=(n:ℝ)+b by ring]
    simp only [div_eq_mul_inv,inv_neg]
    ring

/-- Taking a positive real power of the nonnegative radial weight
multiplies its exponent, with zero outside its actual support. -/
theorem radialPower_norm_rpow (s:Set ℝ)(b q:ℝ)(hq:0<q)(x:Euclidean n):
    ‖radialPower s b x‖^q=radialPower s (b*q) x:=by
  rw [Real.norm_eq_abs,abs_of_nonneg (radialPower_nonneg s b x)]
  unfold radialPower
  by_cases hx:‖x‖∈s
  · rw [indicator_of_mem hx,indicator_of_mem hx,←Real.rpow_mul (norm_nonneg x)]
  · simp [hx,Real.zero_rpow hq.ne']

/-- Translation and reflection preserve the exact radial Lq moment. -/
theorem radialPower_translated_Lq {s:Set ℝ}(hs:MeasurableSet s){b q:ℝ}(hq:0<q)
    (hi:Integrable (radialPower (n:=n) s (b*q)))(x:Euclidean n):
    MemLp (fun y=>radialPower s b (x-y)) (ENNReal.ofReal q) volume∧
      (∫y,‖radialPower s b (x-y)‖^q)=(∫y:Euclidean n,radialPower s (b*q) y):=by
  have hm:Measurable (radialPower (n:=n) s b):=radialPower_measurable hs b
  have hmem:MemLp (radialPower (n:=n) s b) (ENNReal.ofReal q) volume:=by
    apply (integrable_norm_rpow_iff hm.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).1
    rw [ENNReal.toReal_ofReal hq.le]
    simpa only [radialPower_norm_rpow s b q hq] using hi
  have hmp:MeasurePreserving (fun y:Euclidean n=>x-y) volume volume:=
    (volume:Measure (Euclidean n)).measurePreserving_sub_left x
  refine ⟨hmem.comp_measurePreserving hmp,?_⟩
  simp_rw [radialPower_norm_rpow s b q hq]
  exact hmp.integral_comp (Homeomorph.subLeft x).measurableEmbedding (radialPower s (b*q))

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
