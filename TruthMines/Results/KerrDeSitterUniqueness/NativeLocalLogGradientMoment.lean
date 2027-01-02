/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeNormalizedAxialProduct
import Mathlib.Tactic

/-! # Actual zero extension of the local logarithmic gradient moment

On a region where the smooth density is positive, its logarithmic
derivative is the actual derivative divided by the density. The
measurable zero extension retains exactly the local L5 moment.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

theorem euclidean_logGradient_norm {n:ℕ}{q:Euclidean n→ℝ}
    (hq:ContDiff ℝ ∞ q)(x:Euclidean n)(hp:0<q x):
    ‖fderiv ℝ (fun y=>Real.log (q y)) x‖=‖fderiv ℝ q x‖/q x:=by
  rw [((hq.differentiable (by simp) x).hasFDerivAt.log hp.ne').fderiv,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le),div_eq_inv_mul]

theorem local_logGradient_momentFive {q:Euclidean 2→ℝ}
    (hq:ContDiff ℝ ∞ q){D:Set (Euclidean 2)}(hD:MeasurableSet D)
    (hpos:∀x∈D,0<q x){N:ℝ}(_hN:0≤N)
    (hI:IntegrableOn (fun x=>‖fderiv ℝ (fun y=>Real.log (q y)) x‖^5) D)
    (hMo:(∫ x in D,‖fderiv ℝ (fun y=>Real.log (q y)) x‖^5)≤N):
    ∃F:Euclidean 2→ℝ,Measurable F∧(∀x,0≤F x)∧
      EqOn F (fun x=>‖fderiv ℝ (fun y=>Real.log (q y)) x‖) D∧
        flatPotentialMomentFive F≤ENNReal.ofReal N:=by
  let f:=fun x:Euclidean 2=>‖fderiv ℝ q x‖/|q x|
  let F:=D.indicator f
  have hf:Measurable f:=by
    have E:f=(fun x=>‖fderiv ℝ q x‖)/(fun x=>‖q x‖):=by
      funext x;rw [Pi.div_apply,Real.norm_eq_abs]
    rw [E]
    exact (hq.continuous_fderiv (by simp)).norm.measurable.div hq.continuous.norm.measurable
  have hf0:∀x,0≤f x:=fun x=>div_nonneg (norm_nonneg _) (abs_nonneg _)
  have hF0:∀x,0≤F x:=by
    intro x
    by_cases hx:x∈D <;> simp [F,hx,hf0]
  have he:EqOn F (fun x=>‖fderiv ℝ (fun y=>Real.log (q y)) x‖) D:=by
    intro x hx
    change F x=‖fderiv ℝ (fun y=>Real.log (q y)) x‖
    rw [euclidean_logGradient_norm hq x (hpos x hx),show F x=f x from indicator_of_mem hx _]
    dsimp[f]
    rw [abs_of_pos (hpos x hx)]
  refine ⟨F,hf.indicator hD,hF0,he,?_⟩
  have E:(fun x=>F x^5)=D.indicator (fun x=>‖fderiv ℝ (fun y=>Real.log (q y)) x‖^5):=by
    funext x
    by_cases hx:x∈D
    · rw [indicator_of_mem hx]
      exact congrArg (fun t:ℝ=>t^5) (he hx)
    · rw [indicator_of_notMem hx,show F x=0 from indicator_of_notMem hx _]
      norm_num
  have hFi:Integrable (fun x=>F x^5):=by rw [E,integrable_indicator_iff hD];exact hI
  have H0:(∫ x,F x^5)≤N:=by rw [E,integral_indicator hD];exact hMo
  unfold flatPotentialMomentFive
  simp_rw [ENNReal.rpow_ofNat,←ENNReal.ofReal_pow (hF0 _)]
  rw [←ofReal_integral_eq_lintegral_ofReal hFi (Eventually.of_forall (fun x=>pow_nonneg (hF0 x) _))]
  exact ENNReal.ofReal_le_ofReal H0

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
