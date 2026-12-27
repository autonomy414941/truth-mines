module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DriftKernelCycle
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# From a directional log normalizer to a normalized edge

A compact spin tilt is divided by its own conditional normalizer in
each column.  The log second difference controls the squared norm of
the perturbation exactly, even when the background depends on the site.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DriftKernel

open _root_.MeasureTheory Set

theorem increment (f g : ℝ → ℝ) (x c : ℝ) (h : ∀ t, HasDerivAt f (g t) t)
    (hu : ∀ t ∈ Ioo x (x+1), g t ≤ c) : f (x+1)-f x ≤ c := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun t => (h t).continuousAt)
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope f g (show x < x+1 by linarith)
    hf.continuousOn (fun t _ => h t)
  have e := hu y hy
  rwa [he, show x+1-x=1 by ring, div_one] at e

theorem second (f g w : ℝ → ℝ) (c : ℝ)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (w t) t)
    (hc : ∀ t ∈ Ioo (0:ℝ) 2, w t ≤ c) :
    f 2 + f 0 - 2*f 1 ≤ c := by
  have h (t : ℝ) : HasDerivAt (fun a => f (a+1)-f a) (g (t+1)-g t) t :=
    ((hf (t+1)).comp_add_const t 1).sub (hf t)
  have ht : ∀ t ∈ Ioo (0:ℝ) (0+1), g (t+1)-g t ≤ c := by
    intro t h
    apply increment g w t c hg
    intro u e
    exact hc u ⟨by linarith [h.1,e.1], by linarith [h.2,e.2]⟩
  have H := increment (fun a => f (a+1)-f a) (fun a => g (a+1)-g a) 0 c h ht
  norm_num at H
  linarith only [H]

theorem factor : Real.exp 0.12 ≤ 1.128 := by
  apply (Real.exp_bound' (x := 0.12) (by norm_num) (by norm_num) (n := 6) (by decide)).trans
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem price : Real.exp (0.282*0.8^2) - 1 ≤ 0.45^2 := by
  have h := Real.exp_bound' (x := 0.282*0.8^2) (by norm_num) (by norm_num) (n := 6) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

theorem logMoment {f g w : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (w t) t)
    (hc : ∀ t ∈ Ioo (0:ℝ) 2, w t ≤ Real.exp 0.12/4 * 0.8^2) :
    Real.exp (f 2 + f 0 - 2*f 1) - 1 ≤ 0.45^2 := by
  have h := second f g w (0.282*0.8^2) hf hg
    (fun t ht => (hc t ht).trans (by linarith only [factor]))
  exact (sub_le_sub (Real.exp_le_exp.mpr h) (le_refl 1)).trans price

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [T2Space X] [SecondCountableTopology X] in
theorem normalizedColumn (a : C(X, ℝ)) (h : 0 < ∫ x, a x ∂μ) :
    (∫ x, a x / (∫ z, a z ∂μ) ∂μ) = 1 ∧
    (∫ x, (a x / (∫ z, a z ∂μ)-1)^2 ∂μ) =
      (∫ x, (a x)^2 ∂μ) / (∫ x, a x ∂μ)^2 - 1 := by
  let m := ∫ x, a x ∂μ
  have e : (∫ x, a x / m ∂μ) = 1 := by rw [integral_div, div_self h.ne']
  refine ⟨e,?_⟩
  have g (x : X) : (a x / m-1)^2 = (a x)^2/m^2-2*(a x/m)+1 := by ring
  change (∫ x, (a x/m-1)^2 ∂μ) = (∫ x, (a x)^2 ∂μ)/m^2-1
  simp_rw [g]
  rw [integral_add (finite (by fun_prop)) (integrable_const _),
    integral_sub (finite (by fun_prop)) (finite (by fun_prop)), integral_const_mul, e,
    integral_div, integral_const, probReal_univ]
  norm_num
  ring

theorem ofColumns {r : ℝ} (hr : 0 ≤ r) (K : C(X × X, ℝ))
    (h : ∀ y, ∫ x, K (x,y) ∂μ = 1)
    (hd : ∀ y, (∫ x, (K (x,y)-1)^2 ∂μ) ≤ r^2) :
    Path r μ ν K 1 := by
  refine .one h hr ?_
  unfold hs
  simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply]
  rw [integral_integral_swap (finite (by unfold Function.uncurry; fun_prop) :
    Integrable (Function.uncurry fun x y => (K (x,y)-1)^2) (μ.prod ν))]
  have a := integral_mono (μ := ν)
    (finite (continuousInt μ (by unfold Function.uncurry; fun_prop))) (integrable_const _) hd
  simpa using a

end TruthMines.Core.MeasureTheory.GaugeTheory.DriftKernel
