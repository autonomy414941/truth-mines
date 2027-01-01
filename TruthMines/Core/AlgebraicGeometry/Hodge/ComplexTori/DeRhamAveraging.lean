module

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Abel

/-!
# Averaging the genuine exterior derivative along translation directions

An interval average on a real normed vector space has a chain homotopy to the
identity. A finite spanning list of periods then produces constant coefficients.
These are the analytic lemmas for the de Rham theorem of a compact torus.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge.DeRham

open MeasureTheory ContinuousLinearMap
open scoped ContDiff Interval

noncomputable section

section CartanAux
open Fin ContinuousAlternatingMap


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n : ℕ}

/-- In the flat coordinates used by the torus atlas, Cartan's formula for a
constant vector field is the directional derivative of the form. -/
public theorem flat_cartan
    (form : E → E [⋀^Fin (n + 1)]→L[ℝ] F) (v x : E)
    (hx : DifferentiableAt ℝ form x) :
    extDeriv (fun y => (form y).curryLeft v) x + (extDeriv form x).curryLeft v =
      fderiv ℝ form x v := by
  let ins : (E [⋀^Fin (n + 1)]→L[ℝ] F) →L[ℝ] (E [⋀^Fin n]→L[ℝ] F) :=
    (ContinuousLinearMap.apply ℝ _ v).comp curryLeftLI.toContinuousLinearMap
  have hd : fderiv ℝ (fun y => (form y).curryLeft v) x = ins.comp (fderiv ℝ form x) :=
    (ins.hasFDerivAt.comp x hx.hasFDerivAt).fderiv
  ext p
  simp only [ContinuousAlternatingMap.add_apply, curryLeft_apply_apply, extDeriv, alternatizeUncurryFin_apply,
    hd, ContinuousLinearMap.comp_apply]
  conv_lhs =>
    congr
    · skip
    · rw [Fin.sum_univ_succ]
  have hremove (i : Fin (n + 1)) :
      i.succ.removeNth (Matrix.vecCons v p) = Matrix.vecCons v (i.removeNth p) :=
    Fin.cons_comp_succ_succAbove v p i
  have hins (a : E [⋀^Fin (n + 1)]→L[ℝ] F) (b : Fin n → E) :
      ins a b = a (Matrix.vecCons v b) := rfl
  simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, Fin.removeNth_zero,
    Fin.tail_vecCons, Fin.val_succ, Matrix.cons_val_succ, hremove, pow_succ,
    mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, hins]
  abel
end CartanAux

section IntervalAux
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Interval ContDiff


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [FiniteDimensional ℝ E]

def intervalPartial (f : E × ℝ → F) (p : E × ℝ) : E →L[ℝ] F :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E ℝ)

omit [CompleteSpace F] in
theorem hasFDerivAt_integral_of_jointContDiff
    (f : E × ℝ → F) (hf : ContDiff ℝ 1 f) (x : E) (a b : ℝ) :
    HasFDerivAt (fun y => ∫ t in a..b, f (y, t))
      (∫ t in a..b, intervalPartial f (x, t)) x := by
  let D := intervalPartial f
  let C : ((E × ℝ) →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip (ContinuousLinearMap.inl ℝ E ℝ)
  have hD : Continuous D := C.continuous.comp (hf.continuous_fderiv one_ne_zero)
  have hFam (y : E) : Continuous (fun t : ℝ => f (y, t)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hDₓ : Continuous (fun t : ℝ => D (x, t)) :=
    hD.comp (continuous_const.prodMk continuous_id)
  have hdiff (t : ℝ) (y : E) : HasFDerivAt (fun z => f (z,t)) (D (y,t)) y := by
    have hparam : HasFDerivAt (fun z : E => (z,t)) (ContinuousLinearMap.inl ℝ E ℝ) y := by
      simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] using
        (ContinuousLinearMap.inl ℝ E ℝ).hasFDerivAt.add_const (0,t)
    exact ((hf.differentiable one_ne_zero) (y,t)).hasFDerivAt.comp y hparam
  have hCpt : IsCompact (Metric.closedBall x 1 ×ˢ uIcc a b) :=
    (isCompact_closedBall x 1).prod isCompact_uIcc
  obtain ⟨R,hR⟩ := (hCpt.image hD).isBounded.exists_norm_le
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (s := Metric.ball x 1) (a := a) (b := b)
    (F := fun y t => f (y,t)) (F' := fun y t => D (y,t)) (bound := fun _ => R)
    (Metric.ball_mem_nhds x zero_lt_one) ?_ ((hFam x).intervalIntegrable a b)
    hDₓ.aestronglyMeasurable ?_ intervalIntegrable_const ?_
  · exact Filter.Eventually.of_forall (fun _ => (hFam _).aestronglyMeasurable)
  · exact Filter.Eventually.of_forall fun t ht y hy =>
      hR _ ⟨(y,t), ⟨Metric.ball_subset_closedBall hy, uIoc_subset_uIcc ht⟩, rfl⟩
  · exact Filter.Eventually.of_forall fun t _ y _ => hdiff t y


omit [CompleteSpace F] [FiniteDimensional ℝ E] in
theorem contDiff_intervalPartial {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (intervalPartial f) := by
  let C : ((E × ℝ) →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip (ContinuousLinearMap.inl ℝ E ℝ)
  exact C.contDiff.comp (hf.fderiv_right (by simp))

omit [CompleteSpace F] in
theorem smooth_interval_average {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) (a b : ℝ) :
    ContDiff ℝ ∞ (fun y => ∫ t in a..b, f (y,t)) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing f with
  | zero =>
      have Hd : Differentiable ℝ (fun y => ∫ t in a..b, f (y,t)) := fun x =>
        (hasFDerivAt_integral_of_jointContDiff f (hf.of_le (by simp)) x a b).differentiableAt
      simpa only [Nat.cast_zero, contDiff_zero] using Hd.continuous
  | succ n ih =>
      have Hd x := hasFDerivAt_integral_of_jointContDiff f (hf.of_le (by simp)) x a b
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
      refine ⟨fun x => (Hd x).differentiableAt, by simp, ?_⟩
      intro v
      let df := intervalPartial f
      let g := fun p => df p v
      have hg : ContDiff ℝ ∞ g :=
        (ContinuousLinearMap.apply ℝ F v).contDiff.comp (contDiff_intervalPartial hf)
      have heq : (fun y => fderiv ℝ (fun x => ∫ t in a..b, f (x,t)) y v) =
          fun y => ∫ t in a..b, g (y,t) := by
        funext y
        rw [(Hd y).fderiv]
        have hu : Continuous (fun t : ℝ => df (y,t)) :=
          (contDiff_intervalPartial hf).continuous.comp (continuous_const.prodMk continuous_id)
        exact ContinuousLinearMap.intervalIntegral_apply (hu.intervalIntegrable a b) v
      rw [heq]
      exact ih hg
end IntervalAux
section Weighted

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

def weightAvg (w : ℝ → ℝ) (v : E) (f : E → F) (x : E) : F :=
  ∫ t in (0 : ℝ)..1, w t • f (x + t • v)

omit [CompleteSpace F] in
theorem contDiff_weightAvg (w : ℝ → ℝ) (v : E) (f : E → F)
    (hw : ContDiff ℝ ∞ w) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (weightAvg w v f) :=
  smooth_interval_average
    ((hw.comp contDiff_snd).smul (hf.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const)))) 0 1

omit [CompleteSpace F] [FiniteDimensional ℝ E] in
private theorem fderiv_slice (f : E × ℝ → F) (x : E) (t : ℝ)
    (h : DifferentiableAt ℝ f (x,t)) :
    fderiv ℝ (fun y => f (y,t)) x = intervalPartial f (x,t) := by
  have hparam : HasFDerivAt (fun y : E => (y,t)) (ContinuousLinearMap.inl ℝ E ℝ) x := by
    simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] using
      (ContinuousLinearMap.inl ℝ E ℝ).hasFDerivAt.add_const (0,t)
  exact (h.hasFDerivAt.comp x hparam).fderiv

omit [CompleteSpace F] in
theorem fderiv_weightAvg (w : ℝ → ℝ) (v : E) (f : E → F) (x : E)
    (hw : ContDiff ℝ 1 w) (hf : ContDiff ℝ 1 f) :
    fderiv ℝ (weightAvg w v f) x = ∫ t in (0 : ℝ)..1, w t • fderiv ℝ f (x + t • v) := by
  let g : E × ℝ → F := fun p => w p.2 • f (p.1 + p.2 • v)
  have hg : ContDiff ℝ 1 g :=
    (hw.comp contDiff_snd).smul (hf.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const)))
  calc
    _ = ∫ t in (0 : ℝ)..1, intervalPartial g (x,t) :=
      (hasFDerivAt_integral_of_jointContDiff g hg x 0 1).fderiv
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t ht
      change intervalPartial g (x,t) = w t • fderiv ℝ f (x + t • v)
      rw [← fderiv_slice g x t (hg.differentiable one_ne_zero (x,t))]
      have hx : HasFDerivAt (fun y : E => y + t • v) (ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).add_const (t • v)
      have hf' : HasFDerivAt (fun y => f (y + t • v))
          (fderiv ℝ f (x + t • v)) x := by
        simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using
          ((hf.differentiable one_ne_zero (x + t • v)).hasFDerivAt.comp x hx)
      exact (hf'.const_smul (w t)).fderiv

omit [FiniteDimensional ℝ E] in
theorem linear_weightAvg (w : ℝ → ℝ) (v : E) (f : E → F) (L : F →L[ℝ] G) (x : E)
    (hw : Continuous w) (hf : Continuous f) :
    L (weightAvg w v f x) = weightAvg w v (L ∘ f) x := by
  have hm : Continuous (fun t : ℝ => w t • f (x + t • v)) :=
    hw.smul (hf.comp (continuous_const.add (continuous_id.smul continuous_const)))
  unfold weightAvg
  rw [← L.intervalIntegral_comp_comm (hm.intervalIntegrable 0 1)]
  simp only [map_smul, Function.comp_apply]

variable {n : ℕ}

theorem extDeriv_weightAvg (w : ℝ → ℝ) (v : E)
    (form : E → E [⋀^Fin n]→L[ℝ] F) (x : E)
    (hw : ContDiff ℝ 1 w) (hform : ContDiff ℝ 1 form) :
    extDeriv (weightAvg w v form) x = weightAvg w v (extDeriv form) x := by
  unfold extDeriv
  rw [fderiv_weightAvg w v form x hw hform]
  exact linear_weightAvg w v (fderiv ℝ form)
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E F) x
    hw.continuous (hform.continuous_fderiv one_ne_zero)

end Weighted

section Direction
open ContinuousAlternatingMap
open scoped Interval ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] [FiniteDimensional ℝ E] in
theorem weightAvg_add (w : ℝ → ℝ) (v : E) (f g : E → F) (x : E)
    (hw : Continuous w) (hf : Continuous f) (hg : Continuous g) :
    weightAvg w v (fun y => f y + g y) x = weightAvg w v f x + weightAvg w v g x := by
  have hpath : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  unfold weightAvg
  simp only [smul_add]
  exact intervalIntegral.integral_add
    ((hw.smul (hf.comp hpath)).intervalIntegrable 0 1)
    ((hw.smul (hg.comp hpath)).intervalIntegrable 0 1)

omit [FiniteDimensional ℝ E] in
theorem weightAvg_direction (v : E) (f : E → F) (x : E)
    (hf : ContDiff ℝ 1 f) :
    weightAvg (fun t => 1 - t) v (fun y => fderiv ℝ f y v) x =
      weightAvg (fun _ => 1) v f x - f x := by
  let path : ℝ → E := fun t => x + t • v
  let g : ℝ → F := fun t => (1 - t) • f (path t)
  let h : ℝ → F := fun t => (1 - t) • fderiv ℝ f (path t) v
  have hp : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
  have hc : Continuous (fun t : ℝ => (1 : ℝ) - t) := continuous_const.sub continuous_id
  have hv : Continuous (fun t : ℝ => fderiv ℝ f (path t) v) :=
    (ContinuousLinearMap.apply ℝ F v).continuous.comp
      ((hf.continuous_fderiv one_ne_zero).comp hp)
  have hh : Continuous h := hc.smul hv
  have hfpath : Continuous (f ∘ path) := hf.continuous.comp hp
  have hFTC : ∫ t in (0 : ℝ)..1, h t - (f ∘ path) t = g 1 - g 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      have hlin : HasDerivAt path v t := by
        simpa only [path, id_eq, one_smul] using (((hasDerivAt_id t).smul_const v).const_add x)
      have hder : HasDerivAt (f ∘ path) (fderiv ℝ f (path t) v) t :=
        ((hf.differentiable one_ne_zero (path t)).hasFDerivAt).comp_hasDerivAt t hlin
      have hscalar : HasDerivAt (fun t : ℝ => 1 - t) (-1 : ℝ) t :=
        (hasDerivAt_id t).const_sub 1
      change HasDerivAt ((fun t : ℝ => 1 - t) • (f ∘ path)) (h t - (f ∘ path) t) t
      simpa only [h, Function.comp_apply, neg_one_smul, sub_eq_add_neg]
        using (hscalar.smul hder)
    · exact (hh.sub hfpath).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub (hh.intervalIntegrable 0 1)
      (hfpath.intervalIntegrable 0 1)] at hFTC
  simp only [g, path, sub_self, zero_smul, sub_zero, one_smul, add_zero, zero_sub] at hFTC
  have heq := congrArg (fun z : F => z + ∫ t in (0 : ℝ)..1, (f ∘ path) t) hFTC
  simpa only [sub_add_cancel, neg_add_eq_sub, weightAvg, h, path, Function.comp_apply, one_smul]
    using heq

variable {n : ℕ}

theorem extDeriv_directional_homotopy
    (form : E → E [⋀^Fin (n + 1)]→L[ℝ] F) (v x : E)
    (hf : ContDiff ℝ ∞ form) :
    extDeriv (weightAvg (fun t => 1 - t) v (fun y => (form y).curryLeft v)) x +
      weightAvg (fun t => 1 - t) v (fun y => (extDeriv form y).curryLeft v) x =
        weightAvg (fun _ => 1) v form x - form x := by
  let w : ℝ → ℝ := fun t => 1 - t
  let ins : (E [⋀^Fin (n + 1)]→L[ℝ] F) →L[ℝ] (E [⋀^Fin n]→L[ℝ] F) :=
    (ContinuousLinearMap.apply ℝ _ v).comp curryLeftLI.toContinuousLinearMap
  let ins' : (E [⋀^Fin ((n + 1) + 1)]→L[ℝ] F) →L[ℝ] (E [⋀^Fin (n + 1)]→L[ℝ] F) :=
    (ContinuousLinearMap.apply ℝ _ v).comp curryLeftLI.toContinuousLinearMap
  have hw : ContDiff ℝ 1 w := contDiff_const.sub contDiff_id
  have hfc : ContDiff ℝ ∞ (fun y => (form y).curryLeft v) := ins.contDiff.comp hf
  have hf₁ : ContDiff ℝ 1 form := hf.of_le (by simp)
  have hc (k : ℕ) {a : E → E [⋀^Fin k]→L[ℝ] F} (ha : ContDiff ℝ 1 a) :
      Continuous (extDeriv a) :=
    (alternatizeUncurryFinCLM ℝ E F).continuous.comp (ha.continuous_fderiv one_ne_zero)
  have hA := hc (n+1) hf₁
  have hB := hc n (hfc.of_le (by simp))
  rw [extDeriv_weightAvg w v _ x hw (hfc.of_le (by simp))]
  have hC : Continuous (fun y => (extDeriv form y).curryLeft v) := ins'.continuous.comp hA
  change weightAvg w v (extDeriv (fun y => (form y).curryLeft v)) x +
    weightAvg w v (fun y => (extDeriv form y).curryLeft v) x = _
  rw [← weightAvg_add w v _ _ x hw.continuous hB hC]
  have hCartan (y : E) := flat_cartan form v y (hf₁.differentiable one_ne_zero y)
  simp_rw [hCartan]
  exact weightAvg_direction v form x hf₁

end Direction

section FiniteAverage
open ContinuousAlternatingMap
open scoped ContDiff Interval

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def average (v : E) (f : E → F) : E → F := weightAvg (fun _ => 1) v f

/-- Successive unit averages along the listed vectors. -/
public def averageList : List E → (E → F) → E → F
  | [], f => f
  | v :: l, f => average v (averageList l f)

omit [CompleteSpace F] [FiniteDimensional ℝ E] in
theorem period_weightAvg {f : E → F} {e : E} (h : Function.Periodic f e) (w : ℝ → ℝ) (v : E) :
    Function.Periodic (weightAvg w v f) e := by
  intro x
  unfold weightAvg
  apply intervalIntegral.integral_congr
  intro t _
  change w t • f (x + e + t • v) = w t • f (x + t • v)
  rw [add_right_comm x e, h (x + t • v)]

omit [CompleteSpace F] [FiniteDimensional ℝ E] in
theorem average_smul_period {v : E} {f : E → F} (hv : Function.Periodic f v) (r : ℝ) :
    Function.Periodic (average v f) (r • v) := by
  intro x
  let g : ℝ → F := fun t => f (x + t • v)
  have hp : Function.Periodic g 1 := by
    intro t
    simpa only [g, add_smul, one_smul, ← add_assoc] using hv (x + t • v)
  have htr : (fun t : ℝ => f (x + r • v + t • v)) = fun t => g (t + r) := by
    funext t
    simp only [g, add_smul, add_assoc, add_comm t r]
  unfold average weightAvg
  simp only [one_smul]
  rw [htr, intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_comm (1 : ℝ) r] using hp.intervalIntegral_add_eq r 0

omit [CompleteSpace F] [FiniteDimensional ℝ E] in
theorem averageList_period (l : List E) {f : E → F} {e : E} (h : Function.Periodic f e) :
    Function.Periodic (averageList l f) e := by
  induction l with
  | nil => exact h
  | cons v l ih => exact period_weightAvg ih _ v

omit [CompleteSpace F] [FiniteDimensional ℝ E] in
theorem averageList_real_period (l : List E) {f : E → F}
    (h : ∀ v ∈ l, Function.Periodic f v) {v : E} (hv : v ∈ l) (r : ℝ) :
    Function.Periodic (averageList l f) (r • v) := by
  induction l with
  | nil => cases hv
  | cons e l ih =>
      rcases List.mem_cons.1 hv with rfl | hv
      · exact average_smul_period (averageList_period l (h _ (List.mem_cons_self ..))) r
      · exact period_weightAvg (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) hv) _ e

omit [CompleteSpace F] in
theorem averageList_smooth (l : List E) {f : E → F} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (averageList l f) := by
  induction l with
  | nil => exact h
  | cons v l ih => exact contDiff_weightAvg _ v _ contDiff_const ih

omit [FiniteDimensional ℝ E] in
/-- Finite period averaging fixes constant functions. -/
public theorem averageList_const (l : List E) (a : F) : averageList l (fun _ => a) = fun _ => a := by
  induction l with
  | nil => rfl
  | cons v l ih =>
      rw [averageList, ih]
      funext x
      change (∫ t in (0 : ℝ)..1, (1 : ℝ) • a) = a
      simp

omit [CompleteSpace F] [FiniteDimensional ℝ E] in
def realPeriods (f : E → F) : Submodule ℝ E where
  carrier := {v | ∀ (t : ℝ), Function.Periodic f (t • v)}
  zero_mem' := by simp [Function.Periodic]
  add_mem' ha hb t x := by rw [smul_add, ← add_assoc, hb, ha]
  smul_mem' r _ hv t := by simpa only [smul_smul] using hv (t * r)

omit [CompleteSpace F] [FiniteDimensional ℝ E] in
/-- A spanning list of periods gives constant iterated averages. -/
public theorem averageList_isConstant (l : List E) {f : E → F}
    (h : ∀ v ∈ l, Function.Periodic f v) (hspan : Submodule.span ℝ {v | v ∈ l} = ⊤) (x : E) :
    averageList l f x = averageList l f 0 := by
  have htop : Submodule.span ℝ {v | v ∈ l} ≤ realPeriods (averageList l f) :=
    Submodule.span_le.2 (fun _ hv t => averageList_real_period l h hv t)
  rw [hspan] at htop
  have hx : x ∈ realPeriods (averageList l f) := htop Submodule.mem_top
  simpa only [one_smul, zero_add] using hx 1 0

variable {n : ℕ}

omit [CompleteSpace F] [FiniteDimensional ℝ E] in
/-- Exterior differentiation preserves each translation period. -/
public theorem period_extDeriv {f : E → E [⋀^Fin n]→L[ℝ] F} {v : E}
    (hf : Differentiable ℝ f) (h : Function.Periodic f v) :
    Function.Periodic (extDeriv f) v := by
  intro x
  have heq : f ∘ (fun y => y + v) = f := funext h
  have HD := (hf (x + v)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const v)
  have HD' : HasFDerivAt f (fderiv ℝ f (x + v)) x := by
    simpa only [id_eq, heq, ContinuousLinearMap.comp_id] using HD
  unfold extDeriv
  rw [HD'.fderiv]

theorem extDeriv_averageList (l : List E) {f : E → E [⋀^Fin n]→L[ℝ] F}
    (hf : ContDiff ℝ ∞ f) : extDeriv (averageList l f) = averageList l (extDeriv f) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
      funext x
      simp only [averageList, average]
      rw [extDeriv_weightAvg _ _ _ _ contDiff_const ((averageList_smooth l hf).of_le (by simp)), ih]

omit [CompleteSpace F] [FiniteDimensional ℝ E] in
/-- The exterior derivative of a smooth differential form is smooth. -/
public theorem extDeriv_contDiff {f : E → E [⋀^Fin n]→L[ℝ] F}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (extDeriv f) :=
  (alternatizeUncurryFinCLM ℝ E F).contDiff.comp (hf.fderiv_right (by simp))

/-- Closed forms differ from their iterated average by an actual differential.
This records the telescoping chain homotopy, not just a vector-space dimension count. -/
public theorem averageList_sub_exact (L : Submodule ℤ E) (l : List E)
    (f : E → E [⋀^Fin (n + 1)]→L[ℝ] F)
    (hf : ContDiff ℝ ∞ f) (hper : ∀ v ∈ L, Function.Periodic f v)
    (hclosed : ∀ x, extDeriv f x = 0) :
    ∃ η : E → E [⋀^Fin n]→L[ℝ] F, ContDiff ℝ ∞ η ∧
      (∀ v ∈ L, Function.Periodic η v) ∧
      ∀ x, averageList l f x - f x = extDeriv η x := by
  induction l with
  | nil =>
      refine ⟨0, contDiff_const, fun _ _ => fun _ => rfl, ?_⟩
      intro x
      simp only [averageList, sub_self]
      change 0 = extDeriv (0 : E → E [⋀^Fin n]→L[ℝ] F) x
      change 0 = alternatizeUncurryFinCLM ℝ E F
        (fderiv ℝ (0 : E → E [⋀^Fin n]→L[ℝ] F) x)
      rw [fderiv_zero]
      exact (map_zero (alternatizeUncurryFinCLM ℝ E F)).symm
  | cons v l ih =>
      obtain ⟨η, hη, hηper, hηdiff⟩ := ih
      let g := averageList l f
      let c : E → E [⋀^Fin n]→L[ℝ] F := fun x => (g x).curryLeft v
      let K := weightAvg (fun t => 1 - t) v c
      let ins : (E [⋀^Fin (n + 1)]→L[ℝ] F) →L[ℝ] (E [⋀^Fin n]→L[ℝ] F) :=
        (ContinuousLinearMap.apply ℝ _ v).comp curryLeftLI.toContinuousLinearMap
      have hg := averageList_smooth l hf
      have hcg : ContDiff ℝ ∞ c := ins.contDiff.comp hg
      have hK : ContDiff ℝ ∞ K :=
        contDiff_weightAvg (fun t => 1 - t) v c (contDiff_const.sub contDiff_id) hcg
      have hgclosed : ∀ x, extDeriv g x = 0 := by
        have heq : extDeriv f = (fun _ => 0) := funext hclosed
        rw [show extDeriv g = averageList l (extDeriv f) from extDeriv_averageList l hf,
          heq, averageList_const]
        exact fun _ => rfl
      have hKdiff (x : E) : average v g x - g x = extDeriv K x := by
        have hv := extDeriv_directional_homotopy g v x hg
        have hz (y : E) : (extDeriv g y).curryLeft v = 0 := by
          rw [hgclosed]
          rfl
        simpa only [K, c, hz, weightAvg, smul_zero, intervalIntegral.integral_zero,
          add_zero, average] using hv.symm
      refine ⟨fun x => K x + η x, hK.add hη, fun e he x => ?_, fun x => ?_⟩
      · have hcper : Function.Periodic c e := fun x =>
          congrArg (fun a : E [⋀^Fin (n + 1)]→L[ℝ] F => a.curryLeft v) (averageList_period l (hper e he) x)
        have hKper : Function.Periodic K e := period_weightAvg hcper _ _
        change K (x + e) + η (x + e) = K x + η x
        rw [hKper x, hηper e he x]
      · change average v g x - f x = _
        rw [extDeriv_fun_add (hK.differentiable (by simp) x)
          (hη.differentiable (by simp) x), ← hηdiff x, ← hKdiff x]
        abel

end FiniteAverage

section Invariant
open ContinuousAlternatingMap
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n : ℕ}

/-- A constant-coefficient differential form is closed. -/
public theorem extDeriv_const_form (a : E [⋀^Fin n]→L[ℝ] F) :
    extDeriv (fun _ : E => a) = 0 := by
  funext x
  change alternatizeUncurryFinCLM ℝ E F (fderiv ℝ (Function.const E a) x) = 0
  rw [fderiv_const]
  exact map_zero (alternatizeUncurryFinCLM ℝ E F)

/-- In degree zero closedness is precisely constancy on the vector space. -/
public theorem closed_zero_constant (f : E → E [⋀^Fin 0]→L[ℝ] F)
    (hf : Differentiable ℝ f) (hclosed : extDeriv f = 0) (x : E) : f x = f 0 := by
  apply is_const_of_fderiv_eq_zero hf _ x 0
  intro y
  ext v a
  let z : Fin 1 → E := fun _ => v
  have hzero := congrArg (fun b : E [⋀^Fin 1]→L[ℝ] F => b z) (congrFun hclosed y)
  have ha : (0 : Fin 1).removeNth z = a := Subsingleton.elim _ _
  rw [extDeriv, alternatizeUncurryFin_apply, Fin.sum_univ_one, ha] at hzero
  have hz₀ : (0 : E [⋀^Fin 1]→L[ℝ] F) z = (0 : F) := rfl
  rw [Pi.zero_apply, hz₀] at hzero
  change ((fderiv ℝ f y) v) a = (0 : F)
  simpa only [Fin.val_zero, pow_zero, one_smul, z] using hzero

variable [FiniteDimensional ℝ E] [CompleteSpace F]

/-- No nonzero translation-invariant form is exact if the periods span the cover. -/
public theorem constant_exact_zero (l : List E) {f : E → E [⋀^Fin n]→L[ℝ] F}
    (hf : ContDiff ℝ ∞ f) (h : ∀ v ∈ l, Function.Periodic f v)
    (hspan : Submodule.span ℝ {v | v ∈ l} = ⊤)
    (c : E [⋀^Fin (n + 1)]→L[ℝ] F)
    (hc : extDeriv f = fun _ => c) : c = 0 := by
  have heq : averageList l f = fun _ => averageList l f 0 :=
    funext (averageList_isConstant l h hspan)
  have hd := extDeriv_averageList l hf
  rw [heq, extDeriv_const_form, hc, averageList_const] at hd
  exact (congrFun hd 0).symm

end Invariant

section AverageNaturality

variable {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- Finite period averaging commutes with continuous real-linear coefficient maps. -/
public theorem map_averageList (l : List E) (f : E → F) (hf : ContDiff ℝ ∞ f)
    (A : F →L[ℝ] G) :
    (fun x => A (averageList l f x)) = averageList l (A ∘ f) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
      funext x
      change A (weightAvg (fun _ => 1) v (averageList l f) x) =
        weightAvg (fun _ => 1) v (averageList l (A ∘ f)) x
      have hc := (averageList_smooth l hf).continuous
      rw [linear_weightAvg _ v _ A x continuous_const hc]
      have h := ih
      change (A ∘ averageList l f) = averageList l (A ∘ f) at h
      rw [h]

end AverageNaturality


end
end TruthMines.Core.AlgebraicGeometry.Hodge.DeRham
