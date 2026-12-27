module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DriftKernelSquare
import Mathlib.Tactic

/-!
# Loss around a directed cycle with site-dependent spin laws

A directed edge is normalized in its first coordinate only. Products
are a one-endpoint term of mass one plus a kernel centered in the first
coordinate. The latter has a multiplicative Hilbert--Schmidt bound.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DriftKernel

open _root_.MeasureTheory SlabPowers

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {μ ν σ : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ]

def mean (μ : Measure X) (K : C(X × X, ℝ)) (m : ℝ) : Prop :=
  ∀ y, ∫ x, K (x,y) ∂μ = m

def Bound (μ ν : Measure X) (K : C(X × X, ℝ)) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ (A : C(X × X, ℝ)) (u : C(X, ℝ)),
    (∀ x y, K (x,y) = u x + A (x,y)) ∧ (∫ x, u x ∂μ) = 1 ∧
    mean μ A 0 ∧ hs μ ν A ≤ r^2

variable {K L A B : C(X × X, ℝ)} {u v : C(X, ℝ)} {r s : ℝ}

omit [T2Space X] [SecondCountableTopology X] [IsProbabilityMeasure ν] in
theorem edge (hn : mean μ K 1) (hr : 0 ≤ r) (ha : hs μ ν (K-1) ≤ r^2) :
    Bound μ ν K r := by
  refine ⟨hr,K-1,1,?_,?_,?_,ha⟩
  · intro x y
    simp
  · simp
  · intro y
    simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply]
    rw [integral_sub (finite (by fun_prop)) (integrable_const _), hn y]
    simp

omit [T2Space X] [SecondCountableTopology X] in
theorem normalize (h : ∀ x y, K (x,y) = u x + A (x,y))
    (hu : ∫ x, u x ∂μ = 1) (hm : mean μ A 0) : mean μ K 1 := by
  intro y
  simp only [h]
  rw [integral_add (finite (by fun_prop)) (finite (by fun_prop)), hu, hm y, add_zero]

omit [T2Space X] in
theorem integrateRow {m : ℝ} (h : mean μ K m) (v : C(X, ℝ)) :
    (∫ x, ∫ y, K (x,y) * v y ∂ν ∂μ) = m * ∫ y, v y ∂ν := by
  rw [integral_integral_swap (finite (by unfold Function.uncurry; fun_prop) :
    Integrable (Function.uncurry fun x y => K (x,y) * v y) (μ.prod ν))]
  unfold mean at h
  simp_rw [integral_mul_const, h]
  exact integral_const_mul _ _

theorem centeredJoin (h : mean μ A 0) (B : C(X × X, ℝ)) : mean μ (join ν A B) 0 := by
  intro z
  have e := integrateRow (ν := ν) h
    (⟨fun y => B (y,z), by fun_prop⟩ : C(X, ℝ))
  rw [zero_mul] at e
  exact e

theorem expand (h : ∀ x y, K (x,y) = u x + A (x,y))
    (h' : ∀ x y, L (x,y) = v x + B (x,y)) (hb : mean ν B 0) (x z : X) :
    join ν K L (x,z) = (∫ y, K (x,y)*v y ∂ν) + join ν A B (x,z) := by
  have e (y : X) : K (x,y) * L (y,z) =
      K (x,y)*v y + A (x,y)*B (y,z) + u x*B (y,z) := by
    rw [h x y,h' y z]
    ring
  simp only [join_apply,e]
  rw [integral_add (finite (by fun_prop)) (finite (by fun_prop)),
    integral_add (finite (by fun_prop)) (finite (by fun_prop)),
    integral_const_mul, hb z, mul_zero, add_zero]

theorem Bound.comp (f : Bound μ ν K r) (g : Bound ν σ L s) :
    Bound μ σ (join ν K L) (r*s) := by
  obtain ⟨hr,A,u,h,hu,ha,hA⟩ := f
  obtain ⟨hs',B,v,h',hv,hb,hB⟩ := g
  let w : C(X, ℝ) := ⟨fun x => ∫ y, K (x,y)*v y ∂ν,
    continuousInt ν (by unfold Function.uncurry; fun_prop)⟩
  refine ⟨mul_nonneg hr hs', join ν A B, w, expand h h' hb, ?_, centeredJoin ha B, ?_⟩
  · have e := integrateRow (ν := ν) (normalize h hu ha) v
    rw [hv, one_mul] at e
    exact e
  · rw [mul_pow]
    exact (hs_join μ ν σ A B).trans
      (mul_le_mul hA hB (hs_nonneg ν σ B) (sq_nonneg _))

theorem Bound.cycle (f : Bound μ ν K r) (g : Bound ν μ L s) :
    |close μ ν K L - 1| ≤ r*s := by
  obtain ⟨hr,A,u,h,hu,ha,hA⟩ := f
  obtain ⟨hs',B,v,h',hv,hb,hB⟩ := g
  have H : close μ ν K L = 1 + close μ ν A B := by
    change (∫ x, join ν K L (x,x) ∂μ) = 1 + ∫ x, join ν A B (x,x) ∂μ
    simp_rw [expand h h' hb]
    rw [integral_add
      (finite (continuousInt ν (by unfold Function.uncurry; fun_prop))) (finite (by fun_prop)),
      integrateRow (normalize h hu ha) v, hv, one_mul]
  rw [H, add_sub_cancel_left]
  have hq := (close_sq μ ν A B).trans
    (mul_le_mul hA hB (hs_nonneg ν μ B) (sq_nonneg _))
  rw [← mul_pow] at hq
  nlinarith only [sq_abs (close μ ν A B), hq, mul_nonneg hr hs', abs_nonneg (close μ ν A B)]

end TruthMines.Core.MeasureTheory.GaugeTheory.DriftKernel
