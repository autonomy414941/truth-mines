module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SlabPowers
import Mathlib.Tactic

/-!
# A Hilbert--Schmidt bound for nonstationary compact kernels

Successive spins may have different conditional laws even when the
representation space stays fixed. The estimates use actual integrals
of continuous kernels on a compact spin space.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DriftKernel

open _root_.MeasureTheory SlabPowers

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ ν σ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ]

theorem finite {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {m : Measure Y} [IsFiniteMeasure m]
    {f : Y → ℝ} (h : Continuous f) : Integrable f m :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem continuousInt {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    [LocallyCompactSpace Y]
    {f : Y → X → ℝ} (h : Continuous (Function.uncurry f)) :
    Continuous (fun y => ∫ x, f y x ∂μ) := by
  simpa using continuous_parametric_integral_of_continuous (μ := μ) h isCompact_univ

omit [T2Space X] [SecondCountableTopology X] in
theorem square_le {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) :
    (∫ x, a x * b x ∂μ)^2 ≤ (∫ x, a x ^ 2 ∂μ) * ∫ x, b x ^ 2 ∂μ := by
  have h (y : X) : 2 * (a y * b y) * (∫ x, a x * b x ∂μ) ≤
      (a y)^2 * (∫ x, b x ^ 2 ∂μ) + (b y)^2 * ∫ x, a x ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (finite (by fun_prop)) (finite (by fun_prop))]
    apply integral_mono (finite (by fun_prop)) (finite (by fun_prop))
    intro x
    dsimp
    linarith only [sq_nonneg (a y*b x - b y*a x)]
  have g := integral_mono (μ := μ) (finite (by fun_prop)) (finite (by fun_prop)) h
  rw [integral_add (finite (by fun_prop)) (finite (by fun_prop)), integral_mul_const,
    integral_const_mul, integral_mul_const, integral_mul_const] at g
  nlinarith only [g]

def hs (A : C(X × X, ℝ)) : ℝ :=
  ∫ x, ∫ y, A (x,y)^2 ∂ν ∂μ

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem hs_nonneg (A : C(X × X, ℝ)) : 0 ≤ hs μ ν A :=
  integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

theorem hs_join (A B : C(X × X, ℝ)) :
    hs μ σ (join ν A B) ≤ hs μ ν A * hs ν σ B := by
  have h (x : X) :
      (∫ y, join ν A B (x,y)^2 ∂σ) ≤ (∫ u, A (x,u)^2 ∂ν) * hs ν σ B := by
    unfold hs
    rw [integral_integral_swap
      (finite (by unfold Function.uncurry; fun_prop) :
        Integrable (Function.uncurry fun u y => B (u,y)^2) (ν.prod σ)),
      ← integral_const_mul]
    refine integral_mono (finite (by fun_prop))
      (finite (continuous_const.mul (continuousInt ν (by unfold Function.uncurry; fun_prop)))) ?_
    intro y
    exact square_le ν (a := fun u => A (x,u)) (b := fun u => B (u,y))
      (by fun_prop) (by fun_prop)
  unfold hs
  rw [← integral_mul_const]
  exact integral_mono
    (finite (continuousInt σ (by unfold Function.uncurry; fun_prop)))
    (finite ((continuousInt ν (by unfold Function.uncurry; fun_prop)).mul continuous_const)) h

def close (A B : C(X × X, ℝ)) := ∫ x, ∫ y, A (x,y) * B (y,x) ∂ν ∂μ

omit [T2Space X] in
theorem close_sq (A B : C(X × X, ℝ)) :
    (close μ ν A B)^2 ≤ hs μ ν A * hs ν μ B := by
  have h := square_le (μ.prod ν) (a := fun z => A z) (b := fun z => B z.swap)
    (by fun_prop) (by fun_prop)
  rw [integral_prod _ (finite (by fun_prop)), integral_prod _ (finite (by fun_prop)),
    integral_prod _ (finite (by fun_prop))] at h
  unfold hs
  rw [integral_integral_swap (finite (by unfold Function.uncurry; fun_prop) :
    Integrable (Function.uncurry fun y x => B (y,x)^2) (ν.prod μ))]
  exact h

end TruthMines.Core.MeasureTheory.GaugeTheory.DriftKernel
