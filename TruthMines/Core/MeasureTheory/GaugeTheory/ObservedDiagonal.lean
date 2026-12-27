module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedMiddleExit
import Mathlib.Tactic

/-!
# A diagonal estimate for the integrated triangle

A bound on each real two by two minor controls the integrated
cube by the cube of the integrated diagonal. No support or
absolute continuity assumption is used on the outer law.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

def diag (K : Form X) : ℝ := ∫ x, K (x,x) ∂μ

structure Minors (K : Form X) : Prop where
  nn : ∀ x, 0 ≤ K (x,x)
  minor : ∀ x y, K (x,y)^2 ≤ K (x,x)*K (y,y)

variable {K : Form X}

omit [T2Space X] [MeasurableSpace X] [CompactSpace X] [SecondCountableTopology X]
    [BorelSpace X] in
theorem Minors.point (h : Minors K) (p : X × X × X) :
    walk K K K p ≤ K (p.1,p.1)*K (p.2.1,p.2.1)*K (p.2.2,p.2.2) := by
  rcases p with ⟨x,y,z⟩
  have hx := h.nn x
  have hy := h.nn y
  have hz := h.nn z
  have hc := mul_le_mul
    (mul_le_mul (h.minor x y) (h.minor y z) (sq_nonneg _) (mul_nonneg hx hy))
    (h.minor z x) (sq_nonneg _) (mul_nonneg (mul_nonneg hx hy) (mul_nonneg hy hz))
  have hb : 0 ≤ K (x,x)*K (y,y)*K (z,z) := mul_nonneg (mul_nonneg hx hy) hz
  change K (x,y)*K (y,z)*K (z,x) ≤ _
  nlinarith only [hc,hb]

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [IsProbabilityMeasure μ] in
theorem diag_nn (h : Minors K) : 0 ≤ diag μ K := integral_nonneg h.nn

omit [T2Space X] in
theorem cube_diag_upper (h : Minors K) : cube μ K ≤ diag μ K ^ 3 := by
  have he := integral_mono (integrable_walk μ K K K) (finite (by fun_prop)) h.point
  apply he.trans_eq
  rw [integral_prod _ (finite (by fun_prop))]
  have hi (x : X) : (∫ p : X × X, K (x,x)*K (p.1,p.1)*K (p.2,p.2) ∂μ.prod μ) =
      K (x,x) * diag μ K ^ 2 := by
    rw [integral_prod _ (finite (by fun_prop))]
    simp only [integral_const_mul, integral_mul_const, diag]
    ring
  simp only [hi, integral_mul_const, diag]
  ring

theorem centered_diag (K : Form X) :
    diag μ (center μ K) = diag μ K - energy μ K 1 := by
  unfold diag
  simp_rw [center_apply]
  rw [integral_add (finite (by fun_prop)) (finite (by fun_prop)),
    integral_sub (finite (by fun_prop)) (finite (by fun_prop)),
    integral_sub (finite (by fun_prop)) (finite (by fun_prop)), row_average,
    integral_const, probReal_univ, one_smul]
  ring

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
