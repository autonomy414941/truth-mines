module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedBound
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

/-!
# A lower triangle bound for a positive comparison

A nonnegative quadratic form gives Cauchy on two sections.
Integrating that inequality gives the squared long to short comparison.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

variable {K : Form X}

omit [T2Space X] [SecondCountableTopology X] in
theorem dot_right (f g t : C(X, ℝ)) (r : ℝ) :
    dot μ f (g + r • t) = dot μ f g + r * dot μ f t := by
  rw [dot_comm, dot_add, dot_smul, dot_comm μ g, dot_comm μ t]

theorem pos_quad (h : Sym K) (hp : Positive μ K) (f g : C(X, ℝ)) :
    dot μ f (act μ K g)^2 ≤ dot μ f (act μ K f) * dot μ g (act μ K g) := by
  have hs : dot μ g (act μ K f) = dot μ f (act μ K g) := by
    rw [transpose μ h g f, dot_comm]
  have ht (r : ℝ) : 0 ≤ dot μ f (act μ K f) * (r*r) +
      (2 * dot μ f (act μ K g)) * r + dot μ g (act μ K g) := by
    have e := hp (g + r • f)
    rw [evaluate, act_add, act_smul, dot_add, dot_smul, dot_right, dot_right, hs] at e
    linarith only [e]
  have hd := discrim_le_zero ht
  unfold discrim at hd
  linarith only [hd]

theorem third_entry (h : Sym K) (x y : X) :
    slab μ K 2 (x,y) = dot μ (sectionAt K x) (act μ K (sectionAt K y)) := by
  change join μ K (join μ K K) (x,y) = _
  unfold dot
  simp only [join_apply, act_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  change K (x,u) * (∫ v, K (u,v) * K (v,y) ∂μ) =
    K (x,u) * (∫ v, K (u,v) * K (y,v) ∂μ)
  simp_rw [fun v => h v y]

theorem positive_lower (h : Sym K) (hp : Positive μ K) :
    sixth μ K ≤ cube μ K ^ 2 := by
  have he (x y : X) : slab μ K 2 (x,y)^2 ≤
      slab μ K 2 (x,x) * slab μ K 2 (y,y) := by
    rw [third_entry μ h, third_entry μ h, third_entry μ h]
    exact pos_quad μ h hp _ _
  have hx (x : X) : (∫ y, slab μ K 2 (x,y)^2 ∂μ) ≤
      slab μ K 2 (x,x) * cube μ K := by
    rw [cube_diag, ← integral_const_mul]
    exact integral_mono (finite (by fun_prop)) (finite (by fun_prop)) (he x)
  rw [sq, cube_diag μ K]
  unfold sixth hs
  nth_rw 2 [← cube_diag μ K]
  rw [← integral_mul_const]
  exact integral_mono (finite (continuousInt μ (by unfold Function.uncurry; fun_prop)))
    (finite (by fun_prop)) hx

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
