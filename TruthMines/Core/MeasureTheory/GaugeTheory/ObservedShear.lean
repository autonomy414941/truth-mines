module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedCutSquare
import Mathlib.Tactic

/-!
# A square estimate after the fitted rank-one subtraction

For a unit vector g remove the g component of a row using a
possibly oblique projection. A Gram inequality keeps the factor
equal to the squared norm of the fitted vector divided by the
trial energy.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

omit [T2Space X] [SecondCountableTopology X] in
theorem cross_sub (f g u : C(X, ℝ)) (x y : ℝ) :
    dot μ (f-x • g) (u-y • g) =
      dot μ f u - y*dot μ f g - x*dot μ u g + x*y*dot μ g g := by
  rw [dot_sub, dot_smul, dot_comm μ f (_-_), dot_sub, dot_smul, dot_comm μ g (_-_),
    dot_sub, dot_smul, dot_comm μ u f, dot_comm μ g f]
  ring

omit [T2Space X] [SecondCountableTopology X] in
theorem gram_row (f g u : C(X, ℝ)) (s : ℝ)
    (hg : dot μ g g = 1) (hx : dot μ f g = s * dot μ u g) :
    dot μ u g ^ 2 * dot μ (f-s • u) (f-s • u) + dot μ f u ^ 2 ≤
      dot μ u u * dot μ f f := by
  have hc := dot_cs μ (f - dot μ f g • g) (u - dot μ u g • g)
  simp only [cross_sub, hg, hx] at hc
  rw [cross_sub]
  linarith only [hc]

theorem fit_scale {K : Form X} {g : C(X, ℝ)} (ha : 0 < energy μ K g) :
    dot μ (fit μ K g) g = Real.sqrt (energy μ K g) := by
  rw [fit_dot, ← evaluate, mul_comm, ← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.mpr ha).ne']
  exact (Real.mul_self_sqrt ha.le).symm

omit [T2Space X] [SecondCountableTopology X] in
theorem equal_dots {A B : C(X, ℝ)} (h : ∀ f, dot μ f A = dot μ f B) :
    ∀ᵐ x ∂μ, A x = B x := by
  have hs : dot μ (A-B) (A-B) = 0 := by
    rw [dot_sub, dot_comm μ A, dot_comm μ B, h, sub_self]
  have h0 := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg ((A-B) x))
    (finite (m := μ) (f := fun x => (A-B) x * (A-B) x) (by fun_prop))).mp hs
  filter_upwards [h0] with x hx
  change (A x - B x) * (A x - B x) = 0 at hx
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hx)

namespace Cut

variable {μ} {K : Form X} (c : Cut μ K)

theorem left_action (g : C(X, ℝ)) :
    ∀ᵐ x ∂μ, act μ (revForm c.right) g x = c.Q (act μ K g) x := by
  apply equal_dots
  intro f
  rw [adjoint_flip, c.act_eq c.first, ← transpose μ c.sym, c.adj]

end Cut


end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
