module

public import TruthMines.Results.SphericalSlicing.Statement
public import TruthMines.Results.SphericalSlicing.RandomTest
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The cost of rotating a hemisphere or a wedge

The zero parameter selects a single diameter. A unit complex number
specifies the relative angle of a second diameter.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing


open scoped ComplexConjugate

local notation "G" => stdGaussian ℂ

def arc (u w z : ℂ) :=
  (if u = 0 then 1 else Real.sign ⟪z,w*u⟫) * Real.sign ⟪z,w⟫

lemma arc_bound (u w z : ℂ) : |arc u w z| ≤ 1 := by
  rw [arc, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (sign_bound _)
  split_ifs
  · simp
  · exact sign_bound _

lemma measurable_arc (u : ℂ) : Measurable (Function.uncurry (arc u)) := by
  unfold arc Function.uncurry
  split_ifs <;> fun_prop

lemma arc_zero (u w : ℂ) : arc u w 0 = 0 := by simp [arc]

private lemma shift (u w z : ℂ) : ⟪z,w*u⟫ = ⟪z * conj u,w⟫ := by
  simp only [Complex.inner, map_mul, starRingEnd_self_apply]
  congr 1
  ring

private lemma product_diff {a b c d : ℝ} (ha : |a| ≤ 1) (hd : |d| ≤ 1) :
    |a*b-c*d| ≤ |b-d|+|a-c| := by
  rw [show a*b-c*d = a*(b-d) + (a-c)*d by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha)
    (mul_le_of_le_one_right (abs_nonneg _) hd)

private lemma arc_diff (u w x y : ℂ) :
    |arc u w x - arc u w y| ≤
      |Real.sign ⟪x,w⟫ - Real.sign ⟪y,w⟫| +
      |Real.sign ⟪x * conj u,w⟫ - Real.sign ⟪y * conj u,w⟫| := by
  by_cases hu : u = 0
  · simp [arc, hu]
  · simp only [arc, ite_eq_right hu, shift]
    exact product_diff (sign_bound _) (sign_bound _)

private lemma sign_diff_integrable (x y : ℂ) :
    Integrable (fun w => |Real.sign ⟪x,w⟫ - Real.sign ⟪y,w⟫|) G := by
  apply int_bounded (K := 2) (by fun_prop)
  exact fun _ => by rw [abs_abs]; exact sign_difference ..

lemma arc_separation {u : ℂ} (hu : u = 0 ∨ ‖u‖ = 1) (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (∫ w, |arc u w x - arc u w y| ∂G) ≤ 2 * signCost * ‖x-y‖ := by
  have H := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((sign_diff_integrable x y).add (sign_diff_integrable (x * conj u) (y * conj u)))
    (ae_of_all _ (fun w => arc_diff u w x y))
  rw [integral_add' (sign_diff_integrable ..) (sign_diff_integrable ..)] at H
  refine H.trans ?_
  rw [two_mul, add_mul]
  refine add_le_add (sign_separation hx hy) ?_
  rcases hu with rfl|hu
  · simp only [map_zero, mul_zero, sub_self, abs_zero, integral_zero]
    exact mul_nonneg signCost_pos.le (norm_nonneg _)
  have he : ‖x * conj u - y * conj u‖ = ‖x-y‖ := by
    rw [← sub_mul, norm_mul, Complex.norm_conj, hu, mul_one]
  conv_rhs => rw [← he]
  exact sign_separation (by rw [norm_mul, Complex.norm_conj, hu, hx, mul_one])
    (by rw [norm_mul, Complex.norm_conj, hu, hy, mul_one])

lemma arcCost_pos : 0 < arcCost := by unfold arcCost; linarith [signCost_pos]

theorem arc_transport {A : Type*} [MeasurableSpace A] (μ ν : Measure A)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {X : A → ℂ}
    (hm : Measurable X) (hx : ∀ a, X a = 0 ∨ ‖X a‖ = 1)
    {u : ℂ} (hu : u = 0 ∨ ‖u‖ = 1) :
    (∫ w, |gap μ ν (fun x => arc u w (X x))| ∂G) ≤ arcCost * transport μ ν X :=
  random_test μ ν hm hx (measurable_arc u) (arc_bound u) (arc_zero u)
    (mul_nonneg (by norm_num) signCost_pos.le) (arc_separation hu)

end TruthMines.SphericalSlicing
