module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DriftSpinProduct
import Mathlib.Tactic

/-!
# Six arbitrary SU(2) staples

Any signs may be absorbed into the six unit quaternions. The linear
coefficient is unrestricted. The quadratic part costs at most .12
after its constant and linear terms have been separated.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DriftGraph

open _root_.MeasureTheory DriftHaar DirectionalPin Finset SU2WilsonBessel
open scoped RealInnerProductSpace

structure Staples where
  u : Fin 6 → SUN 2
  β : Fin 6 → ℝ
  κ : Fin 6 → ℝ
  range : ∀ i, κ i ∈ Set.Icc (0:ℝ) 0.02

namespace Staples

variable (A : Staples)

def cosine (i : Fin 6) (g : SUN 2) := halfTrace (g*(A.u i)⁻¹)

def penalty (g : SUN 2) : ℝ := ∑ i, A.κ i * (A.cosine i g)^2

theorem cost (g : SUN 2) : A.penalty g ∈ Set.Icc (0:ℝ) 0.12 := by
  have h (i : Fin 6) : (A.cosine i g)^2 ≤ 1 := by
    have e := abs_real_inner_le_norm (row (A.u i)) (row g)
    rw [row_inner,norm_row,norm_row,one_mul] at e
    simpa [cosine] using pow_le_pow_left₀ (abs_nonneg _) e 2
  constructor
  · exact sum_nonneg (fun i _ => mul_nonneg (A.range i).1 (sq_nonneg _))
  · have e := sum_le_sum (s := univ) (fun i _ =>
      mul_le_mul (A.range i).2 (h i) (sq_nonneg _) (by norm_num))
    simpa [penalty] using e.trans (by norm_num : (∑ _ : Fin 6, (0.02:ℝ)*1) ≤ 0.12)

def spin : Spin where
  field := ∑ i, (A.β i+2*A.κ i) • row (A.u i)
  extra := ⟨fun g => Real.exp (- A.penalty g), by
    have := SU2WilsonBessel.continuous_halfTrace
    unfold penalty cosine
    fun_prop⟩
  range g := logRange (by linarith [(A.cost g).2]) (neg_nonpos.mpr (A.cost g).1)

def action (g : SUN 2) : ℝ :=
  ∑ i, (A.β i * A.cosine i g - A.κ i * (1-A.cosine i g)^2)

/-- The extra constant cancels in every normalized comparison. -/
theorem decomposition (g : SUN 2) :
    tilt A.spin.field g * A.spin.extra g =
      Real.exp (A.action g) * Real.exp (∑ i, A.κ i) := by
  change Real.exp ⟪∑ i, (A.β i+2*A.κ i) • row (A.u i),row g⟫ *
    Real.exp (-A.penalty g) = _
  rw [← Real.exp_add, ← Real.exp_add, sum_inner, penalty, action,
    ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [real_inner_smul_left, row_inner]
  unfold cosine
  ring

end Staples

/-- A transported successor can be any continuous SU(2)-valued pole. -/
def steer (a : ℝ) (u : C(SUN 2, SUN 2)) : C(SUN 2, Row) :=
  ⟨fun g => a • row (u g), by have := row_cont; fun_prop⟩

theorem steer_size (a : ℝ) (u : C(SUN 2, SUN 2)) (g : SUN 2) :
    ‖steer a u g‖ = |a| := by
  change ‖a • row (u g)‖ = _
  rw [norm_smul,Real.norm_eq_abs,norm_row,mul_one]

theorem steer_density (a : ℝ) (u : C(SUN 2, SUN 2)) (g h : SUN 2) :
    test (steer a u h) g = Real.exp (a * halfTrace (g * (u h)⁻¹)) := by
  change Real.exp ⟪a • row (u h),row g⟫ = _
  rw [real_inner_smul_left,row_inner]

end TruthMines.Core.MeasureTheory.GaugeTheory.DriftGraph
