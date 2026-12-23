module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.Hopf
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.Test
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Interval
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Zero

/-!
# Quantitative fixed-box vacuum projection for the periodic Wilson measure
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal

open scoped InnerProductSpace
open WilsonTransfer
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open Filter
open scoped Topology

variable (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] {β : ℝ}

/-- The weighted Hopf constant in terms of the number of spatial links. -/
theorem hopfRatio_eq_tanh (β : ℝ) :
    hopfRatio S β = Real.tanh (β * Fintype.card (SliceLink S)) := by
  let x := β * Fintype.card (SliceLink S)
  have h : temporalRatio S β = Real.exp (-x) / Real.exp x := by
    rw [temporalRatio, ← Real.exp_sub]
    congr 1
    unfold x
    ring
  rw [hopfRatio, h, Real.tanh_eq]
  change (1 - Real.exp (-x) / Real.exp x) / (1 + Real.exp (-x) / Real.exp x) =
    (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))
  field_simp

/-- Fixed spatial torus, unmodified Wilson measure. The same unit
vacuum controls the spectrum and all zero-temperature limits.
The upper endpoint of the interval is strictly below the vacuum
eigenvalue by `hopfRatio_mem`. -/
theorem fixed_box_vacuum (hβ : 0 ≤ β) :
    ∃ (Ω : gaugeFixed (S := S) (N := N)) (v : ℝ), ‖Ω‖ = 1 ∧ 0 < v ∧
      spatialPhysicalWilsonTransfer β Ω = (v : ℂ) • Ω ∧
      spectrum ℝ (vacuumRestriction (spatialPhysicalWilsonTransfer β) Ω) ⊆
        Set.Icc 0 (Real.tanh (β * Fintype.card (SliceLink S)) * v) ∧
      ∀ (w : ℕ) (X : SpatialTest S N w),
        Tendsto (fun k : ℕ => X.expect β (k+1)) atTop
          (𝓝 (⟪Ω, X.op β Ω⟫_ℂ / (v : ℂ)^w)) := by
  let T := transfer N S hβ
  have hv := exists_wilson_vacuum N S hβ
  let i := hv.choose
  have hi := hv.choose_spec.1
  have hr := hv.choose_spec.2.2
  have hb := hopfRatio_mem S hβ
  simp only [← op_eq N S hβ, ← hopfRatio_eq_tanh S β]
  refine ⟨T.basis i, T.value i, T.basis.orthonormal.1 i, hi, T.eigen i,
    T.vacuum_interval i (mul_nonneg hb.1 hi.le) hr, ?_⟩
  · intro w X
    have hstrict (j : T.Index) (hj : j ≠ i) : T.value j < T.value i :=
      (hr j hj).trans_lt (mul_lt_of_lt_one_left hi hb.2)
    apply ((T.mean_tendsto_vacuum hi hstrict w (X.op β)).comp
      (tendsto_add_atTop_nat 1)).congr'
    filter_upwards [eventually_ge_atTop w] with k hk
    exact X.mean_eq hβ (p := k+1) (Nat.lt_succ_of_le hk)

/-- The reciprocal purity defect on the same spatial volume. -/
def torusDefect (β : ℝ) (p : ℕ) [NeZero p] : ℝ :=
  partitionFunction N (Fin.cons p S) β ^ 2 / partitionFunction N (Fin.cons (2*p) S) β - 1

/-- Explicit finite-box exponential decay. The prefactor is given by
two torus partition functions. All four tori in the inequality use
the same spatial dimensions and the same bare coupling. -/
theorem torusDefect_decay (hβ : 0 ≤ β) (p : ℕ) [NeZero p] (n : ℕ) :
    torusDefect N S β (p+n) ≤
      (2 + torusDefect N S β p) *
        (Real.tanh (β * Fintype.card (SliceLink S)) ^ n * torusDefect N S β p) := by
  obtain ⟨i, hi, htop, hr⟩ := exists_wilson_vacuum N S hβ
  have hb := hopfRatio_mem S hβ
  simpa only [torusDefect, defect_eq, hopfRatio_eq_tanh] using
    (transfer N S hβ).defect_decay hi htop hb.1 hb.2.le hr (NeZero.pos p) n

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal
