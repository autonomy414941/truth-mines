module

public import TruthMines.Results.WilsonElectricTail.Coefficients

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

open Filter Topology
open scoped Matrix ComplexOrder

/-- The Wilson well vanishes only at the identity, including the endpoint
where the usual conjugacy angle is singular. -/
theorem endpoint (x : G) (h : halfTrace x = 1) : x = 1 := by
  have hu : x.valᴴ * x.val = 1 := x.property.1.1
  have ht : x.val.trace.re = 2 := by unfold halfTrace at h; linarith
  apply Subtype.ext
  change x.val = 1
  apply sub_eq_zero.mp
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sub_mul, mul_sub, hu,
    mul_one, one_mul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_one, Matrix.trace_conjTranspose]
  apply Complex.ext <;> norm_num [ht]

theorem peak_modulus (f : FunG) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : G, |f x - f 1| ≤ ε + C * (1-halfTrace x) := by
  let s := {x : G | ε ≤ |f x - f 1|}
  have hs : IsCompact s :=
    (isClosed_le continuous_const (f.continuous.sub continuous_const).abs).isCompact
  by_cases hn : s.Nonempty
  · obtain ⟨y,hy,hmin⟩ := hs.exists_isMinOn hn (f := fun x => 1-halfTrace x)
      (continuous_const.sub continuous_halfTrace).continuousOn
    have hp : 0 < 1-halfTrace y := by
      have hl := (abs_le.mp (half_bound y)).2
      by_contra! h
      have e := endpoint y (by linarith)
      change ε ≤ |f y - f 1| at hy
      simp only [e,sub_self,abs_zero] at hy
      exact he.not_ge hy
    let C := (2*‖f‖)/(1-halfTrace y)
    have hc : 0 ≤ C := by unfold C; positivity
    refine ⟨C,hc,fun x => ?_⟩
    by_cases hx : x ∈ s
    · have hl : 2*‖f‖ ≤ C * (1-halfTrace x) := by
        convert mul_le_mul_of_nonneg_left (show 1-halfTrace y ≤ 1-halfTrace x from hmin hx)
          hc using 1
        exact (div_mul_cancel₀ _ hp.ne').symm
      linarith [abs_sub (f x) (f 1), abs_eval f x, abs_eval f 1]
    · have hu : |f x - f 1| < ε := lt_of_not_ge hx
      exact hu.le.trans (le_add_of_nonneg_right (mul_nonneg hc
        (sub_nonneg.mpr (abs_le.mp (half_bound x)).2)))
  · refine ⟨0,le_rfl,fun x => ?_⟩
    rw [zero_mul, add_zero]
    exact le_of_not_ge fun h => hn ⟨x,h⟩

end TruthMines.Results.WilsonElectricTail
