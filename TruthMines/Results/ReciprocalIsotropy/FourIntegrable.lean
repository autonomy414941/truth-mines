module

public import TruthMines.Results.ReciprocalIsotropy.Span
public import TruthMines.Results.ReciprocalIsotropy.Shift

/-!
# Four independent singularities

The angular averaging test removes one order of singularity in total.
Distribute it equally among all four projections.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy.Arrangement

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

variable {A : Arrangement ι E} {i j k l : ι}

private lemma independent_product (h : A.Triple i j k) (hl : A.v l ∉ A.space i j k) :
    Integrable (fun x => quarterPower ⟪A.v i, x⟫ * quarterPower ⟪A.v j, x⟫ *
      quarterPower ⟪A.v k, x⟫ * quarterPower ⟪A.v l, x⟫) γ := by
  obtain ⟨u, hu, hu', hu''⟩ := h 1 0 0
  obtain ⟨v, hv, hv', _⟩ := h 0 1 0
  obtain ⟨w, hw, hw', hw''⟩ := h 0 0 1
  obtain ⟨z, hz, hz₁, hz₂, hz₃⟩ := fourth_shift hl
  have hi : Integrable (fun x => quarterPower ⟪A.v i, x⟫) γ := by
    simpa only [one_mul] using add_projection hu (f := fun _ => 1) measurable_const
      (integrable_const (μ := γ) 1) (fun _ _ => rfl)
  have hj := add_projection hv' (by fun_prop) hi
    (fun x t => by simp [inner_add_right, real_inner_smul_right, hv])
  have hk := add_projection hw'' (by fun_prop) hj
    (fun x t => by simp [inner_add_right, real_inner_smul_right, hw, hw'])
  exact add_projection hz (by fun_prop) hk
    (fun x t => by simp [inner_add_right, real_inner_smul_right, hz₁, hz₂, hz₃])

private lemma fourth_bound {a b c d r K : ℝ} (hr : 0 < r) (hk : 0 < K)
    (ha : |a⁻¹| ≤ K * r) (hb : |b⁻¹| ≤ K * r) (hc : |c⁻¹| ≤ K * r) (hd : |d⁻¹| ≤ K * r) :
    |a⁻¹ * b⁻¹ * c⁻¹ * d⁻¹| * r⁻¹ ≤
      K * (quarterPower a * quarterPower b * quarterPower c * quarterPower d) := by
  have hm : |a⁻¹ * b⁻¹ * c⁻¹ * d⁻¹| ≤ (K * r) ^ 4 := by
    simp only [abs_mul]
    rw [show (K * r) ^ 4 = K*r * (K*r) * (K*r) * (K*r) by ring]
    exact mul_le_mul (mul_le_mul (mul_le_mul ha hb (abs_nonneg _) (by positivity)) hc
      (abs_nonneg _) (by positivity)) hd (abs_nonneg _) (by positivity)
  have hq : 0 ≤ K * (quarterPower a * quarterPower b * quarterPower c * quarterPower d) :=
    mul_nonneg hk.le (mul_nonneg (mul_nonneg (mul_nonneg (quarterPower_nonneg _)
      (quarterPower_nonneg _)) (quarterPower_nonneg _)) (quarterPower_nonneg _))
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hq
  rw [← div_eq_mul_inv, div_pow, div_le_iff₀ (by positivity), pow_succ _ 3]
  apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ |a⁻¹ * b⁻¹ * c⁻¹ * d⁻¹| ^ 3)).trans_eq
  simp only [abs_mul, mul_pow, quarterPower_four]
  ring

lemma integrable_four (h : A.Triple i j k) (hl : A.v l ∉ A.space i j k) :
    Integrable (fun x => |⟪A.v i, x⟫⁻¹ * ⟪A.v j, x⟫⁻¹ * ⟪A.v k, x⟫⁻¹ *
      ⟪A.v l, x⟫⁻¹| * ‖A.field x‖⁻¹) γ := by
  obtain ⟨K, hk, hh⟩ := A.chamber_bound
  refine ((independent_product h hl).const_mul K).mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [A.ae_regular] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact fourth_bound (norm_pos_iff.mpr (A.field_ne hx)) hk (hh x hx i) (hh x hx j)
    (hh x hx k) (hh x hx l)

end TruthMines.ReciprocalIsotropy.Arrangement
