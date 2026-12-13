module

public import TruthMines.ReciprocalIsotropy.Conditional
public import TruthMines.ReciprocalIsotropy.Pointwise
public import TruthMines.ReciprocalIsotropy.Polarization

/-!
# The defect for strong polarization

The off-diagonal part of the Gram matrix measures the difference
between the squared logarithmic gradient and the strong polarization
sum. Its forces on each two-dimensional flat are the weighted
cotangent sums in that plane.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy.Arrangement

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (A : Arrangement ι E)

open Classical in
def gramOff (i j : ι) := if i = j then 0 else ⟪A.v i, A.v j⟫

def imbalance := A.defect A.gramOff

lemma imbalance_nonneg : 0 ≤ A.imbalance := A.defect_nonneg _

lemma gramOff_self (i : ι) : A.gramOff i i = 0 := by simp [gramOff]

lemma gramOff_symm (i j : ι) : A.gramOff i j = A.gramOff j i := by
  by_cases h : i = j
  · subst j; rfl
  simp [gramOff, h, Ne.symm h, real_inner_comm (A.v i)]

lemma potential_height (x : E) :
    A.potential x * A.height x = ∑ i, A.w i ^ 2 * A.eta i x ^ 2 := by
  rw [potential, sum_mul]
  exact sum_congr rfl fun i _ => by simp [height, eta, div_eq_mul_inv, mul_pow, mul_assoc]

lemma interaction_gramOff {x : E} (hx : A.Regular x) :
    A.interaction A.gramOff x = 1 - A.potential x * A.height x := by
  classical
  have hn := norm_ne_zero_iff.mpr (A.field_ne hx)
  have he : (∑ i, ∑ j, A.w i * A.w j * ⟪A.v i, A.v j⟫ *
      (A.eta i x * A.eta j x)) = 1 := by
    calc
      _ = ⟪A.field x,A.field x⟫ * A.height x := by
        conv_rhs =>
          lhs
          unfold field
          simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
        simp only [sum_mul]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
          simp only [eta, height, div_eq_mul_inv, real_inner_comm (A.v i) (A.v j)]
          ring
      _ = 1 := by rw [height, real_inner_self_eq_norm_sq, mul_inv_cancel₀ (pow_ne_zero _ hn)]
  rw [eq_sub_iff_add_eq, ← he, A.potential_height, interaction, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [eq_comm, ← sub_eq_iff_eq_add', ← sum_sub_distrib]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp [edge, gramOff, A.unit, sq, mul_assoc]
  · intro j _ hji
    simp [edge, gramOff, Ne.symm hji]

variable [FiniteDimensional ℝ E]

/-- Relative error measured with respect to the polarization potential. -/
theorem relative_error {m : ℝ} (hm : 0 < m) (hw : ∀ i, m ≤ A.w i)
    {x : E} (hx : A.Regular x) :
    |1 - A.potential x * A.height x| ≤
      2 * √A.imbalance / m * (A.potential x * A.height x) := by
  rw [← A.interaction_gramOff hx, A.potential_height, div_mul_eq_mul_div, mul_div_assoc]
  refine (A.interaction_le A.gramOff_symm A.gramOff_self hx).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ hm, sum_mul]
  refine sum_le_sum fun i _ => ?_
  convert mul_le_mul_of_nonneg_left (hw i) (mul_nonneg (A.pos i).le
    (sq_nonneg (A.eta i x))) using 1
  ring

variable [Nonempty ι] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

theorem polarization_variance {μ : Measure E} (hμ : μ = γ ∨ μ = surface E) (n : ℕ) :
    (∫ x, (1 - A.potential x * A.height x) ^ 2 * A.height x ^ n ∂μ) =
      4 * factor n * A.imbalance * ∫ x, A.height x ^ n ∂μ := by
  calc
    _ = ∫ x, A.interaction A.gramOff x ^ 2 * A.height x ^ n ∂μ := by
      exact integral_congr_ae ((A.regular_of_measure hμ).mono fun _ hx =>
        by simp only [A.interaction_gramOff hx])
    _ = _ := by
      rcases hμ with rfl | rfl
      · exact A.gaussian_variance A.gramOff_symm A.gramOff_self n
      · exact A.surface_variance A.gramOff_symm A.gramOff_self n

theorem imbalance_zero_iff :
    A.imbalance = 0 ↔ ∀ x, A.Regular x → A.potential x = ‖A.field x‖ ^ 2 := by
  constructor
  · intro h x hx
    have hz := (A.defect_zero_iff A.gramOff).mp h
    have he := A.interaction_gramOff hx
    rw [A.interaction_eq A.gramOff_symm A.gramOff_self hx] at he
    have he' : (∑ B ∈ A.flats, (2 * ∑ i ∈ B, A.w i *
        (A.eta i x * ⟪A.part B x,A.force A.gramOff B i⟫)) / A.weight B) = 0 := by
      apply sum_eq_zero
      intro B hB
      simp [sum_eq_zero (s := B) (f := fun i => A.w i *
        (A.eta i x * ⟪A.part B x,A.force A.gramOff B i⟫))
        (fun i hi => by rw [hz B hB i hi]; simp)]
    rw [he', eq_comm, sub_eq_zero, height, ← div_eq_mul_inv,
      eq_div_iff (pow_ne_zero _ (norm_ne_zero_iff.mpr (A.field_ne hx))), one_mul] at he
    exact he.symm
  · intro h
    have he := A.polarization_variance (μ := γ) (.inl rfl) 0
    have hz : (∫ x, (1 - A.potential x * A.height x) ^ 2 * A.height x ^ 0 ∂γ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [A.ae_regular] with x hx
      rw [h x hx, height, mul_inv_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr (A.field_ne hx)))]
      norm_num
    rw [hz] at he
    norm_num [factor] at he
    linarith

end TruthMines.ReciprocalIsotropy.Arrangement
