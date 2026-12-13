module

public import TruthMines.ReciprocalIsotropy.Sphere
public import TruthMines.ReciprocalIsotropy.Comparison

/-!
# Reciprocal quadratic forms

The coefficient matrix Q is arbitrary with trace one. Its entry (i,j)
multiplies √(wᵢwⱼ)/(XᵢXⱼ). The weighted diagonal recovers the classical
strong polarization sum. The scalar identities below include both Gaussian
and surface measure.
-/

@[expose] public section

open MeasureTheory Set Real Finset ProbabilityTheory
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy.Arrangement

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (A : Arrangement ι E) (Q : ι → ι → ℝ)

/-- The reciprocal quadratic form in the coordinates √wᵢ/⟨vᵢ,x⟩. -/
def form (x : E) := ∑ i, ∑ j, Q i j * (√(A.w i) / ⟪A.v i, x⟫) * (√(A.w j) / ⟪A.v j, x⟫)

lemma potential_eq_form [DecidableEq ι] :
    A.potential = A.form (fun i j => if i = j then A.w i else 0) := by
  ext x
  simp only [form, potential, ite_mul, zero_mul, sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, div_mul_div_comm, Real.mul_self_sqrt (A.pos i).le,
    ← mul_div_assoc, sq, sq]

lemma potential_pos [Nonempty ι] {x : E} (hx : A.Regular x) : 0 < A.potential x :=
  sum_pos (fun i _ => div_pos (sq_pos_of_pos (A.pos i)) (sq_pos_of_ne_zero (hx i)))
    univ_nonempty

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
@[fun_prop] lemma measurable_form : Measurable (A.form Q) := by unfold form; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma form_height (x : E) :
    A.form Q x * A.height x = ∑ i, ∑ j, Q i j * (A.Z i x * A.Z j x) := by
  simp only [form, height, Z, eta, sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [div_eq_mul_inv]
  ring

variable {μ : Measure E}

lemma regular_of_measure (hμ : μ = stdGaussian E ∨ μ = surface E) :
    ∀ᵐ x ∂μ, A.Regular x := by
  rcases hμ with rfl | rfl
  · exact A.ae_regular
  · exact A.ae_surface_regular

variable [Nonempty ι]

theorem form_identity (hμ : μ = stdGaussian E ∨ μ = surface E)
    (hQ : ∑ i, Q i i = 1) (f : ℝ → ℝ) (hf : Measurable f)
    (hi : Integrable (fun x => f (A.height x)) μ) :
    Integrable (fun x => (A.form Q x * A.height x - 1) * f (A.height x)) μ ∧
      (∫ x, (A.form Q x * A.height x - 1) * f (A.height x) ∂μ) = 0 := by
  classical
  have he (i j : ι) : (∫ x, A.Z i x * A.Z j x * f (A.height x) ∂μ) =
      (if i = j then 1 else 0) * ∫ x, f (A.height x) ∂μ := by
    rcases hμ with rfl | rfl
    · exact A.gaussian_isotropy i j hf hi
    · exact A.surface_isotropy i j hf hi
  let G := fun i j x => Q i j * (A.Z i x * A.Z j x * f (A.height x))
  have hg (i j : ι) : Integrable (G i j) μ :=
    (A.Z_integrable (A.regular_of_measure hμ) i j hi).const_mul _
  have hj (i : ι) : Integrable (fun x => ∑ j, G i j x) μ :=
    integrable_finsetSum _ fun j _ => hg i j
  have hk : Integrable (fun x => ∑ i, ∑ j, G i j x) μ :=
    integrable_finsetSum _ fun i _ => hj i
  simp only [A.form_height, sub_mul, one_mul, sum_mul, mul_assoc (Q _ _)]
  refine ⟨hk.sub hi, ?_⟩
  rw [integral_sub hk hi, integral_finsetSum _ (fun i _ => hj i)]
  simp_rw [integral_finsetSum _ (fun j _ => hg _ j)]
  simp only [G, integral_const_mul, he]
  simp [← sum_mul, hQ, ite_mul, mul_ite]

end TruthMines.ReciprocalIsotropy.Arrangement
