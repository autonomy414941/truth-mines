import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three finite estimates for the straight grid

The forward differences on separate path factors commute with the
other adjoint differences. One may work in a common space by padding
the last edge slots by zero. This gives the Hodge identity with the
longitudinal endpoint contribution. We also prove the finite incidence
estimate for a family of path slides and the comparison for the positive
split of a face. The lattice geometry and analytic estimates are in the
companion paper.
-/

set_option autoImplicit false
open scoped InnerProductSpace
noncomputable section
namespace WireEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cancellation of the mixed terms without a periodic-boundary assumption.
The diagonal terms are the two copies of the longitudinal adjoint norm. -/
theorem product_hodge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D A : ι → E → E)
    (hadj : ∀ i x y, ⟪D i x, y⟫_ℝ = ⟪x, A i y⟫_ℝ)
    (hcomm : ∀ i j, i ≠ j → ∀ x, A i (D j x) = D j (A i x))
    (B : ι → E) :
    (∑ i, ∑ j, ‖D i (B j) - D j (B i)‖ ^ 2) +
        2 * ‖∑ i, A i (B i)‖ ^ 2 =
    ∑ i, ∑ j, if i = j then 2 * ‖A i (B i)‖ ^ 2
                       else ‖D i (B j)‖ ^ 2 + ‖D j (B i)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp
  · have ht : ⟪D i (B j), D j (B i)⟫_ℝ = ⟪A i (B i), A j (B j)⟫_ℝ := by
      rw [hadj, hcomm i j hij, real_inner_comm (D j (A i (B i))), hadj]
    rw [ite_eq_right hij, norm_sub_sq_real, ht]
    ring

/-- Squared norm of a weighted circulation with vector-valued face data. -/
theorem circle_price {κ : Type*} (s : Finset κ) (w : κ → ℝ) (b : κ → E) :
    ‖∑ j ∈ s, w j • b j‖ ^ 2 ≤
      (∑ j ∈ s, w j ^ 2) * ∑ j ∈ s, ‖b j‖ ^ 2 := by
  have h := norm_sum_le s (fun j => w j • b j)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  simpa only [norm_smul, Real.norm_eq_abs, sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq s (fun j => |w j|) (fun j => ‖b j‖)

/-- The row cost of the path slides multiplies the largest multiplicity
with which a face appears. The two counts in four dimensions are
at most 3r and r cubed for the interior links. -/
theorem incidence_bound {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (s : ι → Finset κ) (w : ι → κ → ℝ) (b : κ → E) (L M : ℝ)
    (hL : 0 ≤ L) (hr : ∀ i, ∑ j ∈ s i, w i j ^ 2 ≤ L)
    (hc : ∀ j, (↑(Finset.univ.filter fun i => j ∈ s i).card : ℝ) ≤ M) :
    (∑ i, ‖∑ j ∈ s i, w i j • b j‖ ^ 2) ≤ L*M * ∑ j, ‖b j‖ ^ 2 := by
  calc
    _ ≤ ∑ i, L * ∑ j ∈ s i, ‖b j‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => (circle_price (s i) (w i) b).trans ?_
      exact mul_le_mul_of_nonneg_right (hr i)
        (Finset.sum_nonneg fun j _ => sq_nonneg _)
    _ = L * ∑ j, ∑ i, if j ∈ s i then ‖b j‖ ^ 2 else 0 := by
      rw [← Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset κ))]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      simp
    _ ≤ L*M * ∑ j, ‖b j‖ ^ 2 := by
      rw [mul_assoc, Finset.mul_sum _ _ M]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hL
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)

/-- If the cutoff is one on the small-field set there is no change there.
At all other points the extended potential costs at least the original. -/
theorem face_majorization (a r : E) (χ c l : ℝ)
    (hχ : χ ≤ 1) (hc : ‖r‖ ≤ c) (hl : ‖a‖ ≤ l) :
    ‖a+r‖ ^ 2 / 2 ≤ ‖a‖ ^ 2 / 2 + χ * ⟪a,r⟫_ℝ +
                  (1-χ) * c*l + ‖r‖ ^ 2 / 2 := by
  have hh : ⟪a,r⟫_ℝ ≤ l*c :=
    (real_inner_le_norm a r).trans (mul_le_mul hl hc (norm_nonneg _)
      ((norm_nonneg _).trans hl))
  have he := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hχ)
  rw [norm_add_sq_real]
  linarith

/-- With a remainder at most ζ and actual chord at most ζ, the affine
chord lies in the region where the cutoff is one. -/
theorem face_agreement (a r : E) (χ : E → ℝ) (ζ c l : ℝ)
    (hr : ‖r‖ ≤ ζ) (hs : ‖a+r‖ ≤ ζ) (hχ : ∀ x, ‖x‖ ≤ 2*ζ → χ x = 1) :
    ‖a+r‖ ^ 2 / 2 = ‖a‖ ^ 2 / 2 + χ a * ⟪a,r⟫_ℝ +
                  (1-χ a) * c*l + ‖r‖ ^ 2 / 2 := by
  have h : ‖a‖ ≤ 2*ζ := by
    calc
      _ = ‖a+r-r‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖a+r‖ + ‖r‖ := norm_sub_le _ _
      _ ≤ 2*ζ := by linarith
  rw [hχ a h, norm_add_sq_real]
  ring

end WireEnergy
