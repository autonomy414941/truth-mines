import TruthMines.NeumannSlicing.Riccati

/-!
# Capped operators

For a symmetric `P` and `w, h > 0` the operator `P - (4 w² h)⁻¹ P²` is at most `w² h`,
because `4 w² h ⟨v, P v⟩ ≤ ‖P v‖² + (2 w² h)² ‖v‖²`. Lowering a potential in this way and
rescaling the path by `w` makes the index bound available with a slower phase. This is
useful when most of the trace of `P` comes from small eigenvalues.
-/

open Finset ComplexConjugate Module
open scoped Real InnerProductSpace

noncomputable section
namespace TruthMines.NeumannSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The capped operator, normalised for a path with step `w h`. -/
def capOp (w h : ℝ) (P : E →ₗ[ℂ] E) : E →ₗ[ℂ] E :=
  ((w⁻¹ : ℝ) : ℂ) • P - (((4 * w^3 * h)⁻¹ : ℝ) : ℂ) • (P ∘ₗ P)

variable {w h : ℝ} {P : E →ₗ[ℂ] E}

theorem capOp_symm (hP : P.IsSymmetric) : (capOp w h P).IsSymmetric := by
  intro x y
  simp only [capOp, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [hP x y, hP (P x) y, hP x (P y)]

theorem capOp_form (hP : P.IsSymmetric) (v : E) :
    (⟪v, capOp w h P v⟫_ℂ).re = w⁻¹ * (⟪v, P v⟫_ℂ).re - (4 * w^3 * h)⁻¹ * ‖P v‖^2 := by
  simp only [capOp, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul]
  rw [← hP v (P v), ← inner_self_eq_norm_sq (𝕜 := ℂ) (P v)]
  rfl

theorem capOp_upper (hw : 0 < w) (hh : 0 < h) (hP : P.IsSymmetric) (v : E) :
    (⟪v, capOp w h P v⟫_ℂ).re ≤ w * h * ‖v‖^2 := by
  rw [capOp_form hP]
  have h1 : (⟪v, P v⟫_ℂ).re ≤ ‖v‖ * ‖P v‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hw).le
  have h3 : 0 ≤ (4 * w^3 * h)⁻¹ * (‖P v‖ - 2 * w^2 * h * ‖v‖)^2 := by positivity
  have h4 : (4 * w^3 * h)⁻¹ * (‖P v‖ - 2 * w^2 * h * ‖v‖)^2 =
      (4 * w^3 * h)⁻¹ * ‖P v‖^2 - w⁻¹ * (‖v‖ * ‖P v‖) + w * h * ‖v‖^2 := by
    field_simp
    ring
  linarith

theorem capOp_norm (hw : 0 < w) (hh : 0 < h) (hP : ∀ v, ‖P v‖ ≤ 2 * h * ‖v‖) (v : E) :
    ‖capOp w h P v‖ ≤ (2 * (w^2)⁻¹ + (w^4)⁻¹) * (w * h) * ‖v‖ := by
  have h1 : ‖P (P v)‖ ≤ 2 * h * (2 * h * ‖v‖) :=
    (hP _).trans (mul_le_mul_of_nonneg_left (hP v) (by positivity))
  have h2 : ‖capOp w h P v‖ ≤ w⁻¹ * ‖P v‖ + (4 * w^3 * h)⁻¹ * ‖P (P v)‖ := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [LinearMap.smul_apply, LinearMap.smul_apply, norm_smul, norm_smul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hw).le,
      Real.norm_of_nonneg (by positivity)]
    rfl
  refine h2.trans ?_
  calc _ ≤ w⁻¹ * (2 * h * ‖v‖) + (4 * w^3 * h)⁻¹ * (2 * h * (2 * h * ‖v‖)) := by
        have := hP v
        gcongr
    _ = _ := by
        field_simp
        ring

theorem capOp_trace (w h : ℝ) (P : E →ₗ[ℂ] E) :
    reTrace (capOp w h P) = w⁻¹ * reTrace P - (4 * w^3 * h)⁻¹ * reTrace (P ∘ₗ P) := by
  simp only [capOp, reTrace, map_sub, map_smul, smul_eq_mul, Complex.sub_re,
    Complex.re_ofReal_mul]

theorem capOp_energy (hw : 0 < w) (hh : 0 < h) {P : ℕ → E →ₗ[ℂ] E}
    (hP : ∀ j, (P j).IsSymmetric) (m : ℕ) (a : ℕ → E) :
    pathEnergy h P m a ≤ w * pathEnergy (w * h) (fun j => capOp w h (P j)) m a := by
  rw [pathEnergy, pathEnergy, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [capOp_form (hP j)]
  have h1 : 0 ≤ (4 * w^2 * h)⁻¹ * ‖P j (a j)‖^2 := by positivity
  have h2 : w * ((w * h)⁻¹ * ‖a (j+1) - a j‖^2 - (w⁻¹ * (⟪a j, P j (a j)⟫_ℂ).re -
      (4 * w^3 * h)⁻¹ * ‖P j (a j)‖^2)) = h⁻¹ * ‖a (j+1) - a j‖^2 -
      (⟪a j, P j (a j)⟫_ℂ).re + (4 * w^2 * h)⁻¹ * ‖P j (a j)‖^2 := by
    field_simp
    ring
  linarith

end TruthMines.NeumannSlicing
