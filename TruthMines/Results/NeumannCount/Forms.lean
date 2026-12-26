module

public import TruthMines.Results.NeumannCount.Waves

/-!
# The mass and Dirichlet forms on trial states
-/

open MeasureTheory ComplexConjugate Matrix Finset
open scoped Real
@[expose] public noncomputable section
namespace TruthMines.Results.NeumannCount

variable {d n : ℕ} {Ω : Set (Space d)}

private lemma wave_int (hv : volume Ω ≠ ⊤) (p : Space d) :
    IntegrableOn (wave p) Ω := by
  refine (integrableOn_const (μ := volume) (C := (1:ℝ)) hv).mono'
    (wave_smooth p).continuous.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => (wave_unit p x).le

private lemma trial_sq (p : Fin n → Space d) (b : Fin n → ℂ) (x : Space d) :
    (↑(‖trial p b x‖^2) : ℂ) =
      ∑ i, ∑ j, conj (b i) * (wave (p j-p i) x * b j) := by
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  simp only [trial, map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← wave_pair]
  ring

private lemma mass_form (hΩ : MeasurableSet Ω) (hv : volume Ω ≠ ⊤)
    (p : Fin n → Space d) (b : Fin n → ℂ) :
    (↑(∫ x in Ω, ‖trial p b x‖^2) : ℂ) =
      ∑ i, ∑ j, conj (b i) * (overlap Ω (p j-p i) * b j) := by
  have hi (i j : Fin n) : IntegrableOn (fun x =>
      conj (b i) * (wave (p j-p i) x * b j)) Ω :=
    ((wave_int hv _).mul_const _).const_mul _
  rw [← integral_complex_ofReal]
  simp_rw [trial_sq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_mul_const, overlap_eq hΩ]

private lemma coeff_pair (p : Fin n → Space d) (b : Fin n → ℂ) (i j : Fin n) (a : ℂ) :
    (∑ l, conj (dcoeff p b l i) * (a * dcoeff p b l j)) =
      Complex.ofReal ((2*π)^2 * inner ℝ (p i) (p j)) * (conj (b i) * (a * b j)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.ofReal_mul,
    Complex.ofReal_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  simp only [dcoeff, Pi.star_apply, star_trivial, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf
  simp [Complex.I_sq]

private lemma transpose_three {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private lemma grad_form (hΩ : MeasurableSet Ω) (hv : volume Ω ≠ ⊤)
    (p : Fin n → Space d) (b : Fin n → ℂ) :
    (↑(∫ x in Ω, ∑ l : Fin d, ‖fderiv ℝ (trial p b) x (EuclideanSpace.single l 1)‖^2) : ℂ) =
      ∑ i, ∑ j, Complex.ofReal ((2*π)^2 * inner ℝ (p i) (p j)) *
        (conj (b i) * (overlap Ω (p j-p i) * b j)) := by
  simp_rw [trial_derivative]
  rw [integral_finsetSum _ (fun l _ => trial_int hv p (dcoeff p b l)), Complex.ofReal_sum]
  simp_rw [mass_form hΩ hv]
  rw [transpose_three]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => coeff_pair p b i j _

/-- Positivity of the finite matrix certifies the strict Neumann inequality with
the actual Euclidean gradient of a smooth function. -/
theorem rayleigh (hΩ : MeasurableSet Ω) (hv : volume Ω ≠ ⊤)
    (R : ℝ) (p : Fin n → Space d) (b : Fin n → ℂ)
    (hb : 0 < (star b ⬝ᵥ ((Matrix.of fun i j => energy Ω R (p i) (p j)) *ᵥ b)).re) :
    (∫ x in Ω, ∑ l : Fin d, ‖fderiv ℝ (trial p b) x (EuclideanSpace.single l 1)‖^2) <
      (2*π*R)^2 * ∫ x in Ω, ‖trial p b x‖^2 := by
  let A := Matrix.of fun i j => energy Ω R (p i) (p j)
  let G := ∫ x in Ω, ∑ l : Fin d, ‖fderiv ℝ (trial p b) x (EuclideanSpace.single l 1)‖^2
  let M := ∫ x in Ω, ‖trial p b x‖^2
  have he : Complex.ofReal ((2*π*R)^2 * M - G) = Complex.ofReal ((2*π)^2) * (star b ⬝ᵥ (A *ᵥ b)) := by
    unfold G M
    rw [Complex.ofReal_sub, Complex.ofReal_mul, mass_form hΩ hv, grad_form hΩ hv]
    simp only [A, Matrix.of_apply, mulVec, dotProduct, mul_sum, Pi.star_apply,
      Complex.star_def, energy, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have h := congrArg Complex.re he
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  change G < (2*π*R)^2 * M
  rw [← sub_pos, h]
  exact mul_pos (by positivity) hb

end TruthMines.Results.NeumannCount
