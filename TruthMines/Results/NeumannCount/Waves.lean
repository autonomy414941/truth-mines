module

public import TruthMines.Results.NeumannCount.OverlapBound

/-!
# Smooth trial functions
-/

open MeasureTheory ComplexConjugate Matrix Finset
open scoped Real ContDiff
@[expose] public noncomputable section
namespace TruthMines.Results.NeumannCount

variable {d n : ℕ} {Ω : Set (Space d)}

theorem wave_smooth (p : Space d) : ContDiff ℝ ∞ (wave p) := by
  let L : Space d →L[ℝ] ℂ := Complex.ofRealCLM.comp ((-2 * π) • innerSL ℝ p)
  have he : wave p = fun x => Complex.exp (L x * Complex.I) := by
    funext x
    simp [L, wave, real_inner_comm p x]
  rw [he]
  exact (L.contDiff.mul contDiff_const).cexp

theorem wave_unit (p x : Space d) : ‖wave p x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem wave_pair (p q x : Space d) : conj (wave p x) * wave q x = wave (q-p) x := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add, inner_sub_right, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  congr 1
  push_cast
  ring

theorem energy_hermitian (hΩ : MeasurableSet Ω) (R : ℝ) (p : Fin n → Space d) :
    (Matrix.of fun i j => energy Ω R (p i) (p j)).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, Matrix.of_apply, energy, Complex.star_def, map_mul,
    Complex.conj_ofReal, overlap_eq hΩ, ← integral_conj]
  rw [real_inner_comm (p i) (p j)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [← wave_pair, ← wave_pair (p i) (p j), map_mul, starRingEnd_self_apply, mul_comm]

/-- Linear combination of finitely many plane waves. -/
def trial (p : Fin n → Space d) (b : Fin n → ℂ) (x : Space d) :=
  ∑ i, b i * wave (p i) x

theorem trial_smooth (p : Fin n → Space d) (b : Fin n → ℂ) :
    ContDiff ℝ ∞ (trial p b) := by
  have hw (i : Fin n) := wave_smooth (p i)
  unfold trial
  fun_prop

/-- Coefficients of a partial derivative. -/
def dcoeff (p : Fin n → Space d) (b : Fin n → ℂ) (j : Fin d) (i : Fin n) : ℂ :=
  b i * ↑(-2 * π * p i j) * Complex.I

private lemma wave_derivative (p x : Space d) (z : ℂ) (j : Fin d) :
    fderiv ℝ (fun y => z * wave p y) x (EuclideanSpace.single j 1) =
      z * ↑(-2 * π * p j) * Complex.I * wave p x := by
  let L : Space d →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((-2 * π) • innerSL ℝ p)
  have he : (fun y => z * wave p y) = fun y => z * Complex.exp (L y * Complex.I) := by
    funext y
    simp [L, wave, real_inner_comm p y]
  rw [he, (((L.hasFDerivAt.mul_const Complex.I).cexp).const_mul z).fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, L, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul, wave, real_inner_comm p x]
  ring

theorem trial_derivative (p : Fin n → Space d) (b : Fin n → ℂ) (x : Space d) (j : Fin d) :
    fderiv ℝ (trial p b) x (EuclideanSpace.single j 1) = trial p (dcoeff p b j) x := by
  have hw (i : Fin n) : DifferentiableAt ℝ (fun y => b i * wave (p i) y) x :=
    ((wave_smooth (p i)).differentiable (by simp) x).const_mul (b i)
  unfold trial
  rw [fderiv_fun_sum (fun i _ => hw i), _root_.sum_apply]
  exact sum_congr rfl fun i _ => wave_derivative (p i) x (b i) j

theorem trial_int (hv : volume Ω ≠ ⊤) (p : Fin n → Space d) (b : Fin n → ℂ) :
    IntegrableOn (fun x => ‖trial p b x‖^2) Ω := by
  refine (integrableOn_const (μ := volume) (C := (∑ i, ‖b i‖)^2) hv).mono'
    ((trial_smooth p b).continuous.norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  unfold trial
  simpa only [norm_mul, wave_unit, mul_one] using norm_sum_le univ (fun i => b i * wave (p i) x)

end TruthMines.Results.NeumannCount
