module

public import TruthMines.Results.SpherePackingArc.Gram
import Mathlib.Tactic.LinearCombination

/-!
# Mixed overlap of the two packet families

At the matched widths the mixed integral is a positive multiple of
the sum of squared absolute values of the columns of the chirp sum.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real
open scoped RealInnerProductSpace ComplexConjugate
namespace SpherePackingArc

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def chirp (a b : ℝ) (p : E) : ℂ :=
  Complex.exp (-(π : ℂ) * (a + b * Complex.I) * (‖p‖ : ℂ) ^ 2)

private lemma polarization (a b : ℝ) (p q : E) :
    (↑(gauss (a/2) (p-q)) : ℂ) * ↑(gauss (2*a) ((1/2 : ℝ) • (p+q))) *
      Complex.exp (2 * π * Complex.I * ⟪(1/2 : ℝ) • (p+q), b • (p-q)⟫) =
    conj (chirp a b p) * chirp a b q := by
  unfold gauss chirp
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_conj,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_add_sq_real,
    norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_sub_right, real_inner_comm q p, real_inner_self_eq_norm_sq,
    map_add, map_mul, map_neg, map_pow, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

omit [InnerProductSpace ℝ E] in
private lemma matched_gauss {a b l T : ℝ} (h : l/2 + T*b*(1-b) = a/2) (v : E) :
    gauss (l/2) v * gauss (T*b*(1-b)) v = gauss (a/2) v := by
  unfold gauss
  rw [← Real.exp_add, ← h]
  congr 1
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {m : ℕ} {a b D l : ℝ}

omit [Fintype ι] in
private lemma cross_one (hd : Module.finrank ℝ E = 2*m)
    (ha : 0 < a) (hD : D/2 = b*(2*a)⁻¹) (hl : l/2 = (1-b)*(2*a)⁻¹)
    (h : l/2 + (2*a)⁻¹*b*(1-b) = a/2)
    (X : ι → E) (i k j : ι) :
    (↑(coeff X l (i,k) * 1) : ℂ) *
      (∫ w, packet (D/2) (diff X (i,k)) (mid X (i,k)) w *
        conj (packet (l/2) 0 (X j) w)) =
    (↑((2*a)^m) : ℂ) * (conj (chirp a b (X i - X j)) * chirp a b (X k - X j)) := by
  rw [packet_pair hd (by positivity : 0 < (2*a)⁻¹) hD hl, mul_one, sub_zero,
    smul_zero, add_zero, inv_inv]
  have hv : diff X (i,k) = (X i - X j) - (X k - X j) := (sub_sub_sub_cancel_right _ _ _).symm
  have hu : mid X (i,k) - X j = (1/2 : ℝ) • ((X i - X j) + (X k - X j)) := by
    simp only [mid]
    module
  rw [← polarization, coeff, hv, hu, ← matched_gauss h]
  push_cast
  ring

private lemma cross_total (hd : Module.finrank ℝ E = 2*m)
    (ha : 0 < a) (hD0 : 0 < D) (hl0 : 0 < l)
    (hD : D/2 = b*(2*a)⁻¹) (hl : l/2 = (1-b)*(2*a)⁻¹)
    (h : l/2 + (2*a)⁻¹*b*(1-b) = a/2) (X : ι → E) :
    (∫ w, wave D (diff X) (mid X) (coeff X l) w *
      conj (wave l (fun _ => 0) X (fun _ => 1) w)) =
    (↑((2*a)^m * ∑ j, ‖∑ i, chirp a b (X i - X j)‖^2 : ℝ) : ℂ) := by
  rw [wave_pair hd hD0 hl0, Finset.sum_comm, Complex.ofReal_mul, Complex.ofReal_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    mul_comm (∑ i, chirp a b (X i - X j)), map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => cross_one hd ha hD hl h X i k j

/-- Cauchy–Schwarz in the second center, followed by the exact mixed overlap. -/
lemma theta_sq_le (hd : Module.finrank ℝ E = 2*m)
    (ha : 0 < a) (hD0 : 0 < D) (hl0 : 0 < l)
    (hD : D/2 = b*(2*a)⁻¹) (hl : l/2 = (1-b)*(2*a)⁻¹)
    (h : l/2 + (2*a)⁻¹*b*(1-b) = a/2) (X : ι → E) :
    (2*a)^m * ‖theta X (a + b * Complex.I)‖^2 ≤
      Fintype.card ι * ‖∫ w, wave D (diff X) (mid X) (coeff X l) w *
        conj (wave l (fun _ => 0) X (fun _ => 1) w)‖ := by
  let f j := ∑ i, chirp a b (X i - X j)
  have hs : theta X (a + b * Complex.I) = ∑ j, f j := Finset.sum_comm
  have hp : 0 ≤ (2*a)^m * ∑ j, ‖f j‖^2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [cross_total hd ha hD0 hl0 hD hl h, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hp, hs, mul_left_comm (Fintype.card ι : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sum_sq_le_card fun j => ‖f j‖)

end SpherePackingArc
