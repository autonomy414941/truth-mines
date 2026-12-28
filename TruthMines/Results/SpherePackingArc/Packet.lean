module

public import TruthMines.Results.SpherePackingArc.Control
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.LinearCombination

/-!
# Gaussian wave packets

Products of two packets reduce to the Fourier transform of one real
Gaussian, with the phase evaluated at the weighted center.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real
open scoped RealInnerProductSpace ComplexConjugate
namespace SpherePackingArc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gaussian centered at `p`, modulated at frequency `u`. -/
def packet (t : ℝ) (p u w : E) : ℂ :=
  Complex.exp ((↑(-π * t * ‖w - p‖ ^ 2) : ℂ) + 2 * π * Complex.I * ⟪u,w⟫)

private lemma squares (T r : ℝ) (x y w : E) :
    -π * (r * T) * ‖w - x‖ ^ 2 + -π * ((1-r) * T) * ‖w-y‖ ^ 2 =
    -π * (T*r*(1-r)) * ‖x-y‖ ^ 2 +
    -π * T * ‖w - (r • x + (1-r) • y)‖ ^ 2 := by
  simp only [norm_sub_sq_real, inner_add_right, real_inner_smul_right, norm_add_sq_real,
    real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma product (T r : ℝ) (x y u v w : E) :
    packet (r*T) x u w * conj (packet ((1-r)*T) y v w) =
    ↑(gauss (T*r*(1-r)) (x-y)) *
      packet T (r • x + (1-r) • y) (u-v) w := by
  unfold packet gauss
  rw [← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
    inner_sub_left, Complex.ofReal_sub]
  congr 1
  have he := congrArg Complex.ofReal (squares T r x y w)
  rw [Complex.ofReal_add, Complex.ofReal_add] at he
  linear_combination he

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {m : ℕ} {t : ℝ}

private lemma integral_centered (hd : Module.finrank ℝ E = 2*m) (ht : 0 < t) (u : E) :
    ∫ w : E, packet t 0 u w = ((t⁻¹ ^ m * gauss t⁻¹ u : ℝ) : ℂ) := by
  have hp : 0 < ((π : ℂ) * t).re := by
    rw [Complex.re_ofReal_mul, Complex.ofReal_re]
    exact mul_pos pi_pos ht
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add hp (2*π*Complex.I) u
  simp only [packet, sub_zero, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow,
    neg_mul]
  simp only [neg_mul] at h
  rw [h, hd]
  have hn : ((↑(2*m) : ℂ) / 2) = m := by push_cast; ring
  rw [hn, Complex.cpow_natCast]
  have hp' : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  congr 1
  · rw [Complex.ofReal_inv]
    congr 1
    field_simp
  · unfold gauss
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    rw [mul_pow, Complex.I_sq]
    field_simp
    ring

lemma integral_packet (hd : Module.finrank ℝ E = 2*m) (ht : 0 < t) (p u : E) :
    ∫ w : E, packet t p u w =
      Complex.exp (2 * π * Complex.I * ⟪u,p⟫) * ((t⁻¹ ^ m * gauss t⁻¹ u : ℝ) : ℂ) := by
  rw [← integral_add_right_eq_self (packet t p u) p, ← integral_centered hd ht u,
    ← integral_const_mul]
  congr 1
  ext1 w
  unfold packet
  rw [← Complex.exp_add, add_sub_cancel_right, sub_zero, inner_add_right, Complex.ofReal_add]
  congr 1
  ring

/-- Exact overlap including the phase. -/
lemma packet_pair (hd : Module.finrank ℝ E = 2*m)
    {T r s : ℝ} (hT : 0 < T) (ht : t = r*T) (hs : s = (1-r)*T) (x y u v : E) :
    ∫ w : E, packet t x u w * conj (packet s y v w) =
      ↑(gauss (T*r*(1-r)) (x-y)) *
      (Complex.exp (2 * π * Complex.I * ⟪u-v,r • x + (1-r) • y⟫) *
      ((T⁻¹ ^ m * gauss T⁻¹ (u-v) : ℝ) : ℂ)) := by
  simp_rw [ht, hs, product]
  rw [integral_const_mul, integral_packet hd hT]

lemma packet_pair_integrable (hd : Module.finrank ℝ E = 2*m)
    {s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y u v : E) :
    Integrable (fun w => packet t x u w * conj (packet s y v w)) := by
  have hT := add_pos ht hs
  have h1 : t = t/(t+s)*(t+s) := (div_mul_cancel₀ _ hT.ne').symm
  have h2 : s = (1-t/(t+s))*(t+s) := by rw [sub_mul, one_mul, ← h1]; ring
  by_contra hn
  have he := integral_undef hn
  rw [packet_pair hd hT h1 h2 x y u v] at he
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (gauss_pos _ _).ne')
    (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr
      (mul_pos (pow_pos (inv_pos.mpr hT) _) (gauss_pos _ _)).ne'))) he

/-- Taking absolute values gives two separate Gaussian factors. -/
lemma norm_packet_pair (hd : Module.finrank ℝ E = 2*m) (ht : 0 < t) (x y u v : E) :
    ‖∫ w : E, packet (t/2) x u w * conj (packet (t/2) y v w)‖ =
    t⁻¹ ^ m * gauss (t/4) (x-y) * gauss t⁻¹ (u-v) := by
  rw [packet_pair hd ht (r := 1/2) (by ring) (by ring) x y u v]
  rw [show t*(1/2)*(1-1/2) = t/4 by ring, norm_mul, norm_mul, Complex.norm_exp]
  have h (p : ℝ) : (2 * π * Complex.I * p).re = 0 := by simp [Complex.mul_re]
  rw [h, Real.exp_zero, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (gauss_pos _ _),
    abs_of_pos (mul_pos (pow_pos (inv_pos.mpr ht) _) (gauss_pos _ _))]
  ring

end SpherePackingArc
