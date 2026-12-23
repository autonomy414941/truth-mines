module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.DiagonalCone.Approximation
public import TruthMines.YangMills4DPlaquetteCorrelationLength.DiagonalCone.Cayley

/-!
# Separating forbidden lattice momenta by analytic polynomials
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.DiagonalCone

open Polynomial
open scoped Real

/-- A bound involving simultaneous control of a polynomial on the real
spectral interval of a positive contraction and on the unit disk. -/
def PolynomialTest (z : ℂ) (q : ℝ := 1) : Prop :=
  ∀ (P : ℂ[X]) (a b : ℝ), 0 < a → 0 < b →
    (∀ x : ℝ, x ∈ Set.Icc 0 q → ‖P.eval (x : ℂ)‖ ≤ a) →
    (∀ w : ℂ, ‖w‖ ≤ 1 → ‖P.eval w‖ ≤ b) → ‖P.eval z‖ ^ 2 ≤ a * b

theorem disk_root {w : ℂ} (hw : ‖w‖ ≤ 1) : ∃ v : ℂ, v^2 = w ∧ ‖v‖ ≤ 1 := by
  obtain ⟨v, hv⟩ : ∃ v : ℂ, v^2 = w :=
    ⟨_, Complex.cpow_nat_inv_pow w (n := 2) (by decide)⟩
  refine ⟨v, hv, ?_⟩
  rw [← hv, norm_pow] at hw
  nlinarith

private theorem small_mul {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {v : ℂ} (hv : ‖v‖ ≤ 1) : ‖(r : ℂ) * v‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  exact (mul_le_of_le_one_right hr.le hv).trans_lt hr'

private theorem radial_estimate {v : ℂ} (hv : ‖v‖ ≤ 1) (hh : PolynomialTest (v^2))
    {r t : ℝ} (hr : 0 < r) (hr' : r < 1) (ht : 0 ≤ t) :
    Real.exp (t * (2 * |(cayley (r * v)).arg| - π / 2)) ≤ 26 := by
  obtain ⟨P, hP⟩ := exists_even_approx (wave_holomorphic t) (wave_even t) hr hr' one_pos
  have he (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖P.eval (z^2)‖ ≤ ‖wave t (r * z)‖ + 1 := by
    have h := norm_sub_norm_le (P.eval (z^2)) (wave t (r * z))
    rw [norm_sub_rev] at h
    linarith [hP z hz]
  have hI (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : ‖P.eval (x : ℂ)‖ ≤ 3 := by
    let y : ℂ := (Real.sqrt x : ℂ)
    have hy : y^2 = x := by rw [← Complex.ofReal_pow, Real.sq_sqrt hx.1]
    have hyn : ‖y‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr hx.2
    have ha : (cayley (r * y)).arg = 0 :=
      Complex.arg_eq_zero_iff.mpr ⟨(cayley_pos (small_mul hr hr' hyn)).le, by
        simp [cayley_im, y]⟩
    have h := wave_le ht (r * y)
    rw [ha, abs_zero, mul_zero, Real.exp_zero] at h
    rw [← hy]
    linarith [he y hyn]
  have hD (w : ℂ) (hw : ‖w‖ ≤ 1) :
      ‖P.eval w‖ ≤ 2 * Real.exp (t * (π / 2)) + 1 := by
    obtain ⟨y, rfl, hy⟩ := disk_root hw
    refine (he y hy).trans (add_le_add ((wave_le ht _).trans ?_) le_rfl)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi_div_two_iff.mpr
        (cayley_pos (small_mul hr hr' hy)).le) ht)) (by norm_num)
  have h := hh P 3 _ (by norm_num) (by positivity) hI hD
  have hlow := wave_ge ht (r * v)
  have hclose := (norm_sub_norm_le (wave t (r * v)) (P.eval (v^2))).trans (hP v hv)
  rw [mul_sub, show t * (2 * |(cayley (r * v)).arg|) =
      2 * (t * |(cayley (r * v)).arg|) by ring, Real.exp_sub, two_mul, Real.exp_add]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have hp : 1 ≤ Real.exp (t * (π / 2)) := Real.one_le_exp (by positivity)
  have hu : Real.exp (t * |(cayley (r * v)).arg|) ≤ ‖P.eval (v^2)‖ + 2 := by linarith
  nlinarith [pow_le_pow_left₀ (Real.exp_pos _).le hu 2, sq_nonneg (‖P.eval (v^2)‖ - 2)]

private theorem radial_sector {v : ℂ} (hv : ‖v‖ ≤ 1) (hh : PolynomialTest (v^2))
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) : |(cayley (r * v)).arg| ≤ π / 4 := by
  by_contra! h
  let d := 2 * |(cayley (r * v)).arg| - π / 2
  have hd : 0 < d := by unfold d; linarith
  have he : Real.exp (26 / d * d) ≤ 26 :=
    radial_estimate hv hh hr hr' (by positivity : 0 ≤ 26 / d)
  rw [div_mul_cancel₀ _ hd.ne'] at he
  linarith [Real.add_one_le_exp 26]

/-- The full, unrounded lattice inequality, also at the boundary of the unit disk.
For z = exp(−E + ik) this is sinh(E/2) ≥ |sin(k/2)|. -/
theorem PolynomialTest.cone {z : ℂ} (hz : ‖z‖ ≤ 1) (h : PolynomialTest z) :
    2 * (‖z‖ - z.re) ≤ (1 - ‖z‖)^2 := by
  obtain ⟨v, rfl, hv⟩ := disk_root hz
  let f (r : ℝ) : ℂ := ((r : ℂ) * v)^2
  have h1 : (1 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
  have hc : Continuous f := by unfold f; fun_prop
  have hs : IsClosed {r : ℝ | 2 * (‖f r‖ - (f r).re) ≤ (1 - ‖f r‖)^2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have sub : Set.Ioo (0 : ℝ) 1 ⊆ {r : ℝ | 2 * (‖f r‖ - (f r).re) ≤ (1 - ‖f r‖)^2} :=
    fun r hr => cone_of_arg_cayley (small_mul hr.1 hr.2 hv) (radial_sector hv h hr.1 hr.2)
  have ha : 2 * (‖f 1‖ - (f 1).re) ≤ (1 - ‖f 1‖)^2 := closure_minimal sub hs h1
  simpa [f] using ha

end TruthMines.YangMills4DPlaquetteCorrelationLength.DiagonalCone
