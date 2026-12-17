import TruthMines.PlanarPhoton.Negative

/-!
# The planar Euclidean photon-number inequality

We follow Ruijsenaars and Stodolsky, *On the Euclidean Version of the Photon
Number Integral*, J. Math. Phys. 49 (2008), 023502, arXiv:0710.4276, equations
(2)–(5) and the conjecture following (29). The plane is ℂ with its real
Euclidean inner product. We use one full unit period for both parameters.
-/
noncomputable section

namespace TruthMines.PlanarPhoton

open Set Filter MeasureTheory
open scoped Topology Real
open scoped InnerProductSpace

open Complex

/-- Component of a tangent `v` transverse to the chord `d`. -/
def transverse (v d : ℂ) : ℂ := v - (⟪v,d⟫_ℝ / ‖d‖^2) • d

/-- The diagonal has measure zero. As usual in Lean the quotient there is zero. -/
def integrand (z : ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  let d := z p.1 - z p.2
  ⟪transverse (deriv z p.1) d, transverse (deriv z p.2) d⟫_ℝ / ‖d‖^2

/-- The Euclidean photon-number integral over (0,1] × (0,1]. -/
def photonNumber (z : ℝ → ℂ) : ℝ := -2 * ∫ p, integrand z p ∂square

theorem real_ratio (v d : ℂ) : (v/d).re = ⟪v,d⟫_ℝ / ‖d‖^2 := by
  rw [Complex.inner, div_re, Complex.sq_norm, mul_re, conj_re, conj_im]
  ring

private theorem perp (v d : ℂ) (hd : d ≠ 0) :
    transverse v d = (v/d).im • (I*d) := by
  rw [transverse, ← real_ratio, Complex.real_smul, Complex.real_smul, sub_eq_iff_eq_add,
    ← mul_assoc, ← add_mul, add_comm, re_add_im, div_mul_cancel₀ _ hd]

theorem angular_formula (z : ℝ → ℂ) (p : ℝ × ℝ) :
    integrand z p = -(angle z p.1 p.2 * angle z p.2 p.1) := by
  dsimp only [integrand,angle]
  by_cases hd : z p.1 - z p.2 = 0
  · have e := sub_eq_zero.mp hd
    simp [e]
  rw [perp _ _ hd, perp _ _ hd, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, Complex.norm_mul, norm_I, one_mul,
    show z p.2 - z p.1 = -(z p.1 - z p.2) by abel, div_neg, neg_im]
  have := norm_ne_zero_iff.mpr hd
  field_simp

theorem integrable_photon {z : ℝ → ℂ} (h : Curve z) : Integrable (integrand z) square := by
  simp_rw [show integrand z = fun p => -(angle z p.1 p.2 * angle z p.2 p.1) from
    funext (angular_formula z)]
  exact (h.angle_mem.integrable_mul (Sq.transpose (k := angle z) h.angle_mem)).neg

theorem photon_trace (z : ℝ → ℂ) :
    photonNumber z = 2 * ∫ p, angle z p.1 p.2 * angle z p.2 p.1 ∂square := by
  simp only [photonNumber,angular_formula,integral_neg,neg_mul_neg]

theorem photon_iterated {z : ℝ → ℂ} (h : Curve z) :
    photonNumber z = 2 * (∫ x, ∫ y, angle z x y * angle z y x ∂unit ∂unit) := by
  have hi : Integrable (fun p => angle z p.1 p.2 * angle z p.2 p.1) square :=
    (integrable_photon h).neg.congr (Eventually.of_forall fun p => by
      simp only [Pi.neg_apply, angular_formula, neg_neg])
  rw [photon_trace z, integral_prod _ hi]

/-- Every simple regular C² closed plane curve has Euclidean photon number
at least that of a circle. -/
theorem planar_photon_lower_bound {z : ℝ → ℂ} (h : Curve z) :
    2 * π^2 ≤ photonNumber z := by
  rw [photon_iterated h]
  exact mul_le_mul_of_nonneg_left (h.trace_bound h.negative).1 (by norm_num)

end TruthMines.PlanarPhoton
