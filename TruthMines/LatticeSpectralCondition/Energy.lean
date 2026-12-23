module

public import TruthMines.LatticeSpectralCondition.Slit

/-!
# Global lattice dispersion from the slit inequality
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition

/-- The squared lattice energy, 4 sinh²(E/2) for r = exp(-E).
We use it only at positive transfer parameters. -/
def latticeEnergySq (r : ℝ) : ℝ := (1-r)^2 / r

theorem energy_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ latticeEnergySq r :=
  div_nonneg (sq_nonneg _) hr.le

theorem energy_antitone {r q : ℝ} (hr : 0 < r) (h : r ≤ q) (hq : q ≤ 1) :
    latticeEnergySq q ≤ latticeEnergySq r :=
  div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (sub_nonneg.mpr hq) (sub_le_sub_left h _) _) hr h

theorem energy_double {r : ℝ} (hr : 0 < r) :
    latticeEnergySq (r^2) = latticeEnergySq r * (4 + latticeEnergySq r) := by
  unfold latticeEnergySq
  field_simp
  ring

/-- Exact comparison with the residual spectral endpoint t². -/
theorem PolynomialTest.residual {r t v : ℝ} {z : ℂ}
    (h : PolynomialTest z (t^2)) (ht : 0 < t) (ht' : t ≤ 1)
    (hr : 0 < r) (hz : ‖z‖ = r) (he : z.re = r * (1 - 2*v)) :
    4*v + 2*latticeEnergySq t ≤ latticeEnergySq r := by
  have hc := h.slit ht ht'
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_one, one_mul,
    Complex.conj_re, Complex.normSq_eq_norm_sq, hz, he] at hc
  unfold latticeEnergySq
  field_simp
  linarith

/-- Two residual estimates, in opposite directions on the same fiber.
A is the price of the diagonal energy, X the ordinary residual energy. -/
theorem two_planes {D X A v : ℝ} (ha : 0 ≤ A)
    (hf : v + 2*A ≤ D) (hr : 2*X ≤ A*(4+A)) :
    X ≤ (D-v)*(1+(D-v)/8) := by
  nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 2*A) (by linarith : 2*A ≤ D-v) 2]

end TruthMines.LatticeSpectralCondition
