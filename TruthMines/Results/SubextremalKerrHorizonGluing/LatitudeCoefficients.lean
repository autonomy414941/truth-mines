module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeFactors

/-!
# The four coefficient identities for the Kerr first moment
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Latitude
open Filter Set Topology
open scoped ContDiff RealInnerProductSpace


def halfGap (b : ℝ) := (1-b^2)/2

def y (b m : ℝ) : A := C m * invR - C (rate b m (halfGap b)) + twist b
def x (b m : ℝ) : A := drift - y b m
def curvature (b : ℝ) : A := C (h b) * T (-b) * invR * (invT b * invT b)
def residue (b m : ℝ) : A :=
  C (-6 * frequency b m (halfGap b) / h b) * T (-b) * invR

lemma spin_neg (b : ℝ) : spin (-b) = -spin b := by simp [spin]

lemma freq_eq (b m : ℝ) :
    frequency b m (halfGap b) = (1 + spin b ^ 2)/2 + spin b * m := by
  have he : frequency b m (halfGap b) = (halfGap b : ℂ) + Complex.I * (b*m : ℝ) := by
    simp [frequency, Complex.ext_iff]
  rw [he]
  simp [halfGap, spin, mul_pow, Complex.I_sq]
  ring

lemma rate_eq (b m δ : ℝ) :
    rate b m δ = -spin b * frequency b m δ / h b := by
  rw [eq_div_iff (h_ne b), h_eq]
  have h0 : 1+b^2 ≠ 0 := by positivity
  apply Complex.ext <;> simp [frequency, rate, spin, pow_two] <;> field_simp

lemma rate_neg (b m δ : ℝ) : rate (-b) (-m) δ = -rate b m δ := by
  apply Complex.ext <;> simp [rate] <;> ring

lemma freq_neg (b m δ : ℝ) : frequency (-b) (-m) δ = frequency b m δ := by
  simp [frequency]

lemma halfGap_neg (b : ℝ) : halfGap (-b) = halfGap b := by simp [halfGap]

lemma diff_xy (b m : ℝ) :
    x (-b) (-m) + twist b - y b m = drift - twist (-b) := by
  simp only [x, y, halfGap_neg, rate_neg, Complex.ofReal_neg, map_neg]
  ring

lemma D_curvature (b : ℝ) :
    D (curvature b) + (drift - twist (-b) + 2 * twist b) * curvature b = 0 := by
  unfold curvature
  simp only [D_mul, D_C, D_T', D_invR, D_invT]
  ring

lemma D_residue (b m : ℝ) :
    D (residue b m) + (drift - twist (-b)) * residue b m = 0 := by
  unfold residue
  simp only [D_mul, D_C, D_T', D_invR]
  ring

lemma D_y (b m : ℝ) :
    D (y b m) = -C m * drift * invR - twist b * twist b := by
  simp only [y, D_add, D_sub, D_mul, D_C, D_invR, D_twist]
  ring

end TruthMines.SubextremalKerrHorizonGluing.Latitude
