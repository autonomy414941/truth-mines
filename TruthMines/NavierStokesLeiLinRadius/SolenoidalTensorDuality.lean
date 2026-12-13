module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import TruthMines.NavierStokesLeiLinRadius.SolenoidalCertificateSoundness

/-!
# 3D Solenoidal Polarization-Direction Tensor Duality and Improved `11 / 32` Lei–Lin Bilinear Bound

Establishes the pointwise 3D complex solenoidal inequality and the improved `11 / 32` integrated
bilinear estimate in the critical Lei–Lin space `𝒳⁻¹` for the physical 3D incompressible
Navier–Stokes convective nonlinearity `𝒩(u) = -ℙ div(u ⊗ u)` on both the periodic torus
`𝕋³ = (ℝ / 2πℤ)³` and whole space `ℝ³`:

1. **Negative Answer to the `2 / (3 √3)` Integrated-Ratio Question**
   (`eleven_div_32_lt_zhang_liu_constant`):
   `11 / 32 = 0.34375 < 2 / (3 √3) ≈ 0.38490018`, answering negatively Zhang & Liu's open question
   (`arXiv:2612.05338v1`, §2 Remark & §3 Conclusion) of whether the integrated bilinear ratio can
   approach `C_* = 2 / (3 √3)` (while leaving the exact optimal integrated constant
   `C_opt ≤ 11 / 32` open).
2. **Pointwise 3D Solenoidal Tensor Duality** (`pointwise_solenoidal_duality_bound_11_32`):
   For all nonzero wavevectors `p, q ∈ ℝ³ \ {0}` and all divergence-free complex Fourier
   amplitudes `a, b ∈ ℂ³` (`p · a = 0`, `q · b = 0`),
   `H(p, q; a, b) + ‖a‖₂ ‖b‖₂ tr(M(p, a) M(q, b)) ≤ (11 / 32) W(p, q) ‖a‖₂ ‖b‖₂`,
   where `M(p, a) = (9 / 70)(p̂ ⊗ p̂ - I₃ / 3) - (29 / 100)(Re(â ⊗ â*) - I₃ / 3)` is a traceless
   symmetric linear combination of rank-1 outer-product projections.
3. **Improved Integrated `11 / 32` Bilinear Bounds on `𝕋³` and `ℝ³`**
   (`torus_finset_navierStokes_leiLin_bilinear_bound_11_32`,
    `torus_tsum_navierStokes_leiLin_bilinear_bound_11_32`,
    `r3_navierStokes_leiLin_bilinear_bound_11_32`):
   For every divergence-free, Hermitian reality-symmetric velocity field (`u(-k) = conj(u(k))`),
   `𝒩(u) ∈ 𝒳⁻¹` (summable on `𝕋³` and Bochner-integrable on `ℝ³`) and
   `‖ℙ div(u ⊗ u)‖_{𝒳⁻¹} + ‖∫ M(ξ, u(ξ)) ‖u(ξ)‖₂‖_F² ≤ (11 / 32) ‖u‖_{𝒳⁻¹} ‖u‖_{𝒳¹}`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory

namespace TruthMines.NavierStokesLeiLinRadius

/-! ## Physical 3D Vectors, Leray Projection, and Solenoidal Dual Tensor -/

/-- Three-dimensional real frequency / wavevector `ξ ∈ ℝ³`. -/
abbrev Vec3R : Type := Fin 3 → ℝ

/-- Three-dimensional complex velocity Fourier amplitude `a ∈ ℂ³`. -/
abbrev Vec3C : Type := Fin 3 → ℂ

/-- Three-dimensional integer lattice wavevector `k ∈ ℤ³` on `𝕋³ = (ℝ / 2πℤ)³`. -/
abbrev Wavevector : Type := Fin 3 → ℤ

/-- Embedding of an integer lattice wavevector `k ∈ ℤ³` into `ℝ³`. -/
def intToRealVec (k : Wavevector) : Vec3R := fun i => (k i : ℝ)

/-- Euclidean inner product on `ℝ³`. -/
def vecDot (u v : Vec3R) : ℝ := ∑ i : Fin 3, u i * v i

/-- Squared Euclidean norm `|ξ|²` on `ℝ³`. -/
def vecNormSq (ξ : Vec3R) : ℝ := vecDot ξ ξ

/-- Euclidean norm `|ξ|` on `ℝ³`. -/
noncomputable def vecNorm (ξ : Vec3R) : ℝ := Real.sqrt (vecNormSq ξ)

/-- Squared Hermitian Euclidean norm `‖a‖₂² = ∑_{i=0}^2 |a_i|²` on `ℂ³`. -/
def cVecNormSq (a : Vec3C) : ℝ := ∑ i : Fin 3, Complex.normSq (a i)

/-- Hermitian Euclidean norm `‖a‖₂` on `ℂ³`. -/
noncomputable def cVecNorm (a : Vec3C) : ℝ := Real.sqrt (cVecNormSq a)

/-- Bilinear pairing `ξ · a = ∑_{i=0}^2 ξ_i a_i ∈ ℂ` for `ξ ∈ ℝ³` and `a ∈ ℂ³`
(the Fourier divergence symbol). -/
def realComplexDot (ξ : Vec3R) (a : Vec3C) : ℂ := ∑ i : Fin 3, (ξ i : ℂ) * a i

/-- Componentwise complex conjugation `ā ∈ ℂ³`. -/
def conjVec (a : Vec3C) : Vec3C := fun i => starRingEnd ℂ (a i)

/-- Hermitian inner product `⟨a, b⟩ = ∑_{i=0}^2 a_i b̄_i` on `ℂ³`. -/
def cHermDot (a b : Vec3C) : ℂ := ∑ i : Fin 3, a i * starRingEnd ℂ (b i)

/-- Complex-bilinear dot product `a · b = ∑_{i=0}^2 a_i b_i` on `ℂ³`. -/
def cBilDot (a b : Vec3C) : ℂ := ∑ i : Fin 3, a i * b i

/-- Three-dimensional cross product `u × v` on `ℝ³`. -/
def cross3 (u v : Vec3R) : Vec3R :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Physical Fourier Leray projection `ℙ_ξ(v) = v - ((ξ · v) / |ξ|²) ξ` (`0` at `ξ = 0`). -/
noncomputable def lerayProject (ξ : Vec3R) (v : Vec3C) : Vec3C :=
  if vecNormSq ξ = 0 then 0
  else
    let coeff : ℂ := realComplexDot ξ v / (vecNormSq ξ : ℂ)
    fun j => v j - coeff * (ξ j : ℂ)

/-- Unit-normalized symmetrized Leray convective symbol
`S̃_ξ(a, b) = (1 / (2 |ξ|)) ((ξ · a) ℙ_ξ b + (ξ · b) ℙ_ξ a)` (`0` at `ξ = 0`), so that
`-i |k| S̃_k(u_p, u_q) = -(i / 2) ℙ_k((k · u_p) u_q + (k · u_q) u_p)`. -/
noncomputable def symLeraySymbol (ξ : Vec3R) (a b : Vec3C) : Vec3C :=
  if vecNorm ξ = 0 then 0
  else
    let inv2 : ℂ := ((1 / (2 * vecNorm ξ) : ℝ) : ℂ)
    fun j => inv2 * (realComplexDot ξ a * lerayProject ξ b j +
      realComplexDot ξ b * lerayProject ξ a j)

/-- Paired `(p, ±q)` Leray frequency kernel
`H(p, q; a, b) = (1 / 2) (‖S̃_{p+q}(a, b)‖₂ + ‖S̃_{p-q}(a, b̄)‖₂)`. -/
noncomputable def pairedLerayKernel (p q : Vec3R) (a b : Vec3C) : ℝ :=
  (1 / 2 : ℝ) * (cVecNorm (symLeraySymbol (p + q) a b) +
    cVecNorm (symLeraySymbol (p - q) a (conjVec b)))

/-- Critical Lei–Lin frequency ratio weight `W(p, q) = (1 / 2) (|p| / |q| + |q| / |p|)`. -/
noncomputable def freqRatioWeight (p q : Vec3R) : ℝ :=
  (1 / 2 : ℝ) * (vecNorm p / vecNorm q + vecNorm q / vecNorm p)

/-- Traceless symmetric `3 × 3` solenoidal polarization-direction dual tensor formed from the
rank-1 outer products of `p̂` and `â`:
`M(p, a)_{i,j} = (9 / 70)(p̂_i p̂_j - δ_{ij} / 3) - (29 / 100)(Re(â_i â̄_j) - δ_{ij} / 3)`
(`0` when `|p| = 0` or `‖a‖₂ = 0`). -/
noncomputable def solenoidalDualTensor (p : Vec3R) (a : Vec3C) (i j : Fin 3) : ℝ :=
  if vecNorm p = 0 ∨ cVecNorm a = 0 then 0
  else
    let ph_i := p i / vecNorm p
    let ph_j := p j / vecNorm p
    let ah_i := a i / (cVecNorm a : ℂ)
    let ah_j := a j / (cVecNorm a : ℂ)
    let delta : ℝ := if i = j then 1 else 0
    (9 / 70 : ℝ) * (ph_i * ph_j - delta / 3) -
      (29 / 100 : ℝ) * ((ah_i * starRingEnd ℂ ah_j).re - delta / 3)

/-- Frobenius inner product `tr(M(p, a) M(q, b)) = ∑_{i,j} M(p, a)_{i,j} M(q, b)_{i,j}`. -/
noncomputable def dualTensorPairing (p q : Vec3R) (a b : Vec3C) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, solenoidalDualTensor p a i j * solenoidalDualTensor q b i j

/-- Strict numerical separation `11 / 32 < 2 / (3 √3)` refuting optimality of Zhang & Liu's
constant `C_* = 2 / (3 √3) ≈ 0.38490018` (`arXiv:2612.05338v1`). -/
theorem eleven_div_32_lt_zhang_liu_constant :
    (11 : ℝ) / 32 < 2 / (3 * Real.sqrt 3) := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  have hlt_sq : (11 * (3 * Real.sqrt 3)) ^ 2 < (2 * 32 : ℝ) ^ 2 := by
    nlinarith [hsq]
  nlinarith [sq_nonneg (11 * (3 * Real.sqrt 3) + 64)]

/-! ## Elementary Norm, Orthonormal Frame, and Coordinate-Free Leray Identities -/

theorem vecNormSq_nonneg (ξ : Vec3R) : 0 ≤ vecNormSq ξ := by
  unfold vecNormSq vecDot
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem vecNorm_nonneg (ξ : Vec3R) : 0 ≤ vecNorm ξ :=
  Real.sqrt_nonneg _

theorem vecNorm_sq (ξ : Vec3R) : vecNorm ξ ^ 2 = vecNormSq ξ :=
  Real.sq_sqrt (vecNormSq_nonneg ξ)

theorem vecNormSq_eq_zero_iff (ξ : Vec3R) : vecNormSq ξ = 0 ↔ ξ = 0 := by
  constructor
  · intro h
    have hsum : ξ 0 * ξ 0 + ξ 1 * ξ 1 + ξ 2 * ξ 2 = 0 := by
      simpa [vecNormSq, vecDot, Fin.sum_univ_three] using h
    have h0 : ξ 0 = 0 := by nlinarith [mul_self_nonneg (ξ 0), mul_self_nonneg (ξ 1), mul_self_nonneg (ξ 2)]
    have h1 : ξ 1 = 0 := by nlinarith [mul_self_nonneg (ξ 0), mul_self_nonneg (ξ 1), mul_self_nonneg (ξ 2)]
    have h2 : ξ 2 = 0 := by nlinarith [mul_self_nonneg (ξ 0), mul_self_nonneg (ξ 1), mul_self_nonneg (ξ 2)]
    ext i; fin_cases i <;> assumption
  · rintro rfl; simp [vecNormSq, vecDot]

theorem vecNorm_eq_zero_iff (ξ : Vec3R) : vecNorm ξ = 0 ↔ ξ = 0 := by
  unfold vecNorm
  rw [Real.sqrt_eq_zero (vecNormSq_nonneg ξ), vecNormSq_eq_zero_iff]

theorem vecNorm_pos_iff (ξ : Vec3R) : 0 < vecNorm ξ ↔ ξ ≠ 0 := by
  constructor
  · intro h h0; rw [h0, (vecNorm_eq_zero_iff 0).mpr rfl] at h; exact lt_irrefl 0 h
  · intro hne
    exact lt_of_le_of_ne (vecNorm_nonneg ξ) (Ne.symm ((not_congr (vecNorm_eq_zero_iff ξ)).mpr hne))

theorem vecNorm_neg (ξ : Vec3R) : vecNorm (-ξ) = vecNorm ξ := by
  unfold vecNorm vecNormSq vecDot
  congr 1; simp

theorem cVecNormSq_nonneg (a : Vec3C) : 0 ≤ cVecNormSq a := by
  unfold cVecNormSq
  exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem cVecNorm_nonneg (a : Vec3C) : 0 ≤ cVecNorm a :=
  Real.sqrt_nonneg _

theorem cVecNorm_sq (a : Vec3C) : cVecNorm a ^ 2 = cVecNormSq a :=
  Real.sq_sqrt (cVecNormSq_nonneg a)

theorem cVecNormSq_eq_zero_iff (a : Vec3C) : cVecNormSq a = 0 ↔ a = 0 := by
  constructor
  · intro h
    ext i
    have hsum : Complex.normSq (a 0) + Complex.normSq (a 1) + Complex.normSq (a 2) = 0 := by
      simpa [cVecNormSq, Fin.sum_univ_three] using h
    have h0 := Complex.normSq_nonneg (a 0)
    have h1 := Complex.normSq_nonneg (a 1)
    have h2 := Complex.normSq_nonneg (a 2)
    have z0 : a 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have z1 : a 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have z2 : a 2 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    fin_cases i <;> assumption
  · rintro rfl; simp [cVecNormSq]

theorem cVecNorm_eq_zero_iff (a : Vec3C) : cVecNorm a = 0 ↔ a = 0 := by
  unfold cVecNorm
  rw [Real.sqrt_eq_zero (cVecNormSq_nonneg a), cVecNormSq_eq_zero_iff]

theorem cVecNorm_conjVec (a : Vec3C) : cVecNorm (conjVec a) = cVecNorm a := by
  unfold cVecNorm cVecNormSq conjVec
  congr 1; refine Finset.sum_congr rfl fun i _ => Complex.normSq_conj (a i)

theorem cVecNorm_smul (c : ℂ) (a : Vec3C) :
    cVecNorm (fun j => c * a j) = ‖c‖ * cVecNorm a := by
  unfold cVecNorm cVecNormSq
  have h1 : (∑ i : Fin 3, Complex.normSq (c * a i)) =
      Complex.normSq c * ∑ i : Fin 3, Complex.normSq (a i) := by
    simp [Complex.normSq_mul, Finset.mul_sum]
  rw [h1, Real.sqrt_mul (Complex.normSq_nonneg c), Complex.normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg c)]

theorem cVecNorm_triangle (a b : Vec3C) : cVecNorm (a + b) ≤ cVecNorm a + cVecNorm b := by
  have hcs : (∑ i : Fin 3, ((a i).re * (b i).re + (a i).im * (b i).im)) ≤
      cVecNorm a * cVecNorm b := by
    have hsq : (∑ i : Fin 3, ((a i).re * (b i).re + (a i).im * (b i).im)) ^ 2 ≤
        cVecNormSq a * cVecNormSq b := by
      unfold cVecNormSq
      simp only [Fin.sum_univ_three, Complex.normSq_apply]
      nlinarith [sq_nonneg ((a 0).re * (b 0).im - (a 0).im * (b 0).re),
        sq_nonneg ((a 1).re * (b 1).im - (a 1).im * (b 1).re),
        sq_nonneg ((a 2).re * (b 2).im - (a 2).im * (b 2).re),
        sq_nonneg ((a 0).re * (b 1).re - (a 1).re * (b 0).re),
        sq_nonneg ((a 0).re * (b 1).im - (a 1).im * (b 0).re),
        sq_nonneg ((a 0).im * (b 1).re - (a 1).re * (b 0).im),
        sq_nonneg ((a 0).im * (b 1).im - (a 1).im * (b 0).im),
        sq_nonneg ((a 0).re * (b 2).re - (a 2).re * (b 0).re),
        sq_nonneg ((a 0).re * (b 2).im - (a 2).im * (b 0).re),
        sq_nonneg ((a 0).im * (b 2).re - (a 2).re * (b 0).im),
        sq_nonneg ((a 0).im * (b 2).im - (a 2).im * (b 0).im),
        sq_nonneg ((a 1).re * (b 2).re - (a 2).re * (b 1).re),
        sq_nonneg ((a 1).re * (b 2).im - (a 2).im * (b 1).re),
        sq_nonneg ((a 1).im * (b 2).re - (a 2).re * (b 1).im),
        sq_nonneg ((a 1).im * (b 2).im - (a 2).im * (b 1).im)]
    have hrhs : cVecNormSq a * cVecNormSq b = (cVecNorm a * cVecNorm b) ^ 2 := by
      rw [mul_pow, cVecNorm_sq, cVecNorm_sq]
    rw [hrhs] at hsq
    exact le_of_abs_le ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (mul_nonneg (cVecNorm_nonneg a) (cVecNorm_nonneg b))))
  have hexp : cVecNormSq (a + b) = cVecNormSq a + cVecNormSq b +
      2 * ∑ i : Fin 3, ((a i).re * (b i).re + (a i).im * (b i).im) := by
    unfold cVecNormSq
    simp only [Pi.add_apply, Fin.sum_univ_three, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  have hle : cVecNormSq (a + b) ≤ (cVecNorm a + cVecNorm b) ^ 2 := by
    have : (cVecNorm a + cVecNorm b) ^ 2 =
        cVecNormSq a + cVecNormSq b + 2 * (cVecNorm a * cVecNorm b) := by
      nlinarith [cVecNorm_sq a, cVecNorm_sq b]
    linarith
  rw [← Real.sqrt_sq (add_nonneg (cVecNorm_nonneg a) (cVecNorm_nonneg b))]
  exact Real.sqrt_le_sqrt hle

theorem cHermDot_norm_le (a b : Vec3C) : ‖cHermDot a b‖ ≤ cVecNorm a * cVecNorm b := by
  have hsq : Complex.normSq (cHermDot a b) ≤ cVecNormSq a * cVecNormSq b := by
    have hid : cVecNormSq a * cVecNormSq b - Complex.normSq (cHermDot a b) =
        Complex.normSq (a 0 * b 1 - a 1 * b 0) +
        Complex.normSq (a 0 * b 2 - a 2 * b 0) +
        Complex.normSq (a 1 * b 2 - a 2 * b 1) := by
      unfold cHermDot cVecNormSq
      simp only [Fin.sum_univ_three, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]
      ring
    linarith [Complex.normSq_nonneg (a 0 * b 1 - a 1 * b 0),
      Complex.normSq_nonneg (a 0 * b 2 - a 2 * b 0),
      Complex.normSq_nonneg (a 1 * b 2 - a 2 * b 1)]
  rw [Complex.normSq_eq_norm_sq, ← cVecNorm_sq a, ← cVecNorm_sq b, ← mul_pow] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (cVecNorm_nonneg a) (cVecNorm_nonneg b))).mp hsq

theorem cBilDot_norm_le (a b : Vec3C) : ‖cBilDot a b‖ ≤ cVecNorm a * cVecNorm b := by
  have heq : cBilDot a b = cHermDot a (conjVec b) := by
    unfold cBilDot cHermDot conjVec; simp
  rw [heq, ← cVecNorm_conjVec b]
  exact cHermDot_norm_le a (conjVec b)

theorem vecDot_abs_le (p q : Vec3R) : |vecDot p q| ≤ vecNorm p * vecNorm q := by
  have hsq : vecDot p q ^ 2 ≤ vecNormSq p * vecNormSq q := by
    unfold vecNormSq vecDot
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (p 0 * q 1 - p 1 * q 0),
      sq_nonneg (p 0 * q 2 - p 2 * q 0),
      sq_nonneg (p 1 * q 2 - p 2 * q 1)]
  rw [← vecNorm_sq p, ← vecNorm_sq q, ← mul_pow, ← sq_abs (vecDot p q)] at hsq
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (vecNorm_nonneg p) (vecNorm_nonneg q))).mp hsq

/-! ### 3D Cross-Product Orthonormal Completeness & Parseval -/

private theorem cross3_orthonormal {e1 e2 : Vec3R}
    (he1 : vecNormSq e1 = 1) (he2 : vecNormSq e2 = 1) (h12 : vecDot e1 e2 = 0) :
    let e3 := cross3 e1 e2
    vecNormSq e3 = 1 ∧ vecDot e1 e3 = 0 ∧ vecDot e2 e3 = 0 ∧
      ∀ v : Vec3R, v = fun i =>
        vecDot e1 v * e1 i + vecDot e2 v * e2 i + vecDot e3 v * e3 i := by
  dsimp only
  set e3 := cross3 e1 e2
  have he1' : e1 0 ^ 2 + e1 1 ^ 2 + e1 2 ^ 2 - 1 = 0 := by
    have := he1; simp only [vecNormSq, vecDot, Fin.sum_univ_three, ← sq] at this; linarith
  have he2' : e2 0 ^ 2 + e2 1 ^ 2 + e2 2 ^ 2 - 1 = 0 := by
    have := he2; simp only [vecNormSq, vecDot, Fin.sum_univ_three, ← sq] at this; linarith
  have h12' : e1 0 * e2 0 + e1 1 * e2 1 + e1 2 * e2 2 = 0 := by
    simpa [vecDot, Fin.sum_univ_three] using h12
  have he3_norm : vecNormSq e3 = 1 := by
    unfold vecNormSq vecDot
    rw [Fin.sum_univ_three]
    change (e1 1 * e2 2 - e1 2 * e2 1) * (e1 1 * e2 2 - e1 2 * e2 1) +
      (e1 2 * e2 0 - e1 0 * e2 2) * (e1 2 * e2 0 - e1 0 * e2 2) +
      (e1 0 * e2 1 - e1 1 * e2 0) * (e1 0 * e2 1 - e1 1 * e2 0) = 1
    linear_combination
      (e2 0 ^ 2 + e2 1 ^ 2 + e2 2 ^ 2) * he1' + he2' -
      (e1 0 * e2 0 + e1 1 * e2 1 + e1 2 * e2 2) * h12'
  have h13 : vecDot e1 e3 = 0 := by
    unfold vecDot; simp only [Fin.sum_univ_three]
    change e1 0 * (e1 1 * e2 2 - e1 2 * e2 1) + e1 1 * (e1 2 * e2 0 - e1 0 * e2 2) +
      e1 2 * (e1 0 * e2 1 - e1 1 * e2 0) = 0
    ring
  have h23 : vecDot e2 e3 = 0 := by
    unfold vecDot; simp only [Fin.sum_univ_three]
    change e2 0 * (e1 1 * e2 2 - e1 2 * e2 1) + e2 1 * (e1 2 * e2 0 - e1 0 * e2 2) +
      e2 2 * (e1 0 * e2 1 - e1 1 * e2 0) = 0
    ring
  refine ⟨he3_norm, h13, h23, fun v => ?_⟩
  set w : Vec3R := fun i => v i - (vecDot e1 v * e1 i + vecDot e2 v * e2 i + vecDot e3 v * e3 i)
  have hparseval : vecNormSq v - vecDot e1 v ^ 2 - vecDot e2 v ^ 2 - vecDot e3 v ^ 2 = 0 := by
    set u0 := e1 1 * v 2 - e1 2 * v 1
    set u1 := e1 2 * v 0 - e1 0 * v 2
    set u2 := e1 0 * v 1 - e1 1 * v 0
    have hid : (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
        (e1 0 * v 0 + e1 1 * v 1 + e1 2 * v 2) ^ 2 -
        (e2 0 * v 0 + e2 1 * v 1 + e2 2 * v 2) ^ 2 -
        ((e1 1 * e2 2 - e1 2 * e2 1) * v 0 + (e1 2 * e2 0 - e1 0 * e2 2) * v 1 +
          (e1 0 * e2 1 - e1 1 * e2 0) * v 2) ^ 2 =
        (-(v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + (e2 0 * v 0 + e2 1 * v 1 + e2 2 * v 2) ^ 2) *
          (e1 0 ^ 2 + e1 1 ^ 2 + e1 2 ^ 2 - 1) -
        (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) * (e2 0 ^ 2 + e2 1 ^ 2 + e2 2 ^ 2 - 1) +
        ((e1 0 * e2 0 + e1 1 * e2 1 + e1 2 * e2 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
          2 * (e1 0 * v 0 + e1 1 * v 1 + e1 2 * v 2) * (e2 0 * v 0 + e2 1 * v 1 + e2 2 * v 2)) *
          (e1 0 * e2 0 + e1 1 * e2 1 + e1 2 * e2 2) := by
      dsimp [u0, u1, u2]; ring
    unfold vecNormSq vecDot
    simp only [Fin.sum_univ_three, ← sq]
    change (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
        (e1 0 * v 0 + e1 1 * v 1 + e1 2 * v 2) ^ 2 -
        (e2 0 * v 0 + e2 1 * v 1 + e2 2 * v 2) ^ 2 -
        ((e1 1 * e2 2 - e1 2 * e2 1) * v 0 + (e1 2 * e2 0 - e1 0 * e2 2) * v 1 +
          (e1 0 * e2 1 - e1 1 * e2 0) * v 2) ^ 2 = 0
    rw [hid, he1', he2', h12']
    ring
  have hw_sq : vecNormSq w = 0 := by
    have hexp : vecNormSq w = vecNormSq v - vecDot e1 v ^ 2 - vecDot e2 v ^ 2 - vecDot e3 v ^ 2 +
        vecDot e1 v ^ 2 * (vecNormSq e1 - 1) + vecDot e2 v ^ 2 * (vecNormSq e2 - 1) +
        vecDot e3 v ^ 2 * (vecNormSq e3 - 1) +
        2 * vecDot e1 v * vecDot e2 v * vecDot e1 e2 +
        2 * vecDot e1 v * vecDot e3 v * vecDot e1 e3 +
        2 * vecDot e2 v * vecDot e3 v * vecDot e2 e3 := by
      dsimp only [w]
      unfold vecNormSq vecDot
      simp only [Fin.sum_univ_three]
      ring
    rw [hexp, hparseval, he1, he2, he3_norm, h12, h13, h23]
    ring
  have hw0 : w = 0 := (vecNormSq_eq_zero_iff w).mp hw_sq
  ext i
  have hi : w i = 0 := congrFun hw0 i
  dsimp [w] at hi
  linarith

private theorem complex_expand_orthonormal {e1 e2 : Vec3R}
    (he1 : vecNormSq e1 = 1) (he2 : vecNormSq e2 = 1) (h12 : vecDot e1 e2 = 0) (a : Vec3C) :
    let e3 := cross3 e1 e2
    a = fun i =>
      realComplexDot e1 a * (e1 i : ℂ) +
      realComplexDot e2 a * (e2 i : ℂ) +
      realComplexDot e3 a * (e3 i : ℂ) := by
  obtain ⟨_, _, _, hreal⟩ := cross3_orthonormal he1 he2 h12
  set e3 := cross3 e1 e2
  have hre := hreal (fun i => (a i).re)
  have him := hreal (fun i => (a i).im)
  ext i
  apply Complex.ext
  · have h1 := congrFun hre i
    simp only [realComplexDot, vecDot, Fin.sum_univ_three, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im] at h1 ⊢
    linarith
  · have h1 := congrFun him i
    simp only [realComplexDot, vecDot, Fin.sum_univ_three, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im] at h1 ⊢
    linarith

/-! ### Coordinate-Free Squared Norm of `symLeraySymbol` and Trace of `solenoidalDualTensor` -/

private theorem symLeraySymbol_normSq_unit {ξ : Vec3R} {a b : Vec3C}
    (hξ : ξ ≠ 0) (ha : cVecNormSq a = 1) (hb : cVecNormSq b = 1) :
    let e : Vec3R := fun j => ξ j / vecNorm ξ
    let α : ℂ := realComplexDot e a
    let β : ℂ := realComplexDot e b
    4 * cVecNormSq (symLeraySymbol ξ a b) =
      Complex.normSq α + Complex.normSq β - 4 * Complex.normSq α * Complex.normSq β +
        2 * (α * starRingEnd ℂ β * cHermDot b a).re := by
  have hn_ne : vecNorm ξ ≠ 0 := fun h0 => hξ ((vecNorm_eq_zero_iff ξ).mp h0)
  have hnsq_ne : vecNormSq ξ ≠ 0 := fun h0 => hξ ((vecNormSq_eq_zero_iff ξ).mp h0)
  have hnsq_eq : vecNorm ξ ^ 2 = vecNormSq ξ := vecNorm_sq ξ
  set r : ℝ := vecNorm ξ
  set e : Vec3R := fun j => ξ j / r
  have he_norm : vecNormSq e = 1 := by
    have : vecNormSq e = vecNormSq ξ / r ^ 2 := by
      unfold vecNormSq vecDot; dsimp [e]; simp only [Fin.sum_univ_three]; field_simp [hn_ne]
    rw [this, hnsq_eq]; exact div_self hnsq_ne
  set α : ℂ := realComplexDot e a
  set β : ℂ := realComplexDot e b
  have hdot_a : realComplexDot ξ a = (r : ℂ) * α := by
    unfold realComplexDot; dsimp [α, realComplexDot, e]
    simp only [Fin.sum_univ_three, Complex.ofReal_div]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_ne
    field_simp [hrC]
  have hdot_b : realComplexDot ξ b = (r : ℂ) * β := by
    unfold realComplexDot; dsimp [β, realComplexDot, e]
    simp only [Fin.sum_univ_three, Complex.ofReal_div]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_ne
    field_simp [hrC]
  have hPa : ∀ j, lerayProject ξ a j = a j - α * (e j : ℂ) := by
    intro j; unfold lerayProject
    simp only [hnsq_ne, ↓reduceIte]
    rw [hdot_a, ← hnsq_eq]; dsimp only [e]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_ne
    push_cast; field_simp [hrC]
  have hPb : ∀ j, lerayProject ξ b j = b j - β * (e j : ℂ) := by
    intro j; unfold lerayProject
    simp only [hnsq_ne, ↓reduceIte]
    rw [hdot_b, ← hnsq_eq]; dsimp only [e]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_ne
    push_cast; field_simp [hrC]
  have hsym : ∀ j, symLeraySymbol ξ a b j =
      ((1 / 2 : ℝ) : ℂ) * (α * b j + β * a j - 2 * α * β * (e j : ℂ)) := by
    intro j; unfold symLeraySymbol
    have hvn : vecNorm ξ ≠ 0 := hn_ne
    simp only [hvn, ↓reduceIte]
    rw [hdot_a, hdot_b, hPa j, hPb j]
    change ((1 / (2 * r) : ℝ) : ℂ) * _ = _
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_ne
    push_cast; field_simp [hrC]; ring
  unfold cVecNormSq
  simp only [hsym]
  have h4 : 4 * (∑ i : Fin 3, Complex.normSq (((1 / 2 : ℝ) : ℂ) *
      (α * b i + β * a i - 2 * α * β * (e i : ℂ)))) =
      ∑ i : Fin 3, Complex.normSq (α * b i + β * a i - 2 * α * β * (e i : ℂ)) := by
    have hc : Complex.normSq ((1 / 2 : ℝ) : ℂ) = 1 / 4 := by norm_num [Complex.normSq_ofReal]
    simp only [Complex.normSq_mul, hc]
    simp only [Fin.sum_univ_three]; ring
  rw [h4]
  -- Expand Complex.normSq (z) = (z * conj z).re keeping α, β unexpanded as single complex numbers
  have hterm : ∀ i : Fin 3,
      Complex.normSq (α * b i + β * a i - 2 * α * β * (e i : ℂ)) =
      Complex.normSq α * Complex.normSq (b i) +
      Complex.normSq β * Complex.normSq (a i) +
      4 * Complex.normSq α * Complex.normSq β * e i ^ 2 +
      2 * (α * starRingEnd ℂ β * (b i * starRingEnd ℂ (a i))).re -
      4 * Complex.normSq α * (starRingEnd ℂ β * ((e i : ℂ) * b i)).re -
      4 * Complex.normSq β * (starRingEnd ℂ α * ((e i : ℂ) * a i)).re := by
    intro i
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  simp_rw [hterm, Fin.sum_univ_three]
  have he1 : e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 = 1 := by
    simpa [vecNormSq, vecDot, Fin.sum_univ_three, ← sq] using he_norm
  have ha1 : Complex.normSq (a 0) + Complex.normSq (a 1) + Complex.normSq (a 2) = 1 := by
    simpa [cVecNormSq, Fin.sum_univ_three] using ha
  have hb1 : Complex.normSq (b 0) + Complex.normSq (b 1) + Complex.normSq (b 2) = 1 := by
    simpa [cVecNormSq, Fin.sum_univ_three] using hb
  have hα_re : (starRingEnd ℂ α * ((e 0 : ℂ) * a 0)).re +
      (starRingEnd ℂ α * ((e 1 : ℂ) * a 1)).re +
      (starRingEnd ℂ α * ((e 2 : ℂ) * a 2)).re = Complex.normSq α := by
    have hsum : starRingEnd ℂ α * ((e 0 : ℂ) * a 0) +
        starRingEnd ℂ α * ((e 1 : ℂ) * a 1) +
        starRingEnd ℂ α * ((e 2 : ℂ) * a 2) = starRingEnd ℂ α * α := by
      have : (e 0 : ℂ) * a 0 + (e 1 : ℂ) * a 1 + (e 2 : ℂ) * a 2 = α := by
        dsimp [α, realComplexDot]; rw [Fin.sum_univ_three]
      linear_combination starRingEnd ℂ α * this
    have hre := congrArg Complex.re hsum
    simp only [Complex.add_re] at hre
    rw [hre, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hβ_re : (starRingEnd ℂ β * ((e 0 : ℂ) * b 0)).re +
      (starRingEnd ℂ β * ((e 1 : ℂ) * b 1)).re +
      (starRingEnd ℂ β * ((e 2 : ℂ) * b 2)).re = Complex.normSq β := by
    have hsum : starRingEnd ℂ β * ((e 0 : ℂ) * b 0) +
        starRingEnd ℂ β * ((e 1 : ℂ) * b 1) +
        starRingEnd ℂ β * ((e 2 : ℂ) * b 2) = starRingEnd ℂ β * β := by
      have : (e 0 : ℂ) * b 0 + (e 1 : ℂ) * b 1 + (e 2 : ℂ) * b 2 = β := by
        dsimp [β, realComplexDot]; rw [Fin.sum_univ_three]
      linear_combination starRingEnd ℂ β * this
    have hre := congrArg Complex.re hsum
    simp only [Complex.add_re] at hre
    rw [hre, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hba_re : (α * starRingEnd ℂ β * (b 0 * starRingEnd ℂ (a 0))).re +
      (α * starRingEnd ℂ β * (b 1 * starRingEnd ℂ (a 1))).re +
      (α * starRingEnd ℂ β * (b 2 * starRingEnd ℂ (a 2))).re =
      (α * starRingEnd ℂ β * cHermDot b a).re := by
    have hsum : α * starRingEnd ℂ β * (b 0 * starRingEnd ℂ (a 0)) +
        α * starRingEnd ℂ β * (b 1 * starRingEnd ℂ (a 1)) +
        α * starRingEnd ℂ β * (b 2 * starRingEnd ℂ (a 2)) =
        α * starRingEnd ℂ β * cHermDot b a := by
      unfold cHermDot; rw [Fin.sum_univ_three]; ring
    have hre := congrArg Complex.re hsum
    simpa only [Complex.add_re] using hre
  linear_combination
    Complex.normSq α * hb1 +
    Complex.normSq β * ha1 +
    4 * Complex.normSq α * Complex.normSq β * he1 +
    2 * hba_re -
    4 * Complex.normSq α * hβ_re -
    4 * Complex.normSq β * hα_re

private theorem dualTensorPairing_unit {p q : Vec3R} {a b : Vec3C}
    (hp : vecNorm p = 1) (hq : vecNorm q = 1)
    (ha : cVecNorm a = 1) (hb : cVecNorm b = 1) :
    dualTensorPairing p q a b =
      (9 / 70 : ℝ) ^ 2 * (vecDot p q ^ 2 - 1 / 3) +
      (9 / 70 : ℝ) * (-29 / 100 : ℝ) *
        (Complex.normSq (realComplexDot p b) + Complex.normSq (realComplexDot q a) - 2 / 3) +
      (-29 / 100 : ℝ) ^ 2 *
        ((1 / 2 : ℝ) * (Complex.normSq (cHermDot a b) + Complex.normSq (cBilDot a b)) - 1 / 3) := by
  have hp0 : ¬ (vecNorm p = 0 ∨ cVecNorm a = 0) := by simp [hp, ha]
  have hq0 : ¬ (vecNorm q = 0 ∨ cVecNorm b = 0) := by simp [hq, hb]
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
    have := vecNorm_sq p; rw [hp, one_pow] at this
    simpa [vecNormSq, vecDot, Fin.sum_univ_three, ← sq] using this.symm
  have hq_sq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by
    have := vecNorm_sq q; rw [hq, one_pow] at this
    simpa [vecNormSq, vecDot, Fin.sum_univ_three, ← sq] using this.symm
  have ha_sq : (a 0).re ^ 2 + (a 0).im ^ 2 + ((a 1).re ^ 2 + (a 1).im ^ 2) +
      ((a 2).re ^ 2 + (a 2).im ^ 2) = 1 := by
    have := cVecNorm_sq a; rw [ha, one_pow] at this
    simpa [cVecNormSq, Fin.sum_univ_three, Complex.normSq_apply, ← sq] using this.symm
  have hb_sq : (b 0).re ^ 2 + (b 0).im ^ 2 + ((b 1).re ^ 2 + (b 1).im ^ 2) +
      ((b 2).re ^ 2 + (b 2).im ^ 2) = 1 := by
    have := cVecNorm_sq b; rw [hb, one_pow] at this
    simpa [cVecNormSq, Fin.sum_univ_three, Complex.normSq_apply, ← sq] using this.symm
  unfold dualTensorPairing solenoidalDualTensor vecDot realComplexDot cHermDot cBilDot
  simp only [hp, hq, ha, hb, one_ne_zero, or_self, ↓reduceIte, Complex.ofReal_one, div_one]
  simp only [Fin.sum_univ_three, Fin.isValue]
  norm_num
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination
    (-(1 / 3 : ℝ) * (9 / 70 : ℝ) ^ 2 - (1 / 3 : ℝ) * (9 / 70 : ℝ) * (-29 / 100 : ℝ)) * hp_sq +
    (-(1 / 3 : ℝ) * (9 / 70 : ℝ) ^ 2 - (1 / 3 : ℝ) * (9 / 70 : ℝ) * (-29 / 100 : ℝ)) * hq_sq +
    (-(1 / 3 : ℝ) * (9 / 70 : ℝ) * (-29 / 100 : ℝ) - (1 / 3 : ℝ) * (-29 / 100 : ℝ) ^ 2) * ha_sq +
    (-(1 / 3 : ℝ) * (9 / 70 : ℝ) * (-29 / 100 : ℝ) - (1 / 3 : ℝ) * (-29 / 100 : ℝ) ^ 2) * hb_sq


/-! ### Orthonormal Frame Bilinear Helpers and Homogeneity / Symmetry Invariances -/

private theorem vecNormSq_combo {e1 e2 e3 : Vec3R}
    (he1 : vecNormSq e1 = 1) (he2 : vecNormSq e2 = 1) (he3 : vecNormSq e3 = 1)
    (h12 : vecDot e1 e2 = 0) (h13 : vecDot e1 e3 = 0) (h23 : vecDot e2 e3 = 0)
    (u1 u2 u3 : ℝ) :
    vecNormSq (fun i => u1 * e1 i + u2 * e2 i + u3 * e3 i) = u1 ^ 2 + u2 ^ 2 + u3 ^ 2 := by
  have hexp : vecNormSq (fun i => u1 * e1 i + u2 * e2 i + u3 * e3 i) =
      u1 ^ 2 * vecNormSq e1 + u2 ^ 2 * vecNormSq e2 + u3 ^ 2 * vecNormSq e3 +
        2 * u1 * u2 * vecDot e1 e2 + 2 * u1 * u3 * vecDot e1 e3 + 2 * u2 * u3 * vecDot e2 e3 := by
    unfold vecNormSq vecDot; simp only [Fin.sum_univ_three]; ring
  rw [hexp, he1, he2, he3, h12, h13, h23]; ring

private theorem realComplexDot_combo {e1 e2 e3 : Vec3R}
    (he1 : vecNormSq e1 = 1) (he2 : vecNormSq e2 = 1) (he3 : vecNormSq e3 = 1)
    (h12 : vecDot e1 e2 = 0) (h13 : vecDot e1 e3 = 0) (h23 : vecDot e2 e3 = 0)
    (u1 u2 u3 : ℝ) (v1 v2 v3 : ℂ) :
    realComplexDot (fun i => u1 * e1 i + u2 * e2 i + u3 * e3 i)
      (fun i => v1 * (e1 i : ℂ) + v2 * (e2 i : ℂ) + v3 * (e3 i : ℂ)) =
      (u1 : ℂ) * v1 + (u2 : ℂ) * v2 + (u3 : ℂ) * v3 := by
  have hexp : realComplexDot (fun i => u1 * e1 i + u2 * e2 i + u3 * e3 i)
      (fun i => v1 * (e1 i : ℂ) + v2 * (e2 i : ℂ) + v3 * (e3 i : ℂ)) =
      (u1 : ℂ) * v1 * (vecNormSq e1 : ℂ) + (u2 : ℂ) * v2 * (vecNormSq e2 : ℂ) +
      (u3 : ℂ) * v3 * (vecNormSq e3 : ℂ) +
      ((u1 : ℂ) * v2 + (u2 : ℂ) * v1) * (vecDot e1 e2 : ℂ) +
      ((u1 : ℂ) * v3 + (u3 : ℂ) * v1) * (vecDot e1 e3 : ℂ) +
      ((u2 : ℂ) * v3 + (u3 : ℂ) * v2) * (vecDot e2 e3 : ℂ) := by
    unfold realComplexDot vecNormSq vecDot
    simp only [Fin.sum_univ_three]
    push_cast; ring
  rw [hexp, he1, he2, he3, h12, h13, h23]; push_cast; ring

private theorem cHermDot_combo {e1 e2 e3 : Vec3R}
    (he1 : vecNormSq e1 = 1) (he2 : vecNormSq e2 = 1) (he3 : vecNormSq e3 = 1)
    (h12 : vecDot e1 e2 = 0) (h13 : vecDot e1 e3 = 0) (h23 : vecDot e2 e3 = 0)
    (v1 v2 v3 w1 w2 w3 : ℂ) :
    cHermDot (fun i => v1 * (e1 i : ℂ) + v2 * (e2 i : ℂ) + v3 * (e3 i : ℂ))
      (fun i => w1 * (e1 i : ℂ) + w2 * (e2 i : ℂ) + w3 * (e3 i : ℂ)) =
      v1 * starRingEnd ℂ w1 + v2 * starRingEnd ℂ w2 + v3 * starRingEnd ℂ w3 := by
  have hexp : cHermDot (fun i => v1 * (e1 i : ℂ) + v2 * (e2 i : ℂ) + v3 * (e3 i : ℂ))
      (fun i => w1 * (e1 i : ℂ) + w2 * (e2 i : ℂ) + w3 * (e3 i : ℂ)) =
      v1 * starRingEnd ℂ w1 * (vecNormSq e1 : ℂ) +
      v2 * starRingEnd ℂ w2 * (vecNormSq e2 : ℂ) +
      v3 * starRingEnd ℂ w3 * (vecNormSq e3 : ℂ) +
      (v1 * starRingEnd ℂ w2 + v2 * starRingEnd ℂ w1) * (vecDot e1 e2 : ℂ) +
      (v1 * starRingEnd ℂ w3 + v3 * starRingEnd ℂ w1) * (vecDot e1 e3 : ℂ) +
      (v2 * starRingEnd ℂ w3 + v3 * starRingEnd ℂ w2) * (vecDot e2 e3 : ℂ) := by
    unfold cHermDot vecNormSq vecDot
    simp only [Fin.sum_univ_three, map_add, map_mul, Complex.conj_ofReal]
    push_cast; ring
  rw [hexp, he1, he2, he3, h12, h13, h23]; push_cast; ring

private theorem cBilDot_combo {e1 e2 e3 : Vec3R}
    (he1 : vecNormSq e1 = 1) (he2 : vecNormSq e2 = 1) (he3 : vecNormSq e3 = 1)
    (h12 : vecDot e1 e2 = 0) (h13 : vecDot e1 e3 = 0) (h23 : vecDot e2 e3 = 0)
    (v1 v2 v3 w1 w2 w3 : ℂ) :
    cBilDot (fun i => v1 * (e1 i : ℂ) + v2 * (e2 i : ℂ) + v3 * (e3 i : ℂ))
      (fun i => w1 * (e1 i : ℂ) + w2 * (e2 i : ℂ) + w3 * (e3 i : ℂ)) =
      v1 * w1 + v2 * w2 + v3 * w3 := by
  have hexp : cBilDot (fun i => v1 * (e1 i : ℂ) + v2 * (e2 i : ℂ) + v3 * (e3 i : ℂ))
      (fun i => w1 * (e1 i : ℂ) + w2 * (e2 i : ℂ) + w3 * (e3 i : ℂ)) =
      v1 * w1 * (vecNormSq e1 : ℂ) + v2 * w2 * (vecNormSq e2 : ℂ) +
      v3 * w3 * (vecNormSq e3 : ℂ) +
      (v1 * w2 + v2 * w1) * (vecDot e1 e2 : ℂ) +
      (v1 * w3 + v3 * w1) * (vecDot e1 e3 : ℂ) +
      (v2 * w3 + v3 * w2) * (vecDot e2 e3 : ℂ) := by
    unfold cBilDot vecNormSq vecDot
    simp only [Fin.sum_univ_three]
    push_cast; ring
  rw [hexp, he1, he2, he3, h12, h13, h23]; push_cast; ring

private theorem cVecNormSq_combo {e1 e2 e3 : Vec3R}
    (he1 : vecNormSq e1 = 1) (he2 : vecNormSq e2 = 1) (he3 : vecNormSq e3 = 1)
    (h12 : vecDot e1 e2 = 0) (h13 : vecDot e1 e3 = 0) (h23 : vecDot e2 e3 = 0)
    (v1 v2 v3 : ℂ) :
    cVecNormSq (fun i => v1 * (e1 i : ℂ) + v2 * (e2 i : ℂ) + v3 * (e3 i : ℂ)) =
      Complex.normSq v1 + Complex.normSq v2 + Complex.normSq v3 := by
  have h1 : ∀ w : Vec3C, cVecNormSq w = (cHermDot w w).re := by
    intro w; unfold cVecNormSq cHermDot
    simp only [Fin.sum_univ_three, Complex.add_re, Complex.mul_conj]
    simp [Complex.ofReal_re]
  rw [h1, cHermDot_combo he1 he2 he3 h12 h13 h23]
  simp [Complex.mul_conj, Complex.add_re, Complex.ofReal_re]

theorem vecNorm_smul_pos {r : ℝ} (hr : 0 < r) (ξ : Vec3R) :
    vecNorm (fun i => r * ξ i) = r * vecNorm ξ := by
  unfold vecNorm vecNormSq vecDot
  have : (∑ i : Fin 3, (r * ξ i) * (r * ξ i)) = r ^ 2 * ∑ i : Fin 3, ξ i * ξ i := by
    simp only [Fin.sum_univ_three]; ring
  rw [this, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq (le_of_lt hr)]

theorem lerayProject_zero_right (ξ : Vec3R) : lerayProject ξ 0 = 0 := by
  unfold lerayProject realComplexDot
  split_ifs <;> ext j <;> simp

theorem lerayProject_smul_vec (ξ : Vec3R) (c : ℂ) (v : Vec3C) :
    lerayProject ξ (fun i => c * v i) = fun i => c * lerayProject ξ v i := by
  unfold lerayProject realComplexDot
  split_ifs with h0
  · ext j; simp
  · ext j; simp only [Fin.sum_univ_three]; ring

theorem lerayProject_add (ξ : Vec3R) (u v : Vec3C) :
    lerayProject ξ (u + v) = lerayProject ξ u + lerayProject ξ v := by
  unfold lerayProject realComplexDot
  split_ifs with h0
  · ext j; simp
  · ext j; simp only [Pi.add_apply, Fin.sum_univ_three]; ring

theorem lerayProject_neg_freq (ξ : Vec3R) (v : Vec3C) :
    lerayProject (-ξ) v = lerayProject ξ v := by
  unfold lerayProject
  have hsq : vecNormSq (-ξ) = vecNormSq ξ := by
    unfold vecNormSq vecDot; simp
  have hdot : realComplexDot (-ξ) v = -realComplexDot ξ v := by
    unfold realComplexDot; simp [Finset.sum_neg_distrib]
  rw [hsq, hdot]
  split_ifs with h0
  · rfl
  · ext j; simp; ring

theorem lerayProject_smul_freq_pos {r : ℝ} (hr : 0 < r) (ξ : Vec3R) (v : Vec3C) :
    lerayProject (fun i => r * ξ i) v = lerayProject ξ v := by
  unfold lerayProject
  have hsq : vecNormSq (fun i => r * ξ i) = r ^ 2 * vecNormSq ξ := by
    unfold vecNormSq vecDot; simp only [Fin.sum_univ_three]; ring
  have hdot : realComplexDot (fun i => r * ξ i) v = (r : ℂ) * realComplexDot ξ v := by
    unfold realComplexDot; simp only [Fin.sum_univ_three]; push_cast; ring
  rw [hsq, hdot]
  have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hr)
  have hiff : r ^ 2 * vecNormSq ξ = 0 ↔ vecNormSq ξ = 0 := mul_eq_zero_iff_left hr2_ne
  by_cases h0 : vecNormSq ξ = 0
  · simp [h0]
  · have hm0 : r ^ 2 * vecNormSq ξ ≠ 0 := mul_ne_zero hr2_ne h0
    simp only [hm0, h0, ↓reduceIte]
    ext j
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
    have hnsC : (vecNormSq ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
    push_cast; field_simp [hrC, hnsC]

theorem lerayProject_conjVec (ξ : Vec3R) (v : Vec3C) :
    lerayProject ξ (conjVec v) = conjVec (lerayProject ξ v) := by
  unfold lerayProject conjVec
  have hdot : realComplexDot ξ (fun i => starRingEnd ℂ (v i)) =
      starRingEnd ℂ (realComplexDot ξ v) := by
    unfold realComplexDot; simp [Complex.conj_ofReal]
  split_ifs with h0
  · ext j; simp
  · ext j; rw [hdot]; simp [Complex.conj_ofReal]

theorem lerayProject_norm_le (ξ : Vec3R) (v : Vec3C) :
    cVecNorm (lerayProject ξ v) ≤ cVecNorm v := by
  by_cases h0 : vecNormSq ξ = 0
  · rw [show lerayProject ξ v = 0 by simp [lerayProject, h0], (cVecNorm_eq_zero_iff 0).mpr rfl]
    exact cVecNorm_nonneg v
  · have hpos : 0 < vecNormSq ξ := lt_of_le_of_ne (vecNormSq_nonneg ξ) (Ne.symm h0)
    have hpyth : cVecNormSq v =
        cVecNormSq (lerayProject ξ v) + Complex.normSq (realComplexDot ξ v) / vecNormSq ξ := by
      unfold lerayProject cVecNormSq realComplexDot
      simp only [h0, ↓reduceIte]
      have hsq_def : vecNormSq ξ = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := by
        unfold vecNormSq vecDot; simp only [Fin.sum_univ_three]; ring
      simp only [Fin.sum_univ_three, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
      field_simp [h0]
      rw [hsq_def]; ring
    have hle : cVecNormSq (lerayProject ξ v) ≤ cVecNormSq v := by
      have : 0 ≤ Complex.normSq (realComplexDot ξ v) / vecNormSq ξ :=
        div_nonneg (Complex.normSq_nonneg _) (le_of_lt hpos)
      linarith
    exact Real.sqrt_le_sqrt hle

theorem symLeraySymbol_comm (ξ : Vec3R) (a b : Vec3C) :
    symLeraySymbol ξ a b = symLeraySymbol ξ b a := by
  unfold symLeraySymbol
  split_ifs with h0
  · rfl
  · ext j; ring

theorem symLeraySymbol_zero_left (ξ : Vec3R) (b : Vec3C) :
    symLeraySymbol ξ 0 b = 0 := by
  unfold symLeraySymbol realComplexDot
  split_ifs with h0
  · rfl
  · ext j; simp [lerayProject_zero_right]

theorem symLeraySymbol_zero_right (ξ : Vec3R) (a : Vec3C) :
    symLeraySymbol ξ a 0 = 0 := by
  rw [symLeraySymbol_comm]; exact symLeraySymbol_zero_left ξ a

theorem symLeraySymbol_smul_left (ξ : Vec3R) (c : ℂ) (a b : Vec3C) :
    symLeraySymbol ξ (fun i => c * a i) b = fun i => c * symLeraySymbol ξ a b i := by
  unfold symLeraySymbol
  split_ifs with h0
  · ext j; simp
  · have hdot : realComplexDot ξ (fun i => c * a i) = c * realComplexDot ξ a := by
      unfold realComplexDot; simp only [Fin.sum_univ_three]; ring
    ext j; rw [hdot, lerayProject_smul_vec]; ring

theorem symLeraySymbol_smul_right (ξ : Vec3R) (c : ℂ) (a b : Vec3C) :
    symLeraySymbol ξ a (fun i => c * b i) = fun i => c * symLeraySymbol ξ a b i := by
  rw [symLeraySymbol_comm, symLeraySymbol_smul_left]
  ext i; rw [congrFun (symLeraySymbol_comm ξ b a) i]

theorem symLeraySymbol_neg_freq (ξ : Vec3R) (a b : Vec3C) :
    symLeraySymbol (-ξ) a b = -symLeraySymbol ξ a b := by
  unfold symLeraySymbol
  rw [vecNorm_neg, lerayProject_neg_freq, lerayProject_neg_freq]
  have hda : realComplexDot (-ξ) a = -realComplexDot ξ a := by
    unfold realComplexDot; simp [Finset.sum_neg_distrib]
  have hdb : realComplexDot (-ξ) b = -realComplexDot ξ b := by
    unfold realComplexDot; simp [Finset.sum_neg_distrib]
  rw [hda, hdb]
  split_ifs with h0
  · simp
  · ext j; simp; ring

theorem symLeraySymbol_smul_freq_pos {r : ℝ} (hr : 0 < r) (ξ : Vec3R) (a b : Vec3C) :
    symLeraySymbol (fun i => r * ξ i) a b = symLeraySymbol ξ a b := by
  unfold symLeraySymbol
  rw [vecNorm_smul_pos hr, lerayProject_smul_freq_pos hr, lerayProject_smul_freq_pos hr]
  have hda : realComplexDot (fun i => r * ξ i) a = (r : ℂ) * realComplexDot ξ a := by
    unfold realComplexDot; simp only [Fin.sum_univ_three]; push_cast; ring
  have hdb : realComplexDot (fun i => r * ξ i) b = (r : ℂ) * realComplexDot ξ b := by
    unfold realComplexDot; simp only [Fin.sum_univ_three]; push_cast; ring
  rw [hda, hdb]
  have hiff : r * vecNorm ξ = 0 ↔ vecNorm ξ = 0 := mul_eq_zero_iff_left (ne_of_gt hr)
  by_cases h0 : vecNorm ξ = 0
  · simp [h0]
  · have hm0 : r * vecNorm ξ ≠ 0 := mul_ne_zero (ne_of_gt hr) h0
    simp only [hm0, h0, ↓reduceIte]
    ext j
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
    have hnC : (vecNorm ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
    push_cast; field_simp [hrC, hnC]

theorem symLeraySymbol_conjVec (ξ : Vec3R) (a b : Vec3C) :
    symLeraySymbol ξ (conjVec a) (conjVec b) = conjVec (symLeraySymbol ξ a b) := by
  unfold symLeraySymbol
  split_ifs with h0
  · ext j; simp [conjVec]
  · rw [lerayProject_conjVec, lerayProject_conjVec]
    have hda : realComplexDot ξ (conjVec a) = starRingEnd ℂ (realComplexDot ξ a) := by
      unfold realComplexDot conjVec; simp [Complex.conj_ofReal]
    have hdb : realComplexDot ξ (conjVec b) = starRingEnd ℂ (realComplexDot ξ b) := by
      unfold realComplexDot conjVec; simp [Complex.conj_ofReal]
    rw [hda, hdb]
    ext j; unfold conjVec
    have hc : starRingEnd ℂ ((1 / (2 * vecNorm ξ) : ℝ) : ℂ) = ((1 / (2 * vecNorm ξ) : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    rw [map_mul, hc, map_add, map_mul, map_mul]

private theorem conjVec_conjVec (a : Vec3C) : conjVec (conjVec a) = a := by
  ext i; simp [conjVec]

private theorem pairedLerayKernel_comm (p q : Vec3R) (a b : Vec3C) :
    pairedLerayKernel p q a b = pairedLerayKernel q p b a := by
  unfold pairedLerayKernel
  have h1 : p + q = q + p := add_comm p q
  have h2 : cVecNorm (symLeraySymbol (p - q) a (conjVec b)) =
      cVecNorm (symLeraySymbol (q - p) b (conjVec a)) := by
    have hsub : q - p = -(p - q) := by ext i; simp
    rw [hsub, symLeraySymbol_neg_freq]
    have hneg : ∀ w : Vec3C, cVecNorm (-w) = cVecNorm w := by
      intro w
      have hw : (-w) = fun j => (-1 : ℂ) * w j := by ext j; simp
      rw [hw, cVecNorm_smul]; simp
    rw [hneg, symLeraySymbol_comm (p - q) b (conjVec a)]
    have hconj : symLeraySymbol (p - q) (conjVec a) b =
        conjVec (symLeraySymbol (p - q) a (conjVec b)) := by
      conv_lhs => rw [← conjVec_conjVec b]
      exact symLeraySymbol_conjVec (p - q) a (conjVec b)
    rw [hconj, cVecNorm_conjVec]
  rw [h1, symLeraySymbol_comm (q + p) a b, h2]

private theorem pairedLerayKernel_neg_right (p q : Vec3R) (a b : Vec3C) :
    pairedLerayKernel p (-q) a (conjVec b) = pairedLerayKernel p q a b := by
  unfold pairedLerayKernel
  have h1 : p + -q = p - q := rfl
  have h2 : p - -q = p + q := by ext i; simp
  rw [h1, h2, conjVec_conjVec]; ring

private theorem pairedLerayKernel_smul_freq_pos {r : ℝ} (hr : 0 < r) (p q : Vec3R) (a b : Vec3C) :
    pairedLerayKernel (fun i => r * p i) (fun i => r * q i) a b = pairedLerayKernel p q a b := by
  unfold pairedLerayKernel
  have hp : ((fun i => r * p i) + (fun i => r * q i)) = fun i => r * (p + q) i := by
    ext i; simp [mul_add]
  have hm : ((fun i => r * p i) - (fun i => r * q i)) = fun i => r * (p - q) i := by
    ext i; simp [mul_sub]
  rw [hp, hm, symLeraySymbol_smul_freq_pos hr, symLeraySymbol_smul_freq_pos hr]

private theorem solenoidalDualTensor_smul_freq_pos {r : ℝ} (hr : 0 < r)
    (p : Vec3R) (a : Vec3C) (i j : Fin 3) :
    solenoidalDualTensor (fun k => r * p k) a i j = solenoidalDualTensor p a i j := by
  unfold solenoidalDualTensor
  rw [vecNorm_smul_pos hr]
  have hiff : r * vecNorm p = 0 ↔ vecNorm p = 0 := mul_eq_zero_iff_left (ne_of_gt hr)
  by_cases h0 : vecNorm p = 0 ∨ cVecNorm a = 0
  · have h0' : r * vecNorm p = 0 ∨ cVecNorm a = 0 := h0.imp hiff.mpr id
    simp only [h0', h0, ↓reduceIte]
  · have h0' : ¬ (r * vecNorm p = 0 ∨ cVecNorm a = 0) := fun h => h0 (h.imp hiff.mp id)
    simp only [h0', h0, ↓reduceIte]
    rw [mul_div_mul_left _ _ (ne_of_gt hr), mul_div_mul_left _ _ (ne_of_gt hr)]

private theorem solenoidalDualTensor_neg_conj (p : Vec3R) (a : Vec3C) (i j : Fin 3) :
    solenoidalDualTensor (-p) (conjVec a) i j = solenoidalDualTensor p a i j := by
  unfold solenoidalDualTensor
  rw [vecNorm_neg, cVecNorm_conjVec]
  by_cases h0 : vecNorm p = 0 ∨ cVecNorm a = 0
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte, Pi.neg_apply, conjVec, neg_div]
    have hre : ((starRingEnd ℂ (a i) / (cVecNorm a : ℂ)) *
        starRingEnd ℂ (starRingEnd ℂ (a j) / (cVecNorm a : ℂ))).re =
        ((a i / (cVecNorm a : ℂ)) * starRingEnd ℂ (a j / (cVecNorm a : ℂ))).re := by
      have : (starRingEnd ℂ (a i) / (cVecNorm a : ℂ)) *
          starRingEnd ℂ (starRingEnd ℂ (a j) / (cVecNorm a : ℂ)) =
          starRingEnd ℂ ((a i / (cVecNorm a : ℂ)) * starRingEnd ℂ (a j / (cVecNorm a : ℂ))) := by
        simp [Complex.conj_ofReal]
      rw [this, Complex.conj_re]
    rw [hre]; ring

private theorem solenoidalDualTensor_smul_amp_pos {r : ℝ} (hr : 0 < r)
    (p : Vec3R) (a : Vec3C) (i j : Fin 3) :
    solenoidalDualTensor p (fun k => (r : ℂ) * a k) i j = solenoidalDualTensor p a i j := by
  unfold solenoidalDualTensor
  have hnorm : cVecNorm (fun k => (r : ℂ) * a k) = r * cVecNorm a := by
    rw [cVecNorm_smul, Complex.norm_of_nonneg (le_of_lt hr)]
  rw [hnorm]
  have hiff : r * cVecNorm a = 0 ↔ cVecNorm a = 0 := mul_eq_zero_iff_left (ne_of_gt hr)
  by_cases h0 : vecNorm p = 0 ∨ cVecNorm a = 0
  · have h0' : vecNorm p = 0 ∨ r * cVecNorm a = 0 := h0.imp id hiff.mpr
    simp only [h0', h0, ↓reduceIte]
  · have h0' : ¬ (vecNorm p = 0 ∨ r * cVecNorm a = 0) := fun h => h0 (h.imp id hiff.mp)
    simp only [h0', h0, ↓reduceIte]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
    push_cast
    rw [mul_div_mul_left _ _ hrC, mul_div_mul_left _ _ hrC]

private theorem dualTensorPairing_comm (p q : Vec3R) (a b : Vec3C) :
    dualTensorPairing p q a b = dualTensorPairing q p b a := by
  unfold dualTensorPairing
  congr 1; ext i; congr 1; ext j; ring

private theorem dualTensorPairing_smul_freq_pos {r : ℝ} (hr : 0 < r) (p q : Vec3R) (a b : Vec3C) :
    dualTensorPairing (fun i => r * p i) (fun i => r * q i) a b = dualTensorPairing p q a b := by
  unfold dualTensorPairing
  simp [solenoidalDualTensor_smul_freq_pos hr]

private theorem dualTensorPairing_neg_right (p q : Vec3R) (a b : Vec3C) :
    dualTensorPairing p (-q) a (conjVec b) = dualTensorPairing p q a b := by
  unfold dualTensorPairing
  simp [solenoidalDualTensor_neg_conj]

private theorem freqRatioWeight_comm (p q : Vec3R) :
    freqRatioWeight p q = freqRatioWeight q p := by
  unfold freqRatioWeight; ring

private theorem freqRatioWeight_neg_right (p q : Vec3R) :
    freqRatioWeight p (-q) = freqRatioWeight p q := by
  unfold freqRatioWeight; rw [vecNorm_neg]

private theorem freqRatioWeight_smul_pos {r : ℝ} (hr : 0 < r) (p q : Vec3R) :
    freqRatioWeight (fun i => r * p i) (fun i => r * q i) = freqRatioWeight p q := by
  unfold freqRatioWeight
  rw [vecNorm_smul_pos hr, vecNorm_smul_pos hr,
    mul_div_mul_left _ _ (ne_of_gt hr), mul_div_mul_left _ _ (ne_of_gt hr)]

private theorem one_le_freqRatioWeight {p q : Vec3R} (hp : p ≠ 0) (hq : q ≠ 0) :
    1 ≤ freqRatioWeight p q := by
  have hp_pos : 0 < vecNorm p := (vecNorm_pos_iff p).mpr hp
  have hq_pos : 0 < vecNorm q := (vecNorm_pos_iff q).mpr hq
  unfold freqRatioWeight
  have hdiff : (1 / 2 : ℝ) * (vecNorm p / vecNorm q + vecNorm q / vecNorm p) - 1 =
      (vecNorm p - vecNorm q) ^ 2 / (2 * vecNorm p * vecNorm q) := by
    field_simp [ne_of_gt hp_pos, ne_of_gt hq_pos]; ring
  have hnn : 0 ≤ (vecNorm p - vecNorm q) ^ 2 / (2 * vecNorm p * vecNorm q) := by positivity
  linarith

/-! ### Adapted 3D Orthonormal Frame Reduction to `reduced_solenoidal_bound_11_32` -/

private theorem unit_normalized_solenoidal_bound_11_32 {p q : Vec3R} {a b : Vec3C}
    (hp : vecNorm p = 1) (hq_pos : 0 < vecNorm q) (hq1 : vecNorm q ≤ 1)
    (hpq_nn : 0 ≤ vecDot p q)
    (ha : cVecNorm a = 1) (hb : cVecNorm b = 1)
    (hpa : realComplexDot p a = 0) (hqb : realComplexDot q b = 0) :
    pairedLerayKernel p q a b + dualTensorPairing p q a b ≤
      (11 / 32 : ℝ) * freqRatioWeight p q := by
  set ρ : ℝ := vecNorm q
  have hρ_ne : ρ ≠ 0 := ne_of_gt hq_pos
  have hp_ne : p ≠ 0 := (vecNorm_pos_iff p).mp (by linarith)
  have hq_ne : q ≠ 0 := (vecNorm_pos_iff q).mp hq_pos
  have hp_sq : vecNormSq p = 1 := by
    have := vecNorm_sq p; rw [hp, one_pow] at this; exact this.symm
  have ha_sq : cVecNormSq a = 1 := by
    have := cVecNorm_sq a; rw [ha, one_pow] at this; exact this.symm
  have hb_sq : cVecNormSq b = 1 := by
    have := cVecNorm_sq b; rw [hb, one_pow] at this; exact this.symm
  set qhat : Vec3R := fun i => (1 / ρ) * q i
  have hq_eq_qhat : q = fun i => ρ * qhat i := by
    ext i; dsimp [qhat]; field_simp [hρ_ne]
  have hqhat_norm : vecNorm qhat = 1 := by
    rw [vecNorm_smul_pos (one_div_pos.mpr hq_pos)]
    change (1 / ρ) * ρ = 1; exact one_div_mul_cancel hρ_ne
  have hqhat_sq : vecNormSq qhat = 1 := by
    have := vecNorm_sq qhat; rw [hqhat_norm, one_pow] at this; exact this.symm
  have hqhat_b : realComplexDot qhat b = 0 := by
    have : realComplexDot qhat b = ((1 / ρ : ℝ) : ℂ) * realComplexDot q b := by
      unfold realComplexDot; dsimp [qhat]; simp only [Fin.sum_univ_three]; push_cast; ring
    rw [this, hqb, mul_zero]
  set c : ℝ := vecDot p qhat
  have hc0 : 0 ≤ c := by
    have : c = (1 / ρ) * vecDot p q := by
      unfold vecDot; dsimp [c, vecDot, qhat]; simp only [Fin.sum_univ_three]; ring
    rw [this]; exact mul_nonneg (by positivity) hpq_nn
  have hc1 : c ≤ 1 := by
    have habs := vecDot_abs_le p qhat
    rw [hp, hqhat_norm, mul_one, abs_of_nonneg hc0] at habs
    exact habs
  have hW_eq : freqRatioWeight p q = (ρ + 1 / ρ) / 2 := by
    unfold freqRatioWeight; rw [hp]; dsimp [ρ]; ring
  have htr_qhat : dualTensorPairing p q a b = dualTensorPairing p qhat a b := by
    rw [hq_eq_qhat]
    unfold dualTensorPairing
    simp [solenoidalDualTensor_smul_freq_pos hq_pos]
  by_cases hc_eq1 : c = 1
  · -- Collinear subcase c = 1: qhat = p, so q = ρ • p and pairedLerayKernel p q a b = 0
    have hqhat_p_sq : vecNormSq (qhat - p) = 0 := by
      have : vecNormSq (qhat - p) = vecNormSq qhat + vecNormSq p - 2 * vecDot p qhat := by
        unfold vecNormSq vecDot; simp only [Pi.sub_apply, Fin.sum_univ_three]; ring
      rw [this, hqhat_sq, hp_sq]; change 1 + 1 - 2 * c = 0; rw [hc_eq1]; ring
    have hqhat_eq_p : qhat = p := sub_eq_zero.mp ((vecNormSq_eq_zero_iff (qhat - p)).mp hqhat_p_sq)
    have hpb : realComplexDot p b = 0 := by rw [← hqhat_eq_p]; exact hqhat_b
    have hp_bbar : realComplexDot p (conjVec b) = 0 := by
      have : realComplexDot p (conjVec b) = starRingEnd ℂ (realComplexDot p b) := by
        unfold realComplexDot conjVec; simp [Complex.conj_ofReal]
      rw [this, hpb, map_zero]
    have hsym_col : ∀ (t : ℝ) (v : Vec3C), realComplexDot p v = 0 →
        symLeraySymbol (fun i => t * p i) a v = 0 := by
      intro t v hpv
      unfold symLeraySymbol
      split_ifs with h0
      · rfl
      · have hda : realComplexDot (fun i => t * p i) a = (t : ℂ) * realComplexDot p a := by
          unfold realComplexDot; simp only [Fin.sum_univ_three]; push_cast; ring
        have hdv : realComplexDot (fun i => t * p i) v = (t : ℂ) * realComplexDot p v := by
          unfold realComplexDot; simp only [Fin.sum_univ_three]; push_cast; ring
        rw [hda, hpa, hdv, hpv, mul_zero]; ext j; simp
    have hpq_add : p + q = fun i => (1 + ρ) * p i := by
      rw [hq_eq_qhat, hqhat_eq_p]; ext i; simp [add_mul]
    have hpq_sub : p - q = fun i => (1 - ρ) * p i := by
      rw [hq_eq_qhat, hqhat_eq_p]; ext i; simp [sub_mul]
    have hH0 : pairedLerayKernel p q a b = 0 := by
      unfold pairedLerayKernel
      rw [hpq_add, hpq_sub, hsym_col (1 + ρ) b hpb, hsym_col (1 - ρ) (conjVec b) hp_bbar]
      simp [cVecNorm, cVecNormSq]
    rw [hH0, zero_add, htr_qhat, hqhat_eq_p]
    rw [dualTensorPairing_unit hp hp ha hb]
    have hpp : vecDot p p = 1 := hp_sq
    rw [hpp, hpa, hpb, Complex.normSq_zero]
    have hherm_le : Complex.normSq (cHermDot a b) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      have h1 := cHermDot_norm_le a b
      rw [ha, hb, mul_one] at h1
      simpa only [sq, one_mul] using mul_self_le_mul_self (norm_nonneg _) h1
    have hbil_le : Complex.normSq (cBilDot a b) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      have h1 := cBilDot_norm_le a b
      rw [ha, hb, mul_one] at h1
      simpa only [sq, one_mul] using mul_self_le_mul_self (norm_nonneg _) h1
    have hW1 : 1 ≤ freqRatioWeight p q := one_le_freqRatioWeight hp_ne hq_ne
    linarith
  · -- Non-collinear subcase 0 ≤ c < 1: construct adapted 3D orthonormal frame (e1, e2, e3)
    have hc_lt1 : c < 1 := lt_of_le_of_ne hc1 hc_eq1
    have hsTh2_pos : 0 < 1 - c ^ 2 := by
      have : c ^ 2 < 1 ^ 2 := by
        nlinarith [mul_self_lt_mul_self hc0 hc_lt1]
      linarith
    set s : ℝ := Real.sqrt (1 - c ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hsTh2_pos
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (le_of_lt hsTh2_pos)
    set e1 : Vec3R := p
    set e2 : Vec3R := fun i => (qhat i - c * e1 i) / s
    have he1_sq : vecNormSq e1 = 1 := hp_sq
    have he12 : vecDot e1 e2 = 0 := by
      have : vecDot e1 e2 = (vecDot p qhat - c * vecNormSq p) / s := by
        unfold vecNormSq vecDot; dsimp [e1, e2]; simp only [Fin.sum_univ_three]; ring
      rw [this, hp_sq]; change (c - c * 1) / s = 0; simp
    have he2_sq : vecNormSq e2 = 1 := by
      have : vecNormSq e2 = (vecNormSq qhat - 2 * c * vecDot p qhat + c ^ 2 * vecNormSq p) / s ^ 2 := by
        unfold vecNormSq vecDot; dsimp [e1, e2]; simp only [Fin.sum_univ_three]; ring
      rw [this, hqhat_sq, hp_sq]; change (1 - 2 * c * c + c ^ 2 * 1) / s ^ 2 = 1
      rw [hs_sq]; field_simp [ne_of_gt hsTh2_pos]; ring
    obtain ⟨he3_sq, he13, he23, _⟩ := cross3_orthonormal he1_sq he2_sq he12
    set e3 : Vec3R := cross3 e1 e2
    have hqhat_frame : qhat = fun i => c * e1 i + s * e2 i + 0 * e3 i := by
      ext i; dsimp [e2]; field_simp [hs_ne]; ring
    have hp_frame : p = fun i => 1 * e1 i + 0 * e2 i + 0 * e3 i := by
      ext i; dsimp [e1]; ring
    have hq_frame : q = fun i => (ρ * c) * e1 i + (ρ * s) * e2 i + 0 * e3 i := by
      rw [hq_eq_qhat, hqhat_frame]; ext i; ring
    -- Rotated orthonormal basis (qhat, f2, e3) in the (e1, e2) plane
    set f2 : Vec3R := fun i => -s * e1 i + c * e2 i
    have hf2_sq : vecNormSq f2 = 1 := by
      have : f2 = fun i => (-s) * e1 i + c * e2 i + 0 * e3 i := by ext i; dsimp [f2]; ring
      rw [this, vecNormSq_combo he1_sq he2_sq he3_sq he12 he13 he23]
      linear_combination hs_sq
    have hqf2 : vecDot qhat f2 = 0 := by
      have : vecDot qhat f2 = -c * s * vecNormSq e1 + (c ^ 2 - s ^ 2) * vecDot e1 e2 +
          c * s * vecNormSq e2 := by
        rw [hqhat_frame]; unfold vecNormSq vecDot; dsimp [f2]; simp only [Fin.sum_univ_three]; ring
      rw [this, he1_sq, he2_sq, he12]; ring
    have hcross_qf2 : cross3 qhat f2 = e3 := by
      have hc2s2 : c ^ 2 + s ^ 2 = 1 := by linear_combination hs_sq
      have h0 : cross3 qhat f2 0 = e3 0 := by
        rw [hqhat_frame]; dsimp [f2, e3, cross3]
        linear_combination (e1 1 * e2 2 - e1 2 * e2 1) * hc2s2
      have h1 : cross3 qhat f2 1 = e3 1 := by
        rw [hqhat_frame]; dsimp [f2, e3, cross3]
        linear_combination (e1 2 * e2 0 - e1 0 * e2 2) * hc2s2
      have h2 : cross3 qhat f2 2 = e3 2 := by
        rw [hqhat_frame]; dsimp [f2, e3, cross3]
        linear_combination (e1 0 * e2 1 - e1 1 * e2 0) * hc2s2
      ext i; fin_cases i <;> assumption
    -- Expand divergence-free unit vectors a and b in the orthonormal frames
    set a2 : ℂ := realComplexDot e2 a
    set a3 : ℂ := realComplexDot e3 a
    have ha_frame : a = fun i => 0 * (e1 i : ℂ) + a2 * (e2 i : ℂ) + a3 * (e3 i : ℂ) := by
      have hexp := complex_expand_orthonormal he1_sq he2_sq he12 a
      dsimp only at hexp
      change a = fun i => realComplexDot e1 a * (e1 i : ℂ) + a2 * (e2 i : ℂ) + a3 * (e3 i : ℂ) at hexp
      have he1a : realComplexDot e1 a = 0 := hpa
      rw [he1a] at hexp; exact hexp
    set b2 : ℂ := realComplexDot f2 b
    set b3 : ℂ := realComplexDot e3 b
    have hb_frame : b = fun i =>
        (-(s : ℂ) * b2) * (e1 i : ℂ) + ((c : ℂ) * b2) * (e2 i : ℂ) + b3 * (e3 i : ℂ) := by
      have hexp := complex_expand_orthonormal hqhat_sq hf2_sq hqf2 b
      dsimp only at hexp
      rw [hcross_qf2, hqhat_b] at hexp
      ext i
      have hi := congrFun hexp i
      rw [hqhat_frame] at hi
      dsimp [f2] at hi
      push_cast at hi ⊢
      linear_combination hi
    have hbbar_frame : conjVec b = fun i =>
        (-(s : ℂ) * starRingEnd ℂ b2) * (e1 i : ℂ) +
        ((c : ℂ) * starRingEnd ℂ b2) * (e2 i : ℂ) +
        starRingEnd ℂ b3 * (e3 i : ℂ) := by
      ext i; unfold conjVec; rw [hb_frame]; simp [Complex.conj_ofReal]
    -- Polarization energy weights X, Y ∈ [0, 1] and phase invariants T, S
    set X : ℝ := Complex.normSq a2
    set Y : ℝ := Complex.normSq b2
    have hX0 : 0 ≤ X := Complex.normSq_nonneg a2
    have hY0 : 0 ≤ Y := Complex.normSq_nonneg b2
    have hX_sum : X + Complex.normSq a3 = 1 := by
      have h1 : cVecNormSq a = Complex.normSq (0 : ℂ) + X + Complex.normSq a3 := by
        conv_lhs => rw [ha_frame]
        exact cVecNormSq_combo he1_sq he2_sq he3_sq he12 he13 he23 0 a2 a3
      rw [ha_sq, Complex.normSq_zero, zero_add] at h1; exact h1.symm
    have hY_sum : Y + Complex.normSq b3 = 1 := by
      have h1 : cVecNormSq b =
          Complex.normSq (-(s : ℂ) * b2) + Complex.normSq ((c : ℂ) * b2) + Complex.normSq b3 := by
        conv_lhs => rw [hb_frame]
        exact cVecNormSq_combo he1_sq he2_sq he3_sq he12 he13 he23 _ _ _
      rw [hb_sq] at h1
      have hsc : Complex.normSq (-(s : ℂ) * b2) + Complex.normSq ((c : ℂ) * b2) = Y := by
        simp only [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofReal]
        dsimp [Y]; linear_combination Y * hs_sq
      linarith
    have hX1 : X ≤ 1 := by linarith [Complex.normSq_nonneg a3]
    have hY1 : Y ≤ 1 := by linarith [Complex.normSq_nonneg b3]
    have ha3_normSq : Complex.normSq a3 = 1 - X := by linarith
    have hb3_normSq : Complex.normSq b3 = 1 - Y := by linarith
    set uC : ℂ := a2 * starRingEnd ℂ a3
    set vC : ℂ := b2 * starRingEnd ℂ b3
    set T : ℝ := uC.re * vC.re
    set S : ℝ := -uC.im * vC.im
    set G : ℝ := Real.sqrt (X * (1 - X) * Y * (1 - Y))
    have hG_nn : 0 ≤ G := Real.sqrt_nonneg _
    have hTS_sq : (|T| + |S|) ^ 2 ≤ G ^ 2 := by
      have hG2 : G ^ 2 = Complex.normSq uC * Complex.normSq vC := by
        have hnn : 0 ≤ X * (1 - X) * Y * (1 - Y) :=
          mul_nonneg (mul_nonneg (mul_nonneg hX0 (by linarith)) hY0) (by linarith)
        rw [Real.sq_sqrt hnn]
        dsimp [uC, vC]
        simp only [Complex.normSq_mul, Complex.normSq_conj]
        change X * (1 - X) * Y * (1 - Y) = (X * Complex.normSq a3) * (Y * Complex.normSq b3)
        rw [ha3_normSq, hb3_normSq]; ring
      rw [hG2]
      have hT_abs : |T| = |uC.re| * |vC.re| := abs_mul uC.re vC.re
      have hS_abs : |S| = |uC.im| * |vC.im| := by
        dsimp [S]; rw [abs_mul, abs_neg]
      rw [hT_abs, hS_abs, Complex.normSq_apply uC, Complex.normSq_apply vC]
      have hid : (uC.re * uC.re + uC.im * uC.im) * (vC.re * vC.re + vC.im * vC.im) -
          (|uC.re| * |vC.re| + |uC.im| * |vC.im|) ^ 2 =
          (|uC.re| * |vC.im| - |uC.im| * |vC.re|) ^ 2 := by
        have hu_abs : uC.re * uC.re + uC.im * uC.im = |uC.re| ^ 2 + |uC.im| ^ 2 := by
          rw [sq_abs, sq_abs]; ring
        have hv_abs : vC.re * vC.re + vC.im * vC.im = |vC.re| ^ 2 + |vC.im| ^ 2 := by
          rw [sq_abs, sq_abs]; ring
        rw [hu_abs, hv_abs]; ring
      have hsq_nn := sq_nonneg (|uC.re| * |vC.im| - |uC.im| * |vC.re|)
      linarith
    have hTS_le : |T| + |S| ≤ G :=
      (sq_le_sq₀ (by positivity) hG_nn).mp hTS_sq
    set τ : ℝ := if G = 0 then 0 else T / G
    set σ : ℝ := if G = 0 then 0 else S / G
    have hτσ_abs : |τ| + |σ| ≤ 1 := by
      dsimp [τ, σ]
      split_ifs with hG0
      · norm_num
      · have hG_pos : 0 < G := lt_of_le_of_ne hG_nn (Ne.symm hG0)
        rw [abs_div, abs_div, abs_of_pos hG_pos, ← add_div, div_le_one hG_pos]
        exact hTS_le
    have hτG : τ * G = T := by
      dsimp [τ]
      split_ifs with hG0
      · rw [hG0, mul_zero]
        have : |T| + |S| ≤ 0 := by rwa [hG0] at hTS_le
        have hT0 : |T| = 0 := le_antisymm (by linarith [abs_nonneg S]) (abs_nonneg T)
        exact (abs_eq_zero.mp hT0).symm
      · exact div_mul_cancel₀ T hG0
    have hσG : σ * G = S := by
      dsimp [σ]
      split_ifs with hG0
      · rw [hG0, mul_zero]
        have : |T| + |S| ≤ 0 := by rwa [hG0] at hTS_le
        have hS0 : |S| = 0 := le_antisymm (by linarith [abs_nonneg T]) (abs_nonneg S)
        exact (abs_eq_zero.mp hS0).symm
      · exact div_mul_cancel₀ S hG0
    -- Identify 4 * cVecNormSq (symLeraySymbol (p + q) a b) = qPlusKernel ρ c X Y τ σ
    have hpq_plus_frame : p + q = fun i => (1 + ρ * c) * e1 i + (ρ * s) * e2 i + 0 * e3 i := by
      ext i; change p i + q i = _; rw [hp_frame, hq_frame]; dsimp only; ring
    set hp2 : ℝ := 1 + ρ ^ 2 + 2 * ρ * c
    have hhp2_pos : 0 < hp2 := by dsimp [hp2]; positivity
    have hpq_plus_sq : vecNormSq (p + q) = hp2 := by
      rw [hpq_plus_frame, vecNormSq_combo he1_sq he2_sq he3_sq he12 he13 he23]
      dsimp [hp2]; linear_combination ρ ^ 2 * hs_sq
    have hpq_plus_ne : p + q ≠ 0 := fun h0 => by
      rw [(vecNormSq_eq_zero_iff _).mpr h0] at hpq_plus_sq; linarith
    have hpq_plus_norm_ne : vecNorm (p + q) ≠ 0 :=
      ne_of_gt ((vecNorm_pos_iff _).mpr hpq_plus_ne)
    have hQp_id : 4 * cVecNormSq (symLeraySymbol (p + q) a b) =
        qPlusKernel ρ c X Y τ σ := by
      rw [symLeraySymbol_normSq_unit hpq_plus_ne ha_sq hb_sq]
      set r_p := vecNorm (p + q)
      have hrp_sq : r_p ^ 2 = hp2 := by rw [vecNorm_sq, hpq_plus_sq]
      have hep_frame : (fun j => (p + q) j / r_p) =
          fun j => ((1 + ρ * c) / r_p) * e1 j + ((ρ * s) / r_p) * e2 j + 0 * e3 j := by
        ext j; rw [hpq_plus_frame]; dsimp only; field_simp [hpq_plus_norm_ne]; ring
      have hα_p : realComplexDot (fun j => (p + q) j / r_p) a =
          (((ρ * s) / r_p : ℝ) : ℂ) * a2 := by
        rw [hep_frame]; conv_lhs => rw [ha_frame]
        rw [realComplexDot_combo he1_sq he2_sq he3_sq he12 he13 he23]; push_cast; ring
      have hβ_p : realComplexDot (fun j => (p + q) j / r_p) b =
          (((-s) / r_p : ℝ) : ℂ) * b2 := by
        rw [hep_frame]; conv_lhs => rw [hb_frame]
        rw [realComplexDot_combo he1_sq he2_sq he3_sq he12 he13 he23]; push_cast; ring
      have hba_p : cHermDot b a = (c : ℂ) * b2 * starRingEnd ℂ a2 + b3 * starRingEnd ℂ a3 := by
        conv_lhs => rw [hb_frame, ha_frame]
        rw [cHermDot_combo he1_sq he2_sq he3_sq he12 he13 he23]
        simp
      rw [hα_p, hβ_p, hba_p]
      have hns_α : Complex.normSq ((((ρ * s) / r_p : ℝ) : ℂ) * a2) =
          (ρ ^ 2 * (1 - c ^ 2) / hp2) * X := by
        rw [Complex.normSq_mul, Complex.normSq_ofReal]
        dsimp [X]; rw [div_mul_div_comm, ← sq, ← sq, hrp_sq]; ring_nf; rw [hs_sq]; ring
      have hns_β : Complex.normSq ((((-s) / r_p : ℝ) : ℂ) * b2) =
          ((1 - c ^ 2) / hp2) * Y := by
        rw [Complex.normSq_mul, Complex.normSq_ofReal]
        dsimp [Y]; rw [div_mul_div_comm, ← sq, ← sq, hrp_sq]; ring_nf; rw [hs_sq]; ring
      have hcross_p : (((((ρ * s) / r_p : ℝ) : ℂ) * a2) *
          starRingEnd ℂ ((((-s) / r_p : ℝ) : ℂ) * b2) *
          ((c : ℂ) * b2 * starRingEnd ℂ a2 + b3 * starRingEnd ℂ a3)).re =
          -(ρ * (1 - c ^ 2) / hp2) * (c * X * Y + T - S) := by
        have hprod : ((((ρ * s) / r_p : ℝ) : ℂ) * a2) *
            starRingEnd ℂ ((((-s) / r_p : ℝ) : ℂ) * b2) *
            ((c : ℂ) * b2 * starRingEnd ℂ a2 + b3 * starRingEnd ℂ a3) =
            ((-(ρ * s ^ 2 / r_p ^ 2) : ℝ) : ℂ) *
              ((c : ℂ) * (a2 * starRingEnd ℂ a2) * (b2 * starRingEnd ℂ b2) +
                uC * starRingEnd ℂ vC) := by
          dsimp [uC, vC]; simp only [map_mul, RingHomCompTriple.comp_apply,
            RingHom.id_apply, Complex.conj_ofReal]; push_cast; ring
        rw [hprod, hs_sq, hrp_sq, Complex.mul_conj, Complex.mul_conj]
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.conj_re, Complex.conj_im]
        dsimp [X, Y, T, S]; ring
      rw [hns_α, hns_β, hcross_p]
      unfold qPlusKernel
      dsimp only
      change _ = ((1 - ρ ^ 2) ^ 2 * (1 - c ^ 2) / hp2 ^ 2) * (X * Y) +
        ((1 - c ^ 2) / hp2) * (ρ ^ 2 * X * (1 - Y) + (1 - X) * Y + 2 * ρ * (-τ + σ) * G)
      have hts : 2 * ρ * (-τ + σ) * G = 2 * ρ * (-T + S) := by
        linear_combination 2 * ρ * (-hτG + hσG)
      rw [hts]
      field_simp [ne_of_gt hhp2_pos]; ring
    -- Identify 4 * cVecNormSq (symLeraySymbol (p - q) a (conjVec b)) = qMinusKernel ρ c X Y τ σ
    have hpq_minus_frame : p - q = fun i => (1 - ρ * c) * e1 i + (-ρ * s) * e2 i + 0 * e3 i := by
      ext i; change p i - q i = _; rw [hp_frame, hq_frame]; dsimp only; ring
    set hm2 : ℝ := (1 - ρ) ^ 2 + 2 * ρ * (1 - c)
    have hhm2_pos : 0 < hm2 := by
      dsimp [hm2]
      have : 0 < 2 * ρ * (1 - c) := mul_pos (by positivity) (by linarith)
      linarith [sq_nonneg (1 - ρ)]
    have hhm2_ne : hm2 ≠ 0 := ne_of_gt hhm2_pos
    have hpq_minus_sq : vecNormSq (p - q) = hm2 := by
      rw [hpq_minus_frame, vecNormSq_combo he1_sq he2_sq he3_sq he12 he13 he23]
      dsimp [hm2]; linear_combination ρ ^ 2 * hs_sq
    have hpq_minus_ne : p - q ≠ 0 := fun h0 => by
      rw [(vecNormSq_eq_zero_iff _).mpr h0] at hpq_minus_sq; linarith
    have hpq_minus_norm_ne : vecNorm (p - q) ≠ 0 :=
      ne_of_gt ((vecNorm_pos_iff _).mpr hpq_minus_ne)
    have hbbar_sq : cVecNormSq (conjVec b) = 1 := by
      have := cVecNorm_sq (conjVec b)
      rw [cVecNorm_conjVec, hb, one_pow] at this; exact this.symm
    have hQm_id : 4 * cVecNormSq (symLeraySymbol (p - q) a (conjVec b)) =
        qMinusKernel ρ c X Y τ σ := by
      rw [symLeraySymbol_normSq_unit hpq_minus_ne ha_sq hbbar_sq]
      set r_m := vecNorm (p - q)
      have hrm_sq : r_m ^ 2 = hm2 := by rw [vecNorm_sq, hpq_minus_sq]
      have hem_frame : (fun j => (p - q) j / r_m) =
          fun j => ((1 - ρ * c) / r_m) * e1 j + ((-ρ * s) / r_m) * e2 j + 0 * e3 j := by
        ext j; rw [hpq_minus_frame]; dsimp only; field_simp [hpq_minus_norm_ne]; ring
      have hα_m : realComplexDot (fun j => (p - q) j / r_m) a =
          (((-ρ * s) / r_m : ℝ) : ℂ) * a2 := by
        rw [hem_frame]; conv_lhs => rw [ha_frame]
        rw [realComplexDot_combo he1_sq he2_sq he3_sq he12 he13 he23]; push_cast; ring
      have hβ_m : realComplexDot (fun j => (p - q) j / r_m) (conjVec b) =
          (((-s) / r_m : ℝ) : ℂ) * starRingEnd ℂ b2 := by
        rw [hem_frame]; conv_lhs => rw [hbbar_frame]
        rw [realComplexDot_combo he1_sq he2_sq he3_sq he12 he13 he23]; push_cast; ring
      have hba_m : cHermDot (conjVec b) a =
          (c : ℂ) * starRingEnd ℂ b2 * starRingEnd ℂ a2 +
          starRingEnd ℂ b3 * starRingEnd ℂ a3 := by
        conv_lhs => rw [hbbar_frame, ha_frame]
        rw [cHermDot_combo he1_sq he2_sq he3_sq he12 he13 he23]
        simp
      rw [hα_m, hβ_m, hba_m]
      have hns_α : Complex.normSq ((((-ρ * s) / r_m : ℝ) : ℂ) * a2) =
          (ρ ^ 2 * (1 - c ^ 2) / hm2) * X := by
        rw [Complex.normSq_mul, Complex.normSq_ofReal]
        dsimp [X]; rw [div_mul_div_comm, ← sq, ← sq, hrm_sq]; ring_nf; rw [hs_sq]; ring
      have hns_β : Complex.normSq ((((-s) / r_m : ℝ) : ℂ) * starRingEnd ℂ b2) =
          ((1 - c ^ 2) / hm2) * Y := by
        rw [Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_ofReal]
        dsimp [Y]; rw [div_mul_div_comm, ← sq, ← sq, hrm_sq]; ring_nf; rw [hs_sq]; ring
      have hcross_m : (((((-ρ * s) / r_m : ℝ) : ℂ) * a2) *
          starRingEnd ℂ ((((-s) / r_m : ℝ) : ℂ) * starRingEnd ℂ b2) *
          ((c : ℂ) * starRingEnd ℂ b2 * starRingEnd ℂ a2 +
            starRingEnd ℂ b3 * starRingEnd ℂ a3)).re =
          (ρ * (1 - c ^ 2) / hm2) * (c * X * Y + T + S) := by
        have hprod : ((((-ρ * s) / r_m : ℝ) : ℂ) * a2) *
            starRingEnd ℂ ((((-s) / r_m : ℝ) : ℂ) * starRingEnd ℂ b2) *
            ((c : ℂ) * starRingEnd ℂ b2 * starRingEnd ℂ a2 +
              starRingEnd ℂ b3 * starRingEnd ℂ a3) =
            ((ρ * s ^ 2 / r_m ^ 2 : ℝ) : ℂ) *
              ((c : ℂ) * (a2 * starRingEnd ℂ a2) * (b2 * starRingEnd ℂ b2) + uC * vC) := by
          dsimp [uC, vC]; simp only [map_mul, RingHomCompTriple.comp_apply,
            RingHom.id_apply, Complex.conj_ofReal]; push_cast; ring
        rw [hprod, hs_sq, hrm_sq, Complex.mul_conj, Complex.mul_conj]
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
        dsimp [X, Y, T, S]; ring
      rw [hns_α, hns_β, hcross_m]
      unfold qMinusKernel
      have hhm2_raw : (1 - ρ) ^ 2 + 2 * ρ * (1 - c) ≠ 0 := hhm2_ne
      dsimp only
      simp only [hhm2_raw, ↓reduceIte]
      have hm2_def : (1 - ρ) ^ 2 + 2 * ρ * (1 - c) = hm2 := rfl
      have hG_def : Real.sqrt (X * (1 - X) * Y * (1 - Y)) = G := rfl
      rw [hm2_def, hG_def]
      have hts : 2 * ρ * (τ + σ) * G = 2 * ρ * (T + S) := by
        linear_combination 2 * ρ * (hτG + hσG)
      rw [hts]
      field_simp [hhm2_ne]; dsimp [hm2]; ring
    -- Identify dualTensorPairing p q a b = dualTraceKernel c X Y τ
    have htr_id : dualTensorPairing p q a b = dualTraceKernel c X Y τ := by
      rw [htr_qhat, dualTensorPairing_unit hp hqhat_norm ha hb]
      have hpb_val : realComplexDot p b = (-(s : ℂ)) * b2 := by
        conv_lhs => rw [hp_frame, hb_frame]
        rw [realComplexDot_combo he1_sq he2_sq he3_sq he12 he13 he23]; push_cast; ring
      have hqa_val : realComplexDot qhat a = (s : ℂ) * a2 := by
        conv_lhs => rw [hqhat_frame, ha_frame]
        rw [realComplexDot_combo he1_sq he2_sq he3_sq he12 he13 he23]; push_cast; ring
      have hab_herm : cHermDot a b = (c : ℂ) * a2 * starRingEnd ℂ b2 + a3 * starRingEnd ℂ b3 := by
        conv_lhs => rw [ha_frame, hb_frame]
        rw [cHermDot_combo he1_sq he2_sq he3_sq he12 he13 he23]
        simp [Complex.conj_ofReal]; ring
      have hab_bil : cBilDot a b = (c : ℂ) * a2 * b2 + a3 * b3 := by
        conv_lhs => rw [ha_frame, hb_frame]
        rw [cBilDot_combo he1_sq he2_sq he3_sq he12 he13 he23]; ring
      change (9 / 70 : ℝ) ^ 2 * (c ^ 2 - 1 / 3) +
        (9 / 70 : ℝ) * (-29 / 100 : ℝ) *
          (Complex.normSq (realComplexDot p b) + Complex.normSq (realComplexDot qhat a) - 2 / 3) +
        (-29 / 100 : ℝ) ^ 2 *
          ((1 / 2 : ℝ) * (Complex.normSq (cHermDot a b) + Complex.normSq (cBilDot a b)) - 1 / 3) =
        dualTraceKernel c X Y τ
      rw [hpb_val, hqa_val, hab_herm, hab_bil]
      have hns_sum : Complex.normSq (-(s : ℂ) * b2) + Complex.normSq ((s : ℂ) * a2) =
          (1 - c ^ 2) * (X + Y) := by
        simp only [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofReal, ← sq]
        dsimp [X, Y]; rw [hs_sq]; ring
      have hdots_half : (1 / 2 : ℝ) *
          (Complex.normSq ((c : ℂ) * a2 * starRingEnd ℂ b2 + a3 * starRingEnd ℂ b3) +
            Complex.normSq ((c : ℂ) * a2 * b2 + a3 * b3)) =
          c ^ 2 * X * Y + (1 - X) * (1 - Y) + 2 * c * T := by
        have hid : (1 / 2 : ℝ) *
            (Complex.normSq ((c : ℂ) * a2 * starRingEnd ℂ b2 + a3 * starRingEnd ℂ b3) +
              Complex.normSq ((c : ℂ) * a2 * b2 + a3 * b3)) =
            c ^ 2 * Complex.normSq a2 * Complex.normSq b2 +
              Complex.normSq a3 * Complex.normSq b3 + 2 * c * T := by
          dsimp [T, uC, vC]
          simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
            Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
          ring
        rw [hid, ha3_normSq, hb3_normSq]
      rw [hns_sum, hdots_half]
      unfold dualTraceKernel
      dsimp only
      change _ = (9 / 70 : ℝ) ^ 2 * (c ^ 2 - 1 / 3) +
        (9 / 70 : ℝ) * (-29 / 100 : ℝ) * ((1 - c ^ 2) * (X + Y) - 2 / 3) +
        (-29 / 100 : ℝ) ^ 2 * (c ^ 2 * X * Y + (1 - X) * (1 - Y) + 2 * c * G * τ - 1 / 3)
      have hcGτ : 2 * c * G * τ = 2 * c * T := by linear_combination 2 * c * hτG
      rw [hcGτ]
    -- Convert pairedLerayKernel to (1/4)(√qPlusKernel + √qMinusKernel) and invoke Soundness
    have hH_id : pairedLerayKernel p q a b =
        (1 / 4 : ℝ) * (Real.sqrt (qPlusKernel ρ c X Y τ σ) +
          Real.sqrt (qMinusKernel ρ c X Y τ σ)) := by
      unfold pairedLerayKernel cVecNorm
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hs1 : Real.sqrt (qPlusKernel ρ c X Y τ σ) =
          2 * Real.sqrt (cVecNormSq (symLeraySymbol (p + q) a b)) := by
        rw [← hQp_id, Real.sqrt_mul (by norm_num), hsqrt4]
      have hs2 : Real.sqrt (qMinusKernel ρ c X Y τ σ) =
          2 * Real.sqrt (cVecNormSq (symLeraySymbol (p - q) a (conjVec b))) := by
        rw [← hQm_id, Real.sqrt_mul (by norm_num), hsqrt4]
      rw [hs1, hs2]; ring
    rw [hH_id, htr_id, hW_eq]
    exact reduced_solenoidal_bound_11_32 hq_pos hq1 hc0 hc1 hX0 hX1 hY0 hY1 hτσ_abs

/-- **Pointwise 3D Solenoidal Polarization-Direction Tensor Duality Bound (`C_star = 11 / 32`)**:
For all nonzero 3D wavevectors `p, q ∈ ℝ³ \ {0}` and all divergence-free complex velocity
amplitudes `a, b ∈ ℂ³` (`p · a = 0`, `q · b = 0`),
`H(p, q; a, b) + ‖a‖₂ ‖b‖₂ tr(M(p, a) M(q, b)) ≤ (11 / 32) W(p, q) ‖a‖₂ ‖b‖₂`. -/
theorem pointwise_solenoidal_duality_bound_11_32 {p q : Vec3R} {a b : Vec3C}
    (hp : p ≠ 0) (hq : q ≠ 0)
    (hpa : realComplexDot p a = 0) (hqb : realComplexDot q b = 0) :
    pairedLerayKernel p q a b + cVecNorm a * cVecNorm b * dualTensorPairing p q a b ≤
      (11 / 32 : ℝ) * freqRatioWeight p q * cVecNorm a * cVecNorm b := by
  by_cases ha0 : a = 0
  · subst ha0
    have hnorm0 : cVecNorm 0 = 0 := (cVecNorm_eq_zero_iff 0).mpr rfl
    have hH0 : pairedLerayKernel p q 0 b = 0 := by
      unfold pairedLerayKernel
      rw [symLeraySymbol_zero_left, symLeraySymbol_zero_left, hnorm0]; ring
    rw [hH0, hnorm0]; norm_num
  by_cases hb0 : b = 0
  · subst hb0
    have hnorm0 : cVecNorm 0 = 0 := (cVecNorm_eq_zero_iff 0).mpr rfl
    have hc0 : conjVec 0 = 0 := by ext i; simp [conjVec]
    have hH0 : pairedLerayKernel p q a 0 = 0 := by
      unfold pairedLerayKernel
      rw [hc0, symLeraySymbol_zero_right, symLeraySymbol_zero_right, hnorm0]; ring
    rw [hH0, hnorm0]; norm_num
  -- Both amplitudes are nonzero: normalize â = a / ‖a‖₂ and b̂ = b / ‖b‖₂
  have ha_pos : 0 < cVecNorm a :=
    lt_of_le_of_ne (cVecNorm_nonneg a) (Ne.symm (fun h => ha0 ((cVecNorm_eq_zero_iff a).mp h)))
  have hb_pos : 0 < cVecNorm b :=
    lt_of_le_of_ne (cVecNorm_nonneg b) (Ne.symm (fun h => hb0 ((cVecNorm_eq_zero_iff b).mp h)))
  set ra : ℝ := cVecNorm a
  set rb : ℝ := cVecNorm b
  set ahat : Vec3C := fun i => ((1 / ra : ℝ) : ℂ) * a i
  set bhat : Vec3C := fun i => ((1 / rb : ℝ) : ℂ) * b i
  have ha_eq : a = fun i => (ra : ℂ) * ahat i := by
    ext i; dsimp [ahat]; have : (ra : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha_pos)
    push_cast; field_simp [this]
  have hb_eq : b = fun i => (rb : ℂ) * bhat i := by
    ext i; dsimp [bhat]; have : (rb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hb_pos)
    push_cast; field_simp [this]
  have hahat_norm : cVecNorm ahat = 1 := by
    dsimp [ahat]; rw [cVecNorm_smul, Complex.norm_of_nonneg (by positivity)]
    exact one_div_mul_cancel (ne_of_gt ha_pos)
  have hbhat_norm : cVecNorm bhat = 1 := by
    dsimp [bhat]; rw [cVecNorm_smul, Complex.norm_of_nonneg (by positivity)]
    exact one_div_mul_cancel (ne_of_gt hb_pos)
  have hp_ahat : realComplexDot p ahat = 0 := by
    have : realComplexDot p ahat = ((1 / ra : ℝ) : ℂ) * realComplexDot p a := by
      unfold realComplexDot; dsimp [ahat]; simp only [Fin.sum_univ_three]; ring
    rw [this, hpa, mul_zero]
  have hq_bhat : realComplexDot q bhat = 0 := by
    have : realComplexDot q bhat = ((1 / rb : ℝ) : ℂ) * realComplexDot q b := by
      unfold realComplexDot; dsimp [bhat]; simp only [Fin.sum_univ_three]; ring
    rw [this, hqb, mul_zero]
  have hH_scale : pairedLerayKernel p q a b = ra * rb * pairedLerayKernel p q ahat bhat := by
    have hcb : conjVec b = fun i => (rb : ℂ) * (conjVec bhat) i := by
      conv_lhs => rw [hb_eq]
      ext i; unfold conjVec; simp [Complex.conj_ofReal]
    unfold pairedLerayKernel
    rw [hcb]
    conv_lhs =>
      rw [ha_eq, symLeraySymbol_smul_left (p + q), symLeraySymbol_smul_left (p - q)]
      rw [hb_eq, symLeraySymbol_smul_right (p + q), symLeraySymbol_smul_right (p - q)]
    rw [cVecNorm_smul, cVecNorm_smul, cVecNorm_smul, cVecNorm_smul]
    rw [Complex.norm_of_nonneg (le_of_lt ha_pos), Complex.norm_of_nonneg (le_of_lt hb_pos)]
    ring
  have htr_scale : dualTensorPairing p q a b = dualTensorPairing p q ahat bhat := by
    conv_lhs => rw [ha_eq, hb_eq]
    unfold dualTensorPairing
    simp [solenoidalDualTensor_smul_amp_pos ha_pos, solenoidalDualTensor_smul_amp_pos hb_pos]
  rw [hH_scale, htr_scale]
  suffices hunit : ∀ (p' q' : Vec3R) (a' b' : Vec3C),
      p' ≠ 0 → q' ≠ 0 → cVecNorm a' = 1 → cVecNorm b' = 1 →
      realComplexDot p' a' = 0 → realComplexDot q' b' = 0 →
      pairedLerayKernel p' q' a' b' + dualTensorPairing p' q' a' b' ≤
        (11 / 32 : ℝ) * freqRatioWeight p' q' by
    have hmul := mul_le_mul_of_nonneg_left
      (hunit p q ahat bhat hp hq hahat_norm hbhat_norm hp_ahat hq_bhat)
      (mul_nonneg (le_of_lt ha_pos) (le_of_lt hb_pos))
    linarith
  -- Reduce general nonzero (p', q') with unit amplitudes (a', b') to |p'| ≥ |q'|, then |p'| = 1, p'·q' ≥ 0
  have hord : ∀ (p' q' : Vec3R) (a' b' : Vec3C),
      p' ≠ 0 → q' ≠ 0 → vecNorm q' ≤ vecNorm p' →
      cVecNorm a' = 1 → cVecNorm b' = 1 →
      realComplexDot p' a' = 0 → realComplexDot q' b' = 0 →
      pairedLerayKernel p' q' a' b' + dualTensorPairing p' q' a' b' ≤
        (11 / 32 : ℝ) * freqRatioWeight p' q' := by
    intro p' q' a' b' hp' hq' hle ha' hb' hpa' hqb'
    have hp'_pos : 0 < vecNorm p' := (vecNorm_pos_iff p').mpr hp'
    have hq'_pos : 0 < vecNorm q' := (vecNorm_pos_iff q').mpr hq'
    set invp := 1 / vecNorm p'
    have hinv_pos : 0 < invp := one_div_pos.mpr hp'_pos
    set p1 : Vec3R := fun i => invp * p' i
    set q1 : Vec3R := fun i => invp * q' i
    have hp1_norm : vecNorm p1 = 1 := by
      dsimp [p1]; rw [vecNorm_smul_pos hinv_pos]; exact one_div_mul_cancel (ne_of_gt hp'_pos)
    have hq1_pos : 0 < vecNorm q1 := by
      dsimp [q1]; rw [vecNorm_smul_pos hinv_pos]; positivity
    have hq1_le1 : vecNorm q1 ≤ 1 := by
      dsimp [q1, invp]; rw [vecNorm_smul_pos hinv_pos]
      rw [one_div_mul_eq_div, div_le_one hp'_pos]; exact hle
    have hp1_a : realComplexDot p1 a' = 0 := by
      have : realComplexDot p1 a' = (invp : ℂ) * realComplexDot p' a' := by
        unfold realComplexDot; dsimp [p1]; simp only [Fin.sum_univ_three]; push_cast; ring
      rw [this, hpa', mul_zero]
    have hq1_b : realComplexDot q1 b' = 0 := by
      have : realComplexDot q1 b' = (invp : ℂ) * realComplexDot q' b' := by
        unfold realComplexDot; dsimp [q1]; simp only [Fin.sum_univ_three]; push_cast; ring
      rw [this, hqb', mul_zero]
    rw [← pairedLerayKernel_smul_freq_pos hinv_pos p' q' a' b',
      ← dualTensorPairing_smul_freq_pos hinv_pos p' q' a' b',
      ← freqRatioWeight_smul_pos hinv_pos p' q']
    change pairedLerayKernel p1 q1 a' b' + dualTensorPairing p1 q1 a' b' ≤
      (11 / 32 : ℝ) * freqRatioWeight p1 q1
    rcases le_total 0 (vecDot p1 q1) with hnn | hneg
    · exact unit_normalized_solenoidal_bound_11_32 hp1_norm hq1_pos hq1_le1 hnn ha' hb' hp1_a hq1_b
    · -- Flip (q1, b') ↦ (-q1, conjVec b')
      rw [← pairedLerayKernel_neg_right p1 q1 a' b',
        ← dualTensorPairing_neg_right p1 q1 a' b',
        ← freqRatioWeight_neg_right p1 q1]
      have hnn' : 0 ≤ vecDot p1 (-q1) := by
        have : vecDot p1 (-q1) = -vecDot p1 q1 := by unfold vecDot; simp [Finset.sum_neg_distrib]
        linarith
      have hnq1_pos : 0 < vecNorm (-q1) := by rwa [vecNorm_neg]
      have hnq1_le1 : vecNorm (-q1) ≤ 1 := by rwa [vecNorm_neg]
      have hcb_norm : cVecNorm (conjVec b') = 1 := by rwa [cVecNorm_conjVec]
      have hnq1_cb : realComplexDot (-q1) (conjVec b') = 0 := by
        have : realComplexDot (-q1) (conjVec b') = -starRingEnd ℂ (realComplexDot q1 b') := by
          unfold realComplexDot conjVec; simp [Complex.conj_ofReal, Finset.sum_neg_distrib]
        rw [this, hq1_b, map_zero, neg_zero]
      exact unit_normalized_solenoidal_bound_11_32 hp1_norm hnq1_pos hnq1_le1 hnn' ha' hcb_norm
        hp1_a hnq1_cb
  intro p' q' a' b' hp' hq' ha' hb' hpa' hqb'
  rcases le_total (vecNorm q') (vecNorm p') with hqp | hpq
  · exact hord p' q' a' b' hp' hq' hqp ha' hb' hpa' hqb'
  · rw [pairedLerayKernel_comm, dualTensorPairing_comm, freqRatioWeight_comm]
    exact hord q' p' b' a' hq' hp' hpq hb' ha' hqb' hpa'

/-! ## Physical 3D Navier–Stokes Critical Lei–Lin Spaces and Improved Integrated `11 / 32` Bounds -/

theorem realComplexDot_norm_le (ξ : Vec3R) (a : Vec3C) :
    ‖realComplexDot ξ a‖ ≤ vecNorm ξ * cVecNorm a := by
  have heq : realComplexDot ξ a = cHermDot (fun i => (ξ i : ℂ)) (conjVec a) := by
    unfold realComplexDot cHermDot conjVec
    simp
  have hnorm_ξ : cVecNorm (fun i => (ξ i : ℂ)) = vecNorm ξ := by
    unfold cVecNorm cVecNormSq vecNorm vecNormSq vecDot
    congr 1; simp [Complex.normSq_ofReal]
  rw [heq]
  calc ‖cHermDot (fun i => (ξ i : ℂ)) (conjVec a)‖
      ≤ cVecNorm (fun i => (ξ i : ℂ)) * cVecNorm (conjVec a) := cHermDot_norm_le _ _
    _ = vecNorm ξ * cVecNorm a := by rw [hnorm_ξ, cVecNorm_conjVec]

theorem symLeraySymbol_norm_le (ξ : Vec3R) (a b : Vec3C) :
    cVecNorm (symLeraySymbol ξ a b) ≤ cVecNorm a * cVecNorm b := by
  unfold symLeraySymbol
  split_ifs with h0
  · simp [cVecNorm, cVecNormSq]; positivity
  · have hpos : 0 < vecNorm ξ := lt_of_le_of_ne (vecNorm_nonneg ξ) (Ne.symm h0)
    have hsm : (fun j => ((1 / (2 * vecNorm ξ) : ℝ) : ℂ) *
        (realComplexDot ξ a * lerayProject ξ b j + realComplexDot ξ b * lerayProject ξ a j)) =
        fun j => ((1 / (2 * vecNorm ξ) : ℝ) : ℂ) *
          ((fun m => realComplexDot ξ a * lerayProject ξ b m) +
            (fun m => realComplexDot ξ b * lerayProject ξ a m)) j := rfl
    rw [hsm, cVecNorm_smul, Complex.norm_of_nonneg (by positivity)]
    have htri := cVecNorm_triangle
      (fun m => realComplexDot ξ a * lerayProject ξ b m)
      (fun m => realComplexDot ξ b * lerayProject ξ a m)
    rw [cVecNorm_smul, cVecNorm_smul] at htri
    have h1 : ‖realComplexDot ξ a‖ * cVecNorm (lerayProject ξ b) ≤
        vecNorm ξ * (cVecNorm a * cVecNorm b) := by
      calc ‖realComplexDot ξ a‖ * cVecNorm (lerayProject ξ b)
          ≤ (vecNorm ξ * cVecNorm a) * cVecNorm b :=
            mul_le_mul (realComplexDot_norm_le ξ a) (lerayProject_norm_le ξ b)
              (cVecNorm_nonneg _) (mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _))
        _ = vecNorm ξ * (cVecNorm a * cVecNorm b) := by ring
    have h2 : ‖realComplexDot ξ b‖ * cVecNorm (lerayProject ξ a) ≤
        vecNorm ξ * (cVecNorm a * cVecNorm b) := by
      calc ‖realComplexDot ξ b‖ * cVecNorm (lerayProject ξ a)
          ≤ (vecNorm ξ * cVecNorm b) * cVecNorm a :=
            mul_le_mul (realComplexDot_norm_le ξ b) (lerayProject_norm_le ξ a)
              (cVecNorm_nonneg _) (mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _))
        _ = vecNorm ξ * (cVecNorm a * cVecNorm b) := by ring
    have hsum : cVecNorm ((fun m => realComplexDot ξ a * lerayProject ξ b m) +
        (fun m => realComplexDot ξ b * lerayProject ξ a m)) ≤
        2 * vecNorm ξ * (cVecNorm a * cVecNorm b) := by linarith
    calc (1 / (2 * vecNorm ξ)) * cVecNorm ((fun m => realComplexDot ξ a * lerayProject ξ b m) +
          (fun m => realComplexDot ξ b * lerayProject ξ a m))
        ≤ (1 / (2 * vecNorm ξ)) * (2 * vecNorm ξ * (cVecNorm a * cVecNorm b)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = cVecNorm a * cVecNorm b := by field_simp [ne_of_gt hpos]

theorem coord_norm_le_cVecNorm (a : Vec3C) (m : Fin 3) : ‖a m‖ ≤ cVecNorm a := by
  have hsq : ‖a m‖ ^ 2 ≤ cVecNormSq a := by
    rw [← Complex.normSq_eq_norm_sq]
    have h0 : Complex.normSq (a 0) ≤ cVecNormSq a := by
      unfold cVecNormSq; simp only [Fin.sum_univ_three]
      linarith [Complex.normSq_nonneg (a 1), Complex.normSq_nonneg (a 2)]
    have h1 : Complex.normSq (a 1) ≤ cVecNormSq a := by
      unfold cVecNormSq; simp only [Fin.sum_univ_three]
      linarith [Complex.normSq_nonneg (a 0), Complex.normSq_nonneg (a 2)]
    have h2 : Complex.normSq (a 2) ≤ cVecNormSq a := by
      unfold cVecNormSq; simp only [Fin.sum_univ_three]
      linarith [Complex.normSq_nonneg (a 0), Complex.normSq_nonneg (a 1)]
    fin_cases m <;> assumption
  rw [← Real.sqrt_sq (norm_nonneg (a m))]
  exact Real.sqrt_le_sqrt hsq

theorem solenoidalDualTensor_abs_le (p : Vec3R) (a : Vec3C) (i j : Fin 3) :
    |solenoidalDualTensor p a i j| ≤ 1 := by
  unfold solenoidalDualTensor
  by_cases h0 : vecNorm p = 0 ∨ cVecNorm a = 0
  · simp only [h0, ↓reduceIte]; norm_num
  · simp only [h0, ↓reduceIte]
    have hp0 : vecNorm p ≠ 0 := fun h => h0 (Or.inl h)
    have ha0 : cVecNorm a ≠ 0 := fun h => h0 (Or.inr h)
    have hp_pos : 0 < vecNorm p := lt_of_le_of_ne (vecNorm_nonneg p) (Ne.symm hp0)
    have ha_pos : 0 < cVecNorm a := lt_of_le_of_ne (cVecNorm_nonneg a) (Ne.symm ha0)
    have hph : ∀ k : Fin 3, |p k / vecNorm p| ≤ 1 := by
      intro k
      rw [abs_div, abs_of_pos hp_pos, div_le_one hp_pos]
      have hsq : p k ^ 2 ≤ vecNormSq p := by
        have hk0 : p 0 ^ 2 ≤ vecNormSq p := by
          unfold vecNormSq vecDot; simp only [Fin.sum_univ_three, ← sq]
          linarith [sq_nonneg (p 1), sq_nonneg (p 2)]
        have hk1 : p 1 ^ 2 ≤ vecNormSq p := by
          unfold vecNormSq vecDot; simp only [Fin.sum_univ_three, ← sq]
          linarith [sq_nonneg (p 0), sq_nonneg (p 2)]
        have hk2 : p 2 ^ 2 ≤ vecNormSq p := by
          unfold vecNormSq vecDot; simp only [Fin.sum_univ_three, ← sq]
          linarith [sq_nonneg (p 0), sq_nonneg (p 1)]
        fin_cases k <;> assumption
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    have hah : ∀ k : Fin 3, ‖a k / (cVecNorm a : ℂ)‖ ≤ 1 := by
      intro k
      rw [norm_div, Complex.norm_of_nonneg (le_of_lt ha_pos), div_le_one ha_pos]
      exact coord_norm_le_cVecNorm a k
    have h1 : |(p i / vecNorm p) * (p j / vecNorm p)| ≤ 1 := by
      rw [abs_mul]; simpa using mul_le_mul (hph i) (hph j) (abs_nonneg _) zero_le_one
    have h2 : |((a i / (cVecNorm a : ℂ)) * starRingEnd ℂ (a j / (cVecNorm a : ℂ))).re| ≤ 1 := by
      calc |((a i / (cVecNorm a : ℂ)) * starRingEnd ℂ (a j / (cVecNorm a : ℂ))).re|
          ≤ ‖(a i / (cVecNorm a : ℂ)) * starRingEnd ℂ (a j / (cVecNorm a : ℂ))‖ :=
            Complex.abs_re_le_norm _
        _ = ‖a i / (cVecNorm a : ℂ)‖ * ‖a j / (cVecNorm a : ℂ)‖ := by
            rw [norm_mul, Complex.norm_conj]
        _ ≤ 1 * 1 := mul_le_mul (hah i) (hah j) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hdel : (0 : ℝ) ≤ (if i = j then (1 : ℝ) else 0) ∧ (if i = j then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hdel.1, hdel.2]

/-! ### 1. Periodic 3D Navier–Stokes on `𝕋³ = (ℝ / 2πℤ)³` -/

/-- Three-dimensional periodic Fourier velocity field `(û_k)_{k ∈ ℤ³}` on `𝕋³ = (ℝ / 2πℤ)³`. -/
abbrev TorusVelocity : Type := Wavevector → Vec3C

/-- Zero spatial mean `û_0 = 0` on `𝕋³`. -/
def IsMeanZero (u : TorusVelocity) : Prop := u 0 = 0

/-- Exact Fourier incompressibility `k · û_k = 0` for all `k ∈ ℤ³`. -/
def IsTorusDivergenceFree (u : TorusVelocity) : Prop :=
  ∀ k : Wavevector, realComplexDot (intToRealVec k) (u k) = 0

/-- Hermitian reality symmetry `û_{-k} = conj(û_k)` of a physical real-valued velocity field. -/
def IsTorusRealitySymmetric (u : TorusVelocity) : Prop :=
  ∀ k : Wavevector, u (-k) = conjVec (u k)

/-- Summability in the critical Lei–Lin space `𝒳⁻¹(𝕋³)`. -/
def TorusSummableXMinusOne (u : TorusVelocity) : Prop :=
  Summable fun k : Wavevector =>
    if k = 0 then (0 : ℝ) else cVecNorm (u k) / vecNorm (intToRealVec k)

/-- Summability in the Wiener Fourier-`L¹` algebra `𝒳⁰(𝕋³)`. -/
def TorusSummableXZero (u : TorusVelocity) : Prop :=
  Summable fun k : Wavevector => if k = 0 then (0 : ℝ) else cVecNorm (u k)

/-- Summability in the dissipative Lei–Lin space `𝒳¹(𝕋³)`. -/
def TorusSummableXOne (u : TorusVelocity) : Prop :=
  Summable fun k : Wavevector =>
    if k = 0 then (0 : ℝ) else vecNorm (intToRealVec k) * cVecNorm (u k)

/-- Critical Lei–Lin norm `‖u‖_{𝒳⁻¹(𝕋³)} = ∑_{k ∈ ℤ³ \ {0}} |k|⁻¹ ‖û_k‖₂`. -/
noncomputable def torusXMinusOneNorm (u : TorusVelocity) : ℝ :=
  ∑' k : Wavevector, if k = 0 then (0 : ℝ) else cVecNorm (u k) / vecNorm (intToRealVec k)

/-- Wiener algebra norm `‖u‖_{𝒳⁰(𝕋³)} = ∑_{k ∈ ℤ³ \ {0}} ‖û_k‖₂`. -/
noncomputable def torusXZeroNorm (u : TorusVelocity) : ℝ :=
  ∑' k : Wavevector, if k = 0 then (0 : ℝ) else cVecNorm (u k)

/-- Dissipative Lei–Lin norm `‖u‖_{𝒳¹(𝕋³)} = ∑_{k ∈ ℤ³ \ {0}} |k| ‖û_k‖₂`. -/
noncomputable def torusXOneNorm (u : TorusVelocity) : ℝ :=
  ∑' k : Wavevector, if k = 0 then (0 : ℝ) else vecNorm (intToRealVec k) * cVecNorm (u k)

/-- Physical 3D periodic Navier–Stokes Leray convective bilinear operator
`ℬ(u, v)_k = -i ℙ_k ∑_{p ∈ ℤ³} ((k - p) · û_p) v̂_{k - p}` (`0` at `k = 0`), i.e., the exact
Fourier representation of `-ℙ[(u · ∇) v]`. -/
noncomputable def torusConvectiveBilinear (u v : TorusVelocity) (k : Wavevector) : Vec3C :=
  if k = 0 then 0
  else fun j =>
    (-Complex.I) * lerayProject (intToRealVec k)
      (fun m => ∑' p : Wavevector, realComplexDot (intToRealVec (k - p)) (u p) * v (k - p) m) j

/-- Physical 3D periodic Navier–Stokes convective nonlinearity
`𝒩_{𝕋³}(u) = -ℙ[(u · ∇) u] = -ℙ div(u ⊗ u)`. -/
noncomputable def torusConvectiveNonlinearity (u : TorusVelocity) : TorusVelocity :=
  torusConvectiveBilinear u u

theorem intToRealVec_zero : intToRealVec 0 = 0 := by
  ext i; simp [intToRealVec]

theorem intToRealVec_neg (k : Wavevector) : intToRealVec (-k) = -intToRealVec k := by
  ext i; simp [intToRealVec]

theorem intToRealVec_add (p q : Wavevector) :
    intToRealVec (p + q) = intToRealVec p + intToRealVec q := by
  ext i; simp [intToRealVec]

theorem intToRealVec_sub (p q : Wavevector) :
    intToRealVec (p - q) = intToRealVec p - intToRealVec q := by
  ext i; simp [intToRealVec]

theorem intToRealVec_eq_zero_iff (k : Wavevector) : intToRealVec k = 0 ↔ k = 0 := by
  constructor
  · intro h; ext i
    have hi := congrFun h i
    dsimp [intToRealVec] at hi
    exact_mod_cast hi
  · rintro rfl; exact intToRealVec_zero

theorem one_le_vecNorm_intToRealVec {k : Wavevector} (hk : k ≠ 0) :
    1 ≤ vecNorm (intToRealVec k) := by
  have hne : ∃ i : Fin 3, k i ≠ 0 := by
    by_contra hall
    exact hk (funext fun i => Classical.not_not.mp fun h => hall ⟨i, h⟩)
  obtain ⟨i, hi⟩ := hne
  have h1_int : (1 : ℤ) ≤ k i ^ 2 := by
    have habs : 1 ≤ |k i| := Int.one_le_abs hi
    nlinarith [sq_abs (k i)]
  have h1_real : (1 : ℝ) ≤ (k i : ℝ) ^ 2 := by exact_mod_cast h1_int
  have hle_i : (k i : ℝ) ^ 2 ≤ vecNormSq (intToRealVec k) := by
    have hc0 : (k 0 : ℝ) ^ 2 ≤ vecNormSq (intToRealVec k) := by
      unfold vecNormSq vecDot intToRealVec; simp only [Fin.sum_univ_three, ← sq]
      linarith [sq_nonneg (k 1 : ℝ), sq_nonneg (k 2 : ℝ)]
    have hc1 : (k 1 : ℝ) ^ 2 ≤ vecNormSq (intToRealVec k) := by
      unfold vecNormSq vecDot intToRealVec; simp only [Fin.sum_univ_three, ← sq]
      linarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 2 : ℝ)]
    have hc2 : (k 2 : ℝ) ^ 2 ≤ vecNormSq (intToRealVec k) := by
      unfold vecNormSq vecDot intToRealVec; simp only [Fin.sum_univ_three, ← sq]
      linarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ)]
    fin_cases i <;> assumption
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (h1_real.trans hle_i)

theorem torusXZeroNorm_nonneg (u : TorusVelocity) : 0 ≤ torusXZeroNorm u :=
  tsum_nonneg fun p => by split_ifs <;> [exact le_rfl; exact cVecNorm_nonneg (u p)]

theorem torusXMinusOneNorm_nonneg (u : TorusVelocity) : 0 ≤ torusXMinusOneNorm u :=
  tsum_nonneg fun p => by
    split_ifs <;> [exact le_rfl; exact div_nonneg (cVecNorm_nonneg _) (vecNorm_nonneg _)]

theorem torusXOneNorm_nonneg (u : TorusVelocity) : 0 ≤ torusXOneNorm u :=
  tsum_nonneg fun p => by
    split_ifs <;> [exact le_rfl; exact mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _)]

theorem torusSummable_zero_of_one {u : TorusVelocity} (h1 : TorusSummableXOne u) :
    TorusSummableXZero u := by
  refine Summable.of_nonneg_of_le
    (fun k => by split_ifs <;> [exact le_rfl; exact cVecNorm_nonneg _]) (fun k => ?_) h1
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    simpa using mul_le_mul_of_nonneg_right (one_le_vecNorm_intToRealVec hk) (cVecNorm_nonneg (u k))

theorem torusSummable_minusOne_of_zero {u : TorusVelocity} (h0 : TorusSummableXZero u) :
    TorusSummableXMinusOne u := by
  refine Summable.of_nonneg_of_le
    (fun k => by split_ifs <;> [exact le_rfl; exact div_nonneg (cVecNorm_nonneg _) (vecNorm_nonneg _)])
    (fun k => ?_) h0
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    exact div_le_self (cVecNorm_nonneg (u k)) (one_le_vecNorm_intToRealVec hk)

theorem cVecNorm_le_torusXZeroNorm {u : TorusVelocity}
    (hmz : IsMeanZero u) (h0 : TorusSummableXZero u) (k : Wavevector) :
    cVecNorm (u k) ≤ torusXZeroNorm u := by
  by_cases hk : k = 0
  · rw [hk, hmz, (cVecNorm_eq_zero_iff 0).mpr rfl]
    exact torusXZeroNorm_nonneg u
  · have hle := h0.le_tsum k
      (fun p _ => by split_ifs <;> [exact le_rfl; exact cVecNorm_nonneg (u p)])
    simpa [torusXZeroNorm, hk] using hle

theorem torusConvectiveBilinear_meanZero (u v : TorusVelocity) :
    IsMeanZero (torusConvectiveBilinear u v) := by
  simp [IsMeanZero, torusConvectiveBilinear]

theorem lerayProject_divFree (ξ : Vec3R) (v : Vec3C) :
    realComplexDot ξ (lerayProject ξ v) = 0 := by
  unfold lerayProject
  by_cases h0 : vecNormSq ξ = 0
  · simp [h0, realComplexDot]
  · simp only [h0, ↓reduceIte]
    have hnsC : (vecNormSq ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
    have hsq : (vecNormSq ξ : ℂ) = (ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 + (ξ 2 : ℂ) ^ 2 := by
      unfold vecNormSq vecDot; simp only [Fin.sum_univ_three]; push_cast; ring
    unfold realComplexDot
    simp only [Fin.sum_univ_three]
    field_simp [hnsC]
    rw [hsq]; ring

theorem torusConvectiveBilinear_divFree (u v : TorusVelocity) :
    IsTorusDivergenceFree (torusConvectiveBilinear u v) := by
  intro k
  unfold torusConvectiveBilinear
  by_cases hk : k = 0
  · simp [hk, intToRealVec_zero, realComplexDot]
  · simp only [hk, ↓reduceIte]
    have hsm : realComplexDot (intToRealVec k)
        (fun j => (-Complex.I) * lerayProject (intToRealVec k)
          (fun m => ∑' p : Wavevector, realComplexDot (intToRealVec (k - p)) (u p) * v (k - p) m) j) =
        (-Complex.I) * realComplexDot (intToRealVec k)
          (lerayProject (intToRealVec k)
            (fun m => ∑' p : Wavevector, realComplexDot (intToRealVec (k - p)) (u p) * v (k - p) m)) := by
      unfold realComplexDot; simp only [Fin.sum_univ_three]; ring
    rw [hsm, lerayProject_divFree, mul_zero]

theorem torusConvectiveBilinear_realitySymmetric {u v : TorusVelocity}
    (hu : IsTorusRealitySymmetric u) (hv : IsTorusRealitySymmetric v) :
    IsTorusRealitySymmetric (torusConvectiveBilinear u v) := by
  intro k
  by_cases hk : k = 0
  · subst hk; ext j; simp [torusConvectiveBilinear, conjVec]
  · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
    unfold torusConvectiveBilinear
    simp only [hk, hnk, ↓reduceIte, intToRealVec_neg, lerayProject_neg_freq]
    have hsum_conj : (fun m => ∑' p : Wavevector,
        realComplexDot (intToRealVec (-k - p)) (u p) * v (-k - p) m) =
        conjVec (fun m => -∑' p : Wavevector,
          realComplexDot (intToRealVec (k - p)) (u p) * v (k - p) m) := by
      ext m; unfold conjVec
      rw [← (Equiv.neg Wavevector).tsum_eq]
      simp only [Equiv.neg_apply]
      have hterm : ∀ p : Wavevector,
          realComplexDot (intToRealVec (-k - -p)) (u (-p)) * v (-k - -p) m =
          -starRingEnd ℂ (realComplexDot (intToRealVec (k - p)) (u p) * v (k - p) m) := by
        intro p
        have hkp : -k - -p = -(k - p) := by abel
        rw [hkp, hu p, hv (k - p), intToRealVec_neg]
        unfold realComplexDot conjVec
        simp [Complex.conj_ofReal, Finset.sum_neg_distrib]
      simp_rw [hterm, tsum_neg, map_neg]
      exact congrArg Neg.neg Complex.conjCLE.map_tsum.symm
    rw [hsum_conj, lerayProject_conjVec]
    have hneg_lp : lerayProject (intToRealVec k)
        (fun m => -∑' p : Wavevector, realComplexDot (intToRealVec (k - p)) (u p) * v (k - p) m) =
        fun j => (-1 : ℂ) * lerayProject (intToRealVec k)
          (fun m => ∑' p : Wavevector, realComplexDot (intToRealVec (k - p)) (u p) * v (k - p) m) j := by
      rw [← lerayProject_smul_vec]; congr 1; ext m; ring
    rw [hneg_lp]
    ext j; unfold conjVec; simp

theorem summable_convective_mode {u v : TorusVelocity}
    (hmz_u : IsMeanZero u) (hmz_v : IsMeanZero v)
    (hdiv_u : IsTorusDivergenceFree u)
    (hu0 : TorusSummableXZero u) (hv0 : TorusSummableXZero v)
    (k : Wavevector) (m : Fin 3) :
    Summable fun p : Wavevector =>
      realComplexDot (intToRealVec (k - p)) (u p) * v (k - p) m := by
  set C : ℝ := vecNorm (intToRealVec k) * torusXZeroNorm v
  have hdom : Summable fun p : Wavevector =>
      C * (if p = 0 then (0 : ℝ) else cVecNorm (u p)) := hu0.mul_left C
  refine Summable.of_norm_bounded hdom fun p => ?_
  by_cases hp : p = 0
  · subst hp
    have hu0_zero : u 0 = 0 := hmz_u
    rw [hu0_zero]
    simp [realComplexDot]
  · simp only [hp, ↓reduceIte]
    have hdot : realComplexDot (intToRealVec (k - p)) (u p) =
        realComplexDot (intToRealVec k) (u p) := by
      have : realComplexDot (intToRealVec (k - p)) (u p) =
          realComplexDot (intToRealVec k) (u p) - realComplexDot (intToRealVec p) (u p) := by
        rw [intToRealVec_sub]; unfold realComplexDot; simp only [Pi.sub_apply, Fin.sum_univ_three]; push_cast; ring
      rw [this, hdiv_u p, sub_zero]
    rw [hdot, norm_mul]
    calc ‖realComplexDot (intToRealVec k) (u p)‖ * ‖v (k - p) m‖
        ≤ (vecNorm (intToRealVec k) * cVecNorm (u p)) * torusXZeroNorm v :=
          mul_le_mul (realComplexDot_norm_le _ _)
            ((coord_norm_le_cVecNorm _ m).trans (cVecNorm_le_torusXZeroNorm hmz_v hv0 (k - p)))
            (norm_nonneg _) (mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _))
      _ = C * cVecNorm (u p) := by dsimp [C]; ring

private theorem cVecNorm_tsum_le {f : Wavevector → Vec3C}
    (hf : ∀ j : Fin 3, Summable fun p => f p j)
    (hnorm : Summable fun p => cVecNorm (f p)) :
    cVecNorm (fun j => ∑' p : Wavevector, f p j) ≤ ∑' p : Wavevector, cVecNorm (f p) := by
  set V : Vec3C := fun j => ∑' p : Wavevector, f p j
  by_cases hV0 : cVecNorm V = 0
  · rw [hV0]; exact tsum_nonneg fun p => cVecNorm_nonneg (f p)
  · have hV_pos : 0 < cVecNorm V := lt_of_le_of_ne (cVecNorm_nonneg V) (Ne.symm hV0)
    have hre_sum : ∀ j : Fin 3, (V j).re = ∑' p : Wavevector, (f p j).re := fun j =>
      Complex.reCLM.map_tsum (hf j)
    have him_sum : ∀ j : Fin 3, (V j).im = ∑' p : Wavevector, (f p j).im := fun j =>
      Complex.imCLM.map_tsum (hf j)
    have hre_s : ∀ j : Fin 3, Summable fun p => (f p j).re := fun j =>
      (Complex.reCLM.summable (hf j))
    have him_s : ∀ j : Fin 3, Summable fun p => (f p j).im := fun j =>
      (Complex.imCLM.summable (hf j))
    have hV_sq : cVecNorm V ^ 2 =
        ∑' p : Wavevector, ∑ j : Fin 3, ((f p j).re * (V j).re + (f p j).im * (V j).im) := by
      rw [cVecNorm_sq]
      unfold cVecNormSq
      have hterm : ∀ j : Fin 3, Complex.normSq (V j) =
          ∑' p : Wavevector, ((f p j).re * (V j).re + (f p j).im * (V j).im) := by
        intro j
        have hns : Complex.normSq (V j) =
            (∑' p : Wavevector, (f p j).re) * (V j).re +
            (∑' p : Wavevector, (f p j).im) * (V j).im := by
          rw [Complex.normSq_apply]
          exact congrArg₂ (· + ·) (congrArg (· * (V j).re) (hre_sum j))
            (congrArg (· * (V j).im) (him_sum j))
        rw [hns, ← tsum_mul_right, ← tsum_mul_right,
          ← ((hre_s j).mul_right (V j).re).tsum_add ((him_s j).mul_right (V j).im)]
      simp_rw [hterm]
      exact (Summable.tsum_finsetSum fun j _ =>
        ((hre_s j).mul_right (V j).re).add ((him_s j).mul_right (V j).im)).symm
    have hpt : ∀ p : Wavevector,
        ∑ j : Fin 3, ((f p j).re * (V j).re + (f p j).im * (V j).im) ≤
        cVecNorm (f p) * cVecNorm V := by
      intro p
      have heq : ∑ j : Fin 3, ((f p j).re * (V j).re + (f p j).im * (V j).im) =
          (cHermDot (f p) V).re := by
        unfold cHermDot
        simp [Fin.sum_univ_three, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      rw [heq]
      exact (Complex.re_le_norm _).trans (cHermDot_norm_le (f p) V)
    have hsum_lhs : Summable fun p : Wavevector =>
        ∑ j : Fin 3, ((f p j).re * (V j).re + (f p j).im * (V j).im) :=
      summable_sum fun j _ =>
        ((hre_s j).mul_right (V j).re).add ((him_s j).mul_right (V j).im)
    have hle_sq : cVecNorm V ^ 2 ≤ (∑' p : Wavevector, cVecNorm (f p)) * cVecNorm V := by
      rw [hV_sq, ← tsum_mul_right]
      exact hsum_lhs.tsum_le_tsum hpt (hnorm.mul_right (cVecNorm V))
    nlinarith

private theorem lerayProject_tsum (ξ : Vec3R) {g : Wavevector → Vec3C}
    (hg : ∀ m : Fin 3, Summable fun p => g p m) (j : Fin 3) :
    lerayProject ξ (fun m => ∑' p : Wavevector, g p m) j =
      ∑' p : Wavevector, lerayProject ξ (g p) j := by
  unfold lerayProject
  by_cases h0 : vecNormSq ξ = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hdot : realComplexDot ξ (fun m => ∑' p : Wavevector, g p m) =
        ∑' p : Wavevector, realComplexDot ξ (g p) := by
      unfold realComplexDot
      simp_rw [← tsum_mul_left]
      exact (Summable.tsum_finsetSum fun m _ => (hg m).mul_left (ξ m : ℂ)).symm
    have hdot_s : Summable fun p => realComplexDot ξ (g p) :=
      summable_sum fun m _ => (hg m).mul_left (ξ m : ℂ)
    rw [hdot]
    have hdiv : (∑' p : Wavevector, realComplexDot ξ (g p)) / (vecNormSq ξ : ℂ) * (ξ j : ℂ) =
        ∑' p : Wavevector, (realComplexDot ξ (g p) / (vecNormSq ξ : ℂ) * (ξ j : ℂ)) := by
      have : ∀ z : ℂ, z / (vecNormSq ξ : ℂ) * (ξ j : ℂ) =
          ((ξ j : ℂ) / (vecNormSq ξ : ℂ)) * z := fun z => by ring
      simp_rw [this, tsum_mul_left]
    have hdiv_s : Summable fun p => realComplexDot ξ (g p) / (vecNormSq ξ : ℂ) * (ξ j : ℂ) := by
      have : (fun p => realComplexDot ξ (g p) / (vecNormSq ξ : ℂ) * (ξ j : ℂ)) =
          fun p => ((ξ j : ℂ) / (vecNormSq ξ : ℂ)) * realComplexDot ξ (g p) := by
        ext p; ring
      rw [this]; exact hdot_s.mul_left _
    rw [hdiv, ← (hg j).tsum_sub hdiv_s]

theorem torusConvectiveNonlinearity_mode_norm_le {u : TorusVelocity}
    (hmz : IsMeanZero u) (hdiv : IsTorusDivergenceFree u) (hu0 : TorusSummableXZero u)
    {k : Wavevector} (hk : k ≠ 0) :
    cVecNorm (torusConvectiveNonlinearity u k) / vecNorm (intToRealVec k) ≤
      ∑' p : Wavevector, cVecNorm (symLeraySymbol (intToRealVec k) (u p) (u (k - p))) := by
  have hkR : intToRealVec k ≠ 0 := fun h => hk ((intToRealVec_eq_zero_iff k).mp h)
  have hkn_pos : 0 < vecNorm (intToRealVec k) := (vecNorm_pos_iff _).mpr hkR
  have hkn_ne : vecNorm (intToRealVec k) ≠ 0 := ne_of_gt hkn_pos
  have hg_s : ∀ m : Fin 3, Summable fun p : Wavevector =>
      realComplexDot (intToRealVec (k - p)) (u p) * u (k - p) m :=
    summable_convective_mode hmz hmz hdiv hu0 hu0 k
  have hsym_s : Summable fun p : Wavevector =>
      cVecNorm (symLeraySymbol (intToRealVec k) (u p) (u (k - p))) := by
    refine Summable.of_nonneg_of_le (fun _ => cVecNorm_nonneg _) (fun p => ?_)
      (hu0.mul_right (torusXZeroNorm u))
    by_cases hp : p = 0
    · rw [hp, hmz, symLeraySymbol_zero_left, (cVecNorm_eq_zero_iff 0).mpr rfl]; simp
    · simp only [hp, ↓reduceIte]
      exact (symLeraySymbol_norm_le _ _ _).trans
        (mul_le_mul_of_nonneg_left (cVecNorm_le_torusXZeroNorm hmz hu0 (k - p)) (cVecNorm_nonneg _))
  have hsym_coord_s : ∀ j : Fin 3, Summable fun p : Wavevector =>
      symLeraySymbol (intToRealVec k) (u p) (u (k - p)) j := by
    intro j
    refine Summable.of_norm_bounded hsym_s fun p => coord_norm_le_cVecNorm _ j
  have hmode_eq : torusConvectiveNonlinearity u k =
      fun j => (-Complex.I * (vecNorm (intToRealVec k) : ℂ)) *
        ∑' p : Wavevector, symLeraySymbol (intToRealVec k) (u p) (u (k - p)) j := by
    unfold torusConvectiveNonlinearity torusConvectiveBilinear
    simp only [hk, ↓reduceIte]
    ext j
    rw [lerayProject_tsum (intToRealVec k) hg_s j]
    -- Symmetrize p ↦ k - p using Equiv.subLeft k
    set F1 : Wavevector → ℂ := fun p =>
      lerayProject (intToRealVec k)
        (fun m => realComplexDot (intToRealVec (k - p)) (u p) * u (k - p) m) j
    have hF1_s : Summable F1 := by
      have hlp_eq := lerayProject_tsum (intToRealVec k) hg_s j
      -- F1 p = realComplexDot ... * lerayProject k (u (k - p)) j
      have hF1_simp : ∀ p, F1 p =
          realComplexDot (intToRealVec k) (u p) *
            lerayProject (intToRealVec k) (u (k - p)) j := by
        intro p; dsimp [F1]
        have hdot : realComplexDot (intToRealVec (k - p)) (u p) =
            realComplexDot (intToRealVec k) (u p) := by
          have : realComplexDot (intToRealVec (k - p)) (u p) =
              realComplexDot (intToRealVec k) (u p) - realComplexDot (intToRealVec p) (u p) := by
            rw [intToRealVec_sub]; unfold realComplexDot; simp only [Pi.sub_apply, Fin.sum_univ_three]; push_cast; ring
          rw [this, hdiv p, sub_zero]
        rw [hdot, lerayProject_smul_vec]
      refine Summable.of_norm_bounded (hu0.mul_left (vecNorm (intToRealVec k) * torusXZeroNorm u))
        fun p => ?_
      rw [hF1_simp p, norm_mul]
      by_cases hp : p = 0
      · rw [hp, hmz]; simp [realComplexDot]
      · simp only [hp, ↓reduceIte]
        calc ‖realComplexDot (intToRealVec k) (u p)‖ * ‖lerayProject (intToRealVec k) (u (k - p)) j‖
            ≤ (vecNorm (intToRealVec k) * cVecNorm (u p)) * torusXZeroNorm u :=
              mul_le_mul (realComplexDot_norm_le _ _)
                ((coord_norm_le_cVecNorm _ j).trans
                  ((lerayProject_norm_le _ _).trans (cVecNorm_le_torusXZeroNorm hmz hu0 (k - p))))
                (norm_nonneg _) (mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _))
          _ = (vecNorm (intToRealVec k) * torusXZeroNorm u) * cVecNorm (u p) := by ring
    have hF1_simp : ∀ p, F1 p =
        realComplexDot (intToRealVec k) (u p) *
          lerayProject (intToRealVec k) (u (k - p)) j := by
      intro p; dsimp [F1]
      have hdot : realComplexDot (intToRealVec (k - p)) (u p) =
          realComplexDot (intToRealVec k) (u p) := by
        have : realComplexDot (intToRealVec (k - p)) (u p) =
            realComplexDot (intToRealVec k) (u p) - realComplexDot (intToRealVec p) (u p) := by
          rw [intToRealVec_sub]; unfold realComplexDot; simp only [Pi.sub_apply, Fin.sum_univ_three]; push_cast; ring
        rw [this, hdiv p, sub_zero]
      rw [hdot, lerayProject_smul_vec]
    have hreidx : (∑' p : Wavevector, F1 p) = ∑' p : Wavevector, F1 (k - p) :=
      ((Equiv.subLeft k).tsum_eq F1).symm
    have hF1_sub_s : Summable fun p : Wavevector => F1 (k - p) :=
      hF1_s.comp_injective (Equiv.subLeft k).injective
    have havg : (∑' p : Wavevector, F1 p) =
        ((1 / 2 : ℝ) : ℂ) * ∑' p : Wavevector, (F1 p + F1 (k - p)) := by
      rw [hF1_s.tsum_add hF1_sub_s, ← hreidx]
      push_cast; ring
    change (-Complex.I) * (∑' p : Wavevector, F1 p) = _
    rw [havg, ← tsum_mul_left, ← tsum_mul_left]
    have hpt_sym : ∀ p : Wavevector,
        (-Complex.I) * (((1 / 2 : ℝ) : ℂ) * (F1 p + F1 (k - p))) =
        (-Complex.I * (vecNorm (intToRealVec k) : ℂ)) *
          symLeraySymbol (intToRealVec k) (u p) (u (k - p)) j := by
      intro p
      rw [hF1_simp p, hF1_simp (k - p)]
      have hkkp : k - (k - p) = p := sub_sub_cancel k p
      rw [hkkp]
      unfold symLeraySymbol
      simp only [hkn_ne, ↓reduceIte]
      have hsc : ((1 / 2 : ℝ) : ℂ) =
          (vecNorm (intToRealVec k) : ℂ) *
            ((1 / (2 * vecNorm (intToRealVec k)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1; field_simp [hkn_ne]
      rw [hsc]; ring
    rw [tsum_congr hpt_sym, tsum_mul_left]
  rw [hmode_eq, cVecNorm_smul]
  have hnorm_fac : ‖-Complex.I * (vecNorm (intToRealVec k) : ℂ)‖ = vecNorm (intToRealVec k) := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_of_nonneg (le_of_lt hkn_pos)]
  rw [hnorm_fac, mul_div_cancel_left₀ _ hkn_ne]
  exact cVecNorm_tsum_le hsym_coord_s hsym_s

/-- **Improved Integrated `11 / 32` Critical Lei–Lin Bilinear Theorem on `𝕋³` (Full Infinite Lattice)**:
For every mean-zero, divergence-free, Hermitian reality-symmetric velocity field
`u ∈ 𝒳¹(𝕋³)` (`⊂ 𝒳⁰(𝕋³) ⊂ 𝒳⁻¹(𝕋³)`), the physical 3D Navier–Stokes convective nonlinearity
`𝒩_{𝕋³}(u) = -ℙ div(u ⊗ u)` belongs to `𝒳⁻¹(𝕋³)` and satisfies
`‖𝒩_{𝕋³}(u)‖_{𝒳⁻¹(𝕋³)} + ∑_{i,j} (∑_{p ≠ 0} M(p, û_p)_{i,j} ‖û_p‖₂)² ≤ (11 / 32) ‖u‖_{𝒳⁻¹} ‖u‖_{𝒳¹}`. -/
theorem torus_tsum_navierStokes_leiLin_bilinear_bound_11_32 {u : TorusVelocity}
    (hmz : IsMeanZero u) (hdiv : IsTorusDivergenceFree u) (hreal : IsTorusRealitySymmetric u)
    (hu1 : TorusSummableXOne u) :
    TorusSummableXMinusOne (torusConvectiveNonlinearity u) ∧
      torusXMinusOneNorm (torusConvectiveNonlinearity u) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          (∑' p : Wavevector,
            if p = 0 then (0 : ℝ)
            else solenoidalDualTensor (intToRealVec p) (u p) i j * cVecNorm (u p)) ^ 2 ≤
        (11 / 32 : ℝ) * torusXMinusOneNorm u * torusXOneNorm u := by
  have hu0 : TorusSummableXZero u := torusSummable_zero_of_one hu1
  have hum1 : TorusSummableXMinusOne u := torusSummable_minusOne_of_zero hu0
  set xm1 : Wavevector → ℝ := fun p =>
    if p = 0 then 0 else cVecNorm (u p) / vecNorm (intToRealVec p)
  set x0 : Wavevector → ℝ := fun p => if p = 0 then 0 else cVecNorm (u p)
  set x1 : Wavevector → ℝ := fun p =>
    if p = 0 then 0 else vecNorm (intToRealVec p) * cVecNorm (u p)
  have _hxm1_nn : ∀ p, 0 ≤ xm1 p := fun p => by
    dsimp [xm1]; split_ifs <;> [exact le_rfl; exact div_nonneg (cVecNorm_nonneg _) (vecNorm_nonneg _)]
  have _hx0_nn : ∀ p, 0 ≤ x0 p := fun p => by
    dsimp [x0]; split_ifs <;> [exact le_rfl; exact cVecNorm_nonneg _]
  have _hx1_nn : ∀ p, 0 ≤ x1 p := fun p => by
    dsimp [x1]; split_ifs <;> [exact le_rfl; exact mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _)]
  have hu0_zero : u 0 = 0 := hmz
  -- Summability of the dual tensor series m_ij(p) = M(p, u_p)_{i,j} ‖u_p‖₂
  set mTerm : Fin 3 → Fin 3 → Wavevector → ℝ := fun i j p =>
    if p = 0 then 0 else solenoidalDualTensor (intToRealVec p) (u p) i j * cVecNorm (u p)
  have hm_sum : ∀ i j : Fin 3, Summable (mTerm i j) := by
    intro i j
    refine Summable.of_norm_bounded hu0 fun p => ?_
    dsimp [mTerm]
    by_cases hp : p = 0
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      rw [abs_mul, abs_of_nonneg (cVecNorm_nonneg _)]
      simpa using mul_le_mul_of_nonneg_right (solenoidalDualTensor_abs_le _ _ i j)
        (cVecNorm_nonneg _)
  set dualSq : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, (∑' p : Wavevector, mTerm i j p) ^ 2
  -- Summability of S̃_{p+q}(u_p, u_q), H(p, q; u_p, u_q), and W(p, q) ‖u_p‖₂ ‖u_q‖₂
  set hRaw : Wavevector → Wavevector → ℝ := fun p q =>
    cVecNorm (symLeraySymbol (intToRealVec p + intToRealVec q) (u p) (u q))
  have hhRaw_s : ∀ p : Wavevector, Summable (hRaw p) := by
    intro p
    refine Summable.of_nonneg_of_le (fun _ => cVecNorm_nonneg _) (fun q => ?_)
      (hu0.mul_left (cVecNorm (u p)))
    dsimp [hRaw]
    by_cases hq : q = 0
    · rw [hq, hu0_zero, symLeraySymbol_zero_right, (cVecNorm_eq_zero_iff 0).mpr rfl]; simp
    · simp only [hq, ↓reduceIte]; exact symLeraySymbol_norm_le _ _ _
  have hhRaw_neg_s : ∀ p : Wavevector, Summable fun q : Wavevector => hRaw p (-q) := fun p =>
    (hhRaw_s p).comp_injective (Equiv.neg Wavevector).injective
  -- Average hRaw p over q and -q using Equiv.neg Wavevector and reality symmetry
  set hPair : Wavevector → Wavevector → ℝ := fun p q =>
    if p = 0 ∨ q = 0 then 0 else pairedLerayKernel (intToRealVec p) (intToRealVec q) (u p) (u q)
  have hhPair_nn : ∀ p q, 0 ≤ hPair p q := fun p q => by
    dsimp [hPair, pairedLerayKernel]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (add_nonneg (cVecNorm_nonneg _) (cVecNorm_nonneg _))
  have hhPair_s : ∀ p : Wavevector, Summable (hPair p) := by
    intro p
    refine Summable.of_nonneg_of_le (hhPair_nn p)
      (fun q => ?_) ((hhRaw_s p).add (hhRaw_neg_s p))
    dsimp [hPair, hRaw, pairedLerayKernel]
    split_ifs with hpq0
    · exact add_nonneg (cVecNorm_nonneg _) (cVecNorm_nonneg _)
    · have hsub : intToRealVec p - intToRealVec q = intToRealVec p + intToRealVec (-q) := by
        rw [intToRealVec_neg]; ext i; simp [sub_eq_add_neg]
      rw [hsub, ← hreal q]
      change (1 / 2 : ℝ) * (cVecNorm (symLeraySymbol (intToRealVec p + intToRealVec q) (u p) (u q)) +
        cVecNorm (symLeraySymbol (intToRealVec p + intToRealVec (-q)) (u p) (u (-q)))) ≤
        cVecNorm (symLeraySymbol (intToRealVec p + intToRealVec q) (u p) (u q)) +
          cVecNorm (symLeraySymbol (intToRealVec p + intToRealVec (-q)) (u p) (u (-q)))
      linarith [cVecNorm_nonneg (symLeraySymbol (intToRealVec p + intToRealVec q) (u p) (u q)),
        cVecNorm_nonneg (symLeraySymbol (intToRealVec p + intToRealVec (-q)) (u p) (u (-q)))]
  have hhRaw_eq_hPair : ∀ p : Wavevector,
      (∑' q : Wavevector, hRaw p q) = ∑' q : Wavevector, hPair p q := by
    intro p
    by_cases hp : p = 0
    · subst hp
      have h1 : ∀ q, hRaw 0 q = 0 := fun q => by
        dsimp [hRaw]; rw [hu0_zero, symLeraySymbol_zero_left, (cVecNorm_eq_zero_iff 0).mpr rfl]
      have h2 : ∀ q, hPair 0 q = 0 := fun q => by simp [hPair]
      simp [h1, h2]
    · have hneg_eq : (∑' q : Wavevector, hRaw p q) = ∑' q : Wavevector, hRaw p (-q) :=
        ((Equiv.neg Wavevector).tsum_eq (hRaw p)).symm
      have havg : (∑' q : Wavevector, hRaw p q) =
          (1 / 2 : ℝ) * ∑' q : Wavevector, (hRaw p q + hRaw p (-q)) := by
        rw [(hhRaw_s p).tsum_add (hhRaw_neg_s p), ← hneg_eq]; ring
      rw [havg, ← tsum_mul_left]
      congr 1; ext q
      by_cases hq : q = 0
      · subst hq
        have hzero : hRaw p 0 = 0 := by
          dsimp [hRaw]; rw [hu0_zero, symLeraySymbol_zero_right, (cVecNorm_eq_zero_iff 0).mpr rfl]
        simp [hPair, hzero]
      · have hpq : ¬ (p = 0 ∨ q = 0) := by tauto
        simp only [hPair, hpq, ↓reduceIte, pairedLerayKernel, hRaw]
        have hsub : intToRealVec p + intToRealVec (-q) = intToRealVec p - intToRealVec q := by
          rw [intToRealVec_neg]; ext i; simp [sub_eq_add_neg]
        rw [hreal q, hsub]
  -- Summability in p of ∑' q, hPair p q (bounded by x0 p * torusXZeroNorm u)
  have hhPair_outer_s : Summable fun p : Wavevector => ∑' q : Wavevector, hPair p q := by
    refine Summable.of_nonneg_of_le
      (fun p => tsum_nonneg (hhPair_nn p))
      (fun p => ?_) (hu0.mul_right (torusXZeroNorm u))
    rw [← hhRaw_eq_hPair p]
    by_cases hp : p = 0
    · subst hp
      have : ∀ q, hRaw 0 q = 0 := fun q => by
        dsimp [hRaw]; rw [hu0_zero, symLeraySymbol_zero_left, (cVecNorm_eq_zero_iff 0).mpr rfl]
      simp [this]
    · simp only [hp, ↓reduceIte]
      have hle : (∑' q : Wavevector, hRaw p q) ≤ ∑' q : Wavevector, cVecNorm (u p) * x0 q := by
        refine (hhRaw_s p).tsum_le_tsum (fun q => ?_) (hu0.mul_left (cVecNorm (u p)))
        by_cases hq : q = 0
        · subst hq
          have hzero : hRaw p 0 = 0 := by
            dsimp [hRaw]; rw [hu0_zero, symLeraySymbol_zero_right, (cVecNorm_eq_zero_iff 0).mpr rfl]
          simp [x0, hzero]
        · simp only [x0, hq, ↓reduceIte]; exact symLeraySymbol_norm_le _ _ _
      rwa [tsum_mul_left] at hle
  -- Product identity for ∑' p, ∑' q, W(p, q) ‖u_p‖₂ ‖u_q‖₂ = ‖u‖_{𝒳⁻¹} ‖u‖_{𝒳¹}
  set wTerm : Wavevector → Wavevector → ℝ := fun p q =>
    if p = 0 ∨ q = 0 then 0
    else freqRatioWeight (intToRealVec p) (intToRealVec q) * cVecNorm (u p) * cVecNorm (u q)
  have hwTerm_eq : ∀ p q : Wavevector,
      wTerm p q = (1 / 2 : ℝ) * (x1 p * xm1 q + xm1 p * x1 q) := by
    intro p q; dsimp [wTerm, x1, xm1]
    by_cases hp : p = 0
    · simp [hp]
    · by_cases hq : q = 0
      · simp [hq]
      · simp only [hp, hq, or_self, ↓reduceIte]; unfold freqRatioWeight; ring
  have hw_inner_s : ∀ p : Wavevector, Summable (wTerm p) := by
    intro p
    rw [show wTerm p = fun q => (1 / 2 : ℝ) * (x1 p * xm1 q + xm1 p * x1 q) from
      funext (hwTerm_eq p)]
    exact ((hum1.mul_left (x1 p)).add (hu1.mul_left (xm1 p))).mul_left (1 / 2 : ℝ)
  have hw_outer_eq : ∀ p : Wavevector,
      (∑' q : Wavevector, wTerm p q) =
      (1 / 2 : ℝ) * (x1 p * torusXMinusOneNorm u + xm1 p * torusXOneNorm u) := by
    intro p
    rw [tsum_congr (hwTerm_eq p), tsum_mul_left,
      (hum1.mul_left (x1 p)).tsum_add (hu1.mul_left (xm1 p)),
      tsum_mul_left, tsum_mul_left]
    rfl
  have hw_outer_s : Summable fun p : Wavevector => ∑' q : Wavevector, wTerm p q := by
    rw [show (fun p : Wavevector => ∑' q : Wavevector, wTerm p q) =
      fun p => (1 / 2 : ℝ) * (x1 p * torusXMinusOneNorm u + xm1 p * torusXOneNorm u) from
      funext hw_outer_eq]
    exact ((hu1.mul_right (torusXMinusOneNorm u)).add
      (hum1.mul_right (torusXOneNorm u))).mul_left (1 / 2 : ℝ)
  have hw_total : (∑' p : Wavevector, ∑' q : Wavevector, wTerm p q) =
      torusXMinusOneNorm u * torusXOneNorm u := by
    rw [tsum_congr hw_outer_eq, tsum_mul_left,
      (hu1.mul_right (torusXMinusOneNorm u)).tsum_add (hum1.mul_right (torusXOneNorm u)),
      tsum_mul_right, tsum_mul_right]
    change (1 / 2 : ℝ) * (torusXOneNorm u * torusXMinusOneNorm u +
      torusXMinusOneNorm u * torusXOneNorm u) = _
    ring
  -- Expand dualSq = ∑' p, ∑' q, ‖u_p‖₂ ‖u_q‖₂ tr(M(p, u_p) M(q, u_q))
  set trTerm : Wavevector → Wavevector → ℝ := fun p q =>
    if p = 0 ∨ q = 0 then 0
    else cVecNorm (u p) * cVecNorm (u q) *
      dualTensorPairing (intToRealVec p) (intToRealVec q) (u p) (u q)
  have htrTerm_eq : ∀ p q : Wavevector,
      trTerm p q = ∑ i : Fin 3, ∑ j : Fin 3, mTerm i j p * mTerm i j q := by
    intro p q; dsimp [trTerm, mTerm]
    by_cases hp : p = 0
    · simp [hp]
    · by_cases hq : q = 0
      · simp [hq]
      · simp only [hp, hq, or_self, ↓reduceIte]
        unfold dualTensorPairing
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have htr_inner_s : ∀ p : Wavevector, Summable (trTerm p) := by
    intro p
    rw [show trTerm p = fun q => ∑ i : Fin 3, ∑ j : Fin 3, mTerm i j p * mTerm i j q from
      funext (htrTerm_eq p)]
    exact summable_sum fun i _ =>
      summable_sum fun j _ => (hm_sum i j).mul_left (mTerm i j p)
  have htr_outer_eq : ∀ p : Wavevector,
      (∑' q : Wavevector, trTerm p q) =
      ∑ i : Fin 3, ∑ j : Fin 3, mTerm i j p * (∑' q : Wavevector, mTerm i j q) := by
    intro p
    rw [tsum_congr (htrTerm_eq p),
      Summable.tsum_finsetSum fun i _ =>
        summable_sum fun j _ => (hm_sum i j).mul_left (mTerm i j p)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Summable.tsum_finsetSum fun j _ => (hm_sum i j).mul_left (mTerm i j p)]
    exact Finset.sum_congr rfl fun j _ => tsum_mul_left
  have htr_outer_s : Summable fun p : Wavevector => ∑' q : Wavevector, trTerm p q := by
    rw [show (fun p : Wavevector => ∑' q : Wavevector, trTerm p q) =
      fun p => ∑ i : Fin 3, ∑ j : Fin 3, mTerm i j p * (∑' q : Wavevector, mTerm i j q) from
      funext htr_outer_eq]
    exact summable_sum fun i _ =>
      summable_sum fun j _ => (hm_sum i j).mul_right _
  have htr_total : (∑' p : Wavevector, ∑' q : Wavevector, trTerm p q) = dualSq := by
    rw [tsum_congr htr_outer_eq,
      Summable.tsum_finsetSum fun i _ =>
        summable_sum fun j _ => (hm_sum i j).mul_right _]
    dsimp [dualSq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Summable.tsum_finsetSum fun j _ => (hm_sum i j).mul_right _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tsum_mul_right, sq]
  -- Combine hPair + trTerm ≤ (11/32) * wTerm pointwise and sum over (p, q)
  have hcomb_bound : (∑' p : Wavevector, ∑' q : Wavevector, hPair p q) + dualSq ≤
      (11 / 32 : ℝ) * torusXMinusOneNorm u * torusXOneNorm u := by
    rw [← htr_total, ← hhPair_outer_s.tsum_add htr_outer_s, mul_assoc, ← hw_total, ← tsum_mul_left]
    refine (hhPair_outer_s.add htr_outer_s).tsum_le_tsum (fun p => ?_)
      (hw_outer_s.mul_left (11 / 32 : ℝ))
    rw [← (hhPair_s p).tsum_add (htr_inner_s p), ← tsum_mul_left]
    refine ((hhPair_s p).add (htr_inner_s p)).tsum_le_tsum (fun q => ?_)
      ((hw_inner_s p).mul_left (11 / 32 : ℝ))
    dsimp [hPair, trTerm, wTerm]
    split_ifs with hpq0
    · simp
    · have hp0 : p ≠ 0 := fun h => hpq0 (Or.inl h)
      have hq0 : q ≠ 0 := fun h => hpq0 (Or.inr h)
      have hpR : intToRealVec p ≠ 0 := fun h => hp0 ((intToRealVec_eq_zero_iff p).mp h)
      have hqR : intToRealVec q ≠ 0 := fun h => hq0 ((intToRealVec_eq_zero_iff q).mp h)
      simpa [mul_assoc] using
        pointwise_solenoidal_duality_bound_11_32 hpR hqR (hdiv p) (hdiv q)
  -- Bound every finite partial sum ∑_{k ∈ F} (if k = 0 then 0 else ‖𝒩(u)_k‖₂ / |k|)
  set fN : Wavevector → ℝ := fun k =>
    if k = 0 then 0 else cVecNorm (torusConvectiveNonlinearity u k) / vecNorm (intToRealVec k)
  have hfN_nn : ∀ k, 0 ≤ fN k := fun k => by
    dsimp [fN]; split_ifs <;> [exact le_rfl; exact div_nonneg (cVecNorm_nonneg _) (vecNorm_nonneg _)]
  have hfin_bound : ∀ F : Finset Wavevector,
      (∑ k ∈ F, fN k) ≤ (∑' p : Wavevector, ∑' q : Wavevector, hPair p q) := by
    intro F
    set g : Wavevector → Wavevector → ℝ := fun k p =>
      if k = 0 then 0 else cVecNorm (symLeraySymbol (intToRealVec k) (u p) (u (k - p)))
    have hg_s : ∀ k : Wavevector, Summable (g k) := by
      intro k; dsimp [g]
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        refine Summable.of_nonneg_of_le (fun _ => cVecNorm_nonneg _) (fun p => ?_)
          (hu0.mul_right (torusXZeroNorm u))
        by_cases hp : p = 0
        · rw [hp, hu0_zero, symLeraySymbol_zero_left, (cVecNorm_eq_zero_iff 0).mpr rfl]; simp
        · simp only [hp, ↓reduceIte]
          exact (symLeraySymbol_norm_le _ _ _).trans
            (mul_le_mul_of_nonneg_left (cVecNorm_le_torusXZeroNorm hmz hu0 (k - p))
              (cVecNorm_nonneg _))
    have hstep1 : (∑ k ∈ F, fN k) ≤ ∑ k ∈ F, ∑' p : Wavevector, g k p := by
      refine Finset.sum_le_sum fun k _ => ?_
      dsimp [fN, g]
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        exact torusConvectiveNonlinearity_mode_norm_le hmz hdiv hu0 hk
    rw [← Summable.tsum_finsetSum (fun k _ => hg_s k)] at hstep1
    refine hstep1.trans ?_
    refine (summable_sum (s := F) fun k _ => hg_s k).tsum_le_tsum (fun p => ?_) hhPair_outer_s
    rw [← hhRaw_eq_hPair p]
    -- Reindex k ∈ F ↦ q = k - p ∈ F.image (· - p) and apply sum_le_tsum
    have hle_img : (∑ k ∈ F, g k p) ≤ ∑ k ∈ F, hRaw p (k - p) := by
      refine Finset.sum_le_sum fun k _ => ?_
      dsimp [g, hRaw]
      by_cases hk : k = 0
      · simp [hk, cVecNorm_nonneg]
      · simp only [hk, ↓reduceIte]
        have : intToRealVec k = intToRealVec p + intToRealVec (k - p) := by
          rw [← intToRealVec_add]; congr 1; abel
        rw [this]
    have himg_eq : (∑ k ∈ F, hRaw p (k - p)) =
        ∑ q ∈ F.image (fun k => k - p), hRaw p q := by
      rw [Finset.sum_image]
      intro k1 _ k2 _ h; exact sub_left_inj.mp h
    rw [himg_eq] at hle_img
    exact hle_img.trans
      ((hhRaw_s p).sum_le_tsum (F.image fun k => k - p) fun q _ => cVecNorm_nonneg _)
  have hfN_sum : TorusSummableXMinusOne (torusConvectiveNonlinearity u) :=
    summable_of_sum_le hfN_nn hfin_bound
  have hfN_tsum_le : torusXMinusOneNorm (torusConvectiveNonlinearity u) ≤
      ∑' p : Wavevector, ∑' q : Wavevector, hPair p q :=
    Real.tsum_le_of_sum_le hfN_nn hfin_bound
  exact ⟨hfN_sum, by linarith⟩

/-- Finite-support corollary on `𝕋³`: every mean-zero, divergence-free, Hermitian
reality-symmetric trigonometric polynomial `u` supported in a finite mode set `D ⊂ ℤ³`
satisfies the `11 / 32` critical Lei–Lin bilinear inequality. -/
theorem torus_finset_navierStokes_leiLin_bilinear_bound_11_32
    (D : Finset Wavevector) {u : TorusVelocity}
    (hsupp : ∀ k : Wavevector, k ∉ D → u k = 0)
    (hmz : IsMeanZero u) (hdiv : IsTorusDivergenceFree u) (hreal : IsTorusRealitySymmetric u) :
    TorusSummableXMinusOne (torusConvectiveNonlinearity u) ∧
      torusXMinusOneNorm (torusConvectiveNonlinearity u) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          (∑ p ∈ D,
            if p = 0 then (0 : ℝ)
            else solenoidalDualTensor (intToRealVec p) (u p) i j * cVecNorm (u p)) ^ 2 ≤
        (11 / 32 : ℝ) *
          (∑ p ∈ D, if p = 0 then (0 : ℝ) else cVecNorm (u p) / vecNorm (intToRealVec p)) *
          (∑ p ∈ D, if p = 0 then (0 : ℝ) else vecNorm (intToRealVec p) * cVecNorm (u p)) := by
  have hu1 : TorusSummableXOne u := by
    refine summable_of_ne_finset_zero (s := D) fun k hk => ?_
    rw [hsupp k hk, (cVecNorm_eq_zero_iff 0).mpr rfl]; simp
  obtain ⟨hsum, hbound⟩ :=
    torus_tsum_navierStokes_leiLin_bilinear_bound_11_32 hmz hdiv hreal hu1
  have hxm1_eq : torusXMinusOneNorm u =
      ∑ p ∈ D, if p = 0 then (0 : ℝ) else cVecNorm (u p) / vecNorm (intToRealVec p) := by
    unfold torusXMinusOneNorm
    refine tsum_eq_sum fun k hk => ?_
    rw [hsupp k hk, (cVecNorm_eq_zero_iff 0).mpr rfl]; simp
  have hx1_eq : torusXOneNorm u =
      ∑ p ∈ D, if p = 0 then (0 : ℝ) else vecNorm (intToRealVec p) * cVecNorm (u p) := by
    unfold torusXOneNorm
    refine tsum_eq_sum fun k hk => ?_
    rw [hsupp k hk, (cVecNorm_eq_zero_iff 0).mpr rfl]; simp
  have hm_eq : ∀ i j : Fin 3,
      (∑' p : Wavevector,
        if p = 0 then (0 : ℝ)
        else solenoidalDualTensor (intToRealVec p) (u p) i j * cVecNorm (u p)) =
      ∑ p ∈ D,
        if p = 0 then (0 : ℝ)
        else solenoidalDualTensor (intToRealVec p) (u p) i j * cVecNorm (u p) := by
    intro i j
    refine tsum_eq_sum fun k hk => ?_
    rw [hsupp k hk, (cVecNorm_eq_zero_iff 0).mpr rfl]; simp
  simp_rw [hxm1_eq, hx1_eq, hm_eq] at hbound
  exact ⟨hsum, hbound⟩

/-! ### 2. Whole-Space 3D Navier–Stokes on `ℝ³` -/

/-- Three-dimensional continuous-frequency Fourier velocity field `û : ℝ³ → ℂ³` on `ℝ³`. -/
abbrev R3FourierVelocity : Type := Vec3R → Vec3C

/-- Pointwise Fourier incompressibility `ξ · û(ξ) = 0` for all `ξ ∈ ℝ³` (stated for a pointwise
representative `û : ℝ³ → ℂ³`; any a.e.-solenoidal equivalence class admits a pointwise solenoidal
representative agreeing a.e. with identical `𝒳^{±1}(ℝ³)` norms and convolution integral). -/
def IsR3DivergenceFree (u : R3FourierVelocity) : Prop :=
  ∀ ξ : Vec3R, realComplexDot ξ (u ξ) = 0

/-- Pointwise Hermitian reality symmetry `û(-ξ) = conj(û(ξ))` for all `ξ ∈ ℝ³` (stated for a
pointwise representative `û : ℝ³ → ℂ³`; any a.e.-Hermitian, a.e.-solenoidal equivalence class admits
the canonical pointwise solenoidal Hermitian representative
`ξ ↦ (1/2) ℙ_ξ (û(ξ) + conj(û(-ξ)))` for `ξ ≠ 0` and `0` at `ξ = 0`). -/
def IsR3RealitySymmetric (u : R3FourierVelocity) : Prop :=
  ∀ ξ : Vec3R, u (-ξ) = conjVec (u ξ)

/-- Critical Lei–Lin norm `‖u‖_{𝒳⁻¹(ℝ³)} = ∫_{ℝ³} |ξ|⁻¹ ‖û(ξ)‖₂ dξ` on `ℝ³`. -/
noncomputable def r3XMinusOneNorm (u : R3FourierVelocity) : ℝ :=
  ∫ ξ : Vec3R, cVecNorm (u ξ) / vecNorm ξ

/-- Dissipative Lei–Lin norm `‖u‖_{𝒳¹(ℝ³)} = ∫_{ℝ³} |ξ| ‖û(ξ)‖₂ dξ` on `ℝ³`. -/
noncomputable def r3XOneNorm (u : R3FourierVelocity) : ℝ :=
  ∫ ξ : Vec3R, vecNorm ξ * cVecNorm (u ξ)

/-- Physical 3D whole-space Navier–Stokes Fourier convective nonlinearity
`𝒩_{ℝ³}(û)(ξ) = -i ℙ_ξ ∫_{ℝ³} ((ξ - η) · û(η)) û(ξ - η) dη` (`0` at `ξ = 0`), corresponding to
`-ℙ div(u ⊗ u)` under the unit-normalized Fourier convolution `(û * û)(ξ) = ∫ û(η) ⊗ û(ξ - η) dη`. -/
noncomputable def r3ConvectiveNonlinearity (u : R3FourierVelocity) (ξ : Vec3R) : Vec3C :=
  if vecNorm ξ = 0 then 0
  else fun j =>
    (-Complex.I) * lerayProject ξ
      (fun m => ∫ η : Vec3R, realComplexDot (ξ - η) (u η) * u (ξ - η) m) j

private theorem continuous_vecNormSq : Continuous vecNormSq := by
  unfold vecNormSq vecDot
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)

private theorem continuous_vecNorm : Continuous vecNorm :=
  Real.continuous_sqrt.comp continuous_vecNormSq

private theorem continuous_cVecNormSq : Continuous cVecNormSq := by
  unfold cVecNormSq
  exact continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)

private theorem continuous_cVecNorm : Continuous cVecNorm :=
  Real.continuous_sqrt.comp continuous_cVecNormSq

private theorem volume_singleton_zero_vec3R : (volume ({0} : Set Vec3R)) = 0 := by
  have heq : ({0} : Set Vec3R) = Set.pi Set.univ (fun _ : Fin 3 => ({0} : Set ℝ)) := by
    ext x; simp [funext_iff]
  rw [heq, MeasureTheory.volume_pi_pi]
  simp

private theorem ae_ne_zero_vec3R : ∀ᵐ ξ : Vec3R ∂volume, ξ ≠ 0 := by
  rw [ae_iff]
  have : {ξ : Vec3R | ¬ ξ ≠ 0} = ({0} : Set Vec3R) := by ext ξ; simp
  rw [this]; exact volume_singleton_zero_vec3R

private theorem cVecNorm_integral_le {f : Vec3R → Vec3C}
    (hf : ∀ m : Fin 3, Integrable (fun η => f η m) volume)
    (hnorm : Integrable (fun η => cVecNorm (f η)) volume) :
    cVecNorm (fun m => ∫ η : Vec3R, f η m) ≤ ∫ η : Vec3R, cVecNorm (f η) := by
  set V : Vec3C := fun m => ∫ η : Vec3R, f η m
  by_cases hV0 : cVecNorm V = 0
  · rw [hV0]; exact integral_nonneg fun η => cVecNorm_nonneg (f η)
  · have hV_pos : 0 < cVecNorm V := lt_of_le_of_ne (cVecNorm_nonneg V) (Ne.symm hV0)
    have hre_int : ∀ m : Fin 3, Integrable (fun η => (f η m).re) volume := fun m =>
      Complex.reCLM.integrable_comp (hf m)
    have him_int : ∀ m : Fin 3, Integrable (fun η => (f η m).im) volume := fun m =>
      Complex.imCLM.integrable_comp (hf m)
    have hre_eq : ∀ m : Fin 3, (V m).re = ∫ η : Vec3R, (f η m).re := fun m =>
      (Complex.reCLM.integral_comp_comm (hf m)).symm
    have him_eq : ∀ m : Fin 3, (V m).im = ∫ η : Vec3R, (f η m).im := fun m =>
      (Complex.imCLM.integral_comp_comm (hf m)).symm
    have hV_sq : cVecNorm V ^ 2 =
        ∫ η : Vec3R, ∑ m : Fin 3, ((f η m).re * (V m).re + (f η m).im * (V m).im) := by
      rw [cVecNorm_sq]; unfold cVecNormSq
      have hterm : ∀ m : Fin 3, Complex.normSq (V m) =
          ∫ η : Vec3R, ((f η m).re * (V m).re + (f η m).im * (V m).im) := by
        intro m
        have hns : Complex.normSq (V m) =
            (∫ η : Vec3R, (f η m).re) * (V m).re +
            (∫ η : Vec3R, (f η m).im) * (V m).im := by
          rw [Complex.normSq_apply]
          exact congrArg₂ (· + ·) (congrArg (· * (V m).re) (hre_eq m))
            (congrArg (· * (V m).im) (him_eq m))
        rw [hns, ← integral_mul_const, ← integral_mul_const,
          ← integral_add ((hre_int m).mul_const _) ((him_int m).mul_const _)]
      simp_rw [hterm]
      exact (integral_finsetSum _ fun m _ =>
        ((hre_int m).mul_const _).add ((him_int m).mul_const _)).symm
    have hpt : ∀ η : Vec3R,
        ∑ m : Fin 3, ((f η m).re * (V m).re + (f η m).im * (V m).im) ≤
        cVecNorm (f η) * cVecNorm V := by
      intro η
      have heq : ∑ m : Fin 3, ((f η m).re * (V m).re + (f η m).im * (V m).im) =
          (cHermDot (f η) V).re := by
        unfold cHermDot
        simp [Fin.sum_univ_three, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      rw [heq]; exact (Complex.re_le_norm _).trans (cHermDot_norm_le (f η) V)
    have hint_lhs : Integrable (fun η : Vec3R =>
        ∑ m : Fin 3, ((f η m).re * (V m).re + (f η m).im * (V m).im)) volume :=
      integrable_finsetSum _ fun m _ =>
        ((hre_int m).mul_const _).add ((him_int m).mul_const _)
    have hle_sq : cVecNorm V ^ 2 ≤ (∫ η : Vec3R, cVecNorm (f η)) * cVecNorm V := by
      rw [hV_sq, ← integral_mul_const]
      exact integral_mono hint_lhs (hnorm.mul_const _) hpt
    nlinarith

private theorem lerayProject_integral (ξ : Vec3R) {g : Vec3R → Vec3C}
    (hg : ∀ m : Fin 3, Integrable (fun η => g η m) volume) (j : Fin 3) :
    lerayProject ξ (fun m => ∫ η : Vec3R, g η m) j =
      ∫ η : Vec3R, lerayProject ξ (g η) j := by
  unfold lerayProject
  by_cases h0 : vecNormSq ξ = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hdot : realComplexDot ξ (fun m => ∫ η : Vec3R, g η m) =
        ∫ η : Vec3R, realComplexDot ξ (g η) := by
      unfold realComplexDot
      simp_rw [← integral_const_mul]
      exact (integral_finsetSum _ fun m _ => (hg m).const_mul (ξ m : ℂ)).symm
    have hdot_i : Integrable (fun η => realComplexDot ξ (g η)) volume :=
      integrable_finsetSum _ fun m _ => (hg m).const_mul (ξ m : ℂ)
    rw [hdot]
    have hdiv : (∫ η : Vec3R, realComplexDot ξ (g η)) / (vecNormSq ξ : ℂ) * (ξ j : ℂ) =
        ∫ η : Vec3R, (realComplexDot ξ (g η) / (vecNormSq ξ : ℂ) * (ξ j : ℂ)) := by
      have : ∀ z : ℂ, z / (vecNormSq ξ : ℂ) * (ξ j : ℂ) =
          ((ξ j : ℂ) / (vecNormSq ξ : ℂ)) * z := fun z => by ring
      simp_rw [this, integral_const_mul]
    have hdiv_i : Integrable
        (fun η => realComplexDot ξ (g η) / (vecNormSq ξ : ℂ) * (ξ j : ℂ)) volume := by
      have : (fun η => realComplexDot ξ (g η) / (vecNormSq ξ : ℂ) * (ξ j : ℂ)) =
          fun η => ((ξ j : ℂ) / (vecNormSq ξ : ℂ)) * realComplexDot ξ (g η) := by
        ext η; ring
      rw [this]; exact hdot_i.const_mul _
    rw [hdiv, ← integral_sub (hg j) hdiv_i]

private theorem measurable_symLeraySymbol_norm :
    Measurable fun z : Vec3R × (Vec3C × Vec3C) =>
      cVecNorm (symLeraySymbol z.1 z.2.1 z.2.2) := by
  refine continuous_cVecNorm.measurable.comp ?_
  rw [measurable_pi_iff]
  intro j
  have hm_norm : Measurable fun z : Vec3R × (Vec3C × Vec3C) => vecNorm z.1 :=
    continuous_vecNorm.measurable.comp measurable_fst
  have hm_sq : Measurable fun z : Vec3R × (Vec3C × Vec3C) => vecNormSq z.1 :=
    continuous_vecNormSq.measurable.comp measurable_fst
  have hm_c1 : ∀ i : Fin 3, Measurable fun z : Vec3R × (Vec3C × Vec3C) => z.1 i := fun i =>
    ((continuous_apply i).comp continuous_fst).measurable
  have hm_a : ∀ i : Fin 3, Measurable fun z : Vec3R × (Vec3C × Vec3C) => z.2.1 i := fun i =>
    ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).measurable
  have hm_b : ∀ i : Fin 3, Measurable fun z : Vec3R × (Vec3C × Vec3C) => z.2.2 i := fun i =>
    ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).measurable
  have hm_dot1 : Measurable fun z : Vec3R × (Vec3C × Vec3C) => realComplexDot z.1 z.2.1 := by
    unfold realComplexDot
    exact Finset.measurable_sum _ fun i _ =>
      (Complex.continuous_ofReal.measurable.comp (hm_c1 i)).mul (hm_a i)
  have hm_dot2 : Measurable fun z : Vec3R × (Vec3C × Vec3C) => realComplexDot z.1 z.2.2 := by
    unfold realComplexDot
    exact Finset.measurable_sum _ fun i _ =>
      (Complex.continuous_ofReal.measurable.comp (hm_c1 i)).mul (hm_b i)
  have hm_lp1 : ∀ m : Fin 3,
      Measurable fun z : Vec3R × (Vec3C × Vec3C) => lerayProject z.1 z.2.1 m := by
    intro m
    have heq : (fun z : Vec3R × (Vec3C × Vec3C) => lerayProject z.1 z.2.1 m) =
        fun z => if vecNormSq z.1 = 0 then (0 : ℂ)
          else z.2.1 m - (realComplexDot z.1 z.2.1 / (vecNormSq z.1 : ℂ)) * (z.1 m : ℂ) := by
      ext z; unfold lerayProject; split_ifs <;> rfl
    rw [heq]
    have hset : MeasurableSet {z : Vec3R × (Vec3C × Vec3C) | vecNormSq z.1 = 0} :=
      hm_sq (MeasurableSet.singleton 0)
    refine Measurable.ite hset measurable_const ?_
    exact (hm_a m).sub
      ((hm_dot1.div (Complex.continuous_ofReal.measurable.comp hm_sq)).mul
        (Complex.continuous_ofReal.measurable.comp (hm_c1 m)))
  have hm_lp2 : ∀ m : Fin 3,
      Measurable fun z : Vec3R × (Vec3C × Vec3C) => lerayProject z.1 z.2.2 m := by
    intro m
    have heq : (fun z : Vec3R × (Vec3C × Vec3C) => lerayProject z.1 z.2.2 m) =
        fun z => if vecNormSq z.1 = 0 then (0 : ℂ)
          else z.2.2 m - (realComplexDot z.1 z.2.2 / (vecNormSq z.1 : ℂ)) * (z.1 m : ℂ) := by
      ext z; unfold lerayProject; split_ifs <;> rfl
    rw [heq]
    have hset : MeasurableSet {z : Vec3R × (Vec3C × Vec3C) | vecNormSq z.1 = 0} :=
      hm_sq (MeasurableSet.singleton 0)
    refine Measurable.ite hset measurable_const ?_
    exact (hm_b m).sub
      ((hm_dot2.div (Complex.continuous_ofReal.measurable.comp hm_sq)).mul
        (Complex.continuous_ofReal.measurable.comp (hm_c1 m)))
  have heq_sym : (fun z : Vec3R × (Vec3C × Vec3C) => symLeraySymbol z.1 z.2.1 z.2.2 j) =
      fun z => if vecNorm z.1 = 0 then (0 : ℂ)
        else ((1 / (2 * vecNorm z.1) : ℝ) : ℂ) *
          (realComplexDot z.1 z.2.1 * lerayProject z.1 z.2.2 j +
            realComplexDot z.1 z.2.2 * lerayProject z.1 z.2.1 j) := by
    ext z; unfold symLeraySymbol; split_ifs <;> rfl
  rw [heq_sym]
  have hset_sym : MeasurableSet {z : Vec3R × (Vec3C × Vec3C) | vecNorm z.1 = 0} :=
    hm_norm (MeasurableSet.singleton 0)
  refine Measurable.ite hset_sym measurable_const ?_
  exact (Complex.continuous_ofReal.measurable.comp
    (measurable_const.div (measurable_const.mul hm_norm))).mul
    ((hm_dot1.mul (hm_lp2 j)).add (hm_dot2.mul (hm_lp1 j)))

private theorem measurable_solenoidalDualTensor (i j : Fin 3) :
    Measurable fun z : Vec3R × Vec3C => solenoidalDualTensor z.1 z.2 i j := by
  unfold solenoidalDualTensor
  have hm_p : Measurable fun z : Vec3R × Vec3C => vecNorm z.1 :=
    continuous_vecNorm.measurable.comp measurable_fst
  have hm_a : Measurable fun z : Vec3R × Vec3C => cVecNorm z.2 :=
    continuous_cVecNorm.measurable.comp measurable_snd
  have hset : MeasurableSet {z : Vec3R × Vec3C | vecNorm z.1 = 0 ∨ cVecNorm z.2 = 0} :=
    (hm_p (MeasurableSet.singleton 0)).union (hm_a (MeasurableSet.singleton 0))
  refine Measurable.ite hset measurable_const ?_
  have hpi : ∀ k : Fin 3, Measurable fun z : Vec3R × Vec3C => z.1 k / vecNorm z.1 := fun k =>
    (((continuous_apply k).comp continuous_fst).measurable).div hm_p
  have hai : ∀ k : Fin 3, Measurable fun z : Vec3R × Vec3C => z.2 k / (cVecNorm z.2 : ℂ) :=
    fun k => (((continuous_apply k).comp continuous_snd).measurable).div
      (Complex.continuous_ofReal.measurable.comp hm_a)
  exact (measurable_const.mul (((hpi i).mul (hpi j)).sub measurable_const)).sub
    (measurable_const.mul
      ((Complex.continuous_re.measurable.comp
        ((hai i).mul (Complex.continuous_conj.measurable.comp (hai j)))).sub measurable_const))

private theorem measurable_r3ConvectiveMap :
    Measurable fun z : Vec3R × Vec3C =>
      if vecNorm z.1 = 0 then (0 : Vec3C)
      else fun j => (-Complex.I) * lerayProject z.1 z.2 j := by
  rw [measurable_pi_iff]
  intro j
  have hm_norm : Measurable fun z : Vec3R × Vec3C => vecNorm z.1 :=
    continuous_vecNorm.measurable.comp measurable_fst
  have hm_sq : Measurable fun z : Vec3R × Vec3C => vecNormSq z.1 :=
    continuous_vecNormSq.measurable.comp measurable_fst
  have hm_c1 : ∀ i : Fin 3, Measurable fun z : Vec3R × Vec3C => z.1 i := fun i =>
    ((continuous_apply i).comp continuous_fst).measurable
  have hm_v : ∀ i : Fin 3, Measurable fun z : Vec3R × Vec3C => z.2 i := fun i =>
    ((continuous_apply i).comp continuous_snd).measurable
  have hm_dot : Measurable fun z : Vec3R × Vec3C => realComplexDot z.1 z.2 := by
    unfold realComplexDot
    exact Finset.measurable_sum _ fun i _ =>
      (Complex.continuous_ofReal.measurable.comp (hm_c1 i)).mul (hm_v i)
  have hm_lp : Measurable fun z : Vec3R × Vec3C => lerayProject z.1 z.2 j := by
    have heq : (fun z : Vec3R × Vec3C => lerayProject z.1 z.2 j) =
        fun z => if vecNormSq z.1 = 0 then (0 : ℂ)
          else z.2 j - (realComplexDot z.1 z.2 / (vecNormSq z.1 : ℂ)) * (z.1 j : ℂ) := by
      ext z; unfold lerayProject; split_ifs <;> rfl
    rw [heq]
    refine Measurable.ite (hm_sq (MeasurableSet.singleton 0)) measurable_const ?_
    exact (hm_v j).sub
      ((hm_dot.div (Complex.continuous_ofReal.measurable.comp hm_sq)).mul
        (Complex.continuous_ofReal.measurable.comp (hm_c1 j)))
  have heq_j : (fun z : Vec3R × Vec3C =>
      (if vecNorm z.1 = 0 then (0 : Vec3C)
        else fun k => (-Complex.I) * lerayProject z.1 z.2 k) j) =
      fun z => if vecNorm z.1 = 0 then (0 : ℂ) else (-Complex.I) * lerayProject z.1 z.2 j := by
    ext z; split_ifs <;> rfl
  rw [heq_j]
  exact Measurable.ite (hm_norm (MeasurableSet.singleton 0)) measurable_const
    (measurable_const.mul hm_lp)

set_option maxHeartbeats 800000 in
/-- **Improved Integrated `11 / 32` Critical Lei–Lin Bilinear Theorem on `ℝ³`**:
For every measurable, divergence-free, Hermitian reality-symmetric Fourier velocity field
`û ∈ 𝒳⁻¹(ℝ³) ∩ 𝒳¹(ℝ³)`, the physical 3D Navier–Stokes convective nonlinearity
`𝒩_{ℝ³}(û)` is strongly measurable, belongs to `𝒳⁻¹(ℝ³)` (its weighted norm integrand
`ξ ↦ ‖𝒩_{ℝ³}(û)(ξ)‖₂ / |ξ|` is Bochner-integrable on `ℝ³`), and satisfies
`‖𝒩_{ℝ³}(û)‖_{𝒳⁻¹(ℝ³)} + ∑_{i,j} (∫_{ℝ³} M(ξ, û(ξ))_{i,j} ‖û(ξ)‖₂ dξ)² ≤ (11 / 32) ‖u‖_{𝒳⁻¹} ‖u‖_{𝒳¹}`. -/
theorem r3_navierStokes_leiLin_bilinear_bound_11_32 {u : R3FourierVelocity}
    (hmeas : AEStronglyMeasurable u volume)
    (hdiv : IsR3DivergenceFree u) (hreal : IsR3RealitySymmetric u)
    (hum1 : Integrable (fun ξ : Vec3R => cVecNorm (u ξ) / vecNorm ξ) volume)
    (hu1 : Integrable (fun ξ : Vec3R => vecNorm ξ * cVecNorm (u ξ)) volume) :
    AEStronglyMeasurable (r3ConvectiveNonlinearity u) volume ∧
      Integrable (fun ξ : Vec3R => cVecNorm (r3ConvectiveNonlinearity u ξ) / vecNorm ξ) volume ∧
      r3XMinusOneNorm (r3ConvectiveNonlinearity u) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          (∫ ξ : Vec3R, solenoidalDualTensor ξ (u ξ) i j * cVecNorm (u ξ)) ^ 2 ≤
        (11 / 32 : ℝ) * r3XMinusOneNorm u * r3XOneNorm u := by
  -- Step 1: u ∈ L¹(ℝ³) by 1 ≤ (|ξ|⁻¹ + |ξ|) / 2 for ξ ≠ 0
  have hu0 : Integrable (fun ξ : Vec3R => cVecNorm (u ξ)) volume := by
    refine Integrable.mono' ((hum1.add hu1).mul_const (1 / 2 : ℝ))
      (continuous_cVecNorm.comp_aestronglyMeasurable hmeas) ?_
    filter_upwards [ae_ne_zero_vec3R] with ξ hξ
    rw [Real.norm_of_nonneg (cVecNorm_nonneg (u ξ))]
    have hpos : 0 < vecNorm ξ := (vecNorm_pos_iff ξ).mpr hξ
    have h1 : (1 : ℝ) ≤ (1 / vecNorm ξ + vecNorm ξ) / 2 := by
      have hdiff : (1 / vecNorm ξ + vecNorm ξ) / 2 - 1 =
          (vecNorm ξ - 1) ^ 2 / (2 * vecNorm ξ) := by field_simp [ne_of_gt hpos]; ring
      have : 0 ≤ (vecNorm ξ - 1) ^ 2 / (2 * vecNorm ξ) := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1 (cVecNorm_nonneg (u ξ))
    calc cVecNorm (u ξ) = 1 * cVecNorm (u ξ) := (one_mul _).symm
      _ ≤ ((1 / vecNorm ξ + vecNorm ξ) / 2) * cVecNorm (u ξ) := hmul
      _ = (cVecNorm (u ξ) / vecNorm ξ + vecNorm ξ * cVecNorm (u ξ)) * (1 / 2) := by ring
  -- Step 2: Integrability of dual tensor components m_{i,j}(ξ) = M(ξ, u(ξ))_{i,j} ‖u(ξ)‖₂
  set mR3 : Fin 3 → Fin 3 → Vec3R → ℝ := fun i j ξ =>
    solenoidalDualTensor ξ (u ξ) i j * cVecNorm (u ξ)
  have hmR3_int : ∀ i j : Fin 3, Integrable (mR3 i j) volume := by
    intro i j
    have hm_ae : AEStronglyMeasurable (mR3 i j) volume := by
      have hpair : AEMeasurable (fun ξ : Vec3R => (ξ, u ξ)) volume :=
        aemeasurable_id.prodMk hmeas.aemeasurable
      exact ((measurable_solenoidalDualTensor i j).comp_aemeasurable hpair).aestronglyMeasurable.mul
        (continuous_cVecNorm.comp_aestronglyMeasurable hmeas)
    refine Integrable.mono' hu0 hm_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp [mR3]
    simp only [abs_mul, abs_of_nonneg (cVecNorm_nonneg _)]
    simpa using mul_le_mul_of_nonneg_right (solenoidalDualTensor_abs_le ξ (u ξ) i j)
      (cVecNorm_nonneg _)
  -- Step 3: Shear equivalence (p, q) ↦ (p + q, p) and Fubini on ℝ³ × ℝ³
  set eShear : Vec3R × Vec3R ≃ᵐ Vec3R × Vec3R :=
    (MeasurableEquiv.shearAddRight Vec3R).trans MeasurableEquiv.prodComm
  have hmp_e : MeasurePreserving eShear (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap.comp (measurePreserving_prod_add volume volume)
  set K : Vec3R × Vec3R → ℝ := fun z =>
    cVecNorm (symLeraySymbol (z.1 + z.2) (u z.1) (u z.2))
  have hK_ae_meas : AEStronglyMeasurable K (volume.prod volume) := by
    have hu_fst : AEMeasurable (fun z : Vec3R × Vec3R => u z.1) (volume.prod volume) :=
      hmeas.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hu_snd : AEMeasurable (fun z : Vec3R × Vec3R => u z.2) (volume.prod volume) :=
      hmeas.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hadd : AEMeasurable (fun z : Vec3R × Vec3R => z.1 + z.2) (volume.prod volume) :=
      (measurable_fst.add measurable_snd).aemeasurable
    exact (measurable_symLeraySymbol_norm.comp_aemeasurable
      (hadd.prodMk (hu_fst.prodMk hu_snd))).aestronglyMeasurable
  have hdom_prod : Integrable (fun z : Vec3R × Vec3R => cVecNorm (u z.1) * cVecNorm (u z.2))
      (volume.prod volume) := hu0.mul_prod hu0
  have hK_int : Integrable K (volume.prod volume) := by
    refine Integrable.mono' hdom_prod hK_ae_meas (Filter.Eventually.of_forall fun z => ?_)
    dsimp [K]
    simp only [abs_of_nonneg (cVecNorm_nonneg _)]
    exact symLeraySymbol_norm_le _ _ _
  have hKe_int : Integrable (K ∘ eShear.symm) (volume.prod volume) :=
    (hmp_e.symm eShear).integrable_comp_emb eShear.symm.measurableEmbedding |>.mpr hK_int
  have hdom_e_int : Integrable
      ((fun z : Vec3R × Vec3R => cVecNorm (u z.1) * cVecNorm (u z.2)) ∘ eShear.symm)
      (volume.prod volume) :=
    (hmp_e.symm eShear).integrable_comp_emb eShear.symm.measurableEmbedding |>.mpr hdom_prod
  have he_symm : ∀ ξ η : Vec3R, eShear.symm (ξ, η) = (η, ξ - η) := by
    intro ξ η
    apply eShear.symm_apply_eq.mpr
    simp [eShear, MeasurableEquiv.shearAddRight, Equiv.prodShear, MeasurableEquiv.prodComm]
  have hKe_eval : ∀ ξ η : Vec3R,
      (K ∘ eShear.symm) (ξ, η) = cVecNorm (symLeraySymbol ξ (u η) (u (ξ - η))) := by
    intro ξ η
    change K (eShear.symm (ξ, η)) = _
    rw [he_symm ξ η]
    dsimp [K]
    have h1 : η + (ξ - η) = ξ := by abel
    rw [h1]
  have hdom_e_eval : ∀ ξ η : Vec3R,
      ((fun z : Vec3R × Vec3R => cVecNorm (u z.1) * cVecNorm (u z.2)) ∘ eShear.symm) (ξ, η) =
      cVecNorm (u η) * cVecNorm (u (ξ - η)) := by
    intro ξ η
    change (fun z : Vec3R × Vec3R => cVecNorm (u z.1) * cVecNorm (u z.2))
      (eShear.symm (ξ, η)) = _
    rw [he_symm ξ η]
  -- Step 4: For a.e. ξ ≠ 0, cVecNorm (r3ConvectiveNonlinearity u ξ) / |ξ| ≤ ∫ η, (K ∘ eShear.symm)(ξ, η)
  have hsub_int_C : ∀ (f : Vec3R → ℂ) (ξ : Vec3R),
      (∫ η : Vec3R, f (ξ - η)) = ∫ η : Vec3R, f η := by
    intro f ξ
    simpa [sub_eq_add_neg] using
      (integral_neg_eq_self (fun η => f (ξ + η)) volume).trans (integral_add_left_eq_self f ξ)
  have hsub_meas : ∀ ξ : Vec3R, AEStronglyMeasurable (fun η : Vec3R => u (ξ - η)) volume := by
    intro ξ
    have hmp_sub : MeasurePreserving (fun η : Vec3R => ξ - η) volume volume := by
      have : (fun η : Vec3R => ξ - η) = (fun η => ξ + η) ∘ Neg.neg := by
        ext η; simp [sub_eq_add_neg]
      rw [this]
      exact (measurePreserving_add_left volume ξ).comp (Measure.measurePreserving_neg volume)
    exact hmeas.comp_quasiMeasurePreserving hmp_sub.quasiMeasurePreserving
  have hpt_ae : ∀ᵐ ξ : Vec3R ∂volume,
      cVecNorm (r3ConvectiveNonlinearity u ξ) / vecNorm ξ ≤
        ∫ η : Vec3R, (K ∘ eShear.symm) (ξ, η) := by
    filter_upwards [ae_ne_zero_vec3R, hKe_int.prod_right_ae, hdom_e_int.prod_right_ae] with
      ξ hξ hKe_ξ hdom_ξ
    simp_rw [hKe_eval ξ] at hKe_ξ ⊢
    simp_rw [hdom_e_eval ξ] at hdom_ξ
    have hξn_pos : 0 < vecNorm ξ := (vecNorm_pos_iff ξ).mpr hξ
    have hξn_ne : vecNorm ξ ≠ 0 := ne_of_gt hξn_pos
    have hcont_dot : Continuous (fun v : Vec3C => realComplexDot ξ v) := by
      unfold realComplexDot
      exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
    have hcont_lp : ∀ m : Fin 3, Continuous (fun v : Vec3C => lerayProject ξ v m) := by
      intro m
      have heq : (fun v : Vec3C => lerayProject ξ v m) =
          if vecNormSq ξ = 0 then fun _ => (0 : ℂ)
          else fun v => v m - (realComplexDot ξ v / (vecNormSq ξ : ℂ)) * (ξ m : ℂ) := by
        ext v; unfold lerayProject; split_ifs <;> rfl
      rw [heq]
      split_ifs
      · exact continuous_const
      · exact (continuous_apply m).sub ((hcont_dot.div_const _).mul continuous_const)
    have hg_int : ∀ m : Fin 3,
        Integrable (fun η : Vec3R => realComplexDot (ξ - η) (u η) * u (ξ - η) m) volume := by
      intro m
      have hdot_eq : ∀ η, realComplexDot (ξ - η) (u η) = realComplexDot ξ (u η) := by
        intro η
        have : realComplexDot (ξ - η) (u η) = realComplexDot ξ (u η) - realComplexDot η (u η) := by
          unfold realComplexDot; simp only [Pi.sub_apply, Fin.sum_univ_three]; push_cast; ring
        rw [this, hdiv η, sub_zero]
      simp_rw [hdot_eq]
      have hdot_m : AEStronglyMeasurable (fun η : Vec3R => realComplexDot ξ (u η)) volume :=
        hcont_dot.comp_aestronglyMeasurable hmeas
      have hm_m : AEStronglyMeasurable (fun η : Vec3R => u (ξ - η) m) volume :=
        (continuous_apply m).comp_aestronglyMeasurable (hsub_meas ξ)
      refine Integrable.mono' (hdom_ξ.const_mul (vecNorm ξ)) (hdot_m.mul hm_m)
        (Filter.Eventually.of_forall fun η => ?_)
      rw [norm_mul]
      calc ‖realComplexDot ξ (u η)‖ * ‖u (ξ - η) m‖
          ≤ (vecNorm ξ * cVecNorm (u η)) * cVecNorm (u (ξ - η)) :=
            mul_le_mul (realComplexDot_norm_le _ _) (coord_norm_le_cVecNorm _ m)
              (norm_nonneg _) (mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _))
        _ = vecNorm ξ * (cVecNorm (u η) * cVecNorm (u (ξ - η))) := by ring
    have hsym_coord_int : ∀ j : Fin 3,
        Integrable (fun η : Vec3R => symLeraySymbol ξ (u η) (u (ξ - η)) j) volume := by
      intro j
      have hm_j : AEStronglyMeasurable
          (fun η : Vec3R => symLeraySymbol ξ (u η) (u (ξ - η)) j) volume := by
        have hfun : (fun η : Vec3R => symLeraySymbol ξ (u η) (u (ξ - η)) j) =
            fun η => ((1 / (2 * vecNorm ξ) : ℝ) : ℂ) *
              (realComplexDot ξ (u η) * lerayProject ξ (u (ξ - η)) j +
                realComplexDot ξ (u (ξ - η)) * lerayProject ξ (u η) j) := by
          ext η; unfold symLeraySymbol; simp only [hξn_ne, ↓reduceIte]
        rw [hfun]
        exact (((hcont_dot.comp_aestronglyMeasurable hmeas).mul
          ((hcont_lp j).comp_aestronglyMeasurable (hsub_meas ξ))).add
          ((hcont_dot.comp_aestronglyMeasurable (hsub_meas ξ)).mul
            ((hcont_lp j).comp_aestronglyMeasurable hmeas))).const_mul _
      refine Integrable.mono' hKe_ξ hm_j (Filter.Eventually.of_forall fun η =>
        coord_norm_le_cVecNorm _ j)
    have hmode_eq : r3ConvectiveNonlinearity u ξ =
        fun j => (-Complex.I * (vecNorm ξ : ℂ)) *
          ∫ η : Vec3R, symLeraySymbol ξ (u η) (u (ξ - η)) j := by
      unfold r3ConvectiveNonlinearity
      simp only [hξn_ne, ↓reduceIte]
      ext j
      rw [lerayProject_integral ξ hg_int j]
      set F1 : Vec3R → ℂ := fun η =>
        lerayProject ξ (fun m => realComplexDot (ξ - η) (u η) * u (ξ - η) m) j
      have hF1_simp : ∀ η, F1 η =
          realComplexDot ξ (u η) * lerayProject ξ (u (ξ - η)) j := by
        intro η; dsimp [F1]
        have hdot : realComplexDot (ξ - η) (u η) = realComplexDot ξ (u η) := by
          have : realComplexDot (ξ - η) (u η) = realComplexDot ξ (u η) - realComplexDot η (u η) := by
            unfold realComplexDot; simp only [Pi.sub_apply, Fin.sum_univ_three]; push_cast; ring
          rw [this, hdiv η, sub_zero]
        rw [hdot, lerayProject_smul_vec]
      have hF1_int : Integrable F1 volume := by
        have hmF1 : AEStronglyMeasurable F1 volume := by
          have hF1_fun : F1 = fun η => realComplexDot ξ (u η) * lerayProject ξ (u (ξ - η)) j :=
            funext hF1_simp
          rw [hF1_fun]
          exact (hcont_dot.comp_aestronglyMeasurable hmeas).mul
            ((hcont_lp j).comp_aestronglyMeasurable (hsub_meas ξ))
        refine Integrable.mono' (hdom_ξ.const_mul (vecNorm ξ)) hmF1
          (Filter.Eventually.of_forall fun η => ?_)
        rw [hF1_simp η, norm_mul]
        calc ‖realComplexDot ξ (u η)‖ * ‖lerayProject ξ (u (ξ - η)) j‖
            ≤ (vecNorm ξ * cVecNorm (u η)) * cVecNorm (u (ξ - η)) :=
              mul_le_mul (realComplexDot_norm_le _ _)
                ((coord_norm_le_cVecNorm _ j).trans (lerayProject_norm_le _ _))
                (norm_nonneg _) (mul_nonneg (vecNorm_nonneg _) (cVecNorm_nonneg _))
          _ = vecNorm ξ * (cVecNorm (u η) * cVecNorm (u (ξ - η))) := by ring
      have hF1_sub_int : Integrable (fun η => F1 (ξ - η)) volume := by
        have hmp_sub : MeasurePreserving (fun η : Vec3R => ξ - η) volume volume := by
          have : (fun η : Vec3R => ξ - η) = (fun η => ξ + η) ∘ Neg.neg := by
            ext η; simp [sub_eq_add_neg]
          rw [this]
          exact (measurePreserving_add_left volume ξ).comp (Measure.measurePreserving_neg volume)
        exact hmp_sub.integrable_comp_of_integrable hF1_int
      have havg : (∫ η : Vec3R, F1 η) =
          ((1 / 2 : ℝ) : ℂ) * ∫ η : Vec3R, (F1 η + F1 (ξ - η)) := by
        rw [integral_add hF1_int hF1_sub_int, hsub_int_C F1 ξ]; push_cast; ring
      change (-Complex.I) * (∫ η : Vec3R, F1 η) = _
      rw [havg, ← integral_const_mul, ← integral_const_mul]
      have hpt_sym : ∀ η : Vec3R,
          (-Complex.I) * (((1 / 2 : ℝ) : ℂ) * (F1 η + F1 (ξ - η))) =
          (-Complex.I * (vecNorm ξ : ℂ)) * symLeraySymbol ξ (u η) (u (ξ - η)) j := by
        intro η
        rw [hF1_simp η, hF1_simp (ξ - η), sub_sub_cancel]
        unfold symLeraySymbol; simp only [hξn_ne, ↓reduceIte]
        have hsc : ((1 / 2 : ℝ) : ℂ) =
            (vecNorm ξ : ℂ) * ((1 / (2 * vecNorm ξ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]
          congr 1; field_simp [hξn_ne]
        rw [hsc]; ring
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt_sym), integral_const_mul]
    rw [hmode_eq, cVecNorm_smul]
    have hnorm_fac : ‖-Complex.I * (vecNorm ξ : ℂ)‖ = vecNorm ξ := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_of_nonneg (le_of_lt hξn_pos)]
    rw [hnorm_fac, mul_div_cancel_left₀ _ hξn_ne]
    exact cVecNorm_integral_le hsym_coord_int hKe_ξ
  -- Step 5: Strong measurability and 𝒳⁻¹(ℝ³) integrability of r3ConvectiveNonlinearity u,
  -- followed by Fubini + measure-preserving shear + reflection q ↦ -q
  have hraw_coord_meas : ∀ m : Fin 3,
      AEStronglyMeasurable
        (fun ξ : Vec3R => ∫ η : Vec3R, realComplexDot (ξ - η) (u η) * u (ξ - η) m) volume := by
    intro m
    have hu_eta : AEStronglyMeasurable (fun z : Vec3R × Vec3R => u z.2) (volume.prod volume) :=
      hmeas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hu_diff : AEStronglyMeasurable (fun z : Vec3R × Vec3R => u (z.1 - z.2))
        (volume.prod volume) := by
      have hcomp : (fun z : Vec3R × Vec3R => u (z.1 - z.2)) =
          (fun w : Vec3R × Vec3R => u w.2) ∘ eShear.symm := by
        ext ⟨ξ, η⟩; simp [he_symm]
      rw [hcomp]
      exact hu_eta.comp_quasiMeasurePreserving (hmp_e.symm eShear).quasiMeasurePreserving
    have hterm_meas : ∀ i : Fin 3,
        AEStronglyMeasurable
          (fun z : Vec3R × Vec3R => ((z.1 i - z.2 i : ℝ) : ℂ) * u z.2 i)
          (volume.prod volume) := fun i =>
      (Complex.continuous_ofReal.measurable.comp
        ((((continuous_apply i).comp continuous_fst).sub
          ((continuous_apply i).comp continuous_snd)).measurable)).aestronglyMeasurable.mul
        ((continuous_apply i).comp_aestronglyMeasurable hu_eta)
    have hdot_meas : AEStronglyMeasurable
        (fun z : Vec3R × Vec3R => realComplexDot (z.1 - z.2) (u z.2)) (volume.prod volume) := by
      have hfn : (fun z : Vec3R × Vec3R => realComplexDot (z.1 - z.2) (u z.2)) =
          fun z => ((z.1 0 - z.2 0 : ℝ) : ℂ) * u z.2 0 +
            ((z.1 1 - z.2 1 : ℝ) : ℂ) * u z.2 1 +
            ((z.1 2 - z.2 2 : ℝ) : ℂ) * u z.2 2 := by
        ext z; unfold realComplexDot; simp [Fin.sum_univ_three, add_assoc]
      rw [hfn]
      exact ((hterm_meas 0).add (hterm_meas 1)).add (hterm_meas 2)
    have hprod_m : AEStronglyMeasurable
        (fun z : Vec3R × Vec3R => realComplexDot (z.1 - z.2) (u z.2) * u (z.1 - z.2) m)
        (volume.prod volume) :=
      hdot_meas.mul ((continuous_apply m).comp_aestronglyMeasurable hu_diff)
    exact hprod_m.integral_prod_right'
  have hnl_meas : AEStronglyMeasurable (r3ConvectiveNonlinearity u) volume := by
    have hraw_aem : AEMeasurable
        (fun ξ : Vec3R => fun m : Fin 3 =>
          ∫ η : Vec3R, realComplexDot (ξ - η) (u η) * u (ξ - η) m) volume :=
      AEMeasurable.of_eval fun m => (hraw_coord_meas m).aemeasurable
    have hfn : r3ConvectiveNonlinearity u =
        (fun z : Vec3R × Vec3C =>
          if vecNorm z.1 = 0 then (0 : Vec3C)
          else fun j => (-Complex.I) * lerayProject z.1 z.2 j) ∘
        (fun ξ : Vec3R => (ξ, fun m : Fin 3 =>
          ∫ η : Vec3R, realComplexDot (ξ - η) (u η) * u (ξ - η) m)) := by
      ext ξ j; unfold r3ConvectiveNonlinearity; rfl
    rw [hfn]
    exact (measurable_r3ConvectiveMap.comp_aemeasurable
      (aemeasurable_id.prodMk hraw_aem)).aestronglyMeasurable
  have hnl_xm1_meas : AEStronglyMeasurable
      (fun ξ : Vec3R => cVecNorm (r3ConvectiveNonlinearity u ξ) / vecNorm ξ) volume :=
    ((continuous_cVecNorm.measurable.comp_aemeasurable hnl_meas.aemeasurable).div
      continuous_vecNorm.measurable.aemeasurable).aestronglyMeasurable
  have hnl_xm1_int :
      Integrable (fun ξ : Vec3R => cVecNorm (r3ConvectiveNonlinearity u ξ) / vecNorm ξ) volume := by
    refine Integrable.mono' hKe_int.integral_prod_left hnl_xm1_meas ?_
    filter_upwards [hpt_ae] with ξ hle
    rwa [Real.norm_of_nonneg (div_nonneg (cVecNorm_nonneg _) (vecNorm_nonneg _))]
  have hLHS_le_K : r3XMinusOneNorm (r3ConvectiveNonlinearity u) ≤
      ∫ z : Vec3R × Vec3R, K z ∂(volume.prod volume) := by
    unfold r3XMinusOneNorm
    have h1 : (∫ ξ : Vec3R, cVecNorm (r3ConvectiveNonlinearity u ξ) / vecNorm ξ) ≤
        ∫ ξ : Vec3R, ∫ η : Vec3R, (K ∘ eShear.symm) (ξ, η) :=
      integral_mono_ae hnl_xm1_int hKe_int.integral_prod_left hpt_ae
    rw [← integral_prod _ hKe_int] at h1
    have h2 : (∫ z : Vec3R × Vec3R, (K ∘ eShear.symm) z ∂(volume.prod volume)) =
        ∫ z : Vec3R × Vec3R, K z ∂(volume.prod volume) :=
      (hmp_e.symm eShear).integral_comp eShear.symm.measurableEmbedding K
    linarith
  -- Step 6: Symmetrize K(p, q) with K(p, -q) on ℝ³ × ℝ³
  have hmp_neg2 : MeasurePreserving (fun z : Vec3R × Vec3R => (z.1, -z.2))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  set eNeg2 : Vec3R × Vec3R ≃ᵐ Vec3R × Vec3R :=
    (MeasurableEquiv.refl Vec3R).prodCongr (MeasurableEquiv.neg Vec3R)
  have hKneg_int : Integrable (fun z : Vec3R × Vec3R => K (z.1, -z.2)) (volume.prod volume) :=
    hmp_neg2.integrable_comp_emb eNeg2.measurableEmbedding |>.mpr hK_int
  have hK_eq_H : (∫ z : Vec3R × Vec3R, K z ∂(volume.prod volume)) =
      ∫ z : Vec3R × Vec3R, pairedLerayKernel z.1 z.2 (u z.1) (u z.2) ∂(volume.prod volume) := by
    have hneg_eq : (∫ z : Vec3R × Vec3R, K (z.1, -z.2) ∂(volume.prod volume)) =
        ∫ z : Vec3R × Vec3R, K z ∂(volume.prod volume) :=
      hmp_neg2.integral_comp eNeg2.measurableEmbedding K
    have hpt_H : ∀ z : Vec3R × Vec3R,
        pairedLerayKernel z.1 z.2 (u z.1) (u z.2) = (1 / 2 : ℝ) * (K z + K (z.1, -z.2)) := by
      intro ⟨p, q⟩
      dsimp [K, pairedLerayKernel]
      rw [hreal q]
      have : p + -q = p - q := rfl
      rw [this]
    simp_rw [hpt_H]
    rw [integral_const_mul, integral_add hK_int hKneg_int, hneg_eq]; ring
  have hH_int : Integrable
      (fun z : Vec3R × Vec3R => pairedLerayKernel z.1 z.2 (u z.1) (u z.2))
      (volume.prod volume) := by
    have hpt_H : (fun z : Vec3R × Vec3R => pairedLerayKernel z.1 z.2 (u z.1) (u z.2)) =
        fun z => (1 / 2 : ℝ) * (K z + K (z.1, -z.2)) := by
      ext ⟨p, q⟩; dsimp [K, pairedLerayKernel]; rw [hreal q]; rfl
    rw [hpt_H]; exact (hK_int.add hKneg_int).const_mul (1 / 2 : ℝ)
  -- Step 7: Express Frobenius square and W-product as ℝ³ × ℝ³ integrals and apply pointwise duality a.e.
  set trR3 : Vec3R × Vec3R → ℝ := fun z =>
    cVecNorm (u z.1) * cVecNorm (u z.2) * dualTensorPairing z.1 z.2 (u z.1) (u z.2)
  have htrR3_eq : ∀ z : Vec3R × Vec3R,
      trR3 z = ∑ i : Fin 3, ∑ j : Fin 3, mR3 i j z.1 * mR3 i j z.2 := by
    intro ⟨p, q⟩
    dsimp [trR3, mR3, dualTensorPairing]
    simp only [Finset.mul_sum]; congr 1; ext i; congr 1; ext j; ring
  have htrR3_int : Integrable trR3 (volume.prod volume) := by
    have : trR3 = fun z => ∑ i : Fin 3, ∑ j : Fin 3, mR3 i j z.1 * mR3 i j z.2 :=
      funext htrR3_eq
    rw [this]
    exact integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hmR3_int i j).mul_prod (hmR3_int i j)
  have htrR3_val : (∫ z : Vec3R × Vec3R, trR3 z ∂(volume.prod volume)) =
      ∑ i : Fin 3, ∑ j : Fin 3, (∫ ξ : Vec3R, mR3 i j ξ) ^ 2 := by
    simp_rw [htrR3_eq]
    rw [integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hmR3_int i j).mul_prod (hmR3_int i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hmR3_int i j).mul_prod (hmR3_int i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_prod_mul (mR3 i j) (mR3 i j), sq]
  set wR3 : Vec3R × Vec3R → ℝ := fun z =>
    freqRatioWeight z.1 z.2 * cVecNorm (u z.1) * cVecNorm (u z.2)
  have hwR3_eq : ∀ z : Vec3R × Vec3R,
      wR3 z = (1 / 2 : ℝ) *
        ((vecNorm z.1 * cVecNorm (u z.1)) * (cVecNorm (u z.2) / vecNorm z.2) +
          (cVecNorm (u z.1) / vecNorm z.1) * (vecNorm z.2 * cVecNorm (u z.2))) := by
    intro ⟨p, q⟩; dsimp [wR3, freqRatioWeight]; ring
  have hwR3_int : Integrable wR3 (volume.prod volume) := by
    have : wR3 = fun z => (1 / 2 : ℝ) *
        ((vecNorm z.1 * cVecNorm (u z.1)) * (cVecNorm (u z.2) / vecNorm z.2) +
          (cVecNorm (u z.1) / vecNorm z.1) * (vecNorm z.2 * cVecNorm (u z.2))) :=
      funext hwR3_eq
    rw [this]
    exact ((hu1.mul_prod hum1).add (hum1.mul_prod hu1)).const_mul (1 / 2 : ℝ)
  have hwR3_val : (∫ z : Vec3R × Vec3R, wR3 z ∂(volume.prod volume)) =
      r3XMinusOneNorm u * r3XOneNorm u := by
    simp_rw [hwR3_eq]
    rw [integral_const_mul, integral_add (hu1.mul_prod hum1) (hum1.mul_prod hu1),
      integral_prod_mul (fun p => vecNorm p * cVecNorm (u p)) (fun q => cVecNorm (u q) / vecNorm q),
      integral_prod_mul (fun p => cVecNorm (u p) / vecNorm p) (fun q => vecNorm q * cVecNorm (u q))]
    unfold r3XMinusOneNorm r3XOneNorm; ring
  have hae_prod_ne : ∀ᵐ z : Vec3R × Vec3R ∂(volume.prod volume), z.1 ≠ 0 ∧ z.2 ≠ 0 :=
    (Measure.quasiMeasurePreserving_fst.ae ae_ne_zero_vec3R).and
      (Measure.quasiMeasurePreserving_snd.ae ae_ne_zero_vec3R)
  have hcomb_r3 : (∫ z : Vec3R × Vec3R,
      (pairedLerayKernel z.1 z.2 (u z.1) (u z.2) + trR3 z) ∂(volume.prod volume)) ≤
      ∫ z : Vec3R × Vec3R, ((11 / 32 : ℝ) * wR3 z) ∂(volume.prod volume) := by
    refine integral_mono_ae (hH_int.add htrR3_int) (hwR3_int.const_mul _) ?_
    filter_upwards [hae_prod_ne] with ⟨p, q⟩ ⟨hp, hq⟩
    dsimp [trR3, wR3]
    simpa [mul_assoc] using pointwise_solenoidal_duality_bound_11_32 hp hq (hdiv p) (hdiv q)
  rw [integral_add hH_int htrR3_int, integral_const_mul, htrR3_val, hwR3_val, ← hK_eq_H] at hcomb_r3
  dsimp [mR3] at hcomb_r3
  exact ⟨hnl_meas, hnl_xm1_int, by linarith⟩

end TruthMines.NavierStokesLeiLinRadius
