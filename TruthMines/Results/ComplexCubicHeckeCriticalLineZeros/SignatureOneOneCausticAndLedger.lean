module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signature-`(1, 1)` exact finite-shift Hessian congruence, flat-Cartesian `(x₂, x₃)` minor & Schur complement, quantitative non-collinear caustic separation, Airy-tube radial lower bound, `{μ₁ = 1}` blow-down, and formula-derived exponent ledger

This internal proof module machine-checks the load-bearing algebraic identities, polynomial lower
bounds, and formula-derived rational exponent/threshold inequalities underlying the
`ComplexCubicHeckeCriticalLineZeros` blueprint (`§§2–4` of `README.md`):

* **§2.1–§2.2 Exact all-orders finite-shift Hessian identities & global lower bounds (zero Taylor
  approximation or numerical bounds)**:
  for `g(x₁, x₂, x₃) = (x₁ (x₂² + x₃²))^{2/3}`, `∇_x² Ψ_h(x) = g(x) C₀(x)ᵀ (M J₀ M - J₀) C₀(x)`
  holds identically with `(det C₀(x))² = -4 / (x₁² (x₂² + x₃²)²)` and `C₀(x) x = (1, 1, 1)ᵀ`.
  We prove:
  1. `det_shifted_hessian_sig11_core`: exact `5`-fold factorization of `det(M J₀ M - J₀)`;
  2. `collinear_ray_hessian_zero` & `unit_rescaling_volume`: rank-`0` collinear ray vanishing and
     combinatorial unit-bijection volume invariance `(H₁ / u₁)(H₂ / u_z)² = H₁ H₂²`;
  3. `z_factor_eq_diff_sig11` & `noncollinear_caustic_separation_sig11`: exact rewrite
     `Z = 2(μ₁ - 1)²/μ₁ - (μ₁ + 1)((u - 1)² + v²)` and quantitative separation
     `|μ₁ - 1| ≤ w₀ / 5 ⇒ -Z ≥ w₀² / 5` across the non-collinear cone;
  4. `schur_complement_3x3_det`, `minor23_shifted_hessian_sig11_core` &
     `minor23_shifted_hessian_lower_bound`: exact flat-Cartesian `(x₂, x₃)`-minor formula (zero
     spherical `-(λ/r) I` correction) and global lower bound `≥ (5 / 2) |Z|` on `{σ_Z ≥ Δ_Z}`;
  5. `radial_shifted_hessian_sig11_core` & `airy_tube_radial_lower_bound`: exact all-orders radial
     second derivative `xᵀ (∇_x² Ψ_h(x)) x / g(x)` and global cubic lower bound `≥ 24 |μ₁ - 1|³`
     inside the Airy tube `{|Z| ≤ w₀² / 100, |μ₁ - 1| ≥ w₀ / 5}`.
* **§3.2–§3.3 Exact `{μ₁ = 1}` blow-down & formula-derived LP-optimal exponent ledger**:
  `caustic_mu1_blowdown_exact_sig11`, `caustic_mu1_norm_product_invariant`, and functional rational
  exponents evaluated at `(η₁, η₂, δ₁, K₀) = (11 / 119, 71 / 119, 1 / 119, 3 / 5)` (`max E_j =
  594 / 119 = 5 - 1 / 119`, buffer `181 / 35700` below `1499 / 300 ↔ N^{1499/1800}`).
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ComplexCubicHeckeCriticalLineZeros.SignatureOneOneCausticAndLedger

/-- Diagonal entry of the core finite-shift Hessian matrix `M J₀ M - J₀` over `ℂ`, where
`J₀ = (2 / 9) (2 𝟏 𝟏ᵀ - 3 I₃)` and `M = diag(μ₁, μ₂, μ₃)`. -/
def shiftedHessianDiagC (μ : ℂ) : ℂ := -(2 / 9 : ℂ) * (μ ^ 2 - 1)

/-- Off-diagonal entry of `M J₀ M - J₀` over `ℂ`. -/
def shiftedHessianOffC (μa μb : ℂ) : ℂ := (4 / 9 : ℂ) * (μa * μb - 1)

/-- Defining factor `Z(μ₁, u) = (μ₁ - 1)² / μ₁ + 2 (u (μ₁ + 1) - 2)` of the second caustic sheet
`𝒵_h` in signature `(1, 1)`. -/
def causticZFactor (μ₁ u : ℝ) : ℝ := (μ₁ - 1) ^ 2 / μ₁ + 2 * (u * (μ₁ + 1) - 2)

/-- Exact signature-`(1, 1)` `5`-fold factorization of `det(M J₀ M - J₀)` for real `μ₁` and
complex-conjugate `μ₂ = u + i v`, `μ₃ = u - i v` satisfying `μ₁ (u² + v²) = 1`. -/
theorem det_shifted_hessian_sig11_core {μ₁ u v : ℝ}
    (hprod : μ₁ * (u ^ 2 + v ^ 2) = 1) :
    let μ₁c : ℂ := (μ₁ : ℂ)
    let μ₂c : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    let μ₃c : ℂ := (u : ℂ) - (v : ℂ) * Complex.I
    let a11 := shiftedHessianDiagC μ₁c
    let a22 := shiftedHessianDiagC μ₂c
    let a33 := shiftedHessianDiagC μ₃c
    let a12 := shiftedHessianOffC μ₁c μ₂c
    let a13 := shiftedHessianOffC μ₁c μ₃c
    let a23 := shiftedHessianOffC μ₂c μ₃c
    a11 * (a22 * a33 - a23 ^ 2) - a12 * (a12 * a33 - a23 * a13) +
        a13 * (a12 * a23 - a22 * a13) =
      (((8 / 243 : ℝ) * (μ₁ - 1) * ((u - 1) ^ 2 + v ^ 2) * causticZFactor μ₁ u : ℝ) : ℂ) := by
  have huv_pos : u ^ 2 + v ^ 2 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hprod; exact zero_ne_one hprod
  have huv_c : ((u : ℂ) ^ 2 + (v : ℂ) ^ 2) ≠ 0 := by exact_mod_cast huv_pos
  have hμ₁_r : μ₁ = 1 / (u ^ 2 + v ^ 2) := by
    field_simp [huv_pos]; linarith [hprod]
  dsimp only [shiftedHessianDiagC, shiftedHessianOffC, causticZFactor]
  push_cast [hμ₁_r]
  field_simp [huv_c]
  apply Complex.ext <;> simp [pow_two, pow_three] <;> ring

/-- Exact `3 × 3` symmetric Schur-complement identity in flat Cartesian coordinates `(x₂, x₃, x₁)`:
eliminating the invertible `2 × 2` `(x₂, x₃)`-block `det₂ = a₂₂ a₃₃ - a₂₃² ≠ 0` expresses the
reduced `1`D `x₁`-second derivative `schur` along the stationary fiber `(x₁, y*(x₁))` as
`det₃ / det₂` with zero spherical curvature correction. -/
theorem schur_complement_3x3_det {a11 a12 a13 a22 a23 a33 : ℝ}
    (hdet2 : a22 * a33 - a23 ^ 2 ≠ 0) :
    let det2 := a22 * a33 - a23 ^ 2
    let schur := a11 - (a33 * a12 ^ 2 - 2 * a23 * a12 * a13 + a22 * a13 ^ 2) / det2
    let det3 := a11 * (a22 * a33 - a23 ^ 2) - a12 * (a12 * a33 - a23 * a13) +
        a13 * (a12 * a23 - a22 * a13)
    schur * det2 = det3 := by
  dsimp only
  rw [sub_mul, div_mul_cancel₀ _ hdet2]
  ring

/-- Along any collinear ray `(x₁, x₂, x₃) = s · (h₁, h₂, h₃)` (`s > 0`, `h₁ > 0`, `h₂² + h₃² > 0`),
the normalized multipliers satisfy `(μ₁, u, v) = (1, 1, 0)` under `r = 1 + s⁻¹`, causing every entry
of `M J₀ M - J₀` to vanish identically (rank `0`). -/
theorem collinear_ray_hessian_zero {h₁ h₂ h₃ s : ℝ}
    (hs : 0 < s) (hh₁ : 0 < h₁) (hhz : 0 < h₂ ^ 2 + h₃ ^ 2) :
    let x₁ := s * h₁
    let x₂ := s * h₂
    let x₃ := s * h₃
    let r := (s + 1) / s
    let μ₁ := r * x₁ / (x₁ + h₁)
    let u := r * (x₂ * (x₂ + h₂) + x₃ * (x₃ + h₃)) / ((x₂ + h₂) ^ 2 + (x₃ + h₃) ^ 2)
    let v := r * (x₃ * (x₂ + h₂) - x₂ * (x₃ + h₃)) / ((x₂ + h₂) ^ 2 + (x₃ + h₃) ^ 2)
    μ₁ = 1 ∧ u = 1 ∧ v = 0 ∧
      shiftedHessianDiagC (μ₁ : ℂ) = 0 ∧
      shiftedHessianDiagC ((u : ℂ) + (v : ℂ) * Complex.I) = 0 ∧
      shiftedHessianOffC (μ₁ : ℂ) ((u : ℂ) + (v : ℂ) * Complex.I) = 0 ∧
      shiftedHessianOffC ((u : ℂ) + (v : ℂ) * Complex.I) ((u : ℂ) - (v : ℂ) * Complex.I) = 0 := by
  have hs1 : 0 < s + 1 := by linarith
  have hx1h : s * h₁ + h₁ = (s + 1) * h₁ := by ring
  have hxzh : (s * h₂ + h₂) ^ 2 + (s * h₃ + h₃) ^ 2 = (s + 1) ^ 2 * (h₂ ^ 2 + h₃ ^ 2) := by ring
  have hμ₁ : ((s + 1) / s) * (s * h₁) / (s * h₁ + h₁) = 1 := by
    rw [hx1h]; field_simp [hs.ne', hs1.ne', hh₁.ne']
  have hu : ((s + 1) / s) * ((s * h₂) * (s * h₂ + h₂) + (s * h₃) * (s * h₃ + h₃)) /
      ((s * h₂ + h₂) ^ 2 + (s * h₃ + h₃) ^ 2) = 1 := by
    rw [hxzh]; field_simp [hs.ne', hs1.ne', hhz.ne']
  have hv : ((s + 1) / s) * ((s * h₃) * (s * h₂ + h₂) - (s * h₂) * (s * h₃ + h₃)) /
      ((s * h₂ + h₂) ^ 2 + (s * h₃ + h₃) ^ 2) = 0 := by
    have hnum : (s * h₃) * (s * h₂ + h₂) - (s * h₂) * (s * h₃ + h₃) = 0 := by ring
    simp [hnum]
  refine ⟨hμ₁, hu, hv, ?_, ?_, ?_, ?_⟩ <;>
    simp [hμ₁, hu, hv, shiftedHessianDiagC, shiftedHessianOffC]

/-- Combinatorial unit-bijection volume preservation: for positive unit multipliers `u₁, u_z > 0`
satisfying `u₁ u_z² = 1` (`u ∈ 𝒰_{𝔣_ψ}^+`), `(H₁ / u₁) (H₂ / u_z)² = H₁ H₂²`. -/
theorem unit_rescaling_volume {H₁ H₂ u₁ uz : ℝ}
    (hu₁ : 0 < u₁) (huz : 0 < uz) (hnorm : u₁ * uz ^ 2 = 1) :
    (H₁ / u₁) * (H₂ / uz) ^ 2 = H₁ * H₂ ^ 2 := by
  calc
    (H₁ / u₁) * (H₂ / uz) ^ 2 = (H₁ * H₂ ^ 2) / (u₁ * uz ^ 2) := by
      field_simp [hu₁.ne', huz.ne']
    _ = H₁ * H₂ ^ 2 := by rw [hnorm, div_one]

/-- Exact algebraic rewrite of `Z = causticZFactor μ₁ u` under `μ₁ (u² + v²) = 1`:
`Z = 2 (μ₁ - 1)² / μ₁ - (μ₁ + 1) ((u - 1)² + v²)`. -/
theorem z_factor_eq_diff_sig11 {μ₁ u v : ℝ}
    (hprod : μ₁ * (u ^ 2 + v ^ 2) = 1) :
    causticZFactor μ₁ u = 2 * (μ₁ - 1) ^ 2 / μ₁ - (μ₁ + 1) * ((u - 1) ^ 2 + v ^ 2) := by
  have hμ₁_ne : μ₁ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hprod; exact zero_ne_one hprod
  have hv2 : v ^ 2 = 1 / μ₁ - u ^ 2 := by
    field_simp [hμ₁_ne]; linarith [hprod]
  dsimp only [causticZFactor]
  rw [hv2]
  field_simp [hμ₁_ne]
  ring

/-- Quantitative global sheet separation across the non-collinear cone (`|h₁|/x₁ ≤ (1/4)|h_z|/|z|`,
`w₀ = |h_z|/|z| > 0`): whenever `μ₁ ∈ [4/5, 6/5]`, `μ₁ (u² + v²) = 1`, `|μ₁ - 1| ≤ w₀ / 5`, and
`(u - 1)² + v² ≥ (43 / 100 · w₀)²` (from `μ_z (1 + w) = μ₁ (1 + δ₁)`), we have
`-causticZFactor μ₁ u ≥ (1 / 5) w₀² > 0`. -/
theorem noncollinear_caustic_separation_sig11 {μ₁ u v w₀ : ℝ}
    (hprod : μ₁ * (u ^ 2 + v ^ 2) = 1)
    (hμ_lo : (4 / 5 : ℝ) ≤ μ₁)
    (hw_pos : 0 < w₀)
    (hμ_near : (μ₁ - 1) ^ 2 ≤ (w₀ / 5) ^ 2)
    (huz_sep : ((43 / 100 : ℝ) * w₀) ^ 2 ≤ (u - 1) ^ 2 + v ^ 2) :
    (1 / 5 : ℝ) * w₀ ^ 2 ≤ -causticZFactor μ₁ u := by
  rw [z_factor_eq_diff_sig11 hprod]
  have hμ_pos : 0 < μ₁ := by linarith
  have h1 : 2 * (μ₁ - 1) ^ 2 / μ₁ ≤ (1 / 10 : ℝ) * w₀ ^ 2 := by
    rw [div_le_iff₀ hμ_pos]
    nlinarith
  have h2 : (9 / 5 : ℝ) * (((43 / 100 : ℝ) * w₀) ^ 2) ≤ (μ₁ + 1) * ((u - 1) ^ 2 + v ^ 2) := by
    have hmp : (9 / 5 : ℝ) ≤ μ₁ + 1 := by linarith
    have hnn : 0 ≤ (u - 1) ^ 2 + v ^ 2 := by positivity
    nlinarith
  have h2' : (16641 / 50000 : ℝ) * w₀ ^ 2 ≤ (μ₁ + 1) * ((u - 1) ^ 2 + v ^ 2) := by
    have heq : (9 / 5 : ℝ) * (((43 / 100 : ℝ) * w₀) ^ 2) = (16641 / 50000 : ℝ) * w₀ ^ 2 := by ring
    linarith [h2, heq]
  linarith [h1, h2', sq_pos_of_pos hw_pos]

/-- Exact all-orders flat-Cartesian `(x₂, x₃)`-minor identity: under `C₀(x) = D₀(x) U₀`
(`(det C_{23}(z))² = -4 / (x₂² + x₃²)²`) and `μ₁ (u² + v²) = 1`, `-4 (a₂₂ a₃₃ - a₂₃²)` equals
`16 (Z² μ₁² + 2 Z μ₁ (6 μ₁ - μ₁² - 1) + 4 (μ₁ - 1)⁴) / (81 μ₁² (μ₁ + 1)²)`. -/
theorem minor23_shifted_hessian_sig11_core {μ₁ u v : ℝ}
    (hprod : μ₁ * (u ^ 2 + v ^ 2) = 1) (hμ₁_add : μ₁ + 1 ≠ 0) :
    let μ₂c : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    let μ₃c : ℂ := (u : ℂ) - (v : ℂ) * Complex.I
    let a22 := shiftedHessianDiagC μ₂c
    let a33 := shiftedHessianDiagC μ₃c
    let a23 := shiftedHessianOffC μ₂c μ₃c
    let Z := causticZFactor μ₁ u
    (-(4 : ℂ)) * (a22 * a33 - a23 ^ 2) =
      (((16 * (Z ^ 2 * μ₁ ^ 2 + 2 * Z * μ₁ * (6 * μ₁ - μ₁ ^ 2 - 1) + 4 * (μ₁ - 1) ^ 4)) /
        (81 * μ₁ ^ 2 * (μ₁ + 1) ^ 2) : ℝ) : ℂ) := by
  have hμ₁_ne : μ₁ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hprod; exact zero_ne_one hprod
  have hv2 : v ^ 2 = 1 / μ₁ - u ^ 2 := by
    field_simp [hμ₁_ne]; linarith [hprod]
  have hreal :
      (16 / 81 : ℝ) * (3 * (u ^ 2 + v ^ 2 - 1) ^ 2 - 4 * v ^ 2) =
      (16 * ((causticZFactor μ₁ u) ^ 2 * μ₁ ^ 2 +
        2 * (causticZFactor μ₁ u) * μ₁ * (6 * μ₁ - μ₁ ^ 2 - 1) + 4 * (μ₁ - 1) ^ 4)) /
        (81 * μ₁ ^ 2 * (μ₁ + 1) ^ 2) := by
    dsimp only [causticZFactor]
    rw [show u ^ 2 + v ^ 2 = 1 / μ₁ by linarith [hv2], hv2]
    field_simp [hμ₁_ne, hμ₁_add]
    ring
  have hlhs_c :
      -(4 : ℂ) * (shiftedHessianDiagC ((u : ℂ) + (v : ℂ) * Complex.I) *
          shiftedHessianDiagC ((u : ℂ) - (v : ℂ) * Complex.I) -
        shiftedHessianOffC ((u : ℂ) + (v : ℂ) * Complex.I) ((u : ℂ) - (v : ℂ) * Complex.I) ^ 2) =
      (((16 / 81 : ℝ) * (3 * (u ^ 2 + v ^ 2 - 1) ^ 2 - 4 * v ^ 2) : ℝ) : ℂ) := by
    dsimp only [shiftedHessianDiagC, shiftedHessianOffC]
    push_cast
    apply Complex.ext <;> simp [pow_two] <;> ring
  dsimp only
  rw [hlhs_c, hreal]

/-- Global algebraic lower bound for the flat-Cartesian `(x₂, x₃)`-minor numerator on `{σ_Z ≥ Δ_Z}`:
whenever `μ₁ ∈ [4/5, 6/5]`, `|Z| ≤ 1`, and `4 (μ₁ - 1)⁴ ≤ |Z|` (automatic since
`(H/X)⁴ / ((H/X)² Δ_Z) = H^{7/3} X^{-5/3} ≤ X^{-14/51} ≪ 1`),
`|Z² μ₁² + 2 Z μ₁ (6 μ₁ - μ₁² - 1) + 4 (μ₁ - 1)⁴| ≥ (5 / 2) |Z|`. -/
theorem minor23_shifted_hessian_lower_bound {μ₁ Z : ℝ}
    (hμ_lo : (4 / 5 : ℝ) ≤ μ₁) (hμ_hi : μ₁ ≤ (6 / 5 : ℝ))
    (hZ_le : |Z| ≤ 1) (hquart : 4 * (μ₁ - 1) ^ 4 ≤ |Z|) :
    (5 / 2 : ℝ) * |Z| ≤ |Z ^ 2 * μ₁ ^ 2 + 2 * Z * μ₁ * (6 * μ₁ - μ₁ ^ 2 - 1) + 4 * (μ₁ - 1) ^ 4| := by
  have hpoly : (5 : ℝ) ≤ 2 * μ₁ * (6 * μ₁ - μ₁ ^ 2 - 1) := by
    have h1 : (79 / 25 : ℝ) ≤ 6 * μ₁ - μ₁ ^ 2 - 1 := by nlinarith
    nlinarith
  have hZ2 : Z ^ 2 * μ₁ ^ 2 ≤ (36 / 25 : ℝ) * |Z| := by
    have hsq : Z ^ 2 = |Z| * |Z| := (sq_abs Z).symm.trans (pow_two |Z|)
    have hm2 : μ₁ ^ 2 ≤ 36 / 25 := by nlinarith
    have hZ2_le : Z ^ 2 ≤ |Z| := by rw [hsq]; nlinarith [abs_nonneg Z]
    nlinarith [sq_nonneg Z, abs_nonneg Z]
  have hq_nn : 0 ≤ 4 * (μ₁ - 1) ^ 4 := by positivity
  have hZ2_nn : 0 ≤ Z ^ 2 * μ₁ ^ 2 := by positivity
  rcases le_or_gt 0 Z with hZ_pos | hZ_neg
  · rw [abs_of_nonneg hZ_pos] at hZ2 hquart ⊢
    have hmain : (5 : ℝ) * Z ≤ 2 * Z * μ₁ * (6 * μ₁ - μ₁ ^ 2 - 1) := by nlinarith
    have hsum_pos : 0 ≤ Z ^ 2 * μ₁ ^ 2 + 2 * Z * μ₁ * (6 * μ₁ - μ₁ ^ 2 - 1) + 4 * (μ₁ - 1) ^ 4 := by
      linarith
    rw [abs_of_nonneg hsum_pos]
    linarith
  · have hZ_abs : |Z| = -Z := abs_of_neg hZ_neg
    rw [hZ_abs] at hZ2 hquart ⊢
    have hmain : 2 * Z * μ₁ * (6 * μ₁ - μ₁ ^ 2 - 1) ≤ (5 : ℝ) * Z := by nlinarith
    have hsum_neg : Z ^ 2 * μ₁ ^ 2 + 2 * Z * μ₁ * (6 * μ₁ - μ₁ ^ 2 - 1) + 4 * (μ₁ - 1) ^ 4 ≤ 0 := by
      linarith
    rw [abs_of_nonpos hsum_neg]
    linarith

/-- Exact all-orders radial second-derivative identity: since `C₀(x) x = (1, 1, 1)ᵀ`,
`xᵀ (∇_x² Ψ_h(x)) x / g(x) = ∑_{i,j} (M J₀ M - J₀)_{i,j}` equals
`(-2 (μ₁ - 1)³ (μ₁³ + 9 μ₁² + 15 μ₁ - 1) + 4 Z μ₁ (μ₁ - 1)(2 μ₁² + 5 μ₁ - 1) - 2 Z² μ₁²) /
(9 μ₁² (μ₁ + 1)²)`. -/
theorem radial_shifted_hessian_sig11_core {μ₁ u v : ℝ}
    (hprod : μ₁ * (u ^ 2 + v ^ 2) = 1) (hμ₁_add : μ₁ + 1 ≠ 0) :
    let μ₁c : ℂ := (μ₁ : ℂ)
    let μ₂c : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    let μ₃c : ℂ := (u : ℂ) - (v : ℂ) * Complex.I
    let a11 := shiftedHessianDiagC μ₁c
    let a22 := shiftedHessianDiagC μ₂c
    let a33 := shiftedHessianDiagC μ₃c
    let a12 := shiftedHessianOffC μ₁c μ₂c
    let a13 := shiftedHessianOffC μ₁c μ₃c
    let a23 := shiftedHessianOffC μ₂c μ₃c
    let Z := causticZFactor μ₁ u
    a11 + a22 + a33 + 2 * (a12 + a13 + a23) =
      (((-2 * (μ₁ - 1) ^ 3 * (μ₁ ^ 3 + 9 * μ₁ ^ 2 + 15 * μ₁ - 1) +
        4 * Z * μ₁ * (μ₁ - 1) * (2 * μ₁ ^ 2 + 5 * μ₁ - 1) - 2 * Z ^ 2 * μ₁ ^ 2) /
        (9 * μ₁ ^ 2 * (μ₁ + 1) ^ 2) : ℝ) : ℂ) := by
  have hμ₁_ne : μ₁ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hprod; exact zero_ne_one hprod
  have hv2 : v ^ 2 = 1 / μ₁ - u ^ 2 := by
    field_simp [hμ₁_ne]; linarith [hprod]
  have hreal :
      (2 / 9 : ℝ) * (-μ₁ ^ 2 + 8 * μ₁ * u + 2 * u ^ 2 + 6 * v ^ 2 - 9) =
      (-2 * (μ₁ - 1) ^ 3 * (μ₁ ^ 3 + 9 * μ₁ ^ 2 + 15 * μ₁ - 1) +
        4 * (causticZFactor μ₁ u) * μ₁ * (μ₁ - 1) * (2 * μ₁ ^ 2 + 5 * μ₁ - 1) -
        2 * (causticZFactor μ₁ u) ^ 2 * μ₁ ^ 2) / (9 * μ₁ ^ 2 * (μ₁ + 1) ^ 2) := by
    dsimp only [causticZFactor]
    rw [hv2]
    field_simp [hμ₁_ne, hμ₁_add]
    ring
  have hlhs_c :
      shiftedHessianDiagC (μ₁ : ℂ) +
        shiftedHessianDiagC ((u : ℂ) + (v : ℂ) * Complex.I) +
        shiftedHessianDiagC ((u : ℂ) - (v : ℂ) * Complex.I) +
        2 * (shiftedHessianOffC (μ₁ : ℂ) ((u : ℂ) + (v : ℂ) * Complex.I) +
          shiftedHessianOffC (μ₁ : ℂ) ((u : ℂ) - (v : ℂ) * Complex.I) +
          shiftedHessianOffC ((u : ℂ) + (v : ℂ) * Complex.I) ((u : ℂ) - (v : ℂ) * Complex.I)) =
      (((2 / 9 : ℝ) * (-μ₁ ^ 2 + 8 * μ₁ * u + 2 * u ^ 2 + 6 * v ^ 2 - 9) : ℝ) : ℂ) := by
    dsimp only [shiftedHessianDiagC, shiftedHessianOffC]
    push_cast
    apply Complex.ext <;> simp [pow_two] <;> ring
  dsimp only
  rw [hlhs_c, hreal]

/-- Global algebraic lower bound for the radial second-derivative numerator inside the Airy tube
`{|Z| ≤ w₀² / 100}` (where `noncollinear_caustic_separation_sig11` forces `|μ₁ - 1| ≥ w₀ / 5`):
whenever `μ₁ ∈ [4/5, 6/5]`, `0 < w₀ ≤ 1`, `w₀ / 5 ≤ |μ₁ - 1|`, and `|Z| ≤ w₀² / 100`,
`|-2 (μ₁ - 1)³ (μ₁³ + 9 μ₁² + 15 μ₁ - 1) + 4 Z μ₁ (μ₁ - 1)(2 μ₁² + 5 μ₁ - 1) - 2 Z² μ₁²| ≥
24 |μ₁ - 1|³` (replacing numerical minimum checks by an exact polynomial inequality). -/
theorem airy_tube_radial_lower_bound {μ₁ Z w₀ : ℝ}
    (hμ_lo : (4 / 5 : ℝ) ≤ μ₁) (hμ_hi : μ₁ ≤ (6 / 5 : ℝ))
    (hw_pos : 0 < w₀) (hw_hi : w₀ ≤ 1)
    (hμ_sep : w₀ / 5 ≤ |μ₁ - 1|) (hZ_tube : |Z| ≤ w₀ ^ 2 / 100) :
    24 * |μ₁ - 1| ^ 3 ≤
      |-2 * (μ₁ - 1) ^ 3 * (μ₁ ^ 3 + 9 * μ₁ ^ 2 + 15 * μ₁ - 1) +
        4 * Z * μ₁ * (μ₁ - 1) * (2 * μ₁ ^ 2 + 5 * μ₁ - 1) - 2 * Z ^ 2 * μ₁ ^ 2| := by
  have ht_pos : 0 < |μ₁ - 1| := by linarith
  have hZ_t2 : |Z| ≤ (1 / 4 : ℝ) * |μ₁ - 1| ^ 2 := by
    have hw_t : w₀ ≤ 5 * |μ₁ - 1| := by linarith
    have hw2 : w₀ ^ 2 ≤ 25 * |μ₁ - 1| ^ 2 := by nlinarith
    linarith
  have hZ_t1 : |Z| ≤ (1 / 20 : ℝ) * |μ₁ - 1| := by
    have hw2_w : w₀ ^ 2 ≤ w₀ := by nlinarith
    linarith
  have hp3 : (17 : ℝ) ≤ μ₁ ^ 3 + 9 * μ₁ ^ 2 + 15 * μ₁ - 1 := by
    have hm2 : (16 / 25 : ℝ) ≤ μ₁ ^ 2 := by nlinarith
    have hm3 : (64 / 125 : ℝ) ≤ μ₁ ^ 3 := by nlinarith
    linarith
  have hq_pos : 0 ≤ 4 * μ₁ * (2 * μ₁ ^ 2 + 5 * μ₁ - 1) := by
    have hm2 : (16 / 25 : ℝ) ≤ μ₁ ^ 2 := by nlinarith
    nlinarith
  have hq_hi : 4 * μ₁ * (2 * μ₁ ^ 2 + 5 * μ₁ - 1) ≤ 38 := by
    have hm2 : μ₁ ^ 2 ≤ 36 / 25 := by nlinarith
    nlinarith
  have hmid_abs :
      |4 * Z * μ₁ * (μ₁ - 1) * (2 * μ₁ ^ 2 + 5 * μ₁ - 1)| ≤ (19 / 2 : ℝ) * |μ₁ - 1| ^ 3 := by
    have hrew : 4 * Z * μ₁ * (μ₁ - 1) * (2 * μ₁ ^ 2 + 5 * μ₁ - 1) =
        Z * (μ₁ - 1) * (4 * μ₁ * (2 * μ₁ ^ 2 + 5 * μ₁ - 1)) := by ring
    rw [hrew, abs_mul, abs_mul, abs_of_nonneg hq_pos]
    have hZt : |Z| * |μ₁ - 1| ≤ (1 / 4 : ℝ) * |μ₁ - 1| ^ 3 := by
      nlinarith [abs_nonneg Z, ht_pos]
    nlinarith [mul_nonneg (abs_nonneg Z) (abs_nonneg (μ₁ - 1))]
  have hlast_abs : 2 * Z ^ 2 * μ₁ ^ 2 ≤ (1 / 2 : ℝ) * |μ₁ - 1| ^ 3 := by
    have hZ2 : Z ^ 2 ≤ (1 / 80 : ℝ) * |μ₁ - 1| ^ 3 := by
      have hsq : Z ^ 2 = |Z| * |Z| := (sq_abs Z).symm.trans (pow_two |Z|)
      rw [hsq]
      nlinarith [abs_nonneg Z, sq_nonneg |μ₁ - 1|]
    have hm2 : μ₁ ^ 2 ≤ 36 / 25 := by nlinarith
    nlinarith [sq_nonneg Z]
  have hlast_nn : 0 ≤ 2 * Z ^ 2 * μ₁ ^ 2 := by positivity
  rcases le_or_gt 1 μ₁ with hge | hlt
  · have hm1 : |μ₁ - 1| = μ₁ - 1 := abs_of_nonneg (by linarith)
    have hlead : 34 * |μ₁ - 1| ^ 3 ≤ 2 * (μ₁ - 1) ^ 3 * (μ₁ ^ 3 + 9 * μ₁ ^ 2 + 15 * μ₁ - 1) := by
      rw [hm1]; nlinarith [pow_nonneg (show 0 ≤ μ₁ - 1 by linarith) 3]
    have hmid_lo := (abs_le.mp hmid_abs).2
    have hneg :
        -2 * (μ₁ - 1) ^ 3 * (μ₁ ^ 3 + 9 * μ₁ ^ 2 + 15 * μ₁ - 1) +
          4 * Z * μ₁ * (μ₁ - 1) * (2 * μ₁ ^ 2 + 5 * μ₁ - 1) - 2 * Z ^ 2 * μ₁ ^ 2 ≤
        -24 * |μ₁ - 1| ^ 3 := by linarith
    have hle0 :
        -2 * (μ₁ - 1) ^ 3 * (μ₁ ^ 3 + 9 * μ₁ ^ 2 + 15 * μ₁ - 1) +
          4 * Z * μ₁ * (μ₁ - 1) * (2 * μ₁ ^ 2 + 5 * μ₁ - 1) - 2 * Z ^ 2 * μ₁ ^ 2 ≤ 0 := by
      nlinarith [pow_pos ht_pos 3]
    rw [abs_of_nonpos hle0]; linarith
  · have hm1 : |μ₁ - 1| = 1 - μ₁ := by
      rw [abs_of_neg (by linarith)]; ring
    have hcube : -(μ₁ - 1) ^ 3 = |μ₁ - 1| ^ 3 := by rw [hm1]; ring
    have hlead : 34 * |μ₁ - 1| ^ 3 ≤ -2 * (μ₁ - 1) ^ 3 * (μ₁ ^ 3 + 9 * μ₁ ^ 2 + 15 * μ₁ - 1) := by
      have : -2 * (μ₁ - 1) ^ 3 * (μ₁ ^ 3 + 9 * μ₁ ^ 2 + 15 * μ₁ - 1) =
          2 * |μ₁ - 1| ^ 3 * (μ₁ ^ 3 + 9 * μ₁ ^ 2 + 15 * μ₁ - 1) := by
        rw [← hcube]; ring
      rw [this]; nlinarith [pow_pos ht_pos 3]
    have hmid_lo := (abs_le.mp hmid_abs).1
    have hpos :
        24 * |μ₁ - 1| ^ 3 ≤
          -2 * (μ₁ - 1) ^ 3 * (μ₁ ^ 3 + 9 * μ₁ ^ 2 + 15 * μ₁ - 1) +
            4 * Z * μ₁ * (μ₁ - 1) * (2 * μ₁ ^ 2 + 5 * μ₁ - 1) - 2 * Z ^ 2 * μ₁ ^ 2 := by linarith
    have hge0 :
        0 ≤ -2 * (μ₁ - 1) ^ 3 * (μ₁ ^ 3 + 9 * μ₁ ^ 2 + 15 * μ₁ - 1) +
          4 * Z * μ₁ * (μ₁ - 1) * (2 * μ₁ ^ 2 + 5 * μ₁ - 1) - 2 * Z ^ 2 * μ₁ ^ 2 := by
      nlinarith [pow_pos ht_pos 3]
    rw [abs_of_nonneg hge0]; exact hpos

/-- Exact all-orders algebraic blow-down on `{μ₁ = 1}` in signature `(1, 1)`: whenever
`rz_shift = ((x₁ + h₁) / x₁) rz`, `∇_x Ψ_h^{(1,1)}(x)` collapses identically to
`((2 / 3) h₁ τ₀⁴, (4 / 3) h₂ τ₀⁻², (4 / 3) h₃ τ₀⁻²)` where `τ₀ = (rz / x₁)^{1/3}`. -/
theorem caustic_mu1_blowdown_exact_sig11 {x₁ x₂ x₃ h₁ h₂ h₃ rz rz_shift : ℝ}
    (hx₁ : 0 < x₁) (hy₁ : 0 < x₁ + h₁) (hrz : 0 < rz)
    (hmu1 : rz_shift = ((x₁ + h₁) / x₁) * rz) :
    let τ₀ := (rz / x₁) ^ ((1 : ℝ) / 3)
    let m₁ := (2 / 3 : ℝ) * (x₁ + h₁) ^ (-(1 : ℝ) / 3) * rz_shift ^ ((4 : ℝ) / 3) -
        (2 / 3 : ℝ) * x₁ ^ (-(1 : ℝ) / 3) * rz ^ ((4 : ℝ) / 3)
    let m₂ := (4 / 3 : ℝ) * (x₁ + h₁) ^ ((2 : ℝ) / 3) * rz_shift ^ (-(2 : ℝ) / 3) * (x₂ + h₂) -
        (4 / 3 : ℝ) * x₁ ^ ((2 : ℝ) / 3) * rz ^ (-(2 : ℝ) / 3) * x₂
    let m₃ := (4 / 3 : ℝ) * (x₁ + h₁) ^ ((2 : ℝ) / 3) * rz_shift ^ (-(2 : ℝ) / 3) * (x₃ + h₃) -
        (4 / 3 : ℝ) * x₁ ^ ((2 : ℝ) / 3) * rz ^ (-(2 : ℝ) / 3) * x₃
    m₁ = (2 / 3 : ℝ) * h₁ * τ₀ ^ 4 ∧
      m₂ = (4 / 3 : ℝ) * h₂ * (τ₀ ^ 2)⁻¹ ∧
      m₃ = (4 / 3 : ℝ) * h₃ * (τ₀ ^ 2)⁻¹ := by
  dsimp only
  have hrat_pos : 0 < (x₁ + h₁) / x₁ := div_pos hy₁ hx₁
  have htau4 : ((rz / x₁) ^ ((1 : ℝ) / 3)) ^ 4 =
      rz ^ ((4 : ℝ) / 3) / x₁ ^ ((4 : ℝ) / 3) := by
    rw [Real.div_rpow hrz.le hx₁.le, div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hrz.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hx₁.le]
    norm_num
  have htau2_inv : (((rz / x₁) ^ ((1 : ℝ) / 3)) ^ 2)⁻¹ =
      x₁ ^ ((2 : ℝ) / 3) / rz ^ ((2 : ℝ) / 3) := by
    rw [Real.div_rpow hrz.le hx₁.le, div_pow, inv_div, ← Real.rpow_natCast,
      ← Real.rpow_mul hx₁.le, ← Real.rpow_natCast, ← Real.rpow_mul hrz.le]
    norm_num
  have hrzs_43 : rz_shift ^ ((4 : ℝ) / 3) =
      ((x₁ + h₁) ^ ((4 : ℝ) / 3) / x₁ ^ ((4 : ℝ) / 3)) * rz ^ ((4 : ℝ) / 3) := by
    rw [hmu1, Real.mul_rpow hrat_pos.le hrz.le, Real.div_rpow hy₁.le hx₁.le]
  have hrzs_m23 : rz_shift ^ (-(2 : ℝ) / 3) =
      (x₁ ^ ((2 : ℝ) / 3) / (x₁ + h₁) ^ ((2 : ℝ) / 3)) * rz ^ (-(2 : ℝ) / 3) := by
    have hneg : (-(2 : ℝ) / 3) = -((2 : ℝ) / 3) := by ring
    rw [hmu1, hneg, Real.mul_rpow hrat_pos.le hrz.le, Real.rpow_neg hrat_pos.le,
      Real.div_rpow hy₁.le hx₁.le, inv_div]
  have hy_prod : (x₁ + h₁) ^ (-(1 : ℝ) / 3) * (x₁ + h₁) ^ ((4 : ℝ) / 3) = x₁ + h₁ := by
    rw [← Real.rpow_add hy₁]; norm_num
  have hx_prod : x₁ ^ (-(1 : ℝ) / 3) * x₁ ^ ((4 : ℝ) / 3) = x₁ := by
    rw [← Real.rpow_add hx₁]; norm_num
  have hy_23_ne : (x₁ + h₁) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hy₁ _).ne'
  have hx_43_ne : x₁ ^ ((4 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hx₁ _).ne'
  have hrz_23 : rz ^ (-(2 : ℝ) / 3) = (rz ^ ((2 : ℝ) / 3))⁻¹ := by
    rw [show (-(2 : ℝ) / 3) = -((2 : ℝ) / 3) by ring, Real.rpow_neg hrz.le]
  refine ⟨?_, ?_, ?_⟩
  · rw [hrzs_43, htau4]
    calc
      (2 / 3 : ℝ) * (x₁ + h₁) ^ (-(1 : ℝ) / 3) *
          (((x₁ + h₁) ^ ((4 : ℝ) / 3) / x₁ ^ ((4 : ℝ) / 3)) * rz ^ ((4 : ℝ) / 3)) -
          (2 / 3 : ℝ) * x₁ ^ (-(1 : ℝ) / 3) * rz ^ ((4 : ℝ) / 3)
        = (2 / 3 : ℝ) * (((x₁ + h₁) ^ (-(1 : ℝ) / 3) * (x₁ + h₁) ^ ((4 : ℝ) / 3) -
            x₁ ^ (-(1 : ℝ) / 3) * x₁ ^ ((4 : ℝ) / 3)) *
            (rz ^ ((4 : ℝ) / 3) / x₁ ^ ((4 : ℝ) / 3))) := by
          field_simp [hx_43_ne]
      _ = (2 / 3 : ℝ) * h₁ * (rz ^ ((4 : ℝ) / 3) / x₁ ^ ((4 : ℝ) / 3)) := by
          rw [hy_prod, hx_prod]; ring
  · rw [hrzs_m23, htau2_inv, hrz_23]
    have hrz23_ne : rz ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hrz _).ne'
    field_simp [hy_23_ne, hrz23_ne]; ring
  · rw [hrzs_m23, htau2_inv, hrz_23]
    have hrz23_ne : rz ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hrz _).ne'
    field_simp [hy_23_ne, hrz23_ne]; ring

/-- Exact `τ₀`-invariance of the cubic norm product `m₁ (m₂² + m₃²)` along `α̃ Γ_{h,1}^{(1,1)}(τ₀)`. -/
theorem caustic_mu1_norm_product_invariant {αt h₁ h₂ h₃ τ₀ : ℝ} (hτ₀ : τ₀ ≠ 0) :
    let m₁ := αt * ((2 / 3 : ℝ) * h₁ * τ₀ ^ 4)
    let m₂ := αt * ((4 / 3 : ℝ) * h₂ * (τ₀ ^ 2)⁻¹)
    let m₃ := αt * ((4 / 3 : ℝ) * h₃ * (τ₀ ^ 2)⁻¹)
    m₁ * (m₂ ^ 2 + m₃ ^ 2) = (32 / 27 : ℝ) * αt ^ 3 * h₁ * (h₂ ^ 2 + h₃ ^ 2) := by
  dsimp only; field_simp [hτ₀]; ring

/-! ### Formula-defined squared-sum exponent functions of `(η₁, η₂, δ₁, K₀)` -/

/-- `E₀`: Vaaler sharp-cutoff majorant squared exponent `2 (3 - K₀)`. -/
def expVaaler (k0 : ℚ) : ℚ := 2 * (3 - k0)
/-- `E₁`: diagonal / identity shift `X⁶ / (H₁ H₂²)`. -/
def expDiag (η₁ η₂ : ℚ) : ℚ := 6 - η₁ - 2 * η₂
/-- `E₂`: non-zero bad collinear shifts `X⁶ (H₁ / H₂)²`. -/
def expCollinear (η₁ η₂ : ℚ) : ℚ := 6 - 2 * (η₂ - η₁)
/-- `E₃`: short non-collinear shells `H ≤ X^{1/3}` (`X⁶ / H₂²`). -/
def expSmallShell (η₂ : ℚ) : ℚ := 6 - 2 * η₂
/-- `E_{5a}`: `3`D Poisson zero-mode volume × Regime B curvature `X^{7/2} H₂^{5/2}`. -/
def expOuterVol (η₂ : ℚ) : ℚ := 7 / 2 + (5 / 2) * η₂
/-- `E_{5b}`: `3`D Poisson non-zero modes `H^{3/2} σ₁^{1/2}` × Regime B `X^{5/2} H^{-5/2} σ₁^{-1/2}`. -/
def expOuterPoisson (η₂ : ℚ) : ℚ := 11 / 2 - η₂
/-- `E_{6a}`: `𝒵_h` Airy tube `σ_Z ≤ Δ_Z` (`X^{17/3} H₂^{-4/3}`). -/
def expAiry (η₂ : ℚ) : ℚ := 17 / 3 - (4 / 3) * η₂
/-- `E_{7a}`: top-shell intermediate strips `(σ₁*(H), H⁻¹]` (`X^{5 - δ₁}`). -/
def expTopOuter (δ₁ : ℚ) : ℚ := 5 - δ₁
/-- `E_{7b}`: top-shell Voronoi `W / R_H` cross-section at `H = 2 H₂`. -/
def expTopVoronoi (η₁ η₂ δ₁ : ℚ) : ℚ := 6 + 2 * δ₁ - (η₁ + 5 * η₂) / 3
/-- `E_{7,bdy}`: top-shell Voronoi `R_H` boundary cross-section at `H = 2 H₂`. -/
def expTopBdy (η₁ η₂ : ℚ) : ℚ := 5 + (η₁ - η₂) / 3

/-- Formula-derived exponent and threshold verification at the LP-optimal parameter vertex
`(η₁, η₂, δ₁, K₀) = (11 / 119, 71 / 119, 1 / 119, 3 / 5)` (`max E_j = 594 / 119 = 5 - 1 / 119`,
widened buffer `181 / 35700` below `1499 / 300 ↔ N^{1499/1800}`). -/
theorem complex_cubic_ledger_and_thresholds :
    let η₁ : ℚ := 11 / 119
    let η₂ : ℚ := 71 / 119
    let δ₁ : ℚ := 1 / 119
    let k0 : ℚ := 3 / 5
    let eTarget : ℚ := 594 / 119
    let eStated : ℚ := 1499 / 300
    -- 1. Functional threshold inequalities across all top shells `H₂ X^{-δ₁} < H ≤ 2 H₂`:
    (k0 - 1 < 0 ∧ k0 - 2 < 0) ∧
    (1 < η₁ + 2 * η₂ ∧ (2 / 3 : ℚ) * (η₁ + 2 * η₂) < 1 + 2 * δ₁) ∧
    (1 + 2 * δ₁ < η₁ + 2 * η₂ - 2 * δ₁) ∧
    ((η₁ + 2 * η₂) / 3 + (1 + 2 * δ₁) - 3 * (η₂ - δ₁) = -38 / 119 ∧ (-38 / 119 : ℚ) < 0) ∧
    (1 + 2 * δ₁ - 2 * (η₂ - δ₁) = -19 / 119 ∧ (-19 / 119 : ℚ) < 0) ∧
    ((7 / 3 : ℚ) * η₂ - 5 / 3 = -14 / 51 ∧ (-14 / 51 : ℚ) < 0) ∧
    -- 2. All 10 functional squared-sum exponents `≤ 594 / 119 = 5 - 1 / 119`:
    expVaaler k0 ≤ eTarget ∧
    expDiag η₁ η₂ ≤ eTarget ∧
    (expCollinear η₁ η₂ = eTarget ∧ expCollinear η₁ η₂ ≤ eTarget) ∧
    expSmallShell η₂ ≤ eTarget ∧
    (expOuterVol η₂ = eTarget ∧ expOuterVol η₂ ≤ eTarget) ∧
    expOuterPoisson η₂ ≤ eTarget ∧
    expAiry η₂ ≤ eTarget ∧
    (expTopOuter δ₁ = eTarget ∧ expTopOuter δ₁ ≤ eTarget) ∧
    (expTopVoronoi η₁ η₂ δ₁ = eTarget ∧ expTopVoronoi η₁ η₂ δ₁ ≤ eTarget) ∧
    expTopBdy η₁ η₂ ≤ eTarget ∧
    -- 3. Public Claim 1 & Claim 2 buffer and sub-linear first-moment check:
    (eStated - eTarget = 181 / 35700 ∧ (0 : ℚ) < 181 / 35700) ∧
    (eStated / 6 = 1499 / 1800 ∧ (1499 / 1800 : ℚ) < 5 / 6) ∧
    (-1 / 4 + (3 / 2 : ℚ) * (1499 / 1800) = 1199 / 1200 ∧ (1199 / 1200 : ℚ) < 1) := by
  dsimp [expVaaler, expDiag, expCollinear, expSmallShell, expOuterVol, expOuterPoisson,
    expAiry, expTopOuter, expTopVoronoi, expTopBdy]
  norm_num

end TruthMines.Results.ComplexCubicHeckeCriticalLineZeros.SignatureOneOneCausticAndLedger
