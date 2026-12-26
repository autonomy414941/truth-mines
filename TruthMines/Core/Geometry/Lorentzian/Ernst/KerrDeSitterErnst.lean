module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.DeSitterErnstReduction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit 4D Kerr–de Sitter and Schwarzschild–de Sitter Ernst–de Sitter Solution Family

Constructs the explicit 3-parameter (`Λ, M, a`) Boyer–Lindquist Kerr–de Sitter
(including Schwarzschild–de Sitter at `a = 0` and pure de Sitter at `M = 0`)
4D circular metric and Ernst–de Sitter fields `(X, w, Y)` on top of
`TruthMines.Core.Geometry.Lorentzian.Ernst.DeSitterNative`, proving:

1. **Unconditional Axial-Norm & Metric-Denominator Positivity**:
   `kdsMetricA Λ M a (r, u) = Σ (r² + a²) Ξ + 2 M r a² (1 - u²) > 0` and
   `0 < kdsAxialNorm Λ M a (r, u)` everywhere on `{r > 0, |u| < 1}` for `Λ ≥ 0, M ≥ 0`
   (including across both black hole and cosmological ergoregions).
2. **Exact Komar Pole-to-Pole Twist Jump**:
   `kdsTwist Λ M a (r, -1) = 4 M a / Ξ²` and `kdsTwist Λ M a (r, 1) = -4 M a / Ξ²`,
   giving the exact Komar angular-momentum drop `Y(r, -1) - Y(r, 1) = 8 M a / Ξ²`.
3. **Exact Frame-Dragging Twist Duality & Ernst–de Sitter Field Equations**:
   `IsDeSitterTwistOn`, `twistResidual = 0`, `einsteinNormResidual = 0`, and
   `weightedDivergence directions (deSitterWeights a₀ a₁) (current directions X Y) = sourceMatrix (-2 Λ Ω) Y`
   with true Fréchet derivatives (`directional`), plus Lorentzian `(-, +, +, +)`
   signature on the stationary exterior `{0 < Δ_r, 0 < r, |u| < 1}`.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped ContDiff Matrix BigOperators Topology Matrix.Norms.Frobenius
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Geometry.Lorentzian.Ernst.DeSitterNative

namespace TruthMines.Core.Geometry.Lorentzian.Ernst.KerrDeSitter

noncomputable section

/-! ### 1. Boyer–Lindquist Kerr–de Sitter polynomials and circular metric fields -/

/-- Rescaling factor `Ξ = 1 + (Λ / 3) a²` ensuring regular `2π`-periodic polar axes. -/
def kdsXi (Λ a : ℝ) : ℝ :=
  1 + (Λ / 3) * a ^ 2

/-- Boyer–Lindquist `Σ(r, u) = r² + a² u²`. -/
def kdsSigma (a : ℝ) (p : OrbitPlane) : ℝ :=
  p.1 ^ 2 + a ^ 2 * p.2 ^ 2

/-- Quartic radial horizon function `Δ_r(r) = (r² + a²)(1 - (Λ / 3) r²) - 2 M r`. -/
def kdsDeltaR (Λ M a : ℝ) (p : OrbitPlane) : ℝ :=
  (p.1 ^ 2 + a ^ 2) * (1 - (Λ / 3) * p.1 ^ 2) - 2 * M * p.1

/-- Polar cosmological factor `Δ_u(u) = 1 + (Λ / 3) a² u²`. -/
def kdsDeltaU (Λ a : ℝ) (p : OrbitPlane) : ℝ :=
  1 + (Λ / 3) * a ^ 2 * p.2 ^ 2

/-- Polar axis factor `b(u) = 1 - u² = sin² θ`. -/
def kdsPolarB (p : OrbitPlane) : ℝ :=
  1 - p.2 ^ 2

/-- Radial directional weight `a₀ = Δ_r / Ξ²`. -/
def kdsWeightR (Λ M a : ℝ) (p : OrbitPlane) : ℝ :=
  kdsDeltaR Λ M a p / (kdsXi Λ a) ^ 2

/-- Polar directional weight `a₁ = (1 - u²) Δ_u / Ξ²`. -/
def kdsWeightU (Λ a : ℝ) (p : OrbitPlane) : ℝ :=
  kdsPolarB p * kdsDeltaU Λ a p / (kdsXi Λ a) ^ 2

/-- 2D orbit conformal factor `Ω = Σ / Ξ²` (`s = -2 Λ Ω`). -/
def kdsOrbitFactor (Λ a : ℝ) (p : OrbitPlane) : ℝ :=
  kdsSigma a p / (kdsXi Λ a) ^ 2

/-- Boyer–Lindquist axial numerator `A = (r² + a²)² Δ_u - a² (1 - u²) Δ_r`. -/
def kdsMetricA (Λ M a : ℝ) (p : OrbitPlane) : ℝ :=
  (p.1 ^ 2 + a ^ 2) ^ 2 * kdsDeltaU Λ a p - a ^ 2 * kdsPolarB p * kdsDeltaR Λ M a p

/-- Axial Killing norm `X = g(∂_φ, ∂_φ) = (1 - u²) A / (Ξ² Σ)`. -/
def kdsAxialNorm (Λ M a : ℝ) (p : OrbitPlane) : ℝ :=
  kdsPolarB p * kdsMetricA Λ M a p / ((kdsXi Λ a) ^ 2 * kdsSigma a p)

/-- Frame-dragging angular velocity `w = -g(∂_t, ∂_φ) / g(∂_φ, ∂_φ)`. -/
def kdsDragging (Λ M a : ℝ) (p : OrbitPlane) : ℝ :=
  a * ((Λ / 3) * (p.1 ^ 2 + a ^ 2) * kdsSigma a p + 2 * M * p.1) / kdsMetricA Λ M a p

/-- Cosmological twist potential `Y` (`∂_r Y = -(X² / a₀) ∂_u w`, `∂_u Y = (X² / a₁) ∂_r w`). -/
def kdsTwist (Λ M a : ℝ) (p : OrbitPlane) : ℝ :=
  (2 * M * a * (p.2 ^ 3 - 3 * p.2) * kdsSigma a p -
    2 * M * a ^ 3 * p.2 * (kdsPolarB p) ^ 2) / ((kdsXi Λ a) ^ 2 * kdsSigma a p)

/-- Open exterior Boyer–Lindquist orbit domain `{0 < r, |u| < 1, 0 < Δ_r(r)}`. -/
def kdsExteriorDomain (Λ M a : ℝ) : Set OrbitPlane :=
  {p : OrbitPlane | 0 < p.1 ∧ p.2 ^ 2 < 1 ∧ 0 < kdsDeltaR Λ M a p}

/-! ### 2. Positivity, ergoregion-safe Lorentzian signature, and Komar pole jump -/

theorem kdsXi_pos {Λ : ℝ} (hΛ : 0 ≤ Λ) (a : ℝ) : 0 < kdsXi Λ a := by
  unfold kdsXi
  have h : 0 ≤ (Λ / 3) * a ^ 2 := by positivity
  linarith

theorem kdsSigma_pos {a : ℝ} {p : OrbitPlane} (hr : 0 < p.1) : 0 < kdsSigma a p := by
  unfold kdsSigma
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (by positivity)

theorem kdsDeltaU_pos {Λ : ℝ} (hΛ : 0 ≤ Λ) (a : ℝ) (p : OrbitPlane) : 0 < kdsDeltaU Λ a p := by
  unfold kdsDeltaU
  have h : 0 ≤ (Λ / 3) * a ^ 2 * p.2 ^ 2 := by positivity
  linarith

theorem kdsPolarB_pos {p : OrbitPlane} (hu : p.2 ^ 2 < 1) : 0 < kdsPolarB p := by
  unfold kdsPolarB; linarith

/-- Exact manifestly positive identity `A = Σ (r² + a²) Ξ + 2 M r a² (1 - u²)`,
showing `A > 0` across all ergoregions regardless of the sign of `Δ_r`. -/
theorem kdsMetricA_eq_pos_form (Λ M a : ℝ) (p : OrbitPlane) :
    kdsMetricA Λ M a p =
      kdsSigma a p * (p.1 ^ 2 + a ^ 2) * kdsXi Λ a +
        2 * M * p.1 * a ^ 2 * kdsPolarB p := by
  unfold kdsMetricA kdsSigma kdsXi kdsDeltaU kdsPolarB kdsDeltaR
  ring

theorem kdsMetricA_pos {Λ M a : ℝ} {p : OrbitPlane}
    (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hr : 0 < p.1) (hu : p.2 ^ 2 < 1) :
    0 < kdsMetricA Λ M a p := by
  rw [kdsMetricA_eq_pos_form]
  have h1 : 0 < kdsSigma a p * (p.1 ^ 2 + a ^ 2) * kdsXi Λ a := by
    have hSig := kdsSigma_pos (a := a) hr
    have hr2 : 0 < p.1 ^ 2 + a ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (sq_nonneg a)
    have hXi := kdsXi_pos hΛ a
    positivity
  have h2 : 0 ≤ 2 * M * p.1 * a ^ 2 * kdsPolarB p := by
    have hb := (kdsPolarB_pos hu).le
    positivity
  linarith

theorem kdsAxialNorm_pos {Λ M a : ℝ} {p : OrbitPlane}
    (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hr : 0 < p.1) (hu : p.2 ^ 2 < 1) :
    0 < kdsAxialNorm Λ M a p := by
  unfold kdsAxialNorm
  have hb := kdsPolarB_pos hu
  have hA := kdsMetricA_pos (a := a) hΛ hM hr hu
  have hXi := kdsXi_pos hΛ a
  have hSig := kdsSigma_pos (a := a) hr
  positivity

theorem kdsExteriorDomain_isOpen (Λ M a : ℝ) : IsOpen (kdsExteriorDomain Λ M a) := by
  have hc : Continuous (kdsDeltaR Λ M a) := by unfold kdsDeltaR; fun_prop
  unfold kdsExteriorDomain
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt (continuous_snd.pow 2) continuous_const).inter
      (isOpen_lt continuous_const hc))

/-- Exact South-pole (`u = -1`) and North-pole (`u = +1`) values of `kdsTwist`
and their Komar angular-momentum difference `8 M a / Ξ²`. -/
theorem kdsTwist_pole_values {Λ M a r : ℝ} (hXi : kdsXi Λ a ≠ 0) (hSig : r ^ 2 + a ^ 2 ≠ 0) :
    kdsTwist Λ M a (r, -1) = 4 * M * a / (kdsXi Λ a) ^ 2 ∧
    kdsTwist Λ M a (r, 1) = -(4 * M * a) / (kdsXi Λ a) ^ 2 ∧
    kdsTwist Λ M a (r, -1) - kdsTwist Λ M a (r, 1) = 8 * M * a / (kdsXi Λ a) ^ 2 := by
  have h1 : kdsTwist Λ M a (r, -1) = 4 * M * a / (kdsXi Λ a) ^ 2 := by
    unfold kdsTwist kdsSigma kdsPolarB
    field_simp [hXi, hSig]
    ring
  have h2 : kdsTwist Λ M a (r, 1) = -(4 * M * a) / (kdsXi Λ a) ^ 2 := by
    unfold kdsTwist kdsSigma kdsPolarB
    field_simp [hXi, hSig]
    ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  field_simp [hXi]
  ring

/-- Every point of the Kerr–de Sitter exterior `{0 < r, u² < 1, 0 < Δ_r}` has
strictly Lorentzian signature `(−, +, +, +)` (including inside ergoregions). -/
theorem kds_lorentzian_signature {Λ M a : ℝ} {p : OrbitPlane}
    (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hp : p ∈ kdsExteriorDomain Λ M a) :
    let Mat4 := deSitterMetricMatrix (kdsWeightR Λ M a) (kdsWeightU Λ a)
      (kdsOrbitFactor Λ a) (kdsAxialNorm Λ M a) (kdsDragging Λ M a) p
    let q (u v : CircularSlot → ℝ) := ∑ i, ∑ j, Mat4 i j * u i * v j
    ∃ t : CircularSlot → ℝ, q t t = -1 ∧
      ∀ v : CircularSlot → ℝ, q t v = 0 → v ≠ 0 → 0 < q v v := by
  rcases hp with ⟨hr, hu, hDr⟩
  have hXi := kdsXi_pos hΛ a
  have ha₀ : 0 < kdsWeightR Λ M a p := by unfold kdsWeightR; positivity
  have ha₁ : 0 < kdsWeightU Λ a p := by
    unfold kdsWeightU
    have hb := kdsPolarB_pos hu
    have hDu := kdsDeltaU_pos hΛ a p
    positivity
  have hΩ : 0 < kdsOrbitFactor Λ a p := by
    unfold kdsOrbitFactor
    have hSig := kdsSigma_pos (a := a) hr
    positivity
  have hX := kdsAxialNorm_pos (a := a) hΛ hM hr hu
  exact deSitterMetricMatrix_lorentzian_signature ha₀ ha₁ hΩ hX

/-! ### 3. Exact Fréchet Ernst–de Sitter PDE verification on `kdsExteriorDomain` -/

private theorem directional_radial_eq {f : OrbitPlane → ℝ} {p : OrbitPlane} {val : ℝ}
    (hf : DifferentiableAt ℝ f p)
    (hd : HasDerivAt (fun r : ℝ => f (r, p.2)) val p.1) :
    directional radial f p = val :=
  (hf.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).unique hd

private theorem directional_polar_eq {f : OrbitPlane → ℝ} {p : OrbitPlane} {val : ℝ}
    (hf : DifferentiableAt ℝ f p)
    (hd : HasDerivAt (fun u : ℝ => f (p.1, u)) val p.2) :
    directional polar f p = val :=
  (hf.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).unique hd

private theorem hasDerivAt_const_mul_id (c x : ℝ) :
    HasDerivAt (fun t : ℝ => c * t) c x := by
  simpa only [mul_one] using (hasDerivAt_id' x).const_mul c

private theorem hasDerivAt_mul_const_id (c x : ℝ) :
    HasDerivAt (fun t : ℝ => c * t) c x :=
  hasDerivAt_const_mul_id c x

private theorem hasDerivAt_sq_id (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
  simpa using (hasDerivAt_pow 2 x)

private theorem hasDerivAt_cube_id (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
  simpa using (hasDerivAt_pow 3 x)

private theorem hasDerivAt_sigma_r (a : ℝ) (p : OrbitPlane) :
    HasDerivAt (fun r : ℝ => kdsSigma a (r, p.2)) (2 * p.1) p.1 := by
  unfold kdsSigma
  exact (hasDerivAt_sq_id p.1).add_const (a ^ 2 * p.2 ^ 2)

private theorem hasDerivAt_sigma_u (a : ℝ) (p : OrbitPlane) :
    HasDerivAt (fun u : ℝ => kdsSigma a (p.1, u)) (2 * a ^ 2 * p.2) p.2 := by
  unfold kdsSigma
  have h : HasDerivAt (fun u : ℝ => a ^ 2 * u ^ 2) (a ^ 2 * (2 * p.2)) p.2 :=
    (hasDerivAt_sq_id p.2).const_mul (a ^ 2)
  convert h.const_add (p.1 ^ 2) using 1
  ring

private theorem hasDerivAt_deltaR_r (Λ M a : ℝ) (p : OrbitPlane) :
    HasDerivAt (fun r : ℝ => kdsDeltaR Λ M a (r, p.2))
      (2 * p.1 * (1 - (Λ / 3) * p.1 ^ 2) +
        (p.1 ^ 2 + a ^ 2) * (-((Λ / 3) * (2 * p.1))) - 2 * M) p.1 := by
  unfold kdsDeltaR
  have h1 : HasDerivAt (fun r : ℝ => r ^ 2 + a ^ 2) (2 * p.1) p.1 :=
    (hasDerivAt_sq_id p.1).add_const (a ^ 2)
  have h2 : HasDerivAt (fun r : ℝ => 1 - (Λ / 3) * r ^ 2) (-((Λ / 3) * (2 * p.1))) p.1 := by
    have hm : HasDerivAt (fun r : ℝ => (Λ / 3) * r ^ 2) ((Λ / 3) * (2 * p.1)) p.1 :=
      (hasDerivAt_sq_id p.1).const_mul (Λ / 3)
    exact hm.const_sub (1 : ℝ)
  have h3 : HasDerivAt (fun r : ℝ => 2 * M * r) (2 * M) p.1 :=
    hasDerivAt_const_mul_id (2 * M) p.1
  exact (h1.mul h2).sub h3

private theorem hasDerivAt_deltaU_u (Λ a : ℝ) (p : OrbitPlane) :
    HasDerivAt (fun u : ℝ => kdsDeltaU Λ a (p.1, u)) ((Λ / 3) * a ^ 2 * (2 * p.2)) p.2 := by
  unfold kdsDeltaU
  have h : HasDerivAt (fun u : ℝ => (Λ / 3) * a ^ 2 * u ^ 2) ((Λ / 3) * a ^ 2 * (2 * p.2)) p.2 := by
    convert (hasDerivAt_sq_id p.2).const_mul ((Λ / 3) * a ^ 2) using 1
  exact h.const_add (1 : ℝ)

private theorem hasDerivAt_polarB_u (p : OrbitPlane) :
    HasDerivAt (fun u : ℝ => kdsPolarB (p.1, u)) (-(2 * p.2)) p.2 := by
  unfold kdsPolarB
  exact (hasDerivAt_sq_id p.2).const_sub (1 : ℝ)

private def dMetricA_r (Λ M a : ℝ) (p : OrbitPlane) : ℝ :=
  (2 * p.1 * (p.1 ^ 2 + a ^ 2) + 2 * p.1 * kdsSigma a p) * kdsXi Λ a +
    2 * M * a ^ 2 * kdsPolarB p

private def dMetricA_u (Λ M a : ℝ) (p : OrbitPlane) : ℝ :=
  (2 * a ^ 2 * p.2) * (p.1 ^ 2 + a ^ 2) * kdsXi Λ a +
    2 * M * p.1 * a ^ 2 * (-(2 * p.2))

private theorem hasDerivAt_metricA_r (Λ M a : ℝ) (p : OrbitPlane) :
    HasDerivAt (fun r : ℝ => kdsMetricA Λ M a (r, p.2)) (dMetricA_r Λ M a p) p.1 := by
  have heq : (fun r : ℝ => kdsMetricA Λ M a (r, p.2)) =
      (fun r : ℝ => (kdsSigma a (r, p.2) * (r ^ 2 + a ^ 2)) * kdsXi Λ a +
        (2 * M * a ^ 2 * kdsPolarB p) * r) := by
    funext r; rw [kdsMetricA_eq_pos_form]; unfold kdsPolarB; ring
  rw [heq]
  have hr2 : HasDerivAt (fun r : ℝ => r ^ 2 + a ^ 2) (2 * p.1) p.1 :=
    (hasDerivAt_sq_id p.1).add_const (a ^ 2)
  have h1 := ((hasDerivAt_sigma_r a p).mul hr2).mul_const (kdsXi Λ a)
  have h2 : HasDerivAt (fun r : ℝ => (2 * M * a ^ 2 * kdsPolarB p) * r)
      (2 * M * a ^ 2 * kdsPolarB p) p.1 :=
    hasDerivAt_const_mul_id (2 * M * a ^ 2 * kdsPolarB p) p.1
  convert h1.add h2 using 1
  unfold dMetricA_r; ring

private theorem hasDerivAt_metricA_u (Λ M a : ℝ) (p : OrbitPlane) :
    HasDerivAt (fun u : ℝ => kdsMetricA Λ M a (p.1, u)) (dMetricA_u Λ M a p) p.2 := by
  have heq : (fun u : ℝ => kdsMetricA Λ M a (p.1, u)) =
      (fun u : ℝ => kdsSigma a (p.1, u) * ((p.1 ^ 2 + a ^ 2) * kdsXi Λ a) +
        (2 * M * p.1 * a ^ 2) * kdsPolarB (p.1, u)) := by
    funext u; rw [kdsMetricA_eq_pos_form]; ring
  rw [heq]
  have h1 := (hasDerivAt_sigma_u a p).mul_const ((p.1 ^ 2 + a ^ 2) * kdsXi Λ a)
  have h2 := (hasDerivAt_polarB_u p).const_mul (2 * M * p.1 * a ^ 2)
  convert h1.add h2 using 1
  unfold dMetricA_u; ring

theorem kdsWeightR_contDiffOn (Λ M a : ℝ) {n : ℕ∞ω} (U : Set OrbitPlane) :
    ContDiffOn ℝ n (kdsWeightR Λ M a) U := by
  unfold kdsWeightR kdsDeltaR kdsXi
  fun_prop

theorem kdsWeightU_contDiffOn (Λ a : ℝ) {n : ℕ∞ω} (U : Set OrbitPlane) :
    ContDiffOn ℝ n (kdsWeightU Λ a) U := by
  unfold kdsWeightU kdsPolarB kdsDeltaU kdsXi
  fun_prop

theorem kdsOrbitFactor_contDiffOn (Λ a : ℝ) {n : ℕ∞ω} (U : Set OrbitPlane) :
    ContDiffOn ℝ n (kdsOrbitFactor Λ a) U := by
  unfold kdsOrbitFactor kdsSigma kdsXi
  fun_prop

theorem kdsAxialNorm_contDiffOn {Λ M a : ℝ} {n : ℕ∞ω} (hΛ : 0 ≤ Λ) :
    ContDiffOn ℝ n (kdsAxialNorm Λ M a) (kdsExteriorDomain Λ M a) := by
  have hnum : ContDiffOn ℝ n (fun p : OrbitPlane => kdsPolarB p * kdsMetricA Λ M a p)
      (kdsExteriorDomain Λ M a) := by
    unfold kdsMetricA kdsPolarB kdsDeltaU kdsDeltaR
    fun_prop
  have hden : ContDiffOn ℝ n (fun p : OrbitPlane => (kdsXi Λ a) ^ 2 * kdsSigma a p)
      (kdsExteriorDomain Λ M a) := by
    unfold kdsXi kdsSigma
    fun_prop
  refine hnum.div hden fun p hp => ?_
  have hXi := kdsXi_pos hΛ a
  have hSig := kdsSigma_pos (a := a) hp.1
  positivity

theorem kdsDragging_contDiffOn {Λ M a : ℝ} {n : ℕ∞ω} (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) :
    ContDiffOn ℝ n (kdsDragging Λ M a) (kdsExteriorDomain Λ M a) := by
  have hnum : ContDiffOn ℝ n
      (fun p : OrbitPlane => a * ((Λ / 3) * (p.1 ^ 2 + a ^ 2) * kdsSigma a p + 2 * M * p.1))
      (kdsExteriorDomain Λ M a) := by
    unfold kdsSigma
    fun_prop
  have hden : ContDiffOn ℝ n (kdsMetricA Λ M a) (kdsExteriorDomain Λ M a) := by
    unfold kdsMetricA kdsDeltaU kdsPolarB kdsDeltaR
    fun_prop
  refine hnum.div hden fun p hp => ?_
  exact (kdsMetricA_pos hΛ hM hp.1 hp.2.1).ne'

theorem kdsTwist_contDiffOn {Λ M a : ℝ} {n : ℕ∞ω} (hΛ : 0 ≤ Λ) :
    ContDiffOn ℝ n (kdsTwist Λ M a) (kdsExteriorDomain Λ M a) := by
  have hnum : ContDiffOn ℝ n
      (fun p : OrbitPlane => 2 * M * a * (p.2 ^ 3 - 3 * p.2) * kdsSigma a p -
        2 * M * a ^ 3 * p.2 * (kdsPolarB p) ^ 2)
      (kdsExteriorDomain Λ M a) := by
    unfold kdsSigma kdsPolarB
    fun_prop
  have hden : ContDiffOn ℝ n (fun p : OrbitPlane => (kdsXi Λ a) ^ 2 * kdsSigma a p)
      (kdsExteriorDomain Λ M a) := by
    unfold kdsXi kdsSigma
    fun_prop
  refine hnum.div hden fun p hp => ?_
  have hXi := kdsXi_pos hΛ a
  have hSig := kdsSigma_pos (a := a) hp.1
  positivity

/-- Exact frame-dragging twist duality `IsDeSitterTwistOn` for the Boyer–Lindquist
Kerr–de Sitter solution family on `kdsExteriorDomain Λ M a`. -/
theorem kds_isDeSitterTwistOn {Λ M a : ℝ} (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) :
    IsDeSitterTwistOn (kdsWeightR Λ M a) (kdsWeightU Λ a)
      (kdsAxialNorm Λ M a) (kdsDragging Λ M a) (kdsTwist Λ M a)
      (kdsExteriorDomain Λ M a) := by
  intro p hp
  rcases hp with ⟨hr, hu, hDr⟩
  have hnhds := (kdsExteriorDomain_isOpen Λ M a).mem_nhds ⟨hr, hu, hDr⟩
  have hXi_ne : kdsXi Λ a ≠ 0 := (kdsXi_pos hΛ a).ne'
  have hSig_ne : kdsSigma a p ≠ 0 := (kdsSigma_pos (a := a) hr).ne'
  have hA_ne : kdsMetricA Λ M a p ≠ 0 := (kdsMetricA_pos hΛ hM hr hu).ne'
  have hDen_ne : (kdsXi Λ a) ^ 2 * kdsSigma a p ≠ 0 := mul_ne_zero (pow_ne_zero 2 hXi_ne) hSig_ne
  have hDr_ne : kdsDeltaR Λ M a p ≠ 0 := hDr.ne'
  have hb_ne : kdsPolarB p ≠ 0 := (kdsPolarB_pos hu).ne'
  have hDu_ne : kdsDeltaU Λ a p ≠ 0 := (kdsDeltaU_pos hΛ a p).ne'
  have hw_diff : DifferentiableAt ℝ (kdsDragging Λ M a) p :=
    ((kdsDragging_contDiffOn (n := 1) hΛ hM).contDiffAt hnhds).differentiableAt (by simp)
  have hY_diff : DifferentiableAt ℝ (kdsTwist Λ M a) p :=
    ((kdsTwist_contDiffOn (n := 1) hΛ).contDiffAt hnhds).differentiableAt (by simp)
  have hdY_r : directional radial (kdsTwist Λ M a) p =
      ((2 * M * a * (p.2 ^ 3 - 3 * p.2) * (2 * p.1)) * ((kdsXi Λ a) ^ 2 * kdsSigma a p) -
        (2 * M * a * (p.2 ^ 3 - 3 * p.2) * kdsSigma a p -
          2 * M * a ^ 3 * p.2 * (kdsPolarB p) ^ 2) * ((kdsXi Λ a) ^ 2 * (2 * p.1))) /
      ((kdsXi Λ a) ^ 2 * kdsSigma a p) ^ 2 := by
    apply directional_radial_eq hY_diff
    unfold kdsTwist
    have hN1 := (hasDerivAt_sigma_r a p).const_mul (2 * M * a * (p.2 ^ 3 - 3 * p.2))
    have hN : HasDerivAt
        (fun r : ℝ => 2 * M * a * (p.2 ^ 3 - 3 * p.2) * kdsSigma a (r, p.2) -
          2 * M * a ^ 3 * p.2 * (kdsPolarB (r, p.2)) ^ 2)
        (2 * M * a * (p.2 ^ 3 - 3 * p.2) * (2 * p.1)) p.1 := by
      have he : (fun r : ℝ => 2 * M * a * (p.2 ^ 3 - 3 * p.2) * kdsSigma a (r, p.2) -
          2 * M * a ^ 3 * p.2 * (kdsPolarB (r, p.2)) ^ 2) =
          (fun r : ℝ => 2 * M * a * (p.2 ^ 3 - 3 * p.2) * kdsSigma a (r, p.2) -
            2 * M * a ^ 3 * p.2 * (kdsPolarB p) ^ 2) := by
        funext r; unfold kdsPolarB; rfl
      rw [he]
      exact hN1.sub_const _
    have hD := (hasDerivAt_sigma_r a p).const_mul ((kdsXi Λ a) ^ 2)
    exact hN.div hD hDen_ne
  have hdY_u : directional polar (kdsTwist Λ M a) p =
      (((2 * M * a * (3 * p.2 ^ 2 - 3)) * kdsSigma a p +
          (2 * M * a * (p.2 ^ 3 - 3 * p.2)) * (2 * a ^ 2 * p.2) -
          ((2 * M * a ^ 3) * (kdsPolarB p) ^ 2 +
            (2 * M * a ^ 3 * p.2) * (2 * kdsPolarB p * (-(2 * p.2))))) *
        ((kdsXi Λ a) ^ 2 * kdsSigma a p) -
        (2 * M * a * (p.2 ^ 3 - 3 * p.2) * kdsSigma a p -
          2 * M * a ^ 3 * p.2 * (kdsPolarB p) ^ 2) * ((kdsXi Λ a) ^ 2 * (2 * a ^ 2 * p.2))) /
      ((kdsXi Λ a) ^ 2 * kdsSigma a p) ^ 2 := by
    apply directional_polar_eq hY_diff
    unfold kdsTwist
    have hu3 : HasDerivAt (fun u : ℝ => 2 * M * a * (u ^ 3 - 3 * u))
        (2 * M * a * (3 * p.2 ^ 2 - 3)) p.2 := by
      have h3u : HasDerivAt (fun u : ℝ => 3 * u) 3 p.2 := hasDerivAt_const_mul_id 3 p.2
      exact ((hasDerivAt_cube_id p.2).sub h3u).const_mul (2 * M * a)
    have hN1 := hu3.mul (hasDerivAt_sigma_u a p)
    have hb2 : HasDerivAt (fun u : ℝ => (kdsPolarB (p.1, u)) ^ 2)
        (2 * kdsPolarB p * (-(2 * p.2))) p.2 := by
      convert (hasDerivAt_polarB_u p).pow 2 using 1
      simp [pow_one]
    have hu_lin : HasDerivAt (fun u : ℝ => 2 * M * a ^ 3 * u) (2 * M * a ^ 3) p.2 :=
      hasDerivAt_const_mul_id (2 * M * a ^ 3) p.2
    have hN2 := hu_lin.mul hb2
    have hD := (hasDerivAt_sigma_u a p).const_mul ((kdsXi Λ a) ^ 2)
    exact (hN1.sub hN2).div hD hDen_ne
  have hdw_r : directional radial (kdsDragging Λ M a) p =
      ((a * (((Λ / 3) * (2 * p.1)) * kdsSigma a p +
          ((Λ / 3) * (p.1 ^ 2 + a ^ 2)) * (2 * p.1) + 2 * M)) * kdsMetricA Λ M a p -
        (a * ((Λ / 3) * (p.1 ^ 2 + a ^ 2) * kdsSigma a p + 2 * M * p.1)) * dMetricA_r Λ M a p) /
      (kdsMetricA Λ M a p) ^ 2 := by
    apply directional_radial_eq hw_diff
    unfold kdsDragging
    have hr2 : HasDerivAt (fun r : ℝ => (Λ / 3) * (r ^ 2 + a ^ 2)) ((Λ / 3) * (2 * p.1)) p.1 :=
      ((hasDerivAt_sq_id p.1).add_const (a ^ 2)).const_mul (Λ / 3)
    have hlin : HasDerivAt (fun r : ℝ => 2 * M * r) (2 * M) p.1 :=
      hasDerivAt_const_mul_id (2 * M) p.1
    have hN := ((hr2.mul (hasDerivAt_sigma_r a p)).add hlin).const_mul a
    exact hN.div (hasDerivAt_metricA_r Λ M a p) hA_ne
  have hdw_u : directional polar (kdsDragging Λ M a) p =
      ((a * (((Λ / 3) * (p.1 ^ 2 + a ^ 2)) * (2 * a ^ 2 * p.2))) * kdsMetricA Λ M a p -
        (a * ((Λ / 3) * (p.1 ^ 2 + a ^ 2) * kdsSigma a p + 2 * M * p.1)) * dMetricA_u Λ M a p) /
      (kdsMetricA Λ M a p) ^ 2 := by
    apply directional_polar_eq hw_diff
    unfold kdsDragging
    have hinner := ((hasDerivAt_sigma_u a p).const_mul ((Λ / 3) * (p.1 ^ 2 + a ^ 2))).add_const
      (2 * M * p.1)
    have hN := hinner.const_mul a
    exact hN.div (hasDerivAt_metricA_u Λ M a p) hA_ne
  constructor
  · rw [hdY_r, hdw_u]
    unfold kdsAxialNorm kdsWeightR dMetricA_u
    field_simp [hXi_ne, hSig_ne, hA_ne, hDr_ne]
    rw [kdsMetricA_eq_pos_form]
    unfold kdsXi kdsSigma kdsPolarB kdsDeltaR
    ring
  · rw [hdY_u, hdw_r]
    unfold kdsAxialNorm kdsWeightU dMetricA_r
    field_simp [hXi_ne, hSig_ne, hA_ne, hb_ne, hDu_ne]
    rw [kdsMetricA_eq_pos_form]
    unfold kdsXi kdsSigma kdsPolarB kdsDeltaU
    ring

/-- Vanishing of the conservative scalar Ernst `twistResidual` on the
Boyer–Lindquist Kerr–de Sitter exterior. -/
theorem kds_twistResidual_eq_zero {Λ M a : ℝ} (hΛ : 0 ≤ Λ) (hM : 0 ≤ M)
    {p : OrbitPlane} (hp : p ∈ kdsExteriorDomain Λ M a) :
    twistResidual directions (deSitterWeights (kdsWeightR Λ M a) (kdsWeightU Λ a))
      (kdsAxialNorm Λ M a) (kdsTwist Λ M a) p = 0 := by
  have hXi := kdsXi_pos hΛ a
  refine twistResidual_eq_zero_of_isDeSitterTwist (kdsExteriorDomain_isOpen Λ M a)
    (kdsDragging_contDiffOn hΛ hM)
    (fun q hq => by unfold kdsWeightR; have := hq.2.2; positivity)
    (fun q hq => by
      unfold kdsWeightU
      have hb := kdsPolarB_pos hq.2.1
      have hDu := kdsDeltaU_pos hΛ a q
      positivity)
    (fun q hq => kdsAxialNorm_pos hΛ hM hq.1 hq.2.1)
    (kds_isDeSitterTwistOn hΛ hM) hp

private theorem kdsAxialNorm_partial_fraction {Λ M a : ℝ} {p : OrbitPlane}
    (hXi : kdsXi Λ a ≠ 0) (hSig : kdsSigma a p ≠ 0) :
    kdsAxialNorm Λ M a p =
      kdsPolarB p * (p.1 ^ 2 + a ^ 2) / kdsXi Λ a +
        2 * M * a ^ 2 * (kdsPolarB p) ^ 2 * p.1 / ((kdsXi Λ a) ^ 2 * kdsSigma a p) := by
  unfold kdsAxialNorm
  rw [kdsMetricA_eq_pos_form]
  field_simp [hXi, hSig]

private def kdsAxialDr (Λ M a : ℝ) (p : OrbitPlane) : ℝ :=
  2 * p.1 * kdsPolarB p / kdsXi Λ a +
    2 * M * a ^ 2 * (kdsPolarB p) ^ 2 * (a ^ 2 * p.2 ^ 2 - p.1 ^ 2) /
      ((kdsXi Λ a) ^ 2 * (kdsSigma a p) ^ 2)

private def kdsAxialDu (Λ M a : ℝ) (p : OrbitPlane) : ℝ :=
  -(2 * p.2 * (p.1 ^ 2 + a ^ 2)) / kdsXi Λ a -
    4 * M * a ^ 2 * p.1 * p.2 * kdsPolarB p * (2 * kdsSigma a p + a ^ 2 * kdsPolarB p) /
      ((kdsXi Λ a) ^ 2 * (kdsSigma a p) ^ 2)

private theorem directional_radial_kdsAxialNorm {Λ M a : ℝ} {p : OrbitPlane}
    (hΛ : 0 ≤ Λ) (hp : p ∈ kdsExteriorDomain Λ M a) :
    directional radial (kdsAxialNorm Λ M a) p = kdsAxialDr Λ M a p := by
  have hnhds := (kdsExteriorDomain_isOpen Λ M a).mem_nhds hp
  have hXd : DifferentiableAt ℝ (kdsAxialNorm Λ M a) p :=
    ((kdsAxialNorm_contDiffOn (n := 1) hΛ).contDiffAt hnhds).differentiableAt (by simp)
  have hXi_ne : kdsXi Λ a ≠ 0 := (kdsXi_pos hΛ a).ne'
  have hSig_ne : kdsSigma a p ≠ 0 := (kdsSigma_pos (a := a) hp.1).ne'
  apply directional_radial_eq hXd
  have heq : (fun r : ℝ => kdsAxialNorm Λ M a (r, p.2)) =ᶠ[𝓝 p.1]
      (fun r : ℝ => (kdsPolarB p / kdsXi Λ a) * (r ^ 2 + a ^ 2) +
        (2 * M * a ^ 2 * (kdsPolarB p) ^ 2 / (kdsXi Λ a) ^ 2) * (r / kdsSigma a (r, p.2))) := by
    have hpos : ∀ᶠ r : ℝ in 𝓝 p.1, 0 < r := lt_mem_nhds hp.1
    filter_upwards [hpos] with r hr
    have hSr : kdsSigma a (r, p.2) ≠ 0 := (kdsSigma_pos (a := a) (p := (r, p.2)) hr).ne'
    rw [kdsAxialNorm_partial_fraction hXi_ne hSr]
    unfold kdsPolarB; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hr2 : HasDerivAt (fun r : ℝ => r ^ 2 + a ^ 2) (2 * p.1) p.1 :=
    (hasDerivAt_sq_id p.1).add_const (a ^ 2)
  have h1 := hr2.const_mul (kdsPolarB p / kdsXi Λ a)
  have hquot := (hasDerivAt_id' p.1).div (hasDerivAt_sigma_r a p) hSig_ne
  have h2 := hquot.const_mul (2 * M * a ^ 2 * (kdsPolarB p) ^ 2 / (kdsXi Λ a) ^ 2)
  convert h1.add h2 using 1
  unfold kdsAxialDr kdsSigma
  field_simp [hXi_ne, hSig_ne]
  ring

private theorem directional_polar_kdsAxialNorm {Λ M a : ℝ} {p : OrbitPlane}
    (hΛ : 0 ≤ Λ) (hp : p ∈ kdsExteriorDomain Λ M a) :
    directional polar (kdsAxialNorm Λ M a) p = kdsAxialDu Λ M a p := by
  have hnhds := (kdsExteriorDomain_isOpen Λ M a).mem_nhds hp
  have hXd : DifferentiableAt ℝ (kdsAxialNorm Λ M a) p :=
    ((kdsAxialNorm_contDiffOn (n := 1) hΛ).contDiffAt hnhds).differentiableAt (by simp)
  have hXi_ne : kdsXi Λ a ≠ 0 := (kdsXi_pos hΛ a).ne'
  have hSig_ne : kdsSigma a p ≠ 0 := (kdsSigma_pos (a := a) hp.1).ne'
  apply directional_polar_eq hXd
  have heq : (fun u : ℝ => kdsAxialNorm Λ M a (p.1, u)) =
      (fun u : ℝ => ((p.1 ^ 2 + a ^ 2) / kdsXi Λ a) * kdsPolarB (p.1, u) +
        (2 * M * a ^ 2 * p.1 / (kdsXi Λ a) ^ 2) *
          ((kdsPolarB (p.1, u)) ^ 2 / kdsSigma a (p.1, u))) := by
    funext u
    have hSu : kdsSigma a (p.1, u) ≠ 0 := (kdsSigma_pos (a := a) (p := (p.1, u)) hp.1).ne'
    rw [kdsAxialNorm_partial_fraction hXi_ne hSu]
    ring
  rw [heq]
  have h1 := (hasDerivAt_polarB_u p).const_mul ((p.1 ^ 2 + a ^ 2) / kdsXi Λ a)
  have hb2 : HasDerivAt (fun u : ℝ => (kdsPolarB (p.1, u)) ^ 2)
      (2 * kdsPolarB p * (-(2 * p.2))) p.2 := by
    convert (hasDerivAt_polarB_u p).pow 2 using 1
    simp [pow_one]
  have hquot := hb2.div (hasDerivAt_sigma_u a p) hSig_ne
  have h2 := hquot.const_mul (2 * M * a ^ 2 * p.1 / (kdsXi Λ a) ^ 2)
  convert h1.add h2 using 1
  unfold kdsAxialDu
  field_simp [hXi_ne, hSig_ne]
  ring

/-- Vanishing of the cosmological scalar Ernst–de Sitter norm residual
`einsteinNormResidual` on the Boyer–Lindquist Kerr–de Sitter exterior. -/
theorem kds_einsteinNormResidual_eq_zero {Λ M a : ℝ} (hΛ : 0 ≤ Λ)
    {p : OrbitPlane} (hp : p ∈ kdsExteriorDomain Λ M a) :
    einsteinNormResidual directions (deSitterWeights (kdsWeightR Λ M a) (kdsWeightU Λ a))
      (deSitterSource Λ (kdsOrbitFactor Λ a))
      (kdsAxialNorm Λ M a) (kdsTwist Λ M a) p = 0 := by
  have hOpen := kdsExteriorDomain_isOpen Λ M a
  have hnhds := hOpen.mem_nhds hp
  have hXi_ne : kdsXi Λ a ≠ 0 := (kdsXi_pos hΛ a).ne'
  have hSig_ne : kdsSigma a p ≠ 0 := (kdsSigma_pos (a := a) hp.1).ne'
  have hDen_ne : (kdsXi Λ a) ^ 2 * kdsSigma a p ≠ 0 := mul_ne_zero (pow_ne_zero 2 hXi_ne) hSig_ne
  let fluxR : OrbitPlane → ℝ := fun q => kdsWeightR Λ M a q * kdsAxialDr Λ M a q
  let fluxU : OrbitPlane → ℝ := fun q => kdsWeightU Λ a q * kdsAxialDu Λ M a q
  have hEvR : (fun q => kdsWeightR Λ M a q * directional radial (kdsAxialNorm Λ M a) q) =ᶠ[𝓝 p]
      fluxR := by
    filter_upwards [hnhds] with q hq
    simp only [fluxR, directional_radial_kdsAxialNorm hΛ hq]
  have hEvU : (fun q => kdsWeightU Λ a q * directional polar (kdsAxialNorm Λ M a) q) =ᶠ[𝓝 p]
      fluxU := by
    filter_upwards [hnhds] with q hq
    simp only [fluxU, directional_polar_kdsAxialNorm hΛ hq]
  have hfluxR_diff : DifferentiableAt ℝ fluxR p := by
    have hcd : ContDiffOn ℝ 1 fluxR (kdsExteriorDomain Λ M a) := by
      refine (kdsWeightR_contDiffOn Λ M a _).mul ?_
      unfold kdsAxialDr
      have h1 : ContDiffOn ℝ 1 (fun q : OrbitPlane => 2 * q.1 * kdsPolarB q / kdsXi Λ a)
          (kdsExteriorDomain Λ M a) := by
        unfold kdsPolarB; exact (by fun_prop : ContDiffOn ℝ 1 (fun q : OrbitPlane => 2 * q.1 * (1 - q.2 ^ 2)) _).div
          contDiffOn_const (fun _ _ => hXi_ne)
      have h2 : ContDiffOn ℝ 1
          (fun q : OrbitPlane => 2 * M * a ^ 2 * (kdsPolarB q) ^ 2 * (a ^ 2 * q.2 ^ 2 - q.1 ^ 2) /
            ((kdsXi Λ a) ^ 2 * (kdsSigma a q) ^ 2))
          (kdsExteriorDomain Λ M a) := by
        have hn2 : ContDiffOn ℝ 1
            (fun q : OrbitPlane => 2 * M * a ^ 2 * (kdsPolarB q) ^ 2 * (a ^ 2 * q.2 ^ 2 - q.1 ^ 2))
            (kdsExteriorDomain Λ M a) := by unfold kdsPolarB; fun_prop
        have hd2 : ContDiffOn ℝ 1
            (fun q : OrbitPlane => (kdsXi Λ a) ^ 2 * (kdsSigma a q) ^ 2)
            (kdsExteriorDomain Λ M a) := by unfold kdsSigma; fun_prop
        refine hn2.div hd2 fun q hq => ?_
        have hS := kdsSigma_pos (a := a) hq.1
        exact mul_ne_zero (pow_ne_zero 2 hXi_ne) (pow_ne_zero 2 hS.ne')
      exact h1.add h2
    exact (hcd.contDiffAt hnhds).differentiableAt (by simp)
  have hfluxU_diff : DifferentiableAt ℝ fluxU p := by
    have hcd : ContDiffOn ℝ 1 fluxU (kdsExteriorDomain Λ M a) := by
      refine (kdsWeightU_contDiffOn Λ a _).mul ?_
      unfold kdsAxialDu
      have h1 : ContDiffOn ℝ 1 (fun q : OrbitPlane => -(2 * q.2 * (q.1 ^ 2 + a ^ 2)) / kdsXi Λ a)
          (kdsExteriorDomain Λ M a) :=
        (by fun_prop : ContDiffOn ℝ 1 (fun q : OrbitPlane => -(2 * q.2 * (q.1 ^ 2 + a ^ 2))) _).div
          contDiffOn_const (fun _ _ => hXi_ne)
      have h2 : ContDiffOn ℝ 1
          (fun q : OrbitPlane =>
            4 * M * a ^ 2 * q.1 * q.2 * kdsPolarB q * (2 * kdsSigma a q + a ^ 2 * kdsPolarB q) /
              ((kdsXi Λ a) ^ 2 * (kdsSigma a q) ^ 2))
          (kdsExteriorDomain Λ M a) := by
        have hn2 : ContDiffOn ℝ 1
            (fun q : OrbitPlane =>
              4 * M * a ^ 2 * q.1 * q.2 * kdsPolarB q * (2 * kdsSigma a q + a ^ 2 * kdsPolarB q))
            (kdsExteriorDomain Λ M a) := by unfold kdsPolarB kdsSigma; fun_prop
        have hd2 : ContDiffOn ℝ 1
            (fun q : OrbitPlane => (kdsXi Λ a) ^ 2 * (kdsSigma a q) ^ 2)
            (kdsExteriorDomain Λ M a) := by unfold kdsSigma; fun_prop
        refine hn2.div hd2 fun q hq => ?_
        have hS := kdsSigma_pos (a := a) hq.1
        exact mul_ne_zero (pow_ne_zero 2 hXi_ne) (pow_ne_zero 2 hS.ne')
      exact h1.sub h2
    exact (hcd.contDiffAt hnhds).differentiableAt (by simp)
  let dDr_r : ℝ := 2 * p.1 * (1 - (Λ / 3) * p.1 ^ 2) +
    (p.1 ^ 2 + a ^ 2) * (-((Λ / 3) * (2 * p.1))) - 2 * M
  have hdFluxR : directional radial fluxR p =
      (dDr_r / (kdsXi Λ a) ^ 2) * kdsAxialDr Λ M a p +
      kdsWeightR Λ M a p *
        (2 * kdsPolarB p / kdsXi Λ a +
          (2 * M * a ^ 2 * (kdsPolarB p) ^ 2 / (kdsXi Λ a) ^ 2) *
            ((-(2 * p.1) * (kdsSigma a p) ^ 2 -
              (a ^ 2 * p.2 ^ 2 - p.1 ^ 2) * (2 * kdsSigma a p * (2 * p.1))) /
              (kdsSigma a p) ^ 4)) := by
    apply directional_radial_eq hfluxR_diff
    have hwR : HasDerivAt (fun r : ℝ => kdsWeightR Λ M a (r, p.2)) (dDr_r / (kdsXi Λ a) ^ 2) p.1 := by
      unfold kdsWeightR dDr_r
      convert (hasDerivAt_deltaR_r Λ M a p).div_const ((kdsXi Λ a) ^ 2) using 1
    have hd1 : HasDerivAt (fun r : ℝ => 2 * r * kdsPolarB (r, p.2) / kdsXi Λ a)
        (2 * kdsPolarB p / kdsXi Λ a) p.1 := by
      have he : (fun r : ℝ => 2 * r * kdsPolarB (r, p.2) / kdsXi Λ a) =
          (fun r : ℝ => (2 * kdsPolarB p / kdsXi Λ a) * r) := by
        funext r; unfold kdsPolarB; ring
      rw [he]
      exact hasDerivAt_const_mul_id (2 * kdsPolarB p / kdsXi Λ a) p.1
    have hnum_r : HasDerivAt (fun r : ℝ => a ^ 2 * p.2 ^ 2 - r ^ 2) (-(2 * p.1)) p.1 :=
      (hasDerivAt_sq_id p.1).const_sub (a ^ 2 * p.2 ^ 2)
    have hden_r : HasDerivAt (fun r : ℝ => (kdsSigma a (r, p.2)) ^ 2)
        (2 * kdsSigma a p * (2 * p.1)) p.1 := by
      convert (hasDerivAt_sigma_r a p).pow 2 using 1
      simp [pow_one]
    have hq_r := hnum_r.div hden_r (pow_ne_zero 2 hSig_ne)
    have hd2 : HasDerivAt
        (fun r : ℝ => 2 * M * a ^ 2 * (kdsPolarB (r, p.2)) ^ 2 * (a ^ 2 * p.2 ^ 2 - r ^ 2) /
          ((kdsXi Λ a) ^ 2 * (kdsSigma a (r, p.2)) ^ 2))
        ((2 * M * a ^ 2 * (kdsPolarB p) ^ 2 / (kdsXi Λ a) ^ 2) *
          ((-(2 * p.1) * (kdsSigma a p) ^ 2 -
            (a ^ 2 * p.2 ^ 2 - p.1 ^ 2) * (2 * kdsSigma a p * (2 * p.1))) /
            (kdsSigma a p) ^ 4)) p.1 := by
      have he : (fun r : ℝ => 2 * M * a ^ 2 * (kdsPolarB (r, p.2)) ^ 2 * (a ^ 2 * p.2 ^ 2 - r ^ 2) /
          ((kdsXi Λ a) ^ 2 * (kdsSigma a (r, p.2)) ^ 2)) =
          (fun r : ℝ => (2 * M * a ^ 2 * (kdsPolarB p) ^ 2 / (kdsXi Λ a) ^ 2) *
            ((a ^ 2 * p.2 ^ 2 - r ^ 2) / (kdsSigma a (r, p.2)) ^ 2)) := by
        funext r; unfold kdsPolarB; ring
      rw [he]
      convert hq_r.const_mul (2 * M * a ^ 2 * (kdsPolarB p) ^ 2 / (kdsXi Λ a) ^ 2) using 1
      ring
    exact hwR.mul (hd1.add hd2)
  let dwU_u : ℝ := ((-(2 * p.2)) * kdsDeltaU Λ a p +
    kdsPolarB p * ((Λ / 3) * a ^ 2 * (2 * p.2))) / (kdsXi Λ a) ^ 2
  let dNumU_u : ℝ :=
    ((-(2 * p.2)) * p.2 + kdsPolarB p) * (2 * kdsSigma a p + a ^ 2 * kdsPolarB p) +
    (p.2 * kdsPolarB p) * (2 * (2 * a ^ 2 * p.2) + a ^ 2 * (-(2 * p.2)))
  have hdFluxU : directional polar fluxU p =
      dwU_u * kdsAxialDu Λ M a p +
      kdsWeightU Λ a p *
        (-(2 * (p.1 ^ 2 + a ^ 2)) / kdsXi Λ a -
          (4 * M * a ^ 2 * p.1 / (kdsXi Λ a) ^ 2) *
            ((dNumU_u * (kdsSigma a p) ^ 2 -
              (p.2 * kdsPolarB p * (2 * kdsSigma a p + a ^ 2 * kdsPolarB p)) *
                (2 * kdsSigma a p * (2 * a ^ 2 * p.2))) /
              (kdsSigma a p) ^ 4)) := by
    apply directional_polar_eq hfluxU_diff
    have hwU : HasDerivAt (fun u : ℝ => kdsWeightU Λ a (p.1, u)) dwU_u p.2 := by
      unfold kdsWeightU dwU_u
      exact ((hasDerivAt_polarB_u p).mul (hasDerivAt_deltaU_u Λ a p)).div_const ((kdsXi Λ a) ^ 2)
    have hd1 : HasDerivAt (fun u : ℝ => -(2 * u * (p.1 ^ 2 + a ^ 2)) / kdsXi Λ a)
        (-(2 * (p.1 ^ 2 + a ^ 2)) / kdsXi Λ a) p.2 := by
      have he : (fun u : ℝ => -(2 * u * (p.1 ^ 2 + a ^ 2)) / kdsXi Λ a) =
          (fun u : ℝ => (-(2 * (p.1 ^ 2 + a ^ 2)) / kdsXi Λ a) * u) := by
        funext u; ring
      rw [he]
      exact hasDerivAt_const_mul_id (-(2 * (p.1 ^ 2 + a ^ 2)) / kdsXi Λ a) p.2
    have hub : HasDerivAt (fun u : ℝ => u * kdsPolarB (p.1, u))
        ((-(2 * p.2)) * p.2 + kdsPolarB p) p.2 := by
      convert (hasDerivAt_id' p.2).mul (hasDerivAt_polarB_u p) using 1
      unfold kdsPolarB; ring
    have h2sig : HasDerivAt (fun u : ℝ => 2 * kdsSigma a (p.1, u) + a ^ 2 * kdsPolarB (p.1, u))
        (2 * (2 * a ^ 2 * p.2) + a ^ 2 * (-(2 * p.2))) p.2 :=
      ((hasDerivAt_sigma_u a p).const_mul 2).add ((hasDerivAt_polarB_u p).const_mul (a ^ 2))
    have hnum_u : HasDerivAt
        (fun u : ℝ => u * kdsPolarB (p.1, u) * (2 * kdsSigma a (p.1, u) + a ^ 2 * kdsPolarB (p.1, u)))
        dNumU_u p.2 := hub.mul h2sig
    have hden_u : HasDerivAt (fun u : ℝ => (kdsSigma a (p.1, u)) ^ 2)
        (2 * kdsSigma a p * (2 * a ^ 2 * p.2)) p.2 := by
      convert (hasDerivAt_sigma_u a p).pow 2 using 1
      simp [pow_one]
    have hq_u := hnum_u.div hden_u (pow_ne_zero 2 hSig_ne)
    have hd2 : HasDerivAt
        (fun u : ℝ => 4 * M * a ^ 2 * p.1 * u * kdsPolarB (p.1, u) *
          (2 * kdsSigma a (p.1, u) + a ^ 2 * kdsPolarB (p.1, u)) /
          ((kdsXi Λ a) ^ 2 * (kdsSigma a (p.1, u)) ^ 2))
        ((4 * M * a ^ 2 * p.1 / (kdsXi Λ a) ^ 2) *
          ((dNumU_u * (kdsSigma a p) ^ 2 -
            (p.2 * kdsPolarB p * (2 * kdsSigma a p + a ^ 2 * kdsPolarB p)) *
              (2 * kdsSigma a p * (2 * a ^ 2 * p.2))) /
            (kdsSigma a p) ^ 4)) p.2 := by
      have he : (fun u : ℝ => 4 * M * a ^ 2 * p.1 * u * kdsPolarB (p.1, u) *
          (2 * kdsSigma a (p.1, u) + a ^ 2 * kdsPolarB (p.1, u)) /
          ((kdsXi Λ a) ^ 2 * (kdsSigma a (p.1, u)) ^ 2)) =
          (fun u : ℝ => (4 * M * a ^ 2 * p.1 / (kdsXi Λ a) ^ 2) *
            ((u * kdsPolarB (p.1, u) * (2 * kdsSigma a (p.1, u) + a ^ 2 * kdsPolarB (p.1, u))) /
              (kdsSigma a (p.1, u)) ^ 2)) := by
        funext u; ring
      rw [he]
      convert hq_u.const_mul (4 * M * a ^ 2 * p.1 / (kdsXi Λ a) ^ 2) using 1
      unfold kdsSigma kdsPolarB; ring
    exact hwU.mul (hd1.sub hd2)
  have hY_diff : DifferentiableAt ℝ (kdsTwist Λ M a) p :=
    ((kdsTwist_contDiffOn (n := 1) hΛ).contDiffAt hnhds).differentiableAt (by simp)
  have hdY_r : directional radial (kdsTwist Λ M a) p =
      ((2 * M * a * (p.2 ^ 3 - 3 * p.2) * (2 * p.1)) * ((kdsXi Λ a) ^ 2 * kdsSigma a p) -
        (2 * M * a * (p.2 ^ 3 - 3 * p.2) * kdsSigma a p -
          2 * M * a ^ 3 * p.2 * (kdsPolarB p) ^ 2) * ((kdsXi Λ a) ^ 2 * (2 * p.1))) /
      ((kdsXi Λ a) ^ 2 * kdsSigma a p) ^ 2 := by
    apply directional_radial_eq hY_diff
    unfold kdsTwist
    have hN1 := (hasDerivAt_sigma_r a p).const_mul (2 * M * a * (p.2 ^ 3 - 3 * p.2))
    have hN : HasDerivAt
        (fun r : ℝ => 2 * M * a * (p.2 ^ 3 - 3 * p.2) * kdsSigma a (r, p.2) -
          2 * M * a ^ 3 * p.2 * (kdsPolarB (r, p.2)) ^ 2)
        (2 * M * a * (p.2 ^ 3 - 3 * p.2) * (2 * p.1)) p.1 := by
      have he : (fun r : ℝ => 2 * M * a * (p.2 ^ 3 - 3 * p.2) * kdsSigma a (r, p.2) -
          2 * M * a ^ 3 * p.2 * (kdsPolarB (r, p.2)) ^ 2) =
          (fun r : ℝ => 2 * M * a * (p.2 ^ 3 - 3 * p.2) * kdsSigma a (r, p.2) -
            2 * M * a ^ 3 * p.2 * (kdsPolarB p) ^ 2) := by
        funext r; unfold kdsPolarB; rfl
      rw [he]
      exact hN1.sub_const _
    have hD := (hasDerivAt_sigma_r a p).const_mul ((kdsXi Λ a) ^ 2)
    exact hN.div hD hDen_ne
  have hdY_u : directional polar (kdsTwist Λ M a) p =
      (((2 * M * a * (3 * p.2 ^ 2 - 3)) * kdsSigma a p +
          (2 * M * a * (p.2 ^ 3 - 3 * p.2)) * (2 * a ^ 2 * p.2) -
          ((2 * M * a ^ 3) * (kdsPolarB p) ^ 2 +
            (2 * M * a ^ 3 * p.2) * (2 * kdsPolarB p * (-(2 * p.2))))) *
        ((kdsXi Λ a) ^ 2 * kdsSigma a p) -
        (2 * M * a * (p.2 ^ 3 - 3 * p.2) * kdsSigma a p -
          2 * M * a ^ 3 * p.2 * (kdsPolarB p) ^ 2) * ((kdsXi Λ a) ^ 2 * (2 * a ^ 2 * p.2))) /
      ((kdsXi Λ a) ^ 2 * kdsSigma a p) ^ 2 := by
    apply directional_polar_eq hY_diff
    unfold kdsTwist
    have hu3 : HasDerivAt (fun u : ℝ => 2 * M * a * (u ^ 3 - 3 * u))
        (2 * M * a * (3 * p.2 ^ 2 - 3)) p.2 := by
      have h3u : HasDerivAt (fun u : ℝ => 3 * u) 3 p.2 := hasDerivAt_const_mul_id 3 p.2
      exact ((hasDerivAt_cube_id p.2).sub h3u).const_mul (2 * M * a)
    have hN1 := hu3.mul (hasDerivAt_sigma_u a p)
    have hb2 : HasDerivAt (fun u : ℝ => (kdsPolarB (p.1, u)) ^ 2)
        (2 * kdsPolarB p * (-(2 * p.2))) p.2 := by
      convert (hasDerivAt_polarB_u p).pow 2 using 1
      simp [pow_one]
    have hu_lin : HasDerivAt (fun u : ℝ => 2 * M * a ^ 3 * u) (2 * M * a ^ 3) p.2 :=
      hasDerivAt_const_mul_id (2 * M * a ^ 3) p.2
    have hN2 := hu_lin.mul hb2
    have hD := (hasDerivAt_sigma_u a p).const_mul ((kdsXi Λ a) ^ 2)
    exact (hN1.sub hN2).div hD hDen_ne
  unfold einsteinNormResidual normResidual weightedLaplacian weightedDivergence
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  change kdsAxialNorm Λ M a p *
      (directional radial (fun q => kdsWeightR Λ M a q * directional radial (kdsAxialNorm Λ M a) q) p +
        directional polar (fun q => kdsWeightU Λ a q * directional polar (kdsAxialNorm Λ M a) q) p) -
    (kdsWeightR Λ M a p * (directional radial (kdsAxialNorm Λ M a) p) ^ 2 +
      kdsWeightU Λ a p * (directional polar (kdsAxialNorm Λ M a) p) ^ 2) +
    (kdsWeightR Λ M a p * (directional radial (kdsTwist Λ M a) p) ^ 2 +
      kdsWeightU Λ a p * (directional polar (kdsTwist Λ M a) p) ^ 2) -
    (kdsAxialNorm Λ M a p) ^ 2 * deSitterSource Λ (kdsOrbitFactor Λ a) p = 0
  rw [directional_congr radial hEvR, directional_congr polar hEvU,
    hdFluxR, hdFluxU,
    directional_radial_kdsAxialNorm hΛ hp, directional_polar_kdsAxialNorm hΛ hp,
    hdY_r, hdY_u, kdsAxialNorm_partial_fraction hXi_ne hSig_ne]
  unfold deSitterSource kdsOrbitFactor kdsWeightR kdsWeightU kdsAxialDr kdsAxialDu
  dsimp only [dDr_r, dwU_u, dNumU_u]
  field_simp [hXi_ne, hSig_ne]
  unfold kdsXi kdsSigma kdsDeltaR kdsDeltaU kdsPolarB
  ring

/-- The explicit Boyer–Lindquist Kerr–de Sitter solution family satisfies the
full `SL(2, ℝ)/SO(2)` cosmological Ernst–de Sitter matrix-current source law
`div(w J) = sourceMatrix (-2 Λ Ω) Y` on `kdsExteriorDomain Λ M a`. -/
theorem kds_current_divergence_eq_source {Λ M a : ℝ} (hΛ : 0 ≤ Λ) (hM : 0 ≤ M)
    {p : OrbitPlane} (hp : p ∈ kdsExteriorDomain Λ M a) :
    weightedDivergence directions (deSitterWeights (kdsWeightR Λ M a) (kdsWeightU Λ a))
      (current directions (kdsAxialNorm Λ M a) (kdsTwist Λ M a)) p =
      sourceMatrix (deSitterSource Λ (kdsOrbitFactor Λ a) p) (kdsTwist Λ M a p) := by
  have hw (i : Fin 2) : DifferentiableOn ℝ
      (deSitterWeights (kdsWeightR Λ M a) (kdsWeightU Λ a) i) (kdsExteriorDomain Λ M a) := by
    fin_cases i
    · exact (kdsWeightR_contDiffOn (n := 2) Λ M a _).differentiableOn (by norm_num)
    · exact (kdsWeightU_contDiffOn (n := 2) Λ a _).differentiableOn (by norm_num)
  exact (current_divergence_eq_source_iff directions
    (deSitterWeights (kdsWeightR Λ M a) (kdsWeightU Λ a))
    (kdsExteriorDomain_isOpen Λ M a)
    (deSitterSource Λ (kdsOrbitFactor Λ a))
    (kdsAxialNorm Λ M a) (kdsTwist Λ M a)
    (kdsAxialNorm_contDiffOn hΛ) (kdsTwist_contDiffOn hΛ)
    (fun q hq => kdsAxialNorm_pos hΛ hM hq.1 hq.2.1) hw hp).mpr
    ⟨kds_einsteinNormResidual_eq_zero hΛ hp, kds_twistResidual_eq_zero hΛ hM hp⟩

end
end TruthMines.Core.Geometry.Lorentzian.Ernst.KerrDeSitter
