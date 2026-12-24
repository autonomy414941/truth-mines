module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.WeylBoundaryUnique
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Kerr and Schwarzschild uniqueness instantiation

Constructs the classical Kerr family `(m > 0, |a| ≤ m)` in prolate
meridional coordinates `(r, y)` with rod half-length `kerrRod m a = √(m² - a²) ≥ 0`:

- Non-degenerate Kerr (`|a| < m`, `kerrRod > 0`),
- Schwarzschild (`a = 0`, `kerrRod = m`),
- Extremal Kerr (`|a| = m`, `kerrRod = 0`).

Proves:
1. Smoothness, positivity of the axial factor `P_K` up to the rod,
   uniform asymptotic normalization `P_K / r² → 1`, constant twist endpoint
   values `Y_K(r, ±1) = ∓4 m a`, and a uniform angular derivative bound on `Y_K`.
2. The exact Weyl frame-dragging dual relation (`IsWeylTwistOn`), vanishing
   scalar Ernst residuals (`normResidual = 0`, `twistResidual = 0`), and
   matrix-current conservation across `domain (kerrRod m a)`.
3. Boundary-data verification via `Prolate.MatchedRodData.of_regular_axis`.
4. Unconditional uniqueness corollaries: any native smooth 4D Ricci-flat
   circular Weyl chart sharing the Kerr rod and asymptotic data has axial norm
   `X` and twist potential `Y` identically equal to Kerr across the full
   exterior `domain (kerrRod m a)`.
5. Construction of the smooth 4D Lorentzian Weyl–Papapetrou metric on the
   exterior open set `WeylExterior rod` (valid even inside ergoregions where
   `g_{tt} ≥ 0`), instantiated for Kerr.

Scope: this does not claim global spacetime circularity, construction of a
global Killing action, or derivation of rod-endpoint estimates from global
spacetime regularity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle
open scoped Manifold ContDiff Matrix BigOperators Topology Matrix.Norms.Frobenius
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Geometry.Lorentzian.Ernst.WeylNative

namespace TruthMines.Core.Geometry.Lorentzian.Ernst.Kerr

noncomputable section

local notation "I₀" => 𝓘(ℝ, SpacetimeModel)

/-! ### Classical Kerr family in prolate coordinates `(r, y)` -/

/-- Rod half-length `c = √(m² - a²) ≥ 0` of Kerr with mass `m` and spin `a`. -/
def kerrRod (m a : ℝ) : ℝ := Real.sqrt (m ^ 2 - a ^ 2)

/-- Boyer–Lindquist radial coordinate `R = r + m`. -/
def kerrRadius (m : ℝ) (p : OrbitPoint) : ℝ := p.1 + m

/-- Boyer–Lindquist `Σ = R² + a² y²`. -/
def kerrSigma (m a : ℝ) (p : OrbitPoint) : ℝ := (kerrRadius m p) ^ 2 + a ^ 2 * p.2 ^ 2

/-- Boyer–Lindquist `Δ = r² - c² = R² - 2 m R + a²`. -/
def kerrDelta (m a : ℝ) (p : OrbitPoint) : ℝ := radialWeight (kerrRod m a) p

/-- Kerr auxiliary function `A = (R² + a²)² - a² Δ (1 - y²)`. -/
def kerrA (m a : ℝ) (p : OrbitPoint) : ℝ :=
  ((kerrRadius m p) ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta m a p * polarWeight p

/-- Kerr scaled axial factor `P_K = A / Sig = X_K / (1 - y²)`. -/
def kerrAxisFactor (m a : ℝ) (p : OrbitPoint) : ℝ := kerrA m a p / kerrSigma m a p

/-- Kerr axial Killing norm `X_K = g_{φφ} = (1 - y²) A / Sig`. -/
def kerrAxialNorm (m a : ℝ) (p : OrbitPoint) : ℝ := polarWeight p * kerrAxisFactor m a p

/-- Kerr frame-dragging potential `w_K = -g_{tφ} / g_{φφ} = 2 m a R / A`. -/
def kerrDragging (m a : ℝ) (p : OrbitPoint) : ℝ := 2 * m * a * kerrRadius m p / kerrA m a p

/-- Kerr axial twist potential `Y_K = 2 m a (y³ - 3 y) - 2 m a³ y (1 - y²)² / Sig`. -/
def kerrTwist (m a : ℝ) (p : OrbitPoint) : ℝ :=
  2 * m * a * (p.2 ^ 3 - 3 * p.2) - 2 * m * a ^ 3 * p.2 * (polarWeight p) ^ 2 / kerrSigma m a p

/-- Kerr conformal orbit-plane factor `Ω_K = Σ`. -/
def kerrOrbitFactor (m a : ℝ) (p : OrbitPoint) : ℝ := kerrSigma m a p

theorem kerrRod_nonneg (m a : ℝ) : 0 ≤ kerrRod m a := Real.sqrt_nonneg _

theorem kerrRod_sq {m a : ℝ} (ha : |a| ≤ m) : (kerrRod m a) ^ 2 = m ^ 2 - a ^ 2 := by
  apply Real.sq_sqrt
  have h1 : a ^ 2 ≤ m ^ 2 := by
    rw [← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg a) ha 2
  linarith

theorem kerrRod_schwarzschild {m : ℝ} (hm : 0 ≤ m) : kerrRod m 0 = m := by
  simp [kerrRod, Real.sqrt_sq hm]

theorem kerrRod_extremal {m a : ℝ} (ha : |a| = m) : kerrRod m a = 0 := by
  have h : a ^ 2 = m ^ 2 := by rw [← sq_abs a, ha]
  simp [kerrRod, h]

theorem kerrDelta_eq {m a : ℝ} (ha : |a| ≤ m) (p : OrbitPoint) :
    kerrDelta m a p = (kerrRadius m p) ^ 2 - 2 * m * kerrRadius m p + a ^ 2 := by
  unfold kerrDelta radialWeight kerrRadius
  rw [kerrRod_sq ha]
  ring

theorem kerrA_eq_sigma {m a : ℝ} (ha : |a| ≤ m) (p : OrbitPoint) :
    kerrA m a p =
      kerrSigma m a p * ((kerrRadius m p) ^ 2 + a ^ 2) +
        2 * m * a ^ 2 * kerrRadius m p * polarWeight p := by
  unfold kerrA kerrSigma polarWeight
  rw [kerrDelta_eq ha p]
  ring

theorem kerrSigma_ge_m_sq {m a : ℝ} (hm : 0 < m) {p : OrbitPoint}
    (hp : p ∈ closedDomain (kerrRod m a)) : m ^ 2 ≤ kerrSigma m a p := by
  have hr : 0 ≤ p.1 := (kerrRod_nonneg m a).trans hp.1
  have hR : m ≤ kerrRadius m p := by unfold kerrRadius; linarith
  unfold kerrSigma
  nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg p.2)]

theorem kerrSigma_pos {m a : ℝ} (hm : 0 < m) {p : OrbitPoint}
    (hp : p ∈ closedDomain (kerrRod m a)) : 0 < kerrSigma m a p :=
  lt_of_lt_of_le (sq_pos_of_pos hm) (kerrSigma_ge_m_sq hm hp)

theorem kerrAxisFactor_eq {m a : ℝ} (hm : 0 < m) (ha : |a| ≤ m) {p : OrbitPoint}
    (hp : p ∈ closedDomain (kerrRod m a)) :
    kerrAxisFactor m a p =
      (kerrRadius m p) ^ 2 + a ^ 2 +
        2 * m * a ^ 2 * kerrRadius m p * polarWeight p / kerrSigma m a p := by
  have hSig := (kerrSigma_pos hm hp).ne'
  unfold kerrAxisFactor
  rw [kerrA_eq_sigma ha p]
  field_simp [hSig]

theorem kerrAxisFactor_pos {m a : ℝ} (hm : 0 < m) (ha : |a| ≤ m) {p : OrbitPoint}
    (hp : p ∈ closedDomain (kerrRod m a)) : 0 < kerrAxisFactor m a p := by
  rw [kerrAxisFactor_eq hm ha hp]
  have hr : 0 ≤ p.1 := (kerrRod_nonneg m a).trans hp.1
  have hR : 0 < kerrRadius m p := by unfold kerrRadius; linarith
  have hb : 0 ≤ polarWeight p := by
    unfold polarWeight
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.2.2) (by linarith [hp.2.1] : 0 ≤ 1 + p.2)]
  have hSig : 0 < kerrSigma m a p := kerrSigma_pos hm hp
  have hterm : 0 ≤ 2 * m * a ^ 2 * kerrRadius m p * polarWeight p / kerrSigma m a p := by positivity
  nlinarith [sq_pos_of_pos hR, sq_nonneg a]

theorem kerrA_pos {m a : ℝ} (hm : 0 < m) (ha : |a| ≤ m) {p : OrbitPoint}
    (hp : p ∈ closedDomain (kerrRod m a)) : 0 < kerrA m a p := by
  have h := kerrAxisFactor_pos hm ha hp
  unfold kerrAxisFactor at h
  exact (div_pos_iff_of_pos_right (kerrSigma_pos hm hp)).mp h

theorem domain_subset_closedDomain (rod : ℝ) : domain rod ⊆ closedDomain rod :=
  fun _ hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

theorem kerrAxialNorm_pos {m a : ℝ} (hm : 0 < m) (ha : |a| ≤ m) {p : OrbitPoint}
    (hp : p ∈ domain (kerrRod m a)) : 0 < kerrAxialNorm m a p :=
  mul_pos (polarWeight_pos hp) (kerrAxisFactor_pos hm ha (domain_subset_closedDomain _ hp))

theorem kerrTwist_endpoints (m a r : ℝ) :
    kerrTwist m a (r, -1) = 4 * m * a ∧ kerrTwist m a (r, 1) = -(4 * m * a) := by
  constructor <;> norm_num [kerrTwist, polarWeight] <;> ring

/-! ### Smoothness and exact derivative identities for Kerr -/

theorem kerrAxisFactor_continuousOn {m a : ℝ} (hm : 0 < m) :
    ContinuousOn (kerrAxisFactor m a) (closedDomain (kerrRod m a)) := by
  have hA : Continuous (kerrA m a) := by
    unfold kerrA kerrRadius kerrDelta radialWeight polarWeight; fun_prop
  have hSig : Continuous (kerrSigma m a) := by
    unfold kerrSigma kerrRadius; fun_prop
  exact hA.continuousOn.div hSig.continuousOn (fun p hp => (kerrSigma_pos hm hp).ne')

theorem kerrAxialNorm_contDiffOn {m a : ℝ} (hm : 0 < m) {n : ℕ∞ω} :
    ContDiffOn ℝ n (kerrAxialNorm m a) (domain (kerrRod m a)) := by
  intro p hp
  have hSig := (kerrSigma_pos hm (domain_subset_closedDomain _ hp)).ne'
  have hb : ContDiffAt ℝ n polarWeight p := by unfold polarWeight; fun_prop
  have hA : ContDiffAt ℝ n (kerrA m a) p := by
    unfold kerrA kerrRadius kerrDelta radialWeight polarWeight; fun_prop
  have hS : ContDiffAt ℝ n (kerrSigma m a) p := by unfold kerrSigma kerrRadius; fun_prop
  exact (hb.mul (hA.div hS hSig)).contDiffWithinAt

theorem kerrDragging_contDiffOn {m a : ℝ} (hm : 0 < m) (ha : |a| ≤ m) {n : ℕ∞ω} :
    ContDiffOn ℝ n (kerrDragging m a) (domain (kerrRod m a)) := by
  intro p hp
  have hApos := (kerrA_pos hm ha (domain_subset_closedDomain _ hp)).ne'
  have hN : ContDiffAt ℝ n (fun q => 2 * m * a * kerrRadius m q) p := by
    unfold kerrRadius; fun_prop
  have hA : ContDiffAt ℝ n (kerrA m a) p := by
    unfold kerrA kerrRadius kerrDelta radialWeight polarWeight; fun_prop
  exact (hN.div hA hApos).contDiffWithinAt

theorem kerrTwist_contDiffOn {m a : ℝ} (hm : 0 < m) {n : ℕ∞ω} :
    ContDiffOn ℝ n (kerrTwist m a) (domain (kerrRod m a)) := by
  intro p hp
  have hSig := (kerrSigma_pos hm (domain_subset_closedDomain _ hp)).ne'
  have h1 : ContDiffAt ℝ n (fun q : OrbitPoint => 2 * m * a * (q.2 ^ 3 - 3 * q.2)) p := by
    fun_prop
  have h2 : ContDiffAt ℝ n (fun q : OrbitPoint => 2 * m * a ^ 3 * q.2 * (polarWeight q) ^ 2) p := by
    unfold polarWeight; fun_prop
  have hS : ContDiffAt ℝ n (kerrSigma m a) p := by unfold kerrSigma kerrRadius; fun_prop
  exact (h1.sub (h2.div hS hSig)).contDiffWithinAt

private theorem diffAt_div' {f g : OrbitPoint → ℝ} {p : OrbitPoint}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hne : g p ≠ 0) :
    DifferentiableAt ℝ (fun y => f y / g y) p := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul ((hasDerivAt_inv hne).comp_hasFDerivAt p hg.hasFDerivAt).differentiableAt

private theorem directional_div' (v : OrbitPoint) {f g : OrbitPoint → ℝ} {p : OrbitPoint}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hne : g p ≠ 0) :
    directional v (fun y => f y / g y) p =
      (directional v f p * g p - f p * directional v g p) / (g p) ^ 2 := by
  have hi : HasFDerivAt (fun y => (g y)⁻¹) ((-((g p) ^ 2)⁻¹) • fderiv ℝ g p) p :=
    (hasDerivAt_inv hne).comp_hasFDerivAt p hg.hasFDerivAt
  have hei : directional v (fun y => (g y)⁻¹) p = (-((g p) ^ 2)⁻¹) * directional v g p := by
    unfold directional; rw [hi.fderiv]; rfl
  simp_rw [div_eq_mul_inv]
  rw [directional_mul_real v hf hi.differentiableAt, hei]
  field_simp [hne]; ring

private theorem directional_neg' (v : OrbitPoint) (f : OrbitPoint → ℝ) (p : OrbitPoint) :
    directional v (fun y => -f y) p = -directional v f p := by
  unfold directional; rw [fderiv_fun_neg]; rfl

private theorem directional_const_mul' (v : OrbitPoint) (k : ℝ) {f : OrbitPoint → ℝ} {p : OrbitPoint}
    (hf : DifferentiableAt ℝ f p) :
    directional v (fun y => k * f y) p = k * directional v f p := by
  rw [directional_mul_real v (differentiableAt_const k) hf, directional_const, zero_mul, zero_add]

private theorem directional_pow3 (v : OrbitPoint) {f : OrbitPoint → ℝ} {p : OrbitPoint}
    (hf : DifferentiableAt ℝ f p) :
    directional v (fun y => (f y) ^ 3) p = 3 * (f p) ^ 2 * directional v f p := by
  have h : (fun y => (f y) ^ 3) = fun y => f y * (f y) ^ 2 := by funext y; ring
  rw [h, directional_mul_real v hf (hf.fun_pow 2), directional_sq_real v hf]; ring

private theorem d_kerrRadius (m : ℝ) (v p : OrbitPoint) :
    directional v (kerrRadius m) p = v.1 := by
  unfold kerrRadius
  rw [directional_add_real v differentiableAt_fst (differentiableAt_const m), d_fst,
    directional_const, add_zero]

private theorem d_kerrSigma (m a : ℝ) (v p : OrbitPoint) :
    directional v (kerrSigma m a) p =
      2 * kerrRadius m p * v.1 + 2 * a ^ 2 * p.2 * v.2 := by
  have hR : DifferentiableAt ℝ (kerrRadius m) p := by unfold kerrRadius; fun_prop
  unfold kerrSigma
  rw [directional_add_real v (hR.fun_pow 2) ((differentiableAt_const (a ^ 2)).fun_mul (differentiableAt_snd.fun_pow 2)),
    directional_sq_real v hR, d_kerrRadius, directional_const_mul' v (a ^ 2) (differentiableAt_snd.fun_pow 2),
    directional_sq_real v differentiableAt_snd, d_snd]
  ring

private theorem d_kerrA (m a : ℝ) (v p : OrbitPoint) :
    directional v (kerrA m a) p =
      4 * kerrRadius m p * ((kerrRadius m p) ^ 2 + a ^ 2) * v.1 -
        a ^ 2 * (2 * p.1 * v.1 * polarWeight p + kerrDelta m a p * (-2 * p.2 * v.2)) := by
  have hR : DifferentiableAt ℝ (kerrRadius m) p := by unfold kerrRadius; fun_prop
  have hS : DifferentiableAt ℝ (fun y => (kerrRadius m y) ^ 2 + a ^ 2) p :=
    (hR.fun_pow 2).fun_add (differentiableAt_const _)
  have hD : DifferentiableAt ℝ (kerrDelta m a) p := by unfold kerrDelta radialWeight; fun_prop
  have hb : DifferentiableAt ℝ polarWeight p := by unfold polarWeight; fun_prop
  unfold kerrA
  rw [show (fun p => ((kerrRadius m p) ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta m a p * polarWeight p) =
        fun p => ((kerrRadius m p) ^ 2 + a ^ 2) ^ 2 - a ^ 2 * (kerrDelta m a p * polarWeight p) by
        funext q; ring,
    directional_sub_real v (hS.fun_pow 2) ((differentiableAt_const (a ^ 2)).fun_mul (hD.fun_mul hb)),
    directional_sq_real v hS,
    directional_add_real v (hR.fun_pow 2) (differentiableAt_const _),
    directional_sq_real v hR, d_kerrRadius, directional_const, add_zero,
    directional_const_mul' v (a ^ 2) (hD.fun_mul hb),
    directional_mul_real v hD hb,
    show kerrDelta m a = radialWeight (kerrRod m a) from rfl,
    directional_radialWeight, directional_polarWeight]
  ring

private theorem d_kerrDragging {m a : ℝ} (hm : 0 < m) (ha : |a| ≤ m) (v : OrbitPoint)
    {p : OrbitPoint} (hp : p ∈ closedDomain (kerrRod m a)) :
    directional v (kerrDragging m a) p =
      (2 * m * a * v.1 * kerrA m a p - 2 * m * a * kerrRadius m p * directional v (kerrA m a) p) /
        (kerrA m a p) ^ 2 := by
  have hR : DifferentiableAt ℝ (kerrRadius m) p := by unfold kerrRadius; fun_prop
  have hA : DifferentiableAt ℝ (kerrA m a) p := by
    unfold kerrA kerrRadius kerrDelta radialWeight polarWeight; fun_prop
  unfold kerrDragging
  rw [directional_div' v ((differentiableAt_const (2 * m * a)).fun_mul hR) hA (kerrA_pos hm ha hp).ne',
    directional_const_mul' v (2 * m * a) hR, d_kerrRadius]

private theorem d_kerrTwist_radial {m a : ℝ} (hm : 0 < m) {p : OrbitPoint}
    (hp : p ∈ closedDomain (kerrRod m a)) :
    directional radial (kerrTwist m a) p =
      4 * m * a ^ 3 * kerrRadius m p * p.2 * (polarWeight p) ^ 2 / (kerrSigma m a p) ^ 2 := by
  have hSig := (kerrSigma_pos hm hp).ne'
  have h1 : DifferentiableAt ℝ (fun q : OrbitPoint => 2 * m * a * (q.2 ^ 3 - 3 * q.2)) p := by
    fun_prop
  have hN : DifferentiableAt ℝ (fun q : OrbitPoint => 2 * m * a ^ 3 * q.2 * (polarWeight q) ^ 2) p := by
    unfold polarWeight; fun_prop
  have hS : DifferentiableAt ℝ (kerrSigma m a) p := by unfold kerrSigma kerrRadius; fun_prop
  have hb : DifferentiableAt ℝ polarWeight p := by unfold polarWeight; fun_prop
  unfold kerrTwist
  rw [directional_sub_real radial h1 (diffAt_div' hN hS hSig),
    directional_const_mul' radial (2 * m * a) ((differentiableAt_snd.fun_pow 3).fun_sub ((differentiableAt_const 3).fun_mul differentiableAt_snd)),
    directional_sub_real radial (differentiableAt_snd.fun_pow 3) ((differentiableAt_const 3).fun_mul differentiableAt_snd),
    directional_pow3 radial differentiableAt_snd,
    directional_const_mul' radial 3 differentiableAt_snd, d_snd,
    directional_div' radial hN hS hSig,
    directional_mul_real radial ((differentiableAt_const (2 * m * a ^ 3)).fun_mul differentiableAt_snd) (hb.fun_pow 2),
    directional_const_mul' radial (2 * m * a ^ 3) differentiableAt_snd, d_snd,
    directional_sq_real radial hb, directional_polarWeight, d_kerrSigma]
  simp only [radial]
  field_simp [hSig]
  ring

private theorem d_kerrTwist_polar {m a : ℝ} (hm : 0 < m) {p : OrbitPoint}
    (hp : p ∈ closedDomain (kerrRod m a)) :
    directional polar (kerrTwist m a) p =
      -6 * m * a * polarWeight p -
        2 * m * a ^ 3 * polarWeight p *
          ((1 - 5 * p.2 ^ 2) * kerrSigma m a p - 2 * a ^ 2 * p.2 ^ 2 * polarWeight p) /
          (kerrSigma m a p) ^ 2 := by
  have hSig := (kerrSigma_pos hm hp).ne'
  have h1 : DifferentiableAt ℝ (fun q : OrbitPoint => 2 * m * a * (q.2 ^ 3 - 3 * q.2)) p := by
    fun_prop
  have hN : DifferentiableAt ℝ (fun q : OrbitPoint => 2 * m * a ^ 3 * q.2 * (polarWeight q) ^ 2) p := by
    unfold polarWeight; fun_prop
  have hS : DifferentiableAt ℝ (kerrSigma m a) p := by unfold kerrSigma kerrRadius; fun_prop
  have hb : DifferentiableAt ℝ polarWeight p := by unfold polarWeight; fun_prop
  unfold kerrTwist
  rw [directional_sub_real polar h1 (diffAt_div' hN hS hSig),
    directional_const_mul' polar (2 * m * a) ((differentiableAt_snd.fun_pow 3).fun_sub ((differentiableAt_const 3).fun_mul differentiableAt_snd)),
    directional_sub_real polar (differentiableAt_snd.fun_pow 3) ((differentiableAt_const 3).fun_mul differentiableAt_snd),
    directional_pow3 polar differentiableAt_snd,
    directional_const_mul' polar 3 differentiableAt_snd, d_snd,
    directional_div' polar hN hS hSig,
    directional_mul_real polar ((differentiableAt_const (2 * m * a ^ 3)).fun_mul differentiableAt_snd) (hb.fun_pow 2),
    directional_const_mul' polar (2 * m * a ^ 3) differentiableAt_snd, d_snd,
    directional_sq_real polar hb, directional_polarWeight, d_kerrSigma]
  simp only [polar, polarWeight]
  field_simp [hSig]
  ring

/-- Kerr satisfies the genuine Weyl frame-dragging dual differential relation
everywhere on `domain (kerrRod m a)` (for all `m > 0`, `|a| ≤ m`). -/
theorem kerr_isWeylTwist {m a : ℝ} (hm : 0 < m) (ha : |a| ≤ m) :
    IsWeylTwistOn (kerrRod m a) (kerrAxialNorm m a) (kerrDragging m a) (kerrTwist m a)
      (domain (kerrRod m a)) := by
  intro p hp
  have hcl := domain_subset_closedDomain _ hp
  have hSig := (kerrSigma_pos hm hcl).ne'
  have hA := (kerrA_pos hm ha hcl).ne'
  have hΔ := (radialWeight_pos (kerrRod_nonneg m a) hp).ne'
  have hb := (polarWeight_pos hp).ne'
  constructor
  · rw [d_kerrTwist_radial hm hcl, d_kerrDragging hm ha polar hcl, d_kerrA]
    simp only [kerrAxialNorm, kerrAxisFactor, polar, kerrDelta]
    field_simp [hSig, hA, hΔ]
    ring
  · rw [d_kerrTwist_polar hm hcl, d_kerrDragging hm ha radial hcl, d_kerrA]
    simp only [kerrAxialNorm, kerrAxisFactor, radial]
    field_simp [hSig, hA, hb]
    unfold kerrA
    rw [kerrDelta_eq ha p]
    unfold kerrSigma polarWeight kerrRadius
    ring

/-- Vanishing of the conservative scalar Ernst twist residual for Kerr. -/
theorem kerr_twistResidual_zero {m a : ℝ} (hm : 0 < m) (ha : |a| ≤ m)
    {p : OrbitPoint} (hp : p ∈ domain (kerrRod m a)) :
    twistResidual directions (weights (kerrRod m a)) (kerrAxialNorm m a) (kerrTwist m a) p = 0 :=
  twistResidual_eq_zero_of_isWeylTwist (kerrRod_nonneg m a) (isOpen_domain _) Subset.rfl
    (kerrDragging_contDiffOn hm ha) (fun _ hq => kerrAxialNorm_pos hm ha hq)
    (kerr_isWeylTwist hm ha) hp

private theorem kerr_norm_eq_decomp {m a : ℝ} (hm : 0 < m) (ha : |a| ≤ m) :
    EqOn (kerrAxialNorm m a)
      (fun q => polarWeight q * ((kerrRadius m q) ^ 2 + a ^ 2) +
        2 * m * a ^ 2 * (polarWeight q) ^ 2 * (kerrRadius m q / kerrSigma m a q))
      (domain (kerrRod m a)) := by
  intro q hq
  unfold kerrAxialNorm
  rw [kerrAxisFactor_eq hm ha (domain_subset_closedDomain _ hq)]
  ring

private theorem d_radial_kerrNorm_eq {m a : ℝ} (hm : 0 < m) (ha : |a| ≤ m)
    {p : OrbitPoint} (hp : p ∈ domain (kerrRod m a)) :
    directional radial (kerrAxialNorm m a) p =
      2 * polarWeight p * kerrRadius m p +
        2 * m * a ^ 2 * (polarWeight p) ^ 2 *
          (a ^ 2 * p.2 ^ 2 - (kerrRadius m p) ^ 2) / (kerrSigma m a p) ^ 2 := by
  have hSig := (kerrSigma_pos hm (domain_subset_closedDomain _ hp)).ne'
  have hev : kerrAxialNorm m a =ᶠ[𝓝 p]
      fun q => polarWeight q * ((kerrRadius m q) ^ 2 + a ^ 2) +
        2 * m * a ^ 2 * (polarWeight q) ^ 2 * (kerrRadius m q / kerrSigma m a q) := by
    filter_upwards [(isOpen_domain _).mem_nhds hp] with q hq using kerr_norm_eq_decomp hm ha hq
  have hb : DifferentiableAt ℝ polarWeight p := by unfold polarWeight; fun_prop
  have hR : DifferentiableAt ℝ (kerrRadius m) p := by unfold kerrRadius; fun_prop
  have hS : DifferentiableAt ℝ (kerrSigma m a) p := by unfold kerrSigma kerrRadius; fun_prop
  rw [directional_congr radial hev,
    directional_add_real radial (hb.fun_mul ((hR.fun_pow 2).fun_add (differentiableAt_const _)))
      (((differentiableAt_const _).fun_mul (hb.fun_pow 2)).fun_mul (diffAt_div' hR hS hSig)),
    directional_mul_real radial hb ((hR.fun_pow 2).fun_add (differentiableAt_const _)),
    directional_polarWeight,
    directional_add_real radial (hR.fun_pow 2) (differentiableAt_const _),
    directional_sq_real radial hR, d_kerrRadius, directional_const, add_zero,
    directional_mul_real radial ((differentiableAt_const _).fun_mul (hb.fun_pow 2)) (diffAt_div' hR hS hSig),
    directional_const_mul' radial _ (hb.fun_pow 2), directional_sq_real radial hb, directional_polarWeight,
    directional_div' radial hR hS hSig, d_kerrRadius, d_kerrSigma]
  simp only [radial, kerrSigma]
  field_simp [hSig]
  ring

private theorem d2_radial_kerrNorm_eq {m a : ℝ} (hm : 0 < m) (ha : |a| ≤ m)
    {p : OrbitPoint} (hp : p ∈ domain (kerrRod m a)) :
    directional radial (directional radial (kerrAxialNorm m a)) p =
      2 * polarWeight p +
        4 * m * a ^ 2 * (polarWeight p) ^ 2 * kerrRadius m p *
          ((kerrRadius m p) ^ 2 - 3 * a ^ 2 * p.2 ^ 2) / (kerrSigma m a p) ^ 3 := by
  have hSig := (kerrSigma_pos hm (domain_subset_closedDomain _ hp)).ne'
  have hev : directional radial (kerrAxialNorm m a) =ᶠ[𝓝 p]
      fun q => 2 * polarWeight q * kerrRadius m q +
        2 * m * a ^ 2 * (polarWeight q) ^ 2 *
          (a ^ 2 * q.2 ^ 2 - (kerrRadius m q) ^ 2) / (kerrSigma m a q) ^ 2 := by
    filter_upwards [(isOpen_domain _).mem_nhds hp] with q hq using d_radial_kerrNorm_eq hm ha hq
  have hb : DifferentiableAt ℝ polarWeight p := by unfold polarWeight; fun_prop
  have hR : DifferentiableAt ℝ (kerrRadius m) p := by unfold kerrRadius; fun_prop
  have hS : DifferentiableAt ℝ (kerrSigma m a) p := by unfold kerrSigma kerrRadius; fun_prop
  have hN : DifferentiableAt ℝ (fun q => a ^ 2 * q.2 ^ 2 - (kerrRadius m q) ^ 2) p :=
    ((differentiableAt_const _).fun_mul (differentiableAt_snd.fun_pow 2)).fun_sub (hR.fun_pow 2)
  rw [directional_congr radial hev,
    directional_add_real radial (((differentiableAt_const 2).fun_mul hb).fun_mul hR)
      (diffAt_div' (((differentiableAt_const _).fun_mul (hb.fun_pow 2)).fun_mul hN) (hS.fun_pow 2) (pow_ne_zero 2 hSig)),
    directional_mul_real radial ((differentiableAt_const 2).fun_mul hb) hR,
    directional_const_mul' radial 2 hb, directional_polarWeight, d_kerrRadius,
    directional_div' radial (((differentiableAt_const _).fun_mul (hb.fun_pow 2)).fun_mul hN) (hS.fun_pow 2) (pow_ne_zero 2 hSig),
    directional_mul_real radial ((differentiableAt_const _).fun_mul (hb.fun_pow 2)) hN,
    directional_const_mul' radial _ (hb.fun_pow 2), directional_sq_real radial hb, directional_polarWeight,
    directional_sub_real radial ((differentiableAt_const _).fun_mul (differentiableAt_snd.fun_pow 2)) (hR.fun_pow 2),
    directional_const_mul' radial _ (differentiableAt_snd.fun_pow 2),
    directional_sq_real radial differentiableAt_snd, d_snd,
    directional_sq_real radial hR, d_kerrRadius,
    directional_sq_real radial hS, d_kerrSigma]
  simp only [radial, kerrSigma]
  field_simp [hSig]
  ring

private theorem d_polar_kerrNorm_eq {m a : ℝ} (hm : 0 < m) (ha : |a| ≤ m)
    {p : OrbitPoint} (hp : p ∈ domain (kerrRod m a)) :
    directional polar (kerrAxialNorm m a) p =
      -2 * p.2 * ((kerrRadius m p) ^ 2 + a ^ 2) -
        4 * m * a ^ 2 * kerrRadius m p * p.2 * polarWeight p *
          (2 * kerrSigma m a p + a ^ 2 * polarWeight p) / (kerrSigma m a p) ^ 2 := by
  have hSig := (kerrSigma_pos hm (domain_subset_closedDomain _ hp)).ne'
  have hev : kerrAxialNorm m a =ᶠ[𝓝 p]
      fun q => polarWeight q * ((kerrRadius m q) ^ 2 + a ^ 2) +
        2 * m * a ^ 2 * kerrRadius m q * ((polarWeight q) ^ 2 / kerrSigma m a q) := by
    filter_upwards [(isOpen_domain _).mem_nhds hp] with q hq
    rw [kerr_norm_eq_decomp hm ha hq]; ring
  have hb : DifferentiableAt ℝ polarWeight p := by unfold polarWeight; fun_prop
  have hR : DifferentiableAt ℝ (kerrRadius m) p := by unfold kerrRadius; fun_prop
  have hS : DifferentiableAt ℝ (kerrSigma m a) p := by unfold kerrSigma kerrRadius; fun_prop
  rw [directional_congr polar hev,
    directional_add_real polar (hb.fun_mul ((hR.fun_pow 2).fun_add (differentiableAt_const _)))
      (((differentiableAt_const _).fun_mul hR).fun_mul (diffAt_div' (hb.fun_pow 2) hS hSig)),
    directional_mul_real polar hb ((hR.fun_pow 2).fun_add (differentiableAt_const _)),
    directional_polarWeight,
    directional_add_real polar (hR.fun_pow 2) (differentiableAt_const _),
    directional_sq_real polar hR, d_kerrRadius, directional_const, add_zero,
    directional_mul_real polar ((differentiableAt_const _).fun_mul hR) (diffAt_div' (hb.fun_pow 2) hS hSig),
    directional_const_mul' polar _ hR, d_kerrRadius,
    directional_div' polar (hb.fun_pow 2) hS hSig,
    directional_sq_real polar hb, directional_polarWeight, d_kerrSigma]
  simp only [polar]
  field_simp [hSig]
  ring

private theorem d2_polar_kerrNorm_eq {m a : ℝ} (hm : 0 < m) (ha : |a| ≤ m)
    {p : OrbitPoint} (hp : p ∈ domain (kerrRod m a)) :
    let R := kerrRadius m p
    let Sig := kerrSigma m a p
    let b := polarWeight p
    let dN := (6 * p.2 ^ 2 - 2) * (2 * Sig + a ^ 2 * b) - 4 * a ^ 2 * p.2 ^ 2 * b
    directional polar (directional polar (kerrAxialNorm m a)) p =
      -2 * (R ^ 2 + a ^ 2) +
        2 * m * a ^ 2 * R *
          (dN * Sig + 8 * a ^ 2 * p.2 ^ 2 * b * (2 * Sig + a ^ 2 * b)) / Sig ^ 3 := by
  dsimp only
  have hSig := (kerrSigma_pos hm (domain_subset_closedDomain _ hp)).ne'
  have hev : directional polar (kerrAxialNorm m a) =ᶠ[𝓝 p]
      fun q => -2 * q.2 * ((kerrRadius m q) ^ 2 + a ^ 2) -
        4 * m * a ^ 2 * kerrRadius m q *
          (q.2 * polarWeight q * (2 * kerrSigma m a q + a ^ 2 * polarWeight q)) /
            (kerrSigma m a q) ^ 2 := by
    filter_upwards [(isOpen_domain _).mem_nhds hp] with q hq
    rw [d_polar_kerrNorm_eq hm ha hq]; ring
  have hb : DifferentiableAt ℝ polarWeight p := by unfold polarWeight; fun_prop
  have hR : DifferentiableAt ℝ (kerrRadius m) p := by unfold kerrRadius; fun_prop
  have hS : DifferentiableAt ℝ (kerrSigma m a) p := by unfold kerrSigma kerrRadius; fun_prop
  have hM : DifferentiableAt ℝ (fun q => 2 * kerrSigma m a q + a ^ 2 * polarWeight q) p :=
    ((differentiableAt_const 2).fun_mul hS).fun_add ((differentiableAt_const _).fun_mul hb)
  have hP : DifferentiableAt ℝ (fun q => q.2 * polarWeight q * (2 * kerrSigma m a q + a ^ 2 * polarWeight q)) p :=
    (differentiableAt_snd.fun_mul hb).fun_mul hM
  rw [directional_congr polar hev,
    directional_sub_real polar (((differentiableAt_const (-2)).fun_mul differentiableAt_snd).fun_mul
        ((hR.fun_pow 2).fun_add (differentiableAt_const _)))
      (diffAt_div' (((differentiableAt_const _).fun_mul hR).fun_mul hP) (hS.fun_pow 2) (pow_ne_zero 2 hSig)),
    directional_mul_real polar ((differentiableAt_const (-2)).fun_mul differentiableAt_snd)
      ((hR.fun_pow 2).fun_add (differentiableAt_const _)),
    directional_const_mul' polar (-2) differentiableAt_snd, d_snd,
    directional_add_real polar (hR.fun_pow 2) (differentiableAt_const _),
    directional_sq_real polar hR, d_kerrRadius, directional_const, add_zero,
    directional_div' polar (((differentiableAt_const _).fun_mul hR).fun_mul hP) (hS.fun_pow 2) (pow_ne_zero 2 hSig),
    directional_mul_real polar ((differentiableAt_const _).fun_mul hR) hP,
    directional_const_mul' polar _ hR, d_kerrRadius,
    directional_mul_real polar (differentiableAt_snd.fun_mul hb) hM,
    directional_mul_real polar differentiableAt_snd hb, d_snd, directional_polarWeight,
    directional_add_real polar ((differentiableAt_const 2).fun_mul hS) ((differentiableAt_const _).fun_mul hb),
    directional_const_mul' polar 2 hS, d_kerrSigma,
    directional_const_mul' polar _ hb, directional_polarWeight,
    directional_sq_real polar hS, d_kerrSigma]
  simp only [polar, polarWeight]
  field_simp [hSig]
  ring

private theorem kerr_normResidual_poly (m a r y : ℝ) :
    let R := r + m
    let Sig := R ^ 2 + a ^ 2 * y ^ 2
    let Δ := R ^ 2 - 2 * m * R + a ^ 2
    let b := 1 - y ^ 2
    let X := b * (R ^ 2 + a ^ 2) + 2 * m * a ^ 2 * R * b ^ 2 / Sig
    let dXr := 2 * b * R + 2 * m * a ^ 2 * b ^ 2 * (a ^ 2 * y ^ 2 - R ^ 2) / Sig ^ 2
    let ddXrr := 2 * b + 4 * m * a ^ 2 * b ^ 2 * R * (R ^ 2 - 3 * a ^ 2 * y ^ 2) / Sig ^ 3
    let dXy := -2 * y * (R ^ 2 + a ^ 2) - 4 * m * a ^ 2 * R * y * b * (2 * Sig + a ^ 2 * b) / Sig ^ 2
    let dN := (6 * y ^ 2 - 2) * (2 * Sig + a ^ 2 * b) - 4 * a ^ 2 * y ^ 2 * b
    let ddXyy := -2 * (R ^ 2 + a ^ 2) + 2 * m * a ^ 2 * R * (dN * Sig + 8 * a ^ 2 * y ^ 2 * b * (2 * Sig + a ^ 2 * b)) / Sig ^ 3
    let dYr := 4 * m * a ^ 3 * R * y * b ^ 2 / Sig ^ 2
    let dYy := -6 * m * a * b - 2 * m * a ^ 3 * b * ((1 - 5 * y ^ 2) * Sig - 2 * a ^ 2 * y ^ 2 * b) / Sig ^ 2
    Sig ^ 4 * (X * (Δ * ddXrr + 2 * r * dXr + b * ddXyy - 2 * y * dXy) -
      (Δ * dXr ^ 2 + b * dXy ^ 2) + (Δ * dYr ^ 2 + b * dYy ^ 2)) = 0 := by
  by_cases hSig : (r + m) ^ 2 + a ^ 2 * y ^ 2 = 0
  · simp [hSig]
  · dsimp only
    field_simp [hSig]
    ring

/-- Vanishing of the scalar Ernst norm residual for Kerr across the entire
exterior `domain (kerrRod m a)` (for all `m > 0`, `|a| ≤ m`). -/
theorem kerr_normResidual_zero {m a : ℝ} (hm : 0 < m) (ha : |a| ≤ m)
    {p : OrbitPoint} (hp : p ∈ domain (kerrRod m a)) :
    normResidual directions (weights (kerrRod m a)) (kerrAxialNorm m a) (kerrTwist m a) p = 0 := by
  have hcl := domain_subset_closedDomain _ hp
  have hSig : kerrSigma m a p ≠ 0 := (kerrSigma_pos hm hcl).ne'
  have hX := (kerrAxialNorm_contDiffOn hm (n := 2)).contDiffAt ((isOpen_domain _).mem_nhds hp)
  have hlap :
      weightedLaplacian directions (weights (kerrRod m a)) (kerrAxialNorm m a) p =
        kerrDelta m a p * directional radial (directional radial (kerrAxialNorm m a)) p +
        2 * p.1 * directional radial (kerrAxialNorm m a) p +
        polarWeight p * directional polar (directional polar (kerrAxialNorm m a)) p -
        2 * p.2 * directional polar (kerrAxialNorm m a) p := by
    have ha_d : DifferentiableAt ℝ (radialWeight (kerrRod m a)) p := by unfold radialWeight; fun_prop
    have hb_d : DifferentiableAt ℝ polarWeight p := by unfold polarWeight; fun_prop
    have hr_d := (directional_contDiffAt (n := 1) radial hX).differentiableAt (by norm_num)
    have hy_d := (directional_contDiffAt (n := 1) polar hX).differentiableAt (by norm_num)
    rw [weightedLaplacian, weightedDivergence, Fin.sum_univ_two]
    change directional radial (fun y => radialWeight (kerrRod m a) y * directional radial (kerrAxialNorm m a) y) p +
      directional polar (fun y => polarWeight y * directional polar (kerrAxialNorm m a) y) p = _
    rw [directional_mul_real radial ha_d hr_d, directional_mul_real polar hb_d hy_d,
      directional_radialWeight, directional_polarWeight]
    simp only [radial, polar, mul_one, kerrDelta]
    ring
  rw [normResidual, hlap]
  simp only [Fin.sum_univ_two, weights, directions, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  rw [d2_radial_kerrNorm_eq hm ha hp, d_radial_kerrNorm_eq hm ha hp,
    d2_polar_kerrNorm_eq hm ha hp, d_polar_kerrNorm_eq hm ha hp,
    d_kerrTwist_radial hm hcl, d_kerrTwist_polar hm hcl,
    kerr_norm_eq_decomp hm ha hp, show radialWeight (kerrRod m a) p = kerrDelta m a p from rfl,
    kerrDelta_eq ha p]
  have hpoly := kerr_normResidual_poly m a p.1 p.2
  dsimp only [kerrSigma, kerrRadius, polarWeight] at hpoly hSig ⊢
  have hzero := (mul_eq_zero.mp hpoly).resolve_left (pow_ne_zero 4 hSig)
  rw [← hzero]
  ring

/-- Matrix-current conservation for the Kerr Ernst potential across the full
exterior `domain (kerrRod m a)` (for all `m > 0`, `|a| ≤ m`). -/
theorem kerr_current_conservation {m a : ℝ} (hm : 0 < m) (ha : |a| ≤ m)
    {p : OrbitPoint} (hp : p ∈ domain (kerrRod m a)) :
    weightedDivergence directions (weights (kerrRod m a))
      (current directions (kerrAxialNorm m a) (kerrTwist m a)) p = 0 := by
  have hw (i : Fin 2) : DifferentiableOn ℝ (weights (kerrRod m a) i) (domain (kerrRod m a)) :=
    fun y _ => (differentiableAt_weight (kerrRod m a) i y).differentiableWithinAt
  exact (current_conservation_iff directions (weights (kerrRod m a)) (isOpen_domain _)
    (kerrAxialNorm m a) (kerrTwist m a) (kerrAxialNorm_contDiffOn hm) (kerrTwist_contDiffOn hm)
    (fun _ hq => kerrAxialNorm_pos hm ha hq) hw hp).mpr
    ⟨kerr_normResidual_zero hm ha hp, kerr_twistResidual_zero hm ha hp⟩

/-! ### Kerr rod boundary estimates and `MatchedRodData` instantiation -/

/-- Uniform asymptotic normalization `P_K / r² → 1` on `domain (kerrRod m a)`. -/
theorem kerrAxisFactor_far {m a : ℝ} (hm : 0 < m) (ha : |a| ≤ m) :
    ∀ ε > 0, ∃ R, ∀ p ∈ domain (kerrRod m a), R ≤ p.1 →
      |kerrAxisFactor m a p / radiusSq p - 1| ≤ ε := by
  intro ε hε
  let C : ℝ := 2 * m + m ^ 2 + a ^ 2 + 4 * m * a ^ 2
  have hC : 0 ≤ C := by positivity
  refine ⟨max 1 (max m (C / ε)), ?_⟩
  intro p hp hR
  have hr1 : 1 ≤ p.1 := (le_max_left _ _).trans hR
  have hrm : m ≤ p.1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hrε : C / ε ≤ p.1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hrpos : 0 < p.1 := zero_lt_one.trans_le hr1
  have hcl := domain_subset_closedDomain _ hp
  have hb0 : 0 ≤ polarWeight p := (polarWeight_pos hp).le
  have hb1 : polarWeight p ≤ 1 := by unfold polarWeight; nlinarith [sq_nonneg p.2]
  have hRle : kerrRadius m p ≤ 2 * p.1 := by unfold kerrRadius; linarith
  have hRge : p.1 ≤ kerrRadius m p := by unfold kerrRadius; linarith
  have hSigge : p.1 ^ 2 ≤ kerrSigma m a p := by
    unfold kerrSigma; nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg p.2)]
  have hSigpos : 0 < kerrSigma m a p := lt_of_lt_of_le (sq_pos_of_pos hrpos) hSigge
  have hkr : 0 ≤ kerrRadius m p := by linarith
  have hfrac : 2 * m * a ^ 2 * kerrRadius m p * polarWeight p / kerrSigma m a p ≤ 4 * m * a ^ 2 * p.1 := by
    apply (div_le_iff₀ hSigpos).mpr
    have hstep : kerrRadius m p * polarWeight p ≤ 2 * p.1 := by nlinarith
    have hnum : 2 * m * a ^ 2 * kerrRadius m p * polarWeight p ≤ 4 * m * a ^ 2 * p.1 := by
      have := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 2 * m * a ^ 2 by positivity)
      linarith
    have hsq : 1 ≤ p.1 ^ 2 := by nlinarith
    nlinarith [mul_nonneg (show 0 ≤ 4 * m * a ^ 2 * p.1 by positivity) (sub_nonneg.mpr (hsq.trans hSigge))]
  have heq : kerrAxisFactor m a p / radiusSq p - 1 =
      (2 * m * p.1 + m ^ 2 + a ^ 2 +
        2 * m * a ^ 2 * kerrRadius m p * polarWeight p / kerrSigma m a p) / p.1 ^ 2 := by
    rw [kerrAxisFactor_eq hm ha hcl]
    unfold radiusSq kerrRadius
    field_simp [hrpos.ne']
    ring
  have hfrac_nn : 0 ≤ 2 * m * a ^ 2 * kerrRadius m p * polarWeight p / kerrSigma m a p :=
    div_nonneg (mul_nonneg (mul_nonneg (by positivity) hkr) hb0) hSigpos.le
  rw [heq, abs_of_nonneg (div_nonneg (by positivity) (sq_nonneg _))]
  apply (div_le_iff₀ (sq_pos_of_pos hrpos)).mpr
  have hnum_le :
      2 * m * p.1 + m ^ 2 + a ^ 2 +
        2 * m * a ^ 2 * kerrRadius m p * polarWeight p / kerrSigma m a p ≤ C * p.1 := by
    dsimp [C]
    nlinarith [hfrac, mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hr1),
      mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hr1)]
  have hεr : C ≤ p.1 * ε := (div_le_iff₀ hε).mp hrε
  nlinarith [mul_le_mul_of_nonneg_right hεr hrpos.le]

/-- Uniform global bound on `|∂_y Y_K|` across the entire closed exterior
`closedDomain (kerrRod m a)`. -/
theorem kerrTwist_polar_deriv_bound {m a : ℝ} (hm : 0 < m) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r ≥ kerrRod m a, ∀ y ∈ Ioo (-1) 1,
      |deriv (fun t => kerrTwist m a (r, t)) y| ≤ D := by
  let D : ℝ := 6 * m * |a| + 2 * m * |a| ^ 3 * (4 / m ^ 2 + 2 * a ^ 2 / m ^ 4)
  refine ⟨D, by positivity, ?_⟩
  intro r hr y hy
  have hp : (r, y) ∈ closedDomain (kerrRod m a) := ⟨hr, hy.1.le, hy.2.le⟩
  have hSigge : m ^ 2 ≤ kerrSigma m a (r, y) := kerrSigma_ge_m_sq hm hp
  have hSigpos : 0 < kerrSigma m a (r, y) := lt_of_lt_of_le (sq_pos_of_pos hm) hSigge
  have hline : HasDerivAt (fun t : ℝ => (r, t)) polar y :=
    (hasDerivAt_const y r).prodMk (hasDerivAt_id' y)
  have hdiff : DifferentiableAt ℝ (kerrTwist m a) (r, y) := by
    have h1 : DifferentiableAt ℝ (fun q : OrbitPoint => 2 * m * a * (q.2 ^ 3 - 3 * q.2)) (r, y) := by
      fun_prop
    have h2 : DifferentiableAt ℝ (fun q : OrbitPoint => 2 * m * a ^ 3 * q.2 * (polarWeight q) ^ 2) (r, y) := by
      unfold polarWeight; fun_prop
    have hS : DifferentiableAt ℝ (kerrSigma m a) (r, y) := by unfold kerrSigma kerrRadius; fun_prop
    exact h1.fun_sub (diffAt_div' h2 hS hSigpos.ne')
  have hder : deriv (fun t => kerrTwist m a (r, t)) y = directional polar (kerrTwist m a) (r, y) :=
    (hdiff.hasFDerivAt.comp_hasDerivAt y hline).deriv
  rw [hder, d_kerrTwist_polar hm hp]
  have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
  have hb0 : 0 ≤ polarWeight (r, y) := by unfold polarWeight; linarith
  have hb1 : polarWeight (r, y) ≤ 1 := by unfold polarWeight; nlinarith [sq_nonneg y]
  have h1 : |1 - 5 * y ^ 2| ≤ 4 := abs_le.mpr ⟨by linarith, by nlinarith [sq_nonneg y]⟩
  have h2 : |((1 - 5 * y ^ 2) * kerrSigma m a (r, y) - 2 * a ^ 2 * y ^ 2 * polarWeight (r, y)) /
      (kerrSigma m a (r, y)) ^ 2| ≤ 4 / m ^ 2 + 2 * a ^ 2 / m ^ 4 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hSigpos)]
    have hnum : |(1 - 5 * y ^ 2) * kerrSigma m a (r, y) - 2 * a ^ 2 * y ^ 2 * polarWeight (r, y)| ≤
        4 * kerrSigma m a (r, y) + 2 * a ^ 2 := by
      calc
        _ ≤ |(1 - 5 * y ^ 2) * kerrSigma m a (r, y)| + |2 * a ^ 2 * y ^ 2 * polarWeight (r, y)| :=
          abs_sub _ _
        _ = |1 - 5 * y ^ 2| * kerrSigma m a (r, y) + 2 * a ^ 2 * y ^ 2 * polarWeight (r, y) := by
          rw [abs_mul, abs_of_pos hSigpos, abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg y)) hb0)]
        _ ≤ 4 * kerrSigma m a (r, y) + 2 * a ^ 2 := by
          have ha2 : 0 ≤ 2 * a ^ 2 := by positivity
          have hyb : y ^ 2 * polarWeight (r, y) ≤ 1 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right h1 hSigpos.le, mul_le_mul_of_nonneg_left hyb ha2]
    calc
      _ ≤ (4 * kerrSigma m a (r, y) + 2 * a ^ 2) / (kerrSigma m a (r, y)) ^ 2 :=
        div_le_div_of_nonneg_right hnum (sq_pos_of_pos hSigpos).le
      _ = 4 / kerrSigma m a (r, y) + 2 * a ^ 2 / (kerrSigma m a (r, y)) ^ 2 := by
        field_simp [hSigpos.ne']
      _ ≤ 4 / m ^ 2 + 2 * a ^ 2 / m ^ 4 := by
        have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
        have hSig2 : m ^ 4 ≤ (kerrSigma m a (r, y)) ^ 2 := by nlinarith
        exact add_le_add (div_le_div_of_nonneg_left (by norm_num) hm2 hSigge)
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hSig2)
  have hterm1 : |-6 * m * a * polarWeight (r, y)| ≤ 6 * m * |a| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hm, abs_of_nonneg hb0]
    norm_num
    nlinarith [mul_nonneg hm.le (abs_nonneg a)]
  have hterm2 :
      |2 * m * a ^ 3 * polarWeight (r, y) *
          ((1 - 5 * y ^ 2) * kerrSigma m a (r, y) - 2 * a ^ 2 * y ^ 2 * polarWeight (r, y)) /
          (kerrSigma m a (r, y)) ^ 2| ≤
        2 * m * |a| ^ 3 * (4 / m ^ 2 + 2 * a ^ 2 / m ^ 4) := by
    rw [mul_div_assoc, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hm, abs_of_nonneg hb0]
    have hcoeff : 2 * m * |a| ^ 3 * polarWeight (r, y) ≤ 2 * m * |a| ^ 3 := by
      nlinarith [show 0 ≤ 2 * m * |a| ^ 3 by positivity]
    exact (mul_le_mul hcoeff h2 (abs_nonneg _) (by positivity))
  calc
    _ ≤ |-6 * m * a * polarWeight (r, y)| +
        |2 * m * a ^ 3 * polarWeight (r, y) *
          ((1 - 5 * y ^ 2) * kerrSigma m a (r, y) - 2 * a ^ 2 * y ^ 2 * polarWeight (r, y)) /
          (kerrSigma m a (r, y)) ^ 2| := abs_sub _ _
    _ ≤ D := add_le_add hterm1 hterm2

/-- Verify `MatchedRodData` against Kerr via `MatchedRodData.of_regular_axis`
for any candidate fields `(X, Y)` sharing Kerr's regular positive axis factor,
matching endpoint twists `Y(r, -1) = 4 m a` and `Y(r, 1) = -4 m a`, finite-strip
angular derivative bounds on `Y`, and normalized asymptotic decay. -/
theorem kerr_matchedRod_of_regular_axis {m a : ℝ} (hm : 0 < m) (ha : |a| ≤ m)
    {X Y P : OrbitPoint → ℝ}
    (hP : ContinuousOn P (closedDomain (kerrRod m a)))
    (hPpos : ∀ p ∈ closedDomain (kerrRod m a), 0 < P p)
    (hX : ∀ p ∈ domain (kerrRod m a), X p = polarWeight p * P p)
    (hYC : ∀ r > kerrRod m a, ContinuousOn (fun y => Y (r, y)) (Icc (-1) 1))
    (hYD : ∀ r > kerrRod m a, DifferentiableOn ℝ (fun y => Y (r, y)) (Ioo (-1) 1))
    (hEnds : ∀ r > kerrRod m a, Y (r, -1) = 4 * m * a ∧ Y (r, 1) = -(4 * m * a))
    (hYBound : ∀ R, kerrRod m a < R → ∃ D, 0 ≤ D ∧
      ∀ r ∈ Ioc (kerrRod m a) R, ∀ y ∈ Ioo (-1) 1, |deriv (fun t => Y (r, t)) y| ≤ D)
    (hFar : ∀ ε > 0, ∃ R, ∀ p ∈ domain (kerrRod m a), R ≤ p.1 → |P p / radiusSq p - 1| ≤ ε)
    (hFarTwist : ∀ ε > 0, ∃ R, ∀ p ∈ domain (kerrRod m a), R ≤ p.1 →
      |(kerrTwist m a p - Y p) / (radiusSq p * polarWeight p)| ≤ ε) :
    MatchedRodData (kerrRod m a) X Y (kerrAxialNorm m a) (kerrTwist m a) := by
  obtain ⟨DK, hDK, hDKbound⟩ := kerrTwist_polar_deriv_bound (m := m) (a := a) hm
  have hKC (r : ℝ) (hr : r > kerrRod m a) : ContinuousOn (fun y => kerrTwist m a (r, y)) (Icc (-1) 1) := by
    have h1 : Continuous (fun y : ℝ => 2 * m * a * (y ^ 3 - 3 * y)) := by fun_prop
    have h2 : Continuous (fun y : ℝ => 2 * m * a ^ 3 * y * (polarWeight (r, y)) ^ 2) := by
      unfold polarWeight; fun_prop
    have hS : Continuous (fun y : ℝ => kerrSigma m a (r, y)) := by unfold kerrSigma kerrRadius; fun_prop
    exact h1.continuousOn.sub (h2.continuousOn.div hS.continuousOn
      (fun y hy => (kerrSigma_pos hm ⟨Set.mem_Ici.mpr hr.le, hy⟩).ne'))
  have hKD (r : ℝ) (hr : r > kerrRod m a) : DifferentiableOn ℝ (fun y => kerrTwist m a (r, y)) (Ioo (-1) 1) := by
    intro y hy
    have hp : (r, y) ∈ domain (kerrRod m a) := ⟨Set.mem_Ioi.mpr hr, hy⟩
    have hd : DifferentiableAt ℝ (kerrTwist m a) (r, y) :=
      ((kerrTwist_contDiffOn hm (n := 1)).contDiffAt ((isOpen_domain _).mem_nhds hp)).differentiableAt (by norm_num)
    exact (hd.comp y ((differentiableAt_const r).prodMk differentiableAt_id)).differentiableWithinAt
  refine MatchedRodData.of_regular_axis hP (kerrAxisFactor_continuousOn hm)
    hPpos (fun _ hp => kerrAxisFactor_pos hm ha hp) hX (fun _ _ => rfl)
    (fun r hr => (hKC r hr).sub (hYC r hr))
    (fun r hr => (hKD r hr).sub (hYD r hr))
    (fun r hr => ⟨(hEnds r hr).1.trans (kerrTwist_endpoints m a r).1.symm,
      (hEnds r hr).2.trans (kerrTwist_endpoints m a r).2.symm⟩)
    ?_ ?_ hFarTwist
  · intro R hR
    obtain ⟨DY, hDY, hDYbound⟩ := hYBound R hR
    refine ⟨DK + DY, add_nonneg hDK hDY, ?_⟩
    intro r hr y hy
    have hdK := (hKD r hr.1).differentiableAt (isOpen_Ioo.mem_nhds hy)
    have hdY := (hYD r hr.1).differentiableAt (isOpen_Ioo.mem_nhds hy)
    change |deriv ((fun y => kerrTwist m a (r, y)) - fun y => Y (r, y)) y| ≤ _
    rw [deriv_sub hdK hdY]
    exact (abs_sub _ _).trans (add_le_add (hDKbound r hr.1.le y hy) (hDYbound r hr y hy))
  · intro ε hε
    obtain ⟨R₁, hR₁⟩ := hFar ε hε
    obtain ⟨R₂, hR₂⟩ := kerrAxisFactor_far hm ha ε hε
    exact ⟨max R₁ R₂, fun p hp hR =>
      ⟨hR₁ p hp ((le_max_left _ _).trans hR), hR₂ p hp ((le_max_right _ _).trans hR)⟩⟩

/-- Self-check: Kerr (`m > 0`, `|a| ≤ m`, covering non-degenerate Kerr,
Schwarzschild `a = 0`, and extremal Kerr `|a| = m`) satisfies `MatchedRodData`
via `MatchedRodData.of_regular_axis`. -/
theorem kerr_matched_self {m a : ℝ} (hm : 0 < m) (ha : |a| ≤ m) :
    MatchedRodData (kerrRod m a) (kerrAxialNorm m a) (kerrTwist m a)
      (kerrAxialNorm m a) (kerrTwist m a) := by
  have hKC (r : ℝ) (hr : r > kerrRod m a) : ContinuousOn (fun y => kerrTwist m a (r, y)) (Icc (-1) 1) := by
    have h1 : Continuous (fun y : ℝ => 2 * m * a * (y ^ 3 - 3 * y)) := by fun_prop
    have h2 : Continuous (fun y : ℝ => 2 * m * a ^ 3 * y * (polarWeight (r, y)) ^ 2) := by
      unfold polarWeight; fun_prop
    have hS : Continuous (fun y : ℝ => kerrSigma m a (r, y)) := by unfold kerrSigma kerrRadius; fun_prop
    exact h1.continuousOn.sub (h2.continuousOn.div hS.continuousOn
      (fun y hy => (kerrSigma_pos hm ⟨Set.mem_Ici.mpr hr.le, hy⟩).ne'))
  have hKD (r : ℝ) (hr : r > kerrRod m a) : DifferentiableOn ℝ (fun y => kerrTwist m a (r, y)) (Ioo (-1) 1) := by
    intro y hy
    have hd : DifferentiableAt ℝ (kerrTwist m a) (r, y) :=
      ((kerrTwist_contDiffOn hm (n := 1)).contDiffAt ((isOpen_domain _).mem_nhds ⟨Set.mem_Ioi.mpr hr, hy⟩)).differentiableAt (by norm_num)
    exact (hd.comp y ((differentiableAt_const r).prodMk differentiableAt_id)).differentiableWithinAt
  obtain ⟨DK, hDK, hDKbound⟩ := kerrTwist_polar_deriv_bound (m := m) (a := a) hm
  refine kerr_matchedRod_of_regular_axis hm ha (kerrAxisFactor_continuousOn hm)
    (fun _ hp => kerrAxisFactor_pos hm ha hp) (fun _ _ => rfl) hKC hKD
    (fun r _ => kerrTwist_endpoints m a r)
    (fun R _ => ⟨DK, hDK, fun r hr y hy => hDKbound r hr.1.le y hy⟩)
    (kerrAxisFactor_far hm ha)
    (fun ε hε => ⟨0, fun p _ _ => by simpa only [sub_self, zero_div, abs_zero] using hε.le⟩)

/-! ### Unconditional uniqueness corollaries for Kerr, Schwarzschild, and extremal Kerr -/

/-- Any smooth 4D Ricci-flat circular Weyl chart over `domain (kerrRod m a)`
(`m > 0`, `|a| ≤ m`) sharing Kerr's rod and asymptotic data (`MatchedRodData`)
has axial norm `X` and twist potential `Y` identically equal to Kerr across
the full exterior. -/
theorem native_weyl_unique_eq_kerr
    {M : Type*} [TopologicalSpace M] [ChartedSpace SpacetimeModel M] [IsManifold I₀ ∞ M]
    {g : PseudoRiemannianMetric I₀ M}
    {D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : M → Type _)}
    {hgm : g.Compatible D} {ht : D.torsion = 0}
    {c : OpenPartialHomeomorph M SpacetimeModel}
    {m a t₀ φ₀ : ℝ} (hm : 0 < m) (ha : |a| ≤ m)
    {Ω X w Y : OrbitPlane → ℝ}
    (h : NativeWeylVacuumChartOn g D hgm ht c (kerrRod m a) (domain (kerrRod m a)) t₀ φ₀ Ω X w Y)
    (hrodData : MatchedRodData (kerrRod m a) X Y (kerrAxialNorm m a) (kerrTwist m a)) :
    EqOn X (kerrAxialNorm m a) (domain (kerrRod m a)) ∧
    EqOn Y (kerrTwist m a) (domain (kerrRod m a)) :=
  native_weyl_eq_ernst_solution h
    (kerrAxialNorm_contDiffOn hm) (kerrTwist_contDiffOn hm)
    (fun _ hp => kerrAxialNorm_pos hm ha hp)
    (fun _ hp => kerr_current_conservation hm ha hp)
    hrodData

/-- Regular-axis specialization of `native_weyl_unique_eq_kerr`, populating
`MatchedRodData` via `MatchedRodData.of_regular_axis`. -/
theorem native_weyl_unique_eq_kerr_of_regular_axis
    {M : Type*} [TopologicalSpace M] [ChartedSpace SpacetimeModel M] [IsManifold I₀ ∞ M]
    {g : PseudoRiemannianMetric I₀ M}
    {D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : M → Type _)}
    {hgm : g.Compatible D} {ht : D.torsion = 0}
    {c : OpenPartialHomeomorph M SpacetimeModel}
    {m a t₀ φ₀ : ℝ} (hm : 0 < m) (ha : |a| ≤ m)
    {Ω X w Y P : OrbitPlane → ℝ}
    (h : NativeWeylVacuumChartOn g D hgm ht c (kerrRod m a) (domain (kerrRod m a)) t₀ φ₀ Ω X w Y)
    (hP : ContinuousOn P (closedDomain (kerrRod m a)))
    (hPpos : ∀ p ∈ closedDomain (kerrRod m a), 0 < P p)
    (hX : ∀ p ∈ domain (kerrRod m a), X p = polarWeight p * P p)
    (hYC : ∀ r > kerrRod m a, ContinuousOn (fun y => Y (r, y)) (Icc (-1) 1))
    (hYD : ∀ r > kerrRod m a, DifferentiableOn ℝ (fun y => Y (r, y)) (Ioo (-1) 1))
    (hEnds : ∀ r > kerrRod m a, Y (r, -1) = 4 * m * a ∧ Y (r, 1) = -(4 * m * a))
    (hYBound : ∀ R, kerrRod m a < R → ∃ D, 0 ≤ D ∧
      ∀ r ∈ Ioc (kerrRod m a) R, ∀ y ∈ Ioo (-1) 1, |deriv (fun t => Y (r, t)) y| ≤ D)
    (hFar : ∀ ε > 0, ∃ R, ∀ p ∈ domain (kerrRod m a), R ≤ p.1 → |P p / radiusSq p - 1| ≤ ε)
    (hFarTwist : ∀ ε > 0, ∃ R, ∀ p ∈ domain (kerrRod m a), R ≤ p.1 →
      |(kerrTwist m a p - Y p) / (radiusSq p * polarWeight p)| ≤ ε) :
    EqOn X (kerrAxialNorm m a) (domain (kerrRod m a)) ∧
    EqOn Y (kerrTwist m a) (domain (kerrRod m a)) :=
  native_weyl_unique_eq_kerr hm ha h
    (kerr_matchedRod_of_regular_axis hm ha hP hPpos hX hYC hYD hEnds hYBound hFar hFarTwist)

/-- Schwarzschild specialization (`a = 0`, `rod = m > 0`): any native 4D
Ricci-flat circular Weyl chart sharing Schwarzschild's rod and asymptotic data
has `X = (1 - y²)(r + m)²` and `Y = 0` across the full exterior `domain m`. -/
theorem native_weyl_unique_eq_schwarzschild
    {M : Type*} [TopologicalSpace M] [ChartedSpace SpacetimeModel M] [IsManifold I₀ ∞ M]
    {g : PseudoRiemannianMetric I₀ M}
    {D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : M → Type _)}
    {hgm : g.Compatible D} {ht : D.torsion = 0}
    {c : OpenPartialHomeomorph M SpacetimeModel}
    {m t₀ φ₀ : ℝ} (hm : 0 < m)
    {Ω X w Y : OrbitPlane → ℝ}
    (h : NativeWeylVacuumChartOn g D hgm ht c m (domain m) t₀ φ₀ Ω X w Y)
    (hrodData : MatchedRodData m X Y (fun p => polarWeight p * (p.1 + m) ^ 2) (fun _ => 0)) :
    EqOn X (fun p => polarWeight p * (p.1 + m) ^ 2) (domain m) ∧
    EqOn Y (fun _ => 0) (domain m) := by
  have hXeq : kerrAxialNorm m 0 = fun p => polarWeight p * (p.1 + m) ^ 2 := by
    funext p
    have hR : (p.1 + m) ^ 2 ≠ 0 → kerrAxialNorm m 0 p = polarWeight p * (p.1 + m) ^ 2 := by
      intro hn
      simp [kerrAxialNorm, kerrAxisFactor, kerrA, kerrSigma, kerrRadius]
      exact Or.inl (by field_simp [hn])
    by_cases hn : (p.1 + m) ^ 2 = 0
    · simp [kerrAxialNorm, kerrAxisFactor, kerrA, kerrSigma, kerrRadius, hn]
    · exact hR hn
  have hYeq : kerrTwist m 0 = fun _ => 0 := by funext p; simp [kerrTwist]
  have hrod := kerrRod_schwarzschild hm.le
  have h1 : NativeWeylVacuumChartOn g D hgm ht c (kerrRod m 0) (domain (kerrRod m 0)) t₀ φ₀ Ω X w Y := by
    rwa [hrod]
  have h2 : MatchedRodData (kerrRod m 0) X Y (kerrAxialNorm m 0) (kerrTwist m 0) := by
    rwa [hrod, hXeq, hYeq]
  have hres := native_weyl_unique_eq_kerr hm (by simpa using hm.le) h1 h2
  rwa [hrod, hXeq, hYeq] at hres

/-- Extremal Kerr specialization (`|a| = m > 0`, `rod = 0`): any native 4D
Ricci-flat circular Weyl chart sharing extremal Kerr's point-rod and asymptotic
data has axial norm and twist identically equal to extremal Kerr across
`domain 0`. -/
theorem native_weyl_unique_eq_extremal_kerr
    {M : Type*} [TopologicalSpace M] [ChartedSpace SpacetimeModel M] [IsManifold I₀ ∞ M]
    {g : PseudoRiemannianMetric I₀ M}
    {D : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : M → Type _)}
    {hgm : g.Compatible D} {ht : D.torsion = 0}
    {c : OpenPartialHomeomorph M SpacetimeModel}
    {m a t₀ φ₀ : ℝ} (hm : 0 < m) (ha : |a| = m)
    {Ω X w Y : OrbitPlane → ℝ}
    (h : NativeWeylVacuumChartOn g D hgm ht c 0 (domain 0) t₀ φ₀ Ω X w Y)
    (hrodData : MatchedRodData 0 X Y (kerrAxialNorm m a) (kerrTwist m a)) :
    EqOn X (kerrAxialNorm m a) (domain 0) ∧
    EqOn Y (kerrTwist m a) (domain 0) := by
  have hrod := kerrRod_extremal ha
  rw [← hrod] at h hrodData ⊢
  exact native_weyl_unique_eq_kerr hm ha.le h hrodData

/-! ### Smooth 4D Lorentzian Weyl–Papapetrou metric on the exterior open set -/

/-- Open exterior coordinate domain `{x ∈ ℝ⁴ | (r, y) ∈ domain rod}` in
`SpacetimeModel`. -/
def weylExterior (rod : ℝ) : TopologicalSpace.Opens SpacetimeModel :=
  ⟨proj ⁻¹' domain rod, (isOpen_domain rod).preimage proj.continuous⟩

/-- The continuous bilinear form on `SpacetimeModel` associated to a 4×4 matrix
in `CircularSlot` block order. -/
def weylModelForm (M : Matrix CircularSlot CircularSlot ℝ) :
    SpacetimeModel →L[ℝ] SpacetimeModel →L[ℝ] ℝ :=
  ∑ i : CircularSlot, ∑ j : CircularSlot,
    M i j • (EuclideanSpace.proj (𝕜 := ℝ) (chartIndex i)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (chartIndex j))

private theorem weylModelForm_apply (M : Matrix CircularSlot CircularSlot ℝ) (u v : SpacetimeModel) :
    weylModelForm M u v = ∑ i : CircularSlot, ∑ j : CircularSlot,
      M i j * u.ofLp (chartIndex i) * v.ofLp (chartIndex j) := by
  unfold weylModelForm
  simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply, smul_eq_mul]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

/-- Construct a genuine smooth 4D Lorentzian metric of signature `(−, +, +, +)`
on `weylExterior rod` from smooth `Ω > 0`, `X > 0`, and `w` (valid even inside
ergoregions where `g_{tt} ≥ 0`). -/
def weylLorentzianMetric {rod : ℝ} (hrod : 0 ≤ rod)
    (Ω X w : OrbitPlane → ℝ)
    (hΩs : ContDiffOn ℝ ∞ Ω (domain rod))
    (hXs : ContDiffOn ℝ ∞ X (domain rod))
    (hws : ContDiffOn ℝ ∞ w (domain rod))
    (hΩp : ∀ p ∈ domain rod, 0 < Ω p)
    (hXp : ∀ p ∈ domain rod, 0 < X p) :
    LorentzianMetric I₀ (weylExterior rod) where
  form p := weylModelForm (weylMetricMatrix rod Ω X w (proj p.1))
  smooth_form := by
    intro p
    rw [contMDiffAt_section p]
    have hmem : proj p.1 ∈ domain rod := p.2
    have hModelOn : ContDiffOn ℝ ∞ (fun q : SpacetimeModel =>
        weylModelForm (weylMetricMatrix rod Ω X w (proj q))) (proj ⁻¹' domain rod) := by
      have hEntryOn (i j : CircularSlot) :
          ContDiffOn ℝ ∞ (fun q : SpacetimeModel => weylMetricMatrix rod Ω X w (proj q) i j)
            (proj ⁻¹' domain rod) := by
        intro q hq
        have hproj_q : ContDiffAt ℝ ∞ (fun z : SpacetimeModel => proj z) q := proj.contDiff.contDiffAt
        have hΩq := (hΩs.contDiffAt ((isOpen_domain rod).mem_nhds hq)).comp q hproj_q
        have hXq := (hXs.contDiffAt ((isOpen_domain rod).mem_nhds hq)).comp q hproj_q
        have hwq := (hws.contDiffAt ((isOpen_domain rod).mem_nhds hq)).comp q hproj_q
        have haq : ContDiffAt ℝ ∞ (fun z : SpacetimeModel => radialWeight rod (proj z)) q := by
          unfold radialWeight; exact (contDiffAt_fst.comp q hproj_q).pow 2 |>.sub contDiffAt_const
        have hbq : ContDiffAt ℝ ∞ (fun z : SpacetimeModel => polarWeight (proj z)) q := by
          unfold polarWeight; exact contDiffAt_const.sub ((contDiffAt_snd.comp q hproj_q).pow 2)
        have hρq : ContDiffAt ℝ ∞ (fun z : SpacetimeModel => densitySq rod (proj z)) q :=
          haq.mul hbq
        have ha0 := (radialWeight_pos hrod hq).ne'
        have hb0 := (polarWeight_pos hq).ne'
        have hX0 := (hXp _ hq).ne'
        refine (?_ : ContDiffAt ℝ ∞ _ q).contDiffWithinAt
        cases i <;> cases j <;> rename_i a b <;> fin_cases a <;> fin_cases b
        · exact hΩq.div haq ha0
        · exact contDiffAt_const
        · exact contDiffAt_const
        · exact hΩq.div hbq hb0
        · exact contDiffAt_const
        · exact contDiffAt_const
        · exact contDiffAt_const
        · exact contDiffAt_const
        · exact contDiffAt_const
        · exact contDiffAt_const
        · exact contDiffAt_const
        · exact contDiffAt_const
        · exact hXq
        · exact (hXq.mul hwq).neg
        · exact (hXq.mul hwq).neg
        · exact (hXq.mul (hwq.pow 2)).sub (hρq.div hXq hX0)
      apply contDiffOn_clm_apply.mpr; intro u
      apply contDiffOn_clm_apply.mpr; intro v
      simp_rw [weylModelForm_apply]
      exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        ((hEntryOn i j).mul contDiffOn_const).mul contDiffOn_const
    have hModel : ContDiffAt ℝ ∞ (fun q : SpacetimeModel =>
        weylModelForm (weylMetricMatrix rod Ω X w (proj q))) p.1 :=
      hModelOn.contDiffAt (((isOpen_domain rod).preimage proj.continuous).mem_nhds hmem)
    have hsub : ContMDiffAt I₀ I₀ ∞ (Subtype.val : weylExterior rod → SpacetimeModel) p :=
      contMDiff_subtype_val.contMDiffAt
    refine (hModel.contMDiffAt.comp p hsub).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt SpacetimeModel p).open_source.mem_nhds (mem_chart_source _ p)] with q hq
    ext u v
    have hbq : q ∈ (trivializationAt SpacetimeModel (TangentSpace I₀) p).baseSet := by
      simpa [TangentBundle.trivializationAt_baseSet] using hq
    have hbase : q ∈ (trivializationAt (SpacetimeModel →L[ℝ] ℝ)
        (fun x : weylExterior rod => TangentSpace I₀ x →L[ℝ] ℝ) p).baseSet := ⟨hbq, mem_univ _⟩
    let t := trivializationAt SpacetimeModel (TangentSpace I₀) p
    let e := t.continuousLinearEquivAt ℝ q hbq
    have hsymm (w : SpacetimeModel) : t.symmL ℝ q w = w := by
      have hj : mvfderiv I₀ (chartAt SpacetimeModel p) q = e.toContinuousLinearMap :=
        (AtlasConnection.mvfderiv_chart_trivialization p q hq).trans (t.coe_continuousLinearEquivAt_eq' hbq).symm
      have hid (x : TangentSpace I₀ q) : e x = x := by
        have h1 : (mvfderiv I₀ (chartAt SpacetimeModel p) q) x = e x := DFunLike.congr_fun hj x
        rw [← h1]
        have hmd : MDifferentiableAt I₀ I₀ (chartAt SpacetimeModel p : weylExterior rod → SpacetimeModel) q :=
          (contMDiff_subtype_val (U := weylExterior rod) (n := ∞)).mdifferentiable (by simp) q
        have hev : ((chartAt SpacetimeModel p : weylExterior rod → SpacetimeModel) ∘
            (chartAt SpacetimeModel q).symm) =ᶠ[𝓝 ((chartAt SpacetimeModel q) q)] id := by
          filter_upwards [(chartAt SpacetimeModel q).open_target.mem_nhds
            ((chartAt SpacetimeModel q).map_source (mem_chart_source _ q))] with z hz
          change ((chartAt SpacetimeModel q).symm z).1 = z
          exact (chartAt SpacetimeModel q).right_inv hz
        rw [mvfderiv, mfderiv, ite_eq_left hmd]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm,
          modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
          chartAt_self_eq,
          Function.id_comp, Function.comp_id, range_id, fderivWithin_univ]
        rw [show (↑(OpenPartialHomeomorph.refl SpacetimeModel) : SpacetimeModel → SpacetimeModel) = id from rfl,
          Function.id_comp, hev.fderiv_eq, fderiv_id]
        rfl
      have hv : t.symmL ℝ q = e.symm.toContinuousLinearMap :=
        (t.symm_continuousLinearEquivAt_eq' hbq).symm
      rw [hv]
      have h1 : e (e.symm w) = w := e.apply_symm_apply w
      rwa [hid (e.symm w)] at h1
    change (ContinuousLinearMap.inCoordinates SpacetimeModel (TangentSpace I₀)
        (SpacetimeModel →L[ℝ] ℝ) (fun x : weylExterior rod => TangentSpace I₀ x →L[ℝ] ℝ) p q p q
        (weylModelForm (weylMetricMatrix rod Ω X w (proj q.1)))) u v =
      weylModelForm (weylMetricMatrix rod Ω X w (proj q.1)) u v
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
      hbase, hom_trivializationAt_apply, ite_true]
    simp only [show trivializationAt SpacetimeModel (TangentSpace I₀) p = t from rfl, hsymm]
    simp; rfl
  symmetric := by
    intro p u v
    change weylModelForm _ u v = weylModelForm _ v u
    rw [weylModelForm_apply, weylModelForm_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    have hsym : weylMetricMatrix rod Ω X w (proj p.1) j i =
        weylMetricMatrix rod Ω X w (proj p.1) i j := by
      cases i <;> cases j
      · exact weylOrbitBlock_symm rod Ω (proj p.1) _ _
      · rfl
      · rfl
      · exact weylGramBlock_symm rod X w (proj p.1) _ _
    rw [hsym]; ring
  nondegenerate := by
    intro p u v huv
    let u' : SpacetimeModel := u
    let v' : SpacetimeModel := v
    obtain ⟨t, htt, hpos⟩ := weylMetricMatrix_lorentzian_signature hrod p.2 (hΩp _ p.2) (hXp _ p.2)
    let f (a b : CircularSlot → ℝ) := ∑ i, ∑ j, weylMetricMatrix rod Ω X w (proj p.1) i j * a i * b j
    let d : CircularSlot → ℝ := fun i => u'.ofLp (chartIndex i) - v'.ofLp (chartIndex i)
    have hzero (w' : CircularSlot → ℝ) : f d w' = 0 := by
      let z : SpacetimeModel := WithLp.toLp 2 (fun k => w' (chartIndex.symm k))
      have he := DFunLike.congr_fun huv z
      change weylModelForm _ u' z = weylModelForm _ v' z at he
      rw [weylModelForm_apply, weylModelForm_apply] at he
      have hsub :
          (∑ i, ∑ j, weylMetricMatrix rod Ω X w (proj p.1) i j * u'.ofLp (chartIndex i) * z.ofLp (chartIndex j)) -
          (∑ i, ∑ j, weylMetricMatrix rod Ω X w (proj p.1) i j * v'.ofLp (chartIndex i) * z.ofLp (chartIndex j)) = 0 :=
        sub_eq_zero.mpr he
      have hz (j : CircularSlot) : z.ofLp (chartIndex j) = w' j := by simp [z]
      simp_rw [hz] at hsub
      convert hsub using 1
      simp only [d, f, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    by_contra hne
    have hdne : d ≠ 0 := fun h => hne (by
      change u' = v'
      apply PiLp.ext; intro k
      exact sub_eq_zero.mp (by simpa [d] using congrFun h (chartIndex.symm k)))
    have horth : f t d = 0 := by
      have hsym : f t d = f d t := by
        dsimp [f]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        have hs : weylMetricMatrix rod Ω X w (proj p.1) j i =
            weylMetricMatrix rod Ω X w (proj p.1) i j := by
          cases i <;> cases j
          · exact weylOrbitBlock_symm rod Ω (proj p.1) _ _
          · rfl
          · rfl
          · exact weylGramBlock_symm rod X w (proj p.1) _ _
        rw [hs]; ring
      rw [hsym, hzero t]
    exact (hpos d horth hdne).ne' (hzero d)
  index_one := by
    intro p
    obtain ⟨t, htt, hpos⟩ := weylMetricMatrix_lorentzian_signature hrod p.2 (hΩp _ p.2) (hXp _ p.2)
    let T : SpacetimeModel := WithLp.toLp 2 (fun k => t (chartIndex.symm k))
    have hT (i : CircularSlot) : T.ofLp (chartIndex i) = t i := by simp [T]
    refine ⟨T, ?_, ?_⟩
    · change weylModelForm _ T T = -1
      rw [weylModelForm_apply]
      simpa only [hT] using htt
    · intro v horth hne
      let v' : SpacetimeModel := v
      change weylModelForm _ T v' = 0 at horth
      change 0 < weylModelForm _ v' v'
      rw [weylModelForm_apply] at horth ⊢
      have hvne : (fun i => v'.ofLp (chartIndex i)) ≠ 0 := fun h => hne (by
        change v' = 0
        apply PiLp.ext; intro k
        simpa using congrFun h (chartIndex.symm k))
      exact hpos _ (by simpa only [hT] using horth) hvne

/-- The smooth 4D Lorentzian Kerr metric (`m > 0`, `|a| ≤ m`, covering
non-degenerate Kerr, Schwarzschild `a = 0`, and extremal Kerr `|a| = m`) on
`weylExterior (kerrRod m a)` in signature `(−, +, +, +)`. -/
def kerrLorentzianMetric {m a : ℝ} (hm : 0 < m) (ha : |a| ≤ m) :
    LorentzianMetric I₀ (weylExterior (kerrRod m a)) :=
  weylLorentzianMetric (kerrRod_nonneg m a)
    (kerrOrbitFactor m a) (kerrAxialNorm m a) (kerrDragging m a)
    (by
      intro p hp
      have hS : ContDiffAt ℝ ∞ (kerrSigma m a) p := by unfold kerrSigma kerrRadius; fun_prop
      exact hS.contDiffWithinAt)
    (kerrAxialNorm_contDiffOn hm)
    (kerrDragging_contDiffOn hm ha)
    (fun _ hp => kerrSigma_pos hm (domain_subset_closedDomain _ hp))
    (fun _ hp => kerrAxialNorm_pos hm ha hp)

end
end TruthMines.Core.Geometry.Lorentzian.Ernst.Kerr
