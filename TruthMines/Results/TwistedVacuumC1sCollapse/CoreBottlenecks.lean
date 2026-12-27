module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Basic

/-!
# Core Geometric & Scaling Bottlenecks for Below-Threshold Collapse of Twisted 4D Vacuum $C^{1,s}$ Naked Singularities

Lightweight formal verification of the five algebraic, geometric, differential, and scaling
identities underlying interior ($\hat v < 0$) and exterior ($\hat v \ge 0$) trapped-surface
collapse of the twisted 4D pure-vacuum ($\operatorname{Ric}(g) = 0$) Rodnianski–Shlapentokh-Rothman
$C^{1,s}$ naked singularities across all below-threshold regularities $\alpha < \frac{2\kappa}{1 - 2\kappa}$.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace TruthMines.Results.TwistedVacuumC1sCollapse

open Real Filter Topology

/-! ## 1. Exact Inverse Metric Cancellation in Shlapentokh-Rothman's Glued Chart -/

/-- Shlapentokh-Rothman's lapse-renormalized glued 4D metric matrix (`arXiv:2204.09891`, Lemma 18.6 eq. (679))
in coordinates `(u, vhat, theta^1, theta^2)` with general `2x2` angular metric `(g11, g12, g22)`,
shift `(b1, b2)`, and lapse integrals `(I1, I2, Iu)`. -/
def srGluedMetric4 (g11 g12 g22 b1 b2 I1 I2 Iu : ℝ) : Matrix (Fin 4) (Fin 4) ℝ
  | 0, 0 => -8 * Iu + (b1 * (g11 * b1 + g12 * b2) + b2 * (g12 * b1 + g22 * b2))
  | 0, 1 => -2
  | 0, 2 => -4 * I1 - (g11 * b1 + g12 * b2)
  | 0, 3 => -4 * I2 - (g12 * b1 + g22 * b2)
  | 1, 0 => -2
  | 1, 1 => 0
  | 1, 2 => 0
  | 1, 3 => 0
  | 2, 0 => -4 * I1 - (g11 * b1 + g12 * b2)
  | 2, 1 => 0
  | 2, 2 => g11
  | 2, 3 => g12
  | 3, 0 => -4 * I2 - (g12 * b1 + g22 * b2)
  | 3, 1 => 0
  | 3, 2 => g12
  | 3, 3 => g22

/-- Exact inverse matrix of `srGluedMetric4`, whose `(vhat, vhat)` entry (`(1, 1)`) equals
`2 * (Iu + b1 * I1 + b2 * I2) + 4 * g^{AB} I_A I_B` with zero dependence on `d_{vhat} g_{AB}`. -/
def srGluedMetricInv4 (g11 g12 g22 b1 b2 I1 I2 Iu : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let detG := g11 * g22 - g12 ^ 2
  let gu1 := -4 * I1 - (g11 * b1 + g12 * b2)
  let gu2 := -4 * I2 - (g12 * b1 + g22 * b2)
  let gv1 := (g22 * gu1 - g12 * gu2) / (2 * detG)
  let gv2 := (-g12 * gu1 + g11 * gu2) / (2 * detG)
  let gvvh := 2 * (Iu + b1 * I1 + b2 * I2) +
    4 * (g22 * I1 ^ 2 - 2 * g12 * I1 * I2 + g11 * I2 ^ 2) / detG
  fun i j => match i, j with
  | 0, 0 => 0
  | 0, 1 => -1 / 2
  | 0, 2 => 0
  | 0, 3 => 0
  | 1, 0 => -1 / 2
  | 1, 1 => gvvh
  | 1, 2 => gv1
  | 1, 3 => gv2
  | 2, 0 => 0
  | 2, 1 => gv1
  | 2, 2 => g22 / detG
  | 2, 3 => -g12 / detG
  | 3, 0 => 0
  | 3, 1 => gv2
  | 3, 2 => -g12 / detG
  | 3, 3 => g11 / detG

/-- Exact `4x4` matrix inverse identity confirming that `g^{vhat vhat}` cancels `-|b|^2 + g^{AB} b_A b_B`
identically for arbitrary off-diagonal `g12` and eliminates low-regularity `chi_hat` from the interior
incoming eikonal equation. -/
theorem srGluedMetric4_mul_inv (g11 g12 g22 b1 b2 I1 I2 Iu : ℝ)
    (hdet : g11 * g22 - g12 ^ 2 ≠ 0) :
    srGluedMetric4 g11 g12 g22 b1 b2 I1 I2 Iu *
      srGluedMetricInv4 g11 g12 g22 b1 b2 I1 I2 Iu = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
  · dsimp only [srGluedMetric4, srGluedMetricInv4]
    simp only [Matrix.one_apply, Fin.isValue, zero_ne_one, one_ne_zero, Fin.reduceEq, ↓reduceIte]
    generalize hD : g11 * g22 - g12 ^ 2 = detG at hdet ⊢
    field_simp [hdet]
    try rw [← hD]
    ring

/-! ## 2. Exact Azimuthal-Twist Decoupling & Spacelike Null Frame on Deformed Axisymmetric Cuts -/

/-- General 4D double-null Lorentzian quadratic form `g(X, Y)` in coordinates `(u, v, theta, phi)`
with lapse `Om`, arbitrary `2x2` sphere metric `(h11, h12, h22)` (including `h12 != 0`), and
shift `(bt, bp) = (b^theta, b^phi)`. -/
def doubleNullBilin4 (Om h11 h12 h22 bt bp : ℝ) (X Y : Fin 4 → ℝ) : ℝ :=
  let dthX := X 2 - bt * X 0
  let dphX := X 3 - bp * X 0
  let dthY := Y 2 - bt * Y 0
  let dphY := Y 3 - bp * Y 0
  (-2) * Om ^ 2 * (X 0 * Y 1 + X 1 * Y 0) +
    h11 * dthX * dthY + h12 * (dthX * dphY + dphX * dthY) + h22 * dphX * dphY

/-- Tangent basis vector `E_1 = f'(theta) d_u + d_theta` to the axisymmetric graph cut `S = {v = v0, u = f(theta)}`. -/
def cutTangent1 (fp : ℝ) : Fin 4 → ℝ
  | 0 => fp
  | 1 => 0
  | 2 => 1
  | 3 => 0

/-- Tangent basis vector `E_2 = d_phi` to the axisymmetric graph cut `S = {v = v0, u = f(theta)}`. -/
def cutTangent2 : Fin 4 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1

/-- Exact determinant cancellation: on `S = {v = v0, u = f(theta)}`, every occurrence of the `O(eps)`
azimuthal twist `bp = b^phi` cancels out of `det(gamma)` identically, leaving
`det(gamma) = (h11 * h22 - h12^2) * (1 - bt * fp)^2`. -/
theorem cutInducedMetric_det_eq (Om h11 h12 h22 bt bp fp : ℝ) :
    let g11 := doubleNullBilin4 Om h11 h12 h22 bt bp (cutTangent1 fp) (cutTangent1 fp)
    let g12 := doubleNullBilin4 Om h11 h12 h22 bt bp (cutTangent1 fp) cutTangent2
    let g22 := doubleNullBilin4 Om h11 h12 h22 bt bp cutTangent2 cutTangent2
    g11 * g22 - g12 ^ 2 = (h11 * h22 - h12 ^ 2) * (1 - bt * fp) ^ 2 := by
  dsimp [doubleNullBilin4, cutTangent1, cutTangent2]
  ring

/-- Strict Riemannian positive-definiteness (spacelikeness) of `S = {v = v0, u = f(theta)}`
for arbitrarily large azimuthal twist `bp = b^phi`, provided `h` is positive-definite and `1 - bt * fp != 0`. -/
theorem cutInducedMetric_posDef (Om h11 h12 h22 bt bp fp : ℝ)
    (hh22 : 0 < h22) (hdet : 0 < h11 * h22 - h12 ^ 2) (hbt : 1 - bt * fp ≠ 0) :
    let g11 := doubleNullBilin4 Om h11 h12 h22 bt bp (cutTangent1 fp) (cutTangent1 fp)
    let g12 := doubleNullBilin4 Om h11 h12 h22 bt bp (cutTangent1 fp) cutTangent2
    let g22 := doubleNullBilin4 Om h11 h12 h22 bt bp cutTangent2 cutTangent2
    0 < g11 ∧ 0 < g22 ∧ 0 < g11 * g22 - g12 ^ 2 := by
  have hdet_pos : 0 < (h11 * h22 - h12 ^ 2) * (1 - bt * fp) ^ 2 :=
    mul_pos hdet (sq_pos_of_ne_zero hbt)
  have hg22 : doubleNullBilin4 Om h11 h12 h22 bt bp cutTangent2 cutTangent2 = h22 := by
    dsimp [doubleNullBilin4, cutTangent2]
    ring
  have hdet_eq := cutInducedMetric_det_eq Om h11 h12 h22 bt bp fp
  refine ⟨?_, ?_, ?_⟩
  · by_contra hle
    have hle' :
        doubleNullBilin4 Om h11 h12 h22 bt bp (cutTangent1 fp) (cutTangent1 fp) ≤ 0 :=
      not_lt.mp hle
    have h1 :
        doubleNullBilin4 Om h11 h12 h22 bt bp (cutTangent1 fp) (cutTangent1 fp) *
          doubleNullBilin4 Om h11 h12 h22 bt bp cutTangent2 cutTangent2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle' (by linarith)
    have h2 : 0 ≤ doubleNullBilin4 Om h11 h12 h22 bt bp (cutTangent1 fp) cutTangent2 ^ 2 :=
      sq_nonneg _
    linarith
  · linarith
  · linarith

/-- Exact future-directed ingoing and outgoing null normals `(e3_S, e4_S)` to the deformed cut `S`. -/
def cutNullNormal3 (Om bt bp : ℝ) : Fin 4 → ℝ
  | 0 => 1 / Om
  | 1 => 0
  | 2 => bt / Om
  | 3 => bp / Om

def cutNullNormal4Base (Om : ℝ) : Fin 4 → ℝ
  | 0 => 0
  | 1 => 1 / Om
  | 2 => 0
  | 3 => 0

def cutNullNormal4 (Om h11 h12 h22 bt bp fp : ℝ) : Fin 4 → ℝ :=
  let detGam := (h11 * h22 - h12 ^ 2) * (1 - bt * fp) ^ 2
  let gam12 := (1 - bt * fp) * h12 - bp * fp * h22
  let gam11Inv := h22 / detGam
  let gam12Inv := -gam12 / detGam
  let c1 := 2 * Om * fp * gam11Inv
  let c2 := 2 * Om * fp * gam12Inv
  let alpha := -Om ^ 2 * fp ^ 2 * gam11Inv
  fun i => alpha * cutNullNormal3 Om bt bp i + cutNullNormal4Base Om i +
    c1 * cutTangent1 fp i + c2 * cutTangent2 i

/-- Exact nullity, orthogonality to `TS`, and cross-normalization `g(e3_S, e4_S) = -2`
for general twisted 4D double-null metrics with `h12 != 0` and `bp != 0`. -/
theorem cutNullNormals_valid (Om h11 h12 h22 bt bp fp : ℝ)
    (hOm : Om ≠ 0) (hdet : h11 * h22 - h12 ^ 2 ≠ 0) (hbt : 1 - bt * fp ≠ 0) :
    let e3 := cutNullNormal3 Om bt bp
    let e4 := cutNullNormal4 Om h11 h12 h22 bt bp fp
    doubleNullBilin4 Om h11 h12 h22 bt bp e3 e3 = 0 ∧
    doubleNullBilin4 Om h11 h12 h22 bt bp e4 e4 = 0 ∧
    doubleNullBilin4 Om h11 h12 h22 bt bp e3 (cutTangent1 fp) = 0 ∧
    doubleNullBilin4 Om h11 h12 h22 bt bp e3 cutTangent2 = 0 ∧
    doubleNullBilin4 Om h11 h12 h22 bt bp e4 (cutTangent1 fp) = 0 ∧
    doubleNullBilin4 Om h11 h12 h22 bt bp e4 cutTangent2 = 0 ∧
    doubleNullBilin4 Om h11 h12 h22 bt bp e3 e4 = -2 := by
  have hdetGam : (h11 * h22 - h12 ^ 2) * (1 - bt * fp) ^ 2 ≠ 0 :=
    mul_ne_zero hdet (pow_ne_zero 2 hbt)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp only [doubleNullBilin4, cutNullNormal3, cutNullNormal4Base, cutNullNormal4,
      cutTangent1, cutTangent2]
    generalize hDG : (h11 * h22 - h12 ^ 2) * (1 - bt * fp) ^ 2 = detGam at hdetGam ⊢
    field_simp [hOm, hdetGam]
    try rw [← hDG]
    ring

/-! ## 3. Exact Polarization-Rotation Invariance Under Azimuthal Twist -/

/-- Along twisted incoming null generators, the `O(eps)` azimuthal shift rotates electric/magnetic
quadrupole shear components `(P, Q)` skew-symmetrically at rate `omegaTw(s) = eps * a(theta(s))`,
dropping out identically from the blueshift energy identity `(P^2 + Q^2)' = 4 * kappaEff * (P^2 + Q^2)`. -/
theorem polarizationRotation_hasDerivAt_normSq
    (P Q omegaTw kappaEff : ℝ → ℝ) (s : ℝ)
    (hP : HasDerivAt P (-omegaTw s * Q s + 2 * kappaEff s * P s) s)
    (hQ : HasDerivAt Q (omegaTw s * P s + 2 * kappaEff s * Q s) s) :
    HasDerivAt (fun t => P t ^ 2 + Q t ^ 2) (4 * kappaEff s * (P s ^ 2 + Q s ^ 2)) s := by
  have hP2 : HasDerivAt (fun t => P t ^ 2) (2 * P s * (-omegaTw s * Q s + 2 * kappaEff s * P s)) s := by
    have hmul := hP.mul hP
    simp only [← pow_two] at hmul
    convert hmul using 1
    ring
  have hQ2 : HasDerivAt (fun t => Q t ^ 2) (2 * Q s * (omegaTw s * P s + 2 * kappaEff s * Q s)) s := by
    have hmul := hQ.mul hQ
    simp only [← pow_two] at hmul
    convert hmul using 1
    ring
  convert hP2.add hQ2 using 1
  ring

/-! ## 4. Global `S^2` Double-Trapping Inequality for the `P_2(cos theta)` Cut + Quadrupole Pulse -/

/-- Exact round-sphere Laplacian of the degree-2 Legendre profile `s(theta) = cos^2(theta)` on `(0, pi)`:
`(sin theta)^{-1} d/dtheta (sin theta * s'(theta)) + 1 = 6 sin^2(theta) - 3`. -/
theorem legendreProfile_roundLaplacian_add_one (θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    HasDerivAt (fun t => Real.cos t ^ 2) (-2 * Real.sin θ * Real.cos θ) θ ∧
    HasDerivAt (fun t => Real.sin t * (-2 * Real.sin t * Real.cos t))
      (Real.sin θ * (6 * Real.sin θ ^ 2 - 4)) θ ∧
    (Real.sin θ * (6 * Real.sin θ ^ 2 - 4)) / Real.sin θ + 1 = 6 * Real.sin θ ^ 2 - 3 := by
  refine ⟨?_, ?_, ?_⟩
  · have hc := (Real.hasDerivAt_cos θ).mul (Real.hasDerivAt_cos θ)
    simp only [← pow_two] at hc
    convert hc using 1
    ring
  · have h1 : HasDerivAt (fun t => -2 * Real.sin t ^ 2) (-4 * Real.sin θ * Real.cos θ) θ := by
      have hs0 := (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)
      simp only [← pow_two] at hs0
      have hs := hs0.const_mul (-2)
      convert hs using 1
      ring
    have h2 : HasDerivAt (fun t => (-2 * Real.sin t ^ 2) * Real.cos t)
        ((-4 * Real.sin θ * Real.cos θ) * Real.cos θ + (-2 * Real.sin θ ^ 2) * (-Real.sin θ)) θ :=
      h1.mul (Real.hasDerivAt_cos θ)
    have hfun : (fun t => Real.sin t * (-2 * Real.sin t * Real.cos t)) =
        (fun t => (-2 * Real.sin t ^ 2) * Real.cos t) := by
      ext t; ring
    rw [hfun]
    convert h2 using 1
    have hcos2 : Real.cos θ * Real.cos θ = 1 - Real.sin θ ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [mul_assoc (-4 * Real.sin θ), hcos2]
    ring
  · field_simp [hsin]
    ring

/-- Global negative-definiteness across **all** `theta` on `S^2` (both polar caps where `sin^4 theta = 0`
and the equatorial belt) without case splits: whenever the blueshifted quadrupole focusing amplitude
satisfies `Lambda > 6`, `2 * (Lap_{S^2}(cos^2 theta) + 1) - Lambda * sin^4(theta) <= 36 / Lambda - 6 < 0`,
and for `Lambda >= 12` with error `|err| <= 2` it is strictly `<= -1 < 0` everywhere on `S^2`. -/
theorem legendreQuadrupole_global_trapping (θ Λ err : ℝ) (hΛ : 0 < Λ) :
    (12 * Real.sin θ ^ 2 - 6) - Λ * Real.sin θ ^ 4 =
      -Λ * (Real.sin θ ^ 2 - 6 / Λ) ^ 2 + (36 / Λ - 6) ∧
    (12 ≤ Λ → |err| ≤ 2 → (12 * Real.sin θ ^ 2 - 6) - Λ * Real.sin θ ^ 4 + err ≤ -1) := by
  have hne : Λ ≠ 0 := ne_of_gt hΛ
  have hid : (12 * Real.sin θ ^ 2 - 6) - Λ * Real.sin θ ^ 4 =
      -Λ * (Real.sin θ ^ 2 - 6 / Λ) ^ 2 + (36 / Λ - 6) := by
    field_simp [hne]
    ring
  refine ⟨hid, fun h12 herr => ?_⟩
  rw [hid]
  have hsq : 0 ≤ (Real.sin θ ^ 2 - 6 / Λ) ^ 2 := sq_nonneg _
  have hneg : -Λ * (Real.sin θ ^ 2 - 6 / Λ) ^ 2 ≤ 0 := by nlinarith
  have hdiv : 36 / Λ ≤ 3 := by
    rw [div_le_iff₀ hΛ]
    linarith
  have herr_ub : err ≤ 2 := (abs_le.mp herr).2
  linarith

/-! ## 5. Simultaneous Below-Threshold Norm Decay, Interior Separation & Hyperbolic Smallness -/

/-- Exact exponent compatibility for any `kappa in (0, 1/6)` and any below-threshold Holder exponent
`alpha < 2 * kappa / (1 - 2 * kappa)`:
1. `A_*(delta) * delta^(-alpha) -> 0` as `delta -> 0+` while remaining uniformly equal to `M0` at threshold;
2. Interior pulse support `[-2*delta, -delta]` lies strictly in `(-infty, 0)` with `delta`-independent
   self-similar ratio `|vhat_1| / u_*^(1 - 2*kappa) = 2 * C_trap^(-(1 - 2*kappa))`;
3. Raychaudhuri focusing `delta * A_*^2 * u_*^(-(1 + 2*kappa)) = M_eq` holds identically while the
   quasilinear hyperbolic smallness parameter `delta * u_*^(2*kappa - 1) * M0 = sqrt(M_eq) * C_trap^(-(1 - 6*kappa)/2)`
   tends to `0` as `C_trap -> +infty`. -/
theorem shortPulse_belowThreshold_hierarchy
    (κ α M_eq C_trap δ : ℝ)
    (hκ_pos : 0 < κ) (hκ_ub : κ < 1 / 6)
    (hα : α < 2 * κ / (1 - 2 * κ))
    (hMeq : 0 < M_eq) (hC : 0 < C_trap) (hδ : 0 < δ) :
    let γ_thr := 2 * κ / (1 - 2 * κ)
    let M0 := Real.sqrt M_eq * C_trap ^ ((1 + 2 * κ) / 2)
    let u_star := C_trap * δ ^ (1 / (1 - 2 * κ))
    let A_star := M0 * δ ^ γ_thr
    let vhat_1 := -2 * δ
    -- (1) Strict interior support prior to {vhat = 0}
    (vhat_1 + δ < 0) ∧
    -- (2) Positive Holder gap & decay to 0 as delta -> 0+
    (0 < γ_thr - α ∧ A_star * δ ^ (-α) = M0 * δ ^ (γ_thr - α)) ∧
    -- (3) Exact delta-independent self-similar interior ratio
    (|vhat_1| / (u_star ^ (1 - 2 * κ)) = 2 * C_trap ^ (-(1 - 2 * κ))) ∧
    -- (4) Exact delta-independent Raychaudhuri focusing invariant = M_eq
    (δ * A_star ^ 2 * u_star ^ (-(1 + 2 * κ)) = M_eq) ∧
    -- (5) Exact quasilinear hyperbolic smallness invariant with positive decay exponent (1 - 6*kappa)/2 > 0
    (0 < (1 - 6 * κ) / 2 ∧
      δ * u_star ^ (2 * κ - 1) * M0 = Real.sqrt M_eq * C_trap ^ (-((1 - 6 * κ) / 2))) := by
  have h1m2k : 0 < 1 - 2 * κ := by linarith
  have h1m2k_ne : 1 - 2 * κ ≠ 0 := ne_of_gt h1m2k
  refine ⟨by linarith, ⟨by linarith, ?_⟩, ?_, ?_, ⟨by linarith, ?_⟩⟩
  · rw [mul_assoc, ← Real.rpow_add hδ]
    ring_nf
  · have habs : |-2 * δ| = 2 * δ := by
      rw [abs_of_neg (by linarith)]
      ring
    rw [habs, Real.mul_rpow (le_of_lt hC) (Real.rpow_nonneg (le_of_lt hδ) _),
      ← Real.rpow_mul (le_of_lt hδ)]
    have hexp : 1 / (1 - 2 * κ) * (1 - 2 * κ) = 1 := div_mul_cancel₀ 1 h1m2k_ne
    rw [hexp, Real.rpow_one, mul_div_mul_right 2 _ (ne_of_gt hδ),
      Real.rpow_neg (le_of_lt hC), div_eq_mul_inv]
  · have hM0_sq : (Real.sqrt M_eq * C_trap ^ ((1 + 2 * κ) / 2)) ^ 2 =
        M_eq * C_trap ^ (1 + 2 * κ) := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hMeq), ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hC)]
      congr 2
      norm_num
    rw [mul_pow, hM0_sq, Real.mul_rpow (le_of_lt hC) (Real.rpow_nonneg (le_of_lt hδ) _),
      ← Real.rpow_mul (le_of_lt hδ)]
    have hC_cancel : C_trap ^ (1 + 2 * κ) * C_trap ^ (-(1 + 2 * κ)) = 1 := by
      rw [← Real.rpow_add hC]
      simp
    have hδ_pow : (δ ^ (2 * κ / (1 - 2 * κ))) ^ 2 = δ ^ (4 * κ / (1 - 2 * κ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hδ)]
      congr 1
      ring
    rw [hδ_pow]
    have harrange :
        δ * (M_eq * C_trap ^ (1 + 2 * κ) * δ ^ (4 * κ / (1 - 2 * κ))) *
          (C_trap ^ (-(1 + 2 * κ)) * δ ^ (1 / (1 - 2 * κ) * -(1 + 2 * κ))) =
        M_eq * (C_trap ^ (1 + 2 * κ) * C_trap ^ (-(1 + 2 * κ))) *
          (δ ^ (1 : ℝ) * δ ^ (4 * κ / (1 - 2 * κ)) * δ ^ (1 / (1 - 2 * κ) * -(1 + 2 * κ))) := by
      rw [Real.rpow_one]
      ring
    rw [harrange, hC_cancel, mul_one, ← Real.rpow_add hδ, ← Real.rpow_add hδ]
    have hzero : (1 : ℝ) + 4 * κ / (1 - 2 * κ) + 1 / (1 - 2 * κ) * -(1 + 2 * κ) = 0 := by
      have hfrac : 4 * κ / (1 - 2 * κ) + 1 / (1 - 2 * κ) * -(1 + 2 * κ) =
          -(1 - 2 * κ) / (1 - 2 * κ) := by ring
      rw [add_assoc, hfrac, neg_div, div_self h1m2k_ne]
      ring
    rw [hzero, Real.rpow_zero, mul_one]
  · rw [Real.mul_rpow (le_of_lt hC) (Real.rpow_nonneg (le_of_lt hδ) _),
      ← Real.rpow_mul (le_of_lt hδ)]
    have hexpδ : 1 / (1 - 2 * κ) * (2 * κ - 1) = -1 := by
      have hnum : 1 / (1 - 2 * κ) * (2 * κ - 1) = -(1 - 2 * κ) / (1 - 2 * κ) := by ring
      rw [hnum, neg_div, div_self h1m2k_ne]
    rw [hexpδ]
    have hδ_cancel : δ * δ ^ (-1 : ℝ) = 1 := by
      nth_rw 1 [← Real.rpow_one δ]
      rw [← Real.rpow_add hδ]
      simp
    have harrange :
        δ * (C_trap ^ (2 * κ - 1) * δ ^ (-1 : ℝ)) *
          (Real.sqrt M_eq * C_trap ^ ((1 + 2 * κ) / 2)) =
        Real.sqrt M_eq * (δ * δ ^ (-1 : ℝ)) *
          (C_trap ^ (2 * κ - 1) * C_trap ^ ((1 + 2 * κ) / 2)) := by
      ring
    rw [harrange, hδ_cancel, mul_one, ← Real.rpow_add hC]
    congr 2
    ring

/-! ## 6. Meridional-Drift Pre-Compensated Belt Hierarchy & `O(ε⁻¹)` Horizon-Shear Suppression -/

/-- Exact conservation law of Shlapentokh-Rothman's equatorial meridional drift ODE
`θ'(s) = -ν_eq * cot(θ(s))` on `(0, π)` (`arXiv:2204.09891` Lemma 18.3 eq. `(645)` on `[2γ, π - 2γ]`):
`exp(-ν_eq * s) * cos(θ(s))` has identically zero `s`-derivative, so `cos(θ(s)) = exp(ν_eq * s) * cos(θ(0))`. -/
theorem meridionalDrift_cos_invariance
    (θ : ℝ → ℝ) (ν_eq s : ℝ)
    (hsin : Real.sin (θ s) ≠ 0)
    (hθ : HasDerivAt θ (-ν_eq * (Real.cos (θ s) / Real.sin (θ s))) s) :
    HasDerivAt (fun t => Real.exp (-ν_eq * t) * Real.cos (θ t)) 0 s := by
  have hexp : HasDerivAt (fun t => Real.exp (-ν_eq * t)) (-ν_eq * Real.exp (-ν_eq * s)) s := by
    simpa [mul_comm] using (hasDerivAt_id s |>.const_mul (-ν_eq)).exp
  have hcos : HasDerivAt (fun t => Real.cos (θ t))
      (-Real.sin (θ s) * (-ν_eq * (Real.cos (θ s) / Real.sin (θ s)))) s :=
    (Real.hasDerivAt_cos (θ s)).comp s hθ
  have hprod := hexp.mul hcos
  convert hprod using 1
  field_simp [hsin]
  ring

/-- Pre-compensating a polar-cap-vanishing belt profile along the autonomous horizon shift flow
(with active-belt expansion rate `0 ≤ ν_eq` satisfying `m * ν_eq < 2 * κ` and `2 * κ + 2 * ν_eq ≤ 1`,
and transverse horizon Hölder exponent `0 < s_bg`):
1. Eliminates the `-2κ` polar drift sink (`R_pole ~ δ^(-2β) → ∞`) and bounds the angular-to-hyperbolic
   wave ratio `R(u_abs) = δ * u_abs^(-(1 - 2κ - 2ν_eq)) * u_*^(-2ν_eq)` uniformly across all
   `u_abs ∈ [u_*, 1]` by `C_trap^(-(1 - 2κ))`;
2. Achieves initial `C^{1,α}_{v̂} C^m_{S²}` seminorm decay `A_* * δ^(-α) * u_*^(-m * ν_eq) → 0` across
   the quantified range `α < (2κ - m * ν_eq) / (1 - 2κ)` (recovering `2κ / (1 - 2κ)` at `m = 0` and
   as `ν_eq → 0`);
3. Controls the **scale-normalized** `O(ε⁻¹)` singular background horizon-shear Raychaudhuri
   cross-term `ε⁻¹ * δ * u_*⁻¹ * A_* = (√M_eq / ε) * C_trap^(-(1 - 2κ) / 2)` (independent of `δ`,
   made `≪ 1` by taking `C_trap ≫ (√M_eq / ε)^(2 / (1 - 2κ))` prior to `δ → 0`), while the
   integrated off-horizon `C^{0, s_bg}` meridional shift remainder `(δ / u_*^(1 - 2κ))^s_bg` equals
   `C_trap^(-(1 - 2κ) * s_bg)` uniformly as `δ → 0`. -/
theorem meridionalPrecompensated_shortPulse_hierarchy
    (κ ν_eq s_bg α ε M_eq C_trap δ u_abs : ℝ) (m : ℕ)
    (hκ_pos : 0 < κ) (hκ_ub : κ < 1 / 6)
    (hν_nn : 0 ≤ ν_eq) (hν_ub : 2 * κ + 2 * ν_eq ≤ 1)
    (hs_pos : 0 < s_bg)
    (hmν : (m : ℝ) * ν_eq < 2 * κ)
    (hα : α < (2 * κ - (m : ℝ) * ν_eq) / (1 - 2 * κ))
    (hε : 0 < ε) (hMeq : 0 < M_eq) (hC : 1 < C_trap) (hδ : 0 < δ) :
    let γ_thr := 2 * κ / (1 - 2 * κ)
    let γ_m := (2 * κ - (m : ℝ) * ν_eq) / (1 - 2 * κ)
    let M0 := Real.sqrt M_eq * C_trap ^ ((1 + 2 * κ) / 2)
    let u_star := C_trap * δ ^ (1 / (1 - 2 * κ))
    let A_star := M0 * δ ^ γ_thr
    (u_star ≤ u_abs → u_abs ≤ 1 →
      δ * u_abs ^ (-(1 - 2 * κ - 2 * ν_eq)) * u_star ^ (-2 * ν_eq) ≤
        C_trap ^ (-(1 - 2 * κ))) ∧
    (0 < γ_m ∧ γ_m ≤ γ_thr ∧ 0 < γ_m - α ∧
      0 < M0 * C_trap ^ (-((m : ℝ) * ν_eq)) ∧
      A_star * δ ^ (-α) * u_star ^ (-((m : ℝ) * ν_eq)) =
        (M0 * C_trap ^ (-((m : ℝ) * ν_eq))) * δ ^ (γ_m - α)) ∧
    (0 < (1 - 2 * κ) / 2 ∧
      0 < (Real.sqrt M_eq / ε) * C_trap ^ (-((1 - 2 * κ) / 2)) ∧
      ε⁻¹ * δ * u_star⁻¹ * A_star =
        (Real.sqrt M_eq / ε) * C_trap ^ (-((1 - 2 * κ) / 2)) ∧
      (δ / u_star ^ (1 - 2 * κ)) ^ s_bg < 1 ∧
      (δ / u_star ^ (1 - 2 * κ)) ^ s_bg =
        C_trap ^ (-((1 - 2 * κ) * s_bg))) := by
  have hC_pos : 0 < C_trap := lt_trans zero_lt_one hC
  have h1m2k : 0 < 1 - 2 * κ := by linarith
  have h1m2k_ne : 1 - 2 * κ ≠ 0 := ne_of_gt h1m2k
  have hu_star_pos : 0 < C_trap * δ ^ (1 / (1 - 2 * κ)) :=
    mul_pos hC_pos (Real.rpow_pos_of_pos hδ _)
  have hM0_pos : 0 < Real.sqrt M_eq * C_trap ^ ((1 + 2 * κ) / 2) :=
    mul_pos (Real.sqrt_pos.mpr hMeq) (Real.rpow_pos_of_pos hC_pos _)
  have hγm_pos : 0 < (2 * κ - (m : ℝ) * ν_eq) / (1 - 2 * κ) :=
    div_pos (by linarith) h1m2k
  have hγm_le : (2 * κ - (m : ℝ) * ν_eq) / (1 - 2 * κ) ≤ 2 * κ / (1 - 2 * κ) := by
    have hmn_nn : 0 ≤ (m : ℝ) * ν_eq := mul_nonneg (Nat.cast_nonneg m) hν_nn
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1m2k)
  have hratio_eq :
      δ / (C_trap * δ ^ (1 / (1 - 2 * κ))) ^ (1 - 2 * κ) = C_trap ^ (-(1 - 2 * κ)) := by
    rw [Real.mul_rpow (le_of_lt hC_pos) (Real.rpow_nonneg (le_of_lt hδ) _),
      ← Real.rpow_mul (le_of_lt hδ)]
    have hexp1 : 1 / (1 - 2 * κ) * (1 - 2 * κ) = 1 := one_div_mul_cancel h1m2k_ne
    rw [hexp1, Real.rpow_one, Real.rpow_neg (le_of_lt hC_pos)]
    have hCp_ne : C_trap ^ (1 - 2 * κ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hC_pos _)
    field_simp [ne_of_gt hδ, hCp_ne]
  refine ⟨?_, ⟨hγm_pos, hγm_le, by linarith,
    mul_pos hM0_pos (Real.rpow_pos_of_pos hC_pos _), ?_⟩,
    ⟨by linarith,
     mul_pos (div_pos (Real.sqrt_pos.mpr hMeq) hε) (Real.rpow_pos_of_pos hC_pos _),
     ?_, ?_, ?_⟩⟩
  · intro hu_lb _hu_ub
    have hexp_nn : 0 ≤ 1 - 2 * κ - 2 * ν_eq := by linarith
    have hu_abs_pos : 0 < u_abs := lt_of_lt_of_le hu_star_pos hu_lb
    have hpow_le : u_abs ^ (-(1 - 2 * κ - 2 * ν_eq)) ≤
        (C_trap * δ ^ (1 / (1 - 2 * κ))) ^ (-(1 - 2 * κ - 2 * ν_eq)) := by
      rw [Real.rpow_neg (le_of_lt hu_abs_pos), Real.rpow_neg (le_of_lt hu_star_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hu_star_pos _)
        (Real.rpow_le_rpow (le_of_lt hu_star_pos) hu_lb hexp_nn)
    have hstep1 :
        δ * u_abs ^ (-(1 - 2 * κ - 2 * ν_eq)) *
          (C_trap * δ ^ (1 / (1 - 2 * κ))) ^ (-2 * ν_eq) ≤
        δ * (C_trap * δ ^ (1 / (1 - 2 * κ))) ^ (-(1 - 2 * κ - 2 * ν_eq)) *
          (C_trap * δ ^ (1 / (1 - 2 * κ))) ^ (-2 * ν_eq) := by
      have hpos_r : 0 ≤ (C_trap * δ ^ (1 / (1 - 2 * κ))) ^ (-2 * ν_eq) :=
        Real.rpow_nonneg (le_of_lt hu_star_pos) _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hδ)) hpos_r
    have hcomb :
        δ * (C_trap * δ ^ (1 / (1 - 2 * κ))) ^ (-(1 - 2 * κ - 2 * ν_eq)) *
          (C_trap * δ ^ (1 / (1 - 2 * κ))) ^ (-2 * ν_eq) =
        C_trap ^ (-(1 - 2 * κ)) := by
      rw [mul_assoc, ← Real.rpow_add hu_star_pos]
      have hsum : -(1 - 2 * κ - 2 * ν_eq) + -2 * ν_eq = -(1 - 2 * κ) := by ring
      rw [hsum, Real.mul_rpow (le_of_lt hC_pos) (Real.rpow_nonneg (le_of_lt hδ) _),
        ← Real.rpow_mul (le_of_lt hδ)]
      have hexpδ : 1 / (1 - 2 * κ) * -(1 - 2 * κ) = -1 := by
        have hn : 1 / (1 - 2 * κ) * -(1 - 2 * κ) = -(1 - 2 * κ) / (1 - 2 * κ) := by ring
        rw [hn, neg_div, div_self h1m2k_ne]
      rw [hexpδ]
      have hδ_cancel : δ * δ ^ (-1 : ℝ) = 1 := by
        nth_rw 1 [← Real.rpow_one δ]
        rw [← Real.rpow_add hδ]
        simp
      calc δ * (C_trap ^ (-(1 - 2 * κ)) * δ ^ (-1 : ℝ))
          = C_trap ^ (-(1 - 2 * κ)) * (δ * δ ^ (-1 : ℝ)) := by ring
        _ = C_trap ^ (-(1 - 2 * κ)) := by rw [hδ_cancel, mul_one]
    exact hstep1.trans_eq hcomb
  · rw [Real.mul_rpow (le_of_lt hC_pos) (Real.rpow_nonneg (le_of_lt hδ) _),
      ← Real.rpow_mul (le_of_lt hδ)]
    calc (Real.sqrt M_eq * C_trap ^ ((1 + 2 * κ) / 2)) * δ ^ (2 * κ / (1 - 2 * κ)) * δ ^ (-α) *
          (C_trap ^ (-((m : ℝ) * ν_eq)) * δ ^ (1 / (1 - 2 * κ) * -((m : ℝ) * ν_eq)))
        = (Real.sqrt M_eq * C_trap ^ ((1 + 2 * κ) / 2) * C_trap ^ (-((m : ℝ) * ν_eq))) *
          (δ ^ (2 * κ / (1 - 2 * κ)) * δ ^ (-α) * δ ^ (1 / (1 - 2 * κ) * -((m : ℝ) * ν_eq))) := by
            ring
      _ = (Real.sqrt M_eq * C_trap ^ ((1 + 2 * κ) / 2) * C_trap ^ (-((m : ℝ) * ν_eq))) *
          δ ^ ((2 * κ - (m : ℝ) * ν_eq) / (1 - 2 * κ) - α) := by
            rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
            congr 2
            ring
  · rw [mul_inv, ← Real.rpow_neg_one C_trap, ← Real.rpow_neg (le_of_lt hδ)]
    have hδ_zero : δ ^ (1 : ℝ) * δ ^ (-(1 / (1 - 2 * κ))) * δ ^ (2 * κ / (1 - 2 * κ)) = 1 := by
      rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
      have hexp0 : (1 : ℝ) + -(1 / (1 - 2 * κ)) + 2 * κ / (1 - 2 * κ) = 0 := by
        field_simp [h1m2k_ne]
        ring
      rw [hexp0, Real.rpow_zero]
    calc ε⁻¹ * δ * (C_trap ^ (-1 : ℝ) * δ ^ (-(1 / (1 - 2 * κ)))) *
          (Real.sqrt M_eq * C_trap ^ ((1 + 2 * κ) / 2) * δ ^ (2 * κ / (1 - 2 * κ)))
        = (Real.sqrt M_eq / ε) * (C_trap ^ (-1 : ℝ) * C_trap ^ ((1 + 2 * κ) / 2)) *
          (δ ^ (1 : ℝ) * δ ^ (-(1 / (1 - 2 * κ))) * δ ^ (2 * κ / (1 - 2 * κ))) := by
            rw [Real.rpow_one, div_eq_mul_inv]
            ring
      _ = (Real.sqrt M_eq / ε) * C_trap ^ (-((1 - 2 * κ) / 2)) := by
            rw [hδ_zero, mul_one, ← Real.rpow_add hC_pos]
            congr 2
            ring
  · rw [hratio_eq, ← Real.rpow_mul (le_of_lt hC_pos)]
    have hneg : -(1 - 2 * κ) * s_bg < 0 := by nlinarith
    exact Real.rpow_lt_one_of_one_lt_of_neg hC hneg
  · rw [hratio_eq, ← Real.rpow_mul (le_of_lt hC_pos)]
    congr 1
    ring

/-! ## 7. Exact `2×2` Incoming-Shear Cancellation & `div b = ν_eq`-Corrected Threshold Hierarchy -/

/-- Exact `2×2` trace-free algebraic cancellation of incoming shear `χ̲̂`: for any invertible
symmetric `2×2` screen metric `G = [[g11, g12], [g12, g22]]`, any symmetric `2×2` incoming second
fundamental form `Chibar = [[cb11, cb12], [cb12, cb22]]`, and any symmetric `G`-trace-free `2×2`
tensor `K = [[k11, k12], [k12, k22]]` (`g22 * k11 - 2 * g12 * k12 + g11 * k22 = 0`), contracting
`Chibar` against `K ⊗ K` via `G⁻¹` depends **solely** on the trace `θ_3 = tr(G⁻¹ Chibar)` and equals
`(1/2) * θ_3 * |K|²_G` identically (zero incoming-shear `χ̲̂` cross-term). -/
theorem traceFree2_incomingShear_contraction_eq
    (g11 g12 g22 cb11 cb12 cb22 k11 k12 k22 : ℝ)
    (hdet : g11 * g22 - g12 ^ 2 ≠ 0)
    (htf : g22 * k11 - 2 * g12 * k12 + g11 * k22 = 0) :
    let detG := g11 * g22 - g12 ^ 2
    let Ginv : Fin 2 → Fin 2 → ℝ
      | 0, 0 => g22 / detG
      | 0, 1 => -g12 / detG
      | 1, 0 => -g12 / detG
      | 1, 1 => g11 / detG
    let Cb : Fin 2 → Fin 2 → ℝ
      | 0, 0 => cb11
      | 0, 1 => cb12
      | 1, 0 => cb12
      | 1, 1 => cb22
    let K : Fin 2 → Fin 2 → ℝ
      | 0, 0 => k11
      | 0, 1 => k12
      | 1, 0 => k12
      | 1, 1 => k22
    let θ3 := ∑ A : Fin 2, ∑ B : Fin 2, Ginv A B * Cb B A
    let KnormSq := ∑ A : Fin 2, ∑ B : Fin 2, ∑ C : Fin 2, ∑ D : Fin 2,
      Ginv A C * Ginv B D * K A B * K C D
    (∑ A : Fin 2, ∑ B : Fin 2, ∑ C : Fin 2, ∑ D : Fin 2, ∑ E : Fin 2, ∑ F : Fin 2,
      Ginv A E * Cb E F * Ginv F C * Ginv B D * K A B * K C D) =
      ((1 : ℝ) / 2) * θ3 * KnormSq := by
  dsimp only
  simp only [Fin.sum_univ_two, Fin.isValue]
  have hpoly :
      2 * ((g22 * cb11 - g12 * cb12) * g22 + (g22 * cb12 - g12 * cb22) * (-g12)) *
          (g22 * k11 * k11 + (-g12) * k11 * k12 + (-g12) * k12 * k11 + g11 * k12 * k12) +
      2 * ((g22 * cb11 - g12 * cb12) * (-g12) + (g22 * cb12 - g12 * cb22) * g11) *
          (g22 * k11 * k12 + (-g12) * k11 * k22 + (-g12) * k12 * k12 + g11 * k12 * k22) +
      2 * (((-g12) * cb11 + g11 * cb12) * g22 + ((-g12) * cb12 + g11 * cb22) * (-g12)) *
          (g22 * k12 * k11 + (-g12) * k12 * k12 + (-g12) * k22 * k11 + g11 * k22 * k12) +
      2 * (((-g12) * cb11 + g11 * cb12) * (-g12) + ((-g12) * cb12 + g11 * cb22) * g11) *
          (g22 * k12 * k12 + (-g12) * k12 * k22 + (-g12) * k22 * k12 + g11 * k22 * k22) =
      (g22 * cb11 - 2 * g12 * cb12 + g11 * cb22) *
        (g22 ^ 2 * k11 ^ 2 - 4 * g22 * g12 * k11 * k12 + 2 * g12 ^ 2 * k11 * k22 +
          2 * (g11 * g22 + g12 ^ 2) * k12 ^ 2 - 4 * g11 * g12 * k12 * k22 + g11 ^ 2 * k22 ^ 2) := by
    linear_combination
      (-cb11 * g11 * g22 * k22 + 2 * cb11 * g12 ^ 2 * k22 - 2 * cb11 * g12 * g22 * k12 +
       cb11 * g22 ^ 2 * k11 - 2 * cb12 * g11 * g12 * k22 + 4 * cb12 * g11 * g22 * k12 -
       2 * cb12 * g12 * g22 * k11 + cb22 * g11 ^ 2 * k22 - 2 * cb22 * g11 * g12 * k12 -
       cb22 * g11 * g22 * k11 + 2 * cb22 * g12 ^ 2 * k11) * htf
  generalize hD : g11 * g22 - g12 ^ 2 = detG at hdet ⊢
  field_simp [hdet]
  linarith [hpoly]

/-- Exact `div_{S²}((-u) b) = +ν_eq`-corrected threshold hierarchy and zero-mean-free Cauchy–Schwarz
`O(ε⁻¹)` horizon-shear suppression (`arXiv:1912.08478` Lemma 3.2 eqs. `(3.6)` & `(3.9)–(3.10)`,
`arXiv:2204.09891` Lemma 18.3 eqs. `(644)–(645)`):
1. Incorporating `(-u)(-θ_3) = 2 - ν_eq` on the active belt `[2γ_SR, π - 2γ_SR]` shifts the
   integrated pulse energy invariant to `δ * A_*^2 * u_*^(-(1 + 2κ - ν_eq)) = M_eq` and yields
   `C^{1,α}_{v̂} C^m_{S²}` decay `A_* * δ^(-α) * u_*^(-m * ν_eq) = (M0 * C_trap^(-m * ν_eq)) * δ^(γ_m - α)`
   across `0 ≤ α < γ_m := (2κ - (m + 1/2) ν_eq) / (1 - 2κ)`;
2. At `m = 0`, the initial `C²_{S²}` screen perturbation `δ * A_* * u_*^(-2 * ν_eq)` scales with
   positive exponent `(1 - (5/2) * ν_eq) / (1 - 2κ) > 0` and tends to `0` as `δ → 0+`;
3. Without any covariant zero-mean condition on outgoing shear, the Cauchy–Schwarz cross-term bound
   `ε⁻¹ * √(δ / u_*^(1 - 2κ)) * √(δ * A_*^2 * u_*^(-(1 + 2κ - ν_eq)))` equals
   `(√M_eq / ε) * C_trap^(-(1 - 2κ) / 2)`, strictly independent of both `δ` and `ν_eq`. -/
theorem meridionalPrecompensated_divCorrected_hierarchy
    (κ ν_eq α ε M_eq C_trap δ : ℝ) (m : ℕ)
    (_hκ_pos : 0 < κ) (hκ_ub : κ < 1 / 6)
    (_hν_nn : 0 ≤ ν_eq) (hν_c2 : (5 / 2 : ℝ) * ν_eq < 1)
    (hmν : ((m : ℝ) + 1 / 2) * ν_eq < 2 * κ)
    (hα : α < (2 * κ - ((m : ℝ) + 1 / 2) * ν_eq) / (1 - 2 * κ))
    (_hε : 0 < ε) (hMeq : 0 < M_eq) (hC : 1 < C_trap) (hδ : 0 < δ) :
    let γ_m := (2 * κ - ((m : ℝ) + 1 / 2) * ν_eq) / (1 - 2 * κ)
    let γ_0 := (2 * κ - (1 / 2 : ℝ) * ν_eq) / (1 - 2 * κ)
    let M0 := Real.sqrt M_eq * C_trap ^ ((1 + 2 * κ - ν_eq) / 2)
    let u_star := C_trap * δ ^ (1 / (1 - 2 * κ))
    let A_star := M0 * δ ^ γ_0
    (0 < γ_m ∧ 0 < γ_m - α ∧
      δ * A_star ^ 2 * u_star ^ (-(1 + 2 * κ - ν_eq)) = M_eq ∧
      A_star * δ ^ (-α) * u_star ^ (-((m : ℝ) * ν_eq)) =
        (M0 * C_trap ^ (-((m : ℝ) * ν_eq))) * δ ^ (γ_m - α)) ∧
    (0 < (1 - (5 / 2 : ℝ) * ν_eq) / (1 - 2 * κ) ∧
      δ * A_star * u_star ^ (-2 * ν_eq) =
        (M0 * C_trap ^ (-2 * ν_eq)) * δ ^ ((1 - (5 / 2 : ℝ) * ν_eq) / (1 - 2 * κ))) ∧
    (ε⁻¹ * Real.sqrt (δ / u_star ^ (1 - 2 * κ)) *
        Real.sqrt (δ * A_star ^ 2 * u_star ^ (-(1 + 2 * κ - ν_eq))) =
      (Real.sqrt M_eq / ε) * C_trap ^ (-((1 - 2 * κ) / 2))) := by
  have hC_pos : 0 < C_trap := lt_trans zero_lt_one hC
  have h1m2k : 0 < 1 - 2 * κ := by linarith
  have h1m2k_ne : 1 - 2 * κ ≠ 0 := ne_of_gt h1m2k
  have hγm_pos : 0 < (2 * κ - ((m : ℝ) + 1 / 2) * ν_eq) / (1 - 2 * κ) :=
    div_pos (by linarith) h1m2k
  have hratio_eq :
      δ / (C_trap * δ ^ (1 / (1 - 2 * κ))) ^ (1 - 2 * κ) = C_trap ^ (-(1 - 2 * κ)) := by
    rw [Real.mul_rpow (le_of_lt hC_pos) (Real.rpow_nonneg (le_of_lt hδ) _),
      ← Real.rpow_mul (le_of_lt hδ)]
    have hexp1 : 1 / (1 - 2 * κ) * (1 - 2 * κ) = 1 := one_div_mul_cancel h1m2k_ne
    rw [hexp1, Real.rpow_one, Real.rpow_neg (le_of_lt hC_pos)]
    have hCp_ne : C_trap ^ (1 - 2 * κ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hC_pos _)
    field_simp [ne_of_gt hδ, hCp_ne]
  have hfocus_eq :
      δ * (Real.sqrt M_eq * C_trap ^ ((1 + 2 * κ - ν_eq) / 2) *
            δ ^ ((2 * κ - (1 / 2 : ℝ) * ν_eq) / (1 - 2 * κ))) ^ 2 *
          (C_trap * δ ^ (1 / (1 - 2 * κ))) ^ (-(1 + 2 * κ - ν_eq)) = M_eq := by
    have hM0_sq :
        (Real.sqrt M_eq * C_trap ^ ((1 + 2 * κ - ν_eq) / 2)) ^ 2 =
          M_eq * C_trap ^ (1 + 2 * κ - ν_eq) := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hMeq), ← Real.rpow_natCast,
        ← Real.rpow_mul (le_of_lt hC_pos)]
      congr 2
      norm_num
    rw [mul_pow, hM0_sq, Real.mul_rpow (le_of_lt hC_pos) (Real.rpow_nonneg (le_of_lt hδ) _),
      ← Real.rpow_mul (le_of_lt hδ), ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hδ)]
    have hC_cancel : C_trap ^ (1 + 2 * κ - ν_eq) * C_trap ^ (-(1 + 2 * κ - ν_eq)) = 1 := by
      rw [← Real.rpow_add hC_pos]
      simp
    calc δ * (M_eq * C_trap ^ (1 + 2 * κ - ν_eq) *
            δ ^ ((2 * κ - (1 / 2 : ℝ) * ν_eq) / (1 - 2 * κ) * ((2 : ℕ) : ℝ))) *
          (C_trap ^ (-(1 + 2 * κ - ν_eq)) * δ ^ (1 / (1 - 2 * κ) * -(1 + 2 * κ - ν_eq)))
        = M_eq * (C_trap ^ (1 + 2 * κ - ν_eq) * C_trap ^ (-(1 + 2 * κ - ν_eq))) *
          (δ ^ (1 : ℝ) * δ ^ ((2 * κ - (1 / 2 : ℝ) * ν_eq) / (1 - 2 * κ) * ((2 : ℕ) : ℝ)) *
            δ ^ (1 / (1 - 2 * κ) * -(1 + 2 * κ - ν_eq))) := by
              rw [Real.rpow_one]
              ring
      _ = M_eq := by
          rw [hC_cancel, mul_one, ← Real.rpow_add hδ, ← Real.rpow_add hδ]
          have hexp0 :
              (1 : ℝ) + (2 * κ - (1 / 2 : ℝ) * ν_eq) / (1 - 2 * κ) * ((2 : ℕ) : ℝ) +
                1 / (1 - 2 * κ) * -(1 + 2 * κ - ν_eq) = 0 := by
            push_cast
            field_simp [h1m2k_ne]
            ring
          rw [hexp0, Real.rpow_zero, mul_one]
  refine ⟨⟨hγm_pos, by linarith, hfocus_eq, ?_⟩, ⟨div_pos (by linarith) h1m2k, ?_⟩, ?_⟩
  · rw [Real.mul_rpow (le_of_lt hC_pos) (Real.rpow_nonneg (le_of_lt hδ) _),
      ← Real.rpow_mul (le_of_lt hδ)]
    calc Real.sqrt M_eq * C_trap ^ ((1 + 2 * κ - ν_eq) / 2) *
          δ ^ ((2 * κ - (1 / 2 : ℝ) * ν_eq) / (1 - 2 * κ)) * δ ^ (-α) *
          (C_trap ^ (-((m : ℝ) * ν_eq)) * δ ^ (1 / (1 - 2 * κ) * -((m : ℝ) * ν_eq)))
        = (Real.sqrt M_eq * C_trap ^ ((1 + 2 * κ - ν_eq) / 2) * C_trap ^ (-((m : ℝ) * ν_eq))) *
          (δ ^ ((2 * κ - (1 / 2 : ℝ) * ν_eq) / (1 - 2 * κ)) * δ ^ (-α) *
            δ ^ (1 / (1 - 2 * κ) * -((m : ℝ) * ν_eq))) := by
              ring
      _ = (Real.sqrt M_eq * C_trap ^ ((1 + 2 * κ - ν_eq) / 2) * C_trap ^ (-((m : ℝ) * ν_eq))) *
          δ ^ ((2 * κ - ((m : ℝ) + 1 / 2) * ν_eq) / (1 - 2 * κ) - α) := by
            rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
            congr 2
            field_simp [h1m2k_ne]
            ring
  · rw [Real.mul_rpow (le_of_lt hC_pos) (Real.rpow_nonneg (le_of_lt hδ) _),
      ← Real.rpow_mul (le_of_lt hδ)]
    calc δ * (Real.sqrt M_eq * C_trap ^ ((1 + 2 * κ - ν_eq) / 2) *
            δ ^ ((2 * κ - (1 / 2 : ℝ) * ν_eq) / (1 - 2 * κ))) *
          (C_trap ^ (-2 * ν_eq) * δ ^ (1 / (1 - 2 * κ) * (-2 * ν_eq)))
        = (Real.sqrt M_eq * C_trap ^ ((1 + 2 * κ - ν_eq) / 2) * C_trap ^ (-2 * ν_eq)) *
          (δ ^ (1 : ℝ) * δ ^ ((2 * κ - (1 / 2 : ℝ) * ν_eq) / (1 - 2 * κ)) *
            δ ^ (1 / (1 - 2 * κ) * (-2 * ν_eq))) := by
              rw [Real.rpow_one]
              ring
      _ = (Real.sqrt M_eq * C_trap ^ ((1 + 2 * κ - ν_eq) / 2) * C_trap ^ (-2 * ν_eq)) *
          δ ^ ((1 - (5 / 2 : ℝ) * ν_eq) / (1 - 2 * κ)) := by
            rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
            congr 2
            field_simp [h1m2k_ne]
            ring
  · rw [hratio_eq, hfocus_eq]
    have hsqrt_C :
        Real.sqrt (C_trap ^ (-(1 - 2 * κ))) = C_trap ^ (-((1 - 2 * κ) / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hC_pos)]
      congr 1
      ring
    rw [hsqrt_C, div_eq_mul_inv]
    ring

end TruthMines.Results.TwistedVacuumC1sCollapse
