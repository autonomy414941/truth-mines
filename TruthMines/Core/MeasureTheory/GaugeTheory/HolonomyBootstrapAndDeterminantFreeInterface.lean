module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import TruthMines.Core.MeasureTheory.GaugeTheory.BoundaryPinningAndTwoCutSwitch

/-!
# Small-Period Flat-Holonomy Audit, Determinant-Free Block-Spin RG Core, and Terminal-Gate Interface

This module formalizes the mathematical and structural junction between the determinant-free 4D
`SU(2)` block-spin RG closure (`determinant-free-pinned-rg-b376-and-holonomy-bootstrap.md`,
`b₀ = 376` for `L ≥ 10000` and `b₀ = 4300` across all even periodic tori `L ≥ 2`), the Gear ③
boundary-pinned collar-shielding / matched-aspect `(SSB)` bridge
(`CommonBoxVariationalAndCollarShielding.lean`, `BoundaryPinningAndTwoCutSwitch.lean`), and the
`[1.04, 20.87]` multi-regime pair-step / terminal-gate ledger
(`pair-step-two-stage-cap-and-convex-closure.md` §5, `RT-63`–`RT-65`):

1. **Small-Period Torus Flat Commuting `U(1)_a` Holonomy Family, Symmetry Breaking & Matched-Aspect
   Scale Junction (`determinant-free-pinned-rg-b376-and-holonomy-bootstrap.md` §8)**:
   Constructs on every 4D torus `L : Fin 4 → ℕ` (`[∀ μ, NeZero (L μ)]`) the exact 4-parameter
   spatially uniform flat `U(1)_a` family `flatHolonomyConfig L a θ : GaugeConfig 2 L` directly on
   `Lattice4DWilson`, proving `plaquetteHolonomy = 1` on every plaquette (zero defect `0 ≤ δ_V` for
   all `δ_V ≥ 0`, including `10^{-200}`), `wilsonAction = 0`, `boltzmannWeight = 1`, arbitrary
   Polyakov loop half-traces `cos(θ_μ / 2) ∈ [-1, 1]`, exact 2-link dyadic fine lift from `2 • L`,
   and explicit `SU(2) → U(1)_a` conjugation symmetry breaking whenever `sin(θ_μ / (2 L_μ)) ≠ 0`.
   Proves the exact matched-aspect dyadic scale junction:
   `(∀ μ, 10000 ≤ matchedShort4D (2^j) μ) ↔ 12 ≤ j` and
   `(∀ μ, 10000 ≤ matchedLong4D (2^j) μ) ↔ 12 ≤ j` (`3 · 2¹² = 12288 > 10000` vs
   `3 · 2¹¹ = 6144 < 10000`), showing that Theorem A (`b₀ = 376`) covers the entire UV `[376, ∞)`
   matched-aspect trajectory (`j ≥ 1456 ≫ 12`) without paying `376 → 4300`, while `1 ≤ j ≤ 11` is
   even-periodic (`L_μ ≥ 6 ≥ 2`) and `j = 0` (`3 × 4³` vs `6 × 4³`) has odd short temporal period
   `L₀ = 3`.

2. **Exact Global Pin Decomposition & Determinant-Free Quaternion Word Angle Criterion
   (`determinant-free-pinned-rg-b376-and-holonomy-bootstrap.md` §2.1–2.2, Eqs. 2.1 & 3.5)**:
   Proves the unit-vector chord surplus `‖A + h‖ - ⟪A, A + h⟫_ℝ ≥ 0` and exact orthogonal-projection
   second-variation cancellation `-8 ⟪A', h'⟫ + 2 ‖Π_{N^⊥}(A' + h')‖² = 2 ‖Π_{N^⊥}(A' - h')‖² -
   8 ⟪N, A'⟫ ⟪N, h'⟫` (`Eq. 2.1`), together with a completely determinant-free cotangent-addition
   telescoping sum-of-squares proof of the quaternion-word Hessian criterion (`Eq. 3.5`):
   `arctan(p / L) + ∑ᵢ arctan(p / (mᵢ - α p - μ)) < π ⟹ Q(v) ≥ μ ∑ᵢ ‖vᵢ‖²` on `ℂⁿ` and `(ℝ³)ⁿ`,
   plus rational certificates for the verified angle sums `3.1233 < π` and `3.1140 < π`.

3. **Knothe–Rosenblatt Determinant-Free Log-Partition Comparison & Full-Group `SU(2)` External
   Rotation Minimization (`determinant-free-pinned-rg-b376-and-holonomy-bootstrap.md` §2.3,
   Eqs. 5.1 & 6.3)**:
   Proves `log(Z₁ / Z₀) ≤ 𝔼_{ν₀}[R]` with zero Gaussian/Hadamard determinant factors via
   `∑ₖ log(∂ₖ Tₖ) ≤ div(T - id)` and convex-boundary integration by parts (`Eq. 5.1`, including the
   explicit `U(1)_a` axial-mean linear shift `⟨c, m⟩` when `m = 𝔼_{ν₀}[x] ≠ 0`), and proves the
   global closed-form lower bound over all `R ∈ S³` (`θ ∈ [0, π]`) and `d ∈ S³`:
   `-(R · (E ·_ℍ d)) + L + ⟨p, r_v⟩ + γ (1 - r₀) ≥ ⟨p, d_v⟩ - ((‖p‖² - γ L)/(L + γ)) (1 - d₀)`
   whenever `L + γ > 0` (`Eq. 6.3`).

4. **Chebyshev Axial-Mean Bootstrap, Kotecký–Preiss Certificates & `RT-63`/`RT-64` Terminal-Gate
   Collar/Quadrature Interface (`pair-step-two-stage-cap-and-convex-closure.md` §§2, 5)**:
   Certifies Theorem A/B Kotecký–Preiss budgets (`31 e · 0.011804 < 1`, `62 e · 0.004861 < 0.82`),
   the §8 Chebyshev axial-mean contraction (`T = 7.1`, `99.4056 < 103.2`), the `RT-63` 4-unflagged-link
   Hadamard elimination savings (`> 3.7` nats in Step A and `> 2.8` nats in Step B per single exited
   link), the `RT-64` `8×` `L²`-quadrature spatial-section relaxation on `4³ = 64` tiles, and the
   collar-pinned `(SSB)` terminal handoff into `3 × 4³` vs `6 × 4³`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Filter Set Finset Matrix
open scoped BigOperators Matrix InnerProductSpace

/-! ## Section 1: Small-Period Torus Flat Commuting `U(1)_a` Holonomy Family & Scale Junction -/

section SmallPeriodFlatHolonomy

/-- Matrix expansion `R_a(t) = cos(t/2) I₂ + 2 sin(t/2) X_a` of `su2Rot a t ∈ SUN 2`. -/
theorem su2Rot_matrix_eq (a : Fin 3) (t : ℝ) :
    (su2Rot a t).1 = (Real.cos (t / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (2 * Real.sin (t / 2) : ℂ) • su2Gen a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [su2Rot, su2Gen, quatToSUN2, quatMatrix2, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    ring

/-- Generator square identity `X_a² = -(1/4) I₂` for `a : Fin 3`. -/
theorem su2Gen_mul_self (a : Fin 3) :
    su2Gen a * su2Gen a = (-(1 / 4 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [su2Gen, quatMatrix2, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> norm_num

@[simp]
theorem su2Rot_zero (a : Fin 3) : su2Rot a 0 = 1 := by
  apply Subtype.ext
  rw [su2Rot_matrix_eq]
  simp

/-- One-parameter subgroup homomorphism law `R_a(s) R_a(t) = R_a(s + t)` on `SUN 2`. -/
theorem su2Rot_add (a : Fin 3) (s t : ℝ) :
    su2Rot a s * su2Rot a t = su2Rot a (s + t) := by
  apply Subtype.ext
  change (su2Rot a s).1 * (su2Rot a t).1 = (su2Rot a (s + t)).1
  have hhalf : (s + t) / 2 = s / 2 + t / 2 := by ring
  rw [su2Rot_matrix_eq a s, su2Rot_matrix_eq a t, su2Rot_matrix_eq a (s + t), hhalf,
    Real.cos_add, Real.sin_add]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    su2Gen_mul_self, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Co-axial `SU(2)` rotations commute for all angles `s, t ∈ ℝ`. -/
theorem su2Rot_comm (a : Fin 3) (s t : ℝ) :
    su2Rot a s * su2Rot a t = su2Rot a t * su2Rot a s := by
  rw [su2Rot_add, su2Rot_add, add_comm]

theorem su2Rot_inv (a : Fin 3) (t : ℝ) :
    (su2Rot a t)⁻¹ = su2Rot a (-t) := by
  apply mul_left_cancel (a := su2Rot a t)
  rw [mul_inv_cancel, su2Rot_add, add_neg_cancel, su2Rot_zero]

theorem su2Rot_pow (a : Fin 3) (t : ℝ) (m : ℕ) :
    (su2Rot a t) ^ m = su2Rot a ((m : ℝ) * t) := by
  induction m with
  | zero =>
      simp [su2Rot_zero]
  | succ k ih =>
      rw [pow_succ, ih, su2Rot_add]
      congr 1
      push_cast
      ring

/-- Half real trace `½ Re Tr(R_a(t)) = cos(t / 2)`. -/
theorem su2HalfReTr_su2Rot (a : Fin 3) (t : ℝ) :
    su2HalfReTr (su2Rot a t) = Real.cos (t / 2) := by
  unfold su2HalfReTr
  rw [su2Rot_matrix_eq]
  fin_cases a <;>
    simp [su2Gen, quatMatrix2, Matrix.trace, Fin.sum_univ_two,
      -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- **Explicit `SU(2) → U(1)_a` Conjugation Symmetry Breaking (`§8` Mechanism)**:
Conjugating an axis-`0` rotation `su2Rot 0 t` by a `π`-rotation around perpendicular axis `2`
inverts its angle (`su2Rot 2 π * su2Rot 0 t * (su2Rot 2 π)⁻¹ = su2Rot 0 (-t)`), and `su2Rot 0 t`
commutes with `su2Rot 2 π` if and only if `sin(t / 2) = 0` (`su2Rot 0 t ∈ {±I₂}` is central). -/
theorem su2Rot_conj_perp_pi (t : ℝ) :
    su2Rot 2 Real.pi * su2Rot 0 t * (su2Rot 2 Real.pi)⁻¹ = su2Rot 0 (-t) := by
  have h20 : su2Gen 2 * su2Gen 0 = -((1 / 2 : ℂ) • su2Gen 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [su2Gen, quatMatrix2, Matrix.mul_apply, Fin.sum_univ_two];
       try (ring_nf; simp [Complex.I_sq]; norm_num))
  have h12 : su2Gen 1 * su2Gen 2 = -((1 / 2 : ℂ) • su2Gen 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [su2Gen, quatMatrix2, Matrix.mul_apply, Fin.sum_univ_two]; try ring_nf)
  apply Subtype.ext
  rw [su2Rot_inv]
  change (su2Rot 2 Real.pi).1 * (su2Rot 0 t).1 * (su2Rot 2 (-Real.pi)).1 = (su2Rot 0 (-t)).1
  have hneg : (-t) / 2 = -(t / 2) := by ring
  have hneg_pi : (-Real.pi) / 2 = -(Real.pi / 2) := by ring
  rw [su2Rot_matrix_eq 2 Real.pi, su2Rot_matrix_eq 0 t, su2Rot_matrix_eq 2 (-Real.pi),
    su2Rot_matrix_eq 0 (-t), hneg, hneg_pi]
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_zero, zero_smul, zero_add]
  rw [Matrix.mul_add, Matrix.add_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_one,
    su2Gen_mul_self, h20, smul_neg, neg_smul, smul_smul, h12, neg_neg]
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem su2Rot_comm_perp_pi_iff (t : ℝ) :
    su2Rot 2 Real.pi * su2Rot 0 t = su2Rot 0 t * su2Rot 2 Real.pi ↔
      Real.sin (t / 2) = 0 := by
  constructor
  · intro hcomm
    have hconj : su2Rot 0 (-t) = su2Rot 0 t := by
      rw [← su2Rot_conj_perp_pi, hcomm, mul_assoc, mul_inv_cancel, mul_one]
    have hentry : (su2Rot 0 (-t)).1 0 1 = (su2Rot 0 t).1 0 1 := by
      rw [hconj]
    have hneg : (-t) / 2 = -(t / 2) := by ring
    rw [su2Rot_matrix_eq 0 (-t), su2Rot_matrix_eq 0 t, hneg, Real.sin_neg] at hentry
    simp only [su2Gen, quatMatrix2, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne
      (by decide : (0 : Fin 2) ≠ 1), Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, mul_zero, zero_add, Complex.ofReal_neg] at hentry
    have him := congrArg Complex.im hentry
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat] at him
    linarith
  · intro hsin
    have heq : su2Rot 0 (-t) = su2Rot 0 t := by
      apply Subtype.ext
      have hneg : (-t) / 2 = -(t / 2) := by ring
      rw [su2Rot_matrix_eq 0 (-t), su2Rot_matrix_eq 0 t, hneg, Real.cos_neg, Real.sin_neg, hsin]
      simp
    have hconj := su2Rot_conj_perp_pi t
    rw [heq] at hconj
    have hmul := congrArg (fun g => g * su2Rot 2 Real.pi) hconj
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hmul

/-- **Small-Period Torus Flat Commuting `U(1)_a` Gauge Configuration (`Lattice4DWilson`)**:
Assigns every oriented link `(x, μ)` the constant co-axial rotation `R_a(θ_μ / L_μ) ∈ SUN 2`,
realizing arbitrary commuting torus-period holonomies `Q_μ = R_a(θ_μ)` with identically zero
plaquette defect across the entire 4D periodic torus `L`. -/
noncomputable def flatHolonomyConfig (L : Fin 4 → ℕ) (a : Fin 3) (θ : Fin 4 → ℝ) :
    GaugeConfig 2 L :=
  fun e => su2Rot a (θ e.2 / (L e.2 : ℝ))

/-- Every plaquette holonomy of `flatHolonomyConfig L a θ` is identically `1 : SUN 2`
(hence `1 - ½ Re Tr(U_p) = 0 ≤ δ_V` for all `δ_V ≥ 0`, including `δ_V = 10^{-200}`). -/
theorem plaquetteHolonomy_flatHolonomyConfig_eq_one
    {L : Fin 4 → ℕ} (a : Fin 3) (θ : Fin 4 → ℝ) (p : Plaquette4D L) :
    plaquetteHolonomy (flatHolonomyConfig L a θ) p = 1 := by
  unfold plaquetteHolonomy flatHolonomyConfig
  set gμ : SUN 2 := su2Rot a (θ p.1.2.1 / (L p.1.2.1 : ℝ))
  set gν : SUN 2 := su2Rot a (θ p.1.2.2 / (L p.1.2.2 : ℝ))
  have hcomm : gμ * gν = gν * gμ := su2Rot_comm a _ _
  rw [hcomm, mul_assoc gν gμ gμ⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel]

/-- The 4D `SU(2)` Wilson action of `flatHolonomyConfig L a θ` vanishes identically at every `β`. -/
theorem wilsonAction_flatHolonomyConfig_eq_zero
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) (a : Fin 3) (θ : Fin 4 → ℝ) :
    wilsonAction β (flatHolonomyConfig L a θ) = 0 := by
  unfold wilsonAction
  have hterm : ∀ p : Plaquette4D L,
      1 - ((plaquetteHolonomy (flatHolonomyConfig L a θ) p).1.trace.re) / (2 : ℝ) = 0 := by
    intro p
    rw [plaquetteHolonomy_flatHolonomyConfig_eq_one]
    have htr : ((1 : SUN 2).1.trace.re) = 2 := by
      change (1 : Matrix (Fin 2) (Fin 2) ℂ).trace.re = 2
      simp [Matrix.trace]
    rw [htr]
    norm_num
  simp [hterm]

theorem boltzmannWeight_flatHolonomyConfig_eq_one
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) (a : Fin 3) (θ : Fin 4 → ℝ) :
    boltzmannWeight β (flatHolonomyConfig L a θ) = 1 := by
  unfold boltzmannWeight
  rw [wilsonAction_flatHolonomyConfig_eq_zero, neg_zero, Real.exp_zero]

/-- **Arbitrary Non-Trivial Torus Period Holonomy at Zero Plaquette Defect (`§8`)**:
Along any axis `μ : Fin 4` and starting site `x : Site4D L`, the `L_μ`-link Polyakov loop around
the `μ`-period of `flatHolonomyConfig L a θ` equals `su2Rot a (θ μ)` with half-trace
`cos(θ μ / 2)`, covering the entire interval `[-1, 1]` despite zero plaquette defect. -/
theorem polyakovLoop_flatHolonomyConfig_eq
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (a : Fin 3) (θ : Fin 4 → ℝ)
    (x : Site4D L) (μ : Fin 4) :
    (flatHolonomyConfig L a θ (x, μ)) ^ (L μ) = su2Rot a (θ μ) ∧
      su2HalfReTr ((flatHolonomyConfig L a θ (x, μ)) ^ (L μ)) = Real.cos (θ μ / 2) := by
  have hL : (L μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (L μ))
  have hpow : (flatHolonomyConfig L a θ (x, μ)) ^ (L μ) = su2Rot a (θ μ) := by
    unfold flatHolonomyConfig
    rw [su2Rot_pow]
    congr 1
    field_simp [hL]
  exact ⟨hpow, by rw [hpow, su2HalfReTr_su2Rot]⟩

/-- **Exact 2-Link Dyadic Fine Lift of `flatHolonomyConfig` (`2 • L → L`)**:
Under 1-path `2×` coarse blocking from `2 • L` to `L`, two consecutive fine links of
`flatHolonomyConfig (2 • L) a θ` multiply to the coarse link `flatHolonomyConfig L a θ` while the
fine configuration itself has zero Wilson action (`wilsonAction = 0`). -/
theorem dyadicFineLift_flatHolonomyConfig
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (a : Fin 3) (θ : Fin 4 → ℝ)
    (x' : Site4D (fun μ => 2 * L μ)) (x : Site4D L) (μ : Fin 4) :
    (flatHolonomyConfig (fun μ => 2 * L μ) a θ (x', μ)) ^ 2 =
      flatHolonomyConfig L a θ (x, μ) := by
  have hL : (L μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (L μ))
  unfold flatHolonomyConfig
  rw [su2Rot_pow]
  congr 1
  push_cast
  field_simp [hL]

/-- **Exact Matched-Aspect Large-Volume Scale Threshold (`L ≥ 10000 ↔ j ≥ 12`)**:
Along the dyadic matched-aspect trajectory `matchedShort4D (2^j) = (3·2^j, (4·2^j)³)` and
`matchedLong4D (2^j) = (6·2^j, (4·2^j)³)`, every side length is at least `10000` (the localization
threshold of `determinant-free-pinned-rg-b376-and-holonomy-bootstrap.md` Theorem A, `b₀ = 376`)
if and only if `12 ≤ j` (`3 · 2¹² = 12288 ≥ 10000`, whereas at `j = 11`, `3 · 2¹¹ = 6144 < 10000`
on `matchedShort4D` and `4 · 2¹¹ = 8192 < 10000` on the spatial axes of `matchedLong4D`). -/
theorem matchedShort4D_ge_10000_iff (j : ℕ) :
    (∀ μ : Fin 4, 10000 ≤ matchedShort4D (2 ^ j) μ) ↔ 12 ≤ j := by
  constructor
  · intro h
    by_contra hlt
    have hj : j ≤ 11 := by omega
    have hpow : 2 ^ j ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) hj
    have h0 := h 0
    simp only [matchedShort4D, Matrix.cons_val_zero] at h0
    omega
  · intro hj μ
    have hpow : 2 ^ 12 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    fin_cases μ <;> simp [matchedShort4D] <;> omega

theorem matchedLong4D_ge_10000_iff (j : ℕ) :
    (∀ μ : Fin 4, 10000 ≤ matchedLong4D (2 ^ j) μ) ↔ 12 ≤ j := by
  constructor
  · intro h
    by_contra hlt
    have hj : j ≤ 11 := by omega
    have hpow : 2 ^ j ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) hj
    have h1 := h 1
    simp only [matchedLong4D, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    omega
  · intro hj μ
    have hpow : 2 ^ 12 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    fin_cases μ <;> simp [matchedLong4D] <;> omega

/-- **Matched-Aspect Parity & Terminal Gate Audit (`j ≥ 1` Even-Periodic vs `j = 0` Odd Temporal)**:
1. For every pre-terminal dyadic scale `j ≥ 1` (`s = 2^j ≥ 2`), all four sides of both
   `matchedShort4D (2^j)` and `matchedLong4D (2^j)` are even and `≥ 6 ≥ 2` (satisfying the even
   periodic lattice hypothesis of Theorem B).
2. At the terminal gate `j = 0` (`s = 1`, `[1.04, 1.08]`), `matchedLong4D 1 = (6, 4, 4, 4)` has all
   four sides even, whereas `matchedShort4D 1 = (3, 4, 4, 4)` has odd temporal period `L₀ = 3`
   (`¬ Even 3`), confirming that `j = 0` is closed directly by the `[1.04, 1.08]` terminal comparison
   without further `2×` coarse blocking. -/
theorem matchedAspect_even_and_terminal_parity :
    (∀ j : ℕ, 1 ≤ j → ∀ μ : Fin 4,
      Even (matchedShort4D (2 ^ j) μ) ∧ Even (matchedLong4D (2 ^ j) μ) ∧
        6 ≤ matchedShort4D (2 ^ j) μ ∧ 8 ≤ matchedLong4D (2 ^ j) μ) ∧
    (¬ Even (matchedShort4D 1 0)) ∧
    (∀ μ : Fin 4, Even (matchedLong4D 1 μ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj μ
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := Nat.exists_eq_add_of_le' hj
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    fin_cases μ <;> simp [matchedShort4D, matchedLong4D, h2] <;> omega
  · simp only [matchedShort4D, Matrix.cons_val_zero]
    decide
  · intro μ
    fin_cases μ <;> simp [matchedLong4D] <;> decide

/-- **UV `b₀ = 376` Matched-Aspect Trajectory Coverage (`[4.15, ∞)` & `[376, ∞)` Satisfy `L ≥ 10000`)**:
Under the descent step schedule `(b₀ - 1.06) ≤ 0.25751 * k`, every coupling `b₀ ≥ 4.151` forces
`12 ≤ k` (and `b₀ ≥ 376` forces `1456 ≤ k`), so every intermediate matched-aspect RG scale
`j ∈ [12, k]` automatically satisfies `L_μ ≥ 12288 > 10000` on both `matchedShort4D (2^j)` and
`matchedLong4D (2^j)`. Hence Theorem A (`b₀ = 376`) covers the entire UV `[376, ∞)` matched-aspect
trajectory without requiring `b₀ = 4300`, while `1 ≤ j ≤ 11` (`b₀ ∈ [2.48, 4.15]`) is the exact
small-period §8 holonomy window. -/
theorem uv_rg376_matchedAspect_trajectory_covered
    {b₀ : ℝ} {k : ℕ} (hsched : b₀ - 106 / 100 ≤ (25751 / 100000 : ℝ) * (k : ℝ)) :
    (4151 / 1000 ≤ b₀ →
      12 ≤ k ∧ ∀ j : ℕ, 12 ≤ j → j ≤ k → ∀ μ : Fin 4,
        10000 ≤ matchedShort4D (2 ^ j) μ ∧ 10000 ≤ matchedLong4D (2 ^ j) μ) ∧
    (376 ≤ b₀ → 1456 ≤ k) := by
  refine ⟨?_, ?_⟩
  · intro hb
    have hk_real : (12 : ℝ) < (k : ℝ) := by linarith
    have hk : 12 ≤ k := by
      by_contra hlt
      have hle : (k : ℝ) ≤ 11 := by exact_mod_cast (show k ≤ 11 by omega)
      linarith
    refine ⟨hk, fun j hj _ μ => ⟨(matchedShort4D_ge_10000_iff j).mpr hj μ,
      (matchedLong4D_ge_10000_iff j).mpr hj μ⟩⟩
  · intro hb
    by_contra hlt
    have hle : (k : ℝ) ≤ 1455 := by exact_mod_cast (show k ≤ 1455 by omega)
    linarith

end SmallPeriodFlatHolonomy

/-! ## Section 2: Global Pin Decomposition & Determinant-Free Quaternion Word Angle Criterion -/

section GlobalPinAndWordAngleCriterion

/-- **Global Pin Chord Surplus (`determinant-free-pinned-rg-b376-and-holonomy-bootstrap.md` Eq. 2.1)**:
For any real inner-product space `E`, unit vector `A : E` (`‖A‖ = 1`), and vector `h : E`,
`0 ≤ ‖A + h‖ - ⟪A, A + h⟫_ℝ` (so `4 * (‖A + h‖ - ⟪A, A + h⟫_ℝ) ≥ 0` globally). -/
theorem pinSurplus_chord_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : E} (hA : ‖A‖ = 1) (h : E) :
    0 ≤ ‖A + h‖ - ⟪A, A + h⟫_ℝ := by
  have hcs : ⟪A, A + h⟫_ℝ ≤ ‖A‖ * ‖A + h‖ := real_inner_le_norm A (A + h)
  rw [hA, one_mul] at hcs
  linarith

/-- **Exact Orthogonal-Projection Second-Variation Cancellation (`Eq. 2.1`)**:
For any real inner-product space `E`, unit direction `N : E` (`‖N‖ = 1`), and tangent vectors
`A', h' : E`, writing `Π_{N^⊥}(w) = w - ⟪N, w⟫_ℝ • N`,
`-8 * ⟪A', h'⟫_ℝ + 2 * ‖(A' + h') - ⟪N, A' + h'⟫_ℝ • N‖ ^ 2 =
  2 * ‖(A' - h') - ⟪N, A' - h'⟫_ℝ • N‖ ^ 2 - 8 * ⟪N, A'⟫_ℝ * ⟪N, h'⟫_ℝ`. -/
theorem pin_secondVariation_orthProj_cancel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : E} (hN : ‖N‖ = 1) (A' h' : E) :
    -8 * ⟪A', h'⟫_ℝ + 2 * ‖(A' + h') - ⟪N, A' + h'⟫_ℝ • N‖ ^ 2 =
      2 * ‖(A' - h') - ⟪N, A' - h'⟫_ℝ • N‖ ^ 2 - 8 * ⟪N, A'⟫_ℝ * ⟪N, h'⟫_ℝ := by
  have hN2 : ⟪N, N⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hN, one_pow]
  have horth_sq (w : E) :
      ‖w - ⟪N, w⟫_ℝ • N‖ ^ 2 = ‖w‖ ^ 2 - ⟪N, w⟫_ℝ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hN, mul_one, sq_abs,
      inner_smul_right, real_inner_comm w N]
    ring
  rw [horth_sq (A' + h'), horth_sq (A' - h'), norm_add_sq_real, norm_sub_sq_real,
    inner_add_right, inner_sub_right]
  ring

/-- Transverse complex Hermitian form of the `n`-link quaternion-word Hessian (`Eq. 3.5`):
`H_n(z) = L |∑ₖ zₖ|² + ∑ₖ lₖ |zₖ|² - 2 p ∑_{j < k} Im(z̄ⱼ zₖ)`. -/
def quatWordHessianC {n : ℕ} (L p : ℝ) (l : Fin n → ℝ) (z : Fin n → ℂ) : ℝ :=
  L * Complex.normSq (∑ k : Fin n, z k) +
    ∑ k : Fin n, l k * Complex.normSq (z k) -
    2 * p * ∑ j : Fin n, ∑ k : Fin n,
      if j < k then ((starRingEnd ℂ (z j)) * z k).im else 0

/-- Full 3D Lie-algebra (`ℝ³`) quadratic form of the `n`-link quaternion-word Hessian (`Eq. 3.5`)
around transverse torque axis `e₀`:
`Q_n(v) = L ∑_{a=0}^2 (∑ₖ v_{k,a})² + ∑ₖ lₖ ∑_{a=0}^2 v_{k,a}² - 2 p ∑_{j < k} (v_{j,1} v_{k,2} - v_{j,2} v_{k,1})`. -/
def quatWordHessianR3 {n : ℕ} (L p : ℝ) (l : Fin n → ℝ) (v : Fin n → Fin 3 → ℝ) : ℝ :=
  L * ∑ a : Fin 3, (∑ k : Fin n, v k a) ^ 2 +
    ∑ k : Fin n, l k * ∑ a : Fin 3, (v k a) ^ 2 -
    2 * p * ∑ j : Fin n, ∑ k : Fin n,
      if j < k then (v j 1 * v k 2 - v j 2 * v k 1) else 0

/-- Exact orthogonal splitting of `quatWordHessianR3` into longitudinal `e₀` sum of squares plus
transverse complex form `quatWordHessianC`. -/
theorem quatWordHessianR3_eq_longitudinal_add_complex
    {n : ℕ} (L p : ℝ) (l : Fin n → ℝ) (v : Fin n → Fin 3 → ℝ) :
    quatWordHessianR3 L p l v =
      (L * (∑ k : Fin n, v k 0) ^ 2 + ∑ k : Fin n, l k * (v k 0) ^ 2) +
        quatWordHessianC L p l (fun k => ⟨v k 1, v k 2⟩) := by
  unfold quatWordHessianR3 quatWordHessianC
  have hsumL :
      (∑ a : Fin 3, (∑ k : Fin n, v k a) ^ 2) =
        (∑ k : Fin n, v k 0) ^ 2 + ((∑ k : Fin n, v k 1) ^ 2 + (∑ k : Fin n, v k 2) ^ 2) := by
    rw [Fin.sum_univ_three]
    ring
  have hnormS :
      Complex.normSq (∑ k : Fin n, (⟨v k 1, v k 2⟩ : ℂ)) =
        (∑ k : Fin n, v k 1) ^ 2 + (∑ k : Fin n, v k 2) ^ 2 := by
    have hre : (∑ k : Fin n, (⟨v k 1, v k 2⟩ : ℂ)).re = ∑ k : Fin n, v k 1 := by
      change Complex.reAddGroupHom (∑ k : Fin n, (⟨v k 1, v k 2⟩ : ℂ)) = _
      rw [map_sum]
      rfl
    have him : (∑ k : Fin n, (⟨v k 1, v k 2⟩ : ℂ)).im = ∑ k : Fin n, v k 2 := by
      change Complex.imAddGroupHom (∑ k : Fin n, (⟨v k 1, v k 2⟩ : ℂ)) = _
      rw [map_sum]
      rfl
    rw [Complex.normSq_apply, hre, him]
    ring
  have hdiag :
      (∑ k : Fin n, l k * ∑ a : Fin 3, (v k a) ^ 2) =
        (∑ k : Fin n, l k * (v k 0) ^ 2) +
          ∑ k : Fin n, l k * Complex.normSq (⟨v k 1, v k 2⟩ : ℂ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.sum_univ_three, Complex.normSq_apply]
    ring
  have hcross :
      (∑ j : Fin n, ∑ k : Fin n, if j < k then (v j 1 * v k 2 - v j 2 * v k 1) else 0) =
        ∑ j : Fin n, ∑ k : Fin n,
          if j < k then ((starRingEnd ℂ (⟨v j 1, v j 2⟩ : ℂ)) * (⟨v k 1, v k 2⟩ : ℂ)).im else 0 := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hjk
    · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    · rfl
  rw [hsumL, hnormS, hdiag, hcross]
  ring

/-- One-step Schur / completion-of-squares recursion for `quatWordHessianC` on `Fin (n + 1)`:
eliminating `z (Fin.last n)` against `S = ∑_{i < n} zᵢ` replaces `L` by
`L' = (L · l_n - p²) / (L + l_n)` whenever `L + l_n ≠ 0`. -/
private theorem quatWordHessianC_succ_step
    {n : ℕ} (L p : ℝ) (l : Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℂ)
    (hD : L + l (Fin.last n) ≠ 0) :
    let S : ℂ := ∑ i : Fin n, z (Fin.castSucc i)
    let w : ℂ := z (Fin.last n)
    let D : ℝ := L + l (Fin.last n)
    let L' : ℝ := (L * l (Fin.last n) - p ^ 2) / D
    quatWordHessianC L p l z =
      D * Complex.normSq (w + (((L : ℂ) - (p : ℂ) * Complex.I) * S) / (D : ℂ)) +
        quatWordHessianC L' p (fun i => l (Fin.castSucc i)) (fun i => z (Fin.castSucc i)) := by
  intro S w D L'
  unfold quatWordHessianC
  have hsum : (∑ k : Fin (n + 1), z k) = S + w := by
    rw [Fin.sum_univ_castSucc]
  have hdiag :
      (∑ k : Fin (n + 1), l k * Complex.normSq (z k)) =
        (∑ i : Fin n, l (Fin.castSucc i) * Complex.normSq (z (Fin.castSucc i))) +
          l (Fin.last n) * Complex.normSq w := by
    rw [Fin.sum_univ_castSucc]
  have hcross :
      (∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
          if j < k then ((starRingEnd ℂ (z j)) * z k).im else 0) =
        (∑ j : Fin n, ∑ k : Fin n,
          if j < k then
            ((starRingEnd ℂ (z (Fin.castSucc j))) * z (Fin.castSucc k)).im else 0) +
        ((starRingEnd ℂ S) * w).im := by
    rw [Fin.sum_univ_castSucc]
    have hlast_zero :
        (∑ k : Fin (n + 1),
          if Fin.last n < k then ((starRingEnd ℂ (z (Fin.last n))) * z k).im else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hnot : ¬ (Fin.last n < k) := not_lt.mpr (Fin.le_last k)
      simp [hnot]
    rw [hlast_zero, add_zero]
    have hinner :
        ∀ j : Fin n,
          (∑ k : Fin (n + 1),
            if Fin.castSucc j < k then
              ((starRingEnd ℂ (z (Fin.castSucc j))) * z k).im else 0) =
          (∑ k : Fin n,
            if j < k then
              ((starRingEnd ℂ (z (Fin.castSucc j))) * z (Fin.castSucc k)).im else 0) +
          ((starRingEnd ℂ (z (Fin.castSucc j))) * w).im := by
      intro j
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, ↓reduceIte]
      rfl
    simp_rw [hinner, Finset.sum_add_distrib]
    congr 1
    have hstarS : starRingEnd ℂ S = ∑ j : Fin n, starRingEnd ℂ (z (Fin.castSucc j)) := by
      dsimp [S]; exact map_sum (starRingEnd ℂ) _ _
    rw [hstarS, Finset.sum_mul]
    change _ = Complex.imAddGroupHom (∑ j : Fin n, starRingEnd ℂ (z (Fin.castSucc j)) * w)
    rw [map_sum]
    rfl
  rw [hsum, hdiag, hcross]
  have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  have hsq :
      D * Complex.normSq (w + (((L : ℂ) - (p : ℂ) * Complex.I) * S) / (D : ℂ)) =
        D * Complex.normSq w +
          2 * L * (S.re * w.re + S.im * w.im) -
          2 * p * (((starRingEnd ℂ S) * w).im) +
          ((L ^ 2 + p ^ 2) / D) * Complex.normSq S := by
    apply mul_left_cancel₀ hD
    have hlhs :
        D * (D * Complex.normSq (w + (((L : ℂ) - (p : ℂ) * Complex.I) * S) / (D : ℂ))) =
          Complex.normSq ((D : ℂ) * w + ((L : ℂ) - (p : ℂ) * Complex.I) * S) := by
      have hmul :
          (D : ℂ) * (w + (((L : ℂ) - (p : ℂ) * Complex.I) * S) / (D : ℂ)) =
            (D : ℂ) * w + ((L : ℂ) - (p : ℂ) * Complex.I) * S := by
        rw [mul_add, mul_div_cancel₀ _ hDc]
      rw [← mul_assoc, ← Complex.normSq_ofReal, ← Complex.normSq_mul, hmul]
    rw [hlhs]
    have hrhs :
        D * (D * Complex.normSq w +
          2 * L * (S.re * w.re + S.im * w.im) -
          2 * p * (((starRingEnd ℂ S) * w).im) +
          ((L ^ 2 + p ^ 2) / D) * Complex.normSq S) =
        D ^ 2 * Complex.normSq w +
          2 * D * L * (S.re * w.re + S.im * w.im) -
          2 * D * p * (((starRingEnd ℂ S) * w).im) +
          (L ^ 2 + p ^ 2) * Complex.normSq S := by
      have hcanc : D * (((L ^ 2 + p ^ 2) / D) * Complex.normSq S) =
          (L ^ 2 + p ^ 2) * Complex.normSq S := by
        rw [← mul_assoc, mul_div_cancel₀ _ hD]
      linarith [hcanc]
    rw [hrhs]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hsq]
  dsimp [S, w, D, L']
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  field_simp [hD]
  ring

/-- Cotangent-addition telescoping sum-of-squares induction for `quatWordHessianC` across all
intermediate phase angles `Φ ∈ (0, π)`. -/
private theorem quatWordHessianC_posDef_of_cotAngle :
    ∀ (n : ℕ) {Φ p : ℝ} {l : Fin n → ℝ}
      (_hp : 0 < p) (_hl : ∀ k : Fin n, 0 < l k)
      (_hΦ_pos : 0 < Φ)
      (_hsum_lt : Φ + ∑ k : Fin n, Real.arctan (p / l k) < Real.pi)
      (z : Fin n → ℂ),
      0 ≤ quatWordHessianC (p * (Real.cos Φ / Real.sin Φ)) p l z ∧
        (quatWordHessianC (p * (Real.cos Φ / Real.sin Φ)) p l z = 0 → z = 0)
  | 0, Φ, p, l, _, _, _, _, z => by
      refine ⟨?_, fun _ => funext fun k => Fin.elim0 k⟩
      unfold quatWordHessianC
      simp
  | n + 1, Φ, p, l, hp, hl, hΦ_pos, hsum_lt, z => by
      let θn : ℝ := Real.arctan (p / l (Fin.last n))
      have hln : 0 < l (Fin.last n) := hl (Fin.last n)
      have hθn_pos : 0 < θn := Real.arctan_pos.mpr (div_pos hp hln)
      have hθn_lt : θn < Real.pi / 2 := Real.arctan_lt_pi_div_two _
      have hsin_θn : 0 < Real.sin θn :=
        Real.sin_pos_of_pos_of_lt_pi hθn_pos (by linarith [Real.pi_pos])
      have hcos_θn : 0 < Real.cos θn :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθn_lt⟩
      have htan_θn : Real.sin θn / Real.cos θn = p / l (Fin.last n) := by
        rw [← Real.tan_eq_sin_div_cos]
        exact Real.tan_arctan _
      have hln_eq : l (Fin.last n) = p * (Real.cos θn / Real.sin θn) := by
        have hp_ne : p ≠ 0 := ne_of_gt hp
        have hln_ne : l (Fin.last n) ≠ 0 := ne_of_gt hln
        have hsin_ne : Real.sin θn ≠ 0 := ne_of_gt hsin_θn
        have hcos_ne : Real.cos θn ≠ 0 := ne_of_gt hcos_θn
        have hcross : Real.sin θn * l (Fin.last n) = p * Real.cos θn := by
          exact (div_eq_div_iff hcos_ne hln_ne).mp htan_θn
        apply (mul_right_inj' hsin_ne).mp
        calc
          Real.sin θn * l (Fin.last n) = p * Real.cos θn := hcross
          _ = Real.sin θn * (p * (Real.cos θn / Real.sin θn)) := by
                field_simp [hsin_ne]
      have hrest_nonneg : 0 ≤ ∑ i : Fin n, Real.arctan (p / l (Fin.castSucc i)) :=
        Finset.sum_nonneg fun i _ =>
          le_of_lt (Real.arctan_pos.mpr (div_pos hp (hl (Fin.castSucc i))))
      have hsum_split :
          (∑ k : Fin (n + 1), Real.arctan (p / l k)) =
            (∑ i : Fin n, Real.arctan (p / l (Fin.castSucc i))) + θn := by
        rw [Fin.sum_univ_castSucc]
      let Φ' : ℝ := Φ + θn
      have hΦ'_pos : 0 < Φ' := by dsimp [Φ']; linarith
      have hΦ'_sum_lt : Φ' + ∑ i : Fin n, Real.arctan (p / l (Fin.castSucc i)) < Real.pi := by
        dsimp [Φ']
        linarith [hsum_lt, hsum_split]
      have hΦ'_lt_pi : Φ' < Real.pi := by linarith
      have hΦ_lt_pi : Φ < Real.pi := by linarith
      have hsin_Φ : 0 < Real.sin Φ := Real.sin_pos_of_pos_of_lt_pi hΦ_pos hΦ_lt_pi
      have hsin_Φ' : 0 < Real.sin Φ' := Real.sin_pos_of_pos_of_lt_pi hΦ'_pos hΦ'_lt_pi
      let L : ℝ := p * (Real.cos Φ / Real.sin Φ)
      have hD_eq :
          L + l (Fin.last n) = p * Real.sin Φ' / (Real.sin Φ * Real.sin θn) := by
        dsimp [L, Φ']
        rw [hln_eq, Real.sin_add]
        have hs1 : Real.sin Φ ≠ 0 := ne_of_gt hsin_Φ
        have hs2 : Real.sin θn ≠ 0 := ne_of_gt hsin_θn
        field_simp [hs1, hs2]
        ring
      have hD_pos : 0 < L + l (Fin.last n) := by
        rw [hD_eq]
        exact div_pos (mul_pos hp hsin_Φ') (mul_pos hsin_Φ hsin_θn)
      have hL'_eq :
          (L * l (Fin.last n) - p ^ 2) / (L + l (Fin.last n)) =
            p * (Real.cos Φ' / Real.sin Φ') := by
        rw [hD_eq]
        dsimp [L, Φ']
        rw [hln_eq, Real.cos_add]
        have hs1 : Real.sin Φ ≠ 0 := ne_of_gt hsin_Φ
        have hs2 : Real.sin θn ≠ 0 := ne_of_gt hsin_θn
        have hs' : Real.sin (Φ + θn) ≠ 0 := ne_of_gt hsin_Φ'
        have hp_ne : p ≠ 0 := ne_of_gt hp
        field_simp [hs1, hs2, hs', hp_ne]
      have hstep := quatWordHessianC_succ_step L p l z (ne_of_gt hD_pos)
      dsimp only at hstep
      rw [hL'_eq] at hstep
      have hih := quatWordHessianC_posDef_of_cotAngle n hp
        (fun i => hl (Fin.castSucc i)) hΦ'_pos hΦ'_sum_lt (fun i => z (Fin.castSucc i))
      refine ⟨?_, ?_⟩
      · change 0 ≤ quatWordHessianC L p l z
        rw [hstep]
        exact add_nonneg (mul_nonneg (le_of_lt hD_pos) (Complex.normSq_nonneg _)) hih.1
      · intro hzero
        change quatWordHessianC L p l z = 0 at hzero
        rw [hstep] at hzero
        have hsq_nonneg :
            0 ≤ (L + l (Fin.last n)) * Complex.normSq (z (Fin.last n) +
              (((L : ℂ) - (p : ℂ) * Complex.I) *
                (∑ i : Fin n, z (Fin.castSucc i))) / ((L + l (Fin.last n) : ℝ) : ℂ)) :=
          mul_nonneg (le_of_lt hD_pos) (Complex.normSq_nonneg _)
        have htail_zero :
            quatWordHessianC (p * (Real.cos Φ' / Real.sin Φ')) p
              (fun i => l (Fin.castSucc i)) (fun i => z (Fin.castSucc i)) = 0 := by
          linarith [hih.1]
        have hprefix_zero : (fun i : Fin n => z (Fin.castSucc i)) = 0 := hih.2 htail_zero
        have hzi : ∀ i : Fin n, z (Fin.castSucc i) = 0 := fun i => congrFun hprefix_zero i
        have hS_zero : (∑ i : Fin n, z (Fin.castSucc i)) = 0 :=
          Finset.sum_eq_zero fun i _ => hzi i
        rw [htail_zero, add_zero, hS_zero, mul_zero, zero_div, add_zero] at hzero
        have hnorm_w : Complex.normSq (z (Fin.last n)) = 0 :=
          (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hD_pos)
        have hw_zero : z (Fin.last n) = 0 := Complex.normSq_eq_zero.mp hnorm_w
        funext k
        refine Fin.lastCases hw_zero (fun i => hzi i) k

/-- **Determinant-Free Quaternion Word Angle Criterion on `ℂⁿ` (`Eq. 3.5`)**:
Whenever `0 < L`, `0 ≤ p`, `∀ k, 0 < l k`, and
`arctan(p / L) + ∑ₖ arctan(p / lₖ) < π`,
`quatWordHessianC L p l z` is strictly positive definite (`≥ 0`, and `= 0 ↔ z = 0`), proved by
cotangent-addition completion of squares with **zero** matrix determinants. -/
theorem determinantFree_wordAngle_posDef_complex
    {n : ℕ} {L p : ℝ} {l : Fin n → ℝ}
    (hL : 0 < L) (hp : 0 ≤ p) (hl : ∀ k : Fin n, 0 < l k)
    (hangle : Real.arctan (p / L) + ∑ k : Fin n, Real.arctan (p / l k) < Real.pi)
    (z : Fin n → ℂ) :
    0 ≤ quatWordHessianC L p l z ∧ (quatWordHessianC L p l z = 0 ↔ z = 0) := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · unfold quatWordHessianC
    simp only [mul_zero, zero_mul, sub_zero]
    have h1 : 0 ≤ L * Complex.normSq (∑ k : Fin n, z k) :=
      mul_nonneg (le_of_lt hL) (Complex.normSq_nonneg _)
    have h2 : 0 ≤ ∑ k : Fin n, l k * Complex.normSq (z k) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (le_of_lt (hl k)) (Complex.normSq_nonneg _)
    refine ⟨add_nonneg h1 h2, ⟨?_, fun hz => by subst hz; simp⟩⟩
    intro hz0
    have hsum0 : ∑ k : Fin n, l k * Complex.normSq (z k) = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (le_of_lt (hl k)) (Complex.normSq_nonneg _)).mp hsum0
    funext k
    exact Complex.normSq_eq_zero.mp
      ((mul_eq_zero.mp (hall k (Finset.mem_univ k))).resolve_left (ne_of_gt (hl k)))
  · let Φ : ℝ := Real.arctan (p / L)
    have hΦ_pos : 0 < Φ := Real.arctan_pos.mpr (div_pos hp_pos hL)
    have hΦ_lt : Φ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hsin_Φ : 0 < Real.sin Φ :=
      Real.sin_pos_of_pos_of_lt_pi hΦ_pos (by linarith [Real.pi_pos])
    have hcos_Φ : 0 < Real.cos Φ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΦ_lt⟩
    have htan_Φ : Real.sin Φ / Real.cos Φ = p / L := by
      rw [← Real.tan_eq_sin_div_cos]
      exact Real.tan_arctan _
    have hL_eq : L = p * (Real.cos Φ / Real.sin Φ) := by
      have hL_ne : L ≠ 0 := ne_of_gt hL
      have hsin_ne : Real.sin Φ ≠ 0 := ne_of_gt hsin_Φ
      have hcos_ne : Real.cos Φ ≠ 0 := ne_of_gt hcos_Φ
      have hcross : Real.sin Φ * L = p * Real.cos Φ :=
        (div_eq_div_iff hcos_ne hL_ne).mp htan_Φ
      apply (mul_right_inj' hsin_ne).mp
      calc
        Real.sin Φ * L = p * Real.cos Φ := hcross
        _ = Real.sin Φ * (p * (Real.cos Φ / Real.sin Φ)) := by field_simp [hsin_ne]
    rw [hL_eq]
    have hmain := quatWordHessianC_posDef_of_cotAngle n hp_pos hl hΦ_pos hangle z
    refine ⟨hmain.1, ⟨hmain.2, fun hz => ?_⟩⟩
    subst hz
    unfold quatWordHessianC
    simp

/-- **Quantitative 3D Lie-Algebra Coercivity via Determinant-Free Word Angle Criterion (`Eq. 3.5`)**:
For any acceleration-cost coefficient `α ∈ ℝ` and coercivity floor `μ ≥ 0`, if `0 < L`, `0 ≤ p`,
`∀ k, 0 < m k - α * p - μ`, and
`arctan(p / L) + ∑ₖ arctan(p / (m k - α * p - μ)) < π`,
then for every 3D tangent tuple `v : Fin n → Fin 3 → ℝ`,
`μ * ∑ₖ ∑_{a=0}^2 (v k a)² ≤ quatWordHessianR3 L p (fun k => m k - α * p) v`
(and when `μ > 0`, `quatWordHessianR3` is uniformly coercive with modulus `μ`). -/
theorem determinantFree_wordAngle_coercive_r3
    {n : ℕ} {L p α μ : ℝ} {m : Fin n → ℝ}
    (hL : 0 < L) (_hμ : 0 ≤ μ) (hp : 0 ≤ p)
    (hm : ∀ k : Fin n, 0 < m k - α * p - μ)
    (hangle :
      Real.arctan (p / L) +
        ∑ k : Fin n, Real.arctan (p / (m k - α * p - μ)) < Real.pi)
    (v : Fin n → Fin 3 → ℝ) :
    μ * ∑ k : Fin n, ∑ a : Fin 3, (v k a) ^ 2 ≤
      quatWordHessianR3 L p (fun k => m k - α * p) v := by
  let l' : Fin n → ℝ := fun k => m k - α * p - μ
  have hshift :
      quatWordHessianR3 L p (fun k => m k - α * p) v =
        μ * (∑ k : Fin n, ∑ a : Fin 3, (v k a) ^ 2) + quatWordHessianR3 L p l' v := by
    unfold quatWordHessianR3
    dsimp [l']
    have hdiag :
        (∑ k : Fin n, (m k - α * p) * ∑ a : Fin 3, (v k a) ^ 2) =
          μ * (∑ k : Fin n, ∑ a : Fin 3, (v k a) ^ 2) +
            ∑ k : Fin n, (m k - α * p - μ) * ∑ a : Fin 3, (v k a) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hdiag]
    ring
  rw [hshift, quatWordHessianR3_eq_longitudinal_add_complex]
  have hlong_nonneg :
      0 ≤ L * (∑ k : Fin n, v k 0) ^ 2 + ∑ k : Fin n, l' k * (v k 0) ^ 2 := by
    refine add_nonneg (mul_nonneg (le_of_lt hL) (sq_nonneg _)) ?_
    exact Finset.sum_nonneg fun k _ => mul_nonneg (le_of_lt (hm k)) (sq_nonneg _)
  have hc_nonneg :
      0 ≤ quatWordHessianC L p l' (fun k => ⟨v k 1, v k 2⟩) :=
    (determinantFree_wordAngle_posDef_complex hL hp hm hangle _).1
  linarith

/-- Kernel-certified rational verification of the two tightest quaternion-word angle sums
(`3.1233 < π` and `3.1140 < π`) in `determinant-free-pinned-rg-b376-and-holonomy-bootstrap.md`. -/
theorem wordAngle_certified_thresholds_lt_pi :
    (31233 / 10000 : ℝ) < Real.pi ∧ (31140 / 10000 : ℝ) < Real.pi := by
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  constructor <;> norm_num at hpi ⊢ <;> linarith

end GlobalPinAndWordAngleCriterion

/-! ## Section 3: Knothe–Rosenblatt Determinant-Free Log-Partition Comparison & Full-Group `SU(2)` Minimization -/

section DeterminantFreeTransportAndFullGroupRotation

/-- **1D Knothe–Rosenblatt Determinant-Free Log-Partition Comparison (`Eq. 5.1`, Concrete FTC Form)**:
On `[a, b]` (`a ≤ b`), let `T : ℝ → ℝ` be any differentiable monotone transport map with convex
boundary containment `a ≤ T a` and `T b ≤ b`, positive Jacobian `T' y > 0`, pushing the reference
Gibbs density `Z₀⁻¹ exp(-f₀ y)` forward to `Z₁⁻¹ exp(-f₁ (T y))` (`exp(-f₀ y) / Z₀ =
(exp(-f₁ (T y)) / Z₁) * T' y`). If `f₁ (T y) - f₀ y - f₀' y * (T y - y) ≥ -R y` on `[a, b]`, then
`Real.log (Z₁ / Z₀) ≤ (∫ y in a..b, R y * Real.exp (-f₀ y)) / Z₀` with **zero** determinant factors. -/
theorem knotheRosenblatt_1d_determinantFree_logRatio_le
    {a b Z₀ Z₁ : ℝ} {f₀ f₀' f₁ T T' R : ℝ → ℝ}
    (hab : a ≤ b) (hZ₀ : 0 < Z₀) (hZ₁ : 0 < Z₁)
    (hZ₀_eq : Z₀ = ∫ y in a..b, Real.exp (-f₀ y))
    (hf₀_cont : ContinuousOn f₀ (Icc a b))
    (hf₀'_cont : ContinuousOn f₀' (Icc a b))
    (hT_cont : ContinuousOn T (Icc a b))
    (hT'_cont : ContinuousOn T' (Icc a b))
    (hR_cont : ContinuousOn R (Icc a b))
    (hf₀_deriv : ∀ y ∈ Icc a b, HasDerivAt f₀ (f₀' y) y)
    (hT_deriv : ∀ y ∈ Icc a b, HasDerivAt T (T' y) y)
    (hTa : a ≤ T a) (hTb : T b ≤ b)
    (hjac : ∀ y ∈ Icc a b,
      0 < T' y ∧ Real.exp (-f₀ y) / Z₀ = (Real.exp (-f₁ (T y)) / Z₁) * T' y)
    (henv : ∀ y ∈ Icc a b, f₁ (T y) - f₀ y - f₀' y * (T y - y) ≥ -R y) :
    Real.log (Z₁ / Z₀) ≤ (∫ y in a..b, R y * Real.exp (-f₀ y)) / Z₀ := by
  let g : ℝ → ℝ := fun y => (T y - y) * Real.exp (-f₀ y)
  let g' : ℝ → ℝ := fun y => ((T' y - 1) - (T y - y) * f₀' y) * Real.exp (-f₀ y)
  have huIcc : uIcc a b = Icc a b := Set.uIcc_of_le hab
  have hg_deriv : ∀ y ∈ uIcc a b, HasDerivAt g (g' y) y := by
    rw [huIcc]
    intro y hy
    have hd1 : HasDerivAt (fun t => T t - t) (T' y - 1) y :=
      (hT_deriv y hy).sub (hasDerivAt_id' y)
    have hd2 : HasDerivAt (fun t => Real.exp (-f₀ t)) (Real.exp (-f₀ y) * (-f₀' y)) y :=
      ((hf₀_deriv y hy).neg).exp
    have hmul := hd1.mul hd2
    convert hmul using 1
    dsimp [g']
    ring
  have hexp_cont : ContinuousOn (fun y => Real.exp (-f₀ y)) (Icc a b) :=
    Real.continuous_exp.comp_continuousOn hf₀_cont.neg
  have hg'_cont : ContinuousOn g' (uIcc a b) := by
    rw [huIcc]
    exact ((hT'_cont.sub continuousOn_const).sub
      ((hT_cont.sub continuousOn_id).mul hf₀'_cont)).mul hexp_cont
  have hg'_int : IntervalIntegrable g' MeasureTheory.volume a b :=
    hg'_cont.intervalIntegrable
  have hftc : ∫ y in a..b, g' y = g b - g a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg'_int
  have hbdry_nonpos : g b - g a ≤ 0 := by
    dsimp [g]
    have h1 : (T b - b) * Real.exp (-f₀ b) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
    have h2 : 0 ≤ (T a - a) * Real.exp (-f₀ a) :=
      mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
    linarith
  have hpw : ∀ y ∈ Icc a b,
      Real.log (Z₁ / Z₀) * Real.exp (-f₀ y) ≤ R y * Real.exp (-f₀ y) + g' y := by
    intro y hy
    obtain ⟨hT'_pos, hpush⟩ := hjac y hy
    have hZ₀_ne : Z₀ ≠ 0 := ne_of_gt hZ₀
    have hZ₁_ne : Z₁ ≠ 0 := ne_of_gt hZ₁
    have hexp1_pos : 0 < Real.exp (-f₁ (T y)) := Real.exp_pos _
    have hratio : Z₁ / Z₀ = Real.exp (f₀ y - f₁ (T y)) * T' y := by
      have hcross : Real.exp (-f₀ y) * Z₁ = Real.exp (-f₁ (T y)) * T' y * Z₀ := by
        have h1 := (div_eq_div_iff hZ₀_ne hZ₁_ne).mp
          (show Real.exp (-f₀ y) / Z₀ = (Real.exp (-f₁ (T y)) * T' y) / Z₁ by
            simpa [mul_div_right_comm] using hpush)
        linarith
      have hexp_sub : Real.exp (f₀ y - f₁ (T y)) = Real.exp (-f₁ (T y)) / Real.exp (-f₀ y) := by
        rw [← Real.exp_sub]
        congr 1
        ring
      rw [hexp_sub]
      have hexp0_ne : Real.exp (-f₀ y) ≠ 0 := ne_of_gt (Real.exp_pos _)
      field_simp [hZ₀_ne, hexp0_ne]
      linarith
    have hlog_eq : Real.log (Z₁ / Z₀) = (f₀ y - f₁ (T y)) + Real.log (T' y) := by
      rw [hratio, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hT'_pos), Real.log_exp]
    have hlog_T' : Real.log (T' y) ≤ T' y - 1 := Real.log_le_sub_one_of_pos hT'_pos
    have henv_y := henv y hy
    have hscalar : Real.log (Z₁ / Z₀) ≤ R y + ((T' y - 1) - (T y - y) * f₀' y) := by
      linarith
    have hmul_le := mul_le_mul_of_nonneg_right hscalar (le_of_lt (Real.exp_pos (-f₀ y)))
    simpa only [g', add_mul] using hmul_le
  have hlhs_int : IntervalIntegrable (fun y => Real.log (Z₁ / Z₀) * Real.exp (-f₀ y))
      MeasureTheory.volume a b := by
    refine (ContinuousOn.const_smul hexp_cont (Real.log (Z₁ / Z₀))).intervalIntegrable_of_Icc hab
  have hRexp_int : IntervalIntegrable (fun y => R y * Real.exp (-f₀ y))
      MeasureTheory.volume a b :=
    (hR_cont.mul hexp_cont).intervalIntegrable_of_Icc hab
  have hint_le :
      (∫ y in a..b, Real.log (Z₁ / Z₀) * Real.exp (-f₀ y)) ≤
        ∫ y in a..b, (R y * Real.exp (-f₀ y) + g' y) :=
    intervalIntegral.integral_mono_on hab hlhs_int (hRexp_int.add hg'_int) hpw
  rw [intervalIntegral.integral_const_mul, ← hZ₀_eq,
    intervalIntegral.integral_add hRexp_int hg'_int, hftc] at hint_le
  have hprod_le : Real.log (Z₁ / Z₀) * Z₀ ≤ ∫ y in a..b, R y * Real.exp (-f₀ y) := by
    linarith
  exact (le_div_iff₀ hZ₀).mpr hprod_le

/-- **Multi-Dimensional Triangular Knothe–Rosenblatt Determinant-Free Comparison (`Eq. 5.1`)**:
On any probability space `(Ω, ν₀)` with triangular Jacobian diagonals `d : ι → Ω → ℝ` (`dₖ > 0`),
if `Z₁ / Z₀ = exp(f₀ - f₁_T) * ∏ₖ dₖ`, `∫ (∑ₖ (dₖ - 1)) ∂ν₀ ≤ ∫ grad_disp ∂ν₀` (convex-ball
integration by parts), and `f₁_T - f₀ - grad_disp ≥ -R` a.e., then
`Real.log (Z₁ / Z₀) ≤ ∫ R ∂ν₀` with **zero** Gaussian or Hadamard determinant factors. -/
theorem knotheRosenblatt_triangular_determinantFree_logRatio_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {ν₀ : Measure Ω} [IsProbabilityMeasure ν₀]
    {Z₀ Z₁ : ℝ} {f₀ f₁_T grad_disp R : Ω → ℝ} {d : ι → Ω → ℝ}
    (_hZ₀ : 0 < Z₀) (_hZ₁ : 0 < Z₁)
    (hR_int : Integrable R ν₀)
    (hgrad_int : Integrable grad_disp ν₀)
    (hd_int : ∀ k : ι, Integrable (fun ω => d k ω - 1) ν₀)
    (hpush : ∀ᵐ ω ∂ν₀,
      (∀ k : ι, 0 < d k ω) ∧ Z₁ / Z₀ = Real.exp (f₀ ω - f₁_T ω) * ∏ k : ι, d k ω)
    (hibp : (∫ ω, (∑ k : ι, (d k ω - 1)) ∂ν₀) ≤ ∫ ω, grad_disp ω ∂ν₀)
    (henv : ∀ᵐ ω ∂ν₀, f₁_T ω - f₀ ω - grad_disp ω ≥ -R ω) :
    Real.log (Z₁ / Z₀) ≤ ∫ ω, R ω ∂ν₀ := by
  have hsum_d_int : Integrable (fun ω => ∑ k : ι, (d k ω - 1)) ν₀ :=
    integrable_finsetSum _ fun k _ => hd_int k
  let Δ : Ω → ℝ := fun ω => (∑ k : ι, (d k ω - 1)) - grad_disp ω
  have hΔ_int : Integrable Δ ν₀ := hsum_d_int.sub hgrad_int
  have hpw : ∀ᵐ ω ∂ν₀,
      Real.log (Z₁ / Z₀) ≤ R ω + Δ ω := by
    filter_upwards [hpush, henv] with ω ⟨hd_pos, hrat⟩ henv_ω
    have hprod_pos : 0 < ∏ k : ι, d k ω :=
      Finset.prod_pos fun k _ => hd_pos k
    have hlog_prod :
        Real.log (∏ k : ι, d k ω) = ∑ k : ι, Real.log (d k ω) := by
      exact Real.log_prod (fun k _ => ne_of_gt (hd_pos k))
    have hlog_eq :
        Real.log (Z₁ / Z₀) = (f₀ ω - f₁_T ω) + ∑ k : ι, Real.log (d k ω) := by
      rw [hrat, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hprod_pos),
        Real.log_exp, hlog_prod]
    have hlog_le :
        (∑ k : ι, Real.log (d k ω)) ≤ ∑ k : ι, (d k ω - 1) :=
      Finset.sum_le_sum fun k _ => Real.log_le_sub_one_of_pos (hd_pos k)
    dsimp [Δ]
    linarith
  have hint_rhs : Integrable (fun ω => R ω + Δ ω) ν₀ := hR_int.add hΔ_int
  have hint_mono := integral_mono_ae (integrable_const _) hint_rhs hpw
  have hΔ_int_eq : (∫ ω, Δ ω ∂ν₀) = (∫ ω, (∑ k : ι, (d k ω - 1)) ∂ν₀) - ∫ ω, grad_disp ω ∂ν₀ := by
    dsimp [Δ]
    exact integral_sub hsum_d_int hgrad_int
  rw [integral_const, probReal_univ, one_smul, integral_add hR_int hΔ_int, hΔ_int_eq] at hint_mono
  linarith

/-- **Explicit `§8` Axial-Mean Decomposition under Determinant-Free Quantile Comparison**:
When the remainder `R ω = R_quad ω + ∑_{a=0}^2 c_a x_a(ω)` splits into a nonlinear cap remainder
`R_quad` plus a linear shift in local tangent coordinates `x : Fin 3 → Ω → ℝ`, the determinant-free
log-ratio bound evaluates to `∫ R_quad ∂ν₀ + ∑_a c_a m_a` (`m_a = ∫ x_a ∂ν₀`), vanishing on the
linear term when full `SU(2)` symmetry forces `m = 0` (`L ≥ L₀`) and bounded by
`∫ R_quad ∂ν₀ + ∑_a |c_a| |m_a|` in the `§8` short-torus `U(1)` holonomy regime. -/
theorem knotheRosenblatt_axialMean_shift_bound
    {Ω : Type*} [MeasurableSpace Ω] {ν₀ : Measure Ω} [IsProbabilityMeasure ν₀]
    {R_quad : Ω → ℝ} {c : Fin 3 → ℝ} {x : Fin 3 → Ω → ℝ}
    (hRq : Integrable R_quad ν₀) (hx : ∀ a : Fin 3, Integrable (x a) ν₀) :
    (∫ ω, (R_quad ω + ∑ a : Fin 3, c a * x a ω) ∂ν₀) =
      (∫ ω, R_quad ω ∂ν₀) + ∑ a : Fin 3, c a * (∫ ω, x a ω ∂ν₀) ∧
    (∫ ω, (R_quad ω + ∑ a : Fin 3, c a * x a ω) ∂ν₀) ≤
      (∫ ω, R_quad ω ∂ν₀) + ∑ a : Fin 3, |c a| * |∫ ω, x a ω ∂ν₀| := by
  have hlin_int : Integrable (fun ω => ∑ a : Fin 3, c a * x a ω) ν₀ :=
    integrable_finsetSum _ fun a _ => (hx a).const_mul (c a)
  have heq :
      (∫ ω, (R_quad ω + ∑ a : Fin 3, c a * x a ω) ∂ν₀) =
        (∫ ω, R_quad ω ∂ν₀) + ∑ a : Fin 3, c a * (∫ ω, x a ω ∂ν₀) := by
    rw [integral_add hRq hlin_int, integral_finsetSum _ fun a _ => (hx a).const_mul (c a)]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    exact integral_const_mul (c a) (x a)
  refine ⟨heq, ?_⟩
  rw [heq]
  have hsum_le :
      (∑ a : Fin 3, c a * (∫ ω, x a ω ∂ν₀)) ≤
        ∑ a : Fin 3, |c a| * |∫ ω, x a ω ∂ν₀| := by
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← abs_mul]
    exact le_abs_self _
  linarith

/-- 3-vector dot product `∑_{a=0}^2 u_a v_a` for imaginary quaternion components. -/
def quat3Dot (u v : Fin 3 → ℝ) : ℝ :=
  ∑ a : Fin 3, u a * v a

/-- 3-vector squared Euclidean norm `∑_{a=0}^2 u_a²`. -/
def quat3NormSq (u : Fin 3 → ℝ) : ℝ :=
  ∑ a : Fin 3, (u a) ^ 2

/-- 3-vector cross product `u × v` for imaginary quaternion multiplication. -/
def quat3Cross (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- **Exact Algebraic Norm-Square Identity for Quaternion External-Rotation Coupling (`Eq. 6.3`)**:
For any quaternion `E = (L, p) ∈ ℝ × ℝ³`, unit displacement `d = (d₀, d_v) ∈ S³`
(`d₀² + ‖d_v‖² = 1`), and pin/mass shift `γ ∈ ℝ`, setting
`E ·_ℍ d = (W₀, W_v) = (L d₀ - p · d_v, L d_v + d₀ p + p × d_v)`, we have the exact identity
`(W₀ + γ)² + ‖W_v - p‖² = (L + γ)² + 2 (‖p‖² - γ L) (1 - d₀) - 2 (L + γ) (p · d_v)`. -/
theorem fullGroup_su2_externalRotation_normSq_eq
    (L γ d₀ : ℝ) (p dv : Fin 3 → ℝ)
    (hd : d₀ ^ 2 + quat3NormSq dv = 1) :
    let W₀ : ℝ := L * d₀ - quat3Dot p dv
    let Wv : Fin 3 → ℝ := fun a => L * dv a + d₀ * p a + quat3Cross p dv a
    (W₀ + γ) ^ 2 + quat3NormSq (fun a => Wv a - p a) =
      (L + γ) ^ 2 + 2 * (quat3NormSq p - γ * L) * (1 - d₀) -
        2 * (L + γ) * quat3Dot p dv := by
  intro W₀ Wv
  have hd_expand : (dv 0) ^ 2 + (dv 1) ^ 2 + (dv 2) ^ 2 = 1 - d₀ ^ 2 := by
    unfold quat3NormSq at hd
    rw [Fin.sum_univ_three] at hd
    linarith
  dsimp [W₀, Wv]
  unfold quat3NormSq quat3Dot quat3Cross
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc
    (L * d₀ - (p 0 * dv 0 + p 1 * dv 1 + p 2 * dv 2) + γ) ^ 2 +
        ((L * dv 0 + d₀ * p 0 + (p 1 * dv 2 - p 2 * dv 1) - p 0) ^ 2 +
         (L * dv 1 + d₀ * p 1 + (p 2 * dv 0 - p 0 * dv 2) - p 1) ^ 2 +
         (L * dv 2 + d₀ * p 2 + (p 0 * dv 1 - p 1 * dv 0) - p 2) ^ 2)
      = (L ^ 2 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) *
          (d₀ ^ 2 + ((dv 0) ^ 2 + (dv 1) ^ 2 + (dv 2) ^ 2)) +
        (γ ^ 2 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) + 2 * γ * L * d₀ -
          2 * d₀ * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) -
          2 * (L + γ) * (p 0 * dv 0 + p 1 * dv 1 + p 2 * dv 2)) := by
          ring
    _ = (L + γ) ^ 2 + 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - γ * L) * (1 - d₀) -
          2 * (L + γ) * (p 0 * dv 0 + p 1 * dv 1 + p 2 * dv 2) := by
          rw [hd_expand]
          ring

/-- **Full-Group `SU(2)` External Rotation Lower Bound up to `θ = π` (`Eq. 6.3`)**:
For any `E = (L, p) ∈ ℝ × ℝ³`, `γ ∈ ℝ` with `0 < L + γ`, good unit quaternion `d = (d₀, d_v) ∈ S³`
(`d₀² + ‖d_v‖² = 1`, `s(d) = 1 - d₀`), and **every** external unit quaternion `R = (r₀, r_v) ∈ S³`
(`r₀² + ‖r_v‖² = 1`, `s(R) = 1 - r₀`, covering the entire group `SU(2)` including `θ = π` /
`r₀ = -1`), writing `W_d = E ·_ℍ d = (W₀, W_v)`,
`-(r₀ W₀ + r_v · W_v) + L + p · r_v + γ (1 - r₀) ≥ (p · d_v) - ((‖p‖² - γ L) / (L + γ)) (1 - d₀)`,
bypassing post-equator chord concavity while restricting expansion strictly to `d`. -/
theorem fullGroup_su2_externalRotation_min
    {L γ d₀ r₀ : ℝ} {p dv rv : Fin 3 → ℝ}
    (hLγ : 0 < L + γ)
    (hd : d₀ ^ 2 + quat3NormSq dv = 1)
    (hR : r₀ ^ 2 + quat3NormSq rv = 1) :
    let W₀ : ℝ := L * d₀ - quat3Dot p dv
    let Wv : Fin 3 → ℝ := fun a => L * dv a + d₀ * p a + quat3Cross p dv a
    let u : ℝ := (quat3NormSq p - γ * L) / (L + γ)
    quat3Dot p dv - u * (1 - d₀) ≤
      -(r₀ * W₀ + quat3Dot rv Wv) + L + quat3Dot p rv + γ * (1 - r₀) := by
  intro W₀ Wv u
  let A₀ : ℝ := W₀ + γ
  let Av : Fin 3 → ℝ := fun a => Wv a - p a
  let X : ℝ := A₀ ^ 2 + quat3NormSq Av
  have hX_nonneg : 0 ≤ X := by
    dsimp [X]
    unfold quat3NormSq
    exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ => sq_nonneg _)
  have hX_eq :
      X = (L + γ) ^ 2 + 2 * (quat3NormSq p - γ * L) * (1 - d₀) -
        2 * (L + γ) * quat3Dot p dv :=
    fullGroup_su2_externalRotation_normSq_eq L γ d₀ p dv hd
  have hlin_rewrite :
      -(r₀ * W₀ + quat3Dot rv Wv) + L + quat3Dot p rv + γ * (1 - r₀) =
        (L + γ) - (r₀ * A₀ + quat3Dot rv Av) := by
    dsimp [A₀, Av]
    unfold quat3Dot
    simp only [Fin.sum_univ_three]
    ring
  have hcs_sq : (r₀ * A₀ + quat3Dot rv Av) ^ 2 ≤ X := by
    have hR_exp : r₀ ^ 2 + ((rv 0) ^ 2 + (rv 1) ^ 2 + (rv 2) ^ 2) = 1 := by
      unfold quat3NormSq at hR
      rw [Fin.sum_univ_three] at hR
      linarith
    have hlagrange :
        (r₀ ^ 2 + ((rv 0) ^ 2 + (rv 1) ^ 2 + (rv 2) ^ 2)) *
          (A₀ ^ 2 + ((Av 0) ^ 2 + (Av 1) ^ 2 + (Av 2) ^ 2)) -
          (r₀ * A₀ + (rv 0 * Av 0 + rv 1 * Av 1 + rv 2 * Av 2)) ^ 2 =
        (r₀ * Av 0 - rv 0 * A₀) ^ 2 + (r₀ * Av 1 - rv 1 * A₀) ^ 2 +
          (r₀ * Av 2 - rv 2 * A₀) ^ 2 + (rv 0 * Av 1 - rv 1 * Av 0) ^ 2 +
          (rv 0 * Av 2 - rv 2 * Av 0) ^ 2 + (rv 1 * Av 2 - rv 2 * Av 1) ^ 2 := by
      ring
    have hnonneg_diff :
        0 ≤ (r₀ ^ 2 + ((rv 0) ^ 2 + (rv 1) ^ 2 + (rv 2) ^ 2)) *
          (A₀ ^ 2 + ((Av 0) ^ 2 + (Av 1) ^ 2 + (Av 2) ^ 2)) -
          (r₀ * A₀ + (rv 0 * Av 0 + rv 1 * Av 1 + rv 2 * Av 2)) ^ 2 := by
      rw [hlagrange]
      positivity
    dsimp [X]
    unfold quat3NormSq quat3Dot
    simp only [Fin.sum_univ_three]
    rw [hR_exp, one_mul] at hnonneg_diff
    linarith
  have hcs : r₀ * A₀ + quat3Dot rv Av ≤ Real.sqrt X := by
    by_cases hpos : 0 ≤ r₀ * A₀ + quat3Dot rv Av
    · rw [← Real.sqrt_sq hpos]
      exact Real.sqrt_le_sqrt hcs_sq
    · exact le_trans (le_of_lt (lt_of_not_ge hpos)) (Real.sqrt_nonneg X)
  have hsqrt_le : Real.sqrt X ≤ ((L + γ) ^ 2 + X) / (2 * (L + γ)) := by
    have hdenom : 0 < 2 * (L + γ) := by linarith
    have hrhs_nonneg : 0 ≤ ((L + γ) ^ 2 + X) / (2 * (L + γ)) :=
      div_nonneg (by nlinarith) (le_of_lt hdenom)
    rw [← Real.sqrt_sq hrhs_nonneg]
    apply Real.sqrt_le_sqrt
    have hdiff :
        (((L + γ) ^ 2 + X) / (2 * (L + γ))) ^ 2 - X =
          (X - (L + γ) ^ 2) ^ 2 / (4 * (L + γ) ^ 2) := by
      have hne : L + γ ≠ 0 := ne_of_gt hLγ
      field_simp [hne]
      ring
    have hdiff_nonneg : 0 ≤ (X - (L + γ) ^ 2) ^ 2 / (4 * (L + γ) ^ 2) := by positivity
    linarith
  have hbound :
      (L + γ) - (((L + γ) ^ 2 + X) / (2 * (L + γ))) =
        quat3Dot p dv - u * (1 - d₀) := by
    dsimp [u]
    rw [hX_eq]
    have hne : L + γ ≠ 0 := ne_of_gt hLγ
    field_simp [hne]
    ring
  rw [hlin_rewrite]
  linarith

end DeterminantFreeTransportAndFullGroupRotation

/-! ## Section 4: Chebyshev Axial-Mean Bootstrap, KP Certificates & `RT-63`/`RT-64` Terminal-Gate Interface -/

section ChebyshevBootstrapAndTerminalInterface

/-- **Continuous Connected-Path Axial-Mean Bootstrap (`§8.2` Short-Torus Continuity Argument)**:
If a continuous axial-mean envelope `g : ℝ → ℝ` along an interpolation `t ∈ [0, 1]` starts strictly
below the bootstrap cap (`g 0 < B`) and satisfies the strict self-improvement implication
`∀ t ∈ [0, 1], g t ≤ B → g t ≤ B_strict` with `B_strict < B`, then `g t ≤ B_strict < B` across the
entire interval `t ∈ [0, 1]`. -/
theorem continuous_axialMean_bootstrap_stays_below_cap
    {g : ℝ → ℝ} {B_strict B : ℝ}
    (hg : ContinuousOn g (Icc 0 1))
    (h0 : g 0 < B)
    (hstrict : B_strict < B)
    (hboot : ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ B → g t ≤ B_strict) :
    ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ B_strict := by
  intro t ht
  by_contra hgt
  have hlt_strict : B_strict < g t := lt_of_not_ge hgt
  have hgt_B : B < g t := by
    by_contra hle_B
    exact hgt (hboot t ht (le_of_not_gt hle_B))
  have hsub : Icc 0 t ⊆ Icc 0 1 := fun s hs => ⟨hs.1, le_trans hs.2 ht.2⟩
  have hmem_B : B ∈ Icc (g 0) (g t) := ⟨le_of_lt h0, le_of_lt hgt_B⟩
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc ht.1 (hg.mono hsub) hmem_B
  have hgs_le : g s ≤ B_strict := hboot s (hsub hs) (le_of_eq hgs)
  linarith

/-- **Kernel-Certified Kotecký–Preiss & Short-Torus Chebyshev Bootstrap Bounds
(`determinant-free-pinned-rg-b376-and-holonomy-bootstrap.md` §§1, 8)**:
1. Theorem A (`b₀ = 376`, `L ≥ 10000`): `31 * e * (11804 / 1000000) < 9947 / 10000 < 1` and species
   budgets `(72710 / 100000, 98546 / 100000, 31242 / 100000)` are all `< 1`.
2. Theorem B (`b₀ = 4300`, all even `L ≥ 2`): `62 * e * (4861 / 1000000) < 82 / 100 < 1`.
3. `§8` Chebyshev polynomial-inverse contraction (`T = 71 / 10`):
   `0 < (√(71/10) - 1) / (√(71/10) + 1) < 23 / 50 < 1` and `994056 / 10000 < 1032 / 10`. -/
theorem rg376_and_rg4300_kp_and_chebyshev_certificates :
    31 * Real.exp 1 * (11804 / 1000000 : ℝ) < 9947 / 10000 ∧
      62 * Real.exp 1 * (4861 / 1000000 : ℝ) < 82 / 100 ∧
      0 < (Real.sqrt (71 / 10) - 1) / (Real.sqrt (71 / 10) + 1) ∧
      (Real.sqrt (71 / 10) - 1) / (Real.sqrt (71 / 10) + 1) < 23 / 50 ∧
      (994056 / 10000 : ℝ) < 1032 / 10 := by
  have hexp : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hs_gt_one : (1 : ℝ) < Real.sqrt (71 / 10) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h27s_lt : 27 * Real.sqrt (71 / 10) < 73 := by
    have hsq : (27 * Real.sqrt (71 / 10)) ^ 2 < (73 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 71 / 10)]
      norm_num
    nlinarith [Real.sqrt_nonneg (71 / 10)]
  have hdenom_pos : 0 < Real.sqrt (71 / 10) + 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · norm_num at hexp ⊢
    linarith
  · norm_num at hexp ⊢
    linarith
  · exact div_pos (by linarith) hdenom_pos
  · rw [div_lt_iff₀ hdenom_pos]
    linarith

/-- Padé lower bound `2 (u - 1) / (u + 1) ≤ log u` for all `u ≥ 1`, proved by fundamental theorem of
calculus on `[1, u]` using `(d/dt)(log t - 2(t-1)/(t+1)) = (t - 1)² / (t (t + 1)²) ≥ 0`. -/
theorem two_mul_sub_div_add_le_log {u : ℝ} (hu : 1 ≤ u) :
    2 * (u - 1) / (u + 1) ≤ Real.log u := by
  let f : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1)
  let f' : ℝ → ℝ := fun t => (t - 1) ^ 2 / (t * (t + 1) ^ 2)
  have huIcc : uIcc 1 u = Icc 1 u := Set.uIcc_of_le hu
  have hf_deriv : ∀ t ∈ uIcc 1 u, HasDerivAt f (f' t) t := by
    rw [huIcc]
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have ht1_pos : 0 < t + 1 := by linarith
    have hd_log : HasDerivAt Real.log (t⁻¹) t := Real.hasDerivAt_log (ne_of_gt ht_pos)
    have hd_num : HasDerivAt (fun s => 2 * (s - 1)) 2 t := by
      simpa using ((hasDerivAt_id' t).sub_const (1 : ℝ)).const_mul (2 : ℝ)
    have hd_den : HasDerivAt (fun s => s + 1) 1 t := by
      simpa using (hasDerivAt_id' t).add_const (1 : ℝ)
    have hd_quot := hd_num.div hd_den (ne_of_gt ht1_pos)
    have hsub := hd_log.sub hd_quot
    convert hsub using 1
    dsimp [f']
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have ht1_ne : t + 1 ≠ 0 := ne_of_gt ht1_pos
    field_simp [ht_ne, ht1_ne]
    ring
  have hf'_cont : ContinuousOn f' (uIcc 1 u) := by
    rw [huIcc]
    refine ContinuousOn.div ((continuousOn_id.sub continuousOn_const).pow 2)
      (continuousOn_id.mul ((continuousOn_id.add continuousOn_const).pow 2)) ?_
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    positivity
  have hf'_int : IntervalIntegrable f' MeasureTheory.volume 1 u :=
    hf'_cont.intervalIntegrable
  have hftc : ∫ t in (1 : ℝ)..u, f' t = f u - f 1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv hf'_int
  have hint_nonneg : 0 ≤ ∫ t in (1 : ℝ)..u, f' t := by
    refine intervalIntegral.integral_nonneg hu fun t ht => ?_
    dsimp [f']
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    positivity
  have hf1 : f 1 = 0 := by
    dsimp [f]
    simp
  rw [hftc, hf1, sub_zero] at hint_nonneg
  dsimp [f] at hint_nonneg
  linarith

/-- **`RT-63` ↔ `Eq. 5.1` 4-Unflagged-Link Hadamard Elimination Savings Certificate**:
In `pair-step-two-stage-cap-and-convex-closure.md` §2 (`RT-63`), the 5-link tile Hadamard bound
`C_Had = ∑_{k=0}^4 (3/2) log(H_{kk} / m_k)` charges Gaussian determinant ratios on all 5 links of a
tile (`(2, 2, 7/4, 7/4, 13/4)` in Step A; `(7/4, 7/4, 3/2, 3/2, 17/8)` in Step B), whereas
determinant-free Knothe–Rosenblatt transport + sequential radial cap restoration (`Eq. 5.1`) charges
`(3/2) log(H_{k₀ k₀} / m_{k₀})` **only** on the exited link `k₀`, saving strictly more than
`466 / 105 > 4.438` nats (transverse) and `391 / 105 > 3.723` nats (`g`-link) in Step A, and
strictly more than `2741 / 870 > 3.150` nats (transverse) and `43 / 15 > 2.866` nats (`g`-link) in
Step B. -/
theorem rt63_determinantFree_unflagged_hadamard_savings :
    let cHadA : ℝ :=
      (3 / 2) * Real.log 2 + (3 / 2) * Real.log 2 +
      (3 / 2) * Real.log (7 / 4) + (3 / 2) * Real.log (7 / 4) +
      (3 / 2) * Real.log (13 / 4)
    let cHadB : ℝ :=
      (3 / 2) * Real.log (7 / 4) + (3 / 2) * Real.log (7 / 4) +
      (3 / 2) * Real.log (3 / 2) + (3 / 2) * Real.log (3 / 2) +
      (3 / 2) * Real.log (17 / 8)
    (466 / 105 : ℝ) ≤ cHadA - (3 / 2) * Real.log 2 ∧
      (391 / 105 : ℝ) ≤ cHadA - (3 / 2) * Real.log (13 / 4) ∧
      (2741 / 870 : ℝ) ≤ cHadB - (3 / 2) * Real.log (7 / 4) ∧
      (43 / 15 : ℝ) ≤ cHadB - (3 / 2) * Real.log (17 / 8) := by
  intro cHadA cHadB
  have hlog32 : (2 / 5 : ℝ) ≤ Real.log (3 / 2) := by
    have h := two_mul_sub_div_add_le_log (u := 3 / 2) (by norm_num)
    norm_num at h
    exact h
  have hlog2 : (24 / 35 : ℝ) ≤ Real.log 2 := by
    have h1 := two_mul_sub_div_add_le_log (u := 4 / 3) (by norm_num)
    have h2 : Real.log 2 = Real.log (4 / 3) + Real.log (3 / 2) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    norm_num at h1
    linarith
  have hlog74 : (5 / 9 : ℝ) ≤ Real.log (7 / 4) := by
    have h1 := two_mul_sub_div_add_le_log (u := 7 / 5) (by norm_num)
    have h2 := two_mul_sub_div_add_le_log (u := 5 / 4) (by norm_num)
    have h3 : Real.log (7 / 4) = Real.log (7 / 5) + Real.log (5 / 4) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    norm_num at h1 h2
    linarith
  have hlog134 : (122 / 105 : ℝ) ≤ Real.log (13 / 4) := by
    have h1 := two_mul_sub_div_add_le_log (u := 13 / 8) (by norm_num)
    have h3 : Real.log (13 / 4) = Real.log (13 / 8) + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    norm_num at h1
    linarith
  have hlog178 : (108 / 145 : ℝ) ≤ Real.log (17 / 8) := by
    have h1 := two_mul_sub_div_add_le_log (u := 17 / 12) (by norm_num)
    have h3 : Real.log (17 / 8) = Real.log (17 / 12) + Real.log (3 / 2) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    norm_num at h1
    linarith
  dsimp [cHadA, cHadB]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **`RT-64` Spatial-Section `L²` Quadrature Relaxation (`pair-step-two-stage-cap-and-convex-closure.md` §5)**:
On any measure space `(Ω, P)` and finite spatial tile slice `ι` (such as the `4³ = 64` spatial tiles
of `3 × 4³` vs `6 × 4³`), if tile remainders `r : ι → Ω → ℝ` have pairwise correlation factor
`C_corr ≥ 0` (`∑_{x,y} ∫ r_x r_y ∂P ≤ C_corr ∑_x ∫ r_x² ∂P`) and per-tile `L²` budget
`∫ r_x² ∂P ≤ δ_tile²`, then `∫ (∑_x r_x)² ∂P ≤ C_corr * |ι| * δ_tile²` (relaxing RMS amplitude by
`√(|ι| / C_corr)` — an exact `8×` gain on `|ι| = 64` uncorrelated tiles, certified at
`δ_tile = 1525 / 1000000` against `directed-slab`'s `δ²(1.06) = 14884 / 100000000`). -/
theorem spatialSection_l2_quadrature_relaxation
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {r : ι → Ω → ℝ} {C_corr δ_tile : ℝ}
    (hC_nonneg : 0 ≤ C_corr)
    (hr_prod_int : ∀ x y : ι, Integrable (fun ω => r x ω * r y ω) P)
    (hcorr :
      (∑ x : ι, ∑ y : ι, ∫ ω, r x ω * r y ω ∂P) ≤
        C_corr * ∑ x : ι, ∫ ω, (r x ω) ^ 2 ∂P)
    (htile : ∀ x : ι, (∫ ω, (r x ω) ^ 2 ∂P) ≤ δ_tile ^ 2) :
    (∫ ω, (∑ x : ι, r x ω) ^ 2 ∂P) ≤
      C_corr * (Fintype.card ι : ℝ) * δ_tile ^ 2 ∧
      (64 : ℝ) * (1525 / 1000000 : ℝ) ^ 2 = 14884 / 100000000 := by
  have hsq_eq :
      (fun ω => (∑ x : ι, r x ω) ^ 2) =
        fun ω => ∑ x : ι, ∑ y : ι, r x ω * r y ω := by
    funext ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
  have hinner_int : ∀ x : ι, Integrable (fun ω => ∑ y : ι, r x ω * r y ω) P :=
    fun x => integrable_finsetSum _ fun y _ => hr_prod_int x y
  have hint_expand :
      (∫ ω, (∑ x : ι, r x ω) ^ 2 ∂P) =
        ∑ x : ι, ∑ y : ι, ∫ ω, r x ω * r y ω ∂P := by
    rw [hsq_eq, integral_finsetSum _ fun x _ => hinner_int x]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact integral_finsetSum _ fun y _ => hr_prod_int x y
  have hsum_tile :
      (∑ x : ι, ∫ ω, (r x ω) ^ 2 ∂P) ≤ (Fintype.card ι : ℝ) * δ_tile ^ 2 := by
    calc
      (∑ x : ι, ∫ ω, (r x ω) ^ 2 ∂P) ≤ ∑ _x : ι, δ_tile ^ 2 :=
        Finset.sum_le_sum fun x _ => htile x
      _ = (Fintype.card ι : ℝ) * δ_tile ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine ⟨?_, by norm_num⟩
  rw [hint_expand]
  calc
    (∑ x : ι, ∑ y : ι, ∫ ω, r x ω * r y ω ∂P)
      ≤ C_corr * ∑ x : ι, ∫ ω, (r x ω) ^ 2 ∂P := hcorr
    _ ≤ C_corr * ((Fintype.card ι : ℝ) * δ_tile ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_tile hC_nonneg
    _ = C_corr * (Fintype.card ι : ℝ) * δ_tile ^ 2 := by ring

/-- **End-to-End Collar-Pinned & Holonomy-Shielded UV-to-Terminal Matched-Aspect Handoff**:
Combines:
1. `ssb_kStep_matchedAspect_descent` across `k` dyadic scale doublings (`R_w` window radius,
   identically cancelling all `k` step-dependent extensive free-energy scalars `v i`),
2. `boundaryPinned_logPartition_diff_le_of_tv_decay` absorbing any small-period `§8` collar-holonomy
   mismatch between the terminal `j = 0` (`3 × 4³` vs `6 × 4³`) free energies `logZ_short 0`,
   `logZ_long 0` and the reference tilted terminal log-ratios `Δ₀ + (2 Λ₃ - Λ₆)` via collar total-
   variation budgets `∑_b (D_b / 2) tv_b`, and
3. `twoCut_tilted_three_six_logRatio_bounds` at the `[1.04, 1.08]` `3 × 4³` vs `6 × 4³` terminal gate,
yielding a single volume-independent upper bound on `2 * logZ_short k - logZ_long k`. -/
theorem collarPinned_holonomy_shielded_terminal_handoff
    {ι_cut ι_col : Type*} [Fintype ι_cut] [Fintype ι_col]
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (R_w k : ℕ)
    (hconv : 16 * Real.exp (-(3 * c) * (R_w : ℝ)) < 1)
    (logZ_short logZ_long v θ_short θ_long : ℕ → ℝ)
    (hstep_short : ∀ i < k,
      logZ_short (i + 1) =
        v i * torusVolumeReal (matchedShort4D (2 ^ i * R_w)) + θ_short i + logZ_short i)
    (hstep_long : ∀ i < k,
      logZ_long (i + 1) =
        v i * torusVolumeReal (matchedLong4D (2 ^ i * R_w)) + θ_long i + logZ_long i)
    (herr_short : ∀ i < k,
      |θ_short i| ≤ C * torusVolumeReal (matchedShort4D (2 ^ i * R_w)) *
        Real.exp (-c * (3 * ((2 ^ i * R_w : ℕ) : ℝ))))
    (herr_long : ∀ i < k,
      |θ_long i| ≤ C * torusVolumeReal (matchedLong4D (2 ^ i * R_w)) *
        Real.exp (-c * (3 * ((2 ^ i * R_w : ℕ) : ℝ))))
    {L_col : ℝ → ℝ} {c_col : ι_col → ℝ → ℝ} {D_col tv_col : ι_col → ℝ}
    (hD_col : ∀ b : ι_col, 0 ≤ D_col b)
    (htv_col : ∀ b : ι_col, 0 ≤ tv_col b)
    (hc_col_cont : ∀ b : ι_col, Continuous (c_col b))
    (hL_col_deriv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt L_col (∑ b : ι_col, c_col b θ) θ)
    (hc_col_bound : ∀ b : ι_col, ∀ θ ∈ Icc (0 : ℝ) 1,
      |c_col b θ| ≤ (D_col b / 2) * tv_col b)
    {Δ₀ w m₃ m₆ Λ₃ Λ₆ : ℝ} {d_cut v_cut : ι_cut → ℝ}
    (hL_col_endpoints :
      L_col 1 = 2 * logZ_short 0 - logZ_long 0 ∧ L_col 0 = Δ₀ + (2 * Λ₃ - Λ₆))
    (hΔ₀_nn : 0 ≤ Δ₀) (hΔ₀_ub : Δ₀ ≤ 2 * w)
    (hm_diff : |m₃ - m₆| ≤ ∑ i : ι_cut, d_cut i * v_cut i)
    (hΛ₃_nn : 0 ≤ Λ₃ - 3 * m₃)
    (hΛ₃_ub : Λ₃ - 3 * m₃ ≤ (9 / 8 : ℝ) * (∑ i : ι_cut, d_cut i) ^ 2)
    (hΛ₆_nn : 0 ≤ Λ₆ - 6 * m₆)
    (hΛ₆_ub : Λ₆ - 6 * m₆ ≤ (9 / 2 : ℝ) * (∑ i : ι_cut, d_cut i) ^ 2) :
    2 * logZ_short k - logZ_long k ≤
      (2 * w + 6 * (∑ i : ι_cut, d_cut i * v_cut i) +
        (9 / 4 : ℝ) * (∑ i : ι_cut, d_cut i) ^ 2) +
      (∑ b : ι_col, (D_col b / 2) * tv_col b) +
      (768 * C * (R_w : ℝ) ^ 4) * Real.exp (-(3 * c) * (R_w : ℝ)) /
        (1 - 16 * Real.exp (-(3 * c) * (R_w : ℝ))) := by
  have hdescent := ssb_kStep_matchedAspect_descent hC hc R_w k hconv
    logZ_short logZ_long v θ_short θ_long hstep_short hstep_long herr_short herr_long
  have hcollar := boundaryPinned_logPartition_diff_le_of_tv_decay
    hD_col htv_col hc_col_cont hL_col_deriv hc_col_bound
  have hterm := (twoCut_tilted_three_six_logRatio_bounds
    hΔ₀_nn hΔ₀_ub hm_diff hΛ₃_nn hΛ₃_ub hΛ₆_nn hΛ₆_ub).2
  have hcollar_ub :
      (2 * logZ_short 0 - logZ_long 0) - (Δ₀ + (2 * Λ₃ - Λ₆)) ≤
        ∑ b : ι_col, (D_col b / 2) * tv_col b := by
    rw [← hL_col_endpoints.1, ← hL_col_endpoints.2]
    exact (abs_le.mp hcollar).2
  linarith

end ChebyshevBootstrapAndTerminalInterface

/-! ## Section 5: Gapless `1 ≤ j ≤ 11` (`[2.48, 4.151)`) Flat `U(1)_a` Holonomy Elimination via
    Local Collar Gauge-Trivialization & Macroscopic `(SSB)` Base-Window Closure -/

section ShortTorusHolonomyEliminationAndMacroscopicSSB

/-- **Anchor-Centered Local `U(1)_a` Holonomy-Trivializing Site Gauge Field (`Lattice4DWilson`)**:
Around any chosen anchor site `x₀ : Site4D L`, integrates the flat link angle `θ_μ / L_μ` radially
along `(x_μ - x_{0,μ}).val ∈ {0, …, L_μ - 1}` so that every non-wrapping link `(x, μ)` with
`(x_μ - x_{0,μ}).val + 1 < L_μ` is gauge-transformed identically to `1 : SUN 2`. -/
noncomputable def holonomyTrivializingGauge
    (L : Fin 4 → ℕ) (x₀ : Site4D L) (a : Fin 3) (θ : Fin 4 → ℝ) :
    Site4D L → SUN 2 :=
  fun x =>
    su2Rot a (∑ ν : Fin 4, (((x ν - x₀ ν).val : ℝ) * θ ν / (L ν : ℝ)))

/-- **Exact Off-Seam Local Gauge Elimination & On-Seam Concentration of `flatHolonomyConfig`**:
1. On **every** link `(x, μ) : Link4D L` not crossing the antipodal seam hyperplane from `x₀`
   (`(x μ - x₀ μ).val + 1 < L μ`, covering a contractible sub-box of full width
   `(L₀ - 1) × (L₁ - 1) × (L₂ - 1) × (L₃ - 1)` centered at `x₀`),
   `gaugeTransform (holonomyTrivializingGauge L x₀ a θ) (flatHolonomyConfig L a θ) (x, μ) = 1`.
2. On the unique antipodal seam hyperplane `(x μ - x₀ μ).val + 1 = L μ`, the gauge-transformed link
   carries the concentrated period holonomy `su2Rot a (θ μ)`. -/
theorem gaugeTransform_flatHolonomyConfig_off_and_on_seam
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (x₀ : Site4D L) (a : Fin 3) (θ : Fin 4 → ℝ) (x : Site4D L) (μ : Fin 4) :
    ((x μ - x₀ μ).val + 1 < L μ →
      gaugeTransform (holonomyTrivializingGauge L x₀ a θ)
        (flatHolonomyConfig L a θ) (x, μ) = 1) ∧
    ((x μ - x₀ μ).val + 1 = L μ →
      gaugeTransform (holonomyTrivializingGauge L x₀ a θ)
        (flatHolonomyConfig L a θ) (x, μ) = su2Rot a (θ μ)) := by
  have hL : (L μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (L μ))
  have hshift_sub :
      ∀ ν : Fin 4, ν ≠ μ → (shiftSite x μ ν - x₀ ν) = (x ν - x₀ ν) := by
    intro ν hν
    simp [shiftSite, Function.update_of_ne hν]
  have hshift_self : (shiftSite x μ μ - x₀ μ) = (x μ - x₀ μ) + 1 := by
    simp [shiftSite]
    ring
  have hsum_diff :
      (∑ ν : Fin 4, (((shiftSite x μ ν - x₀ ν).val : ℝ) * θ ν / (L ν : ℝ))) -
        (∑ ν : Fin 4, (((x ν - x₀ ν).val : ℝ) * θ ν / (L ν : ℝ))) =
      ((((shiftSite x μ μ - x₀ μ).val : ℝ) - ((x μ - x₀ μ).val : ℝ)) * θ μ / (L μ : ℝ)) := by
    rw [← Finset.sum_sub_distrib,
      Finset.sum_eq_single μ]
    · ring
    · intro ν _ hν
      rw [hshift_sub ν hν, sub_self]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ μ))
  constructor
  · intro hlt
    have hval_add : ((shiftSite x μ μ - x₀ μ).val : ℝ) = ((x μ - x₀ μ).val : ℝ) + 1 := by
      rw [hshift_self]
      have hcast : (x μ - x₀ μ) + 1 = ((((x μ - x₀ μ).val + 1 : ℕ) : ZMod (L μ))) := by
        push_cast
        simp
      rw [hcast, ZMod.val_natCast_of_lt hlt]
      push_cast
      ring
    unfold gaugeTransform holonomyTrivializingGauge flatHolonomyConfig
    dsimp only
    rw [su2Rot_inv, su2Rot_add, su2Rot_add]
    have hangle :
        (∑ ν : Fin 4, (((x ν - x₀ ν).val : ℝ) * θ ν / (L ν : ℝ))) +
            θ μ / (L μ : ℝ) +
            -(∑ ν : Fin 4, (((shiftSite x μ ν - x₀ ν).val : ℝ) * θ ν / (L ν : ℝ))) = 0 := by
      have hsub :
          (∑ ν : Fin 4, (((x ν - x₀ ν).val : ℝ) * θ ν / (L ν : ℝ))) +
              θ μ / (L μ : ℝ) +
              -(∑ ν : Fin 4, (((shiftSite x μ ν - x₀ ν).val : ℝ) * θ ν / (L ν : ℝ))) =
            θ μ / (L μ : ℝ) -
              ((∑ ν : Fin 4, (((shiftSite x μ ν - x₀ ν).val : ℝ) * θ ν / (L ν : ℝ))) -
                (∑ ν : Fin 4, (((x ν - x₀ ν).val : ℝ) * θ ν / (L ν : ℝ)))) := by ring
      rw [hsub, hsum_diff, hval_add]
      ring
    rw [hangle, su2Rot_zero]
  · intro hseam
    have hval_zero : ((shiftSite x μ μ - x₀ μ).val : ℝ) = 0 := by
      rw [hshift_self]
      have hcast : (x μ - x₀ μ) + 1 = (0 : ZMod (L μ)) := by
        have h1 : (x μ - x₀ μ) + 1 = ((((x μ - x₀ μ).val + 1 : ℕ) : ZMod (L μ))) := by
          push_cast
          simp
        rw [h1, hseam, ZMod.natCast_self]
      rw [hcast, ZMod.val_zero, Nat.cast_zero]
    unfold gaugeTransform holonomyTrivializingGauge flatHolonomyConfig
    dsimp only
    rw [su2Rot_inv, su2Rot_add, su2Rot_add]
    congr 1
    have hsub :
        (∑ ν : Fin 4, (((x ν - x₀ ν).val : ℝ) * θ ν / (L ν : ℝ))) +
            θ μ / (L μ : ℝ) +
            -(∑ ν : Fin 4, (((shiftSite x μ ν - x₀ ν).val : ℝ) * θ ν / (L ν : ℝ))) =
          θ μ / (L μ : ℝ) -
            ((∑ ν : Fin 4, (((shiftSite x μ ν - x₀ ν).val : ℝ) * θ ν / (L ν : ℝ))) -
              (∑ ν : Fin 4, (((x ν - x₀ ν).val : ℝ) * θ ν / (L ν : ℝ)))) := by ring
    have hseam_r : ((x μ - x₀ μ).val : ℝ) = (L μ : ℝ) - 1 := by
      have hc : (((x μ - x₀ μ).val + 1 : ℕ) : ℝ) = (L μ : ℝ) := by exact_mod_cast hseam
      push_cast at hc
      linarith
    rw [hsub, hsum_diff, hval_zero, hseam_r]
    field_simp [hL]
    ring

/-- Trivial (`θ = 0`) flat vacuum configuration `U_e ≡ 1 : SUN 2` on `Link4D L`. -/
def trivialGaugeConfig (L : Fin 4 → ℕ) : GaugeConfig 2 L :=
  fun _ => 1

lemma plaquetteHolonomy_trivialGaugeConfig_eq_one
    {L : Fin 4 → ℕ} (p : Plaquette4D L) :
    plaquetteHolonomy (trivialGaugeConfig L) p = 1 := by
  unfold plaquetteHolonomy trivialGaugeConfig
  simp

lemma wilsonAction_splice_holonomyTrivializingGauge_eq
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (x₀ : Site4D L) (a : Fin 3) (θ : Fin 4 → ℝ)
    (W B : Finset (Link4D L))
    (hW_off : ∀ e ∈ W, (e.1 e.2 - x₀ e.2).val + 1 < L e.2)
    (hB_sub : ∀ e : Link4D L,
      (∃ p : Plaquette4D L, e ∈ plaquetteEdgeSet p ∧ ∃ b ∈ B, b ∈ plaquetteEdgeSet p) → e ∈ W)
    (X : GaugeConfig 2 L) :
    wilsonAction β
      (spliceConfig B X
        (gaugeTransform (holonomyTrivializingGauge L x₀ a θ) (flatHolonomyConfig L a θ))) =
      wilsonAction β (spliceConfig B X (trivialGaugeConfig L)) := by
  have hsplice_on_W :
      ∀ e : Link4D L, e ∈ W →
        spliceConfig B X
          (gaugeTransform (holonomyTrivializingGauge L x₀ a θ) (flatHolonomyConfig L a θ)) e =
          spliceConfig B X (trivialGaugeConfig L) e := by
    intro e he
    by_cases heB : e ∈ B
    · simp [spliceConfig, heB]
    · simp only [spliceConfig, heB, ↓reduceIte, trivialGaugeConfig]
      exact (gaugeTransform_flatHolonomyConfig_off_and_on_seam x₀ a θ e.1 e.2).1 (hW_off e he)
  unfold wilsonAction
  refine congr_arg (fun s : ℝ => β * s) (Finset.sum_congr rfl fun p _ => ?_)
  by_cases hpB : ∃ b ∈ B, b ∈ plaquetteEdgeSet p
  · have hp_eq :
        plaquetteHolonomy
          (spliceConfig B X
            (gaugeTransform (holonomyTrivializingGauge L x₀ a θ) (flatHolonomyConfig L a θ))) p =
          plaquetteHolonomy (spliceConfig B X (trivialGaugeConfig L)) p := by
      apply plaquetteHolonomy_congr
      intro e he
      exact hsplice_on_W e (hB_sub e ⟨p, he, hpB⟩)
    rw [hp_eq]
  · push Not at hpB
    have hp1 :
        plaquetteHolonomy
          (spliceConfig B X
            (gaugeTransform (holonomyTrivializingGauge L x₀ a θ) (flatHolonomyConfig L a θ))) p =
          plaquetteHolonomy
            (gaugeTransform (holonomyTrivializingGauge L x₀ a θ) (flatHolonomyConfig L a θ)) p := by
      apply plaquetteHolonomy_congr
      intro e he
      have heB : e ∉ B := fun hb => hpB e hb he
      simp [spliceConfig, heB]
    have hp2 :
        plaquetteHolonomy (spliceConfig B X (trivialGaugeConfig L)) p =
          plaquetteHolonomy (trivialGaugeConfig L) p := by
      apply plaquetteHolonomy_congr
      intro e he
      have heB : e ∉ B := fun hb => hpB e hb he
      simp [spliceConfig, heB]
    rw [hp1, hp2, trace_plaquetteHolonomy_gaugeTransform,
      plaquetteHolonomy_flatHolonomyConfig_eq_one,
      plaquetteHolonomy_trivialGaugeConfig_eq_one]

/-- **Collar-Pinned Conditional Interior Free-Energy & Block-Spin Holonomy Elimination (`1 ≤ j ≤ 11`)**:
On any 4D periodic torus `L` (including every small-period matched-aspect box `1 ≤ j ≤ 11`, where
`L₀ = 3 · 2^j ≥ 6` and `L_{1,2,3} = 4 · 2^j ≥ 8`), let `W ⊆ Link4D L` be any local collar-shielded
window avoiding the antipodal seam from `x₀` (`∀ e ∈ W, (e.1 e.2 - x₀ e.2).val + 1 < L e.2`),
`B ⊆ W` any interior link block whose incident plaquette edges lie inside `W`, `F` any gauge-invariant
local observable supported on `W`, and `Φ : GaugeConfig 2 L → GaugeConfig 2 L → ℝ` any gauge-invariant
local pinning / effective interaction whose coarse reference argument is supported on `W`.
Then for **every** flat torus holonomy `V_θ = flatHolonomyConfig L a θ` (`θ ∈ ℝ⁴`) and collar
configuration `U : GaugeConfig 2 L`:
1. With pure flat-holonomy collar `U = V_θ`, `blockPartition 2 β B V_θ = blockPartition 2 β B (trivialGaugeConfig L)`
   and `blockHeatBath 2 β B F V_θ = blockHeatBath 2 β B F (trivialGaugeConfig L)` (**exact elimination of all
   `θ`-dependence**).
2. With arbitrary collar `U`, the pinned conditional interior integral around `V_θ` equals
   **identically** the `θ = 0` (`V ≡ 1`, full `SU(2)`-symmetric, zero axial drift) pinned interior
   integral evaluated at the gauge-rotated collar `gaugeTransform (holonomyTrivializingGauge L x₀ a θ) U`,
   confining all global torus holonomy dependence strictly to the collar boundary marginal. -/
theorem collarPinned_flatHolonomy_local_elimination
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (x₀ : Site4D L) (a : Fin 3) (θ : Fin 4 → ℝ)
    (W B : Finset (Link4D L))
    (hW_off : ∀ e ∈ W, (e.1 e.2 - x₀ e.2).val + 1 < L e.2)
    (hB_sub : ∀ e : Link4D L,
      (∃ p : Plaquette4D L, e ∈ plaquetteEdgeSet p ∧ ∃ b ∈ B, b ∈ plaquetteEdgeSet p) → e ∈ W)
    {F : GaugeConfig 2 L → ℝ} (hF_inv : IsGaugeInvariant F)
    (hF_loc : ∀ U₁ U₂ : GaugeConfig 2 L, (∀ e ∈ W, U₁ e = U₂ e) → F U₁ = F U₂)
    {Φ : GaugeConfig 2 L → GaugeConfig 2 L → ℝ}
    (hΦ_gauge : ∀ (g : Site4D L → SUN 2) (V U : GaugeConfig 2 L),
      Φ (gaugeTransform g V) (gaugeTransform g U) = Φ V U)
    (hΦ_loc : ∀ (V₁ V₂ U : GaugeConfig 2 L),
      (∀ e ∈ W, V₁ e = V₂ e) → Φ V₁ U = Φ V₂ U) :
    (blockPartition 2 β B (flatHolonomyConfig L a θ) =
        blockPartition 2 β B (trivialGaugeConfig L) ∧
      blockHeatBath 2 β B F (flatHolonomyConfig L a θ) =
        blockHeatBath 2 β B F (trivialGaugeConfig L)) ∧
    (∀ U : GaugeConfig 2 L,
      (∫ X : GaugeConfig 2 L,
          boltzmannWeight β (spliceConfig B X U) *
            Real.exp (-Φ (flatHolonomyConfig L a θ) (spliceConfig B X U))
            ∂(configHaar 2 L)) =
        ∫ X : GaugeConfig 2 L,
          boltzmannWeight β
            (spliceConfig B X (gaugeTransform (holonomyTrivializingGauge L x₀ a θ) U)) *
            Real.exp (-Φ (trivialGaugeConfig L)
              (spliceConfig B X (gaugeTransform (holonomyTrivializingGauge L x₀ a θ) U)))
            ∂(configHaar 2 L)) := by
  have hgV_on_W :
      ∀ e ∈ W,
        gaugeTransform (holonomyTrivializingGauge L x₀ a θ) (flatHolonomyConfig L a θ) e =
          trivialGaugeConfig L e := by
    intro e he
    exact (gaugeTransform_flatHolonomyConfig_off_and_on_seam x₀ a θ e.1 e.2).1 (hW_off e he)
  have hsplice_on_W :
      ∀ (X : GaugeConfig 2 L) (e : Link4D L), e ∈ W →
        spliceConfig B X
          (gaugeTransform (holonomyTrivializingGauge L x₀ a θ) (flatHolonomyConfig L a θ)) e =
          spliceConfig B X (trivialGaugeConfig L) e := by
    intro X e he
    by_cases heB : e ∈ B
    · simp [spliceConfig, heB]
    · simp only [spliceConfig, heB, ↓reduceIte]
      exact hgV_on_W e he
  have hboltz_splice_eq :
      ∀ X : GaugeConfig 2 L,
        boltzmannWeight β
          (spliceConfig B X
            (gaugeTransform (holonomyTrivializingGauge L x₀ a θ) (flatHolonomyConfig L a θ))) =
          boltzmannWeight β (spliceConfig B X (trivialGaugeConfig L)) := by
    intro X
    simp only [boltzmannWeight,
      wilsonAction_splice_holonomyTrivializingGauge_eq β x₀ a θ W B hW_off hB_sub X]
  have hpart_eq :
      blockPartition 2 β B (flatHolonomyConfig L a θ) =
        blockPartition 2 β B (trivialGaugeConfig L) := by
    rw [← blockPartition_gaugeTransform 2 β B
      (holonomyTrivializingGauge L x₀ a θ) (flatHolonomyConfig L a θ)]
    unfold blockPartition
    exact integral_congr_ae (Eventually.of_forall hboltz_splice_eq)
  have hhb_eq :
      blockHeatBath 2 β B F (flatHolonomyConfig L a θ) =
        blockHeatBath 2 β B F (trivialGaugeConfig L) := by
    have hF_g :
        blockHeatBath 2 β B F (flatHolonomyConfig L a θ) =
          blockHeatBath 2 β B F
            (gaugeTransform (holonomyTrivializingGauge L x₀ a θ) (flatHolonomyConfig L a θ)) :=
      ((IsGaugeInvariant.blockHeatBath hF_inv β B)
        (holonomyTrivializingGauge L x₀ a θ) (flatHolonomyConfig L a θ)).symm
    rw [hF_g]
    unfold blockHeatBath
    rw [blockPartition_gaugeTransform 2 β B
      (holonomyTrivializingGauge L x₀ a θ) (flatHolonomyConfig L a θ), hpart_eq]
    refine congr_arg (fun z : ℝ => z / blockPartition 2 β B (trivialGaugeConfig L)) ?_
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    dsimp only
    rw [hboltz_splice_eq X, hF_loc _ _ (hsplice_on_W X)]
  refine ⟨⟨hpart_eq, hhb_eq⟩, ?_⟩
  intro U
  rw [← integral_configHaar_gaugeTransform (holonomyTrivializingGauge L x₀ a θ)
    (fun X =>
      boltzmannWeight β
        (spliceConfig B X (gaugeTransform (holonomyTrivializingGauge L x₀ a θ) U)) *
        Real.exp (-Φ (trivialGaugeConfig L)
          (spliceConfig B X (gaugeTransform (holonomyTrivializingGauge L x₀ a θ) U))))]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  dsimp only
  rw [spliceConfig_gaugeTransform, boltzmannWeight_gaugeTransform]
  have hΦ_eq :
      Φ (trivialGaugeConfig L)
        (gaugeTransform (holonomyTrivializingGauge L x₀ a θ) (spliceConfig B X U)) =
        Φ (flatHolonomyConfig L a θ) (spliceConfig B X U) := by
    calc
      Φ (trivialGaugeConfig L)
          (gaugeTransform (holonomyTrivializingGauge L x₀ a θ) (spliceConfig B X U))
        = Φ (gaugeTransform (holonomyTrivializingGauge L x₀ a θ) (flatHolonomyConfig L a θ))
            (gaugeTransform (holonomyTrivializingGauge L x₀ a θ) (spliceConfig B X U)) :=
            (hΦ_loc _ _ _ hgV_on_W).symm
      _ = Φ (flatHolonomyConfig L a θ) (spliceConfig B X U) :=
            hΦ_gauge (holonomyTrivializingGauge L x₀ a θ)
              (flatHolonomyConfig L a θ) (spliceConfig B X U)
  rw [hΦ_eq]

/-- **Gapless Multi-Stage `(SSB)` Macroscopic Base-Window Closure Eliminating the `1 ≤ j ≤ 11`
(`b₀ ∈ [2.48, 4.151)`) Short-Torus Regime (`R_w = 4096 = 2¹²`, `c = 0.00552`)**:
Because `WilsonMatchedLimit.Test.spectrum` at `s = 1` on `[1.04, 1.08]` establishes physical
transfer separation `c = 552 / 100000` across **all** integer spatial sides `L ≥ 6`, choosing the
`(SSB)` exit base-window scale `R_w = 4096` (`4 * R_w = 16384 ≥ 6`) simultaneously achieves:
1. **Universal Large-Even-Torus Coverage Across All Steps `j ≥ 0` (Including `0 ≤ j ≤ 11`)**:
   At **every** dyadic step `j : ℕ`, `12288 ≤ matchedShort4D (2^j * 4096) μ`,
   `16384 ≤ matchedLong4D (2^j * 4096) μ` (`> 10000`), and all four periods of both boxes are even,
   completely eliminating the `L_μ < 10000` short-torus holonomy gap on `[2.48, 4.151)`.
2. **Negligible All-Step Winding Remainder (`< 10⁻¹⁰ < 0.00028` Terminal Allowance)**:
   For `C = 1` and `c = 552 / 100000`, `16 * exp(-3 c · 4096) < 10⁻²⁰ < 1`, the infinite `k`-step
   winding budget satisfies
   `(768 · 4096⁴) exp(-3 c · 4096) / (1 - 16 exp(-3 c · 4096)) < 1 / 10¹⁰ < 28 / 100000`,
   and for **every** step count `k : ℕ`,
   `2 * logZ_short k - logZ_long k ≤ (2 * logZ_short 0 - logZ_long 0) + 1 / 10¹⁰`. -/
theorem ssb_macroscopicBaseWindow_gapless_allSteps_closure :
    let R_w : ℕ := 4096
    let c : ℝ := 552 / 100000
    (∀ (j : ℕ) (μ : Fin 4),
      12288 ≤ matchedShort4D (2 ^ j * R_w) μ ∧
        16384 ≤ matchedLong4D (2 ^ j * R_w) μ ∧
        Even (matchedShort4D (2 ^ j * R_w) μ) ∧
        Even (matchedLong4D (2 ^ j * R_w) μ)) ∧
    16 * Real.exp (-(3 * c) * (R_w : ℝ)) < (1 / 10 ^ 20 : ℝ) ∧
    (768 * (1 : ℝ) * (R_w : ℝ) ^ 4) * Real.exp (-(3 * c) * (R_w : ℝ)) /
        (1 - 16 * Real.exp (-(3 * c) * (R_w : ℝ))) < (1 / 10 ^ 10 : ℝ) ∧
    (1 / 10 ^ 10 : ℝ) < 28 / 100000 ∧
    (∀ (k : ℕ) (logZ_short logZ_long v θ_short θ_long : ℕ → ℝ),
      (∀ i < k,
        logZ_short (i + 1) =
          v i * torusVolumeReal (matchedShort4D (2 ^ i * R_w)) + θ_short i + logZ_short i) →
      (∀ i < k,
        logZ_long (i + 1) =
          v i * torusVolumeReal (matchedLong4D (2 ^ i * R_w)) + θ_long i + logZ_long i) →
      (∀ i < k,
        |θ_short i| ≤ (1 : ℝ) * torusVolumeReal (matchedShort4D (2 ^ i * R_w)) *
          Real.exp (-c * (3 * ((2 ^ i * R_w : ℕ) : ℝ)))) →
      (∀ i < k,
        |θ_long i| ≤ (1 : ℝ) * torusVolumeReal (matchedLong4D (2 ^ i * R_w)) *
          Real.exp (-c * (3 * ((2 ^ i * R_w : ℕ) : ℝ)))) →
      2 * logZ_short k - logZ_long k ≤
        (2 * logZ_short 0 - logZ_long 0) + (1 / 10 ^ 10 : ℝ)) := by
  intro R_w c
  have hexp_pos_lower : (10 ^ 28 : ℝ) < Real.exp ((3 * c) * (R_w : ℝ)) := by
    have hstep : (1066 / 1000 : ℝ) ≤ Real.exp (((3 * c) * (R_w : ℝ)) / 1024) := by
      have h1 : (1066 / 1000 : ℝ) ≤ ((3 * c) * (R_w : ℝ)) / 1024 + 1 := by
        dsimp [c, R_w]
        norm_num
      exact le_trans h1 (Real.add_one_le_exp _)
    have hpow :
        (1066 / 1000 : ℝ) ^ 1024 ≤ (Real.exp (((3 * c) * (R_w : ℝ)) / 1024)) ^ 1024 :=
      pow_le_pow_left₀ (by norm_num) hstep 1024
    rw [← Real.exp_nat_mul] at hpow
    have hmul : (1024 : ℕ) * (((3 * c) * (R_w : ℝ)) / 1024) = (3 * c) * (R_w : ℝ) := by
      push_cast
      ring
    rw [hmul] at hpow
    have h32 : (77 / 10 : ℝ) ≤ (1066 / 1000 : ℝ) ^ 32 := by norm_num
    have h32_pow : (77 / 10 : ℝ) ^ 32 ≤ ((1066 / 1000 : ℝ) ^ 32) ^ 32 :=
      pow_le_pow_left₀ (by norm_num) h32 32
    have h1024 : ((1066 / 1000 : ℝ) ^ 32) ^ 32 = (1066 / 1000 : ℝ) ^ 1024 := by
      rw [← pow_mul]
    have hgt : (10 ^ 28 : ℝ) < (77 / 10 : ℝ) ^ 32 := by norm_num
    exact lt_of_lt_of_le (lt_of_lt_of_le hgt (h1024 ▸ h32_pow)) hpow
  have hexp_neg_upper : Real.exp (-(3 * c) * (R_w : ℝ)) < (1 / 10 ^ 28 : ℝ) := by
    have heq : -(3 * c) * (R_w : ℝ) = -((3 * c) * (R_w : ℝ)) := by ring
    rw [heq, Real.exp_neg]
    rw [inv_lt_comm₀ (Real.exp_pos _) (by positivity)]
    simpa only [one_div, inv_inv] using hexp_pos_lower
  have h16_lt : 16 * Real.exp (-(3 * c) * (R_w : ℝ)) < (1 / 10 ^ 20 : ℝ) := by
    have hexp_nn : 0 < Real.exp (-(3 * c) * (R_w : ℝ)) := Real.exp_pos _
    have hmul : 16 * Real.exp (-(3 * c) * (R_w : ℝ)) < 16 * (1 / 10 ^ 28 : ℝ) :=
      mul_lt_mul_of_pos_left hexp_neg_upper (by norm_num)
    exact lt_trans hmul (by norm_num)
  have hwinding_lt :
      (768 * (1 : ℝ) * (R_w : ℝ) ^ 4) * Real.exp (-(3 * c) * (R_w : ℝ)) /
          (1 - 16 * Real.exp (-(3 * c) * (R_w : ℝ))) < (1 / 10 ^ 10 : ℝ) := by
    have h16_lt_half : 16 * Real.exp (-(3 * c) * (R_w : ℝ)) < (1 / 2 : ℝ) :=
      lt_trans h16_lt (by norm_num)
    have h16_lt_one : 16 * Real.exp (-(3 * c) * (R_w : ℝ)) < (1 : ℝ) :=
      lt_trans h16_lt_half (by norm_num)
    have hden_pos : 0 < 1 - 16 * Real.exp (-(3 * c) * (R_w : ℝ)) :=
      sub_pos.mpr h16_lt_one
    rw [div_lt_iff₀ hden_pos]
    have hden_gt : (1 / 2 : ℝ) < 1 - 16 * Real.exp (-(3 * c) * (R_w : ℝ)) := by
      have h1 : 1 - (1 / 2 : ℝ) = (1 / 2 : ℝ) := by norm_num
      rw [← h1]
      exact sub_lt_sub_left h16_lt_half 1
    have hnum_lt :
        (768 * (1 : ℝ) * (R_w : ℝ) ^ 4) * Real.exp (-(3 * c) * (R_w : ℝ)) <
          (1 / 2 : ℝ) * (1 / 10 ^ 10 : ℝ) := by
      dsimp [R_w]
      have hcoef : (0 : ℝ) < 768 * 1 * (4096 : ℝ) ^ 4 := by norm_num
      have hmul := mul_lt_mul_of_pos_left hexp_neg_upper hcoef
      exact lt_trans hmul (by norm_num)
    calc
      (768 * (1 : ℝ) * (R_w : ℝ) ^ 4) * Real.exp (-(3 * c) * (R_w : ℝ))
        < (1 / 2 : ℝ) * (1 / 10 ^ 10 : ℝ) := hnum_lt
      _ = (1 / 10 ^ 10 : ℝ) * (1 / 2 : ℝ) := by ring
      _ < (1 / 10 ^ 10 : ℝ) * (1 - 16 * Real.exp (-(3 * c) * (R_w : ℝ))) :=
          mul_lt_mul_of_pos_left hden_gt (by norm_num)
  refine ⟨?_, h16_lt, hwinding_lt, by norm_num, ?_⟩
  · intro j μ
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
    have hev4096 : Even (4096 : ℕ) := ⟨2048, by norm_num⟩
    dsimp [R_w]
    fin_cases μ <;> simp [matchedShort4D, matchedLong4D, hev4096] <;> omega
  · intro k logZ_short logZ_long v θ_short θ_long hs hl hes hel
    have hconv : 16 * Real.exp (-(3 * c) * (R_w : ℝ)) < 1 :=
      lt_trans h16_lt (by norm_num)
    have hdesc := ssb_kStep_matchedAspect_descent (C := 1) (c := c)
      (by norm_num) (by dsimp [c]; norm_num) R_w k hconv
      logZ_short logZ_long v θ_short θ_long hs hl hes hel
    calc
      2 * logZ_short k - logZ_long k
        ≤ (2 * logZ_short 0 - logZ_long 0) +
            (768 * (1 : ℝ) * (R_w : ℝ) ^ 4) * Real.exp (-(3 * c) * (R_w : ℝ)) /
              (1 - 16 * Real.exp (-(3 * c) * (R_w : ℝ))) := hdesc
      _ ≤ (2 * logZ_short 0 - logZ_long 0) + (1 / 10 ^ 10 : ℝ) :=
          add_le_add_right (le_of_lt hwinding_lt) _

end ShortTorusHolonomyEliminationAndMacroscopicSSB

end TruthMines.Core.MeasureTheory.GaugeTheory

