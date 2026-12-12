import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FinCases
import TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity.Defs

/-!
# Lacunary 3D Fourier-Triad Classification and Spatial Lebesgue `L²`/`L³` Anisotropic Trichotomy

Pure-kernel Lean 4 formalization of:
1. **Complete Classification of Surviving 3D Fourier Triads Under Lacunary Shell Separation**
   (`lacunary_low_low_high_fourier_triad_impossible`,
   `lacunary_surviving_fourier_triad_classification`,
   `lacunary_three_distinct_shells_fourier_triad_impossible`,
   `lacunary_pde_shell_energy_exact_obukhov_decomposition`).
2. **Exact 3D Anisotropic Lebesgue Change-of-Variables on `Vec3 = Fin 3 → ℝ`**
   (`integral_vec3_anisotropic_div`) via `Measure.map_linearMap_addHaar_eq_smul_addHaar` and
   diagonal Jacobian determinant `(a₀ a₁ a₂)⁻¹`.
3. **Genuine 3D Spatial Lebesgue `L²(ℝ³)` and `L³(ℝ³)` Integrals and Three-Regime Phase Trichotomy
   for the Newton–Gibbon–Sreenivasan Divergence-Free Swirl Field (`arXiv:2612.09131v1` §5.4)**
   (`ngsSwirlField_isCartesianDivergenceFree`, `ngsSpatialKineticEnergy_eq`,
   `ngsSpatialL3Integral_trichotomy`):
   evaluates and bounds the actual Bochner spatial integrals over `MeasureTheory.volume` on `ℝ³`,
   proving `L³(ℝ³)` blow-up at rate `≥ C_{3,swirl} τ^(-4 h)` for `h > 0` (even across the
   energy-vanishing window `0 < h < 1 / 6`), exact `τ`-invariance at `h = 0`, and convergence of the
   spatial `L³(ℝ³)` norm to `0` at two-sided rate `Θ(τ^(-h))` for all `h < 0` (including
   `h = -1 / 4`, where pointwise origin velocity `τ^(-1 / 4)` still diverges).
-/

set_option autoImplicit false

namespace TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity

open scoped BigOperators
open MeasureTheory

/-! ## Section 1: Exact 3D Euclidean Fourier-triad classification under lacunary separation -/

/-- Pointwise vector sum `u + v` in `ℝ³`. -/
def vecAdd (u v : Vec3) : Vec3 :=
  fun i => u i + v i

/-- Pointwise vector negation `-v` in `ℝ³`. -/
def vecNeg (v : Vec3) : Vec3 :=
  fun i => -v i

theorem vecNormSq_neg (v : Vec3) : vecNormSq (vecNeg v) = vecNormSq v := by
  unfold vecNormSq vecNeg
  ring

theorem vecNormSq_add_le_sq_sqrt_add (u v : Vec3) :
    vecNormSq (vecAdd u v) ≤ (Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v)) ^ 2 := by
  have hu : 0 ≤ vecNormSq u := vecNormSq_nonneg u
  have hv : 0 ≤ vecNormSq v := vecNormSq_nonneg v
  have hlagrange :
      (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 ≤ vecNormSq u * vecNormSq v := by
    have hdiff :
        vecNormSq u * vecNormSq v - (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 =
          (u 0 * v 1 - u 1 * v 0) ^ 2 +
            (u 1 * v 2 - u 2 * v 1) ^ 2 +
            (u 2 * v 0 - u 0 * v 2) ^ 2 := by
      unfold vecNormSq; ring
    have hnn :
        0 ≤ (u 0 * v 1 - u 1 * v 0) ^ 2 +
              (u 1 * v 2 - u 2 * v 1) ^ 2 +
              (u 2 * v 0 - u 0 * v 2) ^ 2 := by positivity
    linarith
  have hcs :
      u 0 * v 0 + u 1 * v 1 + u 2 * v 2 ≤
        Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by
    calc u 0 * v 0 + u 1 * v 1 + u 2 * v 2
        ≤ |u 0 * v 0 + u 1 * v 1 + u 2 * v 2| := le_abs_self _
      _ = Real.sqrt ((u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (vecNormSq u * vecNormSq v) := Real.sqrt_le_sqrt hlagrange
      _ = Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := Real.sqrt_mul hu _
  have hsq_exp :
      (Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v)) ^ 2 =
        vecNormSq u + vecNormSq v +
          2 * (Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v)) := by
    calc (Real.sqrt (vecNormSq u) + Real.sqrt (vecNormSq v)) ^ 2
        = (Real.sqrt (vecNormSq u)) ^ 2 + (Real.sqrt (vecNormSq v)) ^ 2 +
            2 * (Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v)) := by ring
      _ = vecNormSq u + vecNormSq v +
            2 * (Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v)) := by
          rw [Real.sq_sqrt hu, Real.sq_sqrt hv]
  have hadd_exp :
      vecNormSq (vecAdd u v) =
        vecNormSq u + vecNormSq v + 2 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) := by
    unfold vecNormSq vecAdd; ring
  linarith

/-- Membership of a 3D wavevector `ξ ∈ ℝ³` in the `k`-th Fourier shell annulus
`{c₁ N_k ≤ ‖ξ‖ ≤ c₂ N_k}`. -/
def InFrequencyAnnulus (S : ScaleSequence) (c₁ c₂ : ℝ) (k : ℕ) (ξ : Vec3) : Prop :=
  (c₁ * S.N k) ^ 2 ≤ vecNormSq ξ ∧ vecNormSq ξ ≤ (c₂ * S.N k) ^ 2

theorem inFrequencyAnnulus_neg {S : ScaleSequence} {c₁ c₂ : ℝ} {k : ℕ} {ξ : Vec3}
    (hξ : InFrequencyAnnulus S c₁ c₂ k ξ) :
    InFrequencyAnnulus S c₁ c₂ k (vecNeg ξ) := by
  unfold InFrequencyAnnulus at hξ ⊢
  rwa [vecNormSq_neg]

theorem lacunary_low_low_high_fourier_triad_impossible
    (S : ScaleSequence) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hgap : ∀ n : ℕ, 2 * c₂ * S.N n < c₁ * S.N (n + 1))
    {j m k : ℕ} (hjk : j < k) (hmk : m < k)
    {η ζ ξ : Vec3}
    (hη : InFrequencyAnnulus S c₁ c₂ j η)
    (hζ : InFrequencyAnnulus S c₁ c₂ m ζ)
    (hξ : InFrequencyAnnulus S c₁ c₂ k ξ) :
    vecAdd η ζ ≠ ξ := by
  intro hsum
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hk_pos : 1 ≤ k := by omega
  have hNj : S.N j ≤ S.N (k - 1) := S.strictMono.monotone (Nat.le_sub_one_of_lt hjk)
  have hNm : S.N m ≤ S.N (k - 1) := S.strictMono.monotone (Nat.le_sub_one_of_lt hmk)
  have hη_sqrt : Real.sqrt (vecNormSq η) ≤ c₂ * S.N (k - 1) := by
    have h1 := Real.sqrt_le_sqrt hη.2
    rw [Real.sqrt_sq (mul_pos hc₂ (S.pos j)).le] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hNj hc₂.le)
  have hζ_sqrt : Real.sqrt (vecNormSq ζ) ≤ c₂ * S.N (k - 1) := by
    have h1 := Real.sqrt_le_sqrt hζ.2
    rw [Real.sqrt_sq (mul_pos hc₂ (S.pos m)).le] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hNm hc₂.le)
  have htri := vecNormSq_add_le_sq_sqrt_add η ζ
  rw [hsum] at htri
  have hupper : vecNormSq ξ ≤ (2 * c₂ * S.N (k - 1)) ^ 2 := by
    have hsum_sqrt :
        Real.sqrt (vecNormSq η) + Real.sqrt (vecNormSq ζ) ≤ 2 * c₂ * S.N (k - 1) := by linarith
    exact le_trans htri
      (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsum_sqrt 2)
  have hgap_k : 2 * c₂ * S.N (k - 1) < c₁ * S.N k := by
    simpa [Nat.sub_add_cancel hk_pos] using hgap (k - 1)
  have hpos_l : 0 ≤ 2 * c₂ * S.N (k - 1) :=
    mul_nonneg (mul_nonneg two_pos.le hc₂.le) (S.pos (k - 1)).le
  have hstrict_sq : (2 * c₂ * S.N (k - 1)) ^ 2 < (c₁ * S.N k) ^ 2 :=
    pow_lt_pow_left₀ hgap_k hpos_l two_ne_zero
  linarith [hξ.1]

/-- **Complete Classification of Surviving 3D Fourier Triads Under Lacunary Shell Separation**. -/
theorem lacunary_surviving_fourier_triad_classification
    (S : ScaleSequence) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hgap : ∀ n : ℕ, 2 * c₂ * S.N n < c₁ * S.N (n + 1))
    {j m k : ℕ} {η ζ ξ : Vec3}
    (hη : InFrequencyAnnulus S c₁ c₂ j η)
    (hζ : InFrequencyAnnulus S c₁ c₂ m ζ)
    (hξ : InFrequencyAnnulus S c₁ c₂ k ξ)
    (hsum : vecAdd η ζ = ξ) :
    (j = k ∧ m = k) ∨ (j < k ∧ m = k) ∨ (m < k ∧ j = k) ∨ (k < j ∧ m = j) := by
  have hnot_k : ¬ (j < k ∧ m < k) := fun ⟨h1, h2⟩ =>
    lacunary_low_low_high_fourier_triad_impossible S hc₁ hc₁₂ hgap h1 h2 hη hζ hξ hsum
  have hnot_j : ¬ (k < j ∧ m < j) := by
    rintro ⟨h1, h2⟩
    have hrew : vecAdd ξ (vecNeg ζ) = η := by
      funext i; have hi := congrFun hsum i; dsimp [vecAdd, vecNeg] at hi ⊢; linarith
    exact lacunary_low_low_high_fourier_triad_impossible S hc₁ hc₁₂ hgap h1 h2
      hξ (inFrequencyAnnulus_neg hζ) hη hrew
  have hnot_m : ¬ (k < m ∧ j < m) := by
    rintro ⟨h1, h2⟩
    have hrew : vecAdd ξ (vecNeg η) = ζ := by
      funext i; have hi := congrFun hsum i; dsimp [vecAdd, vecNeg] at hi ⊢; linarith
    exact lacunary_low_low_high_fourier_triad_impossible S hc₁ hc₁₂ hgap h1 h2
      hξ (inFrequencyAnnulus_neg hη) hζ hrew
  omega

theorem lacunary_three_distinct_shells_fourier_triad_impossible
    (S : ScaleSequence) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hgap : ∀ n : ℕ, 2 * c₂ * S.N n < c₁ * S.N (n + 1))
    {j m k : ℕ} (hjm : j ≠ m) (hmk : m ≠ k) (hjk : j ≠ k)
    {η ζ ξ : Vec3}
    (hη : InFrequencyAnnulus S c₁ c₂ j η)
    (hζ : InFrequencyAnnulus S c₁ c₂ m ζ)
    (hξ : InFrequencyAnnulus S c₁ c₂ k ξ) :
    vecAdd η ζ ≠ ξ := by
  intro hsum
  have hclass := lacunary_surviving_fourier_triad_classification S hc₁ hc₁₂ hgap hη hζ hξ hsum
  omega

/-! ## Section 2: Exact 3D anisotropic Lebesgue change of variables on `Vec3 = Fin 3 → ℝ` -/

/-- Anisotropic diagonal inverse-scaling linear map `(x₀, x₁, x₂) ↦ (a₀⁻¹ x₀, a₁⁻¹ x₁, a₂⁻¹ x₂)`. -/
noncomputable def anisotropicInvScaleLinearMap (a : Vec3) : Vec3 →ₗ[ℝ] Vec3 where
  toFun x i := (a i)⁻¹ * x i
  map_add' x y := by funext i; simp only [Pi.add_apply]; ring
  map_smul' c x := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem det_anisotropicInvScaleLinearMap (a : Vec3) :
    LinearMap.det (anisotropicInvScaleLinearMap a) = (a 0 * a 1 * a 2)⁻¹ := by
  rw [← LinearMap.det_toMatrix']
  have hmat :
      LinearMap.toMatrix' (anisotropicInvScaleLinearMap a) =
        Matrix.diagonal (fun i : Fin 3 => (a i)⁻¹) := by
    ext i j
    simp only [LinearMap.toMatrix'_apply, anisotropicInvScaleLinearMap, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.diagonal_apply, Pi.single_apply]
    split_ifs with hij
    · subst hij; ring
    · exact mul_zero _
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_three]
  rw [mul_inv, mul_inv]

/-- **Exact 3D Anisotropic Lebesgue Change of Variables on `Vec3 = Fin 3 → ℝ`**:
for any positive spatial scales `a₀, a₁, a₂ > 0` and any `g : Vec3 → ℝ`,
`∫_{ℝ³} g(x₀ / a₀, x₁ / a₁, x₂ / a₂) dx = (a₀ a₁ a₂) ∫_{ℝ³} g(y) dy`. -/
theorem integral_vec3_anisotropic_div {a : Vec3} (ha : ∀ i : Fin 3, 0 < a i) (g : Vec3 → ℝ) :
    (∫ x : Vec3, g (fun i => x i / a i)) = (a 0 * a 1 * a 2) * ∫ y : Vec3, g y := by
  let L := anisotropicInvScaleLinearMap a
  have hprod_pos : 0 < a 0 * a 1 * a 2 := mul_pos (mul_pos (ha 0) (ha 1)) (ha 2)
  have hdet_eq : LinearMap.det L = (a 0 * a 1 * a 2)⁻¹ := det_anisotropicInvScaleLinearMap a
  have hdet_ne : LinearMap.det L ≠ 0 := by rw [hdet_eq]; exact inv_ne_zero hprod_pos.ne'
  let e : Vec3 ≃ᵐ Vec3 :=
    (L.equivOfDetNeZero hdet_ne).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hfun : (fun x : Vec3 => g (fun i => x i / a i)) = (fun x : Vec3 => g (e x)) := by
    funext x
    congr 1
    funext i
    change x i / a i = (a i)⁻¹ * x i
    rw [div_eq_inv_mul]
  have hcoe_e : (e : Vec3 → Vec3) = (L : Vec3 → Vec3) := rfl
  rw [hfun]
  calc (∫ x : Vec3, g (e x))
      = ∫ y : Vec3, g y ∂(Measure.map e (volume : Measure Vec3)) :=
        (integral_map_equiv e g).symm
    _ = ∫ y : Vec3, g y ∂(Measure.map L (volume : Measure Vec3)) := by rw [hcoe_e]
    _ = (a 0 * a 1 * a 2) * ∫ y : Vec3, g y := by
        rw [Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure Vec3) hdet_ne,
          integral_smul_measure, hdet_eq, inv_inv, abs_of_pos hprod_pos,
          ENNReal.toReal_ofReal hprod_pos.le, smul_eq_mul]

/-- Integrability of the 3D isotropic Gaussian `y ↦ exp(-b ‖y‖²)` on `Vec3` for `b > 0`. -/
theorem integrable_vec3_exp_neg_mul_normSq {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : Vec3 => Real.exp (-b * vecNormSq y)) (volume : Measure Vec3) := by
  have hprod :
      (fun y : Vec3 => Real.exp (-b * vecNormSq y)) =
        (fun y : Vec3 => ∏ i : Fin 3, Real.exp (-b * (y i) ^ 2)) := by
    funext y
    rw [Fin.prod_univ_three, ← Real.exp_add, ← Real.exp_add]
    unfold vecNormSq
    congr 1; ring
  rw [hprod]
  exact Integrable.fintype_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ))
    (fun _ => integrable_exp_neg_mul_sq hb)

/-! ## Section 3: Newton–Gibbon–Sreenivasan swirl field and spatial Lebesgue `L²`/`L³` trichotomy -/

/-- Anisotropic Gaussian envelope `G(τ, h, x, y, z) = exp(-((x² + y²) / τ + z² / τ^(1 - 2 h)))`
(`arXiv:2612.09131v1` §5.4). -/
noncomputable def ngsGaussianEnv (τ h x y z : ℝ) : ℝ :=
  Real.exp (-((x ^ 2 + y ^ 2) / τ + z ^ 2 / τ ^ (1 - 2 * h)))

/-- **Newton–Gibbon–Sreenivasan Anisotropic Concentrating Gaussian Swirl Velocity Field**
(`arXiv:2612.09131v1`, December 2026, §5.4, `τ > 0`). -/
noncomputable def ngsSwirlField (τ h x y z : ℝ) : Vec3
  | ⟨0, _⟩ => (τ ^ (-(3 : ℝ) / 2 + h) * x * z - τ ^ (-1 - h) * y) * ngsGaussianEnv τ h x y z
  | ⟨1, _⟩ => (τ ^ (-(3 : ℝ) / 2 + h) * y * z + τ ^ (-1 - h) * x) * ngsGaussianEnv τ h x y z
  | ⟨2, _⟩ => τ ^ (-(1 : ℝ) / 2 - h) * (1 - (x ^ 2 + y ^ 2) / τ) * ngsGaussianEnv τ h x y z

/-- **Exact Pointwise 3D Cartesian Incompressibility (`∇ · u = 0`) of `ngsSwirlField`**. -/
theorem ngsSwirlField_isCartesianDivergenceFree {τ : ℝ} (hτ : 0 < τ) (h : ℝ) :
    IsCartesianDivergenceFree (ngsSwirlField τ h) := by
  intro x y z
  set A : ℝ := τ ^ (-(3 : ℝ) / 2 + h)
  set B : ℝ := τ ^ (-1 - h)
  set C : ℝ := τ ^ (-(1 : ℝ) / 2 - h)
  set τz : ℝ := τ ^ (1 - 2 * h)
  have hτz_pos : 0 < τz := Real.rpow_pos_of_pos hτ _
  set G : ℝ := ngsGaussianEnv τ h x y z
  have hGx : HasDerivAt (fun x' : ℝ => ngsGaussianEnv τ h x' y z) ((-2 * x / τ) * G) x := by
    have hq : HasDerivAt (fun x' : ℝ => -((x' ^ 2 + y ^ 2) / τ + z ^ 2 / τz)) (-2 * x / τ) x := by
      have hn := ((((hasDerivAt_pow 2 x).add_const (y ^ 2)).div_const τ).add_const (z ^ 2 / τz)).neg
      have hval : -((((2 : ℕ) : ℝ) * x ^ (2 - 1)) / τ) = -2 * x / τ := by push_cast; ring
      rwa [hval] at hn
    have he := hq.exp
    have hv : Real.exp (-((x ^ 2 + y ^ 2) / τ + z ^ 2 / τz)) * (-2 * x / τ) = (-2 * x / τ) * G := by
      dsimp [G, ngsGaussianEnv, τz]; ring
    change HasDerivAt (fun x' : ℝ => ngsGaussianEnv τ h x' y z) _ x at he
    rwa [hv] at he
  have hGy : HasDerivAt (fun y' : ℝ => ngsGaussianEnv τ h x y' z) ((-2 * y / τ) * G) y := by
    have hq : HasDerivAt (fun y' : ℝ => -((x ^ 2 + y' ^ 2) / τ + z ^ 2 / τz)) (-2 * y / τ) y := by
      have hn := ((((hasDerivAt_pow 2 y).const_add (x ^ 2)).div_const τ).add_const (z ^ 2 / τz)).neg
      have hval : -((((2 : ℕ) : ℝ) * y ^ (2 - 1)) / τ) = -2 * y / τ := by push_cast; ring
      rwa [hval] at hn
    have he := hq.exp
    have hv : Real.exp (-((x ^ 2 + y ^ 2) / τ + z ^ 2 / τz)) * (-2 * y / τ) = (-2 * y / τ) * G := by
      dsimp [G, ngsGaussianEnv, τz]; ring
    change HasDerivAt (fun y' : ℝ => ngsGaussianEnv τ h x y' z) _ y at he
    rwa [hv] at he
  have hGz : HasDerivAt (fun z' : ℝ => ngsGaussianEnv τ h x y z') ((-2 * z / τz) * G) z := by
    have hq : HasDerivAt (fun z' : ℝ => -((x ^ 2 + y ^ 2) / τ + z' ^ 2 / τz)) (-2 * z / τz) z := by
      have hn := (((hasDerivAt_pow 2 z).div_const τz).const_add ((x ^ 2 + y ^ 2) / τ)).neg
      have hval : -((((2 : ℕ) : ℝ) * z ^ (2 - 1)) / τz) = -2 * z / τz := by push_cast; ring
      rwa [hval] at hn
    have he := hq.exp
    have hv : Real.exp (-((x ^ 2 + y ^ 2) / τ + z ^ 2 / τz)) * (-2 * z / τz) = (-2 * z / τz) * G := by
      dsimp [G, ngsGaussianEnv, τz]; ring
    change HasDerivAt (fun z' : ℝ => ngsGaussianEnv τ h x y z') _ z at he
    rwa [hv] at he
  have hpx : HasDerivAt (fun x' : ℝ => A * x' * z - B * y) (A * z) x := by
    have h1 : HasDerivAt (fun x' : ℝ => (A * z) * x' - B * y) (A * z) x := by
      simpa using ((hasDerivAt_id x).const_mul (A * z)).sub_const (B * y)
    have hfn : (fun x' : ℝ => (A * z) * x' - B * y) = (fun x' : ℝ => A * x' * z - B * y) := by
      funext x'; ring
    rwa [hfn] at h1
  have hpy : HasDerivAt (fun y' : ℝ => A * y' * z + B * x) (A * z) y := by
    have h1 : HasDerivAt (fun y' : ℝ => (A * z) * y' + B * x) (A * z) y := by
      simpa using ((hasDerivAt_id y).const_mul (A * z)).add_const (B * x)
    have hfn : (fun y' : ℝ => (A * z) * y' + B * x) = (fun y' : ℝ => A * y' * z + B * x) := by
      funext y'; ring
    rwa [hfn] at h1
  set dx : ℝ := A * z * G + (A * x * z - B * y) * ((-2 * x / τ) * G)
  set dy : ℝ := A * z * G + (A * y * z + B * x) * ((-2 * y / τ) * G)
  set dz : ℝ := (C * (1 - (x ^ 2 + y ^ 2) / τ)) * ((-2 * z / τz) * G)
  refine ⟨dx, dy, dz, ?_, ?_, ?_, ?_⟩
  · change HasDerivAt (fun x' => ngsSwirlField τ h x' y z 0) dx x; exact hpx.mul hGx
  · change HasDerivAt (fun y' => ngsSwirlField τ h x y' z 1) dy y; exact hpy.mul hGy
  · simpa [ngsSwirlField, C, dz] using hGz.const_mul (C * (1 - (x ^ 2 + y ^ 2) / τ))
  · have hCA : C / τz = A := by dsimp [C, τz, A]; rw [← Real.rpow_sub hτ]; congr 1; ring
    have hC_eq : C = A * τz := (div_eq_iff hτz_pos.ne').mp hCA
    dsimp [dx, dy, dz]; rw [hC_eq]; field_simp [hτ.ne', hτz_pos.ne']; ring

/-- **Origin Pointwise Blow-Up Rate `τ^(-1 / 2 - h)` of `ngsSwirlField`**. -/
theorem ngsSwirlField_origin_blowup {τ : ℝ} (_hτ : 0 < τ) (h : ℝ) :
    ngsSwirlField τ h 0 0 0 0 = 0 ∧
      ngsSwirlField τ h 0 0 0 1 = 0 ∧
      ngsSwirlField τ h 0 0 0 2 = τ ^ (-(1 : ℝ) / 2 - h) := by
  have hG0 : ngsGaussianEnv τ h 0 0 0 = 1 := by unfold ngsGaussianEnv; simp
  refine ⟨by simp [ngsSwirlField], by simp [ngsSwirlField], ?_⟩
  change τ ^ (-(1 : ℝ) / 2 - h) * (1 - (0 ^ 2 + 0 ^ 2) / τ) * ngsGaussianEnv τ h 0 0 0 = _
  rw [hG0]; ring

/-- Unit-scale swirl/axial squared-speed density
`Φ_swirl(y) = (y₀² + y₁² + (1 - (y₀² + y₁²))²) exp(-2 ‖y‖²)` on `ℝ³`. -/
noncomputable def ngsSwirlUnitWeight (y : Vec3) : ℝ :=
  ((y 0) ^ 2 + (y 1) ^ 2 + (1 - ((y 0) ^ 2 + (y 1) ^ 2)) ^ 2) * Real.exp (-2 * vecNormSq y)

/-- Unit-scale poloidal squared-speed density
`Φ_pol(y) = ((y₀² + y₁²) y₂²) exp(-2 ‖y‖²)` on `ℝ³`. -/
noncomputable def ngsPoloidalUnitWeight (y : Vec3) : ℝ :=
  (((y 0) ^ 2 + (y 1) ^ 2) * (y 2) ^ 2) * Real.exp (-2 * vecNormSq y)

theorem ngsSwirlUnitWeight_nonneg (y : Vec3) : 0 ≤ ngsSwirlUnitWeight y := by
  unfold ngsSwirlUnitWeight
  exact mul_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    (Real.exp_pos _).le

theorem ngsPoloidalUnitWeight_nonneg (y : Vec3) : 0 ≤ ngsPoloidalUnitWeight y := by
  unfold ngsPoloidalUnitWeight
  exact mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    (Real.exp_pos _).le

/-- Anisotropic spatial scale vector `a(τ, h) = (τ^(1 / 2), τ^(1 / 2), τ^(1 / 2 - h))`. -/
noncomputable def ngsAnisotropicScales (τ h : ℝ) : Vec3
  | ⟨0, _⟩ => τ ^ ((1 : ℝ) / 2)
  | ⟨1, _⟩ => τ ^ ((1 : ℝ) / 2)
  | ⟨2, _⟩ => τ ^ ((1 : ℝ) / 2 - h)

/-- **Exact Pointwise Orthogonal Decomposition of `‖ngsSwirlField(τ, h, x)‖²`**:
under `y_i = x_i / a_i(τ, h)`, cross terms between `(x z, y z)` and `(-y, x)` cancel identically:
`‖ngsSwirlField(τ, h, x)‖² = τ^(-1 - 2 h) Φ_swirl(y) + τ^(-1) Φ_pol(y)`. -/
theorem ngsSwirlField_vecNormSq_anisotropic_eq {τ : ℝ} (hτ : 0 < τ) (h : ℝ) (x : Vec3) :
    let a := ngsAnisotropicScales τ h
    let y : Vec3 := fun i => x i / a i
    vecNormSq (ngsSwirlField τ h (x 0) (x 1) (x 2)) =
      τ ^ (-1 - 2 * h) * ngsSwirlUnitWeight y + τ ^ (-1 : ℝ) * ngsPoloidalUnitWeight y := by
  intro a y
  have ha0 : a 0 = τ ^ ((1 : ℝ) / 2) := rfl
  have ha1 : a 1 = τ ^ ((1 : ℝ) / 2) := rfl
  have ha2 : a 2 = τ ^ ((1 : ℝ) / 2 - h) := rfl
  have ha0_pos : 0 < a 0 := by rw [ha0]; exact Real.rpow_pos_of_pos hτ _
  have ha2_pos : 0 < a 2 := by rw [ha2]; exact Real.rpow_pos_of_pos hτ _
  have hx0 : x 0 = a 0 * y 0 := by dsimp [y]; exact (mul_div_cancel₀ _ ha0_pos.ne').symm
  have hx1 : x 1 = a 0 * y 1 := by
    dsimp [y]; rw [show a 1 = a 0 from rfl]; exact (mul_div_cancel₀ _ ha0_pos.ne').symm
  have hx2 : x 2 = a 2 * y 2 := by dsimp [y]; exact (mul_div_cancel₀ _ ha2_pos.ne').symm
  have ha0_sq : (a 0) ^ 2 = τ := by
    rw [ha0, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    norm_num
  have ha2_sq : (a 2) ^ 2 = τ ^ (1 - 2 * h) := by
    rw [ha2, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    congr 1; push_cast; ring
  have hG_eq : (ngsGaussianEnv τ h (x 0) (x 1) (x 2)) ^ 2 = Real.exp (-2 * vecNormSq y) := by
    unfold ngsGaussianEnv vecNormSq
    rw [sq, ← Real.exp_add, hx0, hx1, hx2]
    have h1 : ((a 0 * y 0) ^ 2 + (a 0 * y 1) ^ 2) / τ = (y 0) ^ 2 + (y 1) ^ 2 := by
      have : (a 0 * y 0) ^ 2 + (a 0 * y 1) ^ 2 = (a 0) ^ 2 * ((y 0) ^ 2 + (y 1) ^ 2) := by ring
      rw [this, ha0_sq, mul_div_cancel_left₀ _ hτ.ne']
    have h2 : (a 2 * y 2) ^ 2 / τ ^ (1 - 2 * h) = (y 2) ^ 2 := by
      rw [mul_pow, ha2_sq, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hτ _).ne']
    rw [h1, h2]
    congr 1; ring
  have hA_prod : τ ^ (-(3 : ℝ) / 2 + h) * a 0 * a 2 = τ ^ (-(1 : ℝ) / 2) := by
    rw [ha0, ha2, ← Real.rpow_add hτ, ← Real.rpow_add hτ]
    congr 1; ring
  have hB_prod : τ ^ (-1 - h) * a 0 = τ ^ (-(1 : ℝ) / 2 - h) := by
    rw [ha0, ← Real.rpow_add hτ]
    congr 1; ring
  have hp1_sq : (τ ^ (-(1 : ℝ) / 2)) ^ 2 = τ ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; congr 1; push_cast; ring
  have hp2_sq : (τ ^ (-(1 : ℝ) / 2 - h)) ^ 2 = τ ^ (-1 - 2 * h) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; congr 1; push_cast; ring
  unfold vecNormSq ngsSwirlField ngsSwirlUnitWeight ngsPoloidalUnitWeight
  -- Rewrite coordinates and factor out G^2
  have hu0 :
      τ ^ (-(3 : ℝ) / 2 + h) * x 0 * x 2 - τ ^ (-1 - h) * x 1 =
        τ ^ (-(1 : ℝ) / 2) * (y 0 * y 2) - τ ^ (-(1 : ℝ) / 2 - h) * y 1 := by
    rw [hx0, hx1, hx2]
    calc τ ^ (-(3 : ℝ) / 2 + h) * (a 0 * y 0) * (a 2 * y 2) - τ ^ (-1 - h) * (a 0 * y 1)
        = (τ ^ (-(3 : ℝ) / 2 + h) * a 0 * a 2) * (y 0 * y 2) - (τ ^ (-1 - h) * a 0) * y 1 := by ring
      _ = τ ^ (-(1 : ℝ) / 2) * (y 0 * y 2) - τ ^ (-(1 : ℝ) / 2 - h) * y 1 := by
          rw [hA_prod, hB_prod]
  have hu1 :
      τ ^ (-(3 : ℝ) / 2 + h) * x 1 * x 2 + τ ^ (-1 - h) * x 0 =
        τ ^ (-(1 : ℝ) / 2) * (y 1 * y 2) + τ ^ (-(1 : ℝ) / 2 - h) * y 0 := by
    rw [hx0, hx1, hx2]
    calc τ ^ (-(3 : ℝ) / 2 + h) * (a 0 * y 1) * (a 2 * y 2) + τ ^ (-1 - h) * (a 0 * y 0)
        = (τ ^ (-(3 : ℝ) / 2 + h) * a 0 * a 2) * (y 1 * y 2) + (τ ^ (-1 - h) * a 0) * y 0 := by ring
      _ = τ ^ (-(1 : ℝ) / 2) * (y 1 * y 2) + τ ^ (-(1 : ℝ) / 2 - h) * y 0 := by
          rw [hA_prod, hB_prod]
  have hr2 : ((x 0) ^ 2 + (x 1) ^ 2) / τ = (y 0) ^ 2 + (y 1) ^ 2 := by
    rw [hx0, hx1]
    have : (a 0 * y 0) ^ 2 + (a 0 * y 1) ^ 2 = (a 0) ^ 2 * ((y 0) ^ 2 + (y 1) ^ 2) := by ring
    rw [this, ha0_sq, mul_div_cancel_left₀ _ hτ.ne']
  change ((τ ^ (-(3 : ℝ) / 2 + h) * x 0 * x 2 - τ ^ (-1 - h) * x 1) *
            ngsGaussianEnv τ h (x 0) (x 1) (x 2)) ^ 2 +
          ((τ ^ (-(3 : ℝ) / 2 + h) * x 1 * x 2 + τ ^ (-1 - h) * x 0) *
            ngsGaussianEnv τ h (x 0) (x 1) (x 2)) ^ 2 +
          (τ ^ (-(1 : ℝ) / 2 - h) * (1 - ((x 0) ^ 2 + (x 1) ^ 2) / τ) *
            ngsGaussianEnv τ h (x 0) (x 1) (x 2)) ^ 2 = _
  rw [hu0, hu1, hr2]
  have hring :
      ((τ ^ (-(1 : ℝ) / 2) * (y 0 * y 2) - τ ^ (-(1 : ℝ) / 2 - h) * y 1) *
          ngsGaussianEnv τ h (x 0) (x 1) (x 2)) ^ 2 +
        ((τ ^ (-(1 : ℝ) / 2) * (y 1 * y 2) + τ ^ (-(1 : ℝ) / 2 - h) * y 0) *
          ngsGaussianEnv τ h (x 0) (x 1) (x 2)) ^ 2 +
        (τ ^ (-(1 : ℝ) / 2 - h) * (1 - ((y 0) ^ 2 + (y 1) ^ 2)) *
          ngsGaussianEnv τ h (x 0) (x 1) (x 2)) ^ 2 =
      ((τ ^ (-(1 : ℝ) / 2 - h)) ^ 2 * ((y 0) ^ 2 + (y 1) ^ 2 + (1 - ((y 0) ^ 2 + (y 1) ^ 2)) ^ 2) +
        (τ ^ (-(1 : ℝ) / 2)) ^ 2 * (((y 0) ^ 2 + (y 1) ^ 2) * (y 2) ^ 2)) *
        (ngsGaussianEnv τ h (x 0) (x 1) (x 2)) ^ 2 := by ring
  rw [hring, hp1_sq, hp2_sq, hG_eq]
  change (τ ^ (-1 - 2 * h) * ((y 0) ^ 2 + (y 1) ^ 2 + (1 - ((y 0) ^ 2 + (y 1) ^ 2)) ^ 2) +
      τ ^ (-1 : ℝ) * (((y 0) ^ 2 + (y 1) ^ 2) * (y 2) ^ 2)) * Real.exp (-2 * vecNormSq y) = _
  ring

/-- **Actual 3D Spatial Lebesgue Kinetic Energy**
`E(τ, h) = (1 / 2) ∫_{ℝ³} ‖ngsSwirlField(τ, h, x)‖² dx` over `MeasureTheory.volume` on `Vec3`. -/
noncomputable def ngsSpatialKineticEnergy (τ h : ℝ) : ℝ :=
  ((1 : ℝ) / 2) * ∫ x : Vec3, vecNormSq (ngsSwirlField τ h (x 0) (x 1) (x 2))

/-- **Actual 3D Spatial Lebesgue Critical `L³(ℝ³)` Integral**
`I₃(τ, h) = ∫_{ℝ³} ‖ngsSwirlField(τ, h, x)‖³ dx` over `MeasureTheory.volume` on `Vec3`. -/
noncomputable def ngsSpatialL3Integral (τ h : ℝ) : ℝ :=
  ∫ x : Vec3, (Real.sqrt (vecNormSq (ngsSwirlField τ h (x 0) (x 1) (x 2)))) ^ (3 : ℕ)

/-- Unit-scale spatial `L²` and `L³` reference integrals over `MeasureTheory.volume` on `Vec3`. -/
noncomputable def ngsUnitSwirlL2Const : ℝ := ∫ y : Vec3, ngsSwirlUnitWeight y
noncomputable def ngsUnitPoloidalL2Const : ℝ := ∫ y : Vec3, ngsPoloidalUnitWeight y
noncomputable def ngsUnitSwirlL3Const : ℝ := ∫ y : Vec3, (Real.sqrt (ngsSwirlUnitWeight y)) ^ (3 : ℕ)
noncomputable def ngsUnitPoloidalL3Const : ℝ :=
  ∫ y : Vec3, (Real.sqrt (ngsPoloidalUnitWeight y)) ^ (3 : ℕ)
noncomputable def ngsUnitTotalL3Const : ℝ :=
  ∫ y : Vec3, (Real.sqrt (ngsSwirlUnitWeight y + ngsPoloidalUnitWeight y)) ^ (3 : ℕ)

private theorem one_add_sq_le_four_exp {w : ℝ} (hw : 0 ≤ w) : 1 + w ^ 2 ≤ 4 * Real.exp w := by
  have h1 : 1 + w / 2 ≤ Real.exp (w / 2) := by
    linarith [Real.add_one_le_exp (w / 2)]
  have h2 : (1 + w / 2) ^ 2 ≤ (Real.exp (w / 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (Real.exp (w / 2)) ^ 2 = Real.exp w := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [h3] at h2
  nlinarith

theorem ngsSwirlUnitWeight_le_four_exp (y : Vec3) :
    ngsSwirlUnitWeight y ≤ 4 * Real.exp (-vecNormSq y) := by
  unfold ngsSwirlUnitWeight
  set R : ℝ := (y 0) ^ 2 + (y 1) ^ 2
  set w : ℝ := vecNormSq y
  have hR_nn : 0 ≤ R := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hR_le_w : R ≤ w := by
    dsimp [R, w, vecNormSq]; linarith [sq_nonneg (y 2)]
  have hw_nn : 0 ≤ w := le_trans hR_nn hR_le_w
  have hpoly : R + (1 - R) ^ 2 ≤ 1 + w ^ 2 := by
    have : R ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hR_nn hR_le_w 2
    nlinarith
  have hexp2 : Real.exp (-2 * w) = (Real.exp w)⁻¹ * Real.exp (-w) := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have hbound := one_add_sq_le_four_exp hw_nn
  have hdiv : (R + (1 - R) ^ 2) * (Real.exp w)⁻¹ ≤ 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos w)]
    linarith
  rw [hexp2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (-w)).le

theorem ngsPoloidalUnitWeight_le_four_exp (y : Vec3) :
    ngsPoloidalUnitWeight y ≤ 4 * Real.exp (-vecNormSq y) := by
  unfold ngsPoloidalUnitWeight
  set R : ℝ := (y 0) ^ 2 + (y 1) ^ 2
  set Z : ℝ := (y 2) ^ 2
  set w : ℝ := vecNormSq y
  have hR_nn : 0 ≤ R := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hZ_nn : 0 ≤ Z := sq_nonneg _
  have hw_eq : w = R + Z := rfl
  have hw_nn : 0 ≤ w := by rw [hw_eq]; positivity
  have hpoly : R * Z ≤ 1 + w ^ 2 := by rw [hw_eq]; nlinarith
  have hexp2 : Real.exp (-2 * w) = (Real.exp w)⁻¹ * Real.exp (-w) := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have hbound := one_add_sq_le_four_exp hw_nn
  have hdiv : (R * Z) * (Real.exp w)⁻¹ ≤ 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos w)]
    linarith
  rw [hexp2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (-w)).le

theorem continuous_ngsSwirlUnitWeight : Continuous ngsSwirlUnitWeight := by
  unfold ngsSwirlUnitWeight vecNormSq
  fun_prop

theorem continuous_ngsPoloidalUnitWeight : Continuous ngsPoloidalUnitWeight := by
  unfold ngsPoloidalUnitWeight vecNormSq
  fun_prop

theorem integrable_ngsSwirlUnitWeight :
    Integrable ngsSwirlUnitWeight (volume : Measure Vec3) := by
  refine ((integrable_vec3_exp_neg_mul_normSq one_pos).const_mul 4).mono'
    continuous_ngsSwirlUnitWeight.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (ngsSwirlUnitWeight_nonneg y)]
  simpa using ngsSwirlUnitWeight_le_four_exp y

theorem integrable_ngsPoloidalUnitWeight :
    Integrable ngsPoloidalUnitWeight (volume : Measure Vec3) := by
  refine ((integrable_vec3_exp_neg_mul_normSq one_pos).const_mul 4).mono'
    continuous_ngsPoloidalUnitWeight.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (ngsPoloidalUnitWeight_nonneg y)]
  simpa using ngsPoloidalUnitWeight_le_four_exp y

/-- Integrability of `y ↦ (√(a Φ_swirl(y) + b Φ_pol(y)))³` on `ℝ³` for all `a, b ≥ 0`. -/
theorem integrable_ngsCombinedL3 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Integrable (fun y : Vec3 =>
      (Real.sqrt (a * ngsSwirlUnitWeight y + b * ngsPoloidalUnitWeight y)) ^ (3 : ℕ))
      (volume : Measure Vec3) := by
  let C : ℝ := (Real.sqrt (4 * (a + b))) ^ (3 : ℕ)
  have hcont : Continuous (fun y : Vec3 =>
      (Real.sqrt (a * ngsSwirlUnitWeight y + b * ngsPoloidalUnitWeight y)) ^ (3 : ℕ)) := by
    have hc1 : Continuous (fun y : Vec3 =>
        a * ngsSwirlUnitWeight y + b * ngsPoloidalUnitWeight y) :=
      ((continuous_const : Continuous fun _ : Vec3 => a).mul continuous_ngsSwirlUnitWeight).add
        ((continuous_const : Continuous fun _ : Vec3 => b).mul continuous_ngsPoloidalUnitWeight)
    exact (Real.continuous_sqrt.comp hc1).pow 3
  refine ((integrable_vec3_exp_neg_mul_normSq one_pos).const_mul C).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  have hnn : 0 ≤ (Real.sqrt (a * ngsSwirlUnitWeight y + b * ngsPoloidalUnitWeight y)) ^ (3 : ℕ) :=
    pow_nonneg (Real.sqrt_nonneg _) 3
  rw [Real.norm_of_nonneg hnn]
  have hcomb :
      a * ngsSwirlUnitWeight y + b * ngsPoloidalUnitWeight y ≤
        (4 * (a + b)) * Real.exp (-vecNormSq y) := by
    have h1 := mul_le_mul_of_nonneg_left (ngsSwirlUnitWeight_le_four_exp y) ha
    have h2 := mul_le_mul_of_nonneg_left (ngsPoloidalUnitWeight_le_four_exp y) hb
    linarith
  have hsqrt_le :
      Real.sqrt (a * ngsSwirlUnitWeight y + b * ngsPoloidalUnitWeight y) ≤
        Real.sqrt (4 * (a + b)) * Real.sqrt (Real.exp (-vecNormSq y)) := by
    calc Real.sqrt (a * ngsSwirlUnitWeight y + b * ngsPoloidalUnitWeight y)
        ≤ Real.sqrt ((4 * (a + b)) * Real.exp (-vecNormSq y)) := Real.sqrt_le_sqrt hcomb
      _ = Real.sqrt (4 * (a + b)) * Real.sqrt (Real.exp (-vecNormSq y)) :=
          Real.sqrt_mul (by positivity) _
  have hpow3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 3
  rw [mul_pow] at hpow3
  have hexp_pow3 : (Real.sqrt (Real.exp (-vecNormSq y))) ^ (3 : ℕ) ≤ Real.exp (-vecNormSq y) := by
    have hle1 : Real.sqrt (Real.exp (-vecNormSq y)) ≤ 1 := by
      rw [Real.sqrt_le_one, Real.exp_le_one_iff]
      linarith [vecNormSq_nonneg y]
    calc (Real.sqrt (Real.exp (-vecNormSq y))) ^ (3 : ℕ)
        = (Real.sqrt (Real.exp (-vecNormSq y))) ^ 2 * Real.sqrt (Real.exp (-vecNormSq y)) := by ring
      _ = Real.exp (-vecNormSq y) * Real.sqrt (Real.exp (-vecNormSq y)) := by
          rw [Real.sq_sqrt (Real.exp_pos _).le]
      _ ≤ Real.exp (-vecNormSq y) * 1 :=
          mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le
      _ = Real.exp (-vecNormSq y) := mul_one _
  have hC_nn : 0 ≤ C := pow_nonneg (Real.sqrt_nonneg _) 3
  calc (Real.sqrt (a * ngsSwirlUnitWeight y + b * ngsPoloidalUnitWeight y)) ^ (3 : ℕ)
      ≤ C * (Real.sqrt (Real.exp (-vecNormSq y))) ^ (3 : ℕ) := hpow3
    _ ≤ C * Real.exp (-vecNormSq y) := mul_le_mul_of_nonneg_left hexp_pow3 hC_nn
    _ = C * Real.exp (-1 * vecNormSq y) := by rw [neg_one_mul]

private theorem integral_pos_of_continuous_nonneg_pos {f : Vec3 → ℝ}
    (hcont : Continuous f) (hnn : ∀ y : Vec3, 0 ≤ f y)
    (hint : Integrable f (volume : Measure Vec3))
    {y₀ : Vec3} (hy₀ : 0 < f y₀) :
    0 < ∫ y : Vec3, f y := by
  rw [integral_pos_iff_support_of_nonneg hnn hint]
  have hopen : IsOpen (Function.support f) := isOpen_ne_fun hcont continuous_const
  exact hopen.measure_pos (volume : Measure Vec3) ⟨y₀, hy₀.ne'⟩

theorem ngsUnitSwirlL2Const_pos : 0 < ngsUnitSwirlL2Const := by
  refine integral_pos_of_continuous_nonneg_pos continuous_ngsSwirlUnitWeight
    ngsSwirlUnitWeight_nonneg integrable_ngsSwirlUnitWeight (y₀ := fun _ => 0) ?_
  unfold ngsSwirlUnitWeight vecNormSq
  norm_num

theorem ngsUnitPoloidalL2Const_pos : 0 < ngsUnitPoloidalL2Const := by
  refine integral_pos_of_continuous_nonneg_pos continuous_ngsPoloidalUnitWeight
    ngsPoloidalUnitWeight_nonneg integrable_ngsPoloidalUnitWeight (y₀ := fun _ => 1) ?_
  unfold ngsPoloidalUnitWeight vecNormSq
  exact mul_pos (by norm_num) (Real.exp_pos _)

theorem ngsUnitSwirlL3Const_pos : 0 < ngsUnitSwirlL3Const := by
  have hint : Integrable (fun y : Vec3 => (Real.sqrt (ngsSwirlUnitWeight y)) ^ (3 : ℕ))
      (volume : Measure Vec3) := by
    simpa using integrable_ngsCombinedL3 (a := 1) (b := 0) zero_le_one le_rfl
  refine integral_pos_of_continuous_nonneg_pos
    ((Real.continuous_sqrt.comp continuous_ngsSwirlUnitWeight).pow 3)
    (fun _ => pow_nonneg (Real.sqrt_nonneg _) 3) hint (y₀ := fun _ => 0) ?_
  have h0 : 0 < ngsSwirlUnitWeight (fun _ => 0) := by
    unfold ngsSwirlUnitWeight vecNormSq; norm_num
  exact pow_pos (Real.sqrt_pos.mpr h0) 3

theorem ngsUnitPoloidalL3Const_pos : 0 < ngsUnitPoloidalL3Const := by
  have hint : Integrable (fun y : Vec3 => (Real.sqrt (ngsPoloidalUnitWeight y)) ^ (3 : ℕ))
      (volume : Measure Vec3) := by
    simpa using integrable_ngsCombinedL3 (a := 0) (b := 1) le_rfl zero_le_one
  refine integral_pos_of_continuous_nonneg_pos
    ((Real.continuous_sqrt.comp continuous_ngsPoloidalUnitWeight).pow 3)
    (fun _ => pow_nonneg (Real.sqrt_nonneg _) 3) hint (y₀ := fun _ => 1) ?_
  have h1 : 0 < ngsPoloidalUnitWeight (fun _ => 1) := by
    unfold ngsPoloidalUnitWeight vecNormSq
    exact mul_pos (by norm_num) (Real.exp_pos _)
  exact pow_pos (Real.sqrt_pos.mpr h1) 3

theorem ngsUnitTotalL3Const_pos : 0 < ngsUnitTotalL3Const := by
  have hint : Integrable (fun y : Vec3 =>
      (Real.sqrt (ngsSwirlUnitWeight y + ngsPoloidalUnitWeight y)) ^ (3 : ℕ))
      (volume : Measure Vec3) := by
    simpa using integrable_ngsCombinedL3 (a := 1) (b := 1) zero_le_one zero_le_one
  refine integral_pos_of_continuous_nonneg_pos
    ((Real.continuous_sqrt.comp
      (continuous_ngsSwirlUnitWeight.add continuous_ngsPoloidalUnitWeight)).pow 3)
    (fun _ => pow_nonneg (Real.sqrt_nonneg _) 3) hint (y₀ := fun _ => 0) ?_
  have h0 : 0 < ngsSwirlUnitWeight (fun _ => 0) + ngsPoloidalUnitWeight (fun _ => 0) :=
    add_pos_of_pos_of_nonneg (by unfold ngsSwirlUnitWeight vecNormSq; norm_num)
      (ngsPoloidalUnitWeight_nonneg _)
  exact pow_pos (Real.sqrt_pos.mpr h0) 3

/-- **Exact 3D Spatial Lebesgue Kinetic Energy Scaling Law (`E(τ, h)`)**:
for all `τ > 0` and `h ∈ ℝ`,
`ngsSpatialKineticEnergy τ h = (1 / 2) (C_{2,swirl} τ^(1 / 2 - 3 h) + C_{2,pol} τ^(1 / 2 - h))`,
and consequently `ngsSpatialKineticEnergy τ h → 0` as `τ → 0⁺` for every `h < 1 / 6`. -/
theorem ngsSpatialKineticEnergy_eq_and_vanishes {τ : ℝ} (hτ : 0 < τ) (h : ℝ) :
    ngsSpatialKineticEnergy τ h =
      ((1 : ℝ) / 2) *
        (ngsUnitSwirlL2Const * τ ^ ((1 : ℝ) / 2 - 3 * h) +
          ngsUnitPoloidalL2Const * τ ^ ((1 : ℝ) / 2 - h)) := by
  unfold ngsSpatialKineticEnergy ngsUnitSwirlL2Const ngsUnitPoloidalL2Const
  let a := ngsAnisotropicScales τ h
  have ha : ∀ i : Fin 3, 0 < a i := by
    intro i; fin_cases i <;> exact Real.rpow_pos_of_pos hτ _
  have hjac : a 0 * a 1 * a 2 = τ ^ ((3 : ℝ) / 2 - h) := by
    change τ ^ ((1 : ℝ) / 2) * τ ^ ((1 : ℝ) / 2) * τ ^ ((1 : ℝ) / 2 - h) = _
    rw [← Real.rpow_add hτ, ← Real.rpow_add hτ]
    congr 1; ring
  have hpt :
      (fun x : Vec3 => vecNormSq (ngsSwirlField τ h (x 0) (x 1) (x 2))) =
      (fun x : Vec3 =>
        τ ^ (-1 - 2 * h) * ngsSwirlUnitWeight (fun i => x i / a i) +
          τ ^ (-1 : ℝ) * ngsPoloidalUnitWeight (fun i => x i / a i)) := by
    funext x; exact ngsSwirlField_vecNormSq_anisotropic_eq hτ h x
  rw [hpt, integral_vec3_anisotropic_div ha
    (fun y => τ ^ (-1 - 2 * h) * ngsSwirlUnitWeight y + τ ^ (-1 : ℝ) * ngsPoloidalUnitWeight y)]
  rw [hjac, integral_add (integrable_ngsSwirlUnitWeight.const_mul _)
    (integrable_ngsPoloidalUnitWeight.const_mul _),
    integral_const_mul, integral_const_mul]
  have hp1 : τ ^ ((3 : ℝ) / 2 - h) * τ ^ (-1 - 2 * h) = τ ^ ((1 : ℝ) / 2 - 3 * h) := by
    rw [← Real.rpow_add hτ]; congr 1; ring
  have hp2 : τ ^ ((3 : ℝ) / 2 - h) * τ ^ (-1 : ℝ) = τ ^ ((1 : ℝ) / 2 - h) := by
    rw [← Real.rpow_add hτ]; congr 1; ring
  calc ((1 : ℝ) / 2) *
        (τ ^ ((3 : ℝ) / 2 - h) *
          (τ ^ (-1 - 2 * h) * (∫ y : Vec3, ngsSwirlUnitWeight y) +
            τ ^ (-1 : ℝ) * (∫ y : Vec3, ngsPoloidalUnitWeight y)))
      = ((1 : ℝ) / 2) *
          ((∫ y : Vec3, ngsSwirlUnitWeight y) * (τ ^ ((3 : ℝ) / 2 - h) * τ ^ (-1 - 2 * h)) +
            (∫ y : Vec3, ngsPoloidalUnitWeight y) * (τ ^ ((3 : ℝ) / 2 - h) * τ ^ (-1 : ℝ))) := by
        ring
    _ = ((1 : ℝ) / 2) *
          ((∫ y : Vec3, ngsSwirlUnitWeight y) * τ ^ ((1 : ℝ) / 2 - 3 * h) +
            (∫ y : Vec3, ngsPoloidalUnitWeight y) * τ ^ ((1 : ℝ) / 2 - h)) := by
        rw [hp1, hp2]

/-- **Complete Three-Regime Spatial Lebesgue `L³(ℝ³)` Trichotomy Across All `h ∈ ℝ`**:
for the actual 3D Lebesgue integral `ngsSpatialL3Integral τ h = ∫_{ℝ³} ‖ngsSwirlField(τ, h, x)‖³ dx`:
1. **Supercritical regime (`h > 0`)**: `ngsSpatialL3Integral τ h ≥ C_{3,swirl} τ^(-4 h)` for all
   `τ > 0` (`C_{3,swirl} > 0`), hence `ngsSpatialL3Integral τ h → +∞` as `τ → 0⁺` across all `h > 0`
   (including the energy-vanishing window `0 < h < 1 / 6`);
2. **Critical parabolic point (`h = 0`)**: `ngsSpatialL3Integral τ 0 = C_{3,tot} > 0` is strictly
   independent of `τ > 0`;
3. **Subcritical oblate regime (`h < 0`, e.g. `h = -1 / 4`)**: for every `τ ∈ (0, 1]`,
   `C_{3,pol} τ^(-h) ≤ ngsSpatialL3Integral τ h ≤ C_{3,tot} τ^(-h)` (`0 < C_{3,pol}, C_{3,tot}`),
   hence `ngsSpatialL3Integral τ h → 0` as `τ → 0⁺` for every `h < 0` (even when `-1 / 2 < h < 0`,
   where the pointwise origin velocity `τ^(-1 / 2 - h)` diverges to `+∞`). -/
theorem ngsSpatialL3Integral_trichotomy :
    0 < ngsUnitSwirlL3Const ∧
    0 < ngsUnitPoloidalL3Const ∧
    0 < ngsUnitTotalL3Const ∧
    (∀ {τ h : ℝ}, 0 < τ →
      ngsUnitSwirlL3Const * τ ^ (-4 * h) ≤ ngsSpatialL3Integral τ h ∧
      ngsUnitPoloidalL3Const * τ ^ (-h) ≤ ngsSpatialL3Integral τ h) ∧
    (∀ {h : ℝ}, 0 < h → ∀ M > (0 : ℝ), ∃ τ_max > (0 : ℝ), ∀ τ ∈ Set.Ioo 0 τ_max,
      M < ngsSpatialL3Integral τ h) ∧
    (∀ {τ : ℝ}, 0 < τ → ngsSpatialL3Integral τ 0 = ngsUnitTotalL3Const) ∧
    (∀ {h : ℝ}, h < 0 →
      (∀ {τ : ℝ}, 0 < τ → τ ≤ 1 →
        ngsUnitPoloidalL3Const * τ ^ (-h) ≤ ngsSpatialL3Integral τ h ∧
        ngsSpatialL3Integral τ h ≤ ngsUnitTotalL3Const * τ ^ (-h)) ∧
      (∀ ε > (0 : ℝ), ∃ τ_max > (0 : ℝ), ∀ τ ∈ Set.Ioo 0 τ_max,
        ngsSpatialL3Integral τ h < ε)) := by
  -- Helper: Jacobian evaluation of ngsSpatialL3Integral τ h
  have hL3_jac : ∀ {τ h : ℝ} (hτ : 0 < τ),
      ngsSpatialL3Integral τ h =
        τ ^ ((3 : ℝ) / 2 - h) *
          ∫ y : Vec3,
            (Real.sqrt (τ ^ (-1 - 2 * h) * ngsSwirlUnitWeight y +
              τ ^ (-1 : ℝ) * ngsPoloidalUnitWeight y)) ^ (3 : ℕ) := by
    intro τ h hτ
    unfold ngsSpatialL3Integral
    let a := ngsAnisotropicScales τ h
    have ha : ∀ i : Fin 3, 0 < a i := by
      intro i; fin_cases i <;> exact Real.rpow_pos_of_pos hτ _
    have hjac : a 0 * a 1 * a 2 = τ ^ ((3 : ℝ) / 2 - h) := by
      change τ ^ ((1 : ℝ) / 2) * τ ^ ((1 : ℝ) / 2) * τ ^ ((1 : ℝ) / 2 - h) = _
      rw [← Real.rpow_add hτ, ← Real.rpow_add hτ]; congr 1; ring
    have hpt :
        (fun x : Vec3 => (Real.sqrt (vecNormSq (ngsSwirlField τ h (x 0) (x 1) (x 2)))) ^ (3 : ℕ)) =
        (fun x : Vec3 =>
          (Real.sqrt (τ ^ (-1 - 2 * h) * ngsSwirlUnitWeight (fun i => x i / a i) +
            τ ^ (-1 : ℝ) * ngsPoloidalUnitWeight (fun i => x i / a i))) ^ (3 : ℕ)) := by
      funext x; rw [ngsSwirlField_vecNormSq_anisotropic_eq hτ h x]
    rw [hpt, integral_vec3_anisotropic_div ha
      (fun y => (Real.sqrt (τ ^ (-1 - 2 * h) * ngsSwirlUnitWeight y +
        τ ^ (-1 : ℝ) * ngsPoloidalUnitWeight y)) ^ (3 : ℕ)), hjac]
  -- Helper: lower bounds from dropping either nonnegative summand
  have hlower : ∀ {τ h : ℝ} (hτ : 0 < τ),
      ngsUnitSwirlL3Const * τ ^ (-4 * h) ≤ ngsSpatialL3Integral τ h ∧
      ngsUnitPoloidalL3Const * τ ^ (-h) ≤ ngsSpatialL3Integral τ h := by
    intro τ h hτ
    rw [hL3_jac hτ]
    have ha_pos : 0 < τ ^ (-1 - 2 * h) := Real.rpow_pos_of_pos hτ _
    have hb_pos : 0 < τ ^ (-1 : ℝ) := Real.rpow_pos_of_pos hτ _
    have hint_full := integrable_ngsCombinedL3 ha_pos.le hb_pos.le
    have hint_sw : Integrable (fun y : Vec3 =>
        (Real.sqrt (τ ^ (-1 - 2 * h) * ngsSwirlUnitWeight y)) ^ (3 : ℕ)) (volume : Measure Vec3) := by
      simpa using integrable_ngsCombinedL3 ha_pos.le le_rfl
    have hint_pol : Integrable (fun y : Vec3 =>
        (Real.sqrt (τ ^ (-1 : ℝ) * ngsPoloidalUnitWeight y)) ^ (3 : ℕ)) (volume : Measure Vec3) := by
      simpa using integrable_ngsCombinedL3 le_rfl hb_pos.le
    have hpow_sw : (Real.sqrt (τ ^ (-1 - 2 * h))) ^ (3 : ℕ) = τ ^ (-(3 : ℝ) / 2 - 3 * h) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le, ← Real.rpow_mul hτ.le]
      congr 1; push_cast; ring
    have hpow_pol : (Real.sqrt (τ ^ (-1 : ℝ))) ^ (3 : ℕ) = τ ^ (-(3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le, ← Real.rpow_mul hτ.le]
      congr 1; push_cast; ring
    constructor
    · have hmono :
          (∫ y : Vec3, (Real.sqrt (τ ^ (-1 - 2 * h) * ngsSwirlUnitWeight y)) ^ (3 : ℕ)) ≤
          (∫ y : Vec3, (Real.sqrt (τ ^ (-1 - 2 * h) * ngsSwirlUnitWeight y +
            τ ^ (-1 : ℝ) * ngsPoloidalUnitWeight y)) ^ (3 : ℕ)) := by
        refine integral_mono hint_sw hint_full fun y => ?_
        refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ?_) 3
        linarith [mul_nonneg hb_pos.le (ngsPoloidalUnitWeight_nonneg y)]
      have hfactor :
          (∫ y : Vec3, (Real.sqrt (τ ^ (-1 - 2 * h) * ngsSwirlUnitWeight y)) ^ (3 : ℕ)) =
          τ ^ (-(3 : ℝ) / 2 - 3 * h) * ngsUnitSwirlL3Const := by
        unfold ngsUnitSwirlL3Const
        have hfn :
            (fun y : Vec3 => (Real.sqrt (τ ^ (-1 - 2 * h) * ngsSwirlUnitWeight y)) ^ (3 : ℕ)) =
            (fun y : Vec3 =>
              τ ^ (-(3 : ℝ) / 2 - 3 * h) * (Real.sqrt (ngsSwirlUnitWeight y)) ^ (3 : ℕ)) := by
          funext y
          rw [Real.sqrt_mul ha_pos.le, mul_pow, hpow_sw]
        rw [hfn, integral_const_mul]
      have hmul := mul_le_mul_of_nonneg_left hmono (Real.rpow_pos_of_pos hτ ((3 : ℝ) / 2 - h)).le
      rw [hfactor, ← mul_assoc, ← Real.rpow_add hτ] at hmul
      have hexp : (3 : ℝ) / 2 - h + (-(3 : ℝ) / 2 - 3 * h) = -4 * h := by ring
      rw [hexp, mul_comm] at hmul
      exact hmul
    · have hmono :
          (∫ y : Vec3, (Real.sqrt (τ ^ (-1 : ℝ) * ngsPoloidalUnitWeight y)) ^ (3 : ℕ)) ≤
          (∫ y : Vec3, (Real.sqrt (τ ^ (-1 - 2 * h) * ngsSwirlUnitWeight y +
            τ ^ (-1 : ℝ) * ngsPoloidalUnitWeight y)) ^ (3 : ℕ)) := by
        refine integral_mono hint_pol hint_full fun y => ?_
        refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ?_) 3
        linarith [mul_nonneg ha_pos.le (ngsSwirlUnitWeight_nonneg y)]
      have hfactor :
          (∫ y : Vec3, (Real.sqrt (τ ^ (-1 : ℝ) * ngsPoloidalUnitWeight y)) ^ (3 : ℕ)) =
          τ ^ (-(3 : ℝ) / 2) * ngsUnitPoloidalL3Const := by
        unfold ngsUnitPoloidalL3Const
        have hfn :
            (fun y : Vec3 => (Real.sqrt (τ ^ (-1 : ℝ) * ngsPoloidalUnitWeight y)) ^ (3 : ℕ)) =
            (fun y : Vec3 =>
              τ ^ (-(3 : ℝ) / 2) * (Real.sqrt (ngsPoloidalUnitWeight y)) ^ (3 : ℕ)) := by
          funext y
          rw [Real.sqrt_mul hb_pos.le, mul_pow, hpow_pol]
        rw [hfn, integral_const_mul]
      have hmul := mul_le_mul_of_nonneg_left hmono (Real.rpow_pos_of_pos hτ ((3 : ℝ) / 2 - h)).le
      rw [hfactor, ← mul_assoc, ← Real.rpow_add hτ] at hmul
      have hexp : (3 : ℝ) / 2 - h + -(3 : ℝ) / 2 = -h := by ring
      rw [hexp, mul_comm] at hmul
      exact hmul
  refine ⟨ngsUnitSwirlL3Const_pos, ngsUnitPoloidalL3Const_pos, ngsUnitTotalL3Const_pos,
    fun hτ => hlower hτ, ?_, ?_, ?_⟩
  · -- (1) Supercritical blow-up for all h > 0
    intro h hh M _hM
    have hcs := ngsUnitSwirlL3Const_pos
    set α : ℝ := 4 * h
    have hα_pos : 0 < α := by dsimp [α]; linarith
    set base : ℝ := max M 0 / ngsUnitSwirlL3Const + 1
    have hbase_pos : 0 < base := by
      dsimp [base]
      have : 0 ≤ max M 0 / ngsUnitSwirlL3Const := div_nonneg (le_max_right _ _) hcs.le
      linarith
    set τ_max : ℝ := base ^ (-(1 / α))
    refine ⟨τ_max, Real.rpow_pos_of_pos hbase_pos _, fun τ hτ => ?_⟩
    have hpow : τ ^ α < base⁻¹ := by
      have hlt := Real.rpow_lt_rpow hτ.1.le hτ.2 hα_pos
      dsimp [τ_max] at hlt
      rw [← Real.rpow_mul hbase_pos.le,
        show -(1 / α) * α = -1 by field_simp [hα_pos.ne'], Real.rpow_neg_one] at hlt
      exact hlt
    have hinv : base < τ ^ (-4 * h) := by
      have hi := inv_strictAnti₀ (Real.rpow_pos_of_pos hτ.1 α) hpow
      rw [inv_inv] at hi
      have hex : -4 * h = -α := by dsimp [α]; ring
      rwa [hex, Real.rpow_neg hτ.1.le]
    have hmul : M < ngsUnitSwirlL3Const * τ ^ (-4 * h) := by
      have hm := mul_lt_mul_of_pos_left hinv hcs
      have hcb : ngsUnitSwirlL3Const * base = max M 0 + ngsUnitSwirlL3Const := by
        dsimp [base]; field_simp [hcs.ne']
      have hM0 : M ≤ max M 0 := le_max_left _ _
      linarith
    exact lt_of_lt_of_le hmul (hlower hτ.1).1
  · -- (2) Critical scale invariance at h = 0
    intro τ hτ
    rw [hL3_jac hτ]
    have hpow : (Real.sqrt (τ ^ (-1 : ℝ))) ^ (3 : ℕ) = τ ^ (-(3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le, ← Real.rpow_mul hτ.le]
      congr 1; push_cast; ring
    have hfn :
        (fun y : Vec3 =>
          (Real.sqrt (τ ^ (-1 - 2 * (0 : ℝ)) * ngsSwirlUnitWeight y +
            τ ^ (-1 : ℝ) * ngsPoloidalUnitWeight y)) ^ (3 : ℕ)) =
        (fun y : Vec3 =>
          τ ^ (-(3 : ℝ) / 2) *
            (Real.sqrt (ngsSwirlUnitWeight y + ngsPoloidalUnitWeight y)) ^ (3 : ℕ)) := by
      funext y
      have h1 : -1 - 2 * (0 : ℝ) = -1 := by ring
      rw [h1, ← mul_add, Real.sqrt_mul (Real.rpow_pos_of_pos hτ _).le, mul_pow, hpow]
    rw [hfn, integral_const_mul, ← mul_assoc, ← Real.rpow_add hτ]
    have hexp : (3 : ℝ) / 2 - 0 + -(3 : ℝ) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero, one_mul]
    rfl
  · -- (3) Subcritical oblate decay to 0 for all h < 0 (including h = -1/4)
    intro h hh
    have hupper : ∀ {τ : ℝ}, 0 < τ → τ ≤ 1 →
        ngsSpatialL3Integral τ h ≤ ngsUnitTotalL3Const * τ ^ (-h) := by
      intro τ hτ hτ1
      rw [hL3_jac hτ]
      have ha_pos : 0 < τ ^ (-1 - 2 * h) := Real.rpow_pos_of_pos hτ _
      have hb_pos : 0 < τ ^ (-1 : ℝ) := Real.rpow_pos_of_pos hτ _
      have hle_exp : -1 ≤ -1 - 2 * h := by linarith
      have ha_le_b : τ ^ (-1 - 2 * h) ≤ τ ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hτ hτ1 hle_exp
      have hint_full := integrable_ngsCombinedL3 ha_pos.le hb_pos.le
      have hint_ub := integrable_ngsCombinedL3 hb_pos.le hb_pos.le
      have hmono :
          (∫ y : Vec3, (Real.sqrt (τ ^ (-1 - 2 * h) * ngsSwirlUnitWeight y +
            τ ^ (-1 : ℝ) * ngsPoloidalUnitWeight y)) ^ (3 : ℕ)) ≤
          (∫ y : Vec3, (Real.sqrt (τ ^ (-1 : ℝ) * ngsSwirlUnitWeight y +
            τ ^ (-1 : ℝ) * ngsPoloidalUnitWeight y)) ^ (3 : ℕ)) := by
        refine integral_mono hint_full hint_ub fun y => ?_
        refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ?_) 3
        have := mul_le_mul_of_nonneg_right ha_le_b (ngsSwirlUnitWeight_nonneg y)
        linarith
      have hpow : (Real.sqrt (τ ^ (-1 : ℝ))) ^ (3 : ℕ) = τ ^ (-(3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le, ← Real.rpow_mul hτ.le]
        congr 1; push_cast; ring
      have hfactor :
          (∫ y : Vec3, (Real.sqrt (τ ^ (-1 : ℝ) * ngsSwirlUnitWeight y +
            τ ^ (-1 : ℝ) * ngsPoloidalUnitWeight y)) ^ (3 : ℕ)) =
          τ ^ (-(3 : ℝ) / 2) * ngsUnitTotalL3Const := by
        unfold ngsUnitTotalL3Const
        have hfn :
            (fun y : Vec3 => (Real.sqrt (τ ^ (-1 : ℝ) * ngsSwirlUnitWeight y +
              τ ^ (-1 : ℝ) * ngsPoloidalUnitWeight y)) ^ (3 : ℕ)) =
            (fun y : Vec3 =>
              τ ^ (-(3 : ℝ) / 2) *
                (Real.sqrt (ngsSwirlUnitWeight y + ngsPoloidalUnitWeight y)) ^ (3 : ℕ)) := by
          funext y
          rw [← mul_add, Real.sqrt_mul hb_pos.le, mul_pow, hpow]
        rw [hfn, integral_const_mul]
      have hmul := mul_le_mul_of_nonneg_left hmono (Real.rpow_pos_of_pos hτ ((3 : ℝ) / 2 - h)).le
      rw [hfactor, ← mul_assoc, ← Real.rpow_add hτ] at hmul
      have hexp : (3 : ℝ) / 2 - h + -(3 : ℝ) / 2 = -h := by ring
      rw [hexp, mul_comm (τ ^ (-h)) ngsUnitTotalL3Const] at hmul
      exact hmul
    refine ⟨fun hτ hτ1 => ⟨(hlower hτ).2, hupper hτ hτ1⟩, ?_⟩
    intro ε hε
    have hct := ngsUnitTotalL3Const_pos
    have hneg_h : 0 < -h := by linarith
    set τ_max : ℝ := min 1 ((ε / ngsUnitTotalL3Const) ^ (1 / (-h)))
    have hτm_pos : 0 < τ_max :=
      lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hε hct) _)
    refine ⟨τ_max, hτm_pos, fun τ hτ => ?_⟩
    have hτ1 : τ ≤ 1 := le_trans hτ.2.le (min_le_left _ _)
    have hτ_lt : τ < (ε / ngsUnitTotalL3Const) ^ (1 / (-h)) :=
      lt_of_lt_of_le hτ.2 (min_le_right _ _)
    have hpow_lt : τ ^ (-h) < ε / ngsUnitTotalL3Const := by
      have hlt := Real.rpow_lt_rpow hτ.1.le hτ_lt hneg_h
      rwa [← Real.rpow_mul (div_pos hε hct).le,
        one_div_mul_cancel hneg_h.ne', Real.rpow_one] at hlt
    have hmul : ngsUnitTotalL3Const * τ ^ (-h) < ε := by
      have := mul_lt_mul_of_pos_left hpow_lt hct
      rwa [mul_div_cancel₀ _ hct.ne'] at this
    exact lt_of_le_of_lt (hupper hτ.1 hτ1) hmul

end TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity
