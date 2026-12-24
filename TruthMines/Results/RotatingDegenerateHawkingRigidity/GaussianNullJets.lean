module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.Compact
public import TruthMines.Results.RotatingDegenerateHawkingRigidity.SectionCalibration

/-!
# Boosted Gaussian Null Matrix Algebra and Horizon Null-Normal Collinearity Foundations

Provides the algebraic, differential, and horizon-kinematic helpers consumed by the Step 1 collar
construction (`HorizonSectionIsometry.lean`, `HorizonIntrinsicAxisymmetry.lean`,
`HorizonNhekCalibration.lean`, `HorizonCollarConstruction.lean`) and the Step 4 curvature-wave
system (`KillingWaveTransport.lean`):

1. **Exact `4 × 4` boosted Gaussian null matrix inverse (`boostedGncMat4`, `boostedGncInvMat4`,
   `boostedGncMat4_det`, `boostedGncMat4_inv_eq`)**:
   explicit closed-form determinant `-Γ² (g₁₁ g₂₂ - g₁₂²)` and inverse of the `4 × 4` boosted
   Gaussian null metric block.
2. **Iterated Lie derivatives and periodic constant-rate vanishing (`iterLieScalar4`,
   `contDiffOn_iterLieScalar4`, `periodic_deriv_zero_of_const_deriv`)**:
   smoothness of iterated directional Lie derivatives on open sets in `ℝ⁴` and vanishing of the
   constant growth rate of any differentiable periodic profile.
3. **Killing horizon null-normal and shift kinematics (`killing_covDerivAlongVec4_eq_lieDerivMetric4`,
   `stationary_orthog_horizon_null_normal`, `horizon_null_normal_properties_on_section`,
   `sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null`,
   `stationary_collinear_with_lorentzGrad4_along_flow`,
   `exists_nonzero_sectionShiftVec4_of_rotating`)**:
   `g`-orthogonality of `T` to `∇f_H` along `H`, collinearity of the pole-free slicing-normalized
   null generator `sectionGeneratorVec4` with `lorentzGrad4 g f_H` across `unitSphere2`, and
   existence of a point `q₀ ∈ unitSphere2` where the intrinsic shift `sectionShiftVec4` is nonzero
   whenever `H` is rotating.

The full geometric Step 1 theorems built on top of these primitives live in the horizon collar
modules: `horizon_second_fundamental_form_zero` (`HorizonSectionIsometry.lean`),
`orbit_integral_sectionSurfaceGravity3_eq_zero` and `exists_hollands_ishibashi_resliced_section`
(`HorizonIntrinsicAxisymmetry.lean`), and `affineGnc_all_order_axial_jets`
(`HorizonNhekCalibration.lean`).
-/

@[expose] public section

noncomputable section

open Finset intervalIntegral Matrix MeasureTheory Set
open scoped ContDiff Real

namespace TruthMines.Results.RotatingDegenerateHawkingRigidity

/-- Iterated directional derivative `(D_L)^m f (x)` of a scalar field `f : Vec4 → ℝ` along a vector
field `L : VecField4` on `ℝ⁴`. -/
def iterLieScalar4 : ℕ → VecField4 → (Vec4 → ℝ) → Vec4 → ℝ
  | 0, _, f, x => f x
  | m + 1, L, f, x =>
      ∑ μ : Fin 4, L x μ * pderiv4 μ (iterLieScalar4 m L f) x

/-! ### 1B. Exact `4 × 4` Boosted Gaussian Null Matrix Inverse and Pure-Vacuum (`Λ = 0`) Spacelike `dr_fn` Identity -/

/-- Exact `4 × 4` metric matrix `G_{μν}` in boosted Gaussian null coordinates
`(x⁰, x¹, x², x³) = (v, r_fn, y¹, y²)` around a degenerate (`κ = 0`) Killing horizon `{r_fn = 0}`:
`g_{rr} = 0`, `g_{rA} = 0`, `g_{vr} = Γ`, `g_{vv} = r² F`, `g_{vA} = r h_A`, `g_{AB} = γ_{AB}`. -/
def boostedGncMat4 (r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![r ^ 2 * F, Γ, r * h₁, r * h₂;
     Γ,         0, 0,      0;
     r * h₁,    0, g₁₁,    g₁₂;
     r * h₂,    0, g₁₂,    g₂₂]

/-- Closed-form inverse matrix `(G⁻¹)^{μν}` of `boostedGncMat4`. Note that `(G⁻¹)^{00} = 0`,
`(G⁻¹)^{0A} = 0`, and `(G⁻¹)^{01} = 1 / Γ` hold **identically** for all `r`, while
`(G⁻¹)^{11} = (r² / Γ²) (|h|_{γ⁻¹}² - F)`. -/
def boostedGncInvMat4 (r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let Δ := g₁₁ * g₂₂ - g₁₂ ^ 2
  let hNormSq := (g₂₂ * h₁ ^ 2 - 2 * g₁₂ * h₁ * h₂ + g₁₁ * h₂ ^ 2) / Δ
  !![0, 1 / Γ, 0, 0;
     1 / Γ, (r ^ 2 / Γ ^ 2) * (hNormSq - F),
       r * (g₁₂ * h₂ - g₂₂ * h₁) / (Γ * Δ),
       -r * (g₁₁ * h₂ - g₁₂ * h₁) / (Γ * Δ);
     0, r * (g₁₂ * h₂ - g₂₂ * h₁) / (Γ * Δ), g₂₂ / Δ, -g₁₂ / Δ;
     0, -r * (g₁₁ * h₂ - g₁₂ * h₁) / (Γ * Δ), -g₁₂ / Δ, g₁₁ / Δ]

/-- **Exact `4 × 4` boosted GNC matrix inverse**. -/
theorem boostedGncMat4_mul_inv {r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂ : ℝ}
    (hΓ : Γ ≠ 0) (hΔ : g₁₁ * g₂₂ - g₁₂ ^ 2 ≠ 0) :
    boostedGncMat4 r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂ *
      boostedGncInvMat4 r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂ = 1 := by
  have hΔ' : -g₁₂ ^ 2 + g₂₂ * g₁₁ ≠ 0 := by intro h; apply hΔ; linarith
  have hΔ'' : g₂₂ * g₁₁ - g₁₂ ^ 2 ≠ 0 := by intro h; apply hΔ; linarith
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [boostedGncMat4, boostedGncInvMat4] <;>
    field_simp [hΓ, hΔ, hΔ', hΔ''] <;>
    ring

/-- **Exact `4 × 4` boosted GNC determinant `det G = -Γ² (g₁₁ g₂₂ - g₁₂²)`**. -/
theorem boostedGncMat4_det (r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂ : ℝ) :
    (boostedGncMat4 r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂).det =
      -Γ ^ 2 * (g₁₁ * g₂₂ - g₁₂ ^ 2) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [boostedGncMat4, Fin.succAbove]
  ring

/-- **Exact nonsingular matrix inverse identification `(boostedGncMat4 ...)⁻¹ = boostedGncInvMat4 ...`**. -/
theorem boostedGncMat4_inv_eq {r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂ : ℝ}
    (hΓ : Γ ≠ 0) (hΔ : g₁₁ * g₂₂ - g₁₂ ^ 2 ≠ 0) :
    (boostedGncMat4 r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂)⁻¹ =
      boostedGncInvMat4 r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂ := by
  let M := boostedGncMat4 r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂
  let N := boostedGncInvMat4 r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂
  have hdet : M.det ≠ 0 := by
    dsimp [M]
    rw [boostedGncMat4_det]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hΓ)) hΔ
  have hmul : M * N = 1 := boostedGncMat4_mul_inv hΓ hΔ
  calc M⁻¹ = M⁻¹ * (M * N) := by rw [hmul, Matrix.mul_one]
    _ = (M⁻¹ * M) * N := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * N := by rw [M.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hdet)]
    _ = N := Matrix.one_mul N

/-! ### 1C. Hollands–Ishibashi Smooth Bounded-Orbit `κ = 0` Jet Vanishing Induction -/

/-- **`S¹`-periodicity kills constant axial derivatives**:
If `G : ℝ → ℝ` is `2π`-periodic (`G (2 * Real.pi) = G 0`) with derivative `ψ` (`∂_φ G = ψ`) and
`∂_φ ψ ≡ 0`, then `ψ(φ) = 0` for every `φ ∈ ℝ`. -/
theorem periodic_deriv_zero_of_const_deriv
    {G ψ : ℝ → ℝ}
    (hG_per : G (2 * Real.pi) = G 0)
    (hG_deriv : ∀ φ : ℝ, HasDerivAt G (ψ φ) φ)
    (hψ_deriv : ∀ φ : ℝ, HasDerivAt ψ 0 φ) :
    ∀ φ : ℝ, ψ φ = 0 := by
  have hψ_diff : Differentiable ℝ ψ := fun φ => (hψ_deriv φ).differentiableAt
  have hψ_const : ∀ φ : ℝ, ψ φ = ψ 0 :=
    fun φ => is_const_of_deriv_eq_zero hψ_diff (fun s => (hψ_deriv s).deriv) φ 0
  have hψ_cont : Continuous ψ := hψ_diff.continuous
  have hftc : (∫ φ in (0 : ℝ)..(2 * Real.pi), ψ φ) = G (2 * Real.pi) - G 0 :=
    integral_eq_sub_of_hasDerivAt (fun φ _ => hG_deriv φ)
      (hψ_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
  rw [hG_per, sub_self] at hftc
  have hconst_int : (∫ φ in (0 : ℝ)..(2 * Real.pi), ψ φ) = 2 * Real.pi * ψ 0 := by
    have hfn : ψ = fun _ : ℝ => ψ 0 := by ext φ; exact hψ_const φ
    rw [hfn, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h0 : ψ 0 = 0 := by
    have hmul : 2 * Real.pi * ψ 0 = 0 := by linarith [hftc, hconst_int]
    exact (mul_eq_zero.mp hmul).resolve_left h2pi_ne
  intro φ
  rw [hψ_const φ, h0]

/-! ### 1E. All-Order Transverse Taylor Flatness Along Calibrated Null Geodesics -/

/-- `C^∞` smoothness of coordinate partial derivatives `pderiv4 μ f` on an open set `U`. -/
theorem contDiffOn_pderiv4_of_isOpen {U : Set Vec4} (hOpen : IsOpen U) {f : Vec4 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (μ : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ f) U :=
  (hf.fderiv_of_isOpen hOpen (by simp)).clm_apply contDiffOn_const

/-- `C^∞` smoothness of iterated directional derivatives `iterLieScalar4 m L f` on an open set `U`. -/
theorem contDiffOn_iterLieScalar4 {U : Set Vec4} (hOpen : IsOpen U)
    {L : VecField4} {f : Vec4 → ℝ}
    (hL : ContDiffOn ℝ (⊤ : ℕ∞) L U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (m : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (iterLieScalar4 m L f) U := by
  induction m with
  | zero => exact hf
  | succ m ih =>
      have hcoord : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => L x μ) U := fun μ =>
        (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hL
      exact ContDiffOn.sum fun μ _ => (hcoord μ).mul (contDiffOn_pderiv4_of_isOpen hOpen ih μ)

/-- Coordinate expansion `v = ∑ μ, v μ • basisVec4 μ` in `Vec4`. -/
lemma vec4_eq_sum_basis (v : Vec4) :
    v = ∑ μ : Fin 4, (v μ) • basisVec4 μ := by
  ext ν
  fin_cases ν <;> simp [Fin.sum_univ_four, basisVec4, EuclideanSpace.single]

/-- Directional chain rule `(d/dt) g(γ(t))|_{t=s} = ∑ μ, w μ * ∂_μ g(γ(s))` along a differentiable
curve `γ : ℝ → Vec4`. -/
lemma hasDerivAt_comp_vec4_scalar {g : Vec4 → ℝ} {γ : ℝ → Vec4} {w : Vec4} {s : ℝ}
    (hg : DifferentiableAt ℝ g (γ s)) (hγ : HasDerivAt γ w s) :
    HasDerivAt (fun t => g (γ t)) (∑ μ : Fin 4, w μ * pderiv4 μ g (γ s)) s := by
  have hcomp : HasDerivAt (fun t => g (γ t)) (fderiv ℝ g (γ s) w) s :=
    hg.hasFDerivAt.comp_hasDerivAt s hγ
  have hlin : fderiv ℝ g (γ s) w = ∑ μ : Fin 4, w μ * pderiv4 μ g (γ s) := by
    conv_lhs => rw [vec4_eq_sum_basis w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  rwa [hlin] at hcomp

/-! ### 1G. Intrinsic Horizon Null-Normal Collinearity and Section-Shift Killing Identity -/

lemma hasDerivAt_vec4_of_coords {f : ℝ → Vec4} {v : Vec4} {t : ℝ}
    (h : ∀ σ : Fin 4, HasDerivAt (fun z => f z σ) (v σ) t) :
    HasDerivAt f v t := by
  have hf_eq : f = fun z => ∑ σ : Fin 4, (f z σ) • basisVec4 σ := by
    ext z ν
    exact congr_arg (fun w => w ν) (vec4_eq_sum_basis (f z))
  have hv_eq : v = ∑ σ : Fin 4, (v σ) • basisVec4 σ :=
    vec4_eq_sum_basis v
  rw [hf_eq, hv_eq]
  have hsum := HasDerivAt.sum (u := (univ : Finset (Fin 4)))
    (A := fun (σ : Fin 4) (z : ℝ) => (f z σ) • basisVec4 σ)
    (fun σ _ => (h σ).smul_const (basisVec4 σ))
  simpa [Finset.sum_fn] using hsum

/-- **Exact 4D Killing Equation in Covariant-Derivative Form**:
For any smooth symmetric nonsingular 4D metric `g` on an open set `U ⊆ ℝ⁴`, vector field `K`,
`x ∈ U`, and tangent vectors `u, v : Vec4`,
`g_x(∇_u K, v) + g_x(∇_v K, u) = u^μ v^ν (ℒ_K g)_{μν}(x)`. In particular, whenever
`IsKillingField4 K g U`, `g_x(∇_u K, v) + g_x(∇_v K, u) = 0`. -/
theorem killing_covDerivAlongVec4_eq_lieDerivMetric4
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {K : VecField4}
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (u v : Vec4) :
    bilinForm4 (g x) (covDerivAlongVec4 g u K x) v +
      bilinForm4 (g x) (covDerivAlongVec4 g v K x) u =
    bilinForm4 (lieDerivMetric4 K g x) u v := by
  have hgs : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm x hx) b) a
  have hdg_sym : ∀ c a b : Fin 4,
      pderiv4 c (fun z => g z a b) x = pderiv4 c (fun z => g z b a) x := by
    intro c a b
    unfold pderiv4
    have hev : (fun z => g z a b) =ᶠ[nhds x] fun z => g z b a := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm z hz) b) a
    rw [hev.fderiv_eq]
  have hlow_Γ : ∀ τ a b : Fin 4,
      ∑ σ : Fin 4, g x τ σ * christoffel4 g x σ a b =
        (1 / 2 : ℝ) * (pderiv4 a (fun z => g z b τ) x +
          pderiv4 b (fun z => g z a τ) x - pderiv4 τ (fun z => g z a b) x) := by
    intro τ a b
    unfold christoffel4
    have hinv : g x * (g x)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
    calc ∑ σ : Fin 4, g x τ σ * ((1 / 2 : ℝ) * ∑ ρ : Fin 4, (g x)⁻¹ σ ρ *
            (pderiv4 a (fun z => g z b ρ) x + pderiv4 b (fun z => g z a ρ) x -
              pderiv4 ρ (fun z => g z a b) x))
        = (1 / 2 : ℝ) * ∑ ρ : Fin 4, ((g x * (g x)⁻¹) τ ρ) *
            (pderiv4 a (fun z => g z b ρ) x + pderiv4 b (fun z => g z a ρ) x -
              pderiv4 ρ (fun z => g z a b) x) := by
            simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      _ = (1 / 2 : ℝ) * (pderiv4 a (fun z => g z b τ) x +
            pderiv4 b (fun z => g z a τ) x - pderiv4 τ (fun z => g z a b) x) := by
            rw [hinv]; simp [Matrix.one_apply]
  have hbilin_cov : ∀ w₁ w₂ : Vec4,
      bilinForm4 (g x) (covDerivAlongVec4 g w₁ K x) w₂ =
        (∑ μ : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4,
          g x σ τ * pderiv4 μ (fun z => K z σ) x * w₁ μ * w₂ τ) +
        (∑ μ : Fin 4, ∑ τ : Fin 4, ∑ ν : Fin 4,
          (∑ σ : Fin 4, g x τ σ * christoffel4 g x σ μ ν) * K x ν * w₁ μ * w₂ τ) := by
    intro w₁ w₂
    unfold bilinForm4 covDerivAlongVec4
    have hs : ∀ σ τ : Fin 4, g x σ τ = g x τ σ := fun σ τ => hgs σ τ
    simp only [WithLp.equiv_symm_apply]
    have h1 :
        ∑ σ : Fin 4, ∑ τ : Fin 4, g x σ τ *
          (∑ μ : Fin 4, w₁ μ * (pderiv4 μ (fun z => K z σ) x +
            ∑ ν : Fin 4, christoffel4 g x σ μ ν * K x ν)) * w₂ τ =
        (∑ μ : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4,
          g x σ τ * pderiv4 μ (fun z => K z σ) x * w₁ μ * w₂ τ) +
        (∑ μ : Fin 4, ∑ τ : Fin 4, ∑ ν : Fin 4,
          (∑ σ : Fin 4, g x σ τ * christoffel4 g x σ μ ν) * K x ν * w₁ μ * w₂ τ) := by
      simp only [Fin.sum_univ_four]; ring
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun τ _ =>
        Finset.sum_congr rfl fun ν _ => ?_
    congr 3
    refine Finset.sum_congr rfl fun σ _ => by rw [hs σ τ]
  rw [hbilin_cov u v, hbilin_cov v u]
  simp_rw [hlow_Γ]
  unfold bilinForm4 lieDerivMetric4
  have hgs0 : ∀ a : Fin 4, g x 0 a = g x a 0 := fun a => hgs 0 a
  have hgs1 : ∀ a : Fin 4, g x 1 a = g x a 1 := fun a => hgs 1 a
  have hgs2 : ∀ a : Fin 4, g x 2 a = g x a 2 := fun a => hgs 2 a
  have hgs3 : ∀ a : Fin 4, g x 3 a = g x a 3 := fun a => hgs 3 a
  have hd0 : ∀ c a : Fin 4, pderiv4 c (fun z => g z 0 a) x = pderiv4 c (fun z => g z a 0) x := fun c a => hdg_sym c 0 a
  have hd1 : ∀ c a : Fin 4, pderiv4 c (fun z => g z 1 a) x = pderiv4 c (fun z => g z a 1) x := fun c a => hdg_sym c 1 a
  have hd2 : ∀ c a : Fin 4, pderiv4 c (fun z => g z 2 a) x = pderiv4 c (fun z => g z a 2) x := fun c a => hdg_sym c 2 a
  have hd3 : ∀ c a : Fin 4, pderiv4 c (fun z => g z 3 a) x = pderiv4 c (fun z => g z a 3) x := fun c a => hdg_sym c 3 a
  simp only [Fin.sum_univ_four]
  simp_rw [hgs1 0, hgs2 0, hgs2 1, hgs3 0, hgs3 1, hgs3 2,
           hd0 _ 1, hd0 _ 2, hd0 _ 3, hd1 _ 2, hd1 _ 3, hd2 _ 3]
  ring

/-- Pairing identity `g_x(∇^♯ f(x), v) = ∑_ν ∂_ν f(x) v^ν`. -/
lemma bilinForm4_lorentzGrad4_left_gnj
    {g : Sym2Field4} {f : Vec4 → ℝ} {x : Vec4}
    (hSymm : (g x).IsSymm) (hdet : (g x).det ≠ 0) (v : Vec4) :
    bilinForm4 (g x) (lorentzGrad4 g f x) v = ∑ ν : Fin 4, pderiv4 ν f x * v ν := by
  have hgs : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hSymm b) a
  have hinv : g x * (g x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr hdet)
  unfold bilinForm4 lorentzGrad4
  simp only [WithLp.equiv_symm_apply]
  calc ∑ μ : Fin 4, ∑ τ : Fin 4, g x μ τ * (∑ ν : Fin 4, (g x)⁻¹ μ ν * pderiv4 ν f x) * v τ
      = ∑ μ : Fin 4, ∑ τ : Fin 4, g x τ μ * (∑ ν : Fin 4, (g x)⁻¹ μ ν * pderiv4 ν f x) * v τ := by
          refine Finset.sum_congr rfl fun μ _ =>
            Finset.sum_congr rfl fun τ _ => by rw [hgs μ τ]
    _ = ∑ τ : Fin 4, ∑ ν : Fin 4, ((g x * (g x)⁻¹) τ ν) * pderiv4 ν f x * v τ := by
          simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
    _ = ∑ ν : Fin 4, pderiv4 ν f x * v ν := by
          rw [hinv]; simp [Matrix.one_apply]

/-- **Stationary Killing Orthogonality to the Horizon Null Normal**:
Under `RotatingMeanDegenerateHorizonData4`, `T` annihilates `df_H` and is `g`-orthogonal to
`lorentzGrad4 g f_H` everywhere on `Ω`. -/
theorem stationary_orthog_horizon_null_normal
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {x : Vec4} (hx : x ∈ Ω) :
    (∑ μ : Fin 4, T x μ * pderiv4 μ f_H x = 0) ∧
    bilinForm4 (g x) (T x) (lorentzGrad4 g f_H x) = 0 := by
  have hγ : HasDerivAt (fun s => ΦT s x) (T x) 0 :=
    hasDerivAt_vec4_of_coords (hData.flow_generator x hx)
  have hf_diff : DifferentiableAt ℝ f_H (ΦT 0 x) := by
    rw [hData.flow_zero x hx]
    exact (hData.smooth_fH.contDiffAt (hData.vacuum.isOpen_domain.mem_nhds hx)).differentiableAt (by simp)
  have hcomp := hasDerivAt_comp_vec4_scalar hf_diff hγ
  rw [hData.flow_zero x hx] at hcomp
  have hconst : (fun s => f_H (ΦT s x)) = fun _ => f_H x := by
    ext s; exact hData.fH_stationary s x hx
  rw [hconst] at hcomp
  have hd0 : ∑ μ : Fin 4, T x μ * pderiv4 μ f_H x = 0 :=
    hcomp.unique (hasDerivAt_const (0 : ℝ) (f_H x))
  refine ⟨hd0, ?_⟩
  have hLor := hData.vacuum.lorentzian x hx
  rw [bilinForm4_symm hLor.isSymm,
      bilinForm4_lorentzGrad4_left_gnj hLor.isSymm hLor.det_neg.ne]
  convert hd0 using 1
  refine Finset.sum_congr rfl fun μ _ => mul_comm _ _

/-- **Horizon Null Normal Non-Vanishing, Nullness, and Section Orthogonality**:
At every `q ∈ unitSphere2` (including both poles), `ℓ_H(ι q) = lorentzGrad4 g f_H (ι q)` is
nonvanishing, null (`g(ℓ_H, ℓ_H) = 0`), and `g`-orthogonal to every tangent vector `dι_q(u)` of
`Σ₀ = ι '' unitSphere2` (`⟨q, u⟩ = 0`). -/
theorem horizon_null_normal_properties_on_section
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {q : Vec3} (hq : q ∈ unitSphere2) :
    lorentzGrad4 g f_H (ι q) ≠ 0 ∧
    quadForm4 (g (ι q)) (lorentzGrad4 g f_H (ι q)) = 0 ∧
    (∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 →
      bilinForm4 (g (ι q)) (lorentzGrad4 g f_H (ι q)) (fderiv ℝ ι q u) = 0) := by
  have hp_H : ι q ∈ H := hData.section_mapsTo hq
  have hp_Ω : ι q ∈ Ω := hData.horizon_subset_domain hp_H
  have hLor := hData.vacuum.lorentzian (ι q) hp_Ω
  have hdet : (g (ι q)).det ≠ 0 := hLor.det_neg.ne
  -- 1. Non-vanishing of lorentzGrad4 g f_H (ι q)
  have hne : lorentzGrad4 g f_H (ι q) ≠ 0 := by
    rcases hData.fH_regular (ι q) hp_H with ⟨ν₀, hν₀⟩
    intro h0
    have hpair := bilinForm4_lorentzGrad4_left_gnj hLor.isSymm hdet (basisVec4 ν₀) (f := f_H)
    rw [h0] at hpair
    have hzero_lhs : bilinForm4 (g (ι q)) 0 (basisVec4 ν₀) = 0 := by
      unfold bilinForm4; simp
    rw [hzero_lhs] at hpair
    have hrhs : (∑ ν : Fin 4, pderiv4 ν f_H (ι q) * basisVec4 ν₀ ν) = pderiv4 ν₀ f_H (ι q) := by
      fin_cases ν₀ <;> simp [basisVec4, EuclideanSpace.single]
    rw [hrhs] at hpair
    exact hν₀ hpair.symm
  -- 2. Nullness of lorentzGrad4 g f_H (ι q)
  have hnull : quadForm4 (g (ι q)) (lorentzGrad4 g f_H (ι q)) = 0 := by
    unfold quadForm4
    rw [bilinForm4_lorentzGrad4_left_gnj hLor.isSymm hdet (lorentzGrad4 g f_H (ι q))]
    unfold lorentzGrad4
    simp only [WithLp.equiv_symm_apply]
    have hinv_symm : ((g (ι q))⁻¹).IsSymm := by
      change ((g (ι q))⁻¹)ᵀ = (g (ι q))⁻¹
      rw [Matrix.transpose_nonsing_inv, hLor.isSymm.eq]
    have hginv_s : ∀ α ν : Fin 4, (g (ι q))⁻¹ α ν = (g (ι q))⁻¹ ν α := fun α ν => by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hinv_symm ν) α
    have hgn : ∑ ν : Fin 4, pderiv4 ν f_H (ι q) * (∑ α : Fin 4, (g (ι q))⁻¹ ν α * pderiv4 α f_H (ι q)) =
        gradNormSq4 g f_H (ι q) := by
      unfold gradNormSq4
      calc ∑ ν : Fin 4, pderiv4 ν f_H (ι q) * (∑ α : Fin 4, (g (ι q))⁻¹ ν α * pderiv4 α f_H (ι q))
          = ∑ α : Fin 4, ∑ ν : Fin 4, (g (ι q))⁻¹ ν α * pderiv4 α f_H (ι q) * pderiv4 ν f_H (ι q) := by
              simp only [Fin.sum_univ_four]; ring
        _ = ∑ α : Fin 4, ∑ ν : Fin 4, (g (ι q))⁻¹ α ν * pderiv4 α f_H (ι q) * pderiv4 ν f_H (ι q) := by
              refine Finset.sum_congr rfl fun α _ =>
                Finset.sum_congr rfl fun ν _ => by rw [hginv_s α ν]
    rw [hgn]
    exact hData.fH_null (ι q) hp_H
  -- 3. Orthogonality to dι_q(u) for all u ∈ T_q S² via great-circle curve γ(t) = cos t • q + sin t • (u / ‖u‖)
  refine ⟨hne, hnull, ?_⟩
  intro u hqu
  by_cases hu0 : u = 0
  · rw [hu0, map_zero]
    unfold bilinForm4; simp
  · have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let u_hat : Vec3 := (1 / ‖u‖) • u
    have hq_uhat : @inner ℝ Vec3 _ q u_hat = 0 := by
      dsimp [u_hat]; rw [real_inner_smul_right, hqu, mul_zero]
    have huhat_sq : @inner ℝ Vec3 _ u_hat u_hat = 1 := by
      dsimp [u_hat]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hu_norm_pos.ne']
    let c_sph : ℝ → Vec3 := fun t => Real.cos t • q + Real.sin t • u_hat
    have hc_mem : ∀ t : ℝ, c_sph t ∈ unitSphere2 := by
      intro t
      change ‖c_sph t‖ = 1
      have hqq : ∑ i : Fin 3, q i * q i = 1 := by
        have h := unitSphere2_inner_self hq; rwa [vec3_inner_eq_sum] at h
      have hqu' : ∑ i : Fin 3, q i * u_hat i = 0 := by
        have h := hq_uhat; rwa [vec3_inner_eq_sum] at h
      have huu : ∑ i : Fin 3, u_hat i * u_hat i = 1 := by
        have h := huhat_sq; rwa [vec3_inner_eq_sum] at h
      have hsq : ‖c_sph t‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, vec3_inner_eq_sum]
        dsimp [c_sph]
        simp only [Fin.sum_univ_three] at hqq hqu' huu ⊢
        calc (Real.cos t * q 0 + Real.sin t * u_hat 0) * (Real.cos t * q 0 + Real.sin t * u_hat 0) +
             (Real.cos t * q 1 + Real.sin t * u_hat 1) * (Real.cos t * q 1 + Real.sin t * u_hat 1) +
             (Real.cos t * q 2 + Real.sin t * u_hat 2) * (Real.cos t * q 2 + Real.sin t * u_hat 2)
            = Real.cos t ^ 2 * (q 0 * q 0 + q 1 * q 1 + q 2 * q 2) +
              2 * Real.cos t * Real.sin t * (q 0 * u_hat 0 + q 1 * u_hat 1 + q 2 * u_hat 2) +
              Real.sin t ^ 2 * (u_hat 0 * u_hat 0 + u_hat 1 * u_hat 1 + u_hat 2 * u_hat 2) := by ring
          _ = Real.cos t ^ 2 * 1 + 2 * Real.cos t * Real.sin t * 0 + Real.sin t ^ 2 * 1 := by
              rw [hqq, hqu', huu]
          _ = 1 := by linarith [Real.cos_sq_add_sin_sq t]
      nlinarith [norm_nonneg (c_sph t), hsq]
    have hc0 : c_sph 0 = q := by
      dsimp [c_sph]; simp
    have hc_deriv : HasDerivAt c_sph u_hat 0 := by
      apply hasDerivAt_vec3_of_coords
      intro i
      have hcos : HasDerivAt (fun z : ℝ => Real.cos z * q i) (-Real.sin 0 * q i) 0 :=
        (Real.hasDerivAt_cos 0).mul_const (q i)
      have hsin : HasDerivAt (fun z : ℝ => Real.sin z * u_hat i) (Real.cos 0 * u_hat i) 0 :=
        (Real.hasDerivAt_sin 0).mul_const (u_hat i)
      have h1 := hcos.fun_add hsin
      have hval : -Real.sin 0 * q i + Real.cos 0 * u_hat i = u_hat i := by simp
      rw [hval] at h1
      exact h1
    have hι_diff : DifferentiableAt ℝ ι q :=
      (hData.smooth_section.contDiffAt).differentiableAt (by simp)
    have hι_comp : HasDerivAt (fun t => ι (c_sph t)) (fderiv ℝ ι q u_hat) 0 := by
      have h1 : HasFDerivAt ι (fderiv ℝ ι q) (c_sph 0) := by
        rw [hc0]; exact hι_diff.hasFDerivAt
      exact h1.comp_hasDerivAt 0 hc_deriv
    have hf_diff : DifferentiableAt ℝ f_H (ι (c_sph 0)) := by
      rw [hc0]
      exact (hData.smooth_fH.contDiffAt (hData.vacuum.isOpen_domain.mem_nhds hp_Ω)).differentiableAt
        (by simp)
    have hf_comp := hasDerivAt_comp_vec4_scalar hf_diff hι_comp
    rw [hc0] at hf_comp
    have hf_zero_fn : (fun t => f_H (ι (c_sph t))) = fun _ => (0 : ℝ) := by
      ext t
      have hH_t : ι (c_sph t) ∈ H := hData.section_mapsTo (hc_mem t)
      rw [hData.horizon_def] at hH_t
      exact hH_t.2
    rw [hf_zero_fn] at hf_comp
    have hd_uhat : ∑ μ : Fin 4, (fderiv ℝ ι q u_hat) μ * pderiv4 μ f_H (ι q) = 0 :=
      hf_comp.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hu_eq : u = ‖u‖ • u_hat := by
      dsimp [u_hat]; rw [smul_smul]; field_simp [hu_norm_pos.ne']; simp
    rw [hu_eq, map_smul, bilinForm4_smul_right,
        bilinForm4_lorentzGrad4_left_gnj hLor.isSymm hdet (fderiv ℝ ι q u_hat)]
    have hsum_eq : ∑ ν : Fin 4, pderiv4 ν f_H (ι q) * (fderiv ℝ ι q u_hat) ν =
        ∑ ν : Fin 4, (fderiv ℝ ι q u_hat) ν * pderiv4 ν f_H (ι q) :=
      Finset.sum_congr rfl fun ν _ => mul_comm _ _
    rw [hsum_eq, hd_uhat, mul_zero]

/-- **Pole-Free Collinearity and Nullness of `sectionGeneratorVec4` Across `unitSphere2`**:
At every `q ∈ unitSphere2` (including both poles), the slicing-normalized horizon generator
`sectionGeneratorVec4 g T ι q = T(ι q) - sectionShiftVec4 g T ι q` is a nonzero scalar multiple
of `lorentzGrad4 g f_H (ι q)` and is strictly null (`quadForm4 (g (ι q)) (n₀(q)) = 0`). -/
theorem sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {q : Vec3} (hq : q ∈ unitSphere2) :
    (∃ c : ℝ, c ≠ 0 ∧ sectionGeneratorVec4 g T ι q = c • lorentzGrad4 g f_H (ι q)) ∧
    quadForm4 (g (ι q)) (sectionGeneratorVec4 g T ι q) = 0 := by
  have hp_H : ι q ∈ H := hData.section_mapsTo hq
  have hp_Ω : ι q ∈ Ω := hData.horizon_subset_domain hp_H
  have hLor := hData.vacuum.lorentzian (ι q) hp_Ω
  have hSymm := hLor.isSymm
  have hdet : (g (ι q)).det ≠ 0 := hLor.det_neg.ne
  have hgen := sectionGeneratorVec4_orthog_and_ne_zero hq hSymm
    (hData.section_spacelike q hq) (hData.slicing_transverse q hq)
  have hnorm := horizon_null_normal_properties_on_section hData hq
  have hT_orth := (stationary_orthog_horizon_null_normal hData hp_Ω).2
  let p := ι q
  let ℓ := lorentzGrad4 g f_H p
  let n₀ := sectionGeneratorVec4 g T ι q
  -- n₀ = T(p) - dι_q(sectionShiftParam3) is g-orthogonal to ℓ
  have hn_ℓ : bilinForm4 (g p) n₀ ℓ = 0 := by
    have hs_ℓ : bilinForm4 (g p) (sectionShiftVec4 g T ι q) ℓ = 0 := by
      rw [bilinForm4_symm hSymm]
      exact hnorm.2.2 (sectionShiftParam3 g T ι q) hgen.1
    unfold n₀ sectionGeneratorVec4
    rw [bilinForm4_sub_left, hT_orth, hs_ℓ, sub_zero]
  -- Pick an orthonormal basis (u₁, u₂) of T_q S² and Gram–Schmidt orthonormalize (dι_q u₁, dι_q u₂)
  have hq_sq := unitSphere2_sq_sum hq
  have hframe : ∃ u₁ u₂ : Vec3,
      @inner ℝ Vec3 _ q u₁ = 0 ∧ @inner ℝ Vec3 _ q u₂ = 0 ∧
      u₁ ≠ 0 ∧ @inner ℝ Vec3 _ u₁ u₂ = 0 ∧ @inner ℝ Vec3 _ u₂ u₂ = 1 := by
    by_cases h01 : (q 0) ^ 2 + (q 1) ^ 2 = 0
    · have hq0 : q 0 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
      have hq1 : q 1 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
      refine ⟨mkVec3 1 0 0, mkVec3 0 1 0, ?_, ?_, ?_, ?_, ?_⟩
      · rw [vec3_inner_eq_sum]; simp [Fin.sum_univ_three, hq0, hq1]
      · rw [vec3_inner_eq_sum]; simp [Fin.sum_univ_three, hq0, hq1]
      · intro h0; have h1 := congr_arg (fun w : Vec3 => w 0) h0; simp at h1
      · rw [vec3_inner_eq_sum]; simp [Fin.sum_univ_three]
      · rw [vec3_inner_eq_sum]; simp [Fin.sum_univ_three]
    · have h01_pos : 0 < (q 0) ^ 2 + (q 1) ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm h01)
      let r := Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr h01_pos
      have hr_sq : r ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := Real.sq_sqrt h01_pos.le
      refine ⟨mkVec3 (-q 2 * q 0 / r) (-q 2 * q 1 / r) r,
              mkVec3 (-q 1 / r) (q 0 / r) 0, ?_, ?_, ?_, ?_, ?_⟩
      · rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
        field_simp [hr_pos.ne']; linear_combination q 2 * hr_sq
      · rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
        field_simp [hr_pos.ne']; ring
      · intro h0; have h2 := congr_arg (fun w : Vec3 => w 2) h0; simp at h2; linarith
      · rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
        field_simp [hr_pos.ne']; ring
      · rw [vec3_inner_eq_sum]; simp only [Fin.sum_univ_three, mkVec3_zero, mkVec3_one, mkVec3_two]
        field_simp [hr_pos.ne']; nlinarith [hr_sq]
  rcases hframe with ⟨u₁, u₂, hqu₁, hqu₂, hu₁_ne, hu₁₂, hu₂_norm⟩
  let V₁ := fderiv ℝ ι q u₁
  have hg11_pos : 0 < quadForm4 (g p) V₁ := hData.section_spacelike q hq u₁ hqu₁ hu₁_ne
  let g11 := quadForm4 (g p) V₁
  let g12 := bilinForm4 (g p) V₁ (fderiv ℝ ι q u₂)
  let w₂ : Vec3 := u₂ - (g12 / g11) • u₁
  have hqw₂ : @inner ℝ Vec3 _ q w₂ = 0 := by
    dsimp [w₂]; rw [inner_sub_right, real_inner_smul_right, hqu₂, hqu₁]; ring
  have hw₂_ne : w₂ ≠ 0 := by
    intro h0
    have hdot : @inner ℝ Vec3 _ u₂ w₂ = 0 := by rw [h0, inner_zero_right]
    dsimp [w₂] at hdot
    rw [inner_sub_right, real_inner_smul_right, hu₂_norm,
        show @inner ℝ Vec3 _ u₂ u₁ = 0 by rw [real_inner_comm, hu₁₂]] at hdot
    linarith
  let V₂ := fderiv ℝ ι q w₂
  have hg22_pos : 0 < quadForm4 (g p) V₂ := hData.section_spacelike q hq w₂ hqw₂ hw₂_ne
  have hV₁₂_orth : bilinForm4 (g p) V₁ V₂ = 0 := by
    have hV₂_eq : V₂ = fderiv ℝ ι q u₂ - (g12 / g11) • V₁ := by
      dsimp [V₂, w₂, V₁]; rw [map_sub, map_smul]
    rw [hV₂_eq, bilinForm4_symm hSymm, bilinForm4_sub_left, bilinForm4_smul_left,
        bilinForm4_symm hSymm (fderiv ℝ ι q u₂) V₁]
    change g12 - (g12 / g11) * g11 = 0
    rw [div_mul_cancel₀ _ hg11_pos.ne', sub_self]
  -- Assemble 4 × 4 matrix A with columns [V₁, V₂, ℓ, n₀]
  let cols : Fin 4 → Vec4 := ![V₁, V₂, ℓ, n₀]
  let A : Matrix (Fin 4) (Fin 4) ℝ := fun μ j => cols j μ
  have hgram_entry : ∀ i j : Fin 4, (A.transpose * g p * A) i j = bilinForm4 (g p) (cols i) (cols j) := by
    intro i j
    change ∑ a : Fin 4, (∑ b : Fin 4, A.transpose i b * g p b a) * A a j =
      bilinForm4 (g p) (cols i) (cols j)
    simp only [Matrix.transpose_apply]
    unfold bilinForm4
    dsimp [A]
    simp only [Fin.sum_univ_four]
    ring
  -- Row 2 (corresponding to cols 2 = ℓ) of Aᵀ (g p) A is identically zero!
  have hrow2_zero : ∀ j : Fin 4, (A.transpose * g p * A) 2 j = 0 := by
    intro j
    rw [hgram_entry 2 j]
    fin_cases j
    · exact hnorm.2.2 u₁ hqu₁
    · exact hnorm.2.2 w₂ hqw₂
    · exact hnorm.2.1
    · rw [bilinForm4_symm hSymm]; exact hn_ℓ
  have hgram_det_zero : (A.transpose * g p * A).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero 2 hrow2_zero
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hgram_det_zero
  have hAdet_zero : A.det = 0 := by
    have h1 : A.det * (g p).det * A.det = 0 := hgram_det_zero
    have h2 : (g p).det * (A.det * A.det) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with hg0 | hA2
    · exact False.elim (hdet hg0)
    · exact (mul_self_eq_zero.mp hA2)
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hAdet_zero with ⟨v, hv_ne, hv_zero⟩
  have hcomb : v 0 • V₁ + v 1 • V₂ + v 2 • ℓ + v 3 • n₀ = 0 := by
    ext μ
    have hμ := congr_fun hv_zero μ
    dsimp [Matrix.mulVec, dotProduct, A, cols] at hμ
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue] at hμ
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    linarith
  -- Pair hcomb with V₁ and V₂ under g p to force v 0 = 0 and v 1 = 0
  have hv0 : v 0 = 0 := by
    have hp1 : bilinForm4 (g p) (v 0 • V₁ + v 1 • V₂ + v 2 • ℓ + v 3 • n₀) V₁ = 0 := by
      rw [hcomb]; unfold bilinForm4; simp
    rw [bilinForm4_add_left, bilinForm4_add_left, bilinForm4_add_left,
        bilinForm4_smul_left, bilinForm4_smul_left, bilinForm4_smul_left, bilinForm4_smul_left,
        show bilinForm4 (g p) V₂ V₁ = 0 by rw [bilinForm4_symm hSymm, hV₁₂_orth],
        show bilinForm4 (g p) ℓ V₁ = 0 from hnorm.2.2 u₁ hqu₁,
        show bilinForm4 (g p) n₀ V₁ = 0 from hgen.2.1 u₁ hqu₁] at hp1
    change v 0 * g11 + v 1 * 0 + v 2 * 0 + v 3 * 0 = 0 at hp1
    have hmul0 : v 0 * g11 = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_right hg11_pos.ne'
  have hv1 : v 1 = 0 := by
    have hp2 : bilinForm4 (g p) (v 0 • V₁ + v 1 • V₂ + v 2 • ℓ + v 3 • n₀) V₂ = 0 := by
      rw [hcomb]; unfold bilinForm4; simp
    rw [bilinForm4_add_left, bilinForm4_add_left, bilinForm4_add_left,
        bilinForm4_smul_left, bilinForm4_smul_left, bilinForm4_smul_left, bilinForm4_smul_left,
        hV₁₂_orth,
        show bilinForm4 (g p) ℓ V₂ = 0 from hnorm.2.2 w₂ hqw₂,
        show bilinForm4 (g p) n₀ V₂ = 0 from hgen.2.1 w₂ hqw₂] at hp2
    change v 0 * 0 + v 1 * quadForm4 (g p) V₂ + v 2 * 0 + v 3 * 0 = 0 at hp2
    have hmul0 : v 1 * quadForm4 (g p) V₂ = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_right hg22_pos.ne'
  rw [hv0, hv1, zero_smul, zero_smul, zero_add, zero_add] at hcomb
  have hv3_ne : v 3 ≠ 0 := by
    intro hv3
    rw [hv3, zero_smul, add_zero] at hcomb
    rcases smul_eq_zero.mp hcomb with hv2 | hℓ0
    · apply hv_ne
      ext j; fin_cases j <;> assumption
    · exact hnorm.1 hℓ0
  let c : ℝ := -v 2 / v 3
  have hn_eq : n₀ = c • ℓ := by
    ext μ
    have hμ := congr_arg (fun w : Vec4 => w μ) hcomb
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hμ
    dsimp [c]
    field_simp [hv3_ne]
    linarith
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hn_eq
    exact hgen.2.2 hn_eq
  refine ⟨⟨c, hc_ne, hn_eq⟩, ?_⟩
  change quadForm4 (g p) n₀ = 0
  rw [hn_eq]
  unfold quadForm4
  rw [bilinForm4_smul_left, bilinForm4_smul_right]
  change c * (c * quadForm4 (g p) ℓ) = 0
  rw [hnorm.2.1, mul_zero, mul_zero]

private lemma pderiv4_comm_of_contDiffOn_gnj {U : Set Vec4} (hOpen : IsOpen U) {f : Vec4 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : Vec4} (hx : x ∈ U) (α β : Fin 4) :
    pderiv4 α (pderiv4 β f) x = pderiv4 β (pderiv4 α f) x := by
  have h2 : ContDiffAt ℝ 2 f x :=
    (hf.contDiffAt (hOpen.mem_nhds hx)).of_le (by simp)
  have hp : ∀ μ ν : Fin 4, pderiv4 μ (pderiv4 ν f) x =
      fderiv ℝ (fderiv ℝ f) x (basisVec4 μ) (basisVec4 ν) := by
    intro μ ν
    unfold pderiv4
    have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hcomp : HasFDerivAt (fun z => fderiv ℝ f z (basisVec4 ν))
        (((ContinuousLinearMap.apply ℝ ℝ (basisVec4 ν)).comp (fderiv ℝ (fderiv ℝ f) x))) x :=
      (ContinuousLinearMap.apply ℝ ℝ (basisVec4 ν)).hasFDerivAt.comp x hd.hasFDerivAt
    rw [hcomp.fderiv]
    rfl
  rw [hp α β, hp β α]
  exact h2.isSymmSndFDerivAt (by norm_num) (basisVec4 α) (basisVec4 β)

private lemma contDiffOn_pderiv4_gnj {U : Set Vec4} (hOpen : IsOpen U) {f : Vec4 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (μ : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ f) U := by
  have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hOpen (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).contDiff.comp_contDiffOn hdf

/-- **Stationary Collinearity Propagation Along Complete Killing Orbits**:
Under `RotatingMeanDegenerateHorizonData4`, if `T(p) = c • lorentzGrad4 g f_H p` at `p ∈ Ω`, then
`T(ΦT s p) = c • lorentzGrad4 g f_H (ΦT s p)` for every `s ∈ ℝ`. -/
theorem stationary_collinear_with_lorentzGrad4_along_flow
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    {p : Vec4} (hp_Ω : p ∈ Ω) {c : ℝ}
    (hp_coll : T p = c • lorentzGrad4 g f_H p) (s : ℝ) :
    T (ΦT s p) = c • lorentzGrad4 g f_H (ΦT s p) := by
  have hOpen : IsOpen Ω := hData.vacuum.isOpen_domain
  have hT_coord : ∀ σ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T z σ) Ω := fun σ =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) σ)).clm_apply hData.smooth_T
  let ω_c : Vec4 → Fin 4 → ℝ := fun z μ =>
    (∑ τ : Fin 4, g z μ τ * T z τ) - c * pderiv4 μ f_H z
  have hω_iff : ∀ z ∈ Ω, (∀ μ : Fin 4, ω_c z μ = 0) ↔ T z = c • lorentzGrad4 g f_H z := by
    intro z hz
    have hLor := hData.vacuum.lorentzian z hz
    have hdet : (g z).det ≠ 0 := hLor.det_neg.ne
    have hinv_l : (g z)⁻¹ * g z = 1 :=
      Matrix.nonsing_inv_mul (g z) (isUnit_iff_ne_zero.mpr hdet)
    have hinv_r : g z * (g z)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (g z) (isUnit_iff_ne_zero.mpr hdet)
    constructor
    · intro h0
      ext σ
      have hsum : ∑ μ : Fin 4, (g z)⁻¹ σ μ * ω_c z μ = 0 := by
        simp_rw [h0, mul_zero]; simp
      dsimp only [ω_c] at hsum
      have hlhs : ∑ μ : Fin 4, (g z)⁻¹ σ μ * (∑ τ : Fin 4, g z μ τ * T z τ) = T z σ := by
        calc ∑ μ : Fin 4, (g z)⁻¹ σ μ * (∑ τ : Fin 4, g z μ τ * T z τ)
            = ∑ τ : Fin 4, ((g z)⁻¹ * g z) σ τ * T z τ := by
                simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
          _ = T z σ := by rw [hinv_l]; simp [Matrix.one_apply]
      have hrhs : ∑ μ : Fin 4, (g z)⁻¹ σ μ * (c * pderiv4 μ f_H z) =
          (c • lorentzGrad4 g f_H z) σ := by
        unfold lorentzGrad4
        simp only [PiLp.smul_apply, smul_eq_mul, WithLp.equiv_symm_apply, Fin.sum_univ_four]
        ring
      have hsub : (∑ μ : Fin 4, (g z)⁻¹ σ μ * (∑ τ : Fin 4, g z μ τ * T z τ)) -
          (∑ μ : Fin 4, (g z)⁻¹ σ μ * (c * pderiv4 μ f_H z)) = 0 := by
        rw [← Finset.sum_sub_distrib]
        convert hsum using 2 with μ _
        ring
      linarith [hsub, hlhs, hrhs]
    · intro hTz μ
      dsimp only [ω_c]
      simp_rw [hTz]
      unfold lorentzGrad4
      simp only [PiLp.smul_apply, smul_eq_mul, WithLp.equiv_symm_apply]
      have hmul : ∑ τ : Fin 4, g z μ τ * (c * ∑ ν : Fin 4, (g z)⁻¹ τ ν * pderiv4 ν f_H z) =
          c * ∑ ν : Fin 4, (g z * (g z)⁻¹) μ ν * pderiv4 ν f_H z := by
        simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      rw [hmul, hinv_r]
      simp [Matrix.one_apply]
  have hω_smooth : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ω_c z μ) Ω := fun μ =>
    (ContDiffOn.sum fun τ _ => (hData.vacuum.smooth μ τ).mul (hT_coord τ)).sub
      (contDiffOn_const.mul (contDiffOn_pderiv4_gnj hOpen hData.smooth_fH μ))
  -- Exact Lie-derivative cancellation (ℒ_T ω_c)_μ = 0 on Ω
  have hω_lie : ∀ z ∈ Ω, ∀ μ : Fin 4,
      (∑ σ : Fin 4, T z σ * pderiv4 σ (fun w => ω_c w μ) z) =
        - ∑ σ : Fin 4, pderiv4 μ (fun w => T w σ) z * ω_c z σ := by
    intro z hz μ
    have hgd : ∀ a b : Fin 4, DifferentiableAt ℝ (fun w => g w a b) z := fun a b =>
      ((hData.vacuum.smooth a b).contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
    have hTd : ∀ a : Fin 4, DifferentiableAt ℝ (fun w => T w a) z := fun a =>
      ((hT_coord a).contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
    have hpfd : ∀ a : Fin 4, DifferentiableAt ℝ (pderiv4 a f_H) z := fun a =>
      ((contDiffOn_pderiv4_gnj hOpen hData.smooth_fH a).contDiffAt (hOpen.mem_nhds hz)).differentiableAt
        (by simp)
    have hp_α : ∀ σ : Fin 4,
        pderiv4 σ (fun w => ∑ τ : Fin 4, g w μ τ * T w τ) z =
          ∑ τ : Fin 4, (pderiv4 σ (fun w => g w μ τ) z * T z τ +
            g z μ τ * pderiv4 σ (fun w => T w τ) z) := by
      intro σ
      have hhas : HasFDerivAt (fun w => ∑ τ : Fin 4, g w μ τ * T w τ)
          (∑ τ ∈ (univ : Finset (Fin 4)),
            (g z μ τ • fderiv ℝ (fun w => T w τ) z + T z τ • fderiv ℝ (fun w => g w μ τ) z)) z :=
        HasFDerivAt.fun_sum fun τ _ => (hgd μ τ).hasFDerivAt.mul (hTd τ).hasFDerivAt
      unfold pderiv4
      rw [hhas.fderiv]
      simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun τ _ => by ring
    have hp_Tf :
        ∑ σ : Fin 4, (pderiv4 μ (fun w => T w σ) z * pderiv4 σ f_H z +
          T z σ * pderiv4 σ (pderiv4 μ f_H) z) = 0 := by
      let tf : Vec4 → ℝ := fun w => ∑ σ : Fin 4, T w σ * pderiv4 σ f_H w
      have hev : tf =ᶠ[nhds z] fun _ => (0 : ℝ) := by
        filter_upwards [hOpen.mem_nhds hz] with w hw
        exact (stationary_orthog_horizon_null_normal hData hw).1
      have hd0 : fderiv ℝ tf z (basisVec4 μ) = 0 := by
        rw [hev.fderiv_eq]; simp
      have hhas : HasFDerivAt tf
          (∑ σ ∈ (univ : Finset (Fin 4)),
            (T z σ • fderiv ℝ (pderiv4 σ f_H) z + pderiv4 σ f_H z • fderiv ℝ (fun w => T w σ) z)) z :=
        HasFDerivAt.fun_sum fun σ _ => (hTd σ).hasFDerivAt.mul (hpfd σ).hasFDerivAt
      rw [hhas.fderiv] at hd0
      simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at hd0
      have hsum0 : ∑ σ : Fin 4,
          (T z σ * pderiv4 μ (pderiv4 σ f_H) z +
           pderiv4 σ f_H z * pderiv4 μ (fun w => T w σ) z) = 0 := hd0
      have hcomm : ∀ σ : Fin 4, pderiv4 μ (pderiv4 σ f_H) z = pderiv4 σ (pderiv4 μ f_H) z :=
        fun σ => pderiv4_comm_of_contDiffOn_gnj hOpen hData.smooth_fH hz μ σ
      simp_rw [hcomm] at hsum0
      have hre : ∑ σ : Fin 4, (pderiv4 μ (fun w => T w σ) z * pderiv4 σ f_H z +
          T z σ * pderiv4 σ (pderiv4 μ f_H) z) =
        ∑ σ : Fin 4, (T z σ * pderiv4 σ (pderiv4 μ f_H) z +
          pderiv4 σ f_H z * pderiv4 μ (fun w => T w σ) z) :=
        Finset.sum_congr rfl fun σ _ => by ring
      linarith [hsum0, hre]
    have hp_ω : ∀ σ : Fin 4,
        pderiv4 σ (fun w => ω_c w μ) z =
          (∑ τ : Fin 4, (pderiv4 σ (fun w => g w μ τ) z * T z τ +
            g z μ τ * pderiv4 σ (fun w => T w τ) z)) -
          c * pderiv4 σ (pderiv4 μ f_H) z := by
      intro σ
      let α_fn : Vec4 → ℝ := fun w => ∑ τ : Fin 4, g w μ τ * T w τ
      let β_fn : Vec4 → ℝ := fun w => c * pderiv4 μ f_H w
      have hαd : DifferentiableAt ℝ α_fn z :=
        DifferentiableAt.fun_sum fun τ _ => (hgd μ τ).fun_mul (hTd τ)
      have hβ_has : HasFDerivAt β_fn (c • fderiv ℝ (pderiv4 μ f_H) z) z :=
        (hpfd μ).hasFDerivAt.const_mul c
      have hsub_has : HasFDerivAt (fun w => α_fn w - β_fn w)
          (fderiv ℝ α_fn z - c • fderiv ℝ (pderiv4 μ f_H) z) z :=
        hαd.hasFDerivAt.sub hβ_has
      change fderiv ℝ (fun w => α_fn w - β_fn w) z (basisVec4 σ) = _
      rw [hsub_has.fderiv]
      simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
      change pderiv4 σ α_fn z - c * pderiv4 σ (pderiv4 μ f_H) z = _
      rw [hp_α σ]
    have hkill_sum :
        ∑ τ : Fin 4, lieDerivMetric4 T g z μ τ * T z τ = 0 := by
      refine Finset.sum_eq_zero fun τ _ => by rw [hData.killing_T z hz μ τ, zero_mul]
    unfold lieDerivMetric4 at hkill_sum
    simp_rw [hp_ω]
    have halg :
        (∑ σ : Fin 4, T z σ *
          ((∑ τ : Fin 4, (pderiv4 σ (fun w => g w μ τ) z * T z τ +
            g z μ τ * pderiv4 σ (fun w => T w τ) z)) -
           c * pderiv4 σ (pderiv4 μ f_H) z)) +
        (∑ σ : Fin 4, pderiv4 μ (fun w => T w σ) z * ω_c z σ) =
        (∑ τ : Fin 4,
          ((∑ σ : Fin 4, T z σ * pderiv4 σ (fun w => g w μ τ) z) +
           (∑ σ : Fin 4, g z σ τ * pderiv4 μ (fun w => T w σ) z) +
           (∑ σ : Fin 4, g z μ σ * pderiv4 τ (fun w => T w σ) z)) * T z τ) -
        c * (∑ σ : Fin 4, (pderiv4 μ (fun w => T w σ) z * pderiv4 σ f_H z +
          T z σ * pderiv4 σ (pderiv4 μ f_H) z)) := by
      dsimp only [ω_c]
      simp only [Fin.sum_univ_four]; ring
    rw [hkill_sum, hp_Tf, mul_zero, sub_zero] at halg
    linarith [halg]
  -- Differentiate V_μ(r) = ω_c (ΦT r p) μ and E(r) = ∑_μ V_μ(r)² along ℝ
  let γ : ℝ → Vec4 := fun r => ΦT r p
  have hγ_mem : ∀ r : ℝ, γ r ∈ Ω := fun r => hData.flow_mapsTo r hp_Ω
  have hγ_deriv : ∀ r : ℝ, HasDerivAt γ (T (γ r)) r := by
    intro r
    apply hasDerivAt_vec4_of_coords
    intro σ
    have h0 : HasDerivAt (fun h : ℝ => ΦT h (γ r) σ) (T (γ r) σ) 0 :=
      hData.flow_generator (γ r) (hγ_mem r) σ
    let sh : ℝ → ℝ := fun t => t - r
    have hsub : HasDerivAt sh 1 r := by
      simpa [sh] using (hasDerivAt_id r).sub_const r
    have h0' : HasDerivAt (fun h : ℝ => ΦT h (γ r) σ) (T (γ r) σ) (sh r) := by
      dsimp [sh]; rw [sub_self]; exact h0
    have hcomp : HasDerivAt (fun t : ℝ => ΦT (sh t) (γ r) σ) (T (γ r) σ * 1) r :=
      h0'.comp r hsub
    rw [mul_one] at hcomp
    have hfn_eq : (fun t : ℝ => ΦT (sh t) (γ r) σ) = fun t : ℝ => γ t σ := by
      ext t
      dsimp [γ, sh]
      rw [← hData.flow_add (t - r) r p hp_Ω, sub_add_cancel]
    rwa [hfn_eq] at hcomp
  let V : Fin 4 → ℝ → ℝ := fun μ r => ω_c (γ r) μ
  have hV_deriv : ∀ (μ : Fin 4) (r : ℝ),
      HasDerivAt (V μ) (- ∑ σ : Fin 4, pderiv4 μ (fun w => T w σ) (γ r) * V σ r) r := by
    intro μ r
    have hω_d : DifferentiableAt ℝ (fun z => ω_c z μ) (γ r) :=
      ((hω_smooth μ).contDiffAt (hOpen.mem_nhds (hγ_mem r))).differentiableAt (by simp)
    have hc := hasDerivAt_comp_vec4_scalar hω_d (hγ_deriv r)
    have hval : (∑ σ : Fin 4, (T (γ r)) σ * pderiv4 σ (fun z => ω_c z μ) (γ r)) =
        - ∑ σ : Fin 4, pderiv4 μ (fun w => T w σ) (γ r) * V σ r :=
      hω_lie (γ r) (hγ_mem r) μ
    rwa [hval] at hc
  let E : ℝ → ℝ := fun r => ∑ μ : Fin 4, (V μ r) ^ 2
  have hE0 : E 0 = 0 := by
    have h0_mem : γ 0 = p := hData.flow_zero p hp_Ω
    have hω0 := (hω_iff p hp_Ω).mpr hp_coll
    dsimp [E, V]
    rw [h0_mem]
    simp_rw [hω0, sq]; simp
  have hE_nonneg : ∀ r : ℝ, 0 ≤ E r := fun r =>
    Finset.sum_nonneg fun μ _ => sq_nonneg (V μ r)
  have hE_deriv : ∀ r : ℝ,
      HasDerivAt E
        (∑ μ : Fin 4, 2 * V μ r * (- ∑ σ : Fin 4, pderiv4 μ (fun w => T w σ) (γ r) * V σ r)) r := by
    intro r
    have hsq : ∀ μ : Fin 4,
        HasDerivAt (fun t => (V μ t) ^ 2)
          (2 * V μ r * (- ∑ σ : Fin 4, pderiv4 μ (fun w => T w σ) (γ r) * V σ r)) r := by
      intro μ
      have hm := (hV_deriv μ r).pow 2
      convert hm using 1
      ring
    exact HasDerivAt.fun_sum fun μ _ => hsq μ
  -- Continuity of r ↦ pderiv4 μ (T^σ) (γ r) gives a uniform bound K on [min 0 s, max 0 s]
  have hγ_cont : Continuous γ :=
    continuous_iff_continuousAt.mpr fun r => (hγ_deriv r).continuousAt
  let a_lo : ℝ := min 0 s
  let b_hi : ℝ := max 0 s
  let rateFn : ℝ → ℝ := fun r =>
    1 + 2 * ∑ μ : Fin 4, ∑ σ : Fin 4, |pderiv4 μ (fun w => T w σ) (γ r)|
  have hrate_cont : Continuous rateFn := by
    refine continuous_const.add (continuous_const.mul (continuous_finsetSum univ fun μ _ =>
      continuous_finsetSum univ fun σ _ => Continuous.abs ?_))
    have hp_cd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ (fun w => T w σ)) Ω :=
      contDiffOn_pderiv4_gnj hOpen (hT_coord σ) μ
    exact hp_cd.continuousOn.comp_continuous hγ_cont hγ_mem
  obtain ⟨r_max, _, hK_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (min_le_max (a := (0 : ℝ)) (b := s)))
      hrate_cont.continuousOn
  let K : ℝ := rateFn r_max
  have hE'_bound : ∀ r ∈ Icc a_lo b_hi,
      |∑ μ : Fin 4, 2 * V μ r * (- ∑ σ : Fin 4, pderiv4 μ (fun w => T w σ) (γ r) * V σ r)| ≤
        K * E r := by
    intro r hr
    have hr_le_K : rateFn r ≤ K := hK_max hr
    have hV_sq_le : ∀ α β : Fin 4, |V α r| * |V β r| ≤ E r := by
      intro α β
      by_cases hαβ : α = β
      · subst hαβ
        calc |V α r| * |V α r|
            = |V α r| ^ 2 := (sq _).symm
          _ = (V α r) ^ 2 := sq_abs _
          _ ≤ E r := Finset.single_le_sum (fun i _ => sq_nonneg (V i r)) (mem_univ α)
      · have hpair : (V α r) ^ 2 + (V β r) ^ 2 ≤ E r := by
          have hsub : ({α, β} : Finset (Fin 4)) ⊆ univ := subset_univ _
          have hsum2 : ∑ i ∈ ({α, β} : Finset (Fin 4)), (V i r) ^ 2 = (V α r) ^ 2 + (V β r) ^ 2 :=
            Finset.sum_pair hαβ
          rw [← hsum2]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => sq_nonneg (V i r)
        have hamgm : 2 * (|V α r| * |V β r|) ≤ (V α r) ^ 2 + (V β r) ^ 2 := by
          nlinarith [sq_nonneg (|V α r| - |V β r|), sq_abs (V α r), sq_abs (V β r)]
        nlinarith [hE_nonneg r]
    calc |∑ μ : Fin 4, 2 * V μ r * (- ∑ σ : Fin 4, pderiv4 μ (fun w => T w σ) (γ r) * V σ r)|
        ≤ ∑ μ : Fin 4, |2 * V μ r * (- ∑ σ : Fin 4, pderiv4 μ (fun w => T w σ) (γ r) * V σ r)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ μ : Fin 4, 2 * |V μ r| * |∑ σ : Fin 4, pderiv4 μ (fun w => T w σ) (γ r) * V σ r| := by
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ ∑ μ : Fin 4, 2 * |V μ r| * (∑ σ : Fin 4, |pderiv4 μ (fun w => T w σ) (γ r)| * |V σ r|) := by
            refine Finset.sum_le_sum fun μ _ => mul_le_mul_of_nonneg_left
              ((Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun σ _ => abs_mul _ _)) (by positivity)
      _ = 2 * ∑ μ : Fin 4, ∑ σ : Fin 4,
            |pderiv4 μ (fun w => T w σ) (γ r)| * (|V μ r| * |V σ r|) := by
            simp only [Fin.sum_univ_four]; ring
      _ ≤ 2 * ∑ μ : Fin 4, ∑ σ : Fin 4, |pderiv4 μ (fun w => T w σ) (γ r)| * E r := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ =>
              Finset.sum_le_sum fun σ _ =>
                mul_le_mul_of_nonneg_left (hV_sq_le μ σ) (abs_nonneg _)) (by norm_num)
      _ = (2 * ∑ μ : Fin 4, ∑ σ : Fin 4, |pderiv4 μ (fun w => T w σ) (γ r)|) * E r := by
            simp only [Fin.sum_univ_four]; ring
      _ ≤ rateFn r * E r := by
            dsimp [rateFn]; nlinarith [hE_nonneg r]
      _ ≤ K * E r := mul_le_mul_of_nonneg_right hr_le_K (hE_nonneg r)
  have hEs_zero : E s = 0 := by
    by_cases hs : 0 ≤ s
    · let G : ℝ → ℝ := fun r => Real.exp (-K * r) * E r
      have hG_deriv : ∀ r : ℝ,
          HasDerivAt G
            (Real.exp (-K * r) *
              ((∑ μ : Fin 4, 2 * V μ r * (- ∑ σ : Fin 4, pderiv4 μ (fun w => T w σ) (γ r) * V σ r)) -
               K * E r)) r := by
        intro r
        have hexp : HasDerivAt (fun t => Real.exp (-K * t)) (Real.exp (-K * r) * (-K)) r := by
          simpa using ((hasDerivAt_id r).const_mul (-K)).exp
        convert hexp.fun_mul (hE_deriv r) using 1
        ring
      have hG_anti : AntitoneOn G (Icc 0 s) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
        · exact fun r _ => (hG_deriv r).continuousAt.continuousWithinAt
        · exact fun r _ => (hG_deriv r).differentiableAt.differentiableWithinAt
        · intro r hr
          rw [(hG_deriv r).deriv]
          have hr_ab : r ∈ Icc a_lo b_hi := by
            dsimp [a_lo, b_hi]; rw [min_eq_left hs, max_eq_right hs]
            exact interior_subset hr
          have hb := (abs_le.mp (hE'_bound r hr_ab)).2
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
      have hGs_le : G s ≤ G 0 := hG_anti ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
      dsimp [G] at hGs_le
      rw [hE0, mul_zero] at hGs_le
      have hGs_ge : 0 ≤ Real.exp (-K * s) * E s :=
        mul_nonneg (Real.exp_pos _).le (hE_nonneg s)
      have hGs_eq : Real.exp (-K * s) * E s = 0 := le_antisymm hGs_le hGs_ge
      exact (mul_eq_zero.mp hGs_eq).resolve_left (Real.exp_pos _).ne'
    · have hs_neg : s < 0 := lt_of_not_ge hs
      let H_fn : ℝ → ℝ := fun r => Real.exp (K * r) * E r
      have hH_deriv : ∀ r : ℝ,
          HasDerivAt H_fn
            (Real.exp (K * r) *
              ((∑ μ : Fin 4, 2 * V μ r * (- ∑ σ : Fin 4, pderiv4 μ (fun w => T w σ) (γ r) * V σ r)) +
               K * E r)) r := by
        intro r
        have hexp : HasDerivAt (fun t => Real.exp (K * t)) (Real.exp (K * r) * K) r := by
          simpa using ((hasDerivAt_id r).const_mul K).exp
        convert hexp.fun_mul (hE_deriv r) using 1
        ring
      have hH_mono : MonotoneOn H_fn (Icc s 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc s 0)
        · exact fun r _ => (hH_deriv r).continuousAt.continuousWithinAt
        · exact fun r _ => (hH_deriv r).differentiableAt.differentiableWithinAt
        · intro r hr
          rw [(hH_deriv r).deriv]
          have hr_ab : r ∈ Icc a_lo b_hi := by
            dsimp [a_lo, b_hi]; rw [min_eq_right hs_neg.le, max_eq_left hs_neg.le]
            exact interior_subset hr
          have hb := (abs_le.mp (hE'_bound r hr_ab)).1
          exact mul_nonneg (Real.exp_pos _).le (by linarith)
      have hHs_le : H_fn s ≤ H_fn 0 := hH_mono ⟨le_rfl, hs_neg.le⟩ ⟨hs_neg.le, le_rfl⟩ hs_neg.le
      dsimp [H_fn] at hHs_le
      rw [hE0, mul_zero] at hHs_le
      have hHs_ge : 0 ≤ Real.exp (K * s) * E s :=
        mul_nonneg (Real.exp_pos _).le (hE_nonneg s)
      have hHs_eq : Real.exp (K * s) * E s = 0 := le_antisymm hHs_le hHs_ge
      exact (mul_eq_zero.mp hHs_eq).resolve_left (Real.exp_pos _).ne'
  apply (hω_iff (ΦT s p) (hγ_mem s)).mp
  intro μ
  have hsq_le : (V μ s) ^ 2 ≤ E s :=
    Finset.single_le_sum (fun i _ => sq_nonneg (V i s)) (mem_univ μ)
  rw [hEs_zero] at hsq_le
  exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))

/-- **Non-Vanishing Intrinsic Horizon Shift Theorem**:
Under `RotatingMeanDegenerateHorizonData4`, the rotation hypothesis
`∃ x ∈ H, ¬ ∃ c : ℝ, T x = c • lorentzGrad4 g f_H x` forces the intrinsic `S²` horizon shift
vector field `sectionShiftVec4 g T ι` (and parameter `sectionShiftParam3 g T ι`) to be non-zero at
some point `q₀ ∈ unitSphere2`. -/
theorem exists_nonzero_sectionShiftVec4_of_rotating
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι) :
    ∃ q₀ ∈ unitSphere2,
      sectionShiftVec4 g T ι q₀ ≠ 0 ∧ sectionShiftParam3 g T ι q₀ ≠ 0 := by
  by_contra h_none
  have hshift_zero : ∀ q ∈ unitSphere2, sectionShiftVec4 g T ι q = 0 := by
    intro q hq
    by_contra hne
    have hparam_ne : sectionShiftParam3 g T ι q ≠ 0 := by
      intro hp0
      apply hne
      unfold sectionShiftVec4
      rw [hp0, map_zero]
    exact h_none ⟨q, hq, hne, hparam_ne⟩
  rcases hData.rotating with ⟨x, hx_H, hx_not_coll⟩
  have hx_slice : x ∈ {p : Vec4 | ∃ s : ℝ, ∃ q ∈ unitSphere2, ΦT s (ι q) = p} := by
    rwa [← hData.horizon_slicing]
  rcases hx_slice with ⟨s, q, hq, hΦ_eq⟩
  rcases (sectionGeneratorVec4_collinear_with_lorentzGrad4_and_null hData hq).1 with
    ⟨c, _, hgen_eq⟩
  have hTp_eq : T (ι q) = c • lorentzGrad4 g f_H (ι q) := by
    unfold sectionGeneratorVec4 at hgen_eq
    rw [hshift_zero q hq, sub_zero] at hgen_eq
    exact hgen_eq
  have hp_Ω : ι q ∈ Ω := hData.horizon_subset_domain (hData.section_mapsTo hq)
  have hx_coll := stationary_collinear_with_lorentzGrad4_along_flow hData hp_Ω hTp_eq s
  rw [hΦ_eq] at hx_coll
  exact hx_not_coll ⟨c, hx_coll⟩

end TruthMines.Results.RotatingDegenerateHawkingRigidity
