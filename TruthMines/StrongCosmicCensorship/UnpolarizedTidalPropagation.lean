module

public import TruthMines.StrongCosmicCensorship.ShiftedCurvatureLp
public import TruthMines.Core.Geometry.Lorentzian.CurvatureTensor
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Projection

/-!
# Coordinate-Free 4D Unpolarized Null Tidal Shear Propagation, Exponential Redshift `(p, p')`-Hölder Transfer, and Spin-`2` Spherical Harmonic A.E. Localization

Analytic and geometric curvature-to-shear engine for four-dimensional unpolarized Cauchy-horizon
`C⁰ ∩ W^{1,s}_{loc}` (`1 < s ≤ ∞`, including `s = 2`) inextendibility without `L²` reference
connection bounds:

1. **Coordinate-Free 4D Unpolarized Null Tidal Shear Propagation (`unpolarized_tidal_shear_propagation4`)**:
   On any smooth four-dimensional Lorentzian manifold `(M, g)` with compatible torsion-free
   connection `D`, open region `U ⊆ M`, affine null geodesic generator `e₄` (`g(e₄, e₄) = 0`,
   `∇_{e₄} e₄ = 0` on `U`, `e₄(p) ≠ 0`), and smooth orthonormal screen frame `(E₁, E₂)` orthogonal
   to `e₄` with `g(e₄, [E₁, E₂])(p) = 0` (equivalently `χ₁₂(p) = χ₂₁(p)`), the complex trace-free
   null shear `Ψ_χ = (1/2)(χ₁₁ - χ₂₂) + i χ₁₂` and complex trace-free tidal curvature
   `Ψ_α^{tf} = (1/2)(α₁₁ - α₂₂) + i · (1/2)(α₁₂ + α₂₁)` (`α_{AB} = g(R(e₄, E_A) e₄, E_B)`) satisfy
   `e₄(Ψ_χ)(p) + (tr χ(p) + 2 i ω_spin(p)) Ψ_χ(p) = Ψ_α^{tf}(p)`.
2. **Exponential Redshift `(p, p')`-Hölder Curvature-to-Shear `L^p_V` Blow-Up Transfer
   (`redshift_curvature_to_shear_Lp_blowup`)**:
   Upgrades Lemma 8.8 of Luk–Sbierski (`arXiv:2604.04877`, restricted there to `L¹` integrated
   curvature for locally Lipschitz holonomy) to every finite exponent `1 < p < ∞`: if
   `ψ_chi'(u̲) + (τ(u̲) + 2 i ω(u̲)) ψ_chi(u̲) = e^{2 κ u̲} f_LS(u̲)` (`κ > 0`) with `τ ∈ L¹ ∩ L^∞`,
   `ω ∈ L^∞`, `f_LS, f_LS' ∈ L^∞([u̲₀, ∞))`, and `∫_{u̲₀}^∞ u̲^q ‖f_LS(u̲)‖² du̲ = ∞` (`q ≥ 0`), then
   `∫_{u̲₀}^∞ ‖ψ_chi(u̲)‖^p e^{-2 κ u̲} du̲ = ∞` for every `1 < p < ∞`.
3. **Pointwise A.E. Finite-Mode Localization and Spin-Weight-`2` `ℓ = 2` Spherical Harmonics
   (`ae_modeSum_weighted_L2_blowup`, `spin2SphericalHarmonicL2_nodal_measure_zero`)**:
   Upgrades Luk–Sbierski's open-set integrated mode argument (`arXiv:2604.04877`, §8.1) to
   pointwise almost-everywhere generator blow-up, and verifies directly that every nonzero complex
   linear combination of the five `ℓ = 2` spin-weight-`2` spherical harmonics `{Y^{[2]}_{m,2}}_{|m|≤2}`
   on `(0, π) × (0, 2π)` has two-dimensional Lebesgue measure zero nodal set.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle FiberBundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators

namespace TruthMines.StrongCosmicCensorship

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldCurvature

local notation "I₄" => 𝓘(ℝ, Vec4)

/-! ## Section 1: Coordinate-Free 4D Unpolarized Null Tidal Shear Propagation -/

section NullTidalPropagation

/-- Directional derivative of a real-valued scalar field `f : M → ℝ` along `v ∈ T_p M`. -/
def scalarRate4 {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M]
    (f : M → ℝ) (p : M) (v : TangentSpace I₄ p) : ℝ :=
  mfderiv I₄ 𝓘(ℝ, ℝ) f p v

/-- Two-element screen frame selector `0 ↦ E₁`, `1 ↦ E₂`. -/
def screenField4 {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M]
    (E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) :
    Fin 2 → PseudoRiemannianMetric.TangentField I₄ M
  | 0 => E₁
  | 1 => E₂

@[simp] lemma screenField4_zero {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M]
    (E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) :
    screenField4 E₁ E₂ 0 = E₁ := rfl

@[simp] lemma screenField4_one {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M]
    (E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) :
    screenField4 E₁ E₂ 1 = E₂ := rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]

/-- Smoothness on `U ⊆ M` of a tangent vector field `X` on a 4-manifold `M`. -/
abbrev SmoothTangentFieldOn4
    (U : Set M) (X : PseudoRiemannianMetric.TangentField I₄ M) : Prop :=
  ContMDiffOn (𝓘(ℝ, Vec4)) (𝓘(ℝ, Vec4)).tangent ∞
    (fun q => TotalSpace.mk' Vec4 (E := TangentSpace (𝓘(ℝ, Vec4))) q (X q)) U

/-- Differentiability at `p ∈ M` of a tangent vector field `X` on a 4-manifold `M`. -/
abbrev MDiffTangentFieldAt4
    (X : PseudoRiemannianMetric.TangentField I₄ M) (p : M) : Prop :=
  MDifferentiableAt (𝓘(ℝ, Vec4)) (𝓘(ℝ, Vec4)).tangent
    (fun q => TotalSpace.mk' Vec4 (E := TangentSpace (𝓘(ℝ, Vec4))) q (X q)) p

/-- Null second fundamental form `χ_{AB}(p) = g(∇_{E_A} e₄, E_B)(p)` on the `2`-screen `(E₁, E₂)`. -/
def chiScreen4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) (A B : Fin 2) (p : M) : ℝ :=
  g.form p (along D (screenField4 E₁ E₂ A) e₄ p) (screenField4 E₁ E₂ B p)

/-- Null expansion `tr χ = χ₁₁ + χ₂₂`. -/
def trChi4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) (p : M) : ℝ :=
  chiScreen4 g D e₄ E₁ E₂ 0 0 p + chiScreen4 g D e₄ E₁ E₂ 1 1 p

/-- Diagonal component `χ̂₁₁ = (1/2)(χ₁₁ - χ₂₂)` of the symmetric trace-free null shear. -/
def chiHat11_4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) (p : M) : ℝ :=
  (1 / 2 : ℝ) * (chiScreen4 g D e₄ E₁ E₂ 0 0 p - chiScreen4 g D e₄ E₁ E₂ 1 1 p)

/-- Off-diagonal symmetric component `χ̂₁₂ = (1/2)(χ₁₂ + χ₂₁)` of the trace-free null shear. -/
def chiHat12_4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) (p : M) : ℝ :=
  (1 / 2 : ℝ) * (chiScreen4 g D e₄ E₁ E₂ 0 1 p + chiScreen4 g D e₄ E₁ E₂ 1 0 p)

/-- Screen spin connection coefficient `ω_spin(p) = g(∇_{e₄} E₁, E₂)(p)` along `e₄`. -/
def omegaSpin4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) (p : M) : ℝ :=
  g.form p (along D e₄ E₁ p) (E₂ p)

/-- Complex trace-free null shear scalar `Ψ_χ(p) = χ̂₁₁(p) + i χ̂₁₂(p)`. -/
def psiChi4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) (p : M) : ℂ :=
  ⟨chiHat11_4 g D e₄ E₁ E₂ p, chiHat12_4 g D e₄ E₁ E₂ p⟩

/-- Null tidal curvature matrix `α_{AB}(p) = g(R(e₄, E_A) e₄, E_B)(p)` built from the intrinsic
fibrewise `curvatureTensor` in `TruthMines.Core.Geometry.Lorentzian.CurvatureTensor`. -/
def alphaTidal4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (ht : D.torsion = 0)
    (e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) (A B : Fin 2) (p : M) : ℝ :=
  g.form p (curvatureTensor D hs ht p (e₄ p) (screenField4 E₁ E₂ A p) (e₄ p))
    (screenField4 E₁ E₂ B p)

/-- Complex trace-free tidal curvature scalar
`Ψ_α^{tf}(p) = (1/2)(α₁₁ - α₂₂) + i · (1/2)(α₁₂ + α₂₁)`. In 4D Einstein vacuum (`Ric(e₄, e₄) = 0`),
`α` is already symmetric and trace-free so `Ψ_α^{tf} = α₁₁ + i α₁₂`. -/
def psiAlphaTf4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (ht : D.torsion = 0)
    (e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) (p : M) : ℂ :=
  ⟨(1 / 2 : ℝ) * (alphaTidal4 g D hs ht e₄ E₁ E₂ 0 0 p - alphaTidal4 g D hs ht e₄ E₁ E₂ 1 1 p),
   (1 / 2 : ℝ) * (alphaTidal4 g D hs ht e₄ E₁ E₂ 0 1 p + alphaTidal4 g D hs ht e₄ E₁ E₂ 1 0 p)⟩

/-- In a 4-dimensional Lorentzian tangent space `T_p M`, if `k ≠ 0` is null (`g(k, k) = 0`) and
`(e₁, e₂)` is an orthonormal screen pair orthogonal to `k`, then every vector `v ∈ k^⊥` decomposes
as `v = c₀ • k + g(v, e₁) • e₁ + g(v, e₂) • e₂`. -/
lemma nullPerp_decomp4 (g : LorentzianMetric I₄ M) (p : M)
    {k e₁ e₂ v : TangentSpace I₄ p}
    (hk_ne : k ≠ 0)
    (hk_null : g.form p k k = 0)
    (hke₁ : g.form p k e₁ = 0) (hke₂ : g.form p k e₂ = 0)
    (he₁ : g.form p e₁ e₁ = 1) (he₂ : g.form p e₂ e₂ = 1)
    (he₁₂ : g.form p e₁ e₂ = 0)
    (hv : g.form p k v = 0) :
    ∃ c₀ : ℝ, v = c₀ • k + g.form p v e₁ • e₁ + g.form p v e₂ • e₂ := by
  let T := TangentSpace I₄ p
  have hfin_T : Module.finrank ℝ T = 4 := by
    change Module.finrank ℝ Vec4 = 4
    simp [Vec4]
  let φ : T →ₗ[ℝ] ℝ := (g.form p k).toLinearMap
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hzero : g.form p k = 0 := by
      ext w; exact LinearMap.congr_fun h0 w
    have hk0 : g.form p 0 = 0 := map_zero (g.form p)
    exact hk_ne (g.nondegenerate p (hzero.trans hk0.symm))
  have hrange_top : LinearMap.range φ = ⊤ := by
    have hex : ∃ w : T, φ w ≠ 0 := by
      by_contra! hall
      exact hφ_ne (LinearMap.ext hall)
    rcases hex with ⟨w, hw⟩
    rw [eq_top_iff]
    intro r _
    refine ⟨(r / φ w) • w, ?_⟩
    simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
  have hker_dim : Module.finrank ℝ (LinearMap.ker φ) = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange_top, finrank_top, Module.finrank_self, hfin_T] at hrn
    omega
  let F : Fin 3 → T := ![k, e₁, e₂]
  have hlin : LinearIndependent ℝ F := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • k + c 1 • e₁ + c 2 • e₂ = 0 := by
      simpa [Fin.sum_univ_three, F, add_assoc] using hc
    have he21 : g.form p e₂ e₁ = 0 := (g.symmetric p e₂ e₁).trans he₁₂
    have he1k : g.form p e₁ k = 0 := (g.symmetric p e₁ k).trans hke₁
    have he2k : g.form p e₂ k = 0 := (g.symmetric p e₂ k).trans hke₂
    have hc1 : c 1 = 0 := by
      have h1 := congrArg (fun z => g.form p e₁ z) hsum
      simp only [map_add, map_smul, map_zero, smul_eq_mul, he1k, he₁, he₁₂] at h1
      linarith
    have hc2 : c 2 = 0 := by
      have h2 := congrArg (fun z => g.form p e₂ z) hsum
      simp only [map_add, map_smul, map_zero, smul_eq_mul, he2k, he21, he₂] at h2
      linarith
    have hc0 : c 0 = 0 := by
      simp only [hc1, hc2, zero_smul, add_zero] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right hk_ne
    intro i; fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  let S : Submodule ℝ T := Submodule.span ℝ (Set.range F)
  have hS_le : S ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hk_null
    · exact hke₁
    · exact hke₂
  have hS_dim : Module.finrank ℝ S = 3 := by
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
  have hS_eq : S = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hS_le (hS_dim.trans hker_dim.symm)
  have hv_mem : v ∈ S := by
    rw [hS_eq]; exact hv
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
  rcases hv_mem with ⟨c, hcv⟩
  have hv_decomp : v = c 0 • k + c 1 • e₁ + c 2 • e₂ := by
    simpa [Fin.sum_univ_three, F, add_assoc] using hcv.symm
  have he21 : g.form p e₂ e₁ = 0 := (g.symmetric p e₂ e₁).trans he₁₂
  have hc1_eq : c 1 = g.form p v e₁ := by
    have h1 : g.form p e₁ v = g.form p e₁ (c 0 • k + c 1 • e₁ + c 2 • e₂) :=
      congrArg (g.form p e₁) hv_decomp
    have he1k : g.form p e₁ k = 0 := (g.symmetric p e₁ k).trans hke₁
    simp only [map_add, map_smul, smul_eq_mul, he1k, he₁, he₁₂] at h1
    linarith [g.symmetric p v e₁]
  have hc2_eq : c 2 = g.form p v e₂ := by
    have h2 : g.form p e₂ v = g.form p e₂ (c 0 • k + c 1 • e₁ + c 2 • e₂) :=
      congrArg (g.form p e₂) hv_decomp
    have he2k : g.form p e₂ k = 0 := (g.symmetric p e₂ k).trans hke₂
    simp only [map_add, map_smul, smul_eq_mul, he2k, he21, he₂] at h2
    linarith [g.symmetric p v e₂]
  exact ⟨c 0, by rw [← hc1_eq, ← hc2_eq]; exact hv_decomp⟩

/-- On `k^⊥`, the Lorentzian pairing of any two vectors reduces to their `2`-screen Euclidean inner
product `g(v, e₁) g(w, e₁) + g(v, e₂) g(w, e₂)`. -/
lemma nullPerp_form_eq4 (g : LorentzianMetric I₄ M) (p : M)
    {k e₁ e₂ v w : TangentSpace I₄ p}
    (hk_ne : k ≠ 0) (hk_null : g.form p k k = 0)
    (hke₁ : g.form p k e₁ = 0) (hke₂ : g.form p k e₂ = 0)
    (he₁ : g.form p e₁ e₁ = 1) (he₂ : g.form p e₂ e₂ = 1)
    (he₁₂ : g.form p e₁ e₂ = 0)
    (hv : g.form p k v = 0) (hw : g.form p k w = 0) :
    g.form p v w = g.form p v e₁ * g.form p w e₁ + g.form p v e₂ * g.form p w e₂ := by
  obtain ⟨c₀, hv_eq⟩ := nullPerp_decomp4 g p hk_ne hk_null hke₁ hke₂ he₁ he₂ he₁₂ hv
  obtain ⟨d₀, hw_eq⟩ := nullPerp_decomp4 g p hk_ne hk_null hke₁ hke₂ he₁ he₂ he₁₂ hw
  let a₁ := g.form p v e₁
  let a₂ := g.form p v e₂
  let b₁ := g.form p w e₁
  let b₂ := g.form p w e₂
  change g.form p v w = a₁ * b₁ + a₂ * b₂
  have he1k : g.form p e₁ k = 0 := (g.symmetric p e₁ k).trans hke₁
  have he2k : g.form p e₂ k = 0 := (g.symmetric p e₂ k).trans hke₂
  have he21 : g.form p e₂ e₁ = 0 := (g.symmetric p e₂ e₁).trans he₁₂
  conv_lhs => rw [hv_eq, hw_eq]
  simp only [a₁, a₂, b₁, b₂, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    hk_null, hke₁, hke₂, he1k, he2k, he₁, he₂, he₁₂, he21]
  ring

omit [IsManifold I₄ ∞ M] in
private lemma mfderiv_eventually_const_zero (f : M → ℝ) (c : ℝ) {p : M}
    (hev : f =ᶠ[𝓝 p] fun _ => c) (v : TangentSpace I₄ p) :
    (mfderiv I₄ 𝓘(ℝ, ℝ) f p v : ℝ) = 0 := by
  rw [hev.mfderiv_eq, mfderiv_const]
  rfl

/-- Symmetry defect of `χ_{AB}` equals `-g(e₄, [E₁, E₂])`: `χ₁₂(p) = χ₂₁(p)` whenever
`g(e₄, [E₁, E₂])(p) = 0`. -/
lemma chiScreen4_sub_comm (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    {e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M}
    (he₄ : SmoothTangentFieldOn4 U e₄)
    (hE₁ : SmoothTangentFieldOn4 U E₁)
    (hE₂ : SmoothTangentFieldOn4 U E₂)
    (horth₁ : ∀ q ∈ U, g.form q (e₄ q) (E₁ q) = 0)
    (horth₂ : ∀ q ∈ U, g.form q (e₄ q) (E₂ q) = 0) :
    chiScreen4 g D e₄ E₁ E₂ 0 1 p - chiScreen4 g D e₄ E₁ E₂ 1 0 p =
      -g.form p (e₄ p) (VectorField.mlieBracket I₄ E₁ E₂ p) := by
  have he₄_d : MDiffTangentFieldAt4 e₄ p :=
    (he₄.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hE₁_d : MDiffTangentFieldAt4 E₁ p :=
    (hE₁.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hE₂_d : MDiffTangentFieldAt4 E₂ p :=
    (hE₂.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have h1_ev : g.toPseudoRiemannianMetric.pairField e₄ E₂ =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hp] with q hq; exact horth₂ q hq
  have h2_ev : g.toPseudoRiemannianMetric.pairField e₄ E₁ =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hp] with q hq; exact horth₁ q hq
  have h1_zero := mfderiv_eventually_const_zero _ 0 h1_ev (E₁ p)
  have h2_zero := mfderiv_eventually_const_zero _ 0 h2_ev (E₂ p)
  have hc1 : (0 : ℝ) = g.form p (D e₄ p (E₁ p)) (E₂ p) + g.form p (D E₂ p (E₁ p)) (e₄ p) := by
    rw [← h1_zero]; exact hc p e₄ E₂ he₄_d hE₂_d (E₁ p)
  have hc2 : (0 : ℝ) = g.form p (D e₄ p (E₂ p)) (E₁ p) + g.form p (D E₁ p (E₂ p)) (e₄ p) := by
    rw [← h2_zero]; exact hc p e₄ E₁ he₄_d hE₁_d (E₂ p)
  have htor := D.torsion_eq_zero_iff.mp ht hE₁_d hE₂_d
  have hbr : g.form p (e₄ p) (VectorField.mlieBracket I₄ E₁ E₂ p) =
      g.form p (D E₂ p (E₁ p)) (e₄ p) - g.form p (D E₁ p (E₂ p)) (e₄ p) := by
    rw [← htor, map_sub, g.symmetric p (e₄ p) (D E₂ p (E₁ p)), g.symmetric p (e₄ p) (D E₁ p (E₂ p))]
  change g.form p (D e₄ p (E₁ p)) (E₂ p) - g.form p (D e₄ p (E₂ p)) (E₁ p) = _
  linarith

/-- Componentwise 4D null tidal Riccati propagation identity along an affine null geodesic generator
`e₄` (`g(e₄, e₄) = 0`, `∇_{e₄} e₄ = 0` on `U`, `e₄(p) ≠ 0`) and orthonormal screen `(E₁, E₂)`:
`e₄(χ_{AB})(p) + ∑_C χ_{AC}(p) χ_{CB}(p) - ∑_C (g(∇_{e₄} E_A, E_C) χ_{CB} + χ_{AC} g(∇_{e₄} E_B, E_C))`
`= α_{AB}(p)`. -/
theorem tidal_riccati_component4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    {e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M}
    (he₄ : SmoothTangentFieldOn4 U e₄)
    (hE₁ : SmoothTangentFieldOn4 U E₁)
    (hE₂ : SmoothTangentFieldOn4 U E₂)
    (he₄_ne : e₄ p ≠ 0)
    (hnull : ∀ q ∈ U, g.form q (e₄ q) (e₄ q) = 0)
    (horth₁ : ∀ q ∈ U, g.form q (e₄ q) (E₁ q) = 0)
    (horth₂ : ∀ q ∈ U, g.form q (e₄ q) (E₂ q) = 0)
    (hnorm₁ : ∀ q ∈ U, g.form q (E₁ q) (E₁ q) = 1)
    (hnorm₂ : ∀ q ∈ U, g.form q (E₂ q) (E₂ q) = 1)
    (horth₁₂ : ∀ q ∈ U, g.form q (E₁ q) (E₂ q) = 0)
    (hgeod : ∀ q ∈ U, along D e₄ e₄ q = 0)
    (A B : Fin 2) :
    let hs := leviCivita_contMDiffOn g.toPseudoRiemannianMetric D hc ht
    let Ω_rot : Fin 2 → Fin 2 → ℝ := fun C₁ C₂ =>
      g.form p (along D e₄ (screenField4 E₁ E₂ C₁) p) (screenField4 E₁ E₂ C₂ p)
    scalarRate4 (chiScreen4 g D e₄ E₁ E₂ A B) p (e₄ p) +
      (chiScreen4 g D e₄ E₁ E₂ A 0 p * chiScreen4 g D e₄ E₁ E₂ 0 B p +
       chiScreen4 g D e₄ E₁ E₂ A 1 p * chiScreen4 g D e₄ E₁ E₂ 1 B p) -
      (Ω_rot A 0 * chiScreen4 g D e₄ E₁ E₂ 0 B p + Ω_rot A 1 * chiScreen4 g D e₄ E₁ E₂ 1 B p +
       chiScreen4 g D e₄ E₁ E₂ A 0 p * Ω_rot B 0 + chiScreen4 g D e₄ E₁ E₂ A 1 p * Ω_rot B 1) =
    alphaTidal4 g D hs ht e₄ E₁ E₂ A B p := by
  intro hs Ω_rot
  let EA := screenField4 E₁ E₂ A
  let EB := screenField4 E₁ E₂ B
  have hEA : SmoothTangentFieldOn4 U EA := by
    fin_cases A
    · exact hE₁
    · exact hE₂
  have hEB : SmoothTangentFieldOn4 U EB := by
    fin_cases B
    · exact hE₁
    · exact hE₂
  have horthA : ∀ q ∈ U, g.form q (e₄ q) (EA q) = 0 := by
    fin_cases A
    · exact horth₁
    · exact horth₂
  have horthB : ∀ q ∈ U, g.form q (e₄ q) (EB q) = 0 := by
    fin_cases B
    · exact horth₁
    · exact horth₂
  have he₄_d : MDiffTangentFieldAt4 e₄ p :=
    (he₄.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hEA_d : MDiffTangentFieldAt4 EA p :=
    (hEA.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hEB_d : MDiffTangentFieldAt4 EB p :=
    (hEB.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hDe₄_md : MDifferentiableAt I₄ ((𝓘(ℝ, Vec4)).prod 𝓘(ℝ, Vec4 →L[ℝ] Vec4))
      (fun q => TotalSpace.mk' (Vec4 →L[ℝ] Vec4)
        (E := fun r : M => TangentSpace I₄ r →L[ℝ] TangentSpace I₄ r) q (D e₄ q)) p :=
    covAction_mdifferentiable D hU (hs U hU) hp e₄ he₄
  have halong_EA_d : MDiffTangentFieldAt4 (along D EA e₄) p := hDe₄_md.clm_bundle_apply hEA_d
  have halong_e₄_d : MDiffTangentFieldAt4 (along D e₄ e₄) p := hDe₄_md.clm_bundle_apply he₄_d
  have hcurv : alphaTidal4 g D hs ht e₄ E₁ E₂ A B p =
      g.form p (curvature D e₄ EA e₄ p) (EB p) := by
    unfold alphaTidal4
    rw [curvatureTensor_apply D hs ht hU hp e₄ EA e₄ he₄ hEA he₄]
  have hh_geod : along D e₄ e₄ + e₄ =ᶠ[𝓝 p] e₄ := by
    filter_upwards [hU.mem_nhds hp] with q hq
    simp [Pi.add_apply, hgeod q hq]
  have hD_geod : along D EA (along D e₄ e₄) p = 0 := by
    change D (along D e₄ e₄) p (EA p) = 0
    have hcongr : D (along D e₄ e₄ + e₄) p = D e₄ p :=
      D.isCovariantDerivativeOn.congr_of_eventuallyEq
        (mdifferentiableAt_add_section halong_e₄_d he₄_d) he₄_d Filter.univ_mem hh_geod
    rw [D.isCovariantDerivativeOnUniv.add halong_e₄_d he₄_d] at hcongr
    have hD0 : D (along D e₄ e₄) p = 0 := by simpa using congrArg (· - D e₄ p) hcongr
    simp [hD0]
  have hnull_ev : g.toPseudoRiemannianMetric.pairField e₄ e₄ =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hp] with q hq; exact hnull q hq
  have horth_De₄ : g.form p (e₄ p) (along D EA e₄ p) = 0 := by
    have h0 := mfderiv_eventually_const_zero _ 0 hnull_ev (EA p)
    have hc_null : (0 : ℝ) = g.form p (D e₄ p (EA p)) (e₄ p) + g.form p (D e₄ p (EA p)) (e₄ p) := by
      rw [← h0]; exact hc p e₄ e₄ he₄_d he₄_d (EA p)
    have hsym := g.symmetric p (e₄ p) (D e₄ p (EA p))
    change g.form p (e₄ p) (D e₄ p (EA p)) = 0
    linarith
  have horthB_ev : g.toPseudoRiemannianMetric.pairField e₄ EB =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hp] with q hq; exact horthB q hq
  have horth_DeB : g.form p (e₄ p) (along D e₄ EB p) = 0 := by
    have h0 := mfderiv_eventually_const_zero _ 0 horthB_ev (e₄ p)
    have hc_b : (0 : ℝ) = g.form p (D e₄ p (e₄ p)) (EB p) + g.form p (D EB p (e₄ p)) (e₄ p) := by
      rw [← h0]; exact hc p e₄ EB he₄_d hEB_d (e₄ p)
    have hg0 : D e₄ p (e₄ p) = 0 := hgeod p hp
    rw [hg0, map_zero, zero_apply, zero_add] at hc_b
    change g.form p (e₄ p) (D EB p (e₄ p)) = 0
    rw [g.symmetric p (e₄ p) (D EB p (e₄ p))]
    exact hc_b.symm
  have horthA_ev : g.toPseudoRiemannianMetric.pairField e₄ EA =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hp] with q hq; exact horthA q hq
  have horth_DeA : g.form p (e₄ p) (along D e₄ EA p) = 0 := by
    have h0 := mfderiv_eventually_const_zero _ 0 horthA_ev (e₄ p)
    have hc_a : (0 : ℝ) = g.form p (D e₄ p (e₄ p)) (EA p) + g.form p (D EA p (e₄ p)) (e₄ p) := by
      rw [← h0]; exact hc p e₄ EA he₄_d hEA_d (e₄ p)
    have hg0 : D e₄ p (e₄ p) = 0 := hgeod p hp
    rw [hg0, map_zero, zero_apply, zero_add] at hc_a
    change g.form p (e₄ p) (D EA p (e₄ p)) = 0
    rw [g.symmetric p (e₄ p) (D EA p (e₄ p))]
    exact hc_a.symm
  have htor_e4A : VectorField.mlieBracket I₄ e₄ EA p = along D e₄ EA p - along D EA e₄ p :=
    (D.torsion_eq_zero_iff.mp ht he₄_d hEA_d).symm
  have horth_br : g.form p (e₄ p) (VectorField.mlieBracket I₄ e₄ EA p) = 0 := by
    rw [htor_e4A, map_sub, horth_DeA, horth_De₄, sub_self]
  have hinner1 : g.form p (along D EA e₄ p) (along D e₄ EB p) =
      chiScreen4 g D e₄ E₁ E₂ A 0 p * Ω_rot B 0 +
      chiScreen4 g D e₄ E₁ E₂ A 1 p * Ω_rot B 1 := by
    have h := nullPerp_form_eq4 g p he₄_ne (hnull p hp) (horth₁ p hp) (horth₂ p hp)
      (hnorm₁ p hp) (hnorm₂ p hp) (horth₁₂ p hp) horth_De₄ horth_DeB
    simpa [chiScreen4, Ω_rot, EA, EB] using h
  have hinner2 : g.form p (along D (VectorField.mlieBracket I₄ e₄ EA) e₄ p) (EB p) =
      (Ω_rot A 0 - chiScreen4 g D e₄ E₁ E₂ A 0 p) * chiScreen4 g D e₄ E₁ E₂ 0 B p +
      (Ω_rot A 1 - chiScreen4 g D e₄ E₁ E₂ A 1 p) * chiScreen4 g D e₄ E₁ E₂ 1 B p := by
    obtain ⟨c₀, hbr_eq⟩ := nullPerp_decomp4 g p he₄_ne (hnull p hp) (horth₁ p hp) (horth₂ p hp)
      (hnorm₁ p hp) (hnorm₂ p hp) (horth₁₂ p hp) horth_br
    change g.form p (D e₄ p (VectorField.mlieBracket I₄ e₄ EA p)) (EB p) = _
    have hc1 : g.form p (VectorField.mlieBracket I₄ e₄ EA p) (E₁ p) =
        Ω_rot A 0 - chiScreen4 g D e₄ E₁ E₂ A 0 p := by
      rw [htor_e4A]
      simp [Ω_rot, chiScreen4, EA, map_sub, sub_apply]
    have hc2 : g.form p (VectorField.mlieBracket I₄ e₄ EA p) (E₂ p) =
        Ω_rot A 1 - chiScreen4 g D e₄ E₁ E₂ A 1 p := by
      rw [htor_e4A]
      simp [Ω_rot, chiScreen4, EA, map_sub, sub_apply]
    have hg0 : D e₄ p (e₄ p) = 0 := hgeod p hp
    rw [hbr_eq, hc1, hc2]
    simp only [map_add, map_smul, add_apply, smul_apply, hg0, smul_zero, zero_add, smul_eq_mul]
    rfl
  have hderiv_chi : scalarRate4 (chiScreen4 g D e₄ E₁ E₂ A B) p (e₄ p) =
      g.form p (along D e₄ (along D EA e₄) p) (EB p) +
      g.form p (along D EA e₄ p) (along D e₄ EB p) := by
    have h := hc p (along D EA e₄) EB halong_EA_d hEB_d (e₄ p)
    change scalarRate4 (chiScreen4 g D e₄ E₁ E₂ A B) p (e₄ p) =
      g.form p (along D e₄ (along D EA e₄) p) (EB p) +
      g.form p (along D e₄ EB p) (along D EA e₄ p) at h
    rw [g.symmetric p (along D e₄ EB p) (along D EA e₄ p)] at h
    exact h
  rw [hcurv]
  unfold curvature
  simp only [Pi.sub_apply, hD_geod, sub_zero, map_sub, sub_apply]
  rw [hderiv_chi, hinner1, hinner2]
  ring

/-- Coordinate-free 4D unpolarized complex tidal shear propagation equation along an affine null
geodesic generator `e₄` (`g(e₄, e₄) = 0`, `∇_{e₄} e₄ = 0` on `U`, `e₄(p) ≠ 0`) and orthonormal
screen frame `(E₁, E₂)` with integrable screen distribution (`g(e₄, [E₁, E₂])(p) = 0`):
along any smooth curve `γ : ℝ → M` with `γ(s) = p` and `curveVelocity4 γ s = e₄ p`,
`deriv (psiChi4 g D e₄ E₁ E₂ ∘ γ) s + (trChi4 p + 2 i omegaSpin4 p) * psiChi4 p = psiAlphaTf4 p`. -/
theorem unpolarized_tidal_shear_propagation4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    {U : Set M} (hU : IsOpen U) {s : ℝ} {γ : ℝ → M}
    {e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ γ s)
    (hp : γ s ∈ U) (hvel : curveVelocity4 γ s = e₄ (γ s))
    (he₄ : SmoothTangentFieldOn4 U e₄)
    (hE₁ : SmoothTangentFieldOn4 U E₁)
    (hE₂ : SmoothTangentFieldOn4 U E₂)
    (he₄_ne : e₄ (γ s) ≠ 0)
    (hnull : ∀ q ∈ U, g.form q (e₄ q) (e₄ q) = 0)
    (horth₁ : ∀ q ∈ U, g.form q (e₄ q) (E₁ q) = 0)
    (horth₂ : ∀ q ∈ U, g.form q (e₄ q) (E₂ q) = 0)
    (hnorm₁ : ∀ q ∈ U, g.form q (E₁ q) (E₁ q) = 1)
    (hnorm₂ : ∀ q ∈ U, g.form q (E₂ q) (E₂ q) = 1)
    (horth₁₂ : ∀ q ∈ U, g.form q (E₁ q) (E₂ q) = 0)
    (hgeod : ∀ q ∈ U, along D e₄ e₄ q = 0)
    (hinteg : g.form (γ s) (e₄ (γ s)) (VectorField.mlieBracket I₄ E₁ E₂ (γ s)) = 0) :
    let hs := leviCivita_contMDiffOn g.toPseudoRiemannianMetric D hc ht
    let p := γ s
    deriv (fun t => psiChi4 g D e₄ E₁ E₂ (γ t)) s +
      ((trChi4 g D e₄ E₁ E₂ p : ℂ) + 2 * Complex.I * (omegaSpin4 g D e₄ E₁ E₂ p : ℂ)) *
        psiChi4 g D e₄ E₁ E₂ p =
    psiAlphaTf4 g D hs ht e₄ E₁ E₂ p := by
  intro hs p
  have hchi_md : ∀ A B : Fin 2, MDifferentiableAt I₄ 𝓘(ℝ, ℝ) (chiScreen4 g D e₄ E₁ E₂ A B) p := by
    intro A B
    let EA := screenField4 E₁ E₂ A
    let EB := screenField4 E₁ E₂ B
    have hEA : SmoothTangentFieldOn4 U EA := by
      fin_cases A
      · exact hE₁
      · exact hE₂
    have hEB : SmoothTangentFieldOn4 U EB := by
      fin_cases B
      · exact hE₁
      · exact hE₂
    have hEA_d : MDiffTangentFieldAt4 EA p :=
      (hEA.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
    have hEB_d : MDiffTangentFieldAt4 EB p :=
      (hEB.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
    have hDe₄_md : MDifferentiableAt I₄ ((𝓘(ℝ, Vec4)).prod 𝓘(ℝ, Vec4 →L[ℝ] Vec4))
        (fun q => TotalSpace.mk' (Vec4 →L[ℝ] Vec4)
          (E := fun r : M => TangentSpace I₄ r →L[ℝ] TangentSpace I₄ r) q (D e₄ q)) p :=
      covAction_mdifferentiable D hU (hs U hU) hp e₄ he₄
    exact g.toPseudoRiemannianMetric.pairField_mdifferentiableAt (along D EA e₄) EB p
      (hDe₄_md.clm_bundle_apply hEA_d) hEB_d
  have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ γ s := hγ.mdifferentiableAt (by simp)
  have hchain : ∀ A B : Fin 2,
      HasDerivAt (fun t => chiScreen4 g D e₄ E₁ E₂ A B (γ t))
        (scalarRate4 (chiScreen4 g D e₄ E₁ E₂ A B) p (e₄ p)) s := by
    intro A B
    have hcomp : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        ((chiScreen4 g D e₄ E₁ E₂ A B) ∘ γ) s := (hchi_md A B).comp s hγ_md
    have hdf_map := mfderiv_comp s (hchi_md A B) hγ_md
    let one_s : TangentSpace 𝓘(ℝ, ℝ) s := (1 : ℝ)
    have hdf : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((chiScreen4 g D e₄ E₁ E₂ A B) ∘ γ) s one_s : ℝ) =
        scalarRate4 (chiScreen4 g D e₄ E₁ E₂ A B) p (e₄ p) := by
      have happ := congrArg (fun L => L one_s) hdf_map
      change _ = scalarRate4 (chiScreen4 g D e₄ E₁ E₂ A B) p (curveVelocity4 γ s) at happ
      rwa [hvel] at happ
    have hdiff : DifferentiableAt ℝ ((chiScreen4 g D e₄ E₁ E₂ A B) ∘ γ) s :=
      mdifferentiableAt_iff_differentiableAt.mp hcomp
    have hhd := hdiff.hasDerivAt
    have hmf_eq : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((chiScreen4 g D e₄ E₁ E₂ A B) ∘ γ) s one_s : ℝ) =
        deriv ((chiScreen4 g D e₄ E₁ E₂ A B) ∘ γ) s := by
      rw [mfderiv_eq_fderiv]
      have hfd := hhd.hasFDerivAt.fderiv
      change fderiv ℝ ((chiScreen4 g D e₄ E₁ E₂ A B) ∘ γ) s (1 : ℝ) = _
      rw [hfd]
      simp
    rw [← hmf_eq, hdf] at hhd
    exact hhd
  have hE₁_d : MDiffTangentFieldAt4 E₁ p :=
    (hE₁.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hE₂_d : MDiffTangentFieldAt4 E₂ p :=
    (hE₂.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hΩ00 : g.form p (along D e₄ E₁ p) (E₁ p) = 0 := by
    have hev : g.toPseudoRiemannianMetric.pairField E₁ E₁ =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
      filter_upwards [hU.mem_nhds hp] with q hq; exact hnorm₁ q hq
    have h0 := mfderiv_eventually_const_zero _ 1 hev (e₄ p)
    have h1 : (0 : ℝ) = g.form p (D E₁ p (e₄ p)) (E₁ p) + g.form p (D E₁ p (e₄ p)) (E₁ p) := by
      rw [← h0]; exact hc p E₁ E₁ hE₁_d hE₁_d (e₄ p)
    change g.form p (D E₁ p (e₄ p)) (E₁ p) = 0
    linarith
  have hΩ11 : g.form p (along D e₄ E₂ p) (E₂ p) = 0 := by
    have hev : g.toPseudoRiemannianMetric.pairField E₂ E₂ =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
      filter_upwards [hU.mem_nhds hp] with q hq; exact hnorm₂ q hq
    have h0 := mfderiv_eventually_const_zero _ 1 hev (e₄ p)
    have h1 : (0 : ℝ) = g.form p (D E₂ p (e₄ p)) (E₂ p) + g.form p (D E₂ p (e₄ p)) (E₂ p) := by
      rw [← h0]; exact hc p E₂ E₂ hE₂_d hE₂_d (e₄ p)
    change g.form p (D E₂ p (e₄ p)) (E₂ p) = 0
    linarith
  have hΩ10 : g.form p (along D e₄ E₂ p) (E₁ p) = -omegaSpin4 g D e₄ E₁ E₂ p := by
    have hev : g.toPseudoRiemannianMetric.pairField E₁ E₂ =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
      filter_upwards [hU.mem_nhds hp] with q hq; exact horth₁₂ q hq
    have h0 := mfderiv_eventually_const_zero _ 0 hev (e₄ p)
    have h1 : (0 : ℝ) = g.form p (D E₁ p (e₄ p)) (E₂ p) + g.form p (D E₂ p (e₄ p)) (E₁ p) := by
      rw [← h0]; exact hc p E₁ E₂ hE₁_d hE₂_d (e₄ p)
    change g.form p (D E₂ p (e₄ p)) (E₁ p) = -g.form p (D E₁ p (e₄ p)) (E₂ p)
    linarith
  have hchi_symm : chiScreen4 g D e₄ E₁ E₂ 1 0 p = chiScreen4 g D e₄ E₁ E₂ 0 1 p := by
    have hsub := chiScreen4_sub_comm g D hc ht hU hp he₄ hE₁ hE₂ horth₁ horth₂
    rw [hinteg, neg_zero] at hsub
    linarith
  have hR00 := tidal_riccati_component4 g D hc ht hU hp he₄ hE₁ hE₂ he₄_ne hnull horth₁ horth₂
    hnorm₁ hnorm₂ horth₁₂ hgeod 0 0
  have hR11 := tidal_riccati_component4 g D hc ht hU hp he₄ hE₁ hE₂ he₄_ne hnull horth₁ horth₂
    hnorm₁ hnorm₂ horth₁₂ hgeod 1 1
  have hR01 := tidal_riccati_component4 g D hc ht hU hp he₄ hE₁ hE₂ he₄_ne hnull horth₁ horth₂
    hnorm₁ hnorm₂ horth₁₂ hgeod 0 1
  have hR10 := tidal_riccati_component4 g D hc ht hU hp he₄ hE₁ hE₂ he₄_ne hnull horth₁ horth₂
    hnorm₁ hnorm₂ horth₁₂ hgeod 1 0
  dsimp only [screenField4] at hR00 hR11 hR01 hR10
  rw [hΩ00] at hR00 hR01 hR10
  rw [hΩ11, hΩ10] at hR11 hR01 hR10
  let d00 : ℝ := scalarRate4 (chiScreen4 g D e₄ E₁ E₂ 0 0) p (e₄ p)
  let d11 : ℝ := scalarRate4 (chiScreen4 g D e₄ E₁ E₂ 1 1) p (e₄ p)
  let d01 : ℝ := scalarRate4 (chiScreen4 g D e₄ E₁ E₂ 0 1) p (e₄ p)
  let d10 : ℝ := scalarRate4 (chiScreen4 g D e₄ E₁ E₂ 1 0) p (e₄ p)
  have hd_re : HasDerivAt (fun t => chiHat11_4 g D e₄ E₁ E₂ (γ t))
      ((1 / 2 : ℝ) * (d00 - d11)) s := by
    unfold chiHat11_4
    exact ((hchain 0 0).sub (hchain 1 1)).const_mul (1 / 2 : ℝ)
  have hd_im : HasDerivAt (fun t => chiHat12_4 g D e₄ E₁ E₂ (γ t))
      ((1 / 2 : ℝ) * (d01 + d10)) s := by
    unfold chiHat12_4
    exact ((hchain 0 1).add (hchain 1 0)).const_mul (1 / 2 : ℝ)
  have hd_psi : HasDerivAt (fun t => psiChi4 g D e₄ E₁ E₂ (γ t))
      ⟨(1 / 2 : ℝ) * (d00 - d11), (1 / 2 : ℝ) * (d01 + d10)⟩ s := by
    have heq : (fun t => psiChi4 g D e₄ E₁ E₂ (γ t)) =
        fun t => (chiHat11_4 g D e₄ E₁ E₂ (γ t) : ℂ) +
          (chiHat12_4 g D e₄ E₁ E₂ (γ t) : ℂ) * Complex.I := by
      funext t
      apply Complex.ext <;> simp [psiChi4]
    rw [heq]
    refine ((hd_re.ofReal_comp).add (hd_im.ofReal_comp.mul_const Complex.I)).congr_deriv ?_
    apply Complex.ext <;> simp
  rw [hd_psi.deriv]
  change (⟨(1 / 2 : ℝ) * (d00 - d11), (1 / 2 : ℝ) * (d01 + d10)⟩ : ℂ) +
      ((trChi4 g D e₄ E₁ E₂ p : ℂ) + 2 * Complex.I * (omegaSpin4 g D e₄ E₁ E₂ p : ℂ)) *
        psiChi4 g D e₄ E₁ E₂ p =
    psiAlphaTf4 g D hs ht e₄ E₁ E₂ p
  unfold psiChi4 psiAlphaTf4 trChi4 chiHat11_4 chiHat12_4 omegaSpin4 at *
  dsimp only [p] at *
  change d00 + _ - _ = _ at hR00
  change d11 + _ - _ = _ at hR11
  change d01 + _ - _ = _ at hR01
  change d10 + _ - _ = _ at hR10
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, hchi_symm] at hR00 hR11 ⊢
    linear_combination (1 / 2 : ℝ) * hR00 - (1 / 2 : ℝ) * hR11
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, hchi_symm] at hR01 hR10 ⊢
    linear_combination (1 / 2 : ℝ) * hR01 + (1 / 2 : ℝ) * hR10

end NullTidalPropagation

/-! ## Section 2: Exponential Redshift `(p, p')`-Hölder Curvature-to-Shear `L^p_V` Transfer -/

section RedshiftHolderTransfer

/-- Elementary exponential decay integrability: `s ↦ Real.exp (-c * s)` is integrable on
`Set.Ici u₀` for every `c > 0` and `u₀ : ℝ`. -/
lemma integrableOn_exp_neg_mul_Ici {c : ℝ} (hc : 0 < c) (u₀ : ℝ) :
    IntegrableOn (fun s : ℝ => Real.exp (-c * s)) (Set.Ici u₀) := by
  have h_ioi : IntegrableOn (fun s : ℝ => Real.exp (-c * s)) (Set.Ioi (u₀ - 1)) := by
    have hderiv : ∀ x ∈ Set.Ici (u₀ - 1),
        HasDerivAt (fun s : ℝ => -(1 / c) * Real.exp (-c * s)) (Real.exp (-c * x)) x := by
      intro x _
      have hd := (((hasDerivAt_id x).const_mul (-c)).exp).const_mul (-(1 / c))
      refine hd.congr_deriv ?_
      dsimp only [id]
      field_simp [hc.ne']
    refine integrableOn_Ioi_deriv_of_nonneg (hderiv (u₀ - 1) le_rfl).continuousAt.continuousWithinAt
      (fun x hx => hderiv x (le_of_lt hx)) (fun x _ => (Real.exp_pos _).le)
      (l := 0) ?_
    have hlim : Filter.Tendsto (fun s : ℝ => -c * s) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hlim).const_mul (-(1 / c))
  exact h_ioi.mono_set fun x hx => by change u₀ - 1 < x; linarith [show u₀ ≤ x from hx]

/-- Polynomial-times-exponential integrability: `s ↦ s ^ r * Real.exp (-c * s)` is integrable on
`Set.Ici u₀` for every `r ≥ 0`, `c > 0`, and `u₀ ≥ 1`. -/
lemma integrableOn_rpow_mul_exp_neg_Ici {r c u₀ : ℝ}
    (_hr : 0 ≤ r) (hc : 0 < c) (hu₀ : 1 ≤ u₀) :
    IntegrableOn (fun s : ℝ => s ^ r * Real.exp (-c * s)) (Set.Ici u₀) := by
  let n : ℕ := Nat.ceil r
  have hr_le : r ≤ (n : ℝ) := Nat.le_ceil r
  have hc2 : 0 < c / 2 := by positivity
  let M_const : ℝ := (Nat.factorial n : ℝ) / (c / 2) ^ n
  have hdom : IntegrableOn (fun s : ℝ => M_const * Real.exp (-(c / 2) * s)) (Set.Ici u₀) :=
    (integrableOn_exp_neg_mul_Ici hc2 u₀).const_mul M_const
  have hcont : ContinuousOn (fun s : ℝ => s ^ r * Real.exp (-c * s)) (Set.Ici u₀) :=
    (continuousOn_id.rpow_const fun s hs =>
      Or.inl (by change (s : ℝ) ≠ 0; linarith [hu₀, show u₀ ≤ s from hs])).mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ici) ?_
  rw [ae_restrict_iff' measurableSet_Ici]
  refine Filter.Eventually.of_forall fun s hs => ?_
  have hs1 : 1 ≤ s := le_trans hu₀ hs
  have hs_pos : 0 < s := by linarith
  have hpow_le : s ^ r ≤ s ^ n := by
    rw [← Real.rpow_natCast s n]
    exact Real.rpow_le_rpow_of_exponent_le hs1 hr_le
  have hfac := Real.pow_div_factorial_le_exp ((c / 2) * s) (by positivity) n
  have hsn_le : s ^ n * Real.exp (-(c / 2) * s) ≤ M_const := by
    have hpos_den : 0 < (c / 2) ^ n := pow_pos hc2 n
    have h1 : (c / 2) ^ n * s ^ n ≤ (Nat.factorial n : ℝ) * Real.exp ((c / 2) * s) := by
      have hfac' : ((c / 2) * s) ^ n ≤ Real.exp ((c / 2) * s) * (Nat.factorial n : ℝ) :=
        (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp hfac
      linarith [mul_pow (c / 2) s n, mul_comm (Real.exp ((c / 2) * s)) (Nat.factorial n : ℝ)]
    have h2 : s ^ n ≤ M_const * Real.exp ((c / 2) * s) := by
      dsimp [M_const]
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos_den]
      linarith
    calc
      s ^ n * Real.exp (-(c / 2) * s) ≤
          M_const * Real.exp ((c / 2) * s) * Real.exp (-(c / 2) * s) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = M_const * Real.exp ((c / 2) * s + -(c / 2) * s) := by rw [mul_assoc, ← Real.exp_add]
      _ = M_const := by ring_nf; simp
  have hexp_split : Real.exp (-c * s) = Real.exp (-(c / 2) * s) * Real.exp (-(c / 2) * s) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hs_pos.le r) (Real.exp_pos _).le),
    hexp_split]
  calc
    s ^ r * (Real.exp (-(c / 2) * s) * Real.exp (-(c / 2) * s))
      ≤ s ^ n * (Real.exp (-(c / 2) * s) * Real.exp (-(c / 2) * s)) :=
      mul_le_mul_of_nonneg_right hpow_le (by positivity)
    _ = (s ^ n * Real.exp (-(c / 2) * s)) * Real.exp (-(c / 2) * s) := by ring
    _ ≤ M_const * Real.exp (-(c / 2) * s) :=
      mul_le_mul_of_nonneg_right hsn_le (Real.exp_pos _).le

/-- Pointwise Young inequality `a * b ≤ a ^ q / q + b ^ p / p` for `a, b ≥ 0` and
`p.HolderConjugate q`. -/
private lemma young_mul_le_of_holderConjugate {p q a b : ℝ}
    (hpq : p.HolderConjugate q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ a ^ q / q + b ^ p / p := by
  have hq_pos : 0 < q := hpq.symm.pos
  have hp_pos : 0 < p := hpq.pos
  have hw1 : 0 ≤ 1 / q := by positivity
  have hw2 : 0 ≤ 1 / p := by positivity
  have hw_sum : 1 / q + 1 / p = 1 := by
    rw [add_comm]
    simpa [one_div] using (Real.holderConjugate_iff.mp hpq).2
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (Real.rpow_nonneg ha q) (Real.rpow_nonneg hb p) hw_sum
  rw [← Real.rpow_mul ha, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
      ← Real.rpow_mul hb, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hgm
  linarith [show (1 / q) * a ^ q + (1 / p) * b ^ p = a ^ q / q + b ^ p / p by ring]

/-- Monotone exhaustion criterion for `IntegrableOn` on `Set.Ici u₀`: if `g` is continuous and
nonnegative on `Set.Ici u₀` and its partial integrals on `Set.Ioc u₁ R` (`u₁ ≥ u₀`) are uniformly
bounded for all `R ≥ u₁`, then `IntegrableOn g (Set.Ici u₀)`. -/
private lemma integrableOn_Ici_of_Ioc_bounded {u₀ u₁ B : ℝ} {g : ℝ → ℝ}
    (hu₀₁ : u₀ ≤ u₁)
    (hg_cont : ContinuousOn g (Set.Ici u₀))
    (hg_nn : ∀ s ≥ u₀, 0 ≤ g s)
    (h_bdd : ∀ R ≥ u₁, ∫ s in Set.Ioc u₁ R, g s ≤ B) :
    IntegrableOn g (Set.Ici u₀) := by
  have h_head : IntegrableOn g (Set.Icc u₀ u₁) :=
    (hg_cont.mono fun s hs => hs.1).integrableOn_Icc
  have h_tail : IntegrableOn g (Set.Ioi u₁) := by
    have hcont_tail : ContinuousOn g (Set.Ioi u₁) :=
      hg_cont.mono fun s hs => le_trans hu₀₁ (le_of_lt hs)
    refine ⟨hcont_tail.aestronglyMeasurable measurableSet_Ioi, ?_⟩
    change (∫⁻ s in Set.Ioi u₁, ‖g s‖ₑ) < ⊤
    let gn : ℕ → ℝ → ℝ≥0∞ := fun n s =>
      (Set.Ioc u₁ (u₁ + (n : ℝ))).indicator (fun t => ‖g t‖ₑ) s
    have hgn_meas : ∀ n : ℕ, Measurable (gn n) := fun n => by
      let g_cl : ℝ → ℝ := fun t => g (max t u₀)
      have hg_cl_cont : Continuous g_cl :=
        hg_cont.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t u₀
      have heq : gn n = (Set.Ioc u₁ (u₁ + (n : ℝ))).indicator (fun t => ‖g_cl t‖ₑ) := by
        ext t
        by_cases ht : t ∈ Set.Ioc u₁ (u₁ + (n : ℝ))
        · simp only [gn, Set.indicator_of_mem ht, g_cl]
          rw [max_eq_left (le_trans hu₀₁ ht.1.le)]
        · simp [gn, Set.indicator_of_notMem ht]
      rw [heq]
      exact hg_cl_cont.enorm.measurable.indicator measurableSet_Ioc
    have hgn_mono : Monotone gn := fun m n hmn s => by
      have hsub : Set.Ioc u₁ (u₁ + (m : ℝ)) ⊆ Set.Ioc u₁ (u₁ + (n : ℝ)) := by
        intro t ht
        have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
        exact ⟨ht.1, by linarith [ht.2]⟩
      by_cases hsm : s ∈ Set.Ioc u₁ (u₁ + (m : ℝ))
      · dsimp [gn]; rw [Set.indicator_of_mem hsm, Set.indicator_of_mem (hsub hsm)]
      · dsimp [gn]; rw [Set.indicator_of_notMem hsm]; exact bot_le
    have hgn_sup : (fun s => ⨆ n : ℕ, gn n s) =
        (Set.Ioi u₁).indicator (fun t => ‖g t‖ₑ) := by
      ext s
      by_cases hs : s ∈ Set.Ioi u₁
      · rw [Set.indicator_of_mem hs]
        apply le_antisymm
        · refine iSup_le fun n => ?_
          by_cases hsn : s ∈ Set.Ioc u₁ (u₁ + (n : ℝ))
          · simp [gn, Set.indicator_of_mem hsn]
          · simp [gn, Set.indicator_of_notMem hsn]
        · obtain ⟨N, hN⟩ := exists_nat_gt (s - u₁)
          have hsN : s ∈ Set.Ioc u₁ (u₁ + (N : ℝ)) := ⟨hs, by linarith⟩
          calc
            ‖g s‖ₑ = gn N s := by simp [gn, Set.indicator_of_mem hsN]
            _ ≤ ⨆ n : ℕ, gn n s := le_iSup (fun n => gn n s) N
      · rw [Set.indicator_of_notMem hs]
        have hall : ∀ n : ℕ, gn n s = 0 := fun n =>
          Set.indicator_of_notMem (fun h => hs h.1) _
        simp [hall]
    rw [← MeasureTheory.lintegral_indicator measurableSet_Ioi, ← hgn_sup,
      MeasureTheory.lintegral_iSup hgn_meas hgn_mono]
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := max B 0))
    dsimp [gn]
    rw [MeasureTheory.lintegral_indicator measurableSet_Ioc]
    have hint_n : IntegrableOn g (Set.Ioc u₁ (u₁ + (n : ℝ))) :=
      ((hg_cont.mono fun t ht => le_trans hu₀₁ ht.1).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioc u₁ (u₁ + (n : ℝ)))] g := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun t ht => hg_nn t (le_trans hu₀₁ ht.1.le)
    have hen : ∫⁻ t in Set.Ioc u₁ (u₁ + (n : ℝ)), ‖g t‖ₑ =
        ∫⁻ t in Set.Ioc u₁ (u₁ + (n : ℝ)), ENNReal.ofReal (g t) := by
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have hgt : 0 ≤ g t := hg_nn t (le_trans hu₀₁ ht.1.le)
      rw [Real.enorm_eq_ofReal hgt]
    rw [hen, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_n hnn_ae]
    exact ENNReal.ofReal_le_ofReal ((h_bdd (u₁ + (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans (le_max_left B 0))
  have hunion : Set.Icc u₀ u₁ ∪ Set.Ioi u₁ = Set.Ici u₀ := by
    ext s; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ici]
    constructor
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · linarith
    · intro hs
      by_cases h : s ≤ u₁
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr (lt_of_not_ge h)
  rw [← hunion]
  exact h_head.union h_tail

/-- Exponential redshift `(p, p')`-Hölder curvature-to-shear `L^p_V` blow-up transfer for every
`1 < p < ∞` (upgrading Lemma 8.8 of Luk–Sbierski `arXiv:2604.04877` from `L¹` integrated curvature
to finite-exponent `L^p(e^{-2 κ u̲} du̲)` shear energy):
if `ψ_chi'(u̲) + (τ(u̲) + 2 i ω(u̲)) ψ_chi(u̲) = e^{2 κ u̲} f_LS(u̲)` on `[u̲₀, ∞)` (`u̲₀ ≥ 1`, `κ > 0`)
with `τ ∈ L¹([u̲₀, ∞))`, `|τ| ≤ C_τ`, `|ω| ≤ C_ω`, `‖f_LS‖ ≤ C_f`, `‖deriv f_LS‖ ≤ C_df`, and
`∫_{u̲₀}^∞ u̲^q ‖f_LS(u̲)‖² du̲ = ∞` (`q ≥ 0`), then `∫_{u̲₀}^∞ ‖ψ_chi(u̲)‖^p e^{-2 κ u̲} du̲ = ∞`. -/
theorem redshift_curvature_to_shear_Lp_blowup
    {u₀ κ q_pow p C_τ C_ω C_f C_df : ℝ}
    (hu₀ : 1 ≤ u₀) (hκ : 0 < κ) (hq : 0 ≤ q_pow) (hp : 1 < p)
    {ψ_chi f_LS : ℝ → ℂ} {τ_real ω_real : ℝ → ℝ}
    (hψ_c1 : ContDiffOn ℝ 1 ψ_chi (Set.Ici u₀))
    (hf_c1 : ContDiffOn ℝ 1 f_LS (Set.Ici u₀))
    (hτ_cont : ContinuousOn τ_real (Set.Ici u₀))
    (hω_cont : ContinuousOn ω_real (Set.Ici u₀))
    (hτ_l1 : IntegrableOn τ_real (Set.Ici u₀))
    (hτ_bdd : ∀ s ≥ u₀, |τ_real s| ≤ C_τ)
    (hω_bdd : ∀ s ≥ u₀, |ω_real s| ≤ C_ω)
    (hf_bdd : ∀ s ≥ u₀, ‖f_LS s‖ ≤ C_f)
    (hdf_bdd : ∀ s ≥ u₀, ‖deriv f_LS s‖ ≤ C_df)
    (hode : ∀ s ≥ u₀,
      HasDerivAt ψ_chi
        (Real.exp (2 * κ * s) * f_LS s -
          ((τ_real s : ℂ) + 2 * Complex.I * (ω_real s : ℂ)) * ψ_chi s) s)
    (h_blowup : ¬ IntegrableOn (fun s : ℝ => s ^ q_pow * ‖f_LS s‖ ^ 2) (Set.Ici u₀)) :
    ¬ IntegrableOn (fun s : ℝ => ‖ψ_chi s‖ ^ p * Real.exp (-2 * κ * s)) (Set.Ici u₀) := by
  intro h_shear_lp
  let q_conj : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q_conj := Real.holderConjugate_iff.mpr ⟨hp, by
    have hp_sub : p - 1 ≠ 0 := by linarith
    have hp_ne : p ≠ 0 := by linarith
    dsimp [q_conj]; field_simp [hp_sub, hp_ne]; ring⟩
  have hq_pos : 0 < q_conj := hpq.symm.pos
  have hp_pos : 0 < p := hpq.pos
  let τ_clamp : ℝ → ℝ := fun t => τ_real (max t u₀)
  let ω_clamp : ℝ → ℝ := fun t => ω_real (max t u₀)
  have hτ_clamp_cont : Continuous τ_clamp :=
    hτ_cont.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t u₀
  have hω_clamp_cont : Continuous ω_clamp :=
    hω_cont.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t u₀
  let g_clamp : ℝ → ℂ := fun t => (τ_clamp t : ℂ) + 2 * Complex.I * (ω_clamp t : ℂ)
  have hg_clamp_cont : Continuous g_clamp :=
    (Complex.continuous_ofReal.comp hτ_clamp_cont).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hω_clamp_cont))
  let G : ℝ → ℂ := fun s => ∫ t in u₀..s, g_clamp t
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (g_clamp s) s := fun s =>
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hg_clamp_cont.intervalIntegrable u₀ s)
      (hg_clamp_cont.stronglyMeasurableAtFilter (volume : Measure ℝ) (𝓝 s))
      hg_clamp_cont.continuousAt).hasDerivAt
  let M : ℝ → ℂ := fun s => Complex.exp (G s)
  let M_inv : ℝ → ℂ := fun s => Complex.exp (-G s)
  have hM_mul_inv : ∀ s : ℝ, M s * M_inv s = 1 := fun s => by
    dsimp [M, M_inv]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hM_deriv : ∀ s : ℝ, HasDerivAt M (M s * g_clamp s) s := fun s => by
    simpa [M, mul_comm] using (hG_deriv s).cexp
  have hMinv_deriv : ∀ s : ℝ, HasDerivAt M_inv (-(M_inv s * g_clamp s)) s := fun s => by
    have hd := (hG_deriv s).neg.cexp
    simpa [M_inv, mul_comm] using hd
  let B_τ : ℝ := ∫ t in Set.Ici u₀, |τ_real t|
  have hG_re_bound : ∀ s ≥ u₀, |(G s).re| ≤ B_τ := by
    intro s hs
    have hre : (G s).re = ∫ t in u₀..s, τ_clamp t := by
      dsimp [G]
      have hcomm := (Complex.reCLM.intervalIntegral_comp_comm
        (hg_clamp_cont.intervalIntegrable (μ := (volume : Measure ℝ)) u₀ s)).symm
      change Complex.reCLM (∫ t in u₀..s, g_clamp t) = _
      rw [hcomm]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp [g_clamp]
    rw [hre, intervalIntegral.integral_of_le hs]
    have hcongr : ∫ t in Set.Ioc u₀ s, τ_clamp t = ∫ t in Set.Ioc u₀ s, τ_real t := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      dsimp [τ_clamp]; rw [max_eq_left ht.1.le]
    rw [hcongr]
    calc
      |∫ t in Set.Ioc u₀ s, τ_real t|
        ≤ ∫ t in Set.Ioc u₀ s, |τ_real t| := by
          have hn := MeasureTheory.norm_integral_le_integral_norm τ_real
            (μ := (volume : Measure ℝ).restrict (Set.Ioc u₀ s))
          simpa [Real.norm_eq_abs] using hn
      _ ≤ ∫ t in Set.Ici u₀, |τ_real t| :=
          MeasureTheory.setIntegral_mono_set hτ_l1.abs
            (Filter.Eventually.of_forall fun t => abs_nonneg (τ_real t))
            (Filter.Eventually.of_forall fun t ht => ht.1.le)
  have hM_norm_le : ∀ s ≥ u₀, ‖M s‖ ≤ Real.exp B_τ := fun s hs => by
    dsimp [M]; rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hG_re_bound s hs))
  have hMinv_norm_le : ∀ s ≥ u₀, ‖M_inv s‖ ≤ Real.exp B_τ := fun s hs => by
    dsimp [M_inv]; rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hG_re_bound s hs))
  have hMψ_deriv : ∀ s ≥ u₀,
      HasDerivAt (fun t => M t * ψ_chi t)
        (((Real.exp (2 * κ * s) : ℝ) : ℂ) * M s * f_LS s) s := by
    intro s hs
    have hg_eq : g_clamp s = (τ_real s : ℂ) + 2 * Complex.I * (ω_real s : ℂ) := by
      dsimp [g_clamp, τ_clamp, ω_clamp]; rw [max_eq_left hs]
    refine ((hM_deriv s).mul (hode s hs)).congr_deriv ?_
    rw [hg_eq]
    ring
  let u₁ : ℝ := u₀ + 1
  have hu₁_gt : u₀ < u₁ := by dsimp [u₁]; linarith
  have hu₁_ge1 : 1 ≤ u₁ := by linarith
  let w_env : ℝ → ℝ := fun s => (max s 1) ^ q_pow * Real.exp (-2 * κ * s)
  have hw_env_nn : ∀ s : ℝ, 0 ≤ w_env s := fun s =>
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have hw_env_eq : ∀ s ≥ u₀, w_env s = s ^ q_pow * Real.exp (-2 * κ * s) := fun s hs => by
    dsimp [w_env]; rw [max_eq_left (le_trans hu₀ hs)]
  let W : ℝ → ℂ := fun s =>
    (((s ^ q_pow * Real.exp (-2 * κ * s)) : ℝ) : ℂ) * M_inv s * Complex.conjCLE (f_LS s)
  let H : ℝ → ℂ := fun s => W s * (M s * ψ_chi s)
  have hH_eq : ∀ s : ℝ, H s =
      (((s ^ q_pow * Real.exp (-2 * κ * s)) : ℝ) : ℂ) *
        Complex.conjCLE (f_LS s) * ψ_chi s := by
    intro s
    dsimp [H, W]
    calc
      (((s ^ q_pow * Real.exp (-2 * κ * s)) : ℝ) : ℂ) * M_inv s *
          Complex.conjCLE (f_LS s) * (M s * ψ_chi s)
        = (((s ^ q_pow * Real.exp (-2 * κ * s)) : ℝ) : ℂ) * (M s * M_inv s) *
            Complex.conjCLE (f_LS s) * ψ_chi s := by ring
      _ = (((s ^ q_pow * Real.exp (-2 * κ * s)) : ℝ) : ℂ) *
            Complex.conjCLE (f_LS s) * ψ_chi s := by rw [hM_mul_inv s]; ring
  have hH_cont : ContinuousOn H (Set.Ici u₁) := by
    have hsub : Set.Ici u₁ ⊆ Set.Ici u₀ := fun s hs => le_trans hu₁_gt.le hs
    have h1 : ContinuousOn (fun s : ℝ => (((s ^ q_pow * Real.exp (-2 * κ * s)) : ℝ) : ℂ))
        (Set.Ici u₁) :=
      Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_id.rpow_const fun s hs =>
          Or.inl (by change (s : ℝ) ≠ 0; linarith [hu₁_ge1, show u₁ ≤ s from hs])).mul
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn))
    have h2 : ContinuousOn (fun s => Complex.conjCLE (f_LS s)) (Set.Ici u₁) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous.comp_continuousOn (hf_c1.continuousOn.mono hsub)
    have h3 : ContinuousOn ψ_chi (Set.Ici u₁) := hψ_c1.continuousOn.mono hsub
    exact ((h1.mul h2).mul h3).congr fun s _ => hH_eq s
  let C_dW : ℝ := ((q_pow + 2 * κ + (|C_τ| + 2 * |C_ω|)) * |C_f| + |C_df|) *
    Real.exp B_τ * Real.exp B_τ
  have hCdW_nn : 0 ≤ C_dW := by dsimp [C_dW]; positivity
  have hconj_norm : ∀ z : ℂ, ‖Complex.conjCLE z‖ = ‖z‖ := fun z => by
    change ‖(starRingEnd ℂ) z‖ = ‖z‖
    exact Complex.norm_conj z
  have hH_deriv_bound : ∀ s ≥ u₁, ∃ dH : ℂ,
      HasDerivAt H dH s ∧
      s ^ q_pow * ‖f_LS s‖ ^ 2 ≤ dH.re + C_dW * (w_env s * ‖ψ_chi s‖) := by
    intro s hs
    have hs_u₀ : u₀ ≤ s := le_trans hu₁_gt.le hs
    have hs1 : 1 ≤ s := le_trans hu₀ hs_u₀
    have hs_pos : 0 < s := by linarith
    have hmem : Set.Ici u₀ ∈ 𝓝 s := Ici_mem_nhds (lt_of_lt_of_le hu₁_gt hs)
    have hf_d : HasDerivAt f_LS (deriv f_LS s) s :=
      ((hf_c1.contDiffAt hmem).differentiableAt one_ne_zero).hasDerivAt
    have hd_pow : HasDerivAt (fun t : ℝ => t ^ q_pow) (q_pow * s ^ (q_pow - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')
    have hd_exp : HasDerivAt (fun t : ℝ => Real.exp (-2 * κ * t))
        ((-2 * κ) * Real.exp (-2 * κ * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-2 * κ)).exp
    have hd_re_c := (hd_pow.mul hd_exp).ofReal_comp
    have hd_conj : HasDerivAt (fun t : ℝ => Complex.conjCLE (f_LS t))
        (Complex.conjCLE (deriv f_LS s)) s :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt s hf_d
    have hd_W := (hd_re_c.mul (hMinv_deriv s)).mul hd_conj
    let dW := ((↑(q_pow * s ^ (q_pow - 1) * Real.exp (-2 * κ * s) +
          s ^ q_pow * (-2 * κ * Real.exp (-2 * κ * s))) * M_inv s +
        ↑(s ^ q_pow * Real.exp (-2 * κ * s)) * -(M_inv s * g_clamp s)) *
        (Complex.conjCLE (f_LS s)) +
        ↑(s ^ q_pow * Real.exp (-2 * κ * s)) * M_inv s *
          (Complex.conjCLE (deriv f_LS s)))
    have hd_H : HasDerivAt H (dW * (M s * ψ_chi s) +
        W s * (((Real.exp (2 * κ * s) : ℝ) : ℂ) * M s * f_LS s)) s :=
      hd_W.mul (hMψ_deriv s hs_u₀)
    refine ⟨_, hd_H, ?_⟩
    have hterm2 : W s * (((Real.exp (2 * κ * s) : ℝ) : ℂ) * M s * f_LS s) =
        ((s ^ q_pow * ‖f_LS s‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [W]
      have hexp_cancel : Real.exp (-2 * κ * s) * Real.exp (2 * κ * s) = 1 := by
        rw [← Real.exp_add]; ring_nf; simp
      have hconj_mul : Complex.conjCLE (f_LS s) * f_LS s = ((‖f_LS s‖ ^ 2 : ℝ) : ℂ) := by
        change (starRingEnd ℂ) (f_LS s) * f_LS s = ((‖f_LS s‖ ^ 2 : ℝ) : ℂ)
        rw [mul_comm, Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
      calc
        (((s ^ q_pow * Real.exp (-2 * κ * s)) : ℝ) : ℂ) * M_inv s *
            Complex.conjCLE (f_LS s) * (((Real.exp (2 * κ * s) : ℝ) : ℂ) * M s * f_LS s)
          = ((s ^ q_pow : ℝ) : ℂ) *
              (((Real.exp (-2 * κ * s) * Real.exp (2 * κ * s) : ℝ) : ℂ)) *
              (M s * M_inv s) * (Complex.conjCLE (f_LS s) * f_LS s) := by
            push_cast; ring
        _ = ((s ^ q_pow * ‖f_LS s‖ ^ 2 : ℝ) : ℂ) := by
            rw [hexp_cancel, hM_mul_inv s, hconj_mul]; push_cast; ring
    have hg_eq : g_clamp s = (τ_real s : ℂ) + 2 * Complex.I * (ω_real s : ℂ) := by
      dsimp [g_clamp, τ_clamp, ω_clamp]; rw [max_eq_left hs_u₀]
    have hg_norm : ‖g_clamp s‖ ≤ |C_τ| + 2 * |C_ω| := by
      rw [hg_eq]
      calc
        ‖(τ_real s : ℂ) + 2 * Complex.I * (ω_real s : ℂ)‖
          ≤ ‖(τ_real s : ℂ)‖ + ‖2 * Complex.I * (ω_real s : ℂ)‖ := norm_add_le _ _
        _ = |τ_real s| + 2 * |ω_real s| := by simp [Complex.norm_real]
        _ ≤ |C_τ| + 2 * |C_ω| := by
          linarith [(hτ_bdd s hs_u₀).trans (le_abs_self _), (hω_bdd s hs_u₀).trans (le_abs_self _)]
    have hf_le : ‖Complex.conjCLE (f_LS s)‖ ≤ |C_f| := by
      rw [hconj_norm]; exact (hf_bdd s hs_u₀).trans (le_abs_self _)
    have hdf_le : ‖Complex.conjCLE (deriv f_LS s)‖ ≤ |C_df| := by
      rw [hconj_norm]; exact (hdf_bdd s hs_u₀).trans (le_abs_self _)
    have hpow_sub : s ^ (q_pow - 1) ≤ s ^ q_pow :=
      Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
    have hexp_pos : 0 < Real.exp (-2 * κ * s) := Real.exp_pos _
    have hexp_nn : 0 ≤ s ^ q_pow * Real.exp (-2 * κ * s) :=
      mul_nonneg (Real.rpow_nonneg hs_pos.le _) hexp_pos.le
    have hre_deriv_le :
        |q_pow * s ^ (q_pow - 1) * Real.exp (-2 * κ * s) +
          s ^ q_pow * (-2 * κ * Real.exp (-2 * κ * s))| ≤
        (q_pow + 2 * κ) * (s ^ q_pow * Real.exp (-2 * κ * s)) := by
      have hpow_nn : 0 ≤ s ^ (q_pow - 1) := Real.rpow_nonneg hs_pos.le _
      calc
        |q_pow * s ^ (q_pow - 1) * Real.exp (-2 * κ * s) +
            s ^ q_pow * (-2 * κ * Real.exp (-2 * κ * s))|
          ≤ |q_pow * s ^ (q_pow - 1) * Real.exp (-2 * κ * s)| +
            |s ^ q_pow * (-2 * κ * Real.exp (-2 * κ * s))| := abs_add_le _ _
        _ = q_pow * s ^ (q_pow - 1) * Real.exp (-2 * κ * s) +
            2 * κ * (s ^ q_pow * Real.exp (-2 * κ * s)) := by
          rw [abs_of_nonneg (by positivity),
            show s ^ q_pow * (-2 * κ * Real.exp (-2 * κ * s)) =
              -(2 * κ * (s ^ q_pow * Real.exp (-2 * κ * s))) by ring,
            abs_neg, abs_of_nonneg (by positivity)]
        _ ≤ (q_pow + 2 * κ) * (s ^ q_pow * Real.exp (-2 * κ * s)) := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_sub hq) hexp_pos.le
          linarith
    have hMinv_le := hMinv_norm_le s hs_u₀
    have hM_le := hM_norm_le s hs_u₀
    have hdW_le : ‖dW‖ ≤ ((q_pow + 2 * κ + (|C_τ| + 2 * |C_ω|)) * |C_f| + |C_df|) *
        Real.exp B_τ * (s ^ q_pow * Real.exp (-2 * κ * s)) := by
      dsimp [dW]
      calc
        ‖((↑(q_pow * s ^ (q_pow - 1) * Real.exp (-2 * κ * s) +
              s ^ q_pow * (-2 * κ * Real.exp (-2 * κ * s))) * M_inv s +
            ↑(s ^ q_pow * Real.exp (-2 * κ * s)) * -(M_inv s * g_clamp s)) *
            (Complex.conjCLE (f_LS s)) +
            ↑(s ^ q_pow * Real.exp (-2 * κ * s)) * M_inv s *
              (Complex.conjCLE (deriv f_LS s)))‖
          ≤ ‖(↑(q_pow * s ^ (q_pow - 1) * Real.exp (-2 * κ * s) +
                s ^ q_pow * (-2 * κ * Real.exp (-2 * κ * s))) * M_inv s +
              ↑(s ^ q_pow * Real.exp (-2 * κ * s)) * -(M_inv s * g_clamp s)) *
              (Complex.conjCLE (f_LS s))‖ +
            ‖↑(s ^ q_pow * Real.exp (-2 * κ * s)) * M_inv s *
              (Complex.conjCLE (deriv f_LS s))‖ := norm_add_le _ _
        _ ≤ ((q_pow + 2 * κ) * (s ^ q_pow * Real.exp (-2 * κ * s)) * Real.exp B_τ +
              (s ^ q_pow * Real.exp (-2 * κ * s)) * (Real.exp B_τ * (|C_τ| + 2 * |C_ω|))) * |C_f| +
            (s ^ q_pow * Real.exp (-2 * κ * s)) * Real.exp B_τ * |C_df| := by
          gcongr
          · rw [norm_mul]
            refine mul_le_mul ?_ hf_le (norm_nonneg _) (by positivity)
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hexp_nn]
            gcongr
          · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hexp_nn]
            gcongr
        _ = ((q_pow + 2 * κ + (|C_τ| + 2 * |C_ω|)) * |C_f| + |C_df|) *
              Real.exp B_τ * (s ^ q_pow * Real.exp (-2 * κ * s)) := by ring
    have hprod_le : ‖dW * (M s * ψ_chi s)‖ ≤ C_dW * (w_env s * ‖ψ_chi s‖) := by
      rw [hw_env_eq s hs_u₀, norm_mul, norm_mul]
      calc
        ‖dW‖ * (‖M s‖ * ‖ψ_chi s‖)
          ≤ (((q_pow + 2 * κ + (|C_τ| + 2 * |C_ω|)) * |C_f| + |C_df|) *
              Real.exp B_τ * (s ^ q_pow * Real.exp (-2 * κ * s))) *
            (Real.exp B_τ * ‖ψ_chi s‖) :=
          mul_le_mul hdW_le (mul_le_mul_of_nonneg_right hM_le (norm_nonneg _))
            (by positivity) (by positivity)
        _ = C_dW * ((s ^ q_pow * Real.exp (-2 * κ * s)) * ‖ψ_chi s‖) := by dsimp [C_dW]; ring
    rw [hterm2, Complex.add_re, Complex.ofReal_re]
    have hre_neg : -(‖dW * (M s * ψ_chi s)‖) ≤ (dW * (M s * ψ_chi s)).re := by
      have habs : |(dW * (M s * ψ_chi s)).re| ≤ ‖dW * (M s * ψ_chi s)‖ :=
        Complex.abs_re_le_norm (dW * (M s * ψ_chi s))
      linarith [neg_le_abs (dW * (M s * ψ_chi s)).re]
    linarith
  have h_weighted_ψ_l1 : IntegrableOn (fun s : ℝ => w_env s * ‖ψ_chi s‖) (Set.Ici u₁) := by
    let a : ℝ → ℝ := fun s => s ^ q_pow * Real.exp (-(2 * κ / q_conj) * s)
    let b : ℝ → ℝ := fun s => ‖ψ_chi s‖ * Real.exp (-(2 * κ / p) * s)
    have ha_q : IntegrableOn (fun s : ℝ => a s ^ q_conj) (Set.Ici u₁) := by
      have heq : Set.EqOn (fun s : ℝ => a s ^ q_conj)
          (fun s : ℝ => s ^ (q_pow * q_conj) * Real.exp (-(2 * κ) * s)) (Set.Ici u₁) := by
        intro s hs
        have hs_pos : 0 < s := by linarith [hu₁_ge1, show u₁ ≤ s from hs]
        dsimp [a]
        rw [Real.mul_rpow (Real.rpow_nonneg hs_pos.le _) (Real.exp_pos _).le,
          ← Real.rpow_mul hs_pos.le, ← Real.exp_mul]
        congr 2
        field_simp [hq_pos.ne']
      have hint0 := integrableOn_rpow_mul_exp_neg_Ici (r := q_pow * q_conj) (c := 2 * κ) (u₀ := u₁)
        (mul_nonneg hq hq_pos.le) (by positivity) hu₁_ge1
      exact hint0.congr_fun heq.symm measurableSet_Ici
    have hb_p : IntegrableOn (fun s : ℝ => b s ^ p) (Set.Ici u₁) := by
      have heq : Set.EqOn (fun s : ℝ => b s ^ p)
          (fun s : ℝ => ‖ψ_chi s‖ ^ p * Real.exp (-2 * κ * s)) (Set.Ici u₁) := by
        intro s _
        dsimp [b]
        rw [Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
        congr 2
        field_simp [hp_pos.ne']
      exact (h_shear_lp.mono_set fun s hs => le_trans hu₁_gt.le hs).congr_fun
        heq.symm measurableSet_Ici
    have hdom : IntegrableOn (fun s : ℝ => a s ^ q_conj / q_conj + b s ^ p / p) (Set.Ici u₁) :=
      (ha_q.div_const q_conj).add (hb_p.div_const p)
    have hcont : ContinuousOn (fun s : ℝ => w_env s * ‖ψ_chi s‖) (Set.Ici u₁) :=
      (((continuous_id.max continuous_const).continuousOn.rpow_const
          fun _ _ => Or.inl (by positivity)).mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)).mul
        ((hψ_c1.continuousOn.mono fun s hs => le_trans hu₁_gt.le hs).norm)
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ici) ?_
    rw [ae_restrict_iff' measurableSet_Ici]
    refine Filter.Eventually.of_forall fun s hs => ?_
    have hs_u₀ : u₀ ≤ s := le_trans hu₁_gt.le hs
    have hs_pos : 0 < s := by linarith [hu₁_ge1, show u₁ ≤ s from hs]
    have hexp_split : Real.exp (-2 * κ * s) =
        Real.exp (-(2 * κ / q_conj) * s) * Real.exp (-(2 * κ / p) * s) := by
      rw [← Real.exp_add]; congr 1
      have hsum : 1 / q_conj + 1 / p = 1 := by
        rw [add_comm]
        simpa [one_div] using (Real.holderConjugate_iff.mp hpq).2
      calc
        -2 * κ * s = (-2 * κ * s) * (1 / q_conj + 1 / p) := by rw [hsum, mul_one]
        _ = -(2 * κ / q_conj) * s + -(2 * κ / p) * s := by ring
    have hprod_ab : w_env s * ‖ψ_chi s‖ = a s * b s := by
      rw [hw_env_eq s hs_u₀]; dsimp [a, b]; rw [hexp_split]; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_env_nn s) (norm_nonneg _)), hprod_ab]
    exact young_mul_le_of_holderConjugate hpq (by dsimp [a]; positivity) (by dsimp [b]; positivity)
  have hH_norm_l1 : IntegrableOn (fun s : ℝ => ‖H s‖) (Set.Ici u₁) := by
    have hdom := h_weighted_ψ_l1.const_mul |C_f|
    refine hdom.mono' (hH_cont.norm.aestronglyMeasurable measurableSet_Ici) ?_
    rw [ae_restrict_iff' measurableSet_Ici]
    refine Filter.Eventually.of_forall fun s hs => ?_
    have hs_u₀ : u₀ ≤ s := le_trans hu₁_gt.le hs
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hH_eq s, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, hconj_norm, ← hw_env_eq s hs_u₀,
      abs_of_nonneg (hw_env_nn s)]
    calc
      w_env s * ‖f_LS s‖ * ‖ψ_chi s‖
        ≤ w_env s * |C_f| * ‖ψ_chi s‖ := by
          gcongr
          exact (hf_bdd s hs_u₀).trans (le_abs_self _)
      _ = |C_f| * (w_env s * ‖ψ_chi s‖) := by ring
  let B_H : ℝ := ∫ s in Set.Ici u₁, ‖H s‖
  let B_rem : ℝ := ∫ s in Set.Ici u₁, C_dW * (w_env s * ‖ψ_chi s‖)
  let g_curv : ℝ → ℝ := fun s => (max s 1) ^ q_pow * ‖f_LS s‖ ^ 2
  have hg_curv_eq : Set.EqOn g_curv (fun s => s ^ q_pow * ‖f_LS s‖ ^ 2) (Set.Ici u₀) :=
    fun s hs => by dsimp [g_curv]; rw [max_eq_left (le_trans hu₀ hs)]
  have hg_curv_cont : ContinuousOn g_curv (Set.Ici u₀) :=
    ((continuous_id.max continuous_const).continuousOn.rpow_const
      fun _ _ => Or.inl (by positivity)).mul (hf_c1.continuousOn.norm.pow 2)
  have h_unif_bound : ∀ R ≥ u₁,
      ∫ s in Set.Ioc u₁ R, g_curv s ≤ B_H + ‖H u₁‖ + B_rem := by
    intro R hR
    have h_exists_T : ∃ T ∈ Set.Icc R (R + 1), ‖H T‖ ≤ B_H := by
      by_contra hno
      push Not at hno
      have hne_Icc : (Set.Icc R (R + 1)).Nonempty := Set.nonempty_Icc.mpr (by linarith)
      obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
        isCompact_Icc.exists_isMinOn (s := Set.Icc R (R + 1)) hne_Icc
          (hH_cont.norm.mono fun t ht => le_trans hR ht.1)
      have hgt : B_H < ‖H t₀‖ := hno t₀ ht₀_mem
      have hint_sub : IntegrableOn (fun s => ‖H s‖) (Set.Ioc R (R + 1)) :=
        hH_norm_l1.mono_set fun t ht => le_trans hR ht.1.le
      have hle1 : ∫ s in Set.Ioc R (R + 1), ‖H s‖ ≤ B_H :=
        MeasureTheory.setIntegral_mono_set hH_norm_l1
          (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (Filter.Eventually.of_forall fun t ht => le_trans hR ht.1.le)
      have hge1 : ‖H t₀‖ ≤ ∫ s in Set.Ioc R (R + 1), ‖H s‖ := by
        have hconst : ∫ _s in Set.Ioc R (R + 1), ‖H t₀‖ = ‖H t₀‖ := by simp
        rw [← hconst]
        exact MeasureTheory.setIntegral_mono_on (integrableOn_const (by simp)) hint_sub
          measurableSet_Ioc fun t ht => isMinOn_iff.mp ht₀_min t ⟨ht.1.le, ht.2⟩
      linarith
    rcases h_exists_T with ⟨T, hT_mem, hHT_le⟩
    have hT_ge : u₁ ≤ T := le_trans hR hT_mem.1
    have hH_re_deriv : ∀ s ∈ Set.Icc u₁ T,
        HasDerivAt (fun t => (H t).re) (deriv (fun t => (H t).re) s) s ∧
        g_curv s ≤ deriv (fun t => (H t).re) s + C_dW * (w_env s * ‖ψ_chi s‖) := by
      intro s hs
      obtain ⟨dH, hdH, hineq⟩ := hH_deriv_bound s hs.1
      have hd_re : HasDerivAt (fun t => (H t).re) dH.re s :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hdH
      refine ⟨?_, ?_⟩
      · rwa [hd_re.deriv]
      · rw [hd_re.deriv, hg_curv_eq (le_trans hu₁_gt.le hs.1)]; exact hineq
    have hH_c1_sub : ContDiffOn ℝ 1 (fun t => (H t).re) (Set.Ioi u₀) := by
      have h1 : ContDiffOn ℝ 1 (fun s : ℝ => (((s ^ q_pow * Real.exp (-2 * κ * s)) : ℝ) : ℂ))
          (Set.Ioi u₀) :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn
          ((contDiffOn_id.rpow_const_of_ne fun s hs => by
              change (s : ℝ) ≠ 0; linarith [hu₀, show u₀ < s from hs]).mul
            ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn))
      have h2 : ContDiffOn ℝ 1 (fun s => Complex.conjCLE (f_LS s)) (Set.Ioi u₀) :=
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn
          (hf_c1.mono Set.Ioi_subset_Ici_self)
      have h3 : ContDiffOn ℝ 1 ψ_chi (Set.Ioi u₀) := hψ_c1.mono Set.Ioi_subset_Ici_self
      exact Complex.reCLM.contDiff.comp_contDiffOn
        (((h1.mul h2).mul h3).congr fun s _ => hH_eq s)
    have hderiv_cont : ContinuousOn (deriv (fun t => (H t).re)) (Set.Icc u₁ T) :=
      (hH_c1_sub.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono
        fun s hs => lt_of_lt_of_le hu₁_gt hs.1
    have hftc : ∫ s in u₁..T, deriv (fun t => (H t).re) s = (H T).re - (H u₁).re :=
      intervalIntegral.integral_deriv_eq_sub
        (fun s hs => (hH_re_deriv s ⟨(min_eq_left hT_ge ▸ hs.1), (max_eq_right hT_ge ▸ hs.2)⟩).1.differentiableAt)
        (hderiv_cont.intervalIntegrable_of_Icc hT_ge)
    have hrem_int : IntegrableOn (fun s : ℝ => C_dW * (w_env s * ‖ψ_chi s‖)) (Set.Ici u₁) :=
      h_weighted_ψ_l1.const_mul C_dW
    calc
      ∫ s in Set.Ioc u₁ R, g_curv s
        ≤ ∫ s in Set.Ioc u₁ T, g_curv s :=
          MeasureTheory.setIntegral_mono_set
            ((hg_curv_cont.mono fun s hs => le_trans hu₁_gt.le hs.1).integrableOn_Icc.mono_set
              Set.Ioc_subset_Icc_self)
            (Filter.Eventually.of_forall fun s =>
              mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))
            (Filter.Eventually.of_forall fun s hs => ⟨hs.1, le_trans hs.2 hT_mem.1⟩)
      _ = ∫ s in u₁..T, g_curv s := (intervalIntegral.integral_of_le hT_ge).symm
      _ ≤ ∫ s in u₁..T, (deriv (fun t => (H t).re) s + C_dW * (w_env s * ‖ψ_chi s‖)) :=
          intervalIntegral.integral_mono_on hT_ge
            ((hg_curv_cont.mono fun s hs => le_trans hu₁_gt.le hs.1).intervalIntegrable_of_Icc hT_ge)
            ((hderiv_cont.intervalIntegrable_of_Icc hT_ge).add
              (intervalIntegrable_iff_integrableOn_Ioc_of_le hT_ge |>.mpr
                (hrem_int.mono_set fun s hs => hs.1.le)))
            fun s hs => (hH_re_deriv s hs).2
      _ = (∫ s in u₁..T, deriv (fun t => (H t).re) s) +
          (∫ s in u₁..T, C_dW * (w_env s * ‖ψ_chi s‖)) :=
          intervalIntegral.integral_add
            (hderiv_cont.intervalIntegrable_of_Icc hT_ge)
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hT_ge |>.mpr
              (hrem_int.mono_set fun s hs => hs.1.le))
      _ ≤ B_H + ‖H u₁‖ + B_rem := by
          rw [hftc, intervalIntegral.integral_of_le hT_ge]
          have h1 : (H T).re - (H u₁).re ≤ ‖H T‖ + ‖H u₁‖ := by
            have ha := (le_abs_self (H T).re).trans (Complex.abs_re_le_norm (H T))
            have hb := (neg_le_abs (H u₁).re).trans (Complex.abs_re_le_norm (H u₁))
            linarith
          have h2 : ∫ s in Set.Ioc u₁ T, C_dW * (w_env s * ‖ψ_chi s‖) ≤ B_rem :=
            MeasureTheory.setIntegral_mono_set hrem_int
              (Filter.Eventually.of_forall fun s =>
                mul_nonneg hCdW_nn (mul_nonneg (hw_env_nn s) (norm_nonneg _)))
              (Filter.Eventually.of_forall fun s hs => hs.1.le)
          linarith
  have hg_int : IntegrableOn g_curv (Set.Ici u₀) :=
    integrableOn_Ici_of_Ioc_bounded hu₁_gt.le hg_curv_cont
      (fun _ _ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))
      h_unif_bound
  exact h_blowup (hg_int.congr_fun hg_curv_eq measurableSet_Ici)

end RedshiftHolderTransfer

/-! ## Section 3: Pointwise A.E. Finite-Mode Localization and Spin-`2` `ℓ = 2` Harmonics -/

section FiniteModeSpin2Harmonics

/-- Elementary complex norm-squared parallelogram bound `‖z₁ + z₂‖² ≤ 2 ‖z₁‖² + 2 ‖z₂‖²`. -/
private lemma norm_add_sq_le_two_mul {z₁ z₂ : ℂ} :
    ‖z₁ + z₂‖ ^ 2 ≤ 2 * ‖z₁‖ ^ 2 + 2 * ‖z₂‖ ^ 2 := by
  have h1 : ‖z₁ + z₂‖ ≤ ‖z₁‖ + ‖z₂‖ := norm_add_le z₁ z₂
  have h2 : ‖z₁ + z₂‖ ^ 2 ≤ (‖z₁‖ + ‖z₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : 0 ≤ (‖z₁‖ - ‖z₂‖) ^ 2 := sq_nonneg _
  nlinarith

/-- Any proper `ℂ`-linear subspace `V < ⊤` of `Fin N → ℂ` admits a nonzero normal vector
`n : Fin N → ℂ` (`n ≠ 0`) orthogonal to `V` under the bilinear pairing `∑ j, n j * a j = 0`. -/
lemma exists_nonzero_annihilator_fin {N : ℕ} (V : Submodule ℂ (Fin N → ℂ)) (hV : V ≠ ⊤) :
    ∃ n : Fin N → ℂ, n ≠ 0 ∧ ∀ a ∈ V, ∑ j : Fin N, n j * a j = 0 := by
  have hex_v₀ : ∃ v₀ : Fin N → ℂ, v₀ ∉ V := by
    by_contra! hall
    exact hV (Submodule.eq_top_iff'.mpr hall)
  rcases hex_v₀ with ⟨v₀, hv₀_not⟩
  obtain ⟨W, hVW⟩ := V.exists_isCompl
  let πW : (Fin N → ℂ) →ₗ[ℂ] W := W.projectionOnto V hVW.symm
  have hπW_ne : (πW v₀ : Fin N → ℂ) ≠ 0 := by
    intro h0
    have hv₀_sup : v₀ ∈ V ⊔ W := by rw [hVW.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hv₀_sup with ⟨x, hx, y, hy, rfl⟩
    have hπx : πW x = 0 := Submodule.projectionOnto_apply_right hVW.symm ⟨x, hx⟩
    have hπy : πW y = ⟨y, hy⟩ := Submodule.projectionOnto_apply_left hVW.symm ⟨y, hy⟩
    have hy0 : y = 0 := by
      have hsum : (πW (x + y) : Fin N → ℂ) = y := by
        rw [map_add, hπx, hπy, zero_add]
      rw [← hsum, h0]
    rw [hy0, add_zero] at hv₀_not
    exact hv₀_not hx
  have hex_j₀ : ∃ j₀ : Fin N, (πW v₀ : Fin N → ℂ) j₀ ≠ 0 := by
    by_contra! hall
    exact hπW_ne (funext hall)
  rcases hex_j₀ with ⟨j₀, hj₀⟩
  let L : (Fin N → ℂ) →ₗ[ℂ] ℂ := (LinearMap.proj j₀).comp (W.subtype.comp πW)
  let n : Fin N → ℂ := fun j => L (Pi.single j 1)
  have hL_eq : ∀ a : Fin N → ℂ, ∑ j : Fin N, n j * a j = L a := by
    intro a
    have ha_sum : a = ∑ j : Fin N, a j • Pi.single j (1 : ℂ) := by
      ext k; simp [Pi.single_apply]
    conv_rhs => rw [ha_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hn_ne : n ≠ 0 := by
    intro hn0
    have hLv₀ : L v₀ = 0 := by rw [← hL_eq v₀]; simp [hn0]
    exact hj₀ hLv₀
  refine ⟨n, hn_ne, fun a ha => ?_⟩
  rw [hL_eq a]
  have hπa : πW a = 0 := Submodule.projectionOnto_apply_right hVW.symm ⟨a, ha⟩
  dsimp [L]
  rw [hπa]
  rfl

/-- Pointwise `μ_S`-almost-everywhere weighted `L²` blow-up of a finite angular mode expansion
plus an `L²(w dt ⊗ μ_S)` remainder (upgrading Luk–Sbierski's open-set integrated argument in
`arXiv:2604.04877`, §8.1, to pointwise a.e. generator blow-up):
if at least one mode `f j₀` fails to lie in `L²([u₀, ∞), w dt)` and every nonzero linear
combination `∑ j, n j * Y j` vanishes only on a `μ_S`-null set, then for `μ_S`-almost every
`x ∈ S`, `t ↦ w(t) ‖∑ j, f_j(t) Y_j(x) + R(t, x)‖²` is non-integrable on `[u₀, ∞)`. -/
theorem ae_modeSum_weighted_L2_blowup
    {S : Type*} [MeasurableSpace S] (μ_S : Measure S) [SFinite μ_S]
    {N : ℕ} {u₀ : ℝ} {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_nn : ∀ t ≥ u₀, 0 ≤ w t)
    {Y : Fin N → S → ℂ} {f : Fin N → ℝ → ℂ} {R : ℝ × S → ℂ}
    (hf_meas : ∀ j : Fin N, Measurable (f j))
    (hR_meas : Measurable R)
    (hY_nodal : ∀ n : Fin N → ℂ, n ≠ 0 → μ_S {x : S | ∑ j : Fin N, n j * Y j x = 0} = 0)
    (hf_blow : ∃ j₀ : Fin N, ¬ IntegrableOn (fun t : ℝ => w t * ‖f j₀ t‖ ^ 2) (Set.Ici u₀))
    (hR_l2 : IntegrableOn (fun p : ℝ × S => w p.1 * ‖R p‖ ^ 2)
      (Set.Ici u₀ ×ˢ (Set.univ : Set S)) (volume.prod μ_S)) :
    ∀ᵐ x ∂μ_S,
      ¬ IntegrableOn (fun t : ℝ => w t * ‖(∑ j : Fin N, f j t * Y j x) + R (t, x)‖ ^ 2)
        (Set.Ici u₀) := by
  let V : Submodule ℂ (Fin N → ℂ) :=
    { carrier := {a : Fin N → ℂ |
        IntegrableOn (fun t : ℝ => w t * ‖∑ j : Fin N, a j * f j t‖ ^ 2) (Set.Ici u₀)}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        have hdom := (ha.const_mul 2).add (hb.const_mul 2)
        have hm : Measurable (fun t : ℝ => w t * ‖∑ j : Fin N, (a + b) j * f j t‖ ^ 2) :=
          hw_meas.mul ((Finset.measurable_sum Finset.univ fun j _ =>
            measurable_const.mul (hf_meas j)).norm.pow_const 2)
        refine hdom.mono' hm.aestronglyMeasurable ?_
        rw [ae_restrict_iff' measurableSet_Ici]
        refine Filter.Eventually.of_forall fun t ht => ?_
        have hwt : 0 ≤ w t := hw_nn t ht
        have hsum_split : (∑ j : Fin N, (a + b) j * f j t) =
            (∑ j : Fin N, a j * f j t) + (∑ j : Fin N, b j * f j t) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by simp [add_mul]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hwt (sq_nonneg _)), hsum_split]
        have hsq := norm_add_sq_le_two_mul (z₁ := ∑ j, a j * f j t) (z₂ := ∑ j, b j * f j t)
        calc
          w t * ‖(∑ j, a j * f j t) + (∑ j, b j * f j t)‖ ^ 2
            ≤ w t * (2 * ‖∑ j, a j * f j t‖ ^ 2 + 2 * ‖∑ j, b j * f j t‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsq hwt
          _ = 2 * (w t * ‖∑ j, a j * f j t‖ ^ 2) + 2 * (w t * ‖∑ j, b j * f j t‖ ^ 2) := by ring
      smul_mem' := fun c {a} ha => by
        change IntegrableOn (fun t : ℝ => w t * ‖∑ j : Fin N, (c • a) j * f j t‖ ^ 2) (Set.Ici u₀)
        have heq : (fun t : ℝ => w t * ‖∑ j : Fin N, (c • a) j * f j t‖ ^ 2) =
            fun t : ℝ => ‖c‖ ^ 2 * (w t * ‖∑ j : Fin N, a j * f j t‖ ^ 2) := by
          ext t
          have hfac : (∑ j : Fin N, (c • a) j * f j t) = c * ∑ j : Fin N, a j * f j t := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by simp [mul_assoc]
          rw [hfac, norm_mul, mul_pow]
          ring
        rw [heq]
        exact ha.const_mul (‖c‖ ^ 2) }
  have hV_ne_top : V ≠ ⊤ := by
    rcases hf_blow with ⟨j₀, hj₀⟩
    intro htop
    have hmem : Pi.single j₀ (1 : ℂ) ∈ V := by rw [htop]; trivial
    have hmem' : IntegrableOn
        (fun t : ℝ => w t * ‖∑ j : Fin N, (Pi.single j₀ (1 : ℂ) : Fin N → ℂ) j * f j t‖ ^ 2)
        (Set.Ici u₀) := hmem
    refine hj₀ (hmem'.congr_fun (fun t _ => ?_) measurableSet_Ici)
    dsimp only
    have hsingle : (∑ j : Fin N, (Pi.single j₀ (1 : ℂ) : Fin N → ℂ) j * f j t) = f j₀ t := by
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact False.elim (h (Finset.mem_univ j₀))
    rw [hsingle]
  obtain ⟨n, hn_ne, hn_orth⟩ := exists_nonzero_annihilator_fin V hV_ne_top
  -- Tonelli on (volume.restrict (Ici u₀)).prod μ_S via lintegral_prod_symm + ae_lt_top
  have hR_ae : ∀ᵐ x ∂μ_S, IntegrableOn (fun t : ℝ => w t * ‖R (t, x)‖ ^ 2) (Set.Ici u₀) := by
    let μ_t : Measure ℝ := volume.restrict (Set.Ici u₀)
    have hprod_eq : (volume.prod μ_S).restrict (Set.Ici u₀ ×ˢ (Set.univ : Set S)) =
        μ_t.prod μ_S := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hfin_prod : (∫⁻ p : ℝ × S, ‖w p.1 * ‖R p‖ ^ 2‖ₑ ∂(μ_t.prod μ_S)) < ⊤ := by
      unfold IntegrableOn at hR_l2
      rw [hprod_eq] at hR_l2
      exact hR_l2.2
    have hm_enorm : Measurable (fun p : ℝ × S => ‖w p.1 * ‖R p‖ ^ 2‖ₑ) :=
      ((hw_meas.comp measurable_fst).mul (hR_meas.norm.pow_const 2)).enorm
    have htonelli :
        (∫⁻ x : S, (∫⁻ t : ℝ, ‖w t * ‖R (t, x)‖ ^ 2‖ₑ ∂μ_t) ∂μ_S) =
        ∫⁻ p : ℝ × S, ‖w p.1 * ‖R p‖ ^ 2‖ₑ ∂(μ_t.prod μ_S) :=
      (MeasureTheory.lintegral_prod_symm _ hm_enorm.aemeasurable).symm
    have hmeas_slice : Measurable (fun x : S => ∫⁻ t : ℝ, ‖w t * ‖R (t, x)‖ ^ 2‖ₑ ∂μ_t) :=
      hm_enorm.lintegral_prod_left'
    have hae_fin : ∀ᵐ x ∂μ_S, (∫⁻ t : ℝ, ‖w t * ‖R (t, x)‖ ^ 2‖ₑ ∂μ_t) < ⊤ :=
      ae_lt_top hmeas_slice (by rw [htonelli]; exact hfin_prod.ne)
    filter_upwards [hae_fin] with x hx_fin
    refine ⟨(hw_meas.mul
      ((hR_meas.comp (measurable_id.prodMk measurable_const)).norm.pow_const 2)).aestronglyMeasurable,
      hx_fin⟩
  have hnodal_ae : ∀ᵐ x ∂μ_S, ∑ j : Fin N, n j * Y j x ≠ 0 := by
    rw [ae_iff]
    simpa using hY_nodal n hn_ne
  filter_upwards [hR_ae, hnodal_ae] with x hx_R hx_Y h_tot_int
  have hmode_in_V : (fun j : Fin N => Y j x) ∈ V := by
    change IntegrableOn (fun t : ℝ => w t * ‖∑ j : Fin N, Y j x * f j t‖ ^ 2) (Set.Ici u₀)
    have hdom := (h_tot_int.const_mul 2).add (hx_R.const_mul 2)
    have hm : Measurable (fun t : ℝ => w t * ‖∑ j : Fin N, Y j x * f j t‖ ^ 2) :=
      hw_meas.mul ((Finset.measurable_sum Finset.univ fun j _ =>
        measurable_const.mul (hf_meas j)).norm.pow_const 2)
    refine hdom.mono' hm.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ici]
    refine Filter.Eventually.of_forall fun t ht => ?_
    have hwt : 0 ≤ w t := hw_nn t ht
    have hrew : (∑ j : Fin N, Y j x * f j t) =
        ((∑ j : Fin N, f j t * Y j x) + R (t, x)) + (-R (t, x)) := by
      have hcomm : (∑ j : Fin N, Y j x * f j t) = ∑ j : Fin N, f j t * Y j x :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hcomm]; abel
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hwt (sq_nonneg _)), hrew]
    have hsq := norm_add_sq_le_two_mul
      (z₁ := (∑ j : Fin N, f j t * Y j x) + R (t, x)) (z₂ := -R (t, x))
    rw [norm_neg] at hsq
    calc
      w t * ‖((∑ j, f j t * Y j x) + R (t, x)) + -R (t, x)‖ ^ 2
        ≤ w t * (2 * ‖(∑ j, f j t * Y j x) + R (t, x)‖ ^ 2 + 2 * ‖R (t, x)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hwt
      _ = 2 * (w t * ‖(∑ j, f j t * Y j x) + R (t, x)‖ ^ 2) +
          2 * (w t * ‖R (t, x)‖ ^ 2) := by ring
  exact hx_Y (hn_orth (fun j => Y j x) hmode_in_V)

/-- Polar Wigner factors `d²_{m, -2}(θ)` (`k ∈ Fin 5` corresponding to `m = k - 2 ∈ {-2,-1,0,1,2}`)
of the five `L²(𝕊², sin θ dθ dφ)`-orthonormal spin-weight-`2`, `ℓ = 2` spherical harmonics. -/
def spin2PolarFactorL2 : Fin 5 → ℝ → ℝ
  | ⟨0, _⟩ => fun θ => (1 / 8 : ℝ) * Real.sqrt (5 / Real.pi) * (1 - Real.cos θ) ^ 2
  | ⟨1, _⟩ => fun θ => (1 / 4 : ℝ) * Real.sqrt (5 / Real.pi) * Real.sin θ * (1 - Real.cos θ)
  | ⟨2, _⟩ => fun θ => (1 / 4 : ℝ) * Real.sqrt (15 / (2 * Real.pi)) * (Real.sin θ) ^ 2
  | ⟨3, _⟩ => fun θ => (1 / 4 : ℝ) * Real.sqrt (5 / Real.pi) * Real.sin θ * (1 + Real.cos θ)
  | ⟨4, _⟩ => fun θ => (1 / 8 : ℝ) * Real.sqrt (5 / Real.pi) * (1 + Real.cos θ) ^ 2

/-- The five `L²(𝕊², sin θ dθ dφ)`-orthonormal spin-weight-`2`, `ℓ = 2` spherical harmonics
`Y^{[2]}_{m, 2}(θ, φ)` (`m = k - 2 ∈ {-2, -1, 0, 1, 2}`) on `(0, π)_θ × (0, 2π)_φ`. -/
def spin2SphericalHarmonicL2 (k : Fin 5) (p : ℝ × ℝ) : ℂ :=
  (spin2PolarFactorL2 k p.1 : ℂ) *
    Complex.exp (((((k : ℕ) : ℤ) - 2 : ℤ) : ℂ) * (p.2 : ℂ) * Complex.I)

/-- Strict positivity of all five `ℓ = 2` spin-weight-`2` polar factors across `θ ∈ (0, π)`. -/
lemma spin2PolarFactorL2_pos (k : Fin 5) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < spin2PolarFactorL2 k θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hsin_sq_pos : 0 < Real.sin θ ^ 2 := sq_pos_of_pos hsin
  have htrig := Real.sin_sq_add_cos_sq θ
  have hcos_sq_lt : Real.cos θ ^ 2 < 1 := by linarith
  have h1_sub : 0 < 1 - Real.cos θ := by nlinarith
  have h1_add : 0 < 1 + Real.cos θ := by nlinarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs5 : 0 < Real.sqrt (5 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hs15 : 0 < Real.sqrt (15 / (2 * Real.pi)) := Real.sqrt_pos.mpr (by positivity)
  fin_cases k <;> dsimp [spin2PolarFactorL2] <;> positivity

/-- Every nonzero complex linear combination `∑_{k : Fin 5} n_k Y^{[2]}_{k-2, 2}(θ, φ)` of the
five spin-weight-`2`, `ℓ = 2` spherical harmonics vanishes on a set of two-dimensional Lebesgue
measure zero in `(0, π) × (0, 2π)`. -/
theorem spin2SphericalHarmonicL2_nodal_measure_zero
    (n : Fin 5 → ℂ) (hn : n ≠ 0) :
    (volume.restrict (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi)))
      {p : ℝ × ℝ | ∑ k : Fin 5, n k * spin2SphericalHarmonicL2 k p = 0} = 0 := by
  have hex_k₀ : ∃ k₀ : Fin 5, n k₀ ≠ 0 := by
    by_contra! hall
    exact hn (funext hall)
  rcases hex_k₀ with ⟨k₀, hk₀⟩
  let S_dom : Set (ℝ × ℝ) := Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi)
  let Z : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p ∈ S_dom ∧ ∑ k : Fin 5, n k * spin2SphericalHarmonicL2 k p = 0}
  have hZ_meas : MeasurableSet Z := by
    have hcont : Continuous (fun p : ℝ × ℝ =>
        ∑ k : Fin 5, n k * spin2SphericalHarmonicL2 k p) := by
      refine continuous_finsetSum Finset.univ fun k _ => continuous_const.mul ?_
      unfold spin2SphericalHarmonicL2
      have hpol_cont : Continuous (fun p : ℝ × ℝ => (spin2PolarFactorL2 k p.1 : ℂ)) := by
        fin_cases k <;> dsimp [spin2PolarFactorL2] <;> fun_prop
      have hexp_cont : Continuous (fun p : ℝ × ℝ =>
          Complex.exp (((((k : ℕ) : ℤ) - 2 : ℤ) : ℂ) * (p.2 : ℂ) * Complex.I)) := by
        fun_prop
      exact hpol_cont.mul hexp_cont
    exact (isOpen_Ioo.prod isOpen_Ioo).measurableSet.inter
      (isClosed_singleton.preimage hcont).measurableSet
  have hrestr_eq :
      (volume.restrict S_dom)
        {p : ℝ × ℝ | ∑ k : Fin 5, n k * spin2SphericalHarmonicL2 k p = 0} =
      volume Z := by
    rw [Measure.restrict_apply' (isOpen_Ioo.prod isOpen_Ioo).measurableSet]
    congr 1; ext p; simp [Z, S_dom, and_comm]
  rw [hrestr_eq]
  have hprod : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) := rfl
  rw [hprod, Measure.prod_apply hZ_meas]
  have hslice_zero : ∀ θ : ℝ, volume (Prod.mk θ ⁻¹' Z) = 0 := by
    intro θ
    by_cases hθ : θ ∈ Set.Ioo 0 Real.pi
    · let P : Polynomial ℂ :=
        ∑ k : Fin 5, Polynomial.C (n k * (spin2PolarFactorL2 k θ : ℂ)) *
          Polynomial.X ^ (k : ℕ)
      have hP_ne : P ≠ 0 := by
        intro hP0
        have hc_zero : P.coeff (k₀ : ℕ) = 0 := by rw [hP0, Polynomial.coeff_zero]
        have hc_val : P.coeff (k₀ : ℕ) = n k₀ * (spin2PolarFactorL2 k₀ θ : ℂ) := by
          dsimp [P]
          rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k₀]
          · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
          · intro k _ hk
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            have hne : (k₀ : ℕ) ≠ (k : ℕ) := fun h => hk (Fin.ext h).symm
            simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ k₀))
        rw [hc_val] at hc_zero
        have hpol_ne : (spin2PolarFactorL2 k₀ θ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (spin2PolarFactorL2_pos k₀ hθ).ne'
        exact mul_ne_zero hk₀ hpol_ne hc_zero
      let e_map : ℝ → ℂ := fun φ => Complex.exp ((φ : ℂ) * Complex.I)
      have he_inj : Set.InjOn e_map (Set.Ioo 0 (2 * Real.pi)) := by
        intro φ₁ hφ₁ φ₂ hφ₂ heq
        rw [Complex.exp_eq_exp_iff_exists_int] at heq
        rcases heq with ⟨m, hm⟩
        have hm' : ((φ₁ : ℝ) : ℂ) * Complex.I =
            (((φ₂ + (m : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I := by
          push_cast
          linear_combination hm
        have him0 := congrArg Complex.im hm'
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_one, mul_zero, add_zero] at him0
        have hdiff_lt : |φ₁ - φ₂| < 2 * Real.pi := by
          rw [abs_lt]; constructor <;> linarith [hφ₁.1, hφ₁.2, hφ₂.1, hφ₂.2]
        have hm_zero : m = 0 := by
          by_contra hm_ne
          have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by
            exact_mod_cast Int.one_le_abs hm_ne
          have hge : 2 * Real.pi ≤ |φ₁ - φ₂| := by
            have h1 : φ₁ - φ₂ = (m : ℝ) * (2 * Real.pi) := by linarith
            rw [h1, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
            nlinarith [Real.pi_pos]
          linarith
        have hm0' : (m : ℝ) = 0 := by exact_mod_cast hm_zero
        rw [hm0', zero_mul, add_zero] at him0
        exact him0
      have hsub_roots : Prod.mk θ ⁻¹' Z ⊆
          Set.Ioo 0 (2 * Real.pi) ∩ e_map ⁻¹' (P.roots.toFinset : Set ℂ) := by
        intro φ hφ
        rcases hφ with ⟨⟨_, hφ_ioo⟩, hsum0⟩
        refine ⟨hφ_ioo, ?_⟩
        simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset,
          Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
        have hfact : (∑ k : Fin 5, n k * spin2SphericalHarmonicL2 k (θ, φ)) =
            Complex.exp (-2 * (φ : ℂ) * Complex.I) * P.eval (e_map φ) := by
          dsimp [P, spin2SphericalHarmonicL2, e_map]
          rw [Polynomial.eval_finsetSum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X]
          rw [← Complex.exp_nat_mul]
          have hexp_combine :
              Complex.exp (-2 * (φ : ℂ) * Complex.I) *
                Complex.exp ((k : ℂ) * ((φ : ℂ) * Complex.I)) =
              Complex.exp (((((k : ℕ) : ℤ) - 2 : ℤ) : ℂ) * (φ : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
          calc
            n k * ((spin2PolarFactorL2 k θ : ℂ) *
                Complex.exp (((((k : ℕ) : ℤ) - 2 : ℤ) : ℂ) * (φ : ℂ) * Complex.I))
              = n k * (spin2PolarFactorL2 k θ : ℂ) *
                  (Complex.exp (-2 * (φ : ℂ) * Complex.I) *
                    Complex.exp ((k : ℂ) * ((φ : ℂ) * Complex.I))) := by
                rw [hexp_combine]; ring
            _ = Complex.exp (-2 * (φ : ℂ) * Complex.I) *
                  (n k * (spin2PolarFactorL2 k θ : ℂ) *
                    Complex.exp ((k : ℂ) * ((φ : ℂ) * Complex.I))) := by ring
        rw [hfact] at hsum0
        exact (mul_eq_zero.mp hsum0).resolve_left (Complex.exp_ne_zero _)
      have hfin : (Prod.mk θ ⁻¹' Z).Finite := by
        refine (Set.Finite.of_finite_image (f := e_map) ?_
          (he_inj.mono Set.inter_subset_left)).subset hsub_roots
        exact (P.roots.toFinset.finite_toSet).subset fun z hz => by
          rcases hz with ⟨φ, ⟨_, hφr⟩, rfl⟩; exact hφr
      exact hfin.measure_zero volume
    · have hemp : Prod.mk θ ⁻¹' Z = ∅ := by
        ext φ; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro h; exact hθ h.1.1
      simp [hemp]
  simp [hslice_zero]

end FiniteModeSpin2Harmonics

end TruthMines.StrongCosmicCensorship
