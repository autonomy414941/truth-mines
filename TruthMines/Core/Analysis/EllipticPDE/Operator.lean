/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Second-Order Linear Elliptic Differential Operators

This module defines coordinate-free second-order linear partial differential operators on a
finite-dimensional real inner product space `E`, following Gilbarg and Trudinger,
*Elliptic Partial Differential Equations of Second Order* (Chapter 3, Section 3.1):

`L u(x) = tr(A(x) D²u(x)) + ⟨b(x), ∇u(x)⟩ + c(x) u(x)`.

We adopt Mathlib's positive-Laplacian sign convention so that the operator with principal symbol
`A = id`, drift `b = 0`, and zeroth-order coefficient `c = 0` agrees pointwise with
`InnerProductSpace.laplacian` (`Δ`).

## Main results

* `SecondOrderLinearOperator`: principal symbol `A`, drift `b`, and zeroth-order coefficient `c`.
* `SecondOrderLinearOperator.apply`: coordinate-free evaluation using
  `InnerProductSpace.canonicalCovariantTensor`.
* `laplacianOperator_apply`: exact equality `(laplacianOperator E).apply u x = Δ u x`.
* `SecondOrderLinearOperator.apply_le_zeroOrder_of_isLocalMax`: interior local-maximum inequality
  `L u(x) ≤ c(x) u(x)` at a `C²` local maximum when `A(x)` is symmetric positive semidefinite,
  proved via spectral diagonalization (`LinearMap.IsSymmetric.eigenvectorBasis`) and the
  one-dimensional second-derivative test.
* `SecondOrderLinearOperator.apply_exp_inner` and
  `SecondOrderLinearOperator.apply_exp_neg_norm_sq`: exact evaluations on the exponential barrier
  functions used in the weak maximum principle, global `C⁰` a priori estimate, and Hopf lemma.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Laplacian Metric Set TensorProduct
open scoped InnerProductSpace Topology

namespace TruthMines.Core.Analysis.EllipticPDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A second-order linear partial differential operator in non-divergence form on a real inner
product space `E`:
`L u(x) = tr(A(x) D²u(x)) + D u(x)(b(x)) + c(x) u(x)`. -/
structure SecondOrderLinearOperator (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  /-- Principal symbol `A(x) : E →ₗ[ℝ] E`, corresponding to the coefficient matrix `(a^{ij}(x))`. -/
  A : E → E →ₗ[ℝ] E
  /-- First-order drift vector field `b(x) : E`, corresponding to `(b^i(x))`. -/
  b : E → E
  /-- Zeroth-order coefficient `c(x) : ℝ`. -/
  c : E → ℝ

/-- The standard Laplacian as a second-order linear operator (`A = id`, `b = 0`, `c = 0`). -/
def laplacianOperator (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    SecondOrderLinearOperator E where
  A _ := LinearMap.id
  b _ := 0
  c _ := 0

namespace SecondOrderLinearOperator

/-! ### Ellipticity conditions (Gilbarg–Trudinger, Section 3.1) -/

/-- Symmetry of the principal symbol `A(x)` on `Ω`. -/
def IsSymmetricPrincipalOn (L : SecondOrderLinearOperator E) (Ω : Set E) : Prop :=
  ∀ x ∈ Ω, (L.A x).IsSymmetric

/-- Pointwise ellipticity of `L` at `x`: `A(x)` is symmetric and positive definite. -/
def IsEllipticAt (L : SecondOrderLinearOperator E) (x : E) : Prop :=
  (L.A x).IsSymmetric ∧ ∀ ξ : E, ξ ≠ 0 → 0 < ⟪L.A x ξ, ξ⟫_ℝ

/-- Strict (lower-uniform) ellipticity of `L` on `Ω` with ellipticity constant `lam > 0`:
`A(x)` is symmetric and `lam * ‖ξ‖² ≤ ⟨A(x) ξ, ξ⟩` for all `x ∈ Ω` and `ξ ∈ E`. -/
def IsUniformlyEllipticOn (L : SecondOrderLinearOperator E) (Ω : Set E) (lam : ℝ) : Prop :=
  0 < lam ∧ ∀ x ∈ Ω, (L.A x).IsSymmetric ∧ ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ ⟪L.A x ξ, ξ⟫_ℝ

/-- Upper quadratic-form bound `⟨A(x) ξ, ξ⟩ ≤ Lam * ‖ξ‖²` on `Ω`. Together with
`IsUniformlyEllipticOn`, this gives Gilbarg–Trudinger two-sided uniform ellipticity (`Λ / λ`
bounded). -/
def IsUpperBoundedPrincipalOn (L : SecondOrderLinearOperator E) (Ω : Set E) (Lam : ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ ξ : E, ⟪L.A x ξ, ξ⟫_ℝ ≤ Lam * ‖ξ‖ ^ 2

theorem IsUniformlyEllipticOn.mono {L : SecondOrderLinearOperator E} {Ω Ω' : Set E} {lam : ℝ}
    (h : L.IsUniformlyEllipticOn Ω lam) (hsub : Ω' ⊆ Ω) :
    L.IsUniformlyEllipticOn Ω' lam :=
  ⟨h.1, fun x hx => h.2 x (hsub hx)⟩

theorem IsUniformlyEllipticOn.isSymmetric_at {L : SecondOrderLinearOperator E} {Ω : Set E}
    {lam : ℝ} (h : L.IsUniformlyEllipticOn Ω lam) {x : E} (hx : x ∈ Ω) :
    (L.A x).IsSymmetric :=
  (h.2 x hx).1

theorem IsUniformlyEllipticOn.nonneg_quadratic {L : SecondOrderLinearOperator E} {Ω : Set E}
    {lam : ℝ} (h : L.IsUniformlyEllipticOn Ω lam) {x : E} (hx : x ∈ Ω) (ξ : E) :
    0 ≤ ⟪L.A x ξ, ξ⟫_ℝ :=
  le_trans (mul_nonneg h.1.le (sq_nonneg ‖ξ‖)) ((h.2 x hx).2 ξ)

theorem IsUpperBoundedPrincipalOn.mono {L : SecondOrderLinearOperator E} {Ω Ω' : Set E} {Lam : ℝ}
    (h : L.IsUpperBoundedPrincipalOn Ω Lam) (hsub : Ω' ⊆ Ω) :
    L.IsUpperBoundedPrincipalOn Ω' Lam :=
  fun x hx => h x (hsub hx)

theorem laplacianOperator_isUniformlyEllipticOn (Ω : Set E) :
    (laplacianOperator E).IsUniformlyEllipticOn Ω 1 := by
  refine ⟨zero_lt_one, fun _ _ => ⟨fun _ _ => rfl, fun ξ => ?_⟩⟩
  simp [laplacianOperator]

theorem laplacianOperator_isUpperBoundedPrincipalOn (Ω : Set E) :
    (laplacianOperator E).IsUpperBoundedPrincipalOn Ω 1 := by
  intro _ _ ξ
  simp [laplacianOperator]

/-! ### Smoothness and first derivatives of classical exponential barriers -/

/-- Smoothness of the linear-exponential barrier `x ↦ exp (γ * ⟨e, x⟩)`. -/
theorem contDiff_exp_inner (γ : ℝ) (e : E) :
    ContDiff ℝ 2 (fun x : E => Real.exp (γ * ⟪e, x⟫_ℝ)) := by
  have hlin : ContDiff ℝ 2 (fun x : E => γ * ⟪e, x⟫_ℝ) :=
    contDiff_const.mul (innerSL ℝ e).contDiff
  exact Real.contDiff_exp.comp hlin

/-- First Fréchet derivative of `x ↦ exp (γ * ⟨e, x⟩)`. -/
theorem hasFDerivAt_exp_inner (γ : ℝ) (e x : E) :
    HasFDerivAt (fun y : E => Real.exp (γ * ⟪e, y⟫_ℝ))
      ((γ * Real.exp (γ * ⟪e, x⟫_ℝ)) • innerSL ℝ e) x := by
  have hlin : HasFDerivAt (fun y : E => γ * ⟪e, y⟫_ℝ) (γ • innerSL ℝ e) x :=
    (innerSL ℝ e).hasFDerivAt.const_mul γ
  simpa [smul_smul, mul_comm, mul_left_comm, mul_assoc] using hlin.exp

/-- Smoothness of the radial Gaussian barrier `x ↦ exp (-α * ‖x - y‖²)`. -/
theorem contDiff_exp_neg_norm_sq (α : ℝ) (y : E) :
    ContDiff ℝ 2 (fun x : E => Real.exp (-α * ‖x - y‖ ^ 2)) := by
  have hsq : ContDiff ℝ 2 (fun x : E => ‖x - y‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  exact Real.contDiff_exp.comp (contDiff_const.mul hsq)

/-- First Fréchet derivative of `x ↦ ‖x - y‖²`. -/
theorem hasFDerivAt_norm_sub_sq (y x : E) :
    HasFDerivAt (fun z : E => ‖z - y‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - y)) x := by
  have hsub : HasFDerivAt (fun z : E => z - y) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const y
  convert hsub.norm_sq using 1
  ext w
  simp [two_smul]

/-- First Fréchet derivative of the Hopf barrier `x ↦ exp (-α * ‖x - y‖²)`. -/
theorem hasFDerivAt_exp_neg_norm_sq (α : ℝ) (y x : E) :
    HasFDerivAt (fun z : E => Real.exp (-α * ‖z - y‖ ^ 2))
      ((-2 * α * Real.exp (-α * ‖x - y‖ ^ 2)) • innerSL ℝ (x - y)) x := by
  have h1 : HasFDerivAt (fun z : E => -α * ‖z - y‖ ^ 2)
      ((-2 * α) • innerSL ℝ (x - y)) x := by
    simpa [smul_smul, mul_comm, mul_left_comm, mul_assoc] using
      (hasFDerivAt_norm_sub_sq y x).const_mul (-α)
  simpa [smul_smul, mul_comm, mul_left_comm, mul_assoc] using h1.exp

/-! ### Coordinate-free operator evaluation on finite-dimensional inner product spaces -/

variable [FiniteDimensional ℝ E]

/-- Principal second-order part `tr(A(x) D²u(x))`, defined coordinate-freely via
`InnerProductSpace.canonicalCovariantTensor`. -/
def principalPart (L : SecondOrderLinearOperator E) (u : E → ℝ) (x : E) : ℝ :=
  tensorIteratedFDerivTwo ℝ u x
    (TensorProduct.map (L.A x) LinearMap.id (InnerProductSpace.canonicalCovariantTensor E))

/-- Pointwise evaluation `L u(x) = tr(A(x) D²u(x)) + fderiv ℝ u x (b(x)) + c(x) u(x)`. -/
def apply (L : SecondOrderLinearOperator E) (u : E → ℝ) (x : E) : ℝ :=
  L.principalPart u x + fderiv ℝ u x (L.b x) + L.c x * u x

/-- Expansion of the principal part in any orthonormal basis `v` of `E`. -/
theorem principalPart_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (L : SecondOrderLinearOperator E) (u : E → ℝ) (x : E) (v : OrthonormalBasis ι ℝ E) :
    L.principalPart u x = ∑ i, iteratedFDeriv ℝ 2 u x ![L.A x (v i), v i] := by
  simp [principalPart, InnerProductSpace.canonicalCovariantTensor_eq_sum E v,
    tensorIteratedFDerivTwo_eq_iteratedFDeriv]

/-- Expansion of the principal part in terms of `bilinearIteratedFDerivTwo` and any orthonormal
basis `v` of `E`. -/
theorem principalPart_eq_sum_bilinear_orthonormalBasis {ι : Type*} [Fintype ι]
    (L : SecondOrderLinearOperator E) (u : E → ℝ) (x : E) (v : OrthonormalBasis ι ℝ E) :
    L.principalPart u x = ∑ i, bilinearIteratedFDerivTwo ℝ u x (L.A x (v i)) (v i) := by
  simp [principalPart_eq_sum_orthonormalBasis L u x v, bilinearIteratedFDerivTwo_eq_iteratedFDeriv]

/-- Exact agreement between `laplacianOperator.apply` and Mathlib's `InnerProductSpace.laplacian`. -/
@[simp]
theorem laplacianOperator_apply (u : E → ℝ) (x : E) :
    (laplacianOperator E).apply u x = Δ u x := by
  simp [apply, principalPart, laplacianOperator, Laplacian.laplacian]

@[simp]
theorem principalPart_const (L : SecondOrderLinearOperator E) (k : ℝ) (x : E) :
    L.principalPart (fun _ => k) x = 0 := by
  rw [L.principalPart_eq_sum_orthonormalBasis _ _ (stdOrthonormalBasis ℝ E)]
  simp [iteratedFDeriv_const_of_ne two_ne_zero]

@[simp]
theorem apply_const (L : SecondOrderLinearOperator E) (k : ℝ) (x : E) :
    L.apply (fun _ => k) x = L.c x * k := by
  simp [apply]

theorem principalPart_add (L : SecondOrderLinearOperator E) {u v : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    L.principalPart (u + v) x = L.principalPart u x + L.principalPart v x := by
  simp only [L.principalPart_eq_sum_orthonormalBasis _ _ (stdOrthonormalBasis ℝ E)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_add_apply hu hv]
  rfl

theorem apply_add (L : SecondOrderLinearOperator E) {u v : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    L.apply (u + v) x = L.apply u x + L.apply v x := by
  have hdu : DifferentiableAt ℝ u x := hu.differentiableAt two_ne_zero
  have hdv : DifferentiableAt ℝ v x := hv.differentiableAt two_ne_zero
  simp only [apply, L.principalPart_add hu hv, fderiv_add hdu hdv, add_apply, Pi.add_apply]
  ring

theorem principalPart_neg (L : SecondOrderLinearOperator E) (u : E → ℝ) (x : E) :
    L.principalPart (-u) x = -L.principalPart u x := by
  simp only [L.principalPart_eq_sum_orthonormalBasis _ _ (stdOrthonormalBasis ℝ E)]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [iteratedFDeriv_neg]

theorem apply_neg (L : SecondOrderLinearOperator E) (u : E → ℝ) (x : E) :
    L.apply (-u) x = -L.apply u x := by
  simp only [apply, L.principalPart_neg, fderiv_neg, neg_apply, Pi.neg_apply]
  ring

theorem apply_sub (L : SecondOrderLinearOperator E) {u v : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    L.apply (u - v) x = L.apply u x - L.apply v x := by
  have hv_neg : ContDiffAt ℝ 2 (-v) x := hv.neg
  rw [sub_eq_add_neg, L.apply_add hu hv_neg, L.apply_neg, sub_eq_add_neg]

theorem principalPart_smul (L : SecondOrderLinearOperator E) (a : ℝ) {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) :
    L.principalPart (a • u) x = a * L.principalPart u x := by
  simp only [L.principalPart_eq_sum_orthonormalBasis _ _ (stdOrthonormalBasis ℝ E),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_const_smul_apply hu]
  rfl

theorem apply_smul (L : SecondOrderLinearOperator E) (a : ℝ) {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) :
    L.apply (a • u) x = a * L.apply u x := by
  have hdu : DifferentiableAt ℝ u x := hu.differentiableAt two_ne_zero
  simp only [apply, L.principalPart_smul a hu, fderiv_const_smul hdu, smul_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- Trace upper bound from an upper quadratic-form bound on a linear operator. -/
theorem trace_le_finrank_mul {T : E →ₗ[ℝ] E} {Lam : ℝ}
    (hLam : ∀ ξ : E, ⟪T ξ, ξ⟫_ℝ ≤ Lam * ‖ξ‖ ^ 2) :
    T.trace ℝ E ≤ (Module.finrank ℝ E : ℝ) * Lam := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner T b]
  have hsum : ∑ i, ⟪b i, T (b i)⟫_ℝ ≤ ∑ _i : Fin (Module.finrank ℝ E), Lam := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [real_inner_comm]
    have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
    simpa [hnorm] using hLam (b i)
  simpa using hsum

/-! ### Pointwise interior local-maximum second-derivative test -/

/-- One-dimensional second-derivative test at a local maximum: if `g : ℝ → ℝ` is `C²` at `t₀` and
has a local maximum at `t₀`, then `g''(t₀) ≤ 0`. -/
theorem isLocalMax_deriv_deriv_nonpos {g : ℝ → ℝ} {t₀ : ℝ}
    (hg : ContDiffAt ℝ 2 g t₀) (hmax : IsLocalMax g t₀) :
    deriv (deriv g) t₀ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hd0 : deriv g t₀ = 0 := hmax.deriv_eq_zero
  have hdg : HasDerivAt (deriv g) (deriv (deriv g) t₀) t₀ := by
    have hc1 : ContDiffAt ℝ 1 (deriv g) t₀ := by
      have hf1 : ContDiffAt ℝ 1 (fderiv ℝ g) t₀ :=
        hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      have heq : deriv g = fun t => fderiv ℝ g t 1 := by
        ext t
        rfl
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp t₀ hf1
    exact (hc1.differentiableAt one_ne_zero).hasDerivAt
  have hslope : Tendsto (fun t => (t - t₀)⁻¹ * (deriv g t - deriv g t₀)) (𝓝[>] t₀)
      (𝓝 (deriv (deriv g) t₀)) := by
    have h1 := hdg.tendsto_slope_zero_right
    have h2 : Tendsto (fun t => t - t₀) (𝓝[>] t₀) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun t : ℝ => t - t₀) := continuous_id.sub continuous_const
        have ht0 : t₀ - t₀ = 0 := sub_self t₀
        exact ht0 ▸ (hc.tendsto t₀).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.mpr ht
    have hcomp := h1.comp h2
    refine hcomp.congr fun t => ?_
    simp only [Function.comp_apply, add_sub_cancel]
    ring
  have hev_deriv : ∀ᶠ t in 𝓝[>] t₀, 0 < deriv g t := by
    filter_upwards [hslope.eventually (Ioi_mem_nhds hpos), self_mem_nhdsWithin] with t ht hgt
    have hsub : 0 < t - t₀ := sub_pos.mpr hgt
    rw [hd0, sub_zero] at ht
    nlinarith [inv_pos.mpr hsub]
  have hev_diff : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ g t := by
    filter_upwards [hg.eventually (by simp)] with t ht
    exact ht.differentiableAt two_ne_zero
  have hev_le : ∀ᶠ t in 𝓝 t₀, g t ≤ g t₀ := hmax
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp (hev_diff.and hev_le)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_deriv
  obtain ⟨r', hr'_pos, hr'_sub⟩ := hev_deriv
  let δ := min (r / 2) (r' / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos hr'_pos)
  have hcont : ContinuousOn g (Icc t₀ (t₀ + δ)) := by
    intro t ht
    have hdist : dist t t₀ < r := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have hδr : δ ≤ r / 2 := min_le_left _ _
      linarith [ht.2]
    exact (hr_sub hdist).1.continuousAt.continuousWithinAt
  have hderiv_pos : ∀ t ∈ Ioo t₀ (t₀ + δ), 0 < deriv g t := by
    intro t ht
    have hdist : dist t t₀ < r' := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
      have hδr' : δ ≤ r' / 2 := min_le_right _ _
      linarith [ht.2]
    exact hr'_sub hdist ht.1
  have hmono : StrictMonoOn g (Icc t₀ (t₀ + δ)) :=
    strictMonoOn_of_deriv_pos (convex_Icc t₀ (t₀ + δ)) hcont (by
      intro t ht
      rw [interior_Icc] at ht
      exact hderiv_pos t ht)
  have hlt : g t₀ < g (t₀ + δ) :=
    hmono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
  have hle : g (t₀ + δ) ≤ g t₀ := by
    have hdist : dist (t₀ + δ) t₀ < r := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      have hδr : δ ≤ r / 2 := min_le_left _ _
      linarith
    exact (hr_sub hdist).2
  linarith

omit [FiniteDimensional ℝ E] in
/-- Along any direction `v : E`, the diagonal second derivative of a `C²` function at a local
maximum is nonpositive: `iteratedFDeriv ℝ 2 u x ![v, v] ≤ 0`. -/
theorem isLocalMax_iteratedFDeriv_two_diag_nonpos {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hmax : IsLocalMax u x) (v : E) :
    iteratedFDeriv ℝ 2 u x ![v, v] ≤ 0 := by
  let γ : ℝ → E := fun t => x + t • v
  let g : ℝ → ℝ := u ∘ γ
  have hγ_cd : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ0 : γ 0 = x := by simp [γ]
  have hu' : ContDiffAt ℝ 2 u (γ 0) := by rwa [hγ0]
  have hg_cd : ContDiffAt ℝ 2 g 0 := hu'.comp 0 hγ_cd.contDiffAt
  have hg_max : IsLocalMax g 0 := by
    have hcont : ContinuousAt γ 0 := hγ_cd.continuous.continuousAt
    exact hcont.eventually (hγ0 ▸ hmax)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t => by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hderiv_ev : deriv g =ᶠ[𝓝 (0 : ℝ)] fun t => fderiv ℝ u (γ t) v := by
    have hcont : ContinuousAt γ 0 := hγ_cd.continuous.continuousAt
    have hdiff_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y := by
      filter_upwards [hu.eventually (by simp)] with y hy
      exact hy.differentiableAt two_ne_zero
    filter_upwards [hcont.eventually (hγ0 ▸ hdiff_ev)] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).deriv
  have hderiv2 : deriv (deriv g) 0 = iteratedFDeriv ℝ 2 u x ![v, v] := by
    rw [hderiv_ev.deriv_eq]
    have hf1 : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
    have hf1' : DifferentiableAt ℝ (fderiv ℝ u) (γ 0) := by rwa [hγ0]
    have hcomp := hf1'.hasFDerivAt.comp_hasDerivAt 0 (hγ_deriv 0)
    have heval := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 hcomp
    have hval : deriv (fun t => fderiv ℝ u (γ t) v) 0 = (fderiv ℝ (fderiv ℝ u) (γ 0) v) v :=
      heval.deriv
    rw [hval, hγ0, ← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
    rfl
  rw [← hderiv2]
  exact isLocalMax_deriv_deriv_nonpos hg_cd hg_max

/-- At a `C²` local maximum `x`, if `A(x)` is symmetric positive semidefinite, then the principal
part `tr(A(x) D²u(x))` is nonpositive. -/
theorem principalPart_nonpos_of_isLocalMax (L : SecondOrderLinearOperator E) {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hmax : IsLocalMax u x)
    (hsym : (L.A x).IsSymmetric) (hpsd : ∀ ξ : E, 0 ≤ ⟪L.A x ξ, ξ⟫_ℝ) :
    L.principalPart u x ≤ 0 := by
  let b := hsym.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  rw [L.principalPart_eq_sum_orthonormalBasis u x b]
  refine Finset.sum_nonpos fun i _ => ?_
  have heig : L.A x (b i) = (hsym.eigenvalues rfl i) • b i := hsym.apply_eigenvectorBasis rfl i
  have heig_nonneg : 0 ≤ hsym.eigenvalues rfl i := by
    have h0 := hpsd (b i)
    have hnorm : ⟪b i, b i⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]
      norm_num
    rw [heig, real_inner_smul_left, hnorm, mul_one] at h0
    exact h0
  have hcurv : iteratedFDeriv ℝ 2 u x ![b i, b i] ≤ 0 :=
    isLocalMax_iteratedFDeriv_two_diag_nonpos hu hmax (b i)
  have hlin : iteratedFDeriv ℝ 2 u x ![L.A x (b i), b i] =
      hsym.eigenvalues rfl i * iteratedFDeriv ℝ 2 u x ![b i, b i] := by
    rw [heig, ← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, map_smul,
      LinearMap.smul_apply, smul_eq_mul, bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
  rw [hlin]
  exact mul_nonpos_of_nonneg_of_nonpos heig_nonneg hcurv

/-- Pointwise interior local-maximum inequality (Gilbarg–Trudinger, Section 3.1): at any `C²`
local maximum `x` where `A(x)` is symmetric positive semidefinite, `L u(x) ≤ c(x) u(x)`. -/
theorem apply_le_zeroOrder_of_isLocalMax (L : SecondOrderLinearOperator E) {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hmax : IsLocalMax u x)
    (hsym : (L.A x).IsSymmetric) (hpsd : ∀ ξ : E, 0 ≤ ⟪L.A x ξ, ξ⟫_ℝ) :
    L.apply u x ≤ L.c x * u x := by
  have hpr : L.principalPart u x ≤ 0 := L.principalPart_nonpos_of_isLocalMax hu hmax hsym hpsd
  have hfd : fderiv ℝ u x = 0 := hmax.fderiv_eq_zero
  simp only [apply, hfd, zero_apply, add_zero]
  linarith

/-- Dual pointwise interior local-minimum inequality: at any `C²` local minimum `x` where `A(x)`
is symmetric positive semidefinite, `c(x) u(x) ≤ L u(x)`. -/
theorem zeroOrder_le_apply_of_isLocalMin (L : SecondOrderLinearOperator E) {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hmin : IsLocalMin u x)
    (hsym : (L.A x).IsSymmetric) (hpsd : ∀ ξ : E, 0 ≤ ⟪L.A x ξ, ξ⟫_ℝ) :
    L.c x * u x ≤ L.apply u x := by
  have hu' : ContDiffAt ℝ 2 (-u) x := hu.neg
  have hmax : IsLocalMax (-u) x := hmin.neg
  have h := L.apply_le_zeroOrder_of_isLocalMax hu' hmax hsym hpsd
  rw [L.apply_neg] at h
  simp only [Pi.neg_apply] at h
  linarith

/-! ### Exact operator evaluations on classical exponential barriers -/

/-- Exact evaluation of `L` on the exponential barrier `x ↦ exp (γ * ⟨e, x⟩)` when `A(x)` is
symmetric. -/
theorem apply_exp_inner (L : SecondOrderLinearOperator E) (γ : ℝ) (e x : E)
    (hsym : (L.A x).IsSymmetric) :
    L.apply (fun y => Real.exp (γ * ⟪e, y⟫_ℝ)) x =
      Real.exp (γ * ⟪e, x⟫_ℝ) * (γ ^ 2 * ⟪L.A x e, e⟫_ℝ + γ * ⟪e, L.b x⟫_ℝ + L.c x) := by
  let f : E → ℝ := fun y => Real.exp (γ * ⟪e, y⟫_ℝ)
  have hf1 : fderiv ℝ f = fun y => (γ * f y) • innerSL ℝ e := by
    ext y h
    rw [(hasFDerivAt_exp_inner γ e y).fderiv]
  have hf2 : HasFDerivAt (fderiv ℝ f)
      (((γ * (γ * f x)) • innerSL ℝ e).smulRight (innerSL ℝ e)) x := by
    rw [hf1]
    have hcoeff : HasFDerivAt (fun y => γ * f y) ((γ * (γ * f x)) • innerSL ℝ e) x := by
      simpa [smul_smul] using (hasFDerivAt_exp_inner γ e x).const_mul γ
    exact hcoeff.smul_const (innerSL ℝ e)
  let b := stdOrthonormalBasis ℝ E
  have hpr : L.principalPart f x = γ ^ 2 * f x * ⟪L.A x e, e⟫_ℝ := by
    rw [L.principalPart_eq_sum_bilinear_orthonormalBasis f x b]
    have hterm : ∀ i, bilinearIteratedFDerivTwo ℝ f x (L.A x (b i)) (b i) =
        γ ^ 2 * f x * (⟪L.A x e, b i⟫_ℝ * ⟪b i, e⟫_ℝ) := by
      intro i
      change (fderiv ℝ (fderiv ℝ f) x (L.A x (b i))) (b i) = _
      rw [hf2.fderiv]
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
        innerSL_apply_apply, smul_eq_mul]
      have hsym_i : ⟪e, L.A x (b i)⟫_ℝ = ⟪L.A x e, b i⟫_ℝ := by
        rw [real_inner_comm, hsym (b i) e, real_inner_comm]
      rw [hsym_i, real_inner_comm e (b i)]
      ring
    simp_rw [hterm, ← Finset.mul_sum, b.sum_inner_mul_inner (L.A x e) e]
  have hfd : fderiv ℝ f x (L.b x) = γ * f x * ⟪e, L.b x⟫_ℝ := by
    rw [hf1]
    simp [innerSL_apply_apply]
  change L.principalPart f x + fderiv ℝ f x (L.b x) + L.c x * f x = _
  rw [hpr, hfd]
  ring

/-- Exact evaluation of `L` on the Hopf radial barrier `x ↦ exp (-α * ‖x - y‖²)` when `A(x)` is
symmetric (Gilbarg–Trudinger, Lemma 3.4, eq. (3.8)). -/
theorem apply_exp_neg_norm_sq (L : SecondOrderLinearOperator E) (α : ℝ) (y x : E)
    (hsym : (L.A x).IsSymmetric) :
    L.apply (fun z => Real.exp (-α * ‖z - y‖ ^ 2)) x =
      Real.exp (-α * ‖x - y‖ ^ 2) *
        (4 * α ^ 2 * ⟪L.A x (x - y), x - y⟫_ℝ -
          2 * α * ((L.A x).trace ℝ E + ⟪x - y, L.b x⟫_ℝ) + L.c x) := by
  let v : E → ℝ := fun z => Real.exp (-α * ‖z - y‖ ^ 2)
  let I : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hI : ∀ a b : E, I a b = ⟪a, b⟫_ℝ := fun _ _ => rfl
  have hv1 : fderiv ℝ v = fun z => (-2 * α * v z) • I (z - y) := by
    ext z h
    rw [(hasFDerivAt_exp_neg_norm_sq α y z).fderiv]
  have hcoeff : HasFDerivAt (fun z => -2 * α * v z)
      ((4 * α ^ 2 * v x) • I (x - y)) x := by
    have h := (hasFDerivAt_exp_neg_norm_sq α y x).const_mul (-2 * α)
    convert h using 1
    ext hvec
    simp only [smul_apply, smul_eq_mul, hI, innerSL_apply_apply, v]
    ring
  have hlin : HasFDerivAt (fun z : E => I (z - y)) I x := by
    have hsub : HasFDerivAt (fun z : E => z - y) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const y
    exact I.hasFDerivAt.comp x hsub
  have hv2 : HasFDerivAt (fderiv ℝ v)
      ((-2 * α * v x) • I +
        ((4 * α ^ 2 * v x) • I (x - y)).smulRight (I (x - y))) x := by
    rw [hv1]
    exact hcoeff.smul hlin
  let b := stdOrthonormalBasis ℝ E
  have hpr : L.principalPart v x =
      v x * (4 * α ^ 2 * ⟪L.A x (x - y), x - y⟫_ℝ - 2 * α * (L.A x).trace ℝ E) := by
    rw [L.principalPart_eq_sum_bilinear_orthonormalBasis v x b]
    have hterm : ∀ i, bilinearIteratedFDerivTwo ℝ v x (L.A x (b i)) (b i) =
        v x * (4 * α ^ 2 * (⟪L.A x (x - y), b i⟫_ℝ * ⟪b i, x - y⟫_ℝ) -
          2 * α * ⟪b i, L.A x (b i)⟫_ℝ) := by
      intro i
      change (fderiv ℝ (fderiv ℝ v) x (L.A x (b i))) (b i) = _
      rw [hv2.fderiv]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, hI, smul_eq_mul]
      have hsym_i : ⟪x - y, L.A x (b i)⟫_ℝ = ⟪L.A x (x - y), b i⟫_ℝ := by
        rw [real_inner_comm, hsym (b i) (x - y), real_inner_comm]
      rw [hsym_i, real_inner_comm (x - y) (b i), real_inner_comm (L.A x (b i)) (b i)]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      b.sum_inner_mul_inner (L.A x (x - y)) (x - y), ← LinearMap.trace_eq_sum_inner (L.A x) b]
  have hfd : fderiv ℝ v x (L.b x) = -2 * α * v x * ⟪x - y, L.b x⟫_ℝ := by
    rw [hv1]
    simp only [smul_apply, hI, smul_eq_mul]
  change L.principalPart v x + fderiv ℝ v x (L.b x) + L.c x * v x = _
  rw [hpr, hfd]
  ring

end SecondOrderLinearOperator

end TruthMines.Core.Analysis.EllipticPDE
