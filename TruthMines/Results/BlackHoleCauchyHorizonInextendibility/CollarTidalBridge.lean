module

public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.SphericalCollarChart
public import TruthMines.Core.Geometry.Lorentzian.LoweredRiemann
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinate-Free 4D Null Tidal Shear Propagation and Collar Koszul–Riemann Bridge

Connects the smooth double-null chart frame `(E₄_field, E₁_field, E₂_field)` of
`SphericalCollarChart.lean` to the intrinsic second fundamental form `H.χ_incoming` and the
Riemann tidal scalar `psi_tf` in `SphericalSpin2CauchyHorizon4`:

1. Coordinate-free 4D unpolarized null tidal shear propagation (`unpolarized_tidal_shear_propagation4`
   and linear-reparameterization `unpolarized_tidal_shear_propagation4_scaled`), proved directly from
   `TruthMines.Core.Geometry.Lorentzian.CurvatureTensor` with zero legacy dependencies.
2. Pair-exchange symmetry of `CurvatureOperator.loweredRiemann` and exact sign bridge
   `psiAlphaTf4 = -psi_tf` at every point `q = H.Φ u v ϑ`.
3. Koszul + `flow_bv` Clairaut identification `g(∇_{∂_A} E₄_field, ∂_B) = H.χ_incoming u v ϑ w_A w_B`,
   Gram–Schmidt expansion of `chiScreen4`, `trChi4`, and `Ω² ω_spin` (using `g(∂_2, E₂_field) = 0`),
   and uniform bounds on `[u₁', u₂'] × [v₁, 0) × K_ang`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle FiberBundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators

namespace TruthMines.Results.BlackHoleCauchyHorizonInextendibility

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ChartFrame
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.AsymptoticallyKasnerInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₂" => 𝓘(ℝ, Vec2)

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

/-- Null tidal curvature matrix `α_{AB}(p) = g(R(e₄, E_A) e₄, E_B)(p)`. -/
def alphaTidal4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (ht : D.torsion = 0)
    (e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) (A B : Fin 2) (p : M) : ℝ :=
  g.form p (curvatureTensor D hs ht p (e₄ p) (screenField4 E₁ E₂ A p) (e₄ p))
    (screenField4 E₁ E₂ B p)

/-- Complex trace-free tidal curvature scalar
`Ψ_α^{tf}(p) = (1/2)(α₁₁ - α₂₂) + i · (1/2)(α₁₂ + α₂₁)`. -/
def psiAlphaTf4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (ht : D.torsion = 0)
    (e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M) (p : M) : ℂ :=
  ⟨(1 / 2 : ℝ) * (alphaTidal4 g D hs ht e₄ E₁ E₂ 0 0 p - alphaTidal4 g D hs ht e₄ E₁ E₂ 1 1 p),
   (1 / 2 : ℝ) * (alphaTidal4 g D hs ht e₄ E₁ E₂ 0 1 p + alphaTidal4 g D hs ht e₄ E₁ E₂ 1 0 p)⟩

lemma nullPerp_decomp4 (g : LorentzianMetric I₄ M) (p : M)
    {k e₁ e₂ v : TangentSpace I₄ p}
    (hk_ne : k ≠ 0)
    (hk_null : g.form p k k = 0)
    (hke₁ : g.form p k e₁ = 0) (hke₂ : g.form p k e₂ = 0)
    (he₁ : g.form p e₁ e₁ = 1) (he₂ : g.form p e₂ e₂ = 1)
    (he₁₂ : g.form p e₁ e₂ = 0)
    (hv : g.form p k v = 0) :
    ∃ c₀ : ℝ, v = c₀ • k + g.form p v e₁ • e₁ + g.form p v e₂ • e₂ := by
  let T_p := TangentSpace I₄ p
  have hfin_T : Module.finrank ℝ T_p = 4 := by
    change Module.finrank ℝ Vec4 = 4
    simp [Vec4]
  let φ : T_p →ₗ[ℝ] ℝ := (g.form p k).toLinearMap
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hzero : g.form p k = 0 := by
      ext w; exact LinearMap.congr_fun h0 w
    have hk0 : g.form p 0 = 0 := map_zero (g.form p)
    exact hk_ne (g.nondegenerate p (hzero.trans hk0.symm))
  have hrange_top : LinearMap.range φ = ⊤ := by
    have hex : ∃ w : T_p, φ w ≠ 0 := by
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
  let F : Fin 3 → T_p := ![k, e₁, e₂]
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
    intro j; fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
  let S : Submodule ℝ T_p := Submodule.span ℝ (Set.range F)
  have hS_le : S ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j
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

theorem tidal_riccati_component4 (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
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
    let Ω_rot : Fin 2 → Fin 2 → ℝ := fun C₁ C₂ =>
      g.form p (along D e₄ (screenField4 E₁ E₂ C₁) p) (screenField4 E₁ E₂ C₂ p)
    scalarRate4 (chiScreen4 g D e₄ E₁ E₂ A B) p (e₄ p) +
      (chiScreen4 g D e₄ E₁ E₂ A 0 p * chiScreen4 g D e₄ E₁ E₂ 0 B p +
       chiScreen4 g D e₄ E₁ E₂ A 1 p * chiScreen4 g D e₄ E₁ E₂ 1 B p) -
      (Ω_rot A 0 * chiScreen4 g D e₄ E₁ E₂ 0 B p + Ω_rot A 1 * chiScreen4 g D e₄ E₁ E₂ 1 B p +
       chiScreen4 g D e₄ E₁ E₂ A 0 p * Ω_rot B 0 + chiScreen4 g D e₄ E₁ E₂ A 1 p * Ω_rot B 1) =
    alphaTidal4 g D hs ht e₄ E₁ E₂ A B p := by
  intro Ω_rot
  let EA := screenField4 E₁ E₂ A
  let EB := screenField4 E₁ E₂ B
  have hEA : SmoothTangentFieldOn4 U EA := by fin_cases A <;> assumption
  have hEB : SmoothTangentFieldOn4 U EB := by fin_cases B <;> assumption
  have horthA : ∀ q ∈ U, g.form q (e₄ q) (EA q) = 0 := by fin_cases A <;> assumption
  have horthB : ∀ q ∈ U, g.form q (e₄ q) (EB q) = 0 := by fin_cases B <;> assumption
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

/-- Scaled-velocity `HasDerivAt` form of 4D unpolarized null tidal shear propagation along any
smooth curve `σ : ℝ → M` with `curveVelocity σ v₀ = s_scale • e₄ (σ v₀)`. -/
theorem hasDerivAt_psiChi4_along_scaled_null (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    {U : Set M} (hU : IsOpen U) {v₀ s_scale : ℝ} {σ : ℝ → M}
    {e₄ E₁ E₂ : PseudoRiemannianMetric.TangentField I₄ M}
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ σ v₀)
    (hp : σ v₀ ∈ U) (hvel : curveVelocity (I := I₄) σ v₀ = s_scale • e₄ (σ v₀))
    (he₄ : SmoothTangentFieldOn4 U e₄)
    (hE₁ : SmoothTangentFieldOn4 U E₁)
    (hE₂ : SmoothTangentFieldOn4 U E₂)
    (he₄_ne : e₄ (σ v₀) ≠ 0)
    (hnull : ∀ q ∈ U, g.form q (e₄ q) (e₄ q) = 0)
    (horth₁ : ∀ q ∈ U, g.form q (e₄ q) (E₁ q) = 0)
    (horth₂ : ∀ q ∈ U, g.form q (e₄ q) (E₂ q) = 0)
    (hnorm₁ : ∀ q ∈ U, g.form q (E₁ q) (E₁ q) = 1)
    (hnorm₂ : ∀ q ∈ U, g.form q (E₂ q) (E₂ q) = 1)
    (horth₁₂ : ∀ q ∈ U, g.form q (E₁ q) (E₂ q) = 0)
    (hgeod : ∀ q ∈ U, along D e₄ e₄ q = 0)
    (hinteg : g.form (σ v₀) (e₄ (σ v₀)) (VectorField.mlieBracket I₄ E₁ E₂ (σ v₀)) = 0) :
    let p := σ v₀
    HasDerivAt (fun v => psiChi4 g D e₄ E₁ E₂ (σ v))
      ((s_scale : ℂ) * psiAlphaTf4 g D hs ht e₄ E₁ E₂ p -
       (s_scale : ℂ) * ((trChi4 g D e₄ E₁ E₂ p : ℂ) +
         2 * Complex.I * (omegaSpin4 g D e₄ E₁ E₂ p : ℂ)) *
         psiChi4 g D e₄ E₁ E₂ p) v₀ := by
  intro p
  have hchi_md : ∀ A B : Fin 2, MDifferentiableAt I₄ 𝓘(ℝ, ℝ) (chiScreen4 g D e₄ E₁ E₂ A B) p := by
    intro A B
    let EA := screenField4 E₁ E₂ A
    let EB := screenField4 E₁ E₂ B
    have hEA : SmoothTangentFieldOn4 U EA := by fin_cases A <;> assumption
    have hEB : SmoothTangentFieldOn4 U EB := by fin_cases B <;> assumption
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
  have hσ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ σ v₀ := hσ.mdifferentiableAt (by simp)
  have hchain : ∀ A B : Fin 2,
      HasDerivAt (fun v => chiScreen4 g D e₄ E₁ E₂ A B (σ v))
        (s_scale * scalarRate4 (chiScreen4 g D e₄ E₁ E₂ A B) p (e₄ p)) v₀ := by
    intro A B
    have hcomp : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        ((chiScreen4 g D e₄ E₁ E₂ A B) ∘ σ) v₀ := (hchi_md A B).comp v₀ hσ_md
    have hdf_map := mfderiv_comp v₀ (hchi_md A B) hσ_md
    let one_s : TangentSpace 𝓘(ℝ, ℝ) v₀ := (1 : ℝ)
    have hdf : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((chiScreen4 g D e₄ E₁ E₂ A B) ∘ σ) v₀ one_s : ℝ) =
        s_scale * scalarRate4 (chiScreen4 g D e₄ E₁ E₂ A B) p (e₄ p) := by
      have happ := congrArg (fun L => L one_s) hdf_map
      change _ = mfderiv I₄ 𝓘(ℝ, ℝ) (chiScreen4 g D e₄ E₁ E₂ A B) p
          (curveVelocity (I := I₄) σ v₀) at happ
      rw [hvel, map_smul] at happ
      exact happ
    have hdiff : DifferentiableAt ℝ ((chiScreen4 g D e₄ E₁ E₂ A B) ∘ σ) v₀ :=
      mdifferentiableAt_iff_differentiableAt.mp hcomp
    have hhd := hdiff.hasDerivAt
    have hmf_eq : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((chiScreen4 g D e₄ E₁ E₂ A B) ∘ σ) v₀ one_s : ℝ) =
        deriv ((chiScreen4 g D e₄ E₁ E₂ A B) ∘ σ) v₀ := by
      rw [mfderiv_eq_fderiv]
      have hfd := hhd.hasFDerivAt.fderiv
      change fderiv ℝ ((chiScreen4 g D e₄ E₁ E₂ A B) ∘ σ) v₀ (1 : ℝ) = _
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
  have hR00 := tidal_riccati_component4 g D hs hc ht hU hp he₄ hE₁ hE₂ he₄_ne hnull horth₁ horth₂
    hnorm₁ hnorm₂ horth₁₂ hgeod 0 0
  have hR11 := tidal_riccati_component4 g D hs hc ht hU hp he₄ hE₁ hE₂ he₄_ne hnull horth₁ horth₂
    hnorm₁ hnorm₂ horth₁₂ hgeod 1 1
  have hR01 := tidal_riccati_component4 g D hs hc ht hU hp he₄ hE₁ hE₂ he₄_ne hnull horth₁ horth₂
    hnorm₁ hnorm₂ horth₁₂ hgeod 0 1
  have hR10 := tidal_riccati_component4 g D hs hc ht hU hp he₄ hE₁ hE₂ he₄_ne hnull horth₁ horth₂
    hnorm₁ hnorm₂ horth₁₂ hgeod 1 0
  dsimp only [screenField4] at hR00 hR11 hR01 hR10
  rw [hΩ00] at hR00 hR01 hR10
  rw [hΩ11, hΩ10] at hR11 hR01 hR10
  let d00 : ℝ := scalarRate4 (chiScreen4 g D e₄ E₁ E₂ 0 0) p (e₄ p)
  let d11 : ℝ := scalarRate4 (chiScreen4 g D e₄ E₁ E₂ 1 1) p (e₄ p)
  let d01 : ℝ := scalarRate4 (chiScreen4 g D e₄ E₁ E₂ 0 1) p (e₄ p)
  let d10 : ℝ := scalarRate4 (chiScreen4 g D e₄ E₁ E₂ 1 0) p (e₄ p)
  have hd_re : HasDerivAt (fun v => chiHat11_4 g D e₄ E₁ E₂ (σ v))
      ((1 / 2 : ℝ) * (s_scale * d00 - s_scale * d11)) v₀ := by
    unfold chiHat11_4
    exact ((hchain 0 0).sub (hchain 1 1)).const_mul (1 / 2 : ℝ)
  have hd_im : HasDerivAt (fun v => chiHat12_4 g D e₄ E₁ E₂ (σ v))
      ((1 / 2 : ℝ) * (s_scale * d01 + s_scale * d10)) v₀ := by
    unfold chiHat12_4
    exact ((hchain 0 1).add (hchain 1 0)).const_mul (1 / 2 : ℝ)
  have heq : (fun v => psiChi4 g D e₄ E₁ E₂ (σ v)) =
      fun v => (chiHat11_4 g D e₄ E₁ E₂ (σ v) : ℂ) +
        (chiHat12_4 g D e₄ E₁ E₂ (σ v) : ℂ) * Complex.I := by
    funext v
    apply Complex.ext <;> simp [psiChi4]
  rw [heq]
  refine ((hd_re.ofReal_comp).add (hd_im.ofReal_comp.mul_const Complex.I)).congr_deriv ?_
  unfold psiChi4 psiAlphaTf4 trChi4 chiHat11_4 chiHat12_4 omegaSpin4 at *
  dsimp only [p] at *
  change d00 + _ - _ = _ at hR00
  change d11 + _ - _ = _ at hR11
  change d01 + _ - _ = _ at hR01
  change d10 + _ - _ = _ at hR10
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, hchi_symm] at hR00 hR11 ⊢
    linear_combination (s_scale / 2) * hR00 - (s_scale / 2) * hR11
  · simp only [Complex.add_re, Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, hchi_symm] at hR01 hR10 ⊢
    linear_combination (s_scale / 2) * hR01 + (s_scale / 2) * hR10

end NullTidalPropagation

/-! ## Section 2: Pair-Exchange Symmetry of `loweredRiemann` and Collar Tidal Sign Bridge -/

section LoweredRiemannBridge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]

lemma loweredRiemann_exchange_pairs
    (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U)
    (ht : D.torsion = 0)
    (hc : g.Compatible D)
    (p : M) (a b c d : TangentSpace I₄ p) :
    (loweredRiemann g D hs ht p).eval a b c d =
      (loweredRiemann g D hs ht p).eval c d a b := by
  let F := (loweredRiemann g D hs ht p).eval
  have hfirst : ∀ u v w z, F u v w z = -F v u w z := by
    intro u v w z
    have h : curvatureTensor D hs ht p u v w = -curvatureTensor D hs ht p v u w :=
      curvature_skew D (extend Vec4 u) (extend Vec4 v) (extend Vec4 w) p
    simp [F, loweredRiemann_eval, h, map_neg, neg_apply]
  have hlast : ∀ u v w z, F u v w z = -F u v z w :=
    curvatureTensor_metric_skew g D hc hs ht p
  have hcycle : ∀ u v w z, F u v w z + F v w u z + F w u v z = 0 := by
    intro u v w z
    have h := congrArg (fun x => g.form p x z) (curvatureTensor_bianchi D hs ht p u v w)
    simpa [F, loweredRiemann_eval, map_add, add_apply] using h
  have rev : ∀ u v w z, F v u z w = F u v w z := fun u v w z => by
    rw [hfirst v u z w, hlast u v z w, neg_neg]
  have e₁ := hcycle a b c d
  have e₂ := hcycle a c d b
  have e₃ := hcycle b c d a
  have e₄ := hcycle a d b c
  rw [rev a c d b] at e₁
  rw [rev a d b c] at e₂
  rw [hlast b c d a, hlast c d b a, hlast d b c a] at e₃
  rw [rev a b c d] at e₄
  change F a b c d = F c d a b
  linarith only [e₁, e₂, e₃, e₄]

lemma psiAlphaTf4_collar_eq_neg_psi_tf
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric I₂ S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {u v : ℝ} {ϑ : S2}
    (hu : u ∈ Set.Ioo H.u_min H.u_f) (hv : v ∈ Set.Ioo (-H.δ₀) 0)
    (hϑ : ϑ ∈ (H.e_chart i).source) :
    let q := H.Φ u v ϑ
    let dv_vec := curveVelocity (I := I₄) (fun s => H.Φ u s ϑ) v
    let ι_tan := mfderiv I₂ I₄ (fun z => H.Φ u v z) ϑ
    let L_vec := dv_vec + ι_tan (H.b_v u v ϑ)
    let E₄ := (H.Ω_sq u v ϑ)⁻¹ • L_vec
    let gs := gramSchmidtScreenBasis2 (H.γ_screen u v) (H.e_chart i) ϑ
    let E₁ := ι_tan gs.1
    let E₂ := ι_tan gs.2
    let R_eval := (loweredRiemann g.toPseudoRiemannianMetric
      H.C_LC H.hreg_LC H.htorsion_LC q).eval
    let R₁₁ : ℝ := R_eval E₄ E₁ E₄ E₁
    let R₂₂ : ℝ := R_eval E₄ E₂ E₄ E₂
    let R₁₂ : ℝ := R_eval E₄ E₁ E₄ E₂
    let psi_tf : ℂ := ((-(1 / 2 : ℝ) * (R₁₁ - R₂₂) : ℝ) : ℂ) - Complex.I * (R₁₂ : ℂ)
    psiAlphaTf4 g H.C_LC H.hreg_LC H.htorsion_LC
      (E₄_field H i) (E₁_field H i) (E₂_field H i) q = -psi_tf := by
  intro q dv_vec ι_tan L_vec E₄ gs E₁ E₂ R_eval R₁₁ R₂₂ R₁₂ psi_tf
  obtain ⟨_, hE4_eq, hE1_eq, hE2_eq⟩ := frame_eq_statement_at_Φ H i hu hv hϑ
  have h21 : R_eval E₄ E₂ E₄ E₁ = R₁₂ :=
    loweredRiemann_exchange_pairs g.toPseudoRiemannianMetric
      H.C_LC H.hreg_LC H.htorsion_LC H.hcompat_LC q E₄ E₂ E₄ E₁
  have hα00 : alphaTidal4 g H.C_LC H.hreg_LC H.htorsion_LC
      (E₄_field H i) (E₁_field H i) (E₂_field H i) 0 0 q = R₁₁ := by
    unfold alphaTidal4
    dsimp [screenField4, R₁₁, R_eval, q, E₄, L_vec, E₁, dv_vec, ι_tan, gs] at hE4_eq hE1_eq ⊢
    rw [hE4_eq, hE1_eq]
  have hα11 : alphaTidal4 g H.C_LC H.hreg_LC H.htorsion_LC
      (E₄_field H i) (E₁_field H i) (E₂_field H i) 1 1 q = R₂₂ := by
    unfold alphaTidal4
    dsimp [screenField4, R₂₂, R_eval, q, E₄, L_vec, E₂, dv_vec, ι_tan, gs] at hE4_eq hE2_eq ⊢
    rw [hE4_eq, hE2_eq]
  have hα01 : alphaTidal4 g H.C_LC H.hreg_LC H.htorsion_LC
      (E₄_field H i) (E₁_field H i) (E₂_field H i) 0 1 q = R₁₂ := by
    unfold alphaTidal4
    dsimp [screenField4, R₁₂, R_eval, q, E₄, L_vec, E₁, E₂, dv_vec, ι_tan, gs] at hE4_eq hE1_eq hE2_eq ⊢
    rw [hE4_eq, hE1_eq, hE2_eq]
  have hα10 : alphaTidal4 g H.C_LC H.hreg_LC H.htorsion_LC
      (E₄_field H i) (E₁_field H i) (E₂_field H i) 1 0 q = R₁₂ := by
    unfold alphaTidal4
    dsimp [screenField4, q, E₄, L_vec, E₁, E₂, dv_vec, ι_tan, gs] at hE4_eq hE1_eq hE2_eq ⊢
    rw [hE4_eq, hE1_eq, hE2_eq]
    exact h21
  unfold psiAlphaTf4
  rw [hα00, hα11, hα01, hα10]
  dsimp [psi_tf]
  refine Complex.ext ?_ ?_
  · simp
  · simp; ring

end LoweredRiemannBridge

/-! ## Section 3: Koszul & Clairaut Identification of `chiScreen4` with `H.χ_incoming` -/

section CollarShearBridge

/-- Clairaut mixed-partial lemma on `ℝ × Vec2 → Vec2`: if `ψ` is `C^∞` at `(v₀, y₀)`, then
`s ↦ fderiv ℝ (fun y' => ψ (s, y')) y₀ e_vec` has derivative
`fderiv ℝ (fun y' => deriv (fun τ => ψ (τ, y')) v₀) y₀ e_vec` at `s = v₀`. -/
lemma hasDerivAt_fderiv_snd_of_contDiffAt
    {ψ : ℝ × Vec2 → Vec2} {v₀ : ℝ} {y₀ e_vec : Vec2}
    (hψ : ContDiffAt ℝ (⊤ : ℕ∞) ψ (v₀, y₀)) :
    HasDerivAt (fun s => fderiv ℝ (fun y' => ψ (s, y')) y₀ e_vec)
      (fderiv ℝ (fun y' => deriv (fun τ => ψ (τ, y')) v₀) y₀ e_vec) v₀ := by
  obtain ⟨U₀, hU₀_nhds, hψ_U₀⟩ := hψ.contDiffOn (m := 2) (by simp) (by simp)
  obtain ⟨U, hU_sub, hU_open, hvy_U⟩ := mem_nhds_iff.mp hU₀_nhds
  have hψ_U : ContDiffOn ℝ 2 ψ U := hψ_U₀.mono hU_sub
  have hψ2 : ContDiffAt ℝ 2 ψ (v₀, y₀) := (hψ_U (v₀, y₀) hvy_U).contDiffAt (hU_open.mem_nhds hvy_U)
  let inR : Vec2 →L[ℝ] ℝ × Vec2 := ContinuousLinearMap.inr ℝ ℝ Vec2
  have h_snd_eq : ∀ᶠ s in 𝓝 v₀,
      fderiv ℝ (fun y' => ψ (s, y')) y₀ e_vec = fderiv ℝ ψ (s, y₀) (0, e_vec) := by
    have hpre : (fun s : ℝ => (s, y₀)) ⁻¹' U ∈ 𝓝 v₀ :=
      (continuous_id.prodMk continuous_const).continuousAt (hU_open.mem_nhds hvy_U)
    filter_upwards [hpre] with s hs
    have hd_s : DifferentiableAt ℝ ψ (s, y₀) :=
      ((hψ_U (s, y₀) hs).contDiffAt (hU_open.mem_nhds hs)).differentiableAt (by decide)
    have hmap : HasFDerivAt (fun y' : Vec2 => (s, y')) inR y₀ :=
      (hasFDerivAt_const s y₀).prodMk (hasFDerivAt_id y₀)
    have hcomp := hd_s.hasFDerivAt.comp y₀ hmap
    change HasFDerivAt (fun y' => ψ (s, y')) _ y₀ at hcomp
    rw [hcomp.fderiv]
    rfl
  have h_fst_eq : ∀ᶠ y' in 𝓝 y₀,
      deriv (fun τ => ψ (τ, y')) v₀ = fderiv ℝ ψ (v₀, y') (1, 0) := by
    have hpre : (fun y' : Vec2 => (v₀, y')) ⁻¹' U ∈ 𝓝 y₀ :=
      (continuous_const.prodMk continuous_id).continuousAt (hU_open.mem_nhds hvy_U)
    filter_upwards [hpre] with y' hy'
    have hd_y : DifferentiableAt ℝ ψ (v₀, y') :=
      ((hψ_U (v₀, y') hy').contDiffAt (hU_open.mem_nhds hy')).differentiableAt (by decide)
    have hmap : HasDerivAt (fun τ : ℝ => (τ, y')) (1, (0 : Vec2)) v₀ :=
      (hasDerivAt_id v₀).prodMk (hasDerivAt_const v₀ y')
    exact (hd_y.hasFDerivAt.comp_hasDerivAt v₀ hmap).deriv
  have hdf_diff : DifferentiableAt ℝ (fderiv ℝ ψ) (v₀, y₀) :=
    (hψ.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  let eval_e : ((ℝ × Vec2) →L[ℝ] Vec2) →L[ℝ] Vec2 :=
    ContinuousLinearMap.apply ℝ Vec2 (0, e_vec)
  let eval_1 : ((ℝ × Vec2) →L[ℝ] Vec2) →L[ℝ] Vec2 :=
    ContinuousLinearMap.apply ℝ Vec2 (1, 0)
  have hs_curve : HasDerivAt (fun s : ℝ => (s, y₀)) (1, (0 : Vec2)) v₀ :=
    (hasDerivAt_id v₀).prodMk (hasDerivAt_const v₀ y₀)
  have h_lhs : HasDerivAt (fun s => fderiv ℝ ψ (s, y₀) (0, e_vec))
      (fderiv ℝ (fderiv ℝ ψ) (v₀, y₀) (1, 0) (0, e_vec)) v₀ := by
    have h1 := hdf_diff.hasFDerivAt.comp_hasDerivAt v₀ hs_curve
    exact eval_e.hasFDerivAt.comp_hasDerivAt v₀ h1
  have hy_map : HasFDerivAt (fun y' : Vec2 => (v₀, y')) inR y₀ :=
    (hasFDerivAt_const v₀ y₀).prodMk (hasFDerivAt_id y₀)
  have h_rhs_fderiv : fderiv ℝ (fun y' => fderiv ℝ ψ (v₀, y') (1, 0)) y₀ e_vec =
      fderiv ℝ (fderiv ℝ ψ) (v₀, y₀) (0, e_vec) (1, 0) := by
    have h1 := eval_1.hasFDerivAt.comp y₀ (hdf_diff.hasFDerivAt.comp y₀ hy_map)
    change HasFDerivAt (fun y' => fderiv ℝ ψ (v₀, y') (1, 0)) _ y₀ at h1
    rw [h1.fderiv]
    rfl
  have hsymm : fderiv ℝ (fderiv ℝ ψ) (v₀, y₀) (1, 0) (0, e_vec) =
      fderiv ℝ (fderiv ℝ ψ) (v₀, y₀) (0, e_vec) (1, 0) :=
    hψ2.isSymmSndFDerivAt (by simp) (1, 0) (0, e_vec)
  have hcongr_rhs : fderiv ℝ (fun y' => deriv (fun τ => ψ (τ, y')) v₀) y₀ =
      fderiv ℝ (fun y' => fderiv ℝ ψ (v₀, y') (1, 0)) y₀ :=
    Filter.EventuallyEq.fderiv_eq h_fst_eq
  rw [hcongr_rhs, h_rhs_fderiv, ← hsymm]
  exact h_lhs.congr_of_eventuallyEq h_snd_eq

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
variable {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
variable {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
  [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
  [MeasurableSpace S2] [BorelSpace S2]
variable {h_S2 : PseudoRiemannianMetric I₂ S2}

/-- Koszul coordinate expression for `2 Ω² g(∇_{∂_A} E₄_field, ∂_B)` on `(collarChart4 H i).source`. -/
lemma two_mul_Ω_mul_coord_chi_eq
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {q : M} (hq : q ∈ (collarChart4 H i).source) (A B : Fin 2) :
    let c := collarChart4 H i
    let z := c q
    let fA := AtlasChart.field c (basisVec4 (angIdx4 A))
    let fB := AtlasChart.field c (basisVec4 (angIdx4 B))
    2 * Ω_chart H i z * g.form q (along H.C_LC fA (E₄_field H i) q) (fB q) =
      pderiv4 1 (fun w => γ_chart H i w A B) z +
      bv_chart H i z 0 * pderiv4 2 (fun w => γ_chart H i w A B) z +
      bv_chart H i z 1 * pderiv4 3 (fun w => γ_chart H i w A B) z +
      (pderiv4 (angIdx4 A) (fun w => bv_chart H i w 0) z * γ_chart H i z 0 B +
       pderiv4 (angIdx4 A) (fun w => bv_chart H i w 1) z * γ_chart H i z 1 B) +
      (pderiv4 (angIdx4 B) (fun w => bv_chart H i w 0) z * γ_chart H i z A 0 +
       pderiv4 (angIdx4 B) (fun w => bv_chart H i w 1) z * γ_chart H i z A 1) := by
  intro c z fA fB
  have hc := collarChart4_mem_maximalAtlas H i
  have hz : z ∈ c.target := c.map_source hq
  have hΩ_ne : Ω_chart H i z ≠ 0 := (Ω_chart_pos H i hz).ne'
  have hL_md : MDiffTangentFieldAt4 (L_field H i) q :=
    ((smooth_L_field H i).contMDiffAt (c.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hfA_md := AtlasChart.field_mdifferentiable c hc (basisVec4 (angIdx4 A)) hq
  have hfB_md := AtlasChart.field_mdifferentiable c hc (basisVec4 (angIdx4 B)) hq
  let finv : M → ℝ := fun r => (Ω_chart H i (c r))⁻¹
  have hfinv_md : MDifferentiableAt I₄ 𝓘(ℝ, ℝ) finv q :=
    (((contDiffAt_Ω_chart H i hz).inv hΩ_ne).contMDiffAt.comp q
      (contMDiffAt_of_mem_maximalAtlas hc hq)).mdifferentiableAt (by simp)
  obtain ⟨_, _, hL2, hL3⟩ := form_L_field_basis H i hq
  have hLB : g.form q (L_field H i q) (fB q) = 0 := by
    fin_cases B
    · exact hL2
    · exact hL3
  have hleib := H.C_LC.isCovariantDerivativeOnUniv.leibniz hL_md hfinv_md
  have hE4_to_L : 2 * Ω_chart H i z * g.form q (along H.C_LC fA (E₄_field H i) q) (fB q) =
      2 * g.form q (H.C_LC (L_field H i) q (fA q)) (fB q) := by
    change 2 * Ω_chart H i z * g.form q ((H.C_LC (finv • L_field H i) q) (fA q)) (fB q) = _
    rw [hleib]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      map_add, map_smul, smul_eq_mul, hLB, mul_zero, add_zero]
    dsimp only [finv, z] at hΩ_ne ⊢
    rw [← mul_assoc, mul_assoc 2, mul_inv_cancel₀ hΩ_ne, mul_one]
  rw [hE4_to_L]
  have hkosz := g.toPseudoRiemannianMetric.koszul H.C_LC H.hcompat_LC H.htorsion_LC q
    fA (L_field H i) fB hfA_md hL_md hfB_md
  have hrate_ALB : g.toPseudoRiemannianMetric.metricRate fA (L_field H i) fB q = 0 := by
    have hev : g.toPseudoRiemannianMetric.pairField (L_field H i) fB =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
      filter_upwards [c.open_source.mem_nhds hq] with r hr
      obtain ⟨_, _, hr2, hr3⟩ := form_L_field_basis H i hr
      fin_cases B
      · exact hr2
      · exact hr3
    unfold PseudoRiemannianMetric.metricRate; rw [hev.mfderiv_eq]; simp
  have hrate_BAL : g.toPseudoRiemannianMetric.metricRate fB fA (L_field H i) q = 0 := by
    have hev : g.toPseudoRiemannianMetric.pairField fA (L_field H i) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
      filter_upwards [c.open_source.mem_nhds hq] with r hr
      rw [PseudoRiemannianMetric.pairField, g.symmetric]
      obtain ⟨_, _, hr2, hr3⟩ := form_L_field_basis H i hr
      fin_cases A
      · exact hr2
      · exact hr3
    unfold PseudoRiemannianMetric.metricRate; rw [hev.mfderiv_eq]; simp
  have hbr_AB : VectorField.mlieBracket I₄ fA fB q = 0 :=
    AtlasChart.field_bracket c hc (basisVec4 (angIdx4 A)) (basisVec4 (angIdx4 B)) hq
  have hpair_ang : ∀ C D : Fin 2,
      g.form q (AtlasChart.field c (basisVec4 (angIdx4 C)) q)
        (AtlasChart.field c (basisVec4 (angIdx4 D)) q) = γ_chart H i z C D := by
    intro C D
    have hm := metricInChart4_collarChart4 H i hz (angIdx4 C) (angIdx4 D)
    dsimp [metricInChart4, z] at hm
    rw [c.left_inv hq, sphericalDoubleNullMat4_ang] at hm
    exact hm
  have hbr_AL : g.form q (VectorField.mlieBracket I₄ fA (L_field H i) q) (fB q) =
      pderiv4 (angIdx4 A) (fun w => bv_chart H i w 0) z * γ_chart H i z 0 B +
      pderiv4 (angIdx4 A) (fun w => bv_chart H i w 1) z * γ_chart H i z 1 B := by
    have hm := mlieBracket_basis_L_field H i hq (angIdx4 A)
    dsimp only [c, z, fA] at hm ⊢
    rw [hm]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    have h0B := hpair_ang 0 B
    have h1B := hpair_ang 1 B
    dsimp [angIdx4, fB] at h0B h1B ⊢
    rw [h0B, h1B]
  have hbr_LB : g.form q (VectorField.mlieBracket I₄ (L_field H i) fB q) (fA q) =
      -(pderiv4 (angIdx4 B) (fun w => bv_chart H i w 0) z * γ_chart H i z A 0 +
        pderiv4 (angIdx4 B) (fun w => bv_chart H i w 1) z * γ_chart H i z A 1) := by
    have hskew : VectorField.mlieBracket I₄ (L_field H i) fB q =
        -VectorField.mlieBracket I₄ fB (L_field H i) q := by
      have hs := congrFun (VectorField.mlieBracketWithin_swap (I := I₄)
        (V := L_field H i) (W := fB) (s := Set.univ)) q
      simpa [← VectorField.mlieBracketWithin_univ] using hs
    have hm := mlieBracket_basis_L_field H i hq (angIdx4 B)
    dsimp only [c, z, fB] at hm ⊢
    rw [hskew, hm]
    simp only [map_neg, map_add, map_smul, neg_apply, add_apply, smul_apply, smul_eq_mul]
    have h0A := hpair_ang 0 A
    have h1A := hpair_ang 1 A
    dsimp [angIdx4, fA] at h0A h1A ⊢
    rw [h0A, h1A, γ_chart_symm H i z 0 A, γ_chart_symm H i z 1 A]
  have hrate_LBA : g.toPseudoRiemannianMetric.metricRate (L_field H i) fB fA q =
      pderiv4 1 (fun w => γ_chart H i w A B) z +
      bv_chart H i z 0 * pderiv4 2 (fun w => γ_chart H i w A B) z +
      bv_chart H i z 1 * pderiv4 3 (fun w => γ_chart H i w A B) z := by
    have hrate_k : ∀ k : Fin 4,
        mvfderiv I₄ (g.toPseudoRiemannianMetric.pairField fB fA) q
          (AtlasChart.field c (basisVec4 k) q) =
          pderiv4 k (fun w => γ_chart H i w A B) z := by
      intro k
      have hr := AtlasChart.rate c hc hq (g.toPseudoRiemannianMetric.pairField fB fA) (basisVec4 k)
      have hev_t : (fun y => g.toPseudoRiemannianMetric.pairField fB fA (c.symm y)) =ᶠ[𝓝 z]
          fun y => γ_chart H i y A B := by
        filter_upwards [c.open_target.mem_nhds hz] with y hy
        have hm := metricInChart4_collarChart4 H i hy (angIdx4 B) (angIdx4 A)
        dsimp [metricInChart4] at hm
        rw [sphericalDoubleNullMat4_ang, γ_chart_symm H i y B A] at hm
        simpa [PseudoRiemannianMetric.pairField, fB, fA, c] using hm
      rw [hev_t.fderiv_eq] at hr
      exact hr
    have hm_eq : g.toPseudoRiemannianMetric.metricRate (L_field H i) fB fA q =
        mvfderiv I₄ (g.toPseudoRiemannianMetric.pairField fB fA) q (L_field H i q) := rfl
    rw [hm_eq]
    have hexp : L_field H i q =
        AtlasChart.field c (basisVec4 1) q +
        bv_chart H i z 0 • AtlasChart.field c (basisVec4 2) q +
        bv_chart H i z 1 • AtlasChart.field c (basisVec4 3) q := rfl
    rw [hexp, map_add, map_add, map_smul, map_smul]
    simp only [smul_eq_mul, hrate_k 1, hrate_k 2, hrate_k 3]
  rw [hkosz, hrate_ALB, hrate_LBA, hrate_BAL, hbr_LB, hbr_AB, map_zero, zero_apply, hbr_AL]
  ring

/-- Exact agreement between the coordinate-basis second fundamental form
`g(∇_{∂_A} E₄_field, ∂_B)` and `H.χ_incoming u v ϑ w_A w_B` at every point of `collarChart4 H i`. -/
theorem coord_chi_eq_χ_incoming
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {u v : ℝ} {y : Vec2}
    (hu : u ∈ Set.Ioo H.u_min H.u_f) (hv : v ∈ Set.Ioo (-H.δ₀) 0)
    (hy : y ∈ (H.e_chart i).target) (A B : Fin 2) :
    let ϑ := (H.e_chart i).symm y
    let q := H.Φ u v ϑ
    let c := collarChart4 H i
    let dsymm := mfderiv I₂ I₂ (H.e_chart i).symm y
    g.form q (along H.C_LC (AtlasChart.field c (basisVec4 (angIdx4 A))) (E₄_field H i) q)
        (AtlasChart.field c (basisVec4 (angIdx4 B)) q) =
      H.χ_incoming u v ϑ (dsymm (EuclideanSpace.single A (1 : ℝ)))
        (dsymm (EuclideanSpace.single B (1 : ℝ))) := by
  intro ϑ q c dsymm
  have hϑ : ϑ ∈ (H.e_chart i).source := (H.e_chart i).map_target hy
  have hy_eq : H.e_chart i ϑ = y := (H.e_chart i).right_inv hy
  have hq : q ∈ c.source := collarChart4_mem_source_of_Φ H i hu hv hϑ
  let z : Vec4 := mkCollarVec4 u v y
  have hcq : c q = z := by
    dsimp [c, q, z]; rw [collarChart4_apply_Φ H i hu hv, hy_eq]
  have hz : z ∈ c.target := hcq ▸ c.map_source hq
  have hΩ_eq : Ω_chart H i z = H.Ω_sq u v ϑ := by
    unfold Ω_chart; simp [z, ϑ]
  have hΩ_pos : 0 < H.Ω_sq u v ϑ := H.hΩ_pos u hu v hv ϑ
  -- Local chart flow `ψ (s, y') = e_chart i (flow_bv u v s ((e_chart i).symm y'))`
  let ψ : ℝ × Vec2 → Vec2 := fun p =>
    H.e_chart i (H.flow_bv u v p.1 ((H.e_chart i).symm p.2))
  let U_uv : Set Vec2 := {uv : Vec2 | uv 0 ∈ Set.Ioo H.u_min H.u_f ∧ uv 1 ∈ Set.Ioo (-H.δ₀) 0}
  have hU_uv_open : IsOpen U_uv :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).continuous)
  let flow_raw : ℝ × Vec2 → S2 := fun p =>
    H.flow_bv u v p.1 ((H.e_chart i).symm p.2)
  have hflow_raw_cm_at : ∀ {s : ℝ} {y' : Vec2},
      s ∈ Set.Ioo (-H.δ₀) 0 → y' ∈ (H.e_chart i).target →
      ContMDiffAt 𝓘(ℝ, ℝ × Vec2) I₂ ∞ flow_raw (s, y') := by
    intro s y' hs hy'
    let p_map : ℝ × Vec2 → Vec2 × S2 := fun p =>
      (u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
       p.1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
       (H.e_chart i).symm p.2)
    have hp_fst : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec2 =>
        u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        p.1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
      contDiff_const.add (contDiff_fst.smul contDiff_const)
    have hp_snd : ContMDiffAt 𝓘(ℝ, ℝ × Vec2) I₂ ∞
        (fun p : ℝ × Vec2 => (H.e_chart i).symm p.2) (s, y') :=
      (contMDiffAt_symm_of_mem_maximalAtlas (H.he_chart_atlas i) hy').comp (s, y')
        contDiff_snd.contMDiff.contMDiffAt
    have hp_cm : ContMDiffAt 𝓘(ℝ, ℝ × Vec2) (ModelWithCorners.prod I₂ I₂) ∞ p_map (s, y') :=
      hp_fst.contMDiff.contMDiffAt.prodMk hp_snd
    have hp_mem : p_map (s, y') ∈ U_uv ×ˢ Set.univ := by
      refine ⟨⟨?_, ?_⟩, trivial⟩ <;> simp [p_map, hu, hs]
    have hfl := (H.hflow_bv_smooth v hv).contMDiffAt ((hU_uv_open.prod isOpen_univ).mem_nhds hp_mem)
    exact (hfl.comp (s, y') hp_cm).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => by simp [flow_raw, p_map])
  have hflow_vy : flow_raw (v, y) = ϑ := by
    dsimp [flow_raw]; exact H.hflow_bv_id u hu v hv ϑ
  have hψ_cd : ContDiffAt ℝ (⊤ : ℕ∞) ψ (v, y) := by
    have he_at : ContMDiffAt I₂ I₂ ∞ (H.e_chart i) (flow_raw (v, y)) := by
      rw [hflow_vy]; exact contMDiffAt_of_mem_maximalAtlas (H.he_chart_atlas i) hϑ
    exact contMDiffAt_iff_contDiffAt.mp (he_at.comp (v, y) (hflow_raw_cm_at hv hy))
  have hW_nhds : ∀ᶠ p : ℝ × Vec2 in 𝓝 (v, y),
      p.1 ∈ Set.Ioo (-H.δ₀) 0 ∧ p.2 ∈ (H.e_chart i).target ∧
      flow_raw p ∈ (H.e_chart i).source := by
    have h1 : ∀ᶠ p : ℝ × Vec2 in 𝓝 (v, y), p.1 ∈ Set.Ioo (-H.δ₀) 0 :=
      continuous_fst.continuousAt (isOpen_Ioo.mem_nhds hv)
    have h2 : ∀ᶠ p : ℝ × Vec2 in 𝓝 (v, y), p.2 ∈ (H.e_chart i).target :=
      continuous_snd.continuousAt ((H.e_chart i).open_target.mem_nhds hy)
    have h3 : ∀ᶠ p : ℝ × Vec2 in 𝓝 (v, y), flow_raw p ∈ (H.e_chart i).source :=
      (hflow_raw_cm_at hv hy).continuousAt
        (by rw [hflow_vy]; exact (H.e_chart i).open_source.mem_nhds hϑ)
    filter_upwards [h1, h2, h3] with p hp1 hp2 hp3 using ⟨hp1, hp2, hp3⟩
  obtain ⟨I_s, hIs_nhds, U_y, hUy_nhds, hprod_sub⟩ := mem_nhds_prod_iff.mp hW_nhds
  -- 1. At `s = v`, `ψ (v, y') = y'` for `y'` near `y`
  have hψ_v_id : (fun y' => ψ (v, y')) =ᶠ[𝓝 y] fun y' => y' := by
    filter_upwards [hUy_nhds] with y' hy'
    have hp := hprod_sub (Set.mk_mem_prod (mem_of_mem_nhds hIs_nhds) hy')
    dsimp [ψ]
    rw [H.hflow_bv_id u hu v hv _, (H.e_chart i).right_inv hp.2.1]
  let J : ℝ → (Vec2 →L[ℝ] Vec2) := fun s => fderiv ℝ (fun y' => ψ (s, y')) y
  have hJv : J v = ContinuousLinearMap.id ℝ Vec2 := by
    dsimp [J]; rw [hψ_v_id.fderiv_eq, fderiv_fun_id]
  have hψ_vy : ψ (v, y) = y := by
    dsimp [ψ, ϑ]; rw [H.hflow_bv_id u hu v hv ϑ, hy_eq]
  -- 2. Time derivative `∂_s ψ (s, y') = bv_chart H i (mkCollarVec4 u s (ψ (s, y')))`
  have hψ_time_deriv : ∀ s ∈ I_s, ∀ y' ∈ U_y,
      HasDerivAt (fun τ => ψ (τ, y')) (bv_chart H i (mkCollarVec4 u s (ψ (s, y')))) s := by
    intro s hs y' hy'
    obtain ⟨hs_ioo, hy'_tgt, hfl_src⟩ := hprod_sub (Set.mk_mem_prod hs hy')
    let ϑ' := (H.e_chart i).symm y'
    let α : ℝ → S2 := fun τ => H.flow_bv u v τ ϑ'
    have hα_cm : ContMDiffAt 𝓘(ℝ, ℝ) I₂ ∞ α s := by
      have h1 := hflow_raw_cm_at hs_ioo hy'_tgt
      exact h1.comp s (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
    have he_cm : ContMDiffAt I₂ I₂ ∞ (H.e_chart i) (α s) :=
      contMDiffAt_of_mem_maximalAtlas (H.he_chart_atlas i) hfl_src
    have hcomp_md := (he_cm.mdifferentiableAt (by simp)).comp s (hα_cm.mdifferentiableAt (by simp))
    have hcomp_mf := mfderiv_comp s (he_cm.mdifferentiableAt (by simp))
      (hα_cm.mdifferentiableAt (by simp))
    let one_s : TangentSpace 𝓘(ℝ, ℝ) s := (1 : ℝ)
    have happ := congrArg (fun L => L one_s) hcomp_mf
    have hvel := H.hflow_bv_vel u hu v hv s hs_ioo ϑ'
    change mfderiv 𝓘(ℝ, ℝ) I₂ (fun τ => ψ (τ, y')) s one_s =
      mfderiv I₂ I₂ (H.e_chart i) (α s) (curveVelocity (I := I₂) α s) at happ
    rw [hvel] at happ
    have hsymm_ψ : (H.e_chart i).symm (ψ (s, y')) = α s := (H.e_chart i).left_inv hfl_src
    have hbv_eq : mfderiv I₂ I₂ (H.e_chart i) (α s) (H.b_v u s (α s)) =
        bv_chart H i (mkCollarVec4 u s (ψ (s, y'))) := by
      unfold bv_chart
      rw [angProj4_mkCollarVec4, mkCollarVec4_zero, mkCollarVec4_one, hsymm_ψ]
    rw [hbv_eq] at happ
    have hdiff : DifferentiableAt ℝ (fun τ => ψ (τ, y')) s :=
      mdifferentiableAt_iff_differentiableAt.mp hcomp_md
    have hhd := hdiff.hasDerivAt
    have hmf_eq : mfderiv 𝓘(ℝ, ℝ) I₂ (fun τ => ψ (τ, y')) s one_s =
        deriv (fun τ => ψ (τ, y')) s := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (fun τ => ψ (τ, y')) s (1 : ℝ) = _
      rw [hhd.hasFDerivAt.fderiv]
      exact one_smul ℝ _
    rw [← hmf_eq, happ] at hhd
    exact hhd
  -- 3. Clairaut evaluation `(d/ds)(J s (single K 1) C) |_{s=v} = pderiv4 (angIdx4 K) (bv_chart · C) z`
  let ι_ang : Vec2 → Vec4 := fun y' => mkCollarVec4 u v y'
  let L_ι : Vec2 →L[ℝ] Vec4 :=
    (EuclideanSpace.proj (0 : Fin 2) : Vec2 →L[ℝ] ℝ).smulRight (basisVec4 2) +
    (EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ).smulRight (basisVec4 3)
  have hι_ang_eq : ∀ y' : Vec2, ι_ang y' = mkCollarVec4 u v 0 + L_ι y' := by
    intro y'; ext μ; fin_cases μ <;> simp [ι_ang, L_ι, mkCollarVec4, mkVec4, basisVec4_apply]
  have hι_ang_fd : HasFDerivAt ι_ang L_ι y :=
    ((L_ι.hasFDerivAt (x := y)).const_add (mkCollarVec4 u v 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hι_ang_eq)
  have hJ_deriv : ∀ (K C : Fin 2),
      HasDerivAt (fun s => J s (EuclideanSpace.single K (1 : ℝ)) C)
        (pderiv4 (angIdx4 K) (fun w => bv_chart H i w C) z) v := by
    intro K C
    have hcl := hasDerivAt_fderiv_snd_of_contDiffAt (e_vec := EuclideanSpace.single K (1 : ℝ)) hψ_cd
    have hproj_cl : HasDerivAt (fun s => J s (EuclideanSpace.single K (1 : ℝ)) C)
        ((fderiv ℝ (fun y' => deriv (fun τ => ψ (τ, y')) v) y
          (EuclideanSpace.single K (1 : ℝ))) C) v :=
      (EuclideanSpace.proj C : Vec2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt v hcl
    have hev_bv : (fun y' => deriv (fun τ => ψ (τ, y')) v) =ᶠ[𝓝 y]
        fun y' => bv_chart H i (ι_ang y') := by
      filter_upwards [hUy_nhds] with y' hy'
      have hd := (hψ_time_deriv v (mem_of_mem_nhds hIs_nhds) y' hy').deriv
      have hp := hprod_sub (Set.mk_mem_prod (mem_of_mem_nhds hIs_nhds) hy')
      have hid : ψ (v, y') = y' := by
        dsimp [ψ]; rw [H.hflow_bv_id u hu v hv _, (H.e_chart i).right_inv hp.2.1]
      rw [hd, hid]
    rw [hev_bv.fderiv_eq] at hproj_cl
    have hchain_D : ∀ D : Fin 2,
        HasFDerivAt (fun y' => bv_chart H i (ι_ang y') D)
          ((fderiv ℝ (fun w => bv_chart H i w D) z).comp L_ι) y := by
      intro D
      have hdD : HasFDerivAt (fun w => bv_chart H i w D)
          (fderiv ℝ (fun w => bv_chart H i w D) z) z :=
        ((contDiffAt_bv_chart_coord H i D hz).differentiableAt (by simp)).hasFDerivAt
      exact hdD.comp y hι_ang_fd
    let L_bv : Vec2 →L[ℝ] Vec2 :=
      ((fderiv ℝ (fun w => bv_chart H i w 0) z).comp L_ι).smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      ((fderiv ℝ (fun w => bv_chart H i w 1) z).comp L_ι).smulRight
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    let S_bv : ℝ × ℝ →L[ℝ] Vec2 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have hbv_vec_fd : HasFDerivAt (fun y' => bv_chart H i (ι_ang y')) L_bv y := by
      have hpair := (hchain_D 0).prodMk (hchain_D 1)
      have hcomp := (S_bv.hasFDerivAt
        (x := (bv_chart H i (ι_ang y) 0, bv_chart H i (ι_ang y) 1))).comp y hpair
      have hL_eq : S_bv.comp (((fderiv ℝ (fun w => bv_chart H i w 0) z).comp L_ι).prod
          ((fderiv ℝ (fun w => bv_chart H i w 1) z).comp L_ι)) = L_bv := by
        ext v2 D; fin_cases D <;> simp [S_bv, L_bv]
      rw [hL_eq] at hcomp
      refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y' => ?_)
      ext D; fin_cases D <;> simp [S_bv]
    have htarget : ((fderiv ℝ (fun y' => bv_chart H i (ι_ang y')) y
        (EuclideanSpace.single K (1 : ℝ))) C) =
        pderiv4 (angIdx4 K) (fun w => bv_chart H i w C) z := by
      rw [hbv_vec_fd.fderiv]
      fin_cases K <;> fin_cases C <;>
        simp [L_bv, L_ι, pderiv4, angIdx4]
    rwa [htarget] at hproj_cl
  -- 4. Time derivative of `s ↦ γ_chart H i (mkCollarVec4 u s (ψ (s, y))) C D` at `s = v`
  have hγ_time_deriv : ∀ C D : Fin 2,
      HasDerivAt (fun s => γ_chart H i (mkCollarVec4 u s (ψ (s, y))) C D)
        (pderiv4 1 (fun w => γ_chart H i w C D) z +
         bv_chart H i z 0 * pderiv4 2 (fun w => γ_chart H i w C D) z +
         bv_chart H i z 1 * pderiv4 3 (fun w => γ_chart H i w C D) z) v := by
    intro C D
    let σ_z : ℝ → Vec4 := fun s => mkCollarVec4 u s (ψ (s, y))
    let L_σ : ℝ × Vec2 →L[ℝ] Vec4 :=
      (ContinuousLinearMap.fst ℝ ℝ Vec2).smulRight (basisVec4 1) +
      ((EuclideanSpace.proj (0 : Fin 2) : Vec2 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ Vec2)).smulRight (basisVec4 2) +
      ((EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ Vec2)).smulRight (basisVec4 3)
    have hσ_z_eq : ∀ s : ℝ, σ_z s = mkCollarVec4 u 0 0 + L_σ (s, ψ (s, y)) := by
      intro s; ext μ; fin_cases μ <;> simp [σ_z, L_σ, mkCollarVec4, mkVec4, basisVec4_apply]
    have hψ_hd : HasDerivAt (fun s => ψ (s, y)) (bv_chart H i z) v := by
      have hd := hψ_time_deriv v (mem_of_mem_nhds hIs_nhds) y (mem_of_mem_nhds hUy_nhds)
      rwa [hψ_vy] at hd
    let L_pair : ℝ →L[ℝ] ℝ × Vec2 :=
      (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).prod
        (ContinuousLinearMap.toSpanSingleton ℝ (bv_chart H i z))
    have hpair_fd : HasFDerivAt (fun s : ℝ => (s, ψ (s, y))) L_pair v :=
      (hasDerivAt_id v).hasFDerivAt.prodMk hψ_hd.hasFDerivAt
    have hlin_fd : HasFDerivAt (fun p : ℝ × Vec2 => mkCollarVec4 u 0 0 + L_σ p)
        L_σ (v, ψ (v, y)) :=
      (L_σ.hasFDerivAt (x := (v, ψ (v, y)))).const_add (mkCollarVec4 u 0 0)
    have hσ_fd : HasFDerivAt σ_z (L_σ.comp L_pair) v :=
      (hlin_fd.comp v hpair_fd).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by dsimp; exact hσ_z_eq s)
    have hσ_z_v : σ_z v = z := by dsimp [σ_z, z]; rw [hψ_vy]
    have hγ_fd : HasFDerivAt (fun w => γ_chart H i w C D)
        (fderiv ℝ (fun w => γ_chart H i w C D) (σ_z v)) (σ_z v) := by
      rw [hσ_z_v]
      exact ((contDiffAt_γ_chart H i C D hz).differentiableAt (by simp)).hasFDerivAt
    have hcomp := (hγ_fd.comp v hσ_fd).hasDerivAt
    rw [hσ_z_v] at hcomp
    refine hcomp.congr_deriv ?_
    simp [L_σ, L_pair, map_smul, smul_eq_mul, pderiv4]
  -- 5. Relate `H.γ_screen u s (flow_bv u v s ϑ) (dφ_s wA) (dφ_s wB)` eventually near `v` to `J` & `γ_chart`
  let wA := dsymm (EuclideanSpace.single A (1 : ℝ))
  let wB := dsymm (EuclideanSpace.single B (1 : ℝ))
  have hscreen_ev : (fun s =>
      let ϑ_s := H.flow_bv u v s ϑ
      let dφ := mfderiv I₂ I₂ (H.flow_bv u v s) ϑ
      H.γ_screen u s ϑ_s (dφ wA) (dφ wB)) =ᶠ[𝓝 v]
      fun s => ∑ C : Fin 2, ∑ D : Fin 2,
        (J s (EuclideanSpace.single A (1 : ℝ)) C) *
        (J s (EuclideanSpace.single B (1 : ℝ)) D) *
        γ_chart H i (mkCollarVec4 u s (ψ (s, y))) C D := by
    filter_upwards [hIs_nhds] with s hs
    obtain ⟨hs_ioo, _, hfl_y_src⟩ := hprod_sub (Set.mk_mem_prod hs (mem_of_mem_nhds hUy_nhds))
    have hfl_src_ϑ : H.flow_bv u v s ϑ ∈ (H.e_chart i).source := hfl_y_src
    let g1 : Vec2 → S2 := fun y' => (H.e_chart i).symm y'
    let g2 : S2 → S2 := H.flow_bv u v s
    let g3 : S2 → Vec2 := fun z' => H.e_chart i z'
    have he_fl_md : MDifferentiableAt I₂ I₂ g3 (g2 (g1 y)) :=
      (contMDiffAt_of_mem_maximalAtlas (H.he_chart_atlas i) hfl_src_ϑ).mdifferentiableAt (by simp)
    have hfl_md : MDifferentiableAt I₂ I₂ g2 (g1 y) := by
      let uv_s : Vec2 :=
        u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
      let p_ϑ : S2 → Vec2 × S2 := fun z' => (uv_s, z')
      have hp_mem : p_ϑ ϑ ∈ U_uv ×ˢ Set.univ := ⟨⟨by simp [p_ϑ, uv_s, hu], by simp [p_ϑ, uv_s, hs_ioo]⟩, trivial⟩
      have h1 := (H.hflow_bv_smooth v hv).contMDiffAt ((hU_uv_open.prod isOpen_univ).mem_nhds hp_mem)
      have hcomp_ϑ : ContMDiffAt I₂ I₂ ∞
          (fun z' : S2 => H.flow_bv ((p_ϑ z').1 0) v ((p_ϑ z').1 1) (p_ϑ z').2) ϑ :=
        h1.comp ϑ (contMDiffAt_const.prodMk contMDiffAt_id)
      have h2 : ContMDiffAt I₂ I₂ ∞ g2 ϑ :=
        hcomp_ϑ.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z' => by simp [g2, p_ϑ, uv_s])
      exact h2.mdifferentiableAt (by simp)
    have hsymm_y_md : MDifferentiableAt I₂ I₂ g1 y :=
      (contMDiffAt_symm_of_mem_maximalAtlas (H.he_chart_atlas i) hy).mdifferentiableAt (by simp)
    have hdφ_apply : ∀ K : Fin 2,
        mfderiv I₂ I₂ (H.flow_bv u v s) ϑ (dsymm (EuclideanSpace.single K (1 : ℝ))) =
          mfderiv I₂ I₂ (H.e_chart i).symm (ψ (s, y)) (J s (EuclideanSpace.single K (1 : ℝ))) := by
      intro K
      have hc1 := mfderiv_comp y hfl_md hsymm_y_md
      have hc2 := mfderiv_comp y he_fl_md (hfl_md.comp y hsymm_y_md)
      let eK_tan : TangentSpace I₂ y := EuclideanSpace.single K (1 : ℝ)
      have hJ_eval : J s (EuclideanSpace.single K (1 : ℝ)) =
          mfderiv I₂ I₂ (H.e_chart i) (H.flow_bv u v s ϑ)
            (mfderiv I₂ I₂ (H.flow_bv u v s) ϑ (dsymm (EuclideanSpace.single K (1 : ℝ)))) := by
        have hmf : mfderiv I₂ I₂ (g3 ∘ (g2 ∘ g1)) y eK_tan =
            J s (EuclideanSpace.single K (1 : ℝ)) := by
          rw [mfderiv_eq_fderiv]
          rfl
        rw [← hmf, hc2, hc1]
        rfl
      rw [hJ_eval]
      exact (mfderiv_e_chart_symm_apply H i hfl_src_ϑ _).symm
    have hsymm_ψ_eq : (H.e_chart i).symm (ψ (s, y)) = H.flow_bv u v s ϑ :=
      (H.e_chart i).left_inv hfl_src_ϑ
    have hvec_decomp : ∀ v2 : Vec2,
        v2 = v2 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
             v2 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      intro v2; ext D; fin_cases D <;> simp
    have hγ_eval : ∀ C D : Fin 2,
        γ_chart H i (mkCollarVec4 u s (ψ (s, y))) C D =
          H.γ_screen u s (H.flow_bv u v s ϑ)
            (mfderiv I₂ I₂ (H.e_chart i).symm (ψ (s, y)) (EuclideanSpace.single C (1 : ℝ)))
            (mfderiv I₂ I₂ (H.e_chart i).symm (ψ (s, y)) (EuclideanSpace.single D (1 : ℝ))) := by
      intro C D
      unfold γ_chart
      rw [mkCollarVec4_zero, mkCollarVec4_one]
      have h_ang := congrArg
        (fun y'' : Vec2 =>
          H.γ_screen u s ((H.e_chart i).symm y'')
            (mfderiv I₂ I₂ (H.e_chart i).symm y'' (EuclideanSpace.single C (1 : ℝ)))
            (mfderiv I₂ I₂ (H.e_chart i).symm y'' (EuclideanSpace.single D (1 : ℝ))))
        (angProj4_mkCollarVec4 u s (ψ (s, y)))
      let vC : Vec2 :=
        mfderiv I₂ I₂ (H.e_chart i).symm (ψ (s, y)) (EuclideanSpace.single C (1 : ℝ))
      let vD : Vec2 :=
        mfderiv I₂ I₂ (H.e_chart i).symm (ψ (s, y)) (EuclideanSpace.single D (1 : ℝ))
      have h_S2_eq := congrArg (fun ϑ' : S2 => H.γ_screen u s ϑ' vC vD) hsymm_ψ_eq
      exact h_ang.trans h_S2_eq
    dsimp only [wA, wB]
    rw [hdφ_apply A, hdφ_apply B]
    conv_lhs =>
      rw [hvec_decomp (J s (EuclideanSpace.single A (1 : ℝ))),
          hvec_decomp (J s (EuclideanSpace.single B (1 : ℝ)))]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, Fin.sum_univ_two,
      ← hγ_eval]
    ring
  -- 6. Differentiate the 4-term sum at `s = v` and compare with `two_mul_Ω_mul_coord_chi_eq`
  have hterm_hd : ∀ C D : Fin 2,
      HasDerivAt (fun s =>
        (J s (EuclideanSpace.single A (1 : ℝ)) C) *
        (J s (EuclideanSpace.single B (1 : ℝ)) D) *
        γ_chart H i (mkCollarVec4 u s (ψ (s, y))) C D)
        ((pderiv4 (angIdx4 A) (fun w => bv_chart H i w C) z *
            (J v (EuclideanSpace.single B (1 : ℝ)) D) +
          (J v (EuclideanSpace.single A (1 : ℝ)) C) *
            pderiv4 (angIdx4 B) (fun w => bv_chart H i w D) z) *
            γ_chart H i z C D +
          ((J v (EuclideanSpace.single A (1 : ℝ)) C) *
            (J v (EuclideanSpace.single B (1 : ℝ)) D)) *
            (pderiv4 1 (fun w => γ_chart H i w C D) z +
             bv_chart H i z 0 * pderiv4 2 (fun w => γ_chart H i w C D) z +
             bv_chart H i z 1 * pderiv4 3 (fun w => γ_chart H i w C D) z)) v := by
    intro C D
    have h12 := (hJ_deriv A C).mul (hJ_deriv B D)
    have h3 := hγ_time_deriv C D
    have hz_eq : mkCollarVec4 u v (ψ (v, y)) = z := by dsimp [z]; rw [hψ_vy]
    have hprod := h12.mul h3
    rwa [hz_eq] at hprod
  have hsum_hd : HasDerivAt (fun s => ∑ C : Fin 2, ∑ D : Fin 2,
      (J s (EuclideanSpace.single A (1 : ℝ)) C) *
      (J s (EuclideanSpace.single B (1 : ℝ)) D) *
      γ_chart H i (mkCollarVec4 u s (ψ (s, y))) C D)
      (pderiv4 1 (fun w => γ_chart H i w A B) z +
       bv_chart H i z 0 * pderiv4 2 (fun w => γ_chart H i w A B) z +
       bv_chart H i z 1 * pderiv4 3 (fun w => γ_chart H i w A B) z +
       (pderiv4 (angIdx4 A) (fun w => bv_chart H i w 0) z * γ_chart H i z 0 B +
        pderiv4 (angIdx4 A) (fun w => bv_chart H i w 1) z * γ_chart H i z 1 B) +
       (pderiv4 (angIdx4 B) (fun w => bv_chart H i w 0) z * γ_chart H i z A 0 +
        pderiv4 (angIdx4 B) (fun w => bv_chart H i w 1) z * γ_chart H i z A 1)) v := by
    have hraw := HasDerivAt.sum fun C (_ : C ∈ (Finset.univ : Finset (Fin 2))) =>
      HasDerivAt.sum fun D (_ : D ∈ (Finset.univ : Finset (Fin 2))) => hterm_hd C D
    refine (hraw.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp)).congr_deriv ?_
    rw [hJv]
    fin_cases A <;> fin_cases B <;>
      simp [Fin.sum_univ_two] <;> ring
  have hderiv_eq := (hsum_hd.congr_of_eventuallyEq hscreen_ev).deriv
  have hkosz := two_mul_Ω_mul_coord_chi_eq H i hq A B
  dsimp only [c] at hkosz
  rw [hcq, hΩ_eq] at hkosz
  unfold SphericalSpin2CauchyHorizon4.χ_incoming
  dsimp only [wA, wB] at hderiv_eq
  rw [hderiv_eq]
  have hne : 2 * H.Ω_sq u v ϑ ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  rw [hkosz]
  field_simp [hΩ_pos.ne']

/-- Screen-component expansion of `chiScreen4` on `(E₁_field, E₂_field)` in terms of the coordinate
components `g(∇_{∂_A} E₄_field, ∂_B)`. -/
lemma chiScreen4_collar_expand
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {q : M} (_hq : q ∈ (collarChart4 H i).source) :
    let c := collarChart4 H i
    let z := c q
    let χ_coord : Fin 2 → Fin 2 → ℝ := fun A B =>
      g.form q (along H.C_LC (AtlasChart.field c (basisVec4 (angIdx4 A))) (E₄_field H i) q)
        (AtlasChart.field c (basisVec4 (angIdx4 B)) q)
    let c10 := gsCoeff10 H i z
    let c20 := gsCoeff20 H i z
    let c21 := gsCoeff21 H i z
    chiScreen4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) 0 0 q =
      c10 ^ 2 * χ_coord 0 0 ∧
    chiScreen4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) 0 1 q =
      c10 * c20 * χ_coord 0 0 + c10 * c21 * χ_coord 0 1 ∧
    chiScreen4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) 1 0 q =
      c20 * c10 * χ_coord 0 0 + c21 * c10 * χ_coord 1 0 ∧
    chiScreen4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) 1 1 q =
      c20 ^ 2 * χ_coord 0 0 + c20 * c21 * (χ_coord 0 1 + χ_coord 1 0) + c21 ^ 2 * χ_coord 1 1 := by
  intro c z χ_coord c10 c20 c21
  have hE1 : E₁_field H i q = c10 • AtlasChart.field c (basisVec4 (angIdx4 0)) q := rfl
  have hE2 : E₂_field H i q =
      c20 • AtlasChart.field c (basisVec4 (angIdx4 0)) q +
      c21 • AtlasChart.field c (basisVec4 (angIdx4 1)) q := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · unfold chiScreen4
    dsimp only [screenField4, χ_coord, along]
    try rw [hE1]
    try rw [hE2]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring

/-- Expansion of `Ω_chart z * omegaSpin4` on `(collarChart4 H i).source` without any `Ω_chart` or
`gsCoeff10` derivatives (using `g(∂_2, E₂_field) = 0`). -/
lemma Ω_mul_omegaSpin4_collar_expand
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {q : M} (hq : q ∈ (collarChart4 H i).source) :
    let c := collarChart4 H i
    let z := c q
    let χ_coord : Fin 2 → Fin 2 → ℝ := fun A B =>
      g.form q (along H.C_LC (AtlasChart.field c (basisVec4 (angIdx4 A))) (E₄_field H i) q)
        (AtlasChart.field c (basisVec4 (angIdx4 B)) q)
    let c10 := gsCoeff10 H i z
    let c20 := gsCoeff20 H i z
    let c21 := gsCoeff21 H i z
    Ω_chart H i z * omegaSpin4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) q =
      c10 * c20 *
        (Ω_chart H i z * χ_coord 0 0 -
          pderiv4 2 (fun w => bv_chart H i w 0) z * γ_chart H i z 0 0 -
          pderiv4 2 (fun w => bv_chart H i w 1) z * γ_chart H i z 1 0) +
      c10 * c21 *
        (Ω_chart H i z * χ_coord 0 1 -
          pderiv4 2 (fun w => bv_chart H i w 0) z * γ_chart H i z 0 1 -
          pderiv4 2 (fun w => bv_chart H i w 1) z * γ_chart H i z 1 1) := by
  intro c z χ_coord c10 c20 c21
  have hc := collarChart4_mem_maximalAtlas H i
  have hz : z ∈ c.target := c.map_source hq
  have hΩ_ne : Ω_chart H i z ≠ 0 := (Ω_chart_pos H i hz).ne'
  have h00_pos : 0 < γ_chart H i z 0 0 := γ_chart_zero_zero_pos H i hz
  have hc10_ne : c10 ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr h00_pos).ne'
  let f2 := AtlasChart.field c (basisVec4 2)
  let f3 := AtlasChart.field c (basisVec4 3)
  have hf2_md := AtlasChart.field_mdifferentiable c hc (basisVec4 2) hq
  have hL_md : MDiffTangentFieldAt4 (L_field H i) q :=
    ((smooth_L_field H i).contMDiffAt (c.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have horth12 : g.form q (E₁_field H i q) (E₂_field H i q) = 0 :=
    (frame_orthonormal_and_null H i hq).2.2.2.2.2.2
  have hf2_E2_zero : g.form q (f2 q) (E₂_field H i q) = 0 := by
    have hE1 : E₁_field H i q = c10 • f2 q := rfl
    rw [hE1, map_smul, smul_apply, smul_eq_mul] at horth12
    exact (mul_eq_zero.mp horth12).resolve_left hc10_ne
  let fc10 : M → ℝ := fun r => gsCoeff10 H i (c r)
  have hfc10_md : MDifferentiableAt I₄ 𝓘(ℝ, ℝ) fc10 q :=
    ((contDiffAt_gsCoeff10 H i hz).contMDiffAt.comp q
      (contMDiffAt_of_mem_maximalAtlas hc hq)).mdifferentiableAt (by simp)
  have hleib1 := H.C_LC.isCovariantDerivativeOnUniv.leibniz hf2_md hfc10_md
  have hstep1 : Ω_chart H i z *
      omegaSpin4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) q =
      c10 * g.form q (H.C_LC f2 q (L_field H i q)) (E₂_field H i q) := by
    unfold omegaSpin4 along
    have hE4 : E₄_field H i q = (Ω_chart H i z)⁻¹ • L_field H i q := rfl
    have hE1_fun : E₁_field H i = fc10 • f2 := rfl
    rw [hE4, map_smul, map_smul, smul_apply, smul_eq_mul]
    have hcancel : Ω_chart H i z * ((Ω_chart H i z)⁻¹ *
        g.form q (H.C_LC (E₁_field H i) q (L_field H i q)) (E₂_field H i q)) =
        g.form q (H.C_LC (E₁_field H i) q (L_field H i q)) (E₂_field H i q) := by
      field_simp [hΩ_ne]
    rw [hcancel, hE1_fun, hleib1]
    dsimp only [f2, fc10, c10, c, z] at hf2_E2_zero ⊢
    simp [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      map_add, map_smul, smul_eq_mul, hf2_E2_zero]
  rw [hstep1]
  have htor := H.C_LC.torsion_eq_zero_iff.mp H.htorsion_LC hf2_md hL_md
  have hLC_swap : H.C_LC f2 q (L_field H i q) =
      H.C_LC (L_field H i) q (f2 q) - VectorField.mlieBracket I₄ f2 (L_field H i) q := by
    have h1 : H.C_LC (L_field H i) q (f2 q) - H.C_LC f2 q (L_field H i q) =
        VectorField.mlieBracket I₄ f2 (L_field H i) q := htor
    rw [← h1]; abel
  let finv : M → ℝ := fun r => (Ω_chart H i (c r))⁻¹
  have hfinv_md : MDifferentiableAt I₄ 𝓘(ℝ, ℝ) finv q :=
    (((contDiffAt_Ω_chart H i hz).inv hΩ_ne).contMDiffAt.comp q
      (contMDiffAt_of_mem_maximalAtlas hc hq)).mdifferentiableAt (by simp)
  have hleibL := H.C_LC.isCovariantDerivativeOnUniv.leibniz hL_md hfinv_md
  obtain ⟨_, _, hL2, hL3⟩ := form_L_field_basis H i hq
  have hL_fB : ∀ B : Fin 2,
      g.form q (H.C_LC (L_field H i) q (f2 q))
        (AtlasChart.field c (basisVec4 (angIdx4 B)) q) =
        Ω_chart H i z * χ_coord 0 B := by
    intro B
    have hLB : g.form q (L_field H i q) (AtlasChart.field c (basisVec4 (angIdx4 B)) q) = 0 := by
      fin_cases B
      · exact hL2
      · exact hL3
    have hχ : χ_coord 0 B =
        g.form q ((H.C_LC (finv • L_field H i) q) (f2 q))
          (AtlasChart.field c (basisVec4 (angIdx4 B)) q) := rfl
    rw [hleibL] at hχ
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      map_add, map_smul, smul_eq_mul, hLB, mul_zero, add_zero] at hχ
    dsimp only [finv, z] at hΩ_ne hχ ⊢
    rw [hχ, ← mul_assoc, mul_inv_cancel₀ hΩ_ne, one_mul]
  have hpair_ang : ∀ C D : Fin 2,
      g.form q (AtlasChart.field c (basisVec4 (angIdx4 C)) q)
        (AtlasChart.field c (basisVec4 (angIdx4 D)) q) = γ_chart H i z C D := by
    intro C D
    have hm := metricInChart4_collarChart4 H i hz (angIdx4 C) (angIdx4 D)
    dsimp [metricInChart4, z] at hm
    rw [c.left_inv hq, sphericalDoubleNullMat4_ang] at hm
    exact hm
  have ha0 : angIdx4 0 = 2 := rfl
  have ha1 : angIdx4 1 = 3 := rfl
  have hbr2 := mlieBracket_basis_L_field H i hq 2
  have hp00 := hpair_ang 0 0
  have hp10 := hpair_ang 1 0
  have hp01 := hpair_ang 0 1
  have hp11 := hpair_ang 1 1
  have hLf0 := hL_fB 0
  have hLf1 := hL_fB 1
  have hE2_exp : E₂_field H i q =
      c20 • AtlasChart.field c (basisVec4 (angIdx4 0)) q +
      c21 • AtlasChart.field c (basisVec4 (angIdx4 1)) q := rfl
  rw [ha0] at hp00 hp10 hp01 hLf0 hE2_exp
  rw [ha1] at hp10 hp01 hp11 hLf1 hE2_exp
  dsimp only [f2, c, z] at hbr2 hLC_swap hE2_exp hp00 hp10 hp01 hp11 hLf0 hLf1 ⊢
  rw [hLC_swap, hbr2, hE2_exp]
  simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
    hLf0, hLf1, hp00, hp10, hp01, hp11]
  ring

/-- Uniform algebraic bounds on `2 × 2` symmetric positive-definite screen matrix entries and
Gram–Schmidt coefficients from quadratic-form bounds `c_γ ‖w‖² ≤ wᵀ γ w ≤ C_H ‖w‖²`. -/
lemma gsCoeff_bounds_of_quad_bounds
    {γ_m : Fin 2 → Fin 2 → ℝ} {c_γ C_H : ℝ}
    (hc_γ : 0 < c_γ) (hC_H : 0 < C_H)
    (hsym : γ_m 1 0 = γ_m 0 1)
    (hquad : ∀ w : Vec2,
      c_γ * ‖w‖ ^ 2 ≤ ∑ A : Fin 2, ∑ B : Fin 2, γ_m A B * w A * w B ∧
      (∑ A : Fin 2, ∑ B : Fin 2, γ_m A B * w A * w B) ≤ C_H * ‖w‖ ^ 2) :
    c_γ ≤ γ_m 0 0 ∧ γ_m 0 0 ≤ C_H ∧
    c_γ ≤ γ_m 1 1 ∧ γ_m 1 1 ≤ C_H ∧
    |γ_m 0 1| ≤ C_H ∧
    c_γ ≤ (γ_m 0 0 * γ_m 1 1 - (γ_m 0 1) ^ 2) / γ_m 0 0 ∧
    |(Real.sqrt (γ_m 0 0))⁻¹| ≤ (Real.sqrt c_γ)⁻¹ ∧
    |(Real.sqrt ((γ_m 0 0 * γ_m 1 1 - (γ_m 0 1) ^ 2) / γ_m 0 0))⁻¹| ≤ (Real.sqrt c_γ)⁻¹ ∧
    |-(Real.sqrt ((γ_m 0 0 * γ_m 1 1 - (γ_m 0 1) ^ 2) / γ_m 0 0))⁻¹ *
      (γ_m 0 1 / γ_m 0 0)| ≤ (Real.sqrt c_γ)⁻¹ * (C_H / c_γ) := by
  let e0 : Vec2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : Vec2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hq0 := hquad e0
  have hq1 := hquad e1
  simp [e0] at hq0
  simp [e1] at hq1
  have h00_lo : c_γ ≤ γ_m 0 0 := hq0.1
  have h00_hi : γ_m 0 0 ≤ C_H := hq0.2
  have h11_lo : c_γ ≤ γ_m 1 1 := hq1.1
  have h11_hi : γ_m 1 1 ≤ C_H := hq1.2
  have h00_pos : 0 < γ_m 0 0 := lt_of_lt_of_le hc_γ h00_lo
  let w_det : Vec2 := (-γ_m 0 1) • e0 + (γ_m 0 0) • e1
  have hw_norm : ‖w_det‖ ^ 2 = (γ_m 0 1) ^ 2 + (γ_m 0 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [w_det, e0, e1, Real.norm_eq_abs, sq_abs]
  have hqw := (hquad w_det).1
  rw [hw_norm] at hqw
  have hqw_eval : (∑ A : Fin 2, ∑ B : Fin 2, γ_m A B * w_det A * w_det B) =
      γ_m 0 0 * (γ_m 0 0 * γ_m 1 1 - (γ_m 0 1) ^ 2) := by
    simp [Fin.sum_univ_two, w_det, e0, e1, hsym]
    ring
  rw [hqw_eval] at hqw
  have hdet_bound : c_γ * γ_m 0 0 ≤ γ_m 0 0 * γ_m 1 1 - (γ_m 0 1) ^ 2 := by
    have hle : c_γ * (γ_m 0 0) ^ 2 ≤ c_γ * ((γ_m 0 1) ^ 2 + (γ_m 0 0) ^ 2) := by
      nlinarith [sq_nonneg (γ_m 0 1), hc_γ]
    have htot : (c_γ * γ_m 0 0) * γ_m 0 0 ≤ (γ_m 0 0 * γ_m 1 1 - (γ_m 0 1) ^ 2) * γ_m 0 0 := by
      nlinarith [hle, hqw]
    exact le_of_mul_le_mul_right htot h00_pos
  have hquot_lo : c_γ ≤ (γ_m 0 0 * γ_m 1 1 - (γ_m 0 1) ^ 2) / γ_m 0 0 :=
    (le_div_iff₀ h00_pos).mpr hdet_bound
  have h01_sq : (γ_m 0 1) ^ 2 ≤ C_H ^ 2 := by
    have hdet_pos : 0 < γ_m 0 0 * γ_m 1 1 - (γ_m 0 1) ^ 2 :=
      lt_of_lt_of_le (mul_pos hc_γ h00_pos) hdet_bound
    have hprod_le : γ_m 0 0 * γ_m 1 1 ≤ C_H * C_H :=
      mul_le_mul h00_hi h11_hi (lt_of_lt_of_le hc_γ h11_lo).le hC_H.le
    nlinarith
  have h01_abs : |γ_m 0 1| ≤ C_H := by
    have hsq_abs : |γ_m 0 1| ^ 2 ≤ C_H ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (γ_m 0 1), hC_H]
  have hsqrt_c_pos : 0 < Real.sqrt c_γ := Real.sqrt_pos.mpr hc_γ
  have hc10_bound : |(Real.sqrt (γ_m 0 0))⁻¹| ≤ (Real.sqrt c_γ)⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr h00_pos))]
    exact inv_anti₀ hsqrt_c_pos (Real.sqrt_le_sqrt h00_lo)
  have hc21_bound :
      |(Real.sqrt ((γ_m 0 0 * γ_m 1 1 - (γ_m 0 1) ^ 2) / γ_m 0 0))⁻¹| ≤ (Real.sqrt c_γ)⁻¹ := by
    have hq_pos : 0 < (γ_m 0 0 * γ_m 1 1 - (γ_m 0 1) ^ 2) / γ_m 0 0 :=
      lt_of_lt_of_le hc_γ hquot_lo
    rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hq_pos))]
    exact inv_anti₀ hsqrt_c_pos (Real.sqrt_le_sqrt hquot_lo)
  have hc20_bound :
      |-(Real.sqrt ((γ_m 0 0 * γ_m 1 1 - (γ_m 0 1) ^ 2) / γ_m 0 0))⁻¹ *
        (γ_m 0 1 / γ_m 0 0)| ≤ (Real.sqrt c_γ)⁻¹ * (C_H / c_γ) := by
    rw [abs_mul, abs_neg, abs_div, abs_of_pos h00_pos]
    refine mul_le_mul hc21_bound ?_ (div_nonneg (abs_nonneg _) h00_pos.le)
      (inv_pos.mpr hsqrt_c_pos).le
    calc |γ_m 0 1| / γ_m 0 0
        ≤ C_H / γ_m 0 0 := div_le_div_of_nonneg_right h01_abs h00_pos.le
      _ ≤ C_H / c_γ := div_le_div_of_nonneg_left hC_H.le hc_γ h00_lo
  exact ⟨h00_lo, h00_hi, h11_lo, h11_hi, h01_abs, hquot_lo,
    hc10_bound, hc21_bound, hc20_bound⟩

/-- Angular directional derivative bridge `|pderiv4 (angIdx4 K) (bv_chart H i · C) z| ≤ ‖fderiv_y bv_c y‖`. -/
lemma abs_pderiv4_ang_bv_chart_le
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {u v : ℝ} {y : Vec2}
    (hu : u ∈ Set.Ioo H.u_min H.u_f) (hv : v ∈ Set.Ioo (-H.δ₀) 0)
    (hy : y ∈ (H.e_chart i).target) (K C : Fin 2) :
    let bv_c : Vec2 → Vec2 := fun y' =>
      mfderiv I₂ I₂ (H.e_chart i) ((H.e_chart i).symm y')
        (H.b_v u v ((H.e_chart i).symm y'))
    |pderiv4 (angIdx4 K) (fun w => bv_chart H i w C) (mkCollarVec4 u v y)| ≤
      ‖fderiv ℝ bv_c y‖ := by
  intro bv_c
  let z := mkCollarVec4 u v y
  have hz : z ∈ (collarChart4 H i).target := ⟨hu, hv, by simpa [z, angProj4_mkCollarVec4] using hy⟩
  let ι_ang : Vec2 → Vec4 := fun y' => mkCollarVec4 u v y'
  let L_ι : Vec2 →L[ℝ] Vec4 :=
    (EuclideanSpace.proj (0 : Fin 2) : Vec2 →L[ℝ] ℝ).smulRight (basisVec4 2) +
    (EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ).smulRight (basisVec4 3)
  have hι_ang_eq : ∀ y' : Vec2, ι_ang y' = mkCollarVec4 u v 0 + L_ι y' := by
    intro y'; ext μ; fin_cases μ <;> simp [ι_ang, L_ι, mkCollarVec4, mkVec4, basisVec4_apply]
  have hι_ang_fd : HasFDerivAt ι_ang L_ι y :=
    ((L_ι.hasFDerivAt (x := y)).const_add (mkCollarVec4 u v 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hι_ang_eq)
  have hbv_eq : ∀ y' : Vec2, bv_c y' = bv_chart H i (ι_ang y') := by
    intro y'
    unfold bv_chart
    dsimp only [bv_c, ι_ang]
    rw [mkCollarVec4_zero, mkCollarVec4_one]
    exact congrArg
      (fun y'' : Vec2 =>
        mfderiv I₂ I₂ (H.e_chart i) ((H.e_chart i).symm y'')
          (H.b_v u v ((H.e_chart i).symm y'')))
      (angProj4_mkCollarVec4 u v y').symm
  have hchain_D : ∀ D : Fin 2,
      HasFDerivAt (fun y' => bv_chart H i (ι_ang y') D)
        ((fderiv ℝ (fun w => bv_chart H i w D) z).comp L_ι) y := by
    intro D
    have hdD : HasFDerivAt (fun w => bv_chart H i w D)
        (fderiv ℝ (fun w => bv_chart H i w D) z) z :=
      ((contDiffAt_bv_chart_coord H i D hz).differentiableAt (by simp)).hasFDerivAt
    exact hdD.comp y hι_ang_fd
  let L_bv : Vec2 →L[ℝ] Vec2 :=
    ((fderiv ℝ (fun w => bv_chart H i w 0) z).comp L_ι).smulRight
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    ((fderiv ℝ (fun w => bv_chart H i w 1) z).comp L_ι).smulRight
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  let S_bv : ℝ × ℝ →L[ℝ] Vec2 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hbv_fd : HasFDerivAt bv_c L_bv y := by
    have hpair := (hchain_D 0).prodMk (hchain_D 1)
    have hcomp := (S_bv.hasFDerivAt (x := (bv_chart H i (ι_ang y) 0, bv_chart H i (ι_ang y) 1))).comp y hpair
    have hL_eq : S_bv.comp (((fderiv ℝ (fun w => bv_chart H i w 0) z).comp L_ι).prod
        ((fderiv ℝ (fun w => bv_chart H i w 1) z).comp L_ι)) = L_bv := by
      ext v2 D; fin_cases D <;> simp [S_bv, L_bv]
    rw [hL_eq] at hcomp
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y' => ?_)
    rw [hbv_eq y']
    ext D; fin_cases D <;> simp [S_bv]
  have hpd_eq : pderiv4 (angIdx4 K) (fun w => bv_chart H i w C) z =
      (fderiv ℝ bv_c y (EuclideanSpace.single K (1 : ℝ))) C := by
    rw [hbv_fd.fderiv]
    fin_cases K <;> fin_cases C <;>
      simp [L_bv, L_ι, pderiv4, angIdx4]
  rw [hpd_eq]
  have hcoord_le : ∀ v2 : Vec2, |v2 C| ≤ ‖v2‖ := fun v2 => by
    have hsq : |v2 C| ^ 2 ≤ ‖v2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, sq_abs]
      fin_cases C <;> simp [Real.norm_eq_abs, sq_abs] <;>
        nlinarith [sq_nonneg (v2 0), sq_nonneg (v2 1)]
    nlinarith [abs_nonneg (v2 C), norm_nonneg v2]
  have he_norm : ‖(EuclideanSpace.single K (1 : ℝ) : Vec2)‖ = 1 := by
    have hsq : ‖(EuclideanSpace.single K (1 : ℝ) : Vec2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases K <;> simp
    nlinarith [norm_nonneg (EuclideanSpace.single K (1 : ℝ) : Vec2)]
  calc |(fderiv ℝ bv_c y (EuclideanSpace.single K (1 : ℝ))) C|
      ≤ ‖fderiv ℝ bv_c y (EuclideanSpace.single K (1 : ℝ))‖ := hcoord_le _
    _ ≤ ‖fderiv ℝ bv_c y‖ * ‖(EuclideanSpace.single K (1 : ℝ) : Vec2)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ bv_c y‖ := by rw [he_norm, mul_one]

end CollarShearBridge

end TruthMines.Results.BlackHoleCauchyHorizonInextendibility
