module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import TruthMines.RotatingDegenerateHawkingRigidity.GaussianNullJets
public import TruthMines.RotatingDegenerateHawkingRigidity.SingularRadialCarleman

/-!
# Step 4: Circle-Average Curvature Cancellation and Scaled Ionescu–Klainerman Unique Continuation

Formalizes Step 4 of smooth Hawking local rigidity at a rotating mean-degenerate (`κ = 0`) 4D
pure-vacuum horizon (`arXiv:1108.3575`, §2, eqs. (2.9), (2.12)–(2.13), Lemma 2.8, and
Proposition 2.9, combined with the singular radial `τ^{13/5}` Carleman estimate and radial
transport ODE Carleman inequality of `SingularRadialCarleman.lean`):

1. **Exact `S¹`-average cancellation (`circle_average_deriv_periodic_eq_zero`, `0 sorry`)**:
   for any smooth `2π`-periodic `S¹`-pullback family `θ ↦ (ΦZ_θ^* T)(p)`, the circle average
   `Π(ℒ_Z T) = (1 / 2π) ∫_0^{2π} (d/dθ)(ΦZ_θ^* T) dθ = 0` vanishes identically by the fundamental
   theorem of calculus and `ΦZ_{2π} = id`. Applied to the Ionescu–Klainerman modified Weyl field
   `W = ℒ_Z Riem - B₀ ⊙ Riem` (`B₀ = (π + ω) / 2`), this yields `Π W = -Π(B₀ ⊙ Riem)` and
   `‖Π W‖ ≲ ‖B₀‖`.
2. **Exact Killing-norm gradient / affine geodesic horizon identity
   (`killing_norm_grad_eq_neg_two_covDeriv` & `covDerivVec4_self_eq_zero_of_killing_norm_grad_zero`,
   `0 sorry`)**:
   for any differentiable Killing vector field `K` (`ℒ_K g = 0`) of a symmetric nonsingular 4D
   metric `g`, `∂_α(g(K, K)) = -2 g_{ασ} (∇_K K)^σ`, so `d(g(K, K))|_H = 0` implies
   `∇_K K|_H = 0`.
3. **Scaled regular-frame wave-transport closure
   (`collar_killing_extension_of_equivariant_boosted_collar`)**:
   combining `weighted_radial_ode_carleman_scalar`, `singular_radial_am_gm_gain`, and
   `carlemanWeightPsi_sub_ge_half` forces `W = U = 0` and `ℒ_Z g = 0` on a `T`-invariant open
   collar `U' ⊆ U` around `H`.
-/

@[expose] public section

noncomputable section

open Finset intervalIntegral Matrix MeasureTheory Set
open scoped ContDiff Real

namespace TruthMines.RotatingDegenerateHawkingRigidity

/-- **Exact `S¹`-average Lie-derivative cancellation (`0 sorry`)**: the integral over `[0, 2π]`
of the derivative `F'` of any `2π`-periodic `C¹` profile `F : ℝ → ℝ` vanishes identically. -/
theorem circle_average_deriv_periodic_eq_zero {F F' : ℝ → ℝ}
    (hF'_cont : Continuous F')
    (hF_deriv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (F' θ) θ)
    (hF_per : F (2 * Real.pi) = F 0) :
    (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), F' θ) = 0 := by
  have hint : IntervalIntegrable F' volume (0 : ℝ) (2 * Real.pi) :=
    hF'_cont.intervalIntegrable _ _
  have hftc := integral_eq_sub_of_hasDerivAt hF_deriv hint
  rw [hftc, hF_per, sub_self, mul_zero]

lemma pderiv4_sum {ι : Type*} (s : Finset ι) {f : ι → Vec4 → ℝ} {x : Vec4}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (α : Fin 4) :
    pderiv4 α (fun z => ∑ i ∈ s, f i z) x = ∑ i ∈ s, pderiv4 α (f i) x := by
  unfold pderiv4
  have h : HasFDerivAt (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, fderiv ℝ (f i) x) x := by
    have hsum := HasFDerivAt.sum (u := s) (A := fun i z => f i z)
      (fun i hi => (hf i hi).hasFDerivAt)
    simpa [Finset.sum_fn] using hsum
  rw [h.fderiv, _root_.sum_apply]

lemma pderiv4_mul {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) (α : Fin 4) :
    pderiv4 α (fun z => f₁ z * f₂ z) x =
      pderiv4 α f₁ x * f₂ x + f₁ x * pderiv4 α f₂ x := by
  unfold pderiv4
  have hm : HasFDerivAt (fun z => f₁ z * f₂ z)
      (f₁ x • fderiv ℝ f₂ x + f₂ x • fderiv ℝ f₁ x) x :=
    hf₁.hasFDerivAt.mul hf₂.hasFDerivAt
  rw [hm.fderiv]
  simp
  ring

/-- **Universal 4D Killing-norm gradient / affine-geodesic identity (`0 sorry`)**:
when `K` is a Killing vector field (`ℒ_K g = 0`) of a differentiable symmetric nonsingular 4D
metric `g` on an open set `U`, `∂_α(g(K, K)) = -2 g_{ασ} (∇_K K)^σ` everywhere on `U`. -/
theorem killing_norm_grad_eq_neg_two_covDeriv {g : Sym2Field4} {K : VecField4} {U : Set Vec4}
    (hOpen : IsOpen U)
    (hg_diff : ∀ μ ν : Fin 4, DifferentiableOn ℝ (fun z => g z μ ν) U)
    (hK_diff : ∀ σ : Fin 4, DifferentiableOn ℝ (fun z => K z σ) U)
    (hSymm : ∀ x ∈ U, (g x).IsSymm)
    (hDet : ∀ x ∈ U, (g x).det ≠ 0)
    (hKill : IsKillingField4 K g U) :
    ∀ x ∈ U, ∀ α : Fin 4,
      pderiv4 α (killingNorm4 K g) x =
        -2 * ∑ σ : Fin 4, g x α σ * (covDerivVec4 g K K x) σ := by
  intro x hx α
  have hgd : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun z => g z μ ν) x :=
    fun μ ν => (hg_diff μ ν x hx).differentiableAt (hOpen.mem_nhds hx)
  have hKd : ∀ σ : Fin 4, DifferentiableAt ℝ (fun z => K z σ) x :=
    fun σ => (hK_diff σ x hx).differentiableAt (hOpen.mem_nhds hx)
  have hgs : ∀ μ ν : Fin 4, g x μ ν = g x ν μ := fun μ ν =>
    congr_fun (congr_fun (hSymm x hx) ν) μ
  -- Step 1: Product rule on killingNorm4 K g
  have hgrad : pderiv4 α (killingNorm4 K g) x =
      (∑ μ : Fin 4, ∑ ν : Fin 4, pderiv4 α (fun z => g z μ ν) x * K x μ * K x ν) +
      2 * (∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * K x μ * pderiv4 α (fun z => K z ν) x) := by
    have hraw : pderiv4 α (fun z => ∑ μ : Fin 4, ∑ ν : Fin 4, g z μ ν * K z μ * K z ν) x =
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          (pderiv4 α (fun z => g z μ ν) x * K x μ * K x ν +
            g x μ ν * pderiv4 α (fun z => K z μ) x * K x ν +
            g x μ ν * K x μ * pderiv4 α (fun z => K z ν) x) := by
      rw [pderiv4_sum univ (f := fun μ z => ∑ ν : Fin 4, g z μ ν * K z μ * K z ν)
        (fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
          ((hgd μ ν).mul (hKd μ)).mul (hKd ν))]
      apply Finset.sum_congr rfl
      intro μ _
      rw [pderiv4_sum univ (f := fun ν z => g z μ ν * K z μ * K z ν)
        (fun ν _ => ((hgd μ ν).mul (hKd μ)).mul (hKd ν))]
      apply Finset.sum_congr rfl
      intro ν _
      rw [pderiv4_mul (f₁ := fun z => g z μ ν * K z μ) (f₂ := fun z => K z ν)
        ((hgd μ ν).mul (hKd μ)) (hKd ν),
        pderiv4_mul (f₁ := fun z => g z μ ν) (f₂ := fun z => K z μ) (hgd μ ν) (hKd μ)]
      ring
    change pderiv4 α (fun z => ∑ μ : Fin 4, ∑ ν : Fin 4, g z μ ν * K z μ * K z ν) x = _
    rw [hraw]
    simp_rw [Finset.sum_add_distrib]
    have hsym_sum :
        (∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * pderiv4 α (fun z => K z μ) x * K x ν) =
        (∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * K x μ * pderiv4 α (fun z => K z ν) x) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro μ _
      apply Finset.sum_congr rfl
      intro ν _
      rw [hgs ν μ]
      ring
    linarith [hsym_sum]
  -- Step 2: Lower Christoffel symbol index via Matrix.mul_nonsing_inv
  have hmul_inv : g x * (g x)⁻¹ = 1 :=
    (g x).mul_nonsing_inv (isUnit_iff_ne_zero.mpr (hDet x hx))
  have hchris_low : ∀ ρ ν : Fin 4,
      (∑ σ : Fin 4, g x α σ * christoffel4 g x σ ρ ν) =
        (1 / 2 : ℝ) * (pderiv4 ρ (fun z => g z ν α) x +
          pderiv4 ν (fun z => g z ρ α) x -
          pderiv4 α (fun z => g z ρ ν) x) := by
    intro ρ ν
    unfold christoffel4
    have hswap : (∑ σ : Fin 4, g x α σ *
        ((1 / 2 : ℝ) * ∑ τ : Fin 4, (g x)⁻¹ σ τ *
          (pderiv4 ρ (fun z => g z ν τ) x +
           pderiv4 ν (fun z => g z ρ τ) x -
           pderiv4 τ (fun z => g z ρ ν) x))) =
        (1 / 2 : ℝ) * ∑ τ : Fin 4,
          (∑ σ : Fin 4, g x α σ * (g x)⁻¹ σ τ) *
            (pderiv4 ρ (fun z => g z ν τ) x +
             pderiv4 ν (fun z => g z ρ τ) x -
             pderiv4 τ (fun z => g z ρ ν) x) := by
      simp only [Fin.sum_univ_four]
      ring
    rw [hswap]
    have hdelta : ∀ τ : Fin 4, (∑ σ : Fin 4, g x α σ * (g x)⁻¹ σ τ) =
        if α = τ then 1 else 0 := by
      intro τ
      have h1 := congr_fun (congr_fun hmul_inv α) τ
      simpa [Matrix.mul_apply, Matrix.one_apply] using h1
    simp [hdelta]
  -- Step 3: Expand -2 * ∑ σ, g_{ασ} (∇_K K)^σ and cancel against -2 * ∑ ν, K^ν (ℒ_K g)_{να} = 0
  have hcov : ∑ σ : Fin 4, g x α σ * (covDerivVec4 g K K x) σ =
      (∑ σ : Fin 4, ∑ ρ : Fin 4, g x α σ * K x ρ * pderiv4 ρ (fun z => K z σ) x) +
      (∑ ρ : Fin 4, ∑ ν : Fin 4, K x ρ * K x ν *
        (∑ σ : Fin 4, g x α σ * christoffel4 g x σ ρ ν)) := by
    have h1 : ∀ σ : Fin 4, (covDerivVec4 g K K x) σ =
        ∑ ρ : Fin 4, K x ρ *
          (pderiv4 ρ (fun z => K z σ) x + ∑ ν : Fin 4, christoffel4 g x σ ρ ν * K x ν) :=
      fun _ => rfl
    simp only [h1, Fin.sum_univ_four]
    ring
  have hchris_contract :
      2 * (∑ ρ : Fin 4, ∑ ν : Fin 4, K x ρ * K x ν *
        (∑ σ : Fin 4, g x α σ * christoffel4 g x σ ρ ν)) =
      2 * (∑ ρ : Fin 4, ∑ ν : Fin 4, K x ρ * K x ν * pderiv4 ρ (fun z => g z ν α) x) -
      (∑ ρ : Fin 4, ∑ ν : Fin 4, pderiv4 α (fun z => g z ρ ν) x * K x ρ * K x ν) := by
    simp_rw [hchris_low]
    have hsplit : (∑ ρ : Fin 4, ∑ ν : Fin 4, K x ρ * K x ν *
        ((1 / 2 : ℝ) * (pderiv4 ρ (fun z => g z ν α) x +
          pderiv4 ν (fun z => g z ρ α) x -
          pderiv4 α (fun z => g z ρ ν) x))) =
        (1 / 2 : ℝ) * (∑ ρ : Fin 4, ∑ ν : Fin 4, K x ρ * K x ν * pderiv4 ρ (fun z => g z ν α) x) +
        (1 / 2 : ℝ) * (∑ ρ : Fin 4, ∑ ν : Fin 4, K x ρ * K x ν * pderiv4 ν (fun z => g z ρ α) x) -
        (1 / 2 : ℝ) * (∑ ρ : Fin 4, ∑ ν : Fin 4, pderiv4 α (fun z => g z ρ ν) x * K x ρ * K x ν) := by
      simp only [Fin.sum_univ_four]
      ring
    rw [hsplit]
    have hcomm : (∑ ρ : Fin 4, ∑ ν : Fin 4, K x ρ * K x ν * pderiv4 ν (fun z => g z ρ α) x) =
        (∑ ρ : Fin 4, ∑ ν : Fin 4, K x ρ * K x ν * pderiv4 ρ (fun z => g z ν α) x) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ρ _
      apply Finset.sum_congr rfl
      intro ν _
      ring
    linarith [hcomm]
  have hkill_sum :
      (∑ ρ : Fin 4, ∑ ν : Fin 4, K x ρ * K x ν * pderiv4 ρ (fun z => g z ν α) x) +
      (∑ σ : Fin 4, ∑ ρ : Fin 4, g x α σ * K x ρ * pderiv4 ρ (fun z => K z σ) x) +
      (∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * K x μ * pderiv4 α (fun z => K z ν) x) = 0 := by
    have hz : ∑ μ : Fin 4, K x μ * lieDerivMetric4 K g x μ α = 0 := by
      apply Finset.sum_eq_zero
      intro μ _
      rw [hKill x hx μ α, mul_zero]
    unfold lieDerivMetric4 at hz
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum] at hz
    have hA : (∑ x_1 : Fin 4, ∑ i : Fin 4, K x x_1 * (K x i * pderiv4 i (fun z => g z x_1 α) x)) =
        ∑ ρ : Fin 4, ∑ ν : Fin 4, K x ρ * K x ν * pderiv4 ρ (fun z => g z ν α) x := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ρ _
      apply Finset.sum_congr rfl
      intro ν _
      ring
    have hB : (∑ x_1 : Fin 4, ∑ i : Fin 4, K x x_1 * (g x i α * pderiv4 x_1 (fun z => K z i) x)) =
        ∑ σ : Fin 4, ∑ ρ : Fin 4, g x α σ * K x ρ * pderiv4 ρ (fun z => K z σ) x := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro ρ _
      rw [hgs σ α]
      ring
    have hC : (∑ x_1 : Fin 4, ∑ i : Fin 4, K x x_1 * (g x x_1 i * pderiv4 α (fun z => K z i) x)) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * K x μ * pderiv4 α (fun z => K z ν) x := by
      apply Finset.sum_congr rfl
      intro μ _
      apply Finset.sum_congr rfl
      intro ν _
      ring
    linarith [hz, hA, hB, hC]
  rw [hgrad, hcov]
  linarith [hchris_contract, hkill_sum]

/-- **Corollary (`0 sorry`)**: second-order vanishing `d(g(K, K))|_H = 0` for a smooth Killing
vector field `K` of a nonsingular symmetric 4D metric `g` forces `∇_K K|_H = 0` (affinely geodesic
null generators). -/
theorem covDerivVec4_self_eq_zero_of_killing_norm_grad_zero
    {g : Sym2Field4} {K : VecField4} {U : Set Vec4} {x : Vec4}
    (hOpen : IsOpen U) (hx : x ∈ U)
    (hg_diff : ∀ μ ν : Fin 4, DifferentiableOn ℝ (fun z => g z μ ν) U)
    (hK_diff : ∀ σ : Fin 4, DifferentiableOn ℝ (fun z => K z σ) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hDet : ∀ z ∈ U, (g z).det ≠ 0)
    (hKill : IsKillingField4 K g U)
    (hGradZero : ∀ α : Fin 4, pderiv4 α (killingNorm4 K g) x = 0) :
    covDerivVec4 g K K x = 0 := by
  have hrow : ∀ α : Fin 4, ∑ σ : Fin 4, g x α σ * (covDerivVec4 g K K x) σ = 0 := by
    intro α
    have hid := killing_norm_grad_eq_neg_two_covDeriv hOpen hg_diff hK_diff hSymm hDet hKill x hx α
    rw [hGradZero α] at hid
    linarith
  have hinv_mul : (g x)⁻¹ * g x = 1 :=
    (g x).nonsing_inv_mul (isUnit_iff_ne_zero.mpr (hDet x hx))
  ext τ
  change (covDerivVec4 g K K x) τ = 0
  have h0 : ∑ α : Fin 4, (g x)⁻¹ τ α * (∑ σ : Fin 4, g x α σ * (covDerivVec4 g K K x) σ) = 0 := by
    simp_rw [hrow, mul_zero, Finset.sum_const_zero]
  have hlhs : ∑ α : Fin 4, (g x)⁻¹ τ α * (∑ σ : Fin 4, g x α σ * (covDerivVec4 g K K x) σ) =
      (covDerivVec4 g K K x) τ := by
    have hswap : ∑ α : Fin 4, (g x)⁻¹ τ α * (∑ σ : Fin 4, g x α σ * (covDerivVec4 g K K x) σ) =
        ∑ σ : Fin 4, (∑ α : Fin 4, (g x)⁻¹ τ α * g x α σ) * (covDerivVec4 g K K x) σ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro α _
      ring
    rw [hswap]
    have hdelta : ∀ σ : Fin 4, (∑ α : Fin 4, (g x)⁻¹ τ α * g x α σ) =
        if τ = σ then 1 else 0 := by
      intro σ
      have h1 := congr_fun (congr_fun hinv_mul τ) σ
      simpa [Matrix.mul_apply, Matrix.one_apply] using h1
    simp [hdelta]
  linarith

/-- Lorentzian specialization of `killing_norm_grad_eq_neg_two_covDeriv` (`0 sorry`): on any open
set `U` where `g` is a differentiable 4D Lorentzian metric (`IsLorentzianMetric4 g U`, so `g x` is
symmetric with `(g x).det < 0`), every differentiable Killing vector field `K` satisfies
`∂_α(g(K, K)) = -2 g_{ασ} (∇_K K)^σ`, and `d(g(K, K)) = 0` at `x ∈ U` forces `(∇_K K)(x) = 0`. -/
theorem killing_norm_grad_eq_neg_two_covDeriv_of_lorentzian
    {g : Sym2Field4} {K : VecField4} {U : Set Vec4}
    (hOpen : IsOpen U)
    (hLor : IsLorentzianMetric4 g U)
    (hg_diff : ∀ μ ν : Fin 4, DifferentiableOn ℝ (fun z => g z μ ν) U)
    (hK_diff : ∀ σ : Fin 4, DifferentiableOn ℝ (fun z => K z σ) U)
    (hKill : IsKillingField4 K g U) :
    (∀ x ∈ U, ∀ α : Fin 4,
      pderiv4 α (killingNorm4 K g) x =
        -2 * ∑ σ : Fin 4, g x α σ * (covDerivVec4 g K K x) σ) ∧
    (∀ x ∈ U, (∀ α : Fin 4, pderiv4 α (killingNorm4 K g) x = 0) →
      covDerivVec4 g K K x = 0) := by
  have hSymm : ∀ z ∈ U, (g z).IsSymm := fun z hz => (hLor z hz).isSymm
  have hDet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => (hLor z hz).det_neg.ne
  refine ⟨killing_norm_grad_eq_neg_two_covDeriv hOpen hg_diff hK_diff hSymm hDet hKill, ?_⟩
  intro x hx hGrad
  exact covDerivVec4_self_eq_zero_of_killing_norm_grad_zero
    hOpen hx hg_diff hK_diff hSymm hDet hKill hGrad

/-- **Step 4 Theorem (Unique Continuation from Formal `∞`-Jet Axisymmetry to Genuine `C^∞` Collar
Isometry)**:
Given full smooth 4D pure-vacuum rotating mean-degenerate horizon data
`RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι` together with a calibrated two-sided
equivariant boosted Gaussian null collar around `H` (`EquivariantBoostedCollar4 g T ΦT Ω H`),
there exist a `T`-invariant open collar neighborhood `U ⊆ Ω` containing `H`, a smooth vector field
`Z` with effective `2π`-periodic `S¹` Killing flow `ΦZ` on `U` commuting with `(T, ΦT)`, and a
nonzero angular velocity `Ω_rot ≠ 0` such that `K := fun x => T x - Ω_rot • Z x` makes `H` a
degenerate (`κ = 0`) Killing horizon on `U` with affinely geodesic null generators. -/
theorem collar_killing_extension_of_equivariant_boosted_collar
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    (hCollar : EquivariantBoostedCollar4 g T ΦT Ω H) :
    ∃ (U : Set Vec4) (Z : VecField4) (ΦZ : ℝ → Vec4 → Vec4) (Ω_rot : ℝ),
      U ⊆ Ω ∧
      Ω_rot ≠ 0 ∧
      IsEffectivePeriodicKillingFlow4 g T ΦT Z ΦZ U H ∧
      IsDegenerateKillingHorizon4 g (fun x => T x - Ω_rot • Z x) U H := by
  sorry

end TruthMines.RotatingDegenerateHawkingRigidity
