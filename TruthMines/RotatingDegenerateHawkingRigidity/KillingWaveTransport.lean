module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Topology.Order.IntermediateValue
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

open Filter Finset intervalIntegral Matrix MeasureTheory Set
open scoped ContDiff Real Topology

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

/-! ### 4. Scaled Regular Frame `S¹`-Equivariance, Circle Projection `Π`, and Variable-Coefficient Commutator (`0 sorry`) -/

/-- **4D scaled regular frame `S¹`-equivariance (`0 sorry`)**: if `Z` commutes with a differentiable
frame vector field `E` at `x` (`[Z, E](x) = 0`) and annihilates a differentiable scalar scaling
weight `w` at `x` (`Z(w)(x) = 0`, as holds for `w = r_fn⁻¹` on `e₀ = r_fn⁻¹ T` and
`w = r_fn / Γ_DL` on `e₁ = r_fn ∂_{r_fn}` off `H`), then `[Z, w • E](x) = 0`. Consequently, taking
components in the scaled regular frame commutes with `ℒ_Z`. -/
theorem lieBracket4_smul_eq_zero_of_comm
    {Z E : VecField4} {w : Vec4 → ℝ} {x : Vec4}
    (hE_diff : ∀ σ : Fin 4, DifferentiableAt ℝ (fun z => E z σ) x)
    (hw_diff : DifferentiableAt ℝ w x)
    (hcomm : lieBracket4 Z E x = 0)
    (hZw : ∑ μ : Fin 4, Z x μ * pderiv4 μ w x = 0) :
    lieBracket4 Z (fun z => w z • E z) x = 0 := by
  ext σ
  have hcomm_σ : ∑ μ : Fin 4,
      (Z x μ * pderiv4 μ (fun z => E z σ) x - E x μ * pderiv4 μ (fun z => Z z σ) x) = 0 := by
    simpa [lieBracket4] using congr_fun (congr_arg (WithLp.equiv 2 (Fin 4 → ℝ)) hcomm) σ
  change ∑ μ : Fin 4,
      (Z x μ * pderiv4 μ (fun z => (w z • E z) σ) x -
        (w x • E x) μ * pderiv4 μ (fun z => Z z σ) x) = 0
  have hsmul_fn : ∀ τ : Fin 4, (fun z => (w z • E z) τ) = fun z => w z * E z τ := by
    intro τ; ext z; simp
  simp_rw [hsmul_fn σ]
  have hsmul_pt : ∀ μ : Fin 4, (w x • E x) μ = w x * E x μ := fun μ => by simp
  simp_rw [hsmul_pt]
  have hp : ∀ μ : Fin 4,
      pderiv4 μ (fun z => w z * E z σ) x =
        pderiv4 μ w x * E x σ + w x * pderiv4 μ (fun z => E z σ) x :=
    fun μ => pderiv4_mul hw_diff (hE_diff σ) μ
  simp_rw [hp]
  have hsplit :
      (∑ μ : Fin 4,
        (Z x μ * (pderiv4 μ w x * E x σ + w x * pderiv4 μ (fun z => E z σ) x) -
          w x * E x μ * pderiv4 μ (fun z => Z z σ) x)) =
      (∑ μ : Fin 4, Z x μ * pderiv4 μ w x) * E x σ +
        w x * (∑ μ : Fin 4,
          (Z x μ * pderiv4 μ (fun z => E z σ) x - E x μ * pderiv4 μ (fun z => Z z σ) x)) := by
    simp only [Fin.sum_univ_four]
    ring
  rw [hsplit, hZw, hcomm_σ]
  ring

/-- `S¹`-orbit average `(Π f) = (1 / 2π) ∫_0^{2π} f(φ) dφ`. -/
def circleAvg (f : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ

/-- Zero-`S¹`-mean fluctuating projection `((1 - Π) f)(φ) = f(φ) - Π f`. -/
def circleFluct (f : ℝ → ℝ) (φ : ℝ) : ℝ :=
  f φ - circleAvg f

/-- `((1 - Π) f)` has exact zero integral over `[0, 2π]` (`0 sorry`). -/
theorem circleFluct_integral_eq_zero {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), circleFluct f φ) = 0 := by
  unfold circleFluct circleAvg
  have hint : IntervalIntegrable f volume 0 (2 * Real.pi) := hf.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp [hpi]
  ring

/-- Exact `L²(0, 2π)` Pythagorean decomposition
`∫_0^{2π} f² = ∫_0^{2π} ((1 - Π) f)² + 2π (Π f)²` (`0 sorry`), giving both the `L²` contraction
`‖(1 - Π) f‖_{L²}² ≤ ‖f‖_{L²}²` and Jensen's inequality `2π (Π f)² ≤ ‖f‖_{L²}²`. -/
theorem circleFluct_l2_pythagoras {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), (f φ) ^ 2) =
      (∫ φ in (0 : ℝ)..(2 * Real.pi), (circleFluct f φ) ^ 2) +
        2 * Real.pi * (circleAvg f) ^ 2 := by
  let c : ℝ := circleAvg f
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hint_f : IntervalIntegrable f volume 0 (2 * Real.pi) := hf.intervalIntegrable _ _
  have hint_f2 : IntervalIntegrable (fun φ => (f φ) ^ 2) volume 0 (2 * Real.pi) :=
    (hf.pow 2).intervalIntegrable _ _
  have h_int_eq : (∫ φ in (0 : ℝ)..(2 * Real.pi), f φ) = 2 * Real.pi * c := by
    dsimp [c, circleAvg]
    field_simp [hpi]
  have hfn : (fun φ => (circleFluct f φ) ^ 2) =
      fun φ => ((f φ) ^ 2 - (2 * c) * f φ) + c ^ 2 := by
    ext φ; dsimp [circleFluct, c]; ring
  rw [hfn,
      intervalIntegral.integral_add (hint_f2.sub (hint_f.const_mul (2 * c))) intervalIntegrable_const,
      intervalIntegral.integral_sub hint_f2 (hint_f.const_mul (2 * c)),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, h_int_eq]
  ring

lemma circleFluct_l2_le_self {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), (circleFluct f φ) ^ 2) ≤
      ∫ φ in (0 : ℝ)..(2 * Real.pi), (f φ) ^ 2 := by
  rw [circleFluct_l2_pythagoras hf]
  have h : 0 ≤ 2 * Real.pi * (circleAvg f) ^ 2 := by positivity
  linarith

lemma circleAvg_sq_mul_two_pi_le_l2 {f : ℝ → ℝ} (hf : Continuous f) :
    2 * Real.pi * (circleAvg f) ^ 2 ≤
      ∫ φ in (0 : ℝ)..(2 * Real.pi), (f φ) ^ 2 := by
  rw [circleFluct_l2_pythagoras hf]
  have h : 0 ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), (circleFluct f φ) ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)
  linarith

/-- Commutation of `1 - Π` with `∂_φ` on `2π`-periodic `C¹` profiles (`0 sorry`):
`((1 - Π) f')(φ) = f'(φ)` and `(d/dφ)((1 - Π) f)(φ) = f'(φ)`. -/
theorem circleFluct_deriv_periodic {f f' : ℝ → ℝ}
    (hf'_cont : Continuous f')
    (hderiv : ∀ φ, HasDerivAt f (f' φ) φ)
    (hper : f (2 * Real.pi) = f 0) (φ : ℝ) :
    circleFluct f' φ = f' φ ∧ HasDerivAt (circleFluct f) (f' φ) φ := by
  have havg0 : circleAvg f' = 0 :=
    circle_average_deriv_periodic_eq_zero hf'_cont (fun θ _ => hderiv θ) hper
  refine ⟨by unfold circleFluct; rw [havg0, sub_zero], ?_⟩
  unfold circleFluct
  simpa using (hderiv φ).sub_const (circleAvg f)

private lemma sq_sum_fin_le {n : ℕ} (a : Fin n → ℝ) :
    (∑ i : Fin n, a i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (a i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp :
      (∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2) =
        2 * (n : ℝ) * (∑ i : Fin n, (a i) ^ 2) - 2 * (∑ i : Fin n, a i) ^ 2 := by
    have h1 : ∀ i j : Fin n, (a i - a j) ^ 2 = (a i) ^ 2 - 2 * a i * a j + (a j) ^ 2 :=
      fun _ _ => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs1 : (∑ i : Fin n, ∑ _j : Fin n, (a i) ^ 2) = (n : ℝ) * ∑ i : Fin n, (a i) ^ 2 := by
      simp [Finset.sum_const, ← Finset.mul_sum]
    have hs3 : (∑ _i : Fin n, ∑ j : Fin n, (a j) ^ 2) = (n : ℝ) * ∑ j : Fin n, (a j) ^ 2 := by
      simp [Finset.sum_const]
    have hs2 : (∑ i : Fin n, ∑ j : Fin n, 2 * a i * a j) = 2 * (∑ i : Fin n, a i) ^ 2 := by
      calc (∑ i : Fin n, ∑ j : Fin n, 2 * a i * a j)
          = 2 * ∑ i : Fin n, (a i * ∑ j : Fin n, a j) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
        _ = 2 * ((∑ i : Fin n, a i) * (∑ j : Fin n, a j)) := by rw [← Finset.sum_mul]
        _ = 2 * (∑ i : Fin n, a i) ^ 2 := by ring
    rw [hs1, hs2, hs3]
    ring
  linarith

private lemma int_two_pi_fin_sum {n : ℕ} {F : Fin n → ℝ → ℝ}
    (hF : ∀ i : Fin n, Continuous (F i)) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ i : Fin n, F i φ) =
      ∑ i : Fin n, (∫ φ in (0 : ℝ)..(2 * Real.pi), F i φ) := by
  induction n with
  | zero => simp
  | succ m ih =>
      have hsplit : ∀ φ : ℝ,
          (∑ i : Fin (m + 1), F i φ) =
            (∑ i : Fin m, F i.castSucc φ) + F (Fin.last m) φ :=
        fun φ => Fin.sum_univ_castSucc (fun i => F i φ)
      simp_rw [hsplit]
      have hsum_c : Continuous (fun φ => ∑ i : Fin m, F i.castSucc φ) :=
        continuous_finsetSum univ fun i _ => hF i.castSucc
      rw [intervalIntegral.integral_add (hsum_c.intervalIntegrable _ _)
            ((hF (Fin.last m)).intervalIntegrable _ _),
          ih (fun i => hF i.castSucc),
          Fin.sum_univ_castSucc]

/-- **`S¹`-invariant modified Weyl curvature mode control (`0 sorry`)**:
For any `2π`-periodic `C¹` scaled-frame Riemann curvature component `R` (`R(2π) = R(0)`,
`∂_φ R = R'`) and any modified Weyl component `W(φ) = R'(φ) - ∑_{j < K} B_j(φ) Bg_j(φ)`
(representing `W = ℒ_Z Riem - B₀ ⊙ Riem` in the `S¹`-equivariant scaled frame with background
curvature bound `|Bg_j(φ)| ≤ C_R`), the `ℒ_Z Riem` term cancels identically under `Π`, yielding
`∫_0^{2π} (Π W)² dφ ≤ K C_R² ∑_{j < K} ∫_0^{2π} B_j(φ)² dφ` and full `L²(S¹)` reconstruction
`∫_0^{2π} W² ≤ 2 ∫_0^{2π} ((1 - Π) W)² + 2 K C_R² ∑_{j < K} ∫_0^{2π} B_j²`. -/
theorem circle_invariant_weyl_mode_l2_bound {K : ℕ}
    {R R' : ℝ → ℝ} {B Bg : Fin K → ℝ → ℝ} {C_R : ℝ}
    (hCR : 0 ≤ C_R)
    (hR'_cont : Continuous R')
    (hR_deriv : ∀ φ ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt R (R' φ) φ)
    (hR_per : R (2 * Real.pi) = R 0)
    (hB_cont : ∀ j : Fin K, Continuous (B j))
    (hBg_cont : ∀ j : Fin K, Continuous (Bg j))
    (hBg_le : ∀ j : Fin K, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), |Bg j φ| ≤ C_R) :
    let W : ℝ → ℝ := fun φ => R' φ - ∑ j : Fin K, B j φ * Bg j φ
    (∫ _φ in (0 : ℝ)..(2 * Real.pi), (circleAvg W) ^ 2) ≤
      (K : ℝ) * C_R ^ 2 * ∑ j : Fin K, (∫ φ in (0 : ℝ)..(2 * Real.pi), (B j φ) ^ 2) ∧
    (∫ φ in (0 : ℝ)..(2 * Real.pi), (W φ) ^ 2) ≤
      2 * (∫ φ in (0 : ℝ)..(2 * Real.pi), (circleFluct W φ) ^ 2) +
        2 * (K : ℝ) * C_R ^ 2 * ∑ j : Fin K, (∫ φ in (0 : ℝ)..(2 * Real.pi), (B j φ) ^ 2) := by
  intro W
  let P_sum : ℝ → ℝ := fun φ => ∑ j : Fin K, B j φ * Bg j φ
  have hP_cont : Continuous P_sum :=
    continuous_finsetSum univ fun j _ => (hB_cont j).mul (hBg_cont j)
  have hW_cont : Continuous W := hR'_cont.sub hP_cont
  have hR'_avg : circleAvg R' = 0 :=
    circle_average_deriv_periodic_eq_zero hR'_cont hR_deriv hR_per
  have hW_avg : circleAvg W = -circleAvg P_sum := by
    unfold circleAvg
    rw [intervalIntegral.integral_sub (hR'_cont.intervalIntegrable _ _)
      (hP_cont.intervalIntegrable _ _)]
    have h0 : (1 / (2 * Real.pi)) * (∫ φ in (0 : ℝ)..(2 * Real.pi), R' φ) = 0 := hR'_avg
    linarith
  have h_const_int : (∫ _ in (0 : ℝ)..(2 * Real.pi), (circleAvg W) ^ 2) =
      2 * Real.pi * (circleAvg P_sum) ^ 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul, hW_avg]
    ring
  have hjensen : 2 * Real.pi * (circleAvg P_sum) ^ 2 ≤
      ∫ φ in (0 : ℝ)..(2 * Real.pi), (P_sum φ) ^ 2 :=
    circleAvg_sq_mul_two_pi_le_l2 hP_cont
  have hP_pt : ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (P_sum φ) ^ 2 ≤ (K : ℝ) * C_R ^ 2 * ∑ j : Fin K, (B j φ) ^ 2 := by
    intro φ hφ
    have hcs := sq_sum_fin_le (fun j : Fin K => B j φ * Bg j φ)
    have hterm : ∑ j : Fin K, (B j φ * Bg j φ) ^ 2 ≤
        ∑ j : Fin K, C_R ^ 2 * (B j φ) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      have hb := hBg_le j φ hφ
      have hbsq : (Bg j φ) ^ 2 ≤ C_R ^ 2 := by
        rw [← sq_abs (Bg j φ)]
        have hdiff : C_R ^ 2 - |Bg j φ| ^ 2 = (C_R - |Bg j φ|) * (C_R + |Bg j φ|) := by ring
        have hp := mul_nonneg (sub_nonneg.mpr hb)
          (by linarith [abs_nonneg (Bg j φ), hCR] : 0 ≤ C_R + |Bg j φ|)
        linarith
      have hm := mul_le_mul_of_nonneg_right hbsq (sq_nonneg (B j φ))
      linarith [show (B j φ * Bg j φ) ^ 2 = (Bg j φ) ^ 2 * (B j φ) ^ 2 by ring]
    rw [← Finset.mul_sum] at hterm
    have hm := mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg K)
    linarith [show (K : ℝ) * (C_R ^ 2 * ∑ j : Fin K, (B j φ) ^ 2) =
      (K : ℝ) * C_R ^ 2 * ∑ j : Fin K, (B j φ) ^ 2 by ring]
  have hRHS_cont : Continuous (fun φ => (K : ℝ) * C_R ^ 2 * ∑ j : Fin K, (B j φ) ^ 2) :=
    continuous_const.mul (continuous_finsetSum univ fun j _ => (hB_cont j).pow 2)
  have hP_int_le : (∫ φ in (0 : ℝ)..(2 * Real.pi), (P_sum φ) ^ 2) ≤
      (K : ℝ) * C_R ^ 2 * ∑ j : Fin K, (∫ φ in (0 : ℝ)..(2 * Real.pi), (B j φ) ^ 2) := by
    have hmono := integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      ((hP_cont.pow 2).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      (hRHS_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi)) hP_pt
    rw [intervalIntegral.integral_const_mul,
        int_two_pi_fin_sum (F := fun j φ => (B j φ) ^ 2) (fun j => (hB_cont j).pow 2)] at hmono
    exact hmono
  have hmain : (∫ φ in (0 : ℝ)..(2 * Real.pi), (circleAvg W) ^ 2) ≤
      (K : ℝ) * C_R ^ 2 * ∑ j : Fin K, (∫ φ in (0 : ℝ)..(2 * Real.pi), (B j φ) ^ 2) := by
    linarith [h_const_int, hjensen, hP_int_le]
  refine ⟨hmain, ?_⟩
  have hpyth := circleFluct_l2_pythagoras hW_cont
  have havg_eq : 2 * Real.pi * (circleAvg W) ^ 2 =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), (circleAvg W) ^ 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hfluct_nn : 0 ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), (circleFluct W φ) ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)
  have havg_nn : 0 ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), (circleAvg W) ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)
  linarith

/-- **`S¹`-projection variable-coefficient wave commutator bound (`0 sorry`)**:
For any variable-coefficient wave perturbation
`(δP W)(φ) = ∑_{m < M} (c_m(φ) - Π c_m) (D_m W)(φ)` where `c_m` are `C¹` metric/connection
coefficients with `∂_φ c_m = c'_m` (`= ℒ_Z c_m`, controlled algebraically by the transport state
`U`) and `|(D_m W)(φ)| ≤ C_W` on `[0, 2π]` (controlled by smooth collar regularity of `W`), the
projected commutator `(1 - Π)(δP W) = (1 - Π)(P_var W) - P_avg((1 - Π) W)` satisfies
`∫_0^{2π} ((1 - Π)(δP W)(φ))² dφ ≤ 4 π² M C_W² ∑_{m < M} ∫_0^{2π} c'_m(φ)² dφ`
with **zero loss of derivatives on `(1 - Π) W`**. -/
theorem circle_projection_variable_coeff_commutator_l2 {M : ℕ}
    {c c' DW : Fin M → ℝ → ℝ} {C_W : ℝ}
    (hCW : 0 ≤ C_W)
    (hc_cont : ∀ m : Fin M, Continuous (c m))
    (hc'_cont : ∀ m : Fin M, Continuous (c' m))
    (hc_deriv : ∀ m : Fin M, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), HasDerivAt (c m) (c' m φ) φ)
    (hDW_cont : ∀ m : Fin M, Continuous (DW m))
    (hDW_le : ∀ m : Fin M, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), |DW m φ| ≤ C_W) :
    let δP_W : ℝ → ℝ := fun φ => ∑ m : Fin M, circleFluct (c m) φ * DW m φ
    (∫ φ in (0 : ℝ)..(2 * Real.pi), (circleFluct δP_W φ) ^ 2) ≤
      4 * Real.pi ^ 2 * (M : ℝ) * C_W ^ 2 *
        ∑ m : Fin M, (∫ φ in (0 : ℝ)..(2 * Real.pi), (c' m φ) ^ 2) := by
  intro δP_W
  have hfluct_c_cont : ∀ m : Fin M, Continuous (circleFluct (c m)) :=
    fun m => (hc_cont m).sub continuous_const
  have hδ_cont : Continuous δP_W :=
    continuous_finsetSum univ fun m _ => (hfluct_c_cont m).mul (hDW_cont m)
  have hproj_le : (∫ φ in (0 : ℝ)..(2 * Real.pi), (circleFluct δP_W φ) ^ 2) ≤
      ∫ φ in (0 : ℝ)..(2 * Real.pi), (δP_W φ) ^ 2 :=
    circleFluct_l2_le_self hδ_cont
  have hpt : ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (δP_W φ) ^ 2 ≤ (M : ℝ) * C_W ^ 2 * ∑ m : Fin M, (circleFluct (c m) φ) ^ 2 := by
    intro φ hφ
    have hcs := sq_sum_fin_le (fun m : Fin M => circleFluct (c m) φ * DW m φ)
    have hterm : ∑ m : Fin M, (circleFluct (c m) φ * DW m φ) ^ 2 ≤
        ∑ m : Fin M, C_W ^ 2 * (circleFluct (c m) φ) ^ 2 := by
      apply Finset.sum_le_sum
      intro m _
      have hd := hDW_le m φ hφ
      have hdsq : (DW m φ) ^ 2 ≤ C_W ^ 2 := by
        rw [← sq_abs (DW m φ)]
        have hdiff : C_W ^ 2 - |DW m φ| ^ 2 = (C_W - |DW m φ|) * (C_W + |DW m φ|) := by ring
        have hp := mul_nonneg (sub_nonneg.mpr hd)
          (by linarith [abs_nonneg (DW m φ), hCW] : 0 ≤ C_W + |DW m φ|)
        linarith
      have hm := mul_le_mul_of_nonneg_right hdsq (sq_nonneg (circleFluct (c m) φ))
      linarith [show (circleFluct (c m) φ * DW m φ) ^ 2 =
        (DW m φ) ^ 2 * (circleFluct (c m) φ) ^ 2 by ring]
    rw [← Finset.mul_sum] at hterm
    have hm := mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg M)
    linarith [show (M : ℝ) * (C_W ^ 2 * ∑ m : Fin M, (circleFluct (c m) φ) ^ 2) =
      (M : ℝ) * C_W ^ 2 * ∑ m : Fin M, (circleFluct (c m) φ) ^ 2 by ring]
  have hRHS_cont : Continuous (fun φ => (M : ℝ) * C_W ^ 2 * ∑ m : Fin M, (circleFluct (c m) φ) ^ 2) :=
    continuous_const.mul (continuous_finsetSum univ fun m _ => (hfluct_c_cont m).pow 2)
  have hint_le : (∫ φ in (0 : ℝ)..(2 * Real.pi), (δP_W φ) ^ 2) ≤
      (M : ℝ) * C_W ^ 2 * ∑ m : Fin M, (∫ φ in (0 : ℝ)..(2 * Real.pi), (circleFluct (c m) φ) ^ 2) := by
    have hmono := integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      ((hδ_cont.pow 2).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      (hRHS_cont.intervalIntegrable (μ := volume) 0 (2 * Real.pi)) hpt
    rw [intervalIntegral.integral_const_mul,
        int_two_pi_fin_sum (F := fun m φ => (circleFluct (c m) φ) ^ 2)
          (fun m => (hfluct_c_cont m).pow 2)] at hmono
    exact hmono
  have hwirt_sum :
      ∑ m : Fin M, (∫ φ in (0 : ℝ)..(2 * Real.pi), (circleFluct (c m) φ) ^ 2) ≤
        4 * Real.pi ^ 2 * ∑ m : Fin M, (∫ φ in (0 : ℝ)..(2 * Real.pi), (c' m φ) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    exact wirtinger_poincare_zero_mean_two_pi (hfluct_c_cont m) (hc'_cont m)
      (fun φ hφ => by
        unfold circleFluct
        simpa using (hc_deriv m φ hφ).sub_const (circleAvg (c m)))
      (circleFluct_integral_eq_zero (hc_cont m))
  have hm := mul_le_mul_of_nonneg_left hwirt_sum (by positivity : 0 ≤ (M : ℝ) * C_W ^ 2)
  linarith [hproj_le, hint_le, hm,
    show (M : ℝ) * C_W ^ 2 * (4 * Real.pi ^ 2 * ∑ m : Fin M, ∫ φ in (0 : ℝ)..(2 * Real.pi), (c' m φ) ^ 2) =
      4 * Real.pi ^ 2 * (M : ℝ) * C_W ^ 2 * ∑ m : Fin M, ∫ φ in (0 : ℝ)..(2 * Real.pi), (c' m φ) ^ 2 by ring]

/-! ### 5. Coupled 3D Wave–Transport Carleman Absorption and All-Order Unique Continuation Closure (`0 sorry`) -/

/-- `C¹`-in-`t` 3D collar transport profile on `[a, b] × [-1, 1] × [0, 2π]` vanishing at `t = a, b`
(representing any component of `e^{-τ ψ(t)} χ(t) U(t, y, φ)` on either side of `H`). -/
structure C1TransportProfile3D (a b : ℝ) where
  u : ℝ → ℝ → ℝ → ℝ
  ut : ℝ → ℝ → ℝ → ℝ
  cont_u : Continuous fun p : ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2
  cont_ut : Continuous fun p : ℝ × ℝ × ℝ => ut p.1 p.2.1 p.2.2
  deriv_u_t : ∀ t y φ, HasDerivAt (fun z => u z y φ) (ut t y φ) t
  bdry_a : ∀ y φ, u a y φ = 0
  bdry_b : ∀ y φ, u b y φ = 0

private lemma triple_int_nonneg {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ → ℝ → ℝ}
    (_hF : Continuous fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)
    (hnn : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      0 ≤ F t y φ) :
    0 ≤ ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), F t y φ := by
  apply intervalIntegral.integral_nonneg hab
  intro t ht
  apply intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1)
  intro y hy
  apply intervalIntegral.integral_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  intro φ hφ
  exact hnn t ht y hy φ hφ

private lemma triple_int_const_mul {a b : ℝ} (c : ℝ) {F : ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) :
    (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), c * F t y φ) =
      c * ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), F t y φ := by
  have hF_pair : Continuous (Function.uncurry fun p : ℝ × ℝ => F p.1 p.2) := by
    have h : (Function.uncurry fun p : ℝ × ℝ => F p.1 p.2) =
        fun q : (ℝ × ℝ) × ℝ => F q.1.1 q.1.2 q.2 := rfl
    rw [h]
    exact hF.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hFp : Continuous (Function.uncurry fun t y =>
      ∫ φ in (0 : ℝ)..(2 * Real.pi), F t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' hF_pair 0 (2 * Real.pi)
  have h1 : ∀ t y : ℝ,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), c * F t y φ) =
        c * ∫ φ in (0 : ℝ)..(2 * Real.pi), F t y φ := fun _ _ =>
    intervalIntegral.integral_const_mul c _
  simp_rw [h1]
  have h2 : ∀ t : ℝ,
      (∫ y in (-1 : ℝ)..1, c * ∫ φ in (0 : ℝ)..(2 * Real.pi), F t y φ) =
        c * ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), F t y φ := fun _ =>
    intervalIntegral.integral_const_mul c _
  simp_rw [h2]
  exact intervalIntegral.integral_const_mul c _

private lemma triple_int_add {a b : ℝ} {F G : ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)
    (hG : Continuous fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2) :
    (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), (F t y φ + G t y φ)) =
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), F t y φ) +
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) := by
  have hF_pair : Continuous (Function.uncurry fun p : ℝ × ℝ => F p.1 p.2) :=
    hF.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hG_pair : Continuous (Function.uncurry fun p : ℝ × ℝ => G p.1 p.2) :=
    hG.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hFp : Continuous (Function.uncurry fun t y =>
      ∫ φ in (0 : ℝ)..(2 * Real.pi), F t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' hF_pair 0 (2 * Real.pi)
  have hGp : Continuous (Function.uncurry fun t y =>
      ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' hG_pair 0 (2 * Real.pi)
  have hFt : Continuous (fun t =>
      ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), F t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' hFp (-1) 1
  have hGt : Continuous (fun t =>
      ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' hGp (-1) 1
  have h1 : ∀ t y : ℝ,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), (F t y φ + G t y φ)) =
        (∫ φ in (0 : ℝ)..(2 * Real.pi), F t y φ) +
        (∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) := by
    intro t y
    have iF : IntervalIntegrable (fun φ => F t y φ) volume 0 (2 * Real.pi) :=
      (hF.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    have iG : IntervalIntegrable (fun φ => G t y φ) volume 0 (2 * Real.pi) :=
      (hG.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    exact intervalIntegral.integral_add iF iG
  simp_rw [h1]
  have h2 : ∀ t : ℝ,
      (∫ y in (-1 : ℝ)..1,
        ((∫ φ in (0 : ℝ)..(2 * Real.pi), F t y φ) +
         (∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ))) =
      (∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), F t y φ) +
      (∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) := by
    intro t
    have hFp_t : Continuous (fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), F t y φ) :=
      hFp.comp (continuous_const.prodMk continuous_id)
    have hGp_t : Continuous (fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) :=
      hGp.comp (continuous_const.prodMk continuous_id)
    exact intervalIntegral.integral_add (hFp_t.intervalIntegrable _ _) (hGp_t.intervalIntegrable _ _)
  simp_rw [h2]
  exact intervalIntegral.integral_add (hFt.intervalIntegrable _ _) (hGt.intervalIntegrable _ _)

private lemma triple_int_sub {a b : ℝ} {F G : ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)
    (hG : Continuous fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2) :
    (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), (F t y φ - G t y φ)) =
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), F t y φ) -
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) := by
  have hneg : Continuous fun p : ℝ × ℝ × ℝ => (-1 : ℝ) * G p.1 p.2.1 p.2.2 :=
    continuous_const.mul hG
  simp_rw [show ∀ t y φ, F t y φ - G t y φ = F t y φ + (-1 : ℝ) * G t y φ from fun _ _ _ => by ring]
  rw [triple_int_add hF hneg, triple_int_const_mul (-1 : ℝ) hG]
  ring

private lemma triple_int_mono {a b : ℝ} (hab : a ≤ b) {F G : ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)
    (hG : Continuous fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2)
    (hle : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      F t y φ ≤ G t y φ) :
    (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), F t y φ) ≤
      ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ := by
  have hsub : Continuous fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2 - F p.1 p.2.1 p.2.2 :=
    hG.sub hF
  have hnn := triple_int_nonneg hab hsub (fun t ht y hy φ hφ => sub_nonneg.mpr (hle t ht y hy φ hφ))
  rw [triple_int_sub hG hF] at hnn
  linarith

private lemma triple_int_fin_sum {a b : ℝ} {n : ℕ} {F : Fin n → ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ i : Fin n, Continuous fun p : ℝ × ℝ × ℝ => F i p.1 p.2.1 p.2.2) :
    (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ i : Fin n, F i t y φ) =
      ∑ i : Fin n,
        (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), F i t y φ) := by
  induction n with
  | zero =>
      simp
  | succ m ih =>
      have hsplit : ∀ t y φ : ℝ,
          (∑ i : Fin (m + 1), F i t y φ) =
            (∑ i : Fin m, F i.castSucc t y φ) + F (Fin.last m) t y φ :=
        fun t y φ => Fin.sum_univ_castSucc (fun i => F i t y φ)
      simp_rw [hsplit]
      have hsum_c : Continuous fun p : ℝ × ℝ × ℝ =>
          ∑ i : Fin m, F i.castSucc p.1 p.2.1 p.2.2 :=
        continuous_finsetSum univ fun i _ => hF i.castSucc
      rw [triple_int_add hsum_c (hF (Fin.last m)),
          ih (fun i => hF i.castSucc),
          Fin.sum_univ_castSucc]

/-- **3D radial transport ODE Carleman inequality (`0 sorry`)**: for any `U : C1TransportProfile3D a b`
(`a ≤ b ≤ 0`) and `τ > 0`,
`(τ² / 4) ∭ u² ≤ ∭ (ut + τ q(t) u)²`. -/
theorem weighted_radial_ode_carleman_3d {a b τ : ℝ}
    (U : C1TransportProfile3D a b)
    (hab : a ≤ b) (hb0 : b ≤ 0) (hτ : 0 < τ) :
    (τ ^ 2 / 4) *
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), (U.u t y φ) ^ 2) ≤
      ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (U.ut t y φ + τ * carlemanWeightQ t * U.u t y φ) ^ 2 := by
  have hq_c : Continuous carlemanWeightQ := by unfold carlemanWeightQ; fun_prop
  have hqp_c : Continuous carlemanWeightQp := by unfold carlemanWeightQp; fun_prop
  let Ft : ℝ → ℝ → ℝ → ℝ := fun t y φ => τ * carlemanWeightQ t * (U.u t y φ) ^ 2
  let Z3 : ℝ → ℝ → ℝ → ℝ := fun _ _ _ => 0
  let dFt : ℝ → ℝ → ℝ → ℝ := fun t y φ =>
    τ * carlemanWeightQp t * (U.u t y φ) ^ 2 + 2 * τ * carlemanWeightQ t * U.u t y φ * U.ut t y φ
  have hFt_c : Continuous fun p : ℝ × ℝ × ℝ => Ft p.1 p.2.1 p.2.2 :=
    (continuous_const.mul (hq_c.comp continuous_fst)).mul (U.cont_u.pow 2)
  have hdFt_c : Continuous fun p : ℝ × ℝ × ℝ => dFt p.1 p.2.1 p.2.2 :=
    ((continuous_const.mul (hqp_c.comp continuous_fst)).mul (U.cont_u.pow 2)).add
      (((continuous_const.mul (hq_c.comp continuous_fst)).mul U.cont_u).mul U.cont_ut)
  have hdiv0 :
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (dFt t y φ + Z3 t y φ + Z3 t y φ)) = 0 :=
    triple_integral_divergence_eq_zero hFt_c continuous_const hdFt_c continuous_const
      continuous_const
      (fun t y φ => by
        have hq := hasDerivAt_carlemanWeightQ t
        have hu := U.deriv_u_t t y φ
        have hu2 : HasDerivAt (fun z => (U.u z y φ) ^ 2) (2 * U.u t y φ * U.ut t y φ) t := by
          have hfn : (fun z => (U.u z y φ) ^ 2) = fun z => U.u z y φ * U.u z y φ := by ext z; ring
          rw [hfn]; convert hu.mul hu using 1; ring
        dsimp [Ft, dFt]
        convert (hq.const_mul τ).mul hu2 using 1; ring)
      (fun _ y _ => hasDerivAt_const y 0)
      (fun _ _ φ => hasDerivAt_const φ 0)
      (fun y φ => by simp [Ft, U.bdry_a y φ, U.bdry_b y φ])
      (fun _ _ => ⟨rfl, rfl⟩)
      (fun _ _ => rfl)
  have hdFt0 :
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), dFt t y φ) = 0 := by
    simpa [Z3] using hdiv0
  have hLHS_c : Continuous fun p : ℝ × ℝ × ℝ => (τ ^ 2 / 4) * (U.u p.1 p.2.1 p.2.2) ^ 2 :=
    continuous_const.mul (U.cont_u.pow 2)
  have hRHS_c : Continuous fun p : ℝ × ℝ × ℝ =>
      (U.ut p.1 p.2.1 p.2.2 + τ * carlemanWeightQ p.1 * U.u p.1 p.2.1 p.2.2) ^ 2 :=
    (U.cont_ut.add ((continuous_const.mul (hq_c.comp continuous_fst)).mul U.cont_u)).pow 2
  have hmono := triple_int_mono hab hLHS_c (hRHS_c.sub hdFt_c)
    (fun t ht y _ φ _ =>
      (pointwise_radial_ode_carleman_scalar hτ (le_trans ht.2 hb0) (U.deriv_u_t t y φ)).2)
  rw [triple_int_const_mul (τ ^ 2 / 4) (U.cont_u.pow 2),
      triple_int_sub hRHS_c hdFt_c, hdFt0, sub_zero] at hmono
  exact hmono

/-- **Coupled Two-Sided 3D Wave–Transport Carleman Absorption Theorem (`0 sorry`)**:
Combines `weighted_two_sided_singular_wave_carleman_3d` over a finite system of zero-`S¹`-mean
modified Weyl components `PW : Fin NW → C2ZeroMeanWaveProfile3D a b` with
`(1 / (M_scale · τ))`-weighted `weighted_radial_ode_carleman_3d` over a finite system of regular
frame transport variables `U : Fin NU → C1TransportProfile3D a b`
(`M_scale = 8 (NU + 1) (C_UW + 1)`), absorbing:
* the `S¹`-invariant Weyl mode `Π W` and `[1 - Π, P_var]` variable-coefficient commutator
  (`(L_W i)² ≤ C_WU ∑_j u_j² + E_cut_W i`), and
* all regular `O(1)` radial transport couplings **and** the singular rotational `e₀ = r⁻¹ ∂_v`
  coupling `Ω_rot² e^{-2t} (∂_φ((1 - Π) W))²` inside `D_{e₁} U`
  (`(ut_j + τ q u_j)² ≤ C_UW (∑_l u_l² + ∑_i (v_i² + (D_t v_i + τ q v_i)² + Ω_rot² e^{-2t} vp_i² + (1 - y²) vy_i² + wp vp_i²)) + E_cut_U j`),
with uniform `σ_side`-independent constants on both sides `σ_side = ±1` of `H`. -/
theorem coupled_wave_transport_carleman_estimate_3d {a b : ℝ} {NW NU : ℕ}
    (PW : Fin NW → C2ZeroMeanWaveProfile3D a b)
    (U : Fin NU → C1TransportProfile3D a b)
    {wp : ℝ → ℝ}
    {L_W R_1 E_cut_W : Fin NW → ℝ → ℝ → ℝ → ℝ}
    {E_cut_U : Fin NU → ℝ → ℝ → ℝ → ℝ}
    {σ_side Ω_rot k K₀ C_pert C_WU C_UW τ : ℝ}
    (hab : a ≤ b) (hb0 : b ≤ 0)
    (hσ : σ_side ^ 2 = 1) (hΩ : Ω_rot ≠ 0)
    (hK₀ : 0 < K₀) (hk : |k| ≤ K₀)
    (hCp : 0 ≤ C_pert) (_hCWU : 0 ≤ C_WU) (hCUW : 0 ≤ C_UW)
    (hwp_cont : Continuous wp) (hwp_nonneg : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ wp y)
    (hLW_cont : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => L_W i p.1 p.2.1 p.2.2)
    (hEcutW_cont : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => E_cut_W i p.1 p.2.1 p.2.2)
    (hEcutU_cont : ∀ j, Continuous fun p : ℝ × ℝ × ℝ => E_cut_U j p.1 p.2.1 p.2.2)
    (hb_small : Real.exp b ≤ |Ω_rot| / (4 * K₀))
    (hτ_lin : 16 * C_pert + 4 * (8 * C_pert + 2) + 8 ≤ τ)
    (hτ_rot : (2 * (8 * C_pert + 2) + (8 * C_pert + 2) ^ 2 + 2) * τ ^ 2 ≤
      singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ))
    (hτ_coup : 8 * (8 * ((NU : ℝ) + 1) * (C_UW + 1)) * (4 * (NW : ℝ) * C_WU + 1) ≤ τ)
    (h_op_le : ∀ i, ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |conjugatedSingularWaveOp3D (PW i) wp σ_side Ω_rot k τ t y φ| ≤
        |L_W i t y φ| + |R_1 i t y φ|)
    (h_R1_le : ∀ i, ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (R_1 i t y φ) ^ 2 ≤ C_pert *
        ((collarWaveDt (PW i) σ_side Ω_rot k t y φ + τ * carlemanWeightQ t * (PW i).v t y φ) ^ 2 +
         Ω_rot ^ 2 * Real.exp (-2 * t) * ((PW i).vp t y φ) ^ 2 +
         (1 - y ^ 2) * ((PW i).vy t y φ) ^ 2 +
         wp y * ((PW i).vp t y φ) ^ 2 +
         ((PW i).v t y φ) ^ 2))
    (h_LW_le : ∀ i, ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (L_W i t y φ) ^ 2 ≤
        C_WU * (∑ j : Fin NU, ((U j).u t y φ) ^ 2) + E_cut_W i t y φ)
    (h_U_le : ∀ j, ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ((U j).ut t y φ + τ * carlemanWeightQ t * (U j).u t y φ) ^ 2 ≤
        C_UW * ((∑ l : Fin NU, ((U l).u t y φ) ^ 2) +
          ∑ i : Fin NW,
            (((PW i).v t y φ) ^ 2 +
             (collarWaveDt (PW i) σ_side Ω_rot k t y φ +
               τ * carlemanWeightQ t * (PW i).v t y φ) ^ 2 +
             Ω_rot ^ 2 * Real.exp (-2 * t) * ((PW i).vp t y φ) ^ 2 +
             (1 - y ^ 2) * ((PW i).vy t y φ) ^ 2 +
             wp y * ((PW i).vp t y φ) ^ 2)) +
        E_cut_U j t y φ) :
    let M_scale : ℝ := 8 * ((NU : ℝ) + 1) * (C_UW + 1)
    (singularWaveCarlemanRotConst Ω_rot / 2) * τ ^ (13 / 5 : ℝ) *
        (∑ i : Fin NW,
          ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ((PW i).v t y φ) ^ 2) +
      (τ / (8 * M_scale)) *
        (∑ j : Fin NU,
          ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ((U j).u t y φ) ^ 2) ≤
      4 * (∑ i : Fin NW,
          ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), E_cut_W i t y φ) +
      (1 / (M_scale * τ)) * (∑ j : Fin NU,
          ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), E_cut_U j t y φ) := by
  intro M_scale
  have hτ_ge8 : 8 ≤ τ := by linarith only [hCp, hτ_lin]
  have hτ_pos : 0 < τ := by linarith only [hτ_ge8]
  have hM_pos : 0 < M_scale := by dsimp [M_scale]; positivity
  -- Define abbreviated scalar triple-integrals for each mode so linear algebra stays O(1) size
  let Iv : Fin NW → ℝ := fun i =>
    ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ((PW i).v t y φ) ^ 2
  let IDt : Fin NW → ℝ := fun i =>
    ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (collarWaveDt (PW i) σ_side Ω_rot k t y φ) ^ 2
  let Irot : Fin NW → ℝ := fun i =>
    ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Ω_rot ^ 2 * Real.exp (-2 * t) * ((PW i).vp t y φ) ^ 2
  let Iang : Fin NW → ℝ := fun i =>
    ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ((1 - y ^ 2) * ((PW i).vy t y φ) ^ 2 + wp y * ((PW i).vp t y φ) ^ 2)
  let Iu : Fin NU → ℝ := fun j =>
    ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ((U j).u t y φ) ^ 2
  let IEW : Fin NW → ℝ := fun i =>
    ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), E_cut_W i t y φ
  let IEU : Fin NU → ℝ := fun j =>
    ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), E_cut_U j t y φ
  -- Continuity of component densities
  have hβ_c : Continuous (twoSidedAxialDrift σ_side Ω_rot k) := by
    unfold twoSidedAxialDrift; fun_prop
  have cy3 : Continuous fun p : ℝ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
  have hexp_m2t_c : Continuous fun p : ℝ × ℝ × ℝ => Real.exp (-2 * p.1) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  have hDt_c : ∀ i, Continuous fun p : ℝ × ℝ × ℝ =>
      collarWaveDt (PW i) σ_side Ω_rot k p.1 p.2.1 p.2.2 := fun i =>
    (PW i).cont_vt.add ((hβ_c.comp continuous_fst).mul (PW i).cont_vp)
  have hv2_c : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => ((PW i).v p.1 p.2.1 p.2.2) ^ 2 :=
    fun i => (PW i).cont_v.pow 2
  have hDt2_c : ∀ i, Continuous fun p : ℝ × ℝ × ℝ =>
      (collarWaveDt (PW i) σ_side Ω_rot k p.1 p.2.1 p.2.2) ^ 2 := fun i => (hDt_c i).pow 2
  have hrot_c : ∀ i, Continuous fun p : ℝ × ℝ × ℝ =>
      Ω_rot ^ 2 * Real.exp (-2 * p.1) * ((PW i).vp p.1 p.2.1 p.2.2) ^ 2 := fun i =>
    (continuous_const.mul hexp_m2t_c).mul ((PW i).cont_vp.pow 2)
  have hang_c : ∀ i, Continuous fun p : ℝ × ℝ × ℝ =>
      (1 - p.2.1 ^ 2) * ((PW i).vy p.1 p.2.1 p.2.2) ^ 2 +
        wp p.2.1 * ((PW i).vp p.1 p.2.1 p.2.2) ^ 2 := fun i =>
    ((continuous_const.sub (cy3.pow 2)).mul ((PW i).cont_vy.pow 2)).add
      ((hwp_cont.comp cy3).mul ((PW i).cont_vp.pow 2))
  have hu2_c : ∀ j, Continuous fun p : ℝ × ℝ × ℝ => ((U j).u p.1 p.2.1 p.2.2) ^ 2 :=
    fun j => (U j).cont_u.pow 2
  have hsum_u2_c : Continuous fun p : ℝ × ℝ × ℝ => ∑ j : Fin NU, ((U j).u p.1 p.2.1 p.2.2) ^ 2 :=
    continuous_finsetSum univ fun j _ => hu2_c j
  -- Nonnegativity of mode integrals
  have hIv_nn : 0 ≤ ∑ i : Fin NW, Iv i :=
    Finset.sum_nonneg fun i _ => triple_int_nonneg hab (hv2_c i) (fun _ _ _ _ _ _ => sq_nonneg _)
  have hIDt_nn : 0 ≤ ∑ i : Fin NW, IDt i :=
    Finset.sum_nonneg fun i _ => triple_int_nonneg hab (hDt2_c i) (fun _ _ _ _ _ _ => sq_nonneg _)
  have hIrot_nn : 0 ≤ ∑ i : Fin NW, Irot i :=
    Finset.sum_nonneg fun i _ => triple_int_nonneg hab (hrot_c i) (fun _ _ _ _ _ _ => by positivity)
  have hIang_nn : 0 ≤ ∑ i : Fin NW, Iang i :=
    Finset.sum_nonneg fun i _ => triple_int_nonneg hab (hang_c i) (fun _ _ y hy _ _ => by
      have hy2 : 0 ≤ 1 - y ^ 2 := by
        have h1 : 1 - y ^ 2 = (1 - y) * (1 + y) := by ring
        rw [h1]; exact mul_nonneg (by linarith only [hy.2]) (by linarith only [hy.1])
      have hwp_y := hwp_nonneg y hy
      positivity)
  have hIu_nn : 0 ≤ ∑ j : Fin NU, Iu j :=
    Finset.sum_nonneg fun j _ => triple_int_nonneg hab (hu2_c j) (fun _ _ _ _ _ _ => sq_nonneg _)
  -- Step A: Summed wave Carleman inequality
  have hWave_each : ∀ i : Fin NW,
      singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ) * Iv i +
        (τ ^ 2 / 4) * IDt i + (τ / 4) * Irot i + Iang i ≤
      4 * C_WU * (∑ j : Fin NU, Iu j) + 4 * IEW i := by
    intro i
    have hw := weighted_two_sided_singular_wave_carleman_3d (PW i) hab hb0 hσ hΩ hK₀ hk hCp
      hwp_cont hwp_nonneg (hLW_cont i) hb_small hτ_lin hτ_rot (h_op_le i) (h_R1_le i)
    -- Split LHS of hw into Iv, IDt, Irot, Iang
    have hsplit_lhs :
        (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ) * ((PW i).v t y φ) ^ 2 +
           (τ ^ 2 / 4) * (collarWaveDt (PW i) σ_side Ω_rot k t y φ) ^ 2 +
           (τ / 4) * Ω_rot ^ 2 * Real.exp (-2 * t) * ((PW i).vp t y φ) ^ 2 +
           (1 - y ^ 2) * ((PW i).vy t y φ) ^ 2 +
           wp y * ((PW i).vp t y φ) ^ 2)) =
        singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ) * Iv i +
          (τ ^ 2 / 4) * IDt i + (τ / 4) * Irot i + Iang i := by
      have hfn : ∀ t y φ : ℝ,
          singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ) * ((PW i).v t y φ) ^ 2 +
           (τ ^ 2 / 4) * (collarWaveDt (PW i) σ_side Ω_rot k t y φ) ^ 2 +
           (τ / 4) * Ω_rot ^ 2 * Real.exp (-2 * t) * ((PW i).vp t y φ) ^ 2 +
           (1 - y ^ 2) * ((PW i).vy t y φ) ^ 2 +
           wp y * ((PW i).vp t y φ) ^ 2 =
          (((singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ)) * ((PW i).v t y φ) ^ 2 +
            (τ ^ 2 / 4) * (collarWaveDt (PW i) σ_side Ω_rot k t y φ) ^ 2) +
            (τ / 4) * (Ω_rot ^ 2 * Real.exp (-2 * t) * ((PW i).vp t y φ) ^ 2)) +
           ((1 - y ^ 2) * ((PW i).vy t y φ) ^ 2 + wp y * ((PW i).vp t y φ) ^ 2) :=
        fun _ _ _ => by ring
      simp_rw [hfn]
      have c1 : Continuous fun p : ℝ × ℝ × ℝ =>
          (singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ)) * ((PW i).v p.1 p.2.1 p.2.2) ^ 2 :=
        continuous_const.mul (hv2_c i)
      have c2 : Continuous fun p : ℝ × ℝ × ℝ =>
          (τ ^ 2 / 4) * (collarWaveDt (PW i) σ_side Ω_rot k p.1 p.2.1 p.2.2) ^ 2 :=
        continuous_const.mul (hDt2_c i)
      have c3 : Continuous fun p : ℝ × ℝ × ℝ =>
          (τ / 4) * (Ω_rot ^ 2 * Real.exp (-2 * p.1) * ((PW i).vp p.1 p.2.1 p.2.2) ^ 2) :=
        continuous_const.mul (hrot_c i)
      rw [triple_int_add ((c1.add c2).add c3) (hang_c i),
          triple_int_add (c1.add c2) c3,
          triple_int_add c1 c2,
          triple_int_const_mul _ (hv2_c i),
          triple_int_const_mul _ (hDt2_c i),
          triple_int_const_mul _ (hrot_c i)]
    have hLW_int :
        (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), (L_W i t y φ) ^ 2) ≤
          C_WU * (∑ j : Fin NU, Iu j) + IEW i := by
      have hm := triple_int_mono hab ((hLW_cont i).pow 2)
        ((continuous_const.mul hsum_u2_c).add (hEcutW_cont i)) (h_LW_le i)
      rw [triple_int_add (continuous_const.mul hsum_u2_c) (hEcutW_cont i),
          triple_int_const_mul C_WU hsum_u2_c,
          triple_int_fin_sum hu2_c] at hm
      exact hm
    rw [hsplit_lhs] at hw
    linarith only [hw, hLW_int]
  have hWave_sum :
      singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ) * (∑ i : Fin NW, Iv i) +
        (τ ^ 2 / 4) * (∑ i : Fin NW, IDt i) +
        (τ / 4) * (∑ i : Fin NW, Irot i) +
        (∑ i : Fin NW, Iang i) ≤
      4 * (NW : ℝ) * C_WU * (∑ j : Fin NU, Iu j) + 4 * (∑ i : Fin NW, IEW i) := by
    have hs := Finset.sum_le_sum (s := (univ : Finset (Fin NW))) (fun i _ => hWave_each i)
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  -- Step B: Summed radial transport ODE Carleman inequality
  let W_mode_pt : Fin NW → ℝ → ℝ → ℝ → ℝ := fun i t y φ =>
    (1 + 2 * τ ^ 2) * ((PW i).v t y φ) ^ 2 +
    2 * (collarWaveDt (PW i) σ_side Ω_rot k t y φ) ^ 2 +
    (Ω_rot ^ 2 * Real.exp (-2 * t) * ((PW i).vp t y φ) ^ 2) +
    ((1 - y ^ 2) * ((PW i).vy t y φ) ^ 2 + wp y * ((PW i).vp t y φ) ^ 2)
  have hW_mode_c : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => W_mode_pt i p.1 p.2.1 p.2.2 := fun i =>
    (((continuous_const.mul (hv2_c i)).add (continuous_const.mul (hDt2_c i))).add (hrot_c i)).add
      (hang_c i)
  have hsum_W_c : Continuous fun p : ℝ × ℝ × ℝ => ∑ i : Fin NW, W_mode_pt i p.1 p.2.1 p.2.2 :=
    continuous_finsetSum univ fun i _ => hW_mode_c i
  have hW_mode_int : ∀ i : Fin NW,
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), W_mode_pt i t y φ) =
        (1 + 2 * τ ^ 2) * Iv i + 2 * IDt i + Irot i + Iang i := by
    intro i
    dsimp only [W_mode_pt]
    have c1 : Continuous fun p : ℝ × ℝ × ℝ =>
        (1 + 2 * τ ^ 2) * ((PW i).v p.1 p.2.1 p.2.2) ^ 2 :=
      continuous_const.mul (hv2_c i)
    have c2 : Continuous fun p : ℝ × ℝ × ℝ =>
        2 * (collarWaveDt (PW i) σ_side Ω_rot k p.1 p.2.1 p.2.2) ^ 2 :=
      continuous_const.mul (hDt2_c i)
    rw [triple_int_add ((c1.add c2).add (hrot_c i)) (hang_c i),
        triple_int_add (c1.add c2) (hrot_c i),
        triple_int_add c1 c2,
        triple_int_const_mul _ (hv2_c i),
        triple_int_const_mul _ (hDt2_c i)]
  have hTrans_each : ∀ j : Fin NU,
      (τ ^ 2 / 4) * Iu j ≤
        C_UW * ((∑ l : Fin NU, Iu l) +
          ((1 + 2 * τ ^ 2) * (∑ i : Fin NW, Iv i) +
           2 * (∑ i : Fin NW, IDt i) +
           (∑ i : Fin NW, Irot i) +
           (∑ i : Fin NW, Iang i))) + IEU j := by
    intro j
    have ho := weighted_radial_ode_carleman_3d (U j) hab hb0 hτ_pos
    have hq_c : Continuous carlemanWeightQ := by unfold carlemanWeightQ; fun_prop
    have hLHS_o : Continuous fun p : ℝ × ℝ × ℝ =>
        ((U j).ut p.1 p.2.1 p.2.2 + τ * carlemanWeightQ p.1 * (U j).u p.1 p.2.1 p.2.2) ^ 2 :=
      ((U j).cont_ut.add ((continuous_const.mul (hq_c.comp continuous_fst)).mul (U j).cont_u)).pow 2
    have hpt_j : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
        ((U j).ut t y φ + τ * carlemanWeightQ t * (U j).u t y φ) ^ 2 ≤
          C_UW * ((∑ l : Fin NU, ((U l).u t y φ) ^ 2) + ∑ i : Fin NW, W_mode_pt i t y φ) +
            E_cut_U j t y φ := by
      intro t ht y hy φ hφ
      have ht0 : t ≤ 0 := le_trans ht.2 hb0
      have hq_half := carlemanWeightQ_ge_half ht0
      have hq_one := carlemanWeightQ_le_one t
      have hq2_le : (carlemanWeightQ t) ^ 2 ≤ 1 := by
        have h1 : 1 - (carlemanWeightQ t) ^ 2 =
            (1 - carlemanWeightQ t) * (1 + carlemanWeightQ t) := by ring
        have hp := mul_nonneg (by linarith only [hq_one] : 0 ≤ 1 - carlemanWeightQ t)
          (by linarith only [hq_half] : 0 ≤ 1 + carlemanWeightQ t)
        linarith only [h1, hp]
      have hsum_le :
          (∑ i : Fin NW,
            (((PW i).v t y φ) ^ 2 +
             (collarWaveDt (PW i) σ_side Ω_rot k t y φ +
               τ * carlemanWeightQ t * (PW i).v t y φ) ^ 2 +
             Ω_rot ^ 2 * Real.exp (-2 * t) * ((PW i).vp t y φ) ^ 2 +
             (1 - y ^ 2) * ((PW i).vy t y φ) ^ 2 +
             wp y * ((PW i).vp t y φ) ^ 2)) ≤
          ∑ i : Fin NW, W_mode_pt i t y φ := by
        apply Finset.sum_le_sum
        intro i _
        dsimp only [W_mode_pt]
        have hsq := sq_nonneg (collarWaveDt (PW i) σ_side Ω_rot k t y φ -
          τ * carlemanWeightQ t * (PW i).v t y φ)
        have hqv : (τ * carlemanWeightQ t * (PW i).v t y φ) ^ 2 ≤ τ ^ 2 * ((PW i).v t y φ) ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hq2_le
            (by positivity : 0 ≤ τ ^ 2 * ((PW i).v t y φ) ^ 2)
          linarith [show (τ * carlemanWeightQ t * (PW i).v t y φ) ^ 2 =
            (carlemanWeightQ t) ^ 2 * (τ ^ 2 * ((PW i).v t y φ) ^ 2) by ring]
        have hcs :
            (collarWaveDt (PW i) σ_side Ω_rot k t y φ +
              τ * carlemanWeightQ t * (PW i).v t y φ) ^ 2 ≤
            2 * (collarWaveDt (PW i) σ_side Ω_rot k t y φ) ^ 2 +
              2 * (τ * carlemanWeightQ t * (PW i).v t y φ) ^ 2 := by
          have hrw :
              2 * (collarWaveDt (PW i) σ_side Ω_rot k t y φ) ^ 2 +
                2 * (τ * carlemanWeightQ t * (PW i).v t y φ) ^ 2 -
              (collarWaveDt (PW i) σ_side Ω_rot k t y φ +
                τ * carlemanWeightQ t * (PW i).v t y φ) ^ 2 =
              (collarWaveDt (PW i) σ_side Ω_rot k t y φ -
                τ * carlemanWeightQ t * (PW i).v t y φ) ^ 2 := by ring
          linarith only [hsq, hrw]
        linarith only [hcs, hqv]
      have hm := mul_le_mul_of_nonneg_left hsum_le hCUW
      have hu_pt := h_U_le j t ht y hy φ hφ
      linarith
    have hm := triple_int_mono hab hLHS_o
      ((continuous_const.mul (hsum_u2_c.add hsum_W_c)).add (hEcutU_cont j)) hpt_j
    rw [triple_int_add (continuous_const.mul (hsum_u2_c.add hsum_W_c)) (hEcutU_cont j),
        triple_int_const_mul C_UW (hsum_u2_c.add hsum_W_c),
        triple_int_add hsum_u2_c hsum_W_c,
        triple_int_fin_sum hu2_c,
        triple_int_fin_sum hW_mode_c] at hm
    simp_rw [hW_mode_int] at hm
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hm
    exact le_trans ho hm
  have hTrans_sum :
      (τ ^ 2 / 4) * (∑ j : Fin NU, Iu j) ≤
        (NU : ℝ) * C_UW * ((∑ l : Fin NU, Iu l) +
          ((1 + 2 * τ ^ 2) * (∑ i : Fin NW, Iv i) +
           2 * (∑ i : Fin NW, IDt i) +
           (∑ i : Fin NW, Irot i) +
           (∑ i : Fin NW, Iang i))) + (∑ j : Fin NU, IEU j) := by
    have hs := Finset.sum_le_sum (s := (univ : Finset (Fin NU))) (fun j _ => hTrans_each j)
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  -- Multiply hTrans_sum by 1 / (M_scale * τ) > 0 and bound (NU * C_UW) / M_scale ≤ 1 / 8
  have hMτ_pos : 0 < M_scale * τ := mul_pos hM_pos hτ_pos
  have hTrans_scaled := mul_le_mul_of_nonneg_left hTrans_sum (by positivity : 0 ≤ 1 / (M_scale * τ))
  have hLHS_trans_eq :
      (1 / (M_scale * τ)) * ((τ ^ 2 / 4) * (∑ j : Fin NU, Iu j)) =
        (τ / (4 * M_scale)) * (∑ j : Fin NU, Iu j) := by
    field_simp [hM_pos.ne', hτ_pos.ne']
  rw [hLHS_trans_eq] at hTrans_scaled
  have hratio_le : (1 / (M_scale * τ)) * ((NU : ℝ) * C_UW) ≤ 1 / (8 * τ) := by
    rw [show (1 / (M_scale * τ)) * ((NU : ℝ) * C_UW) = ((NU : ℝ) * C_UW) / (M_scale * τ) by ring]
    rw [div_le_div_iff₀ hMτ_pos (by positivity : 0 < 8 * τ)]
    dsimp [M_scale]
    have hcoeff : (NU : ℝ) * C_UW * 8 ≤ 8 * ((NU : ℝ) + 1) * (C_UW + 1) := by
      have hp : 0 ≤ (NU : ℝ) * 8 + 8 * C_UW + 8 := by positivity
      linarith [show 8 * ((NU : ℝ) + 1) * (C_UW + 1) - (NU : ℝ) * C_UW * 8 =
        (NU : ℝ) * 8 + 8 * C_UW + 8 by ring]
    have hm := mul_le_mul_of_nonneg_right hcoeff hτ_pos.le
    linarith [hm, show ((NU : ℝ) * C_UW * 8) * τ = (NU : ℝ) * C_UW * (8 * τ) by ring]
  have hbig_nn :
      0 ≤ (∑ l : Fin NU, Iu l) +
          ((1 + 2 * τ ^ 2) * (∑ i : Fin NW, Iv i) +
           2 * (∑ i : Fin NW, IDt i) +
           (∑ i : Fin NW, Irot i) +
           (∑ i : Fin NW, Iang i)) := by positivity
  have hTrans_bound :
      (τ / (4 * M_scale)) * (∑ j : Fin NU, Iu j) ≤
        (1 / (8 * τ)) * (∑ j : Fin NU, Iu j) +
        ((1 + 2 * τ ^ 2) / (8 * τ)) * (∑ i : Fin NW, Iv i) +
        (1 / (4 * τ)) * (∑ i : Fin NW, IDt i) +
        (1 / (8 * τ)) * (∑ i : Fin NW, Irot i) +
        (1 / (8 * τ)) * (∑ i : Fin NW, Iang i) +
        (1 / (M_scale * τ)) * (∑ j : Fin NU, IEU j) := by
    have hm := mul_le_mul_of_nonneg_right hratio_le hbig_nn
    linarith [hTrans_scaled, hm,
      show (1 / (M_scale * τ)) * ((NU : ℝ) * C_UW * ((∑ l : Fin NU, Iu l) +
          ((1 + 2 * τ ^ 2) * (∑ i : Fin NW, Iv i) + 2 * (∑ i : Fin NW, IDt i) +
           (∑ i : Fin NW, Irot i) + (∑ i : Fin NW, Iang i))) + (∑ j : Fin NU, IEU j)) =
        ((1 / (M_scale * τ)) * ((NU : ℝ) * C_UW)) * ((∑ l : Fin NU, Iu l) +
          ((1 + 2 * τ ^ 2) * (∑ i : Fin NW, Iv i) + 2 * (∑ i : Fin NW, IDt i) +
           (∑ i : Fin NW, Irot i) + (∑ i : Fin NW, Iang i))) +
        (1 / (M_scale * τ)) * (∑ j : Fin NU, IEU j) by ring,
      show (1 / (8 * τ)) * ((∑ l : Fin NU, Iu l) +
          ((1 + 2 * τ ^ 2) * (∑ i : Fin NW, Iv i) + 2 * (∑ i : Fin NW, IDt i) +
           (∑ i : Fin NW, Irot i) + (∑ i : Fin NW, Iang i))) =
        (1 / (8 * τ)) * (∑ j : Fin NU, Iu j) +
        ((1 + 2 * τ ^ 2) / (8 * τ)) * (∑ i : Fin NW, Iv i) +
        (1 / (4 * τ)) * (∑ i : Fin NW, IDt i) +
        (1 / (8 * τ)) * (∑ i : Fin NW, Irot i) +
        (1 / (8 * τ)) * (∑ i : Fin NW, Iang i) by ring]
  -- Check absorption margins on each mode sum
  have hu_abs :
      (4 * (NW : ℝ) * C_WU + 1 / (8 * τ)) * (∑ j : Fin NU, Iu j) ≤
        (τ / (8 * M_scale)) * (∑ j : Fin NU, Iu j) := by
    apply mul_le_mul_of_nonneg_right _ hIu_nn
    have h1 : 1 / (8 * τ) ≤ 1 := by
      rw [div_le_one (by positivity : 0 < 8 * τ)]; linarith only [hτ_ge8]
    have h2 : 4 * (NW : ℝ) * C_WU + 1 ≤ τ / (8 * M_scale) := by
      rw [le_div_iff₀ (by positivity : 0 < 8 * M_scale)]
      dsimp [M_scale] at hτ_coup ⊢
      linarith only [hτ_coup]
    linarith only [h1, h2]
  have hv_abs :
      ((1 + 2 * τ ^ 2) / (8 * τ)) * (∑ i : Fin NW, Iv i) ≤
        (singularWaveCarlemanRotConst Ω_rot / 2) * τ ^ (13 / 5 : ℝ) * (∑ i : Fin NW, Iv i) := by
    apply mul_le_mul_of_nonneg_right _ hIv_nn
    have h1 : (1 + 2 * τ ^ 2) / (8 * τ) ≤ τ ^ 2 := by
      rw [div_le_iff₀ (by positivity : 0 < 8 * τ)]
      have hp1 := mul_nonneg (by linarith only [hτ_ge8] : (0 : ℝ) ≤ τ - 8) (sq_nonneg τ)
      have hp2 := mul_nonneg (by linarith only [hτ_ge8] : (0 : ℝ) ≤ τ - 8)
        (by linarith only [hτ_ge8] : (0 : ℝ) ≤ τ + 8)
      linarith
    have h2 : τ ^ 2 ≤ (singularWaveCarlemanRotConst Ω_rot / 2) * τ ^ (13 / 5 : ℝ) := by
      have hpos_c : 0 ≤ (2 * (8 * C_pert + 2) + (8 * C_pert + 2) ^ 2) * τ ^ 2 := by positivity
      linarith only [hτ_rot, hpos_c]
    linarith only [h1, h2]
  have hDt_abs : (1 / (4 * τ)) * (∑ i : Fin NW, IDt i) ≤ (τ ^ 2 / 4) * (∑ i : Fin NW, IDt i) := by
    apply mul_le_mul_of_nonneg_right _ hIDt_nn
    rw [div_le_div_iff₀ (by positivity : 0 < 4 * τ) (by norm_num : (0 : ℝ) < 4)]
    have hcu : 1 ≤ τ ^ 2 * τ := by
      have h1 : 1 ≤ τ ^ 2 := by
        have hp' := mul_nonneg (by linarith only [hτ_ge8] : (0 : ℝ) ≤ τ - 1)
          (by linarith only [hτ_ge8] : (0 : ℝ) ≤ τ + 1)
        linarith
      have hm := mul_le_mul h1 (by linarith only [hτ_ge8] : (1 : ℝ) ≤ τ) (by norm_num) (sq_nonneg τ)
      linarith
    linarith only [hcu]
  have hrot_abs : (1 / (8 * τ)) * (∑ i : Fin NW, Irot i) ≤ (τ / 4) * (∑ i : Fin NW, Irot i) := by
    apply mul_le_mul_of_nonneg_right _ hIrot_nn
    rw [div_le_div_iff₀ (by positivity : 0 < 8 * τ) (by norm_num : (0 : ℝ) < 4)]
    have hp := mul_nonneg (by linarith only [hτ_ge8] : (0 : ℝ) ≤ τ - 1)
      (by linarith only [hτ_ge8] : (0 : ℝ) ≤ τ + 1)
    linarith
  have hang_abs : (1 / (8 * τ)) * (∑ i : Fin NW, Iang i) ≤ ∑ i : Fin NW, Iang i := by
    have h1 : 1 / (8 * τ) ≤ 1 := by
      rw [div_le_one (by positivity : 0 < 8 * τ)]; linarith only [hτ_ge8]
    have hm := mul_le_mul_of_nonneg_right h1 hIang_nn
    linarith
  have hM_half :
      (τ / (4 * M_scale)) * (∑ j : Fin NU, Iu j) =
        (τ / (8 * M_scale)) * (∑ j : Fin NU, Iu j) +
        (τ / (8 * M_scale)) * (∑ j : Fin NU, Iu j) := by
    field_simp [hM_pos.ne']; ring
  linarith [hWave_sum, hTrans_bound, hu_abs, hv_abs, hDt_abs, hrot_abs, hang_abs, hM_half,
    show singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ) * (∑ i : Fin NW, Iv i) =
      (singularWaveCarlemanRotConst Ω_rot / 2) * τ ^ (13 / 5 : ℝ) * (∑ i : Fin NW, Iv i) +
      (singularWaveCarlemanRotConst Ω_rot / 2) * τ ^ (13 / 5 : ℝ) * (∑ i : Fin NW, Iv i) by ring]

/-- **Inner-cutoff Carleman limit from all-order horizon jet flatness (`0 sorry`)**:
At any fixed Carleman parameter `τ > 0`, if `I_in(a)` decays faster than every power of
`s = e^a` as `a → -∞` (`I_in(a) ≤ C_N (e^a)^{2N}` for all `N ∈ ℕ`), choosing `N = ⌊τ⌋₊ + 1 > τ`
makes `e^{-2 τ ψ(a)} I_in(a) ≤ C_N e^{2 τ} e^{2(N - τ) a} → 0` as `a → -∞`, eliminating the inner
cutoff error completely without analyticity. -/
theorem carleman_inner_cutoff_vanishing_of_all_order_flatness
    {Q B_out τ a₀ : ℝ} {I_in : ℝ → ℝ}
    (hτ : 0 < τ) (ha₀ : a₀ ≤ 0)
    (h_carleman : ∀ a ≤ a₀, Q ≤ B_out + Real.exp (-2 * τ * carlemanWeightPsi a) * I_in a)
    (h_flat : ∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧
      ∀ a ≤ a₀, 0 ≤ I_in a ∧ I_in a ≤ C_N * (Real.exp a) ^ (2 * N)) :
    Q ≤ B_out := by
  by_contra hlt
  have hlt' : B_out < Q := lt_of_not_ge hlt
  let ε : ℝ := (Q - B_out) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith only [hlt']
  let N : ℕ := Nat.floor τ + 1
  have hτ_lt_N : τ < (N : ℝ) := by
    dsimp [N]
    exact_mod_cast Nat.lt_floor_add_one τ
  let δ : ℝ := 2 * ((N : ℝ) - τ)
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  rcases h_flat N with ⟨C_N, hCN_nn, hIN⟩
  let M_N : ℝ := (C_N + 1) * Real.exp (2 * τ)
  have hMN_pos : 0 < M_N := by dsimp [M_N]; positivity
  let a : ℝ := min a₀ (Real.log (ε / M_N) / δ - 1)
  have ha_le_a₀ : a ≤ a₀ := min_le_left _ _
  have ha_le_0 : a ≤ 0 := le_trans ha_le_a₀ ha₀
  have ha_lt_log : a < Real.log (ε / M_N) / δ := by
    have h1 : a ≤ Real.log (ε / M_N) / δ - 1 := min_le_right _ _
    linarith
  have hδa_lt : δ * a < Real.log (ε / M_N) := by
    have h1 := (lt_div_iff₀ hδ_pos).mp ha_lt_log
    linarith
  have hexp_δa : Real.exp (δ * a) < ε / M_N := by
    calc Real.exp (δ * a)
        < Real.exp (Real.log (ε / M_N)) := Real.exp_lt_exp.mpr hδa_lt
      _ = ε / M_N := Real.exp_log (div_pos hε_pos hMN_pos)
  have hpsi_ub : -2 * τ * carlemanWeightPsi a ≤ -2 * τ * a + 2 * τ := by
    unfold carlemanWeightPsi
    have he : Real.exp (a / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hm := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * τ)
    linarith
  have hpow_exp : (Real.exp a) ^ (2 * N) = Real.exp ((2 * (N : ℝ)) * a) := by
    rw [← Real.exp_nat_mul]
    push_cast
    ring
  have hI_le := (hIN a ha_le_a₀).2
  have hI_nn := (hIN a ha_le_a₀).1
  have herr_lt : Real.exp (-2 * τ * carlemanWeightPsi a) * I_in a < ε := by
    have h1 : Real.exp (-2 * τ * carlemanWeightPsi a) * I_in a ≤
        Real.exp (-2 * τ * a + 2 * τ) * ((C_N + 1) * (Real.exp a) ^ (2 * N)) := by
      have he_le : Real.exp (-2 * τ * carlemanWeightPsi a) ≤ Real.exp (-2 * τ * a + 2 * τ) :=
        Real.exp_le_exp.mpr hpsi_ub
      have hI_le' : I_in a ≤ (C_N + 1) * (Real.exp a) ^ (2 * N) := by
        have hp : 0 ≤ (Real.exp a) ^ (2 * N) := by positivity
        linarith
      exact mul_le_mul he_le hI_le' hI_nn (Real.exp_pos _).le
    have h2 : Real.exp (-2 * τ * a + 2 * τ) * ((C_N + 1) * (Real.exp a) ^ (2 * N)) =
        M_N * Real.exp (δ * a) := by
      rw [hpow_exp]
      dsimp [M_N, δ]
      have hexp_eq : Real.exp (-2 * τ * a + 2 * τ) * Real.exp (2 * (N : ℝ) * a) =
          Real.exp (2 * τ) * Real.exp (2 * ((N : ℝ) - τ) * a) := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf
      calc Real.exp (-2 * τ * a + 2 * τ) * ((C_N + 1) * Real.exp (2 * (N : ℝ) * a))
          = (C_N + 1) * (Real.exp (-2 * τ * a + 2 * τ) * Real.exp (2 * (N : ℝ) * a)) := by ring
        _ = (C_N + 1) * (Real.exp (2 * τ) * Real.exp (2 * ((N : ℝ) - τ) * a)) := by rw [hexp_eq]
        _ = (C_N + 1) * Real.exp (2 * τ) * Real.exp (2 * ((N : ℝ) - τ) * a) := by ring
    have h3 : M_N * Real.exp (δ * a) < ε := by
      have hm := mul_lt_mul_of_pos_left hexp_δa hMN_pos
      have hcancel : M_N * (ε / M_N) = ε := mul_div_cancel₀ ε hMN_pos.ne'
      linarith
    linarith
  have hQ := h_carleman a ha_le_a₀
  dsimp [ε] at herr_lt
  linarith

/-- **Full Two-Step Carleman Unique Continuation Closure from Infinite-Order Horizon Flatness
(`0 sorry`)**:
Suppose a continuous nonnegative collar energy profile `E : ℝ → ℝ` on `(-∞, b]` (`b ≤ 0`, such as
`t ↦ ∫_{-1}^1 ∫_0^{2π} (‖W(t, y, φ)‖² + ‖U(t, y, φ)‖²) dy dφ` on either side `r = ± e^t` of `H`)
satisfies the Carleman inequality on `[t₀, t_*]` (`t₀ < t_* < t₂ ≤ b ≤ 0`) with `O(τ²)` outer-cutoff
commutator at `t₂` and all-order inner-cutoff decay as `a → -∞`:
1. Fixing `τ ≥ max τ₀ 1` and sending `a → -∞` eliminates the inner-cutoff error via
   `carleman_inner_cutoff_vanishing_of_all_order_flatness`, and
2. Multiplying by `e^{2 τ ψ(t_*)}` and sending `τ → +∞` via `carlemanWeightPsi_sub_ge_half`
   (`ψ(t₂) - ψ(t_*) ≥ (t₂ - t_*) / 2 > 0`, so `(1 + τ²) e^{-2 τ (ψ(t₂) - ψ(t_*))} ≤ C / τ → 0`)
forces `E(t) = 0` identically for every `t ≤ t_*`. -/
theorem carleman_unique_continuation_from_all_order_flatness
    {E : ℝ → ℝ} {t_star t₂ b M_out τ₀ : ℝ}
    (hE_cont : Continuous E)
    (hE_nn : ∀ t ≤ b, 0 ≤ E t)
    (ht_lt : t_star < t₂) (ht₂_b : t₂ ≤ b) (hb0 : b ≤ 0)
    (hM_nn : 0 ≤ M_out) (hτ₀ : 0 < τ₀)
    (h_est : ∀ t₀ < t_star, ∀ τ ≥ τ₀, ∃ (a₀ : ℝ) (I_in : ℝ → ℝ),
      a₀ ≤ t₀ ∧
      (∀ a ≤ a₀,
        (∫ t in t₀..t_star, Real.exp (-2 * τ * carlemanWeightPsi t) * E t) ≤
          (1 + τ ^ 2) * M_out * Real.exp (-2 * τ * carlemanWeightPsi t₂) +
            Real.exp (-2 * τ * carlemanWeightPsi a) * I_in a) ∧
      (∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧
        ∀ a ≤ a₀, 0 ≤ I_in a ∧ I_in a ≤ C_N * (Real.exp a) ^ (2 * N))) :
    ∀ t ≤ t_star, E t = 0 := by
  intro t_eval ht_eval
  let t₀ : ℝ := t_eval - 1
  have ht₀_lt : t₀ < t_star := by dsimp [t₀]; linarith
  have ht_star_0 : t_star ≤ 0 := le_trans ht_lt.le (le_trans ht₂_b hb0)
  have ht₂_0 : t₂ ≤ 0 := le_trans ht₂_b hb0
  -- Step 1 & 2: Show ∫_{t₀}^{t_star} E(t) dt ≤ 0 by sending a → -∞ then τ → +∞
  let J : ℝ := ∫ t in t₀..t_star, E t
  have hJ_nn : 0 ≤ J :=
    intervalIntegral.integral_nonneg ht₀_lt.le
      (fun t ht => hE_nn t (le_trans ht.2 (le_trans ht_lt.le ht₂_b)))
  have hJ_le_zero : J ≤ 0 := by
    by_contra hJ_not_le
    have hJ_pos : 0 < J := lt_of_not_ge hJ_not_le
    let γ : ℝ := (t₂ - t_star) / 2
    have hγ_pos : 0 < γ := by dsimp [γ]; linarith
    have hpsi_gap : γ ≤ carlemanWeightPsi t₂ - carlemanWeightPsi t_star :=
      carlemanWeightPsi_sub_ge_half ht_lt.le ht₂_0
    let K_num : ℝ := 27 * (M_out + 1) / (4 * γ ^ 3)
    have hK_pos : 0 < K_num := by dsimp [K_num]; positivity
    let τ : ℝ := max (max τ₀ 1) (2 * K_num / J + 1)
    have hτ_ge_τ₀ : τ ≥ τ₀ := le_trans (le_max_left _ _) (le_max_left _ _)
    have hτ_ge1 : 1 ≤ τ := le_trans (le_max_right _ _) (le_max_left _ _)
    have hτ_pos : 0 < τ := by linarith
    have hτ_large : 2 * K_num / J < τ := by
      have h1 : 2 * K_num / J + 1 ≤ τ := le_max_right _ _
      linarith
    rcases h_est t₀ ht₀_lt τ hτ_ge_τ₀ with ⟨a₀, I_in, ha₀_t₀, hcarl, hflat⟩
    have ha₀_0 : a₀ ≤ 0 := le_trans ha₀_t₀ (le_trans ht₀_lt.le ht_star_0)
    have hno_inner :
        (∫ t in t₀..t_star, Real.exp (-2 * τ * carlemanWeightPsi t) * E t) ≤
          (1 + τ ^ 2) * M_out * Real.exp (-2 * τ * carlemanWeightPsi t₂) :=
      carleman_inner_cutoff_vanishing_of_all_order_flatness hτ_pos ha₀_0 hcarl hflat
    -- Lower bound LHS using monotonicity of ψ on [t₀, t_star]
    have hw_c : Continuous (fun t => Real.exp (-2 * τ * carlemanWeightPsi t) * E t) := by
      have hpsi_c : Continuous carlemanWeightPsi := by unfold carlemanWeightPsi; fun_prop
      exact (Real.continuous_exp.comp (continuous_const.mul hpsi_c)).mul hE_cont
    have h_lhs_lb :
        Real.exp (-2 * τ * carlemanWeightPsi t_star) * J ≤
          ∫ t in t₀..t_star, Real.exp (-2 * τ * carlemanWeightPsi t) * E t := by
      dsimp [J]
      rw [← intervalIntegral.integral_const_mul]
      apply integral_mono_on ht₀_lt.le
        (((continuous_const.mul hE_cont)).intervalIntegrable _ _)
        (hw_c.intervalIntegrable _ _)
      intro t ht
      have hpsi_le : carlemanWeightPsi t ≤ carlemanWeightPsi t_star := by
        have hg := carlemanWeightPsi_sub_ge_half ht.2 ht_star_0
        have hnn : 0 ≤ (t_star - t) / 2 := by linarith [ht.2]
        linarith
      have hexp_le :
          Real.exp (-2 * τ * carlemanWeightPsi t_star) ≤
            Real.exp (-2 * τ * carlemanWeightPsi t) :=
        Real.exp_le_exp.mpr (by
          have hm := mul_le_mul_of_nonneg_left hpsi_le (by positivity : 0 ≤ 2 * τ)
          linarith)
      exact mul_le_mul_of_nonneg_right hexp_le
        (hE_nn t (le_trans ht.2 (le_trans ht_lt.le ht₂_b)))
    -- Multiply by exp(2 τ ψ(t_star))
    have hJ_exp :
        J ≤ (1 + τ ^ 2) * M_out *
          Real.exp (-2 * τ * (carlemanWeightPsi t₂ - carlemanWeightPsi t_star)) := by
      have hm := mul_le_mul_of_nonneg_left (le_trans h_lhs_lb hno_inner)
        (Real.exp_pos (2 * τ * carlemanWeightPsi t_star)).le
      have h1 : Real.exp (2 * τ * carlemanWeightPsi t_star) *
          (Real.exp (-2 * τ * carlemanWeightPsi t_star) * J) = J := by
        calc Real.exp (2 * τ * carlemanWeightPsi t_star) *
              (Real.exp (-2 * τ * carlemanWeightPsi t_star) * J)
            = (Real.exp (2 * τ * carlemanWeightPsi t_star) *
                Real.exp (-2 * τ * carlemanWeightPsi t_star)) * J := by ring
          _ = 1 * J := by
                rw [← Real.exp_add,
                    show 2 * τ * carlemanWeightPsi t_star + -2 * τ * carlemanWeightPsi t_star = 0 by ring,
                    Real.exp_zero]
          _ = J := one_mul J
      have h2 : Real.exp (2 * τ * carlemanWeightPsi t_star) *
          ((1 + τ ^ 2) * M_out * Real.exp (-2 * τ * carlemanWeightPsi t₂)) =
          (1 + τ ^ 2) * M_out *
            Real.exp (-2 * τ * (carlemanWeightPsi t₂ - carlemanWeightPsi t_star)) := by
        calc Real.exp (2 * τ * carlemanWeightPsi t_star) *
              ((1 + τ ^ 2) * M_out * Real.exp (-2 * τ * carlemanWeightPsi t₂))
            = (1 + τ ^ 2) * M_out *
                (Real.exp (2 * τ * carlemanWeightPsi t_star) *
                  Real.exp (-2 * τ * carlemanWeightPsi t₂)) := by ring
          _ = (1 + τ ^ 2) * M_out *
                Real.exp (-2 * τ * (carlemanWeightPsi t₂ - carlemanWeightPsi t_star)) := by
                rw [← Real.exp_add]; ring_nf
      linarith
    have hexp_gap :
        Real.exp (-2 * τ * (carlemanWeightPsi t₂ - carlemanWeightPsi t_star)) ≤
          Real.exp (-2 * γ * τ) :=
      Real.exp_le_exp.mpr (by
        have hm := mul_le_mul_of_nonneg_left hpsi_gap (by positivity : 0 ≤ 2 * τ)
        linarith)
    -- Elementary cubic lower bound exp(2 γ τ) ≥ (2 γ τ)^3 / 27
    have hexp_cu : (2 * γ * τ / 3) ^ 3 ≤ Real.exp (2 * γ * τ) := by
      have h1 : 2 * γ * τ / 3 ≤ Real.exp (2 * γ * τ / 3) := by
        have ha := Real.add_one_le_exp (2 * γ * τ / 3)
        linarith
      have hbase_nn : 0 ≤ 2 * γ * τ / 3 := by positivity
      have hsq : (2 * γ * τ / 3) ^ 2 ≤ (Real.exp (2 * γ * τ / 3)) ^ 2 := by
        have hm1 := mul_le_mul h1 h1 hbase_nn (Real.exp_pos _).le
        linarith [show (2 * γ * τ / 3) * (2 * γ * τ / 3) = (2 * γ * τ / 3) ^ 2 by ring,
          show Real.exp (2 * γ * τ / 3) * Real.exp (2 * γ * τ / 3) =
            (Real.exp (2 * γ * τ / 3)) ^ 2 by ring]
      have hcu : (2 * γ * τ / 3) ^ 3 ≤ (Real.exp (2 * γ * τ / 3)) ^ 3 := by
        have hm2 := mul_le_mul hsq h1 hbase_nn (sq_nonneg _)
        linarith [show (2 * γ * τ / 3) ^ 2 * (2 * γ * τ / 3) = (2 * γ * τ / 3) ^ 3 by ring,
          show (Real.exp (2 * γ * τ / 3)) ^ 2 * Real.exp (2 * γ * τ / 3) =
            (Real.exp (2 * γ * τ / 3)) ^ 3 by ring]
      have hexp3 : (Real.exp (2 * γ * τ / 3)) ^ 3 = Real.exp (2 * γ * τ) := by
        rw [← Real.exp_nat_mul]
        push_cast
        ring_nf
      rwa [hexp3] at hcu
    have hexp_neg_ub : Real.exp (-2 * γ * τ) ≤ 27 / (8 * γ ^ 3 * τ ^ 3) := by
      rw [show -2 * γ * τ = -(2 * γ * τ) by ring, Real.exp_neg]
      have hden_pos : 0 < (2 * γ * τ / 3) ^ 3 := by positivity
      rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
      have hm := mul_le_mul_of_nonneg_left hexp_cu (by positivity : 0 ≤ 27 / (8 * γ ^ 3 * τ ^ 3))
      have hcancel : (27 / (8 * γ ^ 3 * τ ^ 3)) * (2 * γ * τ / 3) ^ 3 = 1 := by
        field_simp [hγ_pos.ne', hτ_pos.ne']
        ring
      linarith
    have h1_τ2 : 1 + τ ^ 2 ≤ 2 * τ ^ 2 := by
      have hp := mul_nonneg (by linarith only [hτ_ge1] : (0 : ℝ) ≤ τ - 1)
        (by linarith only [hτ_ge1] : (0 : ℝ) ≤ τ + 1)
      linarith
    have hJ_ub : J ≤ K_num / τ := by
      have hm1 := mul_le_mul_of_nonneg_left hexp_gap (by positivity : 0 ≤ (1 + τ ^ 2) * M_out)
      have hm2 := mul_le_mul (mul_le_mul h1_τ2 (by linarith : M_out ≤ M_out + 1) hM_nn
        (by positivity)) hexp_neg_ub (Real.exp_pos _).le (by positivity)
      have hsimp : (2 * τ ^ 2 * (M_out + 1)) * (27 / (8 * γ ^ 3 * τ ^ 3)) = K_num / τ := by
        dsimp [K_num]
        field_simp [hγ_pos.ne', hτ_pos.ne']
        ring
      linarith
    have hK_lt : K_num / τ < J / 2 := by
      rw [div_lt_iff₀ hτ_pos]
      have hm := (div_lt_iff₀ hJ_pos).mp hτ_large
      linarith
    linarith
  have hJ_zero : J = 0 := le_antisymm hJ_le_zero hJ_nn
  -- Step 3: Continuous E ≥ 0 on [t₀, t_star] with ∫_{t₀}^{t_star} E = 0 vanishes at t_eval ∈ [t₀, t_star]
  have ht_eval_nn : 0 ≤ E t_eval := hE_nn t_eval (le_trans ht_eval (le_trans ht_lt.le ht₂_b))
  by_contra hne
  have hE_pos : 0 < E t_eval := lt_of_le_of_ne ht_eval_nn (Ne.symm hne)
  rcases Metric.continuous_iff.mp hE_cont t_eval (E t_eval / 2) (by linarith) with ⟨δ, hδ_pos, hball⟩
  let c : ℝ := max t₀ (t_eval - δ / 2)
  let d : ℝ := min t_star (t_eval + δ / 2)
  have ht₀_c : t₀ ≤ c := le_max_left _ _
  have hd_ts : d ≤ t_star := min_le_left _ _
  have hc_lt_d : c < d := by
    dsimp [c, d]
    rw [lt_min_iff, max_lt_iff, max_lt_iff]
    refine ⟨⟨ht₀_lt, by linarith⟩, ⟨by dsimp [t₀]; linarith, by linarith⟩⟩
  have hE_int_a : ∀ x y : ℝ, IntervalIntegrable E volume x y :=
    fun x y => hE_cont.intervalIntegrable x y
  have hsplit :
      J = (∫ t in t₀..c, E t) + (∫ t in c..d, E t) + (∫ t in d..t_star, E t) := by
    dsimp [J]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hE_int_a t₀ d) (hE_int_a d t_star),
        ← intervalIntegral.integral_add_adjacent_intervals (hE_int_a t₀ c) (hE_int_a c d)]
  have h1_nn : 0 ≤ ∫ t in t₀..c, E t :=
    intervalIntegral.integral_nonneg ht₀_c
      (fun t ht => hE_nn t (le_trans ht.2 (le_trans (le_trans hc_lt_d.le hd_ts) (le_trans ht_lt.le ht₂_b))))
  have h3_nn : 0 ≤ ∫ t in d..t_star, E t :=
    intervalIntegral.integral_nonneg hd_ts
      (fun t ht => hE_nn t (le_trans ht.2 (le_trans ht_lt.le ht₂_b)))
  have h2_lb : (d - c) * (E t_eval / 2) ≤ ∫ t in c..d, E t := by
    have hconst : (d - c) * (E t_eval / 2) = ∫ _t in c..d, (E t_eval / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst]
    apply integral_mono_on hc_lt_d.le intervalIntegrable_const (hE_int_a c d)
    intro t ht
    have hdist : dist t t_eval < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : t_eval - δ / 2 ≤ c := le_max_right _ _
      have h2 : d ≤ t_eval + δ / 2 := min_le_right _ _
      refine ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hEdist := hball t hdist
    rw [Real.dist_eq, abs_lt] at hEdist
    linarith [hEdist.1]
  have h2_pos : 0 < (d - c) * (E t_eval / 2) := mul_pos (by linarith) (by linarith)
  linarith [hJ_zero, hsplit, h1_nn, h3_nn, h2_lb, h2_pos]

/-! ### 6. 4D Flow-Isometry Integration and Degenerate Killing Horizon Assembly (`0 sorry`) -/

lemma pderiv4_sub {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) (α : Fin 4) :
    pderiv4 α (fun z => f₁ z - f₂ z) x = pderiv4 α f₁ x - pderiv4 α f₂ x := by
  unfold pderiv4
  have hs : HasFDerivAt (fun z => f₁ z - f₂ z) (fderiv ℝ f₁ x - fderiv ℝ f₂ x) x :=
    hf₁.hasFDerivAt.sub hf₂.hasFDerivAt
  rw [hs.fderiv]
  simp

lemma pderiv4_const_mul (c : ℝ) {f : Vec4 → ℝ} {x : Vec4}
    (hf : DifferentiableAt ℝ f x) (α : Fin 4) :
    pderiv4 α (fun z => c * f z) x = c * pderiv4 α f x := by
  have hm := pderiv4_mul (differentiableAt_const c) hf α
  have hc0 : pderiv4 α (fun _ : Vec4 => c) x = 0 := by
    unfold pderiv4
    simp
  rw [hc0] at hm
  linarith

/-- Linearity of `lieDerivMetric4` under `X - c • Y` (`0 sorry`). -/
theorem lieDerivMetric4_sub_smul {X Y : VecField4} {g : Sym2Field4} {x : Vec4} (c : ℝ)
    (hX : ∀ σ : Fin 4, DifferentiableAt ℝ (fun z => X z σ) x)
    (hY : ∀ σ : Fin 4, DifferentiableAt ℝ (fun z => Y z σ) x) (μ ν : Fin 4) :
    lieDerivMetric4 (fun z => X z - c • Y z) g x μ ν =
      lieDerivMetric4 X g x μ ν - c * lieDerivMetric4 Y g x μ ν := by
  have hfn : ∀ σ : Fin 4, (fun z => (X z - c • Y z) σ) = fun z => X z σ - c * Y z σ := by
    intro σ; ext z; simp
  have hp : ∀ α σ : Fin 4,
      pderiv4 α (fun z => (X z - c • Y z) σ) x =
        pderiv4 α (fun z => X z σ) x - c * pderiv4 α (fun z => Y z σ) x := by
    intro α σ
    rw [hfn σ,
        pderiv4_sub (f₂ := fun z => c * Y z σ) (hX σ) ((differentiableAt_const c).mul (hY σ)) α,
        pderiv4_const_mul c (hY σ) α]
  unfold lieDerivMetric4
  simp_rw [hp]
  have hpt : ∀ σ : Fin 4, (X x - c • Y x) σ = X x σ - c * Y x σ := fun _ => by simp
  simp_rw [hpt]
  simp only [Fin.sum_univ_four]
  ring

/-- Linear combination `X - c • Y` of two Killing vector fields on an open set `U` is a Killing
vector field on `U` (`0 sorry`). -/
theorem isKillingField4_sub_smul {X Y : VecField4} {g : Sym2Field4} {U : Set Vec4} (c : ℝ)
    (hOpen : IsOpen U)
    (hX_diff : ∀ σ : Fin 4, DifferentiableOn ℝ (fun z => X z σ) U)
    (hY_diff : ∀ σ : Fin 4, DifferentiableOn ℝ (fun z => Y z σ) U)
    (hKillX : IsKillingField4 X g U)
    (hKillY : IsKillingField4 Y g U) :
    IsKillingField4 (fun z => X z - c • Y z) g U := by
  intro x hx μ ν
  rw [lieDerivMetric4_sub_smul c
    (fun σ => (hX_diff σ x hx).differentiableAt (hOpen.mem_nhds hx))
    (fun σ => (hY_diff σ x hx).differentiableAt (hOpen.mem_nhds hx)),
    hKillX x hx μ ν, hKillY x hx μ ν]
  ring

/-- **4D Killing Flow Integration Theorem (`0 sorry`)**:
On any open set `U ⊆ ℝ⁴` invariant under a smooth flow `Φ : ℝ → Vec4 → Vec4` generated at `θ = 0`
by `Z`, if `IsKillingField4 Z g U` (`ℒ_Z g = 0` on `U`), then every diffeomorphism `Φ θ` is an
exact metric isometry (`pullbackSym2_4 (Φ θ) g x = g x` for all `θ ∈ ℝ` and `x ∈ U`). -/
theorem pullbackSym2_4_eq_of_isKillingField4
    {g : Sym2Field4} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {U : Set Vec4}
    (hOpen : IsOpen U)
    (hΦ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦ_maps : ∀ θ : ℝ, MapsTo (Φ θ) U U)
    (hΦ_zero : ∀ z ∈ U, Φ 0 z = z)
    (hΦ_add : ∀ θ₁ θ₂ : ℝ, ∀ z ∈ U, Φ (θ₁ + θ₂) z = Φ θ₁ (Φ θ₂ z))
    (hΦ_gen : ∀ z ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => Φ θ z σ) (Z z σ) 0)
    (hg_diff : ∀ μ ν : Fin 4, DifferentiableOn ℝ (fun z => g z μ ν) U)
    (hKill : IsKillingField4 Z g U) :
    ∀ θ : ℝ, ∀ x ∈ U, pullbackSym2_4 (Φ θ) g x = g x := by
  have hOpenP : IsOpen ((Set.univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hOpen
  have hΦ_diffAt : ∀ (t : ℝ) {z : Vec4}, z ∈ U → DifferentiableAt ℝ (Φ t) z := by
    intro t z hz
    have hm : (t, z) ∈ (Set.univ : Set ℝ) ×ˢ U := ⟨trivial, hz⟩
    have hd : DifferentiableAt ℝ (Function.uncurry Φ) (t, z) :=
      (hΦ_smooth.contDiffAt (hOpenP.mem_nhds hm)).differentiableAt (by simp)
    exact hd.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) t z).differentiableAt
  have hJ0 : ∀ y ∈ U, jacobianMat4 (Φ 0) y = 1 := by
    intro y hy
    ext ρ μ
    let proj : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 ρ)
    have hproj : ∀ v : Vec4, proj v = v ρ := fun v => by
      change @inner ℝ Vec4 _ (basisVec4 ρ) v = v ρ
      fin_cases ρ <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
    have hev : (fun z : Vec4 => Φ 0 z ρ) =ᶠ[nhds y] (fun z : Vec4 => proj z) := by
      filter_upwards [hOpen.mem_nhds hy] with z hz
      rw [hproj, hΦ_zero z hz]
    change pderiv4 μ (fun z => Φ 0 z ρ) y = (1 : Matrix (Fin 4) (Fin 4) ℝ) ρ μ
    unfold pderiv4
    rw [hev.fderiv_eq, proj.fderiv, hproj (basisVec4 μ)]
    fin_cases ρ <;> fin_cases μ <;> simp [basisVec4, EuclideanSpace.single]
  have hJ_deriv0 : ∀ y ∈ U, ∀ ρ μ : Fin 4,
      HasDerivAt (fun h => jacobianMat4 (Φ h) y ρ μ) (pderiv4 μ (fun z => Z z ρ) y) 0 := by
    intro y hy ρ μ
    let proj : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 ρ)
    have hproj : ∀ v : Vec4, proj v = v ρ := fun v => by
      change @inner ℝ Vec4 _ (basisVec4 ρ) v = v ρ
      fin_cases ρ <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
    let F : ℝ × Vec4 → ℝ := proj ∘ Function.uncurry Φ
    have hF_val : ∀ h z, F (h, z) = Φ h z ρ := fun h z => hproj (Φ h z)
    have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F ((Set.univ : Set ℝ) ×ˢ U) :=
      proj.contDiff.comp_contDiffOn hΦ_smooth
    have hF_at : ContDiffAt ℝ (⊤ : ℕ∞) F ((0 : ℝ), y) :=
      hF_cd.contDiffAt (hOpenP.mem_nhds ⟨trivial, hy⟩)
    have hsymm : IsSymmSndFDerivAt ℝ F ((0 : ℝ), y) :=
      hF_at.isSymmSndFDerivAt (by simp)
    have hDF_diff : DifferentiableAt ℝ (fderiv ℝ F) ((0 : ℝ), y) :=
      (hF_at.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    let ev_μ : ((ℝ × Vec4) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVec4 μ)
    let ev_1 : ((ℝ × Vec4) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec4))
    have h_eq1 : (fun h : ℝ => jacobianMat4 (Φ h) y ρ μ) =
        fun h : ℝ => ev_μ (fderiv ℝ F (h, y)) := by
      ext h
      change pderiv4 μ (fun z => Φ h z ρ) y = _
      unfold pderiv4
      simp_rw [← hF_val]
      have hdiff : DifferentiableAt ℝ F (h, y) :=
        (hF_cd.contDiffAt (hOpenP.mem_nhds ⟨trivial, hy⟩)).differentiableAt (by simp)
      have hcomp : HasFDerivAt (fun z : Vec4 => F (h, z))
          ((fderiv ℝ F (h, y)).comp (ContinuousLinearMap.inr ℝ ℝ Vec4)) y :=
        hdiff.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) h y)
      rw [hcomp.fderiv]; rfl
    rw [h_eq1]
    have hZ_eq : (fun z : Vec4 => Z z ρ) =ᶠ[nhds y]
        (fun z : Vec4 => ev_1 (fderiv ℝ F ((0 : ℝ), z))) := by
      filter_upwards [hOpen.mem_nhds hy] with z hz
      have hdiff : DifferentiableAt ℝ F ((0 : ℝ), z) :=
        (hF_cd.contDiffAt (hOpenP.mem_nhds ⟨trivial, hz⟩)).differentiableAt (by simp)
      have hcomp : HasDerivAt (fun h : ℝ => F (h, z)) (fderiv ℝ F ((0 : ℝ), z) (1, 0)) (0 : ℝ) := by
        have hf : HasFDerivAt (fun h : ℝ => F (h, z))
            ((fderiv ℝ F ((0 : ℝ), z)).comp (ContinuousLinearMap.inl ℝ ℝ Vec4)) (0 : ℝ) :=
          hdiff.hasFDerivAt.comp (0 : ℝ) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) z)
        simpa using hf.hasDerivAt
      simp_rw [hF_val] at hcomp
      exact (hΦ_gen z hz ρ).unique hcomp
    have hZ_pderiv : pderiv4 μ (fun z => Z z ρ) y =
        fderiv ℝ (fderiv ℝ F) ((0 : ℝ), y) (0, basisVec4 μ) (1, 0) := by
      unfold pderiv4
      rw [hZ_eq.fderiv_eq]
      have hcomp : HasFDerivAt (fun z : Vec4 => ev_1 (fderiv ℝ F ((0 : ℝ), z)))
          (ev_1.comp ((fderiv ℝ (fderiv ℝ F) ((0 : ℝ), y)).comp (ContinuousLinearMap.inr ℝ ℝ Vec4))) y :=
        ev_1.hasFDerivAt.comp y
          (hDF_diff.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) y))
      rw [hcomp.fderiv]; rfl
    rw [hZ_pderiv, ← hsymm.eq ((1 : ℝ), (0 : Vec4)) ((0 : ℝ), basisVec4 μ)]
    have hcomp_h : HasFDerivAt (fun h : ℝ => ev_μ (fderiv ℝ F (h, y)))
        (ev_μ.comp ((fderiv ℝ (fderiv ℝ F) ((0 : ℝ), y)).comp (ContinuousLinearMap.inl ℝ ℝ Vec4))) (0 : ℝ) :=
      ev_μ.hasFDerivAt.comp (0 : ℝ)
        (hDF_diff.hasFDerivAt.comp (0 : ℝ) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) y))
    simpa [ev_μ] using hcomp_h.hasDerivAt
  have hPB_deriv0 : ∀ y ∈ U, ∀ α β : Fin 4,
      HasDerivAt (fun h => pullbackSym2_4 (Φ h) g y α β) 0 0 := by
    intro y hy α β
    have hΦ_vec_deriv : HasDerivAt (fun h => Φ h y) (Z y) 0 := by
      have hsum : HasDerivAt (fun h => ∑ σ : Fin 4, (Φ h y σ) • basisVec4 σ)
          (∑ σ : Fin 4, (Z y σ) • basisVec4 σ) 0 := by
        simpa [Finset.sum_fn] using HasDerivAt.sum
          (fun σ (_ : σ ∈ (univ : Finset (Fin 4))) => (hΦ_gen y hy σ).smul_const (basisVec4 σ))
      simpa [← vec4_eq_sum_basis] using hsum
    have hg_deriv : ∀ ρ τ : Fin 4,
        HasDerivAt (fun h => g (Φ h y) ρ τ)
          (∑ σ : Fin 4, Z y σ * pderiv4 σ (fun z => g z ρ τ) y) 0 := by
      intro ρ τ
      have hgd : DifferentiableAt ℝ (fun z => g z ρ τ) y :=
        (hg_diff ρ τ y hy).differentiableAt (hOpen.mem_nhds hy)
      have hgd' : DifferentiableAt ℝ (fun z => g z ρ τ) (Φ 0 y) := by
        rwa [hΦ_zero y hy]
      have hc : HasDerivAt (fun h => g (Φ h y) ρ τ)
          (fderiv ℝ (fun z => g z ρ τ) y (Z y)) 0 := by
        have hc0 := hgd'.hasFDerivAt.comp_hasDerivAt 0 hΦ_vec_deriv
        rwa [hΦ_zero y hy] at hc0
      have hlin : fderiv ℝ (fun z => g z ρ τ) y (Z y) =
          ∑ σ : Fin 4, Z y σ * pderiv4 σ (fun z => g z ρ τ) y := by
        conv_lhs => rw [vec4_eq_sum_basis (Z y)]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro σ _
        rw [map_smul, smul_eq_mul]
        rfl
      rwa [hlin] at hc
    have hfn : (fun h => pullbackSym2_4 (Φ h) g y α β) =
        fun h => ∑ ρ : Fin 4, ∑ τ : Fin 4,
          jacobianMat4 (Φ h) y ρ α * g (Φ h y) ρ τ * jacobianMat4 (Φ h) y τ β := by
      ext h
      unfold pullbackSym2_4
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hfn]
    have hterm : ∀ ρ τ : Fin 4,
        HasDerivAt
          (fun h => jacobianMat4 (Φ h) y ρ α * g (Φ h y) ρ τ * jacobianMat4 (Φ h) y τ β)
          ((pderiv4 α (fun z => Z z ρ) y * g (Φ 0 y) ρ τ +
            jacobianMat4 (Φ 0) y ρ α * (∑ σ : Fin 4, Z y σ * pderiv4 σ (fun z => g z ρ τ) y)) *
              jacobianMat4 (Φ 0) y τ β +
            (jacobianMat4 (Φ 0) y ρ α * g (Φ 0 y) ρ τ) * pderiv4 β (fun z => Z z τ) y) 0 :=
      fun ρ τ => ((hJ_deriv0 y hy ρ α).mul (hg_deriv ρ τ)).mul (hJ_deriv0 y hy τ β)
    have hsum2 :
        HasDerivAt
          (fun h => ∑ ρ : Fin 4, ∑ τ : Fin 4,
            jacobianMat4 (Φ h) y ρ α * g (Φ h y) ρ τ * jacobianMat4 (Φ h) y τ β)
          (∑ ρ : Fin 4, ∑ τ : Fin 4,
            ((pderiv4 α (fun z => Z z ρ) y * g (Φ 0 y) ρ τ +
              jacobianMat4 (Φ 0) y ρ α * (∑ σ : Fin 4, Z y σ * pderiv4 σ (fun z => g z ρ τ) y)) *
                jacobianMat4 (Φ 0) y τ β +
              (jacobianMat4 (Φ 0) y ρ α * g (Φ 0 y) ρ τ) * pderiv4 β (fun z => Z z τ) y)) 0 := by
      have hs := HasDerivAt.sum (u := (univ : Finset (Fin 4)))
        (fun ρ _ => by
          simpa [Finset.sum_fn] using HasDerivAt.sum (u := (univ : Finset (Fin 4)))
            (fun τ _ => hterm ρ τ))
      simpa [Finset.sum_fn] using hs
    convert hsum2 using 1
    rw [hJ0 y hy, hΦ_zero y hy]
    have hkill_y := hKill y hy α β
    unfold lieDerivMetric4 at hkill_y
    simp only [Matrix.one_apply, Fin.sum_univ_four] at hkill_y ⊢
    fin_cases α <;> fin_cases β <;> simp at hkill_y ⊢ <;> linarith
  have hJ_comp : ∀ (h θ : ℝ) {x : Vec4}, x ∈ U →
      jacobianMat4 (Φ (h + θ)) x = jacobianMat4 (Φ h) (Φ θ x) * jacobianMat4 (Φ θ) x := by
    intro h θ x hx
    ext m a
    rw [Matrix.mul_apply]
    change pderiv4 a (fun z => Φ (h + θ) z m) x =
      ∑ b : Fin 4, pderiv4 b (fun z => Φ h z m) (Φ θ x) * pderiv4 a (fun z => Φ θ z b) x
    let proj : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 m)
    have hproj : ∀ v : Vec4, proj v = v m := fun v => by
      change @inner ℝ Vec4 _ (basisVec4 m) v = v m
      fin_cases m <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
    have hev : (fun z : Vec4 => Φ (h + θ) z m) =ᶠ[nhds x] ((proj ∘ Φ h) ∘ Φ θ) := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      simp [Function.comp, hproj, hΦ_add h θ z hz]
    unfold pderiv4
    rw [hev.fderiv_eq]
    have hy : Φ θ x ∈ U := hΦ_maps θ hx
    have hd1 : DifferentiableAt ℝ (proj ∘ Φ h) (Φ θ x) :=
      proj.differentiableAt.comp (Φ θ x) (hΦ_diffAt h hy)
    have hd2 : DifferentiableAt ℝ (Φ θ) x := hΦ_diffAt θ hx
    rw [fderiv_comp x hd1 hd2, ContinuousLinearMap.comp_apply]
    let v : Vec4 := fderiv ℝ (Φ θ) x (basisVec4 a)
    have hv_coord : ∀ b : Fin 4, v b = fderiv ℝ (fun z => Φ θ z b) x (basisVec4 a) := by
      intro b
      let pb : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 b)
      have hpb : ∀ w : Vec4, pb w = w b := fun w => by
        change @inner ℝ Vec4 _ (basisVec4 b) w = w b
        fin_cases b <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
      have hfn : (fun z : Vec4 => Φ θ z b) = pb ∘ Φ θ := by ext z; exact (hpb (Φ θ z)).symm
      rw [hfn, fderiv_comp x pb.differentiableAt hd2, pb.fderiv, ContinuousLinearMap.comp_apply,
          hpb v]
    change fderiv ℝ (proj ∘ Φ h) (Φ θ x) v = _
    rw [vec4_eq_sum_basis v, map_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [map_smul, smul_eq_mul, hv_coord b]
    have hfn_m : (fun z : Vec4 => Φ h z m) = proj ∘ Φ h := by ext z; exact (hproj (Φ h z)).symm
    rw [hfn_m]
    ring
  intro θ x hx
  ext μ ν
  have hderiv_zero : ∀ t : ℝ, HasDerivAt (fun s => pullbackSym2_4 (Φ s) g x μ ν) 0 t := by
    intro t
    have hy : Φ t x ∈ U := hΦ_maps t hx
    have hshift : ∀ h : ℝ,
        pullbackSym2_4 (Φ (h + t)) g x μ ν =
          ∑ α : Fin 4, ∑ β : Fin 4,
            jacobianMat4 (Φ t) x α μ * pullbackSym2_4 (Φ h) g (Φ t x) α β *
              jacobianMat4 (Φ t) x β ν := by
      intro h
      have hmat : pullbackSym2_4 (Φ (h + t)) g x =
          (jacobianMat4 (Φ t) x).transpose * pullbackSym2_4 (Φ h) g (Φ t x) *
            jacobianMat4 (Φ t) x := by
        unfold pullbackSym2_4
        rw [hJ_comp h t hx, hΦ_add h t x hx, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [hmat]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hd0 : HasDerivAt (fun h => pullbackSym2_4 (Φ (h + t)) g x μ ν) 0 0 := by
      simp_rw [hshift]
      have hs := HasDerivAt.sum (u := (univ : Finset (Fin 4)))
        (fun α _ => by
          simpa [Finset.sum_fn] using HasDerivAt.sum (u := (univ : Finset (Fin 4)))
            (fun β _ =>
              (((hPB_deriv0 (Φ t x) hy α β).const_mul (jacobianMat4 (Φ t) x α μ)).mul_const
                (jacobianMat4 (Φ t) x β ν))))
      have hs' : HasDerivAt
          (fun h => ∑ α : Fin 4, ∑ β : Fin 4,
            jacobianMat4 (Φ t) x α μ * pullbackSym2_4 (Φ h) g (Φ t x) α β *
              jacobianMat4 (Φ t) x β ν)
          (∑ α : Fin 4, ∑ β : Fin 4,
            jacobianMat4 (Φ t) x α μ * (0 : ℝ) * jacobianMat4 (Φ t) x β ν) 0 := by
        simpa [Finset.sum_fn] using hs
      simpa using hs'
    have hd0' : HasDerivAt (fun h => pullbackSym2_4 (Φ (h + t)) g x μ ν) 0 (t - t) := by
      simpa [sub_self] using hd0
    have hid_sub : HasDerivAt (fun s : ℝ => s - t) (1 - 0) t :=
      (hasDerivAt_id t).sub (hasDerivAt_const t t)
    have hcomp := HasDerivAt.comp (h := fun s : ℝ => s - t) t hd0' hid_sub
    have hfn_eq : ((fun h => pullbackSym2_4 (Φ (h + t)) g x μ ν) ∘ fun s : ℝ => s - t) =
        fun s => pullbackSym2_4 (Φ s) g x μ ν := by
      ext s; simp
    simpa [hfn_eq] using hcomp
  have hdiff_all : Differentiable ℝ (fun s => pullbackSym2_4 (Φ s) g x μ ν) :=
    fun t => (hderiv_zero t).differentiableAt
  have hconst := is_const_of_deriv_eq_zero hdiff_all (fun t => (hderiv_zero t).deriv) θ 0
  have h0_eq : pullbackSym2_4 (Φ 0) g x = g x := by
    unfold pullbackSym2_4
    rw [hJ0 x hx, hΦ_zero x hx, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [hconst, h0_eq]

/-- **4D Degenerate Killing Horizon & Periodic Killing Flow Assembly (`0 sorry`)**:
Once `IsKillingField4 Z g U'` (`ℒ_Z g = 0`) is established on any `ΦT`-, `ΦZ`-invariant open
sub-collar `U' ⊆ U` around `H` inside an `EquivariantBoostedCollar4`, finite flow isometry
`ΦZ_θ^* g = g`, Killingness of `K = T - Ω_rot • Z`, second-order vanishing `d(g(K, K))|_H = 0`
(zero surface gravity), and all predicates of `IsEffectivePeriodicKillingFlow4` and
`IsDegenerateKillingHorizon4` follow automatically. -/
theorem periodicFlow_and_degenerateHorizon_of_subcollar_killing
    {g : Sym2Field4} {T Z : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4}
    {Ω H U U' : Set Vec4} {f_H r_fn : Vec4 → ℝ} {ι : Vec3 → Vec4} {Ω_rot : ℝ}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    (hOpen' : IsOpen U') (hU'_U : U' ⊆ U) (hU_Ω : U ⊆ Ω) (hH_U' : H ⊆ U')
    (hΦT_U' : ∀ s : ℝ, MapsTo (ΦT s) U' U')
    (hΦZ_U' : ∀ θ : ℝ, MapsTo (ΦZ θ) U' U')
    (hZ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hr_smooth : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U)
    (hH_r : H = {x ∈ U | r_fn x = 0})
    (hr_reg : ∀ x ∈ H, ∃ μ : Fin 4, pderiv4 μ r_fn x ≠ 0)
    (hr_null : ∀ x ∈ H, gradNormSq4 g r_fn x = 0)
    (hΦZ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_H : ∀ θ : ℝ, MapsTo (ΦZ θ) H H)
    (hΦZ_zero : ∀ x ∈ U, ΦZ 0 x = x)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x))
    (hΦZ_per : ∀ x ∈ U, ΦZ (2 * Real.pi) x = x)
    (hΦZ_eff : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∃ x ∈ H, ΦZ θ x ≠ x)
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0)
    (hTZ_comm : ∀ x ∈ U, lieBracket4 T Z x = 0)
    (hFlows_comm : ∀ s θ : ℝ, ∀ x ∈ U, ΦT s (ΦZ θ x) = ΦZ θ (ΦT s x))
    (hK_ne : ∀ x ∈ H, (T x - Ω_rot • Z x) ≠ 0)
    (hK_null : ∀ x ∈ H, quadForm4 (g x) (T x - Ω_rot • Z x) = 0)
    (hK_norm : ∀ x ∈ H, ∃ α : ℝ, α ≠ 0 ∧
      ∀ ν : Fin 4, (∑ μ : Fin 4, g x μ ν * (T x - Ω_rot • Z x) μ) = α * pderiv4 ν r_fn x)
    (hK_geod : ∀ x ∈ H,
      covDerivVec4 g (fun z => T z - Ω_rot • Z z) (fun z => T z - Ω_rot • Z z) x = 0)
    (hKillZ : IsKillingField4 Z g U') :
    IsEffectivePeriodicKillingFlow4 g T ΦT Z ΦZ U' H ∧
      IsDegenerateKillingHorizon4 g (fun x => T x - Ω_rot • Z x) U' H := by
  have hU'_Ω : U' ⊆ Ω := Subset.trans hU'_U hU_Ω
  have hZ_smooth' : ContDiffOn ℝ (⊤ : ℕ∞) Z U' := hZ_smooth.mono hU'_U
  have hT_smooth' : ContDiffOn ℝ (⊤ : ℕ∞) T U' := hData.smooth_T.mono hU'_Ω
  have hΦZ_smooth' : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U') :=
    hΦZ_smooth.mono (Set.prod_mono Subset.rfl hU'_U)
  have hg_diff' : ∀ μ ν : Fin 4, DifferentiableOn ℝ (fun z => g z μ ν) U' :=
    fun μ ν => ((hData.vacuum.smooth μ ν).mono hU'_Ω).differentiableOn (by simp)
  have hT_diff' : ∀ σ : Fin 4, DifferentiableOn ℝ (fun z => T z σ) U' := fun σ =>
    (((innerSL ℝ (basisVec4 σ)).contDiff.comp_contDiffOn hT_smooth').differentiableOn (by simp)).congr
      (fun z _ => by
        change T z σ = @inner ℝ Vec4 _ (basisVec4 σ) (T z)
        fin_cases σ <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single])
  have hZ_diff' : ∀ σ : Fin 4, DifferentiableOn ℝ (fun z => Z z σ) U' := fun σ =>
    (((innerSL ℝ (basisVec4 σ)).contDiff.comp_contDiffOn hZ_smooth').differentiableOn (by simp)).congr
      (fun z _ => by
        change Z z σ = @inner ℝ Vec4 _ (basisVec4 σ) (Z z)
        fin_cases σ <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single])
  have hKillT' : IsKillingField4 T g U' :=
    fun x hx μ ν => hData.killing_T x (hU'_Ω hx) μ ν
  have hKillK' : IsKillingField4 (fun z => T z - Ω_rot • Z z) g U' :=
    isKillingField4_sub_smul Ω_rot hOpen' hT_diff' hZ_diff' hKillT' hKillZ
  have hK_smooth' : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T z - Ω_rot • Z z) U' :=
    hT_smooth'.sub ((contDiffOn_const (c := Ω_rot)).smul hZ_smooth')
  have hK_diff' : ∀ σ : Fin 4, DifferentiableOn ℝ (fun z => (T z - Ω_rot • Z z) σ) U' := fun σ =>
    (((innerSL ℝ (basisVec4 σ)).contDiff.comp_contDiffOn hK_smooth').differentiableOn (by simp)).congr
      (fun z _ => by
        change (T z - Ω_rot • Z z) σ = @inner ℝ Vec4 _ (basisVec4 σ) (T z - Ω_rot • Z z)
        fin_cases σ <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single])
  have hLor' : IsLorentzianMetric4 g U' :=
    fun x hx => hData.vacuum.lorentzian x (hU'_Ω hx)
  have hH_r' : H = {x ∈ U' | r_fn x = 0} := by
    ext x
    constructor
    · intro hxH
      refine ⟨hH_U' hxH, ?_⟩
      rw [hH_r] at hxH
      exact hxH.2
    · intro ⟨hxU', hr0⟩
      rw [hH_r]
      exact ⟨hU'_U hxU', hr0⟩
  have hH_nonempty : H.Nonempty :=
    ⟨ι (sphereChart2 0 0),
      hData.section_mapsTo (sphereChart2_mem_unitSphere2 (by norm_num) 0)⟩
  refine ⟨?_, ?_⟩
  · exact
      { isOpen_domain := hOpen'
        horizon_subset := hH_U'
        stationary_invariant := hΦT_U'
        smooth_Z := hZ_smooth'
        killing_Z := hKillZ
        smooth_flow_Z := hΦZ_smooth'
        flow_mapsTo := hΦZ_U'
        horizon_mapsTo := hΦZ_H
        flow_zero := fun x hx => hΦZ_zero x (hU'_U hx)
        flow_add := fun θ₁ θ₂ x hx => hΦZ_add θ₁ θ₂ x (hU'_U hx)
        flow_period_two_pi := fun x hx => hΦZ_per x (hU'_U hx)
        flow_effective_on_horizon := hΦZ_eff
        flow_isometry := pullbackSym2_4_eq_of_isKillingField4 hOpen' hΦZ_smooth' hΦZ_U'
          (fun z hz => hΦZ_zero z (hU'_U hz))
          (fun θ₁ θ₂ z hz => hΦZ_add θ₁ θ₂ z (hU'_U hz))
          (fun z hz => hΦZ_gen z (hU'_U hz))
          hg_diff' hKillZ
        flow_generator := fun x hx => hΦZ_gen x (hU'_U hx)
        commutes_with_T := fun x hx => hTZ_comm x (hU'_U hx)
        flows_commute := fun s θ x hx => hFlows_comm s θ x (hU'_U hx) }
  · exact
      { isOpen_domain := hOpen'
        subset_domain := hH_U'
        nonempty_horizon := hH_nonempty
        embedded_null_hypersurface :=
          ⟨r_fn, hr_smooth.mono hU'_U, hH_r', hr_reg, hr_null, hK_norm⟩
        smooth_K := hK_smooth'
        killing_K := hKillK'
        generator_nonvanishing := hK_ne
        null_on_horizon := hK_null
        zero_surface_gravity := fun x hxH μ => by
          have hid := (killing_norm_grad_eq_neg_two_covDeriv_of_lorentzian
            hOpen' hLor' hg_diff' hK_diff' hKillK').1 x (hH_U' hxH) μ
          rw [hid, hK_geod x hxH]
          simp
        affinely_geodesic := hK_geod }

/-- Boosted radial sub-collar `U_{r₁} = {x ∈ U | |r_fn x| < r₁}` around `H = {x ∈ U | r_fn x = 0}`. -/
def boostedSubcollar4 (U : Set Vec4) (r_fn : Vec4 → ℝ) (r₁ : ℝ) : Set Vec4 :=
  {x ∈ U | |r_fn x| < r₁}

/-- **Openness, Horizon Containment, and `(ΦT, ΦZ)`-Equivariance of Boosted Radial Sub-Collars
(`0 sorry`)**:
For every positive radius `r₁ > 0`, the boosted radial sub-collar `U' = boostedSubcollar4 U r_fn r₁`
is open, contained in `U`, contains the horizon `H = {x ∈ U | r_fn x = 0}`, and is invariant under
both `ΦT s` and `ΦZ θ` for all `s, θ ∈ ℝ`. -/
theorem subcollar_open_and_equivariant_of_boosted_collar
    {U H : Set Vec4} {ΦT ΦZ : ℝ → Vec4 → Vec4} {r_fn : Vec4 → ℝ} {r₁ : ℝ}
    (hOpen : IsOpen U) (hr₁ : 0 < r₁)
    (hrf_cont : ContinuousOn r_fn U)
    (hH_rf : H = {x ∈ U | r_fn x = 0})
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hrf_ΦT : ∀ s : ℝ, ∀ x ∈ U, r_fn (ΦT s x) = r_fn x)
    (hrf_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, r_fn (ΦZ θ x) = r_fn x) :
    let U' := boostedSubcollar4 U r_fn r₁
    IsOpen U' ∧
    U' ⊆ U ∧
    H ⊆ U' ∧
    (∀ s : ℝ, MapsTo (ΦT s) U' U') ∧
    (∀ θ : ℝ, MapsTo (ΦZ θ) U' U') := by
  dsimp only
  have habs_cont : ContinuousOn (fun x => |r_fn x|) U :=
    continuous_abs.comp_continuousOn hrf_cont
  have hOpen' : IsOpen (boostedSubcollar4 U r_fn r₁) := by
    have hset : boostedSubcollar4 U r_fn r₁ = U ∩ (fun x => |r_fn x|) ⁻¹' Iio r₁ := rfl
    rw [hset]
    exact habs_cont.isOpen_inter_preimage hOpen isOpen_Iio
  refine ⟨hOpen', fun _ hx => hx.1, ?_, ?_, ?_⟩
  · intro x hxH
    rw [hH_rf] at hxH
    refine ⟨hxH.1, ?_⟩
    rw [hxH.2, abs_zero]
    exact hr₁
  · intro s x hx
    refine ⟨hΦT_U s hx.1, ?_⟩
    rw [hrf_ΦT s x hx.1]
    exact hx.2
  · intro θ x hx
    refine ⟨hΦZ_U θ hx.1, ?_⟩
    rw [hrf_ΦZ θ x hx.1]
    exact hx.2

/-- **Quantitative Two-Sided Spacelike `dr_fn` Regime on Boosted Sub-Collars (`0 sorry`)**:
Inside `boostedSubcollar4 U r_fn r₁` for any `0 < r₁ ≤ min r₀ (1 / (2 * C_collar))`, the
Dunajski–Lucietti boosted normalization `|Γ_DL |∇r_fn|_g² - r_fn²| ≤ C_collar |r_fn|³` with
`a₀² ≤ Γ_DL ≤ 2 a₀²` implies uniform two-sided comparability
`r_fn(x)² / (4 a₀²) ≤ gradNormSq4 g r_fn x ≤ 3 r_fn(x)² / (2 a₀²)`, and in particular strict
spacelikeness `0 < gradNormSq4 g r_fn x` on **both** one-sided collars `0 < r_fn(x) < r₁` and
`-r₁ < r_fn(x) < 0` around `H`. -/
theorem boosted_collar_spacelike_gradNormSq_bounds
    {g : Sym2Field4} {U : Set Vec4} {r_fn Γ_DL : Vec4 → ℝ}
    {a₀ r₀ C_collar r₁ : ℝ}
    (ha₀ : 0 < a₀) (hCc : 0 < C_collar)
    (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ min r₀ (1 / (2 * C_collar)))
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hboost_norm : ∀ x ∈ U,
      |Γ_DL x * gradNormSq4 g r_fn x - (r_fn x) ^ 2| ≤ C_collar * |r_fn x| ^ 3) :
    ∀ x ∈ boostedSubcollar4 U r_fn r₁,
      (r_fn x) ^ 2 / (4 * a₀ ^ 2) ≤ gradNormSq4 g r_fn x ∧
      gradNormSq4 g r_fn x ≤ 3 * (r_fn x) ^ 2 / (2 * a₀ ^ 2) ∧
      (r_fn x ≠ 0 → 0 < gradNormSq4 g r_fn x) := by
  have _ := hr₁_pos
  have hr₁_Cc : r₁ ≤ 1 / (2 * C_collar) := le_trans hr₁_le (min_le_right _ _)
  intro x hx
  have hxU : x ∈ U := hx.1
  have hrf_lt : |r_fn x| < r₁ := hx.2
  have hC_rf : C_collar * |r_fn x| ≤ 1 / 2 := by
    have h1 : C_collar * |r_fn x| ≤ C_collar * (1 / (2 * C_collar)) :=
      mul_le_mul_of_nonneg_left (le_trans hrf_lt.le hr₁_Cc) hCc.le
    have h2 : C_collar * (1 / (2 * C_collar)) = 1 / 2 := by
      field_simp [hCc.ne']
    linarith
  have hcub : C_collar * |r_fn x| ^ 3 ≤ (1 / 2) * (r_fn x) ^ 2 := by
    have hpow3 : |r_fn x| ^ 3 = |r_fn x| * (r_fn x) ^ 2 := by
      calc |r_fn x| ^ 3 = |r_fn x| * |r_fn x| ^ 2 := by ring
        _ = |r_fn x| * (r_fn x) ^ 2 := by rw [sq_abs]
    rw [hpow3]
    calc C_collar * (|r_fn x| * (r_fn x) ^ 2)
        = (C_collar * |r_fn x|) * (r_fn x) ^ 2 := by ring
      _ ≤ (1 / 2) * (r_fn x) ^ 2 :=
        mul_le_mul_of_nonneg_right hC_rf (sq_nonneg _)
  have habs := abs_le.mp (le_trans (hboost_norm x hxU) hcub)
  have hlow_Γ : (1 / 2) * (r_fn x) ^ 2 ≤ Γ_DL x * gradNormSq4 g r_fn x := by linarith [habs.1]
  have hupp_Γ : Γ_DL x * gradNormSq4 g r_fn x ≤ (3 / 2) * (r_fn x) ^ 2 := by linarith [habs.2]
  have hΓ := hΓ_bds x hxU
  have ha2_pos : 0 < a₀ ^ 2 := pow_pos ha₀ 2
  have hΓ_pos : 0 < Γ_DL x := lt_of_lt_of_le ha2_pos hΓ.1
  have hgn_nn : 0 ≤ gradNormSq4 g r_fn x := by
    have hprod_nn : 0 ≤ Γ_DL x * gradNormSq4 g r_fn x :=
      le_trans (by positivity) hlow_Γ
    exact nonneg_of_mul_nonneg_right hprod_nn hΓ_pos
  have hlow : (r_fn x) ^ 2 / (4 * a₀ ^ 2) ≤ gradNormSq4 g r_fn x := by
    have h1 : (1 / 2) * (r_fn x) ^ 2 ≤ (2 * a₀ ^ 2) * gradNormSq4 g r_fn x :=
      le_trans hlow_Γ (mul_le_mul_of_nonneg_right hΓ.2 hgn_nn)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hupp : gradNormSq4 g r_fn x ≤ 3 * (r_fn x) ^ 2 / (2 * a₀ ^ 2) := by
    have h1 : a₀ ^ 2 * gradNormSq4 g r_fn x ≤ (3 / 2) * (r_fn x) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right hΓ.1 hgn_nn) hupp_Γ
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine ⟨hlow, hupp, ?_⟩
  intro hne
  have hsq_pos : 0 < (r_fn x) ^ 2 := sq_pos_of_ne_zero hne
  exact lt_of_lt_of_le (by positivity) hlow

/-! ### 7. Exact 4D Tensorial Yano–Palatini Curvature-Deformation Identities and `S¹`-Orbit Lie Cancellation (`0 sorry`) -/

/-- Covariant derivative `(∇_α P)_{μν}(x)` of a `(0, 2)` tensor field `P` with respect to `g`. -/
def covDerivSym2_4 (g : Sym2Field4) (P : Sym2Field4) (x : Vec4) (α μ ν : Fin 4) : ℝ :=
  pderiv4 α (fun z => P z μ ν) x -
  (∑ lam : Fin 4, christoffel4 g x lam α μ * P x lam ν) -
  (∑ lam : Fin 4, christoffel4 g x lam α ν * P x μ lam)

/-- `(1, 2)` tensor Lie derivative `(ℒ_Z Γ)^σ_{μν}(x)` of the Levi-Civita connection `christoffel4 g`
along a vector field `Z` (Yano 1957, Ch. III, eq. (4.4)). -/
def lieDerivChristoffel4 (Z : VecField4) (g : Sym2Field4) (x : Vec4) (σ μ ν : Fin 4) : ℝ :=
  (∑ α : Fin 4, Z x α * pderiv4 α (fun z => christoffel4 g z σ μ ν) x) -
  (∑ α : Fin 4, christoffel4 g x α μ ν * pderiv4 α (fun z => Z z σ) x) +
  (∑ α : Fin 4, christoffel4 g x σ α ν * pderiv4 μ (fun z => Z z α) x) +
  (∑ α : Fin 4, christoffel4 g x σ μ α * pderiv4 ν (fun z => Z z α) x) +
  pderiv4 μ (pderiv4 ν (fun z => Z z σ)) x

/-- Covariant derivative `(∇_α B)^σ_{νρ}(x)` of a `(1, 2)` tensor field `B` with respect to `g`. -/
def covDeriv12_4 (g : Sym2Field4) (B : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (α σ ν ρ : Fin 4) : ℝ :=
  pderiv4 α (fun z => B z σ ν ρ) x +
  (∑ lam : Fin 4, christoffel4 g x σ α lam * B x lam ν ρ) -
  (∑ lam : Fin 4, christoffel4 g x lam α ν * B x σ lam ρ) -
  (∑ lam : Fin 4, christoffel4 g x lam α ρ * B x σ ν lam)

/-- `(1, 3)` tensor Lie derivative `(ℒ_Z Riem)^σ_{ρμν}(x)` of the Riemann curvature tensor
`riemann4 g` along a vector field `Z`. -/
def lieDerivRiemann4 (Z : VecField4) (g : Sym2Field4) (x : Vec4) (σ ρ μ ν : Fin 4) : ℝ :=
  (∑ α : Fin 4, Z x α * pderiv4 α (fun z => riemann4 g z σ ρ μ ν) x) -
  (∑ α : Fin 4, riemann4 g x α ρ μ ν * pderiv4 α (fun z => Z z σ) x) +
  (∑ α : Fin 4, riemann4 g x σ α μ ν * pderiv4 ρ (fun z => Z z α) x) +
  (∑ α : Fin 4, riemann4 g x σ ρ α ν * pderiv4 μ (fun z => Z z α) x) +
  (∑ α : Fin 4, riemann4 g x σ ρ μ α * pderiv4 ν (fun z => Z z α) x)

private lemma pderiv4_add_loc {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) (α : Fin 4) :
    pderiv4 α (fun z => f₁ z + f₂ z) x = pderiv4 α f₁ x + pderiv4 α f₂ x := by
  unfold pderiv4
  have ha : HasFDerivAt (fun z => f₁ z + f₂ z) (fderiv ℝ f₁ x + fderiv ℝ f₂ x) x :=
    hf₁.hasFDerivAt.add hf₂.hasFDerivAt
  rw [ha.fderiv]
  simp

private lemma pderiv4_congr_nhds {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (h : f₁ =ᶠ[nhds x] f₂) (α : Fin 4) :
    pderiv4 α f₁ x = pderiv4 α f₂ x := by
  unfold pderiv4
  rw [h.fderiv_eq]

lemma pderiv4_comm_of_contDiffOn {U : Set Vec4} (hOpen : IsOpen U) {f : Vec4 → ℝ}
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

lemma contDiffOn_matrix4_det {U : Set Vec4} {M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => M x μ ν) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (M x).det) U := by
  have hfn : (fun x => (M x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (M x (σ 0) 0 * M x (σ 1) 1 * M x (σ 2) 2 * M x (σ 3) 3) := by
    ext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, Fin.prod_univ_four]
  rw [hfn]
  exact ContDiffOn.sum fun σ _ =>
    contDiffOn_const.mul
      ((((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3))

lemma contDiffOn_matrix4_inv {U : Set Vec4} {M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => M x μ ν) U)
    (hdet : ∀ x ∈ U, (M x).det ≠ 0) (σ ρ : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (M x)⁻¹ σ ρ) U := by
  have hadj : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (M x).adjugate σ ρ) U := by
    have hfn : (fun x => (M x).adjugate σ ρ) =
        fun x => ((M x).updateRow ρ (Pi.single σ 1)).det := by
      ext x; rw [Matrix.adjugate_apply]
    rw [hfn]
    refine contDiffOn_matrix4_det fun μ ν => ?_
    by_cases hμ : μ = ρ
    · subst hμ
      have hu : (fun x => (M x).updateRow μ (Pi.single σ 1) μ ν) =
          fun _ => (Pi.single σ (1 : ℝ) : Fin 4 → ℝ) ν := by
        ext x; simp
      rw [hu]; exact contDiffOn_const
    · have hu : (fun x => (M x).updateRow ρ (Pi.single σ 1) μ ν) = fun x => M x μ ν := by
        ext x; simp [hμ]
      rw [hu]; exact hM μ ν
  refine (hadj.div (contDiffOn_matrix4_det hM) hdet).congr ?_
  intro x _
  change (M x)⁻¹ σ ρ = (M x).adjugate σ ρ / (M x).det
  rw [Matrix.inv_def]
  simp [Ring.inverse_eq_inv', div_eq_inv_mul]

lemma contDiffOn_christoffel4 {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hdet : ∀ x ∈ U, (g x).det ≠ 0) (σ μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => christoffel4 g x σ μ ν) U := by
  unfold christoffel4
  refine contDiffOn_const.mul (ContDiffOn.sum fun ρ _ => ?_)
  refine (contDiffOn_matrix4_inv hg hdet σ ρ).mul ?_
  exact ((contDiffOn_pderiv4_of_isOpen hOpen (hg ν ρ) μ).add
    (contDiffOn_pderiv4_of_isOpen hOpen (hg μ ρ) ν)).sub
    (contDiffOn_pderiv4_of_isOpen hOpen (hg μ ν) ρ)

lemma pderiv4_metric_symm {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    (hSymm : ∀ z ∈ U, (g z).IsSymm) {x : Vec4} (hx : x ∈ U) (α μ ν : Fin 4) :
    pderiv4 α (fun z => g z μ ν) x = pderiv4 α (fun z => g z ν μ) x := by
  refine pderiv4_congr_nhds ?_ α
  filter_upwards [hOpen.mem_nhds hx] with z hz
  simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm z hz) ν) μ

lemma christoffel4_symm {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    (hSymm : ∀ z ∈ U, (g z).IsSymm) {x : Vec4} (hx : x ∈ U) (σ μ ν : Fin 4) :
    christoffel4 g x σ μ ν = christoffel4 g x σ ν μ := by
  unfold christoffel4
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [pderiv4_metric_symm hOpen hSymm hx ρ μ ν]
  ring

lemma lieDerivMetric4_symm {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z : VecField4}
    (hSymm : ∀ z ∈ U, (g z).IsSymm) {x : Vec4} (hx : x ∈ U) (μ ν : Fin 4) :
    lieDerivMetric4 Z g x μ ν = lieDerivMetric4 Z g x ν μ := by
  have hgs : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm x hx) b) a
  unfold lieDerivMetric4
  have h1 : (∑ σ : Fin 4, Z x σ * pderiv4 σ (fun z => g z μ ν) x) =
      ∑ σ : Fin 4, Z x σ * pderiv4 σ (fun z => g z ν μ) x := by
    refine Finset.sum_congr rfl fun σ _ => by rw [pderiv4_metric_symm hOpen hSymm hx σ μ ν]
  have h2 : (∑ σ : Fin 4, g x σ ν * pderiv4 μ (fun z => Z z σ) x) =
      ∑ σ : Fin 4, g x ν σ * pderiv4 μ (fun z => Z z σ) x := by
    refine Finset.sum_congr rfl fun σ _ => by rw [hgs σ ν]
  have h3 : (∑ σ : Fin 4, g x μ σ * pderiv4 ν (fun z => Z z σ) x) =
      ∑ σ : Fin 4, g x σ μ * pderiv4 ν (fun z => Z z σ) x := by
    refine Finset.sum_congr rfl fun σ _ => by rw [hgs μ σ]
  linarith

lemma sum_metric_mul_christoffel4 {U : Set Vec4} {g : Sym2Field4}
    (hdet : ∀ z ∈ U, (g z).det ≠ 0) {x : Vec4} (hx : x ∈ U) (τ μ ν : Fin 4) :
    ∑ σ : Fin 4, g x τ σ * christoffel4 g x σ μ ν =
      (1 / 2 : ℝ) * (pderiv4 μ (fun z => g z ν τ) x +
        pderiv4 ν (fun z => g z μ τ) x - pderiv4 τ (fun z => g z μ ν) x) := by
  unfold christoffel4
  have hinv : g x * (g x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
  calc ∑ σ : Fin 4, g x τ σ * ((1 / 2 : ℝ) * ∑ ρ : Fin 4, (g x)⁻¹ σ ρ *
          (pderiv4 μ (fun z => g z ν ρ) x + pderiv4 ν (fun z => g z μ ρ) x -
            pderiv4 ρ (fun z => g z μ ν) x))
      = (1 / 2 : ℝ) * ∑ ρ : Fin 4, (∑ σ : Fin 4, g x τ σ * (g x)⁻¹ σ ρ) *
          (pderiv4 μ (fun z => g z ν ρ) x + pderiv4 ν (fun z => g z μ ρ) x -
            pderiv4 ρ (fun z => g z μ ν) x) := by
          simp only [Fin.sum_univ_four]; ring
    _ = (1 / 2 : ℝ) * ∑ ρ : Fin 4, (g x * (g x)⁻¹) τ ρ *
          (pderiv4 μ (fun z => g z ν ρ) x + pderiv4 ν (fun z => g z μ ρ) x -
            pderiv4 ρ (fun z => g z μ ν) x) := rfl
    _ = (1 / 2 : ℝ) * (pderiv4 μ (fun z => g z ν τ) x +
          pderiv4 ν (fun z => g z μ τ) x - pderiv4 τ (fun z => g z μ ν) x) := by
          rw [hinv]; simp [Matrix.one_apply]

/-- **Exact 4D Yano–Palatini Christoffel Lie-Derivative Identity (`0 sorry`)**
(Yano 1957, Ch. III, eq. (4.6); Ionescu–Klainerman `arXiv:1108.3575`, §2):
For any smooth symmetric nonsingular 4D metric `g` and smooth vector field `Z` on an open set `U`,
`(ℒ_Z Γ)^σ_{μν} = (1/2) g^{στ} (∇_μ (ℒ_Z g)_{ντ} + ∇_ν (ℒ_Z g)_{μτ} - ∇_τ (ℒ_Z g)_{μν})`. -/
theorem lieDerivChristoffel4_eq_palatini
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z : VecField4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (σ μ ν : Fin 4) :
    lieDerivChristoffel4 Z g x σ μ ν =
      (1 / 2 : ℝ) * ∑ τ : Fin 4, (g x)⁻¹ σ τ *
        (covDerivSym2_4 g (lieDerivMetric4 Z g) x μ ν τ +
         covDerivSym2_4 g (lieDerivMetric4 Z g) x ν μ τ -
         covDerivSym2_4 g (lieDerivMetric4 Z g) x τ μ ν) := by
  have hZ_coord : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z z α) U := fun α =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) α)).clm_apply hZ
  have hgs : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm x hx) b) a
  have hgd : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => g z a b) x := fun a b =>
    ((hg a b).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hpgd : ∀ c a b : Fin 4, DifferentiableAt ℝ (pderiv4 c (fun z => g z a b)) x := fun c a b =>
    ((contDiffOn_pderiv4_of_isOpen hOpen (hg a b) c).contDiffAt (hOpen.mem_nhds hx)).differentiableAt
      (by simp)
  have hZd : ∀ a : Fin 4, DifferentiableAt ℝ (fun z => Z z a) x := fun a =>
    ((hZ_coord a).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hpZd : ∀ c a : Fin 4, DifferentiableAt ℝ (pderiv4 c (fun z => Z z a)) x := fun c a =>
    ((contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord a) c).contDiffAt (hOpen.mem_nhds hx)).differentiableAt
      (by simp)
  have hΓd : ∀ s a b : Fin 4, DifferentiableAt ℝ (fun z => christoffel4 g z s a b) x := fun s a b =>
    ((contDiffOn_christoffel4 hOpen hg hdet s a b).contDiffAt (hOpen.mem_nhds hx)).differentiableAt
      (by simp)
  have hlow : ∀ τ : Fin 4,
      ∑ ρ : Fin 4, g x τ ρ * lieDerivChristoffel4 Z g x ρ μ ν =
        (1 / 2 : ℝ) *
          (covDerivSym2_4 g (lieDerivMetric4 Z g) x μ ν τ +
           covDerivSym2_4 g (lieDerivMetric4 Z g) x ν μ τ -
           covDerivSym2_4 g (lieDerivMetric4 Z g) x τ μ ν) := by
    intro τ
    have hd_low : ∀ α : Fin 4,
        ∑ ρ : Fin 4, g x τ ρ * pderiv4 α (fun z => christoffel4 g z ρ μ ν) x =
          (1 / 2 : ℝ) * (pderiv4 α (pderiv4 μ (fun z => g z ν τ)) x +
            pderiv4 α (pderiv4 ν (fun z => g z μ τ)) x -
            pderiv4 α (pderiv4 τ (fun z => g z μ ν)) x) -
          ∑ ρ : Fin 4, pderiv4 α (fun z => g z τ ρ) x * christoffel4 g x ρ μ ν := by
      intro α
      have hev : (fun z => ∑ ρ : Fin 4, g z τ ρ * christoffel4 g z ρ μ ν) =ᶠ[nhds x]
          fun z => (1 / 2 : ℝ) * (pderiv4 μ (fun w => g w ν τ) z +
            pderiv4 ν (fun w => g w μ τ) z - pderiv4 τ (fun w => g w μ ν) z) := by
        filter_upwards [hOpen.mem_nhds hx] with z hz
        exact sum_metric_mul_christoffel4 hdet hz τ μ ν
      have h1 := pderiv4_congr_nhds hev α
      rw [pderiv4_sum univ (f := fun ρ z => g z τ ρ * christoffel4 g z ρ μ ν)
        (fun ρ _ => (hgd τ ρ).fun_mul (hΓd ρ μ ν)) α] at h1
      have h1L : (∑ ρ : Fin 4, pderiv4 α (fun z => g z τ ρ * christoffel4 g z ρ μ ν) x) =
          (∑ ρ : Fin 4, pderiv4 α (fun z => g z τ ρ) x * christoffel4 g x ρ μ ν) +
          (∑ ρ : Fin 4, g x τ ρ * pderiv4 α (fun z => christoffel4 g z ρ μ ν) x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ρ _ => pderiv4_mul (hgd τ ρ) (hΓd ρ μ ν) α
      have h1R : pderiv4 α (fun z => (1 / 2 : ℝ) * (pderiv4 μ (fun w => g w ν τ) z +
            pderiv4 ν (fun w => g w μ τ) z - pderiv4 τ (fun w => g w μ ν) z)) x =
          (1 / 2 : ℝ) * (pderiv4 α (pderiv4 μ (fun z => g z ν τ)) x +
            pderiv4 α (pderiv4 ν (fun z => g z μ τ)) x -
            pderiv4 α (pderiv4 τ (fun z => g z μ ν)) x) := by
        rw [pderiv4_const_mul (1 / 2 : ℝ) (((hpgd μ ν τ).fun_add (hpgd ν μ τ)).fun_sub (hpgd τ μ ν)) α,
            pderiv4_sub ((hpgd μ ν τ).fun_add (hpgd ν μ τ)) (hpgd τ μ ν) α,
            pderiv4_add_loc (hpgd μ ν τ) (hpgd ν μ τ) α]
      linarith
    have hd_pi : ∀ c a b : Fin 4,
        pderiv4 c (fun z => lieDerivMetric4 Z g z a b) x =
          (∑ α : Fin 4, (pderiv4 c (fun z => Z z α) x * pderiv4 α (fun z => g z a b) x +
            Z x α * pderiv4 c (pderiv4 α (fun z => g z a b)) x)) +
          (∑ α : Fin 4, (pderiv4 c (fun z => g z α b) x * pderiv4 a (fun z => Z z α) x +
            g x α b * pderiv4 c (pderiv4 a (fun z => Z z α)) x)) +
          (∑ α : Fin 4, (pderiv4 c (fun z => g z a α) x * pderiv4 b (fun z => Z z α) x +
            g x a α * pderiv4 c (pderiv4 b (fun z => Z z α)) x)) := by
      intro c a b
      unfold lieDerivMetric4
      have hs1 : DifferentiableAt ℝ (fun z => ∑ σ : Fin 4, Z z σ * pderiv4 σ (fun w => g w a b) z) x :=
        DifferentiableAt.fun_sum fun σ _ => (hZd σ).fun_mul (hpgd σ a b)
      have hs2 : DifferentiableAt ℝ (fun z => ∑ σ : Fin 4, g z σ b * pderiv4 a (fun w => Z w σ) z) x :=
        DifferentiableAt.fun_sum fun σ _ => (hgd σ b).fun_mul (hpZd a σ)
      have hs3 : DifferentiableAt ℝ (fun z => ∑ σ : Fin 4, g z a σ * pderiv4 b (fun w => Z w σ) z) x :=
        DifferentiableAt.fun_sum fun σ _ => (hgd a σ).fun_mul (hpZd b σ)
      rw [pderiv4_add_loc (hs1.fun_add hs2) hs3 c, pderiv4_add_loc hs1 hs2 c,
          pderiv4_sum univ (f := fun σ z => Z z σ * pderiv4 σ (fun w => g w a b) z)
            (fun σ _ => (hZd σ).fun_mul (hpgd σ a b)) c,
          pderiv4_sum univ (f := fun σ z => g z σ b * pderiv4 a (fun w => Z w σ) z)
            (fun σ _ => (hgd σ b).fun_mul (hpZd a σ)) c,
          pderiv4_sum univ (f := fun σ z => g z a σ * pderiv4 b (fun w => Z w σ) z)
            (fun σ _ => (hgd a σ).fun_mul (hpZd b σ)) c]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun σ _ => pderiv4_mul (hZd σ) (hpgd σ a b) c
        · refine Finset.sum_congr rfl fun σ _ => pderiv4_mul (hgd σ b) (hpZd a σ) c
      · refine Finset.sum_congr rfl fun σ _ => pderiv4_mul (hgd a σ) (hpZd b σ) c
    have hΓpi_cancel :
        (∑ lam : Fin 4, christoffel4 g x lam μ ν * lieDerivMetric4 Z g x lam τ) +
        (∑ lam : Fin 4, christoffel4 g x lam μ τ * lieDerivMetric4 Z g x ν lam) +
        (∑ lam : Fin 4, christoffel4 g x lam ν μ * lieDerivMetric4 Z g x lam τ) +
        (∑ lam : Fin 4, christoffel4 g x lam ν τ * lieDerivMetric4 Z g x μ lam) -
        (∑ lam : Fin 4, christoffel4 g x lam τ μ * lieDerivMetric4 Z g x lam ν) -
        (∑ lam : Fin 4, christoffel4 g x lam τ ν * lieDerivMetric4 Z g x μ lam) =
        2 * ∑ ρ : Fin 4, christoffel4 g x ρ μ ν * lieDerivMetric4 Z g x τ ρ := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [christoffel4_symm hOpen hSymm hx lam ν μ,
          christoffel4_symm hOpen hSymm hx lam τ μ,
          christoffel4_symm hOpen hSymm hx lam τ ν,
          lieDerivMetric4_symm hOpen hSymm hx lam τ,
          lieDerivMetric4_symm hOpen hSymm hx ν lam]
      ring
    have hLHS :
        ∑ ρ : Fin 4, g x τ ρ * lieDerivChristoffel4 Z g x ρ μ ν =
          (∑ α : Fin 4, Z x α * ((1 / 2 : ℝ) * (pderiv4 α (pderiv4 μ (fun z => g z ν τ)) x +
            pderiv4 α (pderiv4 ν (fun z => g z μ τ)) x -
            pderiv4 α (pderiv4 τ (fun z => g z μ ν)) x))) -
          (∑ α : Fin 4, ∑ ρ : Fin 4, Z x α * pderiv4 α (fun z => g z τ ρ) x * christoffel4 g x ρ μ ν) -
          (∑ ρ : Fin 4, ∑ α : Fin 4, g x τ ρ * christoffel4 g x α μ ν * pderiv4 α (fun z => Z z ρ) x) +
          (∑ α : Fin 4, ((1 / 2 : ℝ) * (pderiv4 α (fun z => g z ν τ) x +
            pderiv4 ν (fun z => g z α τ) x - pderiv4 τ (fun z => g z α ν) x)) *
            pderiv4 μ (fun z => Z z α) x) +
          (∑ α : Fin 4, ((1 / 2 : ℝ) * (pderiv4 μ (fun z => g z α τ) x +
            pderiv4 α (fun z => g z μ τ) x - pderiv4 τ (fun z => g z μ α) x)) *
            pderiv4 ν (fun z => Z z α) x) +
          (∑ α : Fin 4, g x τ α * pderiv4 μ (pderiv4 ν (fun z => Z z α)) x) := by
      unfold lieDerivChristoffel4
      have hdist : ∑ ρ : Fin 4, g x τ ρ *
            ((∑ α : Fin 4, Z x α * pderiv4 α (fun z => christoffel4 g z ρ μ ν) x) -
             (∑ α : Fin 4, christoffel4 g x α μ ν * pderiv4 α (fun z => Z z ρ) x) +
             (∑ α : Fin 4, christoffel4 g x ρ α ν * pderiv4 μ (fun z => Z z α) x) +
             (∑ α : Fin 4, christoffel4 g x ρ μ α * pderiv4 ν (fun z => Z z α) x) +
             pderiv4 μ (pderiv4 ν (fun z => Z z ρ)) x) =
          (∑ α : Fin 4, Z x α * (∑ ρ : Fin 4, g x τ ρ * pderiv4 α (fun z => christoffel4 g z ρ μ ν) x)) -
          (∑ ρ : Fin 4, ∑ α : Fin 4, g x τ ρ * christoffel4 g x α μ ν * pderiv4 α (fun z => Z z ρ) x) +
          (∑ α : Fin 4, (∑ ρ : Fin 4, g x τ ρ * christoffel4 g x ρ α ν) * pderiv4 μ (fun z => Z z α) x) +
          (∑ α : Fin 4, (∑ ρ : Fin 4, g x τ ρ * christoffel4 g x ρ μ α) * pderiv4 ν (fun z => Z z α) x) +
          (∑ α : Fin 4, g x τ α * pderiv4 μ (pderiv4 ν (fun z => Z z α)) x) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hdist]
      simp_rw [hd_low, sum_metric_mul_christoffel4 hdet hx]
      simp only [Fin.sum_univ_four]; ring
    have hRHS :
        (1 / 2 : ℝ) *
          (covDerivSym2_4 g (lieDerivMetric4 Z g) x μ ν τ +
           covDerivSym2_4 g (lieDerivMetric4 Z g) x ν μ τ -
           covDerivSym2_4 g (lieDerivMetric4 Z g) x τ μ ν) =
        (1 / 2 : ℝ) * (pderiv4 μ (fun z => lieDerivMetric4 Z g z ν τ) x +
          pderiv4 ν (fun z => lieDerivMetric4 Z g z μ τ) x -
          pderiv4 τ (fun z => lieDerivMetric4 Z g z μ ν) x) -
        ∑ ρ : Fin 4, christoffel4 g x ρ μ ν * lieDerivMetric4 Z g x τ ρ := by
      unfold covDerivSym2_4
      linarith [hΓpi_cancel]
    have hΓpi_expand :
        ∑ ρ : Fin 4, christoffel4 g x ρ μ ν * lieDerivMetric4 Z g x τ ρ =
          (∑ α : Fin 4, ∑ ρ : Fin 4, Z x α * pderiv4 α (fun z => g z τ ρ) x * christoffel4 g x ρ μ ν) +
          (∑ α : Fin 4, ((1 / 2 : ℝ) * (pderiv4 μ (fun z => g z ν α) x +
            pderiv4 ν (fun z => g z μ α) x - pderiv4 α (fun z => g z μ ν) x)) *
            pderiv4 τ (fun z => Z z α) x) +
          (∑ ρ : Fin 4, ∑ α : Fin 4, g x τ ρ * christoffel4 g x α μ ν * pderiv4 α (fun z => Z z ρ) x) := by
      unfold lieDerivMetric4
      have h1 : ∑ ρ : Fin 4, christoffel4 g x ρ μ ν *
            ((∑ α : Fin 4, Z x α * pderiv4 α (fun z => g z τ ρ) x) +
             (∑ α : Fin 4, g x α ρ * pderiv4 τ (fun z => Z z α) x) +
             (∑ α : Fin 4, g x τ α * pderiv4 ρ (fun z => Z z α) x)) =
          (∑ α : Fin 4, ∑ ρ : Fin 4, Z x α * pderiv4 α (fun z => g z τ ρ) x * christoffel4 g x ρ μ ν) +
          (∑ α : Fin 4, (∑ ρ : Fin 4, g x α ρ * christoffel4 g x ρ μ ν) * pderiv4 τ (fun z => Z z α) x) +
          (∑ ρ : Fin 4, ∑ α : Fin 4, g x τ ρ * christoffel4 g x α μ ν * pderiv4 α (fun z => Z z ρ) x) := by
        simp only [Fin.sum_univ_four]; ring
      rw [h1]
      simp_rw [sum_metric_mul_christoffel4 hdet hx]
    rw [hLHS, hRHS, hΓpi_expand, hd_pi μ ν τ, hd_pi ν μ τ, hd_pi τ μ ν]
    have hdiff_zero :
        ((∑ α : Fin 4, Z x α * ((1 / 2 : ℝ) * (pderiv4 α (pderiv4 μ (fun z => g z ν τ)) x +
            pderiv4 α (pderiv4 ν (fun z => g z μ τ)) x -
            pderiv4 α (pderiv4 τ (fun z => g z μ ν)) x))) +
         (∑ α : Fin 4, ((1 / 2 : ℝ) * (pderiv4 α (fun z => g z ν τ) x +
            pderiv4 ν (fun z => g z α τ) x - pderiv4 τ (fun z => g z α ν) x)) *
            pderiv4 μ (fun z => Z z α) x) +
         (∑ α : Fin 4, ((1 / 2 : ℝ) * (pderiv4 μ (fun z => g z α τ) x +
            pderiv4 α (fun z => g z μ τ) x - pderiv4 τ (fun z => g z μ α) x)) *
            pderiv4 ν (fun z => Z z α) x) +
         (∑ α : Fin 4, g x τ α * pderiv4 μ (pderiv4 ν (fun z => Z z α)) x) +
         (∑ α : Fin 4, ((1 / 2 : ℝ) * (pderiv4 μ (fun z => g z ν α) x +
            pderiv4 ν (fun z => g z μ α) x - pderiv4 α (fun z => g z μ ν) x)) *
            pderiv4 τ (fun z => Z z α) x)) -
        ((1 / 2 : ℝ) * (
          ((∑ α : Fin 4, (pderiv4 μ (fun z => Z z α) x * pderiv4 α (fun z => g z ν τ) x +
            Z x α * pderiv4 μ (pderiv4 α (fun z => g z ν τ)) x)) +
           (∑ α : Fin 4, (pderiv4 μ (fun z => g z α τ) x * pderiv4 ν (fun z => Z z α) x +
            g x α τ * pderiv4 μ (pderiv4 ν (fun z => Z z α)) x)) +
           (∑ α : Fin 4, (pderiv4 μ (fun z => g z ν α) x * pderiv4 τ (fun z => Z z α) x +
            g x ν α * pderiv4 μ (pderiv4 τ (fun z => Z z α)) x))) +
          ((∑ α : Fin 4, (pderiv4 ν (fun z => Z z α) x * pderiv4 α (fun z => g z μ τ) x +
            Z x α * pderiv4 ν (pderiv4 α (fun z => g z μ τ)) x)) +
           (∑ α : Fin 4, (pderiv4 ν (fun z => g z α τ) x * pderiv4 μ (fun z => Z z α) x +
            g x α τ * pderiv4 ν (pderiv4 μ (fun z => Z z α)) x)) +
           (∑ α : Fin 4, (pderiv4 ν (fun z => g z μ α) x * pderiv4 τ (fun z => Z z α) x +
            g x μ α * pderiv4 ν (pderiv4 τ (fun z => Z z α)) x))) -
          ((∑ α : Fin 4, (pderiv4 τ (fun z => Z z α) x * pderiv4 α (fun z => g z μ ν) x +
            Z x α * pderiv4 τ (pderiv4 α (fun z => g z μ ν)) x)) +
           (∑ α : Fin 4, (pderiv4 τ (fun z => g z α ν) x * pderiv4 μ (fun z => Z z α) x +
            g x α ν * pderiv4 τ (pderiv4 μ (fun z => Z z α)) x)) +
           (∑ α : Fin 4, (pderiv4 τ (fun z => g z μ α) x * pderiv4 ν (fun z => Z z α) x +
            g x μ α * pderiv4 τ (pderiv4 ν (fun z => Z z α)) x))))) = 0 := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      convert Finset.sum_const_zero with α _
      rw [pderiv4_comm_of_contDiffOn hOpen (hg ν τ) hx μ α,
          pderiv4_comm_of_contDiffOn hOpen (hg μ τ) hx ν α,
          pderiv4_comm_of_contDiffOn hOpen (hg μ ν) hx τ α,
          pderiv4_comm_of_contDiffOn hOpen (hZ_coord α) hx ν μ,
          pderiv4_comm_of_contDiffOn hOpen (hZ_coord α) hx τ μ,
          pderiv4_comm_of_contDiffOn hOpen (hZ_coord α) hx τ ν,
          hgs α τ, hgs α ν, hgs μ α,
          pderiv4_metric_symm hOpen hSymm hx τ α ν,
          pderiv4_metric_symm hOpen hSymm hx τ μ α,
          pderiv4_metric_symm hOpen hSymm hx μ ν α,
          pderiv4_metric_symm hOpen hSymm hx ν μ α]
      ring
    linarith [hdiff_zero]
  have hinv_left : (g x)⁻¹ * g x = 1 :=
    Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
  calc lieDerivChristoffel4 Z g x σ μ ν
      = ∑ ρ : Fin 4, ((g x)⁻¹ * g x) σ ρ * lieDerivChristoffel4 Z g x ρ μ ν := by
          rw [hinv_left]; simp [Matrix.one_apply]
    _ = ∑ τ : Fin 4, (g x)⁻¹ σ τ * (∑ ρ : Fin 4, g x τ ρ * lieDerivChristoffel4 Z g x ρ μ ν) := by
          simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
    _ = (1 / 2 : ℝ) * ∑ τ : Fin 4, (g x)⁻¹ σ τ *
          (covDerivSym2_4 g (lieDerivMetric4 Z g) x μ ν τ +
           covDerivSym2_4 g (lieDerivMetric4 Z g) x ν μ τ -
           covDerivSym2_4 g (lieDerivMetric4 Z g) x τ μ ν) := by
          simp_rw [hlow]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => by ring

/-- **Exact 4D Yano Curvature Lie-Derivative Identity (`0 sorry`)**
(Yano 1957, Ch. III, eq. (4.9); Ionescu–Klainerman `arXiv:1108.3575`, §2, eq. (2.9)):
For any smooth symmetric nonsingular 4D metric `g` and smooth vector field `Z` on an open set `U`,
`(ℒ_Z Riem)^σ_{ρμν} = ∇_μ (ℒ_Z Γ)^σ_{νρ} - ∇_ν (ℒ_Z Γ)^σ_{μρ}`. -/
theorem lieDerivRiemann4_eq_covDeriv_lieDerivChristoffel4
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z : VecField4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (σ ρ μ ν : Fin 4) :
    lieDerivRiemann4 Z g x σ ρ μ ν =
      covDeriv12_4 g (lieDerivChristoffel4 Z g) x μ σ ν ρ -
      covDeriv12_4 g (lieDerivChristoffel4 Z g) x ν σ μ ρ := by
  have hZ_coord : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z z α) U := fun α =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) α)).clm_apply hZ
  have hΓ_sm : ∀ s a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a b) U :=
    fun s a b => contDiffOn_christoffel4 hOpen hg hdet s a b
  have hZd : ∀ a : Fin 4, DifferentiableAt ℝ (fun z => Z z a) x := fun a =>
    ((hZ_coord a).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hpZd : ∀ c a : Fin 4, DifferentiableAt ℝ (pderiv4 c (fun z => Z z a)) x := fun c a =>
    ((contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord a) c).contDiffAt (hOpen.mem_nhds hx)).differentiableAt
      (by simp)
  have hppZd : ∀ d c a : Fin 4, DifferentiableAt ℝ (pderiv4 d (pderiv4 c (fun z => Z z a))) x :=
    fun d c a =>
      ((contDiffOn_pderiv4_of_isOpen hOpen
        (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord a) c) d).contDiffAt
          (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hΓd : ∀ s a b : Fin 4, DifferentiableAt ℝ (fun z => christoffel4 g z s a b) x := fun s a b =>
    ((hΓ_sm s a b).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hpΓd : ∀ c s a b : Fin 4, DifferentiableAt ℝ (pderiv4 c (fun z => christoffel4 g z s a b)) x :=
    fun c s a b =>
      ((contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm s a b) c).contDiffAt
        (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hd_riem : ∀ α : Fin 4,
      pderiv4 α (fun z => riemann4 g z σ ρ μ ν) x =
        pderiv4 α (pderiv4 μ (fun z => christoffel4 g z σ ν ρ)) x -
        pderiv4 α (pderiv4 ν (fun z => christoffel4 g z σ μ ρ)) x +
        ∑ lam : Fin 4,
          ((pderiv4 α (fun z => christoffel4 g z σ μ lam) x * christoffel4 g x lam ν ρ +
            christoffel4 g x σ μ lam * pderiv4 α (fun z => christoffel4 g z lam ν ρ) x) -
           (pderiv4 α (fun z => christoffel4 g z σ ν lam) x * christoffel4 g x lam μ ρ +
            christoffel4 g x σ ν lam * pderiv4 α (fun z => christoffel4 g z lam μ ρ) x)) := by
    intro α
    unfold riemann4
    have hq : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4,
        (christoffel4 g z σ μ lam * christoffel4 g z lam ν ρ -
         christoffel4 g z σ ν lam * christoffel4 g z lam μ ρ)) x :=
      DifferentiableAt.fun_sum fun lam _ =>
        ((hΓd σ μ lam).fun_mul (hΓd lam ν ρ)).fun_sub ((hΓd σ ν lam).fun_mul (hΓd lam μ ρ))
    rw [pderiv4_add_loc ((hpΓd μ σ ν ρ).fun_sub (hpΓd ν σ μ ρ)) hq α,
        pderiv4_sub (hpΓd μ σ ν ρ) (hpΓd ν σ μ ρ) α,
        pderiv4_sum univ (f := fun lam z =>
          christoffel4 g z σ μ lam * christoffel4 g z lam ν ρ -
          christoffel4 g z σ ν lam * christoffel4 g z lam μ ρ)
          (fun lam _ => ((hΓd σ μ lam).fun_mul (hΓd lam ν ρ)).fun_sub
            ((hΓd σ ν lam).fun_mul (hΓd lam μ ρ))) α]
    congr 1
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [pderiv4_sub ((hΓd σ μ lam).fun_mul (hΓd lam ν ρ)) ((hΓd σ ν lam).fun_mul (hΓd lam μ ρ)) α,
        pderiv4_mul (hΓd σ μ lam) (hΓd lam ν ρ) α,
        pderiv4_mul (hΓd σ ν lam) (hΓd lam μ ρ) α]
  have hd_B : ∀ c a b : Fin 4,
      pderiv4 c (fun z => lieDerivChristoffel4 Z g z σ a b) x =
        (∑ α : Fin 4, (pderiv4 c (fun z => Z z α) x * pderiv4 α (fun z => christoffel4 g z σ a b) x +
          Z x α * pderiv4 c (pderiv4 α (fun z => christoffel4 g z σ a b)) x)) -
        (∑ α : Fin 4, (pderiv4 c (fun z => christoffel4 g z α a b) x * pderiv4 α (fun z => Z z σ) x +
          christoffel4 g x α a b * pderiv4 c (pderiv4 α (fun z => Z z σ)) x)) +
        (∑ α : Fin 4, (pderiv4 c (fun z => christoffel4 g z σ α b) x * pderiv4 a (fun z => Z z α) x +
          christoffel4 g x σ α b * pderiv4 c (pderiv4 a (fun z => Z z α)) x)) +
        (∑ α : Fin 4, (pderiv4 c (fun z => christoffel4 g z σ a α) x * pderiv4 b (fun z => Z z α) x +
          christoffel4 g x σ a α * pderiv4 c (pderiv4 b (fun z => Z z α)) x)) +
        pderiv4 c (pderiv4 a (pderiv4 b (fun z => Z z σ))) x := by
    intro c a b
    unfold lieDerivChristoffel4
    have ht1 : DifferentiableAt ℝ (fun z => ∑ α : Fin 4, Z z α * pderiv4 α (fun w => christoffel4 g w σ a b) z) x :=
      DifferentiableAt.fun_sum fun α _ => (hZd α).fun_mul (hpΓd α σ a b)
    have ht2 : DifferentiableAt ℝ (fun z => ∑ α : Fin 4, christoffel4 g z α a b * pderiv4 α (fun w => Z w σ) z) x :=
      DifferentiableAt.fun_sum fun α _ => (hΓd α a b).fun_mul (hpZd α σ)
    have ht3 : DifferentiableAt ℝ (fun z => ∑ α : Fin 4, christoffel4 g z σ α b * pderiv4 a (fun w => Z w α) z) x :=
      DifferentiableAt.fun_sum fun α _ => (hΓd σ α b).fun_mul (hpZd a α)
    have ht4 : DifferentiableAt ℝ (fun z => ∑ α : Fin 4, christoffel4 g z σ a α * pderiv4 b (fun w => Z w α) z) x :=
      DifferentiableAt.fun_sum fun α _ => (hΓd σ a α).fun_mul (hpZd b α)
    rw [pderiv4_add_loc (((ht1.fun_sub ht2).fun_add ht3).fun_add ht4) (hppZd a b σ) c,
        pderiv4_add_loc ((ht1.fun_sub ht2).fun_add ht3) ht4 c,
        pderiv4_add_loc (ht1.fun_sub ht2) ht3 c,
        pderiv4_sub ht1 ht2 c,
        pderiv4_sum univ (f := fun α z => Z z α * pderiv4 α (fun w => christoffel4 g w σ a b) z)
          (fun α _ => (hZd α).fun_mul (hpΓd α σ a b)) c,
        pderiv4_sum univ (f := fun α z => christoffel4 g z α a b * pderiv4 α (fun w => Z w σ) z)
          (fun α _ => (hΓd α a b).fun_mul (hpZd α σ)) c,
        pderiv4_sum univ (f := fun α z => christoffel4 g z σ α b * pderiv4 a (fun w => Z w α) z)
          (fun α _ => (hΓd σ α b).fun_mul (hpZd a α)) c,
        pderiv4_sum univ (f := fun α z => christoffel4 g z σ a α * pderiv4 b (fun w => Z w α) z)
          (fun α _ => (hΓd σ a α).fun_mul (hpZd b α)) c]
    congr 1
    congr 1
    · congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun α _ => pderiv4_mul (hZd α) (hpΓd α σ a b) c
        · refine Finset.sum_congr rfl fun α _ => pderiv4_mul (hΓd α a b) (hpZd α σ) c
      · refine Finset.sum_congr rfl fun α _ => pderiv4_mul (hΓd σ α b) (hpZd a α) c
    · refine Finset.sum_congr rfl fun α _ => pderiv4_mul (hΓd σ a α) (hpZd b α) c
  unfold covDeriv12_4
  have htor :
      (∑ lam : Fin 4, christoffel4 g x lam μ ν * lieDerivChristoffel4 Z g x σ lam ρ) =
      (∑ lam : Fin 4, christoffel4 g x lam ν μ * lieDerivChristoffel4 Z g x σ lam ρ) := by
    refine Finset.sum_congr rfl fun lam _ => by
      rw [christoffel4_symm hOpen hSymm hx lam μ ν]
  rw [htor, hd_B μ ν ρ, hd_B ν μ ρ]
  unfold lieDerivRiemann4
  simp_rw [hd_riem]
  unfold lieDerivChristoffel4 riemann4
  have h3rd :
      pderiv4 μ (pderiv4 ν (pderiv4 ρ (fun z => Z z σ))) x =
      pderiv4 ν (pderiv4 μ (pderiv4 ρ (fun z => Z z σ))) x :=
    pderiv4_comm_of_contDiffOn hOpen (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord σ) ρ) hx μ ν
  rw [h3rd]
  have hΓ_comm_μ : ∀ α : Fin 4,
      pderiv4 μ (pderiv4 α (fun z => christoffel4 g z σ ν ρ)) x =
      pderiv4 α (pderiv4 μ (fun z => christoffel4 g z σ ν ρ)) x :=
    fun α => pderiv4_comm_of_contDiffOn hOpen (hΓ_sm σ ν ρ) hx μ α
  have hΓ_comm_ν : ∀ α : Fin 4,
      pderiv4 ν (pderiv4 α (fun z => christoffel4 g z σ μ ρ)) x =
      pderiv4 α (pderiv4 ν (fun z => christoffel4 g z σ μ ρ)) x :=
    fun α => pderiv4_comm_of_contDiffOn hOpen (hΓ_sm σ μ ρ) hx ν α
  have hZ_comm_νμ : ∀ α : Fin 4,
      pderiv4 ν (pderiv4 μ (fun z => Z z α)) x =
      pderiv4 μ (pderiv4 ν (fun z => Z z α)) x :=
    fun α => pderiv4_comm_of_contDiffOn hOpen (hZ_coord α) hx ν μ
  simp_rw [hΓ_comm_μ, hΓ_comm_ν, hZ_comm_νμ]
  simp only [Fin.sum_univ_four]
  ring

/-- **Exact 4D Linearized Pure-Vacuum Einstein / Lichnerowicz Identity (`0 sorry`)**:
On any open subset `U ⊆ Ω` of a smooth 4D pure-vacuum spacetime (`SatisfiesEinsteinVacuum4 g Ω`,
`Ric(g) = 0`) and for any smooth vector field `Z ∈ C^∞(U)`, the `(0, 2)` Lie derivative
`lieDerivMetric4 Z (ricci4 g)` vanishes identically and the Christoffel variation tensor
`B = lieDerivChristoffel4 Z g` (given in terms of `π = lieDerivMetric4 Z g` by
`lieDerivChristoffel4_eq_palatini`) satisfies the contracted Bianchi / linearized vacuum equation
`∑ σ : Fin 4, (covDeriv12_4 g B x σ σ ν ρ - covDeriv12_4 g B x ν σ σ ρ) = 0`. -/
theorem linearized_einstein_vacuum_of_ricci_zero
    {g : Sym2Field4} {Z : VecField4} {Ω U : Set Vec4}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    (hOpen : IsOpen U) (hU_Ω : U ⊆ Ω)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U) :
    (∀ x ∈ U, ∀ ρ ν : Fin 4, lieDerivMetric4 Z (ricci4 g) x ρ ν = 0) ∧
    (∀ x ∈ U, ∀ ρ ν : Fin 4,
      ∑ σ : Fin 4,
        (covDeriv12_4 g (lieDerivChristoffel4 Z g) x σ σ ν ρ -
         covDeriv12_4 g (lieDerivChristoffel4 Z g) x ν σ σ ρ) = 0) := by
  have hg_U : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U :=
    fun μ ν => (hVac.smooth μ ν).mono hU_Ω
  have hSymm_U : ∀ z ∈ U, (g z).IsSymm :=
    fun z hz => (hVac.lorentzian z (hU_Ω hz)).isSymm
  have hdet_U : ∀ z ∈ U, (g z).det ≠ 0 :=
    fun z hz => (hVac.lorentzian z (hU_Ω hz)).det_neg.ne
  have hric_zero_pderiv : ∀ x ∈ U, ∀ α ρ ν : Fin 4,
      pderiv4 α (fun z => ricci4 g z ρ ν) x = 0 := by
    intro x hx α ρ ν
    have hev : (fun z => ricci4 g z ρ ν) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact hVac.ricci_zero z (hU_Ω hz) ρ ν
    rw [pderiv4_congr_nhds hev α]
    unfold pderiv4
    simp
  have hlie_ric0 : ∀ x ∈ U, ∀ ρ ν : Fin 4, lieDerivMetric4 Z (ricci4 g) x ρ ν = 0 := by
    intro x hx ρ ν
    unfold lieDerivMetric4
    have h1 : ∑ σ : Fin 4, Z x σ * pderiv4 σ (fun z => ricci4 g z ρ ν) x = 0 := by
      refine Finset.sum_eq_zero fun σ _ => by rw [hric_zero_pderiv x hx σ ρ ν, mul_zero]
    have h2 : ∑ σ : Fin 4, ricci4 g x σ ν * pderiv4 ρ (fun z => Z z σ) x = 0 := by
      refine Finset.sum_eq_zero fun σ _ => by rw [hVac.ricci_zero x (hU_Ω hx) σ ν, zero_mul]
    have h3 : ∑ σ : Fin 4, ricci4 g x ρ σ * pderiv4 ν (fun z => Z z σ) x = 0 := by
      refine Finset.sum_eq_zero fun σ _ => by rw [hVac.ricci_zero x (hU_Ω hx) ρ σ, zero_mul]
    linarith
  refine ⟨hlie_ric0, ?_⟩
  intro x hx ρ ν
  have hZ_coord : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z z α) U := fun α =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) α)).clm_apply hZ
  have hΓ_sm : ∀ s a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a b) U :=
    fun s a b => contDiffOn_christoffel4 hOpen hg_U hdet_U s a b
  have hR_diff : ∀ s r m n : Fin 4, DifferentiableAt ℝ (fun z => riemann4 g z s r m n) x := by
    intro s r m n
    have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z s r m n) U := by
      unfold riemann4
      refine ((contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm s n r) m).sub
        (contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm s m r) n)).add
        (ContDiffOn.sum fun lam _ =>
          ((hΓ_sm s m lam).mul (hΓ_sm lam n r)).sub ((hΓ_sm s n lam).mul (hΓ_sm lam m r)))
    exact (hsm.contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have htrace :
      ∑ σ : Fin 4, lieDerivRiemann4 Z g x σ ρ σ ν = lieDerivMetric4 Z (ricci4 g) x ρ ν := by
    unfold lieDerivRiemann4 lieDerivMetric4 ricci4
    have hsum_pderiv : ∀ α : Fin 4,
        pderiv4 α (fun z => ∑ σ : Fin 4, riemann4 g z σ ρ σ ν) x =
          ∑ σ : Fin 4, pderiv4 α (fun z => riemann4 g z σ ρ σ ν) x :=
      fun α => pderiv4_sum univ (fun σ _ => hR_diff σ ρ σ ν) α
    simp_rw [hsum_pderiv]
    simp only [Fin.sum_univ_four]
    ring
  have hconv :
      ∑ σ : Fin 4,
        (covDeriv12_4 g (lieDerivChristoffel4 Z g) x σ σ ν ρ -
         covDeriv12_4 g (lieDerivChristoffel4 Z g) x ν σ σ ρ) =
      ∑ σ : Fin 4, lieDerivRiemann4 Z g x σ ρ σ ν := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact (lieDerivRiemann4_eq_covDeriv_lieDerivChristoffel4
      hOpen hg_U hZ hSymm_U hdet_U hx σ ρ σ ν).symm
  rw [hconv, htrace, hlie_ric0 x hx ρ ν]

/-- Derivative `(d/ds) ΦZ(s, x) = Z(ΦZ(θ, x))` along every `S¹`-orbit at arbitrary `θ ∈ ℝ` (`0 sorry`). -/
theorem periodic_flow_orbit_hasDerivAt
    {U : Set Vec4} {Z : VecField4} {ΦZ : ℝ → Vec4 → Vec4}
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x))
    (hΦZ_gen : ∀ y ∈ U, ∀ α : Fin 4, HasDerivAt (fun τ => ΦZ τ y α) (Z y α) 0)
    {x : Vec4} (hx : x ∈ U) (θ : ℝ) :
    HasDerivAt (fun s => ΦZ s x) (Z (ΦZ θ x)) θ := by
  have hcoord : ∀ α : Fin 4, HasDerivAt (fun s => ΦZ s x α) (Z (ΦZ θ x) α) θ := by
    intro α
    have hd0' : HasDerivAt (fun τ => ΦZ τ (ΦZ θ x) α) (Z (ΦZ θ x) α) (θ - θ) := by
      simpa [sub_self] using hΦZ_gen (ΦZ θ x) (hΦZ_U θ hx) α
    have hid_sub : HasDerivAt (fun s : ℝ => s - θ) (1 - 0) θ :=
      (hasDerivAt_id θ).sub (hasDerivAt_const θ θ)
    have hcomp := HasDerivAt.comp (h := fun s : ℝ => s - θ) θ hd0' hid_sub
    have hfn : ((fun τ => ΦZ τ (ΦZ θ x) α) ∘ fun s => s - θ) = fun s => ΦZ s x α := by
      ext s
      dsimp only [Function.comp_apply]
      have h1 := hΦZ_add (s - θ) θ x hx
      rw [sub_add_cancel] at h1
      exact congr_arg (fun v : Vec4 => v α) h1.symm
    simpa [hfn] using hcomp
  have hsum := (((hcoord 0).smul_const (basisVec4 0)).add
    ((hcoord 1).smul_const (basisVec4 1))).add
    (((hcoord 2).smul_const (basisVec4 2)).add ((hcoord 3).smul_const (basisVec4 3)))
  convert hsum using 1
  · ext s ν
    have hv := congr_arg (fun v : Vec4 => v ν) (vec4_eq_sum_basis (ΦZ s x))
    simpa [Fin.sum_univ_four, add_assoc] using hv
  · ext ν
    have hv := congr_arg (fun v : Vec4 => v ν) (vec4_eq_sum_basis (Z (ΦZ θ x)))
    simpa [Fin.sum_univ_four, add_assoc] using hv

/-- **4D `S¹`-Orbit Directional-Derivative Cancellation (`0 sorry`)**:
For any smooth `2π`-periodic `S¹` flow `(ΦZ, Z)` on an open set `U ⊆ ℝ⁴` and any `f ∈ C^∞(U)`,
`∫_0^{2π} (Z · ∇f)(ΦZ(θ, x)) dθ = 0` at every `x ∈ U`. -/
theorem orbit_integral_directional_deriv_periodic_flow_eq_zero
    {U : Set Vec4} (hOpen : IsOpen U) {Z : VecField4} {ΦZ : ℝ → Vec4 → Vec4}
    {f : Vec4 → ℝ}
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ y ∈ U, ΦZ 0 y = y)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ y ∈ U, ΦZ (θ₁ + θ₂) y = ΦZ θ₁ (ΦZ θ₂ y))
    (hΦZ_per : ∀ y ∈ U, ΦZ (2 * Real.pi) y = y)
    (hΦZ_gen : ∀ y ∈ U, ∀ α : Fin 4, HasDerivAt (fun τ => ΦZ τ y α) (Z y α) 0)
    {x : Vec4} (hx : x ∈ U) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∑ α : Fin 4, Z (ΦZ θ x) α * pderiv4 α f (ΦZ θ x)) = 0 := by
  have horb_deriv : ∀ θ : ℝ, HasDerivAt (fun s => ΦZ s x) (Z (ΦZ θ x)) θ :=
    periodic_flow_orbit_hasDerivAt hΦZ_U hΦZ_add hΦZ_gen hx
  have horb_cont : Continuous (fun s => ΦZ s x) :=
    Differentiable.continuous fun θ => (horb_deriv θ).differentiableAt
  have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s => f (ΦZ s x))
        (∑ α : Fin 4, Z (ΦZ θ x) α * pderiv4 α f (ΦZ θ x)) θ := by
    intro θ _
    exact iterLieScalar4_along_curve_hasDerivAt hOpen hZ hf (hΦZ_U θ hx) (horb_deriv θ) 0
  have hL1_sm : ContDiffOn ℝ (⊤ : ℕ∞) (iterLieScalar4 1 Z f) U :=
    contDiffOn_iterLieScalar4 hOpen hZ hf 1
  have hrhs_cont : Continuous (fun θ => ∑ α : Fin 4, Z (ΦZ θ x) α * pderiv4 α f (ΦZ θ x)) :=
    hL1_sm.continuousOn.comp_continuous horb_cont (fun θ => hΦZ_U θ hx)
  have hftc := integral_eq_sub_of_hasDerivAt hd
    (hrhs_cont.intervalIntegrable 0 (2 * Real.pi))
  rw [hΦZ_per x hx, hΦZ_zero x hx, sub_self] at hftc
  exact hftc

/-- **Adapted-Coordinate 4D `S¹`-Orbit Curvature-Deformation Cancellation (`0 sorry`)**:
On any `(ΦZ)`-adapted open chart `U` where `Z` has constant coordinate components (`∀ y ∈ U, Z y = Z₀`,
e.g. `Z = ∂_φ` in `(v, r_fn, y, φ)` collar coordinates), the `S¹`-orbit integral of both
`lieDerivRiemann4 Z g` and `∇_μ (ℒ_Z Γ)^σ_{νρ} - ∇_ν (ℒ_Z Γ)^σ_{μρ}` vanishes identically:
`∫_0^{2π} (∇_μ (ℒ_Z Γ)^σ_{νρ} - ∇_ν (ℒ_Z Γ)^σ_{μρ})(ΦZ(θ, x)) dθ = 0`. -/
theorem adapted_orbit_integral_covDeriv_lieDerivChristoffel4_eq_zero
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z : VecField4} {Z₀ : Vec4}
    {ΦZ : ℝ → Vec4 → Vec4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hZ_const : ∀ y ∈ U, Z y = Z₀)
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ y ∈ U, ΦZ 0 y = y)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ y ∈ U, ΦZ (θ₁ + θ₂) y = ΦZ θ₁ (ΦZ θ₂ y))
    (hΦZ_per : ∀ y ∈ U, ΦZ (2 * Real.pi) y = y)
    (hΦZ_gen : ∀ y ∈ U, ∀ α : Fin 4, HasDerivAt (fun τ => ΦZ τ y α) (Z y α) 0)
    {x : Vec4} (hx : x ∈ U) (σ ρ μ ν : Fin 4) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      lieDerivRiemann4 Z g (ΦZ θ x) σ ρ μ ν) = 0 ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (covDeriv12_4 g (lieDerivChristoffel4 Z g) (ΦZ θ x) μ σ ν ρ -
       covDeriv12_4 g (lieDerivChristoffel4 Z g) (ΦZ θ x) ν σ μ ρ)) = 0 := by
  have hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z U :=
    contDiffOn_const.congr fun y hy => hZ_const y hy
  have hΓ_sm : ∀ s a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a b) U :=
    fun s a b => contDiffOn_christoffel4 hOpen hg hdet s a b
  have hR_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z σ ρ μ ν) U := by
    unfold riemann4
    exact ((contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm σ ν ρ) μ).sub
      (contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm σ μ ρ) ν)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm σ μ lam).mul (hΓ_sm lam ν ρ)).sub ((hΓ_sm σ ν lam).mul (hΓ_sm lam μ ρ)))
  have hpZ_zero : ∀ y ∈ U, ∀ β α : Fin 4, pderiv4 β (fun z => Z z α) y = 0 := by
    intro y hy β α
    have hev : (fun z => Z z α) =ᶠ[nhds y] fun _ => Z₀ α := by
      filter_upwards [hOpen.mem_nhds hy] with z hz
      exact congr_arg (fun v : Vec4 => v α) (hZ_const z hz)
    rw [pderiv4_congr_nhds hev β]
    unfold pderiv4
    simp
  have hlieR_eq : ∀ θ : ℝ,
      lieDerivRiemann4 Z g (ΦZ θ x) σ ρ μ ν =
        ∑ α : Fin 4, Z (ΦZ θ x) α * pderiv4 α (fun z => riemann4 g z σ ρ μ ν) (ΦZ θ x) := by
    intro θ
    have hy := hΦZ_U θ hx
    unfold lieDerivRiemann4
    simp_rw [hpZ_zero (ΦZ θ x) hy]
    simp
  have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), lieDerivRiemann4 Z g (ΦZ θ x) σ ρ μ ν) = 0 := by
    have hfn : (fun θ => lieDerivRiemann4 Z g (ΦZ θ x) σ ρ μ ν) =
        fun θ => ∑ α : Fin 4, Z (ΦZ θ x) α * pderiv4 α (fun z => riemann4 g z σ ρ μ ν) (ΦZ θ x) :=
      funext hlieR_eq
    rw [hfn]
    exact orbit_integral_directional_deriv_periodic_flow_eq_zero
      hOpen hZ_sm hR_sm hΦZ_U hΦZ_zero hΦZ_add hΦZ_per hΦZ_gen hx
  refine ⟨h1, ?_⟩
  have hfn2 :
      (fun θ => covDeriv12_4 g (lieDerivChristoffel4 Z g) (ΦZ θ x) μ σ ν ρ -
        covDeriv12_4 g (lieDerivChristoffel4 Z g) (ΦZ θ x) ν σ μ ρ) =
      fun θ => lieDerivRiemann4 Z g (ΦZ θ x) σ ρ μ ν := by
    ext θ
    exact (lieDerivRiemann4_eq_covDeriv_lieDerivChristoffel4
      hOpen hg hZ_sm hSymm hdet (hΦZ_U θ hx) σ ρ μ ν).symm
  rw [hfn2, h1]

/-! ### 8. Exact 4D Differential Second Bianchi Identity and Transverse Null-Geodesic Transport ODE System (`0 sorry`) -/

/-- Covariant derivative `(∇_α X)^μ(x)` of a `(1, 0)` vector field `X` with respect to `g`. -/
def covDerivVec10_4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (α μ : Fin 4) : ℝ :=
  pderiv4 α (fun z => X z μ) x + ∑ lam : Fin 4, christoffel4 g x μ α lam * X x lam

/-- Covariant derivative `(∇_α b)^σ_ν(x)` of a `(1, 1)` tensor field `b` with respect to `g`. -/
def covDeriv11_4 (g : Sym2Field4) (b : Vec4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (α σ ν : Fin 4) : ℝ :=
  pderiv4 α (fun z => b z σ ν) x +
  (∑ lam : Fin 4, christoffel4 g x σ α lam * b x lam ν) -
  (∑ lam : Fin 4, christoffel4 g x lam α ν * b x σ lam)

/-- Covariant derivative `(∇_α R)^σ_{ρμν}(x)` of a `(1, 3)` curvature tensor `R` with respect to `g`. -/
def covDeriv13_4 (g : Sym2Field4) (R : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (α σ ρ μ ν : Fin 4) : ℝ :=
  pderiv4 α (fun z => R z σ ρ μ ν) x +
  (∑ lam : Fin 4, christoffel4 g x σ α lam * R x lam ρ μ ν) -
  (∑ lam : Fin 4, christoffel4 g x lam α ρ * R x σ lam μ ν) -
  (∑ lam : Fin 4, christoffel4 g x lam α μ * R x σ ρ lam ν) -
  (∑ lam : Fin 4, christoffel4 g x lam α ν * R x σ ρ μ lam)

/-- Transverse null-geodesic contraction `b^σ_ν(x) = ∑_ρ L₀^ρ(x) (ℒ_Z Γ)^σ_{νρ}(x)` governing the
coupled radial transport hierarchy for `(π, b)` along `L₀`. -/
def transverseChristoffelDef4 (Z L₀ : VecField4) (g : Sym2Field4)
    (x : Vec4) (σ ν : Fin 4) : ℝ :=
  ∑ ρ : Fin 4, L₀ x ρ * lieDerivChristoffel4 Z g x σ ν ρ

lemma covDerivVec4_zero_iff_covDerivVec10_4
    {g : Sym2Field4} {L₀ : VecField4} {x : Vec4}
    (hgeod : covDerivVec4 g L₀ L₀ x = 0) (ρ : Fin 4) :
    ∑ μ : Fin 4, L₀ x μ * covDerivVec10_4 g L₀ x μ ρ = 0 := by
  have h := congr_arg (fun v : Vec4 => v ρ) hgeod
  simpa [covDerivVec4, covDerivAlongVec4, covDerivVec10_4] using h

/-- Symmetry `(ℒ_Z Γ)^σ_{μν} = (ℒ_Z Γ)^σ_{νμ}` of the Christoffel Lie derivative (`0 sorry`). -/
theorem lieDerivChristoffel4_symm
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z : VecField4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (σ μ ν : Fin 4) :
    lieDerivChristoffel4 Z g x σ μ ν = lieDerivChristoffel4 Z g x σ ν μ := by
  rw [lieDerivChristoffel4_eq_palatini hOpen hg hZ hSymm hdet hx σ μ ν,
      lieDerivChristoffel4_eq_palatini hOpen hg hZ hSymm hdet hx σ ν μ]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hsym_cov : covDerivSym2_4 g (lieDerivMetric4 Z g) x τ μ ν =
      covDerivSym2_4 g (lieDerivMetric4 Z g) x τ ν μ := by
    unfold covDerivSym2_4
    have hev : (fun z => lieDerivMetric4 Z g z μ ν) =ᶠ[nhds x]
        fun z => lieDerivMetric4 Z g z ν μ := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact lieDerivMetric4_symm hOpen hSymm hz μ ν
    rw [pderiv4_congr_nhds hev τ]
    have h1 : (∑ lam : Fin 4, christoffel4 g x lam τ μ * lieDerivMetric4 Z g x lam ν) =
        ∑ lam : Fin 4, christoffel4 g x lam τ μ * lieDerivMetric4 Z g x ν lam := by
      refine Finset.sum_congr rfl fun lam _ => by rw [lieDerivMetric4_symm hOpen hSymm hx lam ν]
    have h2 : (∑ lam : Fin 4, christoffel4 g x lam τ ν * lieDerivMetric4 Z g x μ lam) =
        ∑ lam : Fin 4, christoffel4 g x lam τ ν * lieDerivMetric4 Z g x lam μ := by
      refine Finset.sum_congr rfl fun lam _ => by rw [lieDerivMetric4_symm hOpen hSymm hx μ lam]
    linarith
  rw [hsym_cov]
  ring

/-- **Exact 4D Differential Second Bianchi Identity (`0 sorry`)**:
For any smooth symmetric nonsingular 4D metric `g` on an open set `U ⊆ ℝ⁴`,
`∇_α R^σ_{ρμν} + ∇_μ R^σ_{ρνα} + ∇_ν R^σ_{ραμ} = 0`. -/
theorem riemann4_second_bianchi
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (σ ρ α μ ν : Fin 4) :
    covDeriv13_4 g (riemann4 g) x α σ ρ μ ν +
    covDeriv13_4 g (riemann4 g) x μ σ ρ ν α +
    covDeriv13_4 g (riemann4 g) x ν σ ρ α μ = 0 := by
  have hΓ_sm : ∀ s a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a b) U :=
    fun s a b => contDiffOn_christoffel4 hOpen hg hdet s a b
  have hΓd : ∀ s a b : Fin 4, DifferentiableAt ℝ (fun z => christoffel4 g z s a b) x := fun s a b =>
    ((hΓ_sm s a b).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hpΓd : ∀ c s a b : Fin 4, DifferentiableAt ℝ (pderiv4 c (fun z => christoffel4 g z s a b)) x :=
    fun c s a b =>
      ((contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm s a b) c).contDiffAt
        (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hd_riem : ∀ c m n : Fin 4,
      pderiv4 c (fun z => riemann4 g z σ ρ m n) x =
        pderiv4 c (pderiv4 m (fun z => christoffel4 g z σ n ρ)) x -
        pderiv4 c (pderiv4 n (fun z => christoffel4 g z σ m ρ)) x +
        ∑ lam : Fin 4,
          ((pderiv4 c (fun z => christoffel4 g z σ m lam) x * christoffel4 g x lam n ρ +
            christoffel4 g x σ m lam * pderiv4 c (fun z => christoffel4 g z lam n ρ) x) -
           (pderiv4 c (fun z => christoffel4 g z σ n lam) x * christoffel4 g x lam m ρ +
            christoffel4 g x σ n lam * pderiv4 c (fun z => christoffel4 g z lam m ρ) x)) := by
    intro c m n
    unfold riemann4
    have hq : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4,
        (christoffel4 g z σ m lam * christoffel4 g z lam n ρ -
         christoffel4 g z σ n lam * christoffel4 g z lam m ρ)) x :=
      DifferentiableAt.fun_sum fun lam _ =>
        ((hΓd σ m lam).fun_mul (hΓd lam n ρ)).fun_sub ((hΓd σ n lam).fun_mul (hΓd lam m ρ))
    rw [pderiv4_add_loc ((hpΓd m σ n ρ).fun_sub (hpΓd n σ m ρ)) hq c,
        pderiv4_sub (hpΓd m σ n ρ) (hpΓd n σ m ρ) c,
        pderiv4_sum univ (f := fun lam z =>
          christoffel4 g z σ m lam * christoffel4 g z lam n ρ -
          christoffel4 g z σ n lam * christoffel4 g z lam m ρ)
          (fun lam _ => ((hΓd σ m lam).fun_mul (hΓd lam n ρ)).fun_sub
            ((hΓd σ n lam).fun_mul (hΓd lam m ρ))) c]
    congr 1
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [pderiv4_sub ((hΓd σ m lam).fun_mul (hΓd lam n ρ)) ((hΓd σ n lam).fun_mul (hΓd lam m ρ)) c,
        pderiv4_mul (hΓd σ m lam) (hΓd lam n ρ) c,
        pderiv4_mul (hΓd σ n lam) (hΓd lam m ρ) c]
  unfold covDeriv13_4
  rw [hd_riem α μ ν, hd_riem μ ν α, hd_riem ν α μ]
  have hskew : ∀ s r a b : Fin 4, riemann4 g x s r b a = -riemann4 g x s r a b := by
    intro s r a b
    unfold riemann4
    simp only [Fin.sum_univ_four]
    ring
  have htor1 :
      (∑ lam : Fin 4, christoffel4 g x lam α μ * riemann4 g x σ ρ lam ν) +
      (∑ lam : Fin 4, christoffel4 g x lam μ α * riemann4 g x σ ρ ν lam) = 0 := by
    rw [← Finset.sum_add_distrib]
    convert Finset.sum_const_zero with lam _
    rw [christoffel4_symm hOpen hSymm hx lam μ α, hskew σ ρ lam ν]
    ring
  have htor2 :
      (∑ lam : Fin 4, christoffel4 g x lam μ ν * riemann4 g x σ ρ lam α) +
      (∑ lam : Fin 4, christoffel4 g x lam ν μ * riemann4 g x σ ρ α lam) = 0 := by
    rw [← Finset.sum_add_distrib]
    convert Finset.sum_const_zero with lam _
    rw [christoffel4_symm hOpen hSymm hx lam ν μ, hskew σ ρ lam α]
    ring
  have htor3 :
      (∑ lam : Fin 4, christoffel4 g x lam ν α * riemann4 g x σ ρ lam μ) +
      (∑ lam : Fin 4, christoffel4 g x lam α ν * riemann4 g x σ ρ μ lam) = 0 := by
    rw [← Finset.sum_add_distrib]
    convert Finset.sum_const_zero with lam _
    rw [christoffel4_symm hOpen hSymm hx lam α ν, hskew σ ρ lam μ]
    ring
  have hc1 : pderiv4 μ (pderiv4 α (fun z => christoffel4 g z σ ν ρ)) x =
      pderiv4 α (pderiv4 μ (fun z => christoffel4 g z σ ν ρ)) x :=
    pderiv4_comm_of_contDiffOn hOpen (hΓ_sm σ ν ρ) hx μ α
  have hc2 : pderiv4 ν (pderiv4 α (fun z => christoffel4 g z σ μ ρ)) x =
      pderiv4 α (pderiv4 ν (fun z => christoffel4 g z σ μ ρ)) x :=
    pderiv4_comm_of_contDiffOn hOpen (hΓ_sm σ μ ρ) hx ν α
  have hc3 : pderiv4 ν (pderiv4 μ (fun z => christoffel4 g z σ α ρ)) x =
      pderiv4 μ (pderiv4 ν (fun z => christoffel4 g z σ α ρ)) x :=
    pderiv4_comm_of_contDiffOn hOpen (hΓ_sm σ α ρ) hx ν μ
  rw [hc1, hc2, hc3]
  have hrem :
      ((∑ lam : Fin 4,
          ((pderiv4 α (fun z => christoffel4 g z σ μ lam) x * christoffel4 g x lam ν ρ +
            christoffel4 g x σ μ lam * pderiv4 α (fun z => christoffel4 g z lam ν ρ) x) -
           (pderiv4 α (fun z => christoffel4 g z σ ν lam) x * christoffel4 g x lam μ ρ +
            christoffel4 g x σ ν lam * pderiv4 α (fun z => christoffel4 g z lam μ ρ) x))) +
       (∑ lam : Fin 4, christoffel4 g x σ α lam * riemann4 g x lam ρ μ ν) -
       (∑ lam : Fin 4, christoffel4 g x lam α ρ * riemann4 g x σ lam μ ν)) +
      ((∑ lam : Fin 4,
          ((pderiv4 μ (fun z => christoffel4 g z σ ν lam) x * christoffel4 g x lam α ρ +
            christoffel4 g x σ ν lam * pderiv4 μ (fun z => christoffel4 g z lam α ρ) x) -
           (pderiv4 μ (fun z => christoffel4 g z σ α lam) x * christoffel4 g x lam ν ρ +
            christoffel4 g x σ α lam * pderiv4 μ (fun z => christoffel4 g z lam ν ρ) x))) +
       (∑ lam : Fin 4, christoffel4 g x σ μ lam * riemann4 g x lam ρ ν α) -
       (∑ lam : Fin 4, christoffel4 g x lam μ ρ * riemann4 g x σ lam ν α)) +
      ((∑ lam : Fin 4,
          ((pderiv4 ν (fun z => christoffel4 g z σ α lam) x * christoffel4 g x lam μ ρ +
            christoffel4 g x σ α lam * pderiv4 ν (fun z => christoffel4 g z lam μ ρ) x) -
           (pderiv4 ν (fun z => christoffel4 g z σ μ lam) x * christoffel4 g x lam α ρ +
            christoffel4 g x σ μ lam * pderiv4 ν (fun z => christoffel4 g z lam α ρ) x))) +
       (∑ lam : Fin 4, christoffel4 g x σ ν lam * riemann4 g x lam ρ α μ) -
       (∑ lam : Fin 4, christoffel4 g x lam ν ρ * riemann4 g x σ lam α μ)) = 0 := by
    unfold riemann4
    simp only [Fin.sum_univ_four]
    ring
  linarith [htor1, htor2, htor3, hrem]

/-- **Exact 4D Transverse Null-Geodesic Transport ODE for `π = ℒ_Z g` (`0 sorry`)**:
On any open collar `U ⊆ ℝ⁴` where `L₀` is an affinely parameterized geodesic vector field
(`∇_{L₀} L₀ = 0`) and `π = lieDerivMetric4 Z g` satisfies the transverse null-geodesic gauge
`L₀^μ π_{μβ} = 0`:
1. `∇_{L₀} π_{ντ} = (∇_ν L₀^μ) π_{μτ} - (∇_τ L₀^μ) π_{μν} + 2 g_{τσ} b^σ_ν` where
   `b^σ_ν = L₀^ρ (ℒ_Z Γ)^σ_{νρ}`, and
2. `L₀^μ b^σ_μ = L₀^μ L₀^ρ (ℒ_Z Γ)^σ_{μρ} = 0` everywhere on `U`. -/
theorem transverse_geodesic_transport_lieDerivMetric4
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z L₀ : VecField4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hL₀_geod : ∀ z ∈ U, covDerivVec4 g L₀ L₀ z = 0)
    (hL₀_gauge : ∀ z ∈ U, ∀ β : Fin 4, ∑ μ : Fin 4, L₀ z μ * lieDerivMetric4 Z g z μ β = 0) :
    (∀ x ∈ U, ∀ ν τ : Fin 4,
      ∑ μ : Fin 4, L₀ x μ * covDerivSym2_4 g (lieDerivMetric4 Z g) x μ ν τ =
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ x ν μ * lieDerivMetric4 Z g x μ τ) -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ x τ μ * lieDerivMetric4 Z g x μ ν) +
        2 * ∑ σ : Fin 4, g x τ σ * transverseChristoffelDef4 Z L₀ g x σ ν) ∧
    (∀ x ∈ U, ∀ σ : Fin 4,
      ∑ μ : Fin 4, L₀ x μ * transverseChristoffelDef4 Z L₀ g x σ μ = 0) := by
  have hZ_coord : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z z α) U := fun α =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) α)).clm_apply hZ
  have hL₀_coord : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => L₀ z α) U := fun α =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) α)).clm_apply hL₀
  have hpi_sm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivMetric4 Z g z a b) U := by
    intro a b
    unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun σ _ => (hZ_coord σ).mul (contDiffOn_pderiv4_of_isOpen hOpen (hg a b) σ)).add
      (ContDiffOn.sum fun σ _ => (hg σ b).mul (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord σ) a))).add
      (ContDiffOn.sum fun σ _ => (hg a σ).mul (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord σ) b))
  have hgauge_cov : ∀ x ∈ U, ∀ α β : Fin 4,
      ∑ μ : Fin 4, L₀ x μ * covDerivSym2_4 g (lieDerivMetric4 Z g) x α μ β =
        - ∑ μ : Fin 4, covDerivVec10_4 g L₀ x α μ * lieDerivMetric4 Z g x μ β := by
    intro x hx α β
    have hL₀d : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z => L₀ z μ) x := fun μ =>
      ((hL₀_coord μ).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
    have hpid : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z => lieDerivMetric4 Z g z μ β) x := fun μ =>
      ((hpi_sm μ β).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
    have hev : (fun z => ∑ μ : Fin 4, L₀ z μ * lieDerivMetric4 Z g z μ β) =ᶠ[nhds x]
        fun _ => (0 : ℝ) := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact hL₀_gauge z hz β
    have hd0 : pderiv4 α (fun z => ∑ μ : Fin 4, L₀ z μ * lieDerivMetric4 Z g z μ β) x = 0 := by
      rw [pderiv4_congr_nhds hev α]; unfold pderiv4; simp
    rw [pderiv4_sum univ (f := fun μ z => L₀ z μ * lieDerivMetric4 Z g z μ β)
      (fun μ _ => (hL₀d μ).fun_mul (hpid μ)) α] at hd0
    have hprod : (∑ μ : Fin 4, pderiv4 α (fun z => L₀ z μ * lieDerivMetric4 Z g z μ β) x) =
        (∑ μ : Fin 4, pderiv4 α (fun z => L₀ z μ) x * lieDerivMetric4 Z g x μ β) +
        (∑ μ : Fin 4, L₀ x μ * pderiv4 α (fun z => lieDerivMetric4 Z g z μ β) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => pderiv4_mul (hL₀d μ) (hpid μ) α
    rw [hprod] at hd0
    have hlast_zero :
        ∑ μ : Fin 4, L₀ x μ *
          (∑ lam : Fin 4, christoffel4 g x lam α β * lieDerivMetric4 Z g x μ lam) = 0 := by
      have hswap :
          ∑ μ : Fin 4, L₀ x μ *
            (∑ lam : Fin 4, christoffel4 g x lam α β * lieDerivMetric4 Z g x μ lam) =
          ∑ lam : Fin 4, christoffel4 g x lam α β *
            (∑ μ : Fin 4, L₀ x μ * lieDerivMetric4 Z g x μ lam) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hswap]
      refine Finset.sum_eq_zero fun lam _ => by rw [hL₀_gauge x hx lam, mul_zero]
    unfold covDerivSym2_4 covDerivVec10_4
    have hreindex :
        ∑ μ : Fin 4, (pderiv4 α (fun z => L₀ z μ) x +
          ∑ lam : Fin 4, christoffel4 g x μ α lam * L₀ x lam) * lieDerivMetric4 Z g x μ β +
        ∑ μ : Fin 4, L₀ x μ * (pderiv4 α (fun z => lieDerivMetric4 Z g z μ β) x -
          (∑ lam : Fin 4, christoffel4 g x lam α μ * lieDerivMetric4 Z g x lam β) -
          (∑ lam : Fin 4, christoffel4 g x lam α β * lieDerivMetric4 Z g x μ lam)) =
        ((∑ μ : Fin 4, pderiv4 α (fun z => L₀ z μ) x * lieDerivMetric4 Z g x μ β) +
         (∑ μ : Fin 4, L₀ x μ * pderiv4 α (fun z => lieDerivMetric4 Z g z μ β) x)) -
        ∑ μ : Fin 4, L₀ x μ *
          (∑ lam : Fin 4, christoffel4 g x lam α β * lieDerivMetric4 Z g x μ lam) := by
      simp only [Fin.sum_univ_four]; ring
    linarith [hd0, hlast_zero, hreindex]
  have hode : ∀ x ∈ U, ∀ ν τ : Fin 4,
      ∑ μ : Fin 4, L₀ x μ * covDerivSym2_4 g (lieDerivMetric4 Z g) x μ ν τ =
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ x ν μ * lieDerivMetric4 Z g x μ τ) -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ x τ μ * lieDerivMetric4 Z g x μ ν) +
        2 * ∑ σ : Fin 4, g x τ σ * transverseChristoffelDef4 Z L₀ g x σ ν := by
    intro x hx ν τ
    have hinv_r : g x * (g x)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
    have hpal_low : ∀ μ : Fin 4,
        2 * ∑ σ : Fin 4, g x τ σ * lieDerivChristoffel4 Z g x σ μ ν =
          covDerivSym2_4 g (lieDerivMetric4 Z g) x μ ν τ +
          covDerivSym2_4 g (lieDerivMetric4 Z g) x ν μ τ -
          covDerivSym2_4 g (lieDerivMetric4 Z g) x τ μ ν := by
      intro μ
      simp_rw [lieDerivChristoffel4_eq_palatini hOpen hg hZ hSymm hdet hx _ μ ν]
      have h1 : 2 * ∑ σ : Fin 4, g x τ σ * ((1 / 2 : ℝ) * ∑ ρ : Fin 4, (g x)⁻¹ σ ρ *
            (covDerivSym2_4 g (lieDerivMetric4 Z g) x μ ν ρ +
             covDerivSym2_4 g (lieDerivMetric4 Z g) x ν μ ρ -
             covDerivSym2_4 g (lieDerivMetric4 Z g) x ρ μ ν)) =
          ∑ ρ : Fin 4, (g x * (g x)⁻¹) τ ρ *
            (covDerivSym2_4 g (lieDerivMetric4 Z g) x μ ν ρ +
             covDerivSym2_4 g (lieDerivMetric4 Z g) x ν μ ρ -
             covDerivSym2_4 g (lieDerivMetric4 Z g) x ρ μ ν) := by
        simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      rw [h1, hinv_r]
      simp [Matrix.one_apply]
    have hsum_pal :
        2 * ∑ σ : Fin 4, g x τ σ * transverseChristoffelDef4 Z L₀ g x σ ν =
          (∑ μ : Fin 4, L₀ x μ * covDerivSym2_4 g (lieDerivMetric4 Z g) x μ ν τ) +
          (∑ μ : Fin 4, L₀ x μ * covDerivSym2_4 g (lieDerivMetric4 Z g) x ν μ τ) -
          (∑ μ : Fin 4, L₀ x μ * covDerivSym2_4 g (lieDerivMetric4 Z g) x τ μ ν) := by
      unfold transverseChristoffelDef4
      have hsymB : ∀ σ μ : Fin 4,
          lieDerivChristoffel4 Z g x σ ν μ = lieDerivChristoffel4 Z g x σ μ ν :=
        fun σ μ => lieDerivChristoffel4_symm hOpen hg hZ hSymm hdet hx σ ν μ
      simp_rw [hsymB]
      have hexch :
          2 * ∑ σ : Fin 4, g x τ σ * (∑ μ : Fin 4, L₀ x μ * lieDerivChristoffel4 Z g x σ μ ν) =
          ∑ μ : Fin 4, L₀ x μ * (2 * ∑ σ : Fin 4, g x τ σ * lieDerivChristoffel4 Z g x σ μ ν) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hexch]
      simp_rw [hpal_low]
      simp only [Fin.sum_univ_four]; ring
    rw [hgauge_cov x hx ν τ, hgauge_cov x hx τ ν] at hsum_pal
    linarith [hsum_pal]
  refine ⟨hode, ?_⟩
  intro x hx σ
  have hlow_zero : ∀ τ : Fin 4,
      ∑ ρ : Fin 4, g x τ ρ * (∑ μ : Fin 4, L₀ x μ * transverseChristoffelDef4 Z L₀ g x ρ μ) = 0 := by
    intro τ
    have hmul2 :
        2 * ∑ ρ : Fin 4, g x τ ρ * (∑ μ : Fin 4, L₀ x μ * transverseChristoffelDef4 Z L₀ g x ρ μ) =
        ∑ ν : Fin 4, L₀ x ν * (2 * ∑ ρ : Fin 4, g x τ ρ * transverseChristoffelDef4 Z L₀ g x ρ ν) := by
      simp only [Fin.sum_univ_four]; ring
    have hode' : ∀ ν : Fin 4,
        2 * ∑ ρ : Fin 4, g x τ ρ * transverseChristoffelDef4 Z L₀ g x ρ ν =
          (∑ μ : Fin 4, L₀ x μ * covDerivSym2_4 g (lieDerivMetric4 Z g) x μ ν τ) -
          (∑ μ : Fin 4, covDerivVec10_4 g L₀ x ν μ * lieDerivMetric4 Z g x μ τ) +
          (∑ μ : Fin 4, covDerivVec10_4 g L₀ x τ μ * lieDerivMetric4 Z g x μ ν) :=
      fun ν => by linarith [hode x hx ν τ]
    have h2 : ∑ ν : Fin 4, L₀ x ν * (2 * ∑ ρ : Fin 4, g x τ ρ * transverseChristoffelDef4 Z L₀ g x ρ ν) =
        (∑ ν : Fin 4, L₀ x ν * (∑ μ : Fin 4, L₀ x μ * covDerivSym2_4 g (lieDerivMetric4 Z g) x μ ν τ)) -
        (∑ ν : Fin 4, L₀ x ν * (∑ μ : Fin 4, covDerivVec10_4 g L₀ x ν μ * lieDerivMetric4 Z g x μ τ)) +
        (∑ ν : Fin 4, L₀ x ν * (∑ μ : Fin 4, covDerivVec10_4 g L₀ x τ μ * lieDerivMetric4 Z g x μ ν)) := by
      simp_rw [hode']
      simp only [Fin.sum_univ_four]; ring
    have ht1 : ∑ ν : Fin 4, L₀ x ν * (∑ μ : Fin 4, L₀ x μ * covDerivSym2_4 g (lieDerivMetric4 Z g) x μ ν τ) = 0 := by
      have hex : ∑ ν : Fin 4, L₀ x ν * (∑ μ : Fin 4, L₀ x μ * covDerivSym2_4 g (lieDerivMetric4 Z g) x μ ν τ) =
          ∑ μ : Fin 4, L₀ x μ * (∑ ν : Fin 4, L₀ x ν * covDerivSym2_4 g (lieDerivMetric4 Z g) x μ ν τ) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hex]
      simp_rw [hgauge_cov x hx _ τ]
      have hex2 : ∑ μ : Fin 4, L₀ x μ * (- ∑ ν : Fin 4, covDerivVec10_4 g L₀ x μ ν * lieDerivMetric4 Z g x ν τ) =
          - ∑ ν : Fin 4, (∑ μ : Fin 4, L₀ x μ * covDerivVec10_4 g L₀ x μ ν) * lieDerivMetric4 Z g x ν τ := by
        simp only [Fin.sum_univ_four]; ring
      rw [hex2]
      simp_rw [covDerivVec4_zero_iff_covDerivVec10_4 (hL₀_geod x hx)]
      simp
    have ht2 : ∑ ν : Fin 4, L₀ x ν * (∑ μ : Fin 4, covDerivVec10_4 g L₀ x ν μ * lieDerivMetric4 Z g x μ τ) = 0 := by
      have hex : ∑ ν : Fin 4, L₀ x ν * (∑ μ : Fin 4, covDerivVec10_4 g L₀ x ν μ * lieDerivMetric4 Z g x μ τ) =
          ∑ μ : Fin 4, (∑ ν : Fin 4, L₀ x ν * covDerivVec10_4 g L₀ x ν μ) * lieDerivMetric4 Z g x μ τ := by
        simp only [Fin.sum_univ_four]; ring
      rw [hex]
      simp_rw [covDerivVec4_zero_iff_covDerivVec10_4 (hL₀_geod x hx)]
      simp
    have ht3 : ∑ ν : Fin 4, L₀ x ν * (∑ μ : Fin 4, covDerivVec10_4 g L₀ x τ μ * lieDerivMetric4 Z g x μ ν) = 0 := by
      have hex : ∑ ν : Fin 4, L₀ x ν * (∑ μ : Fin 4, covDerivVec10_4 g L₀ x τ μ * lieDerivMetric4 Z g x μ ν) =
          ∑ μ : Fin 4, covDerivVec10_4 g L₀ x τ μ * (∑ ν : Fin 4, L₀ x ν * lieDerivMetric4 Z g x μ ν) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hex]
      refine Finset.sum_eq_zero fun μ _ => ?_
      have hsym_pi : ∑ ν : Fin 4, L₀ x ν * lieDerivMetric4 Z g x μ ν =
          ∑ ν : Fin 4, L₀ x ν * lieDerivMetric4 Z g x ν μ := by
        refine Finset.sum_congr rfl fun ν _ => by rw [lieDerivMetric4_symm hOpen hSymm hx μ ν]
      rw [hsym_pi, hL₀_gauge x hx μ, mul_zero]
    linarith [hmul2, h2, ht1, ht2, ht3]
  have hinv_l : (g x)⁻¹ * g x = 1 :=
    Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
  calc ∑ μ : Fin 4, L₀ x μ * transverseChristoffelDef4 Z L₀ g x σ μ
      = ∑ ρ : Fin 4, ((g x)⁻¹ * g x) σ ρ * (∑ μ : Fin 4, L₀ x μ * transverseChristoffelDef4 Z L₀ g x ρ μ) := by
          rw [hinv_l]; simp [Matrix.one_apply]
    _ = ∑ τ : Fin 4, (g x)⁻¹ σ τ *
          (∑ ρ : Fin 4, g x τ ρ * (∑ μ : Fin 4, L₀ x μ * transverseChristoffelDef4 Z L₀ g x ρ μ)) := by
          simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
    _ = 0 := by simp_rw [hlow_zero, mul_zero]; simp

/-- **Exact 4D Transverse Null-Geodesic Transport ODE for `b^σ_ν = L₀^ρ (ℒ_Z Γ)^σ_{νρ}` (`0 sorry`)**:
Whenever `∇_{L₀} L₀ = 0` and `L₀^μ b^σ_μ = 0` on `U` (which holds automatically in null-geodesic
gauge by `transverse_geodesic_transport_lieDerivMetric4`), `b^σ_ν` obeys the first-order covariant
transport ODE along `L₀` driven by `ℒ_Z Riem`:
`∇_{L₀} b^σ_ν + 2 (∇_ν L₀^μ) b^σ_μ = L₀^μ L₀^ρ (ℒ_Z Riem)^σ_{ρμν}`. -/
theorem transverse_geodesic_transport_lieDerivChristoffel4
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z L₀ : VecField4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hL₀_geod : ∀ z ∈ U, covDerivVec4 g L₀ L₀ z = 0)
    (hL₀_b_zero : ∀ z ∈ U, ∀ σ : Fin 4,
      ∑ μ : Fin 4, L₀ z μ * transverseChristoffelDef4 Z L₀ g z σ μ = 0) :
    ∀ x ∈ U, ∀ σ ν : Fin 4,
      (∑ μ : Fin 4, L₀ x μ * covDeriv11_4 g (transverseChristoffelDef4 Z L₀ g) x μ σ ν) +
      2 * (∑ μ : Fin 4, covDerivVec10_4 g L₀ x ν μ * transverseChristoffelDef4 Z L₀ g x σ μ) =
      ∑ μ : Fin 4, ∑ ρ : Fin 4, L₀ x μ * L₀ x ρ * lieDerivRiemann4 Z g x σ ρ μ ν := by
  have hZ_coord : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z z α) U := fun α =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) α)).clm_apply hZ
  have hL₀_coord : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => L₀ z α) U := fun α =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) α)).clm_apply hL₀
  have hΓ_sm : ∀ s a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a b) U :=
    fun s a b => contDiffOn_christoffel4 hOpen hg hdet s a b
  have hB_sm : ∀ s a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivChristoffel4 Z g z s a b) U := by
    intro s a b
    unfold lieDerivChristoffel4
    exact ((((ContDiffOn.sum fun α _ => (hZ_coord α).mul (contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm s a b) α)).sub
      (ContDiffOn.sum fun α _ => (hΓ_sm α a b).mul (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord s) α))).add
      (ContDiffOn.sum fun α _ => (hΓ_sm s α b).mul (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord α) a))).add
      (ContDiffOn.sum fun α _ => (hΓ_sm s a α).mul (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord α) b))).add
      (contDiffOn_pderiv4_of_isOpen hOpen (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord s) b) a)
  have hb_sm : ∀ s a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => transverseChristoffelDef4 Z L₀ g z s a) U :=
    fun s a => ContDiffOn.sum fun ρ _ => (hL₀_coord ρ).mul (hB_sm s a ρ)
  intro x hx σ ν
  have hL₀d : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun z => L₀ z ρ) x := fun ρ =>
    ((hL₀_coord ρ).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hBd : ∀ s a b : Fin 4, DifferentiableAt ℝ (fun z => lieDerivChristoffel4 Z g z s a b) x :=
    fun s a b => ((hB_sm s a b).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hbd : ∀ s a : Fin 4, DifferentiableAt ℝ (fun z => transverseChristoffelDef4 Z L₀ g z s a) x :=
    fun s a => ((hb_sm s a).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hleib : ∀ α β : Fin 4,
      covDeriv11_4 g (transverseChristoffelDef4 Z L₀ g) x α σ β =
        (∑ ρ : Fin 4, covDerivVec10_4 g L₀ x α ρ * lieDerivChristoffel4 Z g x σ β ρ) +
        (∑ ρ : Fin 4, L₀ x ρ * covDeriv12_4 g (lieDerivChristoffel4 Z g) x α σ β ρ) := by
    intro α β
    unfold covDeriv11_4 covDerivVec10_4 covDeriv12_4
    have hp_b : pderiv4 α (fun z => transverseChristoffelDef4 Z L₀ g z σ β) x =
        ∑ ρ : Fin 4, (pderiv4 α (fun z => L₀ z ρ) x * lieDerivChristoffel4 Z g x σ β ρ +
          L₀ x ρ * pderiv4 α (fun z => lieDerivChristoffel4 Z g z σ β ρ) x) := by
      unfold transverseChristoffelDef4
      rw [pderiv4_sum univ (f := fun ρ z => L₀ z ρ * lieDerivChristoffel4 Z g z σ β ρ)
        (fun ρ _ => (hL₀d ρ).fun_mul (hBd σ β ρ)) α]
      refine Finset.sum_congr rfl fun ρ _ => pderiv4_mul (hL₀d ρ) (hBd σ β ρ) α
    rw [hp_b]
    unfold transverseChristoffelDef4
    simp only [Fin.sum_univ_four]
    ring
  have hb_orth_cov :
      ∑ μ : Fin 4, L₀ x μ * covDeriv11_4 g (transverseChristoffelDef4 Z L₀ g) x ν σ μ =
        - ∑ μ : Fin 4, covDerivVec10_4 g L₀ x ν μ * transverseChristoffelDef4 Z L₀ g x σ μ := by
    have hev : (fun z => ∑ μ : Fin 4, L₀ z μ * transverseChristoffelDef4 Z L₀ g z σ μ) =ᶠ[nhds x]
        fun _ => (0 : ℝ) := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact hL₀_b_zero z hz σ
    have hd0 : pderiv4 ν (fun z => ∑ μ : Fin 4, L₀ z μ * transverseChristoffelDef4 Z L₀ g z σ μ) x = 0 := by
      rw [pderiv4_congr_nhds hev ν]; unfold pderiv4; simp
    rw [pderiv4_sum univ (f := fun μ z => L₀ z μ * transverseChristoffelDef4 Z L₀ g z σ μ)
      (fun μ _ => (hL₀d μ).fun_mul (hbd σ μ)) ν] at hd0
    have hprod : (∑ μ : Fin 4, pderiv4 ν (fun z => L₀ z μ * transverseChristoffelDef4 Z L₀ g z σ μ) x) =
        (∑ μ : Fin 4, pderiv4 ν (fun z => L₀ z μ) x * transverseChristoffelDef4 Z L₀ g x σ μ) +
        (∑ μ : Fin 4, L₀ x μ * pderiv4 ν (fun z => transverseChristoffelDef4 Z L₀ g z σ μ) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => pderiv4_mul (hL₀d μ) (hbd σ μ) ν
    rw [hprod] at hd0
    have hup_zero :
        ∑ μ : Fin 4, L₀ x μ *
          (∑ lam : Fin 4, christoffel4 g x σ ν lam * transverseChristoffelDef4 Z L₀ g x lam μ) = 0 := by
      have hex : ∑ μ : Fin 4, L₀ x μ *
            (∑ lam : Fin 4, christoffel4 g x σ ν lam * transverseChristoffelDef4 Z L₀ g x lam μ) =
          ∑ lam : Fin 4, christoffel4 g x σ ν lam *
            (∑ μ : Fin 4, L₀ x μ * transverseChristoffelDef4 Z L₀ g x lam μ) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hex]
      refine Finset.sum_eq_zero fun lam _ => by rw [hL₀_b_zero x hx lam, mul_zero]
    unfold covDeriv11_4 covDerivVec10_4
    have hreindex :
        ∑ μ : Fin 4, (pderiv4 ν (fun z => L₀ z μ) x +
          ∑ lam : Fin 4, christoffel4 g x μ ν lam * L₀ x lam) * transverseChristoffelDef4 Z L₀ g x σ μ +
        ∑ μ : Fin 4, L₀ x μ * (pderiv4 ν (fun z => transverseChristoffelDef4 Z L₀ g z σ μ) x +
          (∑ lam : Fin 4, christoffel4 g x σ ν lam * transverseChristoffelDef4 Z L₀ g x lam μ) -
          (∑ lam : Fin 4, christoffel4 g x lam ν μ * transverseChristoffelDef4 Z L₀ g x σ lam)) =
        ((∑ μ : Fin 4, pderiv4 ν (fun z => L₀ z μ) x * transverseChristoffelDef4 Z L₀ g x σ μ) +
         (∑ μ : Fin 4, L₀ x μ * pderiv4 ν (fun z => transverseChristoffelDef4 Z L₀ g z σ μ) x)) +
        ∑ μ : Fin 4, L₀ x μ *
          (∑ lam : Fin 4, christoffel4 g x σ ν lam * transverseChristoffelDef4 Z L₀ g x lam μ) := by
      simp only [Fin.sum_univ_four]; ring
    linarith [hd0, hup_zero, hreindex]
  have hL₀_db :
      ∑ μ : Fin 4, L₀ x μ * covDeriv11_4 g (transverseChristoffelDef4 Z L₀ g) x μ σ ν =
        ∑ μ : Fin 4, ∑ ρ : Fin 4, L₀ x μ * L₀ x ρ * covDeriv12_4 g (lieDerivChristoffel4 Z g) x μ σ ν ρ := by
    simp_rw [hleib _ ν]
    have hgeod_term :
        ∑ μ : Fin 4, L₀ x μ *
          (∑ ρ : Fin 4, covDerivVec10_4 g L₀ x μ ρ * lieDerivChristoffel4 Z g x σ ν ρ) = 0 := by
      have hex : ∑ μ : Fin 4, L₀ x μ *
            (∑ ρ : Fin 4, covDerivVec10_4 g L₀ x μ ρ * lieDerivChristoffel4 Z g x σ ν ρ) =
          ∑ ρ : Fin 4, (∑ μ : Fin 4, L₀ x μ * covDerivVec10_4 g L₀ x μ ρ) *
            lieDerivChristoffel4 Z g x σ ν ρ := by
        simp only [Fin.sum_univ_four]; ring
      rw [hex]
      simp_rw [covDerivVec4_zero_iff_covDerivVec10_4 (hL₀_geod x hx)]
      simp
    have hsplit :
        ∑ μ : Fin 4, L₀ x μ *
          ((∑ ρ : Fin 4, covDerivVec10_4 g L₀ x μ ρ * lieDerivChristoffel4 Z g x σ ν ρ) +
           (∑ ρ : Fin 4, L₀ x ρ * covDeriv12_4 g (lieDerivChristoffel4 Z g) x μ σ ν ρ)) =
        (∑ μ : Fin 4, L₀ x μ *
          (∑ ρ : Fin 4, covDerivVec10_4 g L₀ x μ ρ * lieDerivChristoffel4 Z g x σ ν ρ)) +
        (∑ μ : Fin 4, ∑ ρ : Fin 4, L₀ x μ * L₀ x ρ *
          covDeriv12_4 g (lieDerivChristoffel4 Z g) x μ σ ν ρ) := by
      simp only [Fin.sum_univ_four]; ring
    linarith [hsplit, hgeod_term]
  have hν_dB :
      ∑ μ : Fin 4, ∑ ρ : Fin 4, L₀ x μ * L₀ x ρ *
        covDeriv12_4 g (lieDerivChristoffel4 Z g) x ν σ μ ρ =
        -2 * ∑ μ : Fin 4, covDerivVec10_4 g L₀ x ν μ * transverseChristoffelDef4 Z L₀ g x σ μ := by
    have h1 := hb_orth_cov
    simp_rw [hleib ν _] at h1
    have hfirst :
        ∑ μ : Fin 4, L₀ x μ *
          (∑ ρ : Fin 4, covDerivVec10_4 g L₀ x ν ρ * lieDerivChristoffel4 Z g x σ μ ρ) =
        ∑ ρ : Fin 4, covDerivVec10_4 g L₀ x ν ρ * transverseChristoffelDef4 Z L₀ g x σ ρ := by
      have hsymB : ∀ μ ρ : Fin 4,
          lieDerivChristoffel4 Z g x σ μ ρ = lieDerivChristoffel4 Z g x σ ρ μ :=
        fun μ ρ => lieDerivChristoffel4_symm hOpen hg hZ hSymm hdet hx σ μ ρ
      unfold transverseChristoffelDef4
      simp only [Fin.sum_univ_four, hsymB]
      ring
    have hsplit :
        ∑ μ : Fin 4, L₀ x μ *
          ((∑ ρ : Fin 4, covDerivVec10_4 g L₀ x ν ρ * lieDerivChristoffel4 Z g x σ μ ρ) +
           (∑ ρ : Fin 4, L₀ x ρ * covDeriv12_4 g (lieDerivChristoffel4 Z g) x ν σ μ ρ)) =
        (∑ μ : Fin 4, L₀ x μ *
          (∑ ρ : Fin 4, covDerivVec10_4 g L₀ x ν ρ * lieDerivChristoffel4 Z g x σ μ ρ)) +
        (∑ μ : Fin 4, ∑ ρ : Fin 4, L₀ x μ * L₀ x ρ *
          covDeriv12_4 g (lieDerivChristoffel4 Z g) x ν σ μ ρ) := by
      simp only [Fin.sum_univ_four]; ring
    linarith [h1, hfirst, hsplit]
  have hYano :
      ∑ μ : Fin 4, ∑ ρ : Fin 4, L₀ x μ * L₀ x ρ *
        covDeriv12_4 g (lieDerivChristoffel4 Z g) x μ σ ν ρ =
      (∑ μ : Fin 4, ∑ ρ : Fin 4, L₀ x μ * L₀ x ρ *
        covDeriv12_4 g (lieDerivChristoffel4 Z g) x ν σ μ ρ) +
      (∑ μ : Fin 4, ∑ ρ : Fin 4, L₀ x μ * L₀ x ρ * lieDerivRiemann4 Z g x σ ρ μ ν) := by
    have hpt : ∀ μ ρ : Fin 4,
        covDeriv12_4 g (lieDerivChristoffel4 Z g) x μ σ ν ρ =
          covDeriv12_4 g (lieDerivChristoffel4 Z g) x ν σ μ ρ +
          lieDerivRiemann4 Z g x σ ρ μ ν := by
      intro μ ρ
      linarith [lieDerivRiemann4_eq_covDeriv_lieDerivChristoffel4
        hOpen hg hZ hSymm hdet hx σ ρ μ ν]
    simp_rw [hpt]
    simp only [Fin.sum_univ_four]; ring
  linarith [hL₀_db, hν_dB, hYano]

/-! ### 9. All-Order Transverse-to-Full Jet Propagation from `ℒ_Z g` to `∇(ℒ_Z g)`, `ℒ_Z Γ`, `∇(ℒ_Z Γ)`, and `ℒ_Z Riem` (`0 sorry`) -/

/-- **Hypersurface First-Order Full Gradient Vanishing Lemma (`0 sorry`)**:
Let `U ⊆ ℝ⁴` be open and `H = {z ∈ U | r_aff z = 0}` with `r_aff ∈ C^∞(U)` and `f` differentiable
at `x ∈ H`. If `f` vanishes along `H` (`∀ z ∈ H, f z = 0`) and its directional derivative along a
vector `L` transverse to `H` at `x` (`∑ μ, L μ * ∂_μ r_aff(x) = 1`) also vanishes
(`∑ μ, L μ * ∂_μ f(x) = 0`), then **every** coordinate partial derivative vanishes at `x`
(`∀ α : Fin 4, pderiv4 α f x = 0`). -/
theorem pderiv4_eq_zero_on_levelSet_of_transverse_zero
    {U H : Set Vec4} (hOpen : IsOpen U)
    {r_aff f : Vec4 → ℝ} {L : Vec4} {x : Vec4}
    (hH_ra : H = {z ∈ U | r_aff z = 0})
    (hxH : x ∈ H)
    (hra_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_aff U)
    (hf_d : DifferentiableAt ℝ f x)
    (hf_H : ∀ z ∈ H, f z = 0)
    (hL_cal : ∑ μ : Fin 4, L μ * pderiv4 μ r_aff x = 1)
    (hL_f : ∑ μ : Fin 4, L μ * pderiv4 μ f x = 0) :
    ∀ α : Fin 4, pderiv4 α f x = 0 := by
  have hxU : x ∈ U := by rw [hH_ra] at hxH; exact hxH.1
  have hra0 : r_aff x = 0 := by rw [hH_ra] at hxH; exact hxH.2
  have hf0 : f x = 0 := hf_H x hxH
  have hra_d : DifferentiableAt ℝ r_aff x :=
    (hra_sm.contDiffAt (hOpen.mem_nhds hxU)).differentiableAt (by simp)
  have hL_dr : fderiv ℝ r_aff x L = 1 := by
    have h1 : fderiv ℝ r_aff x L = ∑ μ : Fin 4, L μ * pderiv4 μ r_aff x := by
      conv_lhs => rw [vec4_eq_sum_basis L]
      rw [map_sum]
      refine Finset.sum_congr rfl fun μ _ => by rw [map_smul, smul_eq_mul]; rfl
    rw [h1, hL_cal]
  have hL_df : fderiv ℝ f x L = 0 := by
    have h1 : fderiv ℝ f x L = ∑ μ : Fin 4, L μ * pderiv4 μ f x := by
      conv_lhs => rw [vec4_eq_sum_basis L]
      rw [map_sum]
      refine Finset.sum_congr rfl fun μ _ => by rw [map_smul, smul_eq_mul]; rfl
    rw [h1, hL_f]
  have hker : ∀ v : Vec4, fderiv ℝ r_aff x v = 0 → fderiv ℝ f x v = 0 := by
    intro v hv_dr
    by_contra hne
    have hdenom_pos : 0 < ‖v‖ + ‖L‖ + 1 := by positivity
    rcases Metric.isOpen_iff.mp hOpen x hxU with ⟨δ_U, hδ_U_pos, hball_U⟩
    have hra_o := hra_d.hasFDerivAt.isLittleO.bound (c := 1 / (2 * (‖v‖ + ‖L‖ + 1))) (by positivity)
    have hf_o := hf_d.hasFDerivAt.isLittleO.bound
      (c := |fderiv ℝ f x v| / (2 * (‖v‖ + ‖L‖ + 1)))
      (div_pos (abs_pos.mpr hne) (by positivity))
    rcases Metric.mem_nhds_iff.mp (hra_o.and hf_o) with ⟨δ_o, hδ_o_pos, hball_o⟩
    let δ : ℝ := min δ_U δ_o
    have hδ_pos : 0 < δ := lt_min hδ_U_pos hδ_o_pos
    let t : ℝ := δ / (2 * (‖v‖ + ‖L‖ + 1))
    have ht_pos : 0 < t := div_pos hδ_pos (by positivity)
    have hnorm_in_ball : ∀ u ∈ Icc (-t) t,
        ‖(x + t • v + u • L) - x‖ < δ := by
      intro u hu
      have hu_abs : |u| ≤ t := abs_le.mpr hu
      have hsub : (x + t • v + u • L) - x = t • v + u • L := by abel
      rw [hsub]
      calc ‖t • v + u • L‖ ≤ ‖t • v‖ + ‖u • L‖ := norm_add_le _ _
        _ = |t| * ‖v‖ + |u| * ‖L‖ := by simp [norm_smul]
        _ ≤ t * ‖v‖ + t * ‖L‖ := by rw [abs_of_pos ht_pos]; gcongr
        _ < t * (‖v‖ + ‖L‖ + 1) := by nlinarith [ht_pos]
        _ = δ / 2 := by dsimp [t]; field_simp [hdenom_pos.ne']
        _ < δ := by linarith
    have hseg_U : ∀ u ∈ Icc (-t) t, x + t • v + u • L ∈ U := by
      intro u hu
      have hlt : ‖(x + t • v + u • L) - x‖ < δ_U := (lt_min_iff.mp (hnorm_in_ball u hu)).1
      exact hball_U (by rwa [Metric.mem_ball, dist_eq_norm])
    have hseg_o : ∀ u ∈ Icc (-t) t, x + t • v + u • L ∈ Metric.ball x δ_o := by
      intro u hu
      have hlt : ‖(x + t • v + u • L) - x‖ < δ_o := (lt_min_iff.mp (hnorm_in_ball u hu)).2
      rwa [Metric.mem_ball, dist_eq_norm]
    have hnorm_le : ∀ u ∈ Icc (-t) t,
        ‖(x + t • v + u • L) - x‖ ≤ t * (‖v‖ + ‖L‖ + 1) := by
      intro u hu
      have hu_abs : |u| ≤ t := abs_le.mpr hu
      have hsub : (x + t • v + u • L) - x = t • v + u • L := by abel
      rw [hsub]
      calc ‖t • v + u • L‖ ≤ ‖t • v‖ + ‖u • L‖ := norm_add_le _ _
        _ = |t| * ‖v‖ + |u| * ‖L‖ := by simp [norm_smul]
        _ ≤ t * ‖v‖ + t * ‖L‖ := by rw [abs_of_pos ht_pos]; gcongr
        _ ≤ t * (‖v‖ + ‖L‖ + 1) := by nlinarith [ht_pos]
    let φ : ℝ → ℝ := fun u => r_aff (x + t • v + u • L)
    have hφ_cont : ContinuousOn φ (Icc (-t) t) := by
      have hcurve : Continuous (fun u : ℝ => x + t • v + u • L) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact hra_sm.continuousOn.comp hcurve.continuousOn hseg_U
    have hφ_err : ∀ u ∈ Icc (-t) t, |φ u - u| ≤ t / 2 := by
      intro u hu
      have hb := (hball_o (hseg_o u hu)).1
      have hlin : fderiv ℝ r_aff x ((x + t • v + u • L) - x) = u := by
        have hsub : (x + t • v + u • L) - x = t • v + u • L := by abel
        rw [hsub, map_add, map_smul, map_smul, hv_dr, hL_dr]
        simp
      rw [hra0, sub_zero, hlin, Real.norm_eq_abs] at hb
      calc |φ u - u| ≤ (1 / (2 * (‖v‖ + ‖L‖ + 1))) * ‖(x + t • v + u • L) - x‖ := hb
        _ ≤ (1 / (2 * (‖v‖ + ‖L‖ + 1))) * (t * (‖v‖ + ‖L‖ + 1)) :=
            mul_le_mul_of_nonneg_left (hnorm_le u hu) (by positivity)
        _ = t / 2 := by field_simp [hdenom_pos.ne']
    have hφ_neg : φ (-t) ≤ 0 := by
      have he := (abs_le.mp (hφ_err (-t) ⟨le_refl _, by linarith⟩)).2
      linarith
    have hφ_pos : 0 ≤ φ t := by
      have he := (abs_le.mp (hφ_err t ⟨by linarith, le_refl _⟩)).1
      linarith
    rcases intermediate_value_Icc (by linarith : -t ≤ t) hφ_cont ⟨hφ_neg, hφ_pos⟩ with
      ⟨u₀, hu₀, hφ0⟩
    have hz_H : x + t • v + u₀ • L ∈ H := by
      rw [hH_ra]; exact ⟨hseg_U u₀ hu₀, hφ0⟩
    have hfz0 : f (x + t • v + u₀ • L) = 0 := hf_H _ hz_H
    have hfb := (hball_o (hseg_o u₀ hu₀)).2
    have hflin : fderiv ℝ f x ((x + t • v + u₀ • L) - x) = t * fderiv ℝ f x v := by
      have hsub : (x + t • v + u₀ • L) - x = t • v + u₀ • L := by abel
      rw [hsub, map_add, map_smul, map_smul, hL_df]
      simp [smul_eq_mul]
    rw [hfz0, hf0, sub_zero, zero_sub, norm_neg, hflin, Real.norm_eq_abs,
        abs_mul, abs_of_pos ht_pos] at hfb
    have hfb' : t * |fderiv ℝ f x v| ≤ (t / 2) * |fderiv ℝ f x v| := by
      calc t * |fderiv ℝ f x v|
          ≤ (|fderiv ℝ f x v| / (2 * (‖v‖ + ‖L‖ + 1))) * ‖(x + t • v + u₀ • L) - x‖ := hfb
        _ ≤ (|fderiv ℝ f x v| / (2 * (‖v‖ + ‖L‖ + 1))) * (t * (‖v‖ + ‖L‖ + 1)) :=
            mul_le_mul_of_nonneg_left (hnorm_le u₀ hu₀) (by positivity)
        _ = (t / 2) * |fderiv ℝ f x v| := by field_simp [hdenom_pos.ne']
    have hpos_prod : 0 < t * |fderiv ℝ f x v| := mul_pos ht_pos (abs_pos.mpr hne)
    linarith
  intro α
  let w : Vec4 := basisVec4 α - (pderiv4 α r_aff x) • L
  have hw_ker : fderiv ℝ r_aff x w = 0 := by
    dsimp [w]
    rw [map_sub, map_smul, hL_dr, smul_eq_mul, mul_one]
    exact sub_self _
  have hw_f : fderiv ℝ f x w = 0 := hker w hw_ker
  dsimp [w] at hw_f
  rw [map_sub, map_smul, hL_df, smul_zero, sub_zero] at hw_f
  exact hw_f

lemma iterLieScalar4_succ_right (m : ℕ) (L : VecField4) (f : Vec4 → ℝ) :
    iterLieScalar4 (m + 1) L f = iterLieScalar4 m L (iterLieScalar4 1 L f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      ext x
      change ∑ μ : Fin 4, L x μ * pderiv4 μ (iterLieScalar4 (m + 1) L f) x =
        ∑ μ : Fin 4, L x μ * pderiv4 μ (iterLieScalar4 m L (iterLieScalar4 1 L f)) x
      rw [ih]

lemma iterLieScalar4_congr_on_open {U : Set Vec4} (hOpen : IsOpen U)
    (m : ℕ) (L : VecField4) {f₁ f₂ : Vec4 → ℝ} (hEq : EqOn f₁ f₂ U) :
    EqOn (iterLieScalar4 m L f₁) (iterLieScalar4 m L f₂) U := by
  induction m with
  | zero => exact hEq
  | succ m ih =>
      intro x hx
      have hev : iterLieScalar4 m L f₁ =ᶠ[nhds x] iterLieScalar4 m L f₂ := by
        filter_upwards [hOpen.mem_nhds hx] with z hz
        exact ih hz
      change ∑ μ : Fin 4, L x μ * pderiv4 μ (iterLieScalar4 m L f₁) x =
        ∑ μ : Fin 4, L x μ * pderiv4 μ (iterLieScalar4 m L f₂) x
      refine Finset.sum_congr rfl fun μ _ => by rw [pderiv4_congr_nhds hev μ]

lemma iterLieScalar4_add {U : Set Vec4} (hOpen : IsOpen U)
    {L : VecField4} (hL : ContDiffOn ℝ (⊤ : ℕ∞) L U)
    {f₁ f₂ : Vec4 → ℝ}
    (hf₁ : ContDiffOn ℝ (⊤ : ℕ∞) f₁ U) (hf₂ : ContDiffOn ℝ (⊤ : ℕ∞) f₂ U)
    (m : ℕ) {x : Vec4} (hx : x ∈ U) :
    iterLieScalar4 m L (fun z => f₁ z + f₂ z) x =
      iterLieScalar4 m L f₁ x + iterLieScalar4 m L f₂ x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
      have hev : iterLieScalar4 m L (fun z => f₁ z + f₂ z) =ᶠ[nhds x]
          fun z => iterLieScalar4 m L f₁ z + iterLieScalar4 m L f₂ z := by
        filter_upwards [hOpen.mem_nhds hx] with z hz
        exact ih hz
      have hd1 : DifferentiableAt ℝ (iterLieScalar4 m L f₁) x :=
        ((contDiffOn_iterLieScalar4 hOpen hL hf₁ m).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (iterLieScalar4 m L f₂) x :=
        ((contDiffOn_iterLieScalar4 hOpen hL hf₂ m).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
      change ∑ μ : Fin 4, L x μ * pderiv4 μ (iterLieScalar4 m L (fun z => f₁ z + f₂ z)) x = _
      have hp : ∀ μ : Fin 4,
          pderiv4 μ (iterLieScalar4 m L (fun z => f₁ z + f₂ z)) x =
            pderiv4 μ (iterLieScalar4 m L f₁) x + pderiv4 μ (iterLieScalar4 m L f₂) x := by
        intro μ
        rw [pderiv4_congr_nhds hev μ, pderiv4_add_loc hd1 hd2 μ]
      simp_rw [hp]
      change _ = (∑ μ : Fin 4, L x μ * pderiv4 μ (iterLieScalar4 m L f₁) x) +
        (∑ μ : Fin 4, L x μ * pderiv4 μ (iterLieScalar4 m L f₂) x)
      simp only [Fin.sum_univ_four]; ring

lemma iterLieScalar4_sub {U : Set Vec4} (hOpen : IsOpen U)
    {L : VecField4} (hL : ContDiffOn ℝ (⊤ : ℕ∞) L U)
    {f₁ f₂ : Vec4 → ℝ}
    (hf₁ : ContDiffOn ℝ (⊤ : ℕ∞) f₁ U) (hf₂ : ContDiffOn ℝ (⊤ : ℕ∞) f₂ U)
    (m : ℕ) {x : Vec4} (hx : x ∈ U) :
    iterLieScalar4 m L (fun z => f₁ z - f₂ z) x =
      iterLieScalar4 m L f₁ x - iterLieScalar4 m L f₂ x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
      have hev : iterLieScalar4 m L (fun z => f₁ z - f₂ z) =ᶠ[nhds x]
          fun z => iterLieScalar4 m L f₁ z - iterLieScalar4 m L f₂ z := by
        filter_upwards [hOpen.mem_nhds hx] with z hz
        exact ih hz
      have hd1 : DifferentiableAt ℝ (iterLieScalar4 m L f₁) x :=
        ((contDiffOn_iterLieScalar4 hOpen hL hf₁ m).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ (iterLieScalar4 m L f₂) x :=
        ((contDiffOn_iterLieScalar4 hOpen hL hf₂ m).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
      change ∑ μ : Fin 4, L x μ * pderiv4 μ (iterLieScalar4 m L (fun z => f₁ z - f₂ z)) x = _
      have hp : ∀ μ : Fin 4,
          pderiv4 μ (iterLieScalar4 m L (fun z => f₁ z - f₂ z)) x =
            pderiv4 μ (iterLieScalar4 m L f₁) x - pderiv4 μ (iterLieScalar4 m L f₂) x := by
        intro μ
        rw [pderiv4_congr_nhds hev μ, pderiv4_sub hd1 hd2 μ]
      simp_rw [hp]
      change _ = (∑ μ : Fin 4, L x μ * pderiv4 μ (iterLieScalar4 m L f₁) x) -
        (∑ μ : Fin 4, L x μ * pderiv4 μ (iterLieScalar4 m L f₂) x)
      simp only [Fin.sum_univ_four]; ring

lemma iterLieScalar4_const_mul {U : Set Vec4} (hOpen : IsOpen U)
    {L : VecField4} (hL : ContDiffOn ℝ (⊤ : ℕ∞) L U)
    (c : ℝ) {f : Vec4 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (m : ℕ) {x : Vec4} (hx : x ∈ U) :
    iterLieScalar4 m L (fun z => c * f z) x = c * iterLieScalar4 m L f x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
      have hev : iterLieScalar4 m L (fun z => c * f z) =ᶠ[nhds x]
          fun z => c * iterLieScalar4 m L f z := by
        filter_upwards [hOpen.mem_nhds hx] with z hz
        exact ih hz
      have hd : DifferentiableAt ℝ (iterLieScalar4 m L f) x :=
        ((contDiffOn_iterLieScalar4 hOpen hL hf m).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
      change ∑ μ : Fin 4, L x μ * pderiv4 μ (iterLieScalar4 m L (fun z => c * f z)) x =
        c * ∑ μ : Fin 4, L x μ * pderiv4 μ (iterLieScalar4 m L f) x
      have hp : ∀ μ : Fin 4,
          pderiv4 μ (iterLieScalar4 m L (fun z => c * f z)) x =
            c * pderiv4 μ (iterLieScalar4 m L f) x := by
        intro μ
        rw [pderiv4_congr_nhds hev μ, pderiv4_const_mul c hd μ]
      simp_rw [hp]
      simp only [Fin.sum_univ_four]; ring

lemma iterLieScalar4_sum {ι : Type*} (s : Finset ι) {U : Set Vec4} (hOpen : IsOpen U)
    {L : VecField4} (hL : ContDiffOn ℝ (⊤ : ℕ∞) L U)
    {f : ι → Vec4 → ℝ}
    (hf : ∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U)
    (m : ℕ) {x : Vec4} (hx : x ∈ U) :
    iterLieScalar4 m L (fun z => ∑ i ∈ s, f i z) x =
      ∑ i ∈ s, iterLieScalar4 m L (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      induction m generalizing x with
      | zero => simp [iterLieScalar4]
      | succ m ih =>
          have hev : iterLieScalar4 m L (fun _ => (0 : ℝ)) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
            filter_upwards [hOpen.mem_nhds hx] with z hz
            simpa using ih hz
          change ∑ μ : Fin 4, L x μ * pderiv4 μ (iterLieScalar4 m L (fun _ => (0 : ℝ))) x = 0
          refine Finset.sum_eq_zero fun μ _ => ?_
          rw [pderiv4_congr_nhds hev μ]
          unfold pderiv4
          simp
  | @insert a s ha ihs =>
      have hfn : (fun z => ∑ i ∈ insert a s, f i z) =
          fun z => f a z + ∑ i ∈ s, f i z := by
        ext z; exact Finset.sum_insert ha
      rw [hfn, iterLieScalar4_add hOpen hL (hf a (Finset.mem_insert_self a s))
            (ContDiffOn.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)) m hx,
          ihs (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
          Finset.sum_insert ha]

lemma iterLieScalar4_mul_zero_of_le {U : Set Vec4} (hOpen : IsOpen U)
    {L : VecField4} (hL : ContDiffOn ℝ (⊤ : ℕ∞) L U)
    (m : ℕ) {u v : Vec4 → ℝ}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U)
    {x : Vec4} (hx : x ∈ U)
    (hv0 : ∀ k ≤ m, iterLieScalar4 k L v x = 0) :
    iterLieScalar4 m L (fun z => u z * v z) x = 0 := by
  induction m generalizing u v with
  | zero =>
      change u x * v x = 0
      rw [show v x = iterLieScalar4 0 L v x from rfl, hv0 0 (le_refl 0), mul_zero]
  | succ m ih =>
      rw [iterLieScalar4_succ_right]
      have hprod_one : EqOn (iterLieScalar4 1 L (fun z => u z * v z))
          (fun z => iterLieScalar4 1 L u z * v z + u z * iterLieScalar4 1 L v z) U := by
        intro z hz
        have hud : DifferentiableAt ℝ u z :=
          (hu.contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
        have hvd : DifferentiableAt ℝ v z :=
          (hv.contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
        change ∑ μ : Fin 4, L z μ * pderiv4 μ (fun w => u w * v w) z =
          (∑ μ : Fin 4, L z μ * pderiv4 μ u z) * v z +
          u z * (∑ μ : Fin 4, L z μ * pderiv4 μ v z)
        simp_rw [pderiv4_mul hud hvd]
        simp only [Fin.sum_univ_four]; ring
      rw [iterLieScalar4_congr_on_open hOpen m L hprod_one hx]
      have hu1_sm := contDiffOn_iterLieScalar4 hOpen hL hu 1
      have hv1_sm := contDiffOn_iterLieScalar4 hOpen hL hv 1
      rw [iterLieScalar4_add hOpen hL (hu1_sm.mul hv) (hu.mul hv1_sm) m hx]
      have h1 : iterLieScalar4 m L (fun z => iterLieScalar4 1 L u z * v z) x = 0 :=
        ih hu1_sm hv (fun k hk => hv0 k (Nat.le_succ_of_le hk))
      have h2 : iterLieScalar4 m L (fun z => u z * iterLieScalar4 1 L v z) x = 0 := by
        refine ih hu hv1_sm fun k hk => ?_
        rw [← iterLieScalar4_succ_right k L v]
        exact hv0 (k + 1) (Nat.succ_le_succ hk)
      rw [h1, h2, add_zero]

lemma iterLieScalar4_one_pderiv4_comm {U : Set Vec4} (hOpen : IsOpen U)
    {L : VecField4} (hL : ContDiffOn ℝ (⊤ : ℕ∞) L U)
    {h : Vec4 → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h U)
    (α : Fin 4) {x : Vec4} (hx : x ∈ U) :
    iterLieScalar4 1 L (pderiv4 α h) x =
      pderiv4 α (iterLieScalar4 1 L h) x -
      ∑ μ : Fin 4, pderiv4 α (fun z => L z μ) x * pderiv4 μ h x := by
  have hL_coord : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => L z μ) U := fun μ =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hL
  have hLd : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z => L z μ) x := fun μ =>
    ((hL_coord μ).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hphd : ∀ μ : Fin 4, DifferentiableAt ℝ (pderiv4 μ h) x := fun μ =>
    ((contDiffOn_pderiv4_of_isOpen hOpen hh μ).contDiffAt (hOpen.mem_nhds hx)).differentiableAt
      (by simp)
  change ∑ μ : Fin 4, L x μ * pderiv4 μ (pderiv4 α h) x =
    pderiv4 α (fun z => ∑ μ : Fin 4, L z μ * pderiv4 μ h z) x -
    ∑ μ : Fin 4, pderiv4 α (fun z => L z μ) x * pderiv4 μ h x
  rw [pderiv4_sum univ (f := fun μ z => L z μ * pderiv4 μ h z)
    (fun μ _ => (hLd μ).fun_mul (hphd μ)) α]
  have hprod : (∑ μ : Fin 4, pderiv4 α (fun z => L z μ * pderiv4 μ h z) x) =
      (∑ μ : Fin 4, pderiv4 α (fun z => L z μ) x * pderiv4 μ h x) +
      (∑ μ : Fin 4, L x μ * pderiv4 α (pderiv4 μ h) x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => pderiv4_mul (hLd μ) (hphd μ) α
  rw [hprod]
  have hcomm : (∑ μ : Fin 4, L x μ * pderiv4 μ (pderiv4 α h) x) =
      ∑ μ : Fin 4, L x μ * pderiv4 α (pderiv4 μ h) x := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [pderiv4_comm_of_contDiffOn hOpen hh hx μ α]
  linarith

/-- **All-Order Transverse-to-Full Partial-Derivative Jet Propagation Theorem (`0 sorry`)**:
On any open collar `U ⊆ ℝ⁴` around `H = {z ∈ U | r_aff z = 0}` with calibrated transverse vector
field `L₀` (`dr_aff(L₀) = 1` along `H`), if `f ∈ C^∞(U)` satisfies all-order transverse jet
vanishing `∀ m : ℕ, ∀ x ∈ H, iterLieScalar4 m L₀ f x = 0`, then for **every** coordinate index
`α : Fin 4`, `pderiv4 α f` also satisfies `∀ m : ℕ, ∀ x ∈ H, iterLieScalar4 m L₀ (pderiv4 α f) x = 0`. -/
theorem all_transverse_jets_pderiv4_eq_zero
    {U H : Set Vec4} (hOpen : IsOpen U)
    {L₀ : VecField4} {r_aff : Vec4 → ℝ}
    (hH_ra : H = {z ∈ U | r_aff z = 0})
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hra_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_aff U)
    (hL₀_cal : ∀ x ∈ H, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ r_aff x = 1) :
    ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) f U →
      (∀ j : ℕ, ∀ x ∈ H, iterLieScalar4 j L₀ f x = 0) →
      ∀ m : ℕ, ∀ α : Fin 4, ∀ x ∈ H, iterLieScalar4 m L₀ (pderiv4 α f) x = 0 := by
  have hH_U : H ⊆ U := by intro z hz; rw [hH_ra] at hz; exact hz.1
  have hL₀_coord : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => L₀ z μ) U := fun μ =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hL₀_sm
  have hstrong : ∀ M : ℕ, ∀ k ≤ M,
      ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) f U →
        (∀ j : ℕ, ∀ x ∈ H, iterLieScalar4 j L₀ f x = 0) →
        ∀ α : Fin 4, ∀ x ∈ H, iterLieScalar4 k L₀ (pderiv4 α f) x = 0 := by
    intro M
    induction M with
    | zero =>
        intro k hk f hf_sm hjets α x hxH
        have hk0 : k = 0 := Nat.le_zero.mp hk
        subst hk0
        have hxU : x ∈ U := hH_U hxH
        have hfd : DifferentiableAt ℝ f x :=
          (hf_sm.contDiffAt (hOpen.mem_nhds hxU)).differentiableAt (by simp)
        exact pderiv4_eq_zero_on_levelSet_of_transverse_zero
          hOpen hH_ra hxH hra_sm hfd
          (fun z hz => hjets 0 z hz)
          (hL₀_cal x hxH)
          (hjets 1 x hxH) α
    | succ M ih =>
        intro k hk f hf_sm hjets α x hxH
        rcases Nat.of_le_succ hk with hle | rfl
        · exact ih k hle hf_sm hjets α x hxH
        · have hxU : x ∈ U := hH_U hxH
          rw [iterLieScalar4_succ_right]
          have hcomm_eq : EqOn (iterLieScalar4 1 L₀ (pderiv4 α f))
              (fun z => pderiv4 α (iterLieScalar4 1 L₀ f) z -
                ∑ μ : Fin 4, pderiv4 α (fun w => L₀ w μ) z * pderiv4 μ f z) U :=
            fun z hz => iterLieScalar4_one_pderiv4_comm hOpen hL₀_sm hf_sm α hz
          rw [iterLieScalar4_congr_on_open hOpen M L₀ hcomm_eq hxU]
          let f₁ := iterLieScalar4 1 L₀ f
          have hf₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) f₁ U :=
            contDiffOn_iterLieScalar4 hOpen hL₀_sm hf_sm 1
          have hpf₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 α f₁) U :=
            contDiffOn_pderiv4_of_isOpen hOpen hf₁_sm α
          have hsum_sm : ContDiffOn ℝ (⊤ : ℕ∞)
              (fun z => ∑ μ : Fin 4, pderiv4 α (fun w => L₀ w μ) z * pderiv4 μ f z) U :=
            ContDiffOn.sum fun μ _ =>
              (contDiffOn_pderiv4_of_isOpen hOpen (hL₀_coord μ) α).mul
                (contDiffOn_pderiv4_of_isOpen hOpen hf_sm μ)
          rw [iterLieScalar4_sub hOpen hL₀_sm hpf₁_sm hsum_sm M hxU]
          have hf₁_jets : ∀ j : ℕ, ∀ y ∈ H, iterLieScalar4 j L₀ f₁ y = 0 := by
            intro j y hy
            dsimp [f₁]
            rw [← iterLieScalar4_succ_right j L₀ f]
            exact hjets (j + 1) y hy
          have hterm1 : iterLieScalar4 M L₀ (pderiv4 α f₁) x = 0 :=
            ih M (le_refl M) hf₁_sm hf₁_jets α x hxH
          have hterm2 :
              iterLieScalar4 M L₀
                (fun z => ∑ μ : Fin 4, pderiv4 α (fun w => L₀ w μ) z * pderiv4 μ f z) x = 0 := by
            rw [iterLieScalar4_sum univ hOpen hL₀_sm
              (fun μ _ => (contDiffOn_pderiv4_of_isOpen hOpen (hL₀_coord μ) α).mul
                (contDiffOn_pderiv4_of_isOpen hOpen hf_sm μ)) M hxU]
            refine Finset.sum_eq_zero fun μ _ => ?_
            exact iterLieScalar4_mul_zero_of_le hOpen hL₀_sm M
              (contDiffOn_pderiv4_of_isOpen hOpen (hL₀_coord μ) α)
              (contDiffOn_pderiv4_of_isOpen hOpen hf_sm μ)
              hxU
              (fun k hk_le => ih k hk_le hf_sm hjets μ x hxH)
          rw [hterm1, hterm2, sub_self]
  intro f hf_sm hjets m α x hxH
  exact hstrong m m (le_refl m) hf_sm hjets α x hxH

/-- **All-Order Curvature & Connection Deformation Jet Vanishing along `H` (`0 sorry`)**:
On any calibrated collar `(U, H, L₀, r_aff)` (`H = {z ∈ U | r_aff z = 0}`, `dr_aff(L₀) = 1`),
vanishing of all transverse jets `(D_{L₀})^m (ℒ_Z g)|_H = 0` (`∀ m ∈ ℕ`) automatically propagates
to all transverse jets `(D_{L₀})^m|_H = 0` of `∇(ℒ_Z g)`, `ℒ_Z Γ`, `∇(ℒ_Z Γ)`, `ℒ_Z Riem`, and
all of their first partial derivatives `∂_α(ℒ_Z Riem)`. -/
theorem all_transverse_jets_christoffel_and_riemann_of_metric_jets
    {U H : Set Vec4} (hOpen : IsOpen U)
    {g : Sym2Field4} {Z L₀ : VecField4} {r_aff : Vec4 → ℝ}
    (hH_ra : H = {z ∈ U | r_aff z = 0})
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hra_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_aff U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hL₀_cal : ∀ x ∈ H, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ r_aff x = 1)
    (hjets : ∀ m : ℕ, ∀ x ∈ H, ∀ μ ν : Fin 4,
      iterLieScalar4 m L₀ (fun z => lieDerivMetric4 Z g z μ ν) x = 0) :
    (∀ m : ℕ, ∀ x ∈ H, ∀ α μ ν : Fin 4,
      iterLieScalar4 m L₀ (fun z => covDerivSym2_4 g (lieDerivMetric4 Z g) z α μ ν) x = 0) ∧
    (∀ m : ℕ, ∀ x ∈ H, ∀ σ μ ν : Fin 4,
      iterLieScalar4 m L₀ (fun z => lieDerivChristoffel4 Z g z σ μ ν) x = 0) ∧
    (∀ m : ℕ, ∀ x ∈ H, ∀ α σ μ ν : Fin 4,
      iterLieScalar4 m L₀ (fun z => covDeriv12_4 g (lieDerivChristoffel4 Z g) z α σ μ ν) x = 0) ∧
    (∀ m : ℕ, ∀ x ∈ H, ∀ σ ρ μ ν : Fin 4,
      iterLieScalar4 m L₀ (fun z => lieDerivRiemann4 Z g z σ ρ μ ν) x = 0) ∧
    (∀ m : ℕ, ∀ x ∈ H, ∀ α σ ρ μ ν : Fin 4,
      iterLieScalar4 m L₀ (pderiv4 α (fun z => lieDerivRiemann4 Z g z σ ρ μ ν)) x = 0) := by
  have hH_U : H ⊆ U := by intro z hz; rw [hH_ra] at hz; exact hz.1
  have hZ_coord : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z z α) U := fun α =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) α)).clm_apply hZ
  have hΓ_sm : ∀ s a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a b) U :=
    fun s a b => contDiffOn_christoffel4 hOpen hg hdet s a b
  have hginv_sm : ∀ s t : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (g z)⁻¹ s t) U :=
    fun s t => contDiffOn_matrix4_inv hg hdet s t
  have hpi_sm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivMetric4 Z g z a b) U := by
    intro a b
    unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun σ _ => (hZ_coord σ).mul (contDiffOn_pderiv4_of_isOpen hOpen (hg a b) σ)).add
      (ContDiffOn.sum fun σ _ => (hg σ b).mul (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord σ) a))).add
      (ContDiffOn.sum fun σ _ => (hg a σ).mul (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord σ) b))
  have hppi_jets : ∀ m : ℕ, ∀ x ∈ H, ∀ α μ ν : Fin 4,
      iterLieScalar4 m L₀ (pderiv4 α (fun z => lieDerivMetric4 Z g z μ ν)) x = 0 :=
    fun m x hxH α μ ν =>
      all_transverse_jets_pderiv4_eq_zero hOpen hH_ra hL₀_sm hra_sm hL₀_cal
        (hpi_sm μ ν) (fun j y hy => hjets j y hy μ ν) m α x hxH
  have hcov_pi_sm : ∀ α μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDerivSym2_4 g (lieDerivMetric4 Z g) z α μ ν) U := by
    intro α μ ν
    unfold covDerivSym2_4
    exact ((contDiffOn_pderiv4_of_isOpen hOpen (hpi_sm μ ν) α).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam α μ).mul (hpi_sm lam ν))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam α ν).mul (hpi_sm μ lam))
  have hcov_pi_jets : ∀ m : ℕ, ∀ x ∈ H, ∀ α μ ν : Fin 4,
      iterLieScalar4 m L₀ (fun z => covDerivSym2_4 g (lieDerivMetric4 Z g) z α μ ν) x = 0 := by
    intro m x hxH α μ ν
    have hxU : x ∈ U := hH_U hxH
    unfold covDerivSym2_4
    have hs1 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => ∑ lam : Fin 4, christoffel4 g z lam α μ * lieDerivMetric4 Z g z lam ν) U :=
      ContDiffOn.sum fun lam _ => (hΓ_sm lam α μ).mul (hpi_sm lam ν)
    have hs2 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => ∑ lam : Fin 4, christoffel4 g z lam α ν * lieDerivMetric4 Z g z μ lam) U :=
      ContDiffOn.sum fun lam _ => (hΓ_sm lam α ν).mul (hpi_sm μ lam)
    rw [iterLieScalar4_sub hOpen hL₀_sm
          ((contDiffOn_pderiv4_of_isOpen hOpen (hpi_sm μ ν) α).sub hs1) hs2 m hxU,
        iterLieScalar4_sub hOpen hL₀_sm
          (contDiffOn_pderiv4_of_isOpen hOpen (hpi_sm μ ν) α) hs1 m hxU,
        hppi_jets m x hxH α μ ν,
        iterLieScalar4_sum univ hOpen hL₀_sm
          (fun lam _ => (hΓ_sm lam α μ).mul (hpi_sm lam ν)) m hxU,
        iterLieScalar4_sum univ hOpen hL₀_sm
          (fun lam _ => (hΓ_sm lam α ν).mul (hpi_sm μ lam)) m hxU]
    have hz1 : ∑ lam : Fin 4,
        iterLieScalar4 m L₀ (fun z => christoffel4 g z lam α μ * lieDerivMetric4 Z g z lam ν) x = 0 :=
      Finset.sum_eq_zero fun lam _ =>
        iterLieScalar4_mul_zero_of_le hOpen hL₀_sm m (hΓ_sm lam α μ) (hpi_sm lam ν) hxU
          (fun k _ => hjets k x hxH lam ν)
    have hz2 : ∑ lam : Fin 4,
        iterLieScalar4 m L₀ (fun z => christoffel4 g z lam α ν * lieDerivMetric4 Z g z μ lam) x = 0 :=
      Finset.sum_eq_zero fun lam _ =>
        iterLieScalar4_mul_zero_of_le hOpen hL₀_sm m (hΓ_sm lam α ν) (hpi_sm μ lam) hxU
          (fun k _ => hjets k x hxH μ lam)
    rw [hz1, hz2]; ring
  have hB_sm : ∀ s a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivChristoffel4 Z g z s a b) U := by
    intro s a b
    unfold lieDerivChristoffel4
    exact ((((ContDiffOn.sum fun α _ => (hZ_coord α).mul (contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm s a b) α)).sub
      (ContDiffOn.sum fun α _ => (hΓ_sm α a b).mul (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord s) α))).add
      (ContDiffOn.sum fun α _ => (hΓ_sm s α b).mul (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord α) a))).add
      (ContDiffOn.sum fun α _ => (hΓ_sm s a α).mul (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord α) b))).add
      (contDiffOn_pderiv4_of_isOpen hOpen (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord s) b) a)
  have hB_jets : ∀ m : ℕ, ∀ x ∈ H, ∀ σ μ ν : Fin 4,
      iterLieScalar4 m L₀ (fun z => lieDerivChristoffel4 Z g z σ μ ν) x = 0 := by
    intro m x hxH σ μ ν
    have hxU : x ∈ U := hH_U hxH
    have hpal_eq : EqOn (fun z => lieDerivChristoffel4 Z g z σ μ ν)
        (fun z => (1 / 2 : ℝ) * ∑ τ : Fin 4, (g z)⁻¹ σ τ *
          (covDerivSym2_4 g (lieDerivMetric4 Z g) z μ ν τ +
           covDerivSym2_4 g (lieDerivMetric4 Z g) z ν μ τ -
           covDerivSym2_4 g (lieDerivMetric4 Z g) z τ μ ν)) U :=
      fun z hz => lieDerivChristoffel4_eq_palatini hOpen hg hZ hSymm hdet hz σ μ ν
    rw [iterLieScalar4_congr_on_open hOpen m L₀ hpal_eq hxU]
    have hcomb_sm : ∀ τ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => covDerivSym2_4 g (lieDerivMetric4 Z g) z μ ν τ +
          covDerivSym2_4 g (lieDerivMetric4 Z g) z ν μ τ -
          covDerivSym2_4 g (lieDerivMetric4 Z g) z τ μ ν) U :=
      fun τ => ((hcov_pi_sm μ ν τ).add (hcov_pi_sm ν μ τ)).sub (hcov_pi_sm τ μ ν)
    rw [iterLieScalar4_const_mul hOpen hL₀_sm (1 / 2 : ℝ)
          (ContDiffOn.sum fun τ _ => (hginv_sm σ τ).mul (hcomb_sm τ)) m hxU,
        iterLieScalar4_sum univ hOpen hL₀_sm
          (fun τ _ => (hginv_sm σ τ).mul (hcomb_sm τ)) m hxU]
    have hz : ∑ τ : Fin 4, iterLieScalar4 m L₀
        (fun z => (g z)⁻¹ σ τ *
          (covDerivSym2_4 g (lieDerivMetric4 Z g) z μ ν τ +
           covDerivSym2_4 g (lieDerivMetric4 Z g) z ν μ τ -
           covDerivSym2_4 g (lieDerivMetric4 Z g) z τ μ ν)) x = 0 := by
      refine Finset.sum_eq_zero fun τ _ => ?_
      refine iterLieScalar4_mul_zero_of_le hOpen hL₀_sm m (hginv_sm σ τ) (hcomb_sm τ) hxU ?_
      intro k _
      rw [iterLieScalar4_sub hOpen hL₀_sm
            ((hcov_pi_sm μ ν τ).add (hcov_pi_sm ν μ τ)) (hcov_pi_sm τ μ ν) k hxU,
          iterLieScalar4_add hOpen hL₀_sm (hcov_pi_sm μ ν τ) (hcov_pi_sm ν μ τ) k hxU,
          hcov_pi_jets k x hxH μ ν τ, hcov_pi_jets k x hxH ν μ τ, hcov_pi_jets k x hxH τ μ ν]
      ring
    rw [hz, mul_zero]
  have hpB_jets : ∀ m : ℕ, ∀ x ∈ H, ∀ α σ μ ν : Fin 4,
      iterLieScalar4 m L₀ (pderiv4 α (fun z => lieDerivChristoffel4 Z g z σ μ ν)) x = 0 :=
    fun m x hxH α σ μ ν =>
      all_transverse_jets_pderiv4_eq_zero hOpen hH_ra hL₀_sm hra_sm hL₀_cal
        (hB_sm σ μ ν) (fun j y hy => hB_jets j y hy σ μ ν) m α x hxH
  have hcovB_sm : ∀ α σ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv12_4 g (lieDerivChristoffel4 Z g) z α σ μ ν) U := by
    intro α σ μ ν
    unfold covDeriv12_4
    exact (((contDiffOn_pderiv4_of_isOpen hOpen (hB_sm σ μ ν) α).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm σ α lam).mul (hB_sm lam μ ν))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam α μ).mul (hB_sm σ lam ν))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam α ν).mul (hB_sm σ μ lam))
  have hcovB_jets : ∀ m : ℕ, ∀ x ∈ H, ∀ α σ μ ν : Fin 4,
      iterLieScalar4 m L₀ (fun z => covDeriv12_4 g (lieDerivChristoffel4 Z g) z α σ μ ν) x = 0 := by
    intro m x hxH α σ μ ν
    have hxU : x ∈ U := hH_U hxH
    unfold covDeriv12_4
    have hs1 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => ∑ lam : Fin 4, christoffel4 g z σ α lam * lieDerivChristoffel4 Z g z lam μ ν) U :=
      ContDiffOn.sum fun lam _ => (hΓ_sm σ α lam).mul (hB_sm lam μ ν)
    have hs2 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => ∑ lam : Fin 4, christoffel4 g z lam α μ * lieDerivChristoffel4 Z g z σ lam ν) U :=
      ContDiffOn.sum fun lam _ => (hΓ_sm lam α μ).mul (hB_sm σ lam ν)
    have hs3 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => ∑ lam : Fin 4, christoffel4 g z lam α ν * lieDerivChristoffel4 Z g z σ μ lam) U :=
      ContDiffOn.sum fun lam _ => (hΓ_sm lam α ν).mul (hB_sm σ μ lam)
    rw [iterLieScalar4_sub hOpen hL₀_sm
          (((contDiffOn_pderiv4_of_isOpen hOpen (hB_sm σ μ ν) α).add hs1).sub hs2) hs3 m hxU,
        iterLieScalar4_sub hOpen hL₀_sm
          ((contDiffOn_pderiv4_of_isOpen hOpen (hB_sm σ μ ν) α).add hs1) hs2 m hxU,
        iterLieScalar4_add hOpen hL₀_sm
          (contDiffOn_pderiv4_of_isOpen hOpen (hB_sm σ μ ν) α) hs1 m hxU,
        hpB_jets m x hxH α σ μ ν,
        iterLieScalar4_sum univ hOpen hL₀_sm (fun lam _ => (hΓ_sm σ α lam).mul (hB_sm lam μ ν)) m hxU,
        iterLieScalar4_sum univ hOpen hL₀_sm (fun lam _ => (hΓ_sm lam α μ).mul (hB_sm σ lam ν)) m hxU,
        iterLieScalar4_sum univ hOpen hL₀_sm (fun lam _ => (hΓ_sm lam α ν).mul (hB_sm σ μ lam)) m hxU]
    have hz1 : ∑ lam : Fin 4,
        iterLieScalar4 m L₀ (fun z => christoffel4 g z σ α lam * lieDerivChristoffel4 Z g z lam μ ν) x = 0 :=
      Finset.sum_eq_zero fun lam _ =>
        iterLieScalar4_mul_zero_of_le hOpen hL₀_sm m (hΓ_sm σ α lam) (hB_sm lam μ ν) hxU
          (fun k _ => hB_jets k x hxH lam μ ν)
    have hz2 : ∑ lam : Fin 4,
        iterLieScalar4 m L₀ (fun z => christoffel4 g z lam α μ * lieDerivChristoffel4 Z g z σ lam ν) x = 0 :=
      Finset.sum_eq_zero fun lam _ =>
        iterLieScalar4_mul_zero_of_le hOpen hL₀_sm m (hΓ_sm lam α μ) (hB_sm σ lam ν) hxU
          (fun k _ => hB_jets k x hxH σ lam ν)
    have hz3 : ∑ lam : Fin 4,
        iterLieScalar4 m L₀ (fun z => christoffel4 g z lam α ν * lieDerivChristoffel4 Z g z σ μ lam) x = 0 :=
      Finset.sum_eq_zero fun lam _ =>
        iterLieScalar4_mul_zero_of_le hOpen hL₀_sm m (hΓ_sm lam α ν) (hB_sm σ μ lam) hxU
          (fun k _ => hB_jets k x hxH σ μ lam)
    rw [hz1, hz2, hz3]; ring
  have hlieR_jets : ∀ m : ℕ, ∀ x ∈ H, ∀ σ ρ μ ν : Fin 4,
      iterLieScalar4 m L₀ (fun z => lieDerivRiemann4 Z g z σ ρ μ ν) x = 0 := by
    intro m x hxH σ ρ μ ν
    have hxU : x ∈ U := hH_U hxH
    have hyano_eq : EqOn (fun z => lieDerivRiemann4 Z g z σ ρ μ ν)
        (fun z => covDeriv12_4 g (lieDerivChristoffel4 Z g) z μ σ ν ρ -
          covDeriv12_4 g (lieDerivChristoffel4 Z g) z ν σ μ ρ) U :=
      fun z hz => lieDerivRiemann4_eq_covDeriv_lieDerivChristoffel4 hOpen hg hZ hSymm hdet hz σ ρ μ ν
    rw [iterLieScalar4_congr_on_open hOpen m L₀ hyano_eq hxU,
        iterLieScalar4_sub hOpen hL₀_sm (hcovB_sm μ σ ν ρ) (hcovB_sm ν σ μ ρ) m hxU,
        hcovB_jets m x hxH μ σ ν ρ, hcovB_jets m x hxH ν σ μ ρ, sub_self]
  have hlieR_sm : ∀ σ ρ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivRiemann4 Z g z σ ρ μ ν) U := by
    intro σ ρ μ ν
    have hyano_eq : EqOn (fun z => lieDerivRiemann4 Z g z σ ρ μ ν)
        (fun z => covDeriv12_4 g (lieDerivChristoffel4 Z g) z μ σ ν ρ -
          covDeriv12_4 g (lieDerivChristoffel4 Z g) z ν σ μ ρ) U :=
      fun z hz => lieDerivRiemann4_eq_covDeriv_lieDerivChristoffel4 hOpen hg hZ hSymm hdet hz σ ρ μ ν
    exact ((hcovB_sm μ σ ν ρ).sub (hcovB_sm ν σ μ ρ)).congr hyano_eq
  have hplieR_jets : ∀ m : ℕ, ∀ x ∈ H, ∀ α σ ρ μ ν : Fin 4,
      iterLieScalar4 m L₀ (pderiv4 α (fun z => lieDerivRiemann4 Z g z σ ρ μ ν)) x = 0 :=
    fun m x hxH α σ ρ μ ν =>
      all_transverse_jets_pderiv4_eq_zero hOpen hH_ra hL₀_sm hra_sm hL₀_cal
        (hlieR_sm σ ρ μ ν) (fun j y hy => hlieR_jets j y hy σ ρ μ ν) m α x hxH
  exact ⟨hcov_pi_jets, hB_jets, hcovB_jets, hlieR_jets, hplieR_jets⟩

/-! ### 10. Exact 4D Pure-Vacuum Penrose–Eddington Geometric Curvature Wave Equation (`0 sorry`) -/

/-- Fully covariant `(0, 4)` Riemann tensor `R_{τρμν}(x) = ∑_σ g_{τσ}(x) R^σ_{ρμν}(x)`. -/
def riemannLow4 (g : Sym2Field4) (x : Vec4) (τ ρ μ ν : Fin 4) : ℝ :=
  ∑ σ : Fin 4, g x τ σ * riemann4 g x σ ρ μ ν

/-- Covariant derivative `(∇_β S)^σ_{ρμν;α}` of a `(1, 4)` tensor `S(z, α, σ, ρ, μ, ν)` along `β`. -/
def covDeriv14_4 (g : Sym2Field4)
    (S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (β α σ ρ μ ν : Fin 4) : ℝ :=
  pderiv4 β (fun z => S z α σ ρ μ ν) x +
  (∑ lam : Fin 4, christoffel4 g x σ β lam * S x α lam ρ μ ν) -
  (∑ lam : Fin 4, christoffel4 g x lam β α * S x lam σ ρ μ ν) -
  (∑ lam : Fin 4, christoffel4 g x lam β ρ * S x α σ lam μ ν) -
  (∑ lam : Fin 4, christoffel4 g x lam β μ * S x α σ ρ lam ν) -
  (∑ lam : Fin 4, christoffel4 g x lam β ν * S x α σ ρ μ lam)

/-- **Levi-Civita Metric Compatibility `∇_α g_{μν} = 0` (`0 sorry`)**. -/
theorem covDerivSym2_4_metric_eq_zero
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (α μ ν : Fin 4) :
    covDerivSym2_4 g g x α μ ν = 0 := by
  have hgs : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm x hx) b) a
  unfold covDerivSym2_4
  have h1 : ∑ lam : Fin 4, christoffel4 g x lam α μ * g x lam ν =
      ∑ lam : Fin 4, g x ν lam * christoffel4 g x lam α μ := by
    refine Finset.sum_congr rfl fun lam _ => by rw [hgs lam ν]; ring
  have h2 : ∑ lam : Fin 4, christoffel4 g x lam α ν * g x μ lam =
      ∑ lam : Fin 4, g x μ lam * christoffel4 g x lam α ν := by
    refine Finset.sum_congr rfl fun lam _ => by ring
  rw [h1, h2, sum_metric_mul_christoffel4 hdet hx ν α μ,
      sum_metric_mul_christoffel4 hdet hx μ α ν,
      pderiv4_metric_symm hOpen hSymm hx μ α ν,
      pderiv4_metric_symm hOpen hSymm hx ν α μ,
      pderiv4_metric_symm hOpen hSymm hx α μ ν]
  ring

/-- **Inverse Metric Covariant Constancy `∇_c g^{βα} = 0` (`0 sorry`)**. -/
theorem pderiv4_inv_metric4_eq
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (c β α : Fin 4) :
    pderiv4 c (fun z => (g z)⁻¹ β α) x =
      -(∑ lam : Fin 4, christoffel4 g x β c lam * (g x)⁻¹ lam α) -
       (∑ lam : Fin 4, christoffel4 g x α c lam * (g x)⁻¹ β lam) := by
  have hgd : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => g z p q) x := fun p q =>
    ((hg p q).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hgid : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => (g z)⁻¹ p q) x := fun p q =>
    ((contDiffOn_matrix4_inv hg hdet p q).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hinv_r : g x * (g x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
  have hinv_l : (g x)⁻¹ * g x = 1 :=
    Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
  have hlow : ∀ τ : Fin 4,
      ∑ ρ : Fin 4, g x τ ρ * pderiv4 c (fun z => (g z)⁻¹ ρ α) x =
        - ∑ ρ : Fin 4, pderiv4 c (fun z => g z τ ρ) x * (g x)⁻¹ ρ α := by
    intro τ
    have hev : (fun z => ∑ ρ : Fin 4, g z τ ρ * (g z)⁻¹ ρ α) =ᶠ[nhds x]
        fun _ => ((1 : Matrix (Fin 4) (Fin 4) ℝ) τ α) := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      have hi : g z * (g z)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv (g z) (isUnit_iff_ne_zero.mpr (hdet z hz))
      simpa [Matrix.mul_apply] using congr_fun (congr_fun hi τ) α
    have hd0 : pderiv4 c (fun z => ∑ ρ : Fin 4, g z τ ρ * (g z)⁻¹ ρ α) x = 0 := by
      rw [pderiv4_congr_nhds hev c]; unfold pderiv4; simp
    rw [pderiv4_sum univ (f := fun ρ z => g z τ ρ * (g z)⁻¹ ρ α)
      (fun ρ _ => (hgd τ ρ).fun_mul (hgid ρ α)) c] at hd0
    have hprod : (∑ ρ : Fin 4, pderiv4 c (fun z => g z τ ρ * (g z)⁻¹ ρ α) x) =
        (∑ ρ : Fin 4, pderiv4 c (fun z => g z τ ρ) x * (g x)⁻¹ ρ α) +
        (∑ ρ : Fin 4, g x τ ρ * pderiv4 c (fun z => (g z)⁻¹ ρ α) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρ _ => pderiv4_mul (hgd τ ρ) (hgid ρ α) c
    linarith
  have hdg_eq : ∀ τ ρ : Fin 4,
      pderiv4 c (fun z => g z τ ρ) x =
        (∑ lam : Fin 4, christoffel4 g x lam c τ * g x lam ρ) +
        (∑ lam : Fin 4, christoffel4 g x lam c ρ * g x τ lam) := by
    intro τ ρ
    have h0 := covDerivSym2_4_metric_eq_zero hOpen hSymm hdet hx c τ ρ
    unfold covDerivSym2_4 at h0
    linarith
  calc pderiv4 c (fun z => (g z)⁻¹ β α) x
      = ∑ ρ : Fin 4, ((g x)⁻¹ * g x) β ρ * pderiv4 c (fun z => (g z)⁻¹ ρ α) x := by
          rw [hinv_l]; simp [Matrix.one_apply]
    _ = ∑ τ : Fin 4, (g x)⁻¹ β τ * (∑ ρ : Fin 4, g x τ ρ * pderiv4 c (fun z => (g z)⁻¹ ρ α) x) := by
          simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
    _ = - ∑ τ : Fin 4, (g x)⁻¹ β τ * (∑ ρ : Fin 4, pderiv4 c (fun z => g z τ ρ) x * (g x)⁻¹ ρ α) := by
          simp_rw [hlow]; simp only [Fin.sum_univ_four]; ring
    _ = -(∑ lam : Fin 4, christoffel4 g x β c lam * (g x)⁻¹ lam α) -
         (∑ lam : Fin 4, christoffel4 g x α c lam * (g x)⁻¹ β lam) := by
          simp_rw [hdg_eq]
          have h1 : - ∑ τ : Fin 4, (g x)⁻¹ β τ *
                (∑ ρ : Fin 4, ((∑ lam : Fin 4, christoffel4 g x lam c τ * g x lam ρ) +
                  (∑ lam : Fin 4, christoffel4 g x lam c ρ * g x τ lam)) * (g x)⁻¹ ρ α) =
              -(∑ τ : Fin 4, ∑ lam : Fin 4, (g x)⁻¹ β τ * christoffel4 g x lam c τ * ((g x * (g x)⁻¹) lam α)) -
               (∑ ρ : Fin 4, ∑ lam : Fin 4, ((g x)⁻¹ * g x) β lam * christoffel4 g x lam c ρ * (g x)⁻¹ ρ α) := by
            simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
          rw [h1, hinv_r, hinv_l]
          have hs1 : (∑ τ : Fin 4, ∑ lam : Fin 4, (g x)⁻¹ β τ * christoffel4 g x lam c τ *
              (1 : Matrix (Fin 4) (Fin 4) ℝ) lam α) =
              ∑ lam : Fin 4, christoffel4 g x α c lam * (g x)⁻¹ β lam := by
            simp [Matrix.one_apply, mul_comm]
          have hs2 : (∑ ρ : Fin 4, ∑ lam : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) β lam *
              christoffel4 g x lam c ρ * (g x)⁻¹ ρ α) =
              ∑ lam : Fin 4, christoffel4 g x β c lam * (g x)⁻¹ lam α := by
            simp [Matrix.one_apply]
          rw [hs1, hs2]
          ring

/-- **Exact Algebraic Symmetries of `riemann4` and `riemannLow4` (`0 sorry`)**:
1. First algebraic Bianchi identity: `R^σ_{ρμν} + R^σ_{μνρ} + R^σ_{νρμ} = 0`,
2. Skew-symmetry in `(μ, ν)`: `R_{τρνμ} = - R_{τρμν}`,
3. Skew-symmetry in `(τ, ρ)`: `R_{ρτμν} = - R_{τρμν}`,
4. Pair symmetry: `R_{τρμν} = R_{μντρ}`. -/
theorem riemann4_algebraic_symmetries
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) :
    (∀ σ ρ μ ν : Fin 4,
      riemann4 g x σ ρ μ ν + riemann4 g x σ μ ν ρ + riemann4 g x σ ν ρ μ = 0) ∧
    (∀ τ ρ μ ν : Fin 4, riemannLow4 g x τ ρ ν μ = -riemannLow4 g x τ ρ μ ν) ∧
    (∀ τ ρ μ ν : Fin 4, riemannLow4 g x ρ τ μ ν = -riemannLow4 g x τ ρ μ ν) ∧
    (∀ τ ρ μ ν : Fin 4, riemannLow4 g x τ ρ μ ν = riemannLow4 g x μ ν τ ρ) := by
  have hΓ_sm : ∀ s a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a b) U :=
    fun s a b => contDiffOn_christoffel4 hOpen hg hdet s a b
  have hbianchi1 : ∀ σ ρ μ ν : Fin 4,
      riemann4 g x σ ρ μ ν + riemann4 g x σ μ ν ρ + riemann4 g x σ ν ρ μ = 0 := by
    intro σ ρ μ ν
    have hp_sym : ∀ c a b : Fin 4,
        pderiv4 c (fun z => christoffel4 g z σ a b) x =
          pderiv4 c (fun z => christoffel4 g z σ b a) x := by
      intro c a b
      refine pderiv4_congr_nhds ?_ c
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact christoffel4_symm hOpen hSymm hz σ a b
    unfold riemann4
    rw [hp_sym μ ν ρ, hp_sym ν ρ μ, hp_sym ρ μ ν]
    have hΓs : ∀ s a b : Fin 4, christoffel4 g x s a b = christoffel4 g x s b a :=
      fun s a b => christoffel4_symm hOpen hSymm hx s a b
    have hq :
        (∑ lam : Fin 4, (christoffel4 g x σ μ lam * christoffel4 g x lam ν ρ -
          christoffel4 g x σ ν lam * christoffel4 g x lam μ ρ)) +
        (∑ lam : Fin 4, (christoffel4 g x σ ν lam * christoffel4 g x lam ρ μ -
          christoffel4 g x σ ρ lam * christoffel4 g x lam ν μ)) +
        (∑ lam : Fin 4, (christoffel4 g x σ ρ lam * christoffel4 g x lam μ ν -
          christoffel4 g x σ μ lam * christoffel4 g x lam ρ ν)) = 0 := by
      simp_rw [← Finset.sum_add_distrib]
      convert Finset.sum_const_zero with lam _
      rw [hΓs lam ρ μ, hΓs lam ν μ, hΓs lam ρ ν]
      ring
    linarith
  have hskew_last : ∀ τ ρ μ ν : Fin 4, riemannLow4 g x τ ρ ν μ = -riemannLow4 g x τ ρ μ ν := by
    intro τ ρ μ ν
    unfold riemannLow4 riemann4
    simp only [Fin.sum_univ_four]; ring
  have hskew_first : ∀ τ ρ μ ν : Fin 4, riemannLow4 g x ρ τ μ ν = -riemannLow4 g x τ ρ μ ν := by
    intro τ ρ μ ν
    have hgd : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => g z a b) x := fun a b =>
      ((hg a b).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
    have hpgd : ∀ c a b : Fin 4, DifferentiableAt ℝ (pderiv4 c (fun z => g z a b)) x := fun c a b =>
      ((contDiffOn_pderiv4_of_isOpen hOpen (hg a b) c).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
    have hΓd : ∀ s a b : Fin 4, DifferentiableAt ℝ (fun z => christoffel4 g z s a b) x := fun s a b =>
      ((hΓ_sm s a b).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
    have hd_low : ∀ t c a b : Fin 4,
        ∑ σ : Fin 4, g x t σ * pderiv4 c (fun z => christoffel4 g z σ a b) x =
          (1 / 2 : ℝ) * (pderiv4 c (pderiv4 a (fun z => g z b t)) x +
            pderiv4 c (pderiv4 b (fun z => g z a t)) x -
            pderiv4 c (pderiv4 t (fun z => g z a b)) x) -
          ∑ σ : Fin 4, pderiv4 c (fun z => g z t σ) x * christoffel4 g x σ a b := by
      intro t c a b
      have hev : (fun z => ∑ σ : Fin 4, g z t σ * christoffel4 g z σ a b) =ᶠ[nhds x]
          fun z => (1 / 2 : ℝ) * (pderiv4 a (fun w => g w b t) z +
            pderiv4 b (fun w => g w a t) z - pderiv4 t (fun w => g w a b) z) := by
        filter_upwards [hOpen.mem_nhds hx] with z hz
        exact sum_metric_mul_christoffel4 hdet hz t a b
      have h1 := pderiv4_congr_nhds hev c
      rw [pderiv4_sum univ (f := fun σ z => g z t σ * christoffel4 g z σ a b)
        (fun σ _ => (hgd t σ).fun_mul (hΓd σ a b)) c] at h1
      have h1L : (∑ σ : Fin 4, pderiv4 c (fun z => g z t σ * christoffel4 g z σ a b) x) =
          (∑ σ : Fin 4, pderiv4 c (fun z => g z t σ) x * christoffel4 g x σ a b) +
          (∑ σ : Fin 4, g x t σ * pderiv4 c (fun z => christoffel4 g z σ a b) x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => pderiv4_mul (hgd t σ) (hΓd σ a b) c
      have h1R : pderiv4 c (fun z => (1 / 2 : ℝ) * (pderiv4 a (fun w => g w b t) z +
            pderiv4 b (fun w => g w a t) z - pderiv4 t (fun w => g w a b) z)) x =
          (1 / 2 : ℝ) * (pderiv4 c (pderiv4 a (fun z => g z b t)) x +
            pderiv4 c (pderiv4 b (fun z => g z a t)) x -
            pderiv4 c (pderiv4 t (fun z => g z a b)) x) := by
        rw [pderiv4_const_mul (1 / 2 : ℝ) (((hpgd a b t).fun_add (hpgd b a t)).fun_sub (hpgd t a b)) c,
            pderiv4_sub ((hpgd a b t).fun_add (hpgd b a t)) (hpgd t a b) c,
            pderiv4_add_loc (hpgd a b t) (hpgd b a t) c]
      linarith
    have hdg_eq : ∀ c a b : Fin 4,
        pderiv4 c (fun z => g z a b) x =
          (∑ lam : Fin 4, g x b lam * christoffel4 g x lam c a) +
          (∑ lam : Fin 4, g x a lam * christoffel4 g x lam c b) := by
      intro c a b
      have h0 := covDerivSym2_4_metric_eq_zero hOpen hSymm hdet hx c a b
      unfold covDerivSym2_4 at h0
      have hgs : ∀ p q : Fin 4, g x p q = g x q p := fun p q => by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm x hx) q) p
      have hs1 : ∑ lam : Fin 4, christoffel4 g x lam c a * g x lam b =
          ∑ lam : Fin 4, g x b lam * christoffel4 g x lam c a := by
        refine Finset.sum_congr rfl fun lam _ => by rw [hgs lam b]; ring
      have hs2 : ∑ lam : Fin 4, christoffel4 g x lam c b * g x a lam =
          ∑ lam : Fin 4, g x a lam * christoffel4 g x lam c b := by
        refine Finset.sum_congr rfl fun lam _ => by ring
      linarith
    have hlow_formula : ∀ t r : Fin 4,
        riemannLow4 g x t r μ ν =
          (1 / 2 : ℝ) * (pderiv4 μ (pderiv4 r (fun z => g z ν t)) x -
            pderiv4 μ (pderiv4 t (fun z => g z ν r)) x -
            pderiv4 ν (pderiv4 r (fun z => g z μ t)) x +
            pderiv4 ν (pderiv4 t (fun z => g z μ r)) x) +
          ∑ σ : Fin 4, ∑ lam : Fin 4, g x σ lam *
            (christoffel4 g x lam ν t * christoffel4 g x σ μ r -
             christoffel4 g x lam μ t * christoffel4 g x σ ν r) := by
      intro t r
      unfold riemannLow4 riemann4
      have hdist :
          ∑ σ : Fin 4, g x t σ *
            (pderiv4 μ (fun z => christoffel4 g z σ ν r) x -
             pderiv4 ν (fun z => christoffel4 g z σ μ r) x +
             ∑ lam : Fin 4,
               (christoffel4 g x σ μ lam * christoffel4 g x lam ν r -
                christoffel4 g x σ ν lam * christoffel4 g x lam μ r)) =
          (∑ σ : Fin 4, g x t σ * pderiv4 μ (fun z => christoffel4 g z σ ν r) x) -
          (∑ σ : Fin 4, g x t σ * pderiv4 ν (fun z => christoffel4 g z σ μ r) x) +
          ∑ σ : Fin 4, ∑ lam : Fin 4, g x t σ *
            (christoffel4 g x σ μ lam * christoffel4 g x lam ν r -
             christoffel4 g x σ ν lam * christoffel4 g x lam μ r) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hdist, hd_low t μ ν r, hd_low t ν μ r]
      simp_rw [hdg_eq μ t _, hdg_eq ν t _]
      rw [pderiv4_comm_of_contDiffOn hOpen (hg r t) hx μ ν]
      have hpm : pderiv4 ν (pderiv4 μ (fun z => g z r t)) x =
          pderiv4 ν (pderiv4 μ (fun z => g z t r)) x := by
        have hev : pderiv4 μ (fun z => g z r t) =ᶠ[nhds x] pderiv4 μ (fun z => g z t r) := by
          filter_upwards [hOpen.mem_nhds hx] with z hz
          exact pderiv4_metric_symm hOpen hSymm hz μ r t
        exact pderiv4_congr_nhds hev ν
      rw [hpm]
      simp only [Fin.sum_univ_four]; ring
    have hsum_zero : riemannLow4 g x ρ τ μ ν + riemannLow4 g x τ ρ μ ν = 0 := by
      rw [hlow_formula ρ τ, hlow_formula τ ρ]
      have hgs : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm x hx) b) a
      have hms : ∀ c d a b : Fin 4,
          pderiv4 c (pderiv4 d (fun z => g z a b)) x =
            pderiv4 c (pderiv4 d (fun z => g z b a)) x := by
        intro c d a b
        have hev : pderiv4 d (fun z => g z a b) =ᶠ[nhds x] pderiv4 d (fun z => g z b a) := by
          filter_upwards [hOpen.mem_nhds hx] with z hz
          exact pderiv4_metric_symm hOpen hSymm hz d a b
        exact pderiv4_congr_nhds hev c
      rw [hms μ τ ν ρ, hms μ ρ ν τ, hms ν τ μ ρ, hms ν ρ μ τ]
      have hquad_cancel :
          (∑ σ : Fin 4, ∑ lam : Fin 4, g x σ lam *
            (christoffel4 g x lam ν ρ * christoffel4 g x σ μ τ -
             christoffel4 g x lam μ ρ * christoffel4 g x σ ν τ)) +
          (∑ σ : Fin 4, ∑ lam : Fin 4, g x σ lam *
            (christoffel4 g x lam ν τ * christoffel4 g x σ μ ρ -
             christoffel4 g x lam μ τ * christoffel4 g x σ ν ρ)) = 0 := by
        have hswap :
            (∑ σ : Fin 4, ∑ lam : Fin 4, g x σ lam *
              (christoffel4 g x lam ν ρ * christoffel4 g x σ μ τ -
               christoffel4 g x lam μ ρ * christoffel4 g x σ ν τ)) =
            (∑ lam : Fin 4, ∑ σ : Fin 4, g x σ lam *
              (christoffel4 g x lam ν ρ * christoffel4 g x σ μ τ -
               christoffel4 g x lam μ ρ * christoffel4 g x σ ν τ)) := Finset.sum_comm
        rw [hswap, ← Finset.sum_add_distrib]
        convert Finset.sum_const_zero with a _
        rw [← Finset.sum_add_distrib]
        convert Finset.sum_const_zero with b _
        rw [hgs b a]
        ring
      linarith [hquad_cancel]
    linarith [hsum_zero]
  have hpair : ∀ τ ρ μ ν : Fin 4, riemannLow4 g x τ ρ μ ν = riemannLow4 g x μ ν τ ρ := by
    intro τ ρ μ ν
    have hbLow : ∀ a b c d : Fin 4,
        riemannLow4 g x a b c d + riemannLow4 g x a c d b + riemannLow4 g x a d b c = 0 := by
      intro a b c d
      unfold riemannLow4
      have hsum :
          (∑ σ : Fin 4, g x a σ * riemann4 g x σ b c d) +
          (∑ σ : Fin 4, g x a σ * riemann4 g x σ c d b) +
          (∑ σ : Fin 4, g x a σ * riemann4 g x σ d b c) =
          ∑ σ : Fin 4, g x a σ *
            (riemann4 g x σ b c d + riemann4 g x σ c d b + riemann4 g x σ d b c) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hsum]
      refine Finset.sum_eq_zero fun σ _ => by rw [hbianchi1 σ b c d, mul_zero]
    have e1 := hbLow τ ρ μ ν
    have e2 := hbLow ρ μ ν τ
    have e3 := hbLow μ ν τ ρ
    have e4 := hbLow ν τ ρ μ
    have s1 := hskew_first τ ρ μ ν
    have s2 := hskew_last ρ τ ν μ
    have s3 := hskew_first μ ν τ ρ
    have s4 := hskew_last ν μ ρ τ
    have s5 := hskew_first τ μ ν ρ
    have s6 := hskew_last μ τ ρ ν
    have s7 := hskew_first ρ ν τ μ
    have s8 := hskew_last ν ρ μ τ
    have s9 := hskew_first τ ν ρ μ
    have s10 := hskew_first ρ μ ν τ
    linarith
  exact ⟨hbianchi1, hskew_last, hskew_first, hpair⟩

lemma covDeriv13_4_riemann4_skew_last
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (c σ ρ μ ν : Fin 4) :
    covDeriv13_4 g (riemann4 g) x c σ ρ ν μ =
      -covDeriv13_4 g (riemann4 g) x c σ ρ μ ν := by
  have hΓ_sm : ∀ s a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a b) U :=
    fun s a b => contDiffOn_christoffel4 hOpen hg hdet s a b
  have hR_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z σ ρ μ ν) U := by
    unfold riemann4
    exact ((contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm σ ν ρ) μ).sub
      (contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm σ μ ρ) ν)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm σ μ lam).mul (hΓ_sm lam ν ρ)).sub ((hΓ_sm σ ν lam).mul (hΓ_sm lam μ ρ)))
  have hRd : DifferentiableAt ℝ (fun z => riemann4 g z σ ρ μ ν) x :=
    (hR_sm.contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hskew : ∀ s r a b : Fin 4, ∀ z : Vec4,
      riemann4 g z s r b a = -riemann4 g z s r a b := by
    intro s r a b z; unfold riemann4; simp only [Fin.sum_univ_four]; ring
  have hp : pderiv4 c (fun z => riemann4 g z σ ρ ν μ) x =
      -pderiv4 c (fun z => riemann4 g z σ ρ μ ν) x := by
    have hfn : (fun z => riemann4 g z σ ρ ν μ) = fun z => (-1 : ℝ) * riemann4 g z σ ρ μ ν := by
      ext z; linarith [hskew σ ρ μ ν z]
    rw [hfn, pderiv4_const_mul (-1 : ℝ) hRd c]
    ring
  unfold covDeriv13_4
  rw [hp]
  have hs1 : ∑ lam : Fin 4, christoffel4 g x σ c lam * riemann4 g x lam ρ ν μ =
      - ∑ lam : Fin 4, christoffel4 g x σ c lam * riemann4 g x lam ρ μ ν := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew lam ρ μ ν x]; ring
  have hs2 : ∑ lam : Fin 4, christoffel4 g x lam c ρ * riemann4 g x σ lam ν μ =
      - ∑ lam : Fin 4, christoffel4 g x lam c ρ * riemann4 g x σ lam μ ν := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew σ lam μ ν x]; ring
  have hs3 : ∑ lam : Fin 4, christoffel4 g x lam c ν * riemann4 g x σ ρ lam μ =
      - ∑ lam : Fin 4, christoffel4 g x lam c ν * riemann4 g x σ ρ μ lam := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew σ ρ μ lam x]; ring
  have hs4 : ∑ lam : Fin 4, christoffel4 g x lam c μ * riemann4 g x σ ρ ν lam =
      - ∑ lam : Fin 4, christoffel4 g x lam c μ * riemann4 g x σ ρ lam ν := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew σ ρ lam ν x]; ring
  linarith

/-- **Exact 4D Pure-Vacuum Curvature Divergence Vanishing (`0 sorry`)**:
In any smooth 4D pure-vacuum spacetime (`SatisfiesEinsteinVacuum4 g Ω`, `Ric(g) = 0`), every
trace-divergence of `riemann4 g` vanishes identically:
1. `∑ α : Fin 4, (∇_α R)^α_{ρμν} = 0`,
2. `∑ α, ∑ β, g^{βα} (∇_β R)^σ_{ρνα} = 0`, and
3. `∑ α, ∑ β, g^{βα} (∇_β R)^σ_{ραμ} = 0`. -/
theorem riemann4_divergence_eq_zero_of_einsteinVacuum
    {g : Sym2Field4} {Ω : Set Vec4}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    {x : Vec4} (hx : x ∈ Ω) :
    (∀ ρ μ ν : Fin 4, ∑ α : Fin 4, covDeriv13_4 g (riemann4 g) x α α ρ μ ν = 0) ∧
    (∀ σ ρ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      (g x)⁻¹ β α * covDeriv13_4 g (riemann4 g) x β σ ρ ν α = 0) ∧
    (∀ σ ρ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      (g x)⁻¹ β α * covDeriv13_4 g (riemann4 g) x β σ ρ α μ = 0) := by
  have hOpen := hVac.isOpen_domain
  have hg := hVac.smooth
  have hSymm : ∀ z ∈ Ω, (g z).IsSymm := fun z hz => (hVac.lorentzian z hz).isSymm
  have hdet : ∀ z ∈ Ω, (g z).det ≠ 0 := fun z hz => (hVac.lorentzian z hz).det_neg.ne
  have hΓ_sm : ∀ s a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a b) Ω :=
    fun s a b => contDiffOn_christoffel4 hOpen hg hdet s a b
  have hR_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z s r m n) Ω := by
    intro s r m n
    unfold riemann4
    exact ((contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm s n r) m).sub
      (contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm s m r) n)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm s m lam).mul (hΓ_sm lam n r)).sub ((hΓ_sm s n lam).mul (hΓ_sm lam m r)))
  have hdiv_up : ∀ y ∈ Ω, ∀ ρ μ ν : Fin 4,
      ∑ α : Fin 4, covDeriv13_4 g (riemann4 g) y α α ρ μ ν = 0 := by
    intro y hy ρ μ ν
    have hRd_y : ∀ s r m n : Fin 4, DifferentiableAt ℝ (fun z => riemann4 g z s r m n) y :=
      fun s r m n => ((hR_sm s r m n).contDiffAt (hOpen.mem_nhds hy)).differentiableAt (by simp)
    have hsum_bianchi :
        (∑ α : Fin 4, covDeriv13_4 g (riemann4 g) y α α ρ μ ν) +
        (∑ α : Fin 4, covDeriv13_4 g (riemann4 g) y μ α ρ ν α) +
        (∑ α : Fin 4, covDeriv13_4 g (riemann4 g) y ν α ρ α μ) = 0 := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun α _ =>
        riemann4_second_bianchi hOpen hg hSymm hdet hy α ρ α μ ν
    have hcov_ric : ∀ c a b : Fin 4,
        ∑ α : Fin 4, covDeriv13_4 g (riemann4 g) y c α a α b = 0 := by
      intro c a b
      unfold covDeriv13_4
      have hp_ric : ∑ α : Fin 4, pderiv4 c (fun z => riemann4 g z α a α b) y = 0 := by
        rw [← pderiv4_sum univ (fun α _ => hRd_y α a α b) c]
        have hev : (fun z => ∑ α : Fin 4, riemann4 g z α a α b) =ᶠ[nhds y] fun _ => (0 : ℝ) := by
          filter_upwards [hOpen.mem_nhds hy] with z hz
          exact hVac.ricci_zero z hz a b
        rw [pderiv4_congr_nhds hev c]; unfold pderiv4; simp
      have hric_y : ∀ p q : Fin 4, ∑ α : Fin 4, riemann4 g y α p α q = 0 :=
        fun p q => hVac.ricci_zero y hy p q
      have hsplit :
          ∑ α : Fin 4,
            (pderiv4 c (fun z => riemann4 g z α a α b) y +
             (∑ lam : Fin 4, christoffel4 g y α c lam * riemann4 g y lam a α b) -
             (∑ lam : Fin 4, christoffel4 g y lam c a * riemann4 g y α lam α b) -
             (∑ lam : Fin 4, christoffel4 g y lam c α * riemann4 g y α a lam b) -
             (∑ lam : Fin 4, christoffel4 g y lam c b * riemann4 g y α a α lam)) =
          (∑ α : Fin 4, pderiv4 c (fun z => riemann4 g z α a α b) y) -
          (∑ lam : Fin 4, christoffel4 g y lam c a * (∑ α : Fin 4, riemann4 g y α lam α b)) -
          (∑ lam : Fin 4, christoffel4 g y lam c b * (∑ α : Fin 4, riemann4 g y α a α lam)) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hsplit, hp_ric]
      simp_rw [hric_y, mul_zero]
      simp
    have hcov_ric_skew :
        ∑ α : Fin 4, covDeriv13_4 g (riemann4 g) y μ α ρ ν α =
          - ∑ α : Fin 4, covDeriv13_4 g (riemann4 g) y μ α ρ α ν := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ =>
        covDeriv13_4_riemann4_skew_last hOpen hg hdet hy μ α ρ α ν
    rw [hcov_ric ν ρ μ, hcov_ric_skew, hcov_ric μ ρ ν] at hsum_bianchi
    linarith
  have hdiv_3 : ∀ σ ρ μ : Fin 4,
      ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * covDeriv13_4 g (riemann4 g) x β σ ρ α μ = 0 := by
    intro σ ρ μ
    have hlow_τ : ∀ τ : Fin 4,
        ∑ s : Fin 4, g x τ s *
          (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * covDeriv13_4 g (riemann4 g) x β s ρ α μ) = 0 := by
      intro τ
      have hgd : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => g z p q) x := fun p q =>
        ((hg p q).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
      have hRd : ∀ s r m n : Fin 4, DifferentiableAt ℝ (fun z => riemann4 g z s r m n) x :=
        fun s r m n => ((hR_sm s r m n).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
      have hcov_low_pair : ∀ β α : Fin 4,
          ∑ s : Fin 4, g x τ s * covDeriv13_4 g (riemann4 g) x β s ρ α μ =
            ∑ s : Fin 4, g x α s * covDeriv13_4 g (riemann4 g) x β s μ τ ρ := by
        intro β α
        have hpair_ev : (fun z => riemannLow4 g z τ ρ α μ) =ᶠ[nhds x]
            fun z => riemannLow4 g z α μ τ ρ := by
          filter_upwards [hOpen.mem_nhds hx] with z hz
          exact (riemann4_algebraic_symmetries hOpen hg hSymm hdet hz).2.2.2 τ ρ α μ
        have hp_pair := pderiv4_congr_nhds hpair_ev β
        have hcov_low_expand : ∀ (a b c d : Fin 4),
            ∑ s : Fin 4, g x a s * covDeriv13_4 g (riemann4 g) x β s b c d =
              pderiv4 β (fun z => riemannLow4 g z a b c d) x -
              (∑ lam : Fin 4, christoffel4 g x lam β a * riemannLow4 g x lam b c d) -
              (∑ lam : Fin 4, christoffel4 g x lam β b * riemannLow4 g x a lam c d) -
              (∑ lam : Fin 4, christoffel4 g x lam β c * riemannLow4 g x a b lam d) -
              (∑ lam : Fin 4, christoffel4 g x lam β d * riemannLow4 g x a b c lam) := by
          intro a b c d
          unfold covDeriv13_4 riemannLow4
          have hp_prod :
              pderiv4 β (fun z => ∑ s : Fin 4, g z a s * riemann4 g z s b c d) x =
                (∑ s : Fin 4, pderiv4 β (fun z => g z a s) x * riemann4 g x s b c d) +
                (∑ s : Fin 4, g x a s * pderiv4 β (fun z => riemann4 g z s b c d) x) := by
            rw [pderiv4_sum univ (f := fun s z => g z a s * riemann4 g z s b c d)
              (fun s _ => (hgd a s).fun_mul (hRd s b c d)) β, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s _ => pderiv4_mul (hgd a s) (hRd s b c d) β
          have hdg : ∀ s : Fin 4,
              pderiv4 β (fun z => g z a s) x =
                (∑ lam : Fin 4, christoffel4 g x lam β a * g x lam s) +
                (∑ lam : Fin 4, christoffel4 g x lam β s * g x a lam) := by
            intro s
            have h0 := covDerivSym2_4_metric_eq_zero hOpen hSymm hdet hx β a s
            unfold covDerivSym2_4 at h0
            linarith
          rw [hp_prod]
          simp_rw [hdg]
          simp only [Fin.sum_univ_four]; ring
        rw [hcov_low_expand τ ρ α μ, hcov_low_expand α μ τ ρ, hp_pair]
        have hp_pt : ∀ p q r s : Fin 4, riemannLow4 g x p q r s = riemannLow4 g x r s p q :=
          fun p q r s => (riemann4_algebraic_symmetries hOpen hg hSymm hdet hx).2.2.2 p q r s
        simp_rw [hp_pt τ ρ _ _, hp_pt τ _ α μ, hp_pt _ ρ α μ]
        ring
      have hex :
          ∑ s : Fin 4, g x τ s *
            (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * covDeriv13_4 g (riemann4 g) x β s ρ α μ) =
          ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
            (∑ s : Fin 4, g x τ s * covDeriv13_4 g (riemann4 g) x β s ρ α μ) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hex]
      simp_rw [hcov_low_pair]
      have hinv_l : (g x)⁻¹ * g x = 1 :=
        Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
      have hcoll :
          ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
            (∑ s : Fin 4, g x α s * covDeriv13_4 g (riemann4 g) x β s μ τ ρ) =
          ∑ β : Fin 4, ∑ s : Fin 4, ((g x)⁻¹ * g x) β s *
            covDeriv13_4 g (riemann4 g) x β s μ τ ρ := by
        simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      rw [hcoll, hinv_l]
      have hone :
          ∑ β : Fin 4, ∑ s : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) β s *
            covDeriv13_4 g (riemann4 g) x β s μ τ ρ =
          ∑ β : Fin 4, covDeriv13_4 g (riemann4 g) x β β μ τ ρ := by
        simp [Matrix.one_apply]
      rw [hone, hdiv_up x hx μ τ ρ]
    have hinv_l : (g x)⁻¹ * g x = 1 :=
      Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
    calc ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * covDeriv13_4 g (riemann4 g) x β σ ρ α μ
        = ∑ s : Fin 4, ((g x)⁻¹ * g x) σ s *
            (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * covDeriv13_4 g (riemann4 g) x β s ρ α μ) := by
            rw [hinv_l]; simp [Matrix.one_apply]
      _ = ∑ τ : Fin 4, (g x)⁻¹ σ τ *
            (∑ s : Fin 4, g x τ s *
              (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * covDeriv13_4 g (riemann4 g) x β s ρ α μ)) := by
            simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      _ = 0 := by simp_rw [hlow_τ, mul_zero]; simp
  have hdiv_4 : ∀ σ ρ ν : Fin 4,
      ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * covDeriv13_4 g (riemann4 g) x β σ ρ ν α = 0 := by
    intro σ ρ ν
    have hcov_skew : ∀ β α : Fin 4,
        covDeriv13_4 g (riemann4 g) x β σ ρ ν α = -covDeriv13_4 g (riemann4 g) x β σ ρ α ν :=
      fun β α => covDeriv13_4_riemann4_skew_last hOpen hg hdet hx β σ ρ α ν
    simp_rw [hcov_skew]
    have hneg :
        ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * (-covDeriv13_4 g (riemann4 g) x β σ ρ α ν) =
          - ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * covDeriv13_4 g (riemann4 g) x β σ ρ α ν := by
      simp only [Fin.sum_univ_four]; ring
    rw [hneg, hdiv_3 σ ρ ν, neg_zero]
  exact ⟨hdiv_up x hx, hdiv_4, hdiv_3⟩

/-- **Exact Ricci Commutator Identity for `(1, 3)` Curvature-Type Tensors (`0 sorry`)**:
For any smooth symmetric nonsingular 4D metric `g` and smooth `(1, 3)` tensor `T` on an open set `U`,
`((∇_β ∇_μ - ∇_μ ∇_β) T)^σ_{ρ a b} = R^σ_{λ β μ} T^λ_{ρ a b} - R^λ_{ρ β μ} T^σ_{λ a b} - R^λ_{a β μ} T^σ_{ρ λ b} - R^λ_{b β μ} T^σ_{ρ a λ}`. -/
theorem covDeriv2_13_ricci_comm
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    {T : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hT : ∀ s r a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T z s r a b) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (β μ σ ρ a b : Fin 4) :
    covDeriv14_4 g (covDeriv13_4 g T) x β μ σ ρ a b -
    covDeriv14_4 g (covDeriv13_4 g T) x μ β σ ρ a b =
      (∑ lam : Fin 4, riemann4 g x σ lam β μ * T x lam ρ a b) -
      (∑ lam : Fin 4, riemann4 g x lam ρ β μ * T x σ lam a b) -
      (∑ lam : Fin 4, riemann4 g x lam a β μ * T x σ ρ lam b) -
      (∑ lam : Fin 4, riemann4 g x lam b β μ * T x σ ρ a lam) := by
  have hΓ_sm : ∀ s p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s p q) U :=
    fun s p q => contDiffOn_christoffel4 hOpen hg hdet s p q
  have hΓd : ∀ s p q : Fin 4, DifferentiableAt ℝ (fun z => christoffel4 g z s p q) x := fun s p q =>
    ((hΓ_sm s p q).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hTd : ∀ s r p q : Fin 4, DifferentiableAt ℝ (fun z => T z s r p q) x := fun s r p q =>
    ((hT s r p q).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hpTd : ∀ c s r p q : Fin 4, DifferentiableAt ℝ (pderiv4 c (fun z => T z s r p q)) x :=
    fun c s r p q =>
      ((contDiffOn_pderiv4_of_isOpen hOpen (hT s r p q) c).contDiffAt
        (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hd_cov : ∀ d c : Fin 4,
      pderiv4 d (fun z => covDeriv13_4 g T z c σ ρ a b) x =
        pderiv4 d (pderiv4 c (fun z => T z σ ρ a b)) x +
        (∑ lam : Fin 4, (pderiv4 d (fun z => christoffel4 g z σ c lam) x * T x lam ρ a b +
          christoffel4 g x σ c lam * pderiv4 d (fun z => T z lam ρ a b) x)) -
        (∑ lam : Fin 4, (pderiv4 d (fun z => christoffel4 g z lam c ρ) x * T x σ lam a b +
          christoffel4 g x lam c ρ * pderiv4 d (fun z => T z σ lam a b) x)) -
        (∑ lam : Fin 4, (pderiv4 d (fun z => christoffel4 g z lam c a) x * T x σ ρ lam b +
          christoffel4 g x lam c a * pderiv4 d (fun z => T z σ ρ lam b) x)) -
        (∑ lam : Fin 4, (pderiv4 d (fun z => christoffel4 g z lam c b) x * T x σ ρ a lam +
          christoffel4 g x lam c b * pderiv4 d (fun z => T z σ ρ a lam) x)) := by
    intro d c
    unfold covDeriv13_4
    have hs1 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z σ c lam * T z lam ρ a b) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd σ c lam).fun_mul (hTd lam ρ a b)
    have hs2 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam c ρ * T z σ lam a b) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam c ρ).fun_mul (hTd σ lam a b)
    have hs3 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam c a * T z σ ρ lam b) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam c a).fun_mul (hTd σ ρ lam b)
    have hs4 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam c b * T z σ ρ a lam) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam c b).fun_mul (hTd σ ρ a lam)
    rw [pderiv4_sub ((((hpTd c σ ρ a b).fun_add hs1).fun_sub hs2).fun_sub hs3) hs4 d,
        pderiv4_sub (((hpTd c σ ρ a b).fun_add hs1).fun_sub hs2) hs3 d,
        pderiv4_sub ((hpTd c σ ρ a b).fun_add hs1) hs2 d,
        pderiv4_add_loc (hpTd c σ ρ a b) hs1 d,
        pderiv4_sum univ (f := fun lam z => christoffel4 g z σ c lam * T z lam ρ a b)
          (fun lam _ => (hΓd σ c lam).fun_mul (hTd lam ρ a b)) d,
        pderiv4_sum univ (f := fun lam z => christoffel4 g z lam c ρ * T z σ lam a b)
          (fun lam _ => (hΓd lam c ρ).fun_mul (hTd σ lam a b)) d,
        pderiv4_sum univ (f := fun lam z => christoffel4 g z lam c a * T z σ ρ lam b)
          (fun lam _ => (hΓd lam c a).fun_mul (hTd σ ρ lam b)) d,
        pderiv4_sum univ (f := fun lam z => christoffel4 g z lam c b * T z σ ρ a lam)
          (fun lam _ => (hΓd lam c b).fun_mul (hTd σ ρ a lam)) d]
    congr 1
    · congr 1
      · congr 1
        · congr 1
          refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd σ c lam) (hTd lam ρ a b) d
        · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd lam c ρ) (hTd σ lam a b) d
      · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd lam c a) (hTd σ ρ lam b) d
    · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd lam c b) (hTd σ ρ a lam) d
  unfold covDeriv14_4
  have htor :
      (∑ lam : Fin 4, christoffel4 g x lam β μ * covDeriv13_4 g T x lam σ ρ a b) =
      (∑ lam : Fin 4, christoffel4 g x lam μ β * covDeriv13_4 g T x lam σ ρ a b) := by
    refine Finset.sum_congr rfl fun lam _ => by
      rw [christoffel4_symm hOpen hSymm hx lam β μ]
  rw [htor, hd_cov β μ, hd_cov μ β,
      pderiv4_comm_of_contDiffOn hOpen (hT σ ρ a b) hx β μ]
  unfold covDeriv13_4 riemann4
  simp only [Fin.sum_univ_four]
  ring

private lemma sum_inv_metric_covDeriv14_last_eq_zero
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    {S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hS_sm : ∀ a s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S z a s r m n) U)
    (hdiv : ∀ z ∈ U, ∀ s r m : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, (g z)⁻¹ β α * S z β s r m α = 0)
    {x : Vec4} (hx : x ∈ U) (c σ ρ ν : Fin 4) :
    ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * covDeriv14_4 g S x c β σ ρ ν α = 0 := by
  have hgid : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => (g z)⁻¹ p q) x := fun p q =>
    ((contDiffOn_matrix4_inv hg hdet p q).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hSd : ∀ a s r m n : Fin 4, DifferentiableAt ℝ (fun z => S z a s r m n) x := fun a s r m n =>
    ((hS_sm a s r m n).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hev : (fun z => ∑ α : Fin 4, ∑ β : Fin 4, (g z)⁻¹ β α * S z β σ ρ ν α) =ᶠ[nhds x]
      fun _ => (0 : ℝ) := by
    filter_upwards [hOpen.mem_nhds hx] with z hz
    exact hdiv z hz σ ρ ν
  have hd0 : pderiv4 c (fun z => ∑ α : Fin 4, ∑ β : Fin 4, (g z)⁻¹ β α * S z β σ ρ ν α) x = 0 := by
    rw [pderiv4_congr_nhds hev c]; unfold pderiv4; simp
  rw [pderiv4_sum univ (f := fun α z => ∑ β : Fin 4, (g z)⁻¹ β α * S z β σ ρ ν α)
    (fun α _ => DifferentiableAt.fun_sum fun β _ => (hgid β α).fun_mul (hSd β σ ρ ν α)) c] at hd0
  have hd_inner :
      (∑ α : Fin 4, pderiv4 c (fun z => ∑ β : Fin 4, (g z)⁻¹ β α * S z β σ ρ ν α) x) =
      (∑ α : Fin 4, ∑ β : Fin 4, pderiv4 c (fun z => (g z)⁻¹ β α) x * S x β σ ρ ν α) +
      (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * pderiv4 c (fun z => S z β σ ρ ν α) x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pderiv4_sum univ (f := fun β z => (g z)⁻¹ β α * S z β σ ρ ν α)
      (fun β _ => (hgid β α).fun_mul (hSd β σ ρ ν α)) c, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => pderiv4_mul (hgid β α) (hSd β σ ρ ν α) c
  rw [hd_inner] at hd0
  simp_rw [pderiv4_inv_metric4_eq hOpen hg hSymm hdet hx c] at hd0
  unfold covDeriv14_4
  have hdiv_s : ∀ lam : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * S x β lam ρ ν α = 0 :=
    fun lam => hdiv x hx lam ρ ν
  have hdiv_r : ∀ lam : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * S x β σ lam ν α = 0 :=
    fun lam => hdiv x hx σ lam ν
  have hdiv_m : ∀ lam : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * S x β σ ρ lam α = 0 :=
    fun lam => hdiv x hx σ ρ lam
  have hsplit :
      ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
        (pderiv4 c (fun z => S z β σ ρ ν α) x +
         (∑ lam : Fin 4, christoffel4 g x σ c lam * S x β lam ρ ν α) -
         (∑ lam : Fin 4, christoffel4 g x lam c β * S x lam σ ρ ν α) -
         (∑ lam : Fin 4, christoffel4 g x lam c ρ * S x β σ lam ν α) -
         (∑ lam : Fin 4, christoffel4 g x lam c ν * S x β σ ρ lam α) -
         (∑ lam : Fin 4, christoffel4 g x lam c α * S x β σ ρ ν lam)) =
      ((∑ α : Fin 4, ∑ β : Fin 4,
          (-(∑ lam : Fin 4, christoffel4 g x β c lam * (g x)⁻¹ lam α) -
            (∑ lam : Fin 4, christoffel4 g x α c lam * (g x)⁻¹ β lam)) * S x β σ ρ ν α) +
       (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * pderiv4 c (fun z => S z β σ ρ ν α) x)) +
      (∑ lam : Fin 4, christoffel4 g x σ c lam *
        (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * S x β lam ρ ν α)) -
      (∑ lam : Fin 4, christoffel4 g x lam c ρ *
        (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * S x β σ lam ν α)) -
      (∑ lam : Fin 4, christoffel4 g x lam c ν *
        (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * S x β σ ρ lam α)) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hsplit, hd0]
  simp_rw [hdiv_s, hdiv_r, hdiv_m, mul_zero]
  simp

private lemma covDeriv14_4_skew_last
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    {S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hS_sm : ∀ a s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S z a s r m n) U)
    (hskew : ∀ z ∈ U, ∀ a s r m n : Fin 4, S z a s r n m = -S z a s r m n)
    {x : Vec4} (hx : x ∈ U) (β α σ ρ μ ν : Fin 4) :
    covDeriv14_4 g S x β α σ ρ ν μ = -covDeriv14_4 g S x β α σ ρ μ ν := by
  have hSd : DifferentiableAt ℝ (fun z => S z α σ ρ μ ν) x :=
    ((hS_sm α σ ρ μ ν).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hp : pderiv4 β (fun z => S z α σ ρ ν μ) x = -pderiv4 β (fun z => S z α σ ρ μ ν) x := by
    have hev : (fun z => S z α σ ρ ν μ) =ᶠ[nhds x] fun z => (-1 : ℝ) * S z α σ ρ μ ν := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      linarith [hskew z hz α σ ρ μ ν]
    rw [pderiv4_congr_nhds hev β, pderiv4_const_mul (-1 : ℝ) hSd β]
    ring
  unfold covDeriv14_4
  rw [hp]
  have hs1 : ∑ lam : Fin 4, christoffel4 g x σ β lam * S x α lam ρ ν μ =
      - ∑ lam : Fin 4, christoffel4 g x σ β lam * S x α lam ρ μ ν := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew x hx α lam ρ μ ν]; ring
  have hs2 : ∑ lam : Fin 4, christoffel4 g x lam β α * S x lam σ ρ ν μ =
      - ∑ lam : Fin 4, christoffel4 g x lam β α * S x lam σ ρ μ ν := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew x hx lam σ ρ μ ν]; ring
  have hs3 : ∑ lam : Fin 4, christoffel4 g x lam β ρ * S x α σ lam ν μ =
      - ∑ lam : Fin 4, christoffel4 g x lam β ρ * S x α σ lam μ ν := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew x hx α σ lam μ ν]; ring
  have hs4 : ∑ lam : Fin 4, christoffel4 g x lam β ν * S x α σ ρ lam μ =
      - ∑ lam : Fin 4, christoffel4 g x lam β ν * S x α σ ρ μ lam := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew x hx α σ ρ μ lam]; ring
  have hs5 : ∑ lam : Fin 4, christoffel4 g x lam β μ * S x α σ ρ ν lam =
      - ∑ lam : Fin 4, christoffel4 g x lam β μ * S x α σ ρ lam ν := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew x hx α σ ρ lam ν]; ring
  linarith

/-- **Exact 4D Pure-Vacuum Penrose–Eddington Geometric Curvature Wave Equation (`0 sorry`)**
(Penrose 1960; Ionescu–Klainerman `arXiv:1108.3575`, §2):
In any smooth 4D pure-vacuum spacetime (`SatisfiesEinsteinVacuum4 g Ω`, `Ric(g) = 0`), the
covariant geometric wave operator `(□_g Riem)^σ_{ρμν} = ∑_{α, β} g^{βα} (∇_β ∇_α R)^σ_{ρμν}` equals
an explicit purely algebraic quadratic curvature tensor `Riem * Riem` with zero curvature
derivatives on the right-hand side. -/
theorem penrose_einstein_vacuum_riemann_wave_equation
    {g : Sym2Field4} {Ω : Set Vec4}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    {x : Vec4} (hx : x ∈ Ω) (σ ρ μ ν : Fin 4) :
    ∑ α : Fin 4, ∑ β : Fin 4,
        (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν =
      - ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
        (((∑ lam : Fin 4, riemann4 g x σ lam β μ * riemann4 g x lam ρ ν α) -
          (∑ lam : Fin 4, riemann4 g x lam ρ β μ * riemann4 g x σ lam ν α) -
          (∑ lam : Fin 4, riemann4 g x lam ν β μ * riemann4 g x σ ρ lam α) -
          (∑ lam : Fin 4, riemann4 g x lam α β μ * riemann4 g x σ ρ ν lam)) +
         ((∑ lam : Fin 4, riemann4 g x σ lam β ν * riemann4 g x lam ρ α μ) -
          (∑ lam : Fin 4, riemann4 g x lam ρ β ν * riemann4 g x σ lam α μ) -
          (∑ lam : Fin 4, riemann4 g x lam α β ν * riemann4 g x σ ρ lam μ) -
          (∑ lam : Fin 4, riemann4 g x lam μ β ν * riemann4 g x σ ρ α lam))) := by
  have hOpen := hVac.isOpen_domain
  have hg := hVac.smooth
  have hSymm : ∀ z ∈ Ω, (g z).IsSymm := fun z hz => (hVac.lorentzian z hz).isSymm
  have hdet : ∀ z ∈ Ω, (g z).det ≠ 0 := fun z hz => (hVac.lorentzian z hz).det_neg.ne
  have hΓ_sm : ∀ s a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a b) Ω :=
    fun s a b => contDiffOn_christoffel4 hOpen hg hdet s a b
  have hR_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z s r m n) Ω := by
    intro s r m n
    unfold riemann4
    exact ((contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm s n r) m).sub
      (contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm s m r) n)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm s m lam).mul (hΓ_sm lam n r)).sub ((hΓ_sm s n lam).mul (hΓ_sm lam m r)))
  have hcovR_sm : ∀ a s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv13_4 g (riemann4 g) z a s r m n) Ω := by
    intro a s r m n
    unfold covDeriv13_4
    exact ((((contDiffOn_pderiv4_of_isOpen hOpen (hR_sm s r m n) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hR_sm lam r m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a r).mul (hR_sm s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a m).mul (hR_sm s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a n).mul (hR_sm s r m lam))
  -- Differentiate second Bianchi covariantly along β at x
  have hcov_bianchi : ∀ β α : Fin 4,
      covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
      covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β μ σ ρ ν α +
      covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β ν σ ρ α μ = 0 := by
    intro β α
    have hSd : ∀ a s r m n : Fin 4,
        DifferentiableAt ℝ (fun z => covDeriv13_4 g (riemann4 g) z a s r m n) x :=
      fun a s r m n => ((hcovR_sm a s r m n).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
    have hev : (fun z =>
        covDeriv13_4 g (riemann4 g) z α σ ρ μ ν +
        covDeriv13_4 g (riemann4 g) z μ σ ρ ν α +
        covDeriv13_4 g (riemann4 g) z ν σ ρ α μ) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact riemann4_second_bianchi hOpen hg hSymm hdet hz σ ρ α μ ν
    have hp0 : pderiv4 β (fun z =>
        covDeriv13_4 g (riemann4 g) z α σ ρ μ ν +
        covDeriv13_4 g (riemann4 g) z μ σ ρ ν α +
        covDeriv13_4 g (riemann4 g) z ν σ ρ α μ) x = 0 := by
      rw [pderiv4_congr_nhds hev β]; unfold pderiv4; simp
    rw [pderiv4_add_loc ((hSd α σ ρ μ ν).fun_add (hSd μ σ ρ ν α)) (hSd ν σ ρ α μ) β,
        pderiv4_add_loc (hSd α σ ρ μ ν) (hSd μ σ ρ ν α) β] at hp0
    have hb_s : ∀ lam : Fin 4,
        covDeriv13_4 g (riemann4 g) x α lam ρ μ ν +
        covDeriv13_4 g (riemann4 g) x μ lam ρ ν α +
        covDeriv13_4 g (riemann4 g) x ν lam ρ α μ = 0 :=
      fun lam => riemann4_second_bianchi hOpen hg hSymm hdet hx lam ρ α μ ν
    have hb_r : ∀ lam : Fin 4,
        covDeriv13_4 g (riemann4 g) x α σ lam μ ν +
        covDeriv13_4 g (riemann4 g) x μ σ lam ν α +
        covDeriv13_4 g (riemann4 g) x ν σ lam α μ = 0 :=
      fun lam => riemann4_second_bianchi hOpen hg hSymm hdet hx σ lam α μ ν
    have hb_1 : ∀ lam : Fin 4,
        covDeriv13_4 g (riemann4 g) x lam σ ρ μ ν +
        covDeriv13_4 g (riemann4 g) x μ σ ρ ν lam +
        covDeriv13_4 g (riemann4 g) x ν σ ρ lam μ = 0 :=
      fun lam => riemann4_second_bianchi hOpen hg hSymm hdet hx σ ρ lam μ ν
    have hb_2 : ∀ lam : Fin 4,
        covDeriv13_4 g (riemann4 g) x α σ ρ lam ν +
        covDeriv13_4 g (riemann4 g) x lam σ ρ ν α +
        covDeriv13_4 g (riemann4 g) x ν σ ρ α lam = 0 :=
      fun lam => riemann4_second_bianchi hOpen hg hSymm hdet hx σ ρ α lam ν
    have hb_3 : ∀ lam : Fin 4,
        covDeriv13_4 g (riemann4 g) x α σ ρ μ lam +
        covDeriv13_4 g (riemann4 g) x μ σ ρ lam α +
        covDeriv13_4 g (riemann4 g) x lam σ ρ α μ = 0 :=
      fun lam => riemann4_second_bianchi hOpen hg hSymm hdet hx σ ρ α μ lam
    unfold covDeriv14_4
    have hsplit :
        (pderiv4 β (fun z => covDeriv13_4 g (riemann4 g) z α σ ρ μ ν) x +
         (∑ lam : Fin 4, christoffel4 g x σ β lam * covDeriv13_4 g (riemann4 g) x α lam ρ μ ν) -
         (∑ lam : Fin 4, christoffel4 g x lam β α * covDeriv13_4 g (riemann4 g) x lam σ ρ μ ν) -
         (∑ lam : Fin 4, christoffel4 g x lam β ρ * covDeriv13_4 g (riemann4 g) x α σ lam μ ν) -
         (∑ lam : Fin 4, christoffel4 g x lam β μ * covDeriv13_4 g (riemann4 g) x α σ ρ lam ν) -
         (∑ lam : Fin 4, christoffel4 g x lam β ν * covDeriv13_4 g (riemann4 g) x α σ ρ μ lam)) +
        (pderiv4 β (fun z => covDeriv13_4 g (riemann4 g) z μ σ ρ ν α) x +
         (∑ lam : Fin 4, christoffel4 g x σ β lam * covDeriv13_4 g (riemann4 g) x μ lam ρ ν α) -
         (∑ lam : Fin 4, christoffel4 g x lam β μ * covDeriv13_4 g (riemann4 g) x lam σ ρ ν α) -
         (∑ lam : Fin 4, christoffel4 g x lam β ρ * covDeriv13_4 g (riemann4 g) x μ σ lam ν α) -
         (∑ lam : Fin 4, christoffel4 g x lam β ν * covDeriv13_4 g (riemann4 g) x μ σ ρ lam α) -
         (∑ lam : Fin 4, christoffel4 g x lam β α * covDeriv13_4 g (riemann4 g) x μ σ ρ ν lam)) +
        (pderiv4 β (fun z => covDeriv13_4 g (riemann4 g) z ν σ ρ α μ) x +
         (∑ lam : Fin 4, christoffel4 g x σ β lam * covDeriv13_4 g (riemann4 g) x ν lam ρ α μ) -
         (∑ lam : Fin 4, christoffel4 g x lam β ν * covDeriv13_4 g (riemann4 g) x lam σ ρ α μ) -
         (∑ lam : Fin 4, christoffel4 g x lam β ρ * covDeriv13_4 g (riemann4 g) x ν σ lam α μ) -
         (∑ lam : Fin 4, christoffel4 g x lam β α * covDeriv13_4 g (riemann4 g) x ν σ ρ lam μ) -
         (∑ lam : Fin 4, christoffel4 g x lam β μ * covDeriv13_4 g (riemann4 g) x ν σ ρ α lam)) =
        (pderiv4 β (fun z => covDeriv13_4 g (riemann4 g) z α σ ρ μ ν) x +
         pderiv4 β (fun z => covDeriv13_4 g (riemann4 g) z μ σ ρ ν α) x +
         pderiv4 β (fun z => covDeriv13_4 g (riemann4 g) z ν σ ρ α μ) x) +
        (∑ lam : Fin 4, christoffel4 g x σ β lam *
          (covDeriv13_4 g (riemann4 g) x α lam ρ μ ν +
           covDeriv13_4 g (riemann4 g) x μ lam ρ ν α +
           covDeriv13_4 g (riemann4 g) x ν lam ρ α μ)) -
        (∑ lam : Fin 4, christoffel4 g x lam β ρ *
          (covDeriv13_4 g (riemann4 g) x α σ lam μ ν +
           covDeriv13_4 g (riemann4 g) x μ σ lam ν α +
           covDeriv13_4 g (riemann4 g) x ν σ lam α μ)) -
        (∑ lam : Fin 4, christoffel4 g x lam β α *
          (covDeriv13_4 g (riemann4 g) x lam σ ρ μ ν +
           covDeriv13_4 g (riemann4 g) x μ σ ρ ν lam +
           covDeriv13_4 g (riemann4 g) x ν σ ρ lam μ)) -
        (∑ lam : Fin 4, christoffel4 g x lam β μ *
          (covDeriv13_4 g (riemann4 g) x α σ ρ lam ν +
           covDeriv13_4 g (riemann4 g) x lam σ ρ ν α +
           covDeriv13_4 g (riemann4 g) x ν σ ρ α lam)) -
        (∑ lam : Fin 4, christoffel4 g x lam β ν *
          (covDeriv13_4 g (riemann4 g) x α σ ρ μ lam +
           covDeriv13_4 g (riemann4 g) x μ σ ρ lam α +
           covDeriv13_4 g (riemann4 g) x lam σ ρ α μ)) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hsplit, hp0]
    simp_rw [hb_s, hb_r, hb_1, hb_2, hb_3, mul_zero]
    simp
  have hdiv_zero1 :
      ∑ α : Fin 4, ∑ β : Fin 4,
        (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x μ β σ ρ ν α = 0 :=
    sum_inv_metric_covDeriv14_last_eq_zero hOpen hg hSymm hdet hcovR_sm
      (fun z hz => (riemann4_divergence_eq_zero_of_einsteinVacuum hVac hz).2.1) hx μ σ ρ ν
  have hdiv_zero2 :
      ∑ α : Fin 4, ∑ β : Fin 4,
        (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x ν β σ ρ α μ = 0 := by
    have hsk : ∀ β α : Fin 4,
        covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x ν β σ ρ α μ =
          -covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x ν β σ ρ μ α :=
      fun β α => covDeriv14_4_skew_last hOpen hcovR_sm
        (fun z hz a s r m n => covDeriv13_4_riemann4_skew_last hOpen hg hdet hz a s r m n)
        hx ν β σ ρ μ α
    simp_rw [hsk]
    have hneg :
        ∑ α : Fin 4, ∑ β : Fin 4,
          (g x)⁻¹ β α * (-covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x ν β σ ρ μ α) =
        - ∑ α : Fin 4, ∑ β : Fin 4,
          (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x ν β σ ρ μ α := by
      simp only [Fin.sum_univ_four]; ring
    rw [hneg,
        sum_inv_metric_covDeriv14_last_eq_zero hOpen hg hSymm hdet hcovR_sm
          (fun z hz => (riemann4_divergence_eq_zero_of_einsteinVacuum hVac hz).2.1) hx ν σ ρ μ,
        neg_zero]
  have hcomm1 : ∀ β α : Fin 4,
      covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β μ σ ρ ν α =
        covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x μ β σ ρ ν α +
        ((∑ lam : Fin 4, riemann4 g x σ lam β μ * riemann4 g x lam ρ ν α) -
         (∑ lam : Fin 4, riemann4 g x lam ρ β μ * riemann4 g x σ lam ν α) -
         (∑ lam : Fin 4, riemann4 g x lam ν β μ * riemann4 g x σ ρ lam α) -
         (∑ lam : Fin 4, riemann4 g x lam α β μ * riemann4 g x σ ρ ν lam)) := by
    intro β α
    linarith [covDeriv2_13_ricci_comm hOpen hg hR_sm hSymm hdet hx β μ σ ρ ν α]
  have hcomm2 : ∀ β α : Fin 4,
      covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β ν σ ρ α μ =
        covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x ν β σ ρ α μ +
        ((∑ lam : Fin 4, riemann4 g x σ lam β ν * riemann4 g x lam ρ α μ) -
         (∑ lam : Fin 4, riemann4 g x lam ρ β ν * riemann4 g x σ lam α μ) -
         (∑ lam : Fin 4, riemann4 g x lam α β ν * riemann4 g x σ ρ lam μ) -
         (∑ lam : Fin 4, riemann4 g x lam μ β ν * riemann4 g x σ ρ α lam)) := by
    intro β α
    linarith [covDeriv2_13_ricci_comm hOpen hg hR_sm hSymm hdet hx β ν σ ρ α μ]
  have htot :
      ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
        (covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
         covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β μ σ ρ ν α +
         covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β ν σ ρ α μ) = 0 := by
    simp_rw [hcov_bianchi, mul_zero]; simp
  simp_rw [hcomm1, hcomm2] at htot
  have hsplit_tot :
      ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
        (covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
         (covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x μ β σ ρ ν α +
          ((∑ lam : Fin 4, riemann4 g x σ lam β μ * riemann4 g x lam ρ ν α) -
           (∑ lam : Fin 4, riemann4 g x lam ρ β μ * riemann4 g x σ lam ν α) -
           (∑ lam : Fin 4, riemann4 g x lam ν β μ * riemann4 g x σ ρ lam α) -
           (∑ lam : Fin 4, riemann4 g x lam α β μ * riemann4 g x σ ρ ν lam))) +
         (covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x ν β σ ρ α μ +
          ((∑ lam : Fin 4, riemann4 g x σ lam β ν * riemann4 g x lam ρ α μ) -
           (∑ lam : Fin 4, riemann4 g x lam ρ β ν * riemann4 g x σ lam α μ) -
           (∑ lam : Fin 4, riemann4 g x lam α β ν * riemann4 g x σ ρ lam μ) -
           (∑ lam : Fin 4, riemann4 g x lam μ β ν * riemann4 g x σ ρ α lam)))) =
      (∑ α : Fin 4, ∑ β : Fin 4,
        (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν) +
      (∑ α : Fin 4, ∑ β : Fin 4,
        (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x μ β σ ρ ν α) +
      (∑ α : Fin 4, ∑ β : Fin 4,
        (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x ν β σ ρ α μ) +
      (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
        (((∑ lam : Fin 4, riemann4 g x σ lam β μ * riemann4 g x lam ρ ν α) -
          (∑ lam : Fin 4, riemann4 g x lam ρ β μ * riemann4 g x σ lam ν α) -
          (∑ lam : Fin 4, riemann4 g x lam ν β μ * riemann4 g x σ ρ lam α) -
          (∑ lam : Fin 4, riemann4 g x lam α β μ * riemann4 g x σ ρ ν lam)) +
         ((∑ lam : Fin 4, riemann4 g x σ lam β ν * riemann4 g x lam ρ α μ) -
          (∑ lam : Fin 4, riemann4 g x lam ρ β ν * riemann4 g x σ lam α μ) -
          (∑ lam : Fin 4, riemann4 g x lam α β ν * riemann4 g x σ ρ lam μ) -
          (∑ lam : Fin 4, riemann4 g x lam μ β ν * riemann4 g x σ ρ α lam)))) := by
    simp only [Fin.sum_univ_four]; ring
  linarith [htot, hsplit_tot, hdiv_zero1, hdiv_zero2]


/-! ### 11. Exact 4D Yano Lie–Covariant Commutators, Linearized Penrose Curvature Wave Equation, and Ionescu–Klainerman Palatini Cancellation (`0 sorry`) -/

/-- General `(1, 3)` tensor Lie derivative `(ℒ_Z T)^σ_{ρμν}(x)`. Note that
`lieDeriv13_4 Z (riemann4 g) = lieDerivRiemann4 Z g` definitionally. -/
def lieDeriv13_4 (Z : VecField4)
    (T : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (σ ρ μ ν : Fin 4) : ℝ :=
  (∑ c : Fin 4, Z x c * pderiv4 c (fun z => T z σ ρ μ ν) x) -
  (∑ c : Fin 4, T x c ρ μ ν * pderiv4 c (fun z => Z z σ) x) +
  (∑ c : Fin 4, T x σ c μ ν * pderiv4 ρ (fun z => Z z c) x) +
  (∑ c : Fin 4, T x σ ρ c ν * pderiv4 μ (fun z => Z z c) x) +
  (∑ c : Fin 4, T x σ ρ μ c * pderiv4 ν (fun z => Z z c) x)

/-- General `(1, 4)` tensor Lie derivative `(ℒ_Z S)_{α, σ, ρ, μ, ν}(x)` (`σ` contravariant,
`α, ρ, μ, ν` covariant, matching `covDeriv13_4`). -/
def lieDeriv14_4 (Z : VecField4)
    (S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (α σ ρ μ ν : Fin 4) : ℝ :=
  (∑ c : Fin 4, Z x c * pderiv4 c (fun z => S z α σ ρ μ ν) x) -
  (∑ c : Fin 4, S x α c ρ μ ν * pderiv4 c (fun z => Z z σ) x) +
  (∑ c : Fin 4, S x c σ ρ μ ν * pderiv4 α (fun z => Z z c) x) +
  (∑ c : Fin 4, S x α σ c μ ν * pderiv4 ρ (fun z => Z z c) x) +
  (∑ c : Fin 4, S x α σ ρ c ν * pderiv4 μ (fun z => Z z c) x) +
  (∑ c : Fin 4, S x α σ ρ μ c * pderiv4 ν (fun z => Z z c) x)

/-- General `(1, 5)` tensor Lie derivative `(ℒ_Z Q)_{β, α, σ, ρ, μ, ν}(x)` (`σ` contravariant,
`β, α, ρ, μ, ν` covariant, matching `covDeriv14_4`). -/
def lieDeriv15_4 (Z : VecField4)
    (Q : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (β α σ ρ μ ν : Fin 4) : ℝ :=
  (∑ c : Fin 4, Z x c * pderiv4 c (fun z => Q z β α σ ρ μ ν) x) -
  (∑ c : Fin 4, Q x β α c ρ μ ν * pderiv4 c (fun z => Z z σ) x) +
  (∑ c : Fin 4, Q x c α σ ρ μ ν * pderiv4 β (fun z => Z z c) x) +
  (∑ c : Fin 4, Q x β c σ ρ μ ν * pderiv4 α (fun z => Z z c) x) +
  (∑ c : Fin 4, Q x β α σ c μ ν * pderiv4 ρ (fun z => Z z c) x) +
  (∑ c : Fin 4, Q x β α σ ρ c ν * pderiv4 μ (fun z => Z z c) x) +
  (∑ c : Fin 4, Q x β α σ ρ μ c * pderiv4 ν (fun z => Z z c) x)

/-- Contravariant `(2, 0)` Lie derivative `(ℒ_Z G)^{βα}(x)`. -/
def lieDeriv20_4 (Z : VecField4)
    (G : Vec4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (β α : Fin 4) : ℝ :=
  (∑ c : Fin 4, Z x c * pderiv4 c (fun z => G z β α) x) -
  (∑ c : Fin 4, G x c α * pderiv4 c (fun z => Z z β) x) -
  (∑ c : Fin 4, G x β c * pderiv4 c (fun z => Z z α) x)

/-- Tensorial action `(B_α ⊙ T)^σ_{ρμν}` of a `(1, 2)` connection-deformation tensor `B` on a
`(1, 3)` tensor `T` (Ionescu–Klainerman `arXiv:1108.3575`, Lemma 2.2). -/
def christoffelAct13_4
    (B : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (T : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (α σ ρ μ ν : Fin 4) : ℝ :=
  (∑ lam : Fin 4, B x σ α lam * T x lam ρ μ ν) -
  (∑ lam : Fin 4, B x lam α ρ * T x σ lam μ ν) -
  (∑ lam : Fin 4, B x lam α μ * T x σ ρ lam ν) -
  (∑ lam : Fin 4, B x lam α ν * T x σ ρ μ lam)

/-- Tensorial action `(B_β ⊙ S)_{α, σ, ρ, μ, ν}` of a `(1, 2)` connection-deformation tensor `B`
on a `(1, 4)` tensor `S` (Ionescu–Klainerman `arXiv:1108.3575`, Lemma 2.2). -/
def christoffelAct14_4
    (B : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (β α σ ρ μ ν : Fin 4) : ℝ :=
  (∑ lam : Fin 4, B x σ β lam * S x α lam ρ μ ν) -
  (∑ lam : Fin 4, B x lam β α * S x lam σ ρ μ ν) -
  (∑ lam : Fin 4, B x lam β ρ * S x α σ lam μ ν) -
  (∑ lam : Fin 4, B x lam β μ * S x α σ ρ lam ν) -
  (∑ lam : Fin 4, B x lam β ν * S x α σ ρ μ lam)

/-- Bilinear Penrose `(1, 5)` curvature tensor `Q(R₁, R₂)_{β, α, σ, ρ, μ, ν}` governing the
algebraic right-hand side of `penrose_einstein_vacuum_riemann_wave_equation`. -/
def penroseQuadForm4
    (R₁ R₂ : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (β α σ ρ μ ν : Fin 4) : ℝ :=
  ((∑ lam : Fin 4, R₁ x σ lam β μ * R₂ x lam ρ ν α) -
   (∑ lam : Fin 4, R₁ x lam ρ β μ * R₂ x σ lam ν α) -
   (∑ lam : Fin 4, R₁ x lam ν β μ * R₂ x σ ρ lam α) -
   (∑ lam : Fin 4, R₁ x lam α β μ * R₂ x σ ρ ν lam)) +
  ((∑ lam : Fin 4, R₁ x σ lam β ν * R₂ x lam ρ α μ) -
   (∑ lam : Fin 4, R₁ x lam ρ β ν * R₂ x σ lam α μ) -
   (∑ lam : Fin 4, R₁ x lam α β ν * R₂ x σ ρ lam μ) -
   (∑ lam : Fin 4, R₁ x lam μ β ν * R₂ x σ ρ α lam))

/-- **Contravariant Inverse-Metric Lie-Derivative Identity (`0 sorry`)**:
`(ℒ_Z g⁻¹)^{βα} = - ∑_{p, q} g^{β p} (ℒ_Z g)_{p q} g^{q α}`. -/
theorem lieDeriv20_inv_metric4_eq
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z : VecField4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (β α : Fin 4) :
    lieDeriv20_4 Z (fun z b a => (g z)⁻¹ b a) x β α =
      - ∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ β p * lieDerivMetric4 Z g x p q * (g x)⁻¹ q α := by
  have hinv_r : g x * (g x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
  have hinv_l : (g x)⁻¹ * g x = 1 :=
    Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
  have hdg_eq : ∀ c p q : Fin 4,
      pderiv4 c (fun z => g z p q) x =
        (∑ lam : Fin 4, christoffel4 g x lam c p * g x lam q) +
        (∑ lam : Fin 4, christoffel4 g x lam c q * g x p lam) := by
    intro c p q
    have h0 := covDerivSym2_4_metric_eq_zero hOpen hSymm hdet hx c p q
    unfold covDerivSym2_4 at h0
    linarith
  have hp_inv : ∀ c b a : Fin 4,
      pderiv4 c (fun z => (g z)⁻¹ b a) x =
        -(∑ lam : Fin 4, christoffel4 g x b c lam * (g x)⁻¹ lam a) -
         (∑ lam : Fin 4, christoffel4 g x a c lam * (g x)⁻¹ b lam) :=
    fun c b a => pderiv4_inv_metric4_eq hOpen hg hSymm hdet hx c b a
  unfold lieDeriv20_4 lieDerivMetric4
  simp_rw [hp_inv, hdg_eq]
  have hsplit :
      - ∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ β p *
          ((∑ c : Fin 4, Z x c *
            ((∑ lam : Fin 4, christoffel4 g x lam c p * g x lam q) +
             (∑ lam : Fin 4, christoffel4 g x lam c q * g x p lam))) +
           (∑ c : Fin 4, g x c q * pderiv4 p (fun z => Z z c) x) +
           (∑ c : Fin 4, g x p c * pderiv4 q (fun z => Z z c) x)) * (g x)⁻¹ q α =
      -(∑ c : Fin 4, ∑ p : Fin 4, ∑ lam : Fin 4,
          Z x c * (g x)⁻¹ β p * christoffel4 g x lam c p * ((g x * (g x)⁻¹) lam α)) -
       (∑ c : Fin 4, ∑ q : Fin 4, ∑ lam : Fin 4,
          Z x c * (((g x)⁻¹ * g x) β lam) * christoffel4 g x lam c q * (g x)⁻¹ q α) -
       (∑ p : Fin 4, ∑ c : Fin 4,
          (g x)⁻¹ β p * pderiv4 p (fun z => Z z c) x * ((g x * (g x)⁻¹) c α)) -
       (∑ q : Fin 4, ∑ c : Fin 4,
          (((g x)⁻¹ * g x) β c) * pderiv4 q (fun z => Z z c) x * (g x)⁻¹ q α) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
  rw [hsplit, hinv_r, hinv_l]
  have hs1 : (∑ c : Fin 4, ∑ p : Fin 4, ∑ lam : Fin 4,
      Z x c * (g x)⁻¹ β p * christoffel4 g x lam c p * (1 : Matrix (Fin 4) (Fin 4) ℝ) lam α) =
      ∑ c : Fin 4, ∑ p : Fin 4, Z x c * (g x)⁻¹ β p * christoffel4 g x α c p := by
    simp [Matrix.one_apply]
  have hs2 : (∑ c : Fin 4, ∑ q : Fin 4, ∑ lam : Fin 4,
      Z x c * (1 : Matrix (Fin 4) (Fin 4) ℝ) β lam * christoffel4 g x lam c q * (g x)⁻¹ q α) =
      ∑ c : Fin 4, ∑ q : Fin 4, Z x c * christoffel4 g x β c q * (g x)⁻¹ q α := by
    simp [Matrix.one_apply]
  have hs3 : (∑ p : Fin 4, ∑ c : Fin 4,
      (g x)⁻¹ β p * pderiv4 p (fun z => Z z c) x * (1 : Matrix (Fin 4) (Fin 4) ℝ) c α) =
      ∑ p : Fin 4, (g x)⁻¹ β p * pderiv4 p (fun z => Z z α) x := by
    simp [Matrix.one_apply]
  have hs4 : (∑ q : Fin 4, ∑ c : Fin 4,
      (1 : Matrix (Fin 4) (Fin 4) ℝ) β c * pderiv4 q (fun z => Z z c) x * (g x)⁻¹ q α) =
      ∑ q : Fin 4, pderiv4 q (fun z => Z z β) x * (g x)⁻¹ q α := by
    simp [Matrix.one_apply]
  rw [hs1, hs2, hs3, hs4]
  simp only [Fin.sum_univ_four]
  ring

/-- **Exact 4D Yano `(1, 3)` Lie–Covariant Derivative Commutator (`0 sorry`)**
(Yano 1957, Ch. III; Ionescu–Klainerman `arXiv:1108.3575`, Lemma 2.2):
`ℒ_Z (∇ T) - ∇ (ℒ_Z T) = (ℒ_Z Γ) ⊙ T`. -/
theorem lieDeriv14_covDeriv13_comm
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z : VecField4}
    {T : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hT : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T z s r m n) U)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (α σ ρ μ ν : Fin 4) :
    lieDeriv14_4 Z (covDeriv13_4 g T) x α σ ρ μ ν -
      covDeriv13_4 g (lieDeriv13_4 Z T) x α σ ρ μ ν =
    christoffelAct13_4 (lieDerivChristoffel4 Z g) T x α σ ρ μ ν := by
  have hZ_coord : ∀ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z z a) U := fun a =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) a)).clm_apply hZ
  have hΓ_sm : ∀ s a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a b) U :=
    fun s a b => contDiffOn_christoffel4 hOpen hg hdet s a b
  have hZd : ∀ a : Fin 4, DifferentiableAt ℝ (fun z => Z z a) x := fun a =>
    ((hZ_coord a).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hpZd : ∀ c a : Fin 4, DifferentiableAt ℝ (pderiv4 c (fun z => Z z a)) x := fun c a =>
    ((contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord a) c).contDiffAt (hOpen.mem_nhds hx)).differentiableAt
      (by simp)
  have hTd : ∀ s r m n : Fin 4, DifferentiableAt ℝ (fun z => T z s r m n) x := fun s r m n =>
    ((hT s r m n).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hpTd : ∀ c s r m n : Fin 4, DifferentiableAt ℝ (pderiv4 c (fun z => T z s r m n)) x :=
    fun c s r m n =>
      ((contDiffOn_pderiv4_of_isOpen hOpen (hT s r m n) c).contDiffAt (hOpen.mem_nhds hx)).differentiableAt
        (by simp)
  have hΓd : ∀ s a b : Fin 4, DifferentiableAt ℝ (fun z => christoffel4 g z s a b) x := fun s a b =>
    ((hΓ_sm s a b).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hd_covT : ∀ c : Fin 4,
      pderiv4 c (fun z => covDeriv13_4 g T z α σ ρ μ ν) x =
        pderiv4 c (pderiv4 α (fun z => T z σ ρ μ ν)) x +
        (∑ lam : Fin 4, (pderiv4 c (fun z => christoffel4 g z σ α lam) x * T x lam ρ μ ν +
          christoffel4 g x σ α lam * pderiv4 c (fun z => T z lam ρ μ ν) x)) -
        (∑ lam : Fin 4, (pderiv4 c (fun z => christoffel4 g z lam α ρ) x * T x σ lam μ ν +
          christoffel4 g x lam α ρ * pderiv4 c (fun z => T z σ lam μ ν) x)) -
        (∑ lam : Fin 4, (pderiv4 c (fun z => christoffel4 g z lam α μ) x * T x σ ρ lam ν +
          christoffel4 g x lam α μ * pderiv4 c (fun z => T z σ ρ lam ν) x)) -
        (∑ lam : Fin 4, (pderiv4 c (fun z => christoffel4 g z lam α ν) x * T x σ ρ μ lam +
          christoffel4 g x lam α ν * pderiv4 c (fun z => T z σ ρ μ lam) x)) := by
    intro c
    unfold covDeriv13_4
    have hs1 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z σ α lam * T z lam ρ μ ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd σ α lam).fun_mul (hTd lam ρ μ ν)
    have hs2 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam α ρ * T z σ lam μ ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam α ρ).fun_mul (hTd σ lam μ ν)
    have hs3 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam α μ * T z σ ρ lam ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam α μ).fun_mul (hTd σ ρ lam ν)
    have hs4 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam α ν * T z σ ρ μ lam) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam α ν).fun_mul (hTd σ ρ μ lam)
    rw [pderiv4_sub ((((hpTd α σ ρ μ ν).fun_add hs1).fun_sub hs2).fun_sub hs3) hs4 c,
        pderiv4_sub (((hpTd α σ ρ μ ν).fun_add hs1).fun_sub hs2) hs3 c,
        pderiv4_sub ((hpTd α σ ρ μ ν).fun_add hs1) hs2 c,
        pderiv4_add_loc (hpTd α σ ρ μ ν) hs1 c,
        pderiv4_sum univ (f := fun lam z => christoffel4 g z σ α lam * T z lam ρ μ ν)
          (fun lam _ => (hΓd σ α lam).fun_mul (hTd lam ρ μ ν)) c,
        pderiv4_sum univ (f := fun lam z => christoffel4 g z lam α ρ * T z σ lam μ ν)
          (fun lam _ => (hΓd lam α ρ).fun_mul (hTd σ lam μ ν)) c,
        pderiv4_sum univ (f := fun lam z => christoffel4 g z lam α μ * T z σ ρ lam ν)
          (fun lam _ => (hΓd lam α μ).fun_mul (hTd σ ρ lam ν)) c,
        pderiv4_sum univ (f := fun lam z => christoffel4 g z lam α ν * T z σ ρ μ lam)
          (fun lam _ => (hΓd lam α ν).fun_mul (hTd σ ρ μ lam)) c]
    congr 1
    · congr 1
      · congr 1
        · congr 1
          refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd σ α lam) (hTd lam ρ μ ν) c
        · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd lam α ρ) (hTd σ lam μ ν) c
      · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd lam α μ) (hTd σ ρ lam ν) c
    · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd lam α ν) (hTd σ ρ μ lam) c
  have hd_lieT :
      pderiv4 α (fun z => lieDeriv13_4 Z T z σ ρ μ ν) x =
        (∑ c : Fin 4, (pderiv4 α (fun z => Z z c) x * pderiv4 c (fun z => T z σ ρ μ ν) x +
          Z x c * pderiv4 α (pderiv4 c (fun z => T z σ ρ μ ν)) x)) -
        (∑ c : Fin 4, (pderiv4 α (fun z => T z c ρ μ ν) x * pderiv4 c (fun z => Z z σ) x +
          T x c ρ μ ν * pderiv4 α (pderiv4 c (fun z => Z z σ)) x)) +
        (∑ c : Fin 4, (pderiv4 α (fun z => T z σ c μ ν) x * pderiv4 ρ (fun z => Z z c) x +
          T x σ c μ ν * pderiv4 α (pderiv4 ρ (fun z => Z z c)) x)) +
        (∑ c : Fin 4, (pderiv4 α (fun z => T z σ ρ c ν) x * pderiv4 μ (fun z => Z z c) x +
          T x σ ρ c ν * pderiv4 α (pderiv4 μ (fun z => Z z c)) x)) +
        (∑ c : Fin 4, (pderiv4 α (fun z => T z σ ρ μ c) x * pderiv4 ν (fun z => Z z c) x +
          T x σ ρ μ c * pderiv4 α (pderiv4 ν (fun z => Z z c)) x)) := by
    unfold lieDeriv13_4
    have ht1 : DifferentiableAt ℝ (fun z => ∑ c : Fin 4, Z z c * pderiv4 c (fun w => T w σ ρ μ ν) z) x :=
      DifferentiableAt.fun_sum fun c _ => (hZd c).fun_mul (hpTd c σ ρ μ ν)
    have ht2 : DifferentiableAt ℝ (fun z => ∑ c : Fin 4, T z c ρ μ ν * pderiv4 c (fun w => Z w σ) z) x :=
      DifferentiableAt.fun_sum fun c _ => (hTd c ρ μ ν).fun_mul (hpZd c σ)
    have ht3 : DifferentiableAt ℝ (fun z => ∑ c : Fin 4, T z σ c μ ν * pderiv4 ρ (fun w => Z w c) z) x :=
      DifferentiableAt.fun_sum fun c _ => (hTd σ c μ ν).fun_mul (hpZd ρ c)
    have ht4 : DifferentiableAt ℝ (fun z => ∑ c : Fin 4, T z σ ρ c ν * pderiv4 μ (fun w => Z w c) z) x :=
      DifferentiableAt.fun_sum fun c _ => (hTd σ ρ c ν).fun_mul (hpZd μ c)
    have ht5 : DifferentiableAt ℝ (fun z => ∑ c : Fin 4, T z σ ρ μ c * pderiv4 ν (fun w => Z w c) z) x :=
      DifferentiableAt.fun_sum fun c _ => (hTd σ ρ μ c).fun_mul (hpZd ν c)
    rw [pderiv4_add_loc (((ht1.fun_sub ht2).fun_add ht3).fun_add ht4) ht5 α,
        pderiv4_add_loc ((ht1.fun_sub ht2).fun_add ht3) ht4 α,
        pderiv4_add_loc (ht1.fun_sub ht2) ht3 α,
        pderiv4_sub ht1 ht2 α,
        pderiv4_sum univ (f := fun c z => Z z c * pderiv4 c (fun w => T w σ ρ μ ν) z)
          (fun c _ => (hZd c).fun_mul (hpTd c σ ρ μ ν)) α,
        pderiv4_sum univ (f := fun c z => T z c ρ μ ν * pderiv4 c (fun w => Z w σ) z)
          (fun c _ => (hTd c ρ μ ν).fun_mul (hpZd c σ)) α,
        pderiv4_sum univ (f := fun c z => T z σ c μ ν * pderiv4 ρ (fun w => Z w c) z)
          (fun c _ => (hTd σ c μ ν).fun_mul (hpZd ρ c)) α,
        pderiv4_sum univ (f := fun c z => T z σ ρ c ν * pderiv4 μ (fun w => Z w c) z)
          (fun c _ => (hTd σ ρ c ν).fun_mul (hpZd μ c)) α,
        pderiv4_sum univ (f := fun c z => T z σ ρ μ c * pderiv4 ν (fun w => Z w c) z)
          (fun c _ => (hTd σ ρ μ c).fun_mul (hpZd ν c)) α]
    congr 1
    · congr 1
      · congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun c _ => pderiv4_mul (hZd c) (hpTd c σ ρ μ ν) α
          · refine Finset.sum_congr rfl fun c _ => pderiv4_mul (hTd c ρ μ ν) (hpZd c σ) α
        · refine Finset.sum_congr rfl fun c _ => pderiv4_mul (hTd σ c μ ν) (hpZd ρ c) α
      · refine Finset.sum_congr rfl fun c _ => pderiv4_mul (hTd σ ρ c ν) (hpZd μ c) α
    · refine Finset.sum_congr rfl fun c _ => pderiv4_mul (hTd σ ρ μ c) (hpZd ν c) α
  unfold lieDeriv14_4
  simp_rw [hd_covT]
  unfold covDeriv13_4
  rw [hd_lieT]
  unfold lieDeriv13_4 christoffelAct13_4 lieDerivChristoffel4
  have hT_comm : ∀ c : Fin 4,
      pderiv4 c (pderiv4 α (fun z => T z σ ρ μ ν)) x =
      pderiv4 α (pderiv4 c (fun z => T z σ ρ μ ν)) x :=
    fun c => pderiv4_comm_of_contDiffOn hOpen (hT σ ρ μ ν) hx c α
  simp_rw [hT_comm]
  simp only [Fin.sum_univ_four]
  ring

private lemma pderiv4_covDeriv14_eq
    {g : Sym2Field4} {S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {x : Vec4}
    (hSd : ∀ a s r m n : Fin 4, DifferentiableAt ℝ (fun z => S z a s r m n) x)
    (hpSd : ∀ c a s r m n : Fin 4, DifferentiableAt ℝ (pderiv4 c (fun z => S z a s r m n)) x)
    (hΓd : ∀ s a b : Fin 4, DifferentiableAt ℝ (fun z => christoffel4 g z s a b) x)
    (c β α σ ρ μ ν : Fin 4) :
    pderiv4 c (fun z => covDeriv14_4 g S z β α σ ρ μ ν) x =
      pderiv4 c (pderiv4 β (fun z => S z α σ ρ μ ν)) x +
      (∑ lam : Fin 4, (pderiv4 c (fun z => christoffel4 g z σ β lam) x * S x α lam ρ μ ν +
        christoffel4 g x σ β lam * pderiv4 c (fun z => S z α lam ρ μ ν) x)) -
      (∑ lam : Fin 4, (pderiv4 c (fun z => christoffel4 g z lam β α) x * S x lam σ ρ μ ν +
        christoffel4 g x lam β α * pderiv4 c (fun z => S z lam σ ρ μ ν) x)) -
      (∑ lam : Fin 4, (pderiv4 c (fun z => christoffel4 g z lam β ρ) x * S x α σ lam μ ν +
        christoffel4 g x lam β ρ * pderiv4 c (fun z => S z α σ lam μ ν) x)) -
      (∑ lam : Fin 4, (pderiv4 c (fun z => christoffel4 g z lam β μ) x * S x α σ ρ lam ν +
        christoffel4 g x lam β μ * pderiv4 c (fun z => S z α σ ρ lam ν) x)) -
      (∑ lam : Fin 4, (pderiv4 c (fun z => christoffel4 g z lam β ν) x * S x α σ ρ μ lam +
        christoffel4 g x lam β ν * pderiv4 c (fun z => S z α σ ρ μ lam) x)) := by
  unfold covDeriv14_4
  have hs1 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z σ β lam * S z α lam ρ μ ν) x :=
    DifferentiableAt.fun_sum fun lam _ => (hΓd σ β lam).fun_mul (hSd α lam ρ μ ν)
  have hs2 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam β α * S z lam σ ρ μ ν) x :=
    DifferentiableAt.fun_sum fun lam _ => (hΓd lam β α).fun_mul (hSd lam σ ρ μ ν)
  have hs3 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam β ρ * S z α σ lam μ ν) x :=
    DifferentiableAt.fun_sum fun lam _ => (hΓd lam β ρ).fun_mul (hSd α σ lam μ ν)
  have hs4 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam β μ * S z α σ ρ lam ν) x :=
    DifferentiableAt.fun_sum fun lam _ => (hΓd lam β μ).fun_mul (hSd α σ ρ lam ν)
  have hs5 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam β ν * S z α σ ρ μ lam) x :=
    DifferentiableAt.fun_sum fun lam _ => (hΓd lam β ν).fun_mul (hSd α σ ρ μ lam)
  rw [pderiv4_sub (((((hpSd β α σ ρ μ ν).fun_add hs1).fun_sub hs2).fun_sub hs3).fun_sub hs4) hs5 c,
      pderiv4_sub ((((hpSd β α σ ρ μ ν).fun_add hs1).fun_sub hs2).fun_sub hs3) hs4 c,
      pderiv4_sub (((hpSd β α σ ρ μ ν).fun_add hs1).fun_sub hs2) hs3 c,
      pderiv4_sub ((hpSd β α σ ρ μ ν).fun_add hs1) hs2 c,
      pderiv4_add_loc (hpSd β α σ ρ μ ν) hs1 c,
      pderiv4_sum univ (f := fun lam z => christoffel4 g z σ β lam * S z α lam ρ μ ν)
        (fun lam _ => (hΓd σ β lam).fun_mul (hSd α lam ρ μ ν)) c,
      pderiv4_sum univ (f := fun lam z => christoffel4 g z lam β α * S z lam σ ρ μ ν)
        (fun lam _ => (hΓd lam β α).fun_mul (hSd lam σ ρ μ ν)) c,
      pderiv4_sum univ (f := fun lam z => christoffel4 g z lam β ρ * S z α σ lam μ ν)
        (fun lam _ => (hΓd lam β ρ).fun_mul (hSd α σ lam μ ν)) c,
      pderiv4_sum univ (f := fun lam z => christoffel4 g z lam β μ * S z α σ ρ lam ν)
        (fun lam _ => (hΓd lam β μ).fun_mul (hSd α σ ρ lam ν)) c,
      pderiv4_sum univ (f := fun lam z => christoffel4 g z lam β ν * S z α σ ρ μ lam)
        (fun lam _ => (hΓd lam β ν).fun_mul (hSd α σ ρ μ lam)) c]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · congr 1
          refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd σ β lam) (hSd α lam ρ μ ν) c
        · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd lam β α) (hSd lam σ ρ μ ν) c
      · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd lam β ρ) (hSd α σ lam μ ν) c
    · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd lam β μ) (hSd α σ ρ lam ν) c
  · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd lam β ν) (hSd α σ ρ μ lam) c

private lemma pderiv4_lieDeriv14_eq
    {Z : VecField4} {S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {x : Vec4}
    (hZd : ∀ a : Fin 4, DifferentiableAt ℝ (fun z => Z z a) x)
    (hpZd : ∀ c a : Fin 4, DifferentiableAt ℝ (pderiv4 c (fun z => Z z a)) x)
    (hSd : ∀ a s r m n : Fin 4, DifferentiableAt ℝ (fun z => S z a s r m n) x)
    (hpSd : ∀ c a s r m n : Fin 4, DifferentiableAt ℝ (pderiv4 c (fun z => S z a s r m n)) x)
    (β α σ ρ μ ν : Fin 4) :
    pderiv4 β (fun z => lieDeriv14_4 Z S z α σ ρ μ ν) x =
      (∑ c : Fin 4, (pderiv4 β (fun z => Z z c) x * pderiv4 c (fun z => S z α σ ρ μ ν) x +
        Z x c * pderiv4 β (pderiv4 c (fun z => S z α σ ρ μ ν)) x)) -
      (∑ c : Fin 4, (pderiv4 β (fun z => S z α c ρ μ ν) x * pderiv4 c (fun z => Z z σ) x +
        S x α c ρ μ ν * pderiv4 β (pderiv4 c (fun z => Z z σ)) x)) +
      (∑ c : Fin 4, (pderiv4 β (fun z => S z c σ ρ μ ν) x * pderiv4 α (fun z => Z z c) x +
        S x c σ ρ μ ν * pderiv4 β (pderiv4 α (fun z => Z z c)) x)) +
      (∑ c : Fin 4, (pderiv4 β (fun z => S z α σ c μ ν) x * pderiv4 ρ (fun z => Z z c) x +
        S x α σ c μ ν * pderiv4 β (pderiv4 ρ (fun z => Z z c)) x)) +
      (∑ c : Fin 4, (pderiv4 β (fun z => S z α σ ρ c ν) x * pderiv4 μ (fun z => Z z c) x +
        S x α σ ρ c ν * pderiv4 β (pderiv4 μ (fun z => Z z c)) x)) +
      (∑ c : Fin 4, (pderiv4 β (fun z => S z α σ ρ μ c) x * pderiv4 ν (fun z => Z z c) x +
        S x α σ ρ μ c * pderiv4 β (pderiv4 ν (fun z => Z z c)) x)) := by
  unfold lieDeriv14_4
  have ht1 : DifferentiableAt ℝ (fun z => ∑ c : Fin 4, Z z c * pderiv4 c (fun w => S w α σ ρ μ ν) z) x :=
    DifferentiableAt.fun_sum fun c _ => (hZd c).fun_mul (hpSd c α σ ρ μ ν)
  have ht2 : DifferentiableAt ℝ (fun z => ∑ c : Fin 4, S z α c ρ μ ν * pderiv4 c (fun w => Z w σ) z) x :=
    DifferentiableAt.fun_sum fun c _ => (hSd α c ρ μ ν).fun_mul (hpZd c σ)
  have ht3 : DifferentiableAt ℝ (fun z => ∑ c : Fin 4, S z c σ ρ μ ν * pderiv4 α (fun w => Z w c) z) x :=
    DifferentiableAt.fun_sum fun c _ => (hSd c σ ρ μ ν).fun_mul (hpZd α c)
  have ht4 : DifferentiableAt ℝ (fun z => ∑ c : Fin 4, S z α σ c μ ν * pderiv4 ρ (fun w => Z w c) z) x :=
    DifferentiableAt.fun_sum fun c _ => (hSd α σ c μ ν).fun_mul (hpZd ρ c)
  have ht5 : DifferentiableAt ℝ (fun z => ∑ c : Fin 4, S z α σ ρ c ν * pderiv4 μ (fun w => Z w c) z) x :=
    DifferentiableAt.fun_sum fun c _ => (hSd α σ ρ c ν).fun_mul (hpZd μ c)
  have ht6 : DifferentiableAt ℝ (fun z => ∑ c : Fin 4, S z α σ ρ μ c * pderiv4 ν (fun w => Z w c) z) x :=
    DifferentiableAt.fun_sum fun c _ => (hSd α σ ρ μ c).fun_mul (hpZd ν c)
  rw [pderiv4_add_loc ((((ht1.fun_sub ht2).fun_add ht3).fun_add ht4).fun_add ht5) ht6 β,
      pderiv4_add_loc (((ht1.fun_sub ht2).fun_add ht3).fun_add ht4) ht5 β,
      pderiv4_add_loc ((ht1.fun_sub ht2).fun_add ht3) ht4 β,
      pderiv4_add_loc (ht1.fun_sub ht2) ht3 β,
      pderiv4_sub ht1 ht2 β,
      pderiv4_sum univ (f := fun c z => Z z c * pderiv4 c (fun w => S w α σ ρ μ ν) z)
        (fun c _ => (hZd c).fun_mul (hpSd c α σ ρ μ ν)) β,
      pderiv4_sum univ (f := fun c z => S z α c ρ μ ν * pderiv4 c (fun w => Z w σ) z)
        (fun c _ => (hSd α c ρ μ ν).fun_mul (hpZd c σ)) β,
      pderiv4_sum univ (f := fun c z => S z c σ ρ μ ν * pderiv4 α (fun w => Z w c) z)
        (fun c _ => (hSd c σ ρ μ ν).fun_mul (hpZd α c)) β,
      pderiv4_sum univ (f := fun c z => S z α σ c μ ν * pderiv4 ρ (fun w => Z w c) z)
        (fun c _ => (hSd α σ c μ ν).fun_mul (hpZd ρ c)) β,
      pderiv4_sum univ (f := fun c z => S z α σ ρ c ν * pderiv4 μ (fun w => Z w c) z)
        (fun c _ => (hSd α σ ρ c ν).fun_mul (hpZd μ c)) β,
      pderiv4_sum univ (f := fun c z => S z α σ ρ μ c * pderiv4 ν (fun w => Z w c) z)
        (fun c _ => (hSd α σ ρ μ c).fun_mul (hpZd ν c)) β]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun c _ => pderiv4_mul (hZd c) (hpSd c α σ ρ μ ν) β
          · refine Finset.sum_congr rfl fun c _ => pderiv4_mul (hSd α c ρ μ ν) (hpZd c σ) β
        · refine Finset.sum_congr rfl fun c _ => pderiv4_mul (hSd c σ ρ μ ν) (hpZd α c) β
      · refine Finset.sum_congr rfl fun c _ => pderiv4_mul (hSd α σ c μ ν) (hpZd ρ c) β
    · refine Finset.sum_congr rfl fun c _ => pderiv4_mul (hSd α σ ρ c ν) (hpZd μ c) β
  · refine Finset.sum_congr rfl fun c _ => pderiv4_mul (hSd α σ ρ μ c) (hpZd ν c) β

private lemma lieDeriv15_covDeriv14_part1
    (Z : VecField4) (S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Γ : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (x : Vec4) (β α σ ρ μ ν : Fin 4) :
    (∑ c : Fin 4, Z x c * (pderiv4 β (pderiv4 c (fun z => S z α σ ρ μ ν)) x +
      (∑ lam : Fin 4, (pderiv4 c (fun z => Γ z σ β lam) x * S x α lam ρ μ ν +
        Γ x σ β lam * pderiv4 c (fun z => S z α lam ρ μ ν) x)) -
      (∑ lam : Fin 4, (pderiv4 c (fun z => Γ z lam β α) x * S x lam σ ρ μ ν +
        Γ x lam β α * pderiv4 c (fun z => S z lam σ ρ μ ν) x)))) -
    (∑ c : Fin 4, (pderiv4 β (fun z => S z α c ρ μ ν) x +
      (∑ lam : Fin 4, Γ x c β lam * S x α lam ρ μ ν) -
      (∑ lam : Fin 4, Γ x lam β α * S x lam c ρ μ ν)) * pderiv4 c (fun z => Z z σ) x) +
    (∑ c : Fin 4, (pderiv4 c (fun z => S z α σ ρ μ ν) x +
      (∑ lam : Fin 4, Γ x σ c lam * S x α lam ρ μ ν) -
      (∑ lam : Fin 4, Γ x lam c α * S x lam σ ρ μ ν)) * pderiv4 β (fun z => Z z c) x) +
    (∑ c : Fin 4, (pderiv4 β (fun z => S z c σ ρ μ ν) x +
      (∑ lam : Fin 4, Γ x σ β lam * S x c lam ρ μ ν) -
      (∑ lam : Fin 4, Γ x lam β c * S x lam σ ρ μ ν)) * pderiv4 α (fun z => Z z c) x) +
    (∑ c : Fin 4, (pderiv4 β (fun z => S z α σ c μ ν) x +
      (∑ lam : Fin 4, Γ x σ β lam * S x α lam c μ ν) -
      (∑ lam : Fin 4, Γ x lam β α * S x lam σ c μ ν)) * pderiv4 ρ (fun z => Z z c) x) +
    (∑ c : Fin 4, (pderiv4 β (fun z => S z α σ ρ c ν) x +
      (∑ lam : Fin 4, Γ x σ β lam * S x α lam ρ c ν) -
      (∑ lam : Fin 4, Γ x lam β α * S x lam σ ρ c ν)) * pderiv4 μ (fun z => Z z c) x) +
    (∑ c : Fin 4, (pderiv4 β (fun z => S z α σ ρ μ c) x +
      (∑ lam : Fin 4, Γ x σ β lam * S x α lam ρ μ c) -
      (∑ lam : Fin 4, Γ x lam β α * S x lam σ ρ μ c)) * pderiv4 ν (fun z => Z z c) x) -
    (((∑ c : Fin 4, (pderiv4 β (fun z => Z z c) x * pderiv4 c (fun z => S z α σ ρ μ ν) x +
        Z x c * pderiv4 β (pderiv4 c (fun z => S z α σ ρ μ ν)) x)) -
      (∑ c : Fin 4, (pderiv4 β (fun z => S z α c ρ μ ν) x * pderiv4 c (fun z => Z z σ) x +
        S x α c ρ μ ν * pderiv4 β (pderiv4 c (fun z => Z z σ)) x)) +
      (∑ c : Fin 4, (pderiv4 β (fun z => S z c σ ρ μ ν) x * pderiv4 α (fun z => Z z c) x +
        S x c σ ρ μ ν * pderiv4 β (pderiv4 α (fun z => Z z c)) x)) +
      (∑ c : Fin 4, pderiv4 β (fun z => S z α σ c μ ν) x * pderiv4 ρ (fun z => Z z c) x) +
      (∑ c : Fin 4, pderiv4 β (fun z => S z α σ ρ c ν) x * pderiv4 μ (fun z => Z z c) x) +
      (∑ c : Fin 4, pderiv4 β (fun z => S z α σ ρ μ c) x * pderiv4 ν (fun z => Z z c) x)) +
     (∑ lam : Fin 4, Γ x σ β lam *
       ((∑ c : Fin 4, Z x c * pderiv4 c (fun z => S z α lam ρ μ ν) x) -
        (∑ c : Fin 4, S x α c ρ μ ν * pderiv4 c (fun z => Z z lam) x) +
        (∑ c : Fin 4, S x c lam ρ μ ν * pderiv4 α (fun z => Z z c) x) +
        (∑ c : Fin 4, S x α lam c μ ν * pderiv4 ρ (fun z => Z z c) x) +
        (∑ c : Fin 4, S x α lam ρ c ν * pderiv4 μ (fun z => Z z c) x) +
        (∑ c : Fin 4, S x α lam ρ μ c * pderiv4 ν (fun z => Z z c) x))) -
     (∑ lam : Fin 4, Γ x lam β α *
       ((∑ c : Fin 4, Z x c * pderiv4 c (fun z => S z lam σ ρ μ ν) x) -
        (∑ c : Fin 4, S x lam c ρ μ ν * pderiv4 c (fun z => Z z σ) x) +
        (∑ c : Fin 4, S x c σ ρ μ ν * pderiv4 lam (fun z => Z z c) x) +
        (∑ c : Fin 4, S x lam σ c μ ν * pderiv4 ρ (fun z => Z z c) x) +
        (∑ c : Fin 4, S x lam σ ρ c ν * pderiv4 μ (fun z => Z z c) x) +
        (∑ c : Fin 4, S x lam σ ρ μ c * pderiv4 ν (fun z => Z z c) x)))) =
    (∑ lam : Fin 4,
      ((∑ c : Fin 4, Z x c * pderiv4 c (fun z => Γ z σ β lam) x) -
       (∑ c : Fin 4, Γ x c β lam * pderiv4 c (fun z => Z z σ) x) +
       (∑ c : Fin 4, Γ x σ c lam * pderiv4 β (fun z => Z z c) x) +
       (∑ c : Fin 4, Γ x σ β c * pderiv4 lam (fun z => Z z c) x) +
       pderiv4 β (pderiv4 lam (fun z => Z z σ)) x) * S x α lam ρ μ ν) -
    (∑ lam : Fin 4,
      ((∑ c : Fin 4, Z x c * pderiv4 c (fun z => Γ z lam β α) x) -
       (∑ c : Fin 4, Γ x c β α * pderiv4 c (fun z => Z z lam) x) +
       (∑ c : Fin 4, Γ x lam c α * pderiv4 β (fun z => Z z c) x) +
       (∑ c : Fin 4, Γ x lam β c * pderiv4 α (fun z => Z z c) x) +
       pderiv4 β (pderiv4 α (fun z => Z z lam)) x) * S x lam σ ρ μ ν) := by
  simp only [Fin.sum_univ_four]; ring

private lemma lieDeriv15_covDeriv14_part2
    (Z : VecField4) (S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Γ : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (x : Vec4) (β α σ ρ μ ν : Fin 4) :
    (∑ c : Fin 4, Z x c * (
      -(∑ lam : Fin 4, (pderiv4 c (fun z => Γ z lam β ρ) x * S x α σ lam μ ν +
         Γ x lam β ρ * pderiv4 c (fun z => S z α σ lam μ ν) x)) -
       (∑ lam : Fin 4, (pderiv4 c (fun z => Γ z lam β μ) x * S x α σ ρ lam ν +
         Γ x lam β μ * pderiv4 c (fun z => S z α σ ρ lam ν) x)) -
       (∑ lam : Fin 4, (pderiv4 c (fun z => Γ z lam β ν) x * S x α σ ρ μ lam +
         Γ x lam β ν * pderiv4 c (fun z => S z α σ ρ μ lam) x)))) -
    (∑ c : Fin 4, (
      -(∑ lam : Fin 4, Γ x lam β ρ * S x α c lam μ ν) -
       (∑ lam : Fin 4, Γ x lam β μ * S x α c ρ lam ν) -
       (∑ lam : Fin 4, Γ x lam β ν * S x α c ρ μ lam)) * pderiv4 c (fun z => Z z σ) x) +
    (∑ c : Fin 4, (
      -(∑ lam : Fin 4, Γ x lam c ρ * S x α σ lam μ ν) -
       (∑ lam : Fin 4, Γ x lam c μ * S x α σ ρ lam ν) -
       (∑ lam : Fin 4, Γ x lam c ν * S x α σ ρ μ lam)) * pderiv4 β (fun z => Z z c) x) +
    (∑ c : Fin 4, (
      -(∑ lam : Fin 4, Γ x lam β ρ * S x c σ lam μ ν) -
       (∑ lam : Fin 4, Γ x lam β μ * S x c σ ρ lam ν) -
       (∑ lam : Fin 4, Γ x lam β ν * S x c σ ρ μ lam)) * pderiv4 α (fun z => Z z c) x) +
    (∑ c : Fin 4, (
      -(∑ lam : Fin 4, Γ x lam β c * S x α σ lam μ ν) -
       (∑ lam : Fin 4, Γ x lam β μ * S x α σ c lam ν) -
       (∑ lam : Fin 4, Γ x lam β ν * S x α σ c μ lam)) * pderiv4 ρ (fun z => Z z c) x) +
    (∑ c : Fin 4, (
      -(∑ lam : Fin 4, Γ x lam β ρ * S x α σ lam c ν) -
       (∑ lam : Fin 4, Γ x lam β c * S x α σ ρ lam ν) -
       (∑ lam : Fin 4, Γ x lam β ν * S x α σ ρ c lam)) * pderiv4 μ (fun z => Z z c) x) +
    (∑ c : Fin 4, (
      -(∑ lam : Fin 4, Γ x lam β ρ * S x α σ lam μ c) -
       (∑ lam : Fin 4, Γ x lam β μ * S x α σ ρ lam c) -
       (∑ lam : Fin 4, Γ x lam β c * S x α σ ρ μ lam)) * pderiv4 ν (fun z => Z z c) x) -
    ((∑ c : Fin 4, S x α σ c μ ν * pderiv4 β (pderiv4 ρ (fun z => Z z c)) x) +
     (∑ c : Fin 4, S x α σ ρ c ν * pderiv4 β (pderiv4 μ (fun z => Z z c)) x) +
     (∑ c : Fin 4, S x α σ ρ μ c * pderiv4 β (pderiv4 ν (fun z => Z z c)) x) -
     (∑ lam : Fin 4, Γ x lam β ρ *
       ((∑ c : Fin 4, Z x c * pderiv4 c (fun z => S z α σ lam μ ν) x) -
        (∑ c : Fin 4, S x α c lam μ ν * pderiv4 c (fun z => Z z σ) x) +
        (∑ c : Fin 4, S x c σ lam μ ν * pderiv4 α (fun z => Z z c) x) +
        (∑ c : Fin 4, S x α σ c μ ν * pderiv4 lam (fun z => Z z c) x) +
        (∑ c : Fin 4, S x α σ lam c ν * pderiv4 μ (fun z => Z z c) x) +
        (∑ c : Fin 4, S x α σ lam μ c * pderiv4 ν (fun z => Z z c) x))) -
     (∑ lam : Fin 4, Γ x lam β μ *
       ((∑ c : Fin 4, Z x c * pderiv4 c (fun z => S z α σ ρ lam ν) x) -
        (∑ c : Fin 4, S x α c ρ lam ν * pderiv4 c (fun z => Z z σ) x) +
        (∑ c : Fin 4, S x c σ ρ lam ν * pderiv4 α (fun z => Z z c) x) +
        (∑ c : Fin 4, S x α σ c lam ν * pderiv4 ρ (fun z => Z z c) x) +
        (∑ c : Fin 4, S x α σ ρ c ν * pderiv4 lam (fun z => Z z c) x) +
        (∑ c : Fin 4, S x α σ ρ lam c * pderiv4 ν (fun z => Z z c) x))) -
     (∑ lam : Fin 4, Γ x lam β ν *
       ((∑ c : Fin 4, Z x c * pderiv4 c (fun z => S z α σ ρ μ lam) x) -
        (∑ c : Fin 4, S x α c ρ μ lam * pderiv4 c (fun z => Z z σ) x) +
        (∑ c : Fin 4, S x c σ ρ μ lam * pderiv4 α (fun z => Z z c) x) +
        (∑ c : Fin 4, S x α σ c μ lam * pderiv4 ρ (fun z => Z z c) x) +
        (∑ c : Fin 4, S x α σ ρ c lam * pderiv4 μ (fun z => Z z c) x) +
        (∑ c : Fin 4, S x α σ ρ μ c * pderiv4 lam (fun z => Z z c) x)))) =
    -(∑ lam : Fin 4,
      ((∑ c : Fin 4, Z x c * pderiv4 c (fun z => Γ z lam β ρ) x) -
       (∑ c : Fin 4, Γ x c β ρ * pderiv4 c (fun z => Z z lam) x) +
       (∑ c : Fin 4, Γ x lam c ρ * pderiv4 β (fun z => Z z c) x) +
       (∑ c : Fin 4, Γ x lam β c * pderiv4 ρ (fun z => Z z c) x) +
       pderiv4 β (pderiv4 ρ (fun z => Z z lam)) x) * S x α σ lam μ ν) -
     (∑ lam : Fin 4,
      ((∑ c : Fin 4, Z x c * pderiv4 c (fun z => Γ z lam β μ) x) -
       (∑ c : Fin 4, Γ x c β μ * pderiv4 c (fun z => Z z lam) x) +
       (∑ c : Fin 4, Γ x lam c μ * pderiv4 β (fun z => Z z c) x) +
       (∑ c : Fin 4, Γ x lam β c * pderiv4 μ (fun z => Z z c) x) +
       pderiv4 β (pderiv4 μ (fun z => Z z lam)) x) * S x α σ ρ lam ν) -
     (∑ lam : Fin 4,
      ((∑ c : Fin 4, Z x c * pderiv4 c (fun z => Γ z lam β ν) x) -
       (∑ c : Fin 4, Γ x c β ν * pderiv4 c (fun z => Z z lam) x) +
       (∑ c : Fin 4, Γ x lam c ν * pderiv4 β (fun z => Z z c) x) +
       (∑ c : Fin 4, Γ x lam β c * pderiv4 ν (fun z => Z z c) x) +
       pderiv4 β (pderiv4 ν (fun z => Z z lam)) x) * S x α σ ρ μ lam) := by
  simp only [Fin.sum_univ_four]; ring

/-- **Exact 4D Yano `(1, 4)` Lie–Covariant Derivative Commutator (`0 sorry`)**
(Yano 1957, Ch. III; Ionescu–Klainerman `arXiv:1108.3575`, Lemma 2.2):
`ℒ_Z (∇ S) - ∇ (ℒ_Z S) = (ℒ_Z Γ) ⊙ S`. -/
theorem lieDeriv15_covDeriv14_comm
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z : VecField4}
    {S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hS : ∀ a s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S z a s r m n) U)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (β α σ ρ μ ν : Fin 4) :
    lieDeriv15_4 Z (covDeriv14_4 g S) x β α σ ρ μ ν -
      covDeriv14_4 g (lieDeriv14_4 Z S) x β α σ ρ μ ν =
    christoffelAct14_4 (lieDerivChristoffel4 Z g) S x β α σ ρ μ ν := by
  have hZ_coord : ∀ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z z a) U := fun a =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) a)).clm_apply hZ
  have hΓ_sm : ∀ s a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a b) U :=
    fun s a b => contDiffOn_christoffel4 hOpen hg hdet s a b
  have hZd : ∀ a : Fin 4, DifferentiableAt ℝ (fun z => Z z a) x := fun a =>
    ((hZ_coord a).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hpZd : ∀ c a : Fin 4, DifferentiableAt ℝ (pderiv4 c (fun z => Z z a)) x := fun c a =>
    ((contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord a) c).contDiffAt (hOpen.mem_nhds hx)).differentiableAt
      (by simp)
  have hSd : ∀ a s r m n : Fin 4, DifferentiableAt ℝ (fun z => S z a s r m n) x := fun a s r m n =>
    ((hS a s r m n).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hpSd : ∀ c a s r m n : Fin 4, DifferentiableAt ℝ (pderiv4 c (fun z => S z a s r m n)) x :=
    fun c a s r m n =>
      ((contDiffOn_pderiv4_of_isOpen hOpen (hS a s r m n) c).contDiffAt (hOpen.mem_nhds hx)).differentiableAt
        (by simp)
  have hΓd : ∀ s a b : Fin 4, DifferentiableAt ℝ (fun z => christoffel4 g z s a b) x := fun s a b =>
    ((hΓ_sm s a b).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hS_comm : ∀ c : Fin 4,
      pderiv4 c (pderiv4 β (fun z => S z α σ ρ μ ν)) x =
      pderiv4 β (pderiv4 c (fun z => S z α σ ρ μ ν)) x :=
    fun c => pderiv4_comm_of_contDiffOn hOpen (hS α σ ρ μ ν) hx c β
  unfold lieDeriv15_4
  simp_rw [pderiv4_covDeriv14_eq hSd hpSd hΓd _ β α σ ρ μ ν, hS_comm]
  unfold covDeriv14_4
  rw [pderiv4_lieDeriv14_eq hZd hpZd hSd hpSd β α σ ρ μ ν]
  unfold lieDeriv14_4 christoffelAct14_4 lieDerivChristoffel4
  generalize christoffel4 g = Γ
  have hadd_parts := congrArg₂ (· + ·)
    (lieDeriv15_covDeriv14_part1 Z S Γ x β α σ ρ μ ν)
    (lieDeriv15_covDeriv14_part2 Z S Γ x β α σ ρ μ ν)
  convert hadd_parts using 1
  · simp only [sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_mul, neg_add_rev, neg_neg,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    abel
  · abel

/-- **Covariant Leibniz Rule for `christoffelAct13_4` (`0 sorry`)**:
`∇_β (B_α ⊙ T) = (∇_β B)_α ⊙ T + B_α ⊙ (∇_β T)`. -/
theorem covDeriv14_christoffelAct13_eq
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    {B : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {T : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hB : ∀ s a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => B z s a b) U)
    (hT : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T z s r m n) U)
    {x : Vec4} (hx : x ∈ U) (β α σ ρ μ ν : Fin 4) :
    covDeriv14_4 g (christoffelAct13_4 B T) x β α σ ρ μ ν =
      christoffelAct13_4 (fun z s a l => covDeriv12_4 g B z β s a l) T x α σ ρ μ ν +
      christoffelAct13_4 B (fun z s r m n => covDeriv13_4 g T z β s r m n) x α σ ρ μ ν := by
  have hBd : ∀ s a b : Fin 4, DifferentiableAt ℝ (fun z => B z s a b) x := fun s a b =>
    ((hB s a b).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hTd : ∀ s r m n : Fin 4, DifferentiableAt ℝ (fun z => T z s r m n) x := fun s r m n =>
    ((hT s r m n).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hp_act :
      pderiv4 β (fun z => christoffelAct13_4 B T z α σ ρ μ ν) x =
        (∑ lam : Fin 4, (pderiv4 β (fun z => B z σ α lam) x * T x lam ρ μ ν +
          B x σ α lam * pderiv4 β (fun z => T z lam ρ μ ν) x)) -
        (∑ lam : Fin 4, (pderiv4 β (fun z => B z lam α ρ) x * T x σ lam μ ν +
          B x lam α ρ * pderiv4 β (fun z => T z σ lam μ ν) x)) -
        (∑ lam : Fin 4, (pderiv4 β (fun z => B z lam α μ) x * T x σ ρ lam ν +
          B x lam α μ * pderiv4 β (fun z => T z σ ρ lam ν) x)) -
        (∑ lam : Fin 4, (pderiv4 β (fun z => B z lam α ν) x * T x σ ρ μ lam +
          B x lam α ν * pderiv4 β (fun z => T z σ ρ μ lam) x)) := by
    unfold christoffelAct13_4
    have hs1 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, B z σ α lam * T z lam ρ μ ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hBd σ α lam).fun_mul (hTd lam ρ μ ν)
    have hs2 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, B z lam α ρ * T z σ lam μ ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hBd lam α ρ).fun_mul (hTd σ lam μ ν)
    have hs3 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, B z lam α μ * T z σ ρ lam ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hBd lam α μ).fun_mul (hTd σ ρ lam ν)
    have hs4 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, B z lam α ν * T z σ ρ μ lam) x :=
      DifferentiableAt.fun_sum fun lam _ => (hBd lam α ν).fun_mul (hTd σ ρ μ lam)
    rw [pderiv4_sub ((hs1.fun_sub hs2).fun_sub hs3) hs4 β,
        pderiv4_sub (hs1.fun_sub hs2) hs3 β,
        pderiv4_sub hs1 hs2 β,
        pderiv4_sum univ (f := fun lam z => B z σ α lam * T z lam ρ μ ν)
          (fun lam _ => (hBd σ α lam).fun_mul (hTd lam ρ μ ν)) β,
        pderiv4_sum univ (f := fun lam z => B z lam α ρ * T z σ lam μ ν)
          (fun lam _ => (hBd lam α ρ).fun_mul (hTd σ lam μ ν)) β,
        pderiv4_sum univ (f := fun lam z => B z lam α μ * T z σ ρ lam ν)
          (fun lam _ => (hBd lam α μ).fun_mul (hTd σ ρ lam ν)) β,
        pderiv4_sum univ (f := fun lam z => B z lam α ν * T z σ ρ μ lam)
          (fun lam _ => (hBd lam α ν).fun_mul (hTd σ ρ μ lam)) β]
    congr 1
    · congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hBd σ α lam) (hTd lam ρ μ ν) β
        · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hBd lam α ρ) (hTd σ lam μ ν) β
      · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hBd lam α μ) (hTd σ ρ lam ν) β
    · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hBd lam α ν) (hTd σ ρ μ lam) β
  unfold covDeriv14_4
  rw [hp_act]
  unfold christoffelAct13_4 covDeriv12_4 covDeriv13_4
  simp only [Fin.sum_univ_four]
  ring

/-- **Exact 4D Pure-Vacuum Linearized Curvature Divergence Identity (`0 sorry`)**
(Ionescu–Klainerman `arXiv:1108.3575`, Lemma 2.4):
In any smooth 4D pure-vacuum spacetime (`SatisfiesEinsteinVacuum4 g Ω`, `Ric(g) = 0`), for any
smooth vector field `Z ∈ C^∞(U)` on an open subset `U ⊆ Ω`,
`∑_α (∇_α (ℒ_Z Riem))^α_{ρμν} = - ∑_α ((ℒ_Z Γ)_α ⊙ Riem)^α_{ρμν}`. -/
theorem linearized_riemann4_divergence_of_einsteinVacuum
    {g : Sym2Field4} {Z : VecField4} {Ω U : Set Vec4}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    (hOpenU : IsOpen U) (hU_Ω : U ⊆ Ω)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    {x : Vec4} (hx : x ∈ U) (ρ μ ν : Fin 4) :
    ∑ α : Fin 4, covDeriv13_4 g (lieDerivRiemann4 Z g) x α α ρ μ ν =
      - ∑ α : Fin 4, christoffelAct13_4 (lieDerivChristoffel4 Z g) (riemann4 g) x α α ρ μ ν := by
  have hgU : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z a b) U :=
    fun a b => (hVac.smooth a b).mono hU_Ω
  have hSymmU : ∀ z ∈ U, (g z).IsSymm := fun z hz => (hVac.lorentzian z (hU_Ω hz)).isSymm
  have hdetU : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => (hVac.lorentzian z (hU_Ω hz)).det_neg.ne
  have hΓ_sm : ∀ s a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a b) U :=
    fun s a b => contDiffOn_christoffel4 hOpenU hgU hdetU s a b
  have hR_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z s r m n) U := by
    intro s r m n; unfold riemann4
    exact ((contDiffOn_pderiv4_of_isOpen hOpenU (hΓ_sm s n r) m).sub
      (contDiffOn_pderiv4_of_isOpen hOpenU (hΓ_sm s m r) n)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm s m lam).mul (hΓ_sm lam n r)).sub ((hΓ_sm s n lam).mul (hΓ_sm lam m r)))
  have hcovR_sm : ∀ a s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv13_4 g (riemann4 g) z a s r m n) U := by
    intro a s r m n; unfold covDeriv13_4
    exact ((((contDiffOn_pderiv4_of_isOpen hOpenU (hR_sm s r m n) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hR_sm lam r m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a r).mul (hR_sm s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a m).mul (hR_sm s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a n).mul (hR_sm s r m lam))
  have hSd : ∀ a s r m n : Fin 4,
      DifferentiableAt ℝ (fun z => covDeriv13_4 g (riemann4 g) z a s r m n) x :=
    fun a s r m n => ((hcovR_sm a s r m n).contDiffAt (hOpenU.mem_nhds hx)).differentiableAt (by simp)
  have hdiv_zero : ∀ r m n : Fin 4,
      ∑ α : Fin 4, covDeriv13_4 g (riemann4 g) x α α r m n = 0 :=
    fun r m n => (riemann4_divergence_eq_zero_of_einsteinVacuum hVac (hU_Ω hx)).1 r m n
  have hp_div_zero : ∀ c : Fin 4,
      ∑ α : Fin 4, pderiv4 c (fun z => covDeriv13_4 g (riemann4 g) z α α ρ μ ν) x = 0 := by
    intro c
    rw [← pderiv4_sum univ (fun α _ => hSd α α ρ μ ν) c]
    have hev : (fun z => ∑ α : Fin 4, covDeriv13_4 g (riemann4 g) z α α ρ μ ν) =ᶠ[nhds x]
        fun _ => (0 : ℝ) := by
      filter_upwards [hOpenU.mem_nhds hx] with z hz
      exact (riemann4_divergence_eq_zero_of_einsteinVacuum hVac (hU_Ω hz)).1 ρ μ ν
    rw [pderiv4_congr_nhds hev c]; unfold pderiv4; simp
  have hlie_trace_zero :
      ∑ α : Fin 4, lieDeriv14_4 Z (covDeriv13_4 g (riemann4 g)) x α α ρ μ ν = 0 := by
    unfold lieDeriv14_4
    have h1 :
        ∑ α : Fin 4,
          ((∑ c : Fin 4, Z x c * pderiv4 c (fun z => covDeriv13_4 g (riemann4 g) z α α ρ μ ν) x) -
           (∑ c : Fin 4, covDeriv13_4 g (riemann4 g) x α c ρ μ ν * pderiv4 c (fun z => Z z α) x) +
           (∑ c : Fin 4, covDeriv13_4 g (riemann4 g) x c α ρ μ ν * pderiv4 α (fun z => Z z c) x) +
           (∑ c : Fin 4, covDeriv13_4 g (riemann4 g) x α α c μ ν * pderiv4 ρ (fun z => Z z c) x) +
           (∑ c : Fin 4, covDeriv13_4 g (riemann4 g) x α α ρ c ν * pderiv4 μ (fun z => Z z c) x) +
           (∑ c : Fin 4, covDeriv13_4 g (riemann4 g) x α α ρ μ c * pderiv4 ν (fun z => Z z c) x)) =
        (∑ c : Fin 4, Z x c * (∑ α : Fin 4, pderiv4 c (fun z => covDeriv13_4 g (riemann4 g) z α α ρ μ ν) x)) +
        (∑ c : Fin 4, (∑ α : Fin 4, covDeriv13_4 g (riemann4 g) x α α c μ ν) * pderiv4 ρ (fun z => Z z c) x) +
        (∑ c : Fin 4, (∑ α : Fin 4, covDeriv13_4 g (riemann4 g) x α α ρ c ν) * pderiv4 μ (fun z => Z z c) x) +
        (∑ c : Fin 4, (∑ α : Fin 4, covDeriv13_4 g (riemann4 g) x α α ρ μ c) * pderiv4 ν (fun z => Z z c) x) := by
      simp only [Fin.sum_univ_four]; ring
    rw [h1]
    simp_rw [hp_div_zero, hdiv_zero, mul_zero, zero_mul]
    simp
  have hsum_comm :
      (∑ α : Fin 4, lieDeriv14_4 Z (covDeriv13_4 g (riemann4 g)) x α α ρ μ ν) -
      (∑ α : Fin 4, covDeriv13_4 g (lieDeriv13_4 Z (riemann4 g)) x α α ρ μ ν) =
      ∑ α : Fin 4, christoffelAct13_4 (lieDerivChristoffel4 Z g) (riemann4 g) x α α ρ μ ν := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ =>
      lieDeriv14_covDeriv13_comm hOpenU hgU hZ hR_sm hdetU hx α α ρ μ ν
  have hdef : lieDeriv13_4 Z (riemann4 g) = lieDerivRiemann4 Z g := rfl
  rw [hlie_trace_zero, hdef] at hsum_comm
  linarith

/-- **Exact 4D Full 64-Component Transverse Transport Identity for `ℒ_Z Γ` (`0 sorry`)**:
Contracting Yano's curvature Lie-derivative identity with `L₀^μ` yields the radial covariant
derivative of all components `(ℒ_Z Γ)^σ_{νρ}` along `L₀`:
`∇_{L₀} (ℒ_Z Γ)^σ_{νρ} = L₀^μ (ℒ_Z Riem)^σ_{ρμν} + (∇_ν b)^σ_ρ - (∇_ν L₀)^μ (ℒ_Z Γ)^σ_{μρ}`. -/
theorem transverse_geodesic_transport_full_lieDerivChristoffel4
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z L₀ : VecField4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (σ ν ρ : Fin 4) :
    ∑ μ : Fin 4, L₀ x μ * covDeriv12_4 g (lieDerivChristoffel4 Z g) x μ σ ν ρ =
      (∑ μ : Fin 4, L₀ x μ * lieDerivRiemann4 Z g x σ ρ μ ν) +
      covDeriv11_4 g (transverseChristoffelDef4 Z L₀ g) x ν σ ρ -
      (∑ μ : Fin 4, covDerivVec10_4 g L₀ x ν μ * lieDerivChristoffel4 Z g x σ μ ρ) := by
  have hZ_coord : ∀ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z z a) U := fun a =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) a)).clm_apply hZ
  have hL₀_coord : ∀ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => L₀ z a) U := fun a =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) a)).clm_apply hL₀
  have hΓ_sm : ∀ s a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a b) U :=
    fun s a b => contDiffOn_christoffel4 hOpen hg hdet s a b
  have hB_sm : ∀ s a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivChristoffel4 Z g z s a b) U := by
    intro s a b; unfold lieDerivChristoffel4
    exact ((((ContDiffOn.sum fun c _ => (hZ_coord c).mul
      (contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm s a b) c)).sub
      (ContDiffOn.sum fun c _ => (hΓ_sm c a b).mul
        (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord s) c))).add
      (ContDiffOn.sum fun c _ => (hΓ_sm s c b).mul
        (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord c) a))).add
      (ContDiffOn.sum fun c _ => (hΓ_sm s a c).mul
        (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord c) b))).add
      (contDiffOn_pderiv4_of_isOpen hOpen (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord s) b) a)
  have hL₀d : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z => L₀ z μ) x := fun μ =>
    ((hL₀_coord μ).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hBd : ∀ s a b : Fin 4, DifferentiableAt ℝ (fun z => lieDerivChristoffel4 Z g z s a b) x :=
    fun s a b => ((hB_sm s a b).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hyano : ∀ μ : Fin 4,
      lieDerivRiemann4 Z g x σ ρ μ ν =
        covDeriv12_4 g (lieDerivChristoffel4 Z g) x μ σ ν ρ -
        covDeriv12_4 g (lieDerivChristoffel4 Z g) x ν σ μ ρ :=
    fun μ => lieDerivRiemann4_eq_covDeriv_lieDerivChristoffel4 hOpen hg hZ hSymm hdet hx σ ρ μ ν
  have hsymB : ∀ s a b : Fin 4,
      lieDerivChristoffel4 Z g x s a b = lieDerivChristoffel4 Z g x s b a :=
    fun s a b => lieDerivChristoffel4_symm hOpen hg hZ hSymm hdet hx s a b
  have hp_b :
      pderiv4 ν (fun z => transverseChristoffelDef4 Z L₀ g z σ ρ) x =
        ∑ μ : Fin 4, (pderiv4 ν (fun z => L₀ z μ) x * lieDerivChristoffel4 Z g x σ μ ρ +
          L₀ x μ * pderiv4 ν (fun z => lieDerivChristoffel4 Z g z σ μ ρ) x) := by
    have hev : (fun z => transverseChristoffelDef4 Z L₀ g z σ ρ) =ᶠ[nhds x]
        fun z => ∑ μ : Fin 4, L₀ z μ * lieDerivChristoffel4 Z g z σ μ ρ := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      unfold transverseChristoffelDef4
      refine Finset.sum_congr rfl fun μ _ => by
        rw [lieDerivChristoffel4_symm hOpen hg hZ hSymm hdet hz σ ρ μ]
    rw [pderiv4_congr_nhds hev ν,
        pderiv4_sum univ (f := fun μ z => L₀ z μ * lieDerivChristoffel4 Z g z σ μ ρ)
          (fun μ _ => (hL₀d μ).fun_mul (hBd σ μ ρ)) ν]
    refine Finset.sum_congr rfl fun μ _ => pderiv4_mul (hL₀d μ) (hBd σ μ ρ) ν
  have hb_sym : ∀ s a : Fin 4,
      transverseChristoffelDef4 Z L₀ g x s a =
        ∑ μ : Fin 4, L₀ x μ * lieDerivChristoffel4 Z g x s μ a := by
    intro s a
    unfold transverseChristoffelDef4
    refine Finset.sum_congr rfl fun μ _ => by rw [hsymB s a μ]
  simp_rw [hyano]
  unfold covDeriv11_4
  rw [hp_b]
  simp_rw [hb_sym]
  unfold covDeriv12_4 covDerivVec10_4
  simp only [Fin.sum_univ_four]
  ring

private lemma lieDeriv13_sum_contr15
    {Z : VecField4} {G : Vec4 → Fin 4 → Fin 4 → ℝ}
    {Q : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {x : Vec4}
    (hGd : ∀ b a : Fin 4, DifferentiableAt ℝ (fun z => G z b a) x)
    (hQd : ∀ b a s r m n : Fin 4, DifferentiableAt ℝ (fun z => Q z b a s r m n) x)
    (σ ρ μ ν : Fin 4) :
    lieDeriv13_4 Z (fun z s r m n => ∑ α : Fin 4, ∑ β : Fin 4, G z β α * Q z β α s r m n)
      x σ ρ μ ν =
    (∑ α : Fin 4, ∑ β : Fin 4, lieDeriv20_4 Z G x β α * Q x β α σ ρ μ ν) +
    (∑ α : Fin 4, ∑ β : Fin 4, G x β α * lieDeriv15_4 Z Q x β α σ ρ μ ν) := by
  have hp_sum : ∀ c : Fin 4,
      pderiv4 c (fun z => ∑ α : Fin 4, ∑ β : Fin 4, G z β α * Q z β α σ ρ μ ν) x =
        ∑ α : Fin 4, ∑ β : Fin 4,
          (pderiv4 c (fun z => G z β α) x * Q x β α σ ρ μ ν +
           G x β α * pderiv4 c (fun z => Q z β α σ ρ μ ν) x) := by
    intro c
    rw [pderiv4_sum univ (f := fun α z => ∑ β : Fin 4, G z β α * Q z β α σ ρ μ ν)
      (fun α _ => DifferentiableAt.fun_sum fun β _ => (hGd β α).fun_mul (hQd β α σ ρ μ ν)) c]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pderiv4_sum univ (f := fun β z => G z β α * Q z β α σ ρ μ ν)
      (fun β _ => (hGd β α).fun_mul (hQd β α σ ρ μ ν)) c]
    refine Finset.sum_congr rfl fun β _ => pderiv4_mul (hGd β α) (hQd β α σ ρ μ ν) c
  unfold lieDeriv13_4
  simp_rw [hp_sum]
  unfold lieDeriv20_4 lieDeriv15_4
  simp only [Fin.sum_univ_four]
  ring

private lemma lieDeriv15_add
    {Z : VecField4} {Q₁ Q₂ : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {x : Vec4}
    {β α σ ρ μ ν : Fin 4}
    (hQ₁ : DifferentiableAt ℝ (fun z => Q₁ z β α σ ρ μ ν) x)
    (hQ₂ : DifferentiableAt ℝ (fun z => Q₂ z β α σ ρ μ ν) x) :
    lieDeriv15_4 Z (fun z b a s r m n => Q₁ z b a s r m n + Q₂ z b a s r m n) x β α σ ρ μ ν =
      lieDeriv15_4 Z Q₁ x β α σ ρ μ ν + lieDeriv15_4 Z Q₂ x β α σ ρ μ ν := by
  unfold lieDeriv15_4
  have hp : ∀ c : Fin 4,
      pderiv4 c (fun z => Q₁ z β α σ ρ μ ν + Q₂ z β α σ ρ μ ν) x =
        pderiv4 c (fun z => Q₁ z β α σ ρ μ ν) x + pderiv4 c (fun z => Q₂ z β α σ ρ μ ν) x :=
    fun c => pderiv4_add_loc hQ₁ hQ₂ c
  simp_rw [hp]
  simp only [Fin.sum_univ_four]; ring

private lemma lieDeriv15_sub
    {Z : VecField4} {Q₁ Q₂ : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {x : Vec4}
    {β α σ ρ μ ν : Fin 4}
    (hQ₁ : DifferentiableAt ℝ (fun z => Q₁ z β α σ ρ μ ν) x)
    (hQ₂ : DifferentiableAt ℝ (fun z => Q₂ z β α σ ρ μ ν) x) :
    lieDeriv15_4 Z (fun z b a s r m n => Q₁ z b a s r m n - Q₂ z b a s r m n) x β α σ ρ μ ν =
      lieDeriv15_4 Z Q₁ x β α σ ρ μ ν - lieDeriv15_4 Z Q₂ x β α σ ρ μ ν := by
  unfold lieDeriv15_4
  have hp : ∀ c : Fin 4,
      pderiv4 c (fun z => Q₁ z β α σ ρ μ ν - Q₂ z β α σ ρ μ ν) x =
        pderiv4 c (fun z => Q₁ z β α σ ρ μ ν) x - pderiv4 c (fun z => Q₂ z β α σ ρ μ ν) x :=
    fun c => pderiv4_sub hQ₁ hQ₂ c
  simp_rw [hp]
  simp only [Fin.sum_univ_four]; ring

private lemma lieDeriv15_penroseQuadForm4
    {Z : VecField4} {T : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {x : Vec4}
    (hTd : ∀ s r m n : Fin 4, DifferentiableAt ℝ (fun z => T z s r m n) x)
    (β α σ ρ μ ν : Fin 4) :
    lieDeriv15_4 Z (penroseQuadForm4 T T) x β α σ ρ μ ν =
      penroseQuadForm4 (lieDeriv13_4 Z T) T x β α σ ρ μ ν +
      penroseQuadForm4 T (lieDeriv13_4 Z T) x β α σ ρ μ ν := by
  let term1 : (Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →
      (Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →
      Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun R₁ R₂ z b a s r m n => ∑ lam : Fin 4, R₁ z s lam b m * R₂ z lam r n a
  let term2 : (Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →
      (Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →
      Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun R₁ R₂ z b a s r m n => ∑ lam : Fin 4, R₁ z lam r b m * R₂ z s lam n a
  let term3 : (Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →
      (Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →
      Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun R₁ R₂ z b a s r m n => ∑ lam : Fin 4, R₁ z lam n b m * R₂ z s r lam a
  let term4 : (Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →
      (Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →
      Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun R₁ R₂ z b a s r m n => ∑ lam : Fin 4, R₁ z lam a b m * R₂ z s r n lam
  have ht1 : ∀ b a s r m n : Fin 4,
      lieDeriv15_4 Z (term1 T T) x b a s r m n =
        term1 (lieDeriv13_4 Z T) T x b a s r m n + term1 T (lieDeriv13_4 Z T) x b a s r m n := by
    intro b a s r m n
    have hp : ∀ c : Fin 4,
        pderiv4 c (fun z => term1 T T z b a s r m n) x =
          ∑ lam : Fin 4, (pderiv4 c (fun z => T z s lam b m) x * T x lam r n a +
            T x s lam b m * pderiv4 c (fun z => T z lam r n a) x) := by
      intro c; dsimp only [term1]
      rw [pderiv4_sum univ (f := fun lam z => T z s lam b m * T z lam r n a)
        (fun lam _ => (hTd s lam b m).fun_mul (hTd lam r n a)) c]
      refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hTd s lam b m) (hTd lam r n a) c
    unfold lieDeriv15_4; simp_rw [hp]; dsimp only [term1]; unfold lieDeriv13_4
    simp only [Fin.sum_univ_four]; ring
  have ht2 : ∀ b a s r m n : Fin 4,
      lieDeriv15_4 Z (term2 T T) x b a s r m n =
        term2 (lieDeriv13_4 Z T) T x b a s r m n + term2 T (lieDeriv13_4 Z T) x b a s r m n := by
    intro b a s r m n
    have hp : ∀ c : Fin 4,
        pderiv4 c (fun z => term2 T T z b a s r m n) x =
          ∑ lam : Fin 4, (pderiv4 c (fun z => T z lam r b m) x * T x s lam n a +
            T x lam r b m * pderiv4 c (fun z => T z s lam n a) x) := by
      intro c; dsimp only [term2]
      rw [pderiv4_sum univ (f := fun lam z => T z lam r b m * T z s lam n a)
        (fun lam _ => (hTd lam r b m).fun_mul (hTd s lam n a)) c]
      refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hTd lam r b m) (hTd s lam n a) c
    unfold lieDeriv15_4; simp_rw [hp]; dsimp only [term2]; unfold lieDeriv13_4
    simp only [Fin.sum_univ_four]; ring
  have ht3 : ∀ b a s r m n : Fin 4,
      lieDeriv15_4 Z (term3 T T) x b a s r m n =
        term3 (lieDeriv13_4 Z T) T x b a s r m n + term3 T (lieDeriv13_4 Z T) x b a s r m n := by
    intro b a s r m n
    have hp : ∀ c : Fin 4,
        pderiv4 c (fun z => term3 T T z b a s r m n) x =
          ∑ lam : Fin 4, (pderiv4 c (fun z => T z lam n b m) x * T x s r lam a +
            T x lam n b m * pderiv4 c (fun z => T z s r lam a) x) := by
      intro c; dsimp only [term3]
      rw [pderiv4_sum univ (f := fun lam z => T z lam n b m * T z s r lam a)
        (fun lam _ => (hTd lam n b m).fun_mul (hTd s r lam a)) c]
      refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hTd lam n b m) (hTd s r lam a) c
    unfold lieDeriv15_4; simp_rw [hp]; dsimp only [term3]; unfold lieDeriv13_4
    simp only [Fin.sum_univ_four]; ring
  have ht4 : ∀ b a s r m n : Fin 4,
      lieDeriv15_4 Z (term4 T T) x b a s r m n =
        term4 (lieDeriv13_4 Z T) T x b a s r m n + term4 T (lieDeriv13_4 Z T) x b a s r m n := by
    intro b a s r m n
    have hp : ∀ c : Fin 4,
        pderiv4 c (fun z => term4 T T z b a s r m n) x =
          ∑ lam : Fin 4, (pderiv4 c (fun z => T z lam a b m) x * T x s r n lam +
            T x lam a b m * pderiv4 c (fun z => T z s r n lam) x) := by
      intro c; dsimp only [term4]
      rw [pderiv4_sum univ (f := fun lam z => T z lam a b m * T z s r n lam)
        (fun lam _ => (hTd lam a b m).fun_mul (hTd s r n lam)) c]
      refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hTd lam a b m) (hTd s r n lam) c
    unfold lieDeriv15_4; simp_rw [hp]; dsimp only [term4]; unfold lieDeriv13_4
    simp only [Fin.sum_univ_four]; ring
  let halfQ : (Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →
      (Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →
      Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun R₁ R₂ z b a s r m n =>
      term1 R₁ R₂ z b a s r m n - term2 R₁ R₂ z b a s r m n -
      term3 R₁ R₂ z b a s r m n - term4 R₁ R₂ z b a s r m n
  have hd1 : ∀ b a s r m n : Fin 4, DifferentiableAt ℝ (fun z => term1 T T z b a s r m n) x :=
    fun b a s r m n => DifferentiableAt.fun_sum fun lam _ => (hTd s lam b m).fun_mul (hTd lam r n a)
  have hd2 : ∀ b a s r m n : Fin 4, DifferentiableAt ℝ (fun z => term2 T T z b a s r m n) x :=
    fun b a s r m n => DifferentiableAt.fun_sum fun lam _ => (hTd lam r b m).fun_mul (hTd s lam n a)
  have hd3 : ∀ b a s r m n : Fin 4, DifferentiableAt ℝ (fun z => term3 T T z b a s r m n) x :=
    fun b a s r m n => DifferentiableAt.fun_sum fun lam _ => (hTd lam n b m).fun_mul (hTd s r lam a)
  have hd4 : ∀ b a s r m n : Fin 4, DifferentiableAt ℝ (fun z => term4 T T z b a s r m n) x :=
    fun b a s r m n => DifferentiableAt.fun_sum fun lam _ => (hTd lam a b m).fun_mul (hTd s r n lam)
  have hhalf_d : ∀ b a s r m n : Fin 4, DifferentiableAt ℝ (fun z => halfQ T T z b a s r m n) x :=
    fun b a s r m n => (((hd1 b a s r m n).fun_sub (hd2 b a s r m n)).fun_sub (hd3 b a s r m n)).fun_sub
      (hd4 b a s r m n)
  have hhalf_eq : ∀ b a s r m n : Fin 4,
      lieDeriv15_4 Z (halfQ T T) x b a s r m n =
        halfQ (lieDeriv13_4 Z T) T x b a s r m n + halfQ T (lieDeriv13_4 Z T) x b a s r m n := by
    intro b a s r m n
    dsimp only [halfQ]
    rw [lieDeriv15_sub (((hd1 b a s r m n).fun_sub (hd2 b a s r m n)).fun_sub (hd3 b a s r m n)) (hd4 b a s r m n),
        lieDeriv15_sub ((hd1 b a s r m n).fun_sub (hd2 b a s r m n)) (hd3 b a s r m n),
        lieDeriv15_sub (hd1 b a s r m n) (hd2 b a s r m n),
        ht1 b a s r m n, ht2 b a s r m n, ht3 b a s r m n, ht4 b a s r m n]
    ring
  have hpen_def : penroseQuadForm4 T T = fun z b a s r m n =>
      halfQ T T z b a s r m n + halfQ T T z b m s r n a := rfl
  rw [hpen_def,
      lieDeriv15_add (Q₁ := halfQ T T) (Q₂ := fun z b a s r m n => halfQ T T z b m s r n a)
        (hhalf_d β α σ ρ μ ν) (hhalf_d β μ σ ρ ν α),
      hhalf_eq β α σ ρ μ ν]
  have hperm :
      lieDeriv15_4 Z (fun z b a s r m n => halfQ T T z b m s r n a) x β α σ ρ μ ν =
        lieDeriv15_4 Z (halfQ T T) x β μ σ ρ ν α := by
    unfold lieDeriv15_4; simp only [Fin.sum_univ_four]; ring
  rw [hperm, hhalf_eq β μ σ ρ ν α]
  change _ = (halfQ (lieDeriv13_4 Z T) T x β α σ ρ μ ν + halfQ (lieDeriv13_4 Z T) T x β μ σ ρ ν α) +
    (halfQ T (lieDeriv13_4 Z T) x β α σ ρ μ ν + halfQ T (lieDeriv13_4 Z T) x β μ σ ρ ν α)
  ring

/-- **Exact 4D Pure-Vacuum Linearized Penrose Curvature Wave Equation (`0 sorry`)**
(Ionescu–Klainerman `arXiv:1108.3575`, §2.1, Lemma 2.8):
In any smooth 4D pure-vacuum spacetime (`SatisfiesEinsteinVacuum4 g Ω`, `Ric(g) = 0`), for any
smooth vector field `Z ∈ C^∞(U)` on an open subset `U ⊆ Ω`, the covariant geometric wave operator
`(□_g (ℒ_Z Riem))^σ_{ρμν} = ∑_{α, β} g^{βα} (∇_β ∇_α (ℒ_Z Riem))^σ_{ρμν}` equals an explicit
closed-form linear tensorial expression in `(ℒ_Z g, ℒ_Z Γ, ∇(ℒ_Z Γ), ℒ_Z Riem)` with background
coefficients `(g⁻¹, Riem, ∇Riem, ∇²Riem)` and zero derivatives of `ℒ_Z Riem` or `∇²(ℒ_Z Γ)`. -/
theorem linearized_penrose_wave_equation_lieDerivRiemann4
    {g : Sym2Field4} {Z : VecField4} {Ω U : Set Vec4}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    (hOpenU : IsOpen U) (hU_Ω : U ⊆ Ω)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    {x : Vec4} (hx : x ∈ U) (σ ρ μ ν : Fin 4) :
    ∑ α : Fin 4, ∑ β : Fin 4,
        (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g (lieDerivRiemann4 Z g)) x β α σ ρ μ ν =
      (∑ α : Fin 4, ∑ β : Fin 4,
        (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ β p * lieDerivMetric4 Z g x p q * (g x)⁻¹ q α) *
          (covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
           penroseQuadForm4 (riemann4 g) (riemann4 g) x β α σ ρ μ ν)) -
      (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
        (christoffelAct14_4 (lieDerivChristoffel4 Z g) (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
         christoffelAct13_4 (fun z s a l => covDeriv12_4 g (lieDerivChristoffel4 Z g) z β s a l)
           (riemann4 g) x α σ ρ μ ν +
         christoffelAct13_4 (lieDerivChristoffel4 Z g)
           (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x α σ ρ μ ν +
         penroseQuadForm4 (lieDerivRiemann4 Z g) (riemann4 g) x β α σ ρ μ ν +
         penroseQuadForm4 (riemann4 g) (lieDerivRiemann4 Z g) x β α σ ρ μ ν)) := by
  have hgU : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z a b) U :=
    fun a b => (hVac.smooth a b).mono hU_Ω
  have hSymmU : ∀ z ∈ U, (g z).IsSymm := fun z hz => (hVac.lorentzian z (hU_Ω hz)).isSymm
  have hdetU : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => (hVac.lorentzian z (hU_Ω hz)).det_neg.ne
  have hZ_coord : ∀ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z z a) U := fun a =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) a)).clm_apply hZ
  have hginv_sm : ∀ b a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (g z)⁻¹ b a) U :=
    fun b a => contDiffOn_matrix4_inv hgU hdetU b a
  have hΓ_sm : ∀ s a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a b) U :=
    fun s a b => contDiffOn_christoffel4 hOpenU hgU hdetU s a b
  have hR_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z s r m n) U := by
    intro s r m n; unfold riemann4
    exact ((contDiffOn_pderiv4_of_isOpen hOpenU (hΓ_sm s n r) m).sub
      (contDiffOn_pderiv4_of_isOpen hOpenU (hΓ_sm s m r) n)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm s m lam).mul (hΓ_sm lam n r)).sub ((hΓ_sm s n lam).mul (hΓ_sm lam m r)))
  have hcovR_sm : ∀ a s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv13_4 g (riemann4 g) z a s r m n) U := by
    intro a s r m n; unfold covDeriv13_4
    exact ((((contDiffOn_pderiv4_of_isOpen hOpenU (hR_sm s r m n) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hR_sm lam r m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a r).mul (hR_sm s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a m).mul (hR_sm s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a n).mul (hR_sm s r m lam))
  have hcov2R_sm : ∀ b a s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z b a s r m n) U := by
    intro b a s r m n; unfold covDeriv14_4
    exact (((((contDiffOn_pderiv4_of_isOpen hOpenU (hcovR_sm a s r m n) b).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s b lam).mul (hcovR_sm a lam r m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam b a).mul (hcovR_sm lam s r m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam b r).mul (hcovR_sm a s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam b m).mul (hcovR_sm a s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam b n).mul (hcovR_sm a s r m lam))
  have hB_sm : ∀ s a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivChristoffel4 Z g z s a b) U := by
    intro s a b; unfold lieDerivChristoffel4
    exact ((((ContDiffOn.sum fun c _ => (hZ_coord c).mul
      (contDiffOn_pderiv4_of_isOpen hOpenU (hΓ_sm s a b) c)).sub
      (ContDiffOn.sum fun c _ => (hΓ_sm c a b).mul
        (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord s) c))).add
      (ContDiffOn.sum fun c _ => (hΓ_sm s c b).mul
        (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord c) a))).add
      (ContDiffOn.sum fun c _ => (hΓ_sm s a c).mul
        (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord c) b))).add
      (contDiffOn_pderiv4_of_isOpen hOpenU (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord s) b) a)
  have hgid : ∀ b a : Fin 4, DifferentiableAt ℝ (fun z => (g z)⁻¹ b a) x := fun b a =>
    ((hginv_sm b a).contDiffAt (hOpenU.mem_nhds hx)).differentiableAt (by simp)
  have hRd : ∀ s r m n : Fin 4, DifferentiableAt ℝ (fun z => riemann4 g z s r m n) x :=
    fun s r m n => ((hR_sm s r m n).contDiffAt (hOpenU.mem_nhds hx)).differentiableAt (by simp)
  have hQd_quad : ∀ b a s r m n : Fin 4,
      DifferentiableAt ℝ (fun z => penroseQuadForm4 (riemann4 g) (riemann4 g) z b a s r m n) x := by
    intro b a s r m n; unfold penroseQuadForm4
    exact (((((DifferentiableAt.fun_sum fun lam _ => (hRd s lam b m).fun_mul (hRd lam r n a)).fun_sub
      (DifferentiableAt.fun_sum fun lam _ => (hRd lam r b m).fun_mul (hRd s lam n a))).fun_sub
      (DifferentiableAt.fun_sum fun lam _ => (hRd lam n b m).fun_mul (hRd s r lam a))).fun_sub
      (DifferentiableAt.fun_sum fun lam _ => (hRd lam a b m).fun_mul (hRd s r n lam))).fun_add
      ((((DifferentiableAt.fun_sum fun lam _ => (hRd s lam b n).fun_mul (hRd lam r a m)).fun_sub
      (DifferentiableAt.fun_sum fun lam _ => (hRd lam r b n).fun_mul (hRd s lam a m))).fun_sub
      (DifferentiableAt.fun_sum fun lam _ => (hRd lam a b n).fun_mul (hRd s r lam m))).fun_sub
      (DifferentiableAt.fun_sum fun lam _ => (hRd lam m b n).fun_mul (hRd s r a lam))))
  have hleib_quad : ∀ β α : Fin 4,
      lieDeriv15_4 Z (penroseQuadForm4 (riemann4 g) (riemann4 g)) x β α σ ρ μ ν =
        penroseQuadForm4 (lieDerivRiemann4 Z g) (riemann4 g) x β α σ ρ μ ν +
        penroseQuadForm4 (riemann4 g) (lieDerivRiemann4 Z g) x β α σ ρ μ ν :=
    fun β α => lieDeriv15_penroseQuadForm4 hRd β α σ ρ μ ν
  -- Apply lieDeriv13_4 to the exact vacuum Penrose wave equation (BoxR + QuadR = 0 on U)
  let Q_tot : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun z b a s r m n =>
      covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z b a s r m n +
      penroseQuadForm4 (riemann4 g) (riemann4 g) z b a s r m n
  have hcov2Rd : ∀ b a s r m n : Fin 4,
      DifferentiableAt ℝ (fun z => covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z b a s r m n) x :=
    fun b a s r m n => ((hcov2R_sm b a s r m n).contDiffAt (hOpenU.mem_nhds hx)).differentiableAt (by simp)
  have hQtot_d : ∀ b a s r m n : Fin 4, DifferentiableAt ℝ (fun z => Q_tot z b a s r m n) x :=
    fun b a s r m n => (hcov2Rd b a s r m n).fun_add (hQd_quad b a s r m n)
  have hpen_zero : ∀ z ∈ U, ∀ s r m n : Fin 4,
      ∑ α : Fin 4, ∑ β : Fin 4, (g z)⁻¹ β α * Q_tot z β α s r m n = 0 := by
    intro z hz s r m n
    have hp := penrose_einstein_vacuum_riemann_wave_equation hVac (hU_Ω hz) s r m n
    change (∑ α : Fin 4, ∑ β : Fin 4, (g z)⁻¹ β α *
        covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z β α s r m n) =
      - ∑ α : Fin 4, ∑ β : Fin 4, (g z)⁻¹ β α *
        penroseQuadForm4 (riemann4 g) (riemann4 g) z β α s r m n at hp
    have hsplit_z :
        ∑ α : Fin 4, ∑ β : Fin 4, (g z)⁻¹ β α * Q_tot z β α s r m n =
          (∑ α : Fin 4, ∑ β : Fin 4, (g z)⁻¹ β α *
            covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z β α s r m n) +
          (∑ α : Fin 4, ∑ β : Fin 4, (g z)⁻¹ β α *
            penroseQuadForm4 (riemann4 g) (riemann4 g) z β α s r m n) := by
      dsimp only [Q_tot]
      simp only [Fin.sum_univ_four]; ring
    linarith [hp, hsplit_z]
  have hlie_tot_zero :
      lieDeriv13_4 Z (fun z s r m n => ∑ α : Fin 4, ∑ β : Fin 4, (g z)⁻¹ β α * Q_tot z β α s r m n)
        x σ ρ μ ν = 0 := by
    unfold lieDeriv13_4
    have hp0 : ∀ c : Fin 4,
        pderiv4 c (fun z => ∑ α : Fin 4, ∑ β : Fin 4, (g z)⁻¹ β α * Q_tot z β α σ ρ μ ν) x = 0 := by
      intro c
      have hev : (fun z => ∑ α : Fin 4, ∑ β : Fin 4, (g z)⁻¹ β α * Q_tot z β α σ ρ μ ν) =ᶠ[nhds x]
          fun _ => (0 : ℝ) := by
        filter_upwards [hOpenU.mem_nhds hx] with z hz
        exact hpen_zero z hz σ ρ μ ν
      rw [pderiv4_congr_nhds hev c]; unfold pderiv4; simp
    simp_rw [hp0, hpen_zero x hx, mul_zero, zero_mul]
    simp
  have hexpand := lieDeriv13_sum_contr15 (Z := Z) hgid hQtot_d σ ρ μ ν
  rw [hlie_tot_zero] at hexpand
  have hlie_Qtot : ∀ β α : Fin 4,
      lieDeriv15_4 Z Q_tot x β α σ ρ μ ν =
        covDeriv14_4 g (covDeriv13_4 g (lieDerivRiemann4 Z g)) x β α σ ρ μ ν +
        christoffelAct14_4 (lieDerivChristoffel4 Z g) (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
        christoffelAct13_4 (fun z s a l => covDeriv12_4 g (lieDerivChristoffel4 Z g) z β s a l)
          (riemann4 g) x α σ ρ μ ν +
        christoffelAct13_4 (lieDerivChristoffel4 Z g)
          (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x α σ ρ μ ν +
        penroseQuadForm4 (lieDerivRiemann4 Z g) (riemann4 g) x β α σ ρ μ ν +
        penroseQuadForm4 (riemann4 g) (lieDerivRiemann4 Z g) x β α σ ρ μ ν := by
    intro β α
    have h15_add :
        lieDeriv15_4 Z Q_tot x β α σ ρ μ ν =
          lieDeriv15_4 Z (covDeriv14_4 g (covDeriv13_4 g (riemann4 g))) x β α σ ρ μ ν +
          lieDeriv15_4 Z (penroseQuadForm4 (riemann4 g) (riemann4 g)) x β α σ ρ μ ν := by
      unfold lieDeriv15_4
      have hpa : ∀ c : Fin 4,
          pderiv4 c (fun z => Q_tot z β α σ ρ μ ν) x =
            pderiv4 c (fun z => covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z β α σ ρ μ ν) x +
            pderiv4 c (fun z => penroseQuadForm4 (riemann4 g) (riemann4 g) z β α σ ρ μ ν) x :=
        fun c => pderiv4_add_loc (hcov2Rd β α σ ρ μ ν) (hQd_quad β α σ ρ μ ν) c
      simp_rw [hpa]
      dsimp only [Q_tot]
      simp only [Fin.sum_univ_four]; ring
    have hc15 := lieDeriv15_covDeriv14_comm hOpenU hgU hZ hcovR_sm hdetU hx β α σ ρ μ ν
    have hlieR_sm : ∀ s r m n : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivRiemann4 Z g z s r m n) U := by
      intro s r m n; unfold lieDerivRiemann4
      exact ((((ContDiffOn.sum fun c _ => (hZ_coord c).mul
        (contDiffOn_pderiv4_of_isOpen hOpenU (hR_sm s r m n) c)).sub
        (ContDiffOn.sum fun c _ => (hR_sm c r m n).mul
          (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord s) c))).add
        (ContDiffOn.sum fun c _ => (hR_sm s c m n).mul
          (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord c) r))).add
        (ContDiffOn.sum fun c _ => (hR_sm s r c n).mul
          (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord c) m))).add
        (ContDiffOn.sum fun c _ => (hR_sm s r m c).mul
          (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord c) n))
    have hcov_lieR_sm : ∀ a s r m n : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv13_4 g (lieDerivRiemann4 Z g) z a s r m n) U := by
      intro a s r m n; unfold covDeriv13_4
      exact ((((contDiffOn_pderiv4_of_isOpen hOpenU (hlieR_sm s r m n) a).add
        (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hlieR_sm lam r m n))).sub
        (ContDiffOn.sum fun lam _ => (hΓ_sm lam a r).mul (hlieR_sm s lam m n))).sub
        (ContDiffOn.sum fun lam _ => (hΓ_sm lam a m).mul (hlieR_sm s r lam n))).sub
        (ContDiffOn.sum fun lam _ => (hΓ_sm lam a n).mul (hlieR_sm s r m lam))
    have hact_sm : ∀ a s r m n : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffelAct13_4 (lieDerivChristoffel4 Z g) (riemann4 g) z a s r m n) U := by
      intro a s r m n; unfold christoffelAct13_4
      exact (((ContDiffOn.sum fun lam _ => (hB_sm s a lam).mul (hR_sm lam r m n)).sub
        (ContDiffOn.sum fun lam _ => (hB_sm lam a r).mul (hR_sm s lam m n))).sub
        (ContDiffOn.sum fun lam _ => (hB_sm lam a m).mul (hR_sm s r lam n))).sub
        (ContDiffOn.sum fun lam _ => (hB_sm lam a n).mul (hR_sm s r m lam))
    have hcov14_split :
        covDeriv14_4 g (lieDeriv14_4 Z (covDeriv13_4 g (riemann4 g))) x β α σ ρ μ ν =
          covDeriv14_4 g (covDeriv13_4 g (lieDerivRiemann4 Z g)) x β α σ ρ μ ν +
          covDeriv14_4 g (christoffelAct13_4 (lieDerivChristoffel4 Z g) (riemann4 g)) x β α σ ρ μ ν := by
      have hev_a : ∀ a s r m n : Fin 4,
          (fun z => lieDeriv14_4 Z (covDeriv13_4 g (riemann4 g)) z a s r m n) =ᶠ[nhds x]
          fun z => covDeriv13_4 g (lieDerivRiemann4 Z g) z a s r m n +
            christoffelAct13_4 (lieDerivChristoffel4 Z g) (riemann4 g) z a s r m n := by
        intro a s r m n
        filter_upwards [hOpenU.mem_nhds hx] with z hz
        have hc := lieDeriv14_covDeriv13_comm hOpenU hgU hZ hR_sm hdetU hz a s r m n
        have hdef : lieDeriv13_4 Z (riemann4 g) = lieDerivRiemann4 Z g := rfl
        rw [hdef] at hc
        linarith
      have hcov_d : DifferentiableAt ℝ (fun z => covDeriv13_4 g (lieDerivRiemann4 Z g) z α σ ρ μ ν) x :=
        ((hcov_lieR_sm α σ ρ μ ν).contDiffAt (hOpenU.mem_nhds hx)).differentiableAt (by simp)
      have hact_d : DifferentiableAt ℝ
          (fun z => christoffelAct13_4 (lieDerivChristoffel4 Z g) (riemann4 g) z α σ ρ μ ν) x :=
        ((hact_sm α σ ρ μ ν).contDiffAt (hOpenU.mem_nhds hx)).differentiableAt (by simp)
      unfold covDeriv14_4
      rw [pderiv4_congr_nhds (hev_a α σ ρ μ ν) β, pderiv4_add_loc hcov_d hact_d β]
      have hpt : ∀ a s r m n : Fin 4,
          lieDeriv14_4 Z (covDeriv13_4 g (riemann4 g)) x a s r m n =
            covDeriv13_4 g (lieDerivRiemann4 Z g) x a s r m n +
            christoffelAct13_4 (lieDerivChristoffel4 Z g) (riemann4 g) x a s r m n := by
        intro a s r m n
        have hc := lieDeriv14_covDeriv13_comm hOpenU hgU hZ hR_sm hdetU hx a s r m n
        have hdef : lieDeriv13_4 Z (riemann4 g) = lieDerivRiemann4 Z g := rfl
        rw [hdef] at hc
        linarith
      simp_rw [hpt]
      simp only [Fin.sum_univ_four]; ring
    have hact_leib := covDeriv14_christoffelAct13_eq hOpenU (g := g) hB_sm hR_sm hx β α σ ρ μ ν
    linarith [h15_add, hc15, hcov14_split, hact_leib, hleib_quad β α]
  have hinv_lie : ∀ β α : Fin 4,
      lieDeriv20_4 Z (fun z b a => (g z)⁻¹ b a) x β α =
        - ∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ β p * lieDerivMetric4 Z g x p q * (g x)⁻¹ q α :=
    fun β α => lieDeriv20_inv_metric4_eq hOpenU hgU hSymmU hdetU hx β α
  simp_rw [hinv_lie, hlie_Qtot] at hexpand
  dsimp only [Q_tot] at hexpand
  have hlin :
      (0 : ℝ) =
      -(∑ α : Fin 4, ∑ β : Fin 4,
          (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ β p * lieDerivMetric4 Z g x p q * (g x)⁻¹ q α) *
            (covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
             penroseQuadForm4 (riemann4 g) (riemann4 g) x β α σ ρ μ ν)) +
       (∑ α : Fin 4, ∑ β : Fin 4,
          (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g (lieDerivRiemann4 Z g)) x β α σ ρ μ ν) +
       (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
          (christoffelAct14_4 (lieDerivChristoffel4 Z g) (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
           christoffelAct13_4 (fun z s a l => covDeriv12_4 g (lieDerivChristoffel4 Z g) z β s a l)
             (riemann4 g) x α σ ρ μ ν +
           christoffelAct13_4 (lieDerivChristoffel4 Z g)
             (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x α σ ρ μ ν +
           penroseQuadForm4 (lieDerivRiemann4 Z g) (riemann4 g) x β α σ ρ μ ν +
           penroseQuadForm4 (riemann4 g) (lieDerivRiemann4 Z g) x β α σ ρ μ ν)) := by
    rw [hexpand]
    simp only [Fin.sum_univ_four]; ring
  linarith [hlin]

/-- Ionescu–Klainerman `(1, 1)` auxiliary deformation tensor
`B_IK^σ_b = (1/2) g^{στ} ((ℒ_Z g)_{bτ} + A_aux_{bτ})` (`arXiv:1108.3575`, Definition 2.3, second
index raised). -/
def ikDeformB4 (g : Sym2Field4) (Z : VecField4) (A_aux : Sym2Field4)
    (x : Vec4) (σ b : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ τ : Fin 4, (g x)⁻¹ σ τ * (lieDerivMetric4 Z g x b τ + A_aux x b τ)

/-- Ionescu–Klainerman `(1, 2)` torsion-adjusted deformation curl tensor
`P_IK^σ_{bα} = g^{στ} (∇_b (ℒ_Z g)_{τα} - ∇_τ (ℒ_Z g)_{bα} - ∇_α A_aux_{bτ})`
(`arXiv:1108.3575`, Definition 2.3, middle index `τ` raised to `σ`). -/
def ikCurlP4 (g : Sym2Field4) (Z : VecField4) (A_aux : Sym2Field4)
    (x : Vec4) (σ b α : Fin 4) : ℝ :=
  ∑ τ : Fin 4, (g x)⁻¹ σ τ *
    (covDerivSym2_4 g (lieDerivMetric4 Z g) x b τ α -
     covDerivSym2_4 g (lieDerivMetric4 Z g) x τ b α -
     covDerivSym2_4 g A_aux x α b τ)

/-- Ionescu–Klainerman modified `(1, 3)` Weyl-curvature deformation tensor
`W_IK = ℒ_Z Riem + B_IK ⊙ Riem` (`arXiv:1108.3575`, Definition 2.3 & Lemma 2.8, `(1, 3)` form). -/
def ikModifiedCurvature4 (g : Sym2Field4) (Z : VecField4) (A_aux : Sym2Field4)
    (x : Vec4) (σ ρ μ ν : Fin 4) : ℝ :=
  lieDerivRiemann4 Z g x σ ρ μ ν +
  ((∑ lam : Fin 4, ikDeformB4 g Z A_aux x σ lam * riemann4 g x lam ρ μ ν) -
   (∑ lam : Fin 4, ikDeformB4 g Z A_aux x lam ρ * riemann4 g x σ lam μ ν) -
   (∑ lam : Fin 4, ikDeformB4 g Z A_aux x lam μ * riemann4 g x σ ρ lam ν) -
   (∑ lam : Fin 4, ikDeformB4 g Z A_aux x lam ν * riemann4 g x σ ρ μ lam))

/-- **Ionescu–Klainerman Palatini Second-Derivative Cancellation Identity (`0 sorry`)**
(`arXiv:1108.3575`, §2.1, Proof of Lemma 2.4 & Lemma 2.8):
For any smooth `(0, 2)` auxiliary 2-form/tensor `A_aux` on `U`,
`(ℒ_Z Γ)^σ_{α b} - (∇_α B_IK)^σ_b = (1/2) P_IK^σ_{b α}`, eliminating all second derivatives of
`(ℒ_Z g, A_aux)` from `□_g W_IK` into first covariant derivatives of `P_IK`. -/
theorem ionescu_klainerman_palatini_cancellation
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z : VecField4} {A_aux : Sym2Field4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (σ α b : Fin 4) :
    lieDerivChristoffel4 Z g x σ α b -
      covDeriv11_4 g (ikDeformB4 g Z A_aux) x α σ b =
    (1 / 2 : ℝ) * ikCurlP4 g Z A_aux x σ b α := by
  have hZ_coord : ∀ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z z a) U := fun a =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) a)).clm_apply hZ
  have hpi_sm : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivMetric4 Z g z p q) U := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun s _ => (hZ_coord s).mul (contDiffOn_pderiv4_of_isOpen hOpen (hg p q) s)).add
      (ContDiffOn.sum fun s _ => (hg s q).mul (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord s) p))).add
      (ContDiffOn.sum fun s _ => (hg p s).mul (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord s) q))
  have hgid : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => (g z)⁻¹ p q) x := fun p q =>
    ((contDiffOn_matrix4_inv hg hdet p q).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hpid : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => lieDerivMetric4 Z g z p q) x := fun p q =>
    ((hpi_sm p q).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hAd : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => A_aux z p q) x := fun p q =>
    ((hA p q).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hp_B :
      pderiv4 α (fun z => ikDeformB4 g Z A_aux z σ b) x =
        (1 / 2 : ℝ) * ∑ τ : Fin 4,
          (pderiv4 α (fun z => (g z)⁻¹ σ τ) x * (lieDerivMetric4 Z g x b τ + A_aux x b τ) +
           (g x)⁻¹ σ τ * (pderiv4 α (fun z => lieDerivMetric4 Z g z b τ) x +
             pderiv4 α (fun z => A_aux z b τ) x)) := by
    unfold ikDeformB4
    have hsum_d : DifferentiableAt ℝ
        (fun z => ∑ τ : Fin 4, (g z)⁻¹ σ τ * (lieDerivMetric4 Z g z b τ + A_aux z b τ)) x :=
      DifferentiableAt.fun_sum fun τ _ => (hgid σ τ).fun_mul ((hpid b τ).fun_add (hAd b τ))
    rw [pderiv4_const_mul (1 / 2 : ℝ) hsum_d α,
        pderiv4_sum univ (f := fun τ z => (g z)⁻¹ σ τ * (lieDerivMetric4 Z g z b τ + A_aux z b τ))
          (fun τ _ => (hgid σ τ).fun_mul ((hpid b τ).fun_add (hAd b τ))) α]
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [pderiv4_mul (hgid σ τ) ((hpid b τ).fun_add (hAd b τ)) α,
        pderiv4_add_loc (hpid b τ) (hAd b τ) α]
  have hcov_pi_sym : ∀ d p q : Fin 4,
      covDerivSym2_4 g (lieDerivMetric4 Z g) x d p q =
        covDerivSym2_4 g (lieDerivMetric4 Z g) x d q p := by
    intro d p q
    unfold covDerivSym2_4
    have hev : (fun z => lieDerivMetric4 Z g z p q) =ᶠ[nhds x]
        fun z => lieDerivMetric4 Z g z q p := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact lieDerivMetric4_symm hOpen hSymm hz p q
    rw [pderiv4_congr_nhds hev d]
    have hs1 : ∑ lam : Fin 4, christoffel4 g x lam d p * lieDerivMetric4 Z g x lam q =
        ∑ lam : Fin 4, christoffel4 g x lam d p * lieDerivMetric4 Z g x q lam := by
      refine Finset.sum_congr rfl fun lam _ => by rw [lieDerivMetric4_symm hOpen hSymm hx lam q]
    have hs2 : ∑ lam : Fin 4, christoffel4 g x lam d q * lieDerivMetric4 Z g x p lam =
        ∑ lam : Fin 4, christoffel4 g x lam d q * lieDerivMetric4 Z g x lam p := by
      refine Finset.sum_congr rfl fun lam _ => by rw [lieDerivMetric4_symm hOpen hSymm hx p lam]
    linarith
  rw [lieDerivChristoffel4_eq_palatini hOpen hg hZ hSymm hdet hx σ α b]
  have hcovB_eq :
      covDeriv11_4 g (ikDeformB4 g Z A_aux) x α σ b =
        (1 / 2 : ℝ) * ∑ τ : Fin 4, (g x)⁻¹ σ τ *
          (covDerivSym2_4 g (lieDerivMetric4 Z g) x α b τ +
           covDerivSym2_4 g A_aux x α b τ) := by
    unfold covDeriv11_4
    rw [hp_B]
    simp_rw [pderiv4_inv_metric4_eq hOpen hg hSymm hdet hx α σ _]
    unfold ikDeformB4 covDerivSym2_4
    generalize christoffel4 g = Γ
    simp only [Fin.sum_univ_four]
    ring
  rw [hcovB_eq]
  unfold ikCurlP4
  have hpal_sym :
      ∑ τ : Fin 4, (g x)⁻¹ σ τ *
        (covDerivSym2_4 g (lieDerivMetric4 Z g) x α b τ +
         covDerivSym2_4 g (lieDerivMetric4 Z g) x b α τ -
         covDerivSym2_4 g (lieDerivMetric4 Z g) x τ α b) =
      ∑ τ : Fin 4, (g x)⁻¹ σ τ *
        (covDerivSym2_4 g (lieDerivMetric4 Z g) x α b τ +
         covDerivSym2_4 g (lieDerivMetric4 Z g) x b τ α -
         covDerivSym2_4 g (lieDerivMetric4 Z g) x τ b α) := by
    refine Finset.sum_congr rfl fun τ _ => by
      rw [hcov_pi_sym b α τ, hcov_pi_sym τ α b]
  rw [hpal_sym]
  simp only [Fin.sum_univ_four]
  ring


/-! ### 12. Closed Derivative-Loss-Free Ionescu–Klainerman Wave–Transport System and All-Order Jet Propagation (`0 sorry`) -/

private lemma pderiv4_add_m15 {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) (α : Fin 4) :
    pderiv4 α (fun z => f₁ z + f₂ z) x = pderiv4 α f₁ x + pderiv4 α f₂ x := by
  have ha : HasFDerivAt (fun z => f₁ z + f₂ z) (fderiv ℝ f₁ x + fderiv ℝ f₂ x) x :=
    hf₁.hasFDerivAt.add hf₂.hasFDerivAt
  unfold pderiv4; rw [ha.fderiv]; simp

private lemma pderiv4_sub_m15 {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) (α : Fin 4) :
    pderiv4 α (fun z => f₁ z - f₂ z) x = pderiv4 α f₁ x - pderiv4 α f₂ x := by
  have ha : HasFDerivAt (fun z => f₁ z - f₂ z) (fderiv ℝ f₁ x - fderiv ℝ f₂ x) x :=
    hf₁.hasFDerivAt.sub hf₂.hasFDerivAt
  unfold pderiv4; rw [ha.fderiv]; simp

private lemma pderiv4_mul_m15 {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) (α : Fin 4) :
    pderiv4 α (fun z => f₁ z * f₂ z) x = pderiv4 α f₁ x * f₂ x + f₁ x * pderiv4 α f₂ x := by
  have ha : HasFDerivAt (fun z => f₁ z * f₂ z)
      (f₁ x • fderiv ℝ f₂ x + f₂ x • fderiv ℝ f₁ x) x :=
    hf₁.hasFDerivAt.mul hf₂.hasFDerivAt
  unfold pderiv4; rw [ha.fderiv]; simp [add_comm, mul_comm]

private lemma pderiv4_const_mul_m15 (c : ℝ) {f : Vec4 → ℝ} {x : Vec4}
    (hf : DifferentiableAt ℝ f x) (α : Fin 4) :
    pderiv4 α (fun z => c * f z) x = c * pderiv4 α f x := by
  unfold pderiv4
  rw [(hf.hasFDerivAt.const_mul c).fderiv]
  simp

private lemma pderiv4_sum_m15 {ι : Type*} (s : Finset ι) {f : ι → Vec4 → ℝ} {x : Vec4}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (α : Fin 4) :
    pderiv4 α (fun z => ∑ i ∈ s, f i z) x = ∑ i ∈ s, pderiv4 α (f i) x := by
  have hhas : HasFDerivAt (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, fderiv ℝ (f i) x) x :=
    HasFDerivAt.fun_sum fun i hi => (hf i hi).hasFDerivAt
  unfold pderiv4
  rw [hhas.fderiv]
  simp [_root_.sum_apply]

private lemma pderiv4_congr_nhds_m15 {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (h : f₁ =ᶠ[nhds x] f₂) (α : Fin 4) :
    pderiv4 α f₁ x = pderiv4 α f₂ x := by
  unfold pderiv4; rw [h.fderiv_eq]

private lemma contDiffOn_pderiv4_m15 {U : Set Vec4} (hOpen : IsOpen U) {f : Vec4 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (μ : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ f) U := by
  have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hOpen (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).contDiff.comp_contDiffOn hdf

/-- `(1, 1)` endomorphism action `(M ⊙ T)^σ_{ρμν}` on a `(1, 3)` tensor `T`. -/
def endomorphAct13_4
    (M : Vec4 → Fin 4 → Fin 4 → ℝ)
    (T : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (σ ρ μ ν : Fin 4) : ℝ :=
  (∑ lam : Fin 4, M x σ lam * T x lam ρ μ ν) -
  (∑ lam : Fin 4, M x lam ρ * T x σ lam μ ν) -
  (∑ lam : Fin 4, M x lam μ * T x σ ρ lam ν) -
  (∑ lam : Fin 4, M x lam ν * T x σ ρ μ lam)

/-- Second covariant derivative `(∇_β ∇_α M)^σ_b(x)` of a `(1, 1)` tensor field `M`. -/
def covDeriv2_11_4 (g : Sym2Field4) (M : Vec4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (β α σ b : Fin 4) : ℝ :=
  covDeriv12_4 g (fun z s a l => covDeriv11_4 g M z a s l) x β σ α b

/-- Radial covariant derivative `Ḃ_IK^σ_b = ∑_μ L₀^μ (∇_μ B_IK)^σ_b` of the Ionescu–Klainerman
auxiliary deformation tensor `B_IK` along `L₀` (`arXiv:1108.3575`, Proposition 2.9). -/
def ikDeformBdot4 (g : Sym2Field4) (Z L₀ : VecField4) (A_aux : Sym2Field4)
    (x : Vec4) (σ b : Fin 4) : ℝ :=
  ∑ μ : Fin 4, L₀ x μ * covDeriv11_4 g (ikDeformB4 g Z A_aux) x μ σ b

lemma ikModifiedCurvature4_eq_add_endomorphAct13
    (g : Sym2Field4) (Z : VecField4) (A_aux : Sym2Field4)
    (x : Vec4) (σ ρ μ ν : Fin 4) :
    ikModifiedCurvature4 g Z A_aux x σ ρ μ ν =
      lieDerivRiemann4 Z g x σ ρ μ ν +
      endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g) x σ ρ μ ν := rfl

/-- **Exact `(1, 1)` Ricci Curvature Commutator Identity (`0 sorry`)**:
For any smooth symmetric nonsingular 4D metric `g` and smooth `(1, 1)` tensor field `M` on open `U`,
`(∇_μ ∇_α M)^σ_b - (∇_α ∇_μ M)^σ_b = ∑_λ R^σ_{λ μ α} M^λ_b - ∑_λ R^λ_{b μ α} M^σ_λ`. -/
theorem covDeriv2_11_ricci_comm
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    {M : Vec4 → Fin 4 → Fin 4 → ℝ}
    (hg : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z a b) U)
    (hM : ∀ s b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => M z s b) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (μ α σ b : Fin 4) :
    covDeriv2_11_4 g M x μ α σ b - covDeriv2_11_4 g M x α μ σ b =
      (∑ lam : Fin 4, riemann4 g x σ lam μ α * M x lam b) -
      (∑ lam : Fin 4, riemann4 g x lam b μ α * M x σ lam) := by
  have hΓ_sm : ∀ s a c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a c) U :=
    fun s a c => contDiffOn_christoffel4 hOpen hg hdet s a c
  have hMd : ∀ s c : Fin 4, DifferentiableAt ℝ (fun z => M z s c) x := fun s c =>
    ((hM s c).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hpMd : ∀ d s c : Fin 4, DifferentiableAt ℝ (pderiv4 d (fun z => M z s c)) x := fun d s c =>
    ((contDiffOn_pderiv4_m15 hOpen (hM s c) d).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hΓd : ∀ s a c : Fin 4, DifferentiableAt ℝ (fun z => christoffel4 g z s a c) x := fun s a c =>
    ((hΓ_sm s a c).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hp_cov11 : ∀ c d s l : Fin 4,
      pderiv4 c (fun z => covDeriv11_4 g M z d s l) x =
        pderiv4 c (pderiv4 d (fun z => M z s l)) x +
        (∑ lam : Fin 4, (pderiv4 c (fun z => christoffel4 g z s d lam) x * M x lam l +
          christoffel4 g x s d lam * pderiv4 c (fun z => M z lam l) x)) -
        (∑ lam : Fin 4, (pderiv4 c (fun z => christoffel4 g z lam d l) x * M x s lam +
          christoffel4 g x lam d l * pderiv4 c (fun z => M z s lam) x)) := by
    intro c d s l
    unfold covDeriv11_4
    have hs1 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z s d lam * M z lam l) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd s d lam).fun_mul (hMd lam l)
    have hs2 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam d l * M z s lam) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam d l).fun_mul (hMd s lam)
    rw [pderiv4_sub_m15 ((hpMd d s l).fun_add hs1) hs2 c,
        pderiv4_add_m15 (hpMd d s l) hs1 c,
        pderiv4_sum_m15 univ (f := fun lam z => christoffel4 g z s d lam * M z lam l)
          (fun lam _ => (hΓd s d lam).fun_mul (hMd lam l)) c,
        pderiv4_sum_m15 univ (f := fun lam z => christoffel4 g z lam d l * M z s lam)
          (fun lam _ => (hΓd lam d l).fun_mul (hMd s lam)) c]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun lam _ => pderiv4_mul_m15 (hΓd s d lam) (hMd lam l) c
    · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul_m15 (hΓd lam d l) (hMd s lam) c
  have hM_comm : pderiv4 μ (pderiv4 α (fun z => M z σ b)) x =
      pderiv4 α (pderiv4 μ (fun z => M z σ b)) x :=
    pderiv4_comm_of_contDiffOn hOpen (hM σ b) hx μ α
  have hΓ_sym : ∀ lam : Fin 4, christoffel4 g x lam μ α = christoffel4 g x lam α μ :=
    fun lam => christoffel4_symm hOpen hSymm hx lam μ α
  unfold covDeriv2_11_4 covDeriv12_4
  rw [hp_cov11 μ α σ b, hp_cov11 α μ σ b, hM_comm]
  simp_rw [hΓ_sym]
  unfold covDeriv11_4 riemann4
  generalize christoffel4 g = Γ
  simp only [Fin.sum_univ_four]
  ring

/-- **First Covariant Leibniz Rule for `endomorphAct13_4` (`0 sorry`)**:
`∇_α (M ⊙ T) = (∇_α M) ⊙ T + M ⊙ (∇_α T)`. -/
theorem covDeriv13_endomorphAct13_eq
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    {M : Vec4 → Fin 4 → Fin 4 → ℝ}
    {T : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hM : ∀ s l : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => M z s l) U)
    (hT : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T z s r m n) U)
    {x : Vec4} (hx : x ∈ U) (α σ ρ μ ν : Fin 4) :
    covDeriv13_4 g (endomorphAct13_4 M T) x α σ ρ μ ν =
      endomorphAct13_4 (fun z s l => covDeriv11_4 g M z α s l) T x σ ρ μ ν +
      endomorphAct13_4 M (fun z s r m n => covDeriv13_4 g T z α s r m n) x σ ρ μ ν := by
  have hMd : ∀ s l : Fin 4, DifferentiableAt ℝ (fun z => M z s l) x := fun s l =>
    ((hM s l).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hTd : ∀ s r m n : Fin 4, DifferentiableAt ℝ (fun z => T z s r m n) x := fun s r m n =>
    ((hT s r m n).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hp_act :
      pderiv4 α (fun z => endomorphAct13_4 M T z σ ρ μ ν) x =
        (∑ lam : Fin 4, (pderiv4 α (fun z => M z σ lam) x * T x lam ρ μ ν +
          M x σ lam * pderiv4 α (fun z => T z lam ρ μ ν) x)) -
        (∑ lam : Fin 4, (pderiv4 α (fun z => M z lam ρ) x * T x σ lam μ ν +
          M x lam ρ * pderiv4 α (fun z => T z σ lam μ ν) x)) -
        (∑ lam : Fin 4, (pderiv4 α (fun z => M z lam μ) x * T x σ ρ lam ν +
          M x lam μ * pderiv4 α (fun z => T z σ ρ lam ν) x)) -
        (∑ lam : Fin 4, (pderiv4 α (fun z => M z lam ν) x * T x σ ρ μ lam +
          M x lam ν * pderiv4 α (fun z => T z σ ρ μ lam) x)) := by
    unfold endomorphAct13_4
    have hs1 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, M z σ lam * T z lam ρ μ ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hMd σ lam).fun_mul (hTd lam ρ μ ν)
    have hs2 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, M z lam ρ * T z σ lam μ ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hMd lam ρ).fun_mul (hTd σ lam μ ν)
    have hs3 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, M z lam μ * T z σ ρ lam ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hMd lam μ).fun_mul (hTd σ ρ lam ν)
    have hs4 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, M z lam ν * T z σ ρ μ lam) x :=
      DifferentiableAt.fun_sum fun lam _ => (hMd lam ν).fun_mul (hTd σ ρ μ lam)
    rw [pderiv4_sub_m15 ((hs1.fun_sub hs2).fun_sub hs3) hs4 α,
        pderiv4_sub_m15 (hs1.fun_sub hs2) hs3 α,
        pderiv4_sub_m15 hs1 hs2 α,
        pderiv4_sum_m15 univ (f := fun lam z => M z σ lam * T z lam ρ μ ν)
          (fun lam _ => (hMd σ lam).fun_mul (hTd lam ρ μ ν)) α,
        pderiv4_sum_m15 univ (f := fun lam z => M z lam ρ * T z σ lam μ ν)
          (fun lam _ => (hMd lam ρ).fun_mul (hTd σ lam μ ν)) α,
        pderiv4_sum_m15 univ (f := fun lam z => M z lam μ * T z σ ρ lam ν)
          (fun lam _ => (hMd lam μ).fun_mul (hTd σ ρ lam ν)) α,
        pderiv4_sum_m15 univ (f := fun lam z => M z lam ν * T z σ ρ μ lam)
          (fun lam _ => (hMd lam ν).fun_mul (hTd σ ρ μ lam)) α]
    congr 1
    · congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul_m15 (hMd σ lam) (hTd lam ρ μ ν) α
        · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul_m15 (hMd lam ρ) (hTd σ lam μ ν) α
      · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul_m15 (hMd lam μ) (hTd σ ρ lam ν) α
    · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul_m15 (hMd lam ν) (hTd σ ρ μ lam) α
  unfold covDeriv13_4
  rw [hp_act]
  unfold endomorphAct13_4 covDeriv11_4
  generalize christoffel4 g = Γ
  simp only [Fin.sum_univ_four]
  ring

private lemma covDeriv14_endomorphAct13_right_eq
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    {M : Vec4 → Fin 4 → Fin 4 → ℝ}
    {S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hM : ∀ s l : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => M z s l) U)
    (hS : ∀ a s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S z a s r m n) U)
    {x : Vec4} (hx : x ∈ U) (β α σ ρ μ ν : Fin 4) :
    covDeriv14_4 g (fun z a s r m n =>
        endomorphAct13_4 M (fun w s' r' m' n' => S w a s' r' m' n') z s r m n) x β α σ ρ μ ν =
      endomorphAct13_4 (fun z s l => covDeriv11_4 g M z β s l)
        (fun w s' r' m' n' => S w α s' r' m' n') x σ ρ μ ν +
      endomorphAct13_4 M (fun w s' r' m' n' => covDeriv14_4 g S w β α s' r' m' n') x σ ρ μ ν := by
  have hMd : ∀ s l : Fin 4, DifferentiableAt ℝ (fun z => M z s l) x := fun s l =>
    ((hM s l).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hSd : ∀ a s r m n : Fin 4, DifferentiableAt ℝ (fun z => S z a s r m n) x := fun a s r m n =>
    ((hS a s r m n).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hp_act :
      pderiv4 β (fun z => endomorphAct13_4 M (fun w s' r' m' n' => S w α s' r' m' n') z σ ρ μ ν) x =
        (∑ lam : Fin 4, (pderiv4 β (fun z => M z σ lam) x * S x α lam ρ μ ν +
          M x σ lam * pderiv4 β (fun z => S z α lam ρ μ ν) x)) -
        (∑ lam : Fin 4, (pderiv4 β (fun z => M z lam ρ) x * S x α σ lam μ ν +
          M x lam ρ * pderiv4 β (fun z => S z α σ lam μ ν) x)) -
        (∑ lam : Fin 4, (pderiv4 β (fun z => M z lam μ) x * S x α σ ρ lam ν +
          M x lam μ * pderiv4 β (fun z => S z α σ ρ lam ν) x)) -
        (∑ lam : Fin 4, (pderiv4 β (fun z => M z lam ν) x * S x α σ ρ μ lam +
          M x lam ν * pderiv4 β (fun z => S z α σ ρ μ lam) x)) := by
    unfold endomorphAct13_4
    have hs1 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, M z σ lam * S z α lam ρ μ ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hMd σ lam).fun_mul (hSd α lam ρ μ ν)
    have hs2 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, M z lam ρ * S z α σ lam μ ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hMd lam ρ).fun_mul (hSd α σ lam μ ν)
    have hs3 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, M z lam μ * S z α σ ρ lam ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hMd lam μ).fun_mul (hSd α σ ρ lam ν)
    have hs4 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, M z lam ν * S z α σ ρ μ lam) x :=
      DifferentiableAt.fun_sum fun lam _ => (hMd lam ν).fun_mul (hSd α σ ρ μ lam)
    rw [pderiv4_sub_m15 ((hs1.fun_sub hs2).fun_sub hs3) hs4 β,
        pderiv4_sub_m15 (hs1.fun_sub hs2) hs3 β,
        pderiv4_sub_m15 hs1 hs2 β,
        pderiv4_sum_m15 univ (f := fun lam z => M z σ lam * S z α lam ρ μ ν)
          (fun lam _ => (hMd σ lam).fun_mul (hSd α lam ρ μ ν)) β,
        pderiv4_sum_m15 univ (f := fun lam z => M z lam ρ * S z α σ lam μ ν)
          (fun lam _ => (hMd lam ρ).fun_mul (hSd α σ lam μ ν)) β,
        pderiv4_sum_m15 univ (f := fun lam z => M z lam μ * S z α σ ρ lam ν)
          (fun lam _ => (hMd lam μ).fun_mul (hSd α σ ρ lam ν)) β,
        pderiv4_sum_m15 univ (f := fun lam z => M z lam ν * S z α σ ρ μ lam)
          (fun lam _ => (hMd lam ν).fun_mul (hSd α σ ρ μ lam)) β]
    congr 1
    · congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul_m15 (hMd σ lam) (hSd α lam ρ μ ν) β
        · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul_m15 (hMd lam ρ) (hSd α σ lam μ ν) β
      · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul_m15 (hMd lam μ) (hSd α σ ρ lam ν) β
    · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul_m15 (hMd lam ν) (hSd α σ ρ μ lam) β
  unfold covDeriv14_4
  rw [hp_act]
  unfold endomorphAct13_4 covDeriv11_4
  generalize christoffel4 g = Γ
  simp only [Fin.sum_univ_four]
  ring

/-- **Second Covariant Leibniz Rule for `endomorphAct13_4` (`0 sorry`)**:
`∇_β ∇_α (M ⊙ T) = (∇_β ∇_α M) ⊙ T + (∇_α M) ⊙ (∇_β T) + (∇_β M) ⊙ (∇_α T) + M ⊙ (∇_β ∇_α T)`. -/
theorem covDeriv14_covDeriv13_endomorphAct13_eq
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    {M : Vec4 → Fin 4 → Fin 4 → ℝ}
    {T : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hg : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z a b) U)
    (hM : ∀ s l : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => M z s l) U)
    (hT : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T z s r m n) U)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (β α σ ρ μ ν : Fin 4) :
    covDeriv14_4 g (covDeriv13_4 g (endomorphAct13_4 M T)) x β α σ ρ μ ν =
      endomorphAct13_4 (fun z s l => covDeriv2_11_4 g M z β α s l) T x σ ρ μ ν +
      endomorphAct13_4 (fun z s l => covDeriv11_4 g M z α s l)
        (fun z s r m n => covDeriv13_4 g T z β s r m n) x σ ρ μ ν +
      endomorphAct13_4 (fun z s l => covDeriv11_4 g M z β s l)
        (fun z s r m n => covDeriv13_4 g T z α s r m n) x σ ρ μ ν +
      endomorphAct13_4 M
        (fun z s r m n => covDeriv14_4 g (covDeriv13_4 g T) z β α s r m n) x σ ρ μ ν := by
  have hΓ_sm : ∀ s a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a b) U :=
    fun s a b => contDiffOn_christoffel4 hOpen hg hdet s a b
  have hcovM_sm : ∀ s a l : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv11_4 g M z a s l) U := by
    intro s a l; unfold covDeriv11_4
    exact ((contDiffOn_pderiv4_m15 hOpen (hM s l) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hM lam l))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a l).mul (hM s lam))
  have hcovT_sm : ∀ a s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv13_4 g T z a s r m n) U := by
    intro a s r m n; unfold covDeriv13_4
    exact ((((contDiffOn_pderiv4_m15 hOpen (hT s r m n) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hT lam r m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a r).mul (hT s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a m).mul (hT s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a n).mul (hT s r m lam))
  let S₁ : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    christoffelAct13_4 (fun z s a l => covDeriv11_4 g M z a s l) T
  let S₂ : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun z a s r m n => endomorphAct13_4 M (fun w s' r' m' n' => covDeriv13_4 g T w a s' r' m' n') z s r m n
  have hS₁_sm : ∀ a s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S₁ z a s r m n) U := by
    intro a s r m n; dsimp only [S₁]; unfold christoffelAct13_4
    exact (((ContDiffOn.sum fun lam _ => (hcovM_sm s a lam).mul (hT lam r m n)).sub
      (ContDiffOn.sum fun lam _ => (hcovM_sm lam a r).mul (hT s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hcovM_sm lam a m).mul (hT s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hcovM_sm lam a n).mul (hT s r m lam))
  have hS₂_sm : ∀ a s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S₂ z a s r m n) U := by
    intro a s r m n; dsimp only [S₂]; unfold endomorphAct13_4
    exact (((ContDiffOn.sum fun lam _ => (hM s lam).mul (hcovT_sm a lam r m n)).sub
      (ContDiffOn.sum fun lam _ => (hM lam r).mul (hcovT_sm a s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hM lam m).mul (hcovT_sm a s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hM lam n).mul (hcovT_sm a s r m lam))
  have hev : (fun z => covDeriv13_4 g (endomorphAct13_4 M T) z α σ ρ μ ν) =ᶠ[nhds x]
      fun z => S₁ z α σ ρ μ ν + S₂ z α σ ρ μ ν := by
    filter_upwards [hOpen.mem_nhds hx] with z hz
    exact covDeriv13_endomorphAct13_eq hOpen hM hT hz α σ ρ μ ν
  have hpt : ∀ a s r m n : Fin 4,
      covDeriv13_4 g (endomorphAct13_4 M T) x a s r m n = S₁ x a s r m n + S₂ x a s r m n :=
    fun a s r m n => covDeriv13_endomorphAct13_eq hOpen hM hT hx a s r m n
  have hS₁_d : DifferentiableAt ℝ (fun z => S₁ z α σ ρ μ ν) x :=
    ((hS₁_sm α σ ρ μ ν).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hS₂_d : DifferentiableAt ℝ (fun z => S₂ z α σ ρ μ ν) x :=
    ((hS₂_sm α σ ρ μ ν).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hsplit :
      covDeriv14_4 g (covDeriv13_4 g (endomorphAct13_4 M T)) x β α σ ρ μ ν =
        covDeriv14_4 g S₁ x β α σ ρ μ ν + covDeriv14_4 g S₂ x β α σ ρ μ ν := by
    unfold covDeriv14_4
    rw [pderiv4_congr_nhds_m15 hev β, pderiv4_add_m15 hS₁_d hS₂_d β]
    simp_rw [hpt]
    simp only [Fin.sum_univ_four]; ring
  rw [hsplit]
  have h1 := covDeriv14_christoffelAct13_eq hOpen (g := g) hcovM_sm hT hx β α σ ρ μ ν
  have h2 := covDeriv14_endomorphAct13_right_eq hOpen (g := g) hM hcovT_sm hx β α σ ρ μ ν
  dsimp only [S₁, S₂]
  rw [h1, h2]
  unfold christoffelAct13_4 endomorphAct13_4 covDeriv2_11_4
  ring

/-- **Metric Lie Derivative Reconstruction from `ikDeformB4` (`0 sorry`)**:
Whenever `A_aux` is antisymmetric at `x` (`∀ p q, A_aux x p q + A_aux x q p = 0`), the metric Lie
derivative `π_{pq} = (ℒ_Z g)_{pq}` is recovered purely algebraically from `B_IK = ikDeformB4`:
`π_{pq} = ∑_σ g_{pσ} B_IK^σ_q + ∑_σ g_{qσ} B_IK^σ_p`, and its raised contraction satisfies
`∑_{p, q} g^{βp} π_{pq} g^{qα} = ∑_q B_IK^β_q g^{qα} + ∑_p g^{βp} B_IK^α_p`. -/
theorem lieDerivMetric4_eq_symm_ikDeformB4
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z : VecField4} {A_aux : Sym2Field4}
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U)
    (hA_skew : ∀ p q : Fin 4, A_aux x p q + A_aux x q p = 0) :
    (∀ p q : Fin 4,
      lieDerivMetric4 Z g x p q =
        (∑ σ : Fin 4, g x p σ * ikDeformB4 g Z A_aux x σ q) +
        (∑ σ : Fin 4, g x q σ * ikDeformB4 g Z A_aux x σ p)) ∧
    (∀ β α : Fin 4,
      ∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ β p * lieDerivMetric4 Z g x p q * (g x)⁻¹ q α =
        (∑ q : Fin 4, ikDeformB4 g Z A_aux x β q * (g x)⁻¹ q α) +
        (∑ p : Fin 4, (g x)⁻¹ β p * ikDeformB4 g Z A_aux x α p)) := by
  have hgs : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm x hx) b) a
  have hinv_r : g x * (g x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
  have hinv_l : (g x)⁻¹ * g x = 1 :=
    Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
  have hlow : ∀ p q : Fin 4,
      ∑ σ : Fin 4, g x p σ * ikDeformB4 g Z A_aux x σ q =
        (1 / 2 : ℝ) * (lieDerivMetric4 Z g x q p + A_aux x q p) := by
    intro p q
    unfold ikDeformB4
    calc ∑ σ : Fin 4, g x p σ * ((1 / 2 : ℝ) * ∑ τ : Fin 4, (g x)⁻¹ σ τ *
            (lieDerivMetric4 Z g x q τ + A_aux x q τ))
        = (1 / 2 : ℝ) * ∑ τ : Fin 4, ((g x * (g x)⁻¹) p τ) *
            (lieDerivMetric4 Z g x q τ + A_aux x q τ) := by
            simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      _ = (1 / 2 : ℝ) * (lieDerivMetric4 Z g x q p + A_aux x q p) := by
            rw [hinv_r]; simp [Matrix.one_apply]
  have h1 : ∀ p q : Fin 4,
      lieDerivMetric4 Z g x p q =
        (∑ σ : Fin 4, g x p σ * ikDeformB4 g Z A_aux x σ q) +
        (∑ σ : Fin 4, g x q σ * ikDeformB4 g Z A_aux x σ p) := by
    intro p q
    rw [hlow p q, hlow q p, lieDerivMetric4_symm hOpen hSymm hx q p]
    linarith [hA_skew p q]
  refine ⟨h1, ?_⟩
  intro β α
  simp_rw [h1]
  have hraise1 :
      ∑ p : Fin 4, ∑ q : Fin 4,
          (g x)⁻¹ β p * (∑ σ : Fin 4, g x p σ * ikDeformB4 g Z A_aux x σ q) * (g x)⁻¹ q α =
        ∑ q : Fin 4, ikDeformB4 g Z A_aux x β q * (g x)⁻¹ q α := by
    calc ∑ p : Fin 4, ∑ q : Fin 4,
            (g x)⁻¹ β p * (∑ σ : Fin 4, g x p σ * ikDeformB4 g Z A_aux x σ q) * (g x)⁻¹ q α
        = ∑ q : Fin 4, (∑ σ : Fin 4, ((g x)⁻¹ * g x) β σ * ikDeformB4 g Z A_aux x σ q) * (g x)⁻¹ q α := by
            simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      _ = ∑ q : Fin 4, ikDeformB4 g Z A_aux x β q * (g x)⁻¹ q α := by
            rw [hinv_l]; simp [Matrix.one_apply]
  have hraise2 :
      ∑ p : Fin 4, ∑ q : Fin 4,
          (g x)⁻¹ β p * (∑ σ : Fin 4, g x q σ * ikDeformB4 g Z A_aux x σ p) * (g x)⁻¹ q α =
        ∑ p : Fin 4, (g x)⁻¹ β p * ikDeformB4 g Z A_aux x α p := by
    have hinv_symm : ((g x)⁻¹).IsSymm := by
      change ((g x)⁻¹)ᵀ = (g x)⁻¹
      rw [Matrix.transpose_nonsing_inv, (hSymm x hx).eq]
    have hgis : ∀ a b : Fin 4, (g x)⁻¹ a b = (g x)⁻¹ b a := fun a b => by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hinv_symm b) a
    calc ∑ p : Fin 4, ∑ q : Fin 4,
            (g x)⁻¹ β p * (∑ σ : Fin 4, g x q σ * ikDeformB4 g Z A_aux x σ p) * (g x)⁻¹ q α
        = ∑ p : Fin 4, ∑ q : Fin 4,
            (g x)⁻¹ β p * (∑ σ : Fin 4, g x q σ * ikDeformB4 g Z A_aux x σ p) * (g x)⁻¹ α q := by
            refine Finset.sum_congr rfl fun p _ =>
              Finset.sum_congr rfl fun q _ => by rw [hgis q α]
      _ = ∑ p : Fin 4, (g x)⁻¹ β p * (∑ σ : Fin 4, ((g x)⁻¹ * g x) α σ * ikDeformB4 g Z A_aux x σ p) := by
            simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      _ = ∑ p : Fin 4, (g x)⁻¹ β p * ikDeformB4 g Z A_aux x α p := by
            rw [hinv_l]; simp [Matrix.one_apply]
  have hsplit :
      ∑ p : Fin 4, ∑ q : Fin 4,
          (g x)⁻¹ β p * ((∑ σ : Fin 4, g x p σ * ikDeformB4 g Z A_aux x σ q) +
            (∑ σ : Fin 4, g x q σ * ikDeformB4 g Z A_aux x σ p)) * (g x)⁻¹ q α =
        (∑ p : Fin 4, ∑ q : Fin 4,
          (g x)⁻¹ β p * (∑ σ : Fin 4, g x p σ * ikDeformB4 g Z A_aux x σ q) * (g x)⁻¹ q α) +
        (∑ p : Fin 4, ∑ q : Fin 4,
          (g x)⁻¹ β p * (∑ σ : Fin 4, g x q σ * ikDeformB4 g Z A_aux x σ p) * (g x)⁻¹ q α) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hsplit, hraise1, hraise2]

/-- **Killing Recovery Theorem from Vanishing `ikDeformB4` (`0 sorry`)**:
On any open subset `U'` where `g` is symmetric nonsingular and `A_aux` is antisymmetric, vanishing
of `ikDeformB4 g Z A_aux` implies `IsKillingField4 Z g U'` (`ℒ_Z g = 0`). -/
theorem isKillingField4_of_ikDeformB4_eq_zero
    {U' : Set Vec4} (hOpen : IsOpen U') {g : Sym2Field4} {Z : VecField4} {A_aux : Sym2Field4}
    (hSymm : ∀ z ∈ U', (g z).IsSymm)
    (hdet : ∀ z ∈ U', (g z).det ≠ 0)
    (hA_skew : ∀ z ∈ U', ∀ p q : Fin 4, A_aux z p q + A_aux z q p = 0)
    (hB_zero : ∀ z ∈ U', ∀ σ b : Fin 4, ikDeformB4 g Z A_aux z σ b = 0) :
    IsKillingField4 Z g U' := by
  intro x hx p q
  rw [(lieDerivMetric4_eq_symm_ikDeformB4 hOpen hSymm hdet hx (hA_skew x hx)).1 p q]
  simp_rw [hB_zero x hx, mul_zero]
  simp

/-- **Covariant Derivative of the Ionescu–Klainerman Palatini Cancellation (`0 sorry`)**:
`(∇_β (ℒ_Z Γ))^σ_{α b} - (∇_β ∇_α B_IK)^σ_b = (1 / 2) (∇_β P_IK)^σ_{b α}`. -/
theorem covDeriv12_palatini_cancellation
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z : VecField4} {A_aux : Sym2Field4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (β σ α b : Fin 4) :
    covDeriv12_4 g (lieDerivChristoffel4 Z g) x β σ α b -
      covDeriv2_11_4 g (ikDeformB4 g Z A_aux) x β α σ b =
    (1 / 2 : ℝ) * covDeriv12_4 g (ikCurlP4 g Z A_aux) x β σ b α := by
  have hZ_coord : ∀ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z z a) U := fun a =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) a)).clm_apply hZ
  have hΓ_sm : ∀ s a c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a c) U :=
    fun s a c => contDiffOn_christoffel4 hOpen hg hdet s a c
  have hginv_sm : ∀ s c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (g z)⁻¹ s c) U :=
    fun s c => contDiffOn_matrix4_inv hg hdet s c
  have hpi_sm : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivMetric4 Z g z p q) U := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun s _ => (hZ_coord s).mul (contDiffOn_pderiv4_m15 hOpen (hg p q) s)).add
      (ContDiffOn.sum fun s _ => (hg s q).mul (contDiffOn_pderiv4_m15 hOpen (hZ_coord s) p))).add
      (ContDiffOn.sum fun s _ => (hg p s).mul (contDiffOn_pderiv4_m15 hOpen (hZ_coord s) q))
  have hB_sm : ∀ s c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ikDeformB4 g Z A_aux z s c) U := by
    intro s c; unfold ikDeformB4
    exact contDiffOn_const.mul (ContDiffOn.sum fun τ _ =>
      (hginv_sm s τ).mul ((hpi_sm c τ).add (hA c τ)))
  have hcovB_sm : ∀ a s c : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv11_4 g (ikDeformB4 g Z A_aux) z a s c) U := by
    intro a s c; unfold covDeriv11_4
    exact ((contDiffOn_pderiv4_m15 hOpen (hB_sm s c) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hB_sm lam c))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a c).mul (hB_sm s lam))
  have hlieΓ_sm : ∀ s a c : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivChristoffel4 Z g z s a c) U := by
    intro s a c; unfold lieDerivChristoffel4
    exact ((((ContDiffOn.sum fun d _ => (hZ_coord d).mul
      (contDiffOn_pderiv4_m15 hOpen (hΓ_sm s a c) d)).sub
      (ContDiffOn.sum fun d _ => (hΓ_sm d a c).mul
        (contDiffOn_pderiv4_m15 hOpen (hZ_coord s) d))).add
      (ContDiffOn.sum fun d _ => (hΓ_sm s d c).mul
        (contDiffOn_pderiv4_m15 hOpen (hZ_coord d) a))).add
      (ContDiffOn.sum fun d _ => (hΓ_sm s a d).mul
        (contDiffOn_pderiv4_m15 hOpen (hZ_coord d) c))).add
      (contDiffOn_pderiv4_m15 hOpen (contDiffOn_pderiv4_m15 hOpen (hZ_coord s) c) a)
  have hlieΓ_d : DifferentiableAt ℝ (fun z => lieDerivChristoffel4 Z g z σ α b) x :=
    ((hlieΓ_sm σ α b).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hcovB_d : DifferentiableAt ℝ (fun z => covDeriv11_4 g (ikDeformB4 g Z A_aux) z α σ b) x :=
    ((hcovB_sm α σ b).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hP_d : DifferentiableAt ℝ (fun z => ikCurlP4 g Z A_aux z σ b α) x := by
    have hev : (fun z => ikCurlP4 g Z A_aux z σ b α) =ᶠ[nhds x]
        fun z => 2 * (lieDerivChristoffel4 Z g z σ α b -
          covDeriv11_4 g (ikDeformB4 g Z A_aux) z α σ b) := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      linarith [ionescu_klainerman_palatini_cancellation hOpen hg hZ hA hSymm hdet hz σ α b]
    exact ((differentiableAt_const (2 : ℝ)).fun_mul (hlieΓ_d.fun_sub hcovB_d)).congr_of_eventuallyEq
      hev
  have hev_pal : (fun z => lieDerivChristoffel4 Z g z σ α b -
      covDeriv11_4 g (ikDeformB4 g Z A_aux) z α σ b) =ᶠ[nhds x]
      fun z => (1 / 2 : ℝ) * ikCurlP4 g Z A_aux z σ b α := by
    filter_upwards [hOpen.mem_nhds hx] with z hz
    exact ionescu_klainerman_palatini_cancellation hOpen hg hZ hA hSymm hdet hz σ α b
  have hp_diff :
      pderiv4 β (fun z => lieDerivChristoffel4 Z g z σ α b) x -
        pderiv4 β (fun z => covDeriv11_4 g (ikDeformB4 g Z A_aux) z α σ b) x =
      (1 / 2 : ℝ) * pderiv4 β (fun z => ikCurlP4 g Z A_aux z σ b α) x := by
    rw [← pderiv4_sub_m15 hlieΓ_d hcovB_d β, pderiv4_congr_nhds_m15 hev_pal β,
        pderiv4_const_mul_m15 (1 / 2 : ℝ) hP_d β]
  have hpt : ∀ s a c : Fin 4,
      lieDerivChristoffel4 Z g x s a c =
        covDeriv11_4 g (ikDeformB4 g Z A_aux) x a s c +
        (1 / 2 : ℝ) * ikCurlP4 g Z A_aux x s c a := fun s a c => by
    linarith [ionescu_klainerman_palatini_cancellation hOpen hg hZ hA hSymm hdet hx s a c]
  unfold covDeriv2_11_4 covDeriv12_4
  have hsub_p :
      pderiv4 β (fun z => lieDerivChristoffel4 Z g z σ α b) x =
        pderiv4 β (fun z => covDeriv11_4 g (ikDeformB4 g Z A_aux) z α σ b) x +
        (1 / 2 : ℝ) * pderiv4 β (fun z => ikCurlP4 g Z A_aux z σ b α) x := by
    linarith [hp_diff]
  rw [hsub_p]
  simp_rw [hpt]
  generalize christoffel4 g = Γ
  simp only [Fin.sum_univ_four]
  ring

/-- **Exact Closed Derivative-Loss-Free Ionescu–Klainerman Modified Curvature Wave Equation (`0 sorry`)**
(`arXiv:1108.3575`, §2.1, Lemma 2.8 & Proposition 2.9):
In any smooth 4D pure-vacuum spacetime (`SatisfiesEinsteinVacuum4 g Ω`, `Ric(g) = 0`), for any
smooth vector field `Z` and smooth antisymmetric `(0, 2)` tensor `A_aux` on an open set `U ⊆ Ω`,
`(□_g W_IK)^σ_{ρμν}` equals an explicit closed-form linear combination of
`(B_IK, ∇B_IK, P_IK, ∇P_IK, W_IK)` with background curvature coefficients `(g⁻¹, Riem, ∇Riem, ∇²Riem)`
and **zero** second derivatives of `(ℒ_Z g, A_aux)`. -/
theorem ionescu_klainerman_modified_curvature_wave_equation
    {g : Sym2Field4} {Z : VecField4} {A_aux : Sym2Field4} {Ω U : Set Vec4}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    (hOpenU : IsOpen U) (hU_Ω : U ⊆ Ω)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hA_skew : ∀ z ∈ U, ∀ p q : Fin 4, A_aux z p q + A_aux z q p = 0)
    {x : Vec4} (hx : x ∈ U) (σ ρ μ ν : Fin 4) :
    let B_IK := ikDeformB4 g Z A_aux
    let P_IK := ikCurlP4 g Z A_aux
    let W_IK := ikModifiedCurvature4 g Z A_aux
    let Γ_eff : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
      fun z s a c => covDeriv11_4 g B_IK z a s c + (1 / 2 : ℝ) * P_IK z s c a
    let dR_eff : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
      fun z s r m n => W_IK z s r m n - endomorphAct13_4 B_IK (riemann4 g) z s r m n
    ∑ α : Fin 4, ∑ β : Fin 4,
        (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g W_IK) x β α σ ρ μ ν =
      (∑ α : Fin 4, ∑ β : Fin 4,
        ((∑ q : Fin 4, B_IK x β q * (g x)⁻¹ q α) +
         (∑ p : Fin 4, (g x)⁻¹ β p * B_IK x α p)) *
          (covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
           penroseQuadForm4 (riemann4 g) (riemann4 g) x β α σ ρ μ ν)) +
      (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
        (endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z β s l)
           (fun z s r m n => covDeriv13_4 g (riemann4 g) z α s r m n) x σ ρ μ ν +
         endomorphAct13_4 B_IK
           (fun z s r m n => covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z β α s r m n) x σ ρ μ ν -
         christoffelAct14_4 Γ_eff (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν -
         endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * covDeriv12_4 g P_IK z β s l α)
           (riemann4 g) x σ ρ μ ν -
         endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * P_IK z s l α)
           (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x σ ρ μ ν -
         penroseQuadForm4 dR_eff (riemann4 g) x β α σ ρ μ ν -
         penroseQuadForm4 (riemann4 g) dR_eff x β α σ ρ μ ν)) := by
  intro B_IK P_IK W_IK Γ_eff dR_eff
  have hgU : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z a b) U :=
    fun a b => (hVac.smooth a b).mono hU_Ω
  have hSymmU : ∀ z ∈ U, (g z).IsSymm := fun z hz => (hVac.lorentzian z (hU_Ω hz)).isSymm
  have hdetU : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => (hVac.lorentzian z (hU_Ω hz)).det_neg.ne
  have hZ_coord : ∀ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z z a) U := fun a =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) a)).clm_apply hZ
  have hginv_sm : ∀ s c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (g z)⁻¹ s c) U :=
    fun s c => contDiffOn_matrix4_inv hgU hdetU s c
  have hΓ_sm : ∀ s a c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a c) U :=
    fun s a c => contDiffOn_christoffel4 hOpenU hgU hdetU s a c
  have hR_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z s r m n) U := by
    intro s r m n; unfold riemann4
    exact ((contDiffOn_pderiv4_m15 hOpenU (hΓ_sm s n r) m).sub
      (contDiffOn_pderiv4_m15 hOpenU (hΓ_sm s m r) n)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm s m lam).mul (hΓ_sm lam n r)).sub ((hΓ_sm s n lam).mul (hΓ_sm lam m r)))
  have hpi_sm : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivMetric4 Z g z p q) U := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun s _ => (hZ_coord s).mul (contDiffOn_pderiv4_m15 hOpenU (hgU p q) s)).add
      (ContDiffOn.sum fun s _ => (hgU s q).mul (contDiffOn_pderiv4_m15 hOpenU (hZ_coord s) p))).add
      (ContDiffOn.sum fun s _ => (hgU p s).mul (contDiffOn_pderiv4_m15 hOpenU (hZ_coord s) q))
  have hB_sm : ∀ s c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => B_IK z s c) U := by
    intro s c; dsimp only [B_IK]; unfold ikDeformB4
    exact contDiffOn_const.mul (ContDiffOn.sum fun τ _ =>
      (hginv_sm s τ).mul ((hpi_sm c τ).add (hA c τ)))
  have hlieR_sm : ∀ s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivRiemann4 Z g z s r m n) U := by
    intro s r m n; unfold lieDerivRiemann4
    exact ((((ContDiffOn.sum fun c _ => (hZ_coord c).mul
      (contDiffOn_pderiv4_m15 hOpenU (hR_sm s r m n) c)).sub
      (ContDiffOn.sum fun c _ => (hR_sm c r m n).mul
        (contDiffOn_pderiv4_m15 hOpenU (hZ_coord s) c))).add
      (ContDiffOn.sum fun c _ => (hR_sm s c m n).mul
        (contDiffOn_pderiv4_m15 hOpenU (hZ_coord c) r))).add
      (ContDiffOn.sum fun c _ => (hR_sm s r c n).mul
        (contDiffOn_pderiv4_m15 hOpenU (hZ_coord c) m))).add
      (ContDiffOn.sum fun c _ => (hR_sm s r m c).mul
        (contDiffOn_pderiv4_m15 hOpenU (hZ_coord c) n))
  have hBR_sm : ∀ s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => endomorphAct13_4 B_IK (riemann4 g) z s r m n) U := by
    intro s r m n; unfold endomorphAct13_4
    exact (((ContDiffOn.sum fun lam _ => (hB_sm s lam).mul (hR_sm lam r m n)).sub
      (ContDiffOn.sum fun lam _ => (hB_sm lam r).mul (hR_sm s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hB_sm lam m).mul (hR_sm s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hB_sm lam n).mul (hR_sm s r m lam))
  have hcov_lieR_sm : ∀ a s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv13_4 g (lieDerivRiemann4 Z g) z a s r m n) U := by
    intro a s r m n; unfold covDeriv13_4
    exact ((((contDiffOn_pderiv4_m15 hOpenU (hlieR_sm s r m n) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hlieR_sm lam r m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a r).mul (hlieR_sm s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a m).mul (hlieR_sm s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a n).mul (hlieR_sm s r m lam))
  have hcov_BR_sm : ∀ a s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => covDeriv13_4 g (endomorphAct13_4 B_IK (riemann4 g)) z a s r m n) U := by
    intro a s r m n; unfold covDeriv13_4
    exact ((((contDiffOn_pderiv4_m15 hOpenU (hBR_sm s r m n) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hBR_sm lam r m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a r).mul (hBR_sm s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a m).mul (hBR_sm s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a n).mul (hBR_sm s r m lam))
  -- Split ∇_β ∇_α W_IK = ∇_β ∇_α (ℒ_Z Riem) + ∇_β ∇_α (B_IK ⊙ Riem)
  have hW_cov13 : ∀ z ∈ U, ∀ a s r m n : Fin 4,
      covDeriv13_4 g W_IK z a s r m n =
        covDeriv13_4 g (lieDerivRiemann4 Z g) z a s r m n +
        covDeriv13_4 g (endomorphAct13_4 B_IK (riemann4 g)) z a s r m n := by
    intro z hz a s r m n
    have hd1 : DifferentiableAt ℝ (fun w => lieDerivRiemann4 Z g w s r m n) z :=
      ((hlieR_sm s r m n).contDiffAt (hOpenU.mem_nhds hz)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (fun w => endomorphAct13_4 B_IK (riemann4 g) w s r m n) z :=
      ((hBR_sm s r m n).contDiffAt (hOpenU.mem_nhds hz)).differentiableAt (by simp)
    have hw_def : W_IK = fun w s' r' m' n' =>
        lieDerivRiemann4 Z g w s' r' m' n' + endomorphAct13_4 B_IK (riemann4 g) w s' r' m' n' := rfl
    rw [hw_def]
    unfold covDeriv13_4
    rw [pderiv4_add_m15 hd1 hd2 a]
    simp only [Fin.sum_univ_four]; ring
  have hW_cov14 : ∀ β α : Fin 4,
      covDeriv14_4 g (covDeriv13_4 g W_IK) x β α σ ρ μ ν =
        covDeriv14_4 g (covDeriv13_4 g (lieDerivRiemann4 Z g)) x β α σ ρ μ ν +
        covDeriv14_4 g (covDeriv13_4 g (endomorphAct13_4 B_IK (riemann4 g))) x β α σ ρ μ ν := by
    intro β α
    have hev : (fun z => covDeriv13_4 g W_IK z α σ ρ μ ν) =ᶠ[nhds x]
        fun z => covDeriv13_4 g (lieDerivRiemann4 Z g) z α σ ρ μ ν +
          covDeriv13_4 g (endomorphAct13_4 B_IK (riemann4 g)) z α σ ρ μ ν := by
      filter_upwards [hOpenU.mem_nhds hx] with z hz
      exact hW_cov13 z hz α σ ρ μ ν
    have hd1 : DifferentiableAt ℝ (fun z => covDeriv13_4 g (lieDerivRiemann4 Z g) z α σ ρ μ ν) x :=
      ((hcov_lieR_sm α σ ρ μ ν).contDiffAt (hOpenU.mem_nhds hx)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ
        (fun z => covDeriv13_4 g (endomorphAct13_4 B_IK (riemann4 g)) z α σ ρ μ ν) x :=
      ((hcov_BR_sm α σ ρ μ ν).contDiffAt (hOpenU.mem_nhds hx)).differentiableAt (by simp)
    unfold covDeriv14_4
    rw [pderiv4_congr_nhds_m15 hev β, pderiv4_add_m15 hd1 hd2 β]
    simp_rw [hW_cov13 x hx]
    simp only [Fin.sum_univ_four]; ring
  simp_rw [hW_cov14]
  have hbox_split :
      (∑ α : Fin 4, ∑ β : Fin 4,
        (g x)⁻¹ β α * (covDeriv14_4 g (covDeriv13_4 g (lieDerivRiemann4 Z g)) x β α σ ρ μ ν +
          covDeriv14_4 g (covDeriv13_4 g (endomorphAct13_4 B_IK (riemann4 g))) x β α σ ρ μ ν)) =
      (∑ α : Fin 4, ∑ β : Fin 4,
        (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g (lieDerivRiemann4 Z g)) x β α σ ρ μ ν) +
      (∑ α : Fin 4, ∑ β : Fin 4,
        (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g (endomorphAct13_4 B_IK (riemann4 g))) x β α σ ρ μ ν) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hbox_split,
      linearized_penrose_wave_equation_lieDerivRiemann4 hVac hOpenU hU_Ω hZ hx σ ρ μ ν]
  simp_rw [covDeriv14_covDeriv13_endomorphAct13_eq hOpenU hgU hB_sm hR_sm hdetU hx _ _ σ ρ μ ν]
  have hpi_B := (lieDerivMetric4_eq_symm_ikDeformB4 (Z := Z) hOpenU hSymmU hdetU hx (hA_skew x hx)).2
  simp_rw [hpi_B]
  have hpal_pt : ∀ s a c : Fin 4,
      lieDerivChristoffel4 Z g x s a c = Γ_eff x s a c := fun s a c => by
    dsimp only [Γ_eff, B_IK, P_IK]
    linarith [ionescu_klainerman_palatini_cancellation hOpenU hgU hZ hA hSymmU hdetU hx s a c]
  have hpal_cov : ∀ β s a c : Fin 4,
      covDeriv12_4 g (lieDerivChristoffel4 Z g) x β s a c -
        covDeriv2_11_4 g B_IK x β a s c =
      (1 / 2 : ℝ) * covDeriv12_4 g P_IK x β s c a :=
    fun β s a c => covDeriv12_palatini_cancellation hOpenU hgU hZ hA hSymmU hdetU hx β s a c
  have hdR_pt : ∀ s r m n : Fin 4,
      lieDerivRiemann4 Z g x s r m n = dR_eff x s r m n := fun s r m n => by
    dsimp only [dR_eff, W_IK, B_IK]
    rw [ikModifiedCurvature4_eq_add_endomorphAct13]
    ring
  have hact14_eq : ∀ β α : Fin 4,
      christoffelAct14_4 (lieDerivChristoffel4 Z g) (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν =
        christoffelAct14_4 Γ_eff (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν := by
    intro β α
    unfold christoffelAct14_4
    simp_rw [hpal_pt]
  have hquad1_eq : ∀ β α : Fin 4,
      penroseQuadForm4 (lieDerivRiemann4 Z g) (riemann4 g) x β α σ ρ μ ν =
        penroseQuadForm4 dR_eff (riemann4 g) x β α σ ρ μ ν := by
    intro β α; unfold penroseQuadForm4; simp_rw [hdR_pt]
  have hquad2_eq : ∀ β α : Fin 4,
      penroseQuadForm4 (riemann4 g) (lieDerivRiemann4 Z g) x β α σ ρ μ ν =
        penroseQuadForm4 (riemann4 g) dR_eff x β α σ ρ μ ν := by
    intro β α; unfold penroseQuadForm4; simp_rw [hdR_pt]
  have hcancel_2nd : ∀ β α : Fin 4,
      endomorphAct13_4 (fun z s l => covDeriv2_11_4 g B_IK z β α s l) (riemann4 g) x σ ρ μ ν -
        christoffelAct13_4 (fun z s a l => covDeriv12_4 g (lieDerivChristoffel4 Z g) z β s a l)
          (riemann4 g) x α σ ρ μ ν =
      - endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * covDeriv12_4 g P_IK z β s l α)
          (riemann4 g) x σ ρ μ ν := by
    intro β α
    have hsub_s : ∀ s l : Fin 4,
        covDeriv2_11_4 g B_IK x β α s l - covDeriv12_4 g (lieDerivChristoffel4 Z g) x β s α l =
          - ((1 / 2 : ℝ) * covDeriv12_4 g P_IK x β s l α) :=
      fun s l => by linarith [hpal_cov β s α l]
    unfold endomorphAct13_4 christoffelAct13_4
    have hrew : ∀ (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        ((∑ lam : Fin 4, covDeriv2_11_4 g B_IK x β α σ lam * T lam ρ μ ν) -
         (∑ lam : Fin 4, covDeriv2_11_4 g B_IK x β α lam ρ * T σ lam μ ν) -
         (∑ lam : Fin 4, covDeriv2_11_4 g B_IK x β α lam μ * T σ ρ lam ν) -
         (∑ lam : Fin 4, covDeriv2_11_4 g B_IK x β α lam ν * T σ ρ μ lam)) -
        ((∑ lam : Fin 4, covDeriv12_4 g (lieDerivChristoffel4 Z g) x β σ α lam * T lam ρ μ ν) -
         (∑ lam : Fin 4, covDeriv12_4 g (lieDerivChristoffel4 Z g) x β lam α ρ * T σ lam μ ν) -
         (∑ lam : Fin 4, covDeriv12_4 g (lieDerivChristoffel4 Z g) x β lam α μ * T σ ρ lam ν) -
         (∑ lam : Fin 4, covDeriv12_4 g (lieDerivChristoffel4 Z g) x β lam α ν * T σ ρ μ lam)) =
        (∑ lam : Fin 4, (covDeriv2_11_4 g B_IK x β α σ lam -
            covDeriv12_4 g (lieDerivChristoffel4 Z g) x β σ α lam) * T lam ρ μ ν) -
        (∑ lam : Fin 4, (covDeriv2_11_4 g B_IK x β α lam ρ -
            covDeriv12_4 g (lieDerivChristoffel4 Z g) x β lam α ρ) * T σ lam μ ν) -
        (∑ lam : Fin 4, (covDeriv2_11_4 g B_IK x β α lam μ -
            covDeriv12_4 g (lieDerivChristoffel4 Z g) x β lam α μ) * T σ ρ lam ν) -
        (∑ lam : Fin 4, (covDeriv2_11_4 g B_IK x β α lam ν -
            covDeriv12_4 g (lieDerivChristoffel4 Z g) x β lam α ν) * T σ ρ μ lam) := by
      intro T; simp only [Fin.sum_univ_four]; ring
    rw [hrew (riemann4 g x)]
    simp_rw [hsub_s]
    generalize riemann4 g x = R_x
    simp only [Fin.sum_univ_four]; ring
  have hcancel_1st : ∀ β α : Fin 4,
      endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z α s l)
          (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x σ ρ μ ν -
        christoffelAct13_4 (lieDerivChristoffel4 Z g)
          (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x α σ ρ μ ν =
      - endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * P_IK z s l α)
          (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x σ ρ μ ν := by
    intro β α
    unfold endomorphAct13_4 christoffelAct13_4
    simp_rw [hpal_pt]
    dsimp only [Γ_eff]
    generalize covDeriv13_4 g (riemann4 g) x β = dR_x
    simp only [Fin.sum_univ_four]; ring
  simp_rw [hact14_eq, hquad1_eq, hquad2_eq]
  have hcomb_inner : ∀ β α : Fin 4,
      (endomorphAct13_4 (fun z s l => covDeriv2_11_4 g B_IK z β α s l) (riemann4 g) x σ ρ μ ν +
       endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z α s l)
         (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x σ ρ μ ν +
       endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z β s l)
         (fun z s r m n => covDeriv13_4 g (riemann4 g) z α s r m n) x σ ρ μ ν +
       endomorphAct13_4 B_IK
         (fun z s r m n => covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z β α s r m n) x σ ρ μ ν) -
      (christoffelAct14_4 Γ_eff (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
       christoffelAct13_4 (fun z s a l => covDeriv12_4 g (lieDerivChristoffel4 Z g) z β s a l)
         (riemann4 g) x α σ ρ μ ν +
       christoffelAct13_4 (lieDerivChristoffel4 Z g)
         (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x α σ ρ μ ν +
       penroseQuadForm4 dR_eff (riemann4 g) x β α σ ρ μ ν +
       penroseQuadForm4 (riemann4 g) dR_eff x β α σ ρ μ ν) =
      endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z β s l)
         (fun z s r m n => covDeriv13_4 g (riemann4 g) z α s r m n) x σ ρ μ ν +
       endomorphAct13_4 B_IK
         (fun z s r m n => covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z β α s r m n) x σ ρ μ ν -
       christoffelAct14_4 Γ_eff (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν -
       endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * covDeriv12_4 g P_IK z β s l α)
         (riemann4 g) x σ ρ μ ν -
       endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * P_IK z s l α)
         (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x σ ρ μ ν -
       penroseQuadForm4 dR_eff (riemann4 g) x β α σ ρ μ ν -
       penroseQuadForm4 (riemann4 g) dR_eff x β α σ ρ μ ν :=
    fun β α => by linarith [hcancel_2nd β α, hcancel_1st β α]
  have hfinal_sum :
      -(∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
          (christoffelAct14_4 Γ_eff (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
           christoffelAct13_4 (fun z s a l => covDeriv12_4 g (lieDerivChristoffel4 Z g) z β s a l)
             (riemann4 g) x α σ ρ μ ν +
           christoffelAct13_4 (lieDerivChristoffel4 Z g)
             (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x α σ ρ μ ν +
           penroseQuadForm4 dR_eff (riemann4 g) x β α σ ρ μ ν +
           penroseQuadForm4 (riemann4 g) dR_eff x β α σ ρ μ ν)) +
       (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
          (endomorphAct13_4 (fun z s l => covDeriv2_11_4 g B_IK z β α s l) (riemann4 g) x σ ρ μ ν +
           endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z α s l)
             (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x σ ρ μ ν +
           endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z β s l)
             (fun z s r m n => covDeriv13_4 g (riemann4 g) z α s r m n) x σ ρ μ ν +
           endomorphAct13_4 B_IK
             (fun z s r m n => covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z β α s r m n) x σ ρ μ ν)) =
       ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
          (endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z β s l)
             (fun z s r m n => covDeriv13_4 g (riemann4 g) z α s r m n) x σ ρ μ ν +
           endomorphAct13_4 B_IK
             (fun z s r m n => covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z β α s r m n) x σ ρ μ ν -
           christoffelAct14_4 Γ_eff (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν -
           endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * covDeriv12_4 g P_IK z β s l α)
             (riemann4 g) x σ ρ μ ν -
           endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * P_IK z s l α)
             (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x σ ρ μ ν -
           penroseQuadForm4 dR_eff (riemann4 g) x β α σ ρ μ ν -
           penroseQuadForm4 (riemann4 g) dR_eff x β α σ ρ μ ν) := by
    rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← mul_sub, hcomb_inner β α]
  linarith [hfinal_sum]

/-- **Exact Closed Ionescu–Klainerman Geodesic Transport System (`0 sorry`)**
(`arXiv:1108.3575`, §2.1, Lemmas 2.6–2.7, eqs. (2.10), (2.12)–(2.13), and Proposition 2.9):
On an open set `U` where `L₀` is geodesic (`∇_{L₀} L₀ = 0`), `L₀^μ (ℒ_Z g)_{μν} = 0`, and `A_aux`
solves the auxiliary transport ODE `(∇_{L₀} A_aux)_{ντ} = (∇_τ L₀)^μ π_{νμ} - (∇_ν L₀)^μ π_{τμ}`,
the tensors `B_IK`, `Ḃ_IK = ∇_{L₀} B_IK`, `P_IK`, and `W_IK` satisfy:
1. `∑_α L₀^α P_IK^σ_{b α} = 0`,
2. `Ḃ_IK^σ_b = b^σ_b = L₀^ρ (ℒ_Z Γ)^σ_{b ρ}`,
3. `∇_{L₀} Ḃ_IK^σ_ν + 2 (∇_ν L₀)^μ Ḃ_IK^σ_μ = L₀^μ L₀^ρ (W_IK - B_IK ⊙ Riem)^σ_{ρμν}`, and
4. `(1/2) ∇_{L₀} P_IK^σ_{b α} + (1/2) (∇_α L₀)^μ P_IK^σ_{b μ} = L₀^μ W_IK^σ_{b μ α} + L₀^μ (B_IK^λ_μ R^σ_{b λ α} + B_IK^λ_α R^σ_{b μ λ})`. -/
theorem ionescu_klainerman_transport_equations
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z L₀ : VecField4} {A_aux : Sym2Field4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hL₀_geod : ∀ z ∈ U, covDerivVec4 g L₀ L₀ z = 0)
    (hL₀_gauge : ∀ z ∈ U, ∀ β : Fin 4, ∑ μ : Fin 4, L₀ z μ * lieDerivMetric4 Z g z μ β = 0)
    (hA_ode : ∀ z ∈ U, ∀ ν τ : Fin 4,
      ∑ μ : Fin 4, L₀ z μ * covDerivSym2_4 g A_aux z μ ν τ =
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z τ μ * lieDerivMetric4 Z g z ν μ) -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z ν μ * lieDerivMetric4 Z g z τ μ)) :
    (∀ x ∈ U, ∀ σ b : Fin 4, ∑ α : Fin 4, L₀ x α * ikCurlP4 g Z A_aux x σ b α = 0) ∧
    (∀ x ∈ U, ∀ σ b : Fin 4,
      ikDeformBdot4 g Z L₀ A_aux x σ b = transverseChristoffelDef4 Z L₀ g x σ b) ∧
    (∀ x ∈ U, ∀ σ ν : Fin 4,
      (∑ μ : Fin 4, L₀ x μ * covDeriv11_4 g (ikDeformBdot4 g Z L₀ A_aux) x μ σ ν) +
      2 * (∑ μ : Fin 4, covDerivVec10_4 g L₀ x ν μ * ikDeformBdot4 g Z L₀ A_aux x σ μ) =
      ∑ μ : Fin 4, ∑ ρ : Fin 4, L₀ x μ * L₀ x ρ *
        (ikModifiedCurvature4 g Z A_aux x σ ρ μ ν -
         endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g) x σ ρ μ ν)) ∧
    (∀ x ∈ U, ∀ σ b α : Fin 4,
      (1 / 2 : ℝ) * (∑ μ : Fin 4, L₀ x μ * covDeriv12_4 g (ikCurlP4 g Z A_aux) x μ σ b α) +
      (1 / 2 : ℝ) * (∑ μ : Fin 4, covDerivVec10_4 g L₀ x α μ * ikCurlP4 g Z A_aux x σ b μ) =
      (∑ μ : Fin 4, L₀ x μ * ikModifiedCurvature4 g Z A_aux x σ b μ α) +
      (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ x μ *
        (ikDeformB4 g Z A_aux x lam μ * riemann4 g x σ b lam α +
         ikDeformB4 g Z A_aux x lam α * riemann4 g x σ b μ lam))) := by
  have hZ_coord : ∀ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z z a) U := fun a =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) a)).clm_apply hZ
  have hL₀_coord : ∀ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => L₀ z a) U := fun a =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) a)).clm_apply hL₀
  have hpi_sm : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivMetric4 Z g z p q) U := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun s _ => (hZ_coord s).mul (contDiffOn_pderiv4_m15 hOpen (hg p q) s)).add
      (ContDiffOn.sum fun s _ => (hg s q).mul (contDiffOn_pderiv4_m15 hOpen (hZ_coord s) p))).add
      (ContDiffOn.sum fun s _ => (hg p s).mul (contDiffOn_pderiv4_m15 hOpen (hZ_coord s) q))
  have hB_sm : ∀ s c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ikDeformB4 g Z A_aux z s c) U := by
    intro s c; unfold ikDeformB4
    exact contDiffOn_const.mul (ContDiffOn.sum fun τ _ =>
      (contDiffOn_matrix4_inv hg hdet s τ).mul ((hpi_sm c τ).add (hA c τ)))
  have hΓ_sm : ∀ s a c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a c) U :=
    fun s a c => contDiffOn_christoffel4 hOpen hg hdet s a c
  have hcovB_sm : ∀ a s c : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv11_4 g (ikDeformB4 g Z A_aux) z a s c) U := by
    intro a s c; unfold covDeriv11_4
    exact ((contDiffOn_pderiv4_m15 hOpen (hB_sm s c) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hB_sm lam c))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a c).mul (hB_sm s lam))
  -- Differentiate L₀^α π_{τα} = 0 covariantly in direction c
  have hgauge_cov : ∀ x ∈ U, ∀ c τ : Fin 4,
      ∑ α : Fin 4, L₀ x α * covDerivSym2_4 g (lieDerivMetric4 Z g) x c τ α =
        - ∑ α : Fin 4, covDerivVec10_4 g L₀ x c α * lieDerivMetric4 Z g x τ α := by
    intro x hx c τ
    have hL₀d : ∀ α : Fin 4, DifferentiableAt ℝ (fun z => L₀ z α) x := fun α =>
      ((hL₀_coord α).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
    have hpid : ∀ α : Fin 4, DifferentiableAt ℝ (fun z => lieDerivMetric4 Z g z τ α) x := fun α =>
      ((hpi_sm τ α).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
    have hev : (fun z => ∑ α : Fin 4, L₀ z α * lieDerivMetric4 Z g z τ α) =ᶠ[nhds x]
        fun _ => (0 : ℝ) := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      have hs : ∑ α : Fin 4, L₀ z α * lieDerivMetric4 Z g z τ α =
          ∑ α : Fin 4, L₀ z α * lieDerivMetric4 Z g z α τ :=
        Finset.sum_congr rfl fun α _ => by rw [lieDerivMetric4_symm hOpen hSymm hz τ α]
      rw [hs, hL₀_gauge z hz τ]
    have hd0 : pderiv4 c (fun z => ∑ α : Fin 4, L₀ z α * lieDerivMetric4 Z g z τ α) x = 0 := by
      rw [pderiv4_congr_nhds_m15 hev c]; unfold pderiv4; simp
    rw [pderiv4_sum_m15 univ (f := fun α z => L₀ z α * lieDerivMetric4 Z g z τ α)
      (fun α _ => (hL₀d α).fun_mul (hpid α)) c] at hd0
    have hprod : (∑ α : Fin 4, pderiv4 c (fun z => L₀ z α * lieDerivMetric4 Z g z τ α) x) =
        (∑ α : Fin 4, pderiv4 c (fun z => L₀ z α) x * lieDerivMetric4 Z g x τ α) +
        (∑ α : Fin 4, L₀ x α * pderiv4 c (fun z => lieDerivMetric4 Z g z τ α) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => pderiv4_mul_m15 (hL₀d α) (hpid α) c
    rw [hprod] at hd0
    have hmid_zero :
        ∑ α : Fin 4, L₀ x α *
          (∑ lam : Fin 4, christoffel4 g x lam c τ * lieDerivMetric4 Z g x lam α) = 0 := by
      have hex : ∑ α : Fin 4, L₀ x α *
            (∑ lam : Fin 4, christoffel4 g x lam c τ * lieDerivMetric4 Z g x lam α) =
          ∑ lam : Fin 4, christoffel4 g x lam c τ *
            (∑ α : Fin 4, L₀ x α * lieDerivMetric4 Z g x lam α) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hex]
      refine Finset.sum_eq_zero fun lam _ => ?_
      have hs : ∑ α : Fin 4, L₀ x α * lieDerivMetric4 Z g x lam α =
          ∑ α : Fin 4, L₀ x α * lieDerivMetric4 Z g x α lam :=
        Finset.sum_congr rfl fun α _ => by rw [lieDerivMetric4_symm hOpen hSymm hx lam α]
      rw [hs, hL₀_gauge x hx lam, mul_zero]
    unfold covDerivSym2_4 covDerivVec10_4
    have hre :
        (∑ α : Fin 4, L₀ x α *
          (pderiv4 c (fun z => lieDerivMetric4 Z g z τ α) x -
           (∑ lam : Fin 4, christoffel4 g x lam c τ * lieDerivMetric4 Z g x lam α) -
           (∑ lam : Fin 4, christoffel4 g x lam c α * lieDerivMetric4 Z g x τ lam))) +
        (∑ α : Fin 4, (pderiv4 c (fun z => L₀ z α) x +
          ∑ lam : Fin 4, christoffel4 g x α c lam * L₀ x lam) * lieDerivMetric4 Z g x τ α) =
        ((∑ α : Fin 4, pderiv4 c (fun z => L₀ z α) x * lieDerivMetric4 Z g x τ α) +
         (∑ α : Fin 4, L₀ x α * pderiv4 c (fun z => lieDerivMetric4 Z g z τ α) x)) -
        (∑ α : Fin 4, L₀ x α *
          (∑ lam : Fin 4, christoffel4 g x lam c τ * lieDerivMetric4 Z g x lam α)) := by
      simp only [Fin.sum_univ_four]; ring
    linarith [hd0, hmid_zero, hre]
  -- 1. L₀^α P_IK^σ_{b α} = 0
  have hP_trans_zero : ∀ x ∈ U, ∀ σ b : Fin 4,
      ∑ α : Fin 4, L₀ x α * ikCurlP4 g Z A_aux x σ b α = 0 := by
    intro x hx σ b
    unfold ikCurlP4
    have hex :
        ∑ α : Fin 4, L₀ x α * (∑ τ : Fin 4, (g x)⁻¹ σ τ *
          (covDerivSym2_4 g (lieDerivMetric4 Z g) x b τ α -
           covDerivSym2_4 g (lieDerivMetric4 Z g) x τ b α -
           covDerivSym2_4 g A_aux x α b τ)) =
        ∑ τ : Fin 4, (g x)⁻¹ σ τ *
          ((∑ α : Fin 4, L₀ x α * covDerivSym2_4 g (lieDerivMetric4 Z g) x b τ α) -
           (∑ α : Fin 4, L₀ x α * covDerivSym2_4 g (lieDerivMetric4 Z g) x τ b α) -
           (∑ α : Fin 4, L₀ x α * covDerivSym2_4 g A_aux x α b τ)) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hex]
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [hgauge_cov x hx b τ, hgauge_cov x hx τ b, hA_ode x hx b τ]
    ring
  -- 2. Ḃ_IK = b = transverseChristoffelDef4
  have hBdot_eq_b : ∀ x ∈ U, ∀ σ b : Fin 4,
      ikDeformBdot4 g Z L₀ A_aux x σ b = transverseChristoffelDef4 Z L₀ g x σ b := by
    intro x hx σ b
    have hsum_pal :
        (∑ α : Fin 4, L₀ x α * lieDerivChristoffel4 Z g x σ α b) -
        (∑ α : Fin 4, L₀ x α * covDeriv11_4 g (ikDeformB4 g Z A_aux) x α σ b) =
        (1 / 2 : ℝ) * (∑ α : Fin 4, L₀ x α * ikCurlP4 g Z A_aux x σ b α) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hp := ionescu_klainerman_palatini_cancellation hOpen hg hZ hA hSymm hdet hx σ α b
      linear_combination (L₀ x α) * hp
    rw [hP_trans_zero x hx σ b, mul_zero] at hsum_pal
    have hb_sym : transverseChristoffelDef4 Z L₀ g x σ b =
        ∑ α : Fin 4, L₀ x α * lieDerivChristoffel4 Z g x σ α b := by
      unfold transverseChristoffelDef4
      refine Finset.sum_congr rfl fun α _ => by
        rw [lieDerivChristoffel4_symm hOpen hg hZ hSymm hdet hx σ b α]
    unfold ikDeformBdot4
    linarith [hsum_pal, hb_sym]
  -- Helper: covDeriv11_4 agrees on Ḃ_IK and b on U
  have hcov_Bdot_eq_b : ∀ x ∈ U, ∀ c σ b : Fin 4,
      covDeriv11_4 g (ikDeformBdot4 g Z L₀ A_aux) x c σ b =
        covDeriv11_4 g (transverseChristoffelDef4 Z L₀ g) x c σ b := by
    intro x hx c σ b
    have hev : (fun z => ikDeformBdot4 g Z L₀ A_aux z σ b) =ᶠ[nhds x]
        fun z => transverseChristoffelDef4 Z L₀ g z σ b := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact hBdot_eq_b z hz σ b
    unfold covDeriv11_4
    rw [pderiv4_congr_nhds_m15 hev c]
    simp_rw [hBdot_eq_b x hx]
  -- 3. Geodesic transport ODE for Ḃ_IK
  have htrans_M := transverse_geodesic_transport_lieDerivMetric4 hOpen hg hZ hL₀ hSymm hdet
    hL₀_geod hL₀_gauge
  have htrans_b := transverse_geodesic_transport_lieDerivChristoffel4 hOpen hg hZ hL₀ hSymm hdet
    hL₀_geod htrans_M.2
  have hBdot_ode : ∀ x ∈ U, ∀ σ ν : Fin 4,
      (∑ μ : Fin 4, L₀ x μ * covDeriv11_4 g (ikDeformBdot4 g Z L₀ A_aux) x μ σ ν) +
      2 * (∑ μ : Fin 4, covDerivVec10_4 g L₀ x ν μ * ikDeformBdot4 g Z L₀ A_aux x σ μ) =
      ∑ μ : Fin 4, ∑ ρ : Fin 4, L₀ x μ * L₀ x ρ *
        (ikModifiedCurvature4 g Z A_aux x σ ρ μ ν -
         endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g) x σ ρ μ ν) := by
    intro x hx σ ν
    simp_rw [hcov_Bdot_eq_b x hx _ σ ν, hBdot_eq_b x hx σ _]
    rw [htrans_b x hx σ ν]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [ikModifiedCurvature4_eq_add_endomorphAct13]
    ring
  -- 4. Geodesic transport ODE for P_IK
  refine ⟨hP_trans_zero, hBdot_eq_b, hBdot_ode, ?_⟩
  intro x hx σ b α
  have hL₀d : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z => L₀ z μ) x := fun μ =>
    ((hL₀_coord μ).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hcovBd : ∀ μ s c : Fin 4,
      DifferentiableAt ℝ (fun z => covDeriv11_4 g (ikDeformB4 g Z A_aux) z μ s c) x :=
    fun μ s c => ((hcovB_sm μ s c).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hcov11_Bdot_expand :
      covDeriv11_4 g (ikDeformBdot4 g Z L₀ A_aux) x α σ b =
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ x α μ * covDeriv11_4 g (ikDeformB4 g Z A_aux) x μ σ b) +
        (∑ μ : Fin 4, L₀ x μ * covDeriv2_11_4 g (ikDeformB4 g Z A_aux) x α μ σ b) := by
    let dB : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ := covDeriv11_4 g (ikDeformB4 g Z A_aux)
    have hp_Bdot :
        pderiv4 α (fun z => ikDeformBdot4 g Z L₀ A_aux z σ b) x =
          ∑ μ : Fin 4, (pderiv4 α (fun z => L₀ z μ) x * dB x μ σ b +
            L₀ x μ * pderiv4 α (fun z => dB z μ σ b) x) := by
      change pderiv4 α (fun z => ∑ μ : Fin 4, L₀ z μ * dB z μ σ b) x = _
      rw [pderiv4_sum_m15 univ (f := fun μ z => L₀ z μ * dB z μ σ b)
        (fun μ _ => (hL₀d μ).fun_mul (hcovBd μ σ b)) α]
      refine Finset.sum_congr rfl fun μ _ => pderiv4_mul_m15 (hL₀d μ) (hcovBd μ σ b) α
    unfold covDeriv11_4
    rw [hp_Bdot]
    change (∑ μ : Fin 4, (pderiv4 α (fun z => L₀ z μ) x * dB x μ σ b +
              L₀ x μ * pderiv4 α (fun z => dB z μ σ b) x)) +
           (∑ lam : Fin 4, christoffel4 g x σ α lam * (∑ μ : Fin 4, L₀ x μ * dB x μ lam b)) -
           (∑ lam : Fin 4, christoffel4 g x lam α b * (∑ μ : Fin 4, L₀ x μ * dB x μ σ lam)) =
      (∑ μ : Fin 4, covDerivVec10_4 g L₀ x α μ * dB x μ σ b) +
      (∑ μ : Fin 4, L₀ x μ * covDeriv12_4 g (fun z s a l => dB z a s l) x α σ μ b)
    unfold covDerivVec10_4 covDeriv12_4
    generalize christoffel4 g x = Γx
    simp only [Fin.sum_univ_four]
    ring
  have hsum_pal_cov :
      (1 / 2 : ℝ) * (∑ μ : Fin 4, L₀ x μ * covDeriv12_4 g (ikCurlP4 g Z A_aux) x μ σ b α) =
        (∑ μ : Fin 4, L₀ x μ * covDeriv12_4 g (lieDerivChristoffel4 Z g) x μ σ α b) -
        (∑ μ : Fin 4, L₀ x μ * covDeriv2_11_4 g (ikDeformB4 g Z A_aux) x μ α σ b) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hc := covDeriv12_palatini_cancellation hOpen hg hZ hA hSymm hdet hx μ σ α b
    linear_combination - (L₀ x μ) * hc
  have hfull := transverse_geodesic_transport_full_lieDerivChristoffel4 hOpen hg hZ hL₀ hSymm hdet
    hx σ α b
  have hcomm_sum :
      ∑ μ : Fin 4, L₀ x μ * covDeriv2_11_4 g (ikDeformB4 g Z A_aux) x μ α σ b =
        (∑ μ : Fin 4, L₀ x μ * covDeriv2_11_4 g (ikDeformB4 g Z A_aux) x α μ σ b) +
        (∑ μ : Fin 4, L₀ x μ *
          ((∑ lam : Fin 4, riemann4 g x σ lam μ α * ikDeformB4 g Z A_aux x lam b) -
           (∑ lam : Fin 4, riemann4 g x lam b μ α * ikDeformB4 g Z A_aux x σ lam))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hrc := covDeriv2_11_ricci_comm hOpen hg hB_sm hSymm hdet hx μ α σ b
    linear_combination (L₀ x μ) * hrc
  have hdL_pal :
      (∑ μ : Fin 4, covDerivVec10_4 g L₀ x α μ * covDeriv11_4 g (ikDeformB4 g Z A_aux) x μ σ b) -
      (∑ μ : Fin 4, covDerivVec10_4 g L₀ x α μ * lieDerivChristoffel4 Z g x σ μ b) =
      - (1 / 2 : ℝ) * (∑ μ : Fin 4, covDerivVec10_4 g L₀ x α μ * ikCurlP4 g Z A_aux x σ b μ) := by
    have h1 :
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ x α μ * covDeriv11_4 g (ikDeformB4 g Z A_aux) x μ σ b) -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ x α μ * lieDerivChristoffel4 Z g x σ μ b) =
        - ∑ μ : Fin 4, covDerivVec10_4 g L₀ x α μ *
          (lieDerivChristoffel4 Z g x σ μ b - covDeriv11_4 g (ikDeformB4 g Z A_aux) x μ σ b) := by
      simp only [Fin.sum_univ_four]; ring
    rw [h1]
    simp_rw [ionescu_klainerman_palatini_cancellation hOpen hg hZ hA hSymm hdet hx σ _ b]
    simp only [Fin.sum_univ_four]; ring
  have hcurv_cancel :
      (∑ μ : Fin 4, L₀ x μ * lieDerivRiemann4 Z g x σ b μ α) -
      (∑ μ : Fin 4, L₀ x μ *
        ((∑ lam : Fin 4, riemann4 g x σ lam μ α * ikDeformB4 g Z A_aux x lam b) -
         (∑ lam : Fin 4, riemann4 g x lam b μ α * ikDeformB4 g Z A_aux x σ lam))) =
      (∑ μ : Fin 4, L₀ x μ * ikModifiedCurvature4 g Z A_aux x σ b μ α) +
      (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ x μ *
        (ikDeformB4 g Z A_aux x lam μ * riemann4 g x σ b lam α +
         ikDeformB4 g Z A_aux x lam α * riemann4 g x σ b μ lam)) := by
    have hlieR_eq : ∀ μ : Fin 4,
        lieDerivRiemann4 Z g x σ b μ α =
          ikModifiedCurvature4 g Z A_aux x σ b μ α -
          endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g) x σ b μ α := fun μ => by
      rw [ikModifiedCurvature4_eq_add_endomorphAct13]; ring
    simp_rw [hlieR_eq]
    unfold endomorphAct13_4
    generalize ikModifiedCurvature4 g Z A_aux x = Wx
    generalize ikDeformB4 g Z A_aux x = Bx
    generalize riemann4 g x = Rx
    simp only [Fin.sum_univ_four]; ring
  have hb_cov_match := hcov_Bdot_eq_b x hx α σ b
  linarith [hsum_pal_cov, hfull, hcomm_sum, hcov11_Bdot_expand, hb_cov_match, hdL_pal, hcurv_cancel]

/-- **Adapted-Coordinate 4D `S¹`-Orbit Cancellation for `W_IK` (`0 sorry`)**:
On any `(ΦZ)`-adapted open chart `U` where `Z` has constant coordinate components (`∀ y ∈ U, Z y = Z₀`),
the `S¹`-orbit integral of `W_IK = ℒ_Z Riem + B_IK ⊙ Riem` kills `ℒ_Z Riem` identically, reducing
`∫_0^{2π} W_IK(ΦZ(θ, x)) dθ` purely to `∫_0^{2π} (B_IK ⊙ Riem)(ΦZ(θ, x)) dθ`. -/
theorem adapted_orbit_integral_ikModifiedCurvature4
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z : VecField4} {Z₀ : Vec4}
    {A_aux : Sym2Field4} {ΦZ : ℝ → Vec4 → Vec4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hZ_const : ∀ y ∈ U, Z y = Z₀)
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_zero : ∀ y ∈ U, ΦZ 0 y = y)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ y ∈ U, ΦZ (θ₁ + θ₂) y = ΦZ θ₁ (ΦZ θ₂ y))
    (hΦZ_per : ∀ y ∈ U, ΦZ (2 * Real.pi) y = y)
    (hΦZ_gen : ∀ y ∈ U, ∀ α : Fin 4, HasDerivAt (fun τ => ΦZ τ y α) (Z y α) 0)
    {x : Vec4} (hx : x ∈ U) (σ ρ μ ν : Fin 4) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ikModifiedCurvature4 g Z A_aux (ΦZ θ x) σ ρ μ ν) =
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g) (ΦZ θ x) σ ρ μ ν) := by
  have hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z U :=
    contDiffOn_const.congr fun y hy => hZ_const y hy
  have hZ_coord : ∀ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z z a) U := fun a =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) a)).clm_apply hZ_sm
  have hΓ_sm : ∀ s a c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a c) U :=
    fun s a c => contDiffOn_christoffel4 hOpen hg hdet s a c
  have hR_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z s r m n) U := by
    intro s r m n; unfold riemann4
    exact ((contDiffOn_pderiv4_m15 hOpen (hΓ_sm s n r) m).sub
      (contDiffOn_pderiv4_m15 hOpen (hΓ_sm s m r) n)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm s m lam).mul (hΓ_sm lam n r)).sub ((hΓ_sm s n lam).mul (hΓ_sm lam m r)))
  have hpi_sm : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivMetric4 Z g z p q) U := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun s _ => (hZ_coord s).mul (contDiffOn_pderiv4_m15 hOpen (hg p q) s)).add
      (ContDiffOn.sum fun s _ => (hg s q).mul (contDiffOn_pderiv4_m15 hOpen (hZ_coord s) p))).add
      (ContDiffOn.sum fun s _ => (hg p s).mul (contDiffOn_pderiv4_m15 hOpen (hZ_coord s) q))
  have hB_sm : ∀ s c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ikDeformB4 g Z A_aux z s c) U := by
    intro s c; unfold ikDeformB4
    exact contDiffOn_const.mul (ContDiffOn.sum fun τ _ =>
      (contDiffOn_matrix4_inv hg hdet s τ).mul ((hpi_sm c τ).add (hA c τ)))
  have hlieR_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivRiemann4 Z g z σ ρ μ ν) U := by
    unfold lieDerivRiemann4
    exact ((((ContDiffOn.sum fun c _ => (hZ_coord c).mul
      (contDiffOn_pderiv4_m15 hOpen (hR_sm σ ρ μ ν) c)).sub
      (ContDiffOn.sum fun c _ => (hR_sm c ρ μ ν).mul
        (contDiffOn_pderiv4_m15 hOpen (hZ_coord σ) c))).add
      (ContDiffOn.sum fun c _ => (hR_sm σ c μ ν).mul
        (contDiffOn_pderiv4_m15 hOpen (hZ_coord c) ρ))).add
      (ContDiffOn.sum fun c _ => (hR_sm σ ρ c ν).mul
        (contDiffOn_pderiv4_m15 hOpen (hZ_coord c) μ))).add
      (ContDiffOn.sum fun c _ => (hR_sm σ ρ μ c).mul
        (contDiffOn_pderiv4_m15 hOpen (hZ_coord c) ν))
  have hBR_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g) z σ ρ μ ν) U := by
    unfold endomorphAct13_4
    exact (((ContDiffOn.sum fun lam _ => (hB_sm σ lam).mul (hR_sm lam ρ μ ν)).sub
      (ContDiffOn.sum fun lam _ => (hB_sm lam ρ).mul (hR_sm σ lam μ ν))).sub
      (ContDiffOn.sum fun lam _ => (hB_sm lam μ).mul (hR_sm σ ρ lam ν))).sub
      (ContDiffOn.sum fun lam _ => (hB_sm lam ν).mul (hR_sm σ ρ μ lam))
  have horb_deriv : ∀ θ : ℝ, HasDerivAt (fun s => ΦZ s x) (Z (ΦZ θ x)) θ :=
    periodic_flow_orbit_hasDerivAt hΦZ_U hΦZ_add hΦZ_gen hx
  have horb_cont : Continuous (fun s => ΦZ s x) :=
    continuous_iff_continuousAt.mpr fun θ => (horb_deriv θ).continuousAt
  have hint1 : IntervalIntegrable (fun θ => lieDerivRiemann4 Z g (ΦZ θ x) σ ρ μ ν)
      volume 0 (2 * Real.pi) :=
    (hlieR_sm.continuousOn.comp_continuous horb_cont fun θ => hΦZ_U θ hx).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun θ => endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g) (ΦZ θ x) σ ρ μ ν)
      volume 0 (2 * Real.pi) :=
    (hBR_sm.continuousOn.comp_continuous horb_cont fun θ => hΦZ_U θ hx).intervalIntegrable _ _
  have hzero := (adapted_orbit_integral_covDeriv_lieDerivChristoffel4_eq_zero
    hOpen hg hSymm hdet hZ_const hΦZ_U hΦZ_zero hΦZ_add hΦZ_per hΦZ_gen hx σ ρ μ ν).1
  have hfn : (fun θ => ikModifiedCurvature4 g Z A_aux (ΦZ θ x) σ ρ μ ν) =
      fun θ => lieDerivRiemann4 Z g (ΦZ θ x) σ ρ μ ν +
        endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g) (ΦZ θ x) σ ρ μ ν := rfl
  rw [hfn, intervalIntegral.integral_add hint1 hint2, hzero, zero_add]

private def HasFlatJetsOn4 (U H : Set Vec4) (L₀ : VecField4) (f : Vec4 → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) f U ∧ ∀ m : ℕ, ∀ x ∈ H, iterLieScalar4 m L₀ f x = 0

private lemma hasFlatJetsOn4_add {U H : Set Vec4} (hOpen : IsOpen U) (hH_U : H ⊆ U)
    {L₀ : VecField4} (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U) {f₁ f₂ : Vec4 → ℝ}
    (h₁ : HasFlatJetsOn4 U H L₀ f₁) (h₂ : HasFlatJetsOn4 U H L₀ f₂) :
    HasFlatJetsOn4 U H L₀ (fun z => f₁ z + f₂ z) := by
  refine ⟨h₁.1.add h₂.1, fun m x hxH => ?_⟩
  rw [iterLieScalar4_add hOpen hL₀ h₁.1 h₂.1 m (hH_U hxH), h₁.2 m x hxH, h₂.2 m x hxH, add_zero]

private lemma hasFlatJetsOn4_sub {U H : Set Vec4} (hOpen : IsOpen U) (hH_U : H ⊆ U)
    {L₀ : VecField4} (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U) {f₁ f₂ : Vec4 → ℝ}
    (h₁ : HasFlatJetsOn4 U H L₀ f₁) (h₂ : HasFlatJetsOn4 U H L₀ f₂) :
    HasFlatJetsOn4 U H L₀ (fun z => f₁ z - f₂ z) := by
  refine ⟨h₁.1.sub h₂.1, fun m x hxH => ?_⟩
  rw [iterLieScalar4_sub hOpen hL₀ h₁.1 h₂.1 m (hH_U hxH), h₁.2 m x hxH, h₂.2 m x hxH, sub_self]

private lemma hasFlatJetsOn4_sum {ι : Type*} (s : Finset ι) {U H : Set Vec4}
    (hOpen : IsOpen U) (hH_U : H ⊆ U) {L₀ : VecField4} (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    {f : ι → Vec4 → ℝ} (hf : ∀ i ∈ s, HasFlatJetsOn4 U H L₀ (f i)) :
    HasFlatJetsOn4 U H L₀ (fun z => ∑ i ∈ s, f i z) := by
  refine ⟨ContDiffOn.sum fun i hi => (hf i hi).1, fun m x hxH => ?_⟩
  rw [iterLieScalar4_sum s hOpen hL₀ (fun i hi => (hf i hi).1) m (hH_U hxH)]
  exact Finset.sum_eq_zero fun i hi => (hf i hi).2 m x hxH

private lemma hasFlatJetsOn4_mul_left {U H : Set Vec4} (hOpen : IsOpen U) (hH_U : H ⊆ U)
    {L₀ : VecField4} (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U) {c f : Vec4 → ℝ}
    (hc : ContDiffOn ℝ (⊤ : ℕ∞) c U) (hf : HasFlatJetsOn4 U H L₀ f) :
    HasFlatJetsOn4 U H L₀ (fun z => c z * f z) := by
  refine ⟨hc.mul hf.1, fun m x hxH => ?_⟩
  exact iterLieScalar4_mul_zero_of_le hOpen hL₀ m hc hf.1 (hH_U hxH) (fun k _ => hf.2 k x hxH)

private lemma hasFlatJetsOn4_mul_right {U H : Set Vec4} (hOpen : IsOpen U) (hH_U : H ⊆ U)
    {L₀ : VecField4} (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U) {f c : Vec4 → ℝ}
    (hf : HasFlatJetsOn4 U H L₀ f) (hc : ContDiffOn ℝ (⊤ : ℕ∞) c U) :
    HasFlatJetsOn4 U H L₀ (fun z => f z * c z) := by
  have heq : (fun z => f z * c z) = fun z => c z * f z := funext fun z => mul_comm _ _
  rw [heq]
  exact hasFlatJetsOn4_mul_left hOpen hH_U hL₀ hc hf

private lemma hasFlatJetsOn4_pderiv4 {U H : Set Vec4} (hOpen : IsOpen U)
    {L₀ : VecField4} {r_aff : Vec4 → ℝ}
    (hH_ra : H = {z ∈ U | r_aff z = 0})
    (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hra_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_aff U)
    (hL₀_cal : ∀ x ∈ H, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ r_aff x = 1)
    {f : Vec4 → ℝ} (hf : HasFlatJetsOn4 U H L₀ f) (α : Fin 4) :
    HasFlatJetsOn4 U H L₀ (pderiv4 α f) :=
  ⟨contDiffOn_pderiv4_m15 hOpen hf.1 α,
   fun m x hxH => all_transverse_jets_pderiv4_eq_zero hOpen hH_ra hL₀ hra_sm hL₀_cal hf.1 hf.2 m α x hxH⟩

/-- **All-Order Horizon Jet Vanishing for the Full Ionescu–Klainerman `(A_aux, B_IK, ∇B_IK, Ḃ_IK,
∇Ḃ_IK, P_IK, ∇P_IK, W_IK, ∂W_IK)` System (`0 sorry`)**:
On any calibrated collar `(U, H, L₀, r_aff)` (`H = {z ∈ U | r_aff z = 0}`, `dr_aff(L₀)|_H = 1`),
whenever `A_aux|_H = 0`, `A_aux` solves `(∇_{L₀} A_aux)_{ντ} = (∇_τ L₀)^μ π_{νμ} - (∇_ν L₀)^μ π_{τμ}`,
and all transverse jets `(D_{L₀})^m (ℒ_Z g)|_H = 0` vanish (`∀ m : ℕ`), all transverse jets
`(D_{L₀})^m|_H = 0` vanish to every order `m ∈ ℕ` for `A_aux`, `B_IK`, `∇B_IK`, `Ḃ_IK`, `∇Ḃ_IK`,
`P_IK`, `∇P_IK`, `W_IK`, and `∂_α W_IK`. -/
theorem all_transverse_jets_ikSystem_of_metric_jets
    {U H : Set Vec4} (hOpen : IsOpen U)
    {g : Sym2Field4} {Z L₀ : VecField4} {A_aux : Sym2Field4} {r_aff : Vec4 → ℝ}
    (hH_ra : H = {z ∈ U | r_aff z = 0})
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hra_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_aff U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hL₀_cal : ∀ x ∈ H, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ r_aff x = 1)
    (hA_H : ∀ x ∈ H, ∀ ν τ : Fin 4, A_aux x ν τ = 0)
    (hA_ode : ∀ z ∈ U, ∀ ν τ : Fin 4,
      ∑ μ : Fin 4, L₀ z μ * covDerivSym2_4 g A_aux z μ ν τ =
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z τ μ * lieDerivMetric4 Z g z ν μ) -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z ν μ * lieDerivMetric4 Z g z τ μ))
    (hjets : ∀ m : ℕ, ∀ x ∈ H, ∀ μ ν : Fin 4,
      iterLieScalar4 m L₀ (fun z => lieDerivMetric4 Z g z μ ν) x = 0) :
    (∀ m : ℕ, ∀ x ∈ H, ∀ ν τ : Fin 4,
      iterLieScalar4 m L₀ (fun z => A_aux z ν τ) x = 0) ∧
    (∀ m : ℕ, ∀ x ∈ H, ∀ σ b : Fin 4,
      iterLieScalar4 m L₀ (fun z => ikDeformB4 g Z A_aux z σ b) x = 0) ∧
    (∀ m : ℕ, ∀ x ∈ H, ∀ α σ b : Fin 4,
      iterLieScalar4 m L₀ (fun z => covDeriv11_4 g (ikDeformB4 g Z A_aux) z α σ b) x = 0) ∧
    (∀ m : ℕ, ∀ x ∈ H, ∀ σ b : Fin 4,
      iterLieScalar4 m L₀ (fun z => ikDeformBdot4 g Z L₀ A_aux z σ b) x = 0) ∧
    (∀ m : ℕ, ∀ x ∈ H, ∀ α σ b : Fin 4,
      iterLieScalar4 m L₀ (fun z => covDeriv11_4 g (ikDeformBdot4 g Z L₀ A_aux) z α σ b) x = 0) ∧
    (∀ m : ℕ, ∀ x ∈ H, ∀ σ b α : Fin 4,
      iterLieScalar4 m L₀ (fun z => ikCurlP4 g Z A_aux z σ b α) x = 0) ∧
    (∀ m : ℕ, ∀ x ∈ H, ∀ β σ b α : Fin 4,
      iterLieScalar4 m L₀ (fun z => covDeriv12_4 g (ikCurlP4 g Z A_aux) z β σ b α) x = 0) ∧
    (∀ m : ℕ, ∀ x ∈ H, ∀ σ ρ μ ν : Fin 4,
      iterLieScalar4 m L₀ (fun z => ikModifiedCurvature4 g Z A_aux z σ ρ μ ν) x = 0) ∧
    (∀ m : ℕ, ∀ x ∈ H, ∀ α σ ρ μ ν : Fin 4,
      iterLieScalar4 m L₀ (pderiv4 α (fun z => ikModifiedCurvature4 g Z A_aux z σ ρ μ ν)) x = 0) := by
  have hH_U : H ⊆ U := by intro z hz; rw [hH_ra] at hz; exact hz.1
  have hZ_coord : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z z α) U := fun α =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) α)).clm_apply hZ
  have hL₀_coord : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => L₀ z α) U := fun α =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) α)).clm_apply hL₀_sm
  have hΓ_sm : ∀ s a c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a c) U :=
    fun s a c => contDiffOn_christoffel4 hOpen hg hdet s a c
  have hginv_sm : ∀ s c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (g z)⁻¹ s c) U :=
    fun s c => contDiffOn_matrix4_inv hg hdet s c
  have hR_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z s r m n) U := by
    intro s r m n; unfold riemann4
    exact ((contDiffOn_pderiv4_m15 hOpen (hΓ_sm s n r) m).sub
      (contDiffOn_pderiv4_m15 hOpen (hΓ_sm s m r) n)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm s m lam).mul (hΓ_sm lam n r)).sub ((hΓ_sm s n lam).mul (hΓ_sm lam m r)))
  have hcovL₀_sm : ∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDerivVec10_4 g L₀ z a μ) U := by
    intro a μ; unfold covDerivVec10_4
    exact (contDiffOn_pderiv4_m15 hOpen (hL₀_coord μ) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm μ a lam).mul (hL₀_coord lam))
  have hpi_flat : ∀ p q : Fin 4, HasFlatJetsOn4 U H L₀ (fun z => lieDerivMetric4 Z g z p q) := by
    intro p q
    refine ⟨?_, fun m x hxH => hjets m x hxH p q⟩
    unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun s _ => (hZ_coord s).mul (contDiffOn_pderiv4_m15 hOpen (hg p q) s)).add
      (ContDiffOn.sum fun s _ => (hg s q).mul (contDiffOn_pderiv4_m15 hOpen (hZ_coord s) p))).add
      (ContDiffOn.sum fun s _ => (hg p s).mul (contDiffOn_pderiv4_m15 hOpen (hZ_coord s) q))
  -- 1. Strong induction on M for A_aux jets along H using hA_ode and hA_H
  have hA_ode_lie : ∀ ν τ : Fin 4,
      EqOn (iterLieScalar4 1 L₀ (fun z => A_aux z ν τ))
        (fun z =>
          (∑ μ : Fin 4, L₀ z μ *
            ((∑ lam : Fin 4, christoffel4 g z lam μ ν * A_aux z lam τ) +
             (∑ lam : Fin 4, christoffel4 g z lam μ τ * A_aux z ν lam))) +
          ((∑ μ : Fin 4, covDerivVec10_4 g L₀ z τ μ * lieDerivMetric4 Z g z ν μ) -
           (∑ μ : Fin 4, covDerivVec10_4 g L₀ z ν μ * lieDerivMetric4 Z g z τ μ))) U := by
    intro ν τ z hz
    have hod := hA_ode z hz ν τ
    unfold covDerivSym2_4 at hod
    have h1 : iterLieScalar4 1 L₀ (fun w => A_aux w ν τ) z =
        ∑ μ : Fin 4, L₀ z μ * pderiv4 μ (fun w => A_aux w ν τ) z := rfl
    rw [h1]
    have halg :
        (∑ μ : Fin 4, L₀ z μ *
          (pderiv4 μ (fun w => A_aux w ν τ) z -
           (∑ lam : Fin 4, christoffel4 g z lam μ ν * A_aux z lam τ) -
           (∑ lam : Fin 4, christoffel4 g z lam μ τ * A_aux z ν lam))) +
        (∑ μ : Fin 4, L₀ z μ *
          ((∑ lam : Fin 4, christoffel4 g z lam μ ν * A_aux z lam τ) +
           (∑ lam : Fin 4, christoffel4 g z lam μ τ * A_aux z ν lam))) =
        ∑ μ : Fin 4, L₀ z μ * pderiv4 μ (fun w => A_aux w ν τ) z := by
      simp only [Fin.sum_univ_four]; ring
    linarith [hod, halg]
  have hA_strong : ∀ M : ℕ, ∀ k ≤ M, ∀ x ∈ H, ∀ ν τ : Fin 4,
      iterLieScalar4 k L₀ (fun z => A_aux z ν τ) x = 0 := by
    intro M
    induction M with
    | zero =>
        intro k hk x hxH ν τ
        rcases Nat.le_zero.mp hk with rfl
        exact hA_H x hxH ν τ
    | succ M ih =>
        intro k hk x hxH ν τ
        rcases Nat.of_le_succ hk with hle | rfl
        · exact ih k hle x hxH ν τ
        · have hxU : x ∈ U := hH_U hxH
          rw [iterLieScalar4_succ_right,
              iterLieScalar4_congr_on_open hOpen M L₀ (hA_ode_lie ν τ) hxU]
          let f_hom : Vec4 → ℝ := fun z =>
            ∑ μ : Fin 4, L₀ z μ *
              ((∑ lam : Fin 4, christoffel4 g z lam μ ν * A_aux z lam τ) +
               (∑ lam : Fin 4, christoffel4 g z lam μ τ * A_aux z ν lam))
          let f_src : Vec4 → ℝ := fun z =>
            (∑ μ : Fin 4, covDerivVec10_4 g L₀ z τ μ * lieDerivMetric4 Z g z ν μ) -
            (∑ μ : Fin 4, covDerivVec10_4 g L₀ z ν μ * lieDerivMetric4 Z g z τ μ)
          have hf_src_flat : HasFlatJetsOn4 U H L₀ f_src :=
            hasFlatJetsOn4_sub hOpen hH_U hL₀_sm
              (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun μ _ =>
                hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm (hcovL₀_sm τ μ) (hpi_flat ν μ))
              (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun μ _ =>
                hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm (hcovL₀_sm ν μ) (hpi_flat τ μ))
          have hf_hom_sm : ContDiffOn ℝ (⊤ : ℕ∞) f_hom U :=
            ContDiffOn.sum fun μ _ => (hL₀_coord μ).mul
              ((ContDiffOn.sum fun lam _ => (hΓ_sm lam μ ν).mul (hA lam τ)).add
               (ContDiffOn.sum fun lam _ => (hΓ_sm lam μ τ).mul (hA ν lam)))
          rw [iterLieScalar4_add hOpen hL₀_sm hf_hom_sm hf_src_flat.1 M hxU,
              hf_src_flat.2 M x hxH, add_zero]
          dsimp only [f_hom]
          rw [iterLieScalar4_sum univ hOpen hL₀_sm
            (fun μ _ => (hL₀_coord μ).mul
              ((ContDiffOn.sum fun lam _ => (hΓ_sm lam μ ν).mul (hA lam τ)).add
               (ContDiffOn.sum fun lam _ => (hΓ_sm lam μ τ).mul (hA ν lam)))) M hxU]
          refine Finset.sum_eq_zero fun μ _ => ?_
          refine iterLieScalar4_mul_zero_of_le hOpen hL₀_sm M (hL₀_coord μ)
            ((ContDiffOn.sum fun lam _ => (hΓ_sm lam μ ν).mul (hA lam τ)).add
             (ContDiffOn.sum fun lam _ => (hΓ_sm lam μ τ).mul (hA ν lam))) hxU ?_
          intro j hj
          rw [iterLieScalar4_add hOpen hL₀_sm
            (ContDiffOn.sum fun lam _ => (hΓ_sm lam μ ν).mul (hA lam τ))
            (ContDiffOn.sum fun lam _ => (hΓ_sm lam μ τ).mul (hA ν lam)) j hxU,
            iterLieScalar4_sum univ hOpen hL₀_sm (fun lam _ => (hΓ_sm lam μ ν).mul (hA lam τ)) j hxU,
            iterLieScalar4_sum univ hOpen hL₀_sm (fun lam _ => (hΓ_sm lam μ τ).mul (hA ν lam)) j hxU]
          have hs1 : ∑ lam : Fin 4,
              iterLieScalar4 j L₀ (fun z => christoffel4 g z lam μ ν * A_aux z lam τ) x = 0 :=
            Finset.sum_eq_zero fun lam _ =>
              iterLieScalar4_mul_zero_of_le hOpen hL₀_sm j (hΓ_sm lam μ ν) (hA lam τ) hxU
                (fun r hr => ih r (hr.trans hj) x hxH lam τ)
          have hs2 : ∑ lam : Fin 4,
              iterLieScalar4 j L₀ (fun z => christoffel4 g z lam μ τ * A_aux z ν lam) x = 0 :=
            Finset.sum_eq_zero fun lam _ =>
              iterLieScalar4_mul_zero_of_le hOpen hL₀_sm j (hΓ_sm lam μ τ) (hA ν lam) hxU
                (fun r hr => ih r (hr.trans hj) x hxH ν lam)
          rw [hs1, hs2, add_zero]
  have hA_flat : ∀ ν τ : Fin 4, HasFlatJetsOn4 U H L₀ (fun z => A_aux z ν τ) :=
    fun ν τ => ⟨hA ν τ, fun m x hxH => hA_strong m m (le_refl m) x hxH ν τ⟩
  -- Compositional propagation to B_IK, ∇B_IK, Ḃ_IK, ∇Ḃ_IK, P_IK, ∇P_IK, W_IK, ∂W_IK
  have hcovSym2_flat : ∀ {S : Sym2Field4},
      (∀ p q : Fin 4, HasFlatJetsOn4 U H L₀ (fun z => S z p q)) →
      ∀ α p q : Fin 4, HasFlatJetsOn4 U H L₀ (fun z => covDerivSym2_4 g S z α p q) := by
    intro S hS α p q
    exact hasFlatJetsOn4_sub hOpen hH_U hL₀_sm
      (hasFlatJetsOn4_sub hOpen hH_U hL₀_sm
        (hasFlatJetsOn4_pderiv4 hOpen hH_ra hL₀_sm hra_sm hL₀_cal (hS p q) α)
        (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun lam _ =>
          hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm (hΓ_sm lam α p) (hS lam q)))
      (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun lam _ =>
        hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm (hΓ_sm lam α q) (hS p lam))
  have hcov11_flat : ∀ {M : Vec4 → Fin 4 → Fin 4 → ℝ},
      (∀ s c : Fin 4, HasFlatJetsOn4 U H L₀ (fun z => M z s c)) →
      ∀ α s c : Fin 4, HasFlatJetsOn4 U H L₀ (fun z => covDeriv11_4 g M z α s c) := by
    intro M hM α s c
    exact hasFlatJetsOn4_sub hOpen hH_U hL₀_sm
      (hasFlatJetsOn4_add hOpen hH_U hL₀_sm
        (hasFlatJetsOn4_pderiv4 hOpen hH_ra hL₀_sm hra_sm hL₀_cal (hM s c) α)
        (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun lam _ =>
          hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm (hΓ_sm s α lam) (hM lam c)))
      (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun lam _ =>
        hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm (hΓ_sm lam α c) (hM s lam))
  have hB_flat : ∀ σ b : Fin 4, HasFlatJetsOn4 U H L₀ (fun z => ikDeformB4 g Z A_aux z σ b) := by
    intro σ b
    exact hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm contDiffOn_const
      (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun τ _ =>
        hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm (hginv_sm σ τ)
          (hasFlatJetsOn4_add hOpen hH_U hL₀_sm (hpi_flat b τ) (hA_flat b τ)))
  have hcovB_flat : ∀ α σ b : Fin 4,
      HasFlatJetsOn4 U H L₀ (fun z => covDeriv11_4 g (ikDeformB4 g Z A_aux) z α σ b) :=
    hcov11_flat hB_flat
  have hBdot_flat : ∀ σ b : Fin 4,
      HasFlatJetsOn4 U H L₀ (fun z => ikDeformBdot4 g Z L₀ A_aux z σ b) := fun σ b =>
    hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun μ _ =>
      hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm (hL₀_coord μ) (hcovB_flat μ σ b)
  have hcovBdot_flat : ∀ α σ b : Fin 4,
      HasFlatJetsOn4 U H L₀ (fun z => covDeriv11_4 g (ikDeformBdot4 g Z L₀ A_aux) z α σ b) :=
    hcov11_flat hBdot_flat
  have hP_flat : ∀ σ b α : Fin 4,
      HasFlatJetsOn4 U H L₀ (fun z => ikCurlP4 g Z A_aux z σ b α) := by
    intro σ b α
    exact hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun τ _ =>
      hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm (hginv_sm σ τ)
        (hasFlatJetsOn4_sub hOpen hH_U hL₀_sm
          (hasFlatJetsOn4_sub hOpen hH_U hL₀_sm
            (hcovSym2_flat hpi_flat b τ α)
            (hcovSym2_flat hpi_flat τ b α))
          (hcovSym2_flat hA_flat α b τ))
  have hcovP_flat : ∀ β σ b α : Fin 4,
      HasFlatJetsOn4 U H L₀ (fun z => covDeriv12_4 g (ikCurlP4 g Z A_aux) z β σ b α) := by
    intro β σ b α
    exact hasFlatJetsOn4_sub hOpen hH_U hL₀_sm
      (hasFlatJetsOn4_sub hOpen hH_U hL₀_sm
        (hasFlatJetsOn4_add hOpen hH_U hL₀_sm
          (hasFlatJetsOn4_pderiv4 hOpen hH_ra hL₀_sm hra_sm hL₀_cal (hP_flat σ b α) β)
          (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun lam _ =>
            hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm (hΓ_sm σ β lam) (hP_flat lam b α)))
        (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun lam _ =>
          hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm (hΓ_sm lam β b) (hP_flat σ lam α)))
      (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun lam _ =>
        hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm (hΓ_sm lam β α) (hP_flat σ b lam))
  have hCR_jets := all_transverse_jets_christoffel_and_riemann_of_metric_jets
    hOpen hH_ra hg hZ hL₀_sm hra_sm hSymm hdet hL₀_cal hjets
  have hlieR_flat : ∀ σ ρ μ ν : Fin 4,
      HasFlatJetsOn4 U H L₀ (fun z => lieDerivRiemann4 Z g z σ ρ μ ν) := by
    intro σ ρ μ ν
    refine ⟨?_, fun m x hxH => hCR_jets.2.2.2.1 m x hxH σ ρ μ ν⟩
    unfold lieDerivRiemann4
    exact ((((ContDiffOn.sum fun c _ => (hZ_coord c).mul
      (contDiffOn_pderiv4_m15 hOpen (hR_sm σ ρ μ ν) c)).sub
      (ContDiffOn.sum fun c _ => (hR_sm c ρ μ ν).mul
        (contDiffOn_pderiv4_m15 hOpen (hZ_coord σ) c))).add
      (ContDiffOn.sum fun c _ => (hR_sm σ c μ ν).mul
        (contDiffOn_pderiv4_m15 hOpen (hZ_coord c) ρ))).add
      (ContDiffOn.sum fun c _ => (hR_sm σ ρ c ν).mul
        (contDiffOn_pderiv4_m15 hOpen (hZ_coord c) μ))).add
      (ContDiffOn.sum fun c _ => (hR_sm σ ρ μ c).mul
        (contDiffOn_pderiv4_m15 hOpen (hZ_coord c) ν))
  have hW_flat : ∀ σ ρ μ ν : Fin 4,
      HasFlatJetsOn4 U H L₀ (fun z => ikModifiedCurvature4 g Z A_aux z σ ρ μ ν) := by
    intro σ ρ μ ν
    exact hasFlatJetsOn4_add hOpen hH_U hL₀_sm (hlieR_flat σ ρ μ ν)
      (hasFlatJetsOn4_sub hOpen hH_U hL₀_sm
        (hasFlatJetsOn4_sub hOpen hH_U hL₀_sm
          (hasFlatJetsOn4_sub hOpen hH_U hL₀_sm
            (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun lam _ =>
              hasFlatJetsOn4_mul_right hOpen hH_U hL₀_sm (hB_flat σ lam) (hR_sm lam ρ μ ν))
            (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun lam _ =>
              hasFlatJetsOn4_mul_right hOpen hH_U hL₀_sm (hB_flat lam ρ) (hR_sm σ lam μ ν)))
          (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun lam _ =>
            hasFlatJetsOn4_mul_right hOpen hH_U hL₀_sm (hB_flat lam μ) (hR_sm σ ρ lam ν)))
        (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun lam _ =>
          hasFlatJetsOn4_mul_right hOpen hH_U hL₀_sm (hB_flat lam ν) (hR_sm σ ρ μ lam)))
  have hpW_flat : ∀ α σ ρ μ ν : Fin 4,
      HasFlatJetsOn4 U H L₀ (pderiv4 α (fun z => ikModifiedCurvature4 g Z A_aux z σ ρ μ ν)) :=
    fun α σ ρ μ ν => hasFlatJetsOn4_pderiv4 hOpen hH_ra hL₀_sm hra_sm hL₀_cal (hW_flat σ ρ μ ν) α
  exact ⟨fun m x hxH ν τ => (hA_flat ν τ).2 m x hxH,
         fun m x hxH σ b => (hB_flat σ b).2 m x hxH,
         fun m x hxH α σ b => (hcovB_flat α σ b).2 m x hxH,
         fun m x hxH σ b => (hBdot_flat σ b).2 m x hxH,
         fun m x hxH α σ b => (hcovBdot_flat α σ b).2 m x hxH,
         fun m x hxH σ b α => (hP_flat σ b α).2 m x hxH,
         fun m x hxH β σ b α => (hcovP_flat β σ b α).2 m x hxH,
         fun m x hxH σ ρ μ ν => (hW_flat σ ρ μ ν).2 m x hxH,
         fun m x hxH α σ ρ μ ν => (hpW_flat α σ ρ μ ν).2 m x hxH⟩

/-! ### 13. Auxiliary Two-Form Gauge Propagation and First-Derivative Ionescu–Klainerman Geodesic Transport Closure (`0 sorry`) -/

private lemma pderiv4_add_m16 {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) (α : Fin 4) :
    pderiv4 α (fun z => f₁ z + f₂ z) x = pderiv4 α f₁ x + pderiv4 α f₂ x := by
  have ha : HasFDerivAt (fun z => f₁ z + f₂ z) (fderiv ℝ f₁ x + fderiv ℝ f₂ x) x :=
    hf₁.hasFDerivAt.add hf₂.hasFDerivAt
  unfold pderiv4; rw [ha.fderiv]; simp

private lemma pderiv4_sub_m16 {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) (α : Fin 4) :
    pderiv4 α (fun z => f₁ z - f₂ z) x = pderiv4 α f₁ x - pderiv4 α f₂ x := by
  have ha : HasFDerivAt (fun z => f₁ z - f₂ z) (fderiv ℝ f₁ x - fderiv ℝ f₂ x) x :=
    hf₁.hasFDerivAt.sub hf₂.hasFDerivAt
  unfold pderiv4; rw [ha.fderiv]; simp

private lemma pderiv4_mul_m16 {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) (α : Fin 4) :
    pderiv4 α (fun z => f₁ z * f₂ z) x = pderiv4 α f₁ x * f₂ x + f₁ x * pderiv4 α f₂ x := by
  have ha : HasFDerivAt (fun z => f₁ z * f₂ z)
      (f₁ x • fderiv ℝ f₂ x + f₂ x • fderiv ℝ f₁ x) x :=
    hf₁.hasFDerivAt.mul hf₂.hasFDerivAt
  unfold pderiv4; rw [ha.fderiv]; simp [add_comm, mul_comm]

private lemma pderiv4_const_mul_m16 (c : ℝ) {f : Vec4 → ℝ} {x : Vec4}
    (hf : DifferentiableAt ℝ f x) (α : Fin 4) :
    pderiv4 α (fun z => c * f z) x = c * pderiv4 α f x := by
  unfold pderiv4
  rw [(hf.hasFDerivAt.const_mul c).fderiv]
  simp

private lemma pderiv4_sum_m16 {ι : Type*} (s : Finset ι) {f : ι → Vec4 → ℝ} {x : Vec4}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (α : Fin 4) :
    pderiv4 α (fun z => ∑ i ∈ s, f i z) x = ∑ i ∈ s, pderiv4 α (f i) x := by
  have hhas : HasFDerivAt (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, fderiv ℝ (f i) x) x :=
    HasFDerivAt.fun_sum fun i hi => (hf i hi).hasFDerivAt
  unfold pderiv4
  rw [hhas.fderiv]
  simp [_root_.sum_apply]

private lemma pderiv4_congr_nhds_m16 {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (h : f₁ =ᶠ[nhds x] f₂) (α : Fin 4) :
    pderiv4 α f₁ x = pderiv4 α f₂ x := by
  unfold pderiv4; rw [h.fderiv_eq]

private lemma contDiffOn_pderiv4_m16 {U : Set Vec4} (hOpen : IsOpen U) {f : Vec4 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (μ : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ f) U := by
  have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hOpen (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).contDiff.comp_contDiffOn hdf

/-- **Two-Sided Homogeneous Linear ODE Grönwall Vanishing Lemma on `[-s_max, s_max]` (`0 sorry`)**:
If a finite family of differentiable curves `V : ι → ℝ → ℝ` on `[-s_max, s_max]` (`s_max ≥ 0`)
vanishes at `0` (`∀ i ∈ J, V i 0 = 0`) and its energy `E(r) = ∑_{i ∈ J} (V i r)²` satisfies
`|E'(r)| ≤ K(r) E(r)` with a continuous rate `K : ℝ → ℝ` on `[-s_max, s_max]`, then `V i s = 0`
for all `i ∈ J` and all `s ∈ [-s_max, s_max]`. -/
private lemma gronwall_zero_on_symm_Icc {ι : Type*} [DecidableEq ι] (J : Finset ι)
    {V V' : ι → ℝ → ℝ} {rateFn : ℝ → ℝ} {s_max : ℝ} (hs_max : 0 ≤ s_max)
    (hV_deriv : ∀ i ∈ J, ∀ r ∈ Icc (-s_max) s_max, HasDerivAt (V i) (V' i r) r)
    (hV0 : ∀ i ∈ J, V i 0 = 0)
    (hrate_cont : ContinuousOn rateFn (Icc (-s_max) s_max))
    (hrate_bound : ∀ r ∈ Icc (-s_max) s_max,
      |∑ i ∈ J, 2 * V i r * V' i r| ≤ rateFn r * (∑ i ∈ J, (V i r) ^ 2)) :
    ∀ s ∈ Icc (-s_max) s_max, ∀ i ∈ J, V i s = 0 := by
  have h0_mem : (0 : ℝ) ∈ Icc (-s_max) s_max := ⟨by linarith, hs_max⟩
  let E : ℝ → ℝ := fun r => ∑ i ∈ J, (V i r) ^ 2
  have hE0 : E 0 = 0 := by
    dsimp [E]; refine Finset.sum_eq_zero fun i hi => by rw [hV0 i hi, sq, mul_zero]
  have hE_nn : ∀ r : ℝ, 0 ≤ E r := fun r => Finset.sum_nonneg fun i _ => sq_nonneg (V i r)
  have hE_deriv : ∀ r ∈ Icc (-s_max) s_max,
      HasDerivAt E (∑ i ∈ J, 2 * V i r * V' i r) r := by
    intro r hr
    refine HasDerivAt.fun_sum fun i hi => ?_
    have hm := (hV_deriv i hi r hr).pow 2
    convert hm using 1; ring
  obtain ⟨r_max, _, hK_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, h0_mem⟩ (continuousOn_const.add (hrate_cont.abs))
  let K : ℝ := 1 + |rateFn r_max|
  have hE'_le : ∀ r ∈ Icc (-s_max) s_max,
      |∑ i ∈ J, 2 * V i r * V' i r| ≤ K * E r := by
    intro r hr
    have h1 : rateFn r ≤ |rateFn r| := le_abs_self _
    have h2 : 1 + |rateFn r| ≤ K := hK_max hr
    have h3 : rateFn r ≤ K := by linarith
    exact (hrate_bound r hr).trans (mul_le_mul_of_nonneg_right h3 (hE_nn r))
  intro s hs i hi
  have hEs_zero : E s = 0 := by
    by_cases hs0 : 0 ≤ s
    · have hsub : Icc 0 s ⊆ Icc (-s_max) s_max := fun r hr => ⟨by linarith [hr.1], le_trans hr.2 hs.2⟩
      let G : ℝ → ℝ := fun r => Real.exp (-K * r) * E r
      have hG_deriv : ∀ r ∈ Icc 0 s,
          HasDerivAt G (Real.exp (-K * r) * ((∑ j ∈ J, 2 * V j r * V' j r) - K * E r)) r := by
        intro r hr
        have hexp : HasDerivAt (fun t => Real.exp (-K * t)) (Real.exp (-K * r) * (-K)) r := by
          simpa using ((hasDerivAt_id r).const_mul (-K)).exp
        convert hexp.fun_mul (hE_deriv r (hsub hr)) using 1; ring
      have hG_anti : AntitoneOn G (Icc 0 s) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
        · exact fun r hr => (hG_deriv r hr).continuousAt.continuousWithinAt
        · exact fun r hr => (hG_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt
        · intro r hr
          have hr_cc : r ∈ Icc 0 s := interior_subset hr
          rw [(hG_deriv r hr_cc).deriv]
          have hb := (abs_le.mp (hE'_le r (hsub hr_cc))).2
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
      have hGs_le : G s ≤ G 0 := hG_anti ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ hs0
      dsimp [G] at hGs_le
      rw [hE0, mul_zero] at hGs_le
      have hGs_eq : Real.exp (-K * s) * E s = 0 :=
        le_antisymm hGs_le (mul_nonneg (Real.exp_pos _).le (hE_nn s))
      exact (mul_eq_zero.mp hGs_eq).resolve_left (Real.exp_pos _).ne'
    · have hs_neg : s < 0 := lt_of_not_ge hs0
      have hsub : Icc s 0 ⊆ Icc (-s_max) s_max := fun r hr => ⟨le_trans hs.1 hr.1, by linarith [hr.2]⟩
      let H_fn : ℝ → ℝ := fun r => Real.exp (K * r) * E r
      have hH_deriv : ∀ r ∈ Icc s 0,
          HasDerivAt H_fn (Real.exp (K * r) * ((∑ j ∈ J, 2 * V j r * V' j r) + K * E r)) r := by
        intro r hr
        have hexp : HasDerivAt (fun t => Real.exp (K * t)) (Real.exp (K * r) * K) r := by
          simpa using ((hasDerivAt_id r).const_mul K).exp
        convert hexp.fun_mul (hE_deriv r (hsub hr)) using 1; ring
      have hH_mono : MonotoneOn H_fn (Icc s 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc s 0)
        · exact fun r hr => (hH_deriv r hr).continuousAt.continuousWithinAt
        · exact fun r hr => (hH_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt
        · intro r hr
          have hr_cc : r ∈ Icc s 0 := interior_subset hr
          rw [(hH_deriv r hr_cc).deriv]
          have hb := (abs_le.mp (hE'_le r (hsub hr_cc))).1
          exact mul_nonneg (Real.exp_pos _).le (by linarith)
      have hHs_le : H_fn s ≤ H_fn 0 := hH_mono ⟨le_rfl, hs_neg.le⟩ ⟨hs_neg.le, le_rfl⟩ hs_neg.le
      dsimp [H_fn] at hHs_le
      rw [hE0, mul_zero] at hHs_le
      have hHs_eq : Real.exp (K * s) * E s = 0 :=
        le_antisymm hHs_le (mul_nonneg (Real.exp_pos _).le (hE_nn s))
      exact (mul_eq_zero.mp hHs_eq).resolve_left (Real.exp_pos _).ne'
  have hsq_le : (V i s) ^ 2 ≤ E s :=
    Finset.single_le_sum (fun j _ => sq_nonneg (V j s)) hi
  rw [hEs_zero] at hsq_le
  exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))

/-- **Exact Antisymmetry and `L₀`-Transversality of the Ionescu–Klainerman Auxiliary 2-Form `A_aux`
Along Null Geodesics (`0 sorry`)** (`arXiv:1108.3575`, §2.1, Lemma 2.6, eq. (2.10b)):
Along any integral curve `γ : [-s_max, s_max] → U` of `L₀` (`γ'(s) = L₀(γ(s))`, `γ(0) ∈ H`) where
`∇_{L₀} L₀ = 0`, `L₀^μ (ℒ_Z g)_{μν} = 0`, `A_aux|_H = 0`, and `A_aux` solves
`(∇_{L₀} A_aux)_{ντ} = (∇_τ L₀)^μ π_{νμ} - (∇_ν L₀)^μ π_{τμ}`, we have for every `s ∈ [-s_max, s_max]`:
1. `A_aux (γ s) ν τ + A_aux (γ s) τ ν = 0` (antisymmetry),
2. `∑_τ L₀ (γ s) τ * A_aux (γ s) ν τ = 0` (radial transversality of `A_aux`), and
3. `∑_b L₀ (γ s) b * ikDeformB4 g Z A_aux (γ s) σ b = 0` (radial transversality of `B_IK`). -/
theorem ikAuxTwoForm_antisymm_and_transverse_along_geodesic
    {U H : Set Vec4} (hOpen : IsOpen U)
    {g : Sym2Field4} {Z L₀ : VecField4} {A_aux : Sym2Field4}
    {s_max : ℝ} (hs_max : 0 ≤ s_max)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hL₀_geod : ∀ z ∈ U, covDerivVec4 g L₀ L₀ z = 0)
    (hL₀_gauge : ∀ z ∈ U, ∀ β : Fin 4, ∑ μ : Fin 4, L₀ z μ * lieDerivMetric4 Z g z μ β = 0)
    (hA_H : ∀ x ∈ H, ∀ ν τ : Fin 4, A_aux x ν τ = 0)
    (hA_ode : ∀ z ∈ U, ∀ ν τ : Fin 4,
      ∑ μ : Fin 4, L₀ z μ * covDerivSym2_4 g A_aux z μ ν τ =
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z τ μ * lieDerivMetric4 Z g z ν μ) -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z ν μ * lieDerivMetric4 Z g z τ μ))
    {γ : ℝ → Vec4}
    (hγ0_H : γ 0 ∈ H)
    (hγ_U : ∀ s ∈ Icc (-s_max) s_max, γ s ∈ U)
    (hγ_deriv : ∀ s ∈ Icc (-s_max) s_max, HasDerivAt γ (L₀ (γ s)) s) :
    (∀ s ∈ Icc (-s_max) s_max, ∀ ν τ : Fin 4, A_aux (γ s) ν τ + A_aux (γ s) τ ν = 0) ∧
    (∀ s ∈ Icc (-s_max) s_max, ∀ ν : Fin 4, ∑ τ : Fin 4, L₀ (γ s) τ * A_aux (γ s) ν τ = 0) ∧
    (∀ s ∈ Icc (-s_max) s_max, ∀ σ : Fin 4,
      ∑ b : Fin 4, L₀ (γ s) b * ikDeformB4 g Z A_aux (γ s) σ b = 0) := by
  have hL₀_coord : ∀ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => L₀ z a) U := fun a =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) a)).clm_apply hL₀
  have hΓ_sm : ∀ s a c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a c) U :=
    fun s a c => contDiffOn_christoffel4 hOpen hg hdet s a c
  have hγ_cont : ContinuousOn γ (Icc (-s_max) s_max) :=
    fun s hs => (hγ_deriv s hs).continuousAt.continuousWithinAt
  -- Part 1: Antisymmetry S(ν, τ)(s) = A_aux(γ s) ν τ + A_aux(γ s) τ ν = 0
  let S_fn : (Fin 4 × Fin 4) → Vec4 → ℝ := fun p z => A_aux z p.1 p.2 + A_aux z p.2 p.1
  let V_S : (Fin 4 × Fin 4) → ℝ → ℝ := fun p s => S_fn p (γ s)
  let V_S' : (Fin 4 × Fin 4) → ℝ → ℝ := fun p s =>
    ∑ μ : Fin 4, L₀ (γ s) μ *
      ((∑ lam : Fin 4, christoffel4 g (γ s) lam μ p.1 * V_S (lam, p.2) s) +
       (∑ lam : Fin 4, christoffel4 g (γ s) lam μ p.2 * V_S (p.1, lam) s))
  have hVS_deriv : ∀ p ∈ (univ : Finset (Fin 4 × Fin 4)), ∀ r ∈ Icc (-s_max) s_max,
      HasDerivAt (V_S p) (V_S' p r) r := by
    intro p _ r hr
    have hz := hγ_U r hr
    have hSd : DifferentiableAt ℝ (S_fn p) (γ r) :=
      (((hA p.1 p.2).add (hA p.2 p.1)).contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
    have hc := hasDerivAt_comp_vec4_scalar hSd (hγ_deriv r hr)
    have hod1 := hA_ode (γ r) hz p.1 p.2
    have hod2 := hA_ode (γ r) hz p.2 p.1
    have hsum_ode :
        (∑ μ : Fin 4, L₀ (γ r) μ * covDerivSym2_4 g A_aux (γ r) μ p.1 p.2) +
        (∑ μ : Fin 4, L₀ (γ r) μ * covDerivSym2_4 g A_aux (γ r) μ p.2 p.1) = 0 := by
      linarith [hod1, hod2]
    unfold covDerivSym2_4 at hsum_ode
    have hp_add : ∀ μ : Fin 4,
        pderiv4 μ (S_fn p) (γ r) =
          pderiv4 μ (fun z => A_aux z p.1 p.2) (γ r) +
          pderiv4 μ (fun z => A_aux z p.2 p.1) (γ r) := fun μ =>
      pderiv4_add_m16
        (((hA p.1 p.2).contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp))
        (((hA p.2 p.1).contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)) μ
    have hval : (∑ μ : Fin 4, L₀ (γ r) μ * pderiv4 μ (S_fn p) (γ r)) = V_S' p r := by
      simp_rw [hp_add]
      dsimp only [V_S', V_S, S_fn]
      have halg :
          ((∑ μ : Fin 4, L₀ (γ r) μ *
            (pderiv4 μ (fun z => A_aux z p.1 p.2) (γ r) -
             (∑ lam : Fin 4, christoffel4 g (γ r) lam μ p.1 * A_aux (γ r) lam p.2) -
             (∑ lam : Fin 4, christoffel4 g (γ r) lam μ p.2 * A_aux (γ r) p.1 lam))) +
           (∑ μ : Fin 4, L₀ (γ r) μ *
            (pderiv4 μ (fun z => A_aux z p.2 p.1) (γ r) -
             (∑ lam : Fin 4, christoffel4 g (γ r) lam μ p.2 * A_aux (γ r) lam p.1) -
             (∑ lam : Fin 4, christoffel4 g (γ r) lam μ p.1 * A_aux (γ r) p.2 lam)))) +
          (∑ μ : Fin 4, L₀ (γ r) μ *
            ((∑ lam : Fin 4, christoffel4 g (γ r) lam μ p.1 * (A_aux (γ r) lam p.2 + A_aux (γ r) p.2 lam)) +
             (∑ lam : Fin 4, christoffel4 g (γ r) lam μ p.2 * (A_aux (γ r) p.1 lam + A_aux (γ r) lam p.1)))) =
          ∑ μ : Fin 4, L₀ (γ r) μ *
            (pderiv4 μ (fun z => A_aux z p.1 p.2) (γ r) + pderiv4 μ (fun z => A_aux z p.2 p.1) (γ r)) := by
        generalize christoffel4 g (γ r) = Γr
        simp only [Fin.sum_univ_four]; ring
      linarith [hsum_ode, halg]
    rwa [hval] at hc
  have hVS0 : ∀ p ∈ (univ : Finset (Fin 4 × Fin 4)), V_S p 0 = 0 := by
    intro p _; dsimp [V_S, S_fn]; rw [hA_H (γ 0) hγ0_H p.1 p.2, hA_H (γ 0) hγ0_H p.2 p.1, add_zero]
  let rate_S : ℝ → ℝ := fun r =>
    16 * ∑ μ : Fin 4, |L₀ (γ r) μ| *
      (∑ a : Fin 4, ∑ c : Fin 4, |christoffel4 g (γ r) c μ a|)
  have hrateS_cont : ContinuousOn rate_S (Icc (-s_max) s_max) := by
    refine continuousOn_const.mul (continuousOn_finsetSum univ fun μ _ => ?_)
    refine ((hL₀_coord μ).continuousOn.comp hγ_cont hγ_U).abs.mul ?_
    exact continuousOn_finsetSum univ fun a _ =>
      continuousOn_finsetSum univ fun c _ =>
        ((hΓ_sm c μ a).continuousOn.comp hγ_cont hγ_U).abs
  have hrateS_bdd : ∀ r ∈ Icc (-s_max) s_max,
      |∑ p ∈ (univ : Finset (Fin 4 × Fin 4)), 2 * V_S p r * V_S' p r| ≤
        rate_S r * (∑ p ∈ (univ : Finset (Fin 4 × Fin 4)), (V_S p r) ^ 2) := by
    intro r _
    let E_r : ℝ := ∑ p ∈ (univ : Finset (Fin 4 × Fin 4)), (V_S p r) ^ 2
    have hpair_le : ∀ q₁ q₂ : Fin 4 × Fin 4, |V_S q₁ r| * |V_S q₂ r| ≤ E_r := by
      intro q₁ q₂
      have h1 : (V_S q₁ r) ^ 2 ≤ E_r :=
        Finset.single_le_sum (fun q _ => sq_nonneg (V_S q r)) (mem_univ q₁)
      have h2 : (V_S q₂ r) ^ 2 ≤ E_r :=
        Finset.single_le_sum (fun q _ => sq_nonneg (V_S q r)) (mem_univ q₂)
      nlinarith [sq_nonneg (|V_S q₁ r| - |V_S q₂ r|), sq_abs (V_S q₁ r), sq_abs (V_S q₂ r)]
    calc |∑ p ∈ (univ : Finset (Fin 4 × Fin 4)), 2 * V_S p r * V_S' p r|
        ≤ ∑ p ∈ (univ : Finset (Fin 4 × Fin 4)), |2 * V_S p r * V_S' p r| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ (univ : Finset (Fin 4 × Fin 4)),
            2 * |V_S p r| *
              (∑ μ : Fin 4, |L₀ (γ r) μ| *
                ((∑ lam : Fin 4, |christoffel4 g (γ r) lam μ p.1| * |V_S (lam, p.2) r|) +
                 (∑ lam : Fin 4, |christoffel4 g (γ r) lam μ p.2| * |V_S (p.1, lam) r|))) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            dsimp only [V_S']
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun lam _ => abs_mul _ _)
            · exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun lam _ => abs_mul _ _)
      _ = ∑ p : Fin 4 × Fin 4, ∑ μ : Fin 4, |L₀ (γ r) μ| *
            ((∑ lam : Fin 4, 2 * |christoffel4 g (γ r) lam μ p.1| * (|V_S p r| * |V_S (lam, p.2) r|)) +
             (∑ lam : Fin 4, 2 * |christoffel4 g (γ r) lam μ p.2| * (|V_S p r| * |V_S (p.1, lam) r|))) := by
            simp only [Finset.mul_sum]; congr 1; ext p; simp only [Fin.sum_univ_four]; ring
      _ ≤ ∑ p : Fin 4 × Fin 4, ∑ μ : Fin 4, |L₀ (γ r) μ| *
            ((∑ lam : Fin 4, 2 * |christoffel4 g (γ r) lam μ p.1| * E_r) +
             (∑ lam : Fin 4, 2 * |christoffel4 g (γ r) lam μ p.2| * E_r)) := by
            refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun μ _ =>
              mul_le_mul_of_nonneg_left (add_le_add
                (Finset.sum_le_sum fun lam _ =>
                  mul_le_mul_of_nonneg_left (hpair_le p (lam, p.2)) (by positivity))
                (Finset.sum_le_sum fun lam _ =>
                  mul_le_mul_of_nonneg_left (hpair_le p (p.1, lam)) (by positivity))) (abs_nonneg _)
      _ = rate_S r * E_r := by
            dsimp [rate_S]; rw [Fintype.sum_prod_type]
            simp only [Fin.sum_univ_four]; ring
  have hS_zero := gronwall_zero_on_symm_Icc (univ : Finset (Fin 4 × Fin 4)) hs_max
    hVS_deriv hVS0 hrateS_cont hrateS_bdd
  have hskew : ∀ s ∈ Icc (-s_max) s_max, ∀ ν τ : Fin 4, A_aux (γ s) ν τ + A_aux (γ s) τ ν = 0 :=
    fun s hs ν τ => hS_zero s hs (ν, τ) (mem_univ _)
  -- Part 2: W_A(ν)(s) = ∑_τ L₀(γ s) τ * A_aux(γ s) ν τ = 0
  let W_fn : Fin 4 → Vec4 → ℝ := fun ν z => ∑ τ : Fin 4, L₀ z τ * A_aux z ν τ
  let V_W : Fin 4 → ℝ → ℝ := fun ν s => W_fn ν (γ s)
  let V_W' : Fin 4 → ℝ → ℝ := fun ν s =>
    ∑ μ : Fin 4, ∑ lam : Fin 4, L₀ (γ s) μ * christoffel4 g (γ s) lam μ ν * V_W lam s
  have hVW_deriv : ∀ ν ∈ (univ : Finset (Fin 4)), ∀ r ∈ Icc (-s_max) s_max,
      HasDerivAt (V_W ν) (V_W' ν r) r := by
    intro ν _ r hr
    have hz := hγ_U r hr
    have hWd : DifferentiableAt ℝ (W_fn ν) (γ r) :=
      ((ContDiffOn.sum fun τ _ => (hL₀_coord τ).mul (hA ν τ)).contDiffAt
        (hOpen.mem_nhds hz)).differentiableAt (by simp)
    have hc := hasDerivAt_comp_vec4_scalar hWd (hγ_deriv r hr)
    have hL₀d : ∀ τ : Fin 4, DifferentiableAt ℝ (fun z => L₀ z τ) (γ r) := fun τ =>
      ((hL₀_coord τ).contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
    have hAd : ∀ τ : Fin 4, DifferentiableAt ℝ (fun z => A_aux z ν τ) (γ r) := fun τ =>
      ((hA ν τ).contDiffAt (hOpen.mem_nhds hz)).differentiableAt (by simp)
    have hp_W : ∀ μ : Fin 4,
        pderiv4 μ (W_fn ν) (γ r) =
          ∑ τ : Fin 4, (pderiv4 μ (fun z => L₀ z τ) (γ r) * A_aux (γ r) ν τ +
            L₀ (γ r) τ * pderiv4 μ (fun z => A_aux z ν τ) (γ r)) := by
      intro μ
      dsimp only [W_fn]
      rw [pderiv4_sum_m16 univ (f := fun τ z => L₀ z τ * A_aux z ν τ)
        (fun τ _ => (hL₀d τ).fun_mul (hAd τ)) μ]
      refine Finset.sum_congr rfl fun τ _ => pderiv4_mul_m16 (hL₀d τ) (hAd τ) μ
    have hgeod_r : ∀ ρ : Fin 4, ∑ μ : Fin 4, L₀ (γ r) μ * covDerivVec10_4 g L₀ (γ r) μ ρ = 0 :=
      covDerivVec4_zero_iff_covDerivVec10_4 (hL₀_geod (γ r) hz)
    have hsrc_zero :
        ∑ τ : Fin 4, L₀ (γ r) τ *
          (∑ μ : Fin 4, L₀ (γ r) μ * covDerivSym2_4 g A_aux (γ r) μ ν τ) = 0 := by
      simp_rw [hA_ode (γ r) hz ν _]
      have hex :
          ∑ τ : Fin 4, L₀ (γ r) τ *
            ((∑ μ : Fin 4, covDerivVec10_4 g L₀ (γ r) τ μ * lieDerivMetric4 Z g (γ r) ν μ) -
             (∑ μ : Fin 4, covDerivVec10_4 g L₀ (γ r) ν μ * lieDerivMetric4 Z g (γ r) τ μ)) =
          (∑ μ : Fin 4, (∑ τ : Fin 4, L₀ (γ r) τ * covDerivVec10_4 g L₀ (γ r) τ μ) *
            lieDerivMetric4 Z g (γ r) ν μ) -
          (∑ μ : Fin 4, covDerivVec10_4 g L₀ (γ r) ν μ *
            (∑ τ : Fin 4, L₀ (γ r) τ * lieDerivMetric4 Z g (γ r) τ μ)) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hex]
      simp_rw [hgeod_r, hL₀_gauge (γ r) hz, zero_mul, mul_zero]
      simp
    have hval : (∑ μ : Fin 4, L₀ (γ r) μ * pderiv4 μ (W_fn ν) (γ r)) = V_W' ν r := by
      simp_rw [hp_W]
      dsimp only [V_W', V_W, W_fn]
      unfold covDerivSym2_4 at hsrc_zero
      have hgeod_A : ∑ τ : Fin 4, (∑ μ : Fin 4, L₀ (γ r) μ * covDerivVec10_4 g L₀ (γ r) μ τ) *
          A_aux (γ r) ν τ = 0 := by
        simp_rw [hgeod_r, zero_mul]; simp
      unfold covDerivVec10_4 at hgeod_A
      have halg :
          (∑ μ : Fin 4, L₀ (γ r) μ *
            (∑ τ : Fin 4, (pderiv4 μ (fun z => L₀ z τ) (γ r) * A_aux (γ r) ν τ +
              L₀ (γ r) τ * pderiv4 μ (fun z => A_aux z ν τ) (γ r)))) -
          (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ (γ r) μ * christoffel4 g (γ r) lam μ ν *
            (∑ τ : Fin 4, L₀ (γ r) τ * A_aux (γ r) lam τ)) =
          (∑ τ : Fin 4, (∑ μ : Fin 4, L₀ (γ r) μ *
            (pderiv4 μ (fun z => L₀ z τ) (γ r) +
             ∑ lam : Fin 4, christoffel4 g (γ r) τ μ lam * L₀ (γ r) lam)) * A_aux (γ r) ν τ) +
          (∑ τ : Fin 4, L₀ (γ r) τ *
            (∑ μ : Fin 4, L₀ (γ r) μ *
              (pderiv4 μ (fun z => A_aux z ν τ) (γ r) -
               (∑ lam : Fin 4, christoffel4 g (γ r) lam μ ν * A_aux (γ r) lam τ) -
               (∑ lam : Fin 4, christoffel4 g (γ r) lam μ τ * A_aux (γ r) ν lam)))) := by
        generalize christoffel4 g (γ r) = Γr
        simp only [Fin.sum_univ_four]; ring
      linarith [halg, hgeod_A, hsrc_zero]
    rwa [hval] at hc
  have hVW0 : ∀ ν ∈ (univ : Finset (Fin 4)), V_W ν 0 = 0 := by
    intro ν _; dsimp [V_W, W_fn]; simp_rw [hA_H (γ 0) hγ0_H ν _, mul_zero]; simp
  let rate_W : ℝ → ℝ := fun r =>
    2 * ∑ μ : Fin 4, |L₀ (γ r) μ| *
      (∑ ν : Fin 4, ∑ lam : Fin 4, |christoffel4 g (γ r) lam μ ν|)
  have hrateW_cont : ContinuousOn rate_W (Icc (-s_max) s_max) := by
    refine continuousOn_const.mul (continuousOn_finsetSum univ fun μ _ => ?_)
    refine ((hL₀_coord μ).continuousOn.comp hγ_cont hγ_U).abs.mul ?_
    exact continuousOn_finsetSum univ fun ν _ =>
      continuousOn_finsetSum univ fun lam _ =>
        ((hΓ_sm lam μ ν).continuousOn.comp hγ_cont hγ_U).abs
  have hrateW_bdd : ∀ r ∈ Icc (-s_max) s_max,
      |∑ ν ∈ (univ : Finset (Fin 4)), 2 * V_W ν r * V_W' ν r| ≤
        rate_W r * (∑ ν ∈ (univ : Finset (Fin 4)), (V_W ν r) ^ 2) := by
    intro r _
    let E_r : ℝ := ∑ ν ∈ (univ : Finset (Fin 4)), (V_W ν r) ^ 2
    have hpair_le : ∀ α β : Fin 4, |V_W α r| * |V_W β r| ≤ E_r := by
      intro α β
      have h1 : (V_W α r) ^ 2 ≤ E_r :=
        Finset.single_le_sum (fun i _ => sq_nonneg (V_W i r)) (mem_univ α)
      have h2 : (V_W β r) ^ 2 ≤ E_r :=
        Finset.single_le_sum (fun i _ => sq_nonneg (V_W i r)) (mem_univ β)
      nlinarith [sq_nonneg (|V_W α r| - |V_W β r|), sq_abs (V_W α r), sq_abs (V_W β r)]
    calc |∑ ν ∈ (univ : Finset (Fin 4)), 2 * V_W ν r * V_W' ν r|
        ≤ ∑ ν : Fin 4, 2 * |V_W ν r| *
            (∑ μ : Fin 4, ∑ lam : Fin 4,
              |L₀ (γ r) μ| * |christoffel4 g (γ r) lam μ ν| * |V_W lam r|) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            dsimp only [V_W']
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun lam _ => ?_)
            rw [abs_mul, abs_mul]
      _ = ∑ ν : Fin 4, ∑ μ : Fin 4, ∑ lam : Fin 4,
            2 * |L₀ (γ r) μ| * |christoffel4 g (γ r) lam μ ν| * (|V_W ν r| * |V_W lam r|) := by
            simp only [Fin.sum_univ_four]; ring
      _ ≤ ∑ ν : Fin 4, ∑ μ : Fin 4, ∑ lam : Fin 4,
            2 * |L₀ (γ r) μ| * |christoffel4 g (γ r) lam μ ν| * E_r := by
            refine Finset.sum_le_sum fun ν _ => Finset.sum_le_sum fun μ _ =>
              Finset.sum_le_sum fun lam _ =>
                mul_le_mul_of_nonneg_left (hpair_le ν lam) (by positivity)
      _ = rate_W r * E_r := by dsimp [rate_W]; simp only [Fin.sum_univ_four]; ring
  have hW_zero := gronwall_zero_on_symm_Icc (univ : Finset (Fin 4)) hs_max
    hVW_deriv hVW0 hrateW_cont hrateW_bdd
  have hA_trans : ∀ s ∈ Icc (-s_max) s_max, ∀ ν : Fin 4,
      ∑ τ : Fin 4, L₀ (γ s) τ * A_aux (γ s) ν τ = 0 :=
    fun s hs ν => hW_zero s hs ν (mem_univ _)
  refine ⟨hskew, hA_trans, ?_⟩
  intro s hs σ
  unfold ikDeformB4
  have hex :
      ∑ b : Fin 4, L₀ (γ s) b *
        ((1 / 2 : ℝ) * ∑ τ : Fin 4, (g (γ s))⁻¹ σ τ *
          (lieDerivMetric4 Z g (γ s) b τ + A_aux (γ s) b τ)) =
      (1 / 2 : ℝ) * ∑ τ : Fin 4, (g (γ s))⁻¹ σ τ *
        ((∑ b : Fin 4, L₀ (γ s) b * lieDerivMetric4 Z g (γ s) b τ) +
         (∑ b : Fin 4, L₀ (γ s) b * A_aux (γ s) b τ)) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hex]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ => ?_)
  have hA_bt : ∑ b : Fin 4, L₀ (γ s) b * A_aux (γ s) b τ =
      - ∑ b : Fin 4, L₀ (γ s) b * A_aux (γ s) τ b := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => by
      linear_combination (L₀ (γ s) b) * hskew s hs b τ
  rw [hL₀_gauge (γ s) (hγ_U s hs) τ, hA_bt, hA_trans s hs τ]
  ring

/-- Second covariant derivative `(∇_c ∇_ν X)^μ(x)` of a `(1, 0)` vector field `X`. -/
def covDeriv2Vec10_4 (g : Sym2Field4) (X : VecField4)
    (x : Vec4) (c ν μ : Fin 4) : ℝ :=
  covDeriv11_4 g (fun z m n => covDerivVec10_4 g X z n m) x c μ ν

/-- Second covariant derivative `(∇_μ ∇_c P)^σ_{b α}(x)` of a `(1, 2)` tensor field `P`. -/
def covDeriv2_12_4 (g : Sym2Field4) (P : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (μ c σ b α : Fin 4) : ℝ :=
  covDeriv13_4 g (fun z s d l a => covDeriv12_4 g P z d s l a) x μ σ c b α

/-- **Exact `(1, 2)` Ricci Curvature Commutator Identity (`0 sorry`)**:
For any smooth symmetric nonsingular 4D metric `g` and smooth `(1, 2)` tensor field `P` on open `U`,
`(∇_μ ∇_c P)^σ_{b α} - (∇_c ∇_μ P)^σ_{b α} = ∑_λ R^σ_{λ μ c} P^λ_{b α} - ∑_λ R^λ_{b μ c} P^σ_{λ α} - ∑_λ R^λ_{α μ c} P^σ_{b λ}`. -/
theorem covDeriv2_12_ricci_comm
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    {P : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hg : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z a b) U)
    (hP : ∀ s l a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => P z s l a) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (μ c σ b α : Fin 4) :
    covDeriv2_12_4 g P x μ c σ b α - covDeriv2_12_4 g P x c μ σ b α =
      (∑ lam : Fin 4, riemann4 g x σ lam μ c * P x lam b α) -
      (∑ lam : Fin 4, riemann4 g x lam b μ c * P x σ lam α) -
      (∑ lam : Fin 4, riemann4 g x lam α μ c * P x σ b lam) := by
  have hΓ_sm : ∀ s a d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a d) U :=
    fun s a d => contDiffOn_christoffel4 hOpen hg hdet s a d
  have hPd : ∀ s l a : Fin 4, DifferentiableAt ℝ (fun z => P z s l a) x := fun s l a =>
    ((hP s l a).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hpPd : ∀ d s l a : Fin 4, DifferentiableAt ℝ (pderiv4 d (fun z => P z s l a)) x :=
    fun d s l a =>
      ((contDiffOn_pderiv4_m16 hOpen (hP s l a) d).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hΓd : ∀ s a d : Fin 4, DifferentiableAt ℝ (fun z => christoffel4 g z s a d) x :=
    fun s a d => ((hΓ_sm s a d).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hp_cov12 : ∀ e d s l a : Fin 4,
      pderiv4 e (fun z => covDeriv12_4 g P z d s l a) x =
        pderiv4 e (pderiv4 d (fun z => P z s l a)) x +
        (∑ lam : Fin 4, (pderiv4 e (fun z => christoffel4 g z s d lam) x * P x lam l a +
          christoffel4 g x s d lam * pderiv4 e (fun z => P z lam l a) x)) -
        (∑ lam : Fin 4, (pderiv4 e (fun z => christoffel4 g z lam d l) x * P x s lam a +
          christoffel4 g x lam d l * pderiv4 e (fun z => P z s lam a) x)) -
        (∑ lam : Fin 4, (pderiv4 e (fun z => christoffel4 g z lam d a) x * P x s l lam +
          christoffel4 g x lam d a * pderiv4 e (fun z => P z s l lam) x)) := by
    intro e d s l a
    unfold covDeriv12_4
    have hs1 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z s d lam * P z lam l a) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd s d lam).fun_mul (hPd lam l a)
    have hs2 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam d l * P z s lam a) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam d l).fun_mul (hPd s lam a)
    have hs3 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam d a * P z s l lam) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam d a).fun_mul (hPd s l lam)
    rw [pderiv4_sub_m16 (((hpPd d s l a).fun_add hs1).fun_sub hs2) hs3 e,
        pderiv4_sub_m16 ((hpPd d s l a).fun_add hs1) hs2 e,
        pderiv4_add_m16 (hpPd d s l a) hs1 e,
        pderiv4_sum_m16 univ (f := fun lam z => christoffel4 g z s d lam * P z lam l a)
          (fun lam _ => (hΓd s d lam).fun_mul (hPd lam l a)) e,
        pderiv4_sum_m16 univ (f := fun lam z => christoffel4 g z lam d l * P z s lam a)
          (fun lam _ => (hΓd lam d l).fun_mul (hPd s lam a)) e,
        pderiv4_sum_m16 univ (f := fun lam z => christoffel4 g z lam d a * P z s l lam)
          (fun lam _ => (hΓd lam d a).fun_mul (hPd s l lam)) e]
    congr 1
    · congr 1
      · congr 1
        refine Finset.sum_congr rfl fun lam _ => pderiv4_mul_m16 (hΓd s d lam) (hPd lam l a) e
      · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul_m16 (hΓd lam d l) (hPd s lam a) e
    · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul_m16 (hΓd lam d a) (hPd s l lam) e
  have hP_comm : pderiv4 μ (pderiv4 c (fun z => P z σ b α)) x =
      pderiv4 c (pderiv4 μ (fun z => P z σ b α)) x :=
    pderiv4_comm_of_contDiffOn hOpen (hP σ b α) hx μ c
  have hΓ_sym : ∀ lam : Fin 4, christoffel4 g x lam μ c = christoffel4 g x lam c μ :=
    fun lam => christoffel4_symm hOpen hSymm hx lam μ c
  unfold covDeriv2_12_4 covDeriv13_4
  rw [hp_cov12 μ c σ b α, hp_cov12 c μ σ b α, hP_comm]
  simp_rw [hΓ_sym]
  unfold covDeriv12_4 riemann4
  generalize christoffel4 g = Γ
  simp only [Fin.sum_univ_four]
  ring

/-- **Universal `(1, 1)` Covariant-Derivative Transverse Transport Identity (`0 sorry`)**:
For any smooth `(1, 1)` tensor field `M` and smooth vector field `L₀` on open `U`,
`∑_μ L₀^μ (∇_μ ∇_c M)^σ_b = (∇_c (∇_{L₀} M))^σ_b - ∑_μ (∇_c L₀)^μ (∇_μ M)^σ_b + ∑_μ L₀^μ (R^σ_{λ μ c} M^λ_b - R^λ_{b μ c} M^σ_λ)`. -/
theorem transverse_transport_covDeriv11
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {L₀ : VecField4}
    {M : Vec4 → Fin 4 → Fin 4 → ℝ}
    (hg : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z a b) U)
    (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hM : ∀ s l : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => M z s l) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (c σ b : Fin 4) :
    ∑ μ : Fin 4, L₀ x μ * covDeriv2_11_4 g M x μ c σ b =
      covDeriv11_4 g (fun z s l => ∑ μ : Fin 4, L₀ z μ * covDeriv11_4 g M z μ s l) x c σ b -
      (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * covDeriv11_4 g M x μ σ b) +
      ∑ μ : Fin 4, L₀ x μ *
        ((∑ lam : Fin 4, riemann4 g x σ lam μ c * M x lam b) -
         (∑ lam : Fin 4, riemann4 g x lam b μ c * M x σ lam)) := by
  have hL₀_coord : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => L₀ z μ) U := fun μ =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hL₀
  have hΓ_sm : ∀ s a d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a d) U :=
    fun s a d => contDiffOn_christoffel4 hOpen hg hdet s a d
  have hcovM_sm : ∀ μ s l : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv11_4 g M z μ s l) U := by
    intro μ s l; unfold covDeriv11_4
    exact ((contDiffOn_pderiv4_m16 hOpen (hM s l) μ).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s μ lam).mul (hM lam l))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam μ l).mul (hM s lam))
  have hL₀d : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z => L₀ z μ) x := fun μ =>
    ((hL₀_coord μ).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hcovMd : ∀ μ s l : Fin 4, DifferentiableAt ℝ (fun z => covDeriv11_4 g M z μ s l) x :=
    fun μ s l => ((hcovM_sm μ s l).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  let dM : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ := covDeriv11_4 g M
  have hleib :
      covDeriv11_4 g (fun z s l => ∑ μ : Fin 4, L₀ z μ * dM z μ s l) x c σ b =
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * dM x μ σ b) +
        (∑ μ : Fin 4, L₀ x μ * covDeriv2_11_4 g M x c μ σ b) := by
    have hp :
        pderiv4 c (fun z => ∑ μ : Fin 4, L₀ z μ * dM z μ σ b) x =
          ∑ μ : Fin 4, (pderiv4 c (fun z => L₀ z μ) x * dM x μ σ b +
            L₀ x μ * pderiv4 c (fun z => dM z μ σ b) x) := by
      rw [pderiv4_sum_m16 univ (f := fun μ z => L₀ z μ * dM z μ σ b)
        (fun μ _ => (hL₀d μ).fun_mul (hcovMd μ σ b)) c]
      refine Finset.sum_congr rfl fun μ _ => pderiv4_mul_m16 (hL₀d μ) (hcovMd μ σ b) c
    unfold covDeriv11_4
    rw [hp]
    change (∑ μ : Fin 4, (pderiv4 c (fun z => L₀ z μ) x * dM x μ σ b +
              L₀ x μ * pderiv4 c (fun z => dM z μ σ b) x)) +
           (∑ lam : Fin 4, christoffel4 g x σ c lam * (∑ μ : Fin 4, L₀ x μ * dM x μ lam b)) -
           (∑ lam : Fin 4, christoffel4 g x lam c b * (∑ μ : Fin 4, L₀ x μ * dM x μ σ lam)) =
      (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * dM x μ σ b) +
      (∑ μ : Fin 4, L₀ x μ * covDeriv12_4 g (fun z s a l => dM z a s l) x c σ μ b)
    unfold covDerivVec10_4 covDeriv12_4
    generalize christoffel4 g x = Γx
    simp only [Fin.sum_univ_four]
    ring
  have hcomm :
      ∑ μ : Fin 4, L₀ x μ * covDeriv2_11_4 g M x μ c σ b =
        (∑ μ : Fin 4, L₀ x μ * covDeriv2_11_4 g M x c μ σ b) +
        (∑ μ : Fin 4, L₀ x μ *
          ((∑ lam : Fin 4, riemann4 g x σ lam μ c * M x lam b) -
           (∑ lam : Fin 4, riemann4 g x lam b μ c * M x σ lam))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hrc := covDeriv2_11_ricci_comm hOpen hg hM hSymm hdet hx μ c σ b
    linear_combination (L₀ x μ) * hrc
  dsimp only [dM] at hleib
  linarith [hleib, hcomm]

/-- **Universal `(1, 2)` Covariant-Derivative Transverse Transport Identity (`0 sorry`)**:
For any smooth `(1, 2)` tensor field `P` and smooth vector field `L₀` on open `U`,
`∑_μ L₀^μ (∇_μ ∇_c P)^σ_{b α} = (∇_c (∇_{L₀} P))^σ_{b α} - ∑_μ (∇_c L₀)^μ (∇_μ P)^σ_{b α} + ∑_μ L₀^μ (R^σ_{λ μ c} P^λ_{b α} - R^λ_{b μ c} P^σ_{λ α} - R^λ_{α μ c} P^σ_{b λ})`. -/
theorem transverse_transport_covDeriv12
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {L₀ : VecField4}
    {P : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hg : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z a b) U)
    (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hP : ∀ s l a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => P z s l a) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (c σ b α : Fin 4) :
    ∑ μ : Fin 4, L₀ x μ * covDeriv2_12_4 g P x μ c σ b α =
      covDeriv12_4 g (fun z s l a => ∑ μ : Fin 4, L₀ z μ * covDeriv12_4 g P z μ s l a) x c σ b α -
      (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * covDeriv12_4 g P x μ σ b α) +
      ∑ μ : Fin 4, L₀ x μ *
        ((∑ lam : Fin 4, riemann4 g x σ lam μ c * P x lam b α) -
         (∑ lam : Fin 4, riemann4 g x lam b μ c * P x σ lam α) -
         (∑ lam : Fin 4, riemann4 g x lam α μ c * P x σ b lam)) := by
  have hL₀_coord : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => L₀ z μ) U := fun μ =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) μ)).clm_apply hL₀
  have hΓ_sm : ∀ s a d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a d) U :=
    fun s a d => contDiffOn_christoffel4 hOpen hg hdet s a d
  have hcovP_sm : ∀ μ s l a : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv12_4 g P z μ s l a) U := by
    intro μ s l a; unfold covDeriv12_4
    exact (((contDiffOn_pderiv4_m16 hOpen (hP s l a) μ).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s μ lam).mul (hP lam l a))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam μ l).mul (hP s lam a))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam μ a).mul (hP s l lam))
  have hL₀d : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z => L₀ z μ) x := fun μ =>
    ((hL₀_coord μ).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hcovPd : ∀ μ s l a : Fin 4, DifferentiableAt ℝ (fun z => covDeriv12_4 g P z μ s l a) x :=
    fun μ s l a => ((hcovP_sm μ s l a).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  let dP : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := covDeriv12_4 g P
  have hleib :
      covDeriv12_4 g (fun z s l a => ∑ μ : Fin 4, L₀ z μ * dP z μ s l a) x c σ b α =
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * dP x μ σ b α) +
        (∑ μ : Fin 4, L₀ x μ * covDeriv2_12_4 g P x c μ σ b α) := by
    have hp :
        pderiv4 c (fun z => ∑ μ : Fin 4, L₀ z μ * dP z μ σ b α) x =
          ∑ μ : Fin 4, (pderiv4 c (fun z => L₀ z μ) x * dP x μ σ b α +
            L₀ x μ * pderiv4 c (fun z => dP z μ σ b α) x) := by
      rw [pderiv4_sum_m16 univ (f := fun μ z => L₀ z μ * dP z μ σ b α)
        (fun μ _ => (hL₀d μ).fun_mul (hcovPd μ σ b α)) c]
      refine Finset.sum_congr rfl fun μ _ => pderiv4_mul_m16 (hL₀d μ) (hcovPd μ σ b α) c
    unfold covDeriv12_4
    rw [hp]
    change (∑ μ : Fin 4, (pderiv4 c (fun z => L₀ z μ) x * dP x μ σ b α +
              L₀ x μ * pderiv4 c (fun z => dP z μ σ b α) x)) +
           (∑ lam : Fin 4, christoffel4 g x σ c lam * (∑ μ : Fin 4, L₀ x μ * dP x μ lam b α)) -
           (∑ lam : Fin 4, christoffel4 g x lam c b * (∑ μ : Fin 4, L₀ x μ * dP x μ σ lam α)) -
           (∑ lam : Fin 4, christoffel4 g x lam c α * (∑ μ : Fin 4, L₀ x μ * dP x μ σ b lam)) =
      (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * dP x μ σ b α) +
      (∑ μ : Fin 4, L₀ x μ * covDeriv13_4 g (fun z s d l a => dP z d s l a) x c σ μ b α)
    unfold covDerivVec10_4 covDeriv13_4
    generalize christoffel4 g x = Γx
    simp only [Fin.sum_univ_four]
    ring
  have hcomm :
      ∑ μ : Fin 4, L₀ x μ * covDeriv2_12_4 g P x μ c σ b α =
        (∑ μ : Fin 4, L₀ x μ * covDeriv2_12_4 g P x c μ σ b α) +
        (∑ μ : Fin 4, L₀ x μ *
          ((∑ lam : Fin 4, riemann4 g x σ lam μ c * P x lam b α) -
           (∑ lam : Fin 4, riemann4 g x lam b μ c * P x σ lam α) -
           (∑ lam : Fin 4, riemann4 g x lam α μ c * P x σ b lam))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hrc := covDeriv2_12_ricci_comm hOpen hg hP hSymm hdet hx μ c σ b α
    linear_combination (L₀ x μ) * hrc
  dsimp only [dP] at hleib
  linarith [hleib, hcomm]

private lemma covDeriv12_L0W_alg
    (L₀ dL₀ : Fin 4 → ℝ) (W dW : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (c σ b α : Fin 4) :
    (∑ μ : Fin 4, (dL₀ μ * W σ b μ α + L₀ μ * dW σ b μ α)) +
    (∑ lam : Fin 4, Γ σ c lam * (∑ μ : Fin 4, L₀ μ * W lam b μ α)) -
    (∑ lam : Fin 4, Γ lam c b * (∑ μ : Fin 4, L₀ μ * W σ lam μ α)) -
    (∑ lam : Fin 4, Γ lam c α * (∑ μ : Fin 4, L₀ μ * W σ b μ lam)) =
    ∑ μ : Fin 4,
      ((dL₀ μ + ∑ lam : Fin 4, Γ μ c lam * L₀ lam) * W σ b μ α +
       L₀ μ * (dW σ b μ α +
         (∑ lam : Fin 4, Γ σ c lam * W lam b μ α) -
         (∑ lam : Fin 4, Γ lam c b * W σ lam μ α) -
         (∑ lam : Fin 4, Γ lam c μ * W σ b lam α) -
         (∑ lam : Fin 4, Γ lam c α * W σ b μ lam))) := by
  simp only [Fin.sum_univ_four]; ring

private lemma covDeriv12_dLP_alg
    (dL ddL : Fin 4 → Fin 4 → ℝ) (P dP : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (c σ b α : Fin 4) :
    (∑ μ : Fin 4, (ddL α μ * P σ b μ + dL α μ * dP σ b μ)) +
    (∑ lam : Fin 4, Γ σ c lam * (∑ μ : Fin 4, dL α μ * P lam b μ)) -
    (∑ lam : Fin 4, Γ lam c b * (∑ μ : Fin 4, dL α μ * P σ lam μ)) -
    (∑ lam : Fin 4, Γ lam c α * (∑ μ : Fin 4, dL lam μ * P σ b μ)) =
    ∑ μ : Fin 4,
      ((ddL α μ + (∑ lam : Fin 4, Γ μ c lam * dL α lam) -
        (∑ lam : Fin 4, Γ lam c α * dL lam μ)) * P σ b μ +
       dL α μ * (dP σ b μ +
         (∑ lam : Fin 4, Γ σ c lam * P lam b μ) -
         (∑ lam : Fin 4, Γ lam c b * P σ lam μ) -
         (∑ lam : Fin 4, Γ lam c μ * P σ b lam))) := by
  simp only [Fin.sum_univ_four]; ring

private lemma covDeriv12_L0BR_part1_alg
    (L₀ dL₀ : Fin 4 → ℝ) (B dB : Fin 4 → Fin 4 → ℝ)
    (R dR : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (c σ b α : Fin 4) :
    (∑ μ : Fin 4, ∑ lam : Fin 4,
      (dL₀ μ * (B lam μ * R σ b lam α) +
       L₀ μ * (dB lam μ * R σ b lam α + B lam μ * dR σ b lam α))) +
    (∑ τ : Fin 4, Γ σ c τ * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ μ * (B lam μ * R τ b lam α))) -
    (∑ τ : Fin 4, Γ τ c b * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ μ * (B lam μ * R σ τ lam α))) -
    (∑ τ : Fin 4, Γ τ c α * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ μ * (B lam μ * R σ b lam τ))) =
    ∑ μ : Fin 4, ∑ lam : Fin 4,
      ((dL₀ μ + ∑ τ : Fin 4, Γ μ c τ * L₀ τ) * (B lam μ * R σ b lam α) +
       L₀ μ *
         ((dB lam μ + (∑ τ : Fin 4, Γ lam c τ * B τ μ) - (∑ τ : Fin 4, Γ τ c μ * B lam τ)) *
            R σ b lam α +
          B lam μ *
            (dR σ b lam α +
             (∑ τ : Fin 4, Γ σ c τ * R τ b lam α) -
             (∑ τ : Fin 4, Γ τ c b * R σ τ lam α) -
             (∑ τ : Fin 4, Γ τ c lam * R σ b τ α) -
             (∑ τ : Fin 4, Γ τ c α * R σ b lam τ)))) := by
  simp only [Fin.sum_univ_four]; ring

private lemma covDeriv12_L0BR_part2_alg
    (L₀ dL₀ : Fin 4 → ℝ) (B dB : Fin 4 → Fin 4 → ℝ)
    (R dR : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (c σ b α : Fin 4) :
    (∑ μ : Fin 4, ∑ lam : Fin 4,
      (dL₀ μ * (B lam α * R σ b μ lam) +
       L₀ μ * (dB lam α * R σ b μ lam + B lam α * dR σ b μ lam))) +
    (∑ τ : Fin 4, Γ σ c τ * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ μ * (B lam α * R τ b μ lam))) -
    (∑ τ : Fin 4, Γ τ c b * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ μ * (B lam α * R σ τ μ lam))) -
    (∑ τ : Fin 4, Γ τ c α * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ μ * (B lam τ * R σ b μ lam))) =
    ∑ μ : Fin 4, ∑ lam : Fin 4,
      ((dL₀ μ + ∑ τ : Fin 4, Γ μ c τ * L₀ τ) * (B lam α * R σ b μ lam) +
       L₀ μ *
         ((dB lam α + (∑ τ : Fin 4, Γ lam c τ * B τ α) - (∑ τ : Fin 4, Γ τ c α * B lam τ)) *
            R σ b μ lam +
          B lam α *
            (dR σ b μ lam +
             (∑ τ : Fin 4, Γ σ c τ * R τ b μ lam) -
             (∑ τ : Fin 4, Γ τ c b * R σ τ μ lam) -
             (∑ τ : Fin 4, Γ τ c μ * R σ b τ lam) -
             (∑ τ : Fin 4, Γ τ c lam * R σ b μ τ)))) := by
  simp only [Fin.sum_univ_four]; ring

private lemma covDeriv12_split_lhs_alg
    (L₀ dL₀ : Fin 4 → ℝ)
    (W dW R dR : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (B dB dL ddL : Fin 4 → Fin 4 → ℝ)
    (P dP Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (c σ b α : Fin 4) :
    (1 / 2 : ℝ) *
      ((2 * ∑ μ : Fin 4, (dL₀ μ * W σ b μ α + L₀ μ * dW σ b μ α) +
        2 * ∑ μ : Fin 4, ∑ lam : Fin 4,
          (dL₀ μ * (B lam μ * R σ b lam α + B lam α * R σ b μ lam) +
           L₀ μ * (dB lam μ * R σ b lam α + B lam μ * dR σ b lam α +
             dB lam α * R σ b μ lam + B lam α * dR σ b μ lam)) -
        ∑ μ : Fin 4, (ddL α μ * P σ b μ + dL α μ * dP σ b μ)) +
       (∑ lam : Fin 4, Γ σ c lam *
         (2 * ∑ μ : Fin 4, L₀ μ * W lam b μ α +
          2 * ∑ μ : Fin 4, ∑ τ : Fin 4, L₀ μ * (B τ μ * R lam b τ α + B τ α * R lam b μ τ) -
          ∑ μ : Fin 4, dL α μ * P lam b μ)) -
       (∑ lam : Fin 4, Γ lam c b *
         (2 * ∑ μ : Fin 4, L₀ μ * W σ lam μ α +
          2 * ∑ μ : Fin 4, ∑ τ : Fin 4, L₀ μ * (B τ μ * R σ lam τ α + B τ α * R σ lam μ τ) -
          ∑ μ : Fin 4, dL α μ * P σ lam μ)) -
       (∑ lam : Fin 4, Γ lam c α *
         (2 * ∑ μ : Fin 4, L₀ μ * W σ b μ lam +
          2 * ∑ μ : Fin 4, ∑ τ : Fin 4, L₀ μ * (B τ μ * R σ b τ lam + B τ lam * R σ b μ τ) -
          ∑ μ : Fin 4, dL lam μ * P σ b μ))) =
    ((∑ μ : Fin 4, (dL₀ μ * W σ b μ α + L₀ μ * dW σ b μ α)) +
     (∑ lam : Fin 4, Γ σ c lam * (∑ μ : Fin 4, L₀ μ * W lam b μ α)) -
     (∑ lam : Fin 4, Γ lam c b * (∑ μ : Fin 4, L₀ μ * W σ lam μ α)) -
     (∑ lam : Fin 4, Γ lam c α * (∑ μ : Fin 4, L₀ μ * W σ b μ lam))) +
    ((∑ μ : Fin 4, ∑ lam : Fin 4,
       (dL₀ μ * (B lam μ * R σ b lam α) +
        L₀ μ * (dB lam μ * R σ b lam α + B lam μ * dR σ b lam α))) +
     (∑ τ : Fin 4, Γ σ c τ * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ μ * (B lam μ * R τ b lam α))) -
     (∑ τ : Fin 4, Γ τ c b * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ μ * (B lam μ * R σ τ lam α))) -
     (∑ τ : Fin 4, Γ τ c α * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ μ * (B lam μ * R σ b lam τ)))) +
    ((∑ μ : Fin 4, ∑ lam : Fin 4,
       (dL₀ μ * (B lam α * R σ b μ lam) +
        L₀ μ * (dB lam α * R σ b μ lam + B lam α * dR σ b μ lam))) +
     (∑ τ : Fin 4, Γ σ c τ * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ μ * (B lam α * R τ b μ lam))) -
     (∑ τ : Fin 4, Γ τ c b * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ μ * (B lam α * R σ τ μ lam))) -
     (∑ τ : Fin 4, Γ τ c α * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ μ * (B lam τ * R σ b μ lam)))) -
    (1 / 2 : ℝ) *
    ((∑ μ : Fin 4, (ddL α μ * P σ b μ + dL α μ * dP σ b μ)) +
     (∑ lam : Fin 4, Γ σ c lam * (∑ μ : Fin 4, dL α μ * P lam b μ)) -
     (∑ lam : Fin 4, Γ lam c b * (∑ μ : Fin 4, dL α μ * P σ lam μ)) -
     (∑ lam : Fin 4, Γ lam c α * (∑ μ : Fin 4, dL lam μ * P σ b μ))) := by
  simp only [Fin.sum_univ_four]; ring

/-- **Complete First-Covariant-Derivative Ionescu–Klainerman Geodesic Transport System (`0 sorry`)**
(`arXiv:1108.3575`, §2.1, Proposition 2.9, eq. (2.20)):
Under the hypotheses of `ionescu_klainerman_transport_equations`, the first covariant derivatives
`∇_c B_IK`, `∇_c Ḃ_IK`, and `∇_c P_IK` satisfy closed radial transport ODEs along `L₀` driven
purely algebraically by `(B_IK, ∇B_IK, Ḃ_IK, ∇Ḃ_IK, P_IK, ∇P_IK, W_IK, ∇W_IK)` with smooth
background coefficients `(L₀, ∇L₀, ∇²L₀, Riem, ∇Riem)` — closing the entire 6-component transport
hierarchy against `(W_IK, ∇W_IK)` with zero derivative loss. -/
theorem ionescu_klainerman_first_deriv_transport_equations
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z L₀ : VecField4} {A_aux : Sym2Field4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hL₀_geod : ∀ z ∈ U, covDerivVec4 g L₀ L₀ z = 0)
    (hL₀_gauge : ∀ z ∈ U, ∀ β : Fin 4, ∑ μ : Fin 4, L₀ z μ * lieDerivMetric4 Z g z μ β = 0)
    (hA_ode : ∀ z ∈ U, ∀ ν τ : Fin 4,
      ∑ μ : Fin 4, L₀ z μ * covDerivSym2_4 g A_aux z μ ν τ =
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z τ μ * lieDerivMetric4 Z g z ν μ) -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z ν μ * lieDerivMetric4 Z g z τ μ))
    {x : Vec4} (hx : x ∈ U) :
    let B_IK := ikDeformB4 g Z A_aux
    let Bdot_IK := ikDeformBdot4 g Z L₀ A_aux
    let P_IK := ikCurlP4 g Z A_aux
    let W_IK := ikModifiedCurvature4 g Z A_aux
    let dR_eff : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
      fun z s r m n => W_IK z s r m n - endomorphAct13_4 B_IK (riemann4 g) z s r m n
    (∀ c σ b : Fin 4,
      ∑ μ : Fin 4, L₀ x μ * covDeriv2_11_4 g B_IK x μ c σ b =
        covDeriv11_4 g Bdot_IK x c σ b -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * covDeriv11_4 g B_IK x μ σ b) +
        ∑ μ : Fin 4, L₀ x μ *
          ((∑ lam : Fin 4, riemann4 g x σ lam μ c * B_IK x lam b) -
           (∑ lam : Fin 4, riemann4 g x lam b μ c * B_IK x σ lam))) ∧
    (∀ c σ ν : Fin 4,
      ∑ μ : Fin 4, L₀ x μ * covDeriv2_11_4 g Bdot_IK x μ c σ ν =
        (∑ μ : Fin 4, ∑ ρ : Fin 4,
          (covDerivVec10_4 g L₀ x c μ * L₀ x ρ * dR_eff x σ ρ μ ν +
           L₀ x μ * covDerivVec10_4 g L₀ x c ρ * dR_eff x σ ρ μ ν +
           L₀ x μ * L₀ x ρ *
             (covDeriv13_4 g W_IK x c σ ρ μ ν -
              endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z c s l) (riemann4 g) x σ ρ μ ν -
              endomorphAct13_4 B_IK (fun z s r m n => covDeriv13_4 g (riemann4 g) z c s r m n)
                x σ ρ μ ν))) -
        2 * (∑ μ : Fin 4,
          (covDeriv2Vec10_4 g L₀ x c ν μ * Bdot_IK x σ μ +
           covDerivVec10_4 g L₀ x ν μ * covDeriv11_4 g Bdot_IK x c σ μ)) -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * covDeriv11_4 g Bdot_IK x μ σ ν) +
        ∑ μ : Fin 4, L₀ x μ *
          ((∑ lam : Fin 4, riemann4 g x σ lam μ c * Bdot_IK x lam ν) -
           (∑ lam : Fin 4, riemann4 g x lam ν μ c * Bdot_IK x σ lam))) ∧
    (∀ c σ b α : Fin 4,
      (1 / 2 : ℝ) * (∑ μ : Fin 4, L₀ x μ * covDeriv2_12_4 g P_IK x μ c σ b α) =
        (∑ μ : Fin 4,
          (covDerivVec10_4 g L₀ x c μ * W_IK x σ b μ α +
           L₀ x μ * covDeriv13_4 g W_IK x c σ b μ α)) +
        (∑ μ : Fin 4, ∑ lam : Fin 4,
          (covDerivVec10_4 g L₀ x c μ *
            (B_IK x lam μ * riemann4 g x σ b lam α + B_IK x lam α * riemann4 g x σ b μ lam) +
           L₀ x μ *
            (covDeriv11_4 g B_IK x c lam μ * riemann4 g x σ b lam α +
             B_IK x lam μ * covDeriv13_4 g (riemann4 g) x c σ b lam α +
             covDeriv11_4 g B_IK x c lam α * riemann4 g x σ b μ lam +
             B_IK x lam α * covDeriv13_4 g (riemann4 g) x c σ b μ lam))) -
        (1 / 2 : ℝ) * (∑ μ : Fin 4,
          (covDeriv2Vec10_4 g L₀ x c α μ * P_IK x σ b μ +
           covDerivVec10_4 g L₀ x α μ * covDeriv12_4 g P_IK x c σ b μ)) -
        (1 / 2 : ℝ) * (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * covDeriv12_4 g P_IK x μ σ b α) +
        (1 / 2 : ℝ) * ∑ μ : Fin 4, L₀ x μ *
          ((∑ lam : Fin 4, riemann4 g x σ lam μ c * P_IK x lam b α) -
           (∑ lam : Fin 4, riemann4 g x lam b μ c * P_IK x σ lam α) -
           (∑ lam : Fin 4, riemann4 g x lam α μ c * P_IK x σ b lam))) := by
  intro B_IK Bdot_IK P_IK W_IK dR_eff
  have hZ_coord : ∀ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z z a) U := fun a =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) a)).clm_apply hZ
  have hL₀_coord : ∀ a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => L₀ z a) U := fun a =>
    (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) a)).clm_apply hL₀
  have hΓ_sm : ∀ s a d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 g z s a d) U :=
    fun s a d => contDiffOn_christoffel4 hOpen hg hdet s a d
  have hginv_sm : ∀ s d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (g z)⁻¹ s d) U :=
    fun s d => contDiffOn_matrix4_inv hg hdet s d
  have hR_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z s r m n) U := by
    intro s r m n; unfold riemann4
    exact ((contDiffOn_pderiv4_m16 hOpen (hΓ_sm s n r) m).sub
      (contDiffOn_pderiv4_m16 hOpen (hΓ_sm s m r) n)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm s m lam).mul (hΓ_sm lam n r)).sub ((hΓ_sm s n lam).mul (hΓ_sm lam m r)))
  have hpi_sm : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivMetric4 Z g z p q) U := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun s _ => (hZ_coord s).mul (contDiffOn_pderiv4_m16 hOpen (hg p q) s)).add
      (ContDiffOn.sum fun s _ => (hg s q).mul (contDiffOn_pderiv4_m16 hOpen (hZ_coord s) p))).add
      (ContDiffOn.sum fun s _ => (hg p s).mul (contDiffOn_pderiv4_m16 hOpen (hZ_coord s) q))
  have hB_sm : ∀ s d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => B_IK z s d) U := by
    intro s d; dsimp only [B_IK]; unfold ikDeformB4
    exact contDiffOn_const.mul (ContDiffOn.sum fun τ _ =>
      (hginv_sm s τ).mul ((hpi_sm d τ).add (hA d τ)))
  have hcovB_sm : ∀ a s d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv11_4 g B_IK z a s d) U := by
    intro a s d; unfold covDeriv11_4
    exact ((contDiffOn_pderiv4_m16 hOpen (hB_sm s d) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hB_sm lam d))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a d).mul (hB_sm s lam))
  have hBdot_sm : ∀ s d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Bdot_IK z s d) U :=
    fun s d => ContDiffOn.sum fun μ _ => (hL₀_coord μ).mul (hcovB_sm μ s d)
  have hcovSym2_sm : ∀ {S : Sym2Field4},
      (∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S z p q) U) →
      ∀ a p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDerivSym2_4 g S z a p q) U := by
    intro S hS a p q; unfold covDerivSym2_4
    exact ((contDiffOn_pderiv4_m16 hOpen (hS p q) a).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a p).mul (hS lam q))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a q).mul (hS p lam))
  have hP_sm : ∀ s d a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => P_IK z s d a) U := by
    intro s d a; dsimp only [P_IK]; unfold ikCurlP4
    exact ContDiffOn.sum fun τ _ => (hginv_sm s τ).mul
      (((hcovSym2_sm hpi_sm d τ a).sub (hcovSym2_sm hpi_sm τ d a)).sub (hcovSym2_sm hA a d τ))
  have hlieR_sm : ∀ s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivRiemann4 Z g z s r m n) U := by
    intro s r m n; unfold lieDerivRiemann4
    exact ((((ContDiffOn.sum fun d _ => (hZ_coord d).mul
      (contDiffOn_pderiv4_m16 hOpen (hR_sm s r m n) d)).sub
      (ContDiffOn.sum fun d _ => (hR_sm d r m n).mul
        (contDiffOn_pderiv4_m16 hOpen (hZ_coord s) d))).add
      (ContDiffOn.sum fun d _ => (hR_sm s d m n).mul
        (contDiffOn_pderiv4_m16 hOpen (hZ_coord d) r))).add
      (ContDiffOn.sum fun d _ => (hR_sm s r d n).mul
        (contDiffOn_pderiv4_m16 hOpen (hZ_coord d) m))).add
      (ContDiffOn.sum fun d _ => (hR_sm s r m d).mul
        (contDiffOn_pderiv4_m16 hOpen (hZ_coord d) n))
  have hBR_sm : ∀ s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => endomorphAct13_4 B_IK (riemann4 g) z s r m n) U := by
    intro s r m n; unfold endomorphAct13_4
    exact (((ContDiffOn.sum fun lam _ => (hB_sm s lam).mul (hR_sm lam r m n)).sub
      (ContDiffOn.sum fun lam _ => (hB_sm lam r).mul (hR_sm s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hB_sm lam m).mul (hR_sm s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hB_sm lam n).mul (hR_sm s r m lam))
  have hW_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => W_IK z s r m n) U :=
    fun s r m n => (hlieR_sm s r m n).add (hBR_sm s r m n)
  have hdR_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => dR_eff z s r m n) U :=
    fun s r m n => (hW_sm s r m n).sub (hBR_sm s r m n)
  have hcovL₀_sm : ∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDerivVec10_4 g L₀ z a μ) U := by
    intro a μ; unfold covDerivVec10_4
    exact (contDiffOn_pderiv4_m16 hOpen (hL₀_coord μ) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm μ a lam).mul (hL₀_coord lam))
  have htrans := ionescu_klainerman_transport_equations hOpen hg hZ hL₀ hA hSymm hdet
    hL₀_geod hL₀_gauge hA_ode
  -- 1. ∇_{L₀} (∇_c B_IK)
  have h1 : ∀ c σ b : Fin 4,
      ∑ μ : Fin 4, L₀ x μ * covDeriv2_11_4 g B_IK x μ c σ b =
        covDeriv11_4 g Bdot_IK x c σ b -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * covDeriv11_4 g B_IK x μ σ b) +
        ∑ μ : Fin 4, L₀ x μ *
          ((∑ lam : Fin 4, riemann4 g x σ lam μ c * B_IK x lam b) -
           (∑ lam : Fin 4, riemann4 g x lam b μ c * B_IK x σ lam)) :=
    fun c σ b => transverse_transport_covDeriv11 hOpen hg hL₀ hB_sm hSymm hdet hx c σ b
  -- Differentiability at x
  have hL₀d : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z => L₀ z μ) x := fun μ =>
    ((hL₀_coord μ).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hcovL₀d : ∀ a μ : Fin 4, DifferentiableAt ℝ (fun z => covDerivVec10_4 g L₀ z a μ) x :=
    fun a μ => ((hcovL₀_sm a μ).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hBd : ∀ s d : Fin 4, DifferentiableAt ℝ (fun z => B_IK z s d) x := fun s d =>
    ((hB_sm s d).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hBdotd : ∀ s d : Fin 4, DifferentiableAt ℝ (fun z => Bdot_IK z s d) x := fun s d =>
    ((hBdot_sm s d).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hPd : ∀ s d a : Fin 4, DifferentiableAt ℝ (fun z => P_IK z s d a) x := fun s d a =>
    ((hP_sm s d a).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hWd : ∀ s r m n : Fin 4, DifferentiableAt ℝ (fun z => W_IK z s r m n) x := fun s r m n =>
    ((hW_sm s r m n).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hBRd : ∀ s r m n : Fin 4,
      DifferentiableAt ℝ (fun z => endomorphAct13_4 B_IK (riemann4 g) z s r m n) x :=
    fun s r m n => ((hBR_sm s r m n).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hdRd : ∀ s r m n : Fin 4, DifferentiableAt ℝ (fun z => dR_eff z s r m n) x :=
    fun s r m n => ((hdR_sm s r m n).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hRd : ∀ s r m n : Fin 4, DifferentiableAt ℝ (fun z => riemann4 g z s r m n) x :=
    fun s r m n => ((hR_sm s r m n).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  -- 2. ∇_{L₀} (∇_c Ḃ_IK)
  have h2 : ∀ c σ ν : Fin 4,
      ∑ μ : Fin 4, L₀ x μ * covDeriv2_11_4 g Bdot_IK x μ c σ ν =
        (∑ μ : Fin 4, ∑ ρ : Fin 4,
          (covDerivVec10_4 g L₀ x c μ * L₀ x ρ * dR_eff x σ ρ μ ν +
           L₀ x μ * covDerivVec10_4 g L₀ x c ρ * dR_eff x σ ρ μ ν +
           L₀ x μ * L₀ x ρ *
             (covDeriv13_4 g W_IK x c σ ρ μ ν -
              endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z c s l) (riemann4 g) x σ ρ μ ν -
              endomorphAct13_4 B_IK (fun z s r m n => covDeriv13_4 g (riemann4 g) z c s r m n)
                x σ ρ μ ν))) -
        2 * (∑ μ : Fin 4,
          (covDeriv2Vec10_4 g L₀ x c ν μ * Bdot_IK x σ μ +
           covDerivVec10_4 g L₀ x ν μ * covDeriv11_4 g Bdot_IK x c σ μ)) -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * covDeriv11_4 g Bdot_IK x μ σ ν) +
        ∑ μ : Fin 4, L₀ x μ *
          ((∑ lam : Fin 4, riemann4 g x σ lam μ c * Bdot_IK x lam ν) -
           (∑ lam : Fin 4, riemann4 g x lam ν μ c * Bdot_IK x σ lam)) := by
    intro c σ ν
    rw [transverse_transport_covDeriv11 hOpen hg hL₀ hBdot_sm hSymm hdet hx c σ ν]
    let RHS_Bdot : Vec4 → Fin 4 → Fin 4 → ℝ := fun z s n =>
      (∑ μ : Fin 4, ∑ ρ : Fin 4, L₀ z μ * L₀ z ρ * dR_eff z s ρ μ n) -
      2 * (∑ μ : Fin 4, covDerivVec10_4 g L₀ z n μ * Bdot_IK z s μ)
    have hpt_rhs : ∀ z ∈ U, ∀ s n : Fin 4,
        (∑ μ : Fin 4, L₀ z μ * covDeriv11_4 g Bdot_IK z μ s n) = RHS_Bdot z s n := by
      intro z hz s n
      dsimp only [RHS_Bdot, dR_eff, Bdot_IK, W_IK, B_IK]
      linarith [htrans.2.2.1 z hz s n]
    have hev_rhs : (fun z => ∑ μ : Fin 4, L₀ z μ * covDeriv11_4 g Bdot_IK z μ σ ν) =ᶠ[nhds x]
        fun z => RHS_Bdot z σ ν := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact hpt_rhs z hz σ ν
    have hcov_dR : ∀ μ ρ : Fin 4,
        covDeriv13_4 g dR_eff x c σ ρ μ ν =
          covDeriv13_4 g W_IK x c σ ρ μ ν -
          endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z c s l) (riemann4 g) x σ ρ μ ν -
          endomorphAct13_4 B_IK (fun z s r m n => covDeriv13_4 g (riemann4 g) z c s r m n)
            x σ ρ μ ν := by
      intro μ ρ
      have hsub_cov :
          covDeriv13_4 g dR_eff x c σ ρ μ ν =
            covDeriv13_4 g W_IK x c σ ρ μ ν -
            covDeriv13_4 g (endomorphAct13_4 B_IK (riemann4 g)) x c σ ρ μ ν := by
        unfold covDeriv13_4
        dsimp only [dR_eff]
        rw [pderiv4_sub_m16 (hWd σ ρ μ ν) (hBRd σ ρ μ ν) c]
        simp only [Fin.sum_univ_four]; ring
      rw [hsub_cov, covDeriv13_endomorphAct13_eq hOpen hB_sm hR_sm hx c σ ρ μ ν]
      ring
    have hcov_congr :
        covDeriv11_4 g (fun z s n => ∑ μ : Fin 4, L₀ z μ * covDeriv11_4 g Bdot_IK z μ s n) x c σ ν =
          covDeriv11_4 g RHS_Bdot x c σ ν := by
      unfold covDeriv11_4
      have hev' : (fun z => ∑ μ : Fin 4, L₀ z μ *
          (pderiv4 μ (fun w => Bdot_IK w σ ν) z +
           (∑ lam : Fin 4, christoffel4 g z σ μ lam * Bdot_IK z lam ν) -
           (∑ lam : Fin 4, christoffel4 g z lam μ ν * Bdot_IK z σ lam))) =ᶠ[nhds x]
          fun z => RHS_Bdot z σ ν := hev_rhs
      rw [pderiv4_congr_nhds_m16 hev' c]
      have hpt' : ∀ s n : Fin 4,
          (∑ μ : Fin 4, L₀ x μ *
            (pderiv4 μ (fun w => Bdot_IK w s n) x +
             (∑ lam : Fin 4, christoffel4 g x s μ lam * Bdot_IK x lam n) -
             (∑ lam : Fin 4, christoffel4 g x lam μ n * Bdot_IK x s lam))) =
          RHS_Bdot x s n := hpt_rhs x hx
      simp_rw [hpt']
    have hcov_RHS :
        covDeriv11_4 g (fun z s n => ∑ μ : Fin 4, L₀ z μ * covDeriv11_4 g Bdot_IK z μ s n) x c σ ν =
          (∑ μ : Fin 4, ∑ ρ : Fin 4,
            (covDerivVec10_4 g L₀ x c μ * L₀ x ρ * dR_eff x σ ρ μ ν +
             L₀ x μ * covDerivVec10_4 g L₀ x c ρ * dR_eff x σ ρ μ ν +
             L₀ x μ * L₀ x ρ * covDeriv13_4 g dR_eff x c σ ρ μ ν)) -
          2 * (∑ μ : Fin 4,
            (covDeriv2Vec10_4 g L₀ x c ν μ * Bdot_IK x σ μ +
             covDerivVec10_4 g L₀ x ν μ * covDeriv11_4 g Bdot_IK x c σ μ)) := by
      rw [hcov_congr]
      have hRHS_open :
          covDeriv11_4 g RHS_Bdot x c σ ν =
            pderiv4 c (fun z => RHS_Bdot z σ ν) x +
            (∑ lam : Fin 4, christoffel4 g x σ c lam * RHS_Bdot x lam ν) -
            (∑ lam : Fin 4, christoffel4 g x lam c ν * RHS_Bdot x σ lam) := rfl
      rw [hRHS_open]
      have ht1_d : DifferentiableAt ℝ
          (fun z => ∑ μ : Fin 4, ∑ ρ : Fin 4, L₀ z μ * L₀ z ρ * dR_eff z σ ρ μ ν) x :=
        DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ρ _ =>
          ((hL₀d μ).fun_mul (hL₀d ρ)).fun_mul (hdRd σ ρ μ ν)
      have ht2_d : DifferentiableAt ℝ
          (fun z => ∑ μ : Fin 4, covDerivVec10_4 g L₀ z ν μ * Bdot_IK z σ μ) x :=
        DifferentiableAt.fun_sum fun μ _ => (hcovL₀d ν μ).fun_mul (hBdotd σ μ)
      dsimp only [RHS_Bdot]
      rw [pderiv4_sub_m16 ht1_d ((differentiableAt_const (2 : ℝ)).fun_mul ht2_d) c,
          pderiv4_const_mul_m16 (2 : ℝ) ht2_d c,
          pderiv4_sum_m16 univ (f := fun μ z => ∑ ρ : Fin 4, L₀ z μ * L₀ z ρ * dR_eff z σ ρ μ ν)
            (fun μ _ => DifferentiableAt.fun_sum fun ρ _ =>
              ((hL₀d μ).fun_mul (hL₀d ρ)).fun_mul (hdRd σ ρ μ ν)) c,
          pderiv4_sum_m16 univ (f := fun μ z => covDerivVec10_4 g L₀ z ν μ * Bdot_IK z σ μ)
            (fun μ _ => (hcovL₀d ν μ).fun_mul (hBdotd σ μ)) c]
      have hp1 :
          ∑ μ : Fin 4, pderiv4 c (fun z => ∑ ρ : Fin 4, L₀ z μ * L₀ z ρ * dR_eff z σ ρ μ ν) x =
            ∑ μ : Fin 4, ∑ ρ : Fin 4,
              (pderiv4 c (fun z => L₀ z μ) x * L₀ x ρ * dR_eff x σ ρ μ ν +
               L₀ x μ * pderiv4 c (fun z => L₀ z ρ) x * dR_eff x σ ρ μ ν +
               L₀ x μ * L₀ x ρ * pderiv4 c (fun z => dR_eff z σ ρ μ ν) x) := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [pderiv4_sum_m16 univ (f := fun ρ z => L₀ z μ * L₀ z ρ * dR_eff z σ ρ μ ν)
          (fun ρ _ => ((hL₀d μ).fun_mul (hL₀d ρ)).fun_mul (hdRd σ ρ μ ν)) c]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [pderiv4_mul_m16 ((hL₀d μ).fun_mul (hL₀d ρ)) (hdRd σ ρ μ ν) c,
            pderiv4_mul_m16 (hL₀d μ) (hL₀d ρ) c]
        ring
      have hp2 :
          ∑ μ : Fin 4, pderiv4 c (fun z => covDerivVec10_4 g L₀ z ν μ * Bdot_IK z σ μ) x =
            ∑ μ : Fin 4,
              (pderiv4 c (fun z => covDerivVec10_4 g L₀ z ν μ) x * Bdot_IK x σ μ +
               covDerivVec10_4 g L₀ x ν μ * pderiv4 c (fun z => Bdot_IK z σ μ) x) :=
        Finset.sum_congr rfl fun μ _ => pderiv4_mul_m16 (hcovL₀d ν μ) (hBdotd σ μ) c
      rw [hp1, hp2]
      let dL : Vec4 → Fin 4 → Fin 4 → ℝ := covDerivVec10_4 g L₀
      change _ =
        (∑ μ : Fin 4, ∑ ρ : Fin 4,
          (covDerivVec10_4 g L₀ x c μ * L₀ x ρ * dR_eff x σ ρ μ ν +
           L₀ x μ * covDerivVec10_4 g L₀ x c ρ * dR_eff x σ ρ μ ν +
           L₀ x μ * L₀ x ρ * covDeriv13_4 g dR_eff x c σ ρ μ ν)) -
        2 * (∑ μ : Fin 4,
          (covDeriv11_4 g (fun z m n => dL z n m) x c μ ν * Bdot_IK x σ μ +
           dL x ν μ * covDeriv11_4 g Bdot_IK x c σ μ))
      unfold covDeriv13_4 covDeriv11_4
      -- Unfold ONLY the two c-covDerivVec10_4 factors while keeping dL opaque!
      have hdL_c : ∀ a : Fin 4, covDerivVec10_4 g L₀ x c a =
          pderiv4 c (fun z => L₀ z a) x + ∑ lam : Fin 4, christoffel4 g x a c lam * L₀ x lam :=
        fun _ => rfl
      simp_rw [hdL_c]
      dsimp only [dL]
      generalize covDerivVec10_4 g L₀ = dL_fn
      generalize dR_eff = dR_fn
      generalize Bdot_IK = Bdot_fn
      generalize christoffel4 g = Γ_fn
      simp only [Fin.sum_univ_four]
      ring
    rw [hcov_RHS]
    simp_rw [hcov_dR]
  -- 3. (1/2) ∇_{L₀} (∇_c P_IK)
  refine ⟨h1, h2, ?_⟩
  intro c σ b α
  rw [transverse_transport_covDeriv12 hOpen hg hL₀ hP_sm hSymm hdet hx c σ b α]
  let RHS_P : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun z s l a =>
    2 * (∑ μ : Fin 4, L₀ z μ * W_IK z s l μ a) +
    2 * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ z μ *
      (B_IK z lam μ * riemann4 g z s l lam a + B_IK z lam a * riemann4 g z s l μ lam)) -
    (∑ μ : Fin 4, covDerivVec10_4 g L₀ z a μ * P_IK z s l μ)
  have hpt_P : ∀ z ∈ U, ∀ s l a : Fin 4,
      (∑ μ : Fin 4, L₀ z μ * covDeriv12_4 g P_IK z μ s l a) = RHS_P z s l a := by
    intro z hz s l a
    dsimp only [RHS_P, P_IK, W_IK, B_IK]
    linarith [htrans.2.2.2 z hz s l a]
  have hev_P : (fun z => ∑ μ : Fin 4, L₀ z μ * covDeriv12_4 g P_IK z μ σ b α) =ᶠ[nhds x]
      fun z => RHS_P z σ b α := by
    filter_upwards [hOpen.mem_nhds hx] with z hz
    exact hpt_P z hz σ b α
  have hcovP_congr :
      covDeriv12_4 g (fun z s l a => ∑ μ : Fin 4, L₀ z μ * covDeriv12_4 g P_IK z μ s l a)
        x c σ b α =
        covDeriv12_4 g RHS_P x c σ b α := by
    unfold covDeriv12_4
    have hev' : (fun z => ∑ μ : Fin 4, L₀ z μ *
        (pderiv4 μ (fun w => P_IK w σ b α) z +
         (∑ lam : Fin 4, christoffel4 g z σ μ lam * P_IK z lam b α) -
         (∑ lam : Fin 4, christoffel4 g z lam μ b * P_IK z σ lam α) -
         (∑ lam : Fin 4, christoffel4 g z lam μ α * P_IK z σ b lam))) =ᶠ[nhds x]
        fun z => RHS_P z σ b α := hev_P
    rw [pderiv4_congr_nhds_m16 hev' c]
    have hpt' : ∀ s l a : Fin 4,
        (∑ μ : Fin 4, L₀ x μ *
          (pderiv4 μ (fun w => P_IK w s l a) x +
           (∑ lam : Fin 4, christoffel4 g x s μ lam * P_IK x lam l a) -
           (∑ lam : Fin 4, christoffel4 g x lam μ l * P_IK x s lam a) -
           (∑ lam : Fin 4, christoffel4 g x lam μ a * P_IK x s l lam))) =
        RHS_P x s l a := hpt_P x hx
    simp_rw [hpt']
  have hcov_RHSP :
      (1 / 2 : ℝ) *
        covDeriv12_4 g (fun z s l a => ∑ μ : Fin 4, L₀ z μ * covDeriv12_4 g P_IK z μ s l a)
          x c σ b α =
        (∑ μ : Fin 4,
          (covDerivVec10_4 g L₀ x c μ * W_IK x σ b μ α +
           L₀ x μ * covDeriv13_4 g W_IK x c σ b μ α)) +
        (∑ μ : Fin 4, ∑ lam : Fin 4,
          (covDerivVec10_4 g L₀ x c μ *
            (B_IK x lam μ * riemann4 g x σ b lam α + B_IK x lam α * riemann4 g x σ b μ lam) +
           L₀ x μ *
            (covDeriv11_4 g B_IK x c lam μ * riemann4 g x σ b lam α +
             B_IK x lam μ * covDeriv13_4 g (riemann4 g) x c σ b lam α +
             covDeriv11_4 g B_IK x c lam α * riemann4 g x σ b μ lam +
             B_IK x lam α * covDeriv13_4 g (riemann4 g) x c σ b μ lam))) -
        (1 / 2 : ℝ) * (∑ μ : Fin 4,
          (covDeriv2Vec10_4 g L₀ x c α μ * P_IK x σ b μ +
           covDerivVec10_4 g L₀ x α μ * covDeriv12_4 g P_IK x c σ b μ)) := by
    rw [hcovP_congr]
    have hRHSP_open :
        covDeriv12_4 g RHS_P x c σ b α =
          pderiv4 c (fun z => RHS_P z σ b α) x +
          (∑ lam : Fin 4, christoffel4 g x σ c lam * RHS_P x lam b α) -
          (∑ lam : Fin 4, christoffel4 g x lam c b * RHS_P x σ lam α) -
          (∑ lam : Fin 4, christoffel4 g x lam c α * RHS_P x σ b lam) := rfl
    rw [hRHSP_open]
    have ht1_d : DifferentiableAt ℝ (fun z => ∑ μ : Fin 4, L₀ z μ * W_IK z σ b μ α) x :=
      DifferentiableAt.fun_sum fun μ _ => (hL₀d μ).fun_mul (hWd σ b μ α)
    have ht2_d : DifferentiableAt ℝ
        (fun z => ∑ μ : Fin 4, ∑ lam : Fin 4, L₀ z μ *
          (B_IK z lam μ * riemann4 g z σ b lam α + B_IK z lam α * riemann4 g z σ b μ lam)) x :=
      DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun lam _ =>
        (hL₀d μ).fun_mul (((hBd lam μ).fun_mul (hRd σ b lam α)).fun_add
          ((hBd lam α).fun_mul (hRd σ b μ lam)))
    have ht3_d : DifferentiableAt ℝ
        (fun z => ∑ μ : Fin 4, covDerivVec10_4 g L₀ z α μ * P_IK z σ b μ) x :=
      DifferentiableAt.fun_sum fun μ _ => (hcovL₀d α μ).fun_mul (hPd σ b μ)
    dsimp only [RHS_P]
    rw [pderiv4_sub_m16
          (((differentiableAt_const (2 : ℝ)).fun_mul ht1_d).fun_add
            ((differentiableAt_const (2 : ℝ)).fun_mul ht2_d)) ht3_d c,
        pderiv4_add_m16
          ((differentiableAt_const (2 : ℝ)).fun_mul ht1_d)
          ((differentiableAt_const (2 : ℝ)).fun_mul ht2_d) c,
        pderiv4_const_mul_m16 (2 : ℝ) ht1_d c,
        pderiv4_const_mul_m16 (2 : ℝ) ht2_d c,
        pderiv4_sum_m16 univ (f := fun μ z => L₀ z μ * W_IK z σ b μ α)
          (fun μ _ => (hL₀d μ).fun_mul (hWd σ b μ α)) c,
        pderiv4_sum_m16 univ
          (f := fun μ z => ∑ lam : Fin 4, L₀ z μ *
            (B_IK z lam μ * riemann4 g z σ b lam α + B_IK z lam α * riemann4 g z σ b μ lam))
          (fun μ _ => DifferentiableAt.fun_sum fun lam _ =>
            (hL₀d μ).fun_mul (((hBd lam μ).fun_mul (hRd σ b lam α)).fun_add
              ((hBd lam α).fun_mul (hRd σ b μ lam)))) c,
        pderiv4_sum_m16 univ (f := fun μ z => covDerivVec10_4 g L₀ z α μ * P_IK z σ b μ)
          (fun μ _ => (hcovL₀d α μ).fun_mul (hPd σ b μ)) c]
    have hp1 :
        ∑ μ : Fin 4, pderiv4 c (fun z => L₀ z μ * W_IK z σ b μ α) x =
          ∑ μ : Fin 4, (pderiv4 c (fun z => L₀ z μ) x * W_IK x σ b μ α +
            L₀ x μ * pderiv4 c (fun z => W_IK z σ b μ α) x) :=
      Finset.sum_congr rfl fun μ _ => pderiv4_mul_m16 (hL₀d μ) (hWd σ b μ α) c
    have hp2 :
        ∑ μ : Fin 4, pderiv4 c
          (fun z => ∑ lam : Fin 4, L₀ z μ *
            (B_IK z lam μ * riemann4 g z σ b lam α + B_IK z lam α * riemann4 g z σ b μ lam)) x =
          ∑ μ : Fin 4, ∑ lam : Fin 4,
            (pderiv4 c (fun z => L₀ z μ) x *
              (B_IK x lam μ * riemann4 g x σ b lam α + B_IK x lam α * riemann4 g x σ b μ lam) +
             L₀ x μ *
              (pderiv4 c (fun z => B_IK z lam μ) x * riemann4 g x σ b lam α +
               B_IK x lam μ * pderiv4 c (fun z => riemann4 g z σ b lam α) x +
               pderiv4 c (fun z => B_IK z lam α) x * riemann4 g x σ b μ lam +
               B_IK x lam α * pderiv4 c (fun z => riemann4 g z σ b μ lam) x)) := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [pderiv4_sum_m16 univ
        (f := fun lam z => L₀ z μ *
          (B_IK z lam μ * riemann4 g z σ b lam α + B_IK z lam α * riemann4 g z σ b μ lam))
        (fun lam _ => (hL₀d μ).fun_mul (((hBd lam μ).fun_mul (hRd σ b lam α)).fun_add
          ((hBd lam α).fun_mul (hRd σ b μ lam)))) c]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [pderiv4_mul_m16 (hL₀d μ)
            (((hBd lam μ).fun_mul (hRd σ b lam α)).fun_add ((hBd lam α).fun_mul (hRd σ b μ lam))) c,
          pderiv4_add_m16 ((hBd lam μ).fun_mul (hRd σ b lam α))
            ((hBd lam α).fun_mul (hRd σ b μ lam)) c,
          pderiv4_mul_m16 (hBd lam μ) (hRd σ b lam α) c,
          pderiv4_mul_m16 (hBd lam α) (hRd σ b μ lam) c]
      ring
    have hp3 :
        ∑ μ : Fin 4, pderiv4 c (fun z => covDerivVec10_4 g L₀ z α μ * P_IK z σ b μ) x =
          ∑ μ : Fin 4, (pderiv4 c (fun z => covDerivVec10_4 g L₀ z α μ) x * P_IK x σ b μ +
            covDerivVec10_4 g L₀ x α μ * pderiv4 c (fun z => P_IK z σ b μ) x) :=
      Finset.sum_congr rfl fun μ _ => pderiv4_mul_m16 (hcovL₀d α μ) (hPd σ b μ) c
    rw [hp1, hp2, hp3]
    have hpartW := covDeriv12_L0W_alg
      (L₀ x) (fun μ => pderiv4 c (fun z => L₀ z μ) x)
      (W_IK x) (fun s r m n => pderiv4 c (fun z => W_IK z s r m n) x)
      (christoffel4 g x) c σ b α
    have hpartP := covDeriv12_dLP_alg
      (covDerivVec10_4 g L₀ x) (fun a m => pderiv4 c (fun z => covDerivVec10_4 g L₀ z a m) x)
      (P_IK x) (fun s l a => pderiv4 c (fun z => P_IK z s l a) x)
      (christoffel4 g x) c σ b α
    have hpartBR1 := covDeriv12_L0BR_part1_alg
      (L₀ x) (fun μ => pderiv4 c (fun z => L₀ z μ) x)
      (B_IK x) (fun s l => pderiv4 c (fun z => B_IK z s l) x)
      (riemann4 g x) (fun s r m n => pderiv4 c (fun z => riemann4 g z s r m n) x)
      (christoffel4 g x) c σ b α
    have hpartBR2 := covDeriv12_L0BR_part2_alg
      (L₀ x) (fun μ => pderiv4 c (fun z => L₀ z μ) x)
      (B_IK x) (fun s l => pderiv4 c (fun z => B_IK z s l) x)
      (riemann4 g x) (fun s r m n => pderiv4 c (fun z => riemann4 g z s r m n) x)
      (christoffel4 g x) c σ b α
    have hsplit_lhs := covDeriv12_split_lhs_alg
      (L₀ x) (fun μ => pderiv4 c (fun z => L₀ z μ) x)
      (W_IK x) (fun s r m n => pderiv4 c (fun z => W_IK z s r m n) x)
      (riemann4 g x) (fun s r m n => pderiv4 c (fun z => riemann4 g z s r m n) x)
      (B_IK x) (fun s l => pderiv4 c (fun z => B_IK z s l) x)
      (covDerivVec10_4 g L₀ x) (fun a m => pderiv4 c (fun z => covDerivVec10_4 g L₀ z a m) x)
      (P_IK x) (fun s l a => pderiv4 c (fun z => P_IK z s l a) x)
      (christoffel4 g x) c σ b α
    rw [hsplit_lhs, hpartW, hpartBR1, hpartBR2, hpartP]
    have hmergeBR :
        (∑ μ : Fin 4, ∑ lam : Fin 4,
          (covDerivVec10_4 g L₀ x c μ * (B_IK x lam μ * riemann4 g x σ b lam α) +
           L₀ x μ *
             (covDeriv11_4 g B_IK x c lam μ * riemann4 g x σ b lam α +
              B_IK x lam μ * covDeriv13_4 g (riemann4 g) x c σ b lam α))) +
        (∑ μ : Fin 4, ∑ lam : Fin 4,
          (covDerivVec10_4 g L₀ x c μ * (B_IK x lam α * riemann4 g x σ b μ lam) +
           L₀ x μ *
             (covDeriv11_4 g B_IK x c lam α * riemann4 g x σ b μ lam +
              B_IK x lam α * covDeriv13_4 g (riemann4 g) x c σ b μ lam))) =
        ∑ μ : Fin 4, ∑ lam : Fin 4,
          (covDerivVec10_4 g L₀ x c μ *
            (B_IK x lam μ * riemann4 g x σ b lam α + B_IK x lam α * riemann4 g x σ b μ lam) +
           L₀ x μ *
            (covDeriv11_4 g B_IK x c lam μ * riemann4 g x σ b lam α +
             B_IK x lam μ * covDeriv13_4 g (riemann4 g) x c σ b lam α +
             covDeriv11_4 g B_IK x c lam α * riemann4 g x σ b μ lam +
             B_IK x lam α * covDeriv13_4 g (riemann4 g) x c σ b μ lam)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun lam _ => by ring
    change (∑ μ : Fin 4,
              (covDerivVec10_4 g L₀ x c μ * W_IK x σ b μ α +
               L₀ x μ * covDeriv13_4 g W_IK x c σ b μ α)) +
           (∑ μ : Fin 4, ∑ lam : Fin 4,
              (covDerivVec10_4 g L₀ x c μ * (B_IK x lam μ * riemann4 g x σ b lam α) +
               L₀ x μ *
                 (covDeriv11_4 g B_IK x c lam μ * riemann4 g x σ b lam α +
                  B_IK x lam μ * covDeriv13_4 g (riemann4 g) x c σ b lam α))) +
           (∑ μ : Fin 4, ∑ lam : Fin 4,
              (covDerivVec10_4 g L₀ x c μ * (B_IK x lam α * riemann4 g x σ b μ lam) +
               L₀ x μ *
                 (covDeriv11_4 g B_IK x c lam α * riemann4 g x σ b μ lam +
                  B_IK x lam α * covDeriv13_4 g (riemann4 g) x c σ b μ lam))) -
           (1 / 2 : ℝ) * (∑ μ : Fin 4,
              (covDeriv2Vec10_4 g L₀ x c α μ * P_IK x σ b μ +
               covDerivVec10_4 g L₀ x α μ * covDeriv12_4 g P_IK x c σ b μ)) = _
    linarith [hmergeBR]
  linarith [hcov_RHSP]

/-! ### 14. Two-Sided Quintic Hermite `C²` Radial Carleman Cutoff and 3D Coupled Singular Wave–Transport Unique Continuation (`0 sorry`) -/

/-- Quintic Hermite `C²` step function `0` on `(-∞, 0]`, `10 s³ - 15 s⁴ + 6 s⁵` on `(0, 1)`, and
`1` on `[1, ∞)`. -/
def hermiteStepC2 (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 1 else s ^ 3 * (10 - 15 * s + 6 * s ^ 2)

/-- First derivative `30 s² (1 - s)²` (clamped to `0` outside `(0, 1)`) of `hermiteStepC2`. -/
def hermiteStepC2Deriv (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 0 else 30 * s ^ 2 * (1 - s) ^ 2

/-- Second derivative `60 s (1 - s) (1 - 2 s)` (clamped to `0` outside `(0, 1)`) of `hermiteStepC2`. -/
def hermiteStepC2Deriv2 (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 0 else 60 * s * (1 - s) * (1 - 2 * s)

lemma hermiteStepC2_symm (s : ℝ) : hermiteStepC2 (1 - s) = 1 - hermiteStepC2 s := by
  unfold hermiteStepC2
  by_cases hs0 : s ≤ 0
  · have h1 : ¬ (1 - s ≤ 0) := by linarith
    have h2 : 1 ≤ 1 - s := by linarith
    simp [hs0, h1, h2]
  · by_cases hs1 : 1 ≤ s
    · by_cases h1 : 1 - s ≤ 0
      · simp [hs0, hs1, h1]
      · exfalso; linarith
    · have h1 : ¬ (1 - s ≤ 0) := by linarith
      have h2 : ¬ (1 ≤ 1 - s) := by linarith
      simp only [hs0, hs1, h1, h2, ↓reduceIte]
      ring

lemma hermiteStepC2Deriv_symm (s : ℝ) : hermiteStepC2Deriv (1 - s) = hermiteStepC2Deriv s := by
  unfold hermiteStepC2Deriv
  by_cases hs0 : s ≤ 0
  · by_cases h1 : 1 - s ≤ 0
    · exfalso; linarith
    · have h2 : 1 ≤ 1 - s := by linarith
      simp [hs0, h1, h2]
  · by_cases hs1 : 1 ≤ s
    · by_cases h1 : 1 - s ≤ 0
      · simp [hs0, hs1, h1]
      · exfalso; linarith
    · have h1 : ¬ (1 - s ≤ 0) := by linarith
      have h2 : ¬ (1 ≤ 1 - s) := by linarith
      simp only [hs0, hs1, h1, h2, ↓reduceIte]
      ring

lemma hermiteStepC2_bounds (s : ℝ) :
    0 ≤ hermiteStepC2 s ∧ hermiteStepC2 s ≤ 1 ∧
    |hermiteStepC2Deriv s| ≤ 2 ∧ |hermiteStepC2Deriv2 s| ≤ 16 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold hermiteStepC2
    split_ifs with h0 h1
    · norm_num
    · norm_num
    · have hs_pos : 0 < s := lt_of_not_ge h0
      have hpoly : 0 ≤ 10 - 15 * s + 6 * s ^ 2 := by
        nlinarith [sq_nonneg (s - 5 / 4)]
      exact mul_nonneg (pow_nonneg hs_pos.le 3) hpoly
  · have hsym := hermiteStepC2_symm s
    have hnn : 0 ≤ hermiteStepC2 (1 - s) := by
      unfold hermiteStepC2
      split_ifs with h0 h1
      · norm_num
      · norm_num
      · have hs_pos : 0 < 1 - s := lt_of_not_ge h0
        have hpoly : 0 ≤ 10 - 15 * (1 - s) + 6 * (1 - s) ^ 2 := by
          nlinarith [sq_nonneg ((1 - s) - 5 / 4)]
        exact mul_nonneg (pow_nonneg hs_pos.le 3) hpoly
    linarith
  · unfold hermiteStepC2Deriv
    split_ifs with h0 h1
    · simp
    · simp
    · have hs0 : 0 < s := lt_of_not_ge h0
      have hs1 : s < 1 := lt_of_not_ge h1
      have hnn : 0 ≤ 30 * s ^ 2 * (1 - s) ^ 2 := by positivity
      rw [abs_of_nonneg hnn]
      have ham : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
      have hsq : s ^ 2 * (1 - s) ^ 2 ≤ (1 / 4) ^ 2 := by
        have h1' : s ^ 2 * (1 - s) ^ 2 = (s * (1 - s)) ^ 2 := by ring
        rw [h1']
        exact pow_le_pow_left₀ (by positivity) ham 2
      linarith
  · unfold hermiteStepC2Deriv2
    split_ifs with h0 h1
    · simp
    · simp
    · have hs0 : 0 < s := lt_of_not_ge h0
      have hs1 : s < 1 := lt_of_not_ge h1
      have hprod : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
      have habs2 : |1 - 2 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |60 * s * (1 - s) * (1 - 2 * s)|
          = (60 * (s * (1 - s))) * |1 - 2 * s| := by
              have hpos : 0 ≤ 60 * s * (1 - s) := by nlinarith
              rw [abs_mul, abs_of_nonneg hpos]; ring
        _ ≤ (60 * (1 / 4)) * 1 :=
              mul_le_mul (by linarith) habs2 (abs_nonneg _) (by norm_num)
        _ ≤ 16 := by norm_num

private lemma tendsto_const_mul_abs_nhdsWithin_zero (C : ℝ) :
    Tendsto (fun t : ℝ => C * |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous (fun t : ℝ => C * |t|) := continuous_const.mul continuous_abs
  have ht := hc.tendsto (0 : ℝ)
  simp only [abs_zero, mul_zero] at ht
  exact ht.mono_left nhdsWithin_le_nhds

lemma hasDerivAt_hermiteStepC2 (s : ℝ) :
    HasDerivAt hermiteStepC2 (hermiteStepC2Deriv s) s := by
  by_cases hs_neg : s < 0
  · have hev : hermiteStepC2 =ᶠ[nhds s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs_neg] with z (hz : z < 0)
      unfold hermiteStepC2; simp [le_of_lt hz]
    have hval : hermiteStepC2Deriv s = 0 := by unfold hermiteStepC2Deriv; simp [le_of_lt hs_neg]
    rw [hval]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hs_gt1 : 1 < s
    · have hev : hermiteStepC2 =ᶠ[nhds s] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hs_gt1] with z (hz : 1 < z)
        unfold hermiteStepC2
        have hnot0 : ¬ (z ≤ 0) := by linarith
        simp [hnot0, le_of_lt hz]
      have hval : hermiteStepC2Deriv s = 0 := by
        unfold hermiteStepC2Deriv
        have hnot0 : ¬ (s ≤ 0) := by linarith
        simp [hnot0, le_of_lt hs_gt1]
      rw [hval]
      exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev
    · by_cases hs0 : s = 0
      · subst hs0
        have hval : hermiteStepC2Deriv 0 = 0 := by unfold hermiteStepC2Deriv; simp
        rw [hval, hasDerivAt_iff_tendsto_slope_zero]
        have hquad : ∀ t : ℝ, |hermiteStepC2 t| ≤ 31 * t ^ 2 := by
          intro t
          unfold hermiteStepC2
          split_ifs with h0 h1
          · simp; positivity
          · rw [abs_one]; nlinarith [sq_nonneg (t - 1)]
          · have ht0 : 0 < t := lt_of_not_ge h0
            have ht1 : t < 1 := lt_of_not_ge h1
            have hpoly : |10 - 15 * t + 6 * t ^ 2| ≤ 31 :=
              abs_le.mpr ⟨by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg t]⟩
            calc |t ^ 3 * (10 - 15 * t + 6 * t ^ 2)|
                = t ^ 2 * (t * |10 - 15 * t + 6 * t ^ 2|) := by
                    rw [abs_mul, abs_of_pos (pow_pos ht0 3)]; ring
              _ ≤ t ^ 2 * (1 * 31) := mul_le_mul_of_nonneg_left
                    (mul_le_mul ht1.le hpoly (abs_nonneg _) zero_le_one) (sq_nonneg t)
              _ = 31 * t ^ 2 := by ring
        have h0_val : hermiteStepC2 0 = 0 := by unfold hermiteStepC2; simp
        refine squeeze_zero_norm' ?_ (tendsto_const_mul_abs_nhdsWithin_zero 31)
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_ne : t ≠ 0 := ht
        simp only [zero_add, h0_val, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        calc |t|⁻¹ * |hermiteStepC2 t|
            ≤ |t|⁻¹ * (31 * t ^ 2) :=
                mul_le_mul_of_nonneg_left (hquad t) (inv_nonneg.mpr (abs_nonneg t))
          _ = 31 * |t| := by
                have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
                rw [hsq]; field_simp [abs_ne_zero.mpr ht_ne]
      · by_cases hs1 : s = 1
        · subst hs1
          have hval : hermiteStepC2Deriv 1 = 0 := by unfold hermiteStepC2Deriv; norm_num
          rw [hval, hasDerivAt_iff_tendsto_slope_zero]
          have hquad1 : ∀ t : ℝ, |hermiteStepC2 (1 + t) - 1| ≤ 31 * t ^ 2 := by
            intro t
            have hsym := hermiteStepC2_symm (-t)
            have h1t : 1 - (-t) = 1 + t := by ring
            rw [h1t] at hsym
            have hdiff : hermiteStepC2 (1 + t) - 1 = - hermiteStepC2 (-t) := by linarith
            rw [hdiff, abs_neg]
            unfold hermiteStepC2
            split_ifs with h0 h1'
            · simp; positivity
            · rw [abs_one]; nlinarith [sq_nonneg (-t - 1)]
            · have ht0 : 0 < -t := lt_of_not_ge h0
              have ht1 : -t < 1 := lt_of_not_ge h1'
              have hpoly : |10 - 15 * (-t) + 6 * (-t) ^ 2| ≤ 31 :=
                abs_le.mpr ⟨by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg t]⟩
              calc |(-t) ^ 3 * (10 - 15 * (-t) + 6 * (-t) ^ 2)|
                  = t ^ 2 * ((-t) * |10 - 15 * (-t) + 6 * (-t) ^ 2|) := by
                      rw [abs_mul, abs_of_pos (pow_pos ht0 3)]; ring
                _ ≤ t ^ 2 * (1 * 31) := mul_le_mul_of_nonneg_left
                      (mul_le_mul ht1.le hpoly (abs_nonneg _) zero_le_one) (sq_nonneg t)
                _ = 31 * t ^ 2 := by ring
          have h1_val : hermiteStepC2 1 = 1 := by unfold hermiteStepC2; norm_num
          refine squeeze_zero_norm' ?_ (tendsto_const_mul_abs_nhdsWithin_zero 31)
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht_ne : t ≠ 0 := ht
          simp only [h1_val, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
          calc |t|⁻¹ * |hermiteStepC2 (1 + t) - 1|
              ≤ |t|⁻¹ * (31 * t ^ 2) :=
                  mul_le_mul_of_nonneg_left (hquad1 t) (inv_nonneg.mpr (abs_nonneg t))
            _ = 31 * |t| := by
                  have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
                  rw [hsq]; field_simp [abs_ne_zero.mpr ht_ne]
        · have hs_pos : 0 < s := lt_of_le_of_ne (le_of_not_gt hs_neg) (Ne.symm hs0)
          have hs_lt1 : s < 1 := lt_of_le_of_ne (le_of_not_gt hs_gt1) hs1
          have hev : hermiteStepC2 =ᶠ[nhds s]
              fun z : ℝ => 10 * z ^ 3 - 15 * z ^ 4 + 6 * z ^ 5 := by
            filter_upwards [Ioo_mem_nhds hs_pos hs_lt1] with z hz
            unfold hermiteStepC2
            simp only [not_le.mpr hz.1, not_le.mpr hz.2, ↓reduceIte]; ring
          have hpoly_d : HasDerivAt (fun z : ℝ => 10 * z ^ 3 - 15 * z ^ 4 + 6 * z ^ 5)
              (30 * s ^ 2 * (1 - s) ^ 2) s := by
            have hd3 : HasDerivAt (fun z : ℝ => 10 * z ^ 3) (10 * (3 * s ^ 2)) s := by
              simpa using ((hasDerivAt_id s).pow 3).const_mul 10
            have hd4 : HasDerivAt (fun z : ℝ => 15 * z ^ 4) (15 * (4 * s ^ 3)) s := by
              simpa using ((hasDerivAt_id s).pow 4).const_mul 15
            have hd5 : HasDerivAt (fun z : ℝ => 6 * z ^ 5) (6 * (5 * s ^ 4)) s := by
              simpa using ((hasDerivAt_id s).pow 5).const_mul 6
            convert (hd3.sub hd4).add hd5 using 1; ring
          have hval : hermiteStepC2Deriv s = 30 * s ^ 2 * (1 - s) ^ 2 := by
            unfold hermiteStepC2Deriv
            simp [not_le.mpr hs_pos, not_le.mpr hs_lt1]
          rw [hval]
          exact hpoly_d.congr_of_eventuallyEq hev

lemma hasDerivAt_hermiteStepC2Deriv (s : ℝ) :
    HasDerivAt hermiteStepC2Deriv (hermiteStepC2Deriv2 s) s := by
  by_cases hs_neg : s < 0
  · have hev : hermiteStepC2Deriv =ᶠ[nhds s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs_neg] with z (hz : z < 0)
      unfold hermiteStepC2Deriv; simp [le_of_lt hz]
    have hval : hermiteStepC2Deriv2 s = 0 := by unfold hermiteStepC2Deriv2; simp [le_of_lt hs_neg]
    rw [hval]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hs_gt1 : 1 < s
    · have hev : hermiteStepC2Deriv =ᶠ[nhds s] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hs_gt1] with z (hz : 1 < z)
        unfold hermiteStepC2Deriv
        have hnot0 : ¬ (z ≤ 0) := by linarith
        simp [hnot0, le_of_lt hz]
      have hval : hermiteStepC2Deriv2 s = 0 := by
        unfold hermiteStepC2Deriv2
        have hnot0 : ¬ (s ≤ 0) := by linarith
        simp [hnot0, le_of_lt hs_gt1]
      rw [hval]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    · by_cases hs0 : s = 0
      · subst hs0
        have hval : hermiteStepC2Deriv2 0 = 0 := by unfold hermiteStepC2Deriv2; simp
        rw [hval, hasDerivAt_iff_tendsto_slope_zero]
        have hquad : ∀ t : ℝ, |hermiteStepC2Deriv t| ≤ 30 * t ^ 2 := by
          intro t
          unfold hermiteStepC2Deriv
          split_ifs with h0 h1
          · simp; positivity
          · simp; positivity
          · have ht0 : 0 < t := lt_of_not_ge h0
            have ht1 : t < 1 := lt_of_not_ge h1
            rw [abs_of_nonneg (by positivity)]
            have h1s : (1 - t) ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg t]
        have h0_val : hermiteStepC2Deriv 0 = 0 := by unfold hermiteStepC2Deriv; simp
        refine squeeze_zero_norm' ?_ (tendsto_const_mul_abs_nhdsWithin_zero 30)
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_ne : t ≠ 0 := ht
        simp only [zero_add, h0_val, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        calc |t|⁻¹ * |hermiteStepC2Deriv t|
            ≤ |t|⁻¹ * (30 * t ^ 2) :=
                mul_le_mul_of_nonneg_left (hquad t) (inv_nonneg.mpr (abs_nonneg t))
          _ = 30 * |t| := by
                have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
                rw [hsq]; field_simp [abs_ne_zero.mpr ht_ne]
      · by_cases hs1 : s = 1
        · subst hs1
          have hval : hermiteStepC2Deriv2 1 = 0 := by unfold hermiteStepC2Deriv2; norm_num
          rw [hval, hasDerivAt_iff_tendsto_slope_zero]
          have hquad1 : ∀ t : ℝ, |hermiteStepC2Deriv (1 + t)| ≤ 30 * t ^ 2 := by
            intro t
            have hsym := hermiteStepC2Deriv_symm (-t)
            have h1t : 1 - (-t) = 1 + t := by ring
            rw [h1t] at hsym
            rw [hsym]
            unfold hermiteStepC2Deriv
            split_ifs with h0 h1'
            · simp; positivity
            · simp; positivity
            · have ht0 : 0 < -t := lt_of_not_ge h0
              have ht1 : -t < 1 := lt_of_not_ge h1'
              rw [abs_of_nonneg (by positivity)]
              have h1s : (1 - (-t)) ^ 2 ≤ 1 := by nlinarith
              nlinarith [sq_nonneg t]
          have h1_val : hermiteStepC2Deriv 1 = 0 := by unfold hermiteStepC2Deriv; norm_num
          refine squeeze_zero_norm' ?_ (tendsto_const_mul_abs_nhdsWithin_zero 30)
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht_ne : t ≠ 0 := ht
          simp only [h1_val, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
          calc |t|⁻¹ * |hermiteStepC2Deriv (1 + t)|
              ≤ |t|⁻¹ * (30 * t ^ 2) :=
                  mul_le_mul_of_nonneg_left (hquad1 t) (inv_nonneg.mpr (abs_nonneg t))
            _ = 30 * |t| := by
                  have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
                  rw [hsq]; field_simp [abs_ne_zero.mpr ht_ne]
        · have hs_pos : 0 < s := lt_of_le_of_ne (le_of_not_gt hs_neg) (Ne.symm hs0)
          have hs_lt1 : s < 1 := lt_of_le_of_ne (le_of_not_gt hs_gt1) hs1
          have hev : hermiteStepC2Deriv =ᶠ[nhds s]
              fun z : ℝ => 30 * z ^ 2 - 60 * z ^ 3 + 30 * z ^ 4 := by
            filter_upwards [Ioo_mem_nhds hs_pos hs_lt1] with z hz
            unfold hermiteStepC2Deriv
            simp only [not_le.mpr hz.1, not_le.mpr hz.2, ↓reduceIte]; ring
          have hpoly_d : HasDerivAt (fun z : ℝ => 30 * z ^ 2 - 60 * z ^ 3 + 30 * z ^ 4)
              (60 * s * (1 - s) * (1 - 2 * s)) s := by
            have hd2 : HasDerivAt (fun z : ℝ => 30 * z ^ 2) (30 * (2 * s ^ 1)) s := by
              simpa using ((hasDerivAt_id s).pow 2).const_mul 30
            have hd3 : HasDerivAt (fun z : ℝ => 60 * z ^ 3) (60 * (3 * s ^ 2)) s := by
              simpa using ((hasDerivAt_id s).pow 3).const_mul 60
            have hd4 : HasDerivAt (fun z : ℝ => 30 * z ^ 4) (30 * (4 * s ^ 3)) s := by
              simpa using ((hasDerivAt_id s).pow 4).const_mul 30
            convert (hd2.sub hd3).add hd4 using 1; ring
          have hval : hermiteStepC2Deriv2 s = 60 * s * (1 - s) * (1 - 2 * s) := by
            unfold hermiteStepC2Deriv2
            simp [not_le.mpr hs_pos, not_le.mpr hs_lt1]
          rw [hval]
          exact hpoly_d.congr_of_eventuallyEq hev

lemma continuous_hermiteStepC2 : Continuous hermiteStepC2 :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_hermiteStepC2 s).continuousAt

lemma continuous_hermiteStepC2Deriv : Continuous hermiteStepC2Deriv :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_hermiteStepC2Deriv s).continuousAt

lemma continuous_hermiteStepC2Deriv2 : Continuous hermiteStepC2Deriv2 := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs_lt0 : s < 0
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) s).congr ?_
    filter_upwards [Iio_mem_nhds hs_lt0] with z (hz : z < 0)
    unfold hermiteStepC2Deriv2; simp [le_of_lt hz]
  · by_cases hs_gt1 : 1 < s
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) s).congr ?_
      filter_upwards [Ioi_mem_nhds hs_gt1] with z (hz : 1 < z)
      unfold hermiteStepC2Deriv2
      have hn0 : ¬ (z ≤ 0) := by linarith
      simp [hn0, le_of_lt hz]
    · by_cases hs0 : s = 0
      · subst hs0
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨min (1 / 2) (ε / 61), lt_min (by norm_num) (by positivity), ?_⟩
        intro z hz
        rw [Real.dist_eq, sub_zero] at hz
        have hval0 : hermiteStepC2Deriv2 0 = 0 := by unfold hermiteStepC2Deriv2; simp
        rw [Real.dist_eq, hval0, sub_zero]
        unfold hermiteStepC2Deriv2
        split_ifs with h0 h1
        · simpa using hε
        · exfalso; have := lt_of_lt_of_le hz (min_le_left _ _); rw [abs_lt] at this; linarith
        · have hz0 : 0 < z := lt_of_not_ge h0
          have hz_half : z < 1 / 2 := by
            have := lt_of_lt_of_le hz (min_le_left _ _); rwa [abs_of_pos hz0] at this
          have hz_eps : z < ε / 61 := by
            have := lt_of_lt_of_le hz (min_le_right _ _); rwa [abs_of_pos hz0] at this
          have h1z : |1 - z| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          have h12z : |1 - 2 * z| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          calc |60 * z * (1 - z) * (1 - 2 * z)|
              = 60 * z * (|1 - z| * |1 - 2 * z|) := by
                  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 60 * z)]; ring
            _ ≤ 60 * z * (1 * 1) := mul_le_mul_of_nonneg_left
                  (mul_le_mul h1z h12z (abs_nonneg _) zero_le_one) (by positivity)
            _ < 61 * (ε / 61) := by nlinarith
            _ = ε := by ring
      · by_cases hs1 : s = 1
        · subst hs1
          rw [Metric.continuousAt_iff]
          intro ε hε
          refine ⟨min (1 / 2) (ε / 61), lt_min (by norm_num) (by positivity), ?_⟩
          intro z hz
          rw [Real.dist_eq] at hz
          have hval1 : hermiteStepC2Deriv2 1 = 0 := by unfold hermiteStepC2Deriv2; norm_num
          rw [Real.dist_eq, hval1, sub_zero]
          unfold hermiteStepC2Deriv2
          split_ifs with h0 h1
          · simpa using hε
          · simpa using hε
          · have hz1 : z < 1 := lt_of_not_ge h1
            have h1z_pos : 0 < 1 - z := by linarith
            have h1z_half : 1 - z < 1 / 2 := by
              have := lt_of_lt_of_le hz (min_le_left _ _); rw [abs_lt] at this; linarith
            have h1z_eps : 1 - z < ε / 61 := by
              have := lt_of_lt_of_le hz (min_le_right _ _); rw [abs_lt] at this; linarith
            have hz_le1 : |z| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            have h12z : |1 - 2 * z| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            calc |60 * z * (1 - z) * (1 - 2 * z)|
                = 60 * (1 - z) * (|z| * |1 - 2 * z|) := by
                    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 60),
                        abs_of_pos h1z_pos]; ring
              _ ≤ 60 * (1 - z) * (1 * 1) := mul_le_mul_of_nonneg_left
                    (mul_le_mul hz_le1 h12z (abs_nonneg _) zero_le_one) (by positivity)
              _ < 61 * (ε / 61) := by nlinarith
              _ = ε := by ring
        · have hs_pos : 0 < s := lt_of_le_of_ne (le_of_not_gt hs_lt0) (Ne.symm hs0)
          have hs_lt1 : s < 1 := lt_of_le_of_ne (le_of_not_gt hs_gt1) hs1
          have hpoly_c : ContinuousAt (fun z : ℝ => 60 * z * (1 - z) * (1 - 2 * z)) s :=
            (by fun_prop : Continuous fun z : ℝ => 60 * z * (1 - z) * (1 - 2 * z)).continuousAt
          refine hpoly_c.congr ?_
          filter_upwards [Ioo_mem_nhds hs_pos hs_lt1] with z hz
          unfold hermiteStepC2Deriv2
          simp [not_le.mpr hz.1, not_le.mpr hz.2]

/-- Two-sided `C²` radial Carleman cutoff `χ_{a, t₂, b}(t) = H(t - a) · H((b - t) / (b - t₂))`:
equals `0` (with first derivative `0`) at `t = a` and `t = b`, equals `1` (with `χ' = χ'' = 0`)
on `[a + 1, t₂]`, and restricts all cutoff derivatives to `[a, a + 1] ∪ [t₂, b]`. -/
def twoSidedRadialCutoffC2 (a t₂ b t : ℝ) : ℝ :=
  hermiteStepC2 (t - a) * hermiteStepC2 ((b - t) / (b - t₂))

/-- First derivative `χ'_{a, t₂, b}(t)` of `twoSidedRadialCutoffC2`. -/
def twoSidedRadialCutoffC2Deriv (a t₂ b t : ℝ) : ℝ :=
  hermiteStepC2Deriv (t - a) * hermiteStepC2 ((b - t) / (b - t₂)) -
  (1 / (b - t₂)) * hermiteStepC2 (t - a) * hermiteStepC2Deriv ((b - t) / (b - t₂))

/-- Second derivative `χ''_{a, t₂, b}(t)` of `twoSidedRadialCutoffC2`. -/
def twoSidedRadialCutoffC2Deriv2 (a t₂ b t : ℝ) : ℝ :=
  hermiteStepC2Deriv2 (t - a) * hermiteStepC2 ((b - t) / (b - t₂)) -
  (2 / (b - t₂)) * hermiteStepC2Deriv (t - a) * hermiteStepC2Deriv ((b - t) / (b - t₂)) +
  (1 / (b - t₂) ^ 2) * hermiteStepC2 (t - a) * hermiteStepC2Deriv2 ((b - t) / (b - t₂))

lemma hasDerivAt_twoSidedRadialCutoffC2 {a t₂ b : ℝ} (htb : t₂ < b) (t : ℝ) :
    HasDerivAt (twoSidedRadialCutoffC2 a t₂ b) (twoSidedRadialCutoffC2Deriv a t₂ b t) t := by
  have hden_ne : b - t₂ ≠ 0 := sub_ne_zero.mpr htb.ne'
  have h1 : HasDerivAt (fun z : ℝ => hermiteStepC2 (z - a)) (hermiteStepC2Deriv (t - a)) t := by
    have hs : HasDerivAt (fun z : ℝ => z - a) 1 t := (hasDerivAt_id t).sub_const a
    simpa only [Function.comp_def, mul_one] using (hasDerivAt_hermiteStepC2 (t - a)).comp t hs
  have h2 : HasDerivAt (fun z : ℝ => hermiteStepC2 ((b - z) / (b - t₂)))
      (-(1 / (b - t₂)) * hermiteStepC2Deriv ((b - t) / (b - t₂))) t := by
    have hs : HasDerivAt (fun z : ℝ => (b - z) / (b - t₂)) ((-1) / (b - t₂)) t :=
      (((hasDerivAt_const t b).fun_sub (hasDerivAt_id t)).div_const (b - t₂)).congr_deriv (by ring)
    simpa only [Function.comp_def] using
      ((hasDerivAt_hermiteStepC2 ((b - t) / (b - t₂))).comp t hs).congr_deriv (by ring)
  unfold twoSidedRadialCutoffC2 twoSidedRadialCutoffC2Deriv
  exact (h1.fun_mul h2).congr_deriv (by field_simp [hden_ne]; ring)

lemma hasDerivAt_twoSidedRadialCutoffC2Deriv {a t₂ b : ℝ} (htb : t₂ < b) (t : ℝ) :
    HasDerivAt (twoSidedRadialCutoffC2Deriv a t₂ b) (twoSidedRadialCutoffC2Deriv2 a t₂ b t) t := by
  have hden_ne : b - t₂ ≠ 0 := sub_ne_zero.mpr htb.ne'
  have h1 : HasDerivAt (fun z : ℝ => hermiteStepC2 (z - a)) (hermiteStepC2Deriv (t - a)) t := by
    have hs : HasDerivAt (fun z : ℝ => z - a) 1 t := (hasDerivAt_id t).sub_const a
    simpa only [Function.comp_def, mul_one] using (hasDerivAt_hermiteStepC2 (t - a)).comp t hs
  have h1' : HasDerivAt (fun z : ℝ => hermiteStepC2Deriv (z - a)) (hermiteStepC2Deriv2 (t - a)) t := by
    have hs : HasDerivAt (fun z : ℝ => z - a) 1 t := (hasDerivAt_id t).sub_const a
    simpa only [Function.comp_def, mul_one] using (hasDerivAt_hermiteStepC2Deriv (t - a)).comp t hs
  have h2 : HasDerivAt (fun z : ℝ => hermiteStepC2 ((b - z) / (b - t₂)))
      (-(1 / (b - t₂)) * hermiteStepC2Deriv ((b - t) / (b - t₂))) t := by
    have hs : HasDerivAt (fun z : ℝ => (b - z) / (b - t₂)) ((-1) / (b - t₂)) t :=
      (((hasDerivAt_const t b).fun_sub (hasDerivAt_id t)).div_const (b - t₂)).congr_deriv (by ring)
    simpa only [Function.comp_def] using
      ((hasDerivAt_hermiteStepC2 ((b - t) / (b - t₂))).comp t hs).congr_deriv (by ring)
  have h2' : HasDerivAt (fun z : ℝ => hermiteStepC2Deriv ((b - z) / (b - t₂)))
      (-(1 / (b - t₂)) * hermiteStepC2Deriv2 ((b - t) / (b - t₂))) t := by
    have hs : HasDerivAt (fun z : ℝ => (b - z) / (b - t₂)) ((-1) / (b - t₂)) t :=
      (((hasDerivAt_const t b).fun_sub (hasDerivAt_id t)).div_const (b - t₂)).congr_deriv (by ring)
    simpa only [Function.comp_def] using
      ((hasDerivAt_hermiteStepC2Deriv ((b - t) / (b - t₂))).comp t hs).congr_deriv (by ring)
  unfold twoSidedRadialCutoffC2Deriv twoSidedRadialCutoffC2Deriv2
  have hp1 := h1'.fun_mul h2
  have hp2 := (h1.const_mul (1 / (b - t₂))).fun_mul h2'
  exact (hp1.fun_sub hp2).congr_deriv (by field_simp [hden_ne]; ring)

lemma continuous_twoSidedRadialCutoffC2 (a t₂ b : ℝ) :
    Continuous (twoSidedRadialCutoffC2 a t₂ b) := by
  unfold twoSidedRadialCutoffC2
  exact (continuous_hermiteStepC2.comp (continuous_id.sub continuous_const)).mul
    (continuous_hermiteStepC2.comp ((continuous_const.sub continuous_id).div_const _))

lemma continuous_twoSidedRadialCutoffC2Deriv (a t₂ b : ℝ) :
    Continuous (twoSidedRadialCutoffC2Deriv a t₂ b) := by
  unfold twoSidedRadialCutoffC2Deriv
  exact ((continuous_hermiteStepC2Deriv.comp (continuous_id.sub continuous_const)).mul
    (continuous_hermiteStepC2.comp ((continuous_const.sub continuous_id).div_const _))).sub
    ((continuous_const.mul (continuous_hermiteStepC2.comp (continuous_id.sub continuous_const))).mul
      (continuous_hermiteStepC2Deriv.comp ((continuous_const.sub continuous_id).div_const _)))

lemma continuous_twoSidedRadialCutoffC2Deriv2 (a t₂ b : ℝ) :
    Continuous (twoSidedRadialCutoffC2Deriv2 a t₂ b) := by
  unfold twoSidedRadialCutoffC2Deriv2
  exact (((continuous_hermiteStepC2Deriv2.comp (continuous_id.sub continuous_const)).mul
    (continuous_hermiteStepC2.comp ((continuous_const.sub continuous_id).div_const _))).sub
    ((continuous_const.mul (continuous_hermiteStepC2Deriv.comp (continuous_id.sub continuous_const))).mul
      (continuous_hermiteStepC2Deriv.comp ((continuous_const.sub continuous_id).div_const _)))).add
    ((continuous_const.mul (continuous_hermiteStepC2.comp (continuous_id.sub continuous_const))).mul
      (continuous_hermiteStepC2Deriv2.comp ((continuous_const.sub continuous_id).div_const _)))

lemma twoSidedRadialCutoffC2_properties {a t₂ b : ℝ} (htb : t₂ < b) :
    twoSidedRadialCutoffC2 a t₂ b a = 0 ∧
    twoSidedRadialCutoffC2Deriv a t₂ b a = 0 ∧
    twoSidedRadialCutoffC2 a t₂ b b = 0 ∧
    twoSidedRadialCutoffC2Deriv a t₂ b b = 0 ∧
    (∀ t : ℝ, 0 ≤ twoSidedRadialCutoffC2 a t₂ b t ∧ twoSidedRadialCutoffC2 a t₂ b t ≤ 1) ∧
    (∀ t ∈ Icc (a + 1) t₂,
      twoSidedRadialCutoffC2 a t₂ b t = 1 ∧
      twoSidedRadialCutoffC2Deriv a t₂ b t = 0 ∧
      twoSidedRadialCutoffC2Deriv2 a t₂ b t = 0) ∧
    (∀ t : ℝ,
      |twoSidedRadialCutoffC2Deriv a t₂ b t| ≤ 2 + 2 / (b - t₂) ∧
      |twoSidedRadialCutoffC2Deriv2 a t₂ b t| ≤
        16 + 8 / (b - t₂) + 16 / (b - t₂) ^ 2) := by
  have hden_pos : 0 < b - t₂ := sub_pos.mpr htb
  have hH0 : hermiteStepC2 0 = 0 := by unfold hermiteStepC2; simp
  have hHD0 : hermiteStepC2Deriv 0 = 0 := by unfold hermiteStepC2Deriv; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold twoSidedRadialCutoffC2; rw [sub_self, hH0, zero_mul]
  · unfold twoSidedRadialCutoffC2Deriv; rw [sub_self, hH0, hHD0]; ring
  · unfold twoSidedRadialCutoffC2; rw [sub_self, zero_div, hH0, mul_zero]
  · unfold twoSidedRadialCutoffC2Deriv; rw [sub_self, zero_div, hH0, hHD0]; ring
  · intro t
    unfold twoSidedRadialCutoffC2
    have hb1 := hermiteStepC2_bounds (t - a)
    have hb2 := hermiteStepC2_bounds ((b - t) / (b - t₂))
    exact ⟨mul_nonneg hb1.1 hb2.1, by nlinarith [hb1.1, hb1.2.1, hb2.1, hb2.2.1]⟩
  · intro t ht
    have hge1_1 : 1 ≤ t - a := by linarith [ht.1]
    have hge1_2 : 1 ≤ (b - t) / (b - t₂) := by
      rw [one_le_div hden_pos]; linarith [ht.2]
    have hn0_1 : ¬ (t - a ≤ 0) := by linarith
    have hn0_2 : ¬ ((b - t) / (b - t₂) ≤ 0) := by linarith
    have hv1 : hermiteStepC2 (t - a) = 1 := by unfold hermiteStepC2; simp [hn0_1, hge1_1]
    have hv2 : hermiteStepC2 ((b - t) / (b - t₂)) = 1 := by
      unfold hermiteStepC2; simp [hn0_2, hge1_2]
    have hd1 : hermiteStepC2Deriv (t - a) = 0 := by unfold hermiteStepC2Deriv; simp [hn0_1, hge1_1]
    have hd2 : hermiteStepC2Deriv ((b - t) / (b - t₂)) = 0 := by
      unfold hermiteStepC2Deriv; simp [hn0_2, hge1_2]
    have hdd1 : hermiteStepC2Deriv2 (t - a) = 0 := by
      unfold hermiteStepC2Deriv2; simp [hn0_1, hge1_1]
    have hdd2 : hermiteStepC2Deriv2 ((b - t) / (b - t₂)) = 0 := by
      unfold hermiteStepC2Deriv2; simp [hn0_2, hge1_2]
    refine ⟨by unfold twoSidedRadialCutoffC2; rw [hv1, hv2]; ring,
            by unfold twoSidedRadialCutoffC2Deriv; rw [hd1, hd2]; ring,
            by unfold twoSidedRadialCutoffC2Deriv2; rw [hdd1, hd1, hd2, hdd2]; ring⟩
  · intro t
    have hb1 := hermiteStepC2_bounds (t - a)
    have hb2 := hermiteStepC2_bounds ((b - t) / (b - t₂))
    have habs_H1 : |hermiteStepC2 (t - a)| ≤ 1 := by
      rw [abs_of_nonneg hb1.1]; exact hb1.2.1
    have habs_H2 : |hermiteStepC2 ((b - t) / (b - t₂))| ≤ 1 := by
      rw [abs_of_nonneg hb2.1]; exact hb2.2.1
    refine ⟨?_, ?_⟩
    · unfold twoSidedRadialCutoffC2Deriv
      calc |hermiteStepC2Deriv (t - a) * hermiteStepC2 ((b - t) / (b - t₂)) -
              (1 / (b - t₂)) * hermiteStepC2 (t - a) * hermiteStepC2Deriv ((b - t) / (b - t₂))|
          ≤ |hermiteStepC2Deriv (t - a) * hermiteStepC2 ((b - t) / (b - t₂))| +
            |(1 / (b - t₂)) * hermiteStepC2 (t - a) * hermiteStepC2Deriv ((b - t) / (b - t₂))| :=
              abs_sub _ _
        _ = |hermiteStepC2Deriv (t - a)| * |hermiteStepC2 ((b - t) / (b - t₂))| +
            (1 / (b - t₂)) * |hermiteStepC2 (t - a)| * |hermiteStepC2Deriv ((b - t) / (b - t₂))| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hden_pos)]
        _ ≤ 2 * 1 + (1 / (b - t₂)) * 1 * 2 := add_le_add
              (mul_le_mul hb1.2.2.1 habs_H2 (abs_nonneg _) (by norm_num))
              (mul_le_mul (mul_le_mul_of_nonneg_left habs_H1 (by positivity))
                hb2.2.2.1 (abs_nonneg _) (by positivity))
        _ = 2 + 2 / (b - t₂) := by ring
    · unfold twoSidedRadialCutoffC2Deriv2
      have htri : ∀ x y z : ℝ, |x - y + z| ≤ |x| + |y| + |z| := fun x y z =>
        (abs_add_le (x - y) z).trans (add_le_add_left (abs_sub x y) _)
      calc |hermiteStepC2Deriv2 (t - a) * hermiteStepC2 ((b - t) / (b - t₂)) -
              (2 / (b - t₂)) * hermiteStepC2Deriv (t - a) *
                hermiteStepC2Deriv ((b - t) / (b - t₂)) +
              (1 / (b - t₂) ^ 2) * hermiteStepC2 (t - a) *
                hermiteStepC2Deriv2 ((b - t) / (b - t₂))|
          ≤ |hermiteStepC2Deriv2 (t - a)| * |hermiteStepC2 ((b - t) / (b - t₂))| +
            (2 / (b - t₂)) * |hermiteStepC2Deriv (t - a)| *
              |hermiteStepC2Deriv ((b - t) / (b - t₂))| +
            (1 / (b - t₂) ^ 2) * |hermiteStepC2 (t - a)| *
              |hermiteStepC2Deriv2 ((b - t) / (b - t₂))| := by
              refine (htri _ _ _).trans_eq ?_
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
                  abs_of_pos (div_pos (by norm_num) hden_pos),
                  abs_of_pos (div_pos (by norm_num) (pow_pos hden_pos 2))]
        _ ≤ 16 * 1 + (2 / (b - t₂)) * 2 * 2 + (1 / (b - t₂) ^ 2) * 1 * 16 := add_le_add
              (add_le_add
                (mul_le_mul hb1.2.2.2 habs_H2 (abs_nonneg _) (by norm_num))
                (mul_le_mul (mul_le_mul_of_nonneg_left hb1.2.2.1 (by positivity))
                  hb2.2.2.1 (abs_nonneg _) (by positivity)))
              (mul_le_mul (mul_le_mul_of_nonneg_left habs_H1 (by positivity))
                hb2.2.2.2 (abs_nonneg _) (by positivity))
        _ = 16 + 8 / (b - t₂) + 16 / (b - t₂) ^ 2 := by ring

/-- Un-cutoff `C²` zero-`S¹`-mean 3D wave profile on `ℝ × [-1, 1] × [0, 2π]` (with **no** radial
boundary vanishing imposed). -/
structure UncutoffZeroMeanWaveProfile3D where
  w : ℝ → ℝ → ℝ → ℝ
  wt : ℝ → ℝ → ℝ → ℝ
  wy : ℝ → ℝ → ℝ → ℝ
  wp : ℝ → ℝ → ℝ → ℝ
  wtt : ℝ → ℝ → ℝ → ℝ
  wty : ℝ → ℝ → ℝ → ℝ
  wtp : ℝ → ℝ → ℝ → ℝ
  wyy : ℝ → ℝ → ℝ → ℝ
  wyp : ℝ → ℝ → ℝ → ℝ
  wpp : ℝ → ℝ → ℝ → ℝ
  cont_w : Continuous fun p : ℝ × ℝ × ℝ => w p.1 p.2.1 p.2.2
  cont_wt : Continuous fun p : ℝ × ℝ × ℝ => wt p.1 p.2.1 p.2.2
  cont_wy : Continuous fun p : ℝ × ℝ × ℝ => wy p.1 p.2.1 p.2.2
  cont_wp : Continuous fun p : ℝ × ℝ × ℝ => wp p.1 p.2.1 p.2.2
  cont_wtt : Continuous fun p : ℝ × ℝ × ℝ => wtt p.1 p.2.1 p.2.2
  cont_wty : Continuous fun p : ℝ × ℝ × ℝ => wty p.1 p.2.1 p.2.2
  cont_wtp : Continuous fun p : ℝ × ℝ × ℝ => wtp p.1 p.2.1 p.2.2
  cont_wyy : Continuous fun p : ℝ × ℝ × ℝ => wyy p.1 p.2.1 p.2.2
  cont_wyp : Continuous fun p : ℝ × ℝ × ℝ => wyp p.1 p.2.1 p.2.2
  cont_wpp : Continuous fun p : ℝ × ℝ × ℝ => wpp p.1 p.2.1 p.2.2
  deriv_w_t : ∀ t y φ, HasDerivAt (fun z => w z y φ) (wt t y φ) t
  deriv_w_y : ∀ t y φ, HasDerivAt (fun z => w t z φ) (wy t y φ) y
  deriv_w_p : ∀ t y φ, HasDerivAt (fun z => w t y z) (wp t y φ) φ
  deriv_wt_t : ∀ t y φ, HasDerivAt (fun z => wt z y φ) (wtt t y φ) t
  deriv_wt_y : ∀ t y φ, HasDerivAt (fun z => wt t z φ) (wty t y φ) y
  deriv_wt_p : ∀ t y φ, HasDerivAt (fun z => wt t y z) (wtp t y φ) φ
  deriv_wy_t : ∀ t y φ, HasDerivAt (fun z => wy z y φ) (wty t y φ) t
  deriv_wy_y : ∀ t y φ, HasDerivAt (fun z => wy t z φ) (wyy t y φ) y
  deriv_wy_p : ∀ t y φ, HasDerivAt (fun z => wy t y z) (wyp t y φ) φ
  deriv_wp_t : ∀ t y φ, HasDerivAt (fun z => wp z y φ) (wtp t y φ) t
  deriv_wp_y : ∀ t y φ, HasDerivAt (fun z => wp t z φ) (wyp t y φ) y
  deriv_wp_p : ∀ t y φ, HasDerivAt (fun z => wp t y z) (wpp t y φ) φ
  per_w : ∀ t y, w t y (2 * Real.pi) = w t y 0
  per_wt : ∀ t y, wt t y (2 * Real.pi) = wt t y 0
  per_wy : ∀ t y, wy t y (2 * Real.pi) = wy t y 0
  per_wp : ∀ t y, wp t y (2 * Real.pi) = wp t y 0
  zero_mean : ∀ t : ℝ, ∀ y ∈ Icc (-1 : ℝ) 1,
    ∫ φ in (0 : ℝ)..(2 * Real.pi), w t y φ = 0

/-- Un-cutoff `C¹` 3D radial transport profile on `ℝ × [-1, 1] × [0, 2π]` (with **no** radial
boundary vanishing imposed). -/
structure UncutoffTransportProfile3D where
  u : ℝ → ℝ → ℝ → ℝ
  ut : ℝ → ℝ → ℝ → ℝ
  cont_u : Continuous fun p : ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2
  cont_ut : Continuous fun p : ℝ × ℝ × ℝ => ut p.1 p.2.1 p.2.2
  deriv_u_t : ∀ t y φ, HasDerivAt (fun z => u z y φ) (ut t y φ) t

/-- Physical un-conjugated principal wave operator
`(∂_t² w + 2 β(t) ∂_t ∂_φ w - 2 y ∂_y w + (1 - y²) ∂_y² w + wp(y) ∂_φ² w)(t, y, φ)`. -/
def physicalSingularWaveOp3D (W : UncutoffZeroMeanWaveProfile3D)
    (wp_fn : ℝ → ℝ) (σ_side Ω_rot k t y φ : ℝ) : ℝ :=
  W.wtt t y φ + 2 * twoSidedAxialDrift σ_side Ω_rot k t * W.wtp t y φ +
    (-2 * y * W.wy t y φ + (1 - y ^ 2) * W.wyy t y φ + wp_fn y * W.wpp t y φ)

/-- Constructs a compactly cut-off Carleman-weighted `C1TransportProfile3D a b`
`u_cut(t, y, φ) = e^{-τ ψ(t)} χ_{a, t₂, b}(t) u(t, y, φ)` from an `UncutoffTransportProfile3D`
(`0 sorry`). -/
def mkWeightedCutoffTransportProfile3D (U : UncutoffTransportProfile3D)
    (a : ℝ) {t₂ b : ℝ} (htb : t₂ < b) (τ : ℝ) : C1TransportProfile3D a b :=
  let E : ℝ → ℝ := fun t => Real.exp (-τ * carlemanWeightPsi t)
  let χ : ℝ → ℝ := twoSidedRadialCutoffC2 a t₂ b
  let χ' : ℝ → ℝ := twoSidedRadialCutoffC2Deriv a t₂ b
  let A : ℝ → ℝ := fun t => E t * χ t
  let A' : ℝ → ℝ := fun t => E t * (-τ * carlemanWeightQ t * χ t + χ' t)
  have hE_d : ∀ t : ℝ, HasDerivAt E (E t * (-τ * carlemanWeightQ t)) t := fun t => by
    have hp := (hasDerivAt_carlemanWeightPsi t).const_mul (-τ)
    simpa [E, mul_assoc] using hp.exp
  have hA_d : ∀ t : ℝ, HasDerivAt A (A' t) t := fun t => by
    convert (hE_d t).fun_mul (hasDerivAt_twoSidedRadialCutoffC2 htb t) using 1
    dsimp [A', E, χ, χ']; ring
  have hE_c : Continuous E :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_carlemanWeightPsi t).continuousAt))
  have hQ_c : Continuous carlemanWeightQ :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_carlemanWeightQ t).continuousAt
  have hA_c : Continuous A := hE_c.mul (continuous_twoSidedRadialCutoffC2 a t₂ b)
  have hA'_c : Continuous A' := hE_c.mul
    (((continuous_const.mul hQ_c).mul (continuous_twoSidedRadialCutoffC2 a t₂ b)).add
      (continuous_twoSidedRadialCutoffC2Deriv a t₂ b))
  have hprops := twoSidedRadialCutoffC2_properties (a := a) htb
  { u := fun t y φ => A t * U.u t y φ
    ut := fun t y φ => A' t * U.u t y φ + A t * U.ut t y φ
    cont_u := (hA_c.comp continuous_fst).mul U.cont_u
    cont_ut := ((hA'_c.comp continuous_fst).mul U.cont_u).add
      ((hA_c.comp continuous_fst).mul U.cont_ut)
    deriv_u_t := fun t y φ => (hA_d t).fun_mul (U.deriv_u_t t y φ)
    bdry_a := fun y φ => by dsimp [A, χ]; rw [hprops.1, mul_zero, zero_mul]
    bdry_b := fun y φ => by dsimp [A, χ]; rw [hprops.2.2.1, mul_zero, zero_mul] }

/-- Exact Carleman conjugation identity for `mkWeightedCutoffTransportProfile3D` (`0 sorry`):
`u_cut_t + τ q u_cut = e^{-τ ψ(t)} (χ(t) u_t + χ'(t) u)`. -/
lemma mkWeightedCutoffTransportProfile3D_conj_eq
    (U : UncutoffTransportProfile3D) (a : ℝ) {t₂ b : ℝ} (htb : t₂ < b) (τ t y φ : ℝ) :
    (mkWeightedCutoffTransportProfile3D U a htb τ).ut t y φ +
      τ * carlemanWeightQ t * (mkWeightedCutoffTransportProfile3D U a htb τ).u t y φ =
    Real.exp (-τ * carlemanWeightPsi t) *
      (twoSidedRadialCutoffC2 a t₂ b t * U.ut t y φ +
       twoSidedRadialCutoffC2Deriv a t₂ b t * U.u t y φ) := by
  dsimp [mkWeightedCutoffTransportProfile3D]
  ring

/-- Constructs a compactly cut-off Carleman-weighted `C2ZeroMeanWaveProfile3D a b`
`v_cut(t, y, φ) = e^{-τ ψ(t)} χ_{a, t₂, b}(t) w(t, y, φ)` from an `UncutoffZeroMeanWaveProfile3D`
(`0 sorry`). -/
def mkWeightedCutoffWaveProfile3D (W : UncutoffZeroMeanWaveProfile3D)
    (a : ℝ) {t₂ b : ℝ} (htb : t₂ < b) (τ : ℝ) : C2ZeroMeanWaveProfile3D a b :=
  let E : ℝ → ℝ := fun t => Real.exp (-τ * carlemanWeightPsi t)
  let χ : ℝ → ℝ := twoSidedRadialCutoffC2 a t₂ b
  let χ' : ℝ → ℝ := twoSidedRadialCutoffC2Deriv a t₂ b
  let χ'' : ℝ → ℝ := twoSidedRadialCutoffC2Deriv2 a t₂ b
  let q : ℝ → ℝ := carlemanWeightQ
  let qp : ℝ → ℝ := carlemanWeightQp
  let A : ℝ → ℝ := fun t => E t * χ t
  let A' : ℝ → ℝ := fun t => E t * (-τ * q t * χ t + χ' t)
  let A'' : ℝ → ℝ := fun t =>
    E t * ((τ ^ 2 * (q t) ^ 2 - τ * qp t) * χ t - 2 * τ * q t * χ' t + χ'' t)
  have hE_d : ∀ t : ℝ, HasDerivAt E (E t * (-τ * q t)) t := fun t => by
    have hp := (hasDerivAt_carlemanWeightPsi t).const_mul (-τ)
    simpa [E, q, mul_assoc] using hp.exp
  have hA_d : ∀ t : ℝ, HasDerivAt A (A' t) t := fun t => by
    convert (hE_d t).fun_mul (hasDerivAt_twoSidedRadialCutoffC2 htb t) using 1
    dsimp [A', E, χ, χ', q]; ring
  have hA'_d : ∀ t : ℝ, HasDerivAt A' (A'' t) t := fun t => by
    have hinner : HasDerivAt (fun z => -τ * q z * χ z + χ' z)
        ((-τ * qp t * χ t + (-τ * q t) * χ' t) + χ'' t) t :=
      (((hasDerivAt_carlemanWeightQ t).const_mul (-τ)).fun_mul
        (hasDerivAt_twoSidedRadialCutoffC2 htb t)).fun_add
        (hasDerivAt_twoSidedRadialCutoffC2Deriv htb t)
    convert (hE_d t).fun_mul hinner using 1
    dsimp [A'', E, χ, χ', χ'', q, qp]; ring
  have hE_c : Continuous E :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_carlemanWeightPsi t).continuousAt))
  have hQ_c : Continuous q :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_carlemanWeightQ t).continuousAt
  have hQp_c : Continuous qp :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_carlemanWeightQp t).continuousAt
  have hχ_c := continuous_twoSidedRadialCutoffC2 a t₂ b
  have hχ'_c := continuous_twoSidedRadialCutoffC2Deriv a t₂ b
  have hχ''_c := continuous_twoSidedRadialCutoffC2Deriv2 a t₂ b
  have hA_c : Continuous A := hE_c.mul hχ_c
  have hA'_c : Continuous A' := hE_c.mul (((continuous_const.mul hQ_c).mul hχ_c).add hχ'_c)
  have hA''_c : Continuous A'' := hE_c.mul
    (((((continuous_const.mul (hQ_c.pow 2)).sub (continuous_const.mul hQp_c)).mul hχ_c).sub
      ((continuous_const.mul hQ_c).mul hχ'_c)).add hχ''_c)
  have hprops := twoSidedRadialCutoffC2_properties (a := a) htb
  have hAa0 : A a = 0 := by dsimp [A, χ]; rw [hprops.1, mul_zero]
  have hA'a0 : A' a = 0 := by dsimp [A', χ, χ']; rw [hprops.1, hprops.2.1]; ring
  have hAb0 : A b = 0 := by dsimp [A, χ]; rw [hprops.2.2.1, mul_zero]
  have hA'b0 : A' b = 0 := by dsimp [A', χ, χ']; rw [hprops.2.2.1, hprops.2.2.2.1]; ring
  { v := fun t y φ => A t * W.w t y φ
    vt := fun t y φ => A' t * W.w t y φ + A t * W.wt t y φ
    vy := fun t y φ => A t * W.wy t y φ
    vp := fun t y φ => A t * W.wp t y φ
    vtt := fun t y φ => A'' t * W.w t y φ + 2 * A' t * W.wt t y φ + A t * W.wtt t y φ
    vty := fun t y φ => A' t * W.wy t y φ + A t * W.wty t y φ
    vtp := fun t y φ => A' t * W.wp t y φ + A t * W.wtp t y φ
    vyy := fun t y φ => A t * W.wyy t y φ
    vyp := fun t y φ => A t * W.wyp t y φ
    vpp := fun t y φ => A t * W.wpp t y φ
    cont_v := (hA_c.comp continuous_fst).mul W.cont_w
    cont_vt := ((hA'_c.comp continuous_fst).mul W.cont_w).add ((hA_c.comp continuous_fst).mul W.cont_wt)
    cont_vy := (hA_c.comp continuous_fst).mul W.cont_wy
    cont_vp := (hA_c.comp continuous_fst).mul W.cont_wp
    cont_vtt := (((hA''_c.comp continuous_fst).mul W.cont_w).add
      ((continuous_const.mul (hA'_c.comp continuous_fst)).mul W.cont_wt)).add
      ((hA_c.comp continuous_fst).mul W.cont_wtt)
    cont_vty := ((hA'_c.comp continuous_fst).mul W.cont_wy).add ((hA_c.comp continuous_fst).mul W.cont_wty)
    cont_vtp := ((hA'_c.comp continuous_fst).mul W.cont_wp).add ((hA_c.comp continuous_fst).mul W.cont_wtp)
    cont_vyy := (hA_c.comp continuous_fst).mul W.cont_wyy
    cont_vyp := (hA_c.comp continuous_fst).mul W.cont_wyp
    cont_vpp := (hA_c.comp continuous_fst).mul W.cont_wpp
    deriv_v_t := fun t y φ => (hA_d t).fun_mul (W.deriv_w_t t y φ)
    deriv_v_y := fun t y φ => (W.deriv_w_y t y φ).const_mul (A t)
    deriv_v_p := fun t y φ => (W.deriv_w_p t y φ).const_mul (A t)
    deriv_vt_t := fun t y φ => by
      convert ((hA'_d t).fun_mul (W.deriv_w_t t y φ)).fun_add ((hA_d t).fun_mul (W.deriv_wt_t t y φ)) using 1
      ring
    deriv_vt_y := fun t y φ =>
      ((W.deriv_w_y t y φ).const_mul (A' t)).fun_add ((W.deriv_wt_y t y φ).const_mul (A t))
    deriv_vt_p := fun t y φ =>
      ((W.deriv_w_p t y φ).const_mul (A' t)).fun_add ((W.deriv_wt_p t y φ).const_mul (A t))
    deriv_vy_t := fun t y φ => (hA_d t).fun_mul (W.deriv_wy_t t y φ)
    deriv_vy_y := fun t y φ => (W.deriv_wy_y t y φ).const_mul (A t)
    deriv_vy_p := fun t y φ => (W.deriv_wy_p t y φ).const_mul (A t)
    deriv_vp_t := fun t y φ => (hA_d t).fun_mul (W.deriv_wp_t t y φ)
    deriv_vp_y := fun t y φ => (W.deriv_wp_y t y φ).const_mul (A t)
    deriv_vp_p := fun t y φ => (W.deriv_wp_p t y φ).const_mul (A t)
    bdry_a := fun y φ => by simp [hAa0, hA'a0]
    bdry_b := fun y φ => by simp [hAb0, hA'b0]
    per_v := fun t y => by rw [W.per_w t y]
    per_vt := fun t y => by rw [W.per_w t y, W.per_wt t y]
    per_vy := fun t y => by rw [W.per_wy t y]
    per_vp := fun t y => by rw [W.per_wp t y]
    zero_mean := fun t _ y hy => by
      rw [intervalIntegral.integral_const_mul, W.zero_mean t y hy, mul_zero] }

/-- **Exact `τ`-Free Carleman Conjugation Identities for `mkWeightedCutoffWaveProfile3D` (`0 sorry`)**:
Both `collarWaveDt + τ q v` and `conjugatedSingularWaveOp3D` commute cleanly with `e^{-τ ψ(t)}`,
producing `τ`-independent radial cutoff commutators supported strictly in `[a, a + 1] ∪ [t₂, b]`. -/
theorem mkWeightedCutoffWaveProfile3D_conj_eq
    (W : UncutoffZeroMeanWaveProfile3D) (wp_fn : ℝ → ℝ)
    (a : ℝ) {t₂ b : ℝ} (htb : t₂ < b) (σ_side Ω_rot k τ t y φ : ℝ) :
    (collarWaveDt (mkWeightedCutoffWaveProfile3D W a htb τ) σ_side Ω_rot k t y φ +
       τ * carlemanWeightQ t * (mkWeightedCutoffWaveProfile3D W a htb τ).v t y φ =
     Real.exp (-τ * carlemanWeightPsi t) *
       (twoSidedRadialCutoffC2 a t₂ b t *
          (W.wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * W.wp t y φ) +
        twoSidedRadialCutoffC2Deriv a t₂ b t * W.w t y φ)) ∧
    (conjugatedSingularWaveOp3D (mkWeightedCutoffWaveProfile3D W a htb τ)
       wp_fn σ_side Ω_rot k τ t y φ =
     Real.exp (-τ * carlemanWeightPsi t) *
       (twoSidedRadialCutoffC2 a t₂ b t *
          physicalSingularWaveOp3D W wp_fn σ_side Ω_rot k t y φ +
        2 * twoSidedRadialCutoffC2Deriv a t₂ b t *
          (W.wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * W.wp t y φ) +
        twoSidedRadialCutoffC2Deriv2 a t₂ b t * W.w t y φ)) := by
  refine ⟨?_, ?_⟩
  · unfold collarWaveDt; dsimp [mkWeightedCutoffWaveProfile3D]; ring
  · unfold conjugatedSingularWaveOp3D physicalSingularWaveOp3D
    dsimp [mkWeightedCutoffWaveProfile3D]; ring

/-- Pointwise vanishing on `[a, b]` of a continuous nonnegative function whose interval integral
vanishes (`0 sorry`). -/
private lemma eq_zero_on_Icc_of_integral_eq_zero {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hint : ∫ x in a..b, f x = 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  intro x₀ hx₀
  by_contra hne
  have hpos : 0 < f x₀ := lt_of_le_of_ne (hf_nn x₀ hx₀) (Ne.symm hne)
  rcases Metric.continuous_iff.mp hf_cont x₀ (f x₀ / 2) (by linarith) with ⟨δ, hδ_pos, hball⟩
  let c : ℝ := max a (x₀ - δ / 2)
  let d : ℝ := min b (x₀ + δ / 2)
  have hac : a ≤ c := le_max_left _ _
  have hdb : d ≤ b := min_le_left _ _
  have hcd : c < d := by
    dsimp [c, d]
    rw [lt_min_iff, max_lt_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [hx₀.2]⟩, ⟨by linarith [hx₀.1], by linarith⟩⟩
  have hint_f : ∀ u v : ℝ, IntervalIntegrable f volume u v :=
    fun u v => hf_cont.intervalIntegrable u v
  have hsplit :
      (∫ x in a..b, f x) =
        (∫ x in a..c, f x) + (∫ x in c..d, f x) + (∫ x in d..b, f x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_f a d) (hint_f d b),
        ← intervalIntegral.integral_add_adjacent_intervals (hint_f a c) (hint_f c d)]
  have h1 : 0 ≤ ∫ x in a..c, f x :=
    intervalIntegral.integral_nonneg hac fun x hx =>
      hf_nn x ⟨hx.1, le_trans hx.2 (le_trans hcd.le hdb)⟩
  have h3 : 0 ≤ ∫ x in d..b, f x :=
    intervalIntegral.integral_nonneg hdb fun x hx =>
      hf_nn x ⟨le_trans hac (le_trans hcd.le hx.1), hx.2⟩
  have h2 : (d - c) * (f x₀ / 2) ≤ ∫ x in c..d, f x := by
    have hconst : (d - c) * (f x₀ / 2) = ∫ _x in c..d, (f x₀ / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst]
    apply integral_mono_on hcd.le intervalIntegrable_const (hint_f c d)
    intro x hx
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have hc1 : x₀ - δ / 2 ≤ c := le_max_right _ _
      have hd1 : d ≤ x₀ + δ / 2 := min_le_right _ _
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hfd := hball x hdist
    rw [Real.dist_eq, abs_lt] at hfd
    linarith [hfd.1]
  have h2_pos : 0 < (d - c) * (f x₀ / 2) := mul_pos (by linarith) (by linarith)
  linarith

/-- Pointwise vanishing on `[-1, 1] × [0, 2π]` of a continuous function whose squared integral
over `[-1, 1] × [0, 2π]` vanishes (`0 sorry`). -/
private lemma eq_zero_on_rect_of_double_integral_sq_eq_zero {g : ℝ → ℝ → ℝ}
    (hg_cont : Continuous fun p : ℝ × ℝ => g p.1 p.2)
    (hint0 : (∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), (g y φ) ^ 2) = 0) :
    ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), g y φ = 0 := by
  have hg2_cont : Continuous (Function.uncurry fun y φ => (g y φ) ^ 2) := hg_cont.pow 2
  let Fy : ℝ → ℝ := fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), (g y φ) ^ 2
  have hFy_cont : Continuous Fy :=
    continuous_parametric_intervalIntegral_of_continuous' hg2_cont 0 (2 * Real.pi)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hFy_nn : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ Fy y := fun y _ =>
    intervalIntegral.integral_nonneg h2pi_pos.le fun φ _ => sq_nonneg (g y φ)
  have hFy_zero := eq_zero_on_Icc_of_integral_eq_zero (by norm_num : (-1 : ℝ) < 1)
    hFy_cont hFy_nn hint0
  intro y hy φ hφ
  have hgφ_cont : Continuous fun z => (g y z) ^ 2 :=
    (hg_cont.comp (continuous_const.prodMk continuous_id)).pow 2
  have hsq0 := eq_zero_on_Icc_of_integral_eq_zero h2pi_pos hgφ_cont
    (fun z _ => sq_nonneg _) (hFy_zero y hy) φ hφ
  exact sq_eq_zero_iff.mp hsq0

/-- Total un-cutoff physical 1-jet energy density on `ℝ × [-1, 1] × [0, 2π]` for a coupled
3D singular wave–transport system (`0 sorry`). -/
def uncutoffSystemJetDensity3D {NW NU : ℕ}
    (W : Fin NW → UncutoffZeroMeanWaveProfile3D)
    (U : Fin NU → UncutoffTransportProfile3D)
    (wp : ℝ → ℝ) (σ_side Ω_rot k t y φ : ℝ) : ℝ :=
  (∑ j : Fin NU, ((U j).u t y φ) ^ 2) +
  (∑ i : Fin NW,
    (((W i).w t y φ) ^ 2 +
     ((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) ^ 2 +
     Ω_rot ^ 2 * Real.exp (-2 * t) * ((W i).wp t y φ) ^ 2 +
     (1 - y ^ 2) * ((W i).wy t y φ) ^ 2 +
     wp y * ((W i).wp t y φ) ^ 2))

lemma continuous_uncutoffSystemJetDensity3D {NW NU : ℕ}
    (W : Fin NW → UncutoffZeroMeanWaveProfile3D)
    (U : Fin NU → UncutoffTransportProfile3D)
    {wp : ℝ → ℝ} (hwp_cont : Continuous wp) (σ_side Ω_rot k : ℝ) :
    Continuous fun p : ℝ × ℝ × ℝ =>
      uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k p.1 p.2.1 p.2.2 := by
  have hβ_c : Continuous (twoSidedAxialDrift σ_side Ω_rot k) := by
    unfold twoSidedAxialDrift; fun_prop
  have cy3 : Continuous fun p : ℝ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
  have hexp_c : Continuous fun p : ℝ × ℝ × ℝ => Real.exp (-2 * p.1) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  unfold uncutoffSystemJetDensity3D
  refine (continuous_finsetSum univ fun j _ => (U j).cont_u.pow 2).add
    (continuous_finsetSum univ fun i _ => ?_)
  exact (((((W i).cont_w.pow 2).add
    (((W i).cont_wt.add ((hβ_c.comp continuous_fst).mul (W i).cont_wp)).pow 2)).add
    ((continuous_const.mul hexp_c).mul ((W i).cont_wp.pow 2))).add
    ((continuous_const.sub (cy3.pow 2)).mul ((W i).cont_wy.pow 2))).add
    ((hwp_cont.comp cy3).mul ((W i).cont_wp.pow 2))

lemma uncutoffSystemJetDensity3D_nonneg {NW NU : ℕ}
    (W : Fin NW → UncutoffZeroMeanWaveProfile3D)
    (U : Fin NU → UncutoffTransportProfile3D)
    {wp : ℝ → ℝ} (hwp_nn : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ wp y)
    (σ_side Ω_rot k t : ℝ) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (φ : ℝ) :
    0 ≤ uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k t y φ := by
  unfold uncutoffSystemJetDensity3D
  refine add_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)
    (Finset.sum_nonneg fun i _ => ?_)
  have hy2 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hwp_y : 0 ≤ wp y := hwp_nn y hy
  positivity

private lemma triple_int_factor_t {a b : ℝ} (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ → ℝ) :
    (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), f t * G t y φ) =
      ∫ t in a..b, f t * (∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) := by
  have h1 : ∀ t y : ℝ,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), f t * G t y φ) =
        f t * ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ :=
    fun t _ => intervalIntegral.integral_const_mul (f t) _
  simp_rw [h1]
  have h2 : ∀ t : ℝ,
      (∫ y in (-1 : ℝ)..1, f t * ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) =
        f t * ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ :=
    fun t => intervalIntegral.integral_const_mul (f t) _
  simp_rw [h2]

/-- Nested double-cutoff support and commutator-envelope properties for
`χ = twoSidedRadialCutoffC2 a t₂ b` and `ξ = twoSidedRadialCutoffC2 (a + 1) t₂' t₂`
(`t₂' < t₂ < b`, `0 sorry`). -/
private lemma twoSidedRadialCutoffC2_nested_support
    (a : ℝ) {t₂' t₂ b : ℝ} (ht2 : t₂' < t₂) (htb : t₂ < b) :
    (∀ t : ℝ, twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t ≠ 0 →
      twoSidedRadialCutoffC2 a t₂ b t = 1 ∧
      twoSidedRadialCutoffC2Deriv a t₂ b t = 0 ∧
      twoSidedRadialCutoffC2Deriv2 a t₂ b t = 0) ∧
    (∀ t : ℝ,
      (1 - twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t) * twoSidedRadialCutoffC2 a t₂ b t +
        twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t =
      twoSidedRadialCutoffC2 a t₂ b t) ∧
    (∀ t ∈ Icc (a + 2) t₂',
      (1 - twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t) ^ 2 *
        (twoSidedRadialCutoffC2 a t₂ b t) ^ 2 +
      (twoSidedRadialCutoffC2Deriv a t₂ b t) ^ 2 +
      (twoSidedRadialCutoffC2Deriv2 a t₂ b t) ^ 2 = 0) ∧
    (∀ t : ℝ,
      0 ≤ (1 - twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t) ^ 2 *
            (twoSidedRadialCutoffC2 a t₂ b t) ^ 2 +
          (twoSidedRadialCutoffC2Deriv a t₂ b t) ^ 2 +
          (twoSidedRadialCutoffC2Deriv2 a t₂ b t) ^ 2 ∧
      (1 - twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t) ^ 2 *
        (twoSidedRadialCutoffC2 a t₂ b t) ^ 2 +
      (twoSidedRadialCutoffC2Deriv a t₂ b t) ^ 2 +
      (twoSidedRadialCutoffC2Deriv2 a t₂ b t) ^ 2 ≤
        1 + (2 + 2 / (b - t₂)) ^ 2 + (16 + 8 / (b - t₂) + 16 / (b - t₂) ^ 2) ^ 2) := by
  have hpχ := twoSidedRadialCutoffC2_properties (a := a) htb
  have hpξ := twoSidedRadialCutoffC2_properties (a := a + 1) ht2
  have hsupp : ∀ t : ℝ, twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t ≠ 0 →
      twoSidedRadialCutoffC2 a t₂ b t = 1 ∧
      twoSidedRadialCutoffC2Deriv a t₂ b t = 0 ∧
      twoSidedRadialCutoffC2Deriv2 a t₂ b t = 0 := by
    intro t hne
    apply hpχ.2.2.2.2.2.1
    refine ⟨?_, ?_⟩
    · by_contra hlt
      apply hne
      unfold twoSidedRadialCutoffC2 hermiteStepC2
      have hle : t - (a + 1) ≤ 0 := by linarith
      simp [hle]
    · by_contra hgt
      apply hne
      unfold twoSidedRadialCutoffC2
      have hden : 0 < t₂ - t₂' := sub_pos.mpr ht2
      have hle : (t₂ - t) / (t₂ - t₂') ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
      have h0 : hermiteStepC2 ((t₂ - t) / (t₂ - t₂')) = 0 := by
        unfold hermiteStepC2; simp [hle]
      rw [h0, mul_zero]
  refine ⟨hsupp, ?_, ?_, ?_⟩
  · intro t
    by_cases h0 : twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t = 0
    · rw [h0]; ring
    · rw [(hsupp t h0).1]; ring
  · intro t ht
    have ht_ξ : t ∈ Icc ((a + 1) + 1) t₂' := ⟨by linarith [ht.1], ht.2⟩
    have ht_χ : t ∈ Icc (a + 1) t₂ := ⟨by linarith [ht.1], le_trans ht.2 ht2.le⟩
    rw [(hpξ.2.2.2.2.2.1 t ht_ξ).1, (hpχ.2.2.2.2.2.1 t ht_χ).2.1,
        (hpχ.2.2.2.2.2.1 t ht_χ).2.2]
    ring
  · intro t
    refine ⟨by positivity, ?_⟩
    have hbχ := hpχ.2.2.2.2.1 t
    have hbξ := hpξ.2.2.2.2.1 t
    have hdχ := hpχ.2.2.2.2.2.2 t
    have h1 : (1 - twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t) ^ 2 *
        (twoSidedRadialCutoffC2 a t₂ b t) ^ 2 ≤ 1 := by
      have ha1 : (1 - twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t) ^ 2 ≤ 1 := by
        nlinarith [hbξ.1, hbξ.2]
      have ha2 : (twoSidedRadialCutoffC2 a t₂ b t) ^ 2 ≤ 1 := by
        nlinarith [hbχ.1, hbχ.2]
      nlinarith [sq_nonneg (1 - twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t),
                 sq_nonneg (twoSidedRadialCutoffC2 a t₂ b t)]
    have h2 : (twoSidedRadialCutoffC2Deriv a t₂ b t) ^ 2 ≤ (2 + 2 / (b - t₂)) ^ 2 := by
      rw [← sq_abs (twoSidedRadialCutoffC2Deriv a t₂ b t)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdχ.1 2
    have h3 : (twoSidedRadialCutoffC2Deriv2 a t₂ b t) ^ 2 ≤
        (16 + 8 / (b - t₂) + 16 / (b - t₂) ^ 2) ^ 2 := by
      rw [← sq_abs (twoSidedRadialCutoffC2Deriv2 a t₂ b t)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdχ.2 2
    linarith

/-- Direct `rfl` field projections for `mkWeightedCutoffTransportProfile3D` and
`mkWeightedCutoffWaveProfile3D` so downstream proofs never unfold their proof-carrying bodies. -/
lemma mkWeightedCutoffTransportProfile3D_u
    (U : UncutoffTransportProfile3D) (a : ℝ) {t₂ b : ℝ} (htb : t₂ < b) (τ t y φ : ℝ) :
    (mkWeightedCutoffTransportProfile3D U a htb τ).u t y φ =
      Real.exp (-τ * carlemanWeightPsi t) * twoSidedRadialCutoffC2 a t₂ b t * U.u t y φ := rfl

lemma mkWeightedCutoffWaveProfile3D_v
    (W : UncutoffZeroMeanWaveProfile3D) (a : ℝ) {t₂ b : ℝ} (htb : t₂ < b) (τ t y φ : ℝ) :
    (mkWeightedCutoffWaveProfile3D W a htb τ).v t y φ =
      Real.exp (-τ * carlemanWeightPsi t) * twoSidedRadialCutoffC2 a t₂ b t * W.w t y φ := rfl

lemma mkWeightedCutoffWaveProfile3D_vy
    (W : UncutoffZeroMeanWaveProfile3D) (a : ℝ) {t₂ b : ℝ} (htb : t₂ < b) (τ t y φ : ℝ) :
    (mkWeightedCutoffWaveProfile3D W a htb τ).vy t y φ =
      Real.exp (-τ * carlemanWeightPsi t) * twoSidedRadialCutoffC2 a t₂ b t * W.wy t y φ := rfl

lemma mkWeightedCutoffWaveProfile3D_vp
    (W : UncutoffZeroMeanWaveProfile3D) (a : ℝ) {t₂ b : ℝ} (htb : t₂ < b) (τ t y φ : ℝ) :
    (mkWeightedCutoffWaveProfile3D W a htb τ).vp t y φ =
      Real.exp (-τ * carlemanWeightPsi t) * twoSidedRadialCutoffC2 a t₂ b t * W.wp t y φ := rfl

private lemma continuous_double_integral_t {F : ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) :
    Continuous fun t : ℝ => ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), F t y φ := by
  have h1 : Continuous (Function.uncurry fun p : ℝ × ℝ => fun φ => F p.1 p.2 φ) :=
    hF.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have h2 : Continuous (Function.uncurry fun t y =>
      ∫ φ in (0 : ℝ)..(2 * Real.pi), F t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' h1 0 (2 * Real.pi)
  exact continuous_parametric_intervalIntegral_of_continuous' h2 (-1) 1

/-- Threshold inequality `A * τ ^ 2 ≤ c * τ ^ (13 / 5)` once `τ ≥ max 1 ((A / c) ^ 5 + 1)`
(`0 sorry`). -/
private lemma rpow_13_div_5_threshold {A c τ : ℝ}
    (hc : 0 < c) (hτ1 : 1 ≤ τ) (hτ5 : (A / c) ^ 5 ≤ τ) :
    A * τ ^ 2 ≤ c * τ ^ (13 / 5 : ℝ) := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
  have hrhs_nn : 0 ≤ c * τ ^ (13 / 5 : ℝ) :=
    mul_nonneg hc.le (Real.rpow_nonneg hτ_pos.le _)
  have hrpow5 : (τ ^ (13 / 5 : ℝ)) ^ 5 = τ ^ 13 := by
    rw [← Real.rpow_natCast (τ ^ (13 / 5 : ℝ)) 5, ← Real.rpow_mul hτ_pos.le]
    norm_num
  have hτ_le_τ3 : τ ≤ τ ^ 3 := by nlinarith [sq_nonneg (τ - 1)]
  have hAc5 : A ^ 5 ≤ c ^ 5 * τ ^ 3 := by
    have hdiv : A ^ 5 / c ^ 5 ≤ τ ^ 3 := by
      rw [← div_pow]
      exact le_trans hτ5 hτ_le_τ3
    have hm := (div_le_iff₀ (pow_pos hc 5)).mp hdiv
    linarith
  have h5_le : (A * τ ^ 2) ^ 5 ≤ (c * τ ^ (13 / 5 : ℝ)) ^ 5 := by
    calc (A * τ ^ 2) ^ 5
        = A ^ 5 * τ ^ 10 := by ring
      _ ≤ (c ^ 5 * τ ^ 3) * τ ^ 10 :=
          mul_le_mul_of_nonneg_right hAc5 (pow_nonneg hτ_pos.le 10)
      _ = c ^ 5 * τ ^ 13 := by ring
      _ = c ^ 5 * (τ ^ (13 / 5 : ℝ)) ^ 5 := by rw [hrpow5]
      _ = (c * τ ^ (13 / 5 : ℝ)) ^ 5 := by ring
  by_contra hlt
  exact not_lt_of_ge h5_le (pow_lt_pow_left₀ (lt_of_not_ge hlt) hrhs_nn (by decide : 5 ≠ 0))

/-- Algebraic Cauchy-Schwarz helper for bounding `L_W²` against `2 X² + E_cut` (`0 sorry`). -/
private lemma sq_wave_cutoff_split_le {X r₁ w₁ w₀ ξ χ χ' χ'' C_pert D K_cut : ℝ}
    (hCp : 0 ≤ C_pert) (hD_nn : 0 ≤ D)
    (hr1_sq : r₁ ^ 2 ≤ C_pert * D) (hw1_sq : w₁ ^ 2 ≤ D) (hw0_sq : w₀ ^ 2 ≤ D)
    (hK : 8 * (C_pert + 4) ≤ K_cut) :
    (X + ((1 - ξ) * χ * r₁ + |2 * χ' * w₁ + χ'' * w₀|)) ^ 2 ≤
      2 * X ^ 2 + K_cut * ((1 - ξ) ^ 2 * χ ^ 2 + χ' ^ 2 + χ'' ^ 2) * D := by
  set Y₁ : ℝ := (1 - ξ) * χ * r₁
  set Y₂ : ℝ := |2 * χ' * w₁ + χ'' * w₀|
  have hXY : (X + (Y₁ + Y₂)) ^ 2 ≤ 2 * X ^ 2 + 2 * (Y₁ + Y₂) ^ 2 := by
    nlinarith [sq_nonneg (X - (Y₁ + Y₂))]
  have hY12 : (Y₁ + Y₂) ^ 2 ≤ 2 * Y₁ ^ 2 + 2 * Y₂ ^ 2 := by
    nlinarith [sq_nonneg (Y₁ - Y₂)]
  have hY2_tri : Y₂ ≤ 2 * |χ'| * |w₁| + |χ''| * |w₀| := by
    dsimp [Y₂]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hY2_sq : Y₂ ^ 2 ≤ 8 * χ' ^ 2 * w₁ ^ 2 + 2 * χ'' ^ 2 * w₀ ^ 2 := by
    have hsq1 : Y₂ ^ 2 ≤ (2 * |χ'| * |w₁| + |χ''| * |w₀|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hY2_tri 2
    have hsq2 : (2 * |χ'| * |w₁| + |χ''| * |w₀|) ^ 2 ≤
        2 * (2 * |χ'| * |w₁|) ^ 2 + 2 * (|χ''| * |w₀|) ^ 2 := by
      nlinarith [sq_nonneg (2 * |χ'| * |w₁| - |χ''| * |w₀|)]
    have habs : 2 * (2 * |χ'| * |w₁|) ^ 2 + 2 * (|χ''| * |w₀|) ^ 2 =
        8 * χ' ^ 2 * w₁ ^ 2 + 2 * χ'' ^ 2 * w₀ ^ 2 := by
      calc 2 * (2 * |χ'| * |w₁|) ^ 2 + 2 * (|χ''| * |w₀|) ^ 2
          = 8 * |χ'| ^ 2 * |w₁| ^ 2 + 2 * |χ''| ^ 2 * |w₀| ^ 2 := by ring
        _ = 8 * χ' ^ 2 * w₁ ^ 2 + 2 * χ'' ^ 2 * w₀ ^ 2 := by simp only [sq_abs]
    linarith
  have hY1_sq : Y₁ ^ 2 ≤ (1 - ξ) ^ 2 * χ ^ 2 * (C_pert * D) := by
    dsimp [Y₁]
    calc ((1 - ξ) * χ * r₁) ^ 2
        = (1 - ξ) ^ 2 * χ ^ 2 * r₁ ^ 2 := by ring
      _ ≤ (1 - ξ) ^ 2 * χ ^ 2 * (C_pert * D) :=
          mul_le_mul_of_nonneg_left hr1_sq (by positivity)
  have hw1_b : 8 * χ' ^ 2 * w₁ ^ 2 ≤ 8 * χ' ^ 2 * D :=
    mul_le_mul_of_nonneg_left hw1_sq (by positivity)
  have hw0_b : 2 * χ'' ^ 2 * w₀ ^ 2 ≤ 2 * χ'' ^ 2 * D :=
    mul_le_mul_of_nonneg_left hw0_sq (by positivity)
  have hB_nn : 0 ≤ (1 - ξ) ^ 2 * χ ^ 2 + χ' ^ 2 + χ'' ^ 2 := by positivity
  have hdiff_nn :
      0 ≤ (8 * (C_pert + 4)) * ((1 - ξ) ^ 2 * χ ^ 2 + χ' ^ 2 + χ'' ^ 2) * D -
        (4 * ((1 - ξ) ^ 2 * χ ^ 2 * (C_pert * D)) +
         4 * (8 * χ' ^ 2 * D + 2 * χ'' ^ 2 * D)) := by
    have hrew :
        (8 * (C_pert + 4)) * ((1 - ξ) ^ 2 * χ ^ 2 + χ' ^ 2 + χ'' ^ 2) * D -
          (4 * ((1 - ξ) ^ 2 * χ ^ 2 * (C_pert * D)) +
           4 * (8 * χ' ^ 2 * D + 2 * χ'' ^ 2 * D)) =
        ((4 * C_pert + 32) * ((1 - ξ) ^ 2 * χ ^ 2) +
         (8 * C_pert) * χ' ^ 2 +
         (8 * C_pert + 24) * χ'' ^ 2) * D := by ring
    rw [hrew]
    positivity
  have hK_mono :
      (8 * (C_pert + 4)) * ((1 - ξ) ^ 2 * χ ^ 2 + χ' ^ 2 + χ'' ^ 2) * D ≤
        K_cut * ((1 - ξ) ^ 2 * χ ^ 2 + χ' ^ 2 + χ'' ^ 2) * D :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hB_nn) hD_nn
  linarith

/-- Algebraic Cauchy-Schwarz helper for bounding `(u_cut_t + τ q u_cut)²` against `2 X² + E_cut`
(`0 sorry`). -/
private lemma sq_transport_cutoff_split_le {X ut u ξ χ χ' χ'' C_UW D K_cut : ℝ}
    (hCUW : 0 ≤ C_UW) (hD_nn : 0 ≤ D)
    (hut_sq : ut ^ 2 ≤ C_UW * D) (hu_sq : u ^ 2 ≤ D)
    (hK : 4 * (C_UW + 1) ≤ K_cut) :
    (X + ((1 - ξ) * χ * ut + χ' * u)) ^ 2 ≤
      2 * X ^ 2 + K_cut * ((1 - ξ) ^ 2 * χ ^ 2 + χ' ^ 2 + χ'' ^ 2) * D := by
  set Y₁ : ℝ := (1 - ξ) * χ * ut
  set Y₂ : ℝ := χ' * u
  have hXY : (X + (Y₁ + Y₂)) ^ 2 ≤ 2 * X ^ 2 + 2 * (Y₁ + Y₂) ^ 2 := by
    nlinarith [sq_nonneg (X - (Y₁ + Y₂))]
  have hY12 : (Y₁ + Y₂) ^ 2 ≤ 2 * Y₁ ^ 2 + 2 * Y₂ ^ 2 := by
    nlinarith [sq_nonneg (Y₁ - Y₂)]
  have hY1_sq : Y₁ ^ 2 ≤ (1 - ξ) ^ 2 * χ ^ 2 * (C_UW * D) := by
    dsimp [Y₁]
    calc ((1 - ξ) * χ * ut) ^ 2
        = (1 - ξ) ^ 2 * χ ^ 2 * ut ^ 2 := by ring
      _ ≤ (1 - ξ) ^ 2 * χ ^ 2 * (C_UW * D) :=
          mul_le_mul_of_nonneg_left hut_sq (by positivity)
  have hY2_sq : Y₂ ^ 2 ≤ χ' ^ 2 * D := by
    dsimp [Y₂]
    calc (χ' * u) ^ 2
        = χ' ^ 2 * u ^ 2 := by ring
      _ ≤ χ' ^ 2 * D := mul_le_mul_of_nonneg_left hu_sq (by positivity)
  have hB_nn : 0 ≤ (1 - ξ) ^ 2 * χ ^ 2 + χ' ^ 2 + χ'' ^ 2 := by positivity
  have hdiff_nn :
      0 ≤ (4 * (C_UW + 1)) * ((1 - ξ) ^ 2 * χ ^ 2 + χ' ^ 2 + χ'' ^ 2) * D -
        (4 * ((1 - ξ) ^ 2 * χ ^ 2 * (C_UW * D)) + 4 * (χ' ^ 2 * D)) := by
    have hrew :
        (4 * (C_UW + 1)) * ((1 - ξ) ^ 2 * χ ^ 2 + χ' ^ 2 + χ'' ^ 2) * D -
          (4 * ((1 - ξ) ^ 2 * χ ^ 2 * (C_UW * D)) + 4 * (χ' ^ 2 * D)) =
        (4 * ((1 - ξ) ^ 2 * χ ^ 2) + (4 * C_UW) * χ' ^ 2 +
         (4 * C_UW + 4) * χ'' ^ 2) * D := by ring
    rw [hrew]
    positivity
  have hK_mono :
      (4 * (C_UW + 1)) * ((1 - ξ) ^ 2 * χ ^ 2 + χ' ^ 2 + χ'' ^ 2) * D ≤
        K_cut * ((1 - ξ) ^ 2 * χ ^ 2 + χ' ^ 2 + χ'' ^ 2) * D :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hB_nn) hD_nn
  linarith

/-- Component dominations inside `uncutoffSystemJetDensity3D` (`0 sorry`). -/
private lemma uncutoffSystemJetDensity3D_pieces {NW NU : ℕ}
    (W : Fin NW → UncutoffZeroMeanWaveProfile3D)
    (U : Fin NU → UncutoffTransportProfile3D)
    {wp : ℝ → ℝ} (hwp_nn : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ wp y)
    (σ_side Ω_rot k t : ℝ) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (φ : ℝ) :
    (∀ i : Fin NW,
      ((W i).w t y φ) ^ 2 ≤ uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k t y φ ∧
      ((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) ^ 2 ≤
        uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k t y φ ∧
      (((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) ^ 2 +
       Ω_rot ^ 2 * Real.exp (-2 * t) * ((W i).wp t y φ) ^ 2 +
       (1 - y ^ 2) * ((W i).wy t y φ) ^ 2 +
       wp y * ((W i).wp t y φ) ^ 2 +
       ((W i).w t y φ) ^ 2) ≤ uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k t y φ) ∧
    (∀ j : Fin NU, ((U j).u t y φ) ^ 2 ≤ uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k t y φ) := by
  have hsumU_nn : 0 ≤ ∑ l : Fin NU, ((U l).u t y φ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  let termW : Fin NW → ℝ := fun i =>
    ((W i).w t y φ) ^ 2 +
    ((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) ^ 2 +
    Ω_rot ^ 2 * Real.exp (-2 * t) * ((W i).wp t y φ) ^ 2 +
    (1 - y ^ 2) * ((W i).wy t y φ) ^ 2 +
    wp y * ((W i).wp t y φ) ^ 2
  have htermW_nn : ∀ l : Fin NW, 0 ≤ termW l := by
    intro l
    dsimp [termW]
    have hy2 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hwp_y : 0 ≤ wp y := hwp_nn y hy
    positivity
  have hsumW_nn : 0 ≤ ∑ l : Fin NW, termW l :=
    Finset.sum_nonneg fun l _ => htermW_nn l
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hi_le : termW i ≤ uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k t y φ := by
      have hsingle := Finset.single_le_sum (fun l _ => htermW_nn l) (mem_univ i)
      dsimp [uncutoffSystemJetDensity3D, termW] at hsingle ⊢
      linarith
    have hy2 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hwp_y : 0 ≤ wp y := hwp_nn y hy
    have hrot_nn : 0 ≤ Ω_rot ^ 2 * Real.exp (-2 * t) * ((W i).wp t y φ) ^ 2 := by positivity
    have hang1_nn : 0 ≤ (1 - y ^ 2) * ((W i).wy t y φ) ^ 2 := by positivity
    have hang2_nn : 0 ≤ wp y * ((W i).wp t y φ) ^ 2 := by positivity
    have hw0_nn : 0 ≤ ((W i).w t y φ) ^ 2 := sq_nonneg _
    have hw1_nn : 0 ≤ ((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) ^ 2 :=
      sq_nonneg _
    dsimp [termW] at hi_le
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hj_le := Finset.single_le_sum (f := fun l : Fin NU => ((U l).u t y φ) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ j)
    dsimp [uncutoffSystemJetDensity3D] at hsumW_nn ⊢
    linarith

/-- Explicit definitions of the cutoff wave RHS `L_W`, `R_1`, and commutator density `E_cut_fn`
so all pointwise lemmas stay compact (`0 sorry`). -/
private def cutoffWaveL3D (W : UncutoffZeroMeanWaveProfile3D)
    (L_phys_i R_phys_i : ℝ → ℝ → ℝ → ℝ)
    (a t₂' t₂ b σ_side Ω_rot k τ t y φ : ℝ) : ℝ :=
  Real.exp (-τ * carlemanWeightPsi t) *
    (twoSidedRadialCutoffC2 a t₂ b t * |L_phys_i t y φ| +
     ((1 - twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t) *
        twoSidedRadialCutoffC2 a t₂ b t * |R_phys_i t y φ| +
      |2 * twoSidedRadialCutoffC2Deriv a t₂ b t *
          (W.wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * W.wp t y φ) +
       twoSidedRadialCutoffC2Deriv2 a t₂ b t * W.w t y φ|))

private def cutoffWaveR13D (R_phys_i : ℝ → ℝ → ℝ → ℝ)
    (a t₂' t₂ τ t y φ : ℝ) : ℝ :=
  Real.exp (-τ * carlemanWeightPsi t) * twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t * R_phys_i t y φ

private def cutoffEnvelopeB (a t₂' t₂ b t : ℝ) : ℝ :=
  (1 - twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t) ^ 2 *
    (twoSidedRadialCutoffC2 a t₂ b t) ^ 2 +
  (twoSidedRadialCutoffC2Deriv a t₂ b t) ^ 2 +
  (twoSidedRadialCutoffC2Deriv2 a t₂ b t) ^ 2

private lemma continuous_cutoffEnvelopeB (a t₂' t₂ b : ℝ) :
    Continuous (cutoffEnvelopeB a t₂' t₂ b) := by
  unfold cutoffEnvelopeB
  exact ((((continuous_const.sub (continuous_twoSidedRadialCutoffC2 (a + 1) t₂' t₂)).pow 2).mul
    ((continuous_twoSidedRadialCutoffC2 a t₂ b).pow 2)).add
    ((continuous_twoSidedRadialCutoffC2Deriv a t₂ b).pow 2)).add
    ((continuous_twoSidedRadialCutoffC2Deriv2 a t₂ b).pow 2)

private lemma continuous_cutoffWaveL3D (W : UncutoffZeroMeanWaveProfile3D)
    {L_phys_i R_phys_i : ℝ → ℝ → ℝ → ℝ}
    (hL_c : Continuous fun p : ℝ × ℝ × ℝ => L_phys_i p.1 p.2.1 p.2.2)
    (hR_c : Continuous fun p : ℝ × ℝ × ℝ => R_phys_i p.1 p.2.1 p.2.2)
    (a t₂' t₂ b σ_side Ω_rot k τ : ℝ) :
    Continuous fun p : ℝ × ℝ × ℝ =>
      cutoffWaveL3D W L_phys_i R_phys_i a t₂' t₂ b σ_side Ω_rot k τ p.1 p.2.1 p.2.2 := by
  have cfst3 : Continuous fun p : ℝ × ℝ × ℝ => p.1 := continuous_fst
  have hPsi_c : Continuous carlemanWeightPsi :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_carlemanWeightPsi t).continuousAt
  have hE_c : Continuous fun t : ℝ => Real.exp (-τ * carlemanWeightPsi t) :=
    Real.continuous_exp.comp (continuous_const.mul hPsi_c)
  have hβ_c : Continuous (twoSidedAxialDrift σ_side Ω_rot k) := by
    unfold twoSidedAxialDrift; fun_prop
  have cχ := (continuous_twoSidedRadialCutoffC2 a t₂ b).comp cfst3
  have cχ' := (continuous_twoSidedRadialCutoffC2Deriv a t₂ b).comp cfst3
  have cχ'' := (continuous_twoSidedRadialCutoffC2Deriv2 a t₂ b).comp cfst3
  have cξ := (continuous_twoSidedRadialCutoffC2 (a + 1) t₂' t₂).comp cfst3
  unfold cutoffWaveL3D
  exact (hE_c.comp cfst3).mul
    ((cχ.mul hL_c.abs).add
      ((((continuous_const.sub cξ).mul cχ).mul hR_c.abs).add
        ((((continuous_const.mul cχ').mul
          (W.cont_wt.add ((hβ_c.comp cfst3).mul W.cont_wp))).add
          (cχ''.mul W.cont_w)).abs)))

/-- Pointwise wave Carleman inequalities (`h_op_le`, `h_R1_le`, `h_LW_le`) for
`mkWeightedCutoffWaveProfile3D` (`0 sorry`). -/
private lemma cutoff_wave_pointwise_bounds_3d {a t₂' t₂ b : ℝ} {NW NU : ℕ}
    (W : Fin NW → UncutoffZeroMeanWaveProfile3D)
    (U : Fin NU → UncutoffTransportProfile3D)
    {wp : ℝ → ℝ}
    {L_phys R_phys : Fin NW → ℝ → ℝ → ℝ → ℝ}
    {σ_side Ω_rot k C_pert C_WU C_UW τ : ℝ}
    (ht2'_t2 : t₂' < t₂) (ht2_b : t₂ < b)
    (hCp : 0 ≤ C_pert) (_hCWU : 0 ≤ C_WU) (hCUW : 0 ≤ C_UW)
    (hwp_nn : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ wp y)
    (h_op_le : ∀ i, ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |physicalSingularWaveOp3D (W i) wp σ_side Ω_rot k t y φ| ≤
        |L_phys i t y φ| + |R_phys i t y φ|)
    (h_Rphys_le : ∀ i, ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (R_phys i t y φ) ^ 2 ≤ C_pert *
        (((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) ^ 2 +
         Ω_rot ^ 2 * Real.exp (-2 * t) * ((W i).wp t y φ) ^ 2 +
         (1 - y ^ 2) * ((W i).wy t y φ) ^ 2 +
         wp y * ((W i).wp t y φ) ^ 2 +
         ((W i).w t y φ) ^ 2))
    (h_Lphys_le : ∀ i, ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (L_phys i t y φ) ^ 2 ≤ C_WU * (∑ j : Fin NU, ((U j).u t y φ) ^ 2)) :
    let K_cut : ℝ := 12 * (C_pert + C_UW + 4)
    (∀ i, ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |conjugatedSingularWaveOp3D (mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ)
         wp σ_side Ω_rot k τ t y φ| ≤
        |cutoffWaveL3D (W i) (L_phys i) (R_phys i) a t₂' t₂ b σ_side Ω_rot k τ t y φ| +
        |cutoffWaveR13D (R_phys i) a t₂' t₂ τ t y φ|) ∧
    (∀ i, ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (cutoffWaveR13D (R_phys i) a t₂' t₂ τ t y φ) ^ 2 ≤ C_pert *
        ((collarWaveDt (mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ) σ_side Ω_rot k t y φ +
            τ * carlemanWeightQ t * (mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2 +
         Ω_rot ^ 2 * Real.exp (-2 * t) * ((mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).vp t y φ) ^ 2 +
         (1 - y ^ 2) * ((mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).vy t y φ) ^ 2 +
         wp y * ((mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).vp t y φ) ^ 2 +
         ((mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2)) ∧
    (∀ i, ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (cutoffWaveL3D (W i) (L_phys i) (R_phys i) a t₂' t₂ b σ_side Ω_rot k τ t y φ) ^ 2 ≤
        (2 * C_WU) * (∑ j : Fin NU,
          ((mkWeightedCutoffTransportProfile3D (U j) a ht2_b τ).u t y φ) ^ 2) +
        (K_cut * Real.exp (-2 * τ * carlemanWeightPsi t) * cutoffEnvelopeB a t₂' t₂ b t) *
          uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k t y φ) := by
  intro K_cut
  have hnest := twoSidedRadialCutoffC2_nested_support a ht2'_t2 ht2_b
  have hpχ := twoSidedRadialCutoffC2_properties (a := a) ht2_b
  have hpξ := twoSidedRadialCutoffC2_properties (a := a + 1) ht2'_t2
  refine ⟨?_, ?_, ?_⟩
  · intro i t ht y hy φ hφ
    rw [(mkWeightedCutoffWaveProfile3D_conj_eq (W i) wp a ht2_b σ_side Ω_rot k τ t y φ).2]
    set E : ℝ := Real.exp (-τ * carlemanWeightPsi t)
    set χ : ℝ := twoSidedRadialCutoffC2 a t₂ b t
    set ξ : ℝ := twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t
    set comm : ℝ :=
      2 * twoSidedRadialCutoffC2Deriv a t₂ b t *
        ((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) +
      twoSidedRadialCutoffC2Deriv2 a t₂ b t * (W i).w t y φ
    have hE_pos : 0 < E := Real.exp_pos _
    have hχ_nn : 0 ≤ χ := (hpχ.2.2.2.2.1 t).1
    have hξ_b : 0 ≤ ξ ∧ ξ ≤ 1 := hpξ.2.2.2.2.1 t
    have h1mξ_nn : 0 ≤ 1 - ξ := by linarith [hξ_b.2]
    have hpart : (1 - ξ) * χ + ξ = χ := hnest.2.1 t
    have hLW_nn : 0 ≤ cutoffWaveL3D (W i) (L_phys i) (R_phys i) a t₂' t₂ b σ_side Ω_rot k τ t y φ := by
      unfold cutoffWaveL3D
      exact mul_nonneg hE_pos.le (add_nonneg (mul_nonneg hχ_nn (abs_nonneg _))
        (add_nonneg (mul_nonneg (mul_nonneg h1mξ_nn hχ_nn) (abs_nonneg _)) (abs_nonneg _)))
    have hR1_abs : |cutoffWaveR13D (R_phys i) a t₂' t₂ τ t y φ| = E * ξ * |R_phys i t y φ| := by
      unfold cutoffWaveR13D
      rw [abs_mul, abs_mul, abs_of_pos hE_pos, abs_of_nonneg hξ_b.1]
    rw [abs_of_nonneg hLW_nn, hR1_abs, abs_mul, abs_of_pos hE_pos]
    have hassoc :
        χ * physicalSingularWaveOp3D (W i) wp σ_side Ω_rot k t y φ +
          2 * twoSidedRadialCutoffC2Deriv a t₂ b t *
            ((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) +
          twoSidedRadialCutoffC2Deriv2 a t₂ b t * (W i).w t y φ =
        χ * physicalSingularWaveOp3D (W i) wp σ_side Ω_rot k t y φ + comm := by
      dsimp [comm]; ring
    rw [hassoc]
    have htri1 :
        |χ * physicalSingularWaveOp3D (W i) wp σ_side Ω_rot k t y φ + comm| ≤
          χ * |physicalSingularWaveOp3D (W i) wp σ_side Ω_rot k t y φ| + |comm| := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_of_nonneg hχ_nn]
    have htri2 := add_le_add_left
      (mul_le_mul_of_nonneg_left (h_op_le i t ht.2 y hy φ hφ) hχ_nn) |comm|
    have hm := mul_le_mul_of_nonneg_left (htri1.trans htri2) hE_pos.le
    have halg :
        E * (χ * (|L_phys i t y φ| + |R_phys i t y φ|) + |comm|) =
          cutoffWaveL3D (W i) (L_phys i) (R_phys i) a t₂' t₂ b σ_side Ω_rot k τ t y φ +
            E * ξ * |R_phys i t y φ| := by
      unfold cutoffWaveL3D
      change E * (χ * (|L_phys i t y φ| + |R_phys i t y φ|) + |comm|) =
        E * (χ * |L_phys i t y φ| + ((1 - ξ) * χ * |R_phys i t y φ| + |comm|)) +
          E * ξ * |R_phys i t y φ|
      linear_combination -(E * |R_phys i t y φ|) * hpart
    linarith
  · intro i t ht y hy φ hφ
    have hy2 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hwp_y : 0 ≤ wp y := hwp_nn y hy
    by_cases hξ0 : twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t = 0
    · have h0 : (cutoffWaveR13D (R_phys i) a t₂' t₂ τ t y φ) ^ 2 = 0 := by
        unfold cutoffWaveR13D; rw [hξ0]; ring
      rw [h0]; positivity
    · have hχ1 := hnest.1 t hξ0
      rw [(mkWeightedCutoffWaveProfile3D_conj_eq (W i) wp a ht2_b σ_side Ω_rot k τ t y φ).1,
          mkWeightedCutoffWaveProfile3D_v, mkWeightedCutoffWaveProfile3D_vy,
          mkWeightedCutoffWaveProfile3D_vp, hχ1.1, hχ1.2.1]
      have hξ_b := hpξ.2.2.2.2.1 t
      have hξ_sq : (twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t) ^ 2 ≤ 1 := by
        nlinarith [hξ_b.1, hξ_b.2]
      set E : ℝ := Real.exp (-τ * carlemanWeightPsi t)
      calc (cutoffWaveR13D (R_phys i) a t₂' t₂ τ t y φ) ^ 2
          = E ^ 2 * (twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t) ^ 2 * (R_phys i t y φ) ^ 2 := by
              unfold cutoffWaveR13D; ring
        _ ≤ E ^ 2 * 1 * (R_phys i t y φ) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hξ_sq (sq_nonneg _)) (sq_nonneg _)
        _ ≤ E ^ 2 * (C_pert *
              (((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) ^ 2 +
               Ω_rot ^ 2 * Real.exp (-2 * t) * ((W i).wp t y φ) ^ 2 +
               (1 - y ^ 2) * ((W i).wy t y φ) ^ 2 +
               wp y * ((W i).wp t y φ) ^ 2 +
               ((W i).w t y φ) ^ 2)) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left (h_Rphys_le i t ht.2 y hy φ hφ) (sq_nonneg _)
        _ = _ := by ring
  · intro i t ht y hy φ hφ
    have hDp := uncutoffSystemJetDensity3D_pieces W U hwp_nn σ_side Ω_rot k t hy φ
    have hD_nn := uncutoffSystemJetDensity3D_nonneg W U hwp_nn σ_side Ω_rot k t hy φ
    have hr1_sq : (|R_phys i t y φ|) ^ 2 ≤
        C_pert * uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k t y φ := by
      rw [sq_abs]
      exact le_trans (h_Rphys_le i t ht.2 y hy φ hφ)
        (mul_le_mul_of_nonneg_left (hDp.1 i).2.2 hCp)
    set E : ℝ := Real.exp (-τ * carlemanWeightPsi t)
    have hE_sq : E ^ 2 = Real.exp (-2 * τ * carlemanWeightPsi t) := by
      dsimp [E]; rw [sq, ← Real.exp_add]; ring_nf
    have hsplit := sq_wave_cutoff_split_le hCp hD_nn hr1_sq (hDp.1 i).2.1 (hDp.1 i).1
      (K_cut := K_cut) (X := twoSidedRadialCutoffC2 a t₂ b t * |L_phys i t y φ|)
      (ξ := twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t)
      (χ := twoSidedRadialCutoffC2 a t₂ b t)
      (χ' := twoSidedRadialCutoffC2Deriv a t₂ b t)
      (χ'' := twoSidedRadialCutoffC2Deriv2 a t₂ b t)
      (by dsimp [K_cut]; linarith)
    have hm : E ^ 2 *
        (twoSidedRadialCutoffC2 a t₂ b t * |L_phys i t y φ| +
         ((1 - twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t) *
            twoSidedRadialCutoffC2 a t₂ b t * |R_phys i t y φ| +
          |2 * twoSidedRadialCutoffC2Deriv a t₂ b t *
              ((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) +
           twoSidedRadialCutoffC2Deriv2 a t₂ b t * (W i).w t y φ|)) ^ 2 ≤
        E ^ 2 * (2 * (twoSidedRadialCutoffC2 a t₂ b t * |L_phys i t y φ|) ^ 2) +
        E ^ 2 * (K_cut * cutoffEnvelopeB a t₂' t₂ b t *
          uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k t y φ) := by
      have hm0 := mul_le_mul_of_nonneg_left hsplit (sq_nonneg E)
      unfold cutoffEnvelopeB
      linarith
    have hL_sq :
        E ^ 2 * (2 * (twoSidedRadialCutoffC2 a t₂ b t * |L_phys i t y φ|) ^ 2) ≤
          (2 * C_WU) * (∑ j : Fin NU,
            ((mkWeightedCutoffTransportProfile3D (U j) a ht2_b τ).u t y φ) ^ 2) := by
      simp_rw [mkWeightedCutoffTransportProfile3D_u]
      have h1 : (twoSidedRadialCutoffC2 a t₂ b t * |L_phys i t y φ|) ^ 2 =
          (twoSidedRadialCutoffC2 a t₂ b t) ^ 2 * (L_phys i t y φ) ^ 2 := by
        rw [mul_pow, sq_abs]
      rw [h1]
      calc E ^ 2 * (2 * ((twoSidedRadialCutoffC2 a t₂ b t) ^ 2 * (L_phys i t y φ) ^ 2))
          ≤ E ^ 2 * (2 * ((twoSidedRadialCutoffC2 a t₂ b t) ^ 2 *
              (C_WU * ∑ j : Fin NU, ((U j).u t y φ) ^ 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (h_Lphys_le i t ht.2 y hy φ hφ) (sq_nonneg _))
                (by norm_num)) (sq_nonneg _)
        _ = ((2 * C_WU) * E ^ 2 * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) *
              ∑ j : Fin NU, ((U j).u t y φ) ^ 2 := by ring
        _ = (2 * C_WU) * ∑ j : Fin NU,
              (E * twoSidedRadialCutoffC2 a t₂ b t * (U j).u t y φ) ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
    have hLHS_eq :
        (cutoffWaveL3D (W i) (L_phys i) (R_phys i) a t₂' t₂ b σ_side Ω_rot k τ t y φ) ^ 2 =
          E ^ 2 *
            (twoSidedRadialCutoffC2 a t₂ b t * |L_phys i t y φ| +
             ((1 - twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t) *
                twoSidedRadialCutoffC2 a t₂ b t * |R_phys i t y φ| +
              |2 * twoSidedRadialCutoffC2Deriv a t₂ b t *
                  ((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) +
               twoSidedRadialCutoffC2Deriv2 a t₂ b t * (W i).w t y φ|)) ^ 2 := by
      unfold cutoffWaveL3D; ring
    have hEcut_eq :
        E ^ 2 * (K_cut * cutoffEnvelopeB a t₂' t₂ b t *
            uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k t y φ) =
          (K_cut * Real.exp (-2 * τ * carlemanWeightPsi t) * cutoffEnvelopeB a t₂' t₂ b t) *
            uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k t y φ := by
      rw [hE_sq]; ring
    linarith

/-- Pointwise transport Carleman inequality (`h_U_le`) for `mkWeightedCutoffTransportProfile3D`
(`0 sorry`). -/
private lemma cutoff_transport_pointwise_bound_3d {a t₂' t₂ b : ℝ} {NW NU : ℕ}
    (W : Fin NW → UncutoffZeroMeanWaveProfile3D)
    (U : Fin NU → UncutoffTransportProfile3D)
    {wp : ℝ → ℝ}
    {σ_side Ω_rot k C_pert C_UW τ : ℝ}
    (ht2'_t2 : t₂' < t₂) (ht2_b : t₂ < b)
    (hCp : 0 ≤ C_pert) (hCUW : 0 ≤ C_UW)
    (hwp_nn : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ wp y)
    (h_Uphys_le : ∀ j, ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ((U j).ut t y φ) ^ 2 ≤ C_UW *
        uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k t y φ) :
    let K_cut : ℝ := 12 * (C_pert + C_UW + 4)
    ∀ j, ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ((mkWeightedCutoffTransportProfile3D (U j) a ht2_b τ).ut t y φ +
         τ * carlemanWeightQ t *
           (mkWeightedCutoffTransportProfile3D (U j) a ht2_b τ).u t y φ) ^ 2 ≤
        (2 * C_UW) * ((∑ l : Fin NU,
            ((mkWeightedCutoffTransportProfile3D (U l) a ht2_b τ).u t y φ) ^ 2) +
          ∑ i : Fin NW,
            (((mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2 +
             (collarWaveDt (mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ) σ_side Ω_rot k t y φ +
               τ * carlemanWeightQ t *
                 (mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2 +
             Ω_rot ^ 2 * Real.exp (-2 * t) *
               ((mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).vp t y φ) ^ 2 +
             (1 - y ^ 2) * ((mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).vy t y φ) ^ 2 +
             wp y * ((mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).vp t y φ) ^ 2)) +
        (K_cut * Real.exp (-2 * τ * carlemanWeightPsi t) * cutoffEnvelopeB a t₂' t₂ b t) *
          uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k t y φ := by
  intro K_cut j t ht y hy φ hφ
  have hnest := twoSidedRadialCutoffC2_nested_support a ht2'_t2 ht2_b
  have hpξ := twoSidedRadialCutoffC2_properties (a := a + 1) ht2'_t2
  have hDp := uncutoffSystemJetDensity3D_pieces W U hwp_nn σ_side Ω_rot k t hy φ
  have hD_nn := uncutoffSystemJetDensity3D_nonneg W U hwp_nn σ_side Ω_rot k t hy φ
  set E : ℝ := Real.exp (-τ * carlemanWeightPsi t)
  set χ : ℝ := twoSidedRadialCutoffC2 a t₂ b t
  set ξ : ℝ := twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t
  have hE_sq : E ^ 2 = Real.exp (-2 * τ * carlemanWeightPsi t) := by
    dsimp [E]; rw [sq, ← Real.exp_add]; ring_nf
  have hpart : (1 - ξ) * χ + ξ = χ := hnest.2.1 t
  have hrewU :
      (mkWeightedCutoffTransportProfile3D (U j) a ht2_b τ).ut t y φ +
        τ * carlemanWeightQ t *
          (mkWeightedCutoffTransportProfile3D (U j) a ht2_b τ).u t y φ =
      E * (ξ * (U j).ut t y φ +
        ((1 - ξ) * χ * (U j).ut t y φ +
         twoSidedRadialCutoffC2Deriv a t₂ b t * (U j).u t y φ)) := by
    rw [mkWeightedCutoffTransportProfile3D_conj_eq (U j) a ht2_b τ t y φ]
    change E * (χ * (U j).ut t y φ + twoSidedRadialCutoffC2Deriv a t₂ b t * (U j).u t y φ) = _
    linear_combination -(E * (U j).ut t y φ) * hpart
  have hsplit := sq_transport_cutoff_split_le hCUW hD_nn
    (h_Uphys_le j t ht.2 y hy φ hφ) (hDp.2 j)
    (K_cut := K_cut) (X := ξ * (U j).ut t y φ)
    (ξ := ξ) (χ := χ)
    (χ' := twoSidedRadialCutoffC2Deriv a t₂ b t)
    (χ'' := twoSidedRadialCutoffC2Deriv2 a t₂ b t)
    (by dsimp [K_cut]; linarith)
  have hm := mul_le_mul_of_nonneg_left hsplit (sq_nonneg E)
  have hX_le :
      E ^ 2 * (2 * (ξ * (U j).ut t y φ) ^ 2) ≤
        (2 * C_UW) * ((∑ l : Fin NU,
            ((mkWeightedCutoffTransportProfile3D (U l) a ht2_b τ).u t y φ) ^ 2) +
          ∑ i : Fin NW,
            (((mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2 +
             (collarWaveDt (mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ) σ_side Ω_rot k t y φ +
               τ * carlemanWeightQ t *
                 (mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2 +
             Ω_rot ^ 2 * Real.exp (-2 * t) *
               ((mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).vp t y φ) ^ 2 +
             (1 - y ^ 2) * ((mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).vy t y φ) ^ 2 +
             wp y * ((mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).vp t y φ) ^ 2)) := by
    have hy2 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hwp_y : 0 ≤ wp y := hwp_nn y hy
    by_cases hξ0 : ξ = 0
    · rw [hξ0]
      have hrhs_nn :
          0 ≤ (∑ l : Fin NU,
              ((mkWeightedCutoffTransportProfile3D (U l) a ht2_b τ).u t y φ) ^ 2) +
            ∑ i : Fin NW,
              (((mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2 +
               (collarWaveDt (mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ) σ_side Ω_rot k t y φ +
                 τ * carlemanWeightQ t *
                   (mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2 +
               Ω_rot ^ 2 * Real.exp (-2 * t) *
                 ((mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).vp t y φ) ^ 2 +
               (1 - y ^ 2) * ((mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).vy t y φ) ^ 2 +
               wp y * ((mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).vp t y φ) ^ 2) :=
        add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => by positivity)
      have hzero : E ^ 2 * (2 * (0 * (U j).ut t y φ) ^ 2) = 0 := by ring
      rw [hzero]
      exact mul_nonneg (by positivity) hrhs_nn
    · have hχ1 := hnest.1 t hξ0
      have hξ_b : 0 ≤ ξ ∧ ξ ≤ 1 := hpξ.2.2.2.2.1 t
      have hξ_sq : ξ ^ 2 ≤ 1 := by nlinarith [hξ_b.1, hξ_b.2]
      have hD_match :
          E ^ 2 * uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k t y φ =
            (∑ l : Fin NU,
              ((mkWeightedCutoffTransportProfile3D (U l) a ht2_b τ).u t y φ) ^ 2) +
            ∑ i : Fin NW,
              (((mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2 +
               (collarWaveDt (mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ) σ_side Ω_rot k t y φ +
                 τ * carlemanWeightQ t *
                   (mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2 +
               Ω_rot ^ 2 * Real.exp (-2 * t) *
                 ((mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).vp t y φ) ^ 2 +
               (1 - y ^ 2) * ((mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).vy t y φ) ^ 2 +
               wp y * ((mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).vp t y φ) ^ 2) := by
        unfold uncutoffSystemJetDensity3D
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun l _ => ?_
          rw [mkWeightedCutoffTransportProfile3D_u, hχ1.1]; ring
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [(mkWeightedCutoffWaveProfile3D_conj_eq (W i) wp a ht2_b σ_side Ω_rot k τ t y φ).1,
              mkWeightedCutoffWaveProfile3D_v, mkWeightedCutoffWaveProfile3D_vy,
              mkWeightedCutoffWaveProfile3D_vp, hχ1.1, hχ1.2.1]
          ring
      calc E ^ 2 * (2 * (ξ * (U j).ut t y φ) ^ 2)
          = 2 * E ^ 2 * ξ ^ 2 * ((U j).ut t y φ) ^ 2 := by ring
        _ ≤ 2 * E ^ 2 * 1 * ((U j).ut t y φ) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hξ_sq (by positivity)) (sq_nonneg _)
        _ ≤ 2 * E ^ 2 * (C_UW * uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k t y φ) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (h_Uphys_le j t ht.2 y hy φ hφ) (by positivity)
        _ = (2 * C_UW) * (E ^ 2 * uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k t y φ) := by ring
        _ = _ := by rw [hD_match]
  have hLHS_eq :
      ((mkWeightedCutoffTransportProfile3D (U j) a ht2_b τ).ut t y φ +
        τ * carlemanWeightQ t *
          (mkWeightedCutoffTransportProfile3D (U j) a ht2_b τ).u t y φ) ^ 2 =
      E ^ 2 * (ξ * (U j).ut t y φ +
        ((1 - ξ) * χ * (U j).ut t y φ +
         twoSidedRadialCutoffC2Deriv a t₂ b t * (U j).u t y φ)) ^ 2 := by
    rw [hrewU]; ring
  have hEcut_eq :
      E ^ 2 * (K_cut * cutoffEnvelopeB a t₂' t₂ b t *
          uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k t y φ) =
        (K_cut * Real.exp (-2 * τ * carlemanWeightPsi t) * cutoffEnvelopeB a t₂' t₂ b t) *
          uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k t y φ := by
    rw [hE_sq]; ring
  dsimp [χ, ξ] at hm
  rw [mul_add] at hm
  unfold cutoffEnvelopeB at hEcut_eq ⊢
  linarith

/-- Single-window two-sided radial cutoff Carleman bound (`0 sorry`). -/
private lemma coupled_wave_transport_cutoff_step_3d {a t₀ t_star t₂' t₂ b : ℝ} {NW NU : ℕ}
    (W : Fin NW → UncutoffZeroMeanWaveProfile3D)
    (U : Fin NU → UncutoffTransportProfile3D)
    {wp : ℝ → ℝ}
    {L_phys R_phys : Fin NW → ℝ → ℝ → ℝ → ℝ}
    {σ_side Ω_rot k K₀ C_pert C_WU C_UW τ : ℝ}
    (ha_t0 : a + 2 ≤ t₀) (ht0_ts : t₀ < t_star) (hts_t2' : t_star < t₂')
    (ht2'_t2 : t₂' < t₂) (ht2_b : t₂ < b) (hb0 : b ≤ 0)
    (hσ : σ_side ^ 2 = 1) (hΩ : Ω_rot ≠ 0)
    (hK₀ : 0 < K₀) (hk : |k| ≤ K₀)
    (hCp : 0 ≤ C_pert) (hCWU : 0 ≤ C_WU) (hCUW : 0 ≤ C_UW)
    (hwp_cont : Continuous wp) (hwp_nn : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ wp y)
    (hLphys_cont : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => L_phys i p.1 p.2.1 p.2.2)
    (hRphys_cont : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => R_phys i p.1 p.2.1 p.2.2)
    (hb_small : Real.exp b ≤ |Ω_rot| / (4 * K₀))
    (hτ_ge1 : 1 ≤ τ)
    (hτ_lin : 16 * C_pert + 4 * (8 * C_pert + 2) + 8 ≤ τ)
    (hτ_rot : (2 * (8 * C_pert + 2) + (8 * C_pert + 2) ^ 2 + 2) * τ ^ 2 ≤
      singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ))
    (hτ_coup : 8 * (8 * ((NU : ℝ) + 1) * (2 * C_UW + 1)) * (4 * (NW : ℝ) * (2 * C_WU) + 1) ≤ τ)
    (h_op_le : ∀ i, ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |physicalSingularWaveOp3D (W i) wp σ_side Ω_rot k t y φ| ≤
        |L_phys i t y φ| + |R_phys i t y φ|)
    (h_Rphys_le : ∀ i, ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (R_phys i t y φ) ^ 2 ≤ C_pert *
        (((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) ^ 2 +
         Ω_rot ^ 2 * Real.exp (-2 * t) * ((W i).wp t y φ) ^ 2 +
         (1 - y ^ 2) * ((W i).wy t y φ) ^ 2 +
         wp y * ((W i).wp t y φ) ^ 2 +
         ((W i).w t y φ) ^ 2))
    (h_Lphys_le : ∀ i, ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (L_phys i t y φ) ^ 2 ≤ C_WU * (∑ j : Fin NU, ((U j).u t y φ) ^ 2))
    (h_Uphys_le : ∀ j, ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ((U j).ut t y φ) ^ 2 ≤ C_UW *
        uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k t y φ) :
    let M_scale : ℝ := 8 * ((NU : ℝ) + 1) * (2 * C_UW + 1)
    let c₀ : ℝ := min (singularWaveCarlemanRotConst Ω_rot / 2) (1 / (8 * M_scale))
    let K_cut : ℝ := 12 * (C_pert + C_UW + 4)
    let M_B : ℝ := 1 + (2 + 2 / (b - t₂)) ^ 2 + (16 + 8 / (b - t₂) + 16 / (b - t₂) ^ 2) ^ 2
    let C_tot : ℝ := (4 * (NW : ℝ) + (NU : ℝ) / M_scale) * K_cut / c₀
    let D_int : ℝ → ℝ := fun t =>
      ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k t y φ
    let E : ℝ → ℝ := fun t =>
      (∑ i : Fin NW, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ((W i).w t y φ) ^ 2) +
      (∑ j : Fin NU, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ((U j).u t y φ) ^ 2)
    (∫ t in t₀..t_star, Real.exp (-2 * τ * carlemanWeightPsi t) * E t) ≤
      (1 + τ ^ 2) * (C_tot * M_B * ∫ t in t₂'..b, D_int t) *
        Real.exp (-2 * τ * carlemanWeightPsi t₂') +
      Real.exp (-2 * τ * carlemanWeightPsi a) *
        (C_tot * M_B * ∫ t in a..(a + 2), D_int t) := by
  intro M_scale c₀ K_cut M_B C_tot D_int E
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have ha_b : a ≤ b := by linarith
  have ht2'_b : t₂' < b := lt_trans ht2'_t2 ht2_b
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ_ge1
  have hM_pos : 0 < M_scale := by dsimp [M_scale]; positivity
  have hc_rot_pos : 0 < singularWaveCarlemanRotConst Ω_rot := singularWaveCarlemanRotConst_pos hΩ
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hK_cut_pos : 0 < K_cut := by dsimp [K_cut]; positivity
  have hMB_pos : 0 < M_B := by dsimp [M_B]; positivity
  have hCtot_nn : 0 ≤ C_tot := by dsimp [C_tot]; positivity
  let EW : Fin NW → ℝ → ℝ := fun i t =>
    ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ((W i).w t y φ) ^ 2
  let EU : Fin NU → ℝ → ℝ := fun j t =>
    ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ((U j).u t y φ) ^ 2
  have hEW_cont : ∀ i : Fin NW, Continuous (EW i) :=
    fun i => continuous_double_integral_t ((W i).cont_w.pow 2)
  have hEU_cont : ∀ j : Fin NU, Continuous (EU j) :=
    fun j => continuous_double_integral_t ((U j).cont_u.pow 2)
  have hE_cont : Continuous E :=
    (continuous_finsetSum univ fun i _ => hEW_cont i).add
      (continuous_finsetSum univ fun j _ => hEU_cont j)
  have hD_cont := continuous_uncutoffSystemJetDensity3D W U hwp_cont σ_side Ω_rot k
  have hDint_cont : Continuous D_int := continuous_double_integral_t hD_cont
  have hEW_nn : ∀ i : Fin NW, ∀ t : ℝ, 0 ≤ EW i t := fun i t =>
    intervalIntegral.integral_nonneg (by norm_num) fun y _ =>
      intervalIntegral.integral_nonneg h2pi_pos.le fun φ _ => sq_nonneg _
  have hEU_nn : ∀ j : Fin NU, ∀ t : ℝ, 0 ≤ EU j t := fun j t =>
    intervalIntegral.integral_nonneg (by norm_num) fun y _ =>
      intervalIntegral.integral_nonneg h2pi_pos.le fun φ _ => sq_nonneg _
  have hE_nn : ∀ t : ℝ, 0 ≤ E t := fun t =>
    add_nonneg (Finset.sum_nonneg fun i _ => hEW_nn i t)
      (Finset.sum_nonneg fun j _ => hEU_nn j t)
  have hDint_nn : ∀ t : ℝ, 0 ≤ D_int t := fun t =>
    intervalIntegral.integral_nonneg (by norm_num) fun y hy =>
      intervalIntegral.integral_nonneg h2pi_pos.le fun φ _ =>
        uncutoffSystemJetDensity3D_nonneg W U hwp_nn σ_side Ω_rot k t hy φ
  have hnest := twoSidedRadialCutoffC2_nested_support a ht2'_t2 ht2_b
  have hpχ := twoSidedRadialCutoffC2_properties (a := a) ht2_b
  let E_exp2 : ℝ → ℝ := fun t => Real.exp (-2 * τ * carlemanWeightPsi t)
  have hPsi_c : Continuous carlemanWeightPsi :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_carlemanWeightPsi t).continuousAt
  have hEexp2_c : Continuous E_exp2 := Real.continuous_exp.comp (continuous_const.mul hPsi_c)
  have hEexp_sq : ∀ t : ℝ, (Real.exp (-τ * carlemanWeightPsi t)) ^ 2 = E_exp2 t := fun t => by
    dsimp [E_exp2]; rw [sq, ← Real.exp_add]; ring_nf
  have hBcut_c : Continuous (cutoffEnvelopeB a t₂' t₂ b) :=
    continuous_cutoffEnvelopeB a t₂' t₂ b
  have cfst3 : Continuous fun p : ℝ × ℝ × ℝ => p.1 := continuous_fst
  let E_cut_fn : ℝ → ℝ → ℝ → ℝ := fun t y φ =>
    (K_cut * E_exp2 t * cutoffEnvelopeB a t₂' t₂ b t) *
      uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k t y φ
  have hEcut_cont : Continuous fun p : ℝ × ℝ × ℝ => E_cut_fn p.1 p.2.1 p.2.2 :=
    (((continuous_const.mul (hEexp2_c.comp cfst3)).mul (hBcut_c.comp cfst3)).mul hD_cont)
  have hWaveBds := cutoff_wave_pointwise_bounds_3d (a := a) W U ht2'_t2 ht2_b hCp hCWU hCUW hwp_nn
    h_op_le h_Rphys_le h_Lphys_le (τ := τ)
  have hTransBds := cutoff_transport_pointwise_bound_3d (a := a) W U ht2'_t2 ht2_b hCp hCUW hwp_nn
    h_Uphys_le (τ := τ)
  have hCarl := coupled_wave_transport_carleman_estimate_3d
    (fun i => mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ)
    (fun j => mkWeightedCutoffTransportProfile3D (U j) a ht2_b τ)
    (wp := wp)
    (L_W := fun i => cutoffWaveL3D (W i) (L_phys i) (R_phys i) a t₂' t₂ b σ_side Ω_rot k τ)
    (R_1 := fun i => cutoffWaveR13D (R_phys i) a t₂' t₂ τ)
    (E_cut_W := fun _ => E_cut_fn) (E_cut_U := fun _ => E_cut_fn)
    (σ_side := σ_side) (Ω_rot := Ω_rot) (k := k) (K₀ := K₀)
    (C_pert := C_pert) (C_WU := 2 * C_WU) (C_UW := 2 * C_UW) (τ := τ)
    ha_b hb0 hσ hΩ hK₀ hk hCp (by positivity) (by positivity) hwp_cont hwp_nn
    (fun i => continuous_cutoffWaveL3D (W i) (hLphys_cont i) (hRphys_cont i)
      a t₂' t₂ b σ_side Ω_rot k τ)
    (fun _ => hEcut_cont) (fun _ => hEcut_cont)
    hb_small hτ_lin hτ_rot hτ_coup
    hWaveBds.1 hWaveBds.2.1 hWaveBds.2.2 hTransBds
  -- Collapse 3D integrals to 1D integrals in t
  have hPW_1d : ∀ i : Fin NW,
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2) =
      ∫ t in a..b, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EW i t := by
    intro i
    have hfn : ∀ t y φ : ℝ,
        ((mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2 =
          (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * ((W i).w t y φ) ^ 2 := by
      intro t y φ
      rw [mkWeightedCutoffWaveProfile3D_v]
      calc (Real.exp (-τ * carlemanWeightPsi t) * twoSidedRadialCutoffC2 a t₂ b t * (W i).w t y φ) ^ 2
          = (Real.exp (-τ * carlemanWeightPsi t)) ^ 2 *
              (twoSidedRadialCutoffC2 a t₂ b t) ^ 2 * ((W i).w t y φ) ^ 2 := by ring
        _ = (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * ((W i).w t y φ) ^ 2 := by
            rw [hEexp_sq t]
    simp_rw [hfn]
    exact triple_int_factor_t _ _
  have hPU_1d : ∀ j : Fin NU,
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((mkWeightedCutoffTransportProfile3D (U j) a ht2_b τ).u t y φ) ^ 2) =
      ∫ t in a..b, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EU j t := by
    intro j
    have hfn : ∀ t y φ : ℝ,
        ((mkWeightedCutoffTransportProfile3D (U j) a ht2_b τ).u t y φ) ^ 2 =
          (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * ((U j).u t y φ) ^ 2 := by
      intro t y φ
      rw [mkWeightedCutoffTransportProfile3D_u]
      calc (Real.exp (-τ * carlemanWeightPsi t) * twoSidedRadialCutoffC2 a t₂ b t * (U j).u t y φ) ^ 2
          = (Real.exp (-τ * carlemanWeightPsi t)) ^ 2 *
              (twoSidedRadialCutoffC2 a t₂ b t) ^ 2 * ((U j).u t y φ) ^ 2 := by ring
        _ = (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * ((U j).u t y φ) ^ 2 := by
            rw [hEexp_sq t]
    simp_rw [hfn]
    exact triple_int_factor_t _ _
  have hwχ_c : Continuous (fun t => E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) :=
    hEexp2_c.mul ((continuous_twoSidedRadialCutoffC2 a t₂ b).pow 2)
  let IW_sum : ℝ := ∑ i : Fin NW,
    ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ((mkWeightedCutoffWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2
  let IU_sum : ℝ := ∑ j : Fin NU,
    ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ((mkWeightedCutoffTransportProfile3D (U j) a ht2_b τ).u t y φ) ^ 2
  have hIW_nn : 0 ≤ IW_sum := by
    dsimp [IW_sum]; simp_rw [hPW_1d]
    exact Finset.sum_nonneg fun i _ =>
      intervalIntegral.integral_nonneg ha_b fun t _ =>
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (hEW_nn i t)
  have hIU_nn : 0 ≤ IU_sum := by
    dsimp [IU_sum]; simp_rw [hPU_1d]
    exact Finset.sum_nonneg fun j _ =>
      intervalIntegral.integral_nonneg ha_b fun t _ =>
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (hEU_nn j t)
  have hsum_1d : IW_sum + IU_sum =
      ∫ t in a..b, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * E t := by
    dsimp [IW_sum, IU_sum]
    simp_rw [hPW_1d, hPU_1d]
    have hSW :
        (∑ x : Fin NW, ∫ t in a..b, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EW x t) =
          ∫ t in a..b, ∑ x : Fin NW, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EW x t :=
      (intervalIntegral.integral_finsetSum
        (f := fun i t => (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EW i t)
        fun i _ => (hwχ_c.mul (hEW_cont i)).intervalIntegrable a b).symm
    have hSU :
        (∑ x : Fin NU, ∫ t in a..b, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EU x t) =
          ∫ t in a..b, ∑ x : Fin NU, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EU x t :=
      (intervalIntegral.integral_finsetSum
        (f := fun j t => (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EU j t)
        fun j _ => (hwχ_c.mul (hEU_cont j)).intervalIntegrable a b).symm
    have hSadd :
        (∫ t in a..b, ∑ x : Fin NW, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EW x t) +
        (∫ t in a..b, ∑ x : Fin NU, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EU x t) =
        ∫ t in a..b,
          ((∑ x : Fin NW, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EW x t) +
           (∑ x : Fin NU, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EU x t)) :=
      (intervalIntegral.integral_add
        (f := fun t => ∑ x : Fin NW, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EW x t)
        (g := fun t => ∑ x : Fin NU, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EU x t)
        ((continuous_finsetSum univ fun i _ => hwχ_c.mul (hEW_cont i)).intervalIntegrable a b)
        ((continuous_finsetSum univ fun j _ => hwχ_c.mul (hEU_cont j)).intervalIntegrable a b)).symm
    rw [hSW, hSU, hSadd]
    refine intervalIntegral.integral_congr fun t _ => ?_
    change (∑ x : Fin NW, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EW x t) +
        (∑ x : Fin NU, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EU x t) =
      (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * (∑ i, EW i t + ∑ j, EU j t)
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  have hsub_t0_ts :
      (∫ t in t₀..t_star, E_exp2 t * E t) ≤ IW_sum + IU_sum := by
    rw [hsum_1d]
    let f_lhs : ℝ → ℝ := fun t => (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * E t
    have hf_int : ∀ u v : ℝ, IntervalIntegrable f_lhs volume u v :=
      fun u v => (hwχ_c.mul hE_cont).intervalIntegrable u v
    have hsplit :
        (∫ t in a..b, f_lhs t) =
          (∫ t in a..t₀, f_lhs t) + (∫ t in t₀..t_star, f_lhs t) +
          (∫ t in t_star..b, f_lhs t) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hf_int a t_star) (hf_int t_star b),
          ← intervalIntegral.integral_add_adjacent_intervals (hf_int a t₀) (hf_int t₀ t_star)]
    have h1_nn : 0 ≤ ∫ t in a..t₀, f_lhs t :=
      intervalIntegral.integral_nonneg (by linarith only [ha_t0]) fun t _ =>
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (hE_nn t)
    have h3_nn : 0 ≤ ∫ t in t_star..b, f_lhs t :=
      intervalIntegral.integral_nonneg (by linarith only [hts_t2', ht2'_t2, ht2_b]) fun t _ =>
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (hE_nn t)
    have h2_eq : (∫ t in t₀..t_star, f_lhs t) = ∫ t in t₀..t_star, E_exp2 t * E t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le ht0_ts.le] at ht
      have ht_χ : t ∈ Icc (a + 1) t₂ :=
        ⟨by linarith only [ha_t0, ht.1], le_trans ht.2 (le_trans hts_t2'.le ht2'_t2.le)⟩
      dsimp [f_lhs]
      rw [(hpχ.2.2.2.2.2.1 t ht_χ).1]
      ring
    linarith only [hsplit, h1_nn, h3_nn, h2_eq]
  have hLHS_lb :
      c₀ * (∫ t in t₀..t_star, E_exp2 t * E t) ≤
        (singularWaveCarlemanRotConst Ω_rot / 2) * τ ^ (13 / 5 : ℝ) * IW_sum +
        (τ / (8 * M_scale)) * IU_sum := by
    have hrpow_ge1 : 1 ≤ τ ^ (13 / 5 : ℝ) := Real.one_le_rpow hτ_ge1 (by norm_num)
    have hc1 : c₀ ≤ (singularWaveCarlemanRotConst Ω_rot / 2) * τ ^ (13 / 5 : ℝ) :=
      le_trans (min_le_left _ _)
        (by simpa using mul_le_mul_of_nonneg_left hrpow_ge1 (by positivity :
              0 ≤ singularWaveCarlemanRotConst Ω_rot / 2))
    have hc2 : c₀ ≤ τ / (8 * M_scale) :=
      le_trans (min_le_right _ _) (div_le_div_of_nonneg_right hτ_ge1 (by positivity))
    have hm1 := mul_le_mul_of_nonneg_right hc1 hIW_nn
    have hm2 := mul_le_mul_of_nonneg_right hc2 hIU_nn
    have hm3 := mul_le_mul_of_nonneg_left hsub_t0_ts hc₀_pos.le
    have hadd_c0 : c₀ * (IW_sum + IU_sum) = c₀ * IW_sum + c₀ * IU_sum := mul_add _ _ _
    linarith only [hm1, hm2, hm3, hadd_c0]
  have hEcut_1d :
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), E_cut_fn t y φ) =
        K_cut * ∫ t in a..b, E_exp2 t * cutoffEnvelopeB a t₂' t₂ b t * D_int t := by
    dsimp [E_cut_fn]
    rw [triple_int_factor_t (fun t => K_cut * E_exp2 t * cutoffEnvelopeB a t₂' t₂ b t)
          (uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k)]
    change ∫ t in a..b, (K_cut * E_exp2 t * cutoffEnvelopeB a t₂' t₂ b t) * D_int t = _
    simp_rw [show ∀ t : ℝ, (K_cut * E_exp2 t * cutoffEnvelopeB a t₂' t₂ b t) * D_int t =
      K_cut * (E_exp2 t * cutoffEnvelopeB a t₂' t₂ b t * D_int t) from fun _ => by ring]
    exact intervalIntegral.integral_const_mul K_cut _
  let g_cut : ℝ → ℝ := fun t => E_exp2 t * cutoffEnvelopeB a t₂' t₂ b t * D_int t
  have hgcut_int : ∀ u v : ℝ, IntervalIntegrable g_cut volume u v :=
    fun u v => ((hEexp2_c.mul hBcut_c).mul hDint_cont).intervalIntegrable u v
  have hB_bds : ∀ t : ℝ, 0 ≤ cutoffEnvelopeB a t₂' t₂ b t ∧ cutoffEnvelopeB a t₂' t₂ b t ≤ M_B :=
    fun t => by unfold cutoffEnvelopeB; exact hnest.2.2.2 t
  have hgcut_nn : 0 ≤ ∫ t in a..b, g_cut t :=
    intervalIntegral.integral_nonneg ha_b fun t _ =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (hB_bds t).1) (hDint_nn t)
  have hsumW_cut :
      (∑ _i : Fin NW,
        ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), E_cut_fn t y φ) =
      (NW : ℝ) * (K_cut * ∫ t in a..b, g_cut t) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hEcut_1d]
  have hsumU_cut :
      (∑ _j : Fin NU,
        ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), E_cut_fn t y φ) =
      (NU : ℝ) * (K_cut * ∫ t in a..b, g_cut t) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hEcut_1d]
  have hCarl' :
      (singularWaveCarlemanRotConst Ω_rot / 2) * τ ^ (13 / 5 : ℝ) * IW_sum +
        (τ / (8 * M_scale)) * IU_sum ≤
      4 * ((NW : ℝ) * (K_cut * ∫ t in a..b, g_cut t)) +
      (1 / (M_scale * τ)) * ((NU : ℝ) * (K_cut * ∫ t in a..b, g_cut t)) := by
    have hc :
        (singularWaveCarlemanRotConst Ω_rot / 2) * τ ^ (13 / 5 : ℝ) * IW_sum +
          (τ / (8 * M_scale)) * IU_sum ≤
        4 * (∑ _i : Fin NW,
          ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), E_cut_fn t y φ) +
        (1 / (M_scale * τ)) * (∑ _j : Fin NU,
          ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), E_cut_fn t y φ) := hCarl
    rwa [hsumW_cut, hsumU_cut] at hc
  clear hWaveBds hTransBds hCarl hsumW_cut hsumU_cut
  have hRHS_ub1 :
      4 * ((NW : ℝ) * (K_cut * ∫ t in a..b, g_cut t)) +
        (1 / (M_scale * τ)) * ((NU : ℝ) * (K_cut * ∫ t in a..b, g_cut t)) ≤
      (4 * (NW : ℝ) + (NU : ℝ) / M_scale) * K_cut * (∫ t in a..b, g_cut t) := by
    have h1_tau : 1 / (M_scale * τ) ≤ 1 / M_scale := by
      rw [one_div_le_one_div (mul_pos hM_pos hτ_pos) hM_pos]
      exact le_mul_of_one_le_right hM_pos.le hτ_ge1
    have hnu_nn : 0 ≤ (NU : ℝ) * (K_cut * ∫ t in a..b, g_cut t) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hK_cut_pos.le hgcut_nn)
    have hm := mul_le_mul_of_nonneg_right h1_tau hnu_nn
    have hr_alg : 4 * ((NW : ℝ) * (K_cut * ∫ t in a..b, g_cut t)) +
        (1 / M_scale) * ((NU : ℝ) * (K_cut * ∫ t in a..b, g_cut t)) =
        (4 * (NW : ℝ) + (NU : ℝ) / M_scale) * K_cut * (∫ t in a..b, g_cut t) := by ring
    linarith only [hm, hr_alg]
  have hsplit_g :
      (∫ t in a..b, g_cut t) =
        (∫ t in a..(a + 2), g_cut t) + (∫ t in (a + 2)..t₂', g_cut t) +
        (∫ t in t₂'..b, g_cut t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hgcut_int a t₂') (hgcut_int t₂' b),
        ← intervalIntegral.integral_add_adjacent_intervals (hgcut_int a (a + 2))
            (hgcut_int (a + 2) t₂')]
  have hmid_zero : (∫ t in (a + 2)..t₂', g_cut t) = 0 := by
    have h0 : ∀ t ∈ uIcc (a + 2) t₂', g_cut t = 0 := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith only [ha_t0, ht0_ts, hts_t2'])] at ht
      dsimp [g_cut]
      have hB0 : cutoffEnvelopeB a t₂' t₂ b t = 0 := by
        unfold cutoffEnvelopeB; exact hnest.2.2.1 t ht
      rw [hB0]; ring
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have hin_ub :
      (∫ t in a..(a + 2), g_cut t) ≤
        E_exp2 a * (M_B * ∫ t in a..(a + 2), D_int t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply integral_mono_on (by linarith only) (hgcut_int a (a + 2))
      (((continuous_const.mul (continuous_const.mul hDint_cont))).intervalIntegrable _ _)
    intro t ht
    have ht0 : t ≤ 0 := by linarith only [ht.2, ha_t0, ht0_ts, hts_t2', ht2'_t2, ht2_b, hb0]
    have hpsi_ge : carlemanWeightPsi a ≤ carlemanWeightPsi t := by
      have hg := carlemanWeightPsi_sub_ge_half ht.1 ht0
      linarith only [hg, ht.1]
    have hexp_le : E_exp2 t ≤ E_exp2 a :=
      Real.exp_le_exp.mpr (by
        have hm := mul_le_mul_of_nonneg_left hpsi_ge (by positivity : 0 ≤ 2 * τ)
        linarith only [hm])
    dsimp [g_cut]
    calc E_exp2 t * cutoffEnvelopeB a t₂' t₂ b t * D_int t
        ≤ E_exp2 a * M_B * D_int t :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hexp_le (hB_bds t).2 (hB_bds t).1 (Real.exp_pos _).le)
            (hDint_nn t)
      _ = E_exp2 a * (M_B * D_int t) := by ring
  have hout_ub :
      (∫ t in t₂'..b, g_cut t) ≤
        E_exp2 t₂' * (M_B * ∫ t in t₂'..b, D_int t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply integral_mono_on ht2'_b.le (hgcut_int t₂' b)
      (((continuous_const.mul (continuous_const.mul hDint_cont))).intervalIntegrable _ _)
    intro t ht
    have ht0 : t ≤ 0 := le_trans ht.2 hb0
    have hpsi_ge : carlemanWeightPsi t₂' ≤ carlemanWeightPsi t := by
      have hg := carlemanWeightPsi_sub_ge_half ht.1 ht0
      linarith only [hg, ht.1]
    have hexp_le : E_exp2 t ≤ E_exp2 t₂' :=
      Real.exp_le_exp.mpr (by
        have hm := mul_le_mul_of_nonneg_left hpsi_ge (by positivity : 0 ≤ 2 * τ)
        linarith only [hm])
    dsimp [g_cut]
    calc E_exp2 t * cutoffEnvelopeB a t₂' t₂ b t * D_int t
        ≤ E_exp2 t₂' * M_B * D_int t :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hexp_le (hB_bds t).2 (hB_bds t).1 (Real.exp_pos _).le)
            (hDint_nn t)
      _ = E_exp2 t₂' * (M_B * D_int t) := by ring
  have hg_tot_ub :
      (∫ t in a..b, g_cut t) ≤
        E_exp2 t₂' * (M_B * ∫ t in t₂'..b, D_int t) +
        E_exp2 a * (M_B * ∫ t in a..(a + 2), D_int t) := by
    linarith only [hsplit_g, hmid_zero, hin_ub, hout_ub]
  have hchain :
      c₀ * (∫ t in t₀..t_star, E_exp2 t * E t) ≤
        c₀ * ((C_tot * M_B * ∫ t in t₂'..b, D_int t) * E_exp2 t₂' +
              E_exp2 a * (C_tot * M_B * ∫ t in a..(a + 2), D_int t)) := by
    have hcoef_nn : 0 ≤ c₀ * C_tot := mul_nonneg hc₀_pos.le hCtot_nn
    have hcoef_eq : (4 * (NW : ℝ) + (NU : ℝ) / M_scale) * K_cut = c₀ * C_tot := by
      dsimp [C_tot]
      rw [mul_div_cancel₀ _ hc₀_pos.ne']
    rw [hcoef_eq] at hRHS_ub1
    have hm := mul_le_mul_of_nonneg_left hg_tot_ub hcoef_nn
    have hrew :
        (c₀ * C_tot) *
          (E_exp2 t₂' * (M_B * ∫ t in t₂'..b, D_int t) +
           E_exp2 a * (M_B * ∫ t in a..(a + 2), D_int t)) =
        c₀ * ((C_tot * M_B * ∫ t in t₂'..b, D_int t) * E_exp2 t₂' +
              E_exp2 a * (C_tot * M_B * ∫ t in a..(a + 2), D_int t)) := by ring
    linarith only [hLHS_lb, hCarl', hRHS_ub1, hm, hrew]
  have hdiv := le_of_mul_le_mul_left hchain hc₀_pos
  have hMout_nn : 0 ≤ C_tot * M_B * ∫ t in t₂'..b, D_int t :=
    mul_nonneg (mul_nonneg hCtot_nn hMB_pos.le)
      (intervalIntegral.integral_nonneg ht2'_b.le fun t _ => hDint_nn t)
  have h1_le_1tau2 :
      (C_tot * M_B * ∫ t in t₂'..b, D_int t) * E_exp2 t₂' ≤
        (1 + τ ^ 2) * (C_tot * M_B * ∫ t in t₂'..b, D_int t) * E_exp2 t₂' := by
    have hnn : 0 ≤ τ ^ 2 * (C_tot * M_B * ∫ t in t₂'..b, D_int t) * E_exp2 t₂' :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hMout_nn) (Real.exp_pos _).le
    have hmul : (1 + τ ^ 2) * (C_tot * M_B * ∫ t in t₂'..b, D_int t) * E_exp2 t₂' =
        (C_tot * M_B * ∫ t in t₂'..b, D_int t) * E_exp2 t₂' +
        τ ^ 2 * (C_tot * M_B * ∫ t in t₂'..b, D_int t) * E_exp2 t₂' := by ring
    linarith only [hnn, hmul]
  dsimp [E_exp2] at hdiv h1_le_1tau2
  exact le_trans hdiv (add_le_add h1_le_1tau2 le_rfl)

/-- **3D Coupled Singular Wave–Transport Unique Continuation Theorem (`0 sorry`)**:
Given an un-cutoff system of zero-`S¹`-mean `C²` wave profiles
`W : Fin NW → UncutoffZeroMeanWaveProfile3D` and `C¹` radial transport profiles
`U : Fin NU → UncutoffTransportProfile3D` on `(-∞, b] × [-1, 1] × [0, 2π]`
(`b ≤ 0`, `e^b ≤ |Ω_rot| / (4 K₀)`) satisfying the physical coupled singular wave–transport
differential inequalities together with all-order horizon flatness (`O((e^t)^{2N})` as `t → -∞`),
every wave component `(W i).w` and every transport component `(U j).u` vanishes identically on
`(-∞, b] × [-1, 1] × [0, 2π]`. -/
theorem coupled_wave_transport_unique_continuation_3d {b : ℝ} {NW NU : ℕ}
    (W : Fin NW → UncutoffZeroMeanWaveProfile3D)
    (U : Fin NU → UncutoffTransportProfile3D)
    {wp : ℝ → ℝ}
    {L_phys R_phys : Fin NW → ℝ → ℝ → ℝ → ℝ}
    {σ_side Ω_rot k K₀ C_pert C_WU C_UW : ℝ}
    (hb0 : b ≤ 0)
    (hσ : σ_side ^ 2 = 1) (hΩ : Ω_rot ≠ 0)
    (hK₀ : 0 < K₀) (hk : |k| ≤ K₀)
    (hCp : 0 ≤ C_pert) (hCWU : 0 ≤ C_WU) (hCUW : 0 ≤ C_UW)
    (hwp_cont : Continuous wp) (hwp_nn : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ wp y)
    (hLphys_cont : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => L_phys i p.1 p.2.1 p.2.2)
    (hRphys_cont : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => R_phys i p.1 p.2.1 p.2.2)
    (hb_small : Real.exp b ≤ |Ω_rot| / (4 * K₀))
    (h_op_le : ∀ i, ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |physicalSingularWaveOp3D (W i) wp σ_side Ω_rot k t y φ| ≤
        |L_phys i t y φ| + |R_phys i t y φ|)
    (h_Rphys_le : ∀ i, ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (R_phys i t y φ) ^ 2 ≤ C_pert *
        (((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) ^ 2 +
         Ω_rot ^ 2 * Real.exp (-2 * t) * ((W i).wp t y φ) ^ 2 +
         (1 - y ^ 2) * ((W i).wy t y φ) ^ 2 +
         wp y * ((W i).wp t y φ) ^ 2 +
         ((W i).w t y φ) ^ 2))
    (h_Lphys_le : ∀ i, ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (L_phys i t y φ) ^ 2 ≤ C_WU * (∑ j : Fin NU, ((U j).u t y φ) ^ 2))
    (h_Uphys_le : ∀ j, ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ((U j).ut t y φ) ^ 2 ≤ C_UW *
        uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k t y φ)
    (h_flat : ∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧
      ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
        uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k t y φ ≤
          C_N * (Real.exp t) ^ (2 * N)) :
    (∀ i, ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (W i).w t y φ = 0) ∧
    (∀ j, ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (U j).u t y φ = 0) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let EW : Fin NW → ℝ → ℝ := fun i t =>
    ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ((W i).w t y φ) ^ 2
  let EU : Fin NU → ℝ → ℝ := fun j t =>
    ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ((U j).u t y φ) ^ 2
  let E : ℝ → ℝ := fun t => (∑ i : Fin NW, EW i t) + (∑ j : Fin NU, EU j t)
  let D : ℝ → ℝ → ℝ → ℝ := uncutoffSystemJetDensity3D W U wp σ_side Ω_rot k
  let D_int : ℝ → ℝ := fun t =>
    ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ
  have hEW_cont : ∀ i : Fin NW, Continuous (EW i) :=
    fun i => continuous_double_integral_t ((W i).cont_w.pow 2)
  have hEU_cont : ∀ j : Fin NU, Continuous (EU j) :=
    fun j => continuous_double_integral_t ((U j).cont_u.pow 2)
  have hE_cont : Continuous E :=
    (continuous_finsetSum univ fun i _ => hEW_cont i).add
      (continuous_finsetSum univ fun j _ => hEU_cont j)
  have hD_cont := continuous_uncutoffSystemJetDensity3D W U hwp_cont σ_side Ω_rot k
  have hDint_cont : Continuous D_int := continuous_double_integral_t hD_cont
  have hEW_nn : ∀ i : Fin NW, ∀ t : ℝ, 0 ≤ EW i t := fun i t =>
    intervalIntegral.integral_nonneg (by norm_num) fun y _ =>
      intervalIntegral.integral_nonneg h2pi_pos.le fun φ _ => sq_nonneg _
  have hEU_nn : ∀ j : Fin NU, ∀ t : ℝ, 0 ≤ EU j t := fun j t =>
    intervalIntegral.integral_nonneg (by norm_num) fun y _ =>
      intervalIntegral.integral_nonneg h2pi_pos.le fun φ _ => sq_nonneg _
  have hE_nn : ∀ t : ℝ, 0 ≤ E t := fun t =>
    add_nonneg (Finset.sum_nonneg fun i _ => hEW_nn i t)
      (Finset.sum_nonneg fun j _ => hEU_nn j t)
  have hDint_nn : ∀ t : ℝ, 0 ≤ D_int t := fun t =>
    intervalIntegral.integral_nonneg (by norm_num) fun y hy =>
      intervalIntegral.integral_nonneg h2pi_pos.le fun φ _ =>
        uncutoffSystemJetDensity3D_nonneg W U hwp_nn σ_side Ω_rot k t hy φ
  -- Step 1: Prove E t_eval = 0 for all t_eval < b
  have hE_zero_lt : ∀ t_eval < b, E t_eval = 0 := by
    intro t_eval ht_lt_b
    let t_star : ℝ := (3 * t_eval + b) / 4
    let t₂' : ℝ := (2 * t_eval + 2 * b) / 4
    let t₂ : ℝ := (t_eval + 3 * b) / 4
    have hte_ts : t_eval ≤ t_star := by dsimp [t_star]; linarith
    have hts_t2' : t_star < t₂' := by dsimp [t_star, t₂']; linarith
    have ht2'_t2 : t₂' < t₂ := by dsimp [t₂', t₂]; linarith
    have ht2_b : t₂ < b := by dsimp [t₂]; linarith
    have ht2'_b : t₂' < b := lt_trans ht2'_t2 ht2_b
    let M_scale : ℝ := 8 * ((NU : ℝ) + 1) * (2 * C_UW + 1)
    have hM_pos : 0 < M_scale := by dsimp [M_scale]; positivity
    let c_rot : ℝ := singularWaveCarlemanRotConst Ω_rot
    have hc_rot_pos : 0 < c_rot := singularWaveCarlemanRotConst_pos hΩ
    let c₀ : ℝ := min (c_rot / 2) (1 / (8 * M_scale))
    have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
    let A_rot : ℝ := 2 * (8 * C_pert + 2) + (8 * C_pert + 2) ^ 2 + 2
    let τ₀ : ℝ :=
      max (max 1 (16 * C_pert + 4 * (8 * C_pert + 2) + 8))
        (max ((A_rot / c_rot) ^ 5 + 1) (8 * M_scale * (4 * (NW : ℝ) * (2 * C_WU) + 1)))
    have hτ₀_pos : 0 < τ₀ :=
      lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) (le_max_left _ _))
    let K_cut : ℝ := 12 * (C_pert + C_UW + 4)
    let M_B : ℝ := 1 + (2 + 2 / (b - t₂)) ^ 2 + (16 + 8 / (b - t₂) + 16 / (b - t₂) ^ 2) ^ 2
    have hMB_pos : 0 < M_B := by dsimp [M_B]; positivity
    let C_tot : ℝ := (4 * (NW : ℝ) + (NU : ℝ) / M_scale) * K_cut / c₀
    have hCtot_nn : 0 ≤ C_tot := by dsimp [C_tot, K_cut]; positivity
    let M_out : ℝ := C_tot * M_B * ∫ t in t₂'..b, D_int t
    have hMout_nn : 0 ≤ M_out :=
      mul_nonneg (mul_nonneg hCtot_nn hMB_pos.le)
        (intervalIntegral.integral_nonneg ht2'_b.le fun t _ => hDint_nn t)
    refine carleman_unique_continuation_from_all_order_flatness
      (E := E) (t_star := t_star) (t₂ := t₂') (b := b) (M_out := M_out) (τ₀ := τ₀)
      hE_cont (fun t _ => hE_nn t) hts_t2' ht2'_b.le hb0 hMout_nn hτ₀_pos ?_ t_eval hte_ts
    intro t₀ ht₀_ts τ hτ_ge
    have hτ_ge1 : 1 ≤ τ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hτ_ge
    have hτ_lin : 16 * C_pert + 4 * (8 * C_pert + 2) + 8 ≤ τ :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hτ_ge
    have hτ_5 : (A_rot / c_rot) ^ 5 ≤ τ := by
      have h1 : (A_rot / c_rot) ^ 5 + 1 ≤ τ :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hτ_ge
      linarith
    have hτ_rot : A_rot * τ ^ 2 ≤ c_rot * τ ^ (13 / 5 : ℝ) :=
      rpow_13_div_5_threshold hc_rot_pos hτ_ge1 hτ_5
    have hτ_coup : 8 * M_scale * (4 * (NW : ℝ) * (2 * C_WU) + 1) ≤ τ :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hτ_ge
    refine ⟨t₀ - 2, fun a => C_tot * M_B * ∫ t in a..(a + 2), D_int t, by linarith, ?_, ?_⟩
    · intro a ha_le
      exact coupled_wave_transport_cutoff_step_3d W U (by linarith) ht₀_ts hts_t2' ht2'_t2 ht2_b
        hb0 hσ hΩ hK₀ hk hCp hCWU hCUW hwp_cont hwp_nn hLphys_cont hRphys_cont hb_small
        hτ_ge1 hτ_lin hτ_rot hτ_coup h_op_le h_Rphys_le h_Lphys_le h_Uphys_le
    · intro N
      rcases h_flat N with ⟨C_N, hCN_nn, hCN⟩
      refine ⟨C_tot * M_B * (8 * Real.pi * C_N * Real.exp (4 * (N : ℝ))),
              by positivity, fun a ha_le => ⟨?_, ?_⟩⟩
      · exact mul_nonneg (mul_nonneg hCtot_nn hMB_pos.le)
          (intervalIntegral.integral_nonneg (by linarith) fun t _ => hDint_nn t)
      · have ha_add2_b : a + 2 ≤ b := by linarith
        let K_val : ℝ → ℝ := fun a => C_N * Real.exp (4 * (N : ℝ)) * (Real.exp a) ^ (2 * N)
        have hDint_ub : ∀ t ∈ Icc a (a + 2), D_int t ≤ 4 * Real.pi * K_val a := by
          intro t ht
          have hexp_pow : (Real.exp t) ^ (2 * N) ≤
              Real.exp (4 * (N : ℝ)) * (Real.exp a) ^ (2 * N) := by
            have hle : (Real.exp t) ^ (2 * N) ≤ (Real.exp (a + 2)) ^ (2 * N) :=
              pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht.2) (2 * N)
            have heq : (Real.exp (a + 2)) ^ (2 * N) =
                Real.exp (4 * (N : ℝ)) * (Real.exp a) ^ (2 * N) := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
              push_cast; ring_nf
            rwa [heq] at hle
          have hpt : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
              D t y φ ≤ K_val a := by
            intro y hy φ hφ
            calc D t y φ
                ≤ C_N * (Real.exp t) ^ (2 * N) := hCN t (le_trans ht.2 ha_add2_b) y hy φ hφ
              _ ≤ C_N * (Real.exp (4 * (N : ℝ)) * (Real.exp a) ^ (2 * N)) :=
                  mul_le_mul_of_nonneg_left hexp_pow hCN_nn
              _ = K_val a := by dsimp [K_val]; ring
          have hφ_ub : ∀ y ∈ Icc (-1 : ℝ) 1,
              (∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ) ≤ 2 * Real.pi * K_val a := by
            intro y hy
            have hc : 2 * Real.pi * K_val a = ∫ _φ in (0 : ℝ)..(2 * Real.pi), K_val a := by
              rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            rw [hc]
            have hDφ_c : Continuous (fun φ => D t y φ) :=
              hD_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
            exact integral_mono_on h2pi_pos.le (hDφ_c.intervalIntegrable _ _)
              intervalIntegrable_const fun φ hφ => hpt y hy φ hφ
          have hc2 : 4 * Real.pi * K_val a = ∫ _y in (-1 : ℝ)..1, (2 * Real.pi * K_val a) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          rw [hc2]
          have hDy_pair : Continuous (Function.uncurry fun y φ => D t y φ) :=
            hD_cont.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
          have hDy_c : Continuous (fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ) :=
            continuous_parametric_intervalIntegral_of_continuous' hDy_pair 0 (2 * Real.pi)
          exact integral_mono_on (by norm_num) (hDy_c.intervalIntegrable _ _)
            intervalIntegrable_const hφ_ub
        have hint_t :
            (∫ t in a..(a + 2), D_int t) ≤ 2 * (4 * Real.pi * K_val a) := by
          have hc3 : 2 * (4 * Real.pi * K_val a) =
              ∫ _t in a..(a + 2), (4 * Real.pi * K_val a) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          rw [hc3]
          exact integral_mono_on (by linarith) (hDint_cont.intervalIntegrable _ _)
            intervalIntegrable_const hDint_ub
        have hm := mul_le_mul_of_nonneg_left hint_t (mul_nonneg hCtot_nn hMB_pos.le)
        dsimp [K_val] at hm
        linarith
  -- Step 2: Extend E t = 0 from t < b to t ≤ b by continuity at b
  have hE_zero_le : ∀ t ≤ b, E t = 0 := by
    intro t ht
    rcases lt_or_eq_of_le ht with hlt | heq
    · exact hE_zero_lt t hlt
    · rw [heq]
      by_contra hne
      have hpos : 0 < E b := lt_of_le_of_ne (hE_nn b) (Ne.symm hne)
      rcases Metric.continuous_iff.mp hE_cont b (E b / 2) (by linarith) with ⟨δ, hδ_pos, hball⟩
      have hdist : dist (b - δ / 2) b < δ := by
        rw [Real.dist_eq, show (b - δ / 2) - b = -(δ / 2) by ring, abs_neg,
            abs_of_pos (by linarith)]
        linarith
      have hb_d := hball (b - δ / 2) hdist
      rw [hE_zero_lt (b - δ / 2) (by linarith), Real.dist_eq, zero_sub, abs_neg,
          abs_of_pos hpos] at hb_d
      linarith
  -- Step 3: Pointwise vanishing on (-∞, b] × [-1, 1] × [0, 2π]
  refine ⟨fun i t ht y hy φ hφ => ?_, fun j t ht y hy φ hφ => ?_⟩
  · have hE0 := hE_zero_le t ht
    have hEWi_le : EW i t ≤ E t := by
      have hs := Finset.single_le_sum (fun l _ => hEW_nn l t) (mem_univ i)
      have hU_nn : 0 ≤ ∑ l : Fin NU, EU l t := Finset.sum_nonneg fun l _ => hEU_nn l t
      dsimp [E]; linarith
    have hEWi0 : EW i t = 0 := le_antisymm (hEWi_le.trans_eq hE0) (hEW_nn i t)
    exact eq_zero_on_rect_of_double_integral_sq_eq_zero
      ((W i).cont_w.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
      hEWi0 y hy φ hφ
  · have hE0 := hE_zero_le t ht
    have hEUj_le : EU j t ≤ E t := by
      have hs := Finset.single_le_sum (fun l _ => hEU_nn l t) (mem_univ j)
      have hW_nn : 0 ≤ ∑ l : Fin NW, EW l t := Finset.sum_nonneg fun l _ => hEW_nn l t
      dsimp [E]; linarith
    have hEUj0 : EU j t = 0 := le_antisymm (hEUj_le.trans_eq hE0) (hEU_nn j t)
    exact eq_zero_on_rect_of_double_integral_sq_eq_zero
      ((U j).cont_u.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
      hEUj0 y hy φ hφ

/-! ### 15. Pole-Free `S²` Chain-Rule Laplacian, `Vec3` Profile Lifting, and Global `S²` Coupled Unique Continuation (`0 sorry`) -/

/-- Extends an inequality `f y ≤ g y` between continuous functions on `ℝ` from the open meridian
interval `Ioo (-1, 1)` to the closed interval `Icc (-1, 1)` (including both poles `y = ±1`)
by continuity and radial contraction `y' = (1 - η) y` (`0 sorry`). -/
lemma le_on_Icc_of_le_on_Ioo_continuous {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h_ioo : ∀ y ∈ Ioo (-1 : ℝ) 1, f y ≤ g y) :
    ∀ y ∈ Icc (-1 : ℝ) 1, f y ≤ g y := by
  intro y hy
  by_contra hlt
  have hgt : 0 < f y - g y := sub_pos.mpr (lt_of_not_ge hlt)
  rcases Metric.continuous_iff.mp (hf.sub hg) y ((f y - g y) / 2) (half_pos hgt) with
    ⟨δ, hδ_pos, hball⟩
  let η : ℝ := min (1 / 2 : ℝ) (δ / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hδ_pos)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_δ : η ≤ δ / 2 := min_le_right _ _
  let y' : ℝ := (1 - η) * y
  have hy'_ioo : y' ∈ Ioo (-1 : ℝ) 1 := by
    dsimp [y']
    exact ⟨by nlinarith [hy.1, hy.2, hη_pos, hη_half],
           by nlinarith [hy.1, hy.2, hη_pos, hη_half]⟩
  have habs_y : |y| ≤ 1 := abs_le.mpr hy
  have hdist : dist y' y < δ := by
    rw [Real.dist_eq, show y' - y = -η * y by dsimp [y']; ring, abs_mul, abs_neg,
        abs_of_pos hη_pos]
    have h1 : η * |y| ≤ η * 1 := mul_le_mul_of_nonneg_left habs_y hη_pos.le
    linarith
  have hd := hball y' hdist
  rw [Real.dist_eq, abs_lt] at hd
  dsimp at hd
  have hioo := h_ioo y' hy'_ioo
  linarith [hd.1]

/-- Smooth `C²` upper radial clamp `clampUpperC2 b t = b + quarticSatC2 (t - b)`:
maps `ℝ → (-∞, b + 1/2]`, equals `t` identically (with derivative `1` and second derivative `0`)
for all `t ≤ b`, and saturates smoothly at `b + 1/2` for `t ≥ b + 1`. -/
def clampUpperC2 (b t : ℝ) : ℝ :=
  b + quarticSatC2 (t - b)

def clampUpperC2Deriv (b t : ℝ) : ℝ :=
  quarticSatC2Deriv (t - b)

def clampUpperC2Deriv2 (b t : ℝ) : ℝ :=
  quarticSatC2Deriv2 (t - b)

lemma hasDerivAt_clampUpperC2 (b t : ℝ) :
    HasDerivAt (clampUpperC2 b) (clampUpperC2Deriv b t) t := by
  unfold clampUpperC2 clampUpperC2Deriv
  have h1 : HasDerivAt (fun z => z - b) 1 t := by
    simpa using (hasDerivAt_id t).sub_const b
  have h2 := (hasDerivAt_quarticSatC2 (t - b)).comp t h1
  simpa [mul_one] using h2.const_add b

lemma hasDerivAt_clampUpperC2Deriv (b t : ℝ) :
    HasDerivAt (clampUpperC2Deriv b) (clampUpperC2Deriv2 b t) t := by
  unfold clampUpperC2Deriv clampUpperC2Deriv2
  have h1 : HasDerivAt (fun z => z - b) 1 t := by
    simpa using (hasDerivAt_id t).sub_const b
  change HasDerivAt (quarticSatC2Deriv ∘ fun z => z - b) (quarticSatC2Deriv2 (t - b)) t
  simpa [mul_one] using (hasDerivAt_quarticSatC2Deriv (t - b)).comp t h1

lemma continuous_clampUpperC2 (b : ℝ) : Continuous (clampUpperC2 b) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_clampUpperC2 b t).continuousAt

lemma continuous_clampUpperC2Deriv (b : ℝ) : Continuous (clampUpperC2Deriv b) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_clampUpperC2Deriv b t).continuousAt

lemma continuous_clampUpperC2Deriv2 (b : ℝ) : Continuous (clampUpperC2Deriv2 b) := by
  unfold clampUpperC2Deriv2
  exact continuous_quarticSatC2Deriv2.comp (continuous_id.sub continuous_const)

lemma clampUpperC2_properties (b : ℝ) :
    (∀ t : ℝ, clampUpperC2 b t ≤ b + 1 / 2) ∧
    (∀ t ≤ b,
      clampUpperC2 b t = t ∧
      clampUpperC2Deriv b t = 1 ∧
      clampUpperC2Deriv2 b t = 0) := by
  refine ⟨fun t => ?_, fun t ht => ?_⟩
  · unfold clampUpperC2
    by_cases hle : t - b ≤ 0
    · unfold quarticSatC2; simp only [hle, ↓reduceIte]; linarith
    · have hu : 0 ≤ t - b := le_of_not_ge hle
      have hb := (quarticSatC2_nonneg_bounds hu).2
      linarith
  · have hle : t - b ≤ 0 := sub_nonpos.mpr ht
    refine ⟨?_, ?_, ?_⟩
    · unfold clampUpperC2 quarticSatC2; simp only [hle, ↓reduceIte]; ring
    · unfold clampUpperC2Deriv quarticSatC2Deriv; simp only [hle, ↓reduceIte]
    · unfold clampUpperC2Deriv2 quarticSatC2Deriv2; simp only [hle, ↓reduceIte]

/-- Clamped latitude `y ↦ max (-1) (min 1 y) ∈ [-1, 1]` and globally `unitSphere2`-valued
extension `sphereChartClamped2 y φ = sphereChart2 (max (-1) (min 1 y)) φ` (`0 sorry`). -/
def clampLat1 (y : ℝ) : ℝ :=
  max (-1 : ℝ) (min 1 y)

lemma continuous_clampLat1 : Continuous clampLat1 :=
  continuous_const.max (continuous_const.min continuous_id)

lemma clampLat1_mem_Icc (y : ℝ) : clampLat1 y ∈ Icc (-1 : ℝ) 1 := by
  unfold clampLat1
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clampLat1_eq_of_mem {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : clampLat1 y = y := by
  unfold clampLat1
  rw [min_eq_right hy.2, max_eq_right hy.1]

def sphereChartClamped2 (y φ : ℝ) : Vec3 :=
  sphereChart2 (clampLat1 y) φ

lemma continuous_sphereChartClamped2 : Continuous (Function.uncurry sphereChartClamped2) :=
  continuous_sphereChart2.comp ((continuous_clampLat1.comp continuous_fst).prodMk continuous_snd)

lemma sphereChartClamped2_mem_unitSphere2 (y φ : ℝ) :
    sphereChartClamped2 y φ ∈ unitSphere2 :=
  sphereChart2_mem_unitSphere2 (clampLat1_mem_Icc y) φ

lemma sphereChartClamped2_eq_of_mem {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (φ : ℝ) :
    sphereChartClamped2 y φ = sphereChart2 y φ := by
  unfold sphereChartClamped2
  rw [clampLat1_eq_of_mem hy]

/-- Globally continuous unit meridian tangent vector `e_θ(y, φ) = (-y cos φ, -y sin φ, √(1 - y²))`
and smooth unit azimuthal tangent vector `e_φ(φ) = (-sin φ, cos φ, 0)` on `S² ⊂ ℝ³`. -/
def sphereMeridianVec3 (y φ : ℝ) : Vec3 :=
  let yc := clampLat1 y
  mkVec3 (-yc * Real.cos φ) (-yc * Real.sin φ) (Real.sqrt (1 - yc ^ 2))

def sphereAzimuthVec3 (φ : ℝ) : Vec3 :=
  mkVec3 (-Real.sin φ) (Real.cos φ) 0

def sphereChartClampedDphi3 (y φ : ℝ) : Vec3 :=
  Real.sqrt (1 - (clampLat1 y) ^ 2) • sphereAzimuthVec3 φ

def sphereChartClampedDphi2_3 (y φ : ℝ) : Vec3 :=
  let s := Real.sqrt (1 - (clampLat1 y) ^ 2)
  mkVec3 (-s * Real.cos φ) (-s * Real.sin φ) 0

lemma continuous_mkVec3_of_coords {α : Type*} [TopologicalSpace α] {f0 f1 f2 : α → ℝ}
    (h0 : Continuous f0) (h1 : Continuous f1) (h2 : Continuous f2) :
    Continuous (fun a => mkVec3 (f0 a) (f1 a) (f2 a)) := by
  have hrew : (fun a => mkVec3 (f0 a) (f1 a) (f2 a)) =
      fun a => f0 a • basisVec3 0 + f1 a • basisVec3 1 + f2 a • basisVec3 2 := by
    ext a i
    fin_cases i <;> simp [mkVec3, basisVec3]
  rw [hrew]
  exact ((h0.smul continuous_const).add (h1.smul continuous_const)).add (h2.smul continuous_const)

lemma continuous_sphereMeridianVec3 : Continuous (Function.uncurry sphereMeridianVec3) := by
  have cyc : Continuous fun p : ℝ × ℝ => clampLat1 p.1 := continuous_clampLat1.comp continuous_fst
  exact continuous_mkVec3_of_coords
    (cyc.neg.mul (Real.continuous_cos.comp continuous_snd))
    (cyc.neg.mul (Real.continuous_sin.comp continuous_snd))
    (Real.continuous_sqrt.comp (continuous_const.sub (cyc.pow 2)))

lemma continuous_sphereAzimuthVec3 : Continuous sphereAzimuthVec3 :=
  continuous_mkVec3_of_coords
    (Real.continuous_sin.neg) Real.continuous_cos continuous_const

lemma continuous_sphereChartClampedDphi3 :
    Continuous (Function.uncurry sphereChartClampedDphi3) := by
  have cyc : Continuous fun p : ℝ × ℝ => clampLat1 p.1 := continuous_clampLat1.comp continuous_fst
  exact (Real.continuous_sqrt.comp (continuous_const.sub (cyc.pow 2))).smul
    (continuous_sphereAzimuthVec3.comp continuous_snd)

lemma continuous_sphereChartClampedDphi2_3 :
    Continuous (Function.uncurry sphereChartClampedDphi2_3) := by
  have cyc : Continuous fun p : ℝ × ℝ => clampLat1 p.1 := continuous_clampLat1.comp continuous_fst
  have cs : Continuous fun p : ℝ × ℝ => Real.sqrt (1 - (clampLat1 p.1) ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (cyc.pow 2))
  exact continuous_mkVec3_of_coords
    (cs.neg.mul (Real.continuous_cos.comp continuous_snd))
    (cs.neg.mul (Real.continuous_sin.comp continuous_snd))
    continuous_const

/-- First and second coordinate derivatives of `sphereChart2` on the open meridian belt
`y ∈ Ioo (-1, 1)` (`0 sorry`). -/
def sphereChartDy3 (y φ : ℝ) : Vec3 :=
  (1 / Real.sqrt (1 - y ^ 2)) •
    mkVec3 (-y * Real.cos φ) (-y * Real.sin φ) (Real.sqrt (1 - y ^ 2))

def sphereChartDphi3 (y φ : ℝ) : Vec3 :=
  Real.sqrt (1 - y ^ 2) • sphereAzimuthVec3 φ

def sphereChartDyy3 (y φ : ℝ) : Vec3 :=
  let s := Real.sqrt (1 - y ^ 2)
  mkVec3 (-(Real.cos φ / s ^ 3)) (-(Real.sin φ / s ^ 3)) 0

def sphereChartDyp3 (y φ : ℝ) : Vec3 :=
  let s := Real.sqrt (1 - y ^ 2)
  mkVec3 ((y / s) * Real.sin φ) (-(y / s) * Real.cos φ) 0

def sphereChartDpp3 (y φ : ℝ) : Vec3 :=
  let s := Real.sqrt (1 - y ^ 2)
  mkVec3 (-s * Real.cos φ) (-s * Real.sin φ) 0

lemma continuousOn_sphereChartDy3 :
    ContinuousOn (Function.uncurry sphereChartDy3) {p : ℝ × ℝ | p.1 ∈ Ioo (-1 : ℝ) 1} := by
  have hs_ne : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Ioo (-1 : ℝ) 1}, Real.sqrt (1 - p.1 ^ 2) ≠ 0 :=
    fun p hp => (Real.sqrt_pos.mpr (by nlinarith [hp.1, hp.2])).ne'
  have cs : Continuous fun p : ℝ × ℝ => Real.sqrt (1 - p.1 ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))
  have cvec : Continuous fun p : ℝ × ℝ =>
      mkVec3 (-p.1 * Real.cos p.2) (-p.1 * Real.sin p.2) (Real.sqrt (1 - p.1 ^ 2)) :=
    continuous_mkVec3_of_coords
      (continuous_fst.neg.mul (Real.continuous_cos.comp continuous_snd))
      (continuous_fst.neg.mul (Real.continuous_sin.comp continuous_snd))
      cs
  exact (continuousOn_const.div cs.continuousOn hs_ne).smul cvec.continuousOn

lemma continuousOn_sphereChartDyy3 :
    ContinuousOn (Function.uncurry sphereChartDyy3) {p : ℝ × ℝ | p.1 ∈ Ioo (-1 : ℝ) 1} := by
  have hs3_ne : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Ioo (-1 : ℝ) 1}, (Real.sqrt (1 - p.1 ^ 2)) ^ 3 ≠ 0 :=
    fun p hp => pow_ne_zero 3 (Real.sqrt_pos.mpr (by nlinarith [hp.1, hp.2])).ne'
  have cs3 : Continuous fun p : ℝ × ℝ => (Real.sqrt (1 - p.1 ^ 2)) ^ 3 :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).pow 3
  have hrew : Function.uncurry sphereChartDyy3 = fun p : ℝ × ℝ =>
      (-(Real.cos p.2 / (Real.sqrt (1 - p.1 ^ 2)) ^ 3)) • basisVec3 0 +
      (-(Real.sin p.2 / (Real.sqrt (1 - p.1 ^ 2)) ^ 3)) • basisVec3 1 := by
    ext p i; fin_cases i <;> simp [Function.uncurry, sphereChartDyy3, mkVec3, basisVec3]
  rw [hrew]
  exact (((Real.continuous_cos.comp continuous_snd).continuousOn.div cs3.continuousOn hs3_ne).neg.smul
      continuousOn_const).add
    ((((Real.continuous_sin.comp continuous_snd).continuousOn.div cs3.continuousOn hs3_ne).neg.smul
      continuousOn_const))

lemma continuousOn_sphereChartDyp3 :
    ContinuousOn (Function.uncurry sphereChartDyp3) {p : ℝ × ℝ | p.1 ∈ Ioo (-1 : ℝ) 1} := by
  have hs_ne : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Ioo (-1 : ℝ) 1}, Real.sqrt (1 - p.1 ^ 2) ≠ 0 :=
    fun p hp => (Real.sqrt_pos.mpr (by nlinarith [hp.1, hp.2])).ne'
  have cs : Continuous fun p : ℝ × ℝ => Real.sqrt (1 - p.1 ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))
  have hrew : Function.uncurry sphereChartDyp3 = fun p : ℝ × ℝ =>
      ((p.1 / Real.sqrt (1 - p.1 ^ 2)) * Real.sin p.2) • basisVec3 0 +
      (-(p.1 / Real.sqrt (1 - p.1 ^ 2)) * Real.cos p.2) • basisVec3 1 := by
    ext p i; fin_cases i <;> simp [Function.uncurry, sphereChartDyp3, mkVec3, basisVec3]
  rw [hrew]
  have cq := continuous_fst.continuousOn.div cs.continuousOn hs_ne
  exact ((cq.mul (Real.continuous_sin.comp continuous_snd).continuousOn).smul continuousOn_const).add
    ((cq.neg.mul (Real.continuous_cos.comp continuous_snd).continuousOn).smul continuousOn_const)

lemma hasDerivAt_sphereChart2_y_vec {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    HasDerivAt (fun z => sphereChart2 z φ) (sphereChartDy3 y φ) y :=
  hasDerivAt_vec3_of_coords (hasDerivAt_sphereChart2_y hy φ)

lemma hasDerivAt_sphereChart2_phi_vec (y φ : ℝ) :
    HasDerivAt (fun ψ => sphereChart2 y ψ) (sphereChartDphi3 y φ) φ :=
  hasDerivAt_vec3_of_coords (hasDerivAt_sphereChart2_phi y φ)

lemma hasDerivAt_sphereChartDy3_y {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    HasDerivAt (fun z => sphereChartDy3 z φ) (sphereChartDyy3 y φ) y := by
  apply hasDerivAt_vec3_of_coords
  intro i
  have hy2_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  set s : ℝ := Real.sqrt (1 - y ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy2_pos
  have hs_sq : s ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hy2_pos.le
  have hpoly : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-2 * y) y := by
    have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
      convert (hasDerivAt_id' y).fun_mul (hasDerivAt_id' y) using 1
      · ext z; ring
      · ring
    convert (hasDerivAt_const y (1 : ℝ)).sub hsq using 1; ring
  have hsqrt : HasDerivAt (fun z : ℝ => Real.sqrt (1 - z ^ 2)) (-y / s) y := by
    convert hpoly.sqrt hy2_pos.ne' using 1
    dsimp [s]; field_simp [hs_pos.ne']
  have hquot : HasDerivAt (fun z : ℝ => -z / Real.sqrt (1 - z ^ 2)) (-(1 / s ^ 3)) y := by
    have hneg : HasDerivAt (fun z : ℝ => -z) (-1) y := (hasDerivAt_id' y).fun_neg
    have h1 := hneg.fun_div hsqrt hs_pos.ne'
    convert h1 using 1
    change -(1 / s ^ 3) = (-1 * s - -y * (-y / s)) / s ^ 2
    field_simp [hs_pos.ne']
    linear_combination hs_sq
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hfn : (fun z => sphereChartDy3 z φ 0) =
        fun z => (-z / Real.sqrt (1 - z ^ 2)) * Real.cos φ := by
      ext z; simp [sphereChartDy3, mkVec3, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    rw [hfn]
    convert hquot.mul_const (Real.cos φ) using 1
    simp [sphereChartDyy3, mkVec3, s]; ring
  · have hfn : (fun z => sphereChartDy3 z φ 1) =
        fun z => (-z / Real.sqrt (1 - z ^ 2)) * Real.sin φ := by
      ext z; simp [sphereChartDy3, mkVec3, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    rw [hfn]
    convert hquot.mul_const (Real.sin φ) using 1
    simp [sphereChartDyy3, mkVec3, s]; ring
  · have heq : (fun z => sphereChartDy3 z φ 2) =ᶠ[nhds y] fun _ => (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      have hpos : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hz.1, hz.2])
      simp [sphereChartDy3, mkVec3]
      exact inv_mul_cancel₀ hpos.ne'
    simpa [sphereChartDyy3, mkVec3] using (hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq heq

lemma hasDerivAt_sphereChartDy3_phi (y φ : ℝ) :
    HasDerivAt (fun ψ => sphereChartDy3 y ψ) (sphereChartDyp3 y φ) φ := by
  apply hasDerivAt_vec3_of_coords
  intro i
  set s : ℝ := Real.sqrt (1 - y ^ 2)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hfn : (fun ψ => sphereChartDy3 y ψ 0) = fun ψ => (-y / s) * Real.cos ψ := by
      ext ψ; simp [sphereChartDy3, mkVec3, s, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    rw [hfn]
    convert (Real.hasDerivAt_cos φ).const_mul (-y / s) using 1
    simp [sphereChartDyp3, mkVec3, s]; ring
  · have hfn : (fun ψ => sphereChartDy3 y ψ 1) = fun ψ => (-y / s) * Real.sin ψ := by
      ext ψ; simp [sphereChartDy3, mkVec3, s, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
    rw [hfn]
    convert (Real.hasDerivAt_sin φ).const_mul (-y / s) using 1
    simp [sphereChartDyp3, mkVec3, s]; ring
  · have hfn : (fun ψ => sphereChartDy3 y ψ 2) = fun _ => (1 / s) * s := by
      ext ψ; simp [sphereChartDy3, mkVec3, s]
    rw [hfn]
    simpa [sphereChartDyp3, mkVec3] using hasDerivAt_const φ ((1 / s) * s)

lemma hasDerivAt_sphereChartDphi3_y {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    HasDerivAt (fun z => sphereChartDphi3 z φ) (sphereChartDyp3 y φ) y := by
  apply hasDerivAt_vec3_of_coords
  intro i
  have hy2_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  set s : ℝ := Real.sqrt (1 - y ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy2_pos
  have hpoly : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-2 * y) y := by
    have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
      convert (hasDerivAt_id' y).fun_mul (hasDerivAt_id' y) using 1
      · ext z; ring
      · ring
    convert (hasDerivAt_const y (1 : ℝ)).sub hsq using 1; ring
  have hsqrt : HasDerivAt (fun z : ℝ => Real.sqrt (1 - z ^ 2)) (-y / s) y := by
    convert hpoly.sqrt hy2_pos.ne' using 1
    dsimp [s]; field_simp [hs_pos.ne']
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hfn : (fun z => sphereChartDphi3 z φ 0) =
        fun z => Real.sqrt (1 - z ^ 2) * (-Real.sin φ) := by
      ext z; simp [sphereChartDphi3, sphereAzimuthVec3, mkVec3]
    rw [hfn]
    convert hsqrt.mul_const (-Real.sin φ) using 1
    simp [sphereChartDyp3, mkVec3, s]; ring
  · have hfn : (fun z => sphereChartDphi3 z φ 1) =
        fun z => Real.sqrt (1 - z ^ 2) * Real.cos φ := by
      ext z; simp [sphereChartDphi3, sphereAzimuthVec3, mkVec3]
    rw [hfn]
    convert hsqrt.mul_const (Real.cos φ) using 1
    simp [sphereChartDyp3, mkVec3, s]; ring
  · have hfn : (fun z => sphereChartDphi3 z φ 2) = fun _ => (0 : ℝ) := by
      ext z; simp [sphereChartDphi3, sphereAzimuthVec3, mkVec3]
    rw [hfn]
    simpa [sphereChartDyp3, mkVec3] using hasDerivAt_const y (0 : ℝ)

lemma hasDerivAt_sphereChartDphi3_phi (y φ : ℝ) :
    HasDerivAt (fun ψ => sphereChartDphi3 y ψ) (sphereChartDpp3 y φ) φ := by
  apply hasDerivAt_vec3_of_coords
  intro i
  set s : ℝ := Real.sqrt (1 - y ^ 2)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hfn : (fun ψ => sphereChartDphi3 y ψ 0) = fun ψ => -s * Real.sin ψ := by
      ext ψ; simp [sphereChartDphi3, sphereAzimuthVec3, mkVec3, s]
    rw [hfn]
    convert (Real.hasDerivAt_sin φ).const_mul (-s) using 1
    simp [sphereChartDpp3, mkVec3, s]
  · have hfn : (fun ψ => sphereChartDphi3 y ψ 1) = fun ψ => s * Real.cos ψ := by
      ext ψ; simp [sphereChartDphi3, sphereAzimuthVec3, mkVec3, s]
    rw [hfn]
    convert (Real.hasDerivAt_cos φ).const_mul s using 1
    simp [sphereChartDpp3, mkVec3, s]
  · have hfn : (fun ψ => sphereChartDphi3 y ψ 2) = fun _ => (0 : ℝ) := by
      ext ψ; simp [sphereChartDphi3, sphereAzimuthVec3, mkVec3]
    rw [hfn]
    simpa [sphereChartDpp3, mkVec3] using hasDerivAt_const φ (0 : ℝ)

/-- **Exact `S²` Vector Harmonic Identity (`Δ_{S²} q = -2 q`, `0 sorry`)**:
Everywhere on the open belt `y ∈ (-1, 1)`, the embedding `q(y, φ) = sphereChart2 y φ ∈ S² ⊂ ℝ³`
satisfies `(-2 * y) • ∂_y q + (1 - y²) • ∂_y² q + (1 / (1 - y²)) • ∂_φ² q = (-2 : ℝ) • q`. -/
theorem sphereChart2_harmonic_vec_eq {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    (-2 * y) • sphereChartDy3 y φ + (1 - y ^ 2) • sphereChartDyy3 y φ +
      (1 / (1 - y ^ 2)) • sphereChartDpp3 y φ = (-2 : ℝ) • sphereChart2 y φ := by
  have hy2_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  set s : ℝ := Real.sqrt (1 - y ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy2_pos
  have hs_sq : s ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hy2_pos.le
  ext i
  fin_cases i
  · simp only [sphereChartDy3, sphereChartDyy3, sphereChartDpp3, sphereChart2, mkVec3]
    change -2 * y * (1 / s * (-y * Real.cos φ)) + (1 - y ^ 2) * -(Real.cos φ / s ^ 3) +
      1 / (1 - y ^ 2) * (-s * Real.cos φ) = -2 * (s * Real.cos φ)
    rw [← hs_sq]
    field_simp [hs_pos.ne']
    linear_combination 2 * Real.cos φ * hs_sq
  · simp only [sphereChartDy3, sphereChartDyy3, sphereChartDpp3, sphereChart2, mkVec3]
    change -2 * y * (1 / s * (-y * Real.sin φ)) + (1 - y ^ 2) * -(Real.sin φ / s ^ 3) +
      1 / (1 - y ^ 2) * (-s * Real.sin φ) = -2 * (s * Real.sin φ)
    rw [← hs_sq]
    field_simp [hs_pos.ne']
    linear_combination 2 * Real.sin φ * hs_sq
  · simp only [sphereChartDy3, sphereChartDyy3, sphereChartDpp3, sphereChart2, mkVec3]
    change -2 * y * (1 / s * s) + (1 - y ^ 2) * 0 + 1 / (1 - y ^ 2) * 0 = -2 * y
    rw [one_div_mul_cancel hs_pos.ne']
    ring

private lemma hasDerivAt_pair {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E} {g : ℝ → F} {f' : E} {g' : F} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun z => (f z, g z)) (f', g') x := by
  simpa using (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt

private lemma hasDerivAt_clm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ → E →L[ℝ] ℝ} {v : ℝ → E} {L' : E →L[ℝ] ℝ} {v' : E} {x : ℝ}
    (hL : HasDerivAt L L' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun z => L z (v z)) (L' (v x) + L x v') x := by
  have h1 := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).hasFDerivAt (L x, v x)
  have h2 := h1.comp_hasDerivAt x (hasDerivAt_pair hL hv)
  change HasDerivAt (fun z => L z (v z)) (L x v' + L' (v x)) x at h2
  rwa [add_comm] at h2

private lemma sphereChart2_two_pi_eq (y : ℝ) :
    sphereChart2 y (2 * Real.pi) = sphereChart2 y 0 ∧
    sphereMeridianVec3 y (2 * Real.pi) = sphereMeridianVec3 y 0 ∧
    sphereAzimuthVec3 (2 * Real.pi) = sphereAzimuthVec3 0 ∧
    sphereChartDy3 y (2 * Real.pi) = sphereChartDy3 y 0 ∧
    sphereChartDphi3 y (2 * Real.pi) = sphereChartDphi3 y 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;>
      simp [sphereChart2, sphereMeridianVec3, sphereAzimuthVec3, sphereChartDy3,
        sphereChartDphi3, mkVec3, Real.cos_two_pi, Real.sin_two_pi])

/-- Un-cutoff pole-free smooth `S²` zero-`S¹`-mean 3D wave profile on `ℝ × [-1, 1] × [0, 2π]`
for an axisymmetric spherical metric with inverse azimuthal weight `wp₀(y) / (1 - y²)` (`0 sorry`). -/
structure UncutoffSphereZeroMeanWaveProfile3D (wp₀ : ℝ → ℝ) where
  w : ℝ → ℝ → ℝ → ℝ
  wt : ℝ → ℝ → ℝ → ℝ
  wy : ℝ → ℝ → ℝ → ℝ
  wp : ℝ → ℝ → ℝ → ℝ
  wtt : ℝ → ℝ → ℝ → ℝ
  wty : ℝ → ℝ → ℝ → ℝ
  wtp : ℝ → ℝ → ℝ → ℝ
  wyy : ℝ → ℝ → ℝ → ℝ
  wyp : ℝ → ℝ → ℝ → ℝ
  wpp : ℝ → ℝ → ℝ → ℝ
  wy_norm : ℝ → ℝ → ℝ → ℝ
  wp_norm : ℝ → ℝ → ℝ → ℝ
  w_ang_lap : ℝ → ℝ → ℝ → ℝ
  cont_w : Continuous fun p : ℝ × ℝ × ℝ => w p.1 p.2.1 p.2.2
  cont_wt : Continuous fun p : ℝ × ℝ × ℝ => wt p.1 p.2.1 p.2.2
  cont_wp : Continuous fun p : ℝ × ℝ × ℝ => wp p.1 p.2.1 p.2.2
  cont_wtt : Continuous fun p : ℝ × ℝ × ℝ => wtt p.1 p.2.1 p.2.2
  cont_wtp : Continuous fun p : ℝ × ℝ × ℝ => wtp p.1 p.2.1 p.2.2
  cont_wpp : Continuous fun p : ℝ × ℝ × ℝ => wpp p.1 p.2.1 p.2.2
  cont_wy_norm : Continuous fun p : ℝ × ℝ × ℝ => wy_norm p.1 p.2.1 p.2.2
  cont_wp_norm : Continuous fun p : ℝ × ℝ × ℝ => wp_norm p.1 p.2.1 p.2.2
  cont_w_ang_lap : Continuous fun p : ℝ × ℝ × ℝ => w_ang_lap p.1 p.2.1 p.2.2
  contOn_wy : ContinuousOn (fun p : ℝ × ℝ × ℝ => wy p.1 p.2.1 p.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_wty : ContinuousOn (fun p : ℝ × ℝ × ℝ => wty p.1 p.2.1 p.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_wyy : ContinuousOn (fun p : ℝ × ℝ × ℝ => wyy p.1 p.2.1 p.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_wyp : ContinuousOn (fun p : ℝ × ℝ × ℝ => wyp p.1 p.2.1 p.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  deriv_w_t : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ, HasDerivAt (fun z => w z y φ) (wt t y φ) t
  deriv_w_y : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ, HasDerivAt (fun z => w t z φ) (wy t y φ) y
  deriv_w_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ, HasDerivAt (fun z => w t y z) (wp t y φ) φ
  deriv_wt_t : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ, HasDerivAt (fun z => wt z y φ) (wtt t y φ) t
  deriv_wt_y : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ, HasDerivAt (fun z => wt t z φ) (wty t y φ) y
  deriv_wt_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ, HasDerivAt (fun z => wt t y z) (wtp t y φ) φ
  deriv_wy_t : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ, HasDerivAt (fun z => wy z y φ) (wty t y φ) t
  deriv_wy_y : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ, HasDerivAt (fun z => wy t z φ) (wyy t y φ) y
  deriv_wy_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ, HasDerivAt (fun z => wy t y z) (wyp t y φ) φ
  deriv_wp_t : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ, HasDerivAt (fun z => wp z y φ) (wtp t y φ) t
  deriv_wp_y : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ, HasDerivAt (fun z => wp t z φ) (wyp t y φ) y
  deriv_wp_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ, HasDerivAt (fun z => wp t y z) (wpp t y φ) φ
  wy_norm_eq : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ,
    wy_norm t y φ = Real.sqrt (1 - y ^ 2) * wy t y φ
  wp_norm_eq : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ,
    wp t y φ = Real.sqrt (1 - y ^ 2) * wp_norm t y φ
  ang_lap_eq : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ,
    w_ang_lap t y φ =
      -2 * y * wy t y φ + (1 - y ^ 2) * wyy t y φ + (wp₀ y / (1 - y ^ 2)) * wpp t y φ
  per_w : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, w t y (2 * Real.pi) = w t y 0
  per_wt : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, wt t y (2 * Real.pi) = wt t y 0
  per_wy : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, wy t y (2 * Real.pi) = wy t y 0
  per_wp : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, wp t y (2 * Real.pi) = wp t y 0
  zero_mean : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1,
    ∫ φ in (0 : ℝ)..(2 * Real.pi), w t y φ = 0

/-- Physical un-conjugated principal wave operator on an `UncutoffSphereZeroMeanWaveProfile3D`:
`(∂_t² w + 2 β(t) ∂_t ∂_φ w + w_ang_lap)(t, y, φ)`. -/
def physicalSphereSingularWaveOp3D {wp₀ : ℝ → ℝ}
    (W : UncutoffSphereZeroMeanWaveProfile3D wp₀)
    (σ_side Ω_rot k t y φ : ℝ) : ℝ :=
  W.wtt t y φ + 2 * twoSidedAxialDrift σ_side Ω_rot k t * W.wtp t y φ + W.w_ang_lap t y φ

/-- Lifts any `C¹` profile `F : ℝ → Vec3 → ℝ` on `Iio b_ext ×ˢ O_S2` (`b + 1/2 < b_ext`,
`IsOpen O_S2`, `unitSphere2 ⊆ O_S2`) into an `UncutoffTransportProfile3D` via
`(t, y, φ) ↦ F (clampUpperC2 b t) (sphereChartClamped2 y φ)` (`0 sorry`). -/
def mkUncutoffTransportProfile_of_C1Vec3 (F : ℝ → Vec3 → ℝ)
    {b b_ext : ℝ} {O_S2 : Set Vec3}
    (hb_ext : b + 1 / 2 < b_ext) (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    (hC1 : ContDiffOn ℝ 1 (Function.uncurry F) (Iio b_ext ×ˢ O_S2)) :
    UncutoffTransportProfile3D :=
  let G : ℝ × Vec3 → ℝ := Function.uncurry F
  let S_dom : Set (ℝ × Vec3) := Iio b_ext ×ˢ O_S2
  have hOpen_S : IsOpen S_dom := isOpen_Iio.prod hOpen_O
  let Pt : ℝ × ℝ × ℝ → ℝ × Vec3 :=
    fun p => (clampUpperC2 b p.1, sphereChartClamped2 p.2.1 p.2.2)
  have hPt_cont : Continuous Pt :=
    ((continuous_clampUpperC2 b).comp continuous_fst).prodMk
      (continuous_sphereChartClamped2.comp continuous_snd)
  have hPt_mem : ∀ p : ℝ × ℝ × ℝ, Pt p ∈ S_dom := fun p =>
    ⟨lt_of_le_of_lt ((clampUpperC2_properties b).1 p.1) hb_ext,
     hS2_O (sphereChartClamped2_mem_unitSphere2 p.2.1 p.2.2)⟩
  have hG_c : Continuous fun p : ℝ × ℝ × ℝ => G (Pt p) :=
    continuousOn_univ.mp (hC1.continuousOn.comp hPt_cont.continuousOn fun p _ => hPt_mem p)
  have hD1_c : Continuous fun p : ℝ × ℝ × ℝ => fderiv ℝ G (Pt p) :=
    continuousOn_univ.mp ((hC1.continuousOn_fderiv_of_isOpen hOpen_S le_rfl).comp
      hPt_cont.continuousOn fun p _ => hPt_mem p)
  have hD1_t_c : Continuous fun p : ℝ × ℝ × ℝ => fderiv ℝ G (Pt p) ((1 : ℝ), (0 : Vec3)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec3))).continuous.comp hD1_c
  { u := fun t y φ => G (clampUpperC2 b t, sphereChartClamped2 y φ)
    ut := fun t y φ =>
      clampUpperC2Deriv b t * fderiv ℝ G (clampUpperC2 b t, sphereChartClamped2 y φ) (1, 0)
    cont_u := hG_c
    cont_ut := ((continuous_clampUpperC2Deriv b).comp continuous_fst).mul hD1_t_c
    deriv_u_t := fun t y φ => by
      have hp_mem : (clampUpperC2 b t, sphereChartClamped2 y φ) ∈ S_dom := hPt_mem (t, y, φ)
      have hdiff : DifferentiableAt ℝ G (clampUpperC2 b t, sphereChartClamped2 y φ) :=
        (hC1.contDiffAt (hOpen_S.mem_nhds hp_mem)).differentiableAt one_ne_zero
      have hγ : HasDerivAt (fun z => (clampUpperC2 b z, sphereChartClamped2 y φ))
          (clampUpperC2Deriv b t, (0 : Vec3)) t :=
        hasDerivAt_pair (hasDerivAt_clampUpperC2 b t) (hasDerivAt_const t _)
      have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t hγ
      have hlin : fderiv ℝ G (clampUpperC2 b t, sphereChartClamped2 y φ)
          (clampUpperC2Deriv b t, (0 : Vec3)) =
          clampUpperC2Deriv b t *
            fderiv ℝ G (clampUpperC2 b t, sphereChartClamped2 y φ) (1, 0) := by
        have hv : (clampUpperC2Deriv b t, (0 : Vec3)) =
            (clampUpperC2Deriv b t) • ((1 : ℝ), (0 : Vec3)) := by
          ext <;> simp
        rw [hv, map_smul, smul_eq_mul]
      rwa [hlin] at hcomp }

lemma mkUncutoffTransportProfile_of_C1Vec3_on_collar (F : ℝ → Vec3 → ℝ)
    {b b_ext : ℝ} {O_S2 : Set Vec3}
    (hb_ext : b + 1 / 2 < b_ext) (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    (hC1 : ContDiffOn ℝ 1 (Function.uncurry F) (Iio b_ext ×ˢ O_S2))
    {t y : ℝ} (ht : t ≤ b) (hy : y ∈ Icc (-1 : ℝ) 1) (φ : ℝ) :
    let U := mkUncutoffTransportProfile_of_C1Vec3 F hb_ext hOpen_O hS2_O hC1
    U.u t y φ = F t (sphereChart2 y φ) ∧
    U.ut t y φ = fderiv ℝ (Function.uncurry F) (t, sphereChart2 y φ) (1, 0) := by
  have hc := (clampUpperC2_properties b).2 t ht
  have hq := sphereChartClamped2_eq_of_mem hy φ
  dsimp [mkUncutoffTransportProfile_of_C1Vec3]
  rw [hc.1, hc.2.1, hq, one_mul]
  exact ⟨rfl, rfl⟩

private lemma c2_first_deriv_along {G : ℝ × Vec3 → ℝ} {S_dom : Set (ℝ × Vec3)}
    (hOpen_S : IsOpen S_dom) (hC2 : ContDiffOn ℝ 2 G S_dom)
    {γ : ℝ → ℝ × Vec3} {γ' : ℝ × Vec3} {x : ℝ}
    (hmem : γ x ∈ S_dom) (hγ : HasDerivAt γ γ' x) :
    HasDerivAt (fun z => G (γ z)) (fderiv ℝ G (γ x) γ') x := by
  have hdiff : DifferentiableAt ℝ G (γ x) :=
    (hC2.contDiffAt (hOpen_S.mem_nhds hmem)).differentiableAt (by norm_num)
  exact hdiff.hasFDerivAt.comp_hasDerivAt x hγ

private lemma c2_second_deriv_along {G : ℝ × Vec3 → ℝ} {S_dom : Set (ℝ × Vec3)}
    (hOpen_S : IsOpen S_dom) (hC2 : ContDiffOn ℝ 2 G S_dom)
    {γ v : ℝ → ℝ × Vec3} {γ' v' : ℝ × Vec3} {x : ℝ}
    (hmem : γ x ∈ S_dom) (hγ : HasDerivAt γ γ' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun z => fderiv ℝ G (γ z) (v z))
      (fderiv ℝ (fderiv ℝ G) (γ x) γ' (v x) + fderiv ℝ G (γ x) v') x := by
  have hD1_cd : ContDiffOn ℝ 1 (fderiv ℝ G) S_dom :=
    hC2.fderiv_of_isOpen hOpen_S (by norm_num)
  have hD1_diff : DifferentiableAt ℝ (fderiv ℝ G) (γ x) :=
    (hD1_cd.contDiffAt (hOpen_S.mem_nhds hmem)).differentiableAt one_ne_zero
  have hL : HasDerivAt (fun z => fderiv ℝ G (γ z)) (fderiv ℝ (fderiv ℝ G) (γ x) γ') x :=
    hD1_diff.hasFDerivAt.comp_hasDerivAt x hγ
  exact hasDerivAt_clm_apply hL hv

private lemma c2_symm_at {G : ℝ × Vec3 → ℝ} {S_dom : Set (ℝ × Vec3)}
    (hOpen_S : IsOpen S_dom) (hC2 : ContDiffOn ℝ 2 G S_dom)
    {p : ℝ × Vec3} (hp : p ∈ S_dom) (u v : ℝ × Vec3) :
    fderiv ℝ (fderiv ℝ G) p u v = fderiv ℝ (fderiv ℝ G) p v u :=
  (hC2.contDiffAt (hOpen_S.mem_nhds hp)).isSymmSndFDerivAt (by norm_num) u v

/-- **Pole-Free `Vec3` Lifting Constructor (`0 sorry`)**:
Lifts any `C²` zero-`S¹`-mean profile `F : ℝ → Vec3 → ℝ` on `Iio b_ext ×ˢ O_S2`
(`b + 1/2 < b_ext`, `IsOpen O_S2`, `unitSphere2 ⊆ O_S2`) and any smooth spherical azimuthal weight
`wp₀(y) = 1 + (1 - y²) q_wp(y)` (`Continuous q_wp`) directly into an
`UncutoffSphereZeroMeanWaveProfile3D wp₀` across all of `S²` (including both poles `y = ±1`). -/
def mkUncutoffSphereWaveProfile_of_C2Vec3 (F : ℝ → Vec3 → ℝ)
    {wp₀ q_wp : ℝ → ℝ}
    {b b_ext : ℝ} {O_S2 : Set Vec3}
    (hb_ext : b + 1 / 2 < b_ext) (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    (hwp_decomp : ∀ y : ℝ, wp₀ y = 1 + (1 - y ^ 2) * q_wp y)
    (hqwp_cont : Continuous q_wp)
    (hC2 : ContDiffOn ℝ 2 (Function.uncurry F) (Iio b_ext ×ˢ O_S2))
    (h_zero_mean : ∀ t : ℝ, ∀ y ∈ Ioo (-1 : ℝ) 1,
      ∫ φ in (0 : ℝ)..(2 * Real.pi), F (clampUpperC2 b t) (sphereChart2 y φ) = 0) :
    UncutoffSphereZeroMeanWaveProfile3D wp₀ :=
  let G : ℝ × Vec3 → ℝ := Function.uncurry F
  let S_dom : Set (ℝ × Vec3) := Iio b_ext ×ˢ O_S2
  have hOpen_S : IsOpen S_dom := isOpen_Iio.prod hOpen_O
  let c : ℝ → ℝ := clampUpperC2 b
  let c' : ℝ → ℝ := clampUpperC2Deriv b
  let c'' : ℝ → ℝ := clampUpperC2Deriv2 b
  let Pt : ℝ × ℝ × ℝ → ℝ × Vec3 := fun p => (c p.1, sphereChartClamped2 p.2.1 p.2.2)
  have hPt_cont : Continuous Pt :=
    ((continuous_clampUpperC2 b).comp continuous_fst).prodMk
      (continuous_sphereChartClamped2.comp continuous_snd)
  have hPt_mem : ∀ p : ℝ × ℝ × ℝ, Pt p ∈ S_dom := fun p =>
    ⟨lt_of_le_of_lt ((clampUpperC2_properties b).1 p.1) hb_ext,
     hS2_O (sphereChartClamped2_mem_unitSphere2 p.2.1 p.2.2)⟩
  have hD1_cd : ContDiffOn ℝ 1 (fderiv ℝ G) S_dom :=
    hC2.fderiv_of_isOpen hOpen_S (by norm_num)
  have hG_c : Continuous fun p : ℝ × ℝ × ℝ => G (Pt p) :=
    continuousOn_univ.mp (hC2.continuousOn.comp hPt_cont.continuousOn fun p _ => hPt_mem p)
  have hD1_c : Continuous fun p : ℝ × ℝ × ℝ => fderiv ℝ G (Pt p) :=
    continuousOn_univ.mp (hD1_cd.continuousOn.comp hPt_cont.continuousOn fun p _ => hPt_mem p)
  have hD2_c : Continuous fun p : ℝ × ℝ × ℝ => fderiv ℝ (fderiv ℝ G) (Pt p) :=
    continuousOn_univ.mp ((hD1_cd.continuousOn_fderiv_of_isOpen hOpen_S le_rfl).comp
      hPt_cont.continuousOn fun p _ => hPt_mem p)
  have app1 : ∀ {V : ℝ × ℝ × ℝ → ℝ × Vec3}, Continuous V →
      Continuous (fun p => fderiv ℝ G (Pt p) (V p)) := fun hV =>
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × Vec3) (F := ℝ)).continuous.comp
      (hD1_c.prodMk hV)
  have app2 : ∀ {U V : ℝ × ℝ × ℝ → ℝ × Vec3}, Continuous U → Continuous V →
      Continuous (fun p => fderiv ℝ (fderiv ℝ G) (Pt p) (U p) (V p)) := fun hU hV =>
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × Vec3) (F := ℝ)).continuous.comp
      (((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × Vec3)
        (F := (ℝ × Vec3) →L[ℝ] ℝ)).continuous.comp (hD2_c.prodMk hU)).prodMk hV)
  let Belt3 : Set (ℝ × ℝ × ℝ) := {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  have app1_on : ∀ {V : ℝ × ℝ × ℝ → ℝ × Vec3}, ContinuousOn V Belt3 →
      ContinuousOn (fun p => fderiv ℝ G (Pt p) (V p)) Belt3 := fun hV =>
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × Vec3) (F := ℝ)).continuous.comp_continuousOn
      (hD1_c.continuousOn.prodMk hV)
  have app2_on : ∀ {U V : ℝ × ℝ × ℝ → ℝ × Vec3}, ContinuousOn U Belt3 → ContinuousOn V Belt3 →
      ContinuousOn (fun p => fderiv ℝ (fderiv ℝ G) (Pt p) (U p) (V p)) Belt3 := fun hU hV =>
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × Vec3) (F := ℝ)).continuous.comp_continuousOn
      (((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × Vec3)
        (F := (ℝ × Vec3) →L[ℝ] ℝ)).continuous.comp_continuousOn
          (hD2_c.continuousOn.prodMk hU)).prodMk hV)
  let e_t : ℝ × Vec3 := ((1 : ℝ), (0 : Vec3))
  have hc'_c : Continuous fun p : ℝ × ℝ × ℝ => c' p.1 :=
    (continuous_clampUpperC2Deriv b).comp continuous_fst
  have hc''_c : Continuous fun p : ℝ × ℝ × ℝ => c'' p.1 :=
    (continuous_clampUpperC2Deriv2 b).comp continuous_fst
  have hVp_c : Continuous fun p : ℝ × ℝ × ℝ => ((0 : ℝ), sphereChartClampedDphi3 p.2.1 p.2.2) :=
    continuous_const.prodMk (continuous_sphereChartClampedDphi3.comp continuous_snd)
  have hVpp_c : Continuous fun p : ℝ × ℝ × ℝ => ((0 : ℝ), sphereChartClampedDphi2_3 p.2.1 p.2.2) :=
    continuous_const.prodMk (continuous_sphereChartClampedDphi2_3.comp continuous_snd)
  have hEth_c : Continuous fun p : ℝ × ℝ × ℝ => ((0 : ℝ), sphereMeridianVec3 p.2.1 p.2.2) :=
    continuous_const.prodMk (continuous_sphereMeridianVec3.comp continuous_snd)
  have hEph_c : Continuous fun p : ℝ × ℝ × ℝ => ((0 : ℝ), sphereAzimuthVec3 p.2.2) :=
    continuous_const.prodMk (continuous_sphereAzimuthVec3.comp (continuous_snd.comp continuous_snd))
  have hQ_c : Continuous fun p : ℝ × ℝ × ℝ => ((0 : ℝ), sphereChartClamped2 p.2.1 p.2.2) :=
    continuous_const.prodMk (continuous_sphereChartClamped2.comp continuous_snd)
  have hVy_on : ContinuousOn (fun p : ℝ × ℝ × ℝ => ((0 : ℝ), sphereChartDy3 p.2.1 p.2.2)) Belt3 :=
    continuousOn_const.prodMk
      (continuousOn_sphereChartDy3.comp continuous_snd.continuousOn fun _ hp => hp)
  have hVyy_on : ContinuousOn (fun p : ℝ × ℝ × ℝ => ((0 : ℝ), sphereChartDyy3 p.2.1 p.2.2)) Belt3 :=
    continuousOn_const.prodMk
      (continuousOn_sphereChartDyy3.comp continuous_snd.continuousOn fun _ hp => hp)
  have hVyp_on : ContinuousOn (fun p : ℝ × ℝ × ℝ => ((0 : ℝ), sphereChartDyp3 p.2.1 p.2.2)) Belt3 :=
    continuousOn_const.prodMk
      (continuousOn_sphereChartDyp3.comp continuous_snd.continuousOn fun _ hp => hp)
  let wpp_fn : ℝ → ℝ → ℝ → ℝ := fun t y φ =>
    fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ)
      (0, sphereChartClampedDphi3 y φ) (0, sphereChartClampedDphi3 y φ) +
    fderiv ℝ G (c t, sphereChartClamped2 y φ) (0, sphereChartClampedDphi2_3 y φ)
  have hwpp_c : Continuous fun p : ℝ × ℝ × ℝ => wpp_fn p.1 p.2.1 p.2.2 :=
    (app2 hVp_c hVp_c).add (app1 hVpp_c)
  { w := fun t y φ => G (c t, sphereChartClamped2 y φ)
    wt := fun t y φ => c' t * fderiv ℝ G (c t, sphereChartClamped2 y φ) e_t
    wy := fun t y φ => fderiv ℝ G (c t, sphereChartClamped2 y φ) (0, sphereChartDy3 y φ)
    wp := fun t y φ => fderiv ℝ G (c t, sphereChartClamped2 y φ) (0, sphereChartClampedDphi3 y φ)
    wtt := fun t y φ =>
      c'' t * fderiv ℝ G (c t, sphereChartClamped2 y φ) e_t +
      (c' t) ^ 2 * fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ) e_t e_t
    wty := fun t y φ =>
      c' t * fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ) e_t (0, sphereChartDy3 y φ)
    wtp := fun t y φ =>
      c' t * fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ)
        e_t (0, sphereChartClampedDphi3 y φ)
    wyy := fun t y φ =>
      fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ)
        (0, sphereChartDy3 y φ) (0, sphereChartDy3 y φ) +
      fderiv ℝ G (c t, sphereChartClamped2 y φ) (0, sphereChartDyy3 y φ)
    wyp := fun t y φ =>
      fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ)
        (0, sphereChartDy3 y φ) (0, sphereChartClampedDphi3 y φ) +
      fderiv ℝ G (c t, sphereChartClamped2 y φ) (0, sphereChartDyp3 y φ)
    wpp := wpp_fn
    wy_norm := fun t y φ => fderiv ℝ G (c t, sphereChartClamped2 y φ) (0, sphereMeridianVec3 y φ)
    wp_norm := fun t y φ => fderiv ℝ G (c t, sphereChartClamped2 y φ) (0, sphereAzimuthVec3 φ)
    w_ang_lap := fun t y φ =>
      fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ)
        (0, sphereMeridianVec3 y φ) (0, sphereMeridianVec3 y φ) +
      fderiv ℝ (fderiv ℝ G) (c t, sphereChartClamped2 y φ)
        (0, sphereAzimuthVec3 φ) (0, sphereAzimuthVec3 φ) -
      2 * fderiv ℝ G (c t, sphereChartClamped2 y φ) (0, sphereChartClamped2 y φ) +
      q_wp y * wpp_fn t y φ
    cont_w := hG_c
    cont_wt := hc'_c.mul (app1 (V := fun _ => e_t) continuous_const)
    cont_wp := app1 hVp_c
    cont_wtt := (hc''_c.mul (app1 (V := fun _ => e_t) continuous_const)).add
      ((hc'_c.pow 2).mul (app2 (U := fun _ => e_t) (V := fun _ => e_t)
        continuous_const continuous_const))
    cont_wtp := hc'_c.mul (app2 (U := fun _ => e_t) continuous_const hVp_c)
    cont_wpp := hwpp_c
    cont_wy_norm := app1 hEth_c
    cont_wp_norm := app1 hEph_c
    cont_w_ang_lap :=
      ((((app2 hEth_c hEth_c).add (app2 hEph_c hEph_c)).sub
        (continuous_const.mul (app1 hQ_c))).add
        ((hqwp_cont.comp (continuous_fst.comp continuous_snd)).mul hwpp_c))
    contOn_wy := app1_on hVy_on
    contOn_wty := hc'_c.continuousOn.mul (app2_on (U := fun _ => e_t) continuousOn_const hVy_on)
    contOn_wyy := (app2_on hVy_on hVy_on).add (app1_on hVyy_on)
    contOn_wyp := (app2_on hVy_on hVp_c.continuousOn).add (app1_on hVyp_on)
    deriv_w_t := fun t y _ φ => by
      have hγ := hasDerivAt_pair (hasDerivAt_clampUpperC2 b t)
        (hasDerivAt_const t (sphereChartClamped2 y φ))
      have h1 := c2_first_deriv_along hOpen_S hC2 (hPt_mem (t, y, φ)) hγ
      have hv : (clampUpperC2Deriv b t, (0 : Vec3)) = (c' t) • e_t := by ext <;> simp [c', e_t]
      rw [hv, map_smul, smul_eq_mul] at h1
      exact h1
    deriv_w_y := fun t y hy φ => by
      have heq : (fun z => G (c t, sphereChartClamped2 z φ)) =ᶠ[nhds y]
          fun z => G (c t, sphereChart2 z φ) := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
        rw [sphereChartClamped2_eq_of_mem ⟨hz.1.le, hz.2.le⟩]
      have hmem : (c t, sphereChart2 y φ) ∈ S_dom := by
        rw [← sphereChartClamped2_eq_of_mem ⟨hy.1.le, hy.2.le⟩]; exact hPt_mem (t, y, φ)
      have hγ := hasDerivAt_pair (hasDerivAt_const y (c t)) (hasDerivAt_sphereChart2_y_vec hy φ)
      have h1 := (c2_first_deriv_along hOpen_S hC2 hmem hγ).congr_of_eventuallyEq heq
      rwa [← sphereChartClamped2_eq_of_mem ⟨hy.1.le, hy.2.le⟩ φ] at h1
    deriv_w_p := fun t y hy φ => by
      have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
      have hcl : clampLat1 y = y := clampLat1_eq_of_mem hy_c
      have hγ : HasDerivAt (fun z => (c t, sphereChartClamped2 y z))
          (0, sphereChartClampedDphi3 y φ) φ := by
        unfold sphereChartClamped2 sphereChartClampedDphi3
        rw [hcl]
        exact hasDerivAt_pair (hasDerivAt_const φ (c t)) (hasDerivAt_sphereChart2_phi_vec y φ)
      exact c2_first_deriv_along hOpen_S hC2 (hPt_mem (t, y, φ)) hγ
    deriv_wt_t := fun t y _ φ => by
      have hγ := hasDerivAt_pair (hasDerivAt_clampUpperC2 b t)
        (hasDerivAt_const t (sphereChartClamped2 y φ))
      have h2 := c2_second_deriv_along hOpen_S hC2 (hPt_mem (t, y, φ)) hγ (hasDerivAt_const t e_t)
      have hv : (clampUpperC2Deriv b t, (0 : Vec3)) = (c' t) • e_t := by ext <;> simp [c', e_t]
      rw [hv, map_smul, _root_.smul_apply, smul_eq_mul, map_zero, add_zero] at h2
      have hprod := (hasDerivAt_clampUpperC2Deriv b t).fun_mul h2
      convert hprod using 1
      dsimp [c', c'']; ring
    deriv_wt_y := fun t y hy φ => by
      have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
      have heq : (fun z => c' t * fderiv ℝ G (c t, sphereChartClamped2 z φ) e_t) =ᶠ[nhds y]
          fun z => c' t * fderiv ℝ G (c t, sphereChart2 z φ) e_t := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
        rw [sphereChartClamped2_eq_of_mem ⟨hz.1.le, hz.2.le⟩]
      have hmem : (c t, sphereChart2 y φ) ∈ S_dom := by
        rw [← sphereChartClamped2_eq_of_mem hy_c]; exact hPt_mem (t, y, φ)
      have hγ := hasDerivAt_pair (hasDerivAt_const y (c t)) (hasDerivAt_sphereChart2_y_vec hy φ)
      have h2 := c2_second_deriv_along hOpen_S hC2 hmem hγ (hasDerivAt_const y e_t)
      have hsymm := c2_symm_at hOpen_S hC2 hmem (0, sphereChartDy3 y φ) e_t
      rw [map_zero, add_zero, hsymm] at h2
      have h3 := (h2.const_mul (c' t)).congr_of_eventuallyEq heq
      rwa [← sphereChartClamped2_eq_of_mem hy_c φ] at h3
    deriv_wt_p := fun t y hy φ => by
      have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
      have hcl : clampLat1 y = y := clampLat1_eq_of_mem hy_c
      have hγ : HasDerivAt (fun z => (c t, sphereChartClamped2 y z))
          (0, sphereChartClampedDphi3 y φ) φ := by
        unfold sphereChartClamped2 sphereChartClampedDphi3
        rw [hcl]
        exact hasDerivAt_pair (hasDerivAt_const φ (c t)) (hasDerivAt_sphereChart2_phi_vec y φ)
      have hmem := hPt_mem (t, y, φ)
      have h2 := c2_second_deriv_along hOpen_S hC2 hmem hγ (hasDerivAt_const φ e_t)
      have hsymm := c2_symm_at hOpen_S hC2 hmem (0, sphereChartClampedDphi3 y φ) e_t
      rw [map_zero, add_zero, hsymm] at h2
      exact h2.const_mul (c' t)
    deriv_wy_t := fun t y _ φ => by
      have hγ := hasDerivAt_pair (hasDerivAt_clampUpperC2 b t)
        (hasDerivAt_const t (sphereChartClamped2 y φ))
      have h2 := c2_second_deriv_along hOpen_S hC2 (hPt_mem (t, y, φ)) hγ
        (hasDerivAt_const t (0, sphereChartDy3 y φ))
      have hv : (clampUpperC2Deriv b t, (0 : Vec3)) = (c' t) • e_t := by ext <;> simp [c', e_t]
      rw [hv, map_smul, _root_.smul_apply, smul_eq_mul, map_zero, add_zero] at h2
      exact h2
    deriv_wy_y := fun t y hy φ => by
      have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
      have heq : (fun z => fderiv ℝ G (c t, sphereChartClamped2 z φ) (0, sphereChartDy3 z φ))
          =ᶠ[nhds y] fun z => fderiv ℝ G (c t, sphereChart2 z φ) (0, sphereChartDy3 z φ) := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
        rw [sphereChartClamped2_eq_of_mem ⟨hz.1.le, hz.2.le⟩]
      have hmem : (c t, sphereChart2 y φ) ∈ S_dom := by
        rw [← sphereChartClamped2_eq_of_mem hy_c]; exact hPt_mem (t, y, φ)
      have hγ := hasDerivAt_pair (hasDerivAt_const y (c t)) (hasDerivAt_sphereChart2_y_vec hy φ)
      have hv := hasDerivAt_pair (hasDerivAt_const y (0 : ℝ)) (hasDerivAt_sphereChartDy3_y hy φ)
      have h2 := (c2_second_deriv_along hOpen_S hC2 hmem hγ hv).congr_of_eventuallyEq heq
      rwa [← sphereChartClamped2_eq_of_mem hy_c φ] at h2
    deriv_wy_p := fun t y hy φ => by
      have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
      have hcl : clampLat1 y = y := clampLat1_eq_of_mem hy_c
      have hγ : HasDerivAt (fun z => (c t, sphereChartClamped2 y z))
          (0, sphereChartClampedDphi3 y φ) φ := by
        unfold sphereChartClamped2 sphereChartClampedDphi3
        rw [hcl]
        exact hasDerivAt_pair (hasDerivAt_const φ (c t)) (hasDerivAt_sphereChart2_phi_vec y φ)
      have hv := hasDerivAt_pair (hasDerivAt_const φ (0 : ℝ)) (hasDerivAt_sphereChartDy3_phi y φ)
      have hmem := hPt_mem (t, y, φ)
      have h2 := c2_second_deriv_along hOpen_S hC2 hmem hγ hv
      have hsymm := c2_symm_at hOpen_S hC2 hmem
        (0, sphereChartClampedDphi3 y φ) (0, sphereChartDy3 y φ)
      rwa [hsymm] at h2
    deriv_wp_t := fun t y _ φ => by
      have hγ := hasDerivAt_pair (hasDerivAt_clampUpperC2 b t)
        (hasDerivAt_const t (sphereChartClamped2 y φ))
      have h2 := c2_second_deriv_along hOpen_S hC2 (hPt_mem (t, y, φ)) hγ
        (hasDerivAt_const t (0, sphereChartClampedDphi3 y φ))
      have hv : (clampUpperC2Deriv b t, (0 : Vec3)) = (c' t) • e_t := by ext <;> simp [c', e_t]
      rw [hv, map_smul, _root_.smul_apply, smul_eq_mul, map_zero, add_zero] at h2
      exact h2
    deriv_wp_y := fun t y hy φ => by
      have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
      have heq : (fun z => fderiv ℝ G (c t, sphereChartClamped2 z φ)
            (0, sphereChartClampedDphi3 z φ)) =ᶠ[nhds y]
          fun z => fderiv ℝ G (c t, sphereChart2 z φ) (0, sphereChartDphi3 z φ) := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
        have hzc : z ∈ Icc (-1 : ℝ) 1 := ⟨hz.1.le, hz.2.le⟩
        rw [sphereChartClamped2_eq_of_mem hzc]
        unfold sphereChartClampedDphi3 sphereChartDphi3
        rw [clampLat1_eq_of_mem hzc]
      have hmem : (c t, sphereChart2 y φ) ∈ S_dom := by
        rw [← sphereChartClamped2_eq_of_mem hy_c]; exact hPt_mem (t, y, φ)
      have hγ := hasDerivAt_pair (hasDerivAt_const y (c t)) (hasDerivAt_sphereChart2_y_vec hy φ)
      have hv := hasDerivAt_pair (hasDerivAt_const y (0 : ℝ)) (hasDerivAt_sphereChartDphi3_y hy φ)
      have h2 := (c2_second_deriv_along hOpen_S hC2 hmem hγ hv).congr_of_eventuallyEq heq
      have hvp_eq : sphereChartDphi3 y φ = sphereChartClampedDphi3 y φ := by
        unfold sphereChartClampedDphi3 sphereChartDphi3; rw [clampLat1_eq_of_mem hy_c]
      rw [← sphereChartClamped2_eq_of_mem hy_c φ, hvp_eq] at h2
      exact h2
    deriv_wp_p := fun t y hy φ => by
      have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
      have hcl : clampLat1 y = y := clampLat1_eq_of_mem hy_c
      have hγ : HasDerivAt (fun z => (c t, sphereChartClamped2 y z))
          (0, sphereChartClampedDphi3 y φ) φ := by
        unfold sphereChartClamped2 sphereChartClampedDphi3
        rw [hcl]
        exact hasDerivAt_pair (hasDerivAt_const φ (c t)) (hasDerivAt_sphereChart2_phi_vec y φ)
      have hv : HasDerivAt (fun z => ((0 : ℝ), sphereChartClampedDphi3 y z))
          (0, sphereChartClampedDphi2_3 y φ) φ := by
        unfold sphereChartClampedDphi3 sphereChartClampedDphi2_3
        simp_rw [hcl]
        exact hasDerivAt_pair (hasDerivAt_const φ (0 : ℝ)) (hasDerivAt_sphereChartDphi3_phi y φ)
      exact c2_second_deriv_along hOpen_S hC2 (hPt_mem (t, y, φ)) hγ hv
    wy_norm_eq := fun t y hy φ => by
      have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
      have hy2_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      set s : ℝ := Real.sqrt (1 - y ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hy2_pos
      have hv : ((0 : ℝ), sphereMeridianVec3 y φ) = s • ((0 : ℝ), sphereChartDy3 y φ) := by
        unfold sphereMeridianVec3 sphereChartDy3
        rw [clampLat1_eq_of_mem hy_c]
        ext
        · simp
        · simp [smul_smul, mul_inv_cancel₀ hs_pos.ne', s]
      rw [hv, map_smul, smul_eq_mul]
    wp_norm_eq := fun t y hy φ => by
      have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
      have hv : ((0 : ℝ), sphereChartClampedDphi3 y φ) =
          Real.sqrt (1 - y ^ 2) • ((0 : ℝ), sphereAzimuthVec3 φ) := by
        unfold sphereChartClampedDphi3
        rw [clampLat1_eq_of_mem hy_c]
        ext <;> simp
      rw [hv, map_smul, smul_eq_mul]
    ang_lap_eq := fun t y hy φ => by
      have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
      have hy2_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      set s : ℝ := Real.sqrt (1 - y ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hy2_pos
      have hs_sq : s ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hy2_pos.le
      set p0 : ℝ × Vec3 := (c t, sphereChartClamped2 y φ)
      set L := fderiv ℝ G p0
      set B := fderiv ℝ (fderiv ℝ G) p0
      have hcl : clampLat1 y = y := clampLat1_eq_of_mem hy_c
      have hq_eq : sphereChartClamped2 y φ = sphereChart2 y φ :=
        sphereChartClamped2_eq_of_mem hy_c φ
      have hdy : ((0 : ℝ), sphereChartDy3 y φ) =
          (1 / s) • ((0 : ℝ), sphereMeridianVec3 y φ) := by
        unfold sphereChartDy3 sphereMeridianVec3
        rw [hcl]; ext <;> simp [s]
      have hdp : ((0 : ℝ), sphereChartClampedDphi3 y φ) =
          s • ((0 : ℝ), sphereAzimuthVec3 φ) := by
        unfold sphereChartClampedDphi3
        rw [hcl]; ext <;> simp [s]
      have hdpp_eq : sphereChartClampedDphi2_3 y φ = sphereChartDpp3 y φ := by
        unfold sphereChartClampedDphi2_3 sphereChartDpp3; rw [hcl]
      have hB_y : (1 - y ^ 2) * B (0, sphereChartDy3 y φ) (0, sphereChartDy3 y φ) =
          B (0, sphereMeridianVec3 y φ) (0, sphereMeridianVec3 y φ) := by
        rw [hdy, map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul, ← hs_sq]
        field_simp [hs_pos.ne']
      have hB_p : (1 / (1 - y ^ 2)) *
            B (0, sphereChartClampedDphi3 y φ) (0, sphereChartClampedDphi3 y φ) =
          B (0, sphereAzimuthVec3 φ) (0, sphereAzimuthVec3 φ) := by
        rw [hdp, map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul, ← hs_sq]
        field_simp [hs_pos.ne']
      have hL_harm :
          -2 * y * L (0, sphereChartDy3 y φ) +
            (1 - y ^ 2) * L (0, sphereChartDyy3 y φ) +
            (1 / (1 - y ^ 2)) * L (0, sphereChartClampedDphi2_3 y φ) =
          -2 * L (0, sphereChartClamped2 y φ) := by
        rw [hdpp_eq, hq_eq]
        have hvec :
            (-2 * y) • ((0 : ℝ), sphereChartDy3 y φ) +
              (1 - y ^ 2) • ((0 : ℝ), sphereChartDyy3 y φ) +
              (1 / (1 - y ^ 2)) • ((0 : ℝ), sphereChartDpp3 y φ) =
            (-2 : ℝ) • ((0 : ℝ), sphereChart2 y φ) := by
          have hv3 := sphereChart2_harmonic_vec_eq hy φ
          ext
          · simp
          · simpa using congr_arg (fun w : Vec3 => w _) hv3
        have hmap := congr_arg L hvec
        simpa only [map_add, map_smul, smul_eq_mul] using hmap
      have hwp_split :
          (wp₀ y / (1 - y ^ 2)) * wpp_fn t y φ =
            (1 / (1 - y ^ 2)) * wpp_fn t y φ + q_wp y * wpp_fn t y φ := by
        rw [hwp_decomp y]
        field_simp [hy2_pos.ne']
      dsimp only [wpp_fn] at hwp_split ⊢
      change B (0, sphereMeridianVec3 y φ) (0, sphereMeridianVec3 y φ) +
          B (0, sphereAzimuthVec3 φ) (0, sphereAzimuthVec3 φ) -
          2 * L (0, sphereChartClamped2 y φ) +
          q_wp y * (B (0, sphereChartClampedDphi3 y φ) (0, sphereChartClampedDphi3 y φ) +
            L (0, sphereChartClampedDphi2_3 y φ)) =
        -2 * y * L (0, sphereChartDy3 y φ) +
          (1 - y ^ 2) * (B (0, sphereChartDy3 y φ) (0, sphereChartDy3 y φ) +
            L (0, sphereChartDyy3 y φ)) +
          (wp₀ y / (1 - y ^ 2)) *
            (B (0, sphereChartClampedDphi3 y φ) (0, sphereChartClampedDphi3 y φ) +
             L (0, sphereChartClampedDphi2_3 y φ))
      linarith [hB_y, hB_p, hL_harm, hwp_split]
    per_w := fun t y hy => by
      have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
      simp only [sphereChartClamped2_eq_of_mem hy_c, (sphereChart2_two_pi_eq y).1]
    per_wt := fun t y hy => by
      have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
      simp only [sphereChartClamped2_eq_of_mem hy_c, (sphereChart2_two_pi_eq y).1]
    per_wy := fun t y hy => by
      have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
      simp only [sphereChartClamped2_eq_of_mem hy_c, (sphereChart2_two_pi_eq y).1,
        (sphereChart2_two_pi_eq y).2.2.2.1]
    per_wp := fun t y hy => by
      have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
      have hdp_per : sphereChartClampedDphi3 y (2 * Real.pi) = sphereChartClampedDphi3 y 0 := by
        unfold sphereChartClampedDphi3
        rw [(sphereChart2_two_pi_eq y).2.2.1]
      simp only [sphereChartClamped2_eq_of_mem hy_c, (sphereChart2_two_pi_eq y).1, hdp_per]
    zero_mean := fun t y hy => by
      have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
      simp_rw [sphereChartClamped2_eq_of_mem hy_c]
      exact h_zero_mean t y hy }


/-- Exact field and physical wave-operator agreement of `mkUncutoffSphereWaveProfile_of_C2Vec3`
with `(t, y, φ) ↦ F t (sphereChart2 y φ)` on `t ≤ b` (`0 sorry`). -/
theorem mkUncutoffSphereWaveProfile_of_C2Vec3_on_collar (F : ℝ → Vec3 → ℝ)
    {wp₀ q_wp : ℝ → ℝ}
    {b b_ext : ℝ} {O_S2 : Set Vec3}
    (hb_ext : b + 1 / 2 < b_ext) (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    (hwp_decomp : ∀ y : ℝ, wp₀ y = 1 + (1 - y ^ 2) * q_wp y)
    (hqwp_cont : Continuous q_wp)
    (hC2 : ContDiffOn ℝ 2 (Function.uncurry F) (Iio b_ext ×ˢ O_S2))
    (h_zero_mean : ∀ t : ℝ, ∀ y ∈ Ioo (-1 : ℝ) 1,
      ∫ φ in (0 : ℝ)..(2 * Real.pi), F (clampUpperC2 b t) (sphereChart2 y φ) = 0)
    {t : ℝ} (ht : t ≤ b) :
    let W := mkUncutoffSphereWaveProfile_of_C2Vec3 F hb_ext hOpen_O hS2_O
      hwp_decomp hqwp_cont hC2 h_zero_mean
    let G := Function.uncurry F
    (∀ {y : ℝ}, y ∈ Icc (-1 : ℝ) 1 → ∀ φ : ℝ,
      W.w t y φ = F t (sphereChart2 y φ) ∧
      W.wt t y φ = fderiv ℝ G (t, sphereChart2 y φ) (1, 0) ∧
      W.wp t y φ = fderiv ℝ G (t, sphereChart2 y φ) (0, sphereChartDphi3 y φ) ∧
      W.wy_norm t y φ = fderiv ℝ G (t, sphereChart2 y φ) (0, sphereMeridianVec3 y φ) ∧
      W.wp_norm t y φ = fderiv ℝ G (t, sphereChart2 y φ) (0, sphereAzimuthVec3 φ)) ∧
    (∀ {y : ℝ}, y ∈ Ioo (-1 : ℝ) 1 → ∀ φ : ℝ,
      W.wy t y φ = fderiv ℝ G (t, sphereChart2 y φ) (0, sphereChartDy3 y φ) ∧
      W.wtt t y φ = fderiv ℝ (fderiv ℝ G) (t, sphereChart2 y φ) (1, 0) (1, 0) ∧
      W.wtp t y φ = fderiv ℝ (fderiv ℝ G) (t, sphereChart2 y φ) (1, 0) (0, sphereChartDphi3 y φ) ∧
      W.wyy t y φ =
        fderiv ℝ (fderiv ℝ G) (t, sphereChart2 y φ)
          (0, sphereChartDy3 y φ) (0, sphereChartDy3 y φ) +
        fderiv ℝ G (t, sphereChart2 y φ) (0, sphereChartDyy3 y φ) ∧
      W.wpp t y φ =
        fderiv ℝ (fderiv ℝ G) (t, sphereChart2 y φ)
          (0, sphereChartDphi3 y φ) (0, sphereChartDphi3 y φ) +
        fderiv ℝ G (t, sphereChart2 y φ) (0, sphereChartDpp3 y φ) ∧
      (∀ σ_side Ω_rot k : ℝ,
        physicalSphereSingularWaveOp3D W σ_side Ω_rot k t y φ =
          W.wtt t y φ + 2 * twoSidedAxialDrift σ_side Ω_rot k t * W.wtp t y φ +
            (-2 * y * W.wy t y φ + (1 - y ^ 2) * W.wyy t y φ +
             (wp₀ y / (1 - y ^ 2)) * W.wpp t y φ))) := by
  intro W G
  have hc := (clampUpperC2_properties b).2 t ht
  refine ⟨fun {y} hy φ => ?_, fun {y} hy φ => ?_⟩
  · have hq := sphereChartClamped2_eq_of_mem hy φ
    have hdp : sphereChartClampedDphi3 y φ = sphereChartDphi3 y φ := by
      unfold sphereChartClampedDphi3 sphereChartDphi3
      rw [clampLat1_eq_of_mem hy]
    dsimp [W, G, mkUncutoffSphereWaveProfile_of_C2Vec3]
    rw [hc.1, hc.2.1, hq, hdp, one_mul]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have hq := sphereChartClamped2_eq_of_mem hy_c φ
    have hdp : sphereChartClampedDphi3 y φ = sphereChartDphi3 y φ := by
      unfold sphereChartClampedDphi3 sphereChartDphi3
      rw [clampLat1_eq_of_mem hy_c]
    have hdpp : sphereChartClampedDphi2_3 y φ = sphereChartDpp3 y φ := by
      unfold sphereChartClampedDphi2_3 sphereChartDpp3
      rw [clampLat1_eq_of_mem hy_c]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun σ_side Ω_rot k => ?_⟩
    · dsimp [W, G, mkUncutoffSphereWaveProfile_of_C2Vec3]; rw [hc.1, hq]
    · dsimp [W, G, mkUncutoffSphereWaveProfile_of_C2Vec3]
      rw [hc.1, hc.2.1, hc.2.2, hq]; ring
    · dsimp [W, G, mkUncutoffSphereWaveProfile_of_C2Vec3]
      rw [hc.1, hc.2.1, hq, hdp, one_mul]
    · dsimp [W, G, mkUncutoffSphereWaveProfile_of_C2Vec3]; rw [hc.1, hq]
    · dsimp [W, G, mkUncutoffSphereWaveProfile_of_C2Vec3]; rw [hc.1, hq, hdp, hdpp]
    · unfold physicalSphereSingularWaveOp3D
      rw [W.ang_lap_eq t y hy φ]

/-- **Pole-Free `S²` Coupled 3D Singular Wave–Transport Carleman Estimate (`0 sorry`)**:
Combines `weighted_two_sided_sphere_singular_wave_carleman_3d` on `PW : Fin NW → C2SphereZeroMeanWaveProfile3D a b wp₀`
with `weighted_radial_ode_carleman_3d` on `U : Fin NU → C1TransportProfile3D a b`, requiring all
pointwise PDE bounds ONLY on the open meridian belt `y ∈ Ioo (-1, 1)`. -/
theorem coupled_sphere_wave_transport_carleman_estimate_3d {a b : ℝ} {NW NU : ℕ}
    {wp₀ : ℝ → ℝ}
    (PW : Fin NW → C2SphereZeroMeanWaveProfile3D a b wp₀)
    (U : Fin NU → C1TransportProfile3D a b)
    {L_W R_1 E_cut_W : Fin NW → ℝ → ℝ → ℝ → ℝ}
    {E_cut_U : Fin NU → ℝ → ℝ → ℝ → ℝ}
    {σ_side Ω_rot k K₀ C_pert C_WU C_UW τ : ℝ}
    (hab : a ≤ b) (hb0 : b ≤ 0)
    (hσ : σ_side ^ 2 = 1) (hΩ : Ω_rot ≠ 0)
    (hK₀ : 0 < K₀) (hk : |k| ≤ K₀)
    (hCp : 0 ≤ C_pert) (_hCWU : 0 ≤ C_WU) (hCUW : 0 ≤ C_UW)
    (hwp₀_cont : Continuous wp₀) (hwp₀_nonneg : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ wp₀ y)
    (hLW_cont : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => L_W i p.1 p.2.1 p.2.2)
    (hEcutW_cont : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => E_cut_W i p.1 p.2.1 p.2.2)
    (hEcutU_cont : ∀ j, Continuous fun p : ℝ × ℝ × ℝ => E_cut_U j p.1 p.2.1 p.2.2)
    (hb_small : Real.exp b ≤ |Ω_rot| / (4 * K₀))
    (hτ_lin : 16 * C_pert + 4 * (8 * C_pert + 2) + 8 ≤ τ)
    (hτ_rot : (2 * (8 * C_pert + 2) + (8 * C_pert + 2) ^ 2 + 2) * τ ^ 2 ≤
      singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ))
    (hτ_coup : 8 * (8 * ((NU : ℝ) + 1) * (C_UW + 1)) * (4 * (NW : ℝ) * C_WU + 1) ≤ τ)
    (h_op_le : ∀ i, ∀ t ∈ Icc a b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |conjugatedSphereSingularWaveOp3D (PW i) σ_side Ω_rot k τ t y φ| ≤
        |L_W i t y φ| + |R_1 i t y φ|)
    (h_R1_le : ∀ i, ∀ t ∈ Icc a b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (R_1 i t y φ) ^ 2 ≤ C_pert *
        ((collarSphereWaveDt (PW i) σ_side Ω_rot k t y φ +
            τ * carlemanWeightQ t * (PW i).v t y φ) ^ 2 +
         Ω_rot ^ 2 * Real.exp (-2 * t) * ((PW i).vp t y φ) ^ 2 +
         ((PW i).vy_norm t y φ) ^ 2 +
         wp₀ y * ((PW i).vp_norm t y φ) ^ 2 +
         ((PW i).v t y φ) ^ 2))
    (h_LW_le : ∀ i, ∀ t ∈ Icc a b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (L_W i t y φ) ^ 2 ≤
        C_WU * (∑ j : Fin NU, ((U j).u t y φ) ^ 2) + E_cut_W i t y φ)
    (h_U_le : ∀ j, ∀ t ∈ Icc a b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ((U j).ut t y φ + τ * carlemanWeightQ t * (U j).u t y φ) ^ 2 ≤
        C_UW * ((∑ l : Fin NU, ((U l).u t y φ) ^ 2) +
          ∑ i : Fin NW,
            (((PW i).v t y φ) ^ 2 +
             (collarSphereWaveDt (PW i) σ_side Ω_rot k t y φ +
               τ * carlemanWeightQ t * (PW i).v t y φ) ^ 2 +
             Ω_rot ^ 2 * Real.exp (-2 * t) * ((PW i).vp t y φ) ^ 2 +
             ((PW i).vy_norm t y φ) ^ 2 +
             wp₀ y * ((PW i).vp_norm t y φ) ^ 2)) +
        E_cut_U j t y φ) :
    let M_scale : ℝ := 8 * ((NU : ℝ) + 1) * (C_UW + 1)
    (singularWaveCarlemanRotConst Ω_rot / 2) * τ ^ (13 / 5 : ℝ) *
        (∑ i : Fin NW,
          ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ((PW i).v t y φ) ^ 2) +
      (τ / (8 * M_scale)) *
        (∑ j : Fin NU,
          ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ((U j).u t y φ) ^ 2) ≤
      4 * (∑ i : Fin NW,
          ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), E_cut_W i t y φ) +
      (1 / (M_scale * τ)) * (∑ j : Fin NU,
          ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), E_cut_U j t y φ) := by
  intro M_scale
  have hτ_ge8 : 8 ≤ τ := by linarith only [hCp, hτ_lin]
  have hτ_pos : 0 < τ := by linarith only [hτ_ge8]
  have hM_pos : 0 < M_scale := by dsimp [M_scale]; positivity
  let Iv : Fin NW → ℝ := fun i =>
    ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ((PW i).v t y φ) ^ 2
  let IDt : Fin NW → ℝ := fun i =>
    ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (collarSphereWaveDt (PW i) σ_side Ω_rot k t y φ) ^ 2
  let Irot : Fin NW → ℝ := fun i =>
    ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Ω_rot ^ 2 * Real.exp (-2 * t) * ((PW i).vp t y φ) ^ 2
  let Iang : Fin NW → ℝ := fun i =>
    ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (((PW i).vy_norm t y φ) ^ 2 + wp₀ y * ((PW i).vp_norm t y φ) ^ 2)
  let Iu : Fin NU → ℝ := fun j =>
    ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ((U j).u t y φ) ^ 2
  let IEW : Fin NW → ℝ := fun i =>
    ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), E_cut_W i t y φ
  let IEU : Fin NU → ℝ := fun j =>
    ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), E_cut_U j t y φ
  have hβ_c : Continuous (twoSidedAxialDrift σ_side Ω_rot k) := by
    unfold twoSidedAxialDrift; fun_prop
  have cy3 : Continuous fun p : ℝ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
  have hexp_m2t_c : Continuous fun p : ℝ × ℝ × ℝ => Real.exp (-2 * p.1) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  have hDt_c : ∀ i, Continuous fun p : ℝ × ℝ × ℝ =>
      collarSphereWaveDt (PW i) σ_side Ω_rot k p.1 p.2.1 p.2.2 := fun i =>
    (PW i).cont_vt.add ((hβ_c.comp continuous_fst).mul (PW i).cont_vp)
  have hv2_c : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => ((PW i).v p.1 p.2.1 p.2.2) ^ 2 :=
    fun i => (PW i).cont_v.pow 2
  have hDt2_c : ∀ i, Continuous fun p : ℝ × ℝ × ℝ =>
      (collarSphereWaveDt (PW i) σ_side Ω_rot k p.1 p.2.1 p.2.2) ^ 2 := fun i => (hDt_c i).pow 2
  have hrot_c : ∀ i, Continuous fun p : ℝ × ℝ × ℝ =>
      Ω_rot ^ 2 * Real.exp (-2 * p.1) * ((PW i).vp p.1 p.2.1 p.2.2) ^ 2 := fun i =>
    (continuous_const.mul hexp_m2t_c).mul ((PW i).cont_vp.pow 2)
  have hang_c : ∀ i, Continuous fun p : ℝ × ℝ × ℝ =>
      ((PW i).vy_norm p.1 p.2.1 p.2.2) ^ 2 +
        wp₀ p.2.1 * ((PW i).vp_norm p.1 p.2.1 p.2.2) ^ 2 := fun i =>
    ((PW i).cont_vy_norm.pow 2).add ((hwp₀_cont.comp cy3).mul ((PW i).cont_vp_norm.pow 2))
  have hu2_c : ∀ j, Continuous fun p : ℝ × ℝ × ℝ => ((U j).u p.1 p.2.1 p.2.2) ^ 2 :=
    fun j => (U j).cont_u.pow 2
  have hsum_u2_c : Continuous fun p : ℝ × ℝ × ℝ => ∑ j : Fin NU, ((U j).u p.1 p.2.1 p.2.2) ^ 2 :=
    continuous_finsetSum univ fun j _ => hu2_c j
  have hIv_nn : 0 ≤ ∑ i : Fin NW, Iv i :=
    Finset.sum_nonneg fun i _ => triple_int_nonneg hab (hv2_c i) (fun _ _ _ _ _ _ => sq_nonneg _)
  have hIDt_nn : 0 ≤ ∑ i : Fin NW, IDt i :=
    Finset.sum_nonneg fun i _ => triple_int_nonneg hab (hDt2_c i) (fun _ _ _ _ _ _ => sq_nonneg _)
  have hIrot_nn : 0 ≤ ∑ i : Fin NW, Irot i :=
    Finset.sum_nonneg fun i _ => triple_int_nonneg hab (hrot_c i) (fun _ _ _ _ _ _ => by positivity)
  have hIang_nn : 0 ≤ ∑ i : Fin NW, Iang i :=
    Finset.sum_nonneg fun i _ => triple_int_nonneg hab (hang_c i) (fun _ _ y hy _ _ => by
      have hwp_y := hwp₀_nonneg y hy
      positivity)
  have hIu_nn : 0 ≤ ∑ j : Fin NU, Iu j :=
    Finset.sum_nonneg fun j _ => triple_int_nonneg hab (hu2_c j) (fun _ _ _ _ _ _ => sq_nonneg _)
  have hWave_each : ∀ i : Fin NW,
      singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ) * Iv i +
        (τ ^ 2 / 4) * IDt i + (τ / 4) * Irot i + Iang i ≤
      4 * C_WU * (∑ j : Fin NU, Iu j) + 4 * IEW i := by
    intro i
    have hw := weighted_two_sided_sphere_singular_wave_carleman_3d (PW i) hab hb0 hσ hΩ hK₀ hk hCp
      hwp₀_cont hwp₀_nonneg (hLW_cont i) hb_small hτ_lin hτ_rot (h_op_le i) (h_R1_le i)
    have hsplit_lhs :
        (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ) * ((PW i).v t y φ) ^ 2 +
           (τ ^ 2 / 4) * (collarSphereWaveDt (PW i) σ_side Ω_rot k t y φ) ^ 2 +
           (τ / 4) * Ω_rot ^ 2 * Real.exp (-2 * t) * ((PW i).vp t y φ) ^ 2 +
           ((PW i).vy_norm t y φ) ^ 2 +
           wp₀ y * ((PW i).vp_norm t y φ) ^ 2)) =
        singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ) * Iv i +
          (τ ^ 2 / 4) * IDt i + (τ / 4) * Irot i + Iang i := by
      have hfn : ∀ t y φ : ℝ,
          singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ) * ((PW i).v t y φ) ^ 2 +
           (τ ^ 2 / 4) * (collarSphereWaveDt (PW i) σ_side Ω_rot k t y φ) ^ 2 +
           (τ / 4) * Ω_rot ^ 2 * Real.exp (-2 * t) * ((PW i).vp t y φ) ^ 2 +
           ((PW i).vy_norm t y φ) ^ 2 +
           wp₀ y * ((PW i).vp_norm t y φ) ^ 2 =
          (((singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ)) * ((PW i).v t y φ) ^ 2 +
            (τ ^ 2 / 4) * (collarSphereWaveDt (PW i) σ_side Ω_rot k t y φ) ^ 2) +
            (τ / 4) * (Ω_rot ^ 2 * Real.exp (-2 * t) * ((PW i).vp t y φ) ^ 2)) +
           (((PW i).vy_norm t y φ) ^ 2 + wp₀ y * ((PW i).vp_norm t y φ) ^ 2) :=
        fun _ _ _ => by ring
      simp_rw [hfn]
      have c1 : Continuous fun p : ℝ × ℝ × ℝ =>
          (singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ)) * ((PW i).v p.1 p.2.1 p.2.2) ^ 2 :=
        continuous_const.mul (hv2_c i)
      have c2 : Continuous fun p : ℝ × ℝ × ℝ =>
          (τ ^ 2 / 4) * (collarSphereWaveDt (PW i) σ_side Ω_rot k p.1 p.2.1 p.2.2) ^ 2 :=
        continuous_const.mul (hDt2_c i)
      have c3 : Continuous fun p : ℝ × ℝ × ℝ =>
          (τ / 4) * (Ω_rot ^ 2 * Real.exp (-2 * p.1) * ((PW i).vp p.1 p.2.1 p.2.2) ^ 2) :=
        continuous_const.mul (hrot_c i)
      rw [triple_int_add ((c1.add c2).add c3) (hang_c i),
          triple_int_add (c1.add c2) c3,
          triple_int_add c1 c2,
          triple_int_const_mul _ (hv2_c i),
          triple_int_const_mul _ (hDt2_c i),
          triple_int_const_mul _ (hrot_c i)]
    have hLW_icc : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
        (L_W i t y φ) ^ 2 ≤ C_WU * (∑ j : Fin NU, ((U j).u t y φ) ^ 2) + E_cut_W i t y φ := by
      intro t ht y hy φ hφ
      exact le_on_Icc_of_le_on_Ioo_continuous
        (((hLW_cont i).pow 2).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
        (((continuous_const.mul hsum_u2_c).add (hEcutW_cont i)).comp
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
        (fun y' hy' => h_LW_le i t ht y' hy' φ hφ) y hy
    have hLW_int :
        (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), (L_W i t y φ) ^ 2) ≤
          C_WU * (∑ j : Fin NU, Iu j) + IEW i := by
      have hm := triple_int_mono hab ((hLW_cont i).pow 2)
        ((continuous_const.mul hsum_u2_c).add (hEcutW_cont i)) hLW_icc
      rw [triple_int_add (continuous_const.mul hsum_u2_c) (hEcutW_cont i),
          triple_int_const_mul C_WU hsum_u2_c,
          triple_int_fin_sum hu2_c] at hm
      exact hm
    rw [hsplit_lhs] at hw
    linarith only [hw, hLW_int]
  have hWave_sum :
      singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ) * (∑ i : Fin NW, Iv i) +
        (τ ^ 2 / 4) * (∑ i : Fin NW, IDt i) +
        (τ / 4) * (∑ i : Fin NW, Irot i) +
        (∑ i : Fin NW, Iang i) ≤
      4 * (NW : ℝ) * C_WU * (∑ j : Fin NU, Iu j) + 4 * (∑ i : Fin NW, IEW i) := by
    have hs := Finset.sum_le_sum (s := (univ : Finset (Fin NW))) (fun i _ => hWave_each i)
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  let W_mode_pt : Fin NW → ℝ → ℝ → ℝ → ℝ := fun i t y φ =>
    (1 + 2 * τ ^ 2) * ((PW i).v t y φ) ^ 2 +
    2 * (collarSphereWaveDt (PW i) σ_side Ω_rot k t y φ) ^ 2 +
    (Ω_rot ^ 2 * Real.exp (-2 * t) * ((PW i).vp t y φ) ^ 2) +
    (((PW i).vy_norm t y φ) ^ 2 + wp₀ y * ((PW i).vp_norm t y φ) ^ 2)
  have hW_mode_c : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => W_mode_pt i p.1 p.2.1 p.2.2 := fun i =>
    (((continuous_const.mul (hv2_c i)).add (continuous_const.mul (hDt2_c i))).add (hrot_c i)).add
      (hang_c i)
  have hsum_W_c : Continuous fun p : ℝ × ℝ × ℝ => ∑ i : Fin NW, W_mode_pt i p.1 p.2.1 p.2.2 :=
    continuous_finsetSum univ fun i _ => hW_mode_c i
  have hW_mode_int : ∀ i : Fin NW,
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), W_mode_pt i t y φ) =
        (1 + 2 * τ ^ 2) * Iv i + 2 * IDt i + Irot i + Iang i := by
    intro i
    dsimp only [W_mode_pt]
    have c1 : Continuous fun p : ℝ × ℝ × ℝ =>
        (1 + 2 * τ ^ 2) * ((PW i).v p.1 p.2.1 p.2.2) ^ 2 :=
      continuous_const.mul (hv2_c i)
    have c2 : Continuous fun p : ℝ × ℝ × ℝ =>
        2 * (collarSphereWaveDt (PW i) σ_side Ω_rot k p.1 p.2.1 p.2.2) ^ 2 :=
      continuous_const.mul (hDt2_c i)
    rw [triple_int_add ((c1.add c2).add (hrot_c i)) (hang_c i),
        triple_int_add (c1.add c2) (hrot_c i),
        triple_int_add c1 c2,
        triple_int_const_mul _ (hv2_c i),
        triple_int_const_mul _ (hDt2_c i)]
  have hTrans_each : ∀ j : Fin NU,
      (τ ^ 2 / 4) * Iu j ≤
        C_UW * ((∑ l : Fin NU, Iu l) +
          ((1 + 2 * τ ^ 2) * (∑ i : Fin NW, Iv i) +
           2 * (∑ i : Fin NW, IDt i) +
           (∑ i : Fin NW, Irot i) +
           (∑ i : Fin NW, Iang i))) + IEU j := by
    intro j
    have ho := weighted_radial_ode_carleman_3d (U j) hab hb0 hτ_pos
    have hq_c : Continuous carlemanWeightQ := by unfold carlemanWeightQ; fun_prop
    have hLHS_o : Continuous fun p : ℝ × ℝ × ℝ =>
        ((U j).ut p.1 p.2.1 p.2.2 + τ * carlemanWeightQ p.1 * (U j).u p.1 p.2.1 p.2.2) ^ 2 :=
      ((U j).cont_ut.add ((continuous_const.mul (hq_c.comp continuous_fst)).mul (U j).cont_u)).pow 2
    have hpt_j_ioo : ∀ t ∈ Icc a b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
        ((U j).ut t y φ + τ * carlemanWeightQ t * (U j).u t y φ) ^ 2 ≤
          C_UW * ((∑ l : Fin NU, ((U l).u t y φ) ^ 2) + ∑ i : Fin NW, W_mode_pt i t y φ) +
            E_cut_U j t y φ := by
      intro t ht y hy φ hφ
      have ht0 : t ≤ 0 := le_trans ht.2 hb0
      have hq_half := carlemanWeightQ_ge_half ht0
      have hq_one := carlemanWeightQ_le_one t
      have hq2_le : (carlemanWeightQ t) ^ 2 ≤ 1 := by
        have h1 : 1 - (carlemanWeightQ t) ^ 2 =
            (1 - carlemanWeightQ t) * (1 + carlemanWeightQ t) := by ring
        have hp := mul_nonneg (by linarith only [hq_one] : 0 ≤ 1 - carlemanWeightQ t)
          (by linarith only [hq_half] : 0 ≤ 1 + carlemanWeightQ t)
        linarith only [h1, hp]
      have hsum_le :
          (∑ i : Fin NW,
            (((PW i).v t y φ) ^ 2 +
             (collarSphereWaveDt (PW i) σ_side Ω_rot k t y φ +
               τ * carlemanWeightQ t * (PW i).v t y φ) ^ 2 +
             Ω_rot ^ 2 * Real.exp (-2 * t) * ((PW i).vp t y φ) ^ 2 +
             ((PW i).vy_norm t y φ) ^ 2 +
             wp₀ y * ((PW i).vp_norm t y φ) ^ 2)) ≤
          ∑ i : Fin NW, W_mode_pt i t y φ := by
        apply Finset.sum_le_sum
        intro i _
        dsimp only [W_mode_pt]
        have hsq := sq_nonneg (collarSphereWaveDt (PW i) σ_side Ω_rot k t y φ -
          τ * carlemanWeightQ t * (PW i).v t y φ)
        have hqv : (τ * carlemanWeightQ t * (PW i).v t y φ) ^ 2 ≤ τ ^ 2 * ((PW i).v t y φ) ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hq2_le
            (by positivity : 0 ≤ τ ^ 2 * ((PW i).v t y φ) ^ 2)
          linarith [show (τ * carlemanWeightQ t * (PW i).v t y φ) ^ 2 =
            (carlemanWeightQ t) ^ 2 * (τ ^ 2 * ((PW i).v t y φ) ^ 2) by ring]
        have hcs :
            (collarSphereWaveDt (PW i) σ_side Ω_rot k t y φ +
              τ * carlemanWeightQ t * (PW i).v t y φ) ^ 2 ≤
            2 * (collarSphereWaveDt (PW i) σ_side Ω_rot k t y φ) ^ 2 +
              2 * (τ * carlemanWeightQ t * (PW i).v t y φ) ^ 2 := by
          have hrw :
              2 * (collarSphereWaveDt (PW i) σ_side Ω_rot k t y φ) ^ 2 +
                2 * (τ * carlemanWeightQ t * (PW i).v t y φ) ^ 2 -
              (collarSphereWaveDt (PW i) σ_side Ω_rot k t y φ +
                τ * carlemanWeightQ t * (PW i).v t y φ) ^ 2 =
              (collarSphereWaveDt (PW i) σ_side Ω_rot k t y φ -
                τ * carlemanWeightQ t * (PW i).v t y φ) ^ 2 := by ring
          linarith only [hsq, hrw]
        linarith only [hcs, hqv]
      have hm := mul_le_mul_of_nonneg_left hsum_le hCUW
      have hu_pt := h_U_le j t ht y hy φ hφ
      linarith
    have hRHS_o : Continuous fun p : ℝ × ℝ × ℝ =>
        C_UW * ((∑ l : Fin NU, ((U l).u p.1 p.2.1 p.2.2) ^ 2) +
          ∑ i : Fin NW, W_mode_pt i p.1 p.2.1 p.2.2) + E_cut_U j p.1 p.2.1 p.2.2 :=
      (continuous_const.mul (hsum_u2_c.add hsum_W_c)).add (hEcutU_cont j)
    have hpt_j : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
        ((U j).ut t y φ + τ * carlemanWeightQ t * (U j).u t y φ) ^ 2 ≤
          C_UW * ((∑ l : Fin NU, ((U l).u t y φ) ^ 2) + ∑ i : Fin NW, W_mode_pt i t y φ) +
            E_cut_U j t y φ := by
      intro t ht y hy φ hφ
      exact le_on_Icc_of_le_on_Ioo_continuous
        (hLHS_o.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
        (hRHS_o.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
        (fun y' hy' => hpt_j_ioo t ht y' hy' φ hφ) y hy
    have hm := triple_int_mono hab hLHS_o hRHS_o hpt_j
    rw [triple_int_add (continuous_const.mul (hsum_u2_c.add hsum_W_c)) (hEcutU_cont j),
        triple_int_const_mul C_UW (hsum_u2_c.add hsum_W_c),
        triple_int_add hsum_u2_c hsum_W_c,
        triple_int_fin_sum hu2_c,
        triple_int_fin_sum hW_mode_c] at hm
    simp_rw [hW_mode_int] at hm
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hm
    exact le_trans ho hm
  have hTrans_sum :
      (τ ^ 2 / 4) * (∑ j : Fin NU, Iu j) ≤
        (NU : ℝ) * C_UW * ((∑ l : Fin NU, Iu l) +
          ((1 + 2 * τ ^ 2) * (∑ i : Fin NW, Iv i) +
           2 * (∑ i : Fin NW, IDt i) +
           (∑ i : Fin NW, Irot i) +
           (∑ i : Fin NW, Iang i))) + (∑ j : Fin NU, IEU j) := by
    have hs := Finset.sum_le_sum (s := (univ : Finset (Fin NU))) (fun j _ => hTrans_each j)
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have hMτ_pos : 0 < M_scale * τ := mul_pos hM_pos hτ_pos
  have hTrans_scaled := mul_le_mul_of_nonneg_left hTrans_sum (by positivity : 0 ≤ 1 / (M_scale * τ))
  have hLHS_trans_eq :
      (1 / (M_scale * τ)) * ((τ ^ 2 / 4) * (∑ j : Fin NU, Iu j)) =
        (τ / (4 * M_scale)) * (∑ j : Fin NU, Iu j) := by
    field_simp [hM_pos.ne', hτ_pos.ne']
  rw [hLHS_trans_eq] at hTrans_scaled
  have hratio_le : (1 / (M_scale * τ)) * ((NU : ℝ) * C_UW) ≤ 1 / (8 * τ) := by
    rw [show (1 / (M_scale * τ)) * ((NU : ℝ) * C_UW) = ((NU : ℝ) * C_UW) / (M_scale * τ) by ring]
    rw [div_le_div_iff₀ hMτ_pos (by positivity : 0 < 8 * τ)]
    dsimp [M_scale]
    have hcoeff : (NU : ℝ) * C_UW * 8 ≤ 8 * ((NU : ℝ) + 1) * (C_UW + 1) := by
      have hp : 0 ≤ (NU : ℝ) * 8 + 8 * C_UW + 8 := by positivity
      linarith [show 8 * ((NU : ℝ) + 1) * (C_UW + 1) - (NU : ℝ) * C_UW * 8 =
        (NU : ℝ) * 8 + 8 * C_UW + 8 by ring]
    have hm := mul_le_mul_of_nonneg_right hcoeff hτ_pos.le
    linarith [hm, show ((NU : ℝ) * C_UW * 8) * τ = (NU : ℝ) * C_UW * (8 * τ) by ring]
  have hbig_nn :
      0 ≤ (∑ l : Fin NU, Iu l) +
          ((1 + 2 * τ ^ 2) * (∑ i : Fin NW, Iv i) +
           2 * (∑ i : Fin NW, IDt i) +
           (∑ i : Fin NW, Irot i) +
           (∑ i : Fin NW, Iang i)) := by positivity
  have hTrans_bound :
      (τ / (4 * M_scale)) * (∑ j : Fin NU, Iu j) ≤
        (1 / (8 * τ)) * (∑ j : Fin NU, Iu j) +
        ((1 + 2 * τ ^ 2) / (8 * τ)) * (∑ i : Fin NW, Iv i) +
        (1 / (4 * τ)) * (∑ i : Fin NW, IDt i) +
        (1 / (8 * τ)) * (∑ i : Fin NW, Irot i) +
        (1 / (8 * τ)) * (∑ i : Fin NW, Iang i) +
        (1 / (M_scale * τ)) * (∑ j : Fin NU, IEU j) := by
    have hm := mul_le_mul_of_nonneg_right hratio_le hbig_nn
    linarith [hTrans_scaled, hm,
      show (1 / (M_scale * τ)) * ((NU : ℝ) * C_UW * ((∑ l : Fin NU, Iu l) +
          ((1 + 2 * τ ^ 2) * (∑ i : Fin NW, Iv i) + 2 * (∑ i : Fin NW, IDt i) +
           (∑ i : Fin NW, Irot i) + (∑ i : Fin NW, Iang i))) + (∑ j : Fin NU, IEU j)) =
        ((1 / (M_scale * τ)) * ((NU : ℝ) * C_UW)) * ((∑ l : Fin NU, Iu l) +
          ((1 + 2 * τ ^ 2) * (∑ i : Fin NW, Iv i) + 2 * (∑ i : Fin NW, IDt i) +
           (∑ i : Fin NW, Irot i) + (∑ i : Fin NW, Iang i))) +
        (1 / (M_scale * τ)) * (∑ j : Fin NU, IEU j) by ring,
      show (1 / (8 * τ)) * ((∑ l : Fin NU, Iu l) +
          ((1 + 2 * τ ^ 2) * (∑ i : Fin NW, Iv i) + 2 * (∑ i : Fin NW, IDt i) +
           (∑ i : Fin NW, Irot i) + (∑ i : Fin NW, Iang i))) =
        (1 / (8 * τ)) * (∑ j : Fin NU, Iu j) +
        ((1 + 2 * τ ^ 2) / (8 * τ)) * (∑ i : Fin NW, Iv i) +
        (1 / (4 * τ)) * (∑ i : Fin NW, IDt i) +
        (1 / (8 * τ)) * (∑ i : Fin NW, Irot i) +
        (1 / (8 * τ)) * (∑ i : Fin NW, Iang i) by ring]
  have hu_abs :
      (4 * (NW : ℝ) * C_WU + 1 / (8 * τ)) * (∑ j : Fin NU, Iu j) ≤
        (τ / (8 * M_scale)) * (∑ j : Fin NU, Iu j) := by
    apply mul_le_mul_of_nonneg_right _ hIu_nn
    have h1 : 1 / (8 * τ) ≤ 1 := by
      rw [div_le_one (by positivity : 0 < 8 * τ)]; linarith only [hτ_ge8]
    have h2 : 4 * (NW : ℝ) * C_WU + 1 ≤ τ / (8 * M_scale) := by
      rw [le_div_iff₀ (by positivity : 0 < 8 * M_scale)]
      dsimp [M_scale] at hτ_coup ⊢
      linarith only [hτ_coup]
    linarith only [h1, h2]
  have hv_abs :
      ((1 + 2 * τ ^ 2) / (8 * τ)) * (∑ i : Fin NW, Iv i) ≤
        (singularWaveCarlemanRotConst Ω_rot / 2) * τ ^ (13 / 5 : ℝ) * (∑ i : Fin NW, Iv i) := by
    apply mul_le_mul_of_nonneg_right _ hIv_nn
    have h1 : (1 + 2 * τ ^ 2) / (8 * τ) ≤ τ ^ 2 := by
      rw [div_le_iff₀ (by positivity : 0 < 8 * τ)]
      have hp1 := mul_nonneg (by linarith only [hτ_ge8] : (0 : ℝ) ≤ τ - 8) (sq_nonneg τ)
      have hp2 := mul_nonneg (by linarith only [hτ_ge8] : (0 : ℝ) ≤ τ - 8)
        (by linarith only [hτ_ge8] : (0 : ℝ) ≤ τ + 8)
      linarith
    have h2 : τ ^ 2 ≤ (singularWaveCarlemanRotConst Ω_rot / 2) * τ ^ (13 / 5 : ℝ) := by
      have hpos_c : 0 ≤ (2 * (8 * C_pert + 2) + (8 * C_pert + 2) ^ 2) * τ ^ 2 := by positivity
      linarith only [hτ_rot, hpos_c]
    linarith only [h1, h2]
  have hDt_abs : (1 / (4 * τ)) * (∑ i : Fin NW, IDt i) ≤ (τ ^ 2 / 4) * (∑ i : Fin NW, IDt i) := by
    apply mul_le_mul_of_nonneg_right _ hIDt_nn
    rw [div_le_div_iff₀ (by positivity : 0 < 4 * τ) (by norm_num : (0 : ℝ) < 4)]
    have hcu : 1 ≤ τ ^ 2 * τ := by
      have h1 : 1 ≤ τ ^ 2 := by
        have hp' := mul_nonneg (by linarith only [hτ_ge8] : (0 : ℝ) ≤ τ - 1)
          (by linarith only [hτ_ge8] : (0 : ℝ) ≤ τ + 1)
        linarith
      have hm := mul_le_mul h1 (by linarith only [hτ_ge8] : (1 : ℝ) ≤ τ) (by norm_num) (sq_nonneg τ)
      linarith
    linarith only [hcu]
  have hrot_abs : (1 / (8 * τ)) * (∑ i : Fin NW, Irot i) ≤ (τ / 4) * (∑ i : Fin NW, Irot i) := by
    apply mul_le_mul_of_nonneg_right _ hIrot_nn
    rw [div_le_div_iff₀ (by positivity : 0 < 8 * τ) (by norm_num : (0 : ℝ) < 4)]
    have hp := mul_nonneg (by linarith only [hτ_ge8] : (0 : ℝ) ≤ τ - 1)
      (by linarith only [hτ_ge8] : (0 : ℝ) ≤ τ + 1)
    linarith
  have hang_abs : (1 / (8 * τ)) * (∑ i : Fin NW, Iang i) ≤ ∑ i : Fin NW, Iang i := by
    have h1 : 1 / (8 * τ) ≤ 1 := by
      rw [div_le_one (by positivity : 0 < 8 * τ)]; linarith only [hτ_ge8]
    have hm := mul_le_mul_of_nonneg_right h1 hIang_nn
    linarith
  have hIu_split : (τ / (4 * M_scale)) * (∑ j : Fin NU, Iu j) =
      (τ / (8 * M_scale)) * (∑ j : Fin NU, Iu j) +
      (τ / (8 * M_scale)) * (∑ j : Fin NU, Iu j) := by simp only [← div_div]; ring
  have hIv_split :
      singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ) * (∑ i : Fin NW, Iv i) =
      (singularWaveCarlemanRotConst Ω_rot / 2) * τ ^ (13 / 5 : ℝ) * (∑ i : Fin NW, Iv i) +
      (singularWaveCarlemanRotConst Ω_rot / 2) * τ ^ (13 / 5 : ℝ) * (∑ i : Fin NW, Iv i) := by ring
  have hu_comb :
      4 * (NW : ℝ) * C_WU * (∑ j : Fin NU, Iu j) + (1 / (8 * τ)) * (∑ j : Fin NU, Iu j) =
      (4 * (NW : ℝ) * C_WU + 1 / (8 * τ)) * (∑ j : Fin NU, Iu j) := by ring
  change (singularWaveCarlemanRotConst Ω_rot / 2) * τ ^ (13 / 5 : ℝ) * (∑ i : Fin NW, Iv i) +
      (τ / (8 * M_scale)) * (∑ j : Fin NU, Iu j) ≤
    4 * (∑ i : Fin NW, IEW i) + (1 / (M_scale * τ)) * (∑ j : Fin NU, IEU j)
  linarith only [hWave_sum, hTrans_bound, hu_abs, hv_abs, hDt_abs, hrot_abs, hang_abs,
    hIu_split, hIv_split, hu_comb]

/-- Constructs a compactly cut-off Carleman-weighted `C2SphereZeroMeanWaveProfile3D a b wp₀`
`v_cut(t, y, φ) = e^{-τ ψ(t)} χ_{a, t₂, b}(t) w(t, y, φ)` from an
`UncutoffSphereZeroMeanWaveProfile3D wp₀` (`0 sorry`). -/
def mkWeightedCutoffSphereWaveProfile3D {wp₀ : ℝ → ℝ}
    (W : UncutoffSphereZeroMeanWaveProfile3D wp₀)
    (a : ℝ) {t₂ b : ℝ} (htb : t₂ < b) (τ : ℝ) :
    C2SphereZeroMeanWaveProfile3D a b wp₀ :=
  let E : ℝ → ℝ := fun t => Real.exp (-τ * carlemanWeightPsi t)
  let q : ℝ → ℝ := carlemanWeightQ
  let qp : ℝ → ℝ := carlemanWeightQp
  let χ : ℝ → ℝ := twoSidedRadialCutoffC2 a t₂ b
  let χ' : ℝ → ℝ := twoSidedRadialCutoffC2Deriv a t₂ b
  let χ'' : ℝ → ℝ := twoSidedRadialCutoffC2Deriv2 a t₂ b
  let A : ℝ → ℝ := fun t => E t * χ t
  let A' : ℝ → ℝ := fun t => E t * (-τ * q t * χ t + χ' t)
  let A'' : ℝ → ℝ := fun t =>
    E t * ((τ ^ 2 * (q t) ^ 2 - τ * qp t) * χ t - 2 * τ * q t * χ' t + χ'' t)
  have hE_d : ∀ t : ℝ, HasDerivAt E (E t * (-τ * q t)) t := fun t => by
    simpa [E, q] using ((hasDerivAt_carlemanWeightPsi t).const_mul (-τ)).exp
  have hA_d : ∀ t : ℝ, HasDerivAt A (A' t) t := fun t => by
    convert (hE_d t).fun_mul (hasDerivAt_twoSidedRadialCutoffC2 htb t) using 1
    dsimp [A', E, χ, χ', q]; ring
  have hA'_d : ∀ t : ℝ, HasDerivAt A' (A'' t) t := fun t => by
    have hinner : HasDerivAt (fun z => -τ * q z * χ z + χ' z)
        (-τ * qp t * χ t + (-τ * q t) * χ' t + χ'' t) t :=
      (((hasDerivAt_carlemanWeightQ t).const_mul (-τ)).fun_mul
        (hasDerivAt_twoSidedRadialCutoffC2 htb t)).fun_add
        (hasDerivAt_twoSidedRadialCutoffC2Deriv htb t)
    convert (hE_d t).fun_mul hinner using 1
    dsimp [A'', E, χ, χ', χ'', q, qp]; ring
  have hE_c : Continuous E :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_carlemanWeightPsi t).continuousAt))
  have hQ_c : Continuous q :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_carlemanWeightQ t).continuousAt
  have hQp_c : Continuous qp :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_carlemanWeightQp t).continuousAt
  have hχ_c := continuous_twoSidedRadialCutoffC2 a t₂ b
  have hχ'_c := continuous_twoSidedRadialCutoffC2Deriv a t₂ b
  have hχ''_c := continuous_twoSidedRadialCutoffC2Deriv2 a t₂ b
  have hA_c : Continuous A := hE_c.mul hχ_c
  have hA'_c : Continuous A' := hE_c.mul (((continuous_const.mul hQ_c).mul hχ_c).add hχ'_c)
  have hA''_c : Continuous A'' := hE_c.mul
    (((((continuous_const.mul (hQ_c.pow 2)).sub (continuous_const.mul hQp_c)).mul hχ_c).sub
      ((continuous_const.mul hQ_c).mul hχ'_c)).add hχ''_c)
  have hprops := twoSidedRadialCutoffC2_properties (a := a) htb
  have hAa0 : A a = 0 := by dsimp [A, χ]; rw [hprops.1, mul_zero]
  have hA'a0 : A' a = 0 := by dsimp [A', χ, χ']; rw [hprops.1, hprops.2.1]; ring
  have hAb0 : A b = 0 := by dsimp [A, χ]; rw [hprops.2.2.1, mul_zero]
  have hA'b0 : A' b = 0 := by dsimp [A', χ, χ']; rw [hprops.2.2.1, hprops.2.2.2.1]; ring
  { v := fun t y φ => A t * W.w t y φ
    vt := fun t y φ => A' t * W.w t y φ + A t * W.wt t y φ
    vy := fun t y φ => A t * W.wy t y φ
    vp := fun t y φ => A t * W.wp t y φ
    vtt := fun t y φ => A'' t * W.w t y φ + 2 * A' t * W.wt t y φ + A t * W.wtt t y φ
    vty := fun t y φ => A' t * W.wy t y φ + A t * W.wty t y φ
    vtp := fun t y φ => A' t * W.wp t y φ + A t * W.wtp t y φ
    vyy := fun t y φ => A t * W.wyy t y φ
    vyp := fun t y φ => A t * W.wyp t y φ
    vpp := fun t y φ => A t * W.wpp t y φ
    vy_norm := fun t y φ => A t * W.wy_norm t y φ
    vp_norm := fun t y φ => A t * W.wp_norm t y φ
    v_ang_lap := fun t y φ => A t * W.w_ang_lap t y φ
    cont_v := (hA_c.comp continuous_fst).mul W.cont_w
    cont_vt := ((hA'_c.comp continuous_fst).mul W.cont_w).add ((hA_c.comp continuous_fst).mul W.cont_wt)
    cont_vp := (hA_c.comp continuous_fst).mul W.cont_wp
    cont_vtt := (((hA''_c.comp continuous_fst).mul W.cont_w).add
      ((continuous_const.mul (hA'_c.comp continuous_fst)).mul W.cont_wt)).add
      ((hA_c.comp continuous_fst).mul W.cont_wtt)
    cont_vtp := ((hA'_c.comp continuous_fst).mul W.cont_wp).add ((hA_c.comp continuous_fst).mul W.cont_wtp)
    cont_vpp := (hA_c.comp continuous_fst).mul W.cont_wpp
    cont_vy_norm := (hA_c.comp continuous_fst).mul W.cont_wy_norm
    cont_vp_norm := (hA_c.comp continuous_fst).mul W.cont_wp_norm
    cont_v_ang_lap := (hA_c.comp continuous_fst).mul W.cont_w_ang_lap
    contOn_vy := (hA_c.comp continuous_fst).continuousOn.mul W.contOn_wy
    contOn_vty := ((hA'_c.comp continuous_fst).continuousOn.mul W.contOn_wy).add
      ((hA_c.comp continuous_fst).continuousOn.mul W.contOn_wty)
    contOn_vyy := (hA_c.comp continuous_fst).continuousOn.mul W.contOn_wyy
    contOn_vyp := (hA_c.comp continuous_fst).continuousOn.mul W.contOn_wyp
    deriv_v_t := fun t y hy φ => (hA_d t).fun_mul (W.deriv_w_t t y hy φ)
    deriv_v_y := fun t y hy φ => (W.deriv_w_y t y hy φ).const_mul (A t)
    deriv_v_p := fun t y hy φ => (W.deriv_w_p t y hy φ).const_mul (A t)
    deriv_vt_t := fun t y hy φ => by
      convert ((hA'_d t).fun_mul (W.deriv_w_t t y hy φ)).fun_add
        ((hA_d t).fun_mul (W.deriv_wt_t t y hy φ)) using 1
      ring
    deriv_vt_y := fun t y hy φ =>
      ((W.deriv_w_y t y hy φ).const_mul (A' t)).fun_add ((W.deriv_wt_y t y hy φ).const_mul (A t))
    deriv_vt_p := fun t y hy φ =>
      ((W.deriv_w_p t y hy φ).const_mul (A' t)).fun_add ((W.deriv_wt_p t y hy φ).const_mul (A t))
    deriv_vy_t := fun t y hy φ => (hA_d t).fun_mul (W.deriv_wy_t t y hy φ)
    deriv_vy_y := fun t y hy φ => (W.deriv_wy_y t y hy φ).const_mul (A t)
    deriv_vy_p := fun t y hy φ => (W.deriv_wy_p t y hy φ).const_mul (A t)
    deriv_vp_t := fun t y hy φ => (hA_d t).fun_mul (W.deriv_wp_t t y hy φ)
    deriv_vp_y := fun t y hy φ => (W.deriv_wp_y t y hy φ).const_mul (A t)
    deriv_vp_p := fun t y hy φ => (W.deriv_wp_p t y hy φ).const_mul (A t)
    vy_norm_eq := fun t y hy φ => by rw [W.wy_norm_eq t y hy φ]; ring
    vp_norm_eq := fun t y hy φ => by rw [W.wp_norm_eq t y hy φ]; ring
    ang_lap_eq := fun t y hy φ => by rw [W.ang_lap_eq t y hy φ]; ring
    bdry_a := fun y _ φ => by simp [hAa0, hA'a0]
    bdry_b := fun y _ φ => by simp [hAb0, hA'b0]
    per_v := fun t y hy => by rw [W.per_w t y hy]
    per_vt := fun t y hy => by rw [W.per_w t y hy, W.per_wt t y hy]
    per_vy := fun t y hy => by rw [W.per_wy t y hy]
    per_vp := fun t y hy => by rw [W.per_wp t y hy]
    zero_mean := fun t _ y hy => by
      rw [intervalIntegral.integral_const_mul, W.zero_mean t y hy, mul_zero] }

lemma mkWeightedCutoffSphereWaveProfile3D_v {wp₀ : ℝ → ℝ}
    (W : UncutoffSphereZeroMeanWaveProfile3D wp₀) (a : ℝ) {t₂ b : ℝ} (htb : t₂ < b) (τ t y φ : ℝ) :
    (mkWeightedCutoffSphereWaveProfile3D W a htb τ).v t y φ =
      Real.exp (-τ * carlemanWeightPsi t) * twoSidedRadialCutoffC2 a t₂ b t * W.w t y φ := rfl

lemma mkWeightedCutoffSphereWaveProfile3D_vp {wp₀ : ℝ → ℝ}
    (W : UncutoffSphereZeroMeanWaveProfile3D wp₀) (a : ℝ) {t₂ b : ℝ} (htb : t₂ < b) (τ t y φ : ℝ) :
    (mkWeightedCutoffSphereWaveProfile3D W a htb τ).vp t y φ =
      Real.exp (-τ * carlemanWeightPsi t) * twoSidedRadialCutoffC2 a t₂ b t * W.wp t y φ := rfl

lemma mkWeightedCutoffSphereWaveProfile3D_vy_norm {wp₀ : ℝ → ℝ}
    (W : UncutoffSphereZeroMeanWaveProfile3D wp₀) (a : ℝ) {t₂ b : ℝ} (htb : t₂ < b) (τ t y φ : ℝ) :
    (mkWeightedCutoffSphereWaveProfile3D W a htb τ).vy_norm t y φ =
      Real.exp (-τ * carlemanWeightPsi t) * twoSidedRadialCutoffC2 a t₂ b t * W.wy_norm t y φ := rfl

lemma mkWeightedCutoffSphereWaveProfile3D_vp_norm {wp₀ : ℝ → ℝ}
    (W : UncutoffSphereZeroMeanWaveProfile3D wp₀) (a : ℝ) {t₂ b : ℝ} (htb : t₂ < b) (τ t y φ : ℝ) :
    (mkWeightedCutoffSphereWaveProfile3D W a htb τ).vp_norm t y φ =
      Real.exp (-τ * carlemanWeightPsi t) * twoSidedRadialCutoffC2 a t₂ b t * W.wp_norm t y φ := rfl

theorem mkWeightedCutoffSphereWaveProfile3D_conj_eq {wp₀ : ℝ → ℝ}
    (W : UncutoffSphereZeroMeanWaveProfile3D wp₀)
    (a : ℝ) {t₂ b : ℝ} (htb : t₂ < b) (σ_side Ω_rot k τ t y φ : ℝ) :
    (collarSphereWaveDt (mkWeightedCutoffSphereWaveProfile3D W a htb τ) σ_side Ω_rot k t y φ +
       τ * carlemanWeightQ t * (mkWeightedCutoffSphereWaveProfile3D W a htb τ).v t y φ =
     Real.exp (-τ * carlemanWeightPsi t) *
       (twoSidedRadialCutoffC2 a t₂ b t *
          (W.wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * W.wp t y φ) +
        twoSidedRadialCutoffC2Deriv a t₂ b t * W.w t y φ)) ∧
    (conjugatedSphereSingularWaveOp3D (mkWeightedCutoffSphereWaveProfile3D W a htb τ)
       σ_side Ω_rot k τ t y φ =
     Real.exp (-τ * carlemanWeightPsi t) *
       (twoSidedRadialCutoffC2 a t₂ b t *
          physicalSphereSingularWaveOp3D W σ_side Ω_rot k t y φ +
        2 * twoSidedRadialCutoffC2Deriv a t₂ b t *
          (W.wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * W.wp t y φ) +
        twoSidedRadialCutoffC2Deriv2 a t₂ b t * W.w t y φ)) := by
  refine ⟨?_, ?_⟩
  · unfold collarSphereWaveDt; dsimp [mkWeightedCutoffSphereWaveProfile3D]; ring
  · unfold conjugatedSphereSingularWaveOp3D physicalSphereSingularWaveOp3D
    dsimp [mkWeightedCutoffSphereWaveProfile3D]; ring

/-- Total un-cutoff pole-free `S²` physical 1-jet energy density on `ℝ × [-1, 1] × [0, 2π]`
for a coupled 3D singular wave–transport system (`0 sorry`). -/
def uncutoffSphereSystemJetDensity3D {NW NU : ℕ} {wp₀ : ℝ → ℝ}
    (W : Fin NW → UncutoffSphereZeroMeanWaveProfile3D wp₀)
    (U : Fin NU → UncutoffTransportProfile3D)
    (σ_side Ω_rot k t y φ : ℝ) : ℝ :=
  (∑ j : Fin NU, ((U j).u t y φ) ^ 2) +
  (∑ i : Fin NW,
    (((W i).w t y φ) ^ 2 +
     ((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) ^ 2 +
     Ω_rot ^ 2 * Real.exp (-2 * t) * ((W i).wp t y φ) ^ 2 +
     ((W i).wy_norm t y φ) ^ 2 +
     wp₀ y * ((W i).wp_norm t y φ) ^ 2))

lemma continuous_uncutoffSphereSystemJetDensity3D {NW NU : ℕ} {wp₀ : ℝ → ℝ}
    (W : Fin NW → UncutoffSphereZeroMeanWaveProfile3D wp₀)
    (U : Fin NU → UncutoffTransportProfile3D)
    (hwp₀_cont : Continuous wp₀) (σ_side Ω_rot k : ℝ) :
    Continuous fun p : ℝ × ℝ × ℝ =>
      uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k p.1 p.2.1 p.2.2 := by
  have hβ_c : Continuous (twoSidedAxialDrift σ_side Ω_rot k) := by
    unfold twoSidedAxialDrift; fun_prop
  have cy3 : Continuous fun p : ℝ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
  have hexp_c : Continuous fun p : ℝ × ℝ × ℝ => Real.exp (-2 * p.1) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  unfold uncutoffSphereSystemJetDensity3D
  refine (continuous_finsetSum univ fun j _ => (U j).cont_u.pow 2).add
    (continuous_finsetSum univ fun i _ => ?_)
  exact (((((W i).cont_w.pow 2).add
    (((W i).cont_wt.add ((hβ_c.comp continuous_fst).mul (W i).cont_wp)).pow 2)).add
    ((continuous_const.mul hexp_c).mul ((W i).cont_wp.pow 2))).add
    ((W i).cont_wy_norm.pow 2)).add
    ((hwp₀_cont.comp cy3).mul ((W i).cont_wp_norm.pow 2))

lemma uncutoffSphereSystemJetDensity3D_nonneg {NW NU : ℕ} {wp₀ : ℝ → ℝ}
    (W : Fin NW → UncutoffSphereZeroMeanWaveProfile3D wp₀)
    (U : Fin NU → UncutoffTransportProfile3D)
    (hwp₀_nn : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ wp₀ y)
    (σ_side Ω_rot k t : ℝ) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (φ : ℝ) :
    0 ≤ uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ := by
  unfold uncutoffSphereSystemJetDensity3D
  refine add_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)
    (Finset.sum_nonneg fun i _ => ?_)
  have hwp_y : 0 ≤ wp₀ y := hwp₀_nn y hy
  positivity

private lemma uncutoffSphereSystemJetDensity3D_pieces {NW NU : ℕ} {wp₀ : ℝ → ℝ}
    (W : Fin NW → UncutoffSphereZeroMeanWaveProfile3D wp₀)
    (U : Fin NU → UncutoffTransportProfile3D)
    (hwp₀_nn : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ wp₀ y)
    (σ_side Ω_rot k t : ℝ) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (φ : ℝ) :
    (∀ i : Fin NW,
      ((W i).w t y φ) ^ 2 ≤ uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ ∧
      ((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) ^ 2 ≤
        uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ ∧
      (((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) ^ 2 +
       Ω_rot ^ 2 * Real.exp (-2 * t) * ((W i).wp t y φ) ^ 2 +
       ((W i).wy_norm t y φ) ^ 2 +
       wp₀ y * ((W i).wp_norm t y φ) ^ 2 +
       ((W i).w t y φ) ^ 2) ≤ uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ) ∧
    (∀ j : Fin NU,
      ((U j).u t y φ) ^ 2 ≤ uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ) := by
  have hsumU_nn : 0 ≤ ∑ l : Fin NU, ((U l).u t y φ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  let termW : Fin NW → ℝ := fun i =>
    ((W i).w t y φ) ^ 2 +
    ((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) ^ 2 +
    Ω_rot ^ 2 * Real.exp (-2 * t) * ((W i).wp t y φ) ^ 2 +
    ((W i).wy_norm t y φ) ^ 2 +
    wp₀ y * ((W i).wp_norm t y φ) ^ 2
  have htermW_nn : ∀ l : Fin NW, 0 ≤ termW l := by
    intro l; dsimp [termW]; have := hwp₀_nn y hy; positivity
  have hsumW_nn : 0 ≤ ∑ l : Fin NW, termW l := Finset.sum_nonneg fun l _ => htermW_nn l
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hi_le : termW i ≤ uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ := by
      have hsingle := Finset.single_le_sum (fun l _ => htermW_nn l) (mem_univ i)
      dsimp [uncutoffSphereSystemJetDensity3D, termW] at hsingle ⊢
      linarith
    have hwp_y : 0 ≤ wp₀ y := hwp₀_nn y hy
    have hrot_nn : 0 ≤ Ω_rot ^ 2 * Real.exp (-2 * t) * ((W i).wp t y φ) ^ 2 := by positivity
    have hang1_nn : 0 ≤ ((W i).wy_norm t y φ) ^ 2 := sq_nonneg _
    have hang2_nn : 0 ≤ wp₀ y * ((W i).wp_norm t y φ) ^ 2 := by positivity
    have hw0_nn : 0 ≤ ((W i).w t y φ) ^ 2 := sq_nonneg _
    have hw1_nn : 0 ≤ ((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) ^ 2 :=
      sq_nonneg _
    dsimp [termW] at hi_le
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hj_le := Finset.single_le_sum (f := fun l : Fin NU => ((U l).u t y φ) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ j)
    dsimp [uncutoffSphereSystemJetDensity3D] at hsumW_nn ⊢
    linarith

private def cutoffSphereWaveL3D {wp₀ : ℝ → ℝ}
    (W : UncutoffSphereZeroMeanWaveProfile3D wp₀)
    (L_phys_i R_phys_i : ℝ → ℝ → ℝ → ℝ)
    (a t₂' t₂ b σ_side Ω_rot k τ t y φ : ℝ) : ℝ :=
  Real.exp (-τ * carlemanWeightPsi t) *
    (twoSidedRadialCutoffC2 a t₂ b t * |L_phys_i t y φ| +
     ((1 - twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t) *
        twoSidedRadialCutoffC2 a t₂ b t * |R_phys_i t y φ| +
      |2 * twoSidedRadialCutoffC2Deriv a t₂ b t *
          (W.wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * W.wp t y φ) +
       twoSidedRadialCutoffC2Deriv2 a t₂ b t * W.w t y φ|))

private lemma continuous_cutoffSphereWaveL3D {wp₀ : ℝ → ℝ}
    (W : UncutoffSphereZeroMeanWaveProfile3D wp₀)
    {L_phys_i R_phys_i : ℝ → ℝ → ℝ → ℝ}
    (hL_c : Continuous fun p : ℝ × ℝ × ℝ => L_phys_i p.1 p.2.1 p.2.2)
    (hR_c : Continuous fun p : ℝ × ℝ × ℝ => R_phys_i p.1 p.2.1 p.2.2)
    (a t₂' t₂ b σ_side Ω_rot k τ : ℝ) :
    Continuous fun p : ℝ × ℝ × ℝ =>
      cutoffSphereWaveL3D W L_phys_i R_phys_i a t₂' t₂ b σ_side Ω_rot k τ p.1 p.2.1 p.2.2 := by
  have cfst3 : Continuous fun p : ℝ × ℝ × ℝ => p.1 := continuous_fst
  have hPsi_c : Continuous carlemanWeightPsi :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_carlemanWeightPsi t).continuousAt
  have hE_c : Continuous fun t : ℝ => Real.exp (-τ * carlemanWeightPsi t) :=
    Real.continuous_exp.comp (continuous_const.mul hPsi_c)
  have hβ_c : Continuous (twoSidedAxialDrift σ_side Ω_rot k) := by
    unfold twoSidedAxialDrift; fun_prop
  have cχ := (continuous_twoSidedRadialCutoffC2 a t₂ b).comp cfst3
  have cχ' := (continuous_twoSidedRadialCutoffC2Deriv a t₂ b).comp cfst3
  have cχ'' := (continuous_twoSidedRadialCutoffC2Deriv2 a t₂ b).comp cfst3
  have cξ := (continuous_twoSidedRadialCutoffC2 (a + 1) t₂' t₂).comp cfst3
  unfold cutoffSphereWaveL3D
  exact (hE_c.comp cfst3).mul
    ((cχ.mul hL_c.abs).add
      ((((continuous_const.sub cξ).mul cχ).mul hR_c.abs).add
        ((((continuous_const.mul cχ').mul
          (W.cont_wt.add ((hβ_c.comp cfst3).mul W.cont_wp))).add
          (cχ''.mul W.cont_w)).abs)))

private lemma cutoff_sphere_wave_pointwise_bounds_3d {a t₂' t₂ b : ℝ} {NW NU : ℕ}
    {wp₀ : ℝ → ℝ}
    (W : Fin NW → UncutoffSphereZeroMeanWaveProfile3D wp₀)
    (U : Fin NU → UncutoffTransportProfile3D)
    {L_phys R_phys : Fin NW → ℝ → ℝ → ℝ → ℝ}
    {σ_side Ω_rot k C_pert C_WU C_UW τ : ℝ}
    (ht2'_t2 : t₂' < t₂) (ht2_b : t₂ < b)
    (hCp : 0 ≤ C_pert) (_hCWU : 0 ≤ C_WU) (hCUW : 0 ≤ C_UW)
    (hwp₀_nn : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ wp₀ y)
    (h_op_le : ∀ i, ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |physicalSphereSingularWaveOp3D (W i) σ_side Ω_rot k t y φ| ≤
        |L_phys i t y φ| + |R_phys i t y φ|)
    (h_Rphys_le : ∀ i, ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (R_phys i t y φ) ^ 2 ≤ C_pert *
        (((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) ^ 2 +
         Ω_rot ^ 2 * Real.exp (-2 * t) * ((W i).wp t y φ) ^ 2 +
         ((W i).wy_norm t y φ) ^ 2 +
         wp₀ y * ((W i).wp_norm t y φ) ^ 2 +
         ((W i).w t y φ) ^ 2))
    (h_Lphys_le : ∀ i, ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (L_phys i t y φ) ^ 2 ≤ C_WU * (∑ j : Fin NU, ((U j).u t y φ) ^ 2)) :
    let K_cut : ℝ := 12 * (C_pert + C_UW + 4)
    (∀ i, ∀ t ∈ Icc a b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |conjugatedSphereSingularWaveOp3D (mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ)
         σ_side Ω_rot k τ t y φ| ≤
        |cutoffSphereWaveL3D (W i) (L_phys i) (R_phys i) a t₂' t₂ b σ_side Ω_rot k τ t y φ| +
        |cutoffWaveR13D (R_phys i) a t₂' t₂ τ t y φ|) ∧
    (∀ i, ∀ t ∈ Icc a b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (cutoffWaveR13D (R_phys i) a t₂' t₂ τ t y φ) ^ 2 ≤ C_pert *
        ((collarSphereWaveDt (mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ)
            σ_side Ω_rot k t y φ +
            τ * carlemanWeightQ t *
              (mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2 +
         Ω_rot ^ 2 * Real.exp (-2 * t) *
           ((mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).vp t y φ) ^ 2 +
         ((mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).vy_norm t y φ) ^ 2 +
         wp₀ y * ((mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).vp_norm t y φ) ^ 2 +
         ((mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2)) ∧
    (∀ i, ∀ t ∈ Icc a b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (cutoffSphereWaveL3D (W i) (L_phys i) (R_phys i) a t₂' t₂ b σ_side Ω_rot k τ t y φ) ^ 2 ≤
        (2 * C_WU) * (∑ j : Fin NU,
          ((mkWeightedCutoffTransportProfile3D (U j) a ht2_b τ).u t y φ) ^ 2) +
        (K_cut * Real.exp (-2 * τ * carlemanWeightPsi t) * cutoffEnvelopeB a t₂' t₂ b t) *
          uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ) := by
  intro K_cut
  have hnest := twoSidedRadialCutoffC2_nested_support a ht2'_t2 ht2_b
  have hpχ := twoSidedRadialCutoffC2_properties (a := a) ht2_b
  have hpξ := twoSidedRadialCutoffC2_properties (a := a + 1) ht2'_t2
  refine ⟨?_, ?_, ?_⟩
  · intro i t ht y hy φ hφ
    rw [(mkWeightedCutoffSphereWaveProfile3D_conj_eq (W i) a ht2_b σ_side Ω_rot k τ t y φ).2]
    set E : ℝ := Real.exp (-τ * carlemanWeightPsi t)
    set χ : ℝ := twoSidedRadialCutoffC2 a t₂ b t
    set ξ : ℝ := twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t
    set comm : ℝ :=
      2 * twoSidedRadialCutoffC2Deriv a t₂ b t *
        ((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) +
      twoSidedRadialCutoffC2Deriv2 a t₂ b t * (W i).w t y φ
    have hE_pos : 0 < E := Real.exp_pos _
    have hχ_nn : 0 ≤ χ := (hpχ.2.2.2.2.1 t).1
    have hξ_b : 0 ≤ ξ ∧ ξ ≤ 1 := hpξ.2.2.2.2.1 t
    have h1mξ_nn : 0 ≤ 1 - ξ := by linarith [hξ_b.2]
    have hpart : (1 - ξ) * χ + ξ = χ := hnest.2.1 t
    have hLW_nn : 0 ≤ cutoffSphereWaveL3D (W i) (L_phys i) (R_phys i)
        a t₂' t₂ b σ_side Ω_rot k τ t y φ := by
      unfold cutoffSphereWaveL3D
      exact mul_nonneg hE_pos.le (add_nonneg (mul_nonneg hχ_nn (abs_nonneg _))
        (add_nonneg (mul_nonneg (mul_nonneg h1mξ_nn hχ_nn) (abs_nonneg _)) (abs_nonneg _)))
    have hR1_abs : |cutoffWaveR13D (R_phys i) a t₂' t₂ τ t y φ| = E * ξ * |R_phys i t y φ| := by
      unfold cutoffWaveR13D
      rw [abs_mul, abs_mul, abs_of_pos hE_pos, abs_of_nonneg hξ_b.1]
    rw [abs_of_nonneg hLW_nn, hR1_abs, abs_mul, abs_of_pos hE_pos]
    have hassoc :
        χ * physicalSphereSingularWaveOp3D (W i) σ_side Ω_rot k t y φ +
          2 * twoSidedRadialCutoffC2Deriv a t₂ b t *
            ((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) +
          twoSidedRadialCutoffC2Deriv2 a t₂ b t * (W i).w t y φ =
        χ * physicalSphereSingularWaveOp3D (W i) σ_side Ω_rot k t y φ + comm := by
      dsimp [comm]; ring
    rw [hassoc]
    have htri1 :
        |χ * physicalSphereSingularWaveOp3D (W i) σ_side Ω_rot k t y φ + comm| ≤
          χ * |physicalSphereSingularWaveOp3D (W i) σ_side Ω_rot k t y φ| + |comm| := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_of_nonneg hχ_nn]
    have htri2 := add_le_add_left
      (mul_le_mul_of_nonneg_left (h_op_le i t ht.2 y hy φ hφ) hχ_nn) |comm|
    have hm := mul_le_mul_of_nonneg_left (htri1.trans htri2) hE_pos.le
    have halg :
        E * (χ * (|L_phys i t y φ| + |R_phys i t y φ|) + |comm|) =
          cutoffSphereWaveL3D (W i) (L_phys i) (R_phys i) a t₂' t₂ b σ_side Ω_rot k τ t y φ +
            E * ξ * |R_phys i t y φ| := by
      unfold cutoffSphereWaveL3D
      change E * (χ * (|L_phys i t y φ| + |R_phys i t y φ|) + |comm|) =
        E * (χ * |L_phys i t y φ| + ((1 - ξ) * χ * |R_phys i t y φ| + |comm|)) +
          E * ξ * |R_phys i t y φ|
      linear_combination -(E * |R_phys i t y φ|) * hpart
    linarith
  · intro i t ht y hy φ hφ
    have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have hwp_y : 0 ≤ wp₀ y := hwp₀_nn y hy_c
    by_cases hξ0 : twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t = 0
    · have h0 : (cutoffWaveR13D (R_phys i) a t₂' t₂ τ t y φ) ^ 2 = 0 := by
        unfold cutoffWaveR13D; rw [hξ0]; ring
      rw [h0]; positivity
    · have hχ1 := hnest.1 t hξ0
      rw [(mkWeightedCutoffSphereWaveProfile3D_conj_eq (W i) a ht2_b σ_side Ω_rot k τ t y φ).1,
          mkWeightedCutoffSphereWaveProfile3D_v, mkWeightedCutoffSphereWaveProfile3D_vp,
          mkWeightedCutoffSphereWaveProfile3D_vy_norm, mkWeightedCutoffSphereWaveProfile3D_vp_norm,
          hχ1.1, hχ1.2.1]
      have hξ_b := hpξ.2.2.2.2.1 t
      have hξ_sq : (twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t) ^ 2 ≤ 1 := by
        nlinarith [hξ_b.1, hξ_b.2]
      set E : ℝ := Real.exp (-τ * carlemanWeightPsi t)
      calc (cutoffWaveR13D (R_phys i) a t₂' t₂ τ t y φ) ^ 2
          = E ^ 2 * (twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t) ^ 2 * (R_phys i t y φ) ^ 2 := by
              unfold cutoffWaveR13D; ring
        _ ≤ E ^ 2 * 1 * (R_phys i t y φ) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hξ_sq (sq_nonneg _)) (sq_nonneg _)
        _ ≤ E ^ 2 * (C_pert *
              (((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) ^ 2 +
               Ω_rot ^ 2 * Real.exp (-2 * t) * ((W i).wp t y φ) ^ 2 +
               ((W i).wy_norm t y φ) ^ 2 +
               wp₀ y * ((W i).wp_norm t y φ) ^ 2 +
               ((W i).w t y φ) ^ 2)) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (h_Rphys_le i t ht.2 y hy φ hφ) (sq_nonneg _)
        _ = _ := by ring
  · intro i t ht y hy φ hφ
    have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have hDp := uncutoffSphereSystemJetDensity3D_pieces W U hwp₀_nn σ_side Ω_rot k t hy_c φ
    have hD_nn := uncutoffSphereSystemJetDensity3D_nonneg W U hwp₀_nn σ_side Ω_rot k t hy_c φ
    have hr1_sq : (|R_phys i t y φ|) ^ 2 ≤
        C_pert * uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ := by
      rw [sq_abs]
      exact le_trans (h_Rphys_le i t ht.2 y hy φ hφ)
        (mul_le_mul_of_nonneg_left (hDp.1 i).2.2 hCp)
    set E : ℝ := Real.exp (-τ * carlemanWeightPsi t)
    have hE_sq : E ^ 2 = Real.exp (-2 * τ * carlemanWeightPsi t) := by
      dsimp [E]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hsplit := sq_wave_cutoff_split_le hCp hD_nn hr1_sq (hDp.1 i).2.1 (hDp.1 i).1
      (K_cut := K_cut) (X := twoSidedRadialCutoffC2 a t₂ b t * |L_phys i t y φ|)
      (ξ := twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t)
      (χ := twoSidedRadialCutoffC2 a t₂ b t)
      (χ' := twoSidedRadialCutoffC2Deriv a t₂ b t)
      (χ'' := twoSidedRadialCutoffC2Deriv2 a t₂ b t)
      (by dsimp [K_cut]; linarith)
    have hm : E ^ 2 *
        (twoSidedRadialCutoffC2 a t₂ b t * |L_phys i t y φ| +
         ((1 - twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t) *
            twoSidedRadialCutoffC2 a t₂ b t * |R_phys i t y φ| +
          |2 * twoSidedRadialCutoffC2Deriv a t₂ b t *
              ((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) +
           twoSidedRadialCutoffC2Deriv2 a t₂ b t * (W i).w t y φ|)) ^ 2 ≤
        E ^ 2 * (2 * (twoSidedRadialCutoffC2 a t₂ b t * |L_phys i t y φ|) ^ 2) +
        E ^ 2 * (K_cut * cutoffEnvelopeB a t₂' t₂ b t *
          uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ) := by
      have hm0 := mul_le_mul_of_nonneg_left hsplit (sq_nonneg E)
      unfold cutoffEnvelopeB
      linarith
    have hL_sq :
        E ^ 2 * (2 * (twoSidedRadialCutoffC2 a t₂ b t * |L_phys i t y φ|) ^ 2) ≤
          (2 * C_WU) * (∑ j : Fin NU,
            ((mkWeightedCutoffTransportProfile3D (U j) a ht2_b τ).u t y φ) ^ 2) := by
      simp_rw [mkWeightedCutoffTransportProfile3D_u]
      have h1 : (twoSidedRadialCutoffC2 a t₂ b t * |L_phys i t y φ|) ^ 2 =
          (twoSidedRadialCutoffC2 a t₂ b t) ^ 2 * (L_phys i t y φ) ^ 2 := by
        rw [mul_pow, sq_abs]
      rw [h1]
      calc E ^ 2 * (2 * ((twoSidedRadialCutoffC2 a t₂ b t) ^ 2 * (L_phys i t y φ) ^ 2))
          ≤ E ^ 2 * (2 * ((twoSidedRadialCutoffC2 a t₂ b t) ^ 2 *
              (C_WU * ∑ j : Fin NU, ((U j).u t y φ) ^ 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (h_Lphys_le i t ht.2 y hy φ hφ) (sq_nonneg _))
                (by norm_num)) (sq_nonneg _)
        _ = ((2 * C_WU) * E ^ 2 * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) *
              ∑ j : Fin NU, ((U j).u t y φ) ^ 2 := by ring
        _ = (2 * C_WU) * ∑ j : Fin NU,
              (E * twoSidedRadialCutoffC2 a t₂ b t * (U j).u t y φ) ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
    have hLHS_eq :
        (cutoffSphereWaveL3D (W i) (L_phys i) (R_phys i)
          a t₂' t₂ b σ_side Ω_rot k τ t y φ) ^ 2 =
          E ^ 2 *
            (twoSidedRadialCutoffC2 a t₂ b t * |L_phys i t y φ| +
             ((1 - twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t) *
                twoSidedRadialCutoffC2 a t₂ b t * |R_phys i t y φ| +
              |2 * twoSidedRadialCutoffC2Deriv a t₂ b t *
                  ((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) +
               twoSidedRadialCutoffC2Deriv2 a t₂ b t * (W i).w t y φ|)) ^ 2 := by
      unfold cutoffSphereWaveL3D; ring
    have hEcut_eq :
        E ^ 2 * (K_cut * cutoffEnvelopeB a t₂' t₂ b t *
            uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ) =
          (K_cut * Real.exp (-2 * τ * carlemanWeightPsi t) * cutoffEnvelopeB a t₂' t₂ b t) *
            uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ := by
      rw [hE_sq]; ring
    linarith

private lemma cutoff_sphere_transport_pointwise_bound_3d {a t₂' t₂ b : ℝ} {NW NU : ℕ}
    {wp₀ : ℝ → ℝ}
    (W : Fin NW → UncutoffSphereZeroMeanWaveProfile3D wp₀)
    (U : Fin NU → UncutoffTransportProfile3D)
    {σ_side Ω_rot k C_pert C_UW τ : ℝ}
    (ht2'_t2 : t₂' < t₂) (ht2_b : t₂ < b)
    (hCp : 0 ≤ C_pert) (hCUW : 0 ≤ C_UW)
    (hwp₀_nn : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ wp₀ y)
    (h_Uphys_le : ∀ j, ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ((U j).ut t y φ) ^ 2 ≤ C_UW *
        uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ) :
    let K_cut : ℝ := 12 * (C_pert + C_UW + 4)
    ∀ j, ∀ t ∈ Icc a b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ((mkWeightedCutoffTransportProfile3D (U j) a ht2_b τ).ut t y φ +
         τ * carlemanWeightQ t *
           (mkWeightedCutoffTransportProfile3D (U j) a ht2_b τ).u t y φ) ^ 2 ≤
        (2 * C_UW) * ((∑ l : Fin NU,
            ((mkWeightedCutoffTransportProfile3D (U l) a ht2_b τ).u t y φ) ^ 2) +
          ∑ i : Fin NW,
            (((mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2 +
             (collarSphereWaveDt (mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ)
               σ_side Ω_rot k t y φ +
               τ * carlemanWeightQ t *
                 (mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2 +
             Ω_rot ^ 2 * Real.exp (-2 * t) *
               ((mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).vp t y φ) ^ 2 +
             ((mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).vy_norm t y φ) ^ 2 +
             wp₀ y * ((mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).vp_norm t y φ) ^ 2)) +
        (K_cut * Real.exp (-2 * τ * carlemanWeightPsi t) * cutoffEnvelopeB a t₂' t₂ b t) *
          uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ := by
  intro K_cut j t ht y hy φ hφ
  have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have hnest := twoSidedRadialCutoffC2_nested_support a ht2'_t2 ht2_b
  have hpξ := twoSidedRadialCutoffC2_properties (a := a + 1) ht2'_t2
  have hDp := uncutoffSphereSystemJetDensity3D_pieces W U hwp₀_nn σ_side Ω_rot k t hy_c φ
  have hD_nn := uncutoffSphereSystemJetDensity3D_nonneg W U hwp₀_nn σ_side Ω_rot k t hy_c φ
  set E : ℝ := Real.exp (-τ * carlemanWeightPsi t)
  set χ : ℝ := twoSidedRadialCutoffC2 a t₂ b t
  set ξ : ℝ := twoSidedRadialCutoffC2 (a + 1) t₂' t₂ t
  have hE_sq : E ^ 2 = Real.exp (-2 * τ * carlemanWeightPsi t) := by
    dsimp [E]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hpart : (1 - ξ) * χ + ξ = χ := hnest.2.1 t
  have hrewU :
      (mkWeightedCutoffTransportProfile3D (U j) a ht2_b τ).ut t y φ +
        τ * carlemanWeightQ t *
          (mkWeightedCutoffTransportProfile3D (U j) a ht2_b τ).u t y φ =
      E * (ξ * (U j).ut t y φ +
        ((1 - ξ) * χ * (U j).ut t y φ +
         twoSidedRadialCutoffC2Deriv a t₂ b t * (U j).u t y φ)) := by
    rw [mkWeightedCutoffTransportProfile3D_conj_eq (U j) a ht2_b τ t y φ]
    change E * (χ * (U j).ut t y φ + twoSidedRadialCutoffC2Deriv a t₂ b t * (U j).u t y φ) = _
    linear_combination -(E * (U j).ut t y φ) * hpart
  have hsplit := sq_transport_cutoff_split_le hCUW hD_nn
    (h_Uphys_le j t ht.2 y hy φ hφ) (hDp.2 j)
    (K_cut := K_cut) (X := ξ * (U j).ut t y φ)
    (ξ := ξ) (χ := χ)
    (χ' := twoSidedRadialCutoffC2Deriv a t₂ b t)
    (χ'' := twoSidedRadialCutoffC2Deriv2 a t₂ b t)
    (by dsimp [K_cut]; linarith)
  have hm := mul_le_mul_of_nonneg_left hsplit (sq_nonneg E)
  have hX_le :
      E ^ 2 * (2 * (ξ * (U j).ut t y φ) ^ 2) ≤
        (2 * C_UW) * ((∑ l : Fin NU,
            ((mkWeightedCutoffTransportProfile3D (U l) a ht2_b τ).u t y φ) ^ 2) +
          ∑ i : Fin NW,
            (((mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2 +
             (collarSphereWaveDt (mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ)
               σ_side Ω_rot k t y φ +
               τ * carlemanWeightQ t *
                 (mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2 +
             Ω_rot ^ 2 * Real.exp (-2 * t) *
               ((mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).vp t y φ) ^ 2 +
             ((mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).vy_norm t y φ) ^ 2 +
             wp₀ y * ((mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).vp_norm t y φ) ^ 2)) := by
    have hwp_y : 0 ≤ wp₀ y := hwp₀_nn y hy_c
    by_cases hξ0 : ξ = 0
    · rw [hξ0]
      have hrhs_nn :
          0 ≤ (∑ l : Fin NU,
              ((mkWeightedCutoffTransportProfile3D (U l) a ht2_b τ).u t y φ) ^ 2) +
            ∑ i : Fin NW,
              (((mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2 +
               (collarSphereWaveDt (mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ)
                 σ_side Ω_rot k t y φ +
                 τ * carlemanWeightQ t *
                   (mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2 +
               Ω_rot ^ 2 * Real.exp (-2 * t) *
                 ((mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).vp t y φ) ^ 2 +
               ((mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).vy_norm t y φ) ^ 2 +
               wp₀ y * ((mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).vp_norm t y φ) ^ 2) :=
        add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => by positivity)
      have hzero : E ^ 2 * (2 * (0 * (U j).ut t y φ) ^ 2) = 0 := by ring
      rw [hzero]
      exact mul_nonneg (by positivity) hrhs_nn
    · have hχ1 := hnest.1 t hξ0
      have hξ_b : 0 ≤ ξ ∧ ξ ≤ 1 := hpξ.2.2.2.2.1 t
      have hξ_sq : ξ ^ 2 ≤ 1 := by nlinarith [hξ_b.1, hξ_b.2]
      have hD_match :
          E ^ 2 * uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ =
            (∑ l : Fin NU,
              ((mkWeightedCutoffTransportProfile3D (U l) a ht2_b τ).u t y φ) ^ 2) +
            ∑ i : Fin NW,
              (((mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2 +
               (collarSphereWaveDt (mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ)
                 σ_side Ω_rot k t y φ +
                 τ * carlemanWeightQ t *
                   (mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2 +
               Ω_rot ^ 2 * Real.exp (-2 * t) *
                 ((mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).vp t y φ) ^ 2 +
               ((mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).vy_norm t y φ) ^ 2 +
               wp₀ y * ((mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).vp_norm t y φ) ^ 2) := by
        unfold uncutoffSphereSystemJetDensity3D
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun l _ => ?_
          rw [mkWeightedCutoffTransportProfile3D_u, hχ1.1]; ring
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [(mkWeightedCutoffSphereWaveProfile3D_conj_eq (W i) a ht2_b σ_side Ω_rot k τ t y φ).1,
              mkWeightedCutoffSphereWaveProfile3D_v, mkWeightedCutoffSphereWaveProfile3D_vp,
              mkWeightedCutoffSphereWaveProfile3D_vy_norm, mkWeightedCutoffSphereWaveProfile3D_vp_norm,
              hχ1.1, hχ1.2.1]
          ring
      calc E ^ 2 * (2 * (ξ * (U j).ut t y φ) ^ 2)
          = 2 * E ^ 2 * ξ ^ 2 * ((U j).ut t y φ) ^ 2 := by ring
        _ ≤ 2 * E ^ 2 * 1 * ((U j).ut t y φ) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hξ_sq (by positivity)) (sq_nonneg _)
        _ ≤ 2 * E ^ 2 * (C_UW * uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (h_Uphys_le j t ht.2 y hy φ hφ) (by positivity)
        _ = (2 * C_UW) * (E ^ 2 * uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ) := by
            ring
        _ = _ := by rw [hD_match]
  have hLHS_eq :
      ((mkWeightedCutoffTransportProfile3D (U j) a ht2_b τ).ut t y φ +
        τ * carlemanWeightQ t *
          (mkWeightedCutoffTransportProfile3D (U j) a ht2_b τ).u t y φ) ^ 2 =
      E ^ 2 * (ξ * (U j).ut t y φ +
        ((1 - ξ) * χ * (U j).ut t y φ +
         twoSidedRadialCutoffC2Deriv a t₂ b t * (U j).u t y φ)) ^ 2 := by
    rw [hrewU]; ring
  have hEcut_eq :
      E ^ 2 * (K_cut * cutoffEnvelopeB a t₂' t₂ b t *
          uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ) =
        (K_cut * Real.exp (-2 * τ * carlemanWeightPsi t) * cutoffEnvelopeB a t₂' t₂ b t) *
          uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ := by
    rw [hE_sq]; ring
  dsimp [χ, ξ] at hm
  rw [mul_add] at hm
  unfold cutoffEnvelopeB at hEcut_eq ⊢
  linarith

private lemma coupled_sphere_wave_transport_cutoff_step_3d {a t₀ t_star t₂' t₂ b : ℝ} {NW NU : ℕ}
    {wp₀ : ℝ → ℝ}
    (W : Fin NW → UncutoffSphereZeroMeanWaveProfile3D wp₀)
    (U : Fin NU → UncutoffTransportProfile3D)
    {L_phys R_phys : Fin NW → ℝ → ℝ → ℝ → ℝ}
    {σ_side Ω_rot k K₀ C_pert C_WU C_UW τ : ℝ}
    (ha_t0 : a + 2 ≤ t₀) (ht0_ts : t₀ < t_star) (hts_t2' : t_star < t₂')
    (ht2'_t2 : t₂' < t₂) (ht2_b : t₂ < b) (hb0 : b ≤ 0)
    (hσ : σ_side ^ 2 = 1) (hΩ : Ω_rot ≠ 0)
    (hK₀ : 0 < K₀) (hk : |k| ≤ K₀)
    (hCp : 0 ≤ C_pert) (hCWU : 0 ≤ C_WU) (hCUW : 0 ≤ C_UW)
    (hwp₀_cont : Continuous wp₀) (hwp₀_nn : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ wp₀ y)
    (hLphys_cont : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => L_phys i p.1 p.2.1 p.2.2)
    (hRphys_cont : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => R_phys i p.1 p.2.1 p.2.2)
    (hb_small : Real.exp b ≤ |Ω_rot| / (4 * K₀))
    (hτ_ge1 : 1 ≤ τ)
    (hτ_lin : 16 * C_pert + 4 * (8 * C_pert + 2) + 8 ≤ τ)
    (hτ_rot : (2 * (8 * C_pert + 2) + (8 * C_pert + 2) ^ 2 + 2) * τ ^ 2 ≤
      singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ))
    (hτ_coup : 8 * (8 * ((NU : ℝ) + 1) * (2 * C_UW + 1)) * (4 * (NW : ℝ) * (2 * C_WU) + 1) ≤ τ)
    (h_op_le : ∀ i, ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |physicalSphereSingularWaveOp3D (W i) σ_side Ω_rot k t y φ| ≤
        |L_phys i t y φ| + |R_phys i t y φ|)
    (h_Rphys_le : ∀ i, ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (R_phys i t y φ) ^ 2 ≤ C_pert *
        (((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) ^ 2 +
         Ω_rot ^ 2 * Real.exp (-2 * t) * ((W i).wp t y φ) ^ 2 +
         ((W i).wy_norm t y φ) ^ 2 +
         wp₀ y * ((W i).wp_norm t y φ) ^ 2 +
         ((W i).w t y φ) ^ 2))
    (h_Lphys_le : ∀ i, ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (L_phys i t y φ) ^ 2 ≤ C_WU * (∑ j : Fin NU, ((U j).u t y φ) ^ 2))
    (h_Uphys_le : ∀ j, ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ((U j).ut t y φ) ^ 2 ≤ C_UW *
        uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ) :
    let M_scale : ℝ := 8 * ((NU : ℝ) + 1) * (2 * C_UW + 1)
    let c₀ : ℝ := min (singularWaveCarlemanRotConst Ω_rot / 2) (1 / (8 * M_scale))
    let K_cut : ℝ := 12 * (C_pert + C_UW + 4)
    let M_B : ℝ := 1 + (2 + 2 / (b - t₂)) ^ 2 + (16 + 8 / (b - t₂) + 16 / (b - t₂) ^ 2) ^ 2
    let C_tot : ℝ := (4 * (NW : ℝ) + (NU : ℝ) / M_scale) * K_cut / c₀
    let D_int : ℝ → ℝ := fun t =>
      ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ
    let E : ℝ → ℝ := fun t =>
      (∑ i : Fin NW, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ((W i).w t y φ) ^ 2) +
      (∑ j : Fin NU, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ((U j).u t y φ) ^ 2)
    (∫ t in t₀..t_star, Real.exp (-2 * τ * carlemanWeightPsi t) * E t) ≤
      (1 + τ ^ 2) * (C_tot * M_B * ∫ t in t₂'..b, D_int t) *
        Real.exp (-2 * τ * carlemanWeightPsi t₂') +
      Real.exp (-2 * τ * carlemanWeightPsi a) *
        (C_tot * M_B * ∫ t in a..(a + 2), D_int t) := by
  intro M_scale c₀ K_cut M_B C_tot D_int E
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have ha_b : a ≤ b := by linarith
  have ht2'_b : t₂' < b := lt_trans ht2'_t2 ht2_b
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ_ge1
  have hM_pos : 0 < M_scale := by dsimp [M_scale]; positivity
  have hc_rot_pos : 0 < singularWaveCarlemanRotConst Ω_rot := singularWaveCarlemanRotConst_pos hΩ
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hK_cut_pos : 0 < K_cut := by dsimp [K_cut]; positivity
  have hMB_pos : 0 < M_B := by dsimp [M_B]; positivity
  have hCtot_nn : 0 ≤ C_tot := by dsimp [C_tot]; positivity
  let EW : Fin NW → ℝ → ℝ := fun i t =>
    ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ((W i).w t y φ) ^ 2
  let EU : Fin NU → ℝ → ℝ := fun j t =>
    ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ((U j).u t y φ) ^ 2
  have hEW_cont : ∀ i : Fin NW, Continuous (EW i) :=
    fun i => continuous_double_integral_t ((W i).cont_w.pow 2)
  have hEU_cont : ∀ j : Fin NU, Continuous (EU j) :=
    fun j => continuous_double_integral_t ((U j).cont_u.pow 2)
  have hE_cont : Continuous E :=
    (continuous_finsetSum univ fun i _ => hEW_cont i).add
      (continuous_finsetSum univ fun j _ => hEU_cont j)
  have hD_cont := continuous_uncutoffSphereSystemJetDensity3D W U hwp₀_cont σ_side Ω_rot k
  have hDint_cont : Continuous D_int := continuous_double_integral_t hD_cont
  have hEW_nn : ∀ i : Fin NW, ∀ t : ℝ, 0 ≤ EW i t := fun i t =>
    intervalIntegral.integral_nonneg (by norm_num) fun y _ =>
      intervalIntegral.integral_nonneg h2pi_pos.le fun φ _ => sq_nonneg _
  have hEU_nn : ∀ j : Fin NU, ∀ t : ℝ, 0 ≤ EU j t := fun j t =>
    intervalIntegral.integral_nonneg (by norm_num) fun y _ =>
      intervalIntegral.integral_nonneg h2pi_pos.le fun φ _ => sq_nonneg _
  have hE_nn : ∀ t : ℝ, 0 ≤ E t := fun t =>
    add_nonneg (Finset.sum_nonneg fun i _ => hEW_nn i t)
      (Finset.sum_nonneg fun j _ => hEU_nn j t)
  have hDint_nn : ∀ t : ℝ, 0 ≤ D_int t := fun t =>
    intervalIntegral.integral_nonneg (by norm_num) fun y hy =>
      intervalIntegral.integral_nonneg h2pi_pos.le fun φ _ =>
        uncutoffSphereSystemJetDensity3D_nonneg W U hwp₀_nn σ_side Ω_rot k t hy φ
  have hnest := twoSidedRadialCutoffC2_nested_support a ht2'_t2 ht2_b
  have hpχ := twoSidedRadialCutoffC2_properties (a := a) ht2_b
  have hPsi_c : Continuous carlemanWeightPsi :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_carlemanWeightPsi t).continuousAt
  let E_exp2 : ℝ → ℝ := fun t => Real.exp (-2 * τ * carlemanWeightPsi t)
  have hEexp2_c : Continuous E_exp2 := Real.continuous_exp.comp (continuous_const.mul hPsi_c)
  have hBcut_c := continuous_cutoffEnvelopeB a t₂' t₂ b
  let E_cut_fn : ℝ → ℝ → ℝ → ℝ := fun t y φ =>
    (K_cut * E_exp2 t * cutoffEnvelopeB a t₂' t₂ b t) *
      uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ
  have hEcut_cont : Continuous fun p : ℝ × ℝ × ℝ => E_cut_fn p.1 p.2.1 p.2.2 :=
    (((continuous_const.mul (hEexp2_c.comp continuous_fst)).mul
      (hBcut_c.comp continuous_fst)).mul hD_cont)
  have hLW_cont : ∀ i, Continuous fun p : ℝ × ℝ × ℝ =>
      cutoffSphereWaveL3D (W i) (L_phys i) (R_phys i) a t₂' t₂ b σ_side Ω_rot k τ p.1 p.2.1 p.2.2 :=
    fun i => continuous_cutoffSphereWaveL3D (W i) (hLphys_cont i) (hRphys_cont i)
      a t₂' t₂ b σ_side Ω_rot k τ
  have hWaveBds := cutoff_sphere_wave_pointwise_bounds_3d W U ht2'_t2 ht2_b hCp hCWU hCUW
    hwp₀_nn h_op_le h_Rphys_le h_Lphys_le (a := a) (τ := τ)
  have hTransBds := cutoff_sphere_transport_pointwise_bound_3d W U ht2'_t2 ht2_b hCp hCUW
    hwp₀_nn h_Uphys_le (a := a) (τ := τ)
  have hCarl := coupled_sphere_wave_transport_carleman_estimate_3d
    (PW := fun i => mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ)
    (U := fun j => mkWeightedCutoffTransportProfile3D (U j) a ht2_b τ)
    (wp₀ := wp₀)
    (L_W := fun i => cutoffSphereWaveL3D (W i) (L_phys i) (R_phys i) a t₂' t₂ b σ_side Ω_rot k τ)
    (R_1 := fun i => cutoffWaveR13D (R_phys i) a t₂' t₂ τ)
    (E_cut_W := fun _ => E_cut_fn)
    (E_cut_U := fun _ => E_cut_fn)
    (σ_side := σ_side) (Ω_rot := Ω_rot) (k := k) (K₀ := K₀)
    (C_pert := C_pert) (C_WU := 2 * C_WU) (C_UW := 2 * C_UW) (τ := τ)
    ha_b hb0 hσ hΩ hK₀ hk hCp (by positivity) (by positivity)
    hwp₀_cont hwp₀_nn hLW_cont (fun _ => hEcut_cont) (fun _ => hEcut_cont)
    hb_small hτ_lin hτ_rot hτ_coup hWaveBds.1 hWaveBds.2.1 hWaveBds.2.2 hTransBds
  have hwχ_c : Continuous fun t : ℝ => E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2 :=
    hEexp2_c.mul ((continuous_twoSidedRadialCutoffC2 a t₂ b).pow 2)
  have hPW_1d : ∀ i : Fin NW,
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2) =
      ∫ t in a..b, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EW i t := by
    intro i
    have hpt : ∀ t y φ : ℝ,
        ((mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2 =
        (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * ((W i).w t y φ) ^ 2 := by
      intro t y φ
      rw [mkWeightedCutoffSphereWaveProfile3D_v]
      dsimp [E_exp2]
      have hexp : (Real.exp (-τ * carlemanWeightPsi t)) ^ 2 =
          Real.exp (-2 * τ * carlemanWeightPsi t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [mul_pow, mul_pow, hexp]
    simp_rw [hpt]
    exact triple_int_factor_t (fun t => E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2)
      (fun t y φ => ((W i).w t y φ) ^ 2)
  have hPU_1d : ∀ j : Fin NU,
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((mkWeightedCutoffTransportProfile3D (U j) a ht2_b τ).u t y φ) ^ 2) =
      ∫ t in a..b, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EU j t := by
    intro j
    have hpt : ∀ t y φ : ℝ,
        ((mkWeightedCutoffTransportProfile3D (U j) a ht2_b τ).u t y φ) ^ 2 =
        (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * ((U j).u t y φ) ^ 2 := by
      intro t y φ
      rw [mkWeightedCutoffTransportProfile3D_u]
      dsimp [E_exp2]
      have hexp : (Real.exp (-τ * carlemanWeightPsi t)) ^ 2 =
          Real.exp (-2 * τ * carlemanWeightPsi t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [mul_pow, mul_pow, hexp]
    simp_rw [hpt]
    exact triple_int_factor_t (fun t => E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2)
      (fun t y φ => ((U j).u t y φ) ^ 2)
  let IW_sum : ℝ := ∑ i : Fin NW,
    ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ((mkWeightedCutoffSphereWaveProfile3D (W i) a ht2_b τ).v t y φ) ^ 2
  let IU_sum : ℝ := ∑ j : Fin NU,
    ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ((mkWeightedCutoffTransportProfile3D (U j) a ht2_b τ).u t y φ) ^ 2
  have hIW_nn : 0 ≤ IW_sum := by
    dsimp [IW_sum]; simp_rw [hPW_1d]
    exact Finset.sum_nonneg fun i _ =>
      intervalIntegral.integral_nonneg ha_b fun t _ =>
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (hEW_nn i t)
  have hIU_nn : 0 ≤ IU_sum := by
    dsimp [IU_sum]; simp_rw [hPU_1d]
    exact Finset.sum_nonneg fun j _ =>
      intervalIntegral.integral_nonneg ha_b fun t _ =>
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (hEU_nn j t)
  have hsum_1d : IW_sum + IU_sum =
      ∫ t in a..b, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * E t := by
    dsimp [IW_sum, IU_sum]
    simp_rw [hPW_1d, hPU_1d]
    have hSW :
        (∑ x : Fin NW, ∫ t in a..b, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EW x t) =
          ∫ t in a..b, ∑ x : Fin NW, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EW x t :=
      (intervalIntegral.integral_finsetSum
        (f := fun i t => (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EW i t)
        fun i _ => (hwχ_c.mul (hEW_cont i)).intervalIntegrable a b).symm
    have hSU :
        (∑ x : Fin NU, ∫ t in a..b, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EU x t) =
          ∫ t in a..b, ∑ x : Fin NU, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EU x t :=
      (intervalIntegral.integral_finsetSum
        (f := fun j t => (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EU j t)
        fun j _ => (hwχ_c.mul (hEU_cont j)).intervalIntegrable a b).symm
    have hSadd :
        (∫ t in a..b, ∑ x : Fin NW, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EW x t) +
        (∫ t in a..b, ∑ x : Fin NU, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EU x t) =
        ∫ t in a..b,
          ((∑ x : Fin NW, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EW x t) +
           (∑ x : Fin NU, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EU x t)) :=
      (intervalIntegral.integral_add
        (f := fun t => ∑ x : Fin NW, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EW x t)
        (g := fun t => ∑ x : Fin NU, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EU x t)
        ((continuous_finsetSum univ fun i _ => hwχ_c.mul (hEW_cont i)).intervalIntegrable a b)
        ((continuous_finsetSum univ fun j _ => hwχ_c.mul (hEU_cont j)).intervalIntegrable a b)).symm
    rw [hSW, hSU, hSadd]
    refine intervalIntegral.integral_congr fun t _ => ?_
    change (∑ x : Fin NW, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EW x t) +
        (∑ x : Fin NU, (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * EU x t) =
      (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * (∑ i, EW i t + ∑ j, EU j t)
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  have hsub_t0_ts :
      (∫ t in t₀..t_star, E_exp2 t * E t) ≤ IW_sum + IU_sum := by
    rw [hsum_1d]
    let f_lhs : ℝ → ℝ := fun t => (E_exp2 t * (twoSidedRadialCutoffC2 a t₂ b t) ^ 2) * E t
    have hf_int : ∀ u v : ℝ, IntervalIntegrable f_lhs volume u v :=
      fun u v => (hwχ_c.mul hE_cont).intervalIntegrable u v
    have hsplit :
        (∫ t in a..b, f_lhs t) =
          (∫ t in a..t₀, f_lhs t) + (∫ t in t₀..t_star, f_lhs t) +
          (∫ t in t_star..b, f_lhs t) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hf_int a t_star) (hf_int t_star b),
          ← intervalIntegral.integral_add_adjacent_intervals (hf_int a t₀) (hf_int t₀ t_star)]
    have h1_nn : 0 ≤ ∫ t in a..t₀, f_lhs t :=
      intervalIntegral.integral_nonneg (by linarith only [ha_t0]) fun t _ =>
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (hE_nn t)
    have h3_nn : 0 ≤ ∫ t in t_star..b, f_lhs t :=
      intervalIntegral.integral_nonneg (by linarith only [hts_t2', ht2'_t2, ht2_b]) fun t _ =>
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (hE_nn t)
    have h2_eq : (∫ t in t₀..t_star, f_lhs t) = ∫ t in t₀..t_star, E_exp2 t * E t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le ht0_ts.le] at ht
      have ht_χ : t ∈ Icc (a + 1) t₂ :=
        ⟨by linarith only [ha_t0, ht.1], le_trans ht.2 (le_trans hts_t2'.le ht2'_t2.le)⟩
      dsimp [f_lhs]
      rw [(hpχ.2.2.2.2.2.1 t ht_χ).1]
      ring
    linarith only [hsplit, h1_nn, h3_nn, h2_eq]
  have hLHS_lb :
      c₀ * (∫ t in t₀..t_star, E_exp2 t * E t) ≤
        (singularWaveCarlemanRotConst Ω_rot / 2) * τ ^ (13 / 5 : ℝ) * IW_sum +
        (τ / (8 * M_scale)) * IU_sum := by
    have hrpow_ge1 : 1 ≤ τ ^ (13 / 5 : ℝ) := Real.one_le_rpow hτ_ge1 (by norm_num)
    have hc1 : c₀ ≤ (singularWaveCarlemanRotConst Ω_rot / 2) * τ ^ (13 / 5 : ℝ) :=
      le_trans (min_le_left _ _)
        (by simpa using mul_le_mul_of_nonneg_left hrpow_ge1 (by positivity :
              0 ≤ singularWaveCarlemanRotConst Ω_rot / 2))
    have hc2 : c₀ ≤ τ / (8 * M_scale) :=
      le_trans (min_le_right _ _) (div_le_div_of_nonneg_right hτ_ge1 (by positivity))
    have hm1 := mul_le_mul_of_nonneg_right hc1 hIW_nn
    have hm2 := mul_le_mul_of_nonneg_right hc2 hIU_nn
    have hm3 := mul_le_mul_of_nonneg_left hsub_t0_ts hc₀_pos.le
    have hadd_c0 : c₀ * (IW_sum + IU_sum) = c₀ * IW_sum + c₀ * IU_sum := mul_add _ _ _
    linarith only [hm1, hm2, hm3, hadd_c0]
  have hEcut_1d :
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), E_cut_fn t y φ) =
        K_cut * ∫ t in a..b, E_exp2 t * cutoffEnvelopeB a t₂' t₂ b t * D_int t := by
    dsimp [E_cut_fn]
    rw [triple_int_factor_t (fun t => K_cut * E_exp2 t * cutoffEnvelopeB a t₂' t₂ b t)
          (uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k)]
    change ∫ t in a..b, (K_cut * E_exp2 t * cutoffEnvelopeB a t₂' t₂ b t) * D_int t = _
    simp_rw [show ∀ t : ℝ, (K_cut * E_exp2 t * cutoffEnvelopeB a t₂' t₂ b t) * D_int t =
      K_cut * (E_exp2 t * cutoffEnvelopeB a t₂' t₂ b t * D_int t) from fun _ => by ring]
    exact intervalIntegral.integral_const_mul K_cut _
  let g_cut : ℝ → ℝ := fun t => E_exp2 t * cutoffEnvelopeB a t₂' t₂ b t * D_int t
  have hgcut_int : ∀ u v : ℝ, IntervalIntegrable g_cut volume u v :=
    fun u v => ((hEexp2_c.mul hBcut_c).mul hDint_cont).intervalIntegrable u v
  have hB_bds : ∀ t : ℝ, 0 ≤ cutoffEnvelopeB a t₂' t₂ b t ∧ cutoffEnvelopeB a t₂' t₂ b t ≤ M_B :=
    fun t => by unfold cutoffEnvelopeB; exact hnest.2.2.2 t
  have hgcut_nn : 0 ≤ ∫ t in a..b, g_cut t :=
    intervalIntegral.integral_nonneg ha_b fun t _ =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (hB_bds t).1) (hDint_nn t)
  have hsumW_cut :
      (∑ _i : Fin NW,
        ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), E_cut_fn t y φ) =
      (NW : ℝ) * (K_cut * ∫ t in a..b, g_cut t) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hEcut_1d]
  have hsumU_cut :
      (∑ _j : Fin NU,
        ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), E_cut_fn t y φ) =
      (NU : ℝ) * (K_cut * ∫ t in a..b, g_cut t) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hEcut_1d]
  have hCarl' :
      (singularWaveCarlemanRotConst Ω_rot / 2) * τ ^ (13 / 5 : ℝ) * IW_sum +
        (τ / (8 * M_scale)) * IU_sum ≤
      4 * ((NW : ℝ) * (K_cut * ∫ t in a..b, g_cut t)) +
      (1 / (M_scale * τ)) * ((NU : ℝ) * (K_cut * ∫ t in a..b, g_cut t)) := by
    have hc :
        (singularWaveCarlemanRotConst Ω_rot / 2) * τ ^ (13 / 5 : ℝ) * IW_sum +
          (τ / (8 * M_scale)) * IU_sum ≤
        4 * (∑ _i : Fin NW,
          ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), E_cut_fn t y φ) +
        (1 / (M_scale * τ)) * (∑ _j : Fin NU,
          ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), E_cut_fn t y φ) := hCarl
    rwa [hsumW_cut, hsumU_cut] at hc
  clear hWaveBds hTransBds hCarl hsumW_cut hsumU_cut
  have hRHS_ub1 :
      4 * ((NW : ℝ) * (K_cut * ∫ t in a..b, g_cut t)) +
        (1 / (M_scale * τ)) * ((NU : ℝ) * (K_cut * ∫ t in a..b, g_cut t)) ≤
      (4 * (NW : ℝ) + (NU : ℝ) / M_scale) * K_cut * (∫ t in a..b, g_cut t) := by
    have h1_tau : 1 / (M_scale * τ) ≤ 1 / M_scale := by
      rw [one_div_le_one_div (mul_pos hM_pos hτ_pos) hM_pos]
      exact le_mul_of_one_le_right hM_pos.le hτ_ge1
    have hnu_nn : 0 ≤ (NU : ℝ) * (K_cut * ∫ t in a..b, g_cut t) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hK_cut_pos.le hgcut_nn)
    have hm := mul_le_mul_of_nonneg_right h1_tau hnu_nn
    have hr_alg : 4 * ((NW : ℝ) * (K_cut * ∫ t in a..b, g_cut t)) +
        (1 / M_scale) * ((NU : ℝ) * (K_cut * ∫ t in a..b, g_cut t)) =
        (4 * (NW : ℝ) + (NU : ℝ) / M_scale) * K_cut * (∫ t in a..b, g_cut t) := by ring
    linarith only [hm, hr_alg]
  have hsplit_g :
      (∫ t in a..b, g_cut t) =
        (∫ t in a..(a + 2), g_cut t) + (∫ t in (a + 2)..t₂', g_cut t) +
        (∫ t in t₂'..b, g_cut t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hgcut_int a t₂') (hgcut_int t₂' b),
        ← intervalIntegral.integral_add_adjacent_intervals (hgcut_int a (a + 2))
            (hgcut_int (a + 2) t₂')]
  have hmid_zero : (∫ t in (a + 2)..t₂', g_cut t) = 0 := by
    have h0 : ∀ t ∈ uIcc (a + 2) t₂', g_cut t = 0 := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith only [ha_t0, ht0_ts, hts_t2'])] at ht
      dsimp [g_cut]
      have hB0 : cutoffEnvelopeB a t₂' t₂ b t = 0 := by
        unfold cutoffEnvelopeB; exact hnest.2.2.1 t ht
      rw [hB0]; ring
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have hin_ub :
      (∫ t in a..(a + 2), g_cut t) ≤
        E_exp2 a * (M_B * ∫ t in a..(a + 2), D_int t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply integral_mono_on (by linarith only) (hgcut_int a (a + 2))
      (((continuous_const.mul (continuous_const.mul hDint_cont))).intervalIntegrable _ _)
    intro t ht
    have ht0 : t ≤ 0 := by linarith only [ht.2, ha_t0, ht0_ts, hts_t2', ht2'_t2, ht2_b, hb0]
    have hpsi_ge : carlemanWeightPsi a ≤ carlemanWeightPsi t := by
      have hg := carlemanWeightPsi_sub_ge_half ht.1 ht0
      linarith only [hg, ht.1]
    have hexp_le : E_exp2 t ≤ E_exp2 a :=
      Real.exp_le_exp.mpr (by
        have hm := mul_le_mul_of_nonneg_left hpsi_ge (by positivity : 0 ≤ 2 * τ)
        linarith only [hm])
    dsimp [g_cut]
    calc E_exp2 t * cutoffEnvelopeB a t₂' t₂ b t * D_int t
        ≤ E_exp2 a * M_B * D_int t :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hexp_le (hB_bds t).2 (hB_bds t).1 (Real.exp_pos _).le)
            (hDint_nn t)
      _ = E_exp2 a * (M_B * D_int t) := by ring
  have hout_ub :
      (∫ t in t₂'..b, g_cut t) ≤
        E_exp2 t₂' * (M_B * ∫ t in t₂'..b, D_int t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply integral_mono_on ht2'_b.le (hgcut_int t₂' b)
      (((continuous_const.mul (continuous_const.mul hDint_cont))).intervalIntegrable _ _)
    intro t ht
    have ht0 : t ≤ 0 := le_trans ht.2 hb0
    have hpsi_ge : carlemanWeightPsi t₂' ≤ carlemanWeightPsi t := by
      have hg := carlemanWeightPsi_sub_ge_half ht.1 ht0
      linarith only [hg, ht.1]
    have hexp_le : E_exp2 t ≤ E_exp2 t₂' :=
      Real.exp_le_exp.mpr (by
        have hm := mul_le_mul_of_nonneg_left hpsi_ge (by positivity : 0 ≤ 2 * τ)
        linarith only [hm])
    dsimp [g_cut]
    calc E_exp2 t * cutoffEnvelopeB a t₂' t₂ b t * D_int t
        ≤ E_exp2 t₂' * M_B * D_int t :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hexp_le (hB_bds t).2 (hB_bds t).1 (Real.exp_pos _).le)
            (hDint_nn t)
      _ = E_exp2 t₂' * (M_B * D_int t) := by ring
  have hg_tot_ub :
      (∫ t in a..b, g_cut t) ≤
        E_exp2 t₂' * (M_B * ∫ t in t₂'..b, D_int t) +
        E_exp2 a * (M_B * ∫ t in a..(a + 2), D_int t) := by
    linarith only [hsplit_g, hmid_zero, hin_ub, hout_ub]
  have hchain :
      c₀ * (∫ t in t₀..t_star, E_exp2 t * E t) ≤
        c₀ * ((C_tot * M_B * ∫ t in t₂'..b, D_int t) * E_exp2 t₂' +
              E_exp2 a * (C_tot * M_B * ∫ t in a..(a + 2), D_int t)) := by
    have hcoef_nn : 0 ≤ c₀ * C_tot := mul_nonneg hc₀_pos.le hCtot_nn
    have hcoef_eq : (4 * (NW : ℝ) + (NU : ℝ) / M_scale) * K_cut = c₀ * C_tot := by
      dsimp [C_tot]; rw [mul_div_cancel₀ _ hc₀_pos.ne']
    rw [hcoef_eq] at hRHS_ub1
    have hm := mul_le_mul_of_nonneg_left hg_tot_ub hcoef_nn
    have hrew :
        (c₀ * C_tot) *
          (E_exp2 t₂' * (M_B * ∫ t in t₂'..b, D_int t) +
           E_exp2 a * (M_B * ∫ t in a..(a + 2), D_int t)) =
        c₀ * ((C_tot * M_B * ∫ t in t₂'..b, D_int t) * E_exp2 t₂' +
              E_exp2 a * (C_tot * M_B * ∫ t in a..(a + 2), D_int t)) := by ring
    linarith only [hLHS_lb, hCarl', hRHS_ub1, hm, hrew]
  have hdiv := le_of_mul_le_mul_left hchain hc₀_pos
  have hMout_nn : 0 ≤ C_tot * M_B * ∫ t in t₂'..b, D_int t :=
    mul_nonneg (mul_nonneg hCtot_nn hMB_pos.le)
      (intervalIntegral.integral_nonneg ht2'_b.le fun t _ => hDint_nn t)
  have h1_le_1tau2 :
      (C_tot * M_B * ∫ t in t₂'..b, D_int t) * E_exp2 t₂' ≤
        (1 + τ ^ 2) * (C_tot * M_B * ∫ t in t₂'..b, D_int t) * E_exp2 t₂' := by
    have hnn : 0 ≤ τ ^ 2 * (C_tot * M_B * ∫ t in t₂'..b, D_int t) * E_exp2 t₂' :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hMout_nn) (Real.exp_pos _).le
    have hmul : (1 + τ ^ 2) * (C_tot * M_B * ∫ t in t₂'..b, D_int t) * E_exp2 t₂' =
        (C_tot * M_B * ∫ t in t₂'..b, D_int t) * E_exp2 t₂' +
        τ ^ 2 * (C_tot * M_B * ∫ t in t₂'..b, D_int t) * E_exp2 t₂' := by ring
    linarith only [hnn, hmul]
  dsimp [E_exp2] at hdiv h1_le_1tau2
  exact le_trans hdiv (add_le_add h1_le_1tau2 le_rfl)

/-- **Pole-Free `S²` 3D Coupled Singular Wave–Transport Unique Continuation Theorem (`0 sorry`)**:
Given an un-cutoff system of pole-free `S²` zero-`S¹`-mean `C²` wave profiles
`W : Fin NW → UncutoffSphereZeroMeanWaveProfile3D wp₀` and `C¹` radial transport profiles
`U : Fin NU → UncutoffTransportProfile3D` satisfying the physical coupled singular wave–transport
differential inequalities and all-order horizon flatness (`O((e^t)^{2N})` as `t → -∞`) on the open
meridian belt `y ∈ Ioo (-1, 1)`, every wave component `(W i).w` and every transport component
`(U j).u` vanishes identically across the **entire closed `2`-sphere**
`(-∞, b] × [-1, 1] × [0, 2π]` (including both poles `y = ±1`). -/
theorem coupled_sphere_wave_transport_unique_continuation_3d {b : ℝ} {NW NU : ℕ}
    {wp₀ : ℝ → ℝ}
    (W : Fin NW → UncutoffSphereZeroMeanWaveProfile3D wp₀)
    (U : Fin NU → UncutoffTransportProfile3D)
    {L_phys R_phys : Fin NW → ℝ → ℝ → ℝ → ℝ}
    {σ_side Ω_rot k K₀ C_pert C_WU C_UW : ℝ}
    (hb0 : b ≤ 0)
    (hσ : σ_side ^ 2 = 1) (hΩ : Ω_rot ≠ 0)
    (hK₀ : 0 < K₀) (hk : |k| ≤ K₀)
    (hCp : 0 ≤ C_pert) (hCWU : 0 ≤ C_WU) (hCUW : 0 ≤ C_UW)
    (hwp₀_cont : Continuous wp₀) (hwp₀_nn : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ wp₀ y)
    (hLphys_cont : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => L_phys i p.1 p.2.1 p.2.2)
    (hRphys_cont : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => R_phys i p.1 p.2.1 p.2.2)
    (hb_small : Real.exp b ≤ |Ω_rot| / (4 * K₀))
    (h_op_le : ∀ i, ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |physicalSphereSingularWaveOp3D (W i) σ_side Ω_rot k t y φ| ≤
        |L_phys i t y φ| + |R_phys i t y φ|)
    (h_Rphys_le : ∀ i, ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (R_phys i t y φ) ^ 2 ≤ C_pert *
        (((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) ^ 2 +
         Ω_rot ^ 2 * Real.exp (-2 * t) * ((W i).wp t y φ) ^ 2 +
         ((W i).wy_norm t y φ) ^ 2 +
         wp₀ y * ((W i).wp_norm t y φ) ^ 2 +
         ((W i).w t y φ) ^ 2))
    (h_Lphys_le : ∀ i, ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (L_phys i t y φ) ^ 2 ≤ C_WU * (∑ j : Fin NU, ((U j).u t y φ) ^ 2))
    (h_Uphys_le : ∀ j, ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ((U j).ut t y φ) ^ 2 ≤ C_UW *
        uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ)
    (h_flat : ∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧
      ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
        uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ ≤
          C_N * (Real.exp t) ^ (2 * N)) :
    (∀ i, ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (W i).w t y φ = 0) ∧
    (∀ j, ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (U j).u t y φ = 0) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let EW : Fin NW → ℝ → ℝ := fun i t =>
    ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ((W i).w t y φ) ^ 2
  let EU : Fin NU → ℝ → ℝ := fun j t =>
    ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), ((U j).u t y φ) ^ 2
  let E : ℝ → ℝ := fun t => (∑ i : Fin NW, EW i t) + (∑ j : Fin NU, EU j t)
  let D : ℝ → ℝ → ℝ → ℝ := uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k
  let D_int : ℝ → ℝ := fun t =>
    ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ
  have hEW_cont : ∀ i : Fin NW, Continuous (EW i) :=
    fun i => continuous_double_integral_t ((W i).cont_w.pow 2)
  have hEU_cont : ∀ j : Fin NU, Continuous (EU j) :=
    fun j => continuous_double_integral_t ((U j).cont_u.pow 2)
  have hE_cont : Continuous E :=
    (continuous_finsetSum univ fun i _ => hEW_cont i).add
      (continuous_finsetSum univ fun j _ => hEU_cont j)
  have hD_cont := continuous_uncutoffSphereSystemJetDensity3D W U hwp₀_cont σ_side Ω_rot k
  have hDint_cont : Continuous D_int := continuous_double_integral_t hD_cont
  have hEW_nn : ∀ i : Fin NW, ∀ t : ℝ, 0 ≤ EW i t := fun i t =>
    intervalIntegral.integral_nonneg (by norm_num) fun y _ =>
      intervalIntegral.integral_nonneg h2pi_pos.le fun φ _ => sq_nonneg _
  have hEU_nn : ∀ j : Fin NU, ∀ t : ℝ, 0 ≤ EU j t := fun j t =>
    intervalIntegral.integral_nonneg (by norm_num) fun y _ =>
      intervalIntegral.integral_nonneg h2pi_pos.le fun φ _ => sq_nonneg _
  have hE_nn : ∀ t : ℝ, 0 ≤ E t := fun t =>
    add_nonneg (Finset.sum_nonneg fun i _ => hEW_nn i t)
      (Finset.sum_nonneg fun j _ => hEU_nn j t)
  have hDint_nn : ∀ t : ℝ, 0 ≤ D_int t := fun t =>
    intervalIntegral.integral_nonneg (by norm_num) fun y hy =>
      intervalIntegral.integral_nonneg h2pi_pos.le fun φ _ =>
        uncutoffSphereSystemJetDensity3D_nonneg W U hwp₀_nn σ_side Ω_rot k t hy φ
  have hE_zero_lt : ∀ t_eval < b, E t_eval = 0 := by
    intro t_eval ht_lt_b
    let t_star : ℝ := (3 * t_eval + b) / 4
    let t₂' : ℝ := (2 * t_eval + 2 * b) / 4
    let t₂ : ℝ := (t_eval + 3 * b) / 4
    have hte_ts : t_eval ≤ t_star := by dsimp [t_star]; linarith
    have hts_t2' : t_star < t₂' := by dsimp [t_star, t₂']; linarith
    have ht2'_t2 : t₂' < t₂ := by dsimp [t₂', t₂]; linarith
    have ht2_b : t₂ < b := by dsimp [t₂]; linarith
    have ht2'_b : t₂' < b := lt_trans ht2'_t2 ht2_b
    let M_scale : ℝ := 8 * ((NU : ℝ) + 1) * (2 * C_UW + 1)
    have hM_pos : 0 < M_scale := by dsimp [M_scale]; positivity
    let c_rot : ℝ := singularWaveCarlemanRotConst Ω_rot
    have hc_rot_pos : 0 < c_rot := singularWaveCarlemanRotConst_pos hΩ
    let c₀ : ℝ := min (c_rot / 2) (1 / (8 * M_scale))
    have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
    let A_rot : ℝ := 2 * (8 * C_pert + 2) + (8 * C_pert + 2) ^ 2 + 2
    let τ₀ : ℝ :=
      max (max 1 (16 * C_pert + 4 * (8 * C_pert + 2) + 8))
        (max ((A_rot / c_rot) ^ 5 + 1) (8 * M_scale * (4 * (NW : ℝ) * (2 * C_WU) + 1)))
    have hτ₀_pos : 0 < τ₀ :=
      lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) (le_max_left _ _))
    let K_cut : ℝ := 12 * (C_pert + C_UW + 4)
    let M_B : ℝ := 1 + (2 + 2 / (b - t₂)) ^ 2 + (16 + 8 / (b - t₂) + 16 / (b - t₂) ^ 2) ^ 2
    have hMB_pos : 0 < M_B := by dsimp [M_B]; positivity
    let C_tot : ℝ := (4 * (NW : ℝ) + (NU : ℝ) / M_scale) * K_cut / c₀
    have hCtot_nn : 0 ≤ C_tot := by dsimp [C_tot, K_cut]; positivity
    let M_out : ℝ := C_tot * M_B * ∫ t in t₂'..b, D_int t
    have hMout_nn : 0 ≤ M_out :=
      mul_nonneg (mul_nonneg hCtot_nn hMB_pos.le)
        (intervalIntegral.integral_nonneg ht2'_b.le fun t _ => hDint_nn t)
    refine carleman_unique_continuation_from_all_order_flatness
      (E := E) (t_star := t_star) (t₂ := t₂') (b := b) (M_out := M_out) (τ₀ := τ₀)
      hE_cont (fun t _ => hE_nn t) hts_t2' ht2'_b.le hb0 hMout_nn hτ₀_pos ?_ t_eval hte_ts
    intro t₀ ht₀_ts τ hτ_ge
    have hτ_ge1 : 1 ≤ τ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hτ_ge
    have hτ_lin : 16 * C_pert + 4 * (8 * C_pert + 2) + 8 ≤ τ :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hτ_ge
    have hτ_5 : (A_rot / c_rot) ^ 5 ≤ τ := by
      have h1 : (A_rot / c_rot) ^ 5 + 1 ≤ τ :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hτ_ge
      linarith
    have hτ_rot : A_rot * τ ^ 2 ≤ c_rot * τ ^ (13 / 5 : ℝ) :=
      rpow_13_div_5_threshold hc_rot_pos hτ_ge1 hτ_5
    have hτ_coup : 8 * M_scale * (4 * (NW : ℝ) * (2 * C_WU) + 1) ≤ τ :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hτ_ge
    refine ⟨t₀ - 2, fun a => C_tot * M_B * ∫ t in a..(a + 2), D_int t, by linarith, ?_, ?_⟩
    · intro a ha_le
      exact coupled_sphere_wave_transport_cutoff_step_3d W U (by linarith) ht₀_ts hts_t2' ht2'_t2
        ht2_b hb0 hσ hΩ hK₀ hk hCp hCWU hCUW hwp₀_cont hwp₀_nn hLphys_cont hRphys_cont hb_small
        hτ_ge1 hτ_lin hτ_rot hτ_coup h_op_le h_Rphys_le h_Lphys_le h_Uphys_le
    · intro N
      rcases h_flat N with ⟨C_N, hCN_nn, hCN⟩
      refine ⟨C_tot * M_B * (8 * Real.pi * C_N * Real.exp (4 * (N : ℝ))),
              by positivity, fun a ha_le => ⟨?_, ?_⟩⟩
      · exact mul_nonneg (mul_nonneg hCtot_nn hMB_pos.le)
          (intervalIntegral.integral_nonneg (by linarith) fun t _ => hDint_nn t)
      · have ha_add2_b : a + 2 ≤ b := by linarith
        let K_val : ℝ → ℝ := fun a => C_N * Real.exp (4 * (N : ℝ)) * (Real.exp a) ^ (2 * N)
        have hCN_icc : ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
            D t y φ ≤ C_N * (Real.exp t) ^ (2 * N) := by
          intro t ht_b y hy φ hφ
          exact le_on_Icc_of_le_on_Ioo_continuous
            (hD_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
            continuous_const
            (fun y' hy' => hCN t ht_b y' hy' φ hφ) y hy
        have hDint_ub : ∀ t ∈ Icc a (a + 2), D_int t ≤ 4 * Real.pi * K_val a := by
          intro t ht
          have hexp_pow : (Real.exp t) ^ (2 * N) ≤
              Real.exp (4 * (N : ℝ)) * (Real.exp a) ^ (2 * N) := by
            have hle : (Real.exp t) ^ (2 * N) ≤ (Real.exp (a + 2)) ^ (2 * N) :=
              pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht.2) (2 * N)
            have heq : (Real.exp (a + 2)) ^ (2 * N) =
                Real.exp (4 * (N : ℝ)) * (Real.exp a) ^ (2 * N) := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
              congr 1; push_cast; ring
            rwa [heq] at hle
          have hpt : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
              D t y φ ≤ K_val a := by
            intro y hy φ hφ
            calc D t y φ
                ≤ C_N * (Real.exp t) ^ (2 * N) := hCN_icc t (le_trans ht.2 ha_add2_b) y hy φ hφ
              _ ≤ C_N * (Real.exp (4 * (N : ℝ)) * (Real.exp a) ^ (2 * N)) :=
                  mul_le_mul_of_nonneg_left hexp_pow hCN_nn
              _ = K_val a := by dsimp [K_val]; ring
          have hφ_ub : ∀ y ∈ Icc (-1 : ℝ) 1,
              (∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ) ≤ 2 * Real.pi * K_val a := by
            intro y hy
            have hc : 2 * Real.pi * K_val a = ∫ _φ in (0 : ℝ)..(2 * Real.pi), K_val a := by
              rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            rw [hc]
            have hDφ_c : Continuous (fun φ => D t y φ) :=
              hD_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
            exact integral_mono_on h2pi_pos.le (hDφ_c.intervalIntegrable _ _)
              intervalIntegrable_const fun φ hφ => hpt y hy φ hφ
          have hc2 : 4 * Real.pi * K_val a = ∫ _y in (-1 : ℝ)..1, (2 * Real.pi * K_val a) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          rw [hc2]
          have hDy_pair : Continuous (Function.uncurry fun y φ => D t y φ) :=
            hD_cont.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
          have hDy_c : Continuous (fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ) :=
            continuous_parametric_intervalIntegral_of_continuous' hDy_pair 0 (2 * Real.pi)
          exact integral_mono_on (by norm_num) (hDy_c.intervalIntegrable _ _)
            intervalIntegrable_const hφ_ub
        have hint_t :
            (∫ t in a..(a + 2), D_int t) ≤ 2 * (4 * Real.pi * K_val a) := by
          have hc3 : 2 * (4 * Real.pi * K_val a) =
              ∫ _t in a..(a + 2), (4 * Real.pi * K_val a) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          rw [hc3]
          exact integral_mono_on (by linarith) (hDint_cont.intervalIntegrable _ _)
            intervalIntegrable_const hDint_ub
        have hm := mul_le_mul_of_nonneg_left hint_t (mul_nonneg hCtot_nn hMB_pos.le)
        dsimp [K_val] at hm
        linarith
  have hE_zero_le : ∀ t ≤ b, E t = 0 := by
    intro t ht
    rcases lt_or_eq_of_le ht with hlt | heq
    · exact hE_zero_lt t hlt
    · rw [heq]
      by_contra hne
      have hpos : 0 < E b := lt_of_le_of_ne (hE_nn b) (Ne.symm hne)
      rcases Metric.continuous_iff.mp hE_cont b (E b / 2) (by linarith) with ⟨δ, hδ_pos, hball⟩
      have hdist : dist (b - δ / 2) b < δ := by
        rw [Real.dist_eq, show (b - δ / 2) - b = -(δ / 2) by ring, abs_neg,
            abs_of_pos (by linarith)]
        linarith
      have hb_d := hball (b - δ / 2) hdist
      rw [hE_zero_lt (b - δ / 2) (by linarith), Real.dist_eq, zero_sub, abs_neg,
          abs_of_pos hpos] at hb_d
      linarith
  refine ⟨fun i t ht y hy φ hφ => ?_, fun j t ht y hy φ hφ => ?_⟩
  · have hE0 := hE_zero_le t ht
    have hEWi_le : EW i t ≤ E t := by
      have hs := Finset.single_le_sum (fun l _ => hEW_nn l t) (mem_univ i)
      have hU_nn : 0 ≤ ∑ l : Fin NU, EU l t := Finset.sum_nonneg fun l _ => hEU_nn l t
      dsimp [E]; linarith
    have hEWi0 : EW i t = 0 := le_antisymm (hEWi_le.trans_eq hE0) (hEW_nn i t)
    exact eq_zero_on_rect_of_double_integral_sq_eq_zero
      ((W i).cont_w.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
      hEWi0 y hy φ hφ
  · have hE0 := hE_zero_le t ht
    have hEUj_le : EU j t ≤ E t := by
      have hs := Finset.single_le_sum (fun l _ => hEU_nn l t) (mem_univ j)
      have hW_nn : 0 ≤ ∑ l : Fin NW, EW l t := Finset.sum_nonneg fun l _ => hEW_nn l t
      dsimp [E]; linarith
    have hEUj0 : EU j t = 0 := le_antisymm (hEUj_le.trans_eq hE0) (hEU_nn j t)
    exact eq_zero_on_rect_of_double_integral_sq_eq_zero
      ((U j).cont_u.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
      hEUj0 y hy φ hφ

/-- **Single-Inequality Pole-Free `S²` Coupled Unique Continuation Corollary (`0 sorry`)**:
Eliminates the auxiliary `(L_phys, R_phys)` split altogether: if the squared principal wave operator
`(physicalSphereSingularWaveOp3D (W i) σ_side Ω_rot k t y φ)²` is bounded on `t ≤ b, y ∈ Ioo (-1, 1)`
by `C_WU ∑ u_j² + C_pert ((wt_i + β wp_i)² + Ω_rot² e^{-2t} wp_i² + wy_norm_i² + wp₀ vp_norm_i² + w_i²)`,
along with the transport ODE bound and all-order horizon flatness on `y ∈ Ioo (-1, 1)`, then
`W = 0` and `U = 0` across all of `(-∞, b] × [-1, 1] × [0, 2π]` (including both poles `y = ±1`). -/
theorem coupled_sphere_wave_transport_unique_continuation_sq_3d {b : ℝ} {NW NU : ℕ}
    {wp₀ : ℝ → ℝ}
    (W : Fin NW → UncutoffSphereZeroMeanWaveProfile3D wp₀)
    (U : Fin NU → UncutoffTransportProfile3D)
    {σ_side Ω_rot k K₀ C_pert C_WU C_UW : ℝ}
    (hb0 : b ≤ 0)
    (hσ : σ_side ^ 2 = 1) (hΩ : Ω_rot ≠ 0)
    (hK₀ : 0 < K₀) (hk : |k| ≤ K₀)
    (hCp : 0 ≤ C_pert) (hCWU : 0 ≤ C_WU) (hCUW : 0 ≤ C_UW)
    (hwp₀_cont : Continuous wp₀) (hwp₀_nn : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ wp₀ y)
    (hb_small : Real.exp b ≤ |Ω_rot| / (4 * K₀))
    (h_wave_sq_le : ∀ i, ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (physicalSphereSingularWaveOp3D (W i) σ_side Ω_rot k t y φ) ^ 2 ≤
        C_WU * (∑ j : Fin NU, ((U j).u t y φ) ^ 2) +
        C_pert *
          (((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) ^ 2 +
           Ω_rot ^ 2 * Real.exp (-2 * t) * ((W i).wp t y φ) ^ 2 +
           ((W i).wy_norm t y φ) ^ 2 +
           wp₀ y * ((W i).wp_norm t y φ) ^ 2 +
           ((W i).w t y φ) ^ 2))
    (h_Uphys_le : ∀ j, ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ((U j).ut t y φ) ^ 2 ≤ C_UW *
        uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ)
    (h_flat : ∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧
      ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
        uncutoffSphereSystemJetDensity3D W U σ_side Ω_rot k t y φ ≤
          C_N * (Real.exp t) ^ (2 * N)) :
    (∀ i, ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (W i).w t y φ = 0) ∧
    (∀ j, ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (U j).u t y φ = 0) := by
  let L_phys : Fin NW → ℝ → ℝ → ℝ → ℝ := fun _ t y φ =>
    Real.sqrt (C_WU * ∑ j : Fin NU, ((U j).u t y φ) ^ 2)
  let R_phys : Fin NW → ℝ → ℝ → ℝ → ℝ := fun i t y φ =>
    Real.sqrt (C_pert *
      (((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) ^ 2 +
       Ω_rot ^ 2 * Real.exp (-2 * t) * ((W i).wp t y φ) ^ 2 +
       ((W i).wy_norm t y φ) ^ 2 +
       wp₀ y * ((W i).wp_norm t y φ) ^ 2 +
       ((W i).w t y φ) ^ 2))
  have hβ_c : Continuous (twoSidedAxialDrift σ_side Ω_rot k) := by
    unfold twoSidedAxialDrift; fun_prop
  have cy3 : Continuous fun p : ℝ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
  have hexp_c : Continuous fun p : ℝ × ℝ × ℝ => Real.exp (-2 * p.1) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  have hLphys_cont : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => L_phys i p.1 p.2.1 p.2.2 := fun _ =>
    Real.continuous_sqrt.comp (continuous_const.mul
      (continuous_finsetSum univ fun j _ => (U j).cont_u.pow 2))
  have hRphys_cont : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => R_phys i p.1 p.2.1 p.2.2 := fun i =>
    Real.continuous_sqrt.comp (continuous_const.mul
      (((((((W i).cont_wt.add ((hβ_c.comp continuous_fst).mul (W i).cont_wp)).pow 2).add
        ((continuous_const.mul hexp_c).mul ((W i).cont_wp.pow 2))).add
        ((W i).cont_wy_norm.pow 2)).add
        ((hwp₀_cont.comp cy3).mul ((W i).cont_wp_norm.pow 2))).add
        ((W i).cont_w.pow 2)))
  refine coupled_sphere_wave_transport_unique_continuation_3d W U
    (L_phys := L_phys) (R_phys := R_phys)
    hb0 hσ hΩ hK₀ hk hCp hCWU hCUW hwp₀_cont hwp₀_nn hLphys_cont hRphys_cont hb_small
    ?_ ?_ ?_ h_Uphys_le h_flat
  · intro i t ht y hy φ hφ
    have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have hwp_y : 0 ≤ wp₀ y := hwp₀_nn y hy_c
    set A : ℝ := C_WU * ∑ j : Fin NU, ((U j).u t y φ) ^ 2
    set B : ℝ := C_pert *
      (((W i).wt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * (W i).wp t y φ) ^ 2 +
       Ω_rot ^ 2 * Real.exp (-2 * t) * ((W i).wp t y φ) ^ 2 +
       ((W i).wy_norm t y φ) ^ 2 +
       wp₀ y * ((W i).wp_norm t y φ) ^ 2 +
       ((W i).w t y φ) ^ 2)
    have hA_nn : 0 ≤ A := mul_nonneg hCWU (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hB_nn : 0 ≤ B := by dsimp [B]; positivity
    have hsq : (|physicalSphereSingularWaveOp3D (W i) σ_side Ω_rot k t y φ|) ^ 2 ≤
        (|L_phys i t y φ| + |R_phys i t y φ|) ^ 2 := by
      rw [sq_abs]
      have hLA : |L_phys i t y φ| = Real.sqrt A := abs_of_nonneg (Real.sqrt_nonneg _)
      have hRB : |R_phys i t y φ| = Real.sqrt B := abs_of_nonneg (Real.sqrt_nonneg _)
      rw [hLA, hRB]
      have hprod : 0 ≤ 2 * (Real.sqrt A * Real.sqrt B) := by positivity
      calc (physicalSphereSingularWaveOp3D (W i) σ_side Ω_rot k t y φ) ^ 2
          ≤ A + B := h_wave_sq_le i t ht y hy φ hφ
        _ = (Real.sqrt A) ^ 2 + (Real.sqrt B) ^ 2 := by
              rw [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
        _ ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by nlinarith [hprod]
    by_contra hlt
    exact not_lt_of_ge hsq (pow_lt_pow_left₀ (lt_of_not_ge hlt)
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by decide : 2 ≠ 0))
  · intro i t _ y hy _ _
    have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have hwp_y : 0 ≤ wp₀ y := hwp₀_nn y hy_c
    exact le_of_eq (Real.sq_sqrt (by positivity))
  · intro i _ _ _ _ _ _
    exact le_of_eq (Real.sq_sqrt (mul_nonneg hCWU (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

/-! ### 4D Pole-Free Variable-Coefficient Sphere-Phase Coupled Wave–Transport Unique Continuation (`0 sorry`) -/

/-- `C¹` 4D radial transport test profile on `[a, b] × [-1, 1] × [0, 2π] × [0, 2π]` vanishing
at the radial endpoints `t = a` and `t = b`. -/
structure C1TransportProfile4D (a b : ℝ) where
  u : ℝ → ℝ → ℝ → ℝ → ℝ
  ut : ℝ → ℝ → ℝ → ℝ → ℝ
  cont_u : Continuous fun p : ℝ × ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_ut : Continuous fun p : ℝ × ℝ × ℝ × ℝ => ut p.1 p.2.1 p.2.2.1 p.2.2.2
  deriv_u_t : ∀ t y φ ψ : ℝ, HasDerivAt (fun z => u z y φ ψ) (ut t y φ ψ) t
  bdry_a : ∀ y φ ψ : ℝ, u a y φ ψ = 0
  bdry_b : ∀ y φ ψ : ℝ, u b y φ ψ = 0

/-- Un-cutoff `C¹` 4D radial transport profile on `ℝ × [-1, 1] × [0, 2π] × [0, 2π]`. -/
structure UncutoffTransportProfile4D where
  u : ℝ → ℝ → ℝ → ℝ → ℝ
  ut : ℝ → ℝ → ℝ → ℝ → ℝ
  cont_u : Continuous fun p : ℝ × ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_ut : Continuous fun p : ℝ × ℝ × ℝ × ℝ => ut p.1 p.2.1 p.2.2.1 p.2.2.2
  deriv_u_t : ∀ t y φ ψ : ℝ, HasDerivAt (fun z => u z y φ ψ) (ut t y φ ψ) t

/-- Un-cutoff pole-free 4D `(t, y, φ, ψ)` `C²` variable-coefficient co-rotating sphere-phase
wave profile on `(-∞, b] × [-1, 1] × [0, 2π] × [0, 2π]`, zero-mean in the co-rotating phase
`ψ ∈ [0, 2π]` across the entire closed `2`-sphere `y ∈ [-1, 1]` (including both poles `y = ±1`). -/
structure UncutoffVarCoeffSpherePhaseWaveProfile4D (b : ℝ) (C : VarCoeffSphereWaveCoeffs b) where
  w : ℝ → ℝ → ℝ → ℝ → ℝ
  wt : ℝ → ℝ → ℝ → ℝ → ℝ
  wtt : ℝ → ℝ → ℝ → ℝ → ℝ
  ws : ℝ → ℝ → ℝ → ℝ → ℝ
  wts : ℝ → ℝ → ℝ → ℝ → ℝ
  wss : ℝ → ℝ → ℝ → ℝ → ℝ
  wy_norm : ℝ → ℝ → ℝ → ℝ → ℝ
  wty_norm : ℝ → ℝ → ℝ → ℝ → ℝ
  wp_norm : ℝ → ℝ → ℝ → ℝ → ℝ
  ang_div : ℝ → ℝ → ℝ → ℝ → ℝ
  wy : ℝ → ℝ → ℝ → ℝ → ℝ
  wty : ℝ → ℝ → ℝ → ℝ → ℝ
  wyy : ℝ → ℝ → ℝ → ℝ → ℝ
  wyp : ℝ → ℝ → ℝ → ℝ → ℝ
  wys : ℝ → ℝ → ℝ → ℝ → ℝ
  wp : ℝ → ℝ → ℝ → ℝ → ℝ
  wtp : ℝ → ℝ → ℝ → ℝ → ℝ
  wpp : ℝ → ℝ → ℝ → ℝ → ℝ
  wps : ℝ → ℝ → ℝ → ℝ → ℝ
  cont_w : Continuous fun p : ℝ × ℝ × ℝ × ℝ => w p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_wt : Continuous fun p : ℝ × ℝ × ℝ × ℝ => wt p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_wtt : Continuous fun p : ℝ × ℝ × ℝ × ℝ => wtt p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_ws : Continuous fun p : ℝ × ℝ × ℝ × ℝ => ws p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_wts : Continuous fun p : ℝ × ℝ × ℝ × ℝ => wts p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_wss : Continuous fun p : ℝ × ℝ × ℝ × ℝ => wss p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_wy_norm : Continuous fun p : ℝ × ℝ × ℝ × ℝ => wy_norm p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_wty_norm : Continuous fun p : ℝ × ℝ × ℝ × ℝ => wty_norm p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_wp_norm : Continuous fun p : ℝ × ℝ × ℝ × ℝ => wp_norm p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_ang_div : Continuous fun p : ℝ × ℝ × ℝ × ℝ => ang_div p.1 p.2.1 p.2.2.1 p.2.2.2
  contOn_wy : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => wy p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_wty : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => wty p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_wyy : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => wyy p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_wyp : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => wyp p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_wys : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => wys p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_wp : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => wp p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_wtp : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => wtp p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_wpp : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => wpp p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_wps : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => wps p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  deriv_w_t : ∀ t y φ ψ, HasDerivAt (fun z => w z y φ ψ) (wt t y φ ψ) t
  deriv_wt_t : ∀ t y φ ψ, HasDerivAt (fun z => wt z y φ ψ) (wtt t y φ ψ) t
  deriv_ws_t : ∀ t y φ ψ, HasDerivAt (fun z => ws z y φ ψ) (wts t y φ ψ) t
  deriv_wy_t : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => wy z y φ ψ) (wty t y φ ψ) t
  deriv_wp_t : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => wp z y φ ψ) (wtp t y φ ψ) t
  deriv_w_y : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => w t z φ ψ) (wy t y φ ψ) y
  deriv_wt_y : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => wt t z φ ψ) (wty t y φ ψ) y
  deriv_wy_y : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => wy t z φ ψ) (wyy t y φ ψ) y
  deriv_wp_y : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => wp t z φ ψ) (wyp t y φ ψ) y
  deriv_ws_y : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => ws t z φ ψ) (wys t y φ ψ) y
  deriv_w_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => w t y z ψ) (wp t y φ ψ) φ
  deriv_wt_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => wt t y z ψ) (wtp t y φ ψ) φ
  deriv_wy_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => wy t y z ψ) (wyp t y φ ψ) φ
  deriv_wp_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => wp t y z ψ) (wpp t y φ ψ) φ
  deriv_ws_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => ws t y z ψ) (wps t y φ ψ) φ
  deriv_w_s : ∀ t y φ ψ, HasDerivAt (fun z => w t y φ z) (ws t y φ ψ) ψ
  deriv_wt_s : ∀ t y φ ψ, HasDerivAt (fun z => wt t y φ z) (wts t y φ ψ) ψ
  deriv_ws_s : ∀ t y φ ψ, HasDerivAt (fun z => ws t y φ z) (wss t y φ ψ) ψ
  deriv_wy_s : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => wy t y φ z) (wys t y φ ψ) ψ
  deriv_wp_s : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => wp t y φ z) (wps t y φ ψ) ψ
  wy_norm_eq : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ,
    wy_norm t y φ ψ = Real.sqrt (1 - y ^ 2) * wy t y φ ψ
  wty_norm_eq : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ,
    wty_norm t y φ ψ = Real.sqrt (1 - y ^ 2) * wty t y φ ψ
  wp_norm_eq : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ,
    wp t y φ ψ = Real.sqrt (1 - y ^ 2) * wp_norm t y φ ψ
  ang_div_eq : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ,
    ang_div t y φ ψ =
      (-2 * y * C.ayy t y + (1 - y ^ 2) * C.ayy_y t y) * wy t y φ ψ +
      (1 - y ^ 2) * C.ayy t y * wyy t y φ ψ +
      (-2 * y * C.ayp t y + (1 - y ^ 2) * C.ayp_y t y) * wp t y φ ψ +
      2 * (1 - y ^ 2) * C.ayp t y * wyp t y φ ψ +
      (C.wp t y / (1 - y ^ 2)) * wpp t y φ ψ
  per_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ ψ,
    w t y (2 * Real.pi) ψ = w t y 0 ψ ∧
    wt t y (2 * Real.pi) ψ = wt t y 0 ψ ∧
    wy t y (2 * Real.pi) ψ = wy t y 0 ψ ∧
    wp t y (2 * Real.pi) ψ = wp t y 0 ψ ∧
    ws t y (2 * Real.pi) ψ = ws t y 0 ψ
  per_s : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ,
    w t y φ (2 * Real.pi) = w t y φ 0 ∧
    wt t y φ (2 * Real.pi) = wt t y φ 0 ∧
    wy t y φ (2 * Real.pi) = wy t y φ 0 ∧
    wp t y φ (2 * Real.pi) = wp t y φ 0 ∧
    ws t y φ (2 * Real.pi) = ws t y φ 0
  zero_mean_s : ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
    (∫ ψ in (0 : ℝ)..(2 * Real.pi), w t y φ ψ) = 0

/-- Physical un-conjugated radial-rotational-meridian derivative
`D_t w = w_t + β_var(t, y) w_ψ + √(1 - y²) c_ty(t, y) wy_norm`. -/
def uncutoffVarWaveDt4D {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C) (t y φ ψ : ℝ) : ℝ :=
  W.wt t y φ ψ + varAxialDrift C t y * W.ws t y φ ψ +
    Real.sqrt (1 - y ^ 2) * C.cty t y * W.wy_norm t y φ ψ

/-- Physical un-conjugated 4D variable-coefficient principal wave operator
`L_var w = w_tt + 2 β_var(t, y) w_tψ + 2 √(1 - y²) c_ty(t, y) wty_norm + ang_div`. -/
def physicalVarSpherePhaseWaveOp4D {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C) (t y φ ψ : ℝ) : ℝ :=
  W.wtt t y φ ψ + 2 * varAxialDrift C t y * W.wts t y φ ψ +
    2 * Real.sqrt (1 - y ^ 2) * C.cty t y * W.wty_norm t y φ ψ +
    W.ang_div t y φ ψ

/-- Pointwise physical 1-jet energy density of a single 4D wave component `W`. -/
def uncutoffVarWaveModeJet4D {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C) (t y φ ψ : ℝ) : ℝ :=
  (W.w t y φ ψ) ^ 2 +
  (uncutoffVarWaveDt4D W t y φ ψ) ^ 2 +
  C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W.ws t y φ ψ) ^ 2 +
  (W.wy_norm t y φ ψ) ^ 2 +
  (W.wp_norm t y φ ψ) ^ 2

/-- Total physical 1-jet energy density for a coupled 4D variable-coefficient wave–transport
system `(W, U)`. -/
def uncutoffVarSystemJetDensity4D {b : ℝ} {C : VarCoeffSphereWaveCoeffs b} {NW NU : ℕ}
    (W : Fin NW → UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (U : Fin NU → UncutoffTransportProfile4D) (t y φ ψ : ℝ) : ℝ :=
  (∑ j : Fin NU, ((U j).u t y φ ψ) ^ 2) +
  (∑ i : Fin NW, uncutoffVarWaveModeJet4D (W i) t y φ ψ)
lemma continuous_uncutoffVarWaveDt4D {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ => uncutoffVarWaveDt4D W p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have c_ty : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have c_y : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
  have c_s : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Real.sqrt (1 - p.2.1 ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (c_y.pow 2))
  unfold uncutoffVarWaveDt4D
  exact (W.cont_wt.add (((continuous_varAxialDrift C).comp c_ty).mul W.cont_ws)).add
    ((c_s.mul (C.cont_cty.comp c_ty)).mul W.cont_wy_norm)

lemma continuous_physicalVarSpherePhaseWaveOp4D {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      physicalVarSpherePhaseWaveOp4D W p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have c_ty : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have c_y : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
  have c_s : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Real.sqrt (1 - p.2.1 ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (c_y.pow 2))
  unfold physicalVarSpherePhaseWaveOp4D
  exact ((W.cont_wtt.add
    ((continuous_const.mul ((continuous_varAxialDrift C).comp c_ty)).mul W.cont_wts)).add
    (((continuous_const.mul c_s).mul (C.cont_cty.comp c_ty)).mul W.cont_wty_norm)).add
    W.cont_ang_div

lemma continuous_uncutoffVarWaveModeJet4D {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ => uncutoffVarWaveModeJet4D W p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hexp_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Real.exp (-2 * p.1) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  unfold uncutoffVarWaveModeJet4D
  exact ((((W.cont_w.pow 2).add ((continuous_uncutoffVarWaveDt4D W).pow 2)).add
    ((continuous_const.mul hexp_c).mul (W.cont_ws.pow 2))).add
    (W.cont_wy_norm.pow 2)).add (W.cont_wp_norm.pow 2)

lemma uncutoffVarWaveModeJet4D_nonneg {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C) (t y φ ψ : ℝ) :
    0 ≤ uncutoffVarWaveModeJet4D W t y φ ψ := by
  unfold uncutoffVarWaveModeJet4D
  positivity

lemma continuous_uncutoffVarSystemJetDensity4D {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    {NW NU : ℕ}
    (W : Fin NW → UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (U : Fin NU → UncutoffTransportProfile4D) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      uncutoffVarSystemJetDensity4D W U p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold uncutoffVarSystemJetDensity4D
  exact (continuous_finsetSum univ fun j _ => (U j).cont_u.pow 2).add
    (continuous_finsetSum univ fun i _ => continuous_uncutoffVarWaveModeJet4D (W i))

lemma uncutoffVarSystemJetDensity4D_nonneg {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    {NW NU : ℕ}
    (W : Fin NW → UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (U : Fin NU → UncutoffTransportProfile4D) (t y φ ψ : ℝ) :
    0 ≤ uncutoffVarSystemJetDensity4D W U t y φ ψ := by
  unfold uncutoffVarSystemJetDensity4D
  exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun i _ => uncutoffVarWaveModeJet4D_nonneg (W i) t y φ ψ)

/-- Constructs a compactly cut-off Carleman-weighted 4D transport profile
`u_cut(t, y, φ, ψ) = e^{-τ ψ_carl(t)} χ_{a, t₂, b}(t) u(t, y, φ, ψ)`. -/
def mkWeightedCutoffTransportProfile4D (U : UncutoffTransportProfile4D)
    (a : ℝ) {t₂ b : ℝ} (htb : t₂ < b) (τ : ℝ) : C1TransportProfile4D a b :=
  let E : ℝ → ℝ := fun t => Real.exp (-τ * carlemanWeightPsi t)
  let χ : ℝ → ℝ := twoSidedRadialCutoffC2 a t₂ b
  let χ' : ℝ → ℝ := twoSidedRadialCutoffC2Deriv a t₂ b
  let q : ℝ → ℝ := carlemanWeightQ
  let A : ℝ → ℝ := fun t => E t * χ t
  let A' : ℝ → ℝ := fun t => E t * (-τ * q t * χ t + χ' t)
  have hE_d : ∀ t : ℝ, HasDerivAt E (E t * (-τ * q t)) t := fun t => by
    have hp := (hasDerivAt_carlemanWeightPsi t).const_mul (-τ)
    simpa [E, q, mul_assoc] using hp.exp
  have hA_d : ∀ t : ℝ, HasDerivAt A (A' t) t := fun t => by
    convert (hE_d t).fun_mul (hasDerivAt_twoSidedRadialCutoffC2 htb t) using 1
    dsimp [A', E, χ, χ', q]; ring
  have hE_c : Continuous E :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_carlemanWeightPsi t).continuousAt))
  have hQ_c : Continuous q :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_carlemanWeightQ t).continuousAt
  have hχ_c := continuous_twoSidedRadialCutoffC2 a t₂ b
  have hχ'_c := continuous_twoSidedRadialCutoffC2Deriv a t₂ b
  have hA_c : Continuous A := hE_c.mul hχ_c
  have hA'_c : Continuous A' := hE_c.mul (((continuous_const.mul hQ_c).mul hχ_c).add hχ'_c)
  have hprops := twoSidedRadialCutoffC2_properties (a := a) htb
  have hAa0 : A a = 0 := by dsimp [A, χ]; rw [hprops.1, mul_zero]
  have hAb0 : A b = 0 := by dsimp [A, χ]; rw [hprops.2.2.1, mul_zero]
  { u := fun t y φ ψ => A t * U.u t y φ ψ
    ut := fun t y φ ψ => A' t * U.u t y φ ψ + A t * U.ut t y φ ψ
    cont_u := (hA_c.comp continuous_fst).mul U.cont_u
    cont_ut := ((hA'_c.comp continuous_fst).mul U.cont_u).add
      ((hA_c.comp continuous_fst).mul U.cont_ut)
    deriv_u_t := fun t y φ ψ => (hA_d t).fun_mul (U.deriv_u_t t y φ ψ)
    bdry_a := fun y φ ψ => by simp [hAa0]
    bdry_b := fun y φ ψ => by simp [hAb0] }

lemma mkWeightedCutoffTransportProfile4D_u (U : UncutoffTransportProfile4D)
    (a : ℝ) {t₂ b : ℝ} (htb : t₂ < b) (τ t y φ ψ : ℝ) :
    (mkWeightedCutoffTransportProfile4D U a htb τ).u t y φ ψ =
      Real.exp (-τ * carlemanWeightPsi t) * twoSidedRadialCutoffC2 a t₂ b t * U.u t y φ ψ := rfl

lemma mkWeightedCutoffTransportProfile4D_conj_eq (U : UncutoffTransportProfile4D)
    (a : ℝ) {t₂ b : ℝ} (htb : t₂ < b) (τ t y φ ψ : ℝ) :
    (mkWeightedCutoffTransportProfile4D U a htb τ).ut t y φ ψ +
      τ * carlemanWeightQ t * (mkWeightedCutoffTransportProfile4D U a htb τ).u t y φ ψ =
    Real.exp (-τ * carlemanWeightPsi t) *
      (twoSidedRadialCutoffC2 a t₂ b t * U.ut t y φ ψ +
       twoSidedRadialCutoffC2Deriv a t₂ b t * U.u t y φ ψ) := by
  dsimp [mkWeightedCutoffTransportProfile4D]; ring

/-- Constructs a compactly cut-off Carleman-weighted 4D variable-coefficient sphere-phase wave
profile `v_cut(t, y, φ, ψ) = e^{-τ ψ_carl(t)} χ_{a, t₂, b}(t) w(t, y, φ, ψ)`. -/
def mkWeightedCutoffVarWaveProfile4D {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (a : ℝ) {t₂ : ℝ} (htb : t₂ < b) (τ : ℝ) :
    C2VarCoeffSpherePhaseWaveProfile4D a b C :=
  let E : ℝ → ℝ := fun t => Real.exp (-τ * carlemanWeightPsi t)
  let χ : ℝ → ℝ := twoSidedRadialCutoffC2 a t₂ b
  let χ' : ℝ → ℝ := twoSidedRadialCutoffC2Deriv a t₂ b
  let χ'' : ℝ → ℝ := twoSidedRadialCutoffC2Deriv2 a t₂ b
  let q : ℝ → ℝ := carlemanWeightQ
  let qp : ℝ → ℝ := carlemanWeightQp
  let A : ℝ → ℝ := fun t => E t * χ t
  let A' : ℝ → ℝ := fun t => E t * (-τ * q t * χ t + χ' t)
  let A'' : ℝ → ℝ := fun t =>
    E t * ((τ ^ 2 * (q t) ^ 2 - τ * qp t) * χ t - 2 * τ * q t * χ' t + χ'' t)
  have hE_d : ∀ t : ℝ, HasDerivAt E (E t * (-τ * q t)) t := fun t => by
    have hp := (hasDerivAt_carlemanWeightPsi t).const_mul (-τ)
    simpa [E, q, mul_assoc] using hp.exp
  have hA_d : ∀ t : ℝ, HasDerivAt A (A' t) t := fun t => by
    convert (hE_d t).fun_mul (hasDerivAt_twoSidedRadialCutoffC2 htb t) using 1
    dsimp [A', E, χ, χ', q]; ring
  have hA'_d : ∀ t : ℝ, HasDerivAt A' (A'' t) t := fun t => by
    have hinner : HasDerivAt (fun z => -τ * q z * χ z + χ' z)
        ((-τ * qp t * χ t + (-τ * q t) * χ' t) + χ'' t) t :=
      (((hasDerivAt_carlemanWeightQ t).const_mul (-τ)).fun_mul
        (hasDerivAt_twoSidedRadialCutoffC2 htb t)).fun_add
        (hasDerivAt_twoSidedRadialCutoffC2Deriv htb t)
    convert (hE_d t).fun_mul hinner using 1
    dsimp [A'', E, χ, χ', χ'', q, qp]; ring
  have hE_c : Continuous E :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_carlemanWeightPsi t).continuousAt))
  have hQ_c : Continuous q :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_carlemanWeightQ t).continuousAt
  have hQp_c : Continuous qp :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_carlemanWeightQp t).continuousAt
  have hχ_c := continuous_twoSidedRadialCutoffC2 a t₂ b
  have hχ'_c := continuous_twoSidedRadialCutoffC2Deriv a t₂ b
  have hχ''_c := continuous_twoSidedRadialCutoffC2Deriv2 a t₂ b
  have hA_c : Continuous A := hE_c.mul hχ_c
  have hA'_c : Continuous A' := hE_c.mul (((continuous_const.mul hQ_c).mul hχ_c).add hχ'_c)
  have hA''_c : Continuous A'' := hE_c.mul
    (((((continuous_const.mul (hQ_c.pow 2)).sub (continuous_const.mul hQp_c)).mul hχ_c).sub
      ((continuous_const.mul hQ_c).mul hχ'_c)).add hχ''_c)
  have hprops := twoSidedRadialCutoffC2_properties (a := a) htb
  have hAa0 : A a = 0 := by dsimp [A, χ]; rw [hprops.1, mul_zero]
  have hA'a0 : A' a = 0 := by dsimp [A', χ, χ']; rw [hprops.1, hprops.2.1]; ring
  have hAb0 : A b = 0 := by dsimp [A, χ]; rw [hprops.2.2.1, mul_zero]
  have hA'b0 : A' b = 0 := by dsimp [A', χ, χ']; rw [hprops.2.2.1, hprops.2.2.2.1]; ring
  have hA_on : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => A p.1) {p | p.2.1 ∈ Ioo (-1 : ℝ) 1} :=
    (hA_c.comp continuous_fst).continuousOn
  have hA'_on : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => A' p.1) {p | p.2.1 ∈ Ioo (-1 : ℝ) 1} :=
    (hA'_c.comp continuous_fst).continuousOn
  { v := fun t y φ ψ => A t * W.w t y φ ψ
    vt := fun t y φ ψ => A' t * W.w t y φ ψ + A t * W.wt t y φ ψ
    vtt := fun t y φ ψ => A'' t * W.w t y φ ψ + 2 * A' t * W.wt t y φ ψ + A t * W.wtt t y φ ψ
    vs := fun t y φ ψ => A t * W.ws t y φ ψ
    vts := fun t y φ ψ => A' t * W.ws t y φ ψ + A t * W.wts t y φ ψ
    vss := fun t y φ ψ => A t * W.wss t y φ ψ
    vy_norm := fun t y φ ψ => A t * W.wy_norm t y φ ψ
    vty_norm := fun t y φ ψ => A' t * W.wy_norm t y φ ψ + A t * W.wty_norm t y φ ψ
    vp_norm := fun t y φ ψ => A t * W.wp_norm t y φ ψ
    ang_div := fun t y φ ψ => A t * W.ang_div t y φ ψ
    vy := fun t y φ ψ => A t * W.wy t y φ ψ
    vty := fun t y φ ψ => A' t * W.wy t y φ ψ + A t * W.wty t y φ ψ
    vyy := fun t y φ ψ => A t * W.wyy t y φ ψ
    vyp := fun t y φ ψ => A t * W.wyp t y φ ψ
    vys := fun t y φ ψ => A t * W.wys t y φ ψ
    vp := fun t y φ ψ => A t * W.wp t y φ ψ
    vtp := fun t y φ ψ => A' t * W.wp t y φ ψ + A t * W.wtp t y φ ψ
    vpp := fun t y φ ψ => A t * W.wpp t y φ ψ
    vps := fun t y φ ψ => A t * W.wps t y φ ψ
    cont_v := (hA_c.comp continuous_fst).mul W.cont_w
    cont_vt := ((hA'_c.comp continuous_fst).mul W.cont_w).add
      ((hA_c.comp continuous_fst).mul W.cont_wt)
    cont_vtt := (((hA''_c.comp continuous_fst).mul W.cont_w).add
      ((continuous_const.mul (hA'_c.comp continuous_fst)).mul W.cont_wt)).add
      ((hA_c.comp continuous_fst).mul W.cont_wtt)
    cont_vs := (hA_c.comp continuous_fst).mul W.cont_ws
    cont_vts := ((hA'_c.comp continuous_fst).mul W.cont_ws).add
      ((hA_c.comp continuous_fst).mul W.cont_wts)
    cont_vss := (hA_c.comp continuous_fst).mul W.cont_wss
    cont_vy_norm := (hA_c.comp continuous_fst).mul W.cont_wy_norm
    cont_vty_norm := ((hA'_c.comp continuous_fst).mul W.cont_wy_norm).add
      ((hA_c.comp continuous_fst).mul W.cont_wty_norm)
    cont_vp_norm := (hA_c.comp continuous_fst).mul W.cont_wp_norm
    cont_ang_div := (hA_c.comp continuous_fst).mul W.cont_ang_div
    contOn_vy := hA_on.mul W.contOn_wy
    contOn_vty := (hA'_on.mul W.contOn_wy).add (hA_on.mul W.contOn_wty)
    contOn_vyy := hA_on.mul W.contOn_wyy
    contOn_vyp := hA_on.mul W.contOn_wyp
    contOn_vys := hA_on.mul W.contOn_wys
    contOn_vp := hA_on.mul W.contOn_wp
    contOn_vtp := (hA'_on.mul W.contOn_wp).add (hA_on.mul W.contOn_wtp)
    contOn_vpp := hA_on.mul W.contOn_wpp
    contOn_vps := hA_on.mul W.contOn_wps
    deriv_v_t := fun t y φ ψ => (hA_d t).fun_mul (W.deriv_w_t t y φ ψ)
    deriv_vt_t := fun t y φ ψ => by
      convert ((hA'_d t).fun_mul (W.deriv_w_t t y φ ψ)).fun_add
        ((hA_d t).fun_mul (W.deriv_wt_t t y φ ψ)) using 1
      ring
    deriv_vs_t := fun t y φ ψ => (hA_d t).fun_mul (W.deriv_ws_t t y φ ψ)
    deriv_vy_t := fun t y hy φ ψ => (hA_d t).fun_mul (W.deriv_wy_t t y hy φ ψ)
    deriv_vp_t := fun t y hy φ ψ => (hA_d t).fun_mul (W.deriv_wp_t t y hy φ ψ)
    deriv_v_y := fun t y hy φ ψ => (W.deriv_w_y t y hy φ ψ).const_mul (A t)
    deriv_vt_y := fun t y hy φ ψ =>
      ((W.deriv_w_y t y hy φ ψ).const_mul (A' t)).fun_add
        ((W.deriv_wt_y t y hy φ ψ).const_mul (A t))
    deriv_vy_y := fun t y hy φ ψ => (W.deriv_wy_y t y hy φ ψ).const_mul (A t)
    deriv_vp_y := fun t y hy φ ψ => (W.deriv_wp_y t y hy φ ψ).const_mul (A t)
    deriv_vs_y := fun t y hy φ ψ => (W.deriv_ws_y t y hy φ ψ).const_mul (A t)
    deriv_v_p := fun t y hy φ ψ => (W.deriv_w_p t y hy φ ψ).const_mul (A t)
    deriv_vt_p := fun t y hy φ ψ =>
      ((W.deriv_w_p t y hy φ ψ).const_mul (A' t)).fun_add
        ((W.deriv_wt_p t y hy φ ψ).const_mul (A t))
    deriv_vy_p := fun t y hy φ ψ => (W.deriv_wy_p t y hy φ ψ).const_mul (A t)
    deriv_vp_p := fun t y hy φ ψ => (W.deriv_wp_p t y hy φ ψ).const_mul (A t)
    deriv_vs_p := fun t y hy φ ψ => (W.deriv_ws_p t y hy φ ψ).const_mul (A t)
    deriv_v_s := fun t y φ ψ => (W.deriv_w_s t y φ ψ).const_mul (A t)
    deriv_vt_s := fun t y φ ψ =>
      ((W.deriv_w_s t y φ ψ).const_mul (A' t)).fun_add
        ((W.deriv_wt_s t y φ ψ).const_mul (A t))
    deriv_vs_s := fun t y φ ψ => (W.deriv_ws_s t y φ ψ).const_mul (A t)
    deriv_vy_s := fun t y hy φ ψ => (W.deriv_wy_s t y hy φ ψ).const_mul (A t)
    deriv_vp_s := fun t y hy φ ψ => (W.deriv_wp_s t y hy φ ψ).const_mul (A t)
    vy_norm_eq := fun t y hy φ ψ => by rw [W.wy_norm_eq t y hy φ ψ]; ring
    vty_norm_eq := fun t y hy φ ψ => by
      rw [W.wy_norm_eq t y hy φ ψ, W.wty_norm_eq t y hy φ ψ]; ring
    vp_norm_eq := fun t y hy φ ψ => by rw [W.wp_norm_eq t y hy φ ψ]; ring
    ang_div_eq := fun t y hy φ ψ => by rw [W.ang_div_eq t y hy φ ψ]; ring
    bdry_a := fun y φ ψ => by simp [hAa0, hA'a0]
    bdry_b := fun y φ ψ => by simp [hAb0, hA'b0]
    per_p := fun t y hy ψ => by
      rcases W.per_p t y hy ψ with ⟨h1, h2, h3, h4, h5⟩
      exact ⟨by rw [h1], by rw [h1, h2], by rw [h3], by rw [h4], by rw [h5]⟩
    per_s := fun t y hy φ => by
      rcases W.per_s t y hy φ with ⟨h1, h2, h3, h4, h5⟩
      exact ⟨by rw [h1], by rw [h1, h2], by rw [h3], by rw [h4], by rw [h5]⟩
    zero_mean_s := fun t ht y hy φ hφ => by
      rw [intervalIntegral.integral_const_mul, W.zero_mean_s t ht.2 y hy φ hφ, mul_zero] }
lemma mkWeightedCutoffVarWaveProfile4D_v {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (a : ℝ) {t₂ : ℝ} (htb : t₂ < b) (τ t y φ ψ : ℝ) :
    (mkWeightedCutoffVarWaveProfile4D W a htb τ).v t y φ ψ =
      Real.exp (-τ * carlemanWeightPsi t) * twoSidedRadialCutoffC2 a t₂ b t * W.w t y φ ψ := rfl

lemma mkWeightedCutoffVarWaveProfile4D_vs {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (a : ℝ) {t₂ : ℝ} (htb : t₂ < b) (τ t y φ ψ : ℝ) :
    (mkWeightedCutoffVarWaveProfile4D W a htb τ).vs t y φ ψ =
      Real.exp (-τ * carlemanWeightPsi t) * twoSidedRadialCutoffC2 a t₂ b t * W.ws t y φ ψ := rfl

lemma mkWeightedCutoffVarWaveProfile4D_vy_norm {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (a : ℝ) {t₂ : ℝ} (htb : t₂ < b) (τ t y φ ψ : ℝ) :
    (mkWeightedCutoffVarWaveProfile4D W a htb τ).vy_norm t y φ ψ =
      Real.exp (-τ * carlemanWeightPsi t) * twoSidedRadialCutoffC2 a t₂ b t *
        W.wy_norm t y φ ψ := rfl

lemma mkWeightedCutoffVarWaveProfile4D_vp_norm {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (a : ℝ) {t₂ : ℝ} (htb : t₂ < b) (τ t y φ ψ : ℝ) :
    (mkWeightedCutoffVarWaveProfile4D W a htb τ).vp_norm t y φ ψ =
      Real.exp (-τ * carlemanWeightPsi t) * twoSidedRadialCutoffC2 a t₂ b t *
        W.wp_norm t y φ ψ := rfl

/-- **Exact `τ`-Free Carleman Conjugation Identities for `mkWeightedCutoffVarWaveProfile4D`
(`0 sorry`)**:
Both `collarVarWaveDt4D + τ q v` and `conjugatedVarSpherePhaseWaveOp4D` commute cleanly with
`e^{-τ ψ_carl(t)}`, leaving `τ`-independent radial cutoff commutators supported strictly on
`[a, a + 1] ∪ [t₂, b]`. -/
theorem mkWeightedCutoffVarWaveProfile4D_conj_eq {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (a : ℝ) {t₂ : ℝ} (htb : t₂ < b) (τ t y φ ψ : ℝ) :
    (collarVarWaveDt4D (mkWeightedCutoffVarWaveProfile4D W a htb τ) t y φ ψ +
       τ * carlemanWeightQ t *
         (mkWeightedCutoffVarWaveProfile4D W a htb τ).v t y φ ψ =
     Real.exp (-τ * carlemanWeightPsi t) *
       (twoSidedRadialCutoffC2 a t₂ b t * uncutoffVarWaveDt4D W t y φ ψ +
        twoSidedRadialCutoffC2Deriv a t₂ b t * W.w t y φ ψ)) ∧
    (conjugatedVarSpherePhaseWaveOp4D (mkWeightedCutoffVarWaveProfile4D W a htb τ) τ t y φ ψ =
     Real.exp (-τ * carlemanWeightPsi t) *
       (twoSidedRadialCutoffC2 a t₂ b t * physicalVarSpherePhaseWaveOp4D W t y φ ψ +
        2 * twoSidedRadialCutoffC2Deriv a t₂ b t * uncutoffVarWaveDt4D W t y φ ψ +
        twoSidedRadialCutoffC2Deriv2 a t₂ b t * W.w t y φ ψ)) := by
  refine ⟨?_, ?_⟩
  · unfold collarVarWaveDt4D uncutoffVarWaveDt4D
    dsimp [mkWeightedCutoffVarWaveProfile4D]; ring
  · unfold conjugatedVarSpherePhaseWaveOp4D physicalVarSpherePhaseWaveOp4D uncutoffVarWaveDt4D
    dsimp [mkWeightedCutoffVarWaveProfile4D]; ring

lemma continuous_collarVarWaveDt4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ => collarVarWaveDt4D S p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have c_ty : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have c_y : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
  have c_s : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Real.sqrt (1 - p.2.1 ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (c_y.pow 2))
  unfold collarVarWaveDt4D
  exact (S.cont_vt.add (((continuous_varAxialDrift C).comp c_ty).mul S.cont_vs)).add
    ((c_s.mul (C.cont_cty.comp c_ty)).mul S.cont_vy_norm)

lemma continuous_conjugatedVarSpherePhaseWaveOp4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (τ : ℝ) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      conjugatedVarSpherePhaseWaveOp4D S τ p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hq_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => carlemanWeightQ p.1 :=
    (by unfold carlemanWeightQ; fun_prop : Continuous carlemanWeightQ).comp continuous_fst
  have hqp_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => carlemanWeightQp p.1 :=
    (by unfold carlemanWeightQp; fun_prop : Continuous carlemanWeightQp).comp continuous_fst
  have c_ty : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have c_y : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
  have c_s : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Real.sqrt (1 - p.2.1 ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (c_y.pow 2))
  unfold conjugatedVarSpherePhaseWaveOp4D
  exact (((((S.cont_vtt.add (((continuous_const.mul hq_c)).mul S.cont_vt)).add
    (((continuous_const.mul (hq_c.pow 2)).add (continuous_const.mul hqp_c)).mul S.cont_v)).add
    ((continuous_const.mul ((continuous_varAxialDrift C).comp c_ty)).mul
      (S.cont_vts.add ((continuous_const.mul hq_c).mul S.cont_vs)))).add
    (((continuous_const.mul c_s).mul (C.cont_cty.comp c_ty)).mul
      (S.cont_vty_norm.add ((continuous_const.mul hq_c).mul S.cont_vy_norm)))).add
    S.cont_ang_div)

/-- Double `(φ, ψ)`-integral at `(t, y)` over `[0, 2π] × [0, 2π]`. -/
def intPhiPsi4D (F : ℝ → ℝ → ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi), F t y φ ψ

/-- Triple `(y, φ, ψ)`-integral at `t` over `[-1, 1] × [0, 2π] × [0, 2π]`. -/
def intSpherePhase4D (F : ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y in (-1 : ℝ)..1, intPhiPsi4D F t y

lemma continuous_intPhiPsi4D {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Continuous (Function.uncurry (intPhiPsi4D F)) := by
  have h1 : Continuous (Function.uncurry fun q : ℝ × ℝ × ℝ => fun ψ => F q.1 q.2.1 q.2.2 ψ) :=
    hF.comp (continuous_fst.fst.prodMk
      ((continuous_fst.comp continuous_fst.snd).prodMk
        ((continuous_snd.comp continuous_fst.snd).prodMk continuous_snd)))
  have h2 : Continuous fun q : ℝ × ℝ × ℝ =>
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), F q.1 q.2.1 q.2.2 ψ :=
    continuous_parametric_intervalIntegral_of_continuous' h1 0 (2 * Real.pi)
  have h3 : Continuous (Function.uncurry fun p : ℝ × ℝ => fun φ =>
      ∫ ψ in (0 : ℝ)..(2 * Real.pi), F p.1 p.2 φ ψ) :=
    h2.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  exact continuous_parametric_intervalIntegral_of_continuous' h3 0 (2 * Real.pi)

lemma continuous_intSpherePhase4D {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Continuous (intSpherePhase4D F) :=
  continuous_parametric_intervalIntegral_of_continuous' (continuous_intPhiPsi4D hF) (-1) 1

lemma intPhiPsi4D_nonneg {F : ℝ → ℝ → ℝ → ℝ → ℝ} {t y : ℝ}
    (hnn : ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ F t y φ ψ) :
    0 ≤ intPhiPsi4D F t y := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  unfold intPhiPsi4D
  exact intervalIntegral.integral_nonneg hpi fun φ hφ =>
    intervalIntegral.integral_nonneg hpi fun ψ hψ => hnn φ hφ ψ hψ

lemma intSpherePhase4D_nonneg {F : ℝ → ℝ → ℝ → ℝ → ℝ} {t : ℝ}
    (hnn : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ F t y φ ψ) :
    0 ≤ intSpherePhase4D F t :=
  intervalIntegral.integral_nonneg (by norm_num) fun y hy =>
    intPhiPsi4D_nonneg (hnn y hy)

lemma intPhiPsi4D_const_mul (c : ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℝ) (t y : ℝ) :
    intPhiPsi4D (fun t y φ ψ => c * F t y φ ψ) t y = c * intPhiPsi4D F t y := by
  unfold intPhiPsi4D
  simp_rw [intervalIntegral.integral_const_mul]

lemma intSpherePhase4D_const_mul (c : ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    intSpherePhase4D (fun t y φ ψ => c * F t y φ ψ) t = c * intSpherePhase4D F t := by
  unfold intSpherePhase4D
  simp_rw [intPhiPsi4D_const_mul]
  exact intervalIntegral.integral_const_mul c _

lemma intPhiPsi4D_mul_t (f : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℝ) (t y : ℝ) :
    intPhiPsi4D (fun t y φ ψ => f t * F t y φ ψ) t y = f t * intPhiPsi4D F t y :=
  intPhiPsi4D_const_mul (f t) F t y

lemma intSpherePhase4D_mul_t (f : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    intSpherePhase4D (fun t y φ ψ => f t * F t y φ ψ) t = f t * intSpherePhase4D F t :=
  intSpherePhase4D_const_mul (f t) F t

lemma intPhiPsi4D_add {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hG : Continuous fun p : ℝ × ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2.1 p.2.2.2) (t y : ℝ) :
    intPhiPsi4D (fun t y φ ψ => F t y φ ψ + G t y φ ψ) t y =
      intPhiPsi4D F t y + intPhiPsi4D G t y := by
  unfold intPhiPsi4D
  have hF_psi : ∀ φ, IntervalIntegrable (fun ψ => F t y φ ψ) volume 0 (2 * Real.pi) := fun φ =>
    (hF.comp (continuous_const.prodMk (continuous_const.prodMk
      (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
  have hG_psi : ∀ φ, IntervalIntegrable (fun ψ => G t y φ ψ) volume 0 (2 * Real.pi) := fun φ =>
    (hG.comp (continuous_const.prodMk (continuous_const.prodMk
      (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
  simp_rw [fun φ => intervalIntegral.integral_add (hF_psi φ) (hG_psi φ)]
  have h1 : Continuous (Function.uncurry fun φ ψ => F t y φ ψ) :=
    hF.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
  have h2 : Continuous (Function.uncurry fun φ ψ => G t y φ ψ) :=
    hG.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
  exact intervalIntegral.integral_add
    ((continuous_parametric_intervalIntegral_of_continuous' h1 0 (2 * Real.pi)).intervalIntegrable _ _)
    ((continuous_parametric_intervalIntegral_of_continuous' h2 0 (2 * Real.pi)).intervalIntegrable _ _)

lemma intSpherePhase4D_add {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hG : Continuous fun p : ℝ × ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2.1 p.2.2.2) (t : ℝ) :
    intSpherePhase4D (fun t y φ ψ => F t y φ ψ + G t y φ ψ) t =
      intSpherePhase4D F t + intSpherePhase4D G t := by
  unfold intSpherePhase4D
  simp_rw [intPhiPsi4D_add hF hG t]
  exact intervalIntegral.integral_add
    (((continuous_intPhiPsi4D hF).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    (((continuous_intPhiPsi4D hG).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)

lemma intPhiPsi4D_finsetSum {n : ℕ} {F : Fin n → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ i, Continuous fun p : ℝ × ℝ × ℝ × ℝ => F i p.1 p.2.1 p.2.2.1 p.2.2.2) (t y : ℝ) :
    intPhiPsi4D (fun t y φ ψ => ∑ i : Fin n, F i t y φ ψ) t y =
      ∑ i : Fin n, intPhiPsi4D (F i) t y := by
  induction n with
  | zero => simp [intPhiPsi4D]
  | succ m ih =>
      have hsplit : ∀ t' y' φ ψ : ℝ,
          (∑ i : Fin (m + 1), F i t' y' φ ψ) =
            (∑ i : Fin m, F i.castSucc t' y' φ ψ) + F (Fin.last m) t' y' φ ψ :=
        fun t' y' φ ψ => Fin.sum_univ_castSucc (fun i => F i t' y' φ ψ)
      simp_rw [hsplit]
      have hsum_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
          ∑ i : Fin m, F i.castSucc p.1 p.2.1 p.2.2.1 p.2.2.2 :=
        continuous_finsetSum univ fun i _ => hF i.castSucc
      rw [intPhiPsi4D_add hsum_c (hF (Fin.last m)),
          ih (fun i => hF i.castSucc),
          Fin.sum_univ_castSucc]

lemma intSpherePhase4D_finsetSum {n : ℕ} {F : Fin n → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ i, Continuous fun p : ℝ × ℝ × ℝ × ℝ => F i p.1 p.2.1 p.2.2.1 p.2.2.2) (t : ℝ) :
    intSpherePhase4D (fun t y φ ψ => ∑ i : Fin n, F i t y φ ψ) t =
      ∑ i : Fin n, intSpherePhase4D (F i) t := by
  induction n with
  | zero => simp [intSpherePhase4D, intPhiPsi4D]
  | succ m ih =>
      have hsplit : ∀ t' y' φ ψ : ℝ,
          (∑ i : Fin (m + 1), F i t' y' φ ψ) =
            (∑ i : Fin m, F i.castSucc t' y' φ ψ) + F (Fin.last m) t' y' φ ψ :=
        fun t' y' φ ψ => Fin.sum_univ_castSucc (fun i => F i t' y' φ ψ)
      simp_rw [hsplit]
      have hsum_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
          ∑ i : Fin m, F i.castSucc p.1 p.2.1 p.2.2.1 p.2.2.2 :=
        continuous_finsetSum univ fun i _ => hF i.castSucc
      rw [intSpherePhase4D_add hsum_c (hF (Fin.last m)),
          ih (fun i => hF i.castSucc),
          Fin.sum_univ_castSucc]

lemma intPhiPsi4D_mono {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hG : Continuous fun p : ℝ × ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2.1 p.2.2.2)
    {t y : ℝ}
    (hle : ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi),
      F t y φ ψ ≤ G t y φ ψ) :
    intPhiPsi4D F t y ≤ intPhiPsi4D G t y := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  unfold intPhiPsi4D
  have h1 : Continuous (Function.uncurry fun φ ψ => F t y φ ψ) :=
    hF.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
  have h2 : Continuous (Function.uncurry fun φ ψ => G t y φ ψ) :=
    hG.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
  refine integral_mono_on hpi
    ((continuous_parametric_intervalIntegral_of_continuous' h1 0 (2 * Real.pi)).intervalIntegrable _ _)
    ((continuous_parametric_intervalIntegral_of_continuous' h2 0 (2 * Real.pi)).intervalIntegrable _ _)
    fun φ hφ => ?_
  exact integral_mono_on hpi
    ((h1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    ((h2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    fun ψ hψ => hle φ hφ ψ hψ

lemma intSpherePhase4D_mono {F G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hG : Continuous fun p : ℝ × ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2.1 p.2.2.2)
    {t : ℝ}
    (hle : ∀ y ∈ Icc (-1 : ℝ) 1, intPhiPsi4D F t y ≤ intPhiPsi4D G t y) :
    intSpherePhase4D F t ≤ intSpherePhase4D G t :=
  integral_mono_on (by norm_num)
    (((continuous_intPhiPsi4D hF).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    (((continuous_intPhiPsi4D hG).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    hle

/-- **4D radial transport ODE Carleman inequality (`0 sorry`)**: for any
`U : C1TransportProfile4D a b` (`a ≤ b ≤ 0`) and `τ > 0`,
`(τ² / 4) ∫_a^b intSpherePhase4D (u²) ≤ ∫_a^b intSpherePhase4D ((ut + τ q(t) u)²)`. -/
theorem weighted_radial_ode_carleman_4d {a b τ : ℝ}
    (U : C1TransportProfile4D a b)
    (hab : a ≤ b) (hb0 : b ≤ 0) (hτ : 0 < τ) :
    (τ ^ 2 / 4) *
      (∫ t in a..b, intSpherePhase4D (fun t y φ ψ => (U.u t y φ ψ) ^ 2) t) ≤
      ∫ t in a..b, intSpherePhase4D
        (fun t y φ ψ => (U.ut t y φ ψ + τ * carlemanWeightQ t * U.u t y φ ψ) ^ 2) t := by
  have hq_c : Continuous carlemanWeightQ := by unfold carlemanWeightQ; fun_prop
  have hqp_c : Continuous carlemanWeightQp := by unfold carlemanWeightQp; fun_prop
  let Ft4 : ℝ → ℝ → ℝ → ℝ → ℝ := fun t y φ ψ => τ * carlemanWeightQ t * (U.u t y φ ψ) ^ 2
  let dFt4 : ℝ → ℝ → ℝ → ℝ → ℝ := fun t y φ ψ =>
    τ * carlemanWeightQp t * (U.u t y φ ψ) ^ 2 +
      2 * τ * carlemanWeightQ t * U.u t y φ ψ * U.ut t y φ ψ
  have hFt4_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Ft4 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    (continuous_const.mul (hq_c.comp continuous_fst)).mul (U.cont_u.pow 2)
  have hdFt4_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => dFt4 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    ((continuous_const.mul (hqp_c.comp continuous_fst)).mul (U.cont_u.pow 2)).add
      (((continuous_const.mul (hq_c.comp continuous_fst)).mul U.cont_u).mul U.cont_ut)
  let Ft3 : ℝ → ℝ → ℝ → ℝ := fun t y φ => ∫ ψ in (0 : ℝ)..(2 * Real.pi), Ft4 t y φ ψ
  let dFt3 : ℝ → ℝ → ℝ → ℝ := fun t y φ => ∫ ψ in (0 : ℝ)..(2 * Real.pi), dFt4 t y φ ψ
  let Z3 : ℝ → ℝ → ℝ → ℝ := fun _ _ _ => 0
  have hFt3_c : Continuous fun p : ℝ × ℝ × ℝ => Ft3 p.1 p.2.1 p.2.2 := by
    have h1 : Continuous (Function.uncurry fun q : ℝ × ℝ × ℝ => fun ψ => Ft4 q.1 q.2.1 q.2.2 ψ) :=
      hFt4_c.comp (continuous_fst.fst.prodMk
        ((continuous_fst.comp continuous_fst.snd).prodMk
          ((continuous_snd.comp continuous_fst.snd).prodMk continuous_snd)))
    exact continuous_parametric_intervalIntegral_of_continuous' h1 0 (2 * Real.pi)
  have hdFt3_c : Continuous fun p : ℝ × ℝ × ℝ => dFt3 p.1 p.2.1 p.2.2 := by
    have h1 : Continuous (Function.uncurry fun q : ℝ × ℝ × ℝ => fun ψ => dFt4 q.1 q.2.1 q.2.2 ψ) :=
      hdFt4_c.comp (continuous_fst.fst.prodMk
        ((continuous_fst.comp continuous_fst.snd).prodMk
          ((continuous_snd.comp continuous_fst.snd).prodMk continuous_snd)))
    exact continuous_parametric_intervalIntegral_of_continuous' h1 0 (2 * Real.pi)
  have hdiv0 :
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (dFt3 t y φ + Z3 t y φ + Z3 t y φ)) = 0 :=
    triple_integral_divergence_eq_zero hFt3_c continuous_const hdFt3_c continuous_const
      continuous_const
      (fun t y φ => by
        have hc1 : Continuous (Function.uncurry fun z ψ => Ft4 z y φ ψ) :=
          hFt4_c.comp (continuous_fst.prodMk (continuous_const.prodMk
            (continuous_const.prodMk continuous_snd)))
        have hc2 : Continuous (Function.uncurry fun z ψ => dFt4 z y φ ψ) :=
          hdFt4_c.comp (continuous_fst.prodMk (continuous_const.prodMk
            (continuous_const.prodMk continuous_snd)))
        exact hasDerivAt_parametric_int_of_continuous hc1 hc2
          (fun z ψ => by
            have hq := hasDerivAt_carlemanWeightQ z
            have hu := U.deriv_u_t z y φ ψ
            have hu2 : HasDerivAt (fun s => (U.u s y φ ψ) ^ 2)
                (2 * U.u z y φ ψ * U.ut z y φ ψ) z := by
              have hfn : (fun s => (U.u s y φ ψ) ^ 2) = fun s => U.u s y φ ψ * U.u s y φ ψ := by
                ext s; ring
              rw [hfn]; convert hu.mul hu using 1; ring
            dsimp [Ft4, dFt4]
            convert (hq.const_mul τ).mul hu2 using 1; ring)
          0 (2 * Real.pi) t)
      (fun _ y _ => hasDerivAt_const y 0)
      (fun _ _ φ => hasDerivAt_const φ 0)
      (fun y φ => by simp [Ft3, Ft4, U.bdry_a y φ, U.bdry_b y φ])
      (fun _ _ => ⟨rfl, rfl⟩)
      (fun _ _ => rfl)
  have hdFt0 : (∫ t in a..b, intSpherePhase4D dFt4 t) = 0 := by
    have heq : (∫ t in a..b, intSpherePhase4D dFt4 t) =
        ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), dFt3 t y φ := rfl
    rw [heq]; simpa [Z3] using hdiv0
  have hu2_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (U.u p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    U.cont_u.pow 2
  have hRHS4_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      (U.ut p.1 p.2.1 p.2.2.1 p.2.2.2 +
        τ * carlemanWeightQ p.1 * U.u p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    (U.cont_ut.add ((continuous_const.mul (hq_c.comp continuous_fst)).mul U.cont_u)).pow 2
  have hsub_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      (U.ut p.1 p.2.1 p.2.2.1 p.2.2.2 +
        τ * carlemanWeightQ p.1 * U.u p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 -
      dFt4 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    hRHS4_c.sub hdFt4_c
  have hmono :
      (∫ t in a..b, (τ ^ 2 / 4) * intSpherePhase4D (fun t y φ ψ => (U.u t y φ ψ) ^ 2) t) ≤
      ∫ t in a..b, intSpherePhase4D (fun t y φ ψ =>
        (U.ut t y φ ψ + τ * carlemanWeightQ t * U.u t y φ ψ) ^ 2 - dFt4 t y φ ψ) t := by
    apply integral_mono_on hab
      ((continuous_const.mul (continuous_intSpherePhase4D hu2_c)).intervalIntegrable _ _)
      ((continuous_intSpherePhase4D hsub_c).intervalIntegrable _ _)
    intro t ht
    change (τ ^ 2 / 4) * intSpherePhase4D (fun t y φ ψ => (U.u t y φ ψ) ^ 2) t ≤ _
    rw [← intSpherePhase4D_const_mul]
    refine intSpherePhase4D_mono (continuous_const.mul hu2_c) hsub_c fun y _ => ?_
    refine intPhiPsi4D_mono (continuous_const.mul hu2_c) hsub_c fun φ _ ψ _ => ?_
    exact (pointwise_radial_ode_carleman_scalar hτ (le_trans ht.2 hb0) (U.deriv_u_t t y φ ψ)).2
  rw [intervalIntegral.integral_const_mul] at hmono
  have hsub_eq : ∀ t : ℝ,
      intSpherePhase4D (fun t y φ ψ =>
        (U.ut t y φ ψ + τ * carlemanWeightQ t * U.u t y φ ψ) ^ 2 - dFt4 t y φ ψ) t =
      intSpherePhase4D (fun t y φ ψ =>
        (U.ut t y φ ψ + τ * carlemanWeightQ t * U.u t y φ ψ) ^ 2) t -
      intSpherePhase4D dFt4 t := fun t => by
    have hrew : (fun t' y φ ψ =>
        (U.ut t' y φ ψ + τ * carlemanWeightQ t' * U.u t' y φ ψ) ^ 2 - dFt4 t' y φ ψ) =
        fun t' y φ ψ =>
          (U.ut t' y φ ψ + τ * carlemanWeightQ t' * U.u t' y φ ψ) ^ 2 + (-1 : ℝ) * dFt4 t' y φ ψ := by
      ext; ring
    rw [hrew, intSpherePhase4D_add hRHS4_c (continuous_const.mul hdFt4_c),
        intSpherePhase4D_const_mul]
    ring
  simp_rw [hsub_eq] at hmono
  rw [intervalIntegral.integral_sub
        ((continuous_intSpherePhase4D hRHS4_c).intervalIntegrable _ _)
        ((continuous_intSpherePhase4D hdFt4_c).intervalIntegrable _ _),
      hdFt0, sub_zero] at hmono
  exact hmono
private lemma rpow_13_div_5_threshold_4d {A c τ : ℝ}
    (hc : 0 < c) (hτ1 : 1 ≤ τ) (hτ5 : (A / c) ^ 5 ≤ τ) :
    A * τ ^ 2 ≤ c * τ ^ (13 / 5 : ℝ) := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
  have hrhs_nn : 0 ≤ c * τ ^ (13 / 5 : ℝ) :=
    mul_nonneg hc.le (Real.rpow_nonneg hτ_pos.le _)
  have hrpow5 : (τ ^ (13 / 5 : ℝ)) ^ 5 = τ ^ 13 := by
    rw [← Real.rpow_natCast (τ ^ (13 / 5 : ℝ)) 5, ← Real.rpow_mul hτ_pos.le]
    norm_num
  have hτ_le_τ3 : τ ≤ τ ^ 3 := by nlinarith [sq_nonneg (τ - 1)]
  have hAc5 : A ^ 5 ≤ c ^ 5 * τ ^ 3 := by
    have hdiv : A ^ 5 / c ^ 5 ≤ τ ^ 3 := by
      rw [← div_pow]
      exact le_trans hτ5 hτ_le_τ3
    have hm := (div_le_iff₀ (pow_pos hc 5)).mp hdiv
    linarith
  have h5_le : (A * τ ^ 2) ^ 5 ≤ (c * τ ^ (13 / 5 : ℝ)) ^ 5 := by
    calc (A * τ ^ 2) ^ 5
        = A ^ 5 * τ ^ 10 := by ring
      _ ≤ (c ^ 5 * τ ^ 3) * τ ^ 10 :=
          mul_le_mul_of_nonneg_right hAc5 (pow_nonneg hτ_pos.le 10)
      _ = c ^ 5 * τ ^ 13 := by ring
      _ = c ^ 5 * (τ ^ (13 / 5 : ℝ)) ^ 5 := by rw [hrpow5]
      _ = (c * τ ^ (13 / 5 : ℝ)) ^ 5 := by ring
  by_contra hlt
  exact not_lt_of_ge h5_le (pow_lt_pow_left₀ (lt_of_not_ge hlt) hrhs_nn (by decide : 5 ≠ 0))

private lemma eq_zero_on_Icc_of_int_zero_4d {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hint : ∫ x in a..b, f x = 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  intro x₀ hx₀
  by_contra hne
  have hpos : 0 < f x₀ := lt_of_le_of_ne (hf_nn x₀ hx₀) (Ne.symm hne)
  rcases Metric.continuous_iff.mp hf_cont x₀ (f x₀ / 2) (by linarith) with ⟨δ, hδ_pos, hball⟩
  let c : ℝ := max a (x₀ - δ / 2)
  let d : ℝ := min b (x₀ + δ / 2)
  have hac : a ≤ c := le_max_left _ _
  have hdb : d ≤ b := min_le_left _ _
  have hcd : c < d := by
    dsimp [c, d]
    rw [lt_min_iff, max_lt_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [hx₀.2]⟩, ⟨by linarith [hx₀.1], by linarith⟩⟩
  have hint_f : ∀ u v : ℝ, IntervalIntegrable f volume u v :=
    fun u v => hf_cont.intervalIntegrable u v
  have hsplit :
      (∫ x in a..b, f x) =
        (∫ x in a..c, f x) + (∫ x in c..d, f x) + (∫ x in d..b, f x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_f a d) (hint_f d b),
        ← intervalIntegral.integral_add_adjacent_intervals (hint_f a c) (hint_f c d)]
  have h1 : 0 ≤ ∫ x in a..c, f x :=
    intervalIntegral.integral_nonneg hac fun x hx =>
      hf_nn x ⟨hx.1, le_trans hx.2 (le_trans hcd.le hdb)⟩
  have h3 : 0 ≤ ∫ x in d..b, f x :=
    intervalIntegral.integral_nonneg hdb fun x hx =>
      hf_nn x ⟨le_trans hac (le_trans hcd.le hx.1), hx.2⟩
  have h2 : (d - c) * (f x₀ / 2) ≤ ∫ x in c..d, f x := by
    have hconst : (d - c) * (f x₀ / 2) = ∫ _x in c..d, (f x₀ / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst]
    apply integral_mono_on hcd.le intervalIntegrable_const (hint_f c d)
    intro x hx
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have hc1 : x₀ - δ / 2 ≤ c := le_max_right _ _
      have hd1 : d ≤ x₀ + δ / 2 := min_le_right _ _
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hfd := hball x hdist
    rw [Real.dist_eq, abs_lt] at hfd
    linarith [hfd.1]
  have h2_pos : 0 < (d - c) * (f x₀ / 2) := mul_pos (by linarith) (by linarith)
  linarith

private lemma eq_zero_on_box_of_triple_int_sq_zero_4d {g : ℝ → ℝ → ℝ → ℝ}
    (hg_cont : Continuous fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2)
    (hint0 : (∫ y in (-1 : ℝ)..1,
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g y φ ψ) ^ 2) = 0) :
    ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi), g y φ ψ = 0 := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hg2_c : Continuous fun p : ℝ × ℝ × ℝ => (g p.1 p.2.1 p.2.2) ^ 2 := hg_cont.pow 2
  have h1 : Continuous (Function.uncurry fun q : ℝ × ℝ => fun ψ => (g q.1 q.2 ψ) ^ 2) :=
    hg2_c.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  let Fyp : ℝ → ℝ → ℝ := fun y φ => ∫ ψ in (0 : ℝ)..(2 * Real.pi), (g y φ ψ) ^ 2
  have hFyp_c : Continuous (Function.uncurry Fyp) :=
    continuous_parametric_intervalIntegral_of_continuous' h1 0 (2 * Real.pi)
  let Fy : ℝ → ℝ := fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), Fyp y φ
  have hFy_c : Continuous Fy :=
    continuous_parametric_intervalIntegral_of_continuous' hFyp_c 0 (2 * Real.pi)
  have hFyp_nn : ∀ y φ, 0 ≤ Fyp y φ := fun y φ =>
    intervalIntegral.integral_nonneg h2pi_pos.le fun _ _ => sq_nonneg _
  have hFy_nn : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ Fy y := fun y _ =>
    intervalIntegral.integral_nonneg h2pi_pos.le fun φ _ => hFyp_nn y φ
  have hFy0 := eq_zero_on_Icc_of_int_zero_4d (by norm_num : (-1 : ℝ) < 1) hFy_c hFy_nn hint0
  intro y hy φ hφ ψ hψ
  have hFyp_y_c : Continuous (fun z => Fyp y z) :=
    hFyp_c.comp (continuous_const.prodMk continuous_id)
  have hFyp0 := eq_zero_on_Icc_of_int_zero_4d h2pi_pos hFyp_y_c
    (fun z _ => hFyp_nn y z) (hFy0 y hy) φ hφ
  have hgs_c : Continuous (fun z => (g y φ z) ^ 2) :=
    hg2_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hsq0 := eq_zero_on_Icc_of_int_zero_4d h2pi_pos hgs_c
    (fun _ _ => sq_nonneg _) hFyp0 ψ hψ
  exact sq_eq_zero_iff.mp hsq0

private lemma subinterval_int_le_full_of_nonneg {a c d b : ℝ} {f : ℝ → ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hf_cont : Continuous f) (hf_nn : ∀ t ∈ Icc a b, 0 ≤ f t) :
    (∫ t in c..d, f t) ≤ ∫ t in a..b, f t := by
  have hi : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v => hf_cont.intervalIntegrable u v
  have hsp :
      (∫ t in a..b, f t) =
        (∫ t in a..c, f t) + (∫ t in c..d, f t) + (∫ t in d..b, f t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi a d) (hi d b),
        ← intervalIntegral.integral_add_adjacent_intervals (hi a c) (hi c d)]
  have h1 : 0 ≤ ∫ t in a..c, f t :=
    intervalIntegral.integral_nonneg hac fun t ht =>
      hf_nn t ⟨ht.1, le_trans ht.2 (le_trans hcd hdb)⟩
  have h3 : 0 ≤ ∫ t in d..b, f t :=
    intervalIntegral.integral_nonneg hdb fun t ht =>
      hf_nn t ⟨le_trans hac (le_trans hcd ht.1), ht.2⟩
  linarith only [hsp, h1, h3]

private lemma uncutoffVarSystemJetDensity4D_int_pieces {b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    {NW NU : ℕ}
    (W : Fin NW → UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (U : Fin NU → UncutoffTransportProfile4D) (t : ℝ) :
    let D_int := intSpherePhase4D (uncutoffVarSystemJetDensity4D W U) t
    0 ≤ D_int ∧
    (∑ j : Fin NU, intSpherePhase4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) t) +
      (∑ i : Fin NW, intSpherePhase4D (uncutoffVarWaveModeJet4D (W i)) t) = D_int ∧
    (∀ i : Fin NW,
      intSpherePhase4D (fun t y φ ψ => ((W i).w t y φ ψ) ^ 2) t ≤ D_int ∧
      intSpherePhase4D (fun t y φ ψ => (uncutoffVarWaveDt4D (W i) t y φ ψ) ^ 2) t ≤ D_int ∧
      intSpherePhase4D (uncutoffVarWaveModeJet4D (W i)) t ≤ D_int) ∧
    (∀ j : Fin NU,
      intSpherePhase4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) t ≤ D_int) := by
  intro D_int
  have hD_nn : 0 ≤ D_int :=
    intSpherePhase4D_nonneg fun _ _ _ _ _ _ => uncutoffVarSystemJetDensity4D_nonneg W U _ _ _ _
  have hU_c : ∀ j : Fin NU, Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      ((U j).u p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 := fun j => (U j).cont_u.pow 2
  have hW_c : ∀ i : Fin NW, Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      uncutoffVarWaveModeJet4D (W i) p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    fun i => continuous_uncutoffVarWaveModeJet4D (W i)
  have hsplit :
      (∑ j : Fin NU, intSpherePhase4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) t) +
        (∑ i : Fin NW, intSpherePhase4D (uncutoffVarWaveModeJet4D (W i)) t) = D_int := by
    dsimp [D_int]
    unfold uncutoffVarSystemJetDensity4D
    rw [intSpherePhase4D_add
          (continuous_finsetSum univ fun j _ => hU_c j)
          (continuous_finsetSum univ fun i _ => hW_c i),
        intSpherePhase4D_finsetSum hU_c,
        intSpherePhase4D_finsetSum hW_c]
  have hEU_nn : ∀ j : Fin NU,
      0 ≤ intSpherePhase4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) t := fun _ =>
    intSpherePhase4D_nonneg fun _ _ _ _ _ _ => sq_nonneg _
  have hDW_nn : ∀ i : Fin NW,
      0 ≤ intSpherePhase4D (uncutoffVarWaveModeJet4D (W i)) t := fun i =>
    intSpherePhase4D_nonneg fun _ _ _ _ _ _ => uncutoffVarWaveModeJet4D_nonneg (W i) _ _ _ _
  have hsumU_nn : 0 ≤ ∑ j : Fin NU, intSpherePhase4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) t :=
    Finset.sum_nonneg fun j _ => hEU_nn j
  have hsumW_nn : 0 ≤ ∑ i : Fin NW, intSpherePhase4D (uncutoffVarWaveModeJet4D (W i)) t :=
    Finset.sum_nonneg fun i _ => hDW_nn i
  refine ⟨hD_nn, hsplit, fun i => ?_, fun j => ?_⟩
  · have hi_le : intSpherePhase4D (uncutoffVarWaveModeJet4D (W i)) t ≤ D_int := by
      have hs := Finset.single_le_sum (fun k _ => hDW_nn k) (mem_univ i)
      linarith only [hs, hsumU_nn, hsplit]
    have hw_le : intSpherePhase4D (fun t y φ ψ => ((W i).w t y φ ψ) ^ 2) t ≤
        intSpherePhase4D (uncutoffVarWaveModeJet4D (W i)) t := by
      refine intSpherePhase4D_mono ((W i).cont_w.pow 2) (hW_c i) fun y _ => ?_
      refine intPhiPsi4D_mono ((W i).cont_w.pow 2) (hW_c i) fun φ _ ψ _ => ?_
      unfold uncutoffVarWaveModeJet4D
      have h1 : 0 ≤ (uncutoffVarWaveDt4D (W i) t y φ ψ) ^ 2 +
          C.Ω_rot ^ 2 * Real.exp (-2 * t) * ((W i).ws t y φ ψ) ^ 2 +
          ((W i).wy_norm t y φ ψ) ^ 2 + ((W i).wp_norm t y φ ψ) ^ 2 := by positivity
      linarith
    have hDt_le : intSpherePhase4D (fun t y φ ψ => (uncutoffVarWaveDt4D (W i) t y φ ψ) ^ 2) t ≤
        intSpherePhase4D (uncutoffVarWaveModeJet4D (W i)) t := by
      refine intSpherePhase4D_mono ((continuous_uncutoffVarWaveDt4D (W i)).pow 2) (hW_c i)
        fun y _ => ?_
      refine intPhiPsi4D_mono ((continuous_uncutoffVarWaveDt4D (W i)).pow 2) (hW_c i)
        fun φ _ ψ _ => ?_
      unfold uncutoffVarWaveModeJet4D
      have h1 : 0 ≤ ((W i).w t y φ ψ) ^ 2 +
          C.Ω_rot ^ 2 * Real.exp (-2 * t) * ((W i).ws t y φ ψ) ^ 2 +
          ((W i).wy_norm t y φ ψ) ^ 2 + ((W i).wp_norm t y φ ψ) ^ 2 := by positivity
      linarith
    exact ⟨le_trans hw_le hi_le, le_trans hDt_le hi_le, hi_le⟩
  · have hs := Finset.single_le_sum (fun l _ => hEU_nn l) (mem_univ j)
    linarith only [hs, hsumW_nn, hsplit]

private lemma single_varcoeff_wave_carleman_1d_4d {a b C_p τ : ℝ}
    {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C)
    (hab : a ≤ b) (hb0 : b ≤ 0) (hCp : 0 ≤ C_p)
    (hb_kv : Real.exp (b / 2) ≤ 1 / (1024 * C.K_var ^ 3))
    (hb_om : Real.exp (b / 2) ≤ |C.Ω_rot| / (1024 * (1 + |C.Ω_rot|) * (C.K₀ + C.K_var ^ 2)))
    (hτ_lin : 64 * (64 * (C_p + 1)) + 256 ≤ τ)
    (hτ_rot :
      ((2 * (64 * (C_p + 1)) + 16 * C_p + 4) +
       ((64 * (C_p + 1)) ^ 2 + 16 * C_p + 16)) * τ ^ 2 ≤
      (1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot * τ ^ (13 / 5 : ℝ)) :
    ((1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot * τ ^ (13 / 5 : ℝ)) *
        (∫ t in a..b, intSpherePhase4D (fun t y φ ψ => (S.v t y φ ψ) ^ 2) t) +
      (τ ^ 2 / 4) *
        (∫ t in a..b, intSpherePhase4D (fun t y φ ψ => (collarVarWaveDt4D S t y φ ψ) ^ 2) t) +
      (τ / 4) *
        (∫ t in a..b, intSpherePhase4D
          (fun t y φ ψ => C.Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vs t y φ ψ) ^ 2) t) +
      (C_p + 1) *
        (∫ t in a..b, intSpherePhase4D
          (fun t y φ ψ => (S.vy_norm t y φ ψ) ^ 2 + (S.vp_norm t y φ ψ) ^ 2) t) ≤
    4 * ∫ t in a..b, intSpherePhase4D
      (fun t y φ ψ => (conjugatedVarSpherePhaseWaveOp4D S τ t y φ ψ) ^ 2) t := by
  have hW4 := weighted_two_sided_varcoeff_sphere_phase_carleman_4d S
    (L_op := conjugatedVarSpherePhaseWaveOp4D S τ)
    (R_1 := fun _ _ _ _ => 0)
    (C_pert := C_p) (τ := τ)
    hab hb0 hCp (continuous_conjugatedVarSpherePhaseWaveOp4D S τ)
    hb_kv hb_om hτ_lin hτ_rot
    (fun _ _ _ _ _ _ _ _ => by simp)
    (fun _ _ _ _ _ _ _ _ => by rw [zero_pow (by decide)]; exact mul_nonneg hCp (by positivity))
  have hrhs_fold :
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (conjugatedVarSpherePhaseWaveOp4D S τ t y φ ψ) ^ 2) =
      ∫ t in a..b, intSpherePhase4D
        (fun t y φ ψ => (conjugatedVarSpherePhaseWaveOp4D S τ t y φ ψ) ^ 2) t :=
    intervalIntegral.integral_congr fun _ _ => rfl
  let c_r : ℝ := (1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot * τ ^ (13 / 5 : ℝ)
  let G4 : ℝ → ℝ → ℝ → ℝ → ℝ := fun t y φ ψ =>
    c_r * (S.v t y φ ψ) ^ 2 +
    (τ ^ 2 / 4) * (collarVarWaveDt4D S t y φ ψ) ^ 2 +
    (τ / 4) * C.Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vs t y φ ψ) ^ 2 +
    (C_p + 1) * (S.vy_norm t y φ ψ) ^ 2 +
    (C_p + 1) * (S.vp_norm t y φ ψ) ^ 2
  have hlhs_fold :
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          ((1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot * τ ^ (13 / 5 : ℝ) *
            (S.v t y φ ψ) ^ 2 +
           (τ ^ 2 / 4) * (collarVarWaveDt4D S t y φ ψ) ^ 2 +
           (τ / 4) * C.Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vs t y φ ψ) ^ 2 +
           (C_p + 1) * (S.vy_norm t y φ ψ) ^ 2 +
           (C_p + 1) * (S.vp_norm t y φ ψ) ^ 2)) =
      ∫ t in a..b, intSpherePhase4D G4 t :=
    intervalIntegral.integral_congr fun _ _ => rfl
  rw [hlhs_fold, hrhs_fold] at hW4
  have hexp_m2_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Real.exp (-2 * p.1) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  have fv_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (S.v p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    S.cont_v.pow 2
  have fDt_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      (collarVarWaveDt4D S p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    (continuous_collarVarWaveDt4D S).pow 2
  have frot_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      C.Ω_rot ^ 2 * Real.exp (-2 * p.1) * (S.vs p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    (continuous_const.mul hexp_m2_c).mul (S.cont_vs.pow 2)
  have fang_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      (S.vy_norm p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 + (S.vp_norm p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    (S.cont_vy_norm.pow 2).add (S.cont_vp_norm.pow 2)
  have c1 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => c_r * (S.v p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    continuous_const.mul fv_c
  have c2 : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      (τ ^ 2 / 4) * (collarVarWaveDt4D S p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    continuous_const.mul fDt_c
  have c3 : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      (τ / 4) * (C.Ω_rot ^ 2 * Real.exp (-2 * p.1) * (S.vs p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2) :=
    continuous_const.mul frot_c
  have c4 : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      (C_p + 1) * ((S.vy_norm p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 +
        (S.vp_norm p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2) :=
    continuous_const.mul fang_c
  have hG4_t : ∀ t : ℝ,
      intSpherePhase4D G4 t =
        c_r * intSpherePhase4D (fun t y φ ψ => (S.v t y φ ψ) ^ 2) t +
        (τ ^ 2 / 4) * intSpherePhase4D (fun t y φ ψ => (collarVarWaveDt4D S t y φ ψ) ^ 2) t +
        (τ / 4) * intSpherePhase4D
          (fun t y φ ψ => C.Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vs t y φ ψ) ^ 2) t +
        (C_p + 1) * intSpherePhase4D
          (fun t y φ ψ => (S.vy_norm t y φ ψ) ^ 2 + (S.vp_norm t y φ ψ) ^ 2) t := fun t => by
    have hrew : G4 = fun t' y φ ψ =>
        ((c_r * (S.v t' y φ ψ) ^ 2 + (τ ^ 2 / 4) * (collarVarWaveDt4D S t' y φ ψ) ^ 2) +
         (τ / 4) * (C.Ω_rot ^ 2 * Real.exp (-2 * t') * (S.vs t' y φ ψ) ^ 2)) +
        (C_p + 1) * ((S.vy_norm t' y φ ψ) ^ 2 + (S.vp_norm t' y φ ψ) ^ 2) := by
      ext; dsimp [G4]; ring
    rw [hrew,
        intSpherePhase4D_add ((c1.add c2).add c3) c4,
        intSpherePhase4D_add (c1.add c2) c3,
        intSpherePhase4D_add c1 c2,
        intSpherePhase4D_const_mul, intSpherePhase4D_const_mul,
        intSpherePhase4D_const_mul, intSpherePhase4D_const_mul]
  simp_rw [hG4_t] at hW4
  have i1 : IntervalIntegrable
      (fun t => c_r * intSpherePhase4D (fun t y φ ψ => (S.v t y φ ψ) ^ 2) t) volume a b :=
    (continuous_const.mul (continuous_intSpherePhase4D fv_c)).intervalIntegrable a b
  have i2 : IntervalIntegrable
      (fun t => (τ ^ 2 / 4) * intSpherePhase4D
        (fun t y φ ψ => (collarVarWaveDt4D S t y φ ψ) ^ 2) t) volume a b :=
    (continuous_const.mul (continuous_intSpherePhase4D fDt_c)).intervalIntegrable a b
  have i3 : IntervalIntegrable
      (fun t => (τ / 4) * intSpherePhase4D
        (fun t y φ ψ => C.Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vs t y φ ψ) ^ 2) t) volume a b :=
    (continuous_const.mul (continuous_intSpherePhase4D frot_c)).intervalIntegrable a b
  have i4 : IntervalIntegrable
      (fun t => (C_p + 1) * intSpherePhase4D
        (fun t y φ ψ => (S.vy_norm t y φ ψ) ^ 2 + (S.vp_norm t y φ ψ) ^ 2) t) volume a b :=
    (continuous_const.mul (continuous_intSpherePhase4D fang_c)).intervalIntegrable a b
  rw [intervalIntegral.integral_add ((i1.add i2).add i3) i4,
      intervalIntegral.integral_add (i1.add i2) i3,
      intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hW4
  exact hW4

private lemma wave_jet_interior_alg_pure
    {e2 w dt rot wy wp v v_root dt_c vs vy vp q τ : ℝ}
    (hq2 : q ^ 2 ≤ 1)
    (hv : v = e2 * w)
    (hdt_eq : e2 * dt = (dt_c + τ * q * v_root) ^ 2)
    (hv_sq : v = v_root ^ 2)
    (hrot : vs = e2 * rot)
    (hvy : vy = e2 * wy)
    (hvp : vp = e2 * wp) :
    e2 * (w + dt + rot + wy + wp) ≤
      (((1 + 2 * τ ^ 2) * v + 2 * dt_c ^ 2) + vs) + (vy + vp) := by
  have h1 : (dt_c + τ * q * v_root) ^ 2 ≤ 2 * dt_c ^ 2 + 2 * (τ * q * v_root) ^ 2 := by
    nlinarith [sq_nonneg (dt_c - τ * q * v_root)]
  have h2 : (τ * q * v_root) ^ 2 ≤ τ ^ 2 * v := by
    rw [hv_sq]
    have hm := mul_le_mul_of_nonneg_left hq2 (by positivity : 0 ≤ τ ^ 2 * v_root ^ 2)
    linarith [show (τ * q * v_root) ^ 2 = q ^ 2 * (τ ^ 2 * v_root ^ 2) by ring]
  linarith [h1, h2, hv, hdt_eq, hrot, hvy, hvp,
    show e2 * (w + dt + rot + wy + wp) =
      e2 * w + e2 * dt + e2 * rot + e2 * wy + e2 * wp by ring]

private lemma cutoff_varcoeff_wave_jet_interior_le_4d
    {a t₂ b τ t : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (ht2_b : t₂ < b) (hb0 : b ≤ 0) (ht : t ∈ Icc (a + 1) t₂) :
    let S := mkWeightedCutoffVarWaveProfile4D W a ht2_b τ
    Real.exp (-2 * τ * carlemanWeightPsi t) *
        intSpherePhase4D (uncutoffVarWaveModeJet4D W) t ≤
      (1 + 2 * τ ^ 2) * intSpherePhase4D (fun t y φ ψ => (S.v t y φ ψ) ^ 2) t +
      2 * intSpherePhase4D (fun t y φ ψ => (collarVarWaveDt4D S t y φ ψ) ^ 2) t +
      intSpherePhase4D
        (fun t y φ ψ => C.Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vs t y φ ψ) ^ 2) t +
      intSpherePhase4D
        (fun t y φ ψ => (S.vy_norm t y φ ψ) ^ 2 + (S.vp_norm t y φ ψ) ^ 2) t := by
  intro S
  have hpχ := twoSidedRadialCutoffC2_properties (a := a) ht2_b
  rcases hpχ.2.2.2.2.2.1 t ht with ⟨hχ1, hχ'0, _⟩
  have ht0 : t ≤ 0 := le_trans ht.2 (le_trans ht2_b.le hb0)
  have hq2_le : (carlemanWeightQ t) ^ 2 ≤ 1 := by
    nlinarith [carlemanWeightQ_ge_half ht0, carlemanWeightQ_le_one t]
  have hexp_sq : (Real.exp (-τ * carlemanWeightPsi t)) ^ 2 =
      Real.exp (-2 * τ * carlemanWeightPsi t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hPsi_c : Continuous carlemanWeightPsi := by unfold carlemanWeightPsi; fun_prop
  have hexp_m2_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Real.exp (-2 * p.1) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  have c1 : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      (1 + 2 * τ ^ 2) * (S.v p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    continuous_const.mul (S.cont_v.pow 2)
  have c2 : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      2 * (collarVarWaveDt4D S p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    continuous_const.mul ((continuous_collarVarWaveDt4D S).pow 2)
  have c3 : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      C.Ω_rot ^ 2 * Real.exp (-2 * p.1) * (S.vs p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    (continuous_const.mul hexp_m2_c).mul (S.cont_vs.pow 2)
  have c4 : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      (S.vy_norm p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 + (S.vp_norm p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    (S.cont_vy_norm.pow 2).add (S.cont_vp_norm.pow 2)
  let RHS4 : ℝ → ℝ → ℝ → ℝ → ℝ := fun t' y φ ψ =>
    (((1 + 2 * τ ^ 2) * (S.v t' y φ ψ) ^ 2 +
      2 * (collarVarWaveDt4D S t' y φ ψ) ^ 2) +
     (C.Ω_rot ^ 2 * Real.exp (-2 * t') * (S.vs t' y φ ψ) ^ 2)) +
    ((S.vy_norm t' y φ ψ) ^ 2 + (S.vp_norm t' y φ ψ) ^ 2)
  have hRHS4_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => RHS4 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    ((c1.add c2).add c3).add c4
  have hLHS4_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      Real.exp (-2 * τ * carlemanWeightPsi p.1) *
        uncutoffVarWaveModeJet4D W p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    ((Real.continuous_exp.comp (continuous_const.mul hPsi_c)).comp continuous_fst).mul
      (continuous_uncutoffVarWaveModeJet4D W)
  have hm : intSpherePhase4D (fun t' y φ ψ =>
      Real.exp (-2 * τ * carlemanWeightPsi t') * uncutoffVarWaveModeJet4D W t' y φ ψ) t ≤
      intSpherePhase4D RHS4 t := by
    refine intSpherePhase4D_mono hLHS4_c hRHS4_c fun y _ => ?_
    refine intPhiPsi4D_mono hLHS4_c hRHS4_c fun φ _ ψ _ => ?_
    have hv_eq : (S.v t y φ ψ) ^ 2 =
        Real.exp (-2 * τ * carlemanWeightPsi t) * (W.w t y φ ψ) ^ 2 := by
      dsimp [S]; rw [mkWeightedCutoffVarWaveProfile4D_v, hχ1, mul_one, mul_pow, hexp_sq]
    have hrot_eq : C.Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vs t y φ ψ) ^ 2 =
        Real.exp (-2 * τ * carlemanWeightPsi t) *
          (C.Ω_rot ^ 2 * Real.exp (-2 * t) * (W.ws t y φ ψ) ^ 2) := by
      dsimp [S]; rw [mkWeightedCutoffVarWaveProfile4D_vs, hχ1, mul_one, mul_pow, hexp_sq]; ring
    have hvy_eq : (S.vy_norm t y φ ψ) ^ 2 =
        Real.exp (-2 * τ * carlemanWeightPsi t) * (W.wy_norm t y φ ψ) ^ 2 := by
      dsimp [S]; rw [mkWeightedCutoffVarWaveProfile4D_vy_norm, hχ1, mul_one, mul_pow, hexp_sq]
    have hvp_eq : (S.vp_norm t y φ ψ) ^ 2 =
        Real.exp (-2 * τ * carlemanWeightPsi t) * (W.wp_norm t y φ ψ) ^ 2 := by
      dsimp [S]; rw [mkWeightedCutoffVarWaveProfile4D_vp_norm, hχ1, mul_one, mul_pow, hexp_sq]
    have hdt_eq : Real.exp (-2 * τ * carlemanWeightPsi t) * (uncutoffVarWaveDt4D W t y φ ψ) ^ 2 =
        (collarVarWaveDt4D S t y φ ψ + τ * carlemanWeightQ t * S.v t y φ ψ) ^ 2 := by
      dsimp [S]
      rw [(mkWeightedCutoffVarWaveProfile4D_conj_eq W a ht2_b τ t y φ ψ).1,
          hχ1, hχ'0, one_mul, zero_mul, add_zero, mul_pow, hexp_sq]
    exact wave_jet_interior_alg_pure (v_root := S.v t y φ ψ)
      hq2_le hv_eq hdt_eq rfl hrot_eq hvy_eq hvp_eq
  rw [intSpherePhase4D_mul_t] at hm
  have hrhs_eq : intSpherePhase4D RHS4 t =
      (1 + 2 * τ ^ 2) * intSpherePhase4D (fun t y φ ψ => (S.v t y φ ψ) ^ 2) t +
      2 * intSpherePhase4D (fun t y φ ψ => (collarVarWaveDt4D S t y φ ψ) ^ 2) t +
      intSpherePhase4D
        (fun t y φ ψ => C.Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vs t y φ ψ) ^ 2) t +
      intSpherePhase4D
        (fun t y φ ψ => (S.vy_norm t y φ ψ) ^ 2 + (S.vp_norm t y φ ψ) ^ 2) t := by
    dsimp [RHS4]
    rw [intSpherePhase4D_add ((c1.add c2).add c3) c4,
        intSpherePhase4D_add (c1.add c2) c3,
        intSpherePhase4D_add c1 c2,
        intSpherePhase4D_const_mul, intSpherePhase4D_const_mul]
  rwa [hrhs_eq] at hm

private lemma cutoff_varcoeff_wave_v_interior_eq_4d
    {a t₂ b τ t : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (ht2_b : t₂ < b) (ht : t ∈ Icc (a + 1) t₂) :
    intSpherePhase4D
      (fun t y φ ψ => ((mkWeightedCutoffVarWaveProfile4D W a ht2_b τ).v t y φ ψ) ^ 2) t =
    Real.exp (-2 * τ * carlemanWeightPsi t) *
      intSpherePhase4D (fun t y φ ψ => (W.w t y φ ψ) ^ 2) t := by
  rcases (twoSidedRadialCutoffC2_properties (a := a) ht2_b).2.2.2.2.2.1 t ht with ⟨hχ1, _, _⟩
  have hexp_sq : (Real.exp (-τ * carlemanWeightPsi t)) ^ 2 =
      Real.exp (-2 * τ * carlemanWeightPsi t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [← intSpherePhase4D_const_mul]
  unfold intSpherePhase4D intPhiPsi4D
  refine intervalIntegral.integral_congr fun y _ =>
    intervalIntegral.integral_congr fun φ _ =>
      intervalIntegral.integral_congr fun ψ _ => ?_
  dsimp only
  rw [mkWeightedCutoffVarWaveProfile4D_v, hχ1, mul_one, mul_pow, hexp_sq]

private lemma cutoff_varcoeff_wave_op_interior_eq_4d
    {a t₂ b τ t : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (ht2_b : t₂ < b) (ht : t ∈ Icc (a + 1) t₂) :
    intSpherePhase4D
      (fun t y φ ψ =>
        (conjugatedVarSpherePhaseWaveOp4D
          (mkWeightedCutoffVarWaveProfile4D W a ht2_b τ) τ t y φ ψ) ^ 2) t =
    Real.exp (-2 * τ * carlemanWeightPsi t) *
      intSpherePhase4D (fun t y φ ψ => (physicalVarSpherePhaseWaveOp4D W t y φ ψ) ^ 2) t := by
  rcases (twoSidedRadialCutoffC2_properties (a := a) ht2_b).2.2.2.2.2.1 t ht with
    ⟨hχ1, hχ'0, hχ''0⟩
  have hexp_sq : (Real.exp (-τ * carlemanWeightPsi t)) ^ 2 =
      Real.exp (-2 * τ * carlemanWeightPsi t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [← intSpherePhase4D_const_mul]
  unfold intSpherePhase4D intPhiPsi4D
  refine intervalIntegral.integral_congr fun y _ =>
    intervalIntegral.integral_congr fun φ _ =>
      intervalIntegral.integral_congr fun ψ _ => ?_
  dsimp only
  rw [(mkWeightedCutoffVarWaveProfile4D_conj_eq W a ht2_b τ t y φ ψ).2,
      hχ1, hχ'0, hχ''0]
  rw [← hexp_sq, ← mul_pow]; congr 1; ring

private lemma cutoff_transport_u_interior_eq_4d
    {a t₂ b τ t : ℝ} (U : UncutoffTransportProfile4D)
    (ht2_b : t₂ < b) (ht : t ∈ Icc (a + 1) t₂) :
    intSpherePhase4D
      (fun t y φ ψ => ((mkWeightedCutoffTransportProfile4D U a ht2_b τ).u t y φ ψ) ^ 2) t =
    Real.exp (-2 * τ * carlemanWeightPsi t) *
      intSpherePhase4D (fun t y φ ψ => (U.u t y φ ψ) ^ 2) t := by
  rcases (twoSidedRadialCutoffC2_properties (a := a) ht2_b).2.2.2.2.2.1 t ht with ⟨hχ1, _, _⟩
  have hexp_sq : (Real.exp (-τ * carlemanWeightPsi t)) ^ 2 =
      Real.exp (-2 * τ * carlemanWeightPsi t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [← intSpherePhase4D_const_mul]
  unfold intSpherePhase4D intPhiPsi4D
  refine intervalIntegral.integral_congr fun y _ =>
    intervalIntegral.integral_congr fun φ _ =>
      intervalIntegral.integral_congr fun ψ _ => ?_
  dsimp only
  rw [mkWeightedCutoffTransportProfile4D_u, hχ1, mul_one, mul_pow, hexp_sq]

private lemma cutoff_transport_op_interior_eq_4d
    {a t₂ b τ t : ℝ} (U : UncutoffTransportProfile4D)
    (ht2_b : t₂ < b) (ht : t ∈ Icc (a + 1) t₂) :
    intSpherePhase4D
      (fun t y φ ψ =>
        ((mkWeightedCutoffTransportProfile4D U a ht2_b τ).ut t y φ ψ +
          τ * carlemanWeightQ t *
            (mkWeightedCutoffTransportProfile4D U a ht2_b τ).u t y φ ψ) ^ 2) t =
    Real.exp (-2 * τ * carlemanWeightPsi t) *
      intSpherePhase4D (fun t y φ ψ => (U.ut t y φ ψ) ^ 2) t := by
  rcases (twoSidedRadialCutoffC2_properties (a := a) ht2_b).2.2.2.2.2.1 t ht with ⟨hχ1, hχ'0, _⟩
  have hexp_sq : (Real.exp (-τ * carlemanWeightPsi t)) ^ 2 =
      Real.exp (-2 * τ * carlemanWeightPsi t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [← intSpherePhase4D_const_mul]
  unfold intSpherePhase4D intPhiPsi4D
  refine intervalIntegral.integral_congr fun y _ =>
    intervalIntegral.integral_congr fun φ _ =>
      intervalIntegral.integral_congr fun ψ _ => ?_
  dsimp only
  rw [mkWeightedCutoffTransportProfile4D_conj_eq U a ht2_b τ t y φ ψ, hχ1, hχ'0]
  rw [one_mul, zero_mul, add_zero, mul_pow, hexp_sq]

private lemma cutoff_varcoeff_wave_op_global_le_4d
    {a t₂ b τ t : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (W : UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (ht2_b : t₂ < b) :
    let M_B1 : ℝ := (2 + 2 / (b - t₂)) ^ 2
    let M_B2 : ℝ := (16 + 8 / (b - t₂) + 16 / (b - t₂) ^ 2) ^ 2
    intSpherePhase4D
      (fun t y φ ψ =>
        (conjugatedVarSpherePhaseWaveOp4D
          (mkWeightedCutoffVarWaveProfile4D W a ht2_b τ) τ t y φ ψ) ^ 2) t ≤
    Real.exp (-2 * τ * carlemanWeightPsi t) *
      (3 * intSpherePhase4D
          (fun t y φ ψ => (physicalVarSpherePhaseWaveOp4D W t y φ ψ) ^ 2) t +
       (12 * M_B1) * intSpherePhase4D
          (fun t y φ ψ => (uncutoffVarWaveDt4D W t y φ ψ) ^ 2) t +
       (3 * M_B2) * intSpherePhase4D (fun t y φ ψ => (W.w t y φ ψ) ^ 2) t) := by
  intro M_B1 M_B2
  have hpχ := twoSidedRadialCutoffC2_properties (a := a) ht2_b
  have hbχ := hpχ.2.2.2.2.1 t
  have hdχ := hpχ.2.2.2.2.2.2 t
  have hχ2 : (twoSidedRadialCutoffC2 a t₂ b t) ^ 2 ≤ 1 := by nlinarith [hbχ.1, hbχ.2]
  have hχ'2 : (twoSidedRadialCutoffC2Deriv a t₂ b t) ^ 2 ≤ M_B1 := by
    dsimp [M_B1]; rw [← sq_abs (twoSidedRadialCutoffC2Deriv a t₂ b t)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdχ.1 2
  have hχ''2 : (twoSidedRadialCutoffC2Deriv2 a t₂ b t) ^ 2 ≤ M_B2 := by
    dsimp [M_B2]; rw [← sq_abs (twoSidedRadialCutoffC2Deriv2 a t₂ b t)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdχ.2 2
  have hexp_sq : (Real.exp (-τ * carlemanWeightPsi t)) ^ 2 =
      Real.exp (-2 * τ * carlemanWeightPsi t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hPsi_c : Continuous carlemanWeightPsi := by unfold carlemanWeightPsi; fun_prop
  have cP : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      3 * (physicalVarSpherePhaseWaveOp4D W p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    continuous_const.mul ((continuous_physicalVarSpherePhaseWaveOp4D W).pow 2)
  have cDt : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      (12 * M_B1) * (uncutoffVarWaveDt4D W p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    continuous_const.mul ((continuous_uncutoffVarWaveDt4D W).pow 2)
  have cw : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      (3 * M_B2) * (W.w p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    continuous_const.mul (W.cont_w.pow 2)
  let Q4 : ℝ → ℝ → ℝ → ℝ → ℝ := fun t' y φ ψ =>
    Real.exp (-2 * τ * carlemanWeightPsi t') *
      ((3 * (physicalVarSpherePhaseWaveOp4D W t' y φ ψ) ^ 2 +
        (12 * M_B1) * (uncutoffVarWaveDt4D W t' y φ ψ) ^ 2) +
       (3 * M_B2) * (W.w t' y φ ψ) ^ 2)
  have hQ4_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Q4 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    ((Real.continuous_exp.comp (continuous_const.mul hPsi_c)).comp continuous_fst).mul
      ((cP.add cDt).add cw)
  have hm : intSpherePhase4D
      (fun t y φ ψ =>
        (conjugatedVarSpherePhaseWaveOp4D
          (mkWeightedCutoffVarWaveProfile4D W a ht2_b τ) τ t y φ ψ) ^ 2) t ≤
      intSpherePhase4D Q4 t := by
    refine intSpherePhase4D_mono
      ((continuous_conjugatedVarSpherePhaseWaveOp4D
        (mkWeightedCutoffVarWaveProfile4D W a ht2_b τ) τ).pow 2)
      hQ4_c fun y _ => ?_
    refine intPhiPsi4D_mono
      ((continuous_conjugatedVarSpherePhaseWaveOp4D
        (mkWeightedCutoffVarWaveProfile4D W a ht2_b τ) τ).pow 2)
      hQ4_c fun φ _ ψ _ => ?_
    dsimp [Q4]
    rw [(mkWeightedCutoffVarWaveProfile4D_conj_eq W a ht2_b τ t y φ ψ).2, mul_pow, hexp_sq]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    set P0 := physicalVarSpherePhaseWaveOp4D W t y φ ψ
    set D0 := uncutoffVarWaveDt4D W t y φ ψ
    set w0 := W.w t y φ ψ
    set c0 := twoSidedRadialCutoffC2 a t₂ b t
    set c1 := twoSidedRadialCutoffC2Deriv a t₂ b t
    set c2 := twoSidedRadialCutoffC2Deriv2 a t₂ b t
    have h3sq : (c0 * P0 + 2 * c1 * D0 + c2 * w0) ^ 2 ≤
        3 * (c0 ^ 2 * P0 ^ 2) + 12 * (c1 ^ 2 * D0 ^ 2) + 3 * (c2 ^ 2 * w0 ^ 2) := by
      nlinarith [sq_nonneg (c0 * P0 - 2 * c1 * D0),
                 sq_nonneg (c0 * P0 - c2 * w0),
                 sq_nonneg (2 * c1 * D0 - c2 * w0)]
    have b1 : 3 * (c0 ^ 2 * P0 ^ 2) ≤ 3 * P0 ^ 2 := by nlinarith [hχ2, sq_nonneg P0]
    have b2 : 12 * (c1 ^ 2 * D0 ^ 2) ≤ (12 * M_B1) * D0 ^ 2 := by nlinarith [hχ'2, sq_nonneg D0]
    have b3 : 3 * (c2 ^ 2 * w0 ^ 2) ≤ (3 * M_B2) * w0 ^ 2 := by nlinarith [hχ''2, sq_nonneg w0]
    linarith only [h3sq, b1, b2, b3]
  have hQ4_eq : intSpherePhase4D Q4 t =
      Real.exp (-2 * τ * carlemanWeightPsi t) *
        (3 * intSpherePhase4D
            (fun t y φ ψ => (physicalVarSpherePhaseWaveOp4D W t y φ ψ) ^ 2) t +
         (12 * M_B1) * intSpherePhase4D
            (fun t y φ ψ => (uncutoffVarWaveDt4D W t y φ ψ) ^ 2) t +
         (3 * M_B2) * intSpherePhase4D (fun t y φ ψ => (W.w t y φ ψ) ^ 2) t) := by
    dsimp [Q4]
    rw [intSpherePhase4D_mul_t,
        intSpherePhase4D_add (cP.add cDt) cw,
        intSpherePhase4D_add cP cDt,
        intSpherePhase4D_const_mul, intSpherePhase4D_const_mul, intSpherePhase4D_const_mul]
  rwa [hQ4_eq] at hm

private lemma cutoff_transport_op_global_le_4d
    {a t₂ b τ t : ℝ} (U : UncutoffTransportProfile4D)
    (ht2_b : t₂ < b) :
    let M_B1 : ℝ := (2 + 2 / (b - t₂)) ^ 2
    intSpherePhase4D
      (fun t y φ ψ =>
        ((mkWeightedCutoffTransportProfile4D U a ht2_b τ).ut t y φ ψ +
          τ * carlemanWeightQ t *
            (mkWeightedCutoffTransportProfile4D U a ht2_b τ).u t y φ ψ) ^ 2) t ≤
    Real.exp (-2 * τ * carlemanWeightPsi t) *
      (2 * intSpherePhase4D (fun t y φ ψ => (U.ut t y φ ψ) ^ 2) t +
       (2 * M_B1) * intSpherePhase4D (fun t y φ ψ => (U.u t y φ ψ) ^ 2) t) := by
  intro M_B1
  have hpχ := twoSidedRadialCutoffC2_properties (a := a) ht2_b
  have hbχ := hpχ.2.2.2.2.1 t
  have hdχ := hpχ.2.2.2.2.2.2 t
  have hχ2 : (twoSidedRadialCutoffC2 a t₂ b t) ^ 2 ≤ 1 := by nlinarith [hbχ.1, hbχ.2]
  have hχ'2 : (twoSidedRadialCutoffC2Deriv a t₂ b t) ^ 2 ≤ M_B1 := by
    dsimp [M_B1]; rw [← sq_abs (twoSidedRadialCutoffC2Deriv a t₂ b t)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdχ.1 2
  have hexp_sq : (Real.exp (-τ * carlemanWeightPsi t)) ^ 2 =
      Real.exp (-2 * τ * carlemanWeightPsi t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hPsi_c : Continuous carlemanWeightPsi := by unfold carlemanWeightPsi; fun_prop
  have hq_c : Continuous carlemanWeightQ := by unfold carlemanWeightQ; fun_prop
  have cut_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => 2 * (U.ut p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    continuous_const.mul (U.cont_ut.pow 2)
  have cu_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      (2 * M_B1) * (U.u p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
    continuous_const.mul (U.cont_u.pow 2)
  let Q4U : ℝ → ℝ → ℝ → ℝ → ℝ := fun t' y φ ψ =>
    Real.exp (-2 * τ * carlemanWeightPsi t') *
      (2 * (U.ut t' y φ ψ) ^ 2 + (2 * M_B1) * (U.u t' y φ ψ) ^ 2)
  have hQ4U_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Q4U p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    ((Real.continuous_exp.comp (continuous_const.mul hPsi_c)).comp continuous_fst).mul
      (cut_c.add cu_c)
  let PU := mkWeightedCutoffTransportProfile4D U a ht2_b τ
  have hm : intSpherePhase4D
      (fun t y φ ψ => (PU.ut t y φ ψ + τ * carlemanWeightQ t * PU.u t y φ ψ) ^ 2) t ≤
      intSpherePhase4D Q4U t := by
    refine intSpherePhase4D_mono
      ((PU.cont_ut.add ((continuous_const.mul (hq_c.comp continuous_fst)).mul PU.cont_u)).pow 2)
      hQ4U_c fun y _ => ?_
    refine intPhiPsi4D_mono
      ((PU.cont_ut.add ((continuous_const.mul (hq_c.comp continuous_fst)).mul PU.cont_u)).pow 2)
      hQ4U_c fun φ _ ψ _ => ?_
    dsimp [PU, Q4U]
    rw [mkWeightedCutoffTransportProfile4D_conj_eq U a ht2_b τ t y φ ψ, mul_pow, hexp_sq]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    set ut0 := U.ut t y φ ψ
    set u0 := U.u t y φ ψ
    set c0 := twoSidedRadialCutoffC2 a t₂ b t
    set c1 := twoSidedRadialCutoffC2Deriv a t₂ b t
    have h2sq : (c0 * ut0 + c1 * u0) ^ 2 ≤ 2 * (c0 ^ 2 * ut0 ^ 2) + 2 * (c1 ^ 2 * u0 ^ 2) := by
      nlinarith [sq_nonneg (c0 * ut0 - c1 * u0)]
    have b1 : 2 * (c0 ^ 2 * ut0 ^ 2) ≤ 2 * ut0 ^ 2 := by nlinarith [hχ2, sq_nonneg ut0]
    have b2 : 2 * (c1 ^ 2 * u0 ^ 2) ≤ (2 * M_B1) * u0 ^ 2 := by nlinarith [hχ'2, sq_nonneg u0]
    linarith only [h2sq, b1, b2]
  have hQ4U_eq : intSpherePhase4D Q4U t =
      Real.exp (-2 * τ * carlemanWeightPsi t) *
        (2 * intSpherePhase4D (fun t y φ ψ => (U.ut t y φ ψ) ^ 2) t +
         (2 * M_B1) * intSpherePhase4D (fun t y φ ψ => (U.u t y φ ψ) ^ 2) t) := by
    dsimp [Q4U]
    rw [intSpherePhase4D_mul_t, intSpherePhase4D_add cut_c cu_c,
        intSpherePhase4D_const_mul, intSpherePhase4D_const_mul]
  rwa [hQ4U_eq] at hm

private lemma coupled_varcoeff_wave_transport_cutoff_step_4d
    {a t₀ t_star t₂ b : ℝ} {NW NU : ℕ}
    {C : VarCoeffSphereWaveCoeffs b}
    (W : Fin NW → UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (U : Fin NU → UncutoffTransportProfile4D)
    {C_WW C_WU C_UW τ C_tot : ℝ}
    (ha_t0 : a + 1 ≤ t₀) (ht0_ts : t₀ < t_star) (hts_t2 : t_star < t₂)
    (ht2_b : t₂ < b) (hb0 : b ≤ 0)
    (hCWW : 0 ≤ C_WW) (hCWU : 0 ≤ C_WU) (hCUW : 0 ≤ C_UW)
    (hb_kv : Real.exp (b / 2) ≤ 1 / (1024 * C.K_var ^ 3))
    (hb_om : Real.exp (b / 2) ≤ |C.Ω_rot| / (1024 * (1 + |C.Ω_rot|) * (C.K₀ + C.K_var ^ 2)))
    (hτ_lin : 64 * (64 * (16 * (NW : ℝ) * C_WW + 1)) + 256 ≤ τ)
    (hτ_rot2 :
      (2 * ((2 * (64 * (16 * (NW : ℝ) * C_WW + 1)) + 16 * (16 * (NW : ℝ) * C_WW) + 4) +
            ((64 * (16 * (NW : ℝ) * C_WW + 1)) ^ 2 + 16 * (16 * (NW : ℝ) * C_WW) + 16))) *
        τ ^ 2 ≤
      ((1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot) * τ ^ (13 / 5 : ℝ))
    (hτ_coup : 8 * (8 * ((NU : ℝ) + 1) * (C_UW + 1)) * (4 * (NW : ℝ) * C_WU + 1) ≤ τ)
    (h_wave_int_le : ∀ i : Fin NW, ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1,
      intPhiPsi4D (fun t y φ ψ => (physicalVarSpherePhaseWaveOp4D (W i) t y φ ψ) ^ 2) t y ≤
        C_WU * (∑ j : Fin NU, intPhiPsi4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) t y) +
        C_WW * (∑ k : Fin NW, intPhiPsi4D (uncutoffVarWaveModeJet4D (W k)) t y))
    (h_trans_int_le : ∀ j : Fin NU, ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1,
      intPhiPsi4D (fun t y φ ψ => ((U j).ut t y φ ψ) ^ 2) t y ≤
        C_UW * intPhiPsi4D (uncutoffVarSystemJetDensity4D W U) t y)
    (hC_tot :
      let M_scale : ℝ := 8 * ((NU : ℝ) + 1) * (C_UW + 1)
      let c_rot : ℝ := (1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot
      let c₀ : ℝ := min (c_rot / 2) (1 / (8 * M_scale))
      let M_B1 : ℝ := (2 + 2 / (b - t₂)) ^ 2
      let M_B2 : ℝ := (16 + 8 / (b - t₂) + 16 / (b - t₂) ^ 2) ^ 2
      let K_W_cut : ℝ := 3 * (C_WU + C_WW + 1) + 12 * M_B1 + 3 * M_B2
      let K_U_cut : ℝ := 2 * (C_UW + 1) + 2 * M_B1
      C_tot = (4 * (NW : ℝ) * K_W_cut + ((NU : ℝ) / M_scale) * K_U_cut) / c₀) :
    (∫ t in t₀..t_star,
      Real.exp (-2 * τ * carlemanWeightPsi t) *
        ((∑ i : Fin NW, intSpherePhase4D (fun t y φ ψ => ((W i).w t y φ ψ) ^ 2) t) +
         (∑ j : Fin NU, intSpherePhase4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) t))) ≤
      (1 + τ ^ 2) *
        (C_tot * ∫ t in t₂..b, intSpherePhase4D (uncutoffVarSystemJetDensity4D W U) t) *
        Real.exp (-2 * τ * carlemanWeightPsi t₂) +
      Real.exp (-2 * τ * carlemanWeightPsi a) *
        (C_tot * ∫ t in a..(a + 1), intSpherePhase4D (uncutoffVarSystemJetDensity4D W U) t) := by
  let M_scale : ℝ := 8 * ((NU : ℝ) + 1) * (C_UW + 1)
  let c_rot : ℝ := (1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot
  let c₀ : ℝ := min (c_rot / 2) (1 / (8 * M_scale))
  let M_B1 : ℝ := (2 + 2 / (b - t₂)) ^ 2
  let M_B2 : ℝ := (16 + 8 / (b - t₂) + 16 / (b - t₂) ^ 2) ^ 2
  let K_W_cut : ℝ := 3 * (C_WU + C_WW + 1) + 12 * M_B1 + 3 * M_B2
  let K_U_cut : ℝ := 2 * (C_UW + 1) + 2 * M_B1
  let D_int : ℝ → ℝ := intSpherePhase4D (uncutoffVarSystemJetDensity4D W U)
  let EW : Fin NW → ℝ → ℝ :=
    fun i => intSpherePhase4D (fun t y φ ψ => ((W i).w t y φ ψ) ^ 2)
  let EU : Fin NU → ℝ → ℝ :=
    fun j => intSpherePhase4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2)
  let DW : Fin NW → ℝ → ℝ :=
    fun i => intSpherePhase4D (uncutoffVarWaveModeJet4D (W i))
  let E : ℝ → ℝ := fun t => (∑ i : Fin NW, EW i t) + (∑ j : Fin NU, EU j t)
  have hC_tot_eq : C_tot = (4 * (NW : ℝ) * K_W_cut + ((NU : ℝ) / M_scale) * K_U_cut) / c₀ := hC_tot
  let C_p : ℝ := 16 * (NW : ℝ) * C_WW
  have hCp : 0 ≤ C_p := by dsimp [C_p]; positivity
  have ha_b : a ≤ b := by linarith
  have ha1_t2 : a + 1 ≤ t₂ := by linarith
  have hτ_ge8 : 8 ≤ τ := by
    have hnn : 0 ≤ 64 * (64 * C_p) := by positivity
    dsimp [C_p] at hnn; linarith only [hτ_lin, hnn]
  have hτ_ge1 : 1 ≤ τ := by linarith only [hτ_ge8]
  have hτ_pos : 0 < τ := by linarith only [hτ_ge8]
  have hM_pos : 0 < M_scale := by dsimp [M_scale]; positivity
  have hc_rot_pos : 0 < c_rot := by
    dsimp [c_rot]; exact mul_pos (by norm_num) (singularWaveCarlemanRotConst_pos C.hΩ)
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hKW_nn : 0 ≤ K_W_cut := by dsimp [K_W_cut, M_B1, M_B2]; positivity
  have hKU_nn : 0 ≤ K_U_cut := by dsimp [K_U_cut, M_B1]; positivity
  have hCtot_nn : 0 ≤ C_tot := by rw [hC_tot_eq]; positivity
  let gv : Fin NW → ℝ → ℝ := fun i =>
    intSpherePhase4D
      (fun t y φ ψ => ((mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ).v t y φ ψ) ^ 2)
  let gDt : Fin NW → ℝ → ℝ := fun i =>
    intSpherePhase4D
      (fun t y φ ψ =>
        (collarVarWaveDt4D (mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ) t y φ ψ) ^ 2)
  let grot : Fin NW → ℝ → ℝ := fun i =>
    intSpherePhase4D
      (fun t y φ ψ =>
        C.Ω_rot ^ 2 * Real.exp (-2 * t) *
          ((mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ).vs t y φ ψ) ^ 2)
  let gang : Fin NW → ℝ → ℝ := fun i =>
    intSpherePhase4D
      (fun t y φ ψ =>
        ((mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ).vy_norm t y φ ψ) ^ 2 +
        ((mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ).vp_norm t y φ ψ) ^ 2)
  let gLop : Fin NW → ℝ → ℝ := fun i =>
    intSpherePhase4D
      (fun t y φ ψ =>
        (conjugatedVarSpherePhaseWaveOp4D
          (mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ) τ t y φ ψ) ^ 2)
  let gu : Fin NU → ℝ → ℝ := fun j =>
    intSpherePhase4D
      (fun t y φ ψ => ((mkWeightedCutoffTransportProfile4D (U j) a ht2_b τ).u t y φ ψ) ^ 2)
  let gLut : Fin NU → ℝ → ℝ := fun j =>
    intSpherePhase4D
      (fun t y φ ψ =>
        ((mkWeightedCutoffTransportProfile4D (U j) a ht2_b τ).ut t y φ ψ +
          τ * carlemanWeightQ t *
            (mkWeightedCutoffTransportProfile4D (U j) a ht2_b τ).u t y φ ψ) ^ 2)
  have hEW_c : ∀ i, Continuous (EW i) :=
    fun i => continuous_intSpherePhase4D ((W i).cont_w.pow 2)
  have hEU_c : ∀ j, Continuous (EU j) :=
    fun j => continuous_intSpherePhase4D ((U j).cont_u.pow 2)
  have hDint_c : Continuous D_int :=
    continuous_intSpherePhase4D (continuous_uncutoffVarSystemJetDensity4D W U)
  have hexp_m2_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Real.exp (-2 * p.1) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  have hq_c : Continuous carlemanWeightQ := by unfold carlemanWeightQ; fun_prop
  have hgv_c : ∀ i, Continuous (gv i) := fun i =>
    continuous_intSpherePhase4D
      ((mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ).cont_v.pow 2)
  have hgDt_c : ∀ i, Continuous (gDt i) := fun i =>
    continuous_intSpherePhase4D
      ((continuous_collarVarWaveDt4D (mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ)).pow 2)
  have hgrot_c : ∀ i, Continuous (grot i) := fun i =>
    continuous_intSpherePhase4D
      ((continuous_const.mul hexp_m2_c).mul
        ((mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ).cont_vs.pow 2))
  have hgang_c : ∀ i, Continuous (gang i) := fun i =>
    continuous_intSpherePhase4D
      (((mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ).cont_vy_norm.pow 2).add
        ((mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ).cont_vp_norm.pow 2))
  have hgLop_c : ∀ i, Continuous (gLop i) := fun i =>
    continuous_intSpherePhase4D
      ((continuous_conjugatedVarSpherePhaseWaveOp4D
        (mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ) τ).pow 2)
  have hgu_c : ∀ j, Continuous (gu j) := fun j =>
    continuous_intSpherePhase4D
      ((mkWeightedCutoffTransportProfile4D (U j) a ht2_b τ).cont_u.pow 2)
  have hgLut_c : ∀ j, Continuous (gLut j) := fun j =>
    continuous_intSpherePhase4D
      (((mkWeightedCutoffTransportProfile4D (U j) a ht2_b τ).cont_ut.add
        ((continuous_const.mul (hq_c.comp continuous_fst)).mul
          (mkWeightedCutoffTransportProfile4D (U j) a ht2_b τ).cont_u)).pow 2)
  have hgv_nn : ∀ i t, 0 ≤ gv i t :=
    fun _ _ => intSpherePhase4D_nonneg fun _ _ _ _ _ _ => sq_nonneg _
  have hgDt_nn : ∀ i t, 0 ≤ gDt i t :=
    fun _ _ => intSpherePhase4D_nonneg fun _ _ _ _ _ _ => sq_nonneg _
  have hgrot_nn : ∀ i t, 0 ≤ grot i t :=
    fun _ _ => intSpherePhase4D_nonneg fun _ _ _ _ _ _ => by positivity
  have hgang_nn : ∀ i t, 0 ≤ gang i t :=
    fun _ _ => intSpherePhase4D_nonneg fun _ _ _ _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hgu_nn : ∀ j t, 0 ≤ gu j t :=
    fun _ _ => intSpherePhase4D_nonneg fun _ _ _ _ _ _ => sq_nonneg _
  have hEU_nn : ∀ j t, 0 ≤ EU j t :=
    fun _ _ => intSpherePhase4D_nonneg fun _ _ _ _ _ _ => sq_nonneg _
  have hDint_nn : ∀ t, 0 ≤ D_int t := fun t =>
    (uncutoffVarSystemJetDensity4D_int_pieces W U t).1
  let Iv : Fin NW → ℝ := fun i => ∫ t in a..b, gv i t
  let IDt : Fin NW → ℝ := fun i => ∫ t in a..b, gDt i t
  let Irot : Fin NW → ℝ := fun i => ∫ t in a..b, grot i t
  let Iang : Fin NW → ℝ := fun i => ∫ t in a..b, gang i t
  let ILop : Fin NW → ℝ := fun i => ∫ t in a..b, gLop i t
  let Iu : Fin NU → ℝ := fun j => ∫ t in a..b, gu j t
  let ILut : Fin NU → ℝ := fun j => ∫ t in a..b, gLut j t
  have hIv_nn : 0 ≤ ∑ i, Iv i :=
    Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg ha_b fun t _ => hgv_nn i t
  have hIDt_nn : 0 ≤ ∑ i, IDt i :=
    Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg ha_b fun t _ => hgDt_nn i t
  have hIrot_nn : 0 ≤ ∑ i, Irot i :=
    Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg ha_b fun t _ => hgrot_nn i t
  have hIang_nn : 0 ≤ ∑ i, Iang i :=
    Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg ha_b fun t _ => hgang_nn i t
  have hIu_nn : 0 ≤ ∑ j, Iu j :=
    Finset.sum_nonneg fun j _ => intervalIntegral.integral_nonneg ha_b fun t _ => hgu_nn j t
  -- 1. Summed wave and transport Carleman inequalities
  have hτ_rot1 :
      ((2 * (64 * (C_p + 1)) + 16 * C_p + 4) +
       ((64 * (C_p + 1)) ^ 2 + 16 * C_p + 16)) * τ ^ 2 ≤
      (1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot * τ ^ (13 / 5 : ℝ) := by
    have hnn : 0 ≤ ((2 * (64 * (C_p + 1)) + 16 * C_p + 4) +
        ((64 * (C_p + 1)) ^ 2 + 16 * C_p + 16)) * τ ^ 2 := by positivity
    dsimp [C_p] at hnn ⊢
    linarith only [hτ_rot2, hnn]
  have hWave_sum :
      c_rot * τ ^ (13 / 5 : ℝ) * (∑ i, Iv i) +
        (τ ^ 2 / 4) * (∑ i, IDt i) +
        (τ / 4) * (∑ i, Irot i) +
        (C_p + 1) * (∑ i, Iang i) ≤
      4 * (∑ i, ILop i) := by
    have hs := Finset.sum_le_sum (s := (univ : Finset (Fin NW))) fun i _ =>
      single_varcoeff_wave_carleman_1d_4d
        (mkWeightedCutoffVarWaveProfile4D (W i) a ht2_b τ)
        ha_b hb0 hCp hb_kv hb_om hτ_lin hτ_rot1
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    exact hs
  have hTrans_sum : (τ ^ 2 / 4) * (∑ j, Iu j) ≤ ∑ j, ILut j := by
    have hs := Finset.sum_le_sum (s := (univ : Finset (Fin NU))) fun j _ =>
      weighted_radial_ode_carleman_4d
        (mkWeightedCutoffTransportProfile4D (U j) a ht2_b τ) ha_b hb0 hτ_pos
    rwa [← Finset.mul_sum] at hs
  -- 2. Physical PDE bounds integrated over y ∈ [-1, 1] for all t ≤ b
  have cont_y_intPhiPsi : ∀ {F : ℝ → ℝ → ℝ → ℝ → ℝ},
      (Continuous fun p : ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2) →
      ∀ t : ℝ, Continuous fun y : ℝ => intPhiPsi4D F t y := fun hF t =>
    (continuous_intPhiPsi4D hF).comp (continuous_const.prodMk continuous_id)
  have hP_wave_t : ∀ i : Fin NW, ∀ t ≤ b,
      intSpherePhase4D (fun t y φ ψ => (physicalVarSpherePhaseWaveOp4D (W i) t y φ ψ) ^ 2) t ≤
        C_WU * (∑ j, EU j t) + C_WW * (∑ k, DW k t) := by
    intro i t ht
    have hPop2_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
        (physicalVarSpherePhaseWaveOp4D (W i) p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 :=
      (continuous_physicalVarSpherePhaseWaveOp4D (W i)).pow 2
    have hU2_c : ∀ j : Fin NU, Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
        ((U j).u p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 := fun j => (U j).cont_u.pow 2
    have hL_y := cont_y_intPhiPsi
      (F := fun t y φ ψ => (physicalVarSpherePhaseWaveOp4D (W i) t y φ ψ) ^ 2) hPop2_c t
    have hR_y : Continuous fun y =>
        C_WU * (∑ j : Fin NU, intPhiPsi4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) t y) +
        C_WW * (∑ k : Fin NW, intPhiPsi4D (uncutoffVarWaveModeJet4D (W k)) t y) :=
      (continuous_const.mul (continuous_finsetSum univ fun j _ =>
        cont_y_intPhiPsi (F := fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) (hU2_c j) t)).add
      (continuous_const.mul (continuous_finsetSum univ fun k _ =>
        cont_y_intPhiPsi (continuous_uncutoffVarWaveModeJet4D (W k)) t))
    have hle_icc := le_on_Icc_of_le_on_Ioo_continuous hL_y hR_y (h_wave_int_le i t ht)
    have hm := integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (hL_y.intervalIntegrable (μ := volume) _ _) (hR_y.intervalIntegrable (μ := volume) _ _) hle_icc
    have hrhs_eq :
        (∫ y in (-1 : ℝ)..1,
          (C_WU * (∑ j : Fin NU, intPhiPsi4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) t y) +
           C_WW * (∑ k : Fin NW, intPhiPsi4D (uncutoffVarWaveModeJet4D (W k)) t y))) =
        C_WU * (∑ j, EU j t) + C_WW * (∑ k, DW k t) := by
      have cU_y : ∀ j : Fin NU, Continuous fun y =>
          intPhiPsi4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) t y := fun j =>
        cont_y_intPhiPsi (F := fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) (hU2_c j) t
      have cW_y : ∀ k : Fin NW, Continuous fun y =>
          intPhiPsi4D (uncutoffVarWaveModeJet4D (W k)) t y := fun k =>
        cont_y_intPhiPsi (continuous_uncutoffVarWaveModeJet4D (W k)) t
      have iU_y : IntervalIntegrable
          (fun y => C_WU * (∑ j : Fin NU,
            intPhiPsi4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) t y)) volume (-1) 1 :=
        (continuous_const.mul (continuous_finsetSum univ fun j _ => cU_y j)).intervalIntegrable
          (-1) 1
      have iW_y : IntervalIntegrable
          (fun y => C_WW * (∑ k : Fin NW,
            intPhiPsi4D (uncutoffVarWaveModeJet4D (W k)) t y)) volume (-1) 1 :=
        (continuous_const.mul (continuous_finsetSum univ fun k _ => cW_y k)).intervalIntegrable
          (-1) 1
      rw [intervalIntegral.integral_add iU_y iW_y,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum (fun j _ => (cU_y j).intervalIntegrable (-1) 1),
          intervalIntegral.integral_finsetSum (fun k _ => (cW_y k).intervalIntegrable (-1) 1)]
      rfl
    rwa [hrhs_eq] at hm
  have hP_trans_t : ∀ j : Fin NU, ∀ t ≤ b,
      intSpherePhase4D (fun t y φ ψ => ((U j).ut t y φ ψ) ^ 2) t ≤ C_UW * D_int t := by
    intro j t ht
    have hUt2_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
        ((U j).ut p.1 p.2.1 p.2.2.1 p.2.2.2) ^ 2 := (U j).cont_ut.pow 2
    have hL_y := cont_y_intPhiPsi
      (F := fun t y φ ψ => ((U j).ut t y φ ψ) ^ 2) hUt2_c t
    have hR_y : Continuous fun y =>
        C_UW * intPhiPsi4D (uncutoffVarSystemJetDensity4D W U) t y :=
      continuous_const.mul (cont_y_intPhiPsi (continuous_uncutoffVarSystemJetDensity4D W U) t)
    have hle_icc := le_on_Icc_of_le_on_Ioo_continuous hL_y hR_y (h_trans_int_le j t ht)
    have hm := integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (hL_y.intervalIntegrable (μ := volume) _ _) (hR_y.intervalIntegrable (μ := volume) _ _) hle_icc
    rwa [intervalIntegral.integral_const_mul] at hm
  -- 3. Cutoff and interior bounds in 1D t
  let E_exp2 : ℝ → ℝ := fun t => Real.exp (-2 * τ * carlemanWeightPsi t)
  have hPsi_c : Continuous carlemanWeightPsi := by unfold carlemanWeightPsi; fun_prop
  have hEexp2_c : Continuous E_exp2 := Real.continuous_exp.comp (continuous_const.mul hPsi_c)
  have hgLop_cut_le : ∀ i : Fin NW, ∀ t ≤ b,
      gLop i t ≤ K_W_cut * (E_exp2 t * D_int t) := by
    intro i t ht
    have hm := cutoff_varcoeff_wave_op_global_le_4d (a := a) (τ := τ) (t := t) (W i) ht2_b
    rcases uncutoffVarSystemJetDensity4D_int_pieces W U t with ⟨hD_nn, hD_split, hW_pc, _⟩
    have hP_ub :
        intSpherePhase4D
          (fun t' y φ ψ => (physicalVarSpherePhaseWaveOp4D (W i) t' y φ ψ) ^ 2) t ≤
        (C_WU + C_WW + 1) * D_int t := by
      have hp := hP_wave_t i t ht
      have hsumU_nn : 0 ≤ ∑ j, EU j t := Finset.sum_nonneg fun j _ => hEU_nn j t
      have hsumW_nn : 0 ≤ ∑ k, DW k t := Finset.sum_nonneg fun k _ =>
        intSpherePhase4D_nonneg fun _ _ _ _ _ _ => uncutoffVarWaveModeJet4D_nonneg (W k) _ _ _ _
      have hmU := mul_le_mul_of_nonneg_left (by linarith only [hD_split, hsumW_nn] :
        ∑ j, EU j t ≤ D_int t) hCWU
      have hmW := mul_le_mul_of_nonneg_left (by linarith only [hD_split, hsumU_nn] :
        ∑ k, DW k t ≤ D_int t) hCWW
      linarith only [hp, hmU, hmW, hD_nn]
    have hB1_nn : 0 ≤ 12 * M_B1 := by dsimp [M_B1]; positivity
    have hB2_nn : 0 ≤ 3 * M_B2 := by dsimp [M_B2]; positivity
    have m1 := mul_le_mul_of_nonneg_left hP_ub (by norm_num : (0 : ℝ) ≤ 3)
    have m2 := mul_le_mul_of_nonneg_left (hW_pc i).2.1 hB1_nn
    have m3 := mul_le_mul_of_nonneg_left (hW_pc i).1 hB2_nn
    have hinner :
        3 * intSpherePhase4D
            (fun t' y φ ψ => (physicalVarSpherePhaseWaveOp4D (W i) t' y φ ψ) ^ 2) t +
          (12 * M_B1) * intSpherePhase4D
            (fun t' y φ ψ => (uncutoffVarWaveDt4D (W i) t' y φ ψ) ^ 2) t +
          (3 * M_B2) * EW i t ≤
        K_W_cut * D_int t := by
      dsimp [K_W_cut, EW]; linarith only [m1, m2, m3]
    have hm_exp := mul_le_mul_of_nonneg_left hinner (Real.exp_pos (-2 * τ * carlemanWeightPsi t)).le
    dsimp [gLop, E_exp2, M_B1, M_B2] at hm hm_exp ⊢
    linarith only [hm, hm_exp,
      show Real.exp (-2 * τ * carlemanWeightPsi t) * (K_W_cut * D_int t) =
        K_W_cut * (Real.exp (-2 * τ * carlemanWeightPsi t) * D_int t) by ring]
  have hgLut_cut_le : ∀ j : Fin NU, ∀ t ≤ b,
      gLut j t ≤ K_U_cut * (E_exp2 t * D_int t) := by
    intro j t ht
    have hm := cutoff_transport_op_global_le_4d (a := a) (τ := τ) (t := t) (U j) ht2_b
    rcases uncutoffVarSystemJetDensity4D_int_pieces W U t with ⟨hD_nn, _, _, hU_pc⟩
    have hB1_nn : 0 ≤ 2 * M_B1 := by dsimp [M_B1]; positivity
    have m1 := mul_le_mul_of_nonneg_left (hP_trans_t j t ht) (by norm_num : (0 : ℝ) ≤ 2)
    have m2 := mul_le_mul_of_nonneg_left (hU_pc j) hB1_nn
    have hinner :
        2 * intSpherePhase4D (fun t' y φ ψ => ((U j).ut t' y φ ψ) ^ 2) t +
          (2 * M_B1) * EU j t ≤ K_U_cut * D_int t := by
      dsimp [K_U_cut, EU]; linarith only [m1, m2, hD_nn]
    have hm_exp := mul_le_mul_of_nonneg_left hinner (Real.exp_pos (-2 * τ * carlemanWeightPsi t)).le
    dsimp [gLut, E_exp2, M_B1] at hm hm_exp ⊢
    linarith only [hm, hm_exp,
      show Real.exp (-2 * τ * carlemanWeightPsi t) * (K_U_cut * D_int t) =
        K_U_cut * (Real.exp (-2 * τ * carlemanWeightPsi t) * D_int t) by ring]
  let gW_mode : Fin NW → ℝ → ℝ := fun k t =>
    (1 + 2 * τ ^ 2) * gv k t + 2 * gDt k t + grot k t + gang k t
  have hgW_mode_c : ∀ k, Continuous (gW_mode k) := fun k =>
    (((continuous_const.mul (hgv_c k)).add (continuous_const.mul (hgDt_c k))).add
      (hgrot_c k)).add (hgang_c k)
  have hgW_mode_nn : ∀ k t, 0 ≤ gW_mode k t := fun k t => by
    dsimp [gW_mode]
    have h1 := hgv_nn k t; have h2 := hgDt_nn k t
    have h3 := hgrot_nn k t; have h4 := hgang_nn k t
    positivity
  have hgW_mode_int_ab : ∀ k : Fin NW,
      (∫ t in a..b, gW_mode k t) =
        (1 + 2 * τ ^ 2) * Iv k + 2 * IDt k + Irot k + Iang k := fun k => by
    dsimp [gW_mode]
    have i1 : IntervalIntegrable (fun t => (1 + 2 * τ ^ 2) * gv k t) volume a b :=
      (continuous_const.mul (hgv_c k)).intervalIntegrable a b
    have i2 : IntervalIntegrable (fun t => 2 * gDt k t) volume a b :=
      (continuous_const.mul (hgDt_c k)).intervalIntegrable a b
    have i3 : IntervalIntegrable (grot k) volume a b := (hgrot_c k).intervalIntegrable a b
    have i4 : IntervalIntegrable (gang k) volume a b := (hgang_c k).intervalIntegrable a b
    rw [intervalIntegral.integral_add ((i1.add i2).add i3) i4,
        intervalIntegral.integral_add (i1.add i2) i3,
        intervalIntegral.integral_add i1 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hILop_int : ∀ i : Fin NW,
      (∫ t in (a + 1)..t₂, gLop i t) ≤
        C_WU * (∑ j, Iu j) +
        C_WW * ((1 + 2 * τ ^ 2) * (∑ k, Iv k) + 2 * (∑ k, IDt k) +
          (∑ k, Irot k) + (∑ k, Iang k)) := by
    intro i
    let rhs_t : ℝ → ℝ := fun t => C_WU * (∑ j, gu j t) + C_WW * (∑ k, gW_mode k t)
    have hrhs_c : Continuous rhs_t :=
      (continuous_const.mul (continuous_finsetSum univ fun j _ => hgu_c j)).add
        (continuous_const.mul (continuous_finsetSum univ fun k _ => hgW_mode_c k))
    have hrhs_nn : ∀ t, 0 ≤ rhs_t t := fun t =>
      add_nonneg (mul_nonneg hCWU (Finset.sum_nonneg fun j _ => hgu_nn j t))
        (mul_nonneg hCWW (Finset.sum_nonneg fun k _ => hgW_mode_nn k t))
    have hpt : ∀ t ∈ Icc (a + 1) t₂, gLop i t ≤ rhs_t t := by
      intro t ht
      have hLop_eq : gLop i t =
          E_exp2 t * intSpherePhase4D
            (fun t' y φ ψ => (physicalVarSpherePhaseWaveOp4D (W i) t' y φ ψ) ^ 2) t :=
        cutoff_varcoeff_wave_op_interior_eq_4d (W i) ht2_b ht
      rw [hLop_eq]
      have hE_nn_pt : 0 ≤ E_exp2 t := (Real.exp_pos (-2 * τ * carlemanWeightPsi t)).le
      have hp := mul_le_mul_of_nonneg_left (hP_wave_t i t (le_trans ht.2 ht2_b.le)) hE_nn_pt
      have hU_eq : E_exp2 t * (∑ j, EU j t) = ∑ j, gu j t := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ =>
          (cutoff_transport_u_interior_eq_4d (U j) ht2_b ht).symm
      have hW_le : E_exp2 t * (∑ k, DW k t) ≤ ∑ k, gW_mode k t := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ =>
          cutoff_varcoeff_wave_jet_interior_le_4d (W k) ht2_b hb0 ht
      calc E_exp2 t * intSpherePhase4D
              (fun t' y φ ψ => (physicalVarSpherePhaseWaveOp4D (W i) t' y φ ψ) ^ 2) t
          ≤ E_exp2 t * (C_WU * (∑ j, EU j t) + C_WW * (∑ k, DW k t)) := hp
        _ = C_WU * (E_exp2 t * (∑ j, EU j t)) + C_WW * (E_exp2 t * (∑ k, DW k t)) := by ring
        _ = C_WU * (∑ j, gu j t) + C_WW * (E_exp2 t * (∑ k, DW k t)) := by rw [hU_eq]
        _ ≤ C_WU * (∑ j, gu j t) + C_WW * (∑ k, gW_mode k t) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hW_le hCWW)
    have h1 := integral_mono_on ha1_t2 ((hgLop_c i).intervalIntegrable (μ := volume) _ _)
      (hrhs_c.intervalIntegrable (μ := volume) _ _) hpt
    have h2 := subinterval_int_le_full_of_nonneg (by linarith : a ≤ a + 1) ha1_t2 ht2_b.le
      hrhs_c (fun t _ => hrhs_nn t)
    have h3 : (∫ t in a..b, rhs_t t) =
        C_WU * (∑ j, Iu j) +
        C_WW * ((1 + 2 * τ ^ 2) * (∑ k, Iv k) + 2 * (∑ k, IDt k) +
          (∑ k, Irot k) + (∑ k, Iang k)) := by
      dsimp [rhs_t]
      have igu_sum : IntervalIntegrable (fun t => C_WU * (∑ j, gu j t)) volume a b :=
        (continuous_const.mul (continuous_finsetSum univ fun j _ => hgu_c j)).intervalIntegrable a b
      have igW_sum : IntervalIntegrable (fun t => C_WW * (∑ k, gW_mode k t)) volume a b :=
        (continuous_const.mul (continuous_finsetSum univ fun k _ => hgW_mode_c k)).intervalIntegrable a b
      rw [intervalIntegral.integral_add igu_sum igW_sum,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum (fun j _ => (hgu_c j).intervalIntegrable a b),
          intervalIntegral.integral_finsetSum (fun k _ => (hgW_mode_c k).intervalIntegrable a b)]
      simp_rw [hgW_mode_int_ab, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    exact (h1.trans h2).trans_eq h3
  have hILut_int : ∀ j : Fin NU,
      (∫ t in (a + 1)..t₂, gLut j t) ≤
        C_UW * ((∑ l, Iu l) + (1 + 2 * τ ^ 2) * (∑ k, Iv k) + 2 * (∑ k, IDt k) +
          (∑ k, Irot k) + (∑ k, Iang k)) := by
    intro j
    let rhs_t : ℝ → ℝ := fun t => C_UW * ((∑ l, gu l t) + (∑ k, gW_mode k t))
    have hrhs_c : Continuous rhs_t :=
      continuous_const.mul ((continuous_finsetSum univ fun l _ => hgu_c l).add
        (continuous_finsetSum univ fun k _ => hgW_mode_c k))
    have hrhs_nn : ∀ t, 0 ≤ rhs_t t := fun t =>
      mul_nonneg hCUW (add_nonneg (Finset.sum_nonneg fun l _ => hgu_nn l t)
        (Finset.sum_nonneg fun k _ => hgW_mode_nn k t))
    have hpt : ∀ t ∈ Icc (a + 1) t₂, gLut j t ≤ rhs_t t := by
      intro t ht
      have hLut_eq : gLut j t =
          E_exp2 t * intSpherePhase4D (fun t' y φ ψ => ((U j).ut t' y φ ψ) ^ 2) t :=
        cutoff_transport_op_interior_eq_4d (U j) ht2_b ht
      rw [hLut_eq]
      have hE_nn_pt : 0 ≤ E_exp2 t := (Real.exp_pos (-2 * τ * carlemanWeightPsi t)).le
      have hp := mul_le_mul_of_nonneg_left (hP_trans_t j t (le_trans ht.2 ht2_b.le)) hE_nn_pt
      have hD_split : (∑ l, EU l t) + (∑ k, DW k t) = D_int t :=
        (uncutoffVarSystemJetDensity4D_int_pieces W U t).2.1
      have hU_eq : E_exp2 t * (∑ l, EU l t) = ∑ l, gu l t := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ =>
          (cutoff_transport_u_interior_eq_4d (U l) ht2_b ht).symm
      have hW_le : E_exp2 t * (∑ k, DW k t) ≤ ∑ k, gW_mode k t := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ =>
          cutoff_varcoeff_wave_jet_interior_le_4d (W k) ht2_b hb0 ht
      have hD_le : E_exp2 t * D_int t ≤ (∑ l, gu l t) + (∑ k, gW_mode k t) := by
        rw [← hD_split, mul_add, hU_eq]
        exact add_le_add le_rfl hW_le
      calc E_exp2 t * intSpherePhase4D (fun t' y φ ψ => ((U j).ut t' y φ ψ) ^ 2) t
          ≤ E_exp2 t * (C_UW * D_int t) := hp
        _ = C_UW * (E_exp2 t * D_int t) := by ring
        _ ≤ C_UW * ((∑ l, gu l t) + (∑ k, gW_mode k t)) :=
              mul_le_mul_of_nonneg_left hD_le hCUW
    have h1 := integral_mono_on ha1_t2 ((hgLut_c j).intervalIntegrable (μ := volume) _ _)
      (hrhs_c.intervalIntegrable (μ := volume) _ _) hpt
    have h2 := subinterval_int_le_full_of_nonneg (by linarith : a ≤ a + 1) ha1_t2 ht2_b.le
      hrhs_c (fun t _ => hrhs_nn t)
    have h3 : (∫ t in a..b, rhs_t t) =
        C_UW * ((∑ l, Iu l) + (1 + 2 * τ ^ 2) * (∑ k, Iv k) + 2 * (∑ k, IDt k) +
          (∑ k, Irot k) + (∑ k, Iang k)) := by
      dsimp [rhs_t]
      have igu_sum : IntervalIntegrable (fun t => ∑ l, gu l t) volume a b :=
        (continuous_finsetSum univ fun l _ => hgu_c l).intervalIntegrable a b
      have igW_sum : IntervalIntegrable (fun t => ∑ k, gW_mode k t) volume a b :=
        (continuous_finsetSum univ fun k _ => hgW_mode_c k).intervalIntegrable a b
      rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add igu_sum igW_sum,
          intervalIntegral.integral_finsetSum (fun l _ => (hgu_c l).intervalIntegrable a b),
          intervalIntegral.integral_finsetSum (fun k _ => (hgW_mode_c k).intervalIntegrable a b)]
      simp_rw [hgW_mode_int_ab, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp only [Iu]; ring
    exact (h1.trans h2).trans_eq h3
  -- 4. Split [a, b] into [a, a + 1] + [a + 1, t₂] + [t₂, b] and combine
  let g_ed : ℝ → ℝ := fun t => E_exp2 t * D_int t
  have hged_c : Continuous g_ed := hEexp2_c.mul hDint_c
  let J_cut : ℝ := (∫ t in a..(a + 1), g_ed t) + (∫ t in t₂..b, g_ed t)
  have hJcut_nn : 0 ≤ J_cut :=
    add_nonneg
      (intervalIntegral.integral_nonneg (by linarith) fun t _ =>
        mul_nonneg (Real.exp_pos _).le (hDint_nn t))
      (intervalIntegral.integral_nonneg ht2_b.le fun t _ =>
        mul_nonneg (Real.exp_pos _).le (hDint_nn t))
  have hILop_tot : ∀ i : Fin NW,
      ILop i ≤
        C_WU * (∑ j, Iu j) +
        C_WW * ((1 + 2 * τ ^ 2) * (∑ k, Iv k) + 2 * (∑ k, IDt k) +
          (∑ k, Irot k) + (∑ k, Iang k)) +
        K_W_cut * J_cut := by
    intro i
    have hi : ∀ u v, IntervalIntegrable (gLop i) volume u v :=
      fun u v => (hgLop_c i).intervalIntegrable u v
    have hsp : ILop i =
        (∫ t in a..(a + 1), gLop i t) + (∫ t in (a + 1)..t₂, gLop i t) +
        (∫ t in t₂..b, gLop i t) := by
      dsimp [ILop]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi a t₂) (hi t₂ b),
          ← intervalIntegral.integral_add_adjacent_intervals (hi a (a + 1)) (hi (a + 1) t₂)]
    have hb_in : (∫ t in a..(a + 1), gLop i t) ≤ K_W_cut * (∫ t in a..(a + 1), g_ed t) := by
      rw [← intervalIntegral.integral_const_mul]
      exact integral_mono_on (by linarith) (hi a (a + 1))
        ((continuous_const.mul hged_c).intervalIntegrable (μ := volume) _ _) fun t ht =>
        hgLop_cut_le i t (le_trans ht.2 (le_trans ha1_t2 ht2_b.le))
    have hb_out : (∫ t in t₂..b, gLop i t) ≤ K_W_cut * (∫ t in t₂..b, g_ed t) := by
      rw [← intervalIntegral.integral_const_mul]
      exact integral_mono_on ht2_b.le (hi t₂ b)
        ((continuous_const.mul hged_c).intervalIntegrable (μ := volume) _ _) fun t ht =>
        hgLop_cut_le i t ht.2
    have hm := hILop_int i
    dsimp [J_cut]; linarith only [hsp, hb_in, hb_out, hm]
  have hILut_tot : ∀ j : Fin NU,
      ILut j ≤
        C_UW * ((∑ l, Iu l) + (1 + 2 * τ ^ 2) * (∑ k, Iv k) + 2 * (∑ k, IDt k) +
          (∑ k, Irot k) + (∑ k, Iang k)) +
        K_U_cut * J_cut := by
    intro j
    have hi : ∀ u v, IntervalIntegrable (gLut j) volume u v :=
      fun u v => (hgLut_c j).intervalIntegrable u v
    have hsp : ILut j =
        (∫ t in a..(a + 1), gLut j t) + (∫ t in (a + 1)..t₂, gLut j t) +
        (∫ t in t₂..b, gLut j t) := by
      dsimp [ILut]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi a t₂) (hi t₂ b),
          ← intervalIntegral.integral_add_adjacent_intervals (hi a (a + 1)) (hi (a + 1) t₂)]
    have hb_in : (∫ t in a..(a + 1), gLut j t) ≤ K_U_cut * (∫ t in a..(a + 1), g_ed t) := by
      rw [← intervalIntegral.integral_const_mul]
      exact integral_mono_on (by linarith) (hi a (a + 1))
        ((continuous_const.mul hged_c).intervalIntegrable (μ := volume) _ _) fun t ht =>
        hgLut_cut_le j t (le_trans ht.2 (le_trans ha1_t2 ht2_b.le))
    have hb_out : (∫ t in t₂..b, gLut j t) ≤ K_U_cut * (∫ t in t₂..b, g_ed t) := by
      rw [← intervalIntegral.integral_const_mul]
      exact integral_mono_on ht2_b.le (hi t₂ b)
        ((continuous_const.mul hged_c).intervalIntegrable (μ := volume) _ _) fun t ht =>
        hgLut_cut_le j t ht.2
    have hm := hILut_int j
    dsimp [J_cut]; linarith only [hsp, hb_in, hb_out, hm]
  have hWave_rhs :
      4 * (∑ i, ILop i) ≤
        (4 * (NW : ℝ) * C_WU) * (∑ j, Iu j) +
        ((1 / 4 : ℝ) * C_p * (1 + 2 * τ ^ 2)) * (∑ k, Iv k) +
        ((1 / 2 : ℝ) * C_p) * (∑ k, IDt k) +
        ((1 / 4 : ℝ) * C_p) * (∑ k, Irot k) +
        ((1 / 4 : ℝ) * C_p) * (∑ k, Iang k) +
        (4 * (NW : ℝ) * K_W_cut) * J_cut := by
    have hs := Finset.sum_le_sum (s := (univ : Finset (Fin NW))) fun i _ => hILop_tot i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hm := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 4)
    dsimp [C_p]
    linarith only [hm]
  have hMτ_pos : 0 < M_scale * τ := mul_pos hM_pos hτ_pos
  have hTrans_rhs :
      (τ / (4 * M_scale)) * (∑ j, Iu j) ≤
        (1 / (8 * τ)) * (∑ j, Iu j) +
        ((1 + 2 * τ ^ 2) / (8 * τ)) * (∑ k, Iv k) +
        (1 / (4 * τ)) * (∑ k, IDt k) +
        (1 / (8 * τ)) * (∑ k, Irot k) +
        (1 / (8 * τ)) * (∑ k, Iang k) +
        (((NU : ℝ) / M_scale) * K_U_cut) * J_cut := by
    have hs := Finset.sum_le_sum (s := (univ : Finset (Fin NU))) fun j _ => hILut_tot j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hcomb := le_trans hTrans_sum hs
    have hsc := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 1 / (M_scale * τ))
    have hLHS_eq : (1 / (M_scale * τ)) * ((τ ^ 2 / 4) * (∑ j, Iu j)) =
        (τ / (4 * M_scale)) * (∑ j, Iu j) := by
      field_simp [hM_pos.ne', hτ_pos.ne']
    rw [hLHS_eq] at hsc
    have hrat : (1 / (M_scale * τ)) * ((NU : ℝ) * C_UW) ≤ 1 / (8 * τ) := by
      rw [show (1 / (M_scale * τ)) * ((NU : ℝ) * C_UW) = ((NU : ℝ) * C_UW) / (M_scale * τ) by ring]
      rw [div_le_div_iff₀ hMτ_pos (by positivity : 0 < 8 * τ)]
      dsimp [M_scale]
      have hc : (NU : ℝ) * C_UW * 8 ≤ 8 * ((NU : ℝ) + 1) * (C_UW + 1) := by
        have hp : 0 ≤ (NU : ℝ) * 8 + 8 * C_UW + 8 := by positivity
        linarith
      have hm := mul_le_mul_of_nonneg_right hc hτ_pos.le
      linarith only [hm, show ((NU : ℝ) * C_UW * 8) * τ = (NU : ℝ) * C_UW * (8 * τ) by ring]
    have hbig_nn : 0 ≤ (∑ l, Iu l) + (1 + 2 * τ ^ 2) * (∑ k, Iv k) + 2 * (∑ k, IDt k) +
        (∑ k, Irot k) + (∑ k, Iang k) := by positivity
    have hm1 := mul_le_mul_of_nonneg_right hrat hbig_nn
    have h1_tau : 1 / (M_scale * τ) ≤ 1 / M_scale := by
      rw [one_div_le_one_div hMτ_pos hM_pos]
      exact le_mul_of_one_le_right hM_pos.le hτ_ge1
    have hm2 := mul_le_mul_of_nonneg_right h1_tau
      (mul_nonneg (Nat.cast_nonneg NU : 0 ≤ (NU : ℝ)) (mul_nonneg hKU_nn hJcut_nn))
    calc (τ / (4 * M_scale)) * (∑ j, Iu j)
        ≤ (1 / (M_scale * τ)) *
            ((NU : ℝ) * (C_UW * ((∑ l, Iu l) + (1 + 2 * τ ^ 2) * (∑ k, Iv k) +
              2 * (∑ k, IDt k) + (∑ k, Irot k) + (∑ k, Iang k)) + K_U_cut * J_cut)) := hsc
      _ = ((1 / (M_scale * τ)) * ((NU : ℝ) * C_UW)) *
            ((∑ l, Iu l) + (1 + 2 * τ ^ 2) * (∑ k, Iv k) + 2 * (∑ k, IDt k) +
              (∑ k, Irot k) + (∑ k, Iang k)) +
          (1 / (M_scale * τ)) * ((NU : ℝ) * (K_U_cut * J_cut)) := by ring
      _ ≤ (1 / (8 * τ)) *
            ((∑ l, Iu l) + (1 + 2 * τ ^ 2) * (∑ k, Iv k) + 2 * (∑ k, IDt k) +
              (∑ k, Irot k) + (∑ k, Iang k)) +
          (1 / M_scale) * ((NU : ℝ) * (K_U_cut * J_cut)) := add_le_add hm1 hm2
      _ = (1 / (8 * τ)) * (∑ j, Iu j) +
          ((1 + 2 * τ ^ 2) / (8 * τ)) * (∑ k, Iv k) +
          (1 / (4 * τ)) * (∑ k, IDt k) +
          (1 / (8 * τ)) * (∑ k, Irot k) +
          (1 / (8 * τ)) * (∑ k, Iang k) +
          (((NU : ℝ) / M_scale) * K_U_cut) * J_cut := by ring
  have h1_8tau_half : 1 / (8 * τ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity : 0 < 8 * τ) (by norm_num : (0 : ℝ) < 2)]
    linarith only [hτ_ge8]
  have h1_8tau : 1 / (8 * τ) ≤ 1 := by linarith only [h1_8tau_half]
  have hCp_tau : 4 * C_p + 8 ≤ τ := by
    dsimp [C_p] at hCp ⊢; linarith only [hτ_lin, hCp]
  have hu_abs :
      (4 * (NW : ℝ) * C_WU) * (∑ j, Iu j) + (1 / (8 * τ)) * (∑ j, Iu j) ≤
        (τ / (8 * M_scale)) * (∑ j, Iu j) := by
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hIu_nn
    have h2 : 4 * (NW : ℝ) * C_WU + 1 ≤ τ / (8 * M_scale) := by
      rw [le_div_iff₀ (by positivity : 0 < 8 * M_scale)]
      dsimp [M_scale] at hτ_coup ⊢
      linarith only [hτ_coup]
    linarith only [h1_8tau, h2]
  have hv_abs :
      ((1 / 4 : ℝ) * C_p * (1 + 2 * τ ^ 2)) * (∑ k, Iv k) +
        ((1 + 2 * τ ^ 2) / (8 * τ)) * (∑ k, Iv k) ≤
        (c_rot / 2) * τ ^ (13 / 5 : ℝ) * (∑ k, Iv k) := by
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hIv_nn
    have hb1 : (1 / 4 : ℝ) * C_p * (1 + 2 * τ ^ 2) ≤ C_p * τ ^ 2 := by
      have h1 : 1 + 2 * τ ^ 2 ≤ 4 * τ ^ 2 := by
        have hsq : 0 ≤ (τ - 1) * (τ + 1) :=
          mul_nonneg (by linarith only [hτ_ge1]) (by linarith only [hτ_ge1])
        linarith only [hsq, show (τ - 1) * (τ + 1) = τ ^ 2 - 1 by ring]
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 / 4 : ℝ) * C_p)
      linarith only [hm, show (1 / 4 : ℝ) * C_p * (4 * τ ^ 2) = C_p * τ ^ 2 by ring]
    have hb2 : (1 + 2 * τ ^ 2) / (8 * τ) ≤ τ ^ 2 := by
      rw [div_le_iff₀ (by positivity : 0 < 8 * τ)]
      have hcu : 0 ≤ 8 * (τ - 1) * τ ^ 2 :=
        mul_nonneg (by linarith only [hτ_ge1]) (sq_nonneg τ)
      have hsq1 : 1 ≤ τ ^ 2 := by
        have hp := mul_nonneg (by linarith only [hτ_ge1] : 0 ≤ τ - 1)
          (by linarith only [hτ_ge1] : 0 ≤ τ + 1)
        linarith only [hp, show (τ - 1) * (τ + 1) = τ ^ 2 - 1 by ring]
      linarith only [hcu, hsq1,
        show τ ^ 2 * (8 * τ) - (1 + 2 * τ ^ 2) = 8 * (τ - 1) * τ ^ 2 + (6 * τ ^ 2 - 1) by ring]
    have hb3 : (C_p + 1) * τ ^ 2 ≤ (c_rot / 2) * τ ^ (13 / 5 : ℝ) := by
      have hA_ge : 2 * (C_p + 1) ≤
          2 * ((2 * (64 * (C_p + 1)) + 16 * C_p + 4) +
               ((64 * (C_p + 1)) ^ 2 + 16 * C_p + 16)) := by
        have hnn2 : 0 ≤ (64 * (C_p + 1)) ^ 2 := sq_nonneg _
        linarith only [hCp, hnn2]
      have hm := mul_le_mul_of_nonneg_right hA_ge (sq_nonneg τ)
      dsimp [C_p, c_rot] at hm ⊢
      linarith only [hm, hτ_rot2]
    linarith only [hb1, hb2, hb3]
  have hDt_abs :
      ((1 / 2 : ℝ) * C_p) * (∑ k, IDt k) + (1 / (4 * τ)) * (∑ k, IDt k) ≤
        (τ ^ 2 / 4) * (∑ k, IDt k) := by
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hIDt_nn
    have h1 : 1 / (4 * τ) ≤ 1 := by
      rw [div_le_one (by positivity : 0 < 4 * τ)]; linarith only [hτ_ge8]
    have h2 : (1 / 2 : ℝ) * C_p + 1 ≤ τ ^ 2 / 4 := by
      have hτ_le_sq : 8 * τ ≤ τ ^ 2 := by
        have hp := mul_nonneg (by linarith only [hτ_ge8] : 0 ≤ τ - 8) hτ_pos.le
        linarith only [hp, show (τ - 8) * τ = τ ^ 2 - 8 * τ by ring]
      linarith only [hCp_tau, hτ_ge8, hτ_le_sq]
    linarith only [h1, h2]
  have hrot_abs :
      ((1 / 4 : ℝ) * C_p) * (∑ k, Irot k) + (1 / (8 * τ)) * (∑ k, Irot k) ≤
        (τ / 4) * (∑ k, Irot k) := by
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hIrot_nn
    linarith only [h1_8tau_half, hCp_tau, hτ_ge8]
  have hang_abs :
      ((1 / 4 : ℝ) * C_p) * (∑ k, Iang k) + (1 / (8 * τ)) * (∑ k, Iang k) ≤
        (C_p + 1) * (∑ k, Iang k) := by
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hIang_nn
    linarith only [h1_8tau, hCp]
  have hCombined :
      (c_rot / 2) * τ ^ (13 / 5 : ℝ) * (∑ i, Iv i) +
        (τ / (8 * M_scale)) * (∑ j, Iu j) ≤
      (c₀ * C_tot) * J_cut := by
    have hcoef_eq :
        (4 * (NW : ℝ) * K_W_cut) * J_cut + (((NU : ℝ) / M_scale) * K_U_cut) * J_cut =
          (c₀ * C_tot) * J_cut := by
      rw [← add_mul, hC_tot_eq, mul_div_cancel₀ _ hc₀_pos.ne']
    have hpure : ∀ {Wv WDt Wrot Wang WLop TuWu Tu1 Tu2 Tv1 Tv2 TDt1 TDt2 Trot1 Trot2 Tang1 Tang2
        JW JU Jtot Wv_half Tu_quarter Tu_eighth : ℝ},
        Wv + WDt + Wrot + Wang ≤ WLop →
        WLop ≤ Tu1 + Tv1 + TDt1 + Trot1 + Tang1 + JW →
        Tu_quarter ≤ Tu2 + Tv2 + TDt2 + Trot2 + Tang2 + JU →
        Tu1 + Tu2 ≤ Tu_eighth →
        Tv1 + Tv2 ≤ Wv_half →
        TDt1 + TDt2 ≤ WDt →
        Trot1 + Trot2 ≤ Wrot →
        Tang1 + Tang2 ≤ Wang →
        JW + JU = Jtot →
        Wv = 2 * Wv_half →
        Tu_quarter = 2 * Tu_eighth →
        TuWu = 0 →
        Wv_half + Tu_eighth ≤ Jtot := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 _
      linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    exact hpure (TuWu := 0) hWave_sum hWave_rhs hTrans_rhs hu_abs hv_abs hDt_abs hrot_abs hang_abs
      hcoef_eq (by ring) (by field_simp [hM_pos.ne']; ring) rfl
  have hrpow_ge1 : 1 ≤ τ ^ (13 / 5 : ℝ) := Real.one_le_rpow hτ_ge1 (by norm_num)
  have hc1 : c₀ ≤ (c_rot / 2) * τ ^ (13 / 5 : ℝ) :=
    le_trans (min_le_left _ _)
      (by simpa using mul_le_mul_of_nonneg_left hrpow_ge1 (by positivity : 0 ≤ c_rot / 2))
  have hc2 : c₀ ≤ τ / (8 * M_scale) :=
    le_trans (min_le_right _ _) (div_le_div_of_nonneg_right hτ_ge1 (by positivity))
  have hsub_W : ∀ i : Fin NW,
      (∫ t in t₀..t_star, E_exp2 t * EW i t) ≤ Iv i := by
    intro i
    have h1 := subinterval_int_le_full_of_nonneg
      (by linarith : a ≤ t₀) ht0_ts.le (by linarith : t_star ≤ b)
      (hgv_c i) (fun t _ => hgv_nn i t)
    have h2 : (∫ t in t₀..t_star, gv i t) = ∫ t in t₀..t_star, E_exp2 t * EW i t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le ht0_ts.le] at ht
      exact cutoff_varcoeff_wave_v_interior_eq_4d (W i) ht2_b
        ⟨by linarith only [ha_t0, ht.1], le_trans ht.2 hts_t2.le⟩
    rw [← h2]; exact h1
  have hsub_U : ∀ j : Fin NU,
      (∫ t in t₀..t_star, E_exp2 t * EU j t) ≤ Iu j := by
    intro j
    have h1 := subinterval_int_le_full_of_nonneg
      (by linarith : a ≤ t₀) ht0_ts.le (by linarith : t_star ≤ b)
      (hgu_c j) (fun t _ => hgu_nn j t)
    have h2 : (∫ t in t₀..t_star, gu j t) = ∫ t in t₀..t_star, E_exp2 t * EU j t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le ht0_ts.le] at ht
      exact cutoff_transport_u_interior_eq_4d (U j) ht2_b
        ⟨by linarith only [ha_t0, ht.1], le_trans ht.2 hts_t2.le⟩
    rw [← h2]; exact h1
  have hsub_E :
      (∫ t in t₀..t_star, E_exp2 t * E t) ≤ (∑ i, Iv i) + (∑ j, Iu j) := by
    have hE_eq :
        (∫ t in t₀..t_star, E_exp2 t * E t) =
          (∑ i, ∫ t in t₀..t_star, E_exp2 t * EW i t) +
          (∑ j, ∫ t in t₀..t_star, E_exp2 t * EU j t) := by
      have hrew : (fun t => E_exp2 t * E t) =
          fun t => (∑ i, E_exp2 t * EW i t) + (∑ j, E_exp2 t * EU j t) := by
        ext t; dsimp [E]; rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      have iEW_sum : IntervalIntegrable (fun t => ∑ i, E_exp2 t * EW i t) volume t₀ t_star :=
        (continuous_finsetSum univ fun i _ => hEexp2_c.mul (hEW_c i)).intervalIntegrable t₀ t_star
      have iEU_sum : IntervalIntegrable (fun t => ∑ j, E_exp2 t * EU j t) volume t₀ t_star :=
        (continuous_finsetSum univ fun j _ => hEexp2_c.mul (hEU_c j)).intervalIntegrable t₀ t_star
      have iEW_each : ∀ i ∈ (univ : Finset (Fin NW)),
          IntervalIntegrable (fun t => E_exp2 t * EW i t) volume t₀ t_star :=
        fun i _ => (hEexp2_c.mul (hEW_c i)).intervalIntegrable t₀ t_star
      have iEU_each : ∀ j ∈ (univ : Finset (Fin NU)),
          IntervalIntegrable (fun t => E_exp2 t * EU j t) volume t₀ t_star :=
        fun j _ => (hEexp2_c.mul (hEU_c j)).intervalIntegrable t₀ t_star
      rw [hrew,
          intervalIntegral.integral_add iEW_sum iEU_sum,
          intervalIntegral.integral_finsetSum iEW_each,
          intervalIntegral.integral_finsetSum iEU_each]
    rw [hE_eq]
    exact add_le_add (Finset.sum_le_sum fun i _ => hsub_W i)
      (Finset.sum_le_sum fun j _ => hsub_U j)
  have hLHS_c0 :
      c₀ * (∫ t in t₀..t_star, E_exp2 t * E t) ≤ (c₀ * C_tot) * J_cut := by
    have m1 := mul_le_mul_of_nonneg_right hc1 hIv_nn
    have m2 := mul_le_mul_of_nonneg_right hc2 hIu_nn
    have m3 := mul_le_mul_of_nonneg_left hsub_E hc₀_pos.le
    have hpure2 : ∀ {c0 IE Sv Su k1 k2 Jtot : ℝ},
        c0 * Sv ≤ k1 * Sv →
        c0 * Su ≤ k2 * Su →
        c0 * IE ≤ c0 * (Sv + Su) →
        k1 * Sv + k2 * Su ≤ Jtot →
        c0 * IE ≤ Jtot := by
      intro _ _ _ _ _ _ _ a1 a2 a3 a4
      linarith only [a1, a2, a3, a4]
    exact hpure2 m1 m2 m3 hCombined
  have hdiv : (∫ t in t₀..t_star, E_exp2 t * E t) ≤ C_tot * J_cut :=
    le_of_mul_le_mul_left (by rwa [mul_assoc] at hLHS_c0) hc₀_pos
  have hin_ub :
      (∫ t in a..(a + 1), g_ed t) ≤ E_exp2 a * (∫ t in a..(a + 1), D_int t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_mono_on (by linarith) (hged_c.intervalIntegrable (μ := volume) _ _)
      ((continuous_const.mul hDint_c).intervalIntegrable (μ := volume) _ _)
    intro t ht
    have ht0 : t ≤ 0 := by linarith only [ht.2, ha_t0, ht0_ts, hts_t2, ht2_b, hb0]
    have hpsi_ge : carlemanWeightPsi a ≤ carlemanWeightPsi t := by
      have hg := carlemanWeightPsi_sub_ge_half ht.1 ht0
      linarith only [hg, ht.1]
    have hexp_le : E_exp2 t ≤ E_exp2 a :=
      Real.exp_le_exp.mpr (by
        have hm := mul_le_mul_of_nonneg_left hpsi_ge (by positivity : 0 ≤ 2 * τ)
        linarith only [hm])
    exact mul_le_mul_of_nonneg_right hexp_le (hDint_nn t)
  have hout_ub :
      (∫ t in t₂..b, g_ed t) ≤ E_exp2 t₂ * (∫ t in t₂..b, D_int t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_mono_on ht2_b.le (hged_c.intervalIntegrable (μ := volume) _ _)
      ((continuous_const.mul hDint_c).intervalIntegrable (μ := volume) _ _)
    intro t ht
    have ht0 : t ≤ 0 := le_trans ht.2 hb0
    have hpsi_ge : carlemanWeightPsi t₂ ≤ carlemanWeightPsi t := by
      have hg := carlemanWeightPsi_sub_ge_half ht.1 ht0
      linarith only [hg, ht.1]
    have hexp_le : E_exp2 t ≤ E_exp2 t₂ :=
      Real.exp_le_exp.mpr (by
        have hm := mul_le_mul_of_nonneg_left hpsi_ge (by positivity : 0 ≤ 2 * τ)
        linarith only [hm])
    exact mul_le_mul_of_nonneg_right hexp_le (hDint_nn t)
  have hMout_nn : 0 ≤ C_tot * ∫ t in t₂..b, D_int t :=
    mul_nonneg hCtot_nn (intervalIntegral.integral_nonneg ht2_b.le fun t _ => hDint_nn t)
  have htau2_extra :
      0 ≤ τ ^ 2 * (C_tot * ∫ t in t₂..b, D_int t) * E_exp2 t₂ :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hMout_nn) (Real.exp_pos _).le
  have hJ_ub : C_tot * J_cut ≤
      (1 + τ ^ 2) * (C_tot * ∫ t in t₂..b, D_int t) * E_exp2 t₂ +
      E_exp2 a * (C_tot * ∫ t in a..(a + 1), D_int t) := by
    have hm := mul_le_mul_of_nonneg_left (add_le_add hin_ub hout_ub) hCtot_nn
    dsimp [J_cut]
    linarith only [hm, htau2_extra,
      show C_tot * (E_exp2 a * (∫ t in a..(a + 1), D_int t) +
          E_exp2 t₂ * (∫ t in t₂..b, D_int t)) +
        τ ^ 2 * (C_tot * ∫ t in t₂..b, D_int t) * E_exp2 t₂ =
        (1 + τ ^ 2) * (C_tot * ∫ t in t₂..b, D_int t) * E_exp2 t₂ +
        E_exp2 a * (C_tot * ∫ t in a..(a + 1), D_int t) by ring]
  dsimp [E_exp2] at hdiv hJ_ub
  exact le_trans hdiv hJ_ub

/-- **Pole-Free 4D Variable-Coefficient Sphere-Phase Coupled Wave–Transport Unique Continuation
Theorem (`0 sorry`)**:
Given a finite system of un-cutoff pole-free 4D variable-coefficient co-rotating sphere-phase
`C²` wave profiles `W : Fin NW → UncutoffVarCoeffSpherePhaseWaveProfile4D b C` (zero-mean in
`ψ ∈ [0, 2π]` across all of `y ∈ [-1, 1]`) and `C¹` radial transport profiles
`U : Fin NU → UncutoffTransportProfile4D` satisfying `(φ, ψ)`-integrated coupled wave–transport
differential inequalities and all-order horizon flatness `O((e^t)^{2N})` on the open meridian
belt `y ∈ Ioo (-1, 1)`, every wave component `(W i).w` and every transport component `(U j).u`
vanishes identically across `(-∞, b] × [-1, 1] × [0, 2π] × [0, 2π]` (including both poles
`y = ±1`). -/
theorem coupled_varcoeff_sphere_phase_wave_transport_unique_continuation_4d
    {b : ℝ} {NW NU : ℕ}
    {C : VarCoeffSphereWaveCoeffs b}
    (W : Fin NW → UncutoffVarCoeffSpherePhaseWaveProfile4D b C)
    (U : Fin NU → UncutoffTransportProfile4D)
    {C_WW C_WU C_UW : ℝ}
    (hb0 : b ≤ 0)
    (hCWW : 0 ≤ C_WW) (hCWU : 0 ≤ C_WU) (hCUW : 0 ≤ C_UW)
    (hb_kv : Real.exp (b / 2) ≤ 1 / (1024 * C.K_var ^ 3))
    (hb_om : Real.exp (b / 2) ≤ |C.Ω_rot| / (1024 * (1 + |C.Ω_rot|) * (C.K₀ + C.K_var ^ 2)))
    (h_wave_int_le : ∀ i : Fin NW, ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1,
      intPhiPsi4D (fun t y φ ψ => (physicalVarSpherePhaseWaveOp4D (W i) t y φ ψ) ^ 2) t y ≤
        C_WU * (∑ j : Fin NU, intPhiPsi4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2) t y) +
        C_WW * (∑ k : Fin NW, intPhiPsi4D (uncutoffVarWaveModeJet4D (W k)) t y))
    (h_trans_int_le : ∀ j : Fin NU, ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1,
      intPhiPsi4D (fun t y φ ψ => ((U j).ut t y φ ψ) ^ 2) t y ≤
        C_UW * intPhiPsi4D (uncutoffVarSystemJetDensity4D W U) t y)
    (h_flat : ∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧
      ∀ t ≤ b, ∀ y ∈ Ioo (-1 : ℝ) 1,
        ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi),
          uncutoffVarSystemJetDensity4D W U t y φ ψ ≤ C_N * (Real.exp t) ^ (2 * N)) :
    (∀ i : Fin NW, ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1,
      ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi),
        (W i).w t y φ ψ = 0) ∧
    (∀ j : Fin NU, ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1,
      ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi),
        (U j).u t y φ ψ = 0) := by
  let EW : Fin NW → ℝ → ℝ :=
    fun i => intSpherePhase4D (fun t y φ ψ => ((W i).w t y φ ψ) ^ 2)
  let EU : Fin NU → ℝ → ℝ :=
    fun j => intSpherePhase4D (fun t y φ ψ => ((U j).u t y φ ψ) ^ 2)
  let E : ℝ → ℝ := fun t => (∑ i : Fin NW, EW i t) + (∑ j : Fin NU, EU j t)
  let D : ℝ → ℝ → ℝ → ℝ → ℝ := uncutoffVarSystemJetDensity4D W U
  let D_int : ℝ → ℝ := intSpherePhase4D D
  have hEW_c : ∀ i, Continuous (EW i) :=
    fun i => continuous_intSpherePhase4D ((W i).cont_w.pow 2)
  have hEU_c : ∀ j, Continuous (EU j) :=
    fun j => continuous_intSpherePhase4D ((U j).cont_u.pow 2)
  have hE_c : Continuous E :=
    (continuous_finsetSum univ fun i _ => hEW_c i).add
      (continuous_finsetSum univ fun j _ => hEU_c j)
  have hD_c := continuous_uncutoffVarSystemJetDensity4D W U
  have hDint_c : Continuous D_int := continuous_intSpherePhase4D hD_c
  have hEW_nn : ∀ i t, 0 ≤ EW i t :=
    fun _ _ => intSpherePhase4D_nonneg fun _ _ _ _ _ _ => sq_nonneg _
  have hEU_nn : ∀ j t, 0 ≤ EU j t :=
    fun _ _ => intSpherePhase4D_nonneg fun _ _ _ _ _ _ => sq_nonneg _
  have hE_nn : ∀ t, 0 ≤ E t := fun t =>
    add_nonneg (Finset.sum_nonneg fun i _ => hEW_nn i t)
      (Finset.sum_nonneg fun j _ => hEU_nn j t)
  have hDint_nn : ∀ t, 0 ≤ D_int t := fun t =>
    (uncutoffVarSystemJetDensity4D_int_pieces W U t).1
  have hE_zero_lt : ∀ t_eval < b, E t_eval = 0 := by
    intro t_eval ht_lt_b
    let t_star : ℝ := (2 * t_eval + b) / 3
    let t₂ : ℝ := (t_eval + 2 * b) / 3
    have hte_ts : t_eval ≤ t_star := by dsimp [t_star]; linarith
    have hts_t2 : t_star < t₂ := by dsimp [t_star, t₂]; linarith
    have ht2_b : t₂ < b := by dsimp [t₂]; linarith
    let C_p : ℝ := 16 * (NW : ℝ) * C_WW
    let M_scale : ℝ := 8 * ((NU : ℝ) + 1) * (C_UW + 1)
    let c_rot : ℝ := (1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot
    have hc_rot_pos : 0 < c_rot := by
      dsimp [c_rot]; exact mul_pos (by norm_num) (singularWaveCarlemanRotConst_pos C.hΩ)
    let c₀ : ℝ := min (c_rot / 2) (1 / (8 * M_scale))
    let A_rot2 : ℝ :=
      2 * ((2 * (64 * (C_p + 1)) + 16 * C_p + 4) +
           ((64 * (C_p + 1)) ^ 2 + 16 * C_p + 16))
    let τ₀ : ℝ :=
      max (max 1 (64 * (64 * (C_p + 1)) + 256))
        (max ((A_rot2 / c_rot) ^ 5 + 1) (8 * M_scale * (4 * (NW : ℝ) * C_WU + 1)))
    have hτ₀_pos : 0 < τ₀ :=
      lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) (le_max_left _ _))
    let M_B1 : ℝ := (2 + 2 / (b - t₂)) ^ 2
    let M_B2 : ℝ := (16 + 8 / (b - t₂) + 16 / (b - t₂) ^ 2) ^ 2
    let K_W_cut : ℝ := 3 * (C_WU + C_WW + 1) + 12 * M_B1 + 3 * M_B2
    let K_U_cut : ℝ := 2 * (C_UW + 1) + 2 * M_B1
    let C_tot : ℝ := (4 * (NW : ℝ) * K_W_cut + ((NU : ℝ) / M_scale) * K_U_cut) / c₀
    have hCtot_nn : 0 ≤ C_tot := by
      dsimp [C_tot, c₀, K_W_cut, K_U_cut, M_B1, M_B2, M_scale]; positivity
    let M_out : ℝ := C_tot * ∫ t in t₂..b, D_int t
    have hMout_nn : 0 ≤ M_out :=
      mul_nonneg hCtot_nn (intervalIntegral.integral_nonneg ht2_b.le fun t _ => hDint_nn t)
    refine carleman_unique_continuation_from_all_order_flatness
      (E := E) (t_star := t_star) (t₂ := t₂) (b := b) (M_out := M_out) (τ₀ := τ₀)
      hE_c (fun t _ => hE_nn t) hts_t2 ht2_b.le hb0 hMout_nn hτ₀_pos ?_ t_eval hte_ts
    intro t₀ ht₀_ts τ hτ_ge
    have hτ_ge1 : 1 ≤ τ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hτ_ge
    have hτ_lin : 64 * (64 * (C_p + 1)) + 256 ≤ τ :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hτ_ge
    have hτ_5 : (A_rot2 / c_rot) ^ 5 ≤ τ := by
      have h1 : (A_rot2 / c_rot) ^ 5 + 1 ≤ τ :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hτ_ge
      linarith
    have hτ_rot2 : A_rot2 * τ ^ 2 ≤ c_rot * τ ^ (13 / 5 : ℝ) :=
      rpow_13_div_5_threshold_4d hc_rot_pos hτ_ge1 hτ_5
    have hτ_coup : 8 * M_scale * (4 * (NW : ℝ) * C_WU + 1) ≤ τ :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hτ_ge
    refine ⟨t₀ - 1, fun a => C_tot * ∫ t in a..(a + 1), D_int t, by linarith, ?_, ?_⟩
    · intro a ha_le
      exact coupled_varcoeff_wave_transport_cutoff_step_4d W U (by linarith) ht₀_ts hts_t2
        ht2_b hb0 hCWW hCWU hCUW hb_kv hb_om hτ_lin hτ_rot2 hτ_coup
        h_wave_int_le h_trans_int_le rfl
    · intro N
      rcases h_flat N with ⟨C_N, hCN_nn, hCN⟩
      refine ⟨C_tot * (8 * Real.pi ^ 2 * C_N * Real.exp (2 * (N : ℝ))),
              by positivity, fun a ha_le => ⟨?_, ?_⟩⟩
      · exact mul_nonneg hCtot_nn
          (intervalIntegral.integral_nonneg (by linarith) fun t _ => hDint_nn t)
      · have ha1_b : a + 1 ≤ b := by linarith
        let K_val : ℝ := C_N * Real.exp (2 * (N : ℝ)) * (Real.exp a) ^ (2 * N)
        have hCN_icc : ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1,
            ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi),
              D t y φ ψ ≤ C_N * (Real.exp t) ^ (2 * N) := by
          intro t ht_b y hy φ hφ ψ hψ
          exact le_on_Icc_of_le_on_Ioo_continuous
            (hD_c.comp (continuous_const.prodMk (continuous_id.prodMk
              (continuous_const.prodMk continuous_const))))
            continuous_const
            (fun y' hy' => hCN t ht_b y' hy' φ hφ ψ hψ) y hy
        have hDint_ub : ∀ t ∈ Icc a (a + 1), D_int t ≤ 8 * Real.pi ^ 2 * K_val := by
          intro t ht
          have hexp_pow : (Real.exp t) ^ (2 * N) ≤
              Real.exp (2 * (N : ℝ)) * (Real.exp a) ^ (2 * N) := by
            have hle : (Real.exp t) ^ (2 * N) ≤ (Real.exp (a + 1)) ^ (2 * N) :=
              pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht.2) (2 * N)
            have heq : (Real.exp (a + 1)) ^ (2 * N) =
                Real.exp (2 * (N : ℝ)) * (Real.exp a) ^ (2 * N) := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
              congr 1; push_cast; ring
            rwa [heq] at hle
          have hpt : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
              ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi), D t y φ ψ ≤ K_val := by
            intro y hy φ hφ ψ hψ
            calc D t y φ ψ
                ≤ C_N * (Real.exp t) ^ (2 * N) := hCN_icc t (le_trans ht.2 ha1_b) y hy φ hφ ψ hψ
              _ ≤ C_N * (Real.exp (2 * (N : ℝ)) * (Real.exp a) ^ (2 * N)) :=
                  mul_le_mul_of_nonneg_left hexp_pow hCN_nn
              _ = K_val := by dsimp [K_val]; ring
          have hm := intSpherePhase4D_mono (F := D) (G := fun _ _ _ _ => K_val)
            hD_c continuous_const (t := t) fun y hy =>
            intPhiPsi4D_mono (F := D) (G := fun _ _ _ _ => K_val)
              hD_c continuous_const fun φ hφ ψ hψ => hpt y hy φ hφ ψ hψ
          have hconst : intSpherePhase4D (fun _ _ _ _ => K_val) t = 8 * Real.pi ^ 2 * K_val := by
            unfold intSpherePhase4D intPhiPsi4D
            simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            ring
          rwa [hconst] at hm
        have hint_t : (∫ t in a..(a + 1), D_int t) ≤ 8 * Real.pi ^ 2 * K_val := by
          have hc : 8 * Real.pi ^ 2 * K_val =
              ∫ _t in a..(a + 1), (8 * Real.pi ^ 2 * K_val) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          rw [hc]
          exact integral_mono_on (by linarith) (hDint_c.intervalIntegrable (μ := volume) _ _)
            intervalIntegrable_const hDint_ub
        have hm := mul_le_mul_of_nonneg_left hint_t hCtot_nn
        dsimp [K_val] at hm
        linarith
  have hE_zero_le : ∀ t ≤ b, E t = 0 := by
    intro t ht
    rcases lt_or_eq_of_le ht with hlt | heq
    · exact hE_zero_lt t hlt
    · rw [heq]
      by_contra hne
      have hpos : 0 < E b := lt_of_le_of_ne (hE_nn b) (Ne.symm hne)
      rcases Metric.continuous_iff.mp hE_c b (E b / 2) (by linarith) with ⟨δ, hδ_pos, hball⟩
      have hdist : dist (b - δ / 2) b < δ := by
        rw [Real.dist_eq, show (b - δ / 2) - b = -(δ / 2) by ring, abs_neg,
            abs_of_pos (by linarith)]
        linarith
      have hb_d := hball (b - δ / 2) hdist
      rw [hE_zero_lt (b - δ / 2) (by linarith), Real.dist_eq, zero_sub, abs_neg,
          abs_of_pos hpos] at hb_d
      linarith
  refine ⟨fun i t ht y hy φ hφ ψ hψ => ?_, fun j t ht y hy φ hφ ψ hψ => ?_⟩
  · have hE0 := hE_zero_le t ht
    have hEWi_le : EW i t ≤ E t := by
      have hs := Finset.single_le_sum (fun l _ => hEW_nn l t) (mem_univ i)
      have hU_nn : 0 ≤ ∑ l : Fin NU, EU l t := Finset.sum_nonneg fun l _ => hEU_nn l t
      dsimp [E]; linarith
    have hEWi0 : EW i t = 0 := le_antisymm (hEWi_le.trans_eq hE0) (hEW_nn i t)
    exact eq_zero_on_box_of_triple_int_sq_zero_4d
      ((W i).cont_w.comp (continuous_const.prodMk
        (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
          (continuous_snd.comp continuous_snd)))))
      hEWi0 y hy φ hφ ψ hψ
  · have hE0 := hE_zero_le t ht
    have hEUj_le : EU j t ≤ E t := by
      have hs := Finset.single_le_sum (fun l _ => hEU_nn l t) (mem_univ j)
      have hW_nn : 0 ≤ ∑ l : Fin NW, EW l t := Finset.sum_nonneg fun l _ => hEW_nn l t
      dsimp [E]; linarith
    have hEUj0 : EU j t = 0 := le_antisymm (hEUj_le.trans_eq hE0) (hEU_nn j t)
    exact eq_zero_on_box_of_triple_int_sq_zero_4d
      ((U j).cont_u.comp (continuous_const.prodMk
        (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
          (continuous_snd.comp continuous_snd)))))
      hEUj0 y hy φ hφ ψ hψ


/-- **4D Vacuum Bianchi Wave–Transport Killing-Radius Core Lemma**:
Instantiates the scaled regular-frame Ionescu–Klainerman curvature/deformation PDE system on an
`EquivariantBoostedCollar4` around `H` in a 4D pure-vacuum spacetime (`Ric(g) = 0`) within the
strictly spacelike boosted regime `0 < r₁ ≤ min r₀ (1 / (2 * C_collar))`
(`boosted_collar_spacelike_gradNormSq_bounds`) and applies `circle_invariant_weyl_mode_l2_bound`,
`circle_projection_variable_coeff_commutator_l2`, `coupled_wave_transport_carleman_estimate_3d`,
`boosted_collar_jet_flatness_along_geodesic`, and
`carleman_unique_continuation_from_all_order_flatness` on both sides `0 < r_fn < r₁` and
`-r₁ < r_fn < 0` of `H` to obtain `IsKillingField4 Z g (boostedSubcollar4 U r_fn r₁)`. -/
lemma exists_killing_radius_of_equivariant_boosted_collar
    {g : Sym2Field4} {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4}
    {Ω H U : Set Vec4} {f_H r_aff r_fn Γ_DL : Vec4 → ℝ} {ι : Vec3 → Vec4}
    {Ω_rot a₀ r₀ C_collar : ℝ}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    (hOpen : IsOpen U) (hU_Ω : U ⊆ Ω) (hH_U : H ⊆ U)
    (hΩ_ne : Ω_rot ≠ 0) (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hCc : 0 < C_collar)
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hra_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_aff U)
    (hrf_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U)
    (hΓ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Γ_DL U)
    (hH_rf : H = {x ∈ U | r_fn x = 0})
    (hH_ra : H = {x ∈ U | r_aff x = 0})
    (hrf_lt : ∀ x ∈ U, |r_fn x| < r₀)
    (hrf_reg : ∀ x ∈ H, ∃ μ : Fin 4, pderiv4 μ r_fn x ≠ 0)
    (hrf_null : ∀ x ∈ H, gradNormSq4 g r_fn x = 0)
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hrf_def : ∀ x ∈ U, r_fn x = r_aff x / Γ_DL x)
    (hra_ΦT : ∀ s : ℝ, ∀ x ∈ U, r_aff (ΦT s x) = r_aff x)
    (hra_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, r_aff (ΦZ θ x) = r_aff x)
    (hΓ_ΦT : ∀ s : ℝ, ∀ x ∈ U, Γ_DL (ΦT s x) = Γ_DL x)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hT_Γ : ∀ x ∈ U, ∑ μ : Fin 4, T x μ * pderiv4 μ Γ_DL x = 0)
    (hZ_Γ : ∀ x ∈ U, ∑ μ : Fin 4, Z x μ * pderiv4 μ Γ_DL x = 0)
    (hL₀_Γ : ∀ x ∈ U, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ Γ_DL x = 0)
    (hboost_norm : ∀ x ∈ U, |Γ_DL x * gradNormSq4 g r_fn x - (r_fn x) ^ 2| ≤ C_collar * |r_fn x| ^ 3)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_H : ∀ θ : ℝ, MapsTo (ΦZ θ) H H)
    (hΦZ_zero : ∀ x ∈ U, ΦZ 0 x = x)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x))
    (hΦZ_per : ∀ x ∈ U, ΦZ (2 * Real.pi) x = x)
    (hΦZ_eff : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∃ x ∈ H, ΦZ θ x ≠ x)
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0)
    (hTZ : ∀ x ∈ U, lieBracket4 T Z x = 0)
    (hFlows : ∀ s θ : ℝ, ∀ x ∈ U, ΦT s (ΦZ θ x) = ΦZ θ (ΦT s x))
    (hL₀_cal : ∀ x ∈ U, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ r_aff x = 1)
    (hKL₀ : ∀ x ∈ H, bilinForm4 (g x) (T x - Ω_rot • Z x) (L₀ x) = 1)
    (hL₀_null : ∀ x ∈ U, quadForm4 (g x) (L₀ x) = 0)
    (hL₀_geod : ∀ x ∈ U, covDerivVec4 g L₀ L₀ x = 0)
    (hL₀Z : ∀ x ∈ U, lieBracket4 L₀ Z x = 0)
    (hL₀T : ∀ x ∈ U, lieBracket4 L₀ T x = 0)
    (hL₀_gauge : ∀ x ∈ U, ∀ ν : Fin 4, ∑ μ : Fin 4, L₀ x μ * lieDerivMetric4 Z g x μ ν = 0)
    (hK_ne : ∀ x ∈ H, (T x - Ω_rot • Z x) ≠ 0)
    (hK_null : ∀ x ∈ H, quadForm4 (g x) (T x - Ω_rot • Z x) = 0)
    (hK_norm : ∀ x ∈ H, ∃ α : ℝ, α ≠ 0 ∧
      ∀ ν : Fin 4, (∑ μ : Fin 4, g x μ ν * (T x - Ω_rot • Z x) μ) = α * pderiv4 ν r_fn x)
    (hK_geod : ∀ x ∈ H,
      covDerivVec4 g (fun z => T z - Ω_rot • Z z) (fun z => T z - Ω_rot • Z z) x = 0)
    (hjets : ∀ m : ℕ, ∀ x ∈ H, ∀ μ ν : Fin 4,
      iterLieScalar4 m L₀ (fun z => lieDerivMetric4 Z g z μ ν) x = 0) :
    ∃ r₁ : ℝ,
      0 < r₁ ∧
      r₁ ≤ min r₀ (1 / (2 * C_collar)) ∧
      IsKillingField4 Z g (boostedSubcollar4 U r_fn r₁) := by
  sorry

/-- **4D Vacuum Bianchi Wave–Transport Subcollar Killing Theorem (`0 sorry` assembly over
`r_fn_flow_invariant_of_boosted_collar`, `subcollar_open_and_equivariant_of_boosted_collar`, and
`exists_killing_radius_of_equivariant_boosted_collar`)**:
Produces an open `(ΦT, ΦZ)`-invariant sub-collar `U' = boostedSubcollar4 U r_fn r₁ ⊆ U` around `H`
on which `ℒ_Z g = 0`. -/
theorem exists_killing_subcollar_of_equivariant_boosted_collar
    {g : Sym2Field4} {T Z L₀ : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4}
    {Ω H U : Set Vec4} {f_H r_aff r_fn Γ_DL : Vec4 → ℝ} {ι : Vec3 → Vec4}
    {Ω_rot a₀ r₀ C_collar : ℝ}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    (hOpen : IsOpen U) (hU_Ω : U ⊆ Ω) (hH_U : H ⊆ U)
    (hΩ_ne : Ω_rot ≠ 0) (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hCc : 0 < C_collar)
    (hΦT_U : ∀ s : ℝ, MapsTo (ΦT s) U U)
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hra_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_aff U)
    (hrf_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U)
    (hΓ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Γ_DL U)
    (hH_rf : H = {x ∈ U | r_fn x = 0})
    (hH_ra : H = {x ∈ U | r_aff x = 0})
    (hrf_lt : ∀ x ∈ U, |r_fn x| < r₀)
    (hrf_reg : ∀ x ∈ H, ∃ μ : Fin 4, pderiv4 μ r_fn x ≠ 0)
    (hrf_null : ∀ x ∈ H, gradNormSq4 g r_fn x = 0)
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (hrf_def : ∀ x ∈ U, r_fn x = r_aff x / Γ_DL x)
    (hra_ΦT : ∀ s : ℝ, ∀ x ∈ U, r_aff (ΦT s x) = r_aff x)
    (hra_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, r_aff (ΦZ θ x) = r_aff x)
    (hΓ_ΦT : ∀ s : ℝ, ∀ x ∈ U, Γ_DL (ΦT s x) = Γ_DL x)
    (hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ θ x) = Γ_DL x)
    (hT_Γ : ∀ x ∈ U, ∑ μ : Fin 4, T x μ * pderiv4 μ Γ_DL x = 0)
    (hZ_Γ : ∀ x ∈ U, ∑ μ : Fin 4, Z x μ * pderiv4 μ Γ_DL x = 0)
    (hL₀_Γ : ∀ x ∈ U, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ Γ_DL x = 0)
    (hboost_norm : ∀ x ∈ U, |Γ_DL x * gradNormSq4 g r_fn x - (r_fn x) ^ 2| ≤ C_collar * |r_fn x| ^ 3)
    (hΦZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ΦZ) ((Set.univ : Set ℝ) ×ˢ U))
    (hΦZ_U : ∀ θ : ℝ, MapsTo (ΦZ θ) U U)
    (hΦZ_H : ∀ θ : ℝ, MapsTo (ΦZ θ) H H)
    (hΦZ_zero : ∀ x ∈ U, ΦZ 0 x = x)
    (hΦZ_add : ∀ θ₁ θ₂ : ℝ, ∀ x ∈ U, ΦZ (θ₁ + θ₂) x = ΦZ θ₁ (ΦZ θ₂ x))
    (hΦZ_per : ∀ x ∈ U, ΦZ (2 * Real.pi) x = x)
    (hΦZ_eff : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∃ x ∈ H, ΦZ θ x ≠ x)
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0)
    (hTZ : ∀ x ∈ U, lieBracket4 T Z x = 0)
    (hFlows : ∀ s θ : ℝ, ∀ x ∈ U, ΦT s (ΦZ θ x) = ΦZ θ (ΦT s x))
    (hL₀_cal : ∀ x ∈ U, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ r_aff x = 1)
    (hKL₀ : ∀ x ∈ H, bilinForm4 (g x) (T x - Ω_rot • Z x) (L₀ x) = 1)
    (hL₀_null : ∀ x ∈ U, quadForm4 (g x) (L₀ x) = 0)
    (hL₀_geod : ∀ x ∈ U, covDerivVec4 g L₀ L₀ x = 0)
    (hL₀Z : ∀ x ∈ U, lieBracket4 L₀ Z x = 0)
    (hL₀T : ∀ x ∈ U, lieBracket4 L₀ T x = 0)
    (hL₀_gauge : ∀ x ∈ U, ∀ ν : Fin 4, ∑ μ : Fin 4, L₀ x μ * lieDerivMetric4 Z g x μ ν = 0)
    (hK_ne : ∀ x ∈ H, (T x - Ω_rot • Z x) ≠ 0)
    (hK_null : ∀ x ∈ H, quadForm4 (g x) (T x - Ω_rot • Z x) = 0)
    (hK_norm : ∀ x ∈ H, ∃ α : ℝ, α ≠ 0 ∧
      ∀ ν : Fin 4, (∑ μ : Fin 4, g x μ ν * (T x - Ω_rot • Z x) μ) = α * pderiv4 ν r_fn x)
    (hK_geod : ∀ x ∈ H,
      covDerivVec4 g (fun z => T z - Ω_rot • Z z) (fun z => T z - Ω_rot • Z z) x = 0)
    (hjets : ∀ m : ℕ, ∀ x ∈ H, ∀ μ ν : Fin 4,
      iterLieScalar4 m L₀ (fun z => lieDerivMetric4 Z g z μ ν) x = 0) :
    ∃ U' : Set Vec4,
      IsOpen U' ∧ U' ⊆ U ∧ H ⊆ U' ∧
      (∀ s : ℝ, MapsTo (ΦT s) U' U') ∧
      (∀ θ : ℝ, MapsTo (ΦZ θ) U' U') ∧
      IsKillingField4 Z g U' := by
  rcases exists_killing_radius_of_equivariant_boosted_collar hData
    hOpen hU_Ω hH_U hΩ_ne ha₀ hr₀ hCc hΦT_U
    hZ_sm hL₀_sm hra_sm hrf_sm hΓ_sm
    hH_rf hH_ra hrf_lt hrf_reg hrf_null
    hΓ_bds hrf_def hra_ΦT hra_ΦZ hΓ_ΦT hΓ_ΦZ hT_Γ hZ_Γ hL₀_Γ hboost_norm
    hΦZ_sm hΦZ_U hΦZ_H hΦZ_zero hΦZ_add hΦZ_per hΦZ_eff hΦZ_gen hTZ hFlows
    hL₀_cal hKL₀ hL₀_null hL₀_geod hL₀Z hL₀T hL₀_gauge
    hK_ne hK_null hK_norm hK_geod hjets with
    ⟨r₁, hr₁_pos, _, hKillZ⟩
  have hrf_inv := r_fn_flow_invariant_of_boosted_collar
    hΦT_U hΦZ_U hrf_def hra_ΦT hra_ΦZ hΓ_ΦT hΓ_ΦZ
  have hSub := subcollar_open_and_equivariant_of_boosted_collar
    hOpen hr₁_pos hrf_sm.continuousOn hH_rf hΦT_U hΦZ_U hrf_inv.1 hrf_inv.2
  exact ⟨boostedSubcollar4 U r_fn r₁, hSub.1, hSub.2.1, hSub.2.2.1, hSub.2.2.2.1, hSub.2.2.2.2,
    hKillZ⟩

/-- **Step 4 Theorem (Unique Continuation from Formal `∞`-Jet Axisymmetry to Genuine `C^∞` Collar
Isometry — `0 sorry` assembly over `exists_killing_subcollar_of_equivariant_boosted_collar` and
`periodicFlow_and_degenerateHorizon_of_subcollar_killing`)**:
Given full smooth 4D pure-vacuum rotating mean-degenerate horizon data
`RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι` together with a calibrated two-sided
equivariant boosted Gaussian null collar around `H` (`EquivariantBoostedCollar4 g T ΦT Ω H`),
there exist a `T`-invariant open collar neighborhood `U' ⊆ Ω` containing `H`, a smooth vector field
`Z` with effective `2π`-periodic `S¹` Killing flow `ΦZ` on `U'` commuting with `(T, ΦT)`, and a
nonzero angular velocity `Ω_rot ≠ 0` such that `K := fun x => T x - Ω_rot • Z x` makes `H` a
degenerate (`κ = 0`) Killing horizon on `U'` with affinely geodesic null generators. -/
theorem collar_killing_extension_of_equivariant_boosted_collar
    {g : Sym2Field4} {T : VecField4} {ΦT : ℝ → Vec4 → Vec4}
    {Ω H : Set Vec4} {f_H : Vec4 → ℝ} {ι : Vec3 → Vec4}
    (hData : RotatingMeanDegenerateHorizonData4 g T ΦT Ω H f_H ι)
    (hCollar : EquivariantBoostedCollar4 g T ΦT Ω H) :
    ∃ (U' : Set Vec4) (Z : VecField4) (ΦZ : ℝ → Vec4 → Vec4) (Ω_rot : ℝ),
      U' ⊆ Ω ∧
      Ω_rot ≠ 0 ∧
      IsEffectivePeriodicKillingFlow4 g T ΦT Z ΦZ U' H ∧
      IsDegenerateKillingHorizon4 g (fun x => T x - Ω_rot • Z x) U' H := by
  rcases hCollar.exists_collar with
    ⟨U, Z, L₀, ΦZ, r_aff, r_fn, Γ_DL, Ω_rot, a₀, r₀, C_collar,
     hOpen, hU_Ω, hH_U, hΩ_ne, ha₀, hr₀, hCc, hΦT_U,
     hZ_sm, hL₀_sm, hra_sm, hrf_sm, hΓ_sm,
     hH_rf, hH_ra, hrf_lt, hrf_reg, hrf_null,
     hΓ_bds, hrf_def, hra_ΦT, hra_ΦZ, hΓ_ΦT, hΓ_ΦZ, hT_Γ, hZ_Γ, hL₀_Γ, hboost_norm,
     hΦZ_sm, hΦZ_U, hΦZ_H, hΦZ_zero, hΦZ_add, hΦZ_per, hΦZ_eff, hΦZ_gen, hTZ, hFlows,
     hL₀_cal, hKL₀, hL₀_null, hL₀_geod, hL₀Z, hL₀T, hL₀_gauge,
     hK_ne, hK_null, hK_norm, hK_geod, hjets⟩
  rcases exists_killing_subcollar_of_equivariant_boosted_collar hData
    hOpen hU_Ω hH_U hΩ_ne ha₀ hr₀ hCc hΦT_U
    hZ_sm hL₀_sm hra_sm hrf_sm hΓ_sm
    hH_rf hH_ra hrf_lt hrf_reg hrf_null
    hΓ_bds hrf_def hra_ΦT hra_ΦZ hΓ_ΦT hΓ_ΦZ hT_Γ hZ_Γ hL₀_Γ hboost_norm
    hΦZ_sm hΦZ_U hΦZ_H hΦZ_zero hΦZ_add hΦZ_per hΦZ_eff hΦZ_gen hTZ hFlows
    hL₀_cal hKL₀ hL₀_null hL₀_geod hL₀Z hL₀T hL₀_gauge
    hK_ne hK_null hK_norm hK_geod hjets with
    ⟨U', hOpen', hU'_U, hH_U', hΦT_U', hΦZ_U', hKillZ⟩
  have hAsm := periodicFlow_and_degenerateHorizon_of_subcollar_killing hData
    hOpen' hU'_U hU_Ω hH_U' hΦT_U' hΦZ_U' hZ_sm hrf_sm hH_rf hrf_reg hrf_null
    hΦZ_sm hΦZ_H hΦZ_zero hΦZ_add hΦZ_per hΦZ_eff hΦZ_gen hTZ hFlows
    hK_ne hK_null hK_norm hK_geod hKillZ
  exact ⟨U', Z, ΦZ, Ω_rot, Subset.trans hU'_U hU_Ω, hΩ_ne, hAsm.1, hAsm.2⟩

end TruthMines.RotatingDegenerateHawkingRigidity
