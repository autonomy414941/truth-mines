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
    (∫ φ in (0 : ℝ)..(2 * Real.pi), (circleAvg W) ^ 2) ≤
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
  have h_const_int : (∫ _φ in (0 : ℝ)..(2 * Real.pi), (circleAvg W) ^ 2) =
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
