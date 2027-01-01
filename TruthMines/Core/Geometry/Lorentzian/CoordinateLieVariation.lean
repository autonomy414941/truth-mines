/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.CoordinateLowerTensorPullback
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Lie variation of the coordinate Levi-Civita connection

The Yano–Palatini metric variation formula and the corresponding curvature
variation are the shared finite-coordinate identities behind Killing
transport. The proofs specialize to the existing four- and five-dimensional
metric and curvature fields, rather than expanding a fixed set of components.
The algebra holds for any family of constant directions. Its geometric
interpretation is in an actual coordinate frame, as in both consumers.
The MIT source is the established horizon-rigidity implementations.
-/

@[expose] public noncomputable section

open Filter Finset Matrix Set
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

namespace TruthMines.Core.Geometry.Lorentzian.Coordinate

section

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [DecidableEq ι] (e : ι → E)

local notation "D" => partialAlong e
local notation "Γ" => christoffel (partialAlong e)

/-- Components of the Lie derivative of a covariant metric under the vector
field with coordinate components Z. -/
def lieMetric (Z : E → ι → ℝ) (g : E → Matrix ι ι ℝ)
    (x : E) (μ ν : ι) : ℝ :=
  (∑ σ, Z x σ * D σ (fun z => g z μ ν) x) +
  (∑ σ, g x σ ν * D μ (fun z => Z z σ) x) +
  (∑ σ, g x μ σ * D ν (fun z => Z z σ) x)

/-- Lie derivative of the connection, including the inhomogeneous second
derivative of the vector field. -/
def lieConnection (Z : E → ι → ℝ) (g : E → Matrix ι ι ℝ)
    (x : E) (σ μ ν : ι) : ℝ :=
  (∑ α, Z x α * D α (fun z => Γ g z σ μ ν) x) -
  (∑ α, Γ g x α μ ν * D α (fun z => Z z σ) x) +
  (∑ α, Γ g x σ α ν * D μ (fun z => Z z α) x) +
  (∑ α, Γ g x σ μ α * D ν (fun z => Z z α) x) +
  D μ (D ν (fun z => Z z σ)) x

local notation "L" => lieMetric e
local notation "C" => lieConnection e
local notation "P" => coordinateCovariantTwo e

private lemma smooth_diffAt {U : Set E} (ho : IsOpen U) {x : E} (hx : x ∈ U)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)

omit [Fintype ι] [DecidableEq ι] in
private lemma smooth_partial {U : Set E} (ho : IsOpen U) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (i : ι) : ContDiffOn ℝ ∞ (D i f) U :=
  (hf.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const

omit [Fintype ι] [DecidableEq ι] in
private lemma partial_diffAt {U : Set E} (ho : IsOpen U) {x : E} (hx : x ∈ U)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) (i : ι) :
    DifferentiableAt ℝ (D i f) x :=
  smooth_diffAt ho hx (smooth_partial e ho hf i)

omit [Fintype ι] [DecidableEq ι] in
private lemma partial_const_mul (c : ℝ) {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (i : ι) :
    D i (fun z => c * f z) x = c * D i f x := by
  rw [partialAlong_mul e (differentiableAt_const c) hf, partialAlong_const e]
  ring

private lemma lower_metric_christoffel {U : Set E} {g : E → Matrix ι ι ℝ}
    (hdet : ∀ z ∈ U, (g z).det ≠ 0) {x : E} (hx : x ∈ U) (τ μ ν : ι) :
    ∑ σ, g x τ σ * Γ g x σ μ ν =
      (1 / 2 : ℝ) * (D μ (fun z => g z ν τ) x +
        D ν (fun z => g z μ τ) x - D τ (fun z => g z μ ν) x) :=
  lower_christoffel D (hdet x hx) τ μ ν

omit [DecidableEq ι] in
lemma lieMetric_symm {U : Set E} (hOpen : IsOpen U) {g : E → Matrix ι ι ℝ} {Z : E → ι → ℝ}
    (hSymm : ∀ z ∈ U, (g z).IsSymm) {x : E} (hx : x ∈ U) (μ ν : ι) :
    L Z g x μ ν = L Z g x ν μ := by
  have hgs : ∀ a b : ι, g x a b = g x b a := fun a b => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm x hx) b) a
  unfold lieMetric
  have h1 : (∑ σ : ι, Z x σ * D σ (fun z => g z μ ν) x) =
      ∑ σ : ι, Z x σ * D σ (fun z => g z ν μ) x := by
    refine Finset.sum_congr rfl fun σ _ => by rw [partial_symm e hOpen hSymm hx σ μ ν]
  have h2 : (∑ σ : ι, g x σ ν * D μ (fun z => Z z σ) x) =
      ∑ σ : ι, g x ν σ * D μ (fun z => Z z σ) x := by
    refine Finset.sum_congr rfl fun σ _ => by rw [hgs σ ν]
  have h3 : (∑ σ : ι, g x μ σ * D ν (fun z => Z z σ) x) =
      ∑ σ : ι, g x σ μ * D ν (fun z => Z z σ) x := by
    refine Finset.sum_congr rfl fun σ _ => by rw [hgs μ σ]
  linarith

/-- **Yano–Palatini Christoffel Lie-Derivative Identity**
(Ionescu–Klainerman, `arXiv:1108.3575v1`, Lemma 2.2):
For any smooth symmetric nonsingular finite-coordinate metric `g` and smooth vector field `Z` on an open set `U`,
`(ℒ_Z Γ)^σ_{μν} = (1/2) g^{στ} (∇_μ (ℒ_Z g)_{ντ} + ∇_ν (ℒ_Z g)_{μτ} - ∇_τ (ℒ_Z g)_{μν})`. -/
theorem lieConnection_eq_palatini
    {U : Set E} (hOpen : IsOpen U) {g : E → Matrix ι ι ℝ} {Z : E → ι → ℝ}
    (hg : ∀ μ ν : ι, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z z i) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : E} (hx : x ∈ U) (σ μ ν : ι) :
    C Z g x σ μ ν =
      (1 / 2 : ℝ) * ∑ τ : ι, (g x)⁻¹ σ τ *
        (P g (L Z g) x μ ν τ +
         P g (L Z g) x ν μ τ -
         P g (L Z g) x τ μ ν) := by
  have hgs : ∀ a b : ι, g x a b = g x b a := fun a b => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm x hx) b) a
  have hgd (a b : ι) := smooth_diffAt hOpen hx (hg a b)
  have hpgd (c a b : ι) := partial_diffAt e hOpen hx (hg a b) c
  have hZd (a : ι) := smooth_diffAt hOpen hx (hZ a)
  have hpZd (c a : ι) := partial_diffAt e hOpen hx (hZ a) c
  have hΓd (s a b : ι) := smooth_diffAt hOpen hx (smooth_christoffel e hOpen hg hdet s a b)
  have hlow : ∀ τ : ι,
      ∑ ρ : ι, g x τ ρ * C Z g x ρ μ ν =
        (1 / 2 : ℝ) *
          (P g (L Z g) x μ ν τ +
           P g (L Z g) x ν μ τ -
           P g (L Z g) x τ μ ν) := by
    intro τ
    have hd_low : ∀ α : ι,
        ∑ ρ : ι, g x τ ρ * D α (fun z => Γ g z ρ μ ν) x =
          (1 / 2 : ℝ) * (D α (D μ (fun z => g z ν τ)) x +
            D α (D ν (fun z => g z μ τ)) x -
            D α (D τ (fun z => g z μ ν)) x) -
          ∑ ρ : ι, D α (fun z => g z τ ρ) x * Γ g x ρ μ ν := by
      intro α
      have hev : (fun z => ∑ ρ : ι, g z τ ρ * Γ g z ρ μ ν) =ᶠ[nhds x]
          fun z => (1 / 2 : ℝ) * (D μ (fun w => g w ν τ) z +
            D ν (fun w => g w μ τ) z - D τ (fun w => g w μ ν) z) := by
        filter_upwards [hOpen.mem_nhds hx] with z hz
        exact lower_metric_christoffel e hdet hz τ μ ν
      have h1 := partialAlong_congr_nhds e hev α
      rw [partialAlong_sum e univ (f := fun ρ z => g z τ ρ * Γ g z ρ μ ν)
        (fun ρ _ => (hgd τ ρ).fun_mul (hΓd ρ μ ν)) α] at h1
      have h1L : (∑ ρ : ι, D α (fun z => g z τ ρ * Γ g z ρ μ ν) x) =
          (∑ ρ : ι, D α (fun z => g z τ ρ) x * Γ g x ρ μ ν) +
          (∑ ρ : ι, g x τ ρ * D α (fun z => Γ g z ρ μ ν) x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ρ _ => partialAlong_mul e (hgd τ ρ) (hΓd ρ μ ν) α
      have h1R : D α (fun z => (1 / 2 : ℝ) * (D μ (fun w => g w ν τ) z +
            D ν (fun w => g w μ τ) z - D τ (fun w => g w μ ν) z)) x =
          (1 / 2 : ℝ) * (D α (D μ (fun z => g z ν τ)) x +
            D α (D ν (fun z => g z μ τ)) x -
            D α (D τ (fun z => g z μ ν)) x) := by
        rw [partial_const_mul e (1 / 2 : ℝ) (((hpgd μ ν τ).fun_add (hpgd ν μ τ)).fun_sub (hpgd τ μ ν)) α,
            partialAlong_sub e ((hpgd μ ν τ).fun_add (hpgd ν μ τ)) (hpgd τ μ ν) α,
            partialAlong_add e (hpgd μ ν τ) (hpgd ν μ τ) α]
      linarith
    have hd_pi : ∀ c a b : ι,
        D c (fun z => L Z g z a b) x =
          (∑ α : ι, (D c (fun z => Z z α) x * D α (fun z => g z a b) x +
            Z x α * D c (D α (fun z => g z a b)) x)) +
          (∑ α : ι, (D c (fun z => g z α b) x * D a (fun z => Z z α) x +
            g x α b * D c (D a (fun z => Z z α)) x)) +
          (∑ α : ι, (D c (fun z => g z a α) x * D b (fun z => Z z α) x +
            g x a α * D c (D b (fun z => Z z α)) x)) := by
      intro c a b
      unfold lieMetric
      have hs1 : DifferentiableAt ℝ (fun z => ∑ σ : ι, Z z σ * D σ (fun w => g w a b) z) x :=
        DifferentiableAt.fun_sum fun σ _ => (hZd σ).fun_mul (hpgd σ a b)
      have hs2 : DifferentiableAt ℝ (fun z => ∑ σ : ι, g z σ b * D a (fun w => Z w σ) z) x :=
        DifferentiableAt.fun_sum fun σ _ => (hgd σ b).fun_mul (hpZd a σ)
      have hs3 : DifferentiableAt ℝ (fun z => ∑ σ : ι, g z a σ * D b (fun w => Z w σ) z) x :=
        DifferentiableAt.fun_sum fun σ _ => (hgd a σ).fun_mul (hpZd b σ)
      rw [partialAlong_add e (hs1.fun_add hs2) hs3 c, partialAlong_add e hs1 hs2 c,
          partialAlong_sum e univ (f := fun σ z => Z z σ * D σ (fun w => g w a b) z)
            (fun σ _ => (hZd σ).fun_mul (hpgd σ a b)) c,
          partialAlong_sum e univ (f := fun σ z => g z σ b * D a (fun w => Z w σ) z)
            (fun σ _ => (hgd σ b).fun_mul (hpZd a σ)) c,
          partialAlong_sum e univ (f := fun σ z => g z a σ * D b (fun w => Z w σ) z)
            (fun σ _ => (hgd a σ).fun_mul (hpZd b σ)) c]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun σ _ => partialAlong_mul e (hZd σ) (hpgd σ a b) c
        · refine Finset.sum_congr rfl fun σ _ => partialAlong_mul e (hgd σ b) (hpZd a σ) c
      · refine Finset.sum_congr rfl fun σ _ => partialAlong_mul e (hgd a σ) (hpZd b σ) c
    have hΓpi_cancel :
        (∑ lam : ι, Γ g x lam μ ν * L Z g x lam τ) +
        (∑ lam : ι, Γ g x lam μ τ * L Z g x ν lam) +
        (∑ lam : ι, Γ g x lam ν μ * L Z g x lam τ) +
        (∑ lam : ι, Γ g x lam ν τ * L Z g x μ lam) -
        (∑ lam : ι, Γ g x lam τ μ * L Z g x lam ν) -
        (∑ lam : ι, Γ g x lam τ ν * L Z g x μ lam) =
        2 * ∑ ρ : ι, Γ g x ρ μ ν * L Z g x τ ρ := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [christoffel_symm e hOpen hSymm hx lam ν μ,
          christoffel_symm e hOpen hSymm hx lam τ μ,
          christoffel_symm e hOpen hSymm hx lam τ ν,
          lieMetric_symm e hOpen hSymm hx lam τ,
          lieMetric_symm e hOpen hSymm hx ν lam]
      ring
    have hLHS :
        ∑ ρ : ι, g x τ ρ * C Z g x ρ μ ν =
          (∑ α : ι, Z x α * ((1 / 2 : ℝ) * (D α (D μ (fun z => g z ν τ)) x +
            D α (D ν (fun z => g z μ τ)) x -
            D α (D τ (fun z => g z μ ν)) x))) -
          (∑ α : ι, ∑ ρ : ι, Z x α * D α (fun z => g z τ ρ) x * Γ g x ρ μ ν) -
          (∑ ρ : ι, ∑ α : ι, g x τ ρ * Γ g x α μ ν * D α (fun z => Z z ρ) x) +
          (∑ α : ι, ((1 / 2 : ℝ) * (D α (fun z => g z ν τ) x +
            D ν (fun z => g z α τ) x - D τ (fun z => g z α ν) x)) *
            D μ (fun z => Z z α) x) +
          (∑ α : ι, ((1 / 2 : ℝ) * (D μ (fun z => g z α τ) x +
            D α (fun z => g z μ τ) x - D τ (fun z => g z μ α) x)) *
            D ν (fun z => Z z α) x) +
          (∑ α : ι, g x τ α * D μ (D ν (fun z => Z z α)) x) := by
      unfold lieConnection
      have hdist : ∑ ρ : ι, g x τ ρ *
            ((∑ α : ι, Z x α * D α (fun z => Γ g z ρ μ ν) x) -
             (∑ α : ι, Γ g x α μ ν * D α (fun z => Z z ρ) x) +
             (∑ α : ι, Γ g x ρ α ν * D μ (fun z => Z z α) x) +
             (∑ α : ι, Γ g x ρ μ α * D ν (fun z => Z z α) x) +
             D μ (D ν (fun z => Z z ρ)) x) =
          (∑ α : ι, Z x α * (∑ ρ : ι, g x τ ρ * D α (fun z => Γ g z ρ μ ν) x)) -
          (∑ ρ : ι, ∑ α : ι, g x τ ρ * Γ g x α μ ν * D α (fun z => Z z ρ) x) +
          (∑ α : ι, (∑ ρ : ι, g x τ ρ * Γ g x ρ α ν) * D μ (fun z => Z z α) x) +
          (∑ α : ι, (∑ ρ : ι, g x τ ρ * Γ g x ρ μ α) * D ν (fun z => Z z α) x) +
          (∑ α : ι, g x τ α * D μ (D ν (fun z => Z z α)) x) := by
        simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm (f := fun ρ α => g x τ ρ * (Z x α * D α (fun z => Γ g z ρ μ ν) x)),
          Finset.sum_comm (f := fun ρ α => g x τ ρ * (Γ g x ρ α ν * D μ (fun z => Z z α) x)),
          Finset.sum_comm (f := fun ρ α => g x τ ρ * (Γ g x ρ μ α * D ν (fun z => Z z α) x))]
        simp only [mul_assoc, mul_left_comm]
      rw [hdist]
      simp_rw [hd_low, lower_metric_christoffel e hdet hx]
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    have hRHS :
        (1 / 2 : ℝ) *
          (P g (L Z g) x μ ν τ +
           P g (L Z g) x ν μ τ -
           P g (L Z g) x τ μ ν) =
        (1 / 2 : ℝ) * (D μ (fun z => L Z g z ν τ) x +
          D ν (fun z => L Z g z μ τ) x -
          D τ (fun z => L Z g z μ ν) x) -
        ∑ ρ : ι, Γ g x ρ μ ν * L Z g x τ ρ := by
      unfold coordinateCovariantTwo
      linarith [hΓpi_cancel]
    have hΓpi_expand :
        ∑ ρ : ι, Γ g x ρ μ ν * L Z g x τ ρ =
          (∑ α : ι, ∑ ρ : ι, Z x α * D α (fun z => g z τ ρ) x * Γ g x ρ μ ν) +
          (∑ α : ι, ((1 / 2 : ℝ) * (D μ (fun z => g z ν α) x +
            D ν (fun z => g z μ α) x - D α (fun z => g z μ ν) x)) *
            D τ (fun z => Z z α) x) +
          (∑ ρ : ι, ∑ α : ι, g x τ ρ * Γ g x α μ ν * D α (fun z => Z z ρ) x) := by
      unfold lieMetric
      have h1 : ∑ ρ : ι, Γ g x ρ μ ν *
            ((∑ α : ι, Z x α * D α (fun z => g z τ ρ) x) +
             (∑ α : ι, g x α ρ * D τ (fun z => Z z α) x) +
             (∑ α : ι, g x τ α * D ρ (fun z => Z z α) x)) =
          (∑ α : ι, ∑ ρ : ι, Z x α * D α (fun z => g z τ ρ) x * Γ g x ρ μ ν) +
          (∑ α : ι, (∑ ρ : ι, g x α ρ * Γ g x ρ μ ν) * D τ (fun z => Z z α) x) +
          (∑ ρ : ι, ∑ α : ι, g x τ ρ * Γ g x α μ ν * D α (fun z => Z z ρ) x) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm (f := fun ρ α => Γ g x ρ μ ν * (Z x α * D α (fun z => g z τ ρ) x)),
          Finset.sum_comm (f := fun ρ α => Γ g x ρ μ ν * (g x α ρ * D τ (fun z => Z z α) x)),
          Finset.sum_comm (f := fun ρ α => Γ g x ρ μ ν * (g x τ α * D ρ (fun z => Z z α) x))]
        simp only [mul_assoc, mul_left_comm, mul_comm]
      rw [h1]
      simp_rw [lower_metric_christoffel e hdet hx]
    rw [hLHS, hRHS, hΓpi_expand, hd_pi μ ν τ, hd_pi ν μ τ, hd_pi τ μ ν]
    have hdiff_zero :
        ((∑ α : ι, Z x α * ((1 / 2 : ℝ) * (D α (D μ (fun z => g z ν τ)) x +
            D α (D ν (fun z => g z μ τ)) x -
            D α (D τ (fun z => g z μ ν)) x))) +
         (∑ α : ι, ((1 / 2 : ℝ) * (D α (fun z => g z ν τ) x +
            D ν (fun z => g z α τ) x - D τ (fun z => g z α ν) x)) *
            D μ (fun z => Z z α) x) +
         (∑ α : ι, ((1 / 2 : ℝ) * (D μ (fun z => g z α τ) x +
            D α (fun z => g z μ τ) x - D τ (fun z => g z μ α) x)) *
            D ν (fun z => Z z α) x) +
         (∑ α : ι, g x τ α * D μ (D ν (fun z => Z z α)) x) +
         (∑ α : ι, ((1 / 2 : ℝ) * (D μ (fun z => g z ν α) x +
            D ν (fun z => g z μ α) x - D α (fun z => g z μ ν) x)) *
            D τ (fun z => Z z α) x)) -
        ((1 / 2 : ℝ) * (
          ((∑ α : ι, (D μ (fun z => Z z α) x * D α (fun z => g z ν τ) x +
            Z x α * D μ (D α (fun z => g z ν τ)) x)) +
           (∑ α : ι, (D μ (fun z => g z α τ) x * D ν (fun z => Z z α) x +
            g x α τ * D μ (D ν (fun z => Z z α)) x)) +
           (∑ α : ι, (D μ (fun z => g z ν α) x * D τ (fun z => Z z α) x +
            g x ν α * D μ (D τ (fun z => Z z α)) x))) +
          ((∑ α : ι, (D ν (fun z => Z z α) x * D α (fun z => g z μ τ) x +
            Z x α * D ν (D α (fun z => g z μ τ)) x)) +
           (∑ α : ι, (D ν (fun z => g z α τ) x * D μ (fun z => Z z α) x +
            g x α τ * D ν (D μ (fun z => Z z α)) x)) +
           (∑ α : ι, (D ν (fun z => g z μ α) x * D τ (fun z => Z z α) x +
            g x μ α * D ν (D τ (fun z => Z z α)) x))) -
          ((∑ α : ι, (D τ (fun z => Z z α) x * D α (fun z => g z μ ν) x +
            Z x α * D τ (D α (fun z => g z μ ν)) x)) +
           (∑ α : ι, (D τ (fun z => g z α ν) x * D μ (fun z => Z z α) x +
            g x α ν * D τ (D μ (fun z => Z z α)) x)) +
           (∑ α : ι, (D τ (fun z => g z μ α) x * D ν (fun z => Z z α) x +
            g x μ α * D τ (D ν (fun z => Z z α)) x))))) = 0 := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      convert Finset.sum_const_zero with α _
      rw [partial_comm e hOpen (hg ν τ) hx μ α,
          partial_comm e hOpen (hg μ τ) hx ν α,
          partial_comm e hOpen (hg μ ν) hx τ α,
          partial_comm e hOpen (hZ α) hx ν μ,
          partial_comm e hOpen (hZ α) hx τ μ,
          partial_comm e hOpen (hZ α) hx τ ν,
          hgs α τ, hgs α ν, hgs μ α,
          partial_symm e hOpen hSymm hx τ α ν,
          partial_symm e hOpen hSymm hx τ μ α,
          partial_symm e hOpen hSymm hx μ ν α,
          partial_symm e hOpen hSymm hx ν μ α]
      ring
    linarith [hdiff_zero]
  have hr : C Z g x σ μ ν = ∑ τ, (g x)⁻¹ σ τ * ∑ ρ, g x τ ρ * C Z g x ρ μ ν := by
    change C Z g x σ μ ν = ((g x)⁻¹ *ᵥ ((g x) *ᵥ (fun ρ => C Z g x ρ μ ν))) σ
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet x hx)), Matrix.one_mulVec]
  rw [hr]
  simp_rw [hlow]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ _ => by ring

/-- Lie derivative of the genuine curvature components (one upper and
three lower indices, with the same sign convention as Coordinate.riemann). -/
def lieCurvature (Z : E → ι → ℝ) (g : E → Matrix ι ι ℝ)
    (x : E) (σ ρ μ ν : ι) : ℝ :=
  (∑ α, Z x α * D α (fun z => riemann D (Γ g) z σ ρ μ ν) x) -
  (∑ α, riemann D (Γ g) x α ρ μ ν * D α (fun z => Z z σ) x) +
  (∑ α, riemann D (Γ g) x σ α μ ν * D ρ (fun z => Z z α) x) +
  (∑ α, riemann D (Γ g) x σ ρ α ν * D μ (fun z => Z z α) x) +
  (∑ α, riemann D (Γ g) x σ ρ μ α * D ν (fun z => Z z α) x)

/-- Two lower slots in the already existing native mixed tensor derivative. -/
theorem coordinateCovariant12_components (g : E → Matrix ι ι ℝ)
    (B : E → ι → ι → ι → ℝ) (x : E) (α σ ν ρ : ι) :
    coordinateCovariant e g (fun z a i => B z a (i 0) (i 1)) x α σ ![ν, ρ] =
      D α (fun z => B z σ ν ρ) x +
      (∑ l, Γ g x σ α l * B x l ν ρ) -
      (∑ l, Γ g x l α ν * B x σ l ρ) -
      (∑ l, Γ g x l α ρ * B x σ ν l) := by
  unfold coordinateCovariant covariantSlot
  simp [Fin.sum_univ_two, Function.update, sub_sub]

/-- Yano curvature variation (1957, Ch. I, §4, equations (4.12)–(4.14),
with zero torsion): Lie differentiation of the actual Riemann
tensor is the covariant exterior derivative of the varied connection.
The hypotheses are those of a smooth nondegenerate metric in a fixed
coordinate frame, not an assumed curvature equation. -/
theorem lieCurvature_eq_covariant_lieConnection
    {U : Set E} (hOpen : IsOpen U) {g : E → Matrix ι ι ℝ} {Z : E → ι → ℝ}
    (hg : ∀ μ ν : ι, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z z i) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : E} (hx : x ∈ U) (σ ρ μ ν : ι) :
    lieCurvature e Z g x σ ρ μ ν =
      coordinateCovariant e g (fun z a i => C Z g z a (i 0) (i 1)) x μ σ ![ν, ρ] -
      coordinateCovariant e g (fun z a i => C Z g z a (i 0) (i 1)) x ν σ ![μ, ρ] := by
  have hΓ_sm := smooth_christoffel e hOpen hg hdet
  have hZd (a : ι) := smooth_diffAt hOpen hx (hZ a)
  have hpZd (c a : ι) := partial_diffAt e hOpen hx (hZ a) c
  have hppZd : ∀ d c a : ι, DifferentiableAt ℝ (D d (D c (fun z => Z z a))) x :=
    fun d c a =>
      ((smooth_partial e hOpen
        (smooth_partial e hOpen (hZ a) c) d).contDiffAt
          (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hΓd (s a b : ι) := smooth_diffAt hOpen hx (hΓ_sm s a b)
  have hpΓd : ∀ c s a b : ι, DifferentiableAt ℝ (D c (fun z => Γ g z s a b)) x :=
    fun c s a b =>
      ((smooth_partial e hOpen (hΓ_sm s a b) c).contDiffAt
        (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hd_riem : ∀ α : ι,
      D α (fun z => riemann D (Γ g) z σ ρ μ ν) x =
        D α (D μ (fun z => Γ g z σ ν ρ)) x -
        D α (D ν (fun z => Γ g z σ μ ρ)) x +
        ∑ lam : ι,
          ((D α (fun z => Γ g z σ μ lam) x * Γ g x lam ν ρ +
            Γ g x σ μ lam * D α (fun z => Γ g z lam ν ρ) x) -
           (D α (fun z => Γ g z σ ν lam) x * Γ g x lam μ ρ +
            Γ g x σ ν lam * D α (fun z => Γ g z lam μ ρ) x)) := by
    intro α
    unfold riemann
    have hq : DifferentiableAt ℝ (fun z => ∑ lam : ι,
        (Γ g z σ μ lam * Γ g z lam ν ρ -
         Γ g z σ ν lam * Γ g z lam μ ρ)) x :=
      DifferentiableAt.fun_sum fun lam _ =>
        ((hΓd σ μ lam).fun_mul (hΓd lam ν ρ)).fun_sub ((hΓd σ ν lam).fun_mul (hΓd lam μ ρ))
    rw [partialAlong_add e ((hpΓd μ σ ν ρ).fun_sub (hpΓd ν σ μ ρ)) hq α,
        partialAlong_sub e (hpΓd μ σ ν ρ) (hpΓd ν σ μ ρ) α,
        partialAlong_sum e univ (f := fun lam z =>
          Γ g z σ μ lam * Γ g z lam ν ρ -
          Γ g z σ ν lam * Γ g z lam μ ρ)
          (fun lam _ => ((hΓd σ μ lam).fun_mul (hΓd lam ν ρ)).fun_sub
            ((hΓd σ ν lam).fun_mul (hΓd lam μ ρ))) α]
    congr 1
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [partialAlong_sub e ((hΓd σ μ lam).fun_mul (hΓd lam ν ρ)) ((hΓd σ ν lam).fun_mul (hΓd lam μ ρ)) α,
        partialAlong_mul e (hΓd σ μ lam) (hΓd lam ν ρ) α,
        partialAlong_mul e (hΓd σ ν lam) (hΓd lam μ ρ) α]
  have hd_B : ∀ c a b : ι,
      D c (fun z => C Z g z σ a b) x =
        (∑ α : ι, (D c (fun z => Z z α) x * D α (fun z => Γ g z σ a b) x +
          Z x α * D c (D α (fun z => Γ g z σ a b)) x)) -
        (∑ α : ι, (D c (fun z => Γ g z α a b) x * D α (fun z => Z z σ) x +
          Γ g x α a b * D c (D α (fun z => Z z σ)) x)) +
        (∑ α : ι, (D c (fun z => Γ g z σ α b) x * D a (fun z => Z z α) x +
          Γ g x σ α b * D c (D a (fun z => Z z α)) x)) +
        (∑ α : ι, (D c (fun z => Γ g z σ a α) x * D b (fun z => Z z α) x +
          Γ g x σ a α * D c (D b (fun z => Z z α)) x)) +
        D c (D a (D b (fun z => Z z σ))) x := by
    intro c a b
    unfold lieConnection
    have ht1 : DifferentiableAt ℝ (fun z => ∑ α : ι, Z z α * D α (fun w => Γ g w σ a b) z) x :=
      DifferentiableAt.fun_sum fun α _ => (hZd α).fun_mul (hpΓd α σ a b)
    have ht2 : DifferentiableAt ℝ (fun z => ∑ α : ι, Γ g z α a b * D α (fun w => Z w σ) z) x :=
      DifferentiableAt.fun_sum fun α _ => (hΓd α a b).fun_mul (hpZd α σ)
    have ht3 : DifferentiableAt ℝ (fun z => ∑ α : ι, Γ g z σ α b * D a (fun w => Z w α) z) x :=
      DifferentiableAt.fun_sum fun α _ => (hΓd σ α b).fun_mul (hpZd a α)
    have ht5 : DifferentiableAt ℝ (fun z => ∑ α : ι, Γ g z σ a α * D b (fun w => Z w α) z) x :=
      DifferentiableAt.fun_sum fun α _ => (hΓd σ a α).fun_mul (hpZd b α)
    rw [partialAlong_add e (((ht1.fun_sub ht2).fun_add ht3).fun_add ht5) (hppZd a b σ) c,
        partialAlong_add e ((ht1.fun_sub ht2).fun_add ht3) ht5 c,
        partialAlong_add e (ht1.fun_sub ht2) ht3 c,
        partialAlong_sub e ht1 ht2 c,
        partialAlong_sum e univ (f := fun α z => Z z α * D α (fun w => Γ g w σ a b) z)
          (fun α _ => (hZd α).fun_mul (hpΓd α σ a b)) c,
        partialAlong_sum e univ (f := fun α z => Γ g z α a b * D α (fun w => Z w σ) z)
          (fun α _ => (hΓd α a b).fun_mul (hpZd α σ)) c,
        partialAlong_sum e univ (f := fun α z => Γ g z σ α b * D a (fun w => Z w α) z)
          (fun α _ => (hΓd σ α b).fun_mul (hpZd a α)) c,
        partialAlong_sum e univ (f := fun α z => Γ g z σ a α * D b (fun w => Z w α) z)
          (fun α _ => (hΓd σ a α).fun_mul (hpZd b α)) c]
    congr 1
    congr 1
    · congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun α _ => partialAlong_mul e (hZd α) (hpΓd α σ a b) c
        · refine Finset.sum_congr rfl fun α _ => partialAlong_mul e (hΓd α a b) (hpZd α σ) c
      · refine Finset.sum_congr rfl fun α _ => partialAlong_mul e (hΓd σ α b) (hpZd a α) c
    · refine Finset.sum_congr rfl fun α _ => partialAlong_mul e (hΓd σ a α) (hpZd b α) c
  rw [coordinateCovariant12_components, coordinateCovariant12_components]
  have htor :
      (∑ lam : ι, Γ g x lam μ ν * C Z g x σ lam ρ) =
      (∑ lam : ι, Γ g x lam ν μ * C Z g x σ lam ρ) := by
    refine Finset.sum_congr rfl fun lam _ => by
      rw [christoffel_symm e hOpen hSymm hx lam μ ν]
  rw [htor, hd_B μ ν ρ, hd_B ν μ ρ]
  unfold lieCurvature
  simp_rw [hd_riem]
  unfold lieConnection riemann
  have h3rd :
      D μ (D ν (D ρ (fun z => Z z σ))) x =
      D ν (D μ (D ρ (fun z => Z z σ))) x :=
    partial_comm e hOpen (smooth_partial e hOpen (hZ σ) ρ) hx μ ν
  rw [h3rd]
  have hΓ_comm_μ : ∀ α : ι,
      D μ (D α (fun z => Γ g z σ ν ρ)) x =
      D α (D μ (fun z => Γ g z σ ν ρ)) x :=
    fun α => partial_comm e hOpen (hΓ_sm σ ν ρ) hx μ α
  have hΓ_comm_ν : ∀ α : ι,
      D ν (D α (fun z => Γ g z σ μ ρ)) x =
      D α (D ν (fun z => Γ g z σ μ ρ)) x :=
    fun α => partial_comm e hOpen (hΓ_sm σ μ ρ) hx ν α
  have hZ_comm_νμ : ∀ α : ι,
      D ν (D μ (fun z => Z z α)) x =
      D μ (D ν (fun z => Z z α)) x :=
    fun α => partial_comm e hOpen (hZ α) hx ν μ
  simp_rw [hΓ_comm_μ, hΓ_comm_ν, hZ_comm_νμ]
  simp only [mul_add, mul_sub, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun l a => Γ g x σ μ l * (Z x a * D a (fun z => Γ g z l ν ρ) x)),
      Finset.sum_comm (f := fun l a => Γ g x σ μ l * (Γ g x a ν ρ * D a (fun z => Z z l) x)),
      Finset.sum_comm (f := fun l a => Γ g x σ μ l * (Γ g x l a ρ * D ν (fun z => Z z a) x)),
      Finset.sum_comm (f := fun l a => Γ g x σ μ l * (Γ g x l ν a * D ρ (fun z => Z z a) x)),
      Finset.sum_comm (f := fun l a => Γ g x σ ν l * (Z x a * D a (fun z => Γ g z l μ ρ) x)),
      Finset.sum_comm (f := fun l a => Γ g x σ ν l * (Γ g x a μ ρ * D a (fun z => Z z l) x)),
      Finset.sum_comm (f := fun l a => Γ g x σ ν l * (Γ g x l a ρ * D μ (fun z => Z z a) x)),
      Finset.sum_comm (f := fun l a => Γ g x σ ν l * (Γ g x l μ a * D ρ (fun z => Z z a) x)),
      Finset.sum_comm (f := fun l a => Γ g x l μ ρ * (Z x a * D a (fun z => Γ g z σ ν l) x)),
      Finset.sum_comm (f := fun l a => Γ g x l μ ρ * (Γ g x a ν l * D a (fun z => Z z σ) x)),
      Finset.sum_comm (f := fun l a => Γ g x l μ ρ * (Γ g x σ a l * D ν (fun z => Z z a) x)),
      Finset.sum_comm (f := fun l a => Γ g x l ν ρ * (Z x a * D a (fun z => Γ g z σ μ l) x)),
      Finset.sum_comm (f := fun l a => Γ g x l ν ρ * (Γ g x a μ l * D a (fun z => Z z σ) x)),
      Finset.sum_comm (f := fun l a => Γ g x l ν ρ * (Γ g x σ a l * D μ (fun z => Z z a) x))]
  simp only [mul_assoc, mul_left_comm, mul_comm]
  ring


end

end TruthMines.Core.Geometry.Lorentzian.Coordinate
