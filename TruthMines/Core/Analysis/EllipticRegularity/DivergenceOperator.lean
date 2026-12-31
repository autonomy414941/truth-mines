/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import TruthMines.Core.Analysis.EllipticRegularity.Sobolev

/-!
# Uniformly Elliptic Divergence-Form Operators, Energy Estimates, Poincaré, and Lax–Milgram

This module defines second-order linear elliptic operators in divergence form on subsets
`U ⊆ EuclideanSpace ℝ (Fin n)`:

`L u = -∑_{i,j} ∂_j (a_{ij} ∂_i u) + ∑_i b_i ∂_i u + c u`,

with associated bilinear form

`B(u, v) = ∫_U (∑_{i,j} a_{ij} ∂_i u ∂_j v + ∑_i b_i ∂_i u v + c u v) dx`,

following L. C. Evans, *Partial Differential Equations* (2nd ed., AMS, 2010, Chapter 6: §§6.1–6.2,
Theorems 6.2.1, 6.2.2, and 6.2.3) and D. Gilbarg & N. S. Trudinger, *Elliptic Partial Differential
Equations of Second Order* (Springer, 2001, Chapter 8: §§8.1–8.2, Theorem 8.3).

## Main Definitions

* `DivergenceEllipticOp n`: coefficients `(a, b, c)` of a divergence-form operator on `ℝ^n`.
* `DivergenceEllipticOp.IsUniformlyEllipticOn L U θ`: uniform ellipticity `θ ∑ ξ_i² ≤ ∑ a_{ij} ξ_i ξ_j`.
* `DivergenceEllipticOp.IsBoundedCoeffsOn L U Λ B₀ C₀`: measurable coefficients with uniform `L^∞` bounds.
* `DivergenceEllipticOp.bilinearFormOn`, `IsWeakSolutionWithGradOn`, `IsWeakSolutionOn`:
  weak formulation tested against `C^∞_c(U)`.
* `DivergenceEllipticOp.toH1BilinForm` and `toH1ZeroBilinForm`: continuous bilinear forms on the
  Hilbert spaces `H1Space U` and `H1ZeroSpace U`.

## Main Results

* `IsWeakSolutionWithGradOn.bilinearFormOn_eq_of_ae_eq_zero_outside`: extension of the weak
  equation from `C^∞_c(U)` to any compactly supported `H¹(U)` test function.
* `DivergenceEllipticOp.garding_inequality`: energy estimate (Evans §6.2.2, Theorem 2).
* `poincare_inequality_of_subset_closedBall`: Poincaré inequality on any bounded domain for
  `u ∈ H¹₀(U)` (`n ≥ 1`).
* `DivergenceEllipticOp.existsUnique_weakSolution_shifted`: unique weak solvability of
  `L u + μ u = f` in `H¹₀(U)` for `μ ≥ γ` via Mathlib's `IsCoercive.continuousLinearEquivOfBilin`
  (Evans §6.2.2, Theorem 3 / Lax–Milgram).
* `DivergenceEllipticOp.existsUnique_weakSolution_dirichlet_of_bounded`: unshifted unique weak
  solvability of `-div(a ∇u) + c u = f` (`c ≥ 0`) on any bounded domain `U ⊆ ℝ^n` (`n ≥ 1`).
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped Topology ENNReal NNReal

namespace TruthMines.Core.Analysis.EllipticRegularity

variable {n : ℕ}

/-- Second-order linear partial differential operator in divergence form on `ℝ^n`:
`L u = -∑_{i,j} ∂_j (a_{ij} ∂_i u) + ∑_i b_i ∂_i u + c u`. -/
structure DivergenceEllipticOp (n : ℕ) where
  a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ
  b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ
  c : EuclideanSpace ℝ (Fin n) → ℝ

namespace DivergenceEllipticOp

/-- Shift the zeroth-order coefficient: `(L.shift μ) u = L u + μ u`. -/
def shift (L : DivergenceEllipticOp n) (μ : ℝ) : DivergenceEllipticOp n where
  a := L.a
  b := L.b
  c := fun x => L.c x + μ

/-- Pure principal-part divergence operator `-∑_{i,j} ∂_j (a_{ij} ∂_i u)`. -/
def principalPart (L : DivergenceEllipticOp n) : DivergenceEllipticOp n where
  a := L.a
  b := fun _ _ => 0
  c := fun _ => 0

/-- The negative Laplacian `-Δ u = -∑_i ∂_i (∂_i u)` in divergence form. -/
def negLaplacianOp (n : ℕ) : DivergenceEllipticOp n where
  a := fun _ i j => if i = j then 1 else 0
  b := fun _ _ => 0
  c := fun _ => 0

/-- Pointwise uniform ellipticity on `U` with ellipticity constant `θ > 0` (a pointwise-on-`U`
strengthening of the a.e. condition in Evans §6.1.1 eq. (5)). -/
def IsUniformlyEllipticOn (L : DivergenceEllipticOp n)
    (U : Set (EuclideanSpace ℝ (Fin n))) (θ : ℝ) : Prop :=
  0 < θ ∧ ∀ x ∈ U, ∀ ξ : Fin n → ℝ,
    θ * ∑ i : Fin n, (ξ i) ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, L.a x i j * ξ i * ξ j

/-- Measurability and pointwise uniform coefficient bounds on `U` (stronger than the a.e. `L^∞`
bounds in Evans §6.1.1). -/
def IsBoundedCoeffsOn (L : DivergenceEllipticOp n)
    (U : Set (EuclideanSpace ℝ (Fin n))) (Λ B₀ C₀ : ℝ) : Prop :=
  0 ≤ Λ ∧ 0 ≤ B₀ ∧ 0 ≤ C₀ ∧
  (∀ i j : Fin n, AEStronglyMeasurable (fun x => L.a x i j) (volume.restrict U)) ∧
  (∀ i : Fin n, AEStronglyMeasurable (fun x => L.b x i) (volume.restrict U)) ∧
  AEStronglyMeasurable L.c (volume.restrict U) ∧
  (∀ x ∈ U, ∀ i j : Fin n, |L.a x i j| ≤ Λ) ∧
  (∀ x ∈ U, ∀ i : Fin n, |L.b x i| ≤ B₀) ∧
  (∀ x ∈ U, |L.c x| ≤ C₀)

lemma IsUniformlyEllipticOn.mono {L : DivergenceEllipticOp n}
    {U V : Set (EuclideanSpace ℝ (Fin n))} {θ : ℝ}
    (h : L.IsUniformlyEllipticOn U θ) (hVU : V ⊆ U) : L.IsUniformlyEllipticOn V θ :=
  ⟨h.1, fun x hx => h.2 x (hVU hx)⟩

lemma IsUniformlyEllipticOn.shift {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} {θ : ℝ}
    (h : L.IsUniformlyEllipticOn U θ) (μ : ℝ) : (L.shift μ).IsUniformlyEllipticOn U θ :=
  h

lemma IsUniformlyEllipticOn.principalPart {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} {θ : ℝ}
    (h : L.IsUniformlyEllipticOn U θ) : L.principalPart.IsUniformlyEllipticOn U θ :=
  h

lemma IsBoundedCoeffsOn.mono {L : DivergenceEllipticOp n}
    {U V : Set (EuclideanSpace ℝ (Fin n))} {Λ B₀ C₀ : ℝ}
    (h : L.IsBoundedCoeffsOn U Λ B₀ C₀) (hVU : V ⊆ U) : L.IsBoundedCoeffsOn V Λ B₀ C₀ := by
  rcases h with ⟨hΛ, hB, hC, hma, hmb, hmc, ha, hb, hc⟩
  refine ⟨hΛ, hB, hC,
    fun i j => (hma i j).mono_measure (Measure.restrict_mono hVU le_rfl),
    fun i => (hmb i).mono_measure (Measure.restrict_mono hVU le_rfl),
    hmc.mono_measure (Measure.restrict_mono hVU le_rfl),
    fun x hx => ha x (hVU hx),
    fun x hx => hb x (hVU hx),
    fun x hx => hc x (hVU hx)⟩

lemma IsBoundedCoeffsOn.shift {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} {Λ B₀ C₀ : ℝ}
    (h : L.IsBoundedCoeffsOn U Λ B₀ C₀) (μ : ℝ) :
    (L.shift μ).IsBoundedCoeffsOn U Λ B₀ (C₀ + |μ|) := by
  rcases h with ⟨hΛ, hB, hC, hma, hmb, hmc, ha, hb, hc⟩
  refine ⟨hΛ, hB, by positivity, hma, hmb, hmc.add aestronglyMeasurable_const, ha, hb, fun x hx => ?_⟩
  calc |L.c x + μ| ≤ |L.c x| + |μ| := abs_add_le _ _
    _ ≤ C₀ + |μ| := by linarith [hc x hx]

lemma IsBoundedCoeffsOn.principalPart {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} {Λ B₀ C₀ : ℝ}
    (h : L.IsBoundedCoeffsOn U Λ B₀ C₀) :
    L.principalPart.IsBoundedCoeffsOn U Λ 0 0 := by
  rcases h with ⟨hΛ, _, _, hma, _, _, ha, _, _⟩
  exact ⟨hΛ, le_rfl, le_rfl, hma, fun _ => aestronglyMeasurable_const,
    aestronglyMeasurable_const, ha, fun _ _ _ => by simp [DivergenceEllipticOp.principalPart],
    fun _ _ => by simp [DivergenceEllipticOp.principalPart]⟩

lemma negLaplacianOp_isUniformlyEllipticOn (U : Set (EuclideanSpace ℝ (Fin n))) :
    (negLaplacianOp n).IsUniformlyEllipticOn U 1 := by
  refine ⟨zero_lt_one, fun _ _ ξ => ?_⟩
  simp only [negLaplacianOp, one_mul]
  refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
  have h1 : ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * ξ i * ξ j =
      ∑ j : Fin n, if j = i then (ξ i) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp [sq]
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  rw [h1, Finset.sum_ite_eq' Finset.univ i]
  simp

lemma negLaplacianOp_isBoundedCoeffsOn (U : Set (EuclideanSpace ℝ (Fin n))) :
    (negLaplacianOp n).IsBoundedCoeffsOn U 1 0 0 := by
  refine ⟨zero_le_one, le_rfl, le_rfl,
    fun _ _ => aestronglyMeasurable_const,
    fun _ => aestronglyMeasurable_const,
    aestronglyMeasurable_const,
    fun _ _ i j => by simp only [negLaplacianOp]; split_ifs <;> norm_num,
    fun _ _ _ => by simp [negLaplacianOp],
    fun _ _ => by simp [negLaplacianOp]⟩

/-! ### Bilinear Form and Weak Formulation -/

/-- Pointwise bilinear-form integrand associated with `L`. -/
def bilinearIntegrand (L : DivergenceEllipticOp n)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (gu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (gv : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, L.a x i j * gu i x * gv j x) +
    (∑ i : Fin n, L.b x i * gu i x * v x) + L.c x * u x * v x

/-- Bilinear form `B(u, v)` on `U` (Evans §6.1.1 eq. (6)). -/
def bilinearFormOn (L : DivergenceEllipticOp n) (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (gu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (gv : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ x in U, L.bilinearIntegrand u gu v gv x

/-- Weak solution predicate with an explicit `L²(U)` weak gradient `gu`, requiring integrability
of both sides of the weak identity against every smooth compactly supported test function `φ`
on `U` (preventing vacuous satisfaction via `integral_undef = 0`). -/
def IsWeakSolutionWithGradOn (L : DivergenceEllipticOp n) (U : Set (EuclideanSpace ℝ (Fin n)))
    (f u : EuclideanSpace ℝ (Fin n) → ℝ) (gu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  HasH1GradOn U u gu ∧
  ∀ φ, IsSmoothTestOn U φ →
    Integrable (L.bilinearIntegrand u gu φ (fun j => partialDeriv j φ)) (volume.restrict U) ∧
    Integrable (fun x => f x * φ x) (volume.restrict U) ∧
    L.bilinearFormOn U u gu φ (fun j => partialDeriv j φ) = ∫ x in U, f x * φ x

/-- Weak solution predicate `L u = f` on `U` (Evans §6.1.1 / §6.2.1). -/
def IsWeakSolutionOn (L : DivergenceEllipticOp n) (U : Set (EuclideanSpace ℝ (Fin n)))
    (f u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ gu, L.IsWeakSolutionWithGradOn U f u gu

lemma integrable_mul_bounded {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {w f g : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict U))
    (hw_bd : ∀ x ∈ U, |w x| ≤ M)
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) :
    Integrable (fun x => w x * f x * g x) (volume.restrict U) := by
  have hfg : Integrable (fun x => f x * g x) (volume.restrict U) := hf.integrable_mul hg
  have hmeas : AEStronglyMeasurable (fun x => w x * f x * g x) (volume.restrict U) :=
    (hw_meas.mul hf.aestronglyMeasurable).mul hg.aestronglyMeasurable
  have hbd : ∀ᵐ x ∂(volume.restrict U), ‖w x * f x * g x‖ ≤ M * ‖f x * g x‖ := by
    filter_upwards [ae_restrict_mem hU] with x hx
    rw [mul_assoc, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hw_bd x hx) (norm_nonneg _)
  exact Integrable.mono' (hfg.norm.const_mul M) hmeas hbd

lemma integrable_bilinearIntegrand {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {Λ B₀ C₀ : ℝ} (hbd : L.IsBoundedCoeffsOn U Λ B₀ C₀)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} {gu gv : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u 2 (volume.restrict U)) (hgu : ∀ i, MemLp (gu i) 2 (volume.restrict U))
    (hv : MemLp v 2 (volume.restrict U)) (hgv : ∀ j, MemLp (gv j) 2 (volume.restrict U)) :
    Integrable (L.bilinearIntegrand u gu v gv) (volume.restrict U) := by
  rcases hbd with ⟨_, _, _, hma, hmb, hmc, ha, hb, hc⟩
  unfold bilinearIntegrand
  refine ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_mul_bounded hU (hma i j) (fun x hx => ha x hx i j) (hgu i) (hgv j)).add
    (integrable_finsetSum _ fun i _ =>
      integrable_mul_bounded hU (hmb i) (fun x hx => hb x hx i) (hgu i) hv)).add
    (integrable_mul_bounded hU hmc hc hu hv)

/-- Elementary Cauchy–Schwarz inequality for finite sums of products. -/
lemma sum_abs_le_sqrt_mul {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, |f i|) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => |f i|)
  simpa [sq_abs] using h

lemma integral_abs_mul_le_sqrt {U : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) :
    ∫ x in U, |f x * g x| ≤ Real.sqrt (∫ x in U, (f x) ^ 2) * Real.sqrt (∫ x in U, (g x) ^ 2) := by
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) (volume.restrict U) := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) (volume.restrict U) := by simpa using hg
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hh
  simpa only [abs_mul] using hh

/-- Boundedness of the bilinear form `B` on `H¹(U)` (Evans §6.2.2, Theorem 2(i)). -/
theorem abs_bilinearFormOn_le {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {Λ B₀ C₀ : ℝ} (hbd : L.IsBoundedCoeffsOn U Λ B₀ C₀)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} {gu gv : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u 2 (volume.restrict U)) (hgu : ∀ i, MemLp (gu i) 2 (volume.restrict U))
    (hv : MemLp v 2 (volume.restrict U)) (hgv : ∀ j, MemLp (gv j) 2 (volume.restrict U)) :
    |L.bilinearFormOn U u gu v gv| ≤
      ((n : ℝ) * Λ + (n : ℝ) * B₀ + C₀) *
        Real.sqrt ((∫ x in U, (u x) ^ 2) + ∑ i : Fin n, ∫ x in U, (gu i x) ^ 2) *
        Real.sqrt ((∫ x in U, (v x) ^ 2) + ∑ j : Fin n, ∫ x in U, (gv j x) ^ 2) := by
  rcases hbd with ⟨hΛ, hB, hC, hma, hmb, hmc, ha, hb, hc⟩
  set Nu := Real.sqrt ((∫ x in U, (u x) ^ 2) + ∑ i : Fin n, ∫ x in U, (gu i x) ^ 2)
  set Nv := Real.sqrt ((∫ x in U, (v x) ^ 2) + ∑ j : Fin n, ∫ x in U, (gv j x) ^ 2)
  have hNu_u : Real.sqrt (∫ x in U, (u x) ^ 2) ≤ Nu :=
    Real.sqrt_le_sqrt (by
      have hnn : 0 ≤ ∑ i : Fin n, ∫ x in U, (gu i x) ^ 2 :=
        Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg (gu i x)
      linarith)
  have hNv_v : Real.sqrt (∫ x in U, (v x) ^ 2) ≤ Nv :=
    Real.sqrt_le_sqrt (by
      have hnn : 0 ≤ ∑ j : Fin n, ∫ x in U, (gv j x) ^ 2 :=
        Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg (gv j x)
      linarith)
  have hNu_g : ∀ i : Fin n, Real.sqrt (∫ x in U, (gu i x) ^ 2) ≤ Nu := fun i =>
    Real.sqrt_le_sqrt (by
      have h1 : ∫ x in U, (gu i x) ^ 2 ≤ ∑ k : Fin n, ∫ x in U, (gu k x) ^ 2 :=
        Finset.single_le_sum (fun k _ => integral_nonneg fun x => sq_nonneg (gu k x)) (Finset.mem_univ i)
      linarith [integral_nonneg (μ := volume.restrict U) fun x => sq_nonneg (u x)])
  have hNv_g : ∀ j : Fin n, Real.sqrt (∫ x in U, (gv j x) ^ 2) ≤ Nv := fun j =>
    Real.sqrt_le_sqrt (by
      have h1 : ∫ x in U, (gv j x) ^ 2 ≤ ∑ k : Fin n, ∫ x in U, (gv k x) ^ 2 :=
        Finset.single_le_sum (fun k _ => integral_nonneg fun x => sq_nonneg (gv k x)) (Finset.mem_univ j)
      linarith [integral_nonneg (μ := volume.restrict U) fun x => sq_nonneg (v x)])
  -- Sum of L² norms of gradient components bounded by √n * N
  have hsum_gu : ∑ i : Fin n, Real.sqrt (∫ x in U, (gu i x) ^ 2) ≤ Real.sqrt (n : ℝ) * Nu := by
    have h1 := sum_abs_le_sqrt_mul Finset.univ (fun i : Fin n => Real.sqrt (∫ x in U, (gu i x) ^ 2))
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have h2 : ∑ i : Fin n, |Real.sqrt (∫ x in U, (gu i x) ^ 2)| =
        ∑ i : Fin n, Real.sqrt (∫ x in U, (gu i x) ^ 2) :=
      Finset.sum_congr rfl fun i _ => abs_of_nonneg (Real.sqrt_nonneg _)
    have h3 : ∑ i : Fin n, (Real.sqrt (∫ x in U, (gu i x) ^ 2)) ^ 2 =
        ∑ i : Fin n, ∫ x in U, (gu i x) ^ 2 :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    rw [h2, h3] at h1
    have h4 : ∑ i : Fin n, ∫ x in U, (gu i x) ^ 2 ≤ Nu ^ 2 := by
      rw [Real.sq_sqrt (by
        exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))]
      linarith [integral_nonneg (μ := volume.restrict U) fun x => sq_nonneg (u x)]
    have h5 : (∑ i : Fin n, Real.sqrt (∫ x in U, (gu i x) ^ 2)) ^ 2 ≤
        (Real.sqrt (n : ℝ) * Nu) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      exact le_trans h1 (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n))
    have hnnL : 0 ≤ ∑ i : Fin n, Real.sqrt (∫ x in U, (gu i x) ^ 2) :=
      Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hnnR : 0 ≤ Real.sqrt (n : ℝ) * Nu := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hsum_gv : ∑ j : Fin n, Real.sqrt (∫ x in U, (gv j x) ^ 2) ≤ Real.sqrt (n : ℝ) * Nv := by
    have h1 := sum_abs_le_sqrt_mul Finset.univ (fun j : Fin n => Real.sqrt (∫ x in U, (gv j x) ^ 2))
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have h2 : ∑ j : Fin n, |Real.sqrt (∫ x in U, (gv j x) ^ 2)| =
        ∑ j : Fin n, Real.sqrt (∫ x in U, (gv j x) ^ 2) :=
      Finset.sum_congr rfl fun j _ => abs_of_nonneg (Real.sqrt_nonneg _)
    have h3 : ∑ j : Fin n, (Real.sqrt (∫ x in U, (gv j x) ^ 2)) ^ 2 =
        ∑ j : Fin n, ∫ x in U, (gv j x) ^ 2 :=
      Finset.sum_congr rfl fun j _ => Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    rw [h2, h3] at h1
    have h4 : ∑ j : Fin n, ∫ x in U, (gv j x) ^ 2 ≤ Nv ^ 2 := by
      rw [Real.sq_sqrt (by
        exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))]
      linarith [integral_nonneg (μ := volume.restrict U) fun x => sq_nonneg (v x)]
    have h5 : (∑ j : Fin n, Real.sqrt (∫ x in U, (gv j x) ^ 2)) ^ 2 ≤
        (Real.sqrt (n : ℝ) * Nv) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      exact le_trans h1 (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n))
    have hnnL : 0 ≤ ∑ j : Fin n, Real.sqrt (∫ x in U, (gv j x) ^ 2) :=
      Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hnnR : 0 ≤ Real.sqrt (n : ℝ) * Nv := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  -- Bound each of the three pieces of bilinearFormOn
  have h1_int := integrable_finsetSum (Finset.univ : Finset (Fin n)) fun i _ =>
    integrable_finsetSum (Finset.univ : Finset (Fin n)) fun j _ =>
      integrable_mul_bounded hU (hma i j) (fun x hx => ha x hx i j) (hgu i) (hgv j)
  have h2_int := integrable_finsetSum (Finset.univ : Finset (Fin n)) fun i _ =>
    integrable_mul_bounded hU (hmb i) (fun x hx => hb x hx i) (hgu i) hv
  have h3_int := integrable_mul_bounded hU hmc hc hu hv
  have h12_int : Integrable (fun x =>
      (∑ i : Fin n, ∑ j : Fin n, L.a x i j * gu i x * gv j x) +
      (∑ i : Fin n, L.b x i * gu i x * v x)) (volume.restrict U) := h1_int.add h2_int
  have hsplit : L.bilinearFormOn U u gu v gv =
      (∑ i : Fin n, ∑ j : Fin n, ∫ x in U, L.a x i j * gu i x * gv j x) +
      (∑ i : Fin n, ∫ x in U, L.b x i * gu i x * v x) +
      ∫ x in U, L.c x * u x * v x := by
    unfold bilinearFormOn bilinearIntegrand
    rw [integral_add h12_int h3_int, integral_add h1_int h2_int,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        integrable_mul_bounded hU (hma i j) (fun x hx => ha x hx i j) (hgu i) (hgv j),
      integral_finsetSum _ fun i _ =>
        integrable_mul_bounded hU (hmb i) (fun x hx => hb x hx i) (hgu i) hv]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_finsetSum _ fun j _ =>
      integrable_mul_bounded hU (hma i j) (fun x hx => ha x hx i j) (hgu i) (hgv j)
  have htermA : |∑ i : Fin n, ∑ j : Fin n, ∫ x in U, L.a x i j * gu i x * gv j x| ≤
      (n : ℝ) * Λ * Nu * Nv := by
    have hstep : ∀ i j : Fin n, |∫ x in U, L.a x i j * gu i x * gv j x| ≤
        Λ * Real.sqrt (∫ x in U, (gu i x) ^ 2) * Real.sqrt (∫ x in U, (gv j x) ^ 2) := by
      intro i j
      calc |∫ x in U, L.a x i j * gu i x * gv j x|
          ≤ ∫ x in U, |L.a x i j * gu i x * gv j x| := abs_integral_le_integral_abs
        _ ≤ ∫ x in U, Λ * |gu i x * gv j x| := by
            refine integral_mono_ae
              (integrable_mul_bounded hU (hma i j) (fun x hx => ha x hx i j) (hgu i) (hgv j)).abs
              (((hgu i).integrable_mul (hgv j)).abs.const_mul Λ) ?_
            filter_upwards [ae_restrict_mem hU] with x hx
            rw [mul_assoc, abs_mul]
            exact mul_le_mul_of_nonneg_right (ha x hx i j) (abs_nonneg _)
        _ = Λ * ∫ x in U, |gu i x * gv j x| := integral_const_mul _ _
        _ ≤ Λ * (Real.sqrt (∫ x in U, (gu i x) ^ 2) * Real.sqrt (∫ x in U, (gv j x) ^ 2)) :=
            mul_le_mul_of_nonneg_left (integral_abs_mul_le_sqrt (hgu i) (hgv j)) hΛ
        _ = Λ * Real.sqrt (∫ x in U, (gu i x) ^ 2) * Real.sqrt (∫ x in U, (gv j x) ^ 2) := by ring
    calc |∑ i : Fin n, ∑ j : Fin n, ∫ x in U, L.a x i j * gu i x * gv j x|
        ≤ ∑ i : Fin n, |∑ j : Fin n, ∫ x in U, L.a x i j * gu i x * gv j x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |∫ x in U, L.a x i j * gu i x * gv j x| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n,
            Λ * Real.sqrt (∫ x in U, (gu i x) ^ 2) * Real.sqrt (∫ x in U, (gv j x) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hstep i j
      _ = Λ * (∑ i : Fin n, Real.sqrt (∫ x in U, (gu i x) ^ 2)) *
            (∑ j : Fin n, Real.sqrt (∫ x in U, (gv j x) ^ 2)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          rw [← Finset.mul_sum]
      _ ≤ Λ * (Real.sqrt (n : ℝ) * Nu) * (Real.sqrt (n : ℝ) * Nv) := by
          have hnn1 : 0 ≤ ∑ i : Fin n, Real.sqrt (∫ x in U, (gu i x) ^ 2) :=
            Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
          have hnn2 : 0 ≤ ∑ j : Fin n, Real.sqrt (∫ x in U, (gv j x) ^ 2) :=
            Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
          gcongr
      _ = (n : ℝ) * Λ * Nu * Nv := by
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg n)
          linear_combination Λ * Nu * Nv * hsq
  have htermB : |∑ i : Fin n, ∫ x in U, L.b x i * gu i x * v x| ≤ (n : ℝ) * B₀ * Nu * Nv := by
    have hstep : ∀ i : Fin n, |∫ x in U, L.b x i * gu i x * v x| ≤ B₀ * Nu * Nv := by
      intro i
      calc |∫ x in U, L.b x i * gu i x * v x|
          ≤ ∫ x in U, |L.b x i * gu i x * v x| := abs_integral_le_integral_abs
        _ ≤ ∫ x in U, B₀ * |gu i x * v x| := by
            refine integral_mono_ae
              (integrable_mul_bounded hU (hmb i) (fun x hx => hb x hx i) (hgu i) hv).abs
              (((hgu i).integrable_mul hv).abs.const_mul B₀) ?_
            filter_upwards [ae_restrict_mem hU] with x hx
            rw [mul_assoc, abs_mul]
            exact mul_le_mul_of_nonneg_right (hb x hx i) (abs_nonneg _)
        _ = B₀ * ∫ x in U, |gu i x * v x| := integral_const_mul _ _
        _ ≤ B₀ * (Real.sqrt (∫ x in U, (gu i x) ^ 2) * Real.sqrt (∫ x in U, (v x) ^ 2)) :=
            mul_le_mul_of_nonneg_left (integral_abs_mul_le_sqrt (hgu i) hv) hB
        _ ≤ B₀ * (Nu * Nv) := by
            have h1 := hNu_g i
            have h2 := hNv_v
            have h3 : 0 ≤ Real.sqrt (∫ x in U, (gu i x) ^ 2) := Real.sqrt_nonneg _
            have h4 : 0 ≤ Real.sqrt (∫ x in U, (v x) ^ 2) := Real.sqrt_nonneg _
            gcongr
        _ = B₀ * Nu * Nv := by ring
    calc |∑ i : Fin n, ∫ x in U, L.b x i * gu i x * v x|
        ≤ ∑ i : Fin n, |∫ x in U, L.b x i * gu i x * v x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, B₀ * Nu * Nv := Finset.sum_le_sum fun i _ => hstep i
      _ = (n : ℝ) * B₀ * Nu * Nv := by simp [mul_assoc]
  have htermC : |∫ x in U, L.c x * u x * v x| ≤ C₀ * Nu * Nv := by
    calc |∫ x in U, L.c x * u x * v x|
        ≤ ∫ x in U, |L.c x * u x * v x| := abs_integral_le_integral_abs
      _ ≤ ∫ x in U, C₀ * |u x * v x| := by
          refine integral_mono_ae
            (integrable_mul_bounded hU hmc hc hu hv).abs
            ((hu.integrable_mul hv).abs.const_mul C₀) ?_
          filter_upwards [ae_restrict_mem hU] with x hx
          rw [mul_assoc, abs_mul]
          exact mul_le_mul_of_nonneg_right (hc x hx) (abs_nonneg _)
      _ = C₀ * ∫ x in U, |u x * v x| := integral_const_mul _ _
      _ ≤ C₀ * (Real.sqrt (∫ x in U, (u x) ^ 2) * Real.sqrt (∫ x in U, (v x) ^ 2)) :=
          mul_le_mul_of_nonneg_left (integral_abs_mul_le_sqrt hu hv) hC
      _ ≤ C₀ * (Nu * Nv) := by
          have h3 : 0 ≤ Real.sqrt (∫ x in U, (u x) ^ 2) := Real.sqrt_nonneg _
          have h4 : 0 ≤ Real.sqrt (∫ x in U, (v x) ^ 2) := Real.sqrt_nonneg _
          gcongr
      _ = C₀ * Nu * Nv := by ring
  rw [hsplit]
  calc |(∑ i : Fin n, ∑ j : Fin n, ∫ x in U, L.a x i j * gu i x * gv j x) +
          (∑ i : Fin n, ∫ x in U, L.b x i * gu i x * v x) +
          ∫ x in U, L.c x * u x * v x|
      ≤ |(∑ i : Fin n, ∑ j : Fin n, ∫ x in U, L.a x i j * gu i x * gv j x) +
          (∑ i : Fin n, ∫ x in U, L.b x i * gu i x * v x)| +
          |∫ x in U, L.c x * u x * v x| := abs_add_le _ _
    _ ≤ (|∑ i : Fin n, ∑ j : Fin n, ∫ x in U, L.a x i j * gu i x * gv j x| +
          |∑ i : Fin n, ∫ x in U, L.b x i * gu i x * v x|) +
          |∫ x in U, L.c x * u x * v x| := by gcongr; exact abs_add_le _ _
    _ ≤ ((n : ℝ) * Λ * Nu * Nv + (n : ℝ) * B₀ * Nu * Nv) + C₀ * Nu * Nv := by linarith
    _ = ((n : ℝ) * Λ + (n : ℝ) * B₀ + C₀) * Nu * Nv := by ring

lemma bilinearFormOn_congr {L : DivergenceEllipticOp n} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {gu₁ gu₂ gv₁ gv₂ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : u₁ =ᵐ[volume.restrict U] u₂) (hgu : ∀ i, gu₁ i =ᵐ[volume.restrict U] gu₂ i)
    (hv : v₁ =ᵐ[volume.restrict U] v₂) (hgv : ∀ j, gv₁ j =ᵐ[volume.restrict U] gv₂ j) :
    L.bilinearFormOn U u₁ gu₁ v₁ gv₁ = L.bilinearFormOn U u₂ gu₂ v₂ gv₂ := by
  unfold bilinearFormOn bilinearIntegrand
  refine integral_congr_ae ?_
  have hgu_all : ∀ᵐ x ∂(volume.restrict U), ∀ i, gu₁ i x = gu₂ i x := ae_all_iff.mpr hgu
  have hgv_all : ∀ᵐ x ∂(volume.restrict U), ∀ j, gv₁ j x = gv₂ j x := ae_all_iff.mpr hgv
  filter_upwards [hu, hgu_all, hv, hgv_all] with x hxu hxgu hxv hxgv
  simp [hxu, hxgu, hxv, hxgv]

lemma ambientVal_add_eq {U : Set (EuclideanSpace ℝ (Fin n))} (x y : AmbientH1 U) :
    ambientVal (x + y) = ambientVal x + ambientVal y := rfl

lemma ambientGrad_add_eq {U : Set (EuclideanSpace ℝ (Fin n))} (x y : AmbientH1 U) (j : Fin n) :
    ambientGrad (x + y) j = ambientGrad x j + ambientGrad y j := rfl

lemma ambientVal_smul_eq {U : Set (EuclideanSpace ℝ (Fin n))} (r : ℝ) (x : AmbientH1 U) :
    ambientVal (r • x) = r • ambientVal x := rfl

lemma ambientGrad_smul_eq {U : Set (EuclideanSpace ℝ (Fin n))} (r : ℝ) (x : AmbientH1 U) (j : Fin n) :
    ambientGrad (r • x) j = r • ambientGrad x j := rfl

lemma bilinearFormOn_add_right {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {Λ B₀ C₀ : ℝ} (hbd : L.IsBoundedCoeffsOn U Λ B₀ C₀)
    (u v₁ v₂ : AmbientH1 U) :
    L.bilinearFormOn U (ambientVal u) (fun i => ambientGrad u i)
      (ambientVal (v₁ + v₂)) (fun j => ambientGrad (v₁ + v₂) j) =
    L.bilinearFormOn U (ambientVal u) (fun i => ambientGrad u i)
      (ambientVal v₁) (fun j => ambientGrad v₁ j) +
    L.bilinearFormOn U (ambientVal u) (fun i => ambientGrad u i)
      (ambientVal v₂) (fun j => ambientGrad v₂ j) := by
  have hv : (ambientVal (v₁ + v₂) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U]
      fun x => ambientVal v₁ x + ambientVal v₂ x := by
    rw [ambientVal_add_eq]
    exact (Lp.coeFn_add (ambientVal v₁) (ambientVal v₂)).mono fun _ hx => hx
  have hgv : ∀ j, (ambientGrad (v₁ + v₂) j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U]
      fun x => ambientGrad v₁ j x + ambientGrad v₂ j x := fun j => by
    rw [ambientGrad_add_eq]
    exact (Lp.coeFn_add (ambientGrad v₁ j) (ambientGrad v₂ j)).mono fun _ hx => hx
  rw [L.bilinearFormOn_congr EventuallyEq.rfl (fun _ => EventuallyEq.rfl) hv hgv]
  have h1 := L.integrable_bilinearIntegrand hU hbd
    (Lp.memLp (ambientVal u)) (fun i => Lp.memLp (ambientGrad u i))
    (Lp.memLp (ambientVal v₁)) (fun j => Lp.memLp (ambientGrad v₁ j))
  have h2 := L.integrable_bilinearIntegrand hU hbd
    (Lp.memLp (ambientVal u)) (fun i => Lp.memLp (ambientGrad u i))
    (Lp.memLp (ambientVal v₂)) (fun j => Lp.memLp (ambientGrad v₂ j))
  unfold bilinearFormOn
  have hfun : L.bilinearIntegrand (ambientVal u) (fun i => ambientGrad u i)
      (fun x => ambientVal v₁ x + ambientVal v₂ x) (fun j x => ambientGrad v₁ j x + ambientGrad v₂ j x) =
      fun x => L.bilinearIntegrand (ambientVal u) (fun i => ambientGrad u i)
        (ambientVal v₁) (fun j => ambientGrad v₁ j) x +
      L.bilinearIntegrand (ambientVal u) (fun i => ambientGrad u i)
        (ambientVal v₂) (fun j => ambientGrad v₂ j) x := by
    ext x
    unfold bilinearIntegrand
    simp_rw [mul_add, Finset.sum_add_distrib]
    ring
  rw [hfun, integral_add h1 h2]

lemma bilinearFormOn_smul_right {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (u v : AmbientH1 U) (r : ℝ) :
    L.bilinearFormOn U (ambientVal u) (fun i => ambientGrad u i)
      (ambientVal (r • v)) (fun j => ambientGrad (r • v) j) =
    r * L.bilinearFormOn U (ambientVal u) (fun i => ambientGrad u i)
      (ambientVal v) (fun j => ambientGrad v j) := by
  have hv : (ambientVal (r • v) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U]
      fun x => r * ambientVal v x := by
    rw [ambientVal_smul_eq]
    exact (Lp.coeFn_smul r (ambientVal v)).mono fun _ hx => hx
  have hgv : ∀ j, (ambientGrad (r • v) j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U]
      fun x => r * ambientGrad v j x := fun j => by
    rw [ambientGrad_smul_eq]
    exact (Lp.coeFn_smul r (ambientGrad v j)).mono fun _ hx => hx
  rw [L.bilinearFormOn_congr EventuallyEq.rfl (fun _ => EventuallyEq.rfl) hv hgv]
  unfold bilinearFormOn
  have hfun : L.bilinearIntegrand (ambientVal u) (fun i => ambientGrad u i)
      (fun x => r * ambientVal v x) (fun j x => r * ambientGrad v j x) =
      fun x => r * L.bilinearIntegrand (ambientVal u) (fun i => ambientGrad u i)
        (ambientVal v) (fun j => ambientGrad v j) x := by
    ext x
    unfold bilinearIntegrand
    have hA : ∀ i j : Fin n, L.a x i j * ambientGrad u i x * (r * ambientGrad v j x) =
        r * (L.a x i j * ambientGrad u i x * ambientGrad v j x) := fun _ _ => by ring
    have hB : ∀ i : Fin n, L.b x i * ambientGrad u i x * (r * ambientVal v x) =
        r * (L.b x i * ambientGrad u i x * ambientVal v x) := fun _ => by ring
    simp_rw [hA, hB, ← Finset.mul_sum]
    ring
  rw [hfun, integral_const_mul]

lemma bilinearFormOn_add_left {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {Λ B₀ C₀ : ℝ} (hbd : L.IsBoundedCoeffsOn U Λ B₀ C₀)
    (u₁ u₂ v : AmbientH1 U) :
    L.bilinearFormOn U (ambientVal (u₁ + u₂)) (fun i => ambientGrad (u₁ + u₂) i)
      (ambientVal v) (fun j => ambientGrad v j) =
    L.bilinearFormOn U (ambientVal u₁) (fun i => ambientGrad u₁ i)
      (ambientVal v) (fun j => ambientGrad v j) +
    L.bilinearFormOn U (ambientVal u₂) (fun i => ambientGrad u₂ i)
      (ambientVal v) (fun j => ambientGrad v j) := by
  have hu : (ambientVal (u₁ + u₂) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U]
      fun x => ambientVal u₁ x + ambientVal u₂ x := by
    rw [ambientVal_add_eq]
    exact (Lp.coeFn_add (ambientVal u₁) (ambientVal u₂)).mono fun _ hx => hx
  have hgu : ∀ i, (ambientGrad (u₁ + u₂) i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U]
      fun x => ambientGrad u₁ i x + ambientGrad u₂ i x := fun i => by
    rw [ambientGrad_add_eq]
    exact (Lp.coeFn_add (ambientGrad u₁ i) (ambientGrad u₂ i)).mono fun _ hx => hx
  rw [L.bilinearFormOn_congr hu hgu EventuallyEq.rfl (fun _ => EventuallyEq.rfl)]
  have h1 := L.integrable_bilinearIntegrand hU hbd
    (Lp.memLp (ambientVal u₁)) (fun i => Lp.memLp (ambientGrad u₁ i))
    (Lp.memLp (ambientVal v)) (fun j => Lp.memLp (ambientGrad v j))
  have h2 := L.integrable_bilinearIntegrand hU hbd
    (Lp.memLp (ambientVal u₂)) (fun i => Lp.memLp (ambientGrad u₂ i))
    (Lp.memLp (ambientVal v)) (fun j => Lp.memLp (ambientGrad v j))
  unfold bilinearFormOn
  have hfun : L.bilinearIntegrand (fun x => ambientVal u₁ x + ambientVal u₂ x)
      (fun i x => ambientGrad u₁ i x + ambientGrad u₂ i x)
      (ambientVal v) (fun j => ambientGrad v j) =
      fun x => L.bilinearIntegrand (ambientVal u₁) (fun i => ambientGrad u₁ i)
        (ambientVal v) (fun j => ambientGrad v j) x +
      L.bilinearIntegrand (ambientVal u₂) (fun i => ambientGrad u₂ i)
        (ambientVal v) (fun j => ambientGrad v j) x := by
    ext x
    unfold bilinearIntegrand
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  rw [hfun, integral_add h1 h2]

lemma bilinearFormOn_smul_left {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (r : ℝ) (u v : AmbientH1 U) :
    L.bilinearFormOn U (ambientVal (r • u)) (fun i => ambientGrad (r • u) i)
      (ambientVal v) (fun j => ambientGrad v j) =
    r * L.bilinearFormOn U (ambientVal u) (fun i => ambientGrad u i)
      (ambientVal v) (fun j => ambientGrad v j) := by
  have hu : (ambientVal (r • u) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U]
      fun x => r * ambientVal u x := by
    rw [ambientVal_smul_eq]
    exact (Lp.coeFn_smul r (ambientVal u)).mono fun _ hx => hx
  have hgu : ∀ i, (ambientGrad (r • u) i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U]
      fun x => r * ambientGrad u i x := fun i => by
    rw [ambientGrad_smul_eq]
    exact (Lp.coeFn_smul r (ambientGrad u i)).mono fun _ hx => hx
  rw [L.bilinearFormOn_congr hu hgu EventuallyEq.rfl (fun _ => EventuallyEq.rfl)]
  unfold bilinearFormOn
  have hfun : L.bilinearIntegrand (fun x => r * ambientVal u x)
      (fun i x => r * ambientGrad u i x) (ambientVal v) (fun j => ambientGrad v j) =
      fun x => r * L.bilinearIntegrand (ambientVal u) (fun i => ambientGrad u i)
        (ambientVal v) (fun j => ambientGrad v j) x := by
    ext x
    unfold bilinearIntegrand
    have hA : ∀ i j : Fin n, L.a x i j * (r * ambientGrad u i x) * ambientGrad v j x =
        r * (L.a x i j * ambientGrad u i x * ambientGrad v j x) := fun _ _ => by ring
    have hB : ∀ i : Fin n, L.b x i * (r * ambientGrad u i x) * ambientVal v x =
        r * (L.b x i * ambientGrad u i x * ambientVal v x) := fun _ => by ring
    simp_rw [hA, hB, ← Finset.mul_sum]
    ring
  rw [hfun, integral_const_mul]

/-- Continuous bilinear form on `AmbientH1 U` associated with a bounded divergence-form operator. -/
def toAmbientBilinForm (L : DivergenceEllipticOp n) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MeasurableSet U) {Λ B₀ C₀ : ℝ} (hbd : L.IsBoundedCoeffsOn U Λ B₀ C₀) :
    AmbientH1 U →L[ℝ] AmbientH1 U →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := fun v =>
            L.bilinearFormOn U (ambientVal u) (fun i => ambientGrad u i)
              (ambientVal v) (fun j => ambientGrad v j)
          map_add' := fun v₁ v₂ => L.bilinearFormOn_add_right hU hbd u v₁ v₂
          map_smul' := fun r v => L.bilinearFormOn_smul_right u v r }
      map_add' := fun u₁ u₂ => by
        ext v; exact L.bilinearFormOn_add_left hU hbd u₁ u₂ v
      map_smul' := fun r u => by
        ext v; exact L.bilinearFormOn_smul_left r u v }
    ((n : ℝ) * Λ + (n : ℝ) * B₀ + C₀)
    (fun u v => by
      change ‖L.bilinearFormOn U (ambientVal u) (fun i => ambientGrad u i)
        (ambientVal v) (fun j => ambientGrad v j)‖ ≤ _
      have h := L.abs_bilinearFormOn_le hU hbd
        (Lp.memLp (ambientVal u)) (fun i => Lp.memLp (ambientGrad u i))
        (Lp.memLp (ambientVal v)) (fun j => Lp.memLp (ambientGrad v j))
      have hNu : Real.sqrt ((∫ x in U, (ambientVal u x) ^ 2) +
          ∑ i : Fin n, ∫ x in U, (ambientGrad u i x) ^ 2) = ‖u‖ := by
        have hsq : (∫ x in U, (ambientVal u x) ^ 2) +
            ∑ i : Fin n, ∫ x in U, (ambientGrad u i x) ^ 2 = ‖u‖ ^ 2 := by
          rw [ambientH1_norm_sq, lp_norm_sq_eq_integral]
          simp_rw [lp_norm_sq_eq_integral]
        rw [hsq, Real.sqrt_sq (norm_nonneg u)]
      have hNv : Real.sqrt ((∫ x in U, (ambientVal v x) ^ 2) +
          ∑ j : Fin n, ∫ x in U, (ambientGrad v j x) ^ 2) = ‖v‖ := by
        have hsq : (∫ x in U, (ambientVal v x) ^ 2) +
            ∑ j : Fin n, ∫ x in U, (ambientGrad v j x) ^ 2 = ‖v‖ ^ 2 := by
          rw [ambientH1_norm_sq, lp_norm_sq_eq_integral]
          simp_rw [lp_norm_sq_eq_integral]
        rw [hsq, Real.sqrt_sq (norm_nonneg v)]
      rw [hNu, hNv] at h
      simpa [Real.norm_eq_abs] using h)

/-- Continuous bilinear form on `H1Space U` associated with a bounded divergence-form operator. -/
def toH1BilinForm (L : DivergenceEllipticOp n) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MeasurableSet U) {Λ B₀ C₀ : ℝ} (hbd : L.IsBoundedCoeffsOn U Λ B₀ C₀) :
    H1Space U →L[ℝ] H1Space U →L[ℝ] ℝ :=
  ((L.toAmbientBilinForm hU hbd).comp (H1Submodule U).subtypeL).flip.comp
    (H1Submodule U).subtypeL |>.flip

@[simp]
lemma toH1BilinForm_apply (L : DivergenceEllipticOp n) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MeasurableSet U) {Λ B₀ C₀ : ℝ} (hbd : L.IsBoundedCoeffsOn U Λ B₀ C₀)
    (u v : H1Space U) :
    L.toH1BilinForm hU hbd u v =
      L.bilinearFormOn U (ambientVal u.1) (fun i => ambientGrad u.1 i)
        (ambientVal v.1) (fun j => ambientGrad v.1 j) := by
  simp [toH1BilinForm, toAmbientBilinForm]

/-- Restriction of `L.toH1BilinForm` to the Hilbert space `H1ZeroSpace U`. -/
def toH1ZeroBilinForm (L : DivergenceEllipticOp n) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MeasurableSet U) {Λ B₀ C₀ : ℝ} (hbd : L.IsBoundedCoeffsOn U Λ B₀ C₀) :
    H1ZeroSpace U →L[ℝ] H1ZeroSpace U →L[ℝ] ℝ :=
  ((L.toAmbientBilinForm hU hbd).comp (h1ZeroToAmbient U)).flip.comp
    (h1ZeroToAmbient U) |>.flip

@[simp]
lemma h1ZeroToH1_val {U : Set (EuclideanSpace ℝ (Fin n))} (u : H1ZeroSpace U) :
    (h1ZeroToH1 U u).1 = u.1 :=
  rfl

@[simp]
lemma toH1ZeroBilinForm_apply (L : DivergenceEllipticOp n) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MeasurableSet U) {Λ B₀ C₀ : ℝ} (hbd : L.IsBoundedCoeffsOn U Λ B₀ C₀)
    (u v : H1ZeroSpace U) :
    L.toH1ZeroBilinForm hU hbd u v =
      L.bilinearFormOn U (ambientVal u.1) (fun i => ambientGrad u.1 i)
        (ambientVal v.1) (fun j => ambientGrad v.1 j) := by
  simp [toH1ZeroBilinForm, toAmbientBilinForm]
  rfl

/-- Continuous linear map `AmbientH1 U →L[ℝ] Lp ℝ 2 (volume.restrict U)` extracting the value component. -/
def ambientValCLM (U : Set (EuclideanSpace ℝ (Fin n))) :
    AmbientH1 U →L[ℝ] Lp ℝ 2 (volume.restrict U) :=
  WithLp.fstL 2 ℝ _ _

/-- Continuous linear map `H1Space U →L[ℝ] Lp ℝ 2 (volume.restrict U)` extracting the value component. -/
def h1ValCLM (U : Set (EuclideanSpace ℝ (Fin n))) :
    H1Space U →L[ℝ] Lp ℝ 2 (volume.restrict U) :=
  (ambientValCLM U).comp (H1Submodule U).subtypeL

@[simp]
lemma h1ValCLM_apply (U : Set (EuclideanSpace ℝ (Fin n))) (u : H1Space U) :
    h1ValCLM U u = ambientVal u.1 :=
  rfl

/-- Extension of the weak equation from `C^∞_c(U)` to all `v ∈ H¹₀(U)`. -/
theorem IsWeakSolutionWithGradOn.toH1BilinForm_eq_of_mem_H1Zero {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {Λ B₀ C₀ : ℝ} (hbd : L.IsBoundedCoeffsOn U Λ B₀ C₀)
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} {gu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume.restrict U))
    (hsol : L.IsWeakSolutionWithGradOn U f u gu)
    (v : H1ZeroSpace U) :
    L.toH1BilinForm hU hbd (mkH1 hsol.1) (h1ZeroToH1 U v) =
      inner ℝ (hf.toLp f) (ambientVal v.1) := by
  have hclosed : IsClosed {w : AmbientH1 U |
      ∃ hw : w ∈ H1Submodule U,
        L.toH1BilinForm hU hbd (mkH1 hsol.1) ⟨w, hw⟩ = inner ℝ (hf.toLp f) (ambientVal w)} := by
    have hcont1 : Continuous (fun w : H1Space U => L.toH1BilinForm hU hbd (mkH1 hsol.1) w) :=
      (L.toH1BilinForm hU hbd (mkH1 hsol.1)).continuous
    have hcont2 : Continuous (fun w : H1Space U => inner ℝ (hf.toLp f) (ambientVal w.1)) :=
      ((innerSL ℝ (hf.toLp f)).comp (h1ValCLM U)).continuous
    have hcl_sub : IsClosed {w : H1Space U |
        L.toH1BilinForm hU hbd (mkH1 hsol.1) w = inner ℝ (hf.toLp f) (ambientVal w.1)} :=
      isClosed_eq hcont1 hcont2
    have hcl_img : IsClosed ((Subtype.val : H1Space U → AmbientH1 U) ''
        {w : H1Space U |
          L.toH1BilinForm hU hbd (mkH1 hsol.1) w = inner ℝ (hf.toLp f) (ambientVal w.1)}) :=
      (isClosed_H1Submodule U).isClosedEmbedding_subtypeVal.isClosedMap _ hcl_sub
    convert hcl_img using 1
    ext w
    constructor
    · rintro ⟨hw, heq⟩; exact ⟨⟨w, hw⟩, heq, rfl⟩
    · rintro ⟨⟨w, hw⟩, heq, rfl⟩; exact ⟨hw, heq⟩
  have hspan_sub : (Submodule.span ℝ
      {x : AmbientH1 U | ∃ φ, ∃ hφ : IsSmoothTestOn U φ, x = (testToH1 U hφ).1} : Set (AmbientH1 U)) ⊆
      {w : AmbientH1 U | ∃ hw : w ∈ H1Submodule U,
        L.toH1BilinForm hU hbd (mkH1 hsol.1) ⟨w, hw⟩ = inner ℝ (hf.toLp f) (ambientVal w)} := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨φ, hφ, rfl⟩
      refine ⟨(testToH1 U hφ).2, ?_⟩
      rw [toH1BilinForm_apply]
      have hmk_val : (ambientVal (mkH1 hsol.1).1 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U] u :=
        hsol.1.1.coeFn_toLp
      have hmk_grad : ∀ i, (ambientGrad (mkH1 hsol.1).1 i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U] gu i :=
        fun i => (hsol.1.2 i).1.coeFn_toLp
      have ht_val : (ambientVal (testToH1 U hφ).1 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U] φ :=
        (hφ.memLp_restrict 2).coeFn_toLp
      have ht_grad : ∀ j, (ambientGrad (testToH1 U hφ).1 j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U]
          partialDeriv j φ := fun j => (hφ.memLp_partialDeriv_restrict j 2).coeFn_toLp
      rw [L.bilinearFormOn_congr hmk_val hmk_grad ht_val ht_grad, (hsol.2 φ hφ).2.2, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp, ht_val] with x hfx hφx
      simp [RCLike.inner_apply, hfx, hφx, mul_comm]
    · refine ⟨(H1Submodule U).zero_mem, ?_⟩
      change L.toH1BilinForm hU hbd (mkH1 hsol.1) 0 = inner ℝ (hf.toLp f) 0
      rw [map_zero, inner_zero_right]
    · rintro x y _ _ ⟨hx, heqx⟩ ⟨hy, heqy⟩
      refine ⟨(H1Submodule U).add_mem hx hy, ?_⟩
      have h1 : L.toH1BilinForm hU hbd (mkH1 hsol.1) (⟨x, hx⟩ + ⟨y, hy⟩) =
          L.toH1BilinForm hU hbd (mkH1 hsol.1) ⟨x, hx⟩ +
          L.toH1BilinForm hU hbd (mkH1 hsol.1) ⟨y, hy⟩ := map_add _ _ _
      have h2 : inner ℝ (hf.toLp f) (ambientVal (x + y)) =
          inner ℝ (hf.toLp f) (ambientVal x) + inner ℝ (hf.toLp f) (ambientVal y) := by
        change inner ℝ (hf.toLp f) (ambientVal x + ambientVal y) = _
        rw [inner_add_right]
      exact h1.trans (by rw [heqx, heqy, h2])
    · rintro r x _ ⟨hx, heqx⟩
      refine ⟨(H1Submodule U).smul_mem r hx, ?_⟩
      have h1 : L.toH1BilinForm hU hbd (mkH1 hsol.1) (r • ⟨x, hx⟩) =
          r * L.toH1BilinForm hU hbd (mkH1 hsol.1) ⟨x, hx⟩ := by
        simpa [smul_eq_mul] using map_smul (L.toH1BilinForm hU hbd (mkH1 hsol.1)) r ⟨x, hx⟩
      have h2 : inner ℝ (hf.toLp f) (ambientVal (r • x)) =
          r * inner ℝ (hf.toLp f) (ambientVal x) := by
        change inner ℝ (hf.toLp f) (r • ambientVal x) = _
        rw [real_inner_smul_right]
      exact h1.trans (by rw [heqx, h2])
  rcases closure_minimal hspan_sub hclosed v.2 with ⟨hv_h1, heq⟩
  exact heq

/-- Extension of the weak equation from `C^∞_c(U)` to any `v ∈ H¹(U)` vanishing a.e. outside a
compact subset `K ⊆ U`. -/
theorem IsWeakSolutionWithGradOn.bilinearFormOn_eq_of_ae_eq_zero_outside
    {L : DivergenceEllipticOp n} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {Λ B₀ C₀ : ℝ} (hbd : L.IsBoundedCoeffsOn U Λ B₀ C₀)
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} {gu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume.restrict U))
    (hsol : L.IsWeakSolutionWithGradOn U f u gu)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKU : K ⊆ U)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {gv : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : HasH1GradOn U v gv)
    (hsupp_v : ∀ᵐ x ∂(volume.restrict U), x ∉ K → v x = 0)
    (hsupp_gv : ∀ k, ∀ᵐ x ∂(volume.restrict U), x ∉ K → gv k x = 0) :
    L.bilinearFormOn U u gu v gv = ∫ x in U, f x * v x := by
  have hv_mem : (mkH1 hv).1 ∈ H1ZeroSubmodule U :=
    mem_H1ZeroSubmodule_of_ae_eq_zero_outside hU hK hKU hv hsupp_v hsupp_gv
  let v₀ : H1ZeroSpace U := ⟨(mkH1 hv).1, hv_mem⟩
  have heq := hsol.toH1BilinForm_eq_of_mem_H1Zero hU.measurableSet hbd hf v₀
  rw [toH1BilinForm_apply, h1ZeroToH1_val] at heq
  have hmk_u : (ambientVal (mkH1 hsol.1).1 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U] u :=
    hsol.1.1.coeFn_toLp
  have hmk_gu : ∀ i, (ambientGrad (mkH1 hsol.1).1 i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U] gu i :=
    fun i => (hsol.1.2 i).1.coeFn_toLp
  have hmk_v : (ambientVal v₀.1 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U] v :=
    hv.1.coeFn_toLp
  have hmk_gv : ∀ j, (ambientGrad v₀.1 j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U] gv j :=
    fun j => (hv.2 j).1.coeFn_toLp
  rw [L.bilinearFormOn_congr hmk_u hmk_gu hmk_v hmk_gv] at heq
  rw [heq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hmk_v] with x hfx hvx
  simp [RCLike.inner_apply, hfx, hvx, mul_comm]

/-- Moving lower-order terms `b · ∇u + c u` to the right-hand side converts a weak solution of
`L u = f` into a weak solution of the pure principal-part equation `-div(a ∇u) = f̃`
(Evans §6.3.1, Step 1). -/
theorem IsWeakSolutionWithGradOn.toPrincipalPart {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {Λ B₀ C₀ : ℝ} (hbd : L.IsBoundedCoeffsOn U Λ B₀ C₀)
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} {gu : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume.restrict U))
    (hsol : L.IsWeakSolutionWithGradOn U f u gu) :
    L.principalPart.IsWeakSolutionWithGradOn U
      (fun x => f x - (∑ i : Fin n, L.b x i * gu i x) - L.c x * u x) u gu := by
  refine ⟨hsol.1, fun φ hφ => ?_⟩
  rcases hbd with ⟨_, _, _, hma, hmb, hmc, ha, hb, hc⟩
  have h1 : Integrable (fun x => ∑ i : Fin n, ∑ j : Fin n, L.a x i j * gu i x * partialDeriv j φ x)
      (volume.restrict U) :=
    integrable_finsetSum (Finset.univ : Finset (Fin n)) fun i _ =>
      integrable_finsetSum (Finset.univ : Finset (Fin n)) fun j _ =>
        integrable_mul_bounded hU (hma i j) (fun x hx => ha x hx i j)
          (hsol.1.2 i).1 (hφ.memLp_partialDeriv_restrict j 2)
  have h2 : Integrable (fun x => ∑ i : Fin n, L.b x i * gu i x * φ x) (volume.restrict U) :=
    integrable_finsetSum (Finset.univ : Finset (Fin n)) fun i _ =>
      integrable_mul_bounded hU (hmb i) (fun x hx => hb x hx i)
        (hsol.1.2 i).1 (hφ.memLp_restrict 2)
  have h3 : Integrable (fun x => L.c x * u x * φ x) (volume.restrict U) :=
    integrable_mul_bounded hU hmc hc hsol.1.1 (hφ.memLp_restrict 2)
  have hfφ : Integrable (fun x => f x * φ x) (volume.restrict U) :=
    hf.integrable_mul (hφ.memLp_restrict 2)
  have hweak := (hsol.2 φ hφ).2.2
  have hrhs_fun : (fun x => (f x - (∑ i : Fin n, L.b x i * gu i x) - L.c x * u x) * φ x) =
      fun x => (f x * φ x - (∑ i : Fin n, L.b x i * gu i x * φ x)) - L.c x * u x * φ x := by
    ext x
    rw [sub_mul, sub_mul, Finset.sum_mul]
  have hf2 : Integrable (fun x => f x * φ x - ∑ i : Fin n, L.b x i * gu i x * φ x)
      (volume.restrict U) := hfφ.sub h2
  refine ⟨by convert h1 using 1; ext x; simp [bilinearIntegrand, principalPart],
    by rw [hrhs_fun]; exact hf2.sub h3, ?_⟩
  unfold bilinearFormOn bilinearIntegrand at hweak ⊢
  dsimp only at hweak ⊢
  simp only [principalPart, zero_mul, Finset.sum_const_zero, add_zero]
  have h12 : Integrable (fun x =>
      (∑ i : Fin n, ∑ j : Fin n, L.a x i j * gu i x * partialDeriv j φ x) +
      (∑ i : Fin n, L.b x i * gu i x * φ x)) (volume.restrict U) := h1.add h2
  rw [integral_add h12 h3, integral_add h1 h2] at hweak
  rw [hrhs_fun, integral_sub hf2 h3, integral_sub hfφ h2]
  linarith

/-! ### Gårding Energy Inequality & Coercivity (Evans §6.2.2, Theorem 2) -/

/-- **Gårding Energy Inequality** (Evans §6.2.2, Theorem 2(ii)):
For uniformly elliptic `L` with bounded coefficients `(Λ, B₀, C₀)`,
`(θ / 2) ‖u‖²_{H¹} ≤ B(u, u) + (θ / 2 + n B₀² / (2 θ) + C₀) ‖u‖²_{L²}`. -/
theorem garding_inequality {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {θ Λ B₀ C₀ : ℝ} (hell : L.IsUniformlyEllipticOn U θ)
    (hbd : L.IsBoundedCoeffsOn U Λ B₀ C₀) (u : H1Space U) :
    (θ / 2) * ‖u‖ ^ 2 ≤ L.toH1BilinForm hU hbd u u +
      (θ / 2 + (n : ℝ) * B₀ ^ 2 / (2 * θ) + C₀) * ‖ambientVal u.1‖ ^ 2 := by
  have hθ : 0 < θ := hell.1
  have hbd' := hbd
  rcases hbd' with ⟨hΛ, hB, hC, hma, hmb, hmc, ha, hb, hc⟩
  set γ : ℝ := θ / 2 + (n : ℝ) * B₀ ^ 2 / (2 * θ) + C₀
  have hpt : ∀ x ∈ U,
      (θ / 2) * ((ambientVal u.1 x) ^ 2 + ∑ i : Fin n, (ambientGrad u.1 i x) ^ 2) ≤
      L.bilinearIntegrand (ambientVal u.1) (fun i => ambientGrad u.1 i)
        (ambientVal u.1) (fun j => ambientGrad u.1 j) x +
      γ * (ambientVal u.1 x) ^ 2 := by
    intro x hx
    unfold bilinearIntegrand
    have hell_x := hell.2 x hx (fun i => ambientGrad u.1 i x)
    have hdrift : |∑ i : Fin n, L.b x i * ambientGrad u.1 i x * ambientVal u.1 x| ≤
        (θ / 2) * (∑ i : Fin n, (ambientGrad u.1 i x) ^ 2) +
        ((n : ℝ) * B₀ ^ 2 / (2 * θ)) * (ambientVal u.1 x) ^ 2 := by
      have hterm : ∀ i : Fin n,
          |L.b x i * ambientGrad u.1 i x * ambientVal u.1 x| ≤
          (θ / 2) * (ambientGrad u.1 i x) ^ 2 + (B₀ ^ 2 / (2 * θ)) * (ambientVal u.1 x) ^ 2 := by
        intro i
        have hbi : |L.b x i| ≤ B₀ := hb x hx i
        have h1 : |L.b x i * ambientGrad u.1 i x * ambientVal u.1 x| ≤
            B₀ * |ambientGrad u.1 i x| * |ambientVal u.1 x| := by
          rw [abs_mul, abs_mul]
          gcongr
        have hsq : 0 ≤ (Real.sqrt (θ / 2) * |ambientGrad u.1 i x| -
            (B₀ / Real.sqrt (2 * θ)) * |ambientVal u.1 x|) ^ 2 := sq_nonneg _
        have hs1 : (Real.sqrt (θ / 2)) ^ 2 = θ / 2 := Real.sq_sqrt (by positivity)
        have hs2 : (Real.sqrt (2 * θ)) ^ 2 = 2 * θ := Real.sq_sqrt (by positivity)
        have h2eq : 2 * Real.sqrt (θ / 2) = Real.sqrt (2 * θ) := by
          have hsq_eq : (2 * Real.sqrt (θ / 2)) ^ 2 = (Real.sqrt (2 * θ)) ^ 2 := by
            calc (2 * Real.sqrt (θ / 2)) ^ 2 = 4 * (Real.sqrt (θ / 2)) ^ 2 := by ring
              _ = 4 * (θ / 2) := by rw [hs1]
              _ = 2 * θ := by ring
              _ = (Real.sqrt (2 * θ)) ^ 2 := hs2.symm
          nlinarith [Real.sqrt_nonneg (θ / 2), Real.sqrt_nonneg (2 * θ)]
        have hne : Real.sqrt (2 * θ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hcross : 2 * Real.sqrt (θ / 2) * (B₀ / Real.sqrt (2 * θ)) = B₀ := by
          rw [h2eq]
          field_simp [hne]
        have hsq_b : (B₀ / Real.sqrt (2 * θ)) ^ 2 = B₀ ^ 2 / (2 * θ) := by
          rw [div_pow, hs2]
        have hexp : (Real.sqrt (θ / 2) * |ambientGrad u.1 i x| -
            (B₀ / Real.sqrt (2 * θ)) * |ambientVal u.1 x|) ^ 2 =
            (θ / 2) * (ambientGrad u.1 i x) ^ 2 -
              B₀ * |ambientGrad u.1 i x| * |ambientVal u.1 x| +
              (B₀ ^ 2 / (2 * θ)) * (ambientVal u.1 x) ^ 2 := by
          have h0 : (Real.sqrt (θ / 2) * |ambientGrad u.1 i x| -
              (B₀ / Real.sqrt (2 * θ)) * |ambientVal u.1 x|) ^ 2 =
              (Real.sqrt (θ / 2)) ^ 2 * |ambientGrad u.1 i x| ^ 2 -
              (2 * Real.sqrt (θ / 2) * (B₀ / Real.sqrt (2 * θ))) *
                (|ambientGrad u.1 i x| * |ambientVal u.1 x|) +
              (B₀ / Real.sqrt (2 * θ)) ^ 2 * |ambientVal u.1 x| ^ 2 := by ring
          rw [h0, hs1, hcross, hsq_b, sq_abs, sq_abs]
          ring
        linarith
      calc |∑ i : Fin n, L.b x i * ambientGrad u.1 i x * ambientVal u.1 x|
          ≤ ∑ i : Fin n, |L.b x i * ambientGrad u.1 i x * ambientVal u.1 x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ((θ / 2) * (ambientGrad u.1 i x) ^ 2 +
              (B₀ ^ 2 / (2 * θ)) * (ambientVal u.1 x) ^ 2) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = (θ / 2) * (∑ i : Fin n, (ambientGrad u.1 i x) ^ 2) +
              ((n : ℝ) * B₀ ^ 2 / (2 * θ)) * (ambientVal u.1 x) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            ring
    have hzero : -C₀ * (ambientVal u.1 x) ^ 2 ≤ L.c x * ambientVal u.1 x * ambientVal u.1 x := by
      have hcx : -C₀ ≤ L.c x := neg_le_of_abs_le (hc x hx)
      have hsq : 0 ≤ (ambientVal u.1 x) ^ 2 := sq_nonneg _
      nlinarith
    have hdrift' : -((θ / 2) * (∑ i : Fin n, (ambientGrad u.1 i x) ^ 2) +
        ((n : ℝ) * B₀ ^ 2 / (2 * θ)) * (ambientVal u.1 x) ^ 2) ≤
        ∑ i : Fin n, L.b x i * ambientGrad u.1 i x * ambientVal u.1 x :=
      neg_le_of_abs_le hdrift
    simp only [γ]
    linarith
  have hLHS_int : Integrable (fun x => (θ / 2) * ((ambientVal u.1 x) ^ 2 +
      ∑ i : Fin n, (ambientGrad u.1 i x) ^ 2)) (volume.restrict U) :=
    ((Lp.memLp (ambientVal u.1)).integrable_sq.add
      (integrable_finsetSum _ fun i _ => (Lp.memLp (ambientGrad u.1 i)).integrable_sq)).const_mul _
  have hB_int := L.integrable_bilinearIntegrand hU hbd
    (Lp.memLp (ambientVal u.1)) (fun i => Lp.memLp (ambientGrad u.1 i))
    (Lp.memLp (ambientVal u.1)) (fun j => Lp.memLp (ambientGrad u.1 j))
  have hU_int : Integrable (fun x => γ * (ambientVal u.1 x) ^ 2) (volume.restrict U) :=
    (Lp.memLp (ambientVal u.1)).integrable_sq.const_mul γ
  have hint := integral_mono_ae hLHS_int (hB_int.add hU_int)
    ((ae_restrict_mem hU).mono hpt)
  simp only [Pi.add_apply] at hint
  rw [integral_const_mul, integral_add (Lp.memLp (ambientVal u.1)).integrable_sq
      (integrable_finsetSum _ fun i _ => (Lp.memLp (ambientGrad u.1 i)).integrable_sq),
    integral_finsetSum _ fun i _ => (Lp.memLp (ambientGrad u.1 i)).integrable_sq,
    integral_add hB_int hU_int, integral_const_mul] at hint
  have hnorm_u : (∫ x in U, (ambientVal u.1 x) ^ 2) +
      ∑ i : Fin n, ∫ x in U, (ambientGrad u.1 i x) ^ 2 = ‖u‖ ^ 2 := by
    change _ = ‖u.1‖ ^ 2
    rw [ambientH1_norm_sq, lp_norm_sq_eq_integral]
    simp_rw [lp_norm_sq_eq_integral]
  rw [hnorm_u, ← lp_norm_sq_eq_integral] at hint
  rw [toH1BilinForm_apply]
  exact hint

/-- Pointwise lower bound `(θ / 2) ‖u‖² ≤ B_μ(u, u)` for shifted operators on `H¹₀(U)`. -/
theorem shift_toH1ZeroBilinForm_ge {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {θ Λ B₀ C₀ μ : ℝ} (hell : L.IsUniformlyEllipticOn U θ)
    (hbd : L.IsBoundedCoeffsOn U Λ B₀ C₀)
    (hμ : θ / 2 + (n : ℝ) * B₀ ^ 2 / (2 * θ) + C₀ ≤ μ)
    (u : H1ZeroSpace U) :
    (θ / 2) * ‖u‖ * ‖u‖ ≤ (L.shift μ).toH1ZeroBilinForm hU (hbd.shift μ) u u := by
  have hg := L.garding_inequality hU hell hbd (h1ZeroToH1 U u)
  have hshift_eq : (L.shift μ).toH1ZeroBilinForm hU (hbd.shift μ) u u =
      L.toH1BilinForm hU hbd (h1ZeroToH1 U u) (h1ZeroToH1 U u) + μ * ‖ambientVal u.1‖ ^ 2 := by
    rw [toH1ZeroBilinForm_apply, toH1BilinForm_apply, h1ZeroToH1_val]
    have hB_int := L.integrable_bilinearIntegrand hU hbd
      (Lp.memLp (ambientVal u.1)) (fun i => Lp.memLp (ambientGrad u.1 i))
      (Lp.memLp (ambientVal u.1)) (fun j => Lp.memLp (ambientGrad u.1 j))
    have hμ_int : Integrable (fun x => μ * (ambientVal u.1 x) ^ 2) (volume.restrict U) :=
      (Lp.memLp (ambientVal u.1)).integrable_sq.const_mul μ
    unfold bilinearFormOn
    have hfun : (L.shift μ).bilinearIntegrand (ambientVal u.1) (fun i => ambientGrad u.1 i)
          (ambientVal u.1) (fun j => ambientGrad u.1 j) =
        fun x => L.bilinearIntegrand (ambientVal u.1) (fun i => ambientGrad u.1 i)
          (ambientVal u.1) (fun j => ambientGrad u.1 j) x +
          μ * (ambientVal u.1 x) ^ 2 := by
      ext x; unfold bilinearIntegrand shift; ring
    rw [hfun, integral_add hB_int hμ_int, integral_const_mul, ← lp_norm_sq_eq_integral]
  rw [hshift_eq]
  have hnorm_eq : ‖h1ZeroToH1 U u‖ = ‖u‖ := by
    change ‖(h1ZeroToH1 U u).1‖ = ‖u.1‖
    rw [h1ZeroToH1_val]
  rw [hnorm_eq, h1ZeroToH1_val] at hg
  have hsq_nn : 0 ≤ ‖ambientVal u.1‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Coercivity of the shifted bilinear form `B_μ = B + μ ⟪·, ·⟫_{L²}` on `H¹₀(U)` for
`μ ≥ θ / 2 + n B₀² / (2 θ) + C₀`. -/
theorem isCoercive_shift_toH1ZeroBilinForm {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {θ Λ B₀ C₀ μ : ℝ} (hell : L.IsUniformlyEllipticOn U θ)
    (hbd : L.IsBoundedCoeffsOn U Λ B₀ C₀)
    (hμ : θ / 2 + (n : ℝ) * B₀ ^ 2 / (2 * θ) + C₀ ≤ μ) :
    IsCoercive ((L.shift μ).toH1ZeroBilinForm hU (hbd.shift μ)) :=
  ⟨θ / 2, half_pos hell.1, fun u => L.shift_toH1ZeroBilinForm_ge hU hell hbd hμ u⟩

/-- Coercivity without shift when `b = 0` and `c ≥ c₀ > 0` on `U`. -/
theorem isCoercive_posZeroOrder_toH1ZeroBilinForm {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {θ Λ C₀ c₀ : ℝ} (hell : L.IsUniformlyEllipticOn U θ)
    (hbd : L.IsBoundedCoeffsOn U Λ 0 C₀) (hc₀ : 0 < c₀)
    (hb0 : ∀ x ∈ U, ∀ i, L.b x i = 0) (hc_ge : ∀ x ∈ U, c₀ ≤ L.c x) :
    IsCoercive (L.toH1ZeroBilinForm hU hbd) := by
  refine ⟨min θ c₀, lt_min hell.1 hc₀, fun u => ?_⟩
  have hB_int := L.integrable_bilinearIntegrand hU hbd
    (Lp.memLp (ambientVal u.1)) (fun i => Lp.memLp (ambientGrad u.1 i))
    (Lp.memLp (ambientVal u.1)) (fun j => Lp.memLp (ambientGrad u.1 j))
  have hLHS_int : Integrable (fun x => min θ c₀ * ((ambientVal u.1 x) ^ 2 +
      ∑ i : Fin n, (ambientGrad u.1 i x) ^ 2)) (volume.restrict U) :=
    ((Lp.memLp (ambientVal u.1)).integrable_sq.add
      (integrable_finsetSum _ fun i _ => (Lp.memLp (ambientGrad u.1 i)).integrable_sq)).const_mul _
  have hpt : ∀ x ∈ U,
      min θ c₀ * ((ambientVal u.1 x) ^ 2 + ∑ i : Fin n, (ambientGrad u.1 i x) ^ 2) ≤
      L.bilinearIntegrand (ambientVal u.1) (fun i => ambientGrad u.1 i)
        (ambientVal u.1) (fun j => ambientGrad u.1 j) x := by
    intro x hx
    unfold bilinearIntegrand
    have hbzero : ∑ i : Fin n, L.b x i * ambientGrad u.1 i x * ambientVal u.1 x = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hb0 x hx i]
    rw [hbzero, add_zero]
    have h1 := hell.2 x hx (fun i => ambientGrad u.1 i x)
    have h2 : min θ c₀ * (∑ i : Fin n, (ambientGrad u.1 i x) ^ 2) ≤
        θ * (∑ i : Fin n, (ambientGrad u.1 i x) ^ 2) :=
      mul_le_mul_of_nonneg_right (min_le_left θ c₀)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h3 : min θ c₀ * (ambientVal u.1 x) ^ 2 ≤ L.c x * ambientVal u.1 x * ambientVal u.1 x := by
      have hmc : min θ c₀ ≤ L.c x := le_trans (min_le_right θ c₀) (hc_ge x hx)
      have hsq : 0 ≤ (ambientVal u.1 x) ^ 2 := sq_nonneg _
      nlinarith
    linarith
  have hint := integral_mono_ae hLHS_int hB_int ((ae_restrict_mem hU).mono hpt)
  rw [integral_const_mul, integral_add (Lp.memLp (ambientVal u.1)).integrable_sq
      (integrable_finsetSum _ fun i _ => (Lp.memLp (ambientGrad u.1 i)).integrable_sq),
    integral_finsetSum _ fun i _ => (Lp.memLp (ambientGrad u.1 i)).integrable_sq] at hint
  have hnorm_u : (∫ x in U, (ambientVal u.1 x) ^ 2) +
      ∑ i : Fin n, ∫ x in U, (ambientGrad u.1 i x) ^ 2 = ‖u‖ ^ 2 := by
    change _ = ‖u.1‖ ^ 2
    rw [ambientH1_norm_sq, lp_norm_sq_eq_integral]
    simp_rw [lp_norm_sq_eq_integral]
  rw [hnorm_u] at hint
  rw [toH1ZeroBilinForm_apply]
  have hsq : min θ c₀ * ‖u‖ * ‖u‖ = min θ c₀ * ‖u‖ ^ 2 := by ring
  rw [hsq]
  exact hint

/-! ### Unique Weak Solvability via Mathlib's `LaxMilgram` (Evans §6.2.1–6.2.2) -/

/-- **General Lax–Milgram Solvability on `H¹₀(U)`** (Evans §6.2.1, Theorem 1):
Given any bounded coercive divergence-form operator `L` on `H¹₀(U)` and any functional
`F ∈ H⁻¹(U) = StrongDual ℝ (H1ZeroSpace U)`, there exists a unique `u ∈ H¹₀(U)` satisfying
`B(u, v) = F v` for all `v ∈ H¹₀(U)`, obtained directly from Mathlib's
`IsCoercive.continuousLinearEquivOfBilin`. -/
theorem existsUnique_weakSolution_of_isCoercive {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {Λ B₀ C₀ : ℝ} (hbd : L.IsBoundedCoeffsOn U Λ B₀ C₀)
    (hcoerc : IsCoercive (L.toH1ZeroBilinForm hU hbd))
    (F : StrongDual ℝ (H1ZeroSpace U)) :
    ∃! u : H1ZeroSpace U, ∀ v : H1ZeroSpace U,
      L.toH1ZeroBilinForm hU hbd u v = F v := by
  let e : H1ZeroSpace U ≃L[ℝ] H1ZeroSpace U := hcoerc.continuousLinearEquivOfBilin
  let w : H1ZeroSpace U := (InnerProductSpace.toDual ℝ (H1ZeroSpace U)).symm F
  refine ⟨e.symm w, fun v => ?_, fun u hu => ?_⟩
  · have h1 := hcoerc.continuousLinearEquivOfBilin_apply (e.symm w) v
    have h2 : e (e.symm w) = w := e.apply_symm_apply w
    rw [← h1, h2]
    exact InnerProductSpace.toDual_symm_apply
  · have hw : w = e u := hcoerc.unique_continuousLinearEquivOfBilin fun v => by
      rw [hu v]
      exact InnerProductSpace.toDual_symm_apply
    rw [hw, e.symm_apply_apply]

/-- Helper turning a solution of `B(u, v) = ⟪f, v⟫_{L²}` for all `v ∈ H¹₀(U)` into
`L.IsWeakSolutionOn U f (ambientVal u.1)`. -/
private lemma isWeakSolutionOn_of_toH1ZeroBilinForm_eq {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {Λ B₀ C₀ : ℝ} (hbd : L.IsBoundedCoeffsOn U Λ B₀ C₀)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 (volume.restrict U))
    {u : H1ZeroSpace U}
    (hu : ∀ v : H1ZeroSpace U, L.toH1ZeroBilinForm hU hbd u v = inner ℝ (hf.toLp f) (ambientVal v.1)) :
    L.IsWeakSolutionOn U f (ambientVal u.1) := by
  have hu_h1 : u.1 ∈ H1Submodule U := H1ZeroSubmodule_le_H1Submodule U u.2
  refine ⟨fun k => ambientGrad u.1 k,
    ⟨Lp.memLp (ambientVal u.1), fun k => ⟨Lp.memLp (ambientGrad u.1 k), hu_h1 k⟩⟩,
    fun φ hφ => ?_⟩
  refine ⟨L.integrable_bilinearIntegrand hU hbd (Lp.memLp (ambientVal u.1))
      (fun i => Lp.memLp (ambientGrad u.1 i)) (hφ.memLp_restrict 2)
      (fun j => hφ.memLp_partialDeriv_restrict j 2),
    hf.integrable_mul (hφ.memLp_restrict 2), ?_⟩
  let φz : H1ZeroSpace U := ⟨(testToH1 U hφ).1, testToH1_mem_H1ZeroSubmodule U hφ⟩
  have hv := hu φz
  rw [toH1ZeroBilinForm_apply] at hv
  have ht_val : (ambientVal φz.1 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U] φ :=
    (hφ.memLp_restrict 2).coeFn_toLp
  have ht_grad : ∀ j, (ambientGrad φz.1 j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U]
      partialDeriv j φ := fun j => (hφ.memLp_partialDeriv_restrict j 2).coeFn_toLp
  rw [L.bilinearFormOn_congr EventuallyEq.rfl (fun _ => EventuallyEq.rfl) ht_val ht_grad] at hv
  rw [hv, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, ht_val] with x hfx hφx
  simp [RCLike.inner_apply, hfx, hφx, mul_comm]

/-- **First Existence Theorem for Weak Solutions** (Evans §6.2.2, Theorem 3; Gilbarg–Trudinger
special case of Theorem 8.3 for shifted coercive operators): For any uniformly elliptic bounded operator `L`, any shift
`μ ≥ θ / 2 + n B₀² / (2 θ) + C₀`, and any `f ∈ L²(U)`, there exists a unique weak solution
`u ∈ H¹₀(U)` of `L u + μ u = f`, satisfying `IsWeakSolutionOn (L.shift μ) U f u` and the energy
estimate `‖u‖_{H¹} ≤ (2 / θ) ‖f‖_{L²}`. -/
theorem existsUnique_weakSolution_shifted {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {θ Λ B₀ C₀ μ : ℝ} (hell : L.IsUniformlyEllipticOn U θ)
    (hbd : L.IsBoundedCoeffsOn U Λ B₀ C₀)
    (hμ : θ / 2 + (n : ℝ) * B₀ ^ 2 / (2 * θ) + C₀ ≤ μ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 (volume.restrict U)) :
    ∃! u : H1ZeroSpace U,
      (∀ v : H1ZeroSpace U,
        (L.shift μ).toH1ZeroBilinForm hU (hbd.shift μ) u v =
          inner ℝ (hf.toLp f) (ambientVal v.1)) ∧
      (L.shift μ).IsWeakSolutionOn U f (ambientVal u.1) ∧
      ‖u‖ ≤ (2 / θ) * ‖hf.toLp f‖ := by
  have hcoerc := L.isCoercive_shift_toH1ZeroBilinForm hU hell hbd hμ
  let F : StrongDual ℝ (H1ZeroSpace U) :=
    ((innerSL ℝ (hf.toLp f)).comp (ambientValCLM U)).comp (h1ZeroToAmbient U)
  have hF_apply : ∀ v : H1ZeroSpace U, F v = inner ℝ (hf.toLp f) (ambientVal v.1) := fun _ => rfl
  obtain ⟨u, hu, hu_uniq⟩ :=
    (L.shift μ).existsUnique_weakSolution_of_isCoercive hU (hbd.shift μ) hcoerc F
  have hu' : ∀ v : H1ZeroSpace U,
      (L.shift μ).toH1ZeroBilinForm hU (hbd.shift μ) u v =
        inner ℝ (hf.toLp f) (ambientVal v.1) := fun v => by rw [hu v, hF_apply]
  have hweak := (L.shift μ).isWeakSolutionOn_of_toH1ZeroBilinForm_eq hU (hbd.shift μ) hf hu'
  have hest : ‖u‖ ≤ (2 / θ) * ‖hf.toLp f‖ := by
    have hθ : 0 < θ := hell.1
    have h1 : (θ / 2) * ‖u‖ * ‖u‖ ≤ (L.shift μ).toH1ZeroBilinForm hU (hbd.shift μ) u u :=
      L.shift_toH1ZeroBilinForm_ge hU hell hbd hμ u
    have hval_le : ‖ambientVal u.1‖ ≤ ‖u‖ := by
      have hsq : ‖ambientVal u.1‖ ^ 2 ≤ ‖u.1‖ ^ 2 := by
        rw [ambientH1_norm_sq]
        linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) =>
          sq_nonneg ‖ambientGrad u.1 k‖]
      have hle : ‖ambientVal u.1‖ ≤ ‖u.1‖ := by
        nlinarith [norm_nonneg (ambientVal u.1), norm_nonneg u.1]
      exact hle
    have h2 : (L.shift μ).toH1ZeroBilinForm hU (hbd.shift μ) u u ≤ ‖hf.toLp f‖ * ‖u‖ := by
      rw [hu' u]
      calc inner ℝ (hf.toLp f) (ambientVal u.1)
          ≤ ‖hf.toLp f‖ * ‖ambientVal u.1‖ := real_inner_le_norm _ _
        _ ≤ ‖hf.toLp f‖ * ‖u‖ := mul_le_mul_of_nonneg_left hval_le (norm_nonneg _)
    by_cases hu0 : ‖u‖ = 0
    · rw [hu0]; positivity
    · have hup : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
      have h3 : (θ / 2) * ‖u‖ ≤ ‖hf.toLp f‖ := by nlinarith
      calc ‖u‖ = (2 / θ) * ((θ / 2) * ‖u‖) := by field_simp
        _ ≤ (2 / θ) * ‖hf.toLp f‖ := mul_le_mul_of_nonneg_left h3 (by positivity)
  refine ⟨u, ⟨hu', hweak, hest⟩, fun u' hu' => hu_uniq u' (fun v => by rw [hu'.1 v, hF_apply])⟩

/-- **Unshifted Weak Solvability with Positive Zero-Order Term** on any measurable domain `U`
(including unbounded domains such as `ℝ^n`): when `b = 0` and `c ≥ c₀ > 0`, `-div(a ∇u) + c u = f`
has a unique weak solution `u ∈ H¹₀(U)` via Mathlib's `LaxMilgram`. -/
theorem existsUnique_weakSolution_posZeroOrder {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {θ Λ C₀ c₀ : ℝ} (hell : L.IsUniformlyEllipticOn U θ)
    (hbd : L.IsBoundedCoeffsOn U Λ 0 C₀) (hc₀ : 0 < c₀)
    (hb0 : ∀ x ∈ U, ∀ i, L.b x i = 0) (hc_ge : ∀ x ∈ U, c₀ ≤ L.c x)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 (volume.restrict U)) :
    ∃! u : H1ZeroSpace U,
      (∀ v : H1ZeroSpace U,
        L.toH1ZeroBilinForm hU hbd u v = inner ℝ (hf.toLp f) (ambientVal v.1)) ∧
      L.IsWeakSolutionOn U f (ambientVal u.1) := by
  have hcoerc := L.isCoercive_posZeroOrder_toH1ZeroBilinForm hU hell hbd hc₀ hb0 hc_ge
  let F : StrongDual ℝ (H1ZeroSpace U) :=
    ((innerSL ℝ (hf.toLp f)).comp (ambientValCLM U)).comp (h1ZeroToAmbient U)
  have hF_apply : ∀ v : H1ZeroSpace U, F v = inner ℝ (hf.toLp f) (ambientVal v.1) := fun _ => rfl
  obtain ⟨u, hu, hu_uniq⟩ := L.existsUnique_weakSolution_of_isCoercive hU hbd hcoerc F
  have hu' : ∀ v : H1ZeroSpace U,
      L.toH1ZeroBilinForm hU hbd u v = inner ℝ (hf.toLp f) (ambientVal v.1) :=
    fun v => by rw [hu v, hF_apply]
  exact ⟨u, ⟨hu', L.isWeakSolutionOn_of_toH1ZeroBilinForm_eq hU hbd hf hu'⟩,
    fun u' hu' => hu_uniq u' (fun v => by rw [hu'.1 v, hF_apply])⟩

end DivergenceEllipticOp

/-! ### Poincaré Inequality on Bounded Domains and Unshifted Dirichlet Solvability -/

/-- **Poincaré Inequality on Bounded Sets**: If `U ⊆ closedBall 0 R` (`0 ≤ R`) and `k : Fin n`,
then for every `u ∈ H¹₀(U)`, `∫_U u² ≤ (2 R)² ∫_U (∂_k u)²`. -/
theorem poincare_inequality_of_subset_closedBall {U : Set (EuclideanSpace ℝ (Fin n))}
    {R : ℝ} (hUR : U ⊆ closedBall 0 R) (k : Fin n) (u : H1ZeroSpace U) :
    ‖ambientVal u.1‖ ^ 2 ≤ (2 * R) ^ 2 * ‖ambientGrad u.1 k‖ ^ 2 := by
  -- First prove the inequality on every smooth test function φ ∈ C^∞_c(U) via IBP on x_k * φ(x)^2
  have htest_ineq : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, IsSmoothTestOn U φ →
      ∫ x in U, (φ x) ^ 2 ≤ (2 * R) ^ 2 * ∫ x in U, (partialDeriv k φ x) ^ 2 := by
    intro φ hφ
    have hcoord_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) => x k) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
    have hcoord_cd1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) => x k) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
    have hcoord_pd : ∀ x : EuclideanSpace ℝ (Fin n),
        partialDeriv k (fun y : EuclideanSpace ℝ (Fin n) => y k) x = 1 := by
      intro x
      change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) k) x (stdBasis k) = 1
      rw [(EuclideanSpace.proj (𝕜 := ℝ) k).fderiv]
      simp [stdBasis]
    have hφ1 : ContDiff ℝ 1 φ := hφ.contDiff_one
    have hprod_test : IsSmoothTestOn U (fun x : EuclideanSpace ℝ (Fin n) => x k * (φ x) ^ 2) := by
      refine ⟨hcoord_cd.mul (hφ.1.pow 2), ?_, ?_⟩
      · refine HasCompactSupport.of_support_subset_isCompact hφ.2.1.isCompact fun x hx => ?_
        apply subset_tsupport φ
        intro hφ0
        apply hx
        simp [hφ0]
      · refine subset_trans (closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)) hφ.2.2
        apply subset_tsupport φ
        intro hφ0
        apply hx
        simp [hφ0]
    have hibp : ∫ x in U, partialDeriv k (fun y => y k * (φ y) ^ 2) x = 0 := by
      have h1 := (HasWeakPartialDerivOn.of_contDiff (U := U)
        (contDiff_const (c := (1 : ℝ))) k).2.2 _ hprod_test
      simpa [partialDeriv_const] using h1
    have hpd_exp : ∀ x, partialDeriv k (fun y => y k * (φ y) ^ 2) x =
        (φ x) ^ 2 + 2 * x k * φ x * partialDeriv k φ x := by
      intro x
      rw [partialDeriv_mul (hcoord_cd1.differentiable one_ne_zero x)
          ((hφ1.pow 2).differentiable one_ne_zero x),
        hcoord_pd x, partialDeriv_sq (hφ1.differentiable one_ne_zero x)]
      ring
    simp_rw [hpd_exp] at hibp
    have hφ2_int : Integrable (fun x => (φ x) ^ 2) (volume.restrict U) :=
      (hφ.memLp_restrict 2).integrable_sq
    have hcross_int : Integrable (fun x => 2 * x k * φ x * partialDeriv k φ x) (volume.restrict U) := by
      have hcont : Continuous (fun x => 2 * x k * φ x * partialDeriv k φ x) :=
        ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) k).continuous).mul hφ.continuous).mul
          (hφ.continuous_partialDeriv k)
      have hcs : HasCompactSupport (fun x => 2 * x k * φ x * partialDeriv k φ x) :=
        HasCompactSupport.of_support_subset_isCompact hφ.2.1.isCompact fun x hx => by
          apply subset_tsupport φ
          intro hφ0
          apply hx
          simp [hφ0]
      exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn
    rw [integral_add hφ2_int hcross_int] at hibp
    have hpt_bound : ∀ x, -(2 * x k * φ x * partialDeriv k φ x) ≤
        (1 / 2) * (φ x) ^ 2 + 2 * R ^ 2 * (partialDeriv k φ x) ^ 2 := by
      intro x
      by_cases hx : x ∈ tsupport φ
      · have hxR : |x k| ≤ R := by
          have hxU : x ∈ U := hφ.2.2 hx
          have hxb : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hUR hxU
          exact le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x k) hxb
        have hprod : -(2 * x k * φ x * partialDeriv k φ x) ≤
            2 * R * |φ x| * |partialDeriv k φ x| := by
          have h1 : |2 * x k * φ x * partialDeriv k φ x| ≤ 2 * R * |φ x| * |partialDeriv k φ x| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
            gcongr
          linarith [neg_abs_le (2 * x k * φ x * partialDeriv k φ x)]
        have hsq : 0 ≤ (|φ x| - 2 * R * |partialDeriv k φ x|) ^ 2 := sq_nonneg _
        nlinarith [sq_abs (φ x), sq_abs (partialDeriv k φ x)]
      · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hφ0]
        simp only [mul_zero, zero_mul, neg_zero, zero_pow two_ne_zero, zero_add]
        positivity
    have hdφ2_int : Integrable (fun x => (partialDeriv k φ x) ^ 2) (volume.restrict U) :=
      (hφ.memLp_partialDeriv_restrict k 2).integrable_sq
    have hineq := integral_mono hcross_int.neg
      ((hφ2_int.const_mul (1 / 2)).add (hdφ2_int.const_mul (2 * R ^ 2))) hpt_bound
    simp only [Pi.neg_apply, Pi.add_apply] at hineq
    rw [integral_neg, integral_add (hφ2_int.const_mul _) (hdφ2_int.const_mul _),
      integral_const_mul, integral_const_mul] at hineq
    linarith
  -- Extend from span of smooth tests to the closed subspace H1ZeroSubmodule U
  let S : Set (AmbientH1 U) :=
    {w : AmbientH1 U | ‖ambientVal w‖ ^ 2 ≤ (2 * R) ^ 2 * ‖ambientGrad w k‖ ^ 2}
  have hS_closed : IsClosed S := by
    have hc1 : Continuous (fun w : AmbientH1 U => ‖ambientVal w‖ ^ 2) :=
      ((DivergenceEllipticOp.ambientValCLM U).continuous.norm).pow 2
    have hgrad_clm : Continuous (fun w : AmbientH1 U => ambientGrad w k) := by
      refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      have hsq : ‖ambientGrad (x - y) k‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
        rw [ambientH1_norm_sq]
        have hk : ‖ambientGrad (x - y) k‖ ^ 2 ≤ ∑ j : Fin n, ‖ambientGrad (x - y) j‖ ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg ‖ambientGrad (x - y) j‖) (Finset.mem_univ k)
        linarith [sq_nonneg ‖ambientVal (x - y)‖]
      have h1 : ‖ambientGrad x k - ambientGrad y k‖ ^ 2 ≤ ‖x - y‖ ^ 2 := hsq
      nlinarith [norm_nonneg (ambientGrad x k - ambientGrad y k), norm_nonneg (x - y)]
    have hc2 : Continuous (fun w : AmbientH1 U => (2 * R) ^ 2 * ‖ambientGrad w k‖ ^ 2) :=
      continuous_const.mul (hgrad_clm.norm.pow 2)
    exact isClosed_le hc1 hc2
  -- Every element of the span of smooth tests is itself `(testToH1 U hφ).1` for a smooth test `φ`
  have hspan_test : ∀ w ∈ Submodule.span ℝ
      {x : AmbientH1 U | ∃ φ, ∃ hφ : IsSmoothTestOn U φ, x = (testToH1 U hφ).1},
      ∃ φ, ∃ hφ : IsSmoothTestOn U φ, w = (testToH1 U hφ).1 := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · exact fun _ h => h
    · refine ⟨0, IsSmoothTestOn.zero U, ?_⟩
      apply (WithLp.ofLp_injective 2)
      refine Prod.ext ?_ (WithLp.ofLp_injective 2 (funext fun j => ?_))
      · refine Lp.ext ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict U),
          ((IsSmoothTestOn.zero U).memLp_restrict 2).coeFn_toLp] with x h0 h1
        change (0 : Lp ℝ 2 (volume.restrict U)) x =
          ((IsSmoothTestOn.zero U).memLp_restrict 2).toLp (0 : EuclideanSpace ℝ (Fin n) → ℝ) x
        rw [h0, h1]
      · refine Lp.ext ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict U),
          ((IsSmoothTestOn.zero U).memLp_partialDeriv_restrict j 2).coeFn_toLp] with x h0 h1
        change (0 : Lp ℝ 2 (volume.restrict U)) x =
          ((IsSmoothTestOn.zero U).memLp_partialDeriv_restrict j 2).toLp
            (partialDeriv j (0 : EuclideanSpace ℝ (Fin n) → ℝ)) x
        rw [h0, h1]
        exact (partialDeriv_const j 0 x).symm
    · rintro _ _ _ _ ⟨φ₁, hφ₁, rfl⟩ ⟨φ₂, hφ₂, rfl⟩
      refine ⟨fun x => φ₁ x + φ₂ x, hφ₁.add hφ₂, ?_⟩
      apply (WithLp.ofLp_injective 2)
      refine Prod.ext ?_ (WithLp.ofLp_injective 2 (funext fun j => ?_))
      · refine Lp.ext ?_
        filter_upwards [Lp.coeFn_add ((hφ₁.memLp_restrict 2).toLp φ₁) ((hφ₂.memLp_restrict 2).toLp φ₂),
          (hφ₁.memLp_restrict 2).coeFn_toLp, (hφ₂.memLp_restrict 2).coeFn_toLp,
          ((hφ₁.add hφ₂).memLp_restrict 2).coeFn_toLp] with x h1 h2 h3 h4
        change ((hφ₁.memLp_restrict 2).toLp φ₁ + (hφ₂.memLp_restrict 2).toLp φ₂) x =
          ((hφ₁.add hφ₂).memLp_restrict 2).toLp (fun x => φ₁ x + φ₂ x) x
        rw [h1, Pi.add_apply, h2, h3, h4]
      · refine Lp.ext ?_
        filter_upwards [Lp.coeFn_add ((hφ₁.memLp_partialDeriv_restrict j 2).toLp (partialDeriv j φ₁))
            ((hφ₂.memLp_partialDeriv_restrict j 2).toLp (partialDeriv j φ₂)),
          (hφ₁.memLp_partialDeriv_restrict j 2).coeFn_toLp,
          (hφ₂.memLp_partialDeriv_restrict j 2).coeFn_toLp,
          ((hφ₁.add hφ₂).memLp_partialDeriv_restrict j 2).coeFn_toLp] with x h1 h2 h3 h4
        change ((hφ₁.memLp_partialDeriv_restrict j 2).toLp (partialDeriv j φ₁) +
            (hφ₂.memLp_partialDeriv_restrict j 2).toLp (partialDeriv j φ₂)) x =
          ((hφ₁.add hφ₂).memLp_partialDeriv_restrict j 2).toLp (partialDeriv j (fun x => φ₁ x + φ₂ x)) x
        rw [h1, Pi.add_apply, h2, h3, h4,
          partialDeriv_add (hφ₁.contDiff_one.differentiable one_ne_zero x)
            (hφ₂.contDiff_one.differentiable one_ne_zero x)]
    · rintro r _ _ ⟨φ, hφ, rfl⟩
      refine ⟨fun x => r * φ x, hφ.smul r, ?_⟩
      apply (WithLp.ofLp_injective 2)
      refine Prod.ext ?_ (WithLp.ofLp_injective 2 (funext fun j => ?_))
      · refine Lp.ext ?_
        filter_upwards [Lp.coeFn_smul r ((hφ.memLp_restrict 2).toLp φ),
          (hφ.memLp_restrict 2).coeFn_toLp,
          ((hφ.smul r).memLp_restrict 2).coeFn_toLp] with x h1 h2 h3
        change (r • (hφ.memLp_restrict 2).toLp φ) x = ((hφ.smul r).memLp_restrict 2).toLp (fun x => r * φ x) x
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]
      · refine Lp.ext ?_
        filter_upwards [Lp.coeFn_smul r ((hφ.memLp_partialDeriv_restrict j 2).toLp (partialDeriv j φ)),
          (hφ.memLp_partialDeriv_restrict j 2).coeFn_toLp,
          ((hφ.smul r).memLp_partialDeriv_restrict j 2).coeFn_toLp] with x h1 h2 h3
        change (r • (hφ.memLp_partialDeriv_restrict j 2).toLp (partialDeriv j φ)) x =
          ((hφ.smul r).memLp_partialDeriv_restrict j 2).toLp (partialDeriv j (fun x => r * φ x)) x
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3,
          partialDeriv_smul (hφ.contDiff_one.differentiable one_ne_zero x)]
  have hspan_sub : (Submodule.span ℝ
      {x : AmbientH1 U | ∃ φ, ∃ hφ : IsSmoothTestOn U φ, x = (testToH1 U hφ).1} : Set (AmbientH1 U)) ⊆ S := by
    intro w hw
    rcases hspan_test w hw with ⟨φ, hφ, rfl⟩
    change ‖ambientVal (testToH1 U hφ).1‖ ^ 2 ≤ (2 * R) ^ 2 * ‖ambientGrad (testToH1 U hφ).1 k‖ ^ 2
    rw [lp_norm_sq_eq_integral, lp_norm_sq_eq_integral]
    have hL : ∫ x in U, (ambientVal (testToH1 U hφ).1 x) ^ 2 = ∫ x in U, (φ x) ^ 2 :=
      integral_congr_ae ((hφ.memLp_restrict 2).coeFn_toLp.mono fun x hx => by
        change (((hφ.memLp_restrict 2).toLp φ) x) ^ 2 = (φ x) ^ 2
        rw [hx])
    have hR' : ∫ x in U, (ambientGrad (testToH1 U hφ).1 k x) ^ 2 =
        ∫ x in U, (partialDeriv k φ x) ^ 2 :=
      integral_congr_ae ((hφ.memLp_partialDeriv_restrict k 2).coeFn_toLp.mono fun x hx => by
        change (((hφ.memLp_partialDeriv_restrict k 2).toLp (partialDeriv k φ)) x) ^ 2 =
          (partialDeriv k φ x) ^ 2
        rw [hx])
    rw [hL, hR']
    exact htest_ineq φ hφ
  exact closure_minimal hspan_sub hS_closed u.2

namespace DivergenceEllipticOp

/-- Coercivity without shift on any bounded set `U ⊆ closedBall 0 R` (`n ≥ 1`) when `b = 0` and
`c ≥ 0` on `U`, via the Poincaré inequality. -/
theorem isCoercive_of_bounded_nonnegZeroOrder [NeZero n] {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {θ Λ C₀ R : ℝ} (hUR : U ⊆ closedBall 0 R)
    (hell : L.IsUniformlyEllipticOn U θ) (hbd : L.IsBoundedCoeffsOn U Λ 0 C₀)
    (hb0 : ∀ x ∈ U, ∀ i, L.b x i = 0) (hc_nn : ∀ x ∈ U, 0 ≤ L.c x) :
    IsCoercive (L.toH1ZeroBilinForm hU hbd) := by
  let α : ℝ := θ / (1 + (2 * R) ^ 2)
  have hα_pos : 0 < α := div_pos hell.1 (by positivity)
  refine ⟨α, hα_pos, fun u => ?_⟩
  have hB_int := L.integrable_bilinearIntegrand hU hbd
    (Lp.memLp (ambientVal u.1)) (fun i => Lp.memLp (ambientGrad u.1 i))
    (Lp.memLp (ambientVal u.1)) (fun j => Lp.memLp (ambientGrad u.1 j))
  have hG_int : Integrable (fun x => θ * ∑ i : Fin n, (ambientGrad u.1 i x) ^ 2) (volume.restrict U) :=
    (integrable_finsetSum _ fun i _ => (Lp.memLp (ambientGrad u.1 i)).integrable_sq).const_mul θ
  have hpt : ∀ x ∈ U,
      θ * ∑ i : Fin n, (ambientGrad u.1 i x) ^ 2 ≤
      L.bilinearIntegrand (ambientVal u.1) (fun i => ambientGrad u.1 i)
        (ambientVal u.1) (fun j => ambientGrad u.1 j) x := by
    intro x hx
    unfold bilinearIntegrand
    have hbzero : ∑ i : Fin n, L.b x i * ambientGrad u.1 i x * ambientVal u.1 x = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hb0 x hx i]
    rw [hbzero, add_zero]
    have h1 := hell.2 x hx (fun i => ambientGrad u.1 i x)
    have h2 : 0 ≤ L.c x * ambientVal u.1 x * ambientVal u.1 x := by
      have : L.c x * ambientVal u.1 x * ambientVal u.1 x = L.c x * (ambientVal u.1 x) ^ 2 := by ring
      rw [this]
      exact mul_nonneg (hc_nn x hx) (sq_nonneg _)
    linarith
  have hint := integral_mono_ae hG_int hB_int ((ae_restrict_mem hU).mono hpt)
  rw [integral_const_mul,
    integral_finsetSum _ fun i _ => (Lp.memLp (ambientGrad u.1 i)).integrable_sq] at hint
  simp_rw [← lp_norm_sq_eq_integral] at hint
  have hpoinc := poincare_inequality_of_subset_closedBall hUR (⟨0, NeZero.pos n⟩ : Fin n) u
  have hgrad0 : ‖ambientGrad u.1 ⟨0, NeZero.pos n⟩‖ ^ 2 ≤
      ∑ i : Fin n, ‖ambientGrad u.1 i‖ ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg ‖ambientGrad u.1 i‖) (Finset.mem_univ _)
  have hnorm_le : ‖u‖ ^ 2 ≤ (1 + (2 * R) ^ 2) * ∑ i : Fin n, ‖ambientGrad u.1 i‖ ^ 2 := by
    change ‖u.1‖ ^ 2 ≤ _
    rw [ambientH1_norm_sq]
    nlinarith
  have hgoal : α * ‖u‖ ^ 2 ≤ θ * ∑ i : Fin n, ‖ambientGrad u.1 i‖ ^ 2 := by
    have hden : 0 < 1 + (2 * R) ^ 2 := by positivity
    calc α * ‖u‖ ^ 2
        ≤ α * ((1 + (2 * R) ^ 2) * ∑ i : Fin n, ‖ambientGrad u.1 i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_le hα_pos.le
      _ = θ * ∑ i : Fin n, ‖ambientGrad u.1 i‖ ^ 2 := by
          simp only [α]; field_simp [hden.ne']
  rw [toH1ZeroBilinForm_apply]
  have hsq : α * ‖u‖ * ‖u‖ = α * ‖u‖ ^ 2 := by ring
  rw [hsq]
  exact le_trans hgoal hint

/-- **Unshifted Dirichlet Solvability on Bounded Domains** (Evans §6.2.1–6.2.2; Gilbarg–Trudinger
special case of Theorem 8.3 with `b = 0`, `c ≥ 0`, and homogeneous Dirichlet data): On any bounded measurable domain `U ⊆ closedBall 0 R` (`n ≥ 1`), for uniformly
elliptic `L` with `b = 0` and `c ≥ 0` and any `f ∈ L²(U)`, the homogeneous Dirichlet problem
`-div(a ∇u) + c u = f` has a unique weak solution `u ∈ H¹₀(U)` via Mathlib's `LaxMilgram`. -/
theorem existsUnique_weakSolution_dirichlet_of_bounded [NeZero n] {L : DivergenceEllipticOp n}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {θ Λ C₀ R : ℝ} (hUR : U ⊆ closedBall 0 R)
    (hell : L.IsUniformlyEllipticOn U θ) (hbd : L.IsBoundedCoeffsOn U Λ 0 C₀)
    (hb0 : ∀ x ∈ U, ∀ i, L.b x i = 0) (hc_nn : ∀ x ∈ U, 0 ≤ L.c x)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 (volume.restrict U)) :
    ∃! u : H1ZeroSpace U,
      (∀ v : H1ZeroSpace U,
        L.toH1ZeroBilinForm hU hbd u v = inner ℝ (hf.toLp f) (ambientVal v.1)) ∧
      L.IsWeakSolutionOn U f (ambientVal u.1) := by
  have hcoerc := L.isCoercive_of_bounded_nonnegZeroOrder hU hUR hell hbd hb0 hc_nn
  let F : StrongDual ℝ (H1ZeroSpace U) :=
    ((innerSL ℝ (hf.toLp f)).comp (ambientValCLM U)).comp (h1ZeroToAmbient U)
  have hF_apply : ∀ v : H1ZeroSpace U, F v = inner ℝ (hf.toLp f) (ambientVal v.1) := fun _ => rfl
  obtain ⟨u, hu, hu_uniq⟩ := L.existsUnique_weakSolution_of_isCoercive hU hbd hcoerc F
  have hu' : ∀ v : H1ZeroSpace U,
      L.toH1ZeroBilinForm hU hbd u v = inner ℝ (hf.toLp f) (ambientVal v.1) :=
    fun v => by rw [hu v, hF_apply]
  exact ⟨u, ⟨hu', L.isWeakSolutionOn_of_toH1ZeroBilinForm_eq hU hbd hf hu'⟩,
    fun u' hu' => hu_uniq u' (fun v => by rw [hu'.1 v, hF_apply])⟩

end DivergenceEllipticOp

end TruthMines.Core.Analysis.EllipticRegularity
