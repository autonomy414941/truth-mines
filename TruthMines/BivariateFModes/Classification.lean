import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Beta
import Mathlib.Topology.Order.IntermediateValue
import TruthMines.Core.Analysis.BetaIntegral

set_option autoImplicit false

/-!
# Joint and Conditional Modes and Sharp TP₂ Boundary of the El-Bassiouny–Jones Bivariate F Law

This module formalizes the complete main theorem of `experiments/bivariate-f-modes/README.md`
concerning the El-Bassiouny–Jones bivariate F distribution
(El-Bassiouny and Jones, *Statistical Methods & Applications* **18** (2009), 465–481):

1. **Joint and boundary modes & axis divergence**:
   - For `n₁, n₂ ≥ 2` (with `ν₁ > 0` and `ν₁ ≤ ν₂`), the joint density extended continuously to
     `[0, ∞)²` admits a unique global maximizer (mode) `(F₁*, F₂*) ∈ [0, ∞)²`, which lies in the
     open quadrant `(0, ∞)²` iff `n₁ > 2 ∧ n₂ > 2`, equals `(0, ν₂(n₂ - 2)/(n₂(ν₂ + 4)))` when
     `n₁ = 2 < n₂`, and along every nonconstant straight segment emanating from `(F₁*, F₂*)` in
     `[0, ∞)²` the density strictly decreases.
   - Whenever `n₁ < 2` or `n₂ < 2`, the joint density is unbounded on `(0, ∞)²`, admits no
     finite-valued maximizer, and diverges to `+∞` upon approaching the corresponding axis with
     the other coordinate fixed and positive.
2. **Conditional density classification & bimodal counterexample**:
   - For `(n₁, n₂, ν₁, ν₂) = (40, 50, 40, 41)`, the normalized conditional density of `F₂` given
     `F₁ = 100` on `(0, ∞)` has **exactly two strict local maxima (modes)** separated by **one
     strict local minimum**, and this exact two-mode / one-minimum structure persists for every
     conditioning value `F₁` in an open interval containing `100`.
   - Conditioning in the opposite direction (`F₁` given `F₂ = f₂ > 0`) for any `n₁, n₂, ν₁ > 0`
     with `ν₁ ≤ ν₂` always yields a strictly decreasing (`n₁ ≤ 2`) or strictly single-peaked
     (`n₁ > 2`) normalized conditional density on `(0, ∞)`.
3. **Sharp total positivity of order two (`TP₂`) boundary**:
   - The joint density is `TP₂` on `(0, ∞)²` iff `ν₂ - ν₁ ∈ {0} ∪ [2, ∞)`.
   - Throughout `ν₂ - ν₁ ∈ {0} ∪ [2, ∞)`, the mixed log derivative `∂_{F₁} ∂_{F₂} log f_F` is
     strictly positive at every interior point `(F₁, F₂) ∈ (0, ∞)²`, and every nondegenerate
     interior rectangle `0 < F₁ < F₁'`, `0 < F₂ < F₂'` has strictly positive `2 × 2` determinant.
   - Whenever `0 < ν₂ - ν₁ < 2`, there exists a nondegenerate interior rectangle in `(0, ∞)²` with
     strictly negative `2 × 2` determinant.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter Set

namespace TruthMines.BivariateFModes

/-! ## Section 1: Open-Interval FTC, Substitution, and Real Beta Integral Helpers -/

open TruthMines.Core.BetaIntegral hiding real_betaIntegral_eq

/-- Change of variables on `(0, 1)` for a strictly increasing `C¹` diffeomorphism `ϕ : [0, 1] → [0, 1]`
fixing `0` and `1`, handling arbitrary endpoint singularities via compact exhaustion. -/
lemma integral_Ioo_comp_mul_deriv {ϕ ϕ' g : ℝ → ℝ}
    (hϕ_cont : ContinuousOn ϕ (Set.Icc 0 1))
    (hϕ0 : ϕ 0 = 0) (hϕ1 : ϕ 1 = 1)
    (hϕ_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ϕ (ϕ' x) x)
    (hϕ'_cont : ContinuousOn ϕ' (Set.Ioo (0 : ℝ) 1))
    (hϕ'_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < ϕ' x)
    (hg_cont : ContinuousOn g (Set.Ioo (0 : ℝ) 1))
    (hg_int : IntegrableOn g (Set.Ioo (0 : ℝ) 1))
    (hcomp_int : IntegrableOn (fun x ↦ g (ϕ x) * ϕ' x) (Set.Ioo (0 : ℝ) 1)) :
    (∫ x in Set.Ioo (0 : ℝ) 1, g (ϕ x) * ϕ' x) = ∫ u in Set.Ioo (0 : ℝ) 1, g u := by
  have hϕ_mono : StrictMonoOn ϕ (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hϕ_cont ?_
    rw [interior_Icc]
    intro x hx
    rw [(hϕ_deriv x hx).deriv]
    exact hϕ'_pos x hx
  have hϕ_maps : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ϕ x ∈ Set.Ioo (0 : ℝ) 1 := by
    intro x hx
    refine ⟨?_, ?_⟩
    · simpa [hϕ0] using hϕ_mono ⟨le_refl 0, zero_le_one⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
    · simpa [hϕ1] using hϕ_mono ⟨hx.1.le, hx.2.le⟩ ⟨zero_le_one, le_refl 1⟩ hx.2
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  let an : ℕ → ℝ := fun n ↦ δ n
  let bn : ℕ → ℝ := fun n ↦ 1 - δ n
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ div_pos one_pos (by positivity)
  have hδ_lt_half : ∀ n : ℕ, δ n < 1 / 2 := by
    intro n
    dsimp only [δ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have han_mem : ∀ n : ℕ, an n ∈ Set.Ioo (0 : ℝ) 1 :=
    fun n ↦ ⟨hδ_pos n, by dsimp [an]; linarith [hδ_lt_half n]⟩
  have hbn_mem : ∀ n : ℕ, bn n ∈ Set.Ioo (0 : ℝ) 1 :=
    fun n ↦ ⟨by dsimp [bn]; linarith [hδ_lt_half n], by dsimp [bn]; linarith [hδ_pos n]⟩
  have hab_n : ∀ n : ℕ, an n < bn n := fun n ↦ by dsimp [an, bn]; linarith [hδ_lt_half n]
  have hδ_zero : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 3) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
  have han_zero : Tendsto an atTop (𝓝 0) := hδ_zero
  have hbn_one : Tendsto bn atTop (𝓝 1) := by
    simpa [bn] using (tendsto_const_nhds (x := (1 : ℝ))).sub hδ_zero
  have hϕan_zero : Tendsto (fun n ↦ ϕ (an n)) atTop (𝓝 0) := by
    have hmem : ∀ n, an n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ ⟨(han_mem n).1.le, (han_mem n).2.le⟩
    have h1 : Tendsto an atTop (𝓝[Set.Icc 0 1] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ han_zero (Eventually.of_forall hmem)
    have h2 := (hϕ_cont 0 ⟨le_refl 0, zero_le_one⟩).tendsto.comp h1
    rwa [hϕ0] at h2
  have hϕbn_one : Tendsto (fun n ↦ ϕ (bn n)) atTop (𝓝 1) := by
    have hmem : ∀ n, bn n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ ⟨(hbn_mem n).1.le, (hbn_mem n).2.le⟩
    have h1 : Tendsto bn atTop (𝓝[Set.Icc 0 1] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hbn_one (Eventually.of_forall hmem)
    have h2 := (hϕ_cont 1 ⟨zero_le_one, le_refl 1⟩).tendsto.comp h1
    rwa [hϕ1] at h2
  have hsub : ∀ n : ℕ,
      (∫ x in Set.Ioo (an n) (bn n), g (ϕ x) * ϕ' x) = ∫ u in Set.Ioo (ϕ (an n)) (ϕ (bn n)), g u := by
    intro n
    have hϕab : ϕ (an n) < ϕ (bn n) :=
      hϕ_mono ⟨(han_mem n).1.le, (han_mem n).2.le⟩ ⟨(hbn_mem n).1.le, (hbn_mem n).2.le⟩ (hab_n n)
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (hab_n n).le,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hϕab.le]
    have hsub_Ioo : Set.uIcc (an n) (bn n) ⊆ Set.Ioo (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le (hab_n n).le]
      intro x hx
      exact ⟨lt_of_lt_of_le (han_mem n).1 hx.1, lt_of_le_of_lt hx.2 (hbn_mem n).2⟩
    refine intervalIntegral.integral_comp_mul_deriv' (f := ϕ) (f' := ϕ') (g := g)
      (fun x hx ↦ hϕ_deriv x (hsub_Ioo hx))
      (hϕ'_cont.mono hsub_Ioo)
      (hg_cont.mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact hϕ_maps x (hsub_Ioo hx)
  let L : ℕ → ℝ → ℝ := fun n ↦ (Set.Ioo (an n) (bn n)).indicator (fun x ↦ g (ϕ x) * ϕ' x)
  let R : ℕ → ℝ → ℝ := fun n ↦ (Set.Ioo (ϕ (an n)) (ϕ (bn n))).indicator g
  have hLR_eq : ∀ n : ℕ, (∫ x in Set.Ioo (0 : ℝ) 1, L n x) = ∫ u in Set.Ioo (0 : ℝ) 1, R n u := by
    intro n
    dsimp only [L, R]
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo,
      MeasureTheory.setIntegral_indicator measurableSet_Ioo]
    have hinter1 : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (an n) (bn n) = Set.Ioo (an n) (bn n) :=
      Set.inter_eq_right.mpr fun x hx ↦
        ⟨lt_trans (han_mem n).1 hx.1, lt_trans hx.2 (hbn_mem n).2⟩
    have hinter2 : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (ϕ (an n)) (ϕ (bn n)) =
        Set.Ioo (ϕ (an n)) (ϕ (bn n)) :=
      Set.inter_eq_right.mpr fun u hu ↦
        ⟨lt_trans (hϕ_maps _ (han_mem n)).1 hu.1, lt_trans hu.2 (hϕ_maps _ (hbn_mem n)).2⟩
    rw [hinter1, hinter2, hsub n]
  have hL : Tendsto (fun n ↦ ∫ x in Set.Ioo (0 : ℝ) 1, L n x) atTop
      (𝓝 (∫ x in Set.Ioo (0 : ℝ) 1, g (ϕ x) * ϕ' x)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun x ↦ ‖g (ϕ x) * ϕ' x‖)
      (fun n ↦ hcomp_int.aestronglyMeasurable.indicator measurableSet_Ioo)
      hcomp_int.norm (fun n ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · dsimp only [L]
      by_cases hx : x ∈ Set.Ioo (an n) (bn n)
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [han_zero.eventually (Iio_mem_nhds hx.1),
        hbn_one.eventually (Ioi_mem_nhds hx.2)] with n h1 h2
      dsimp only [L]
      rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨h1, h2⟩)]
  have hR : Tendsto (fun n ↦ ∫ u in Set.Ioo (0 : ℝ) 1, R n u) atTop
      (𝓝 (∫ u in Set.Ioo (0 : ℝ) 1, g u)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun u ↦ ‖g u‖)
      (fun n ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ioo)
      hg_int.norm (fun n ↦ Eventually.of_forall fun u ↦ ?_) ?_
    · dsimp only [R]
      by_cases hu : u ∈ Set.Ioo (ϕ (an n)) (ϕ (bn n))
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu, norm_zero]; exact norm_nonneg _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hϕan_zero.eventually (Iio_mem_nhds hu.1),
        hϕbn_one.eventually (Ioi_mem_nhds hu.2)] with n h1 h2
      dsimp only [R]
      rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨h1, h2⟩)]
  simp_rw [hLR_eq] at hL
  exact tendsto_nhds_unique hL hR

/-! ### Real Beta integrability and `betaPDFReal` identities -/

lemma real_betaIntegral_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∫ s in Set.Ioo (0 : ℝ) 1, s ^ (u - 1) * (1 - s) ^ (v - 1)) =
      ProbabilityTheory.beta u v :=
  TruthMines.Core.BetaIntegral.real_betaIntegral_eq hu hv

lemma betaPDFReal_eq_on_Ioo {u v t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.betaPDFReal u v t =
      (ProbabilityTheory.beta u v)⁻¹ * (t ^ (u - 1) * (1 - t) ^ (v - 1)) := by
  unfold ProbabilityTheory.betaPDFReal
  rw [ite_eq_left ⟨ht.1, ht.2⟩, one_div, mul_assoc]

lemma integrableOn_betaPDFReal_Ioo {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (ProbabilityTheory.betaPDFReal u v) (Set.Ioo (0 : ℝ) 1) := by
  have h1 : IntegrableOn (fun t ↦ (ProbabilityTheory.beta u v)⁻¹ * (t ^ (u - 1) * (1 - t) ^ (v - 1)))
      (Set.Ioo (0 : ℝ) 1) := (integrableOn_beta_Ioo hu hv).const_mul (ProbabilityTheory.beta u v)⁻¹
  exact h1.congr_fun (fun _ ht ↦ (betaPDFReal_eq_on_Ioo ht).symm) measurableSet_Ioo

lemma integral_betaPDFReal_Ioo_eq_one {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∫ t in Set.Ioo (0 : ℝ) 1, ProbabilityTheory.betaPDFReal u v t) = 1 := by
  have hcongr : (∫ t in Set.Ioo (0 : ℝ) 1, ProbabilityTheory.betaPDFReal u v t) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        (ProbabilityTheory.beta u v)⁻¹ * (t ^ (u - 1) * (1 - t) ^ (v - 1)) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ betaPDFReal_eq_on_Ioo ht
  rw [hcongr, MeasureTheory.integral_const_mul, real_betaIntegral_eq hu hv,
    inv_mul_cancel₀ (ne_of_gt (ProbabilityTheory.beta_pos hu hv))]

/-! ## Section 2: El-Bassiouny–Jones Bivariate F Density and Profile Factorization -/

/-- Normalizing constant `K = Γ(M) Γ(U) / (Γ(a) Γ(b) Γ(c) Γ(C))` in `(x, y)` coordinates, where
`a = n₁/2`, `b = n₂/2`, `c = ν₁/2`, `e = (ν₂ - ν₁)/2`, `U = a + c`, `C = U + e`, `M = C + b`. -/
noncomputable def bivariateFNormConst (n₁ n₂ ν₁ ν₂ : ℝ) : ℝ :=
  let a := n₁ / 2
  let b := n₂ / 2
  let c := ν₁ / 2
  let e := (ν₂ - ν₁) / 2
  let U := a + c
  let C := U + e
  let M := C + b
  Real.Gamma M * Real.Gamma U / (Real.Gamma a * Real.Gamma b * Real.Gamma c * Real.Gamma C)

/-- The hypergeometric Beta-expectation kernel `h(z) = E[(1 + z T)^(-M)]` with `T ~ Beta(U, e)`
for `e > 0`, and `(1 + z)^(-(U + b))` for `e = 0` (`T = 1`). This represents
`₂F₁(M, U; C; -z)` directly via `ProbabilityTheory.betaPDFReal` on all `z > -1` (including `z ≥ 1`),
avoiding radius-of-convergence truncation artifacts. -/
noncomputable def hypergeomKernel (U e b z : ℝ) : ℝ :=
  if e = 0 then
    (1 + z) ^ (-(U + b))
  else
    ∫ t in Set.Ioo (0 : ℝ) 1,
      (1 + z * t) ^ (-(U + e + b)) * ProbabilityTheory.betaPDFReal U e t

/-- One-variable profile `J_s(z) = z^s h(z)`. -/
noncomputable def profileJ (U e b s z : ℝ) : ℝ :=
  z ^ s * hypergeomKernel U e b z

/-- Second-coordinate factor `g(y) = y^(b - 1) (1 + y)^(-(b + c + e + 1))`. -/
noncomputable def profileG (b c e y : ℝ) : ℝ :=
  y ^ (b - 1) * (1 + y) ^ (-(b + c + e + 1))

/-- Density `f(x, y)` of the scaled pair `(x, y) = (n₁ F₁ / ν₁, n₂ F₂ / ν₂)` on `[0, ∞)²`
(and `0` outside `[0, ∞)²`), defined directly by the Beta expectation `K x^(a-1) y^(b-1) E[(1+y+Tx)^(-M)]`. -/
noncomputable def bivariateFDensityXY (n₁ n₂ ν₁ ν₂ x y : ℝ) : ℝ :=
  let a := n₁ / 2
  let b := n₂ / 2
  let c := ν₁ / 2
  let e := (ν₂ - ν₁) / 2
  let U := a + c
  let M := U + e + b
  if 0 ≤ x ∧ 0 ≤ y then
    bivariateFNormConst n₁ n₂ ν₁ ν₂ * x ^ (a - 1) * y ^ (b - 1) *
      (if e = 0 then (1 + y + x) ^ (-M)
       else ∫ t in Set.Ioo (0 : ℝ) 1,
         (1 + y + t * x) ^ (-M) * ProbabilityTheory.betaPDFReal U e t)
  else 0

/-- Joint density `f_F(F₁, F₂)` of the El-Bassiouny–Jones bivariate F distribution with degrees
of freedom `(n₁, n₂, ν₁, ν₂)` (`ν₁ ≤ ν₂`), extended by continuity to `[0, ∞)²` when `n₁, n₂ ≥ 2`. -/
noncomputable def bivariateFDensity (n₁ n₂ ν₁ ν₂ F₁ F₂ : ℝ) : ℝ :=
  if 0 ≤ F₁ ∧ 0 ≤ F₂ then
    (n₁ * n₂ / (ν₁ * ν₂)) *
      bivariateFDensityXY n₁ n₂ ν₁ ν₂ (n₁ * F₁ / ν₁) (n₂ * F₂ / ν₂)
  else 0

/-- Normalized conditional probability density of `F₂` given `F₁ = f₁` on `(0, ∞)`. -/
noncomputable def condDensityF2GivenF1 (n₁ n₂ ν₁ ν₂ f₁ f₂ : ℝ) : ℝ :=
  bivariateFDensity n₁ n₂ ν₁ ν₂ f₁ f₂ /
    ∫ u in Set.Ioi (0 : ℝ), bivariateFDensity n₁ n₂ ν₁ ν₂ f₁ u

/-- Normalized conditional probability density of `F₁` given `F₂ = f₂` on `(0, ∞)`. -/
noncomputable def condDensityF1GivenF2 (n₁ n₂ ν₁ ν₂ f₂ f₁ : ℝ) : ℝ :=
  bivariateFDensity n₁ n₂ ν₁ ν₂ f₁ f₂ /
    ∫ u in Set.Ioi (0 : ℝ), bivariateFDensity n₁ n₂ ν₁ ν₂ u f₂

/-- Total positivity of order two (`TP₂`) on the open positive quadrant `(0, ∞)²`. -/
def IsTP2OnOpenQuadrant (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 < x₁ → x₁ < x₂ → 0 < y₁ → y₁ < y₂ →
    F x₁ y₂ * F x₂ y₁ ≤ F x₁ y₁ * F x₂ y₂

lemma bivariateFNormConst_pos {n₁ n₂ ν₁ ν₂ : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hν₁ : 0 < ν₁) (hν₂ : ν₁ ≤ ν₂) :
    0 < bivariateFNormConst n₁ n₂ ν₁ ν₂ := by
  unfold bivariateFNormConst
  dsimp only
  have ha : 0 < n₁ / 2 := by linarith
  have hb : 0 < n₂ / 2 := by linarith
  have hc : 0 < ν₁ / 2 := by linarith
  have he : 0 ≤ (ν₂ - ν₁) / 2 := by linarith
  have hU : 0 < n₁ / 2 + ν₁ / 2 := by linarith
  have hC : 0 < n₁ / 2 + ν₁ / 2 + (ν₂ - ν₁) / 2 := by linarith
  have hM : 0 < n₁ / 2 + ν₁ / 2 + (ν₂ - ν₁) / 2 + n₂ / 2 := by linarith
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos hM) (Real.Gamma_pos_of_pos hU))
    (mul_pos (mul_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
      (Real.Gamma_pos_of_pos hc)) (Real.Gamma_pos_of_pos hC))

/-! ## Section 3: Parametric Beta Integrals, Gauss's ODE, and Euler Transformation -/

/-- Auxiliary unnormalized moment integral `∫ t in (0, 1), t^k (1 + z t)^(-p) t^(U-1) (1-t)^(e-1)`. -/
noncomputable def betaAux (U e : ℝ) (k : ℕ) (p z : ℝ) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1,
    (t ^ k * (1 + z * t) ^ (-p)) * (t ^ (U - 1) * (1 - t) ^ (e - 1))

lemma integrableOn_betaAux {U e : ℝ} (hU : 0 < U) (he : 0 < e) (k : ℕ) (p : ℝ)
    {z : ℝ} (hz : -1 / 2 < z) :
    IntegrableOn (fun t : ℝ ↦ (t ^ k * (1 + z * t) ^ (-p)) * (t ^ (U - 1) * (1 - t) ^ (e - 1)))
      (Set.Ioo (0 : ℝ) 1) := by
  let B : ℝ := max ((1 / 2 : ℝ) ^ (-p)) ((2 + |z|) ^ (-p))
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) (-p)) (le_max_left _ _)
  have hdom : IntegrableOn (fun t : ℝ ↦ B * (t ^ (U - 1) * (1 - t) ^ (e - 1))) (Set.Ioo (0 : ℝ) 1) :=
    (integrableOn_beta_Ioo hU he).const_mul B
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (t ^ k * (1 + z * t) ^ (-p)) * (t ^ (U - 1) * (1 - t) ^ (e - 1)))
      (Set.Ioo (0 : ℝ) 1) := by
    intro t ht
    have h1zt : 0 < 1 + z * t := by nlinarith [ht.1, ht.2]
    have h1mt : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    refine (((continuousAt_id.pow k).mul
      (ContinuousAt.rpow (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
        continuousAt_const (Or.inl (ne_of_gt h1zt)))).mul
      ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt ht.1))).mul
        (ContinuousAt.rpow (continuousAt_const.sub continuousAt_id) continuousAt_const
          (Or.inl h1mt)))).continuousWithinAt
  refine Integrable.mono' hdom (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h1zt_lb : (1 / 2 : ℝ) ≤ 1 + z * t := by nlinarith [ht.1, ht.2]
  have h1zt_ub : 1 + z * t ≤ 2 + |z| := by
    have hzt : z * t ≤ |z| := by
      calc z * t ≤ |z * t| := le_abs_self _
        _ = |z| * |t| := abs_mul z t
        _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left (by rw [abs_of_pos ht.1]; exact ht.2.le) (abs_nonneg z)
        _ = |z| := mul_one _
    linarith
  have htk_le : t ^ k ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
  have htk_nn : 0 ≤ t ^ k := pow_nonneg ht.1.le k
  have hw_nn : 0 ≤ t ^ (U - 1) * (1 - t) ^ (e - 1) :=
    mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)
  have hrpow_nn : 0 ≤ (1 + z * t) ^ (-p) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg htk_nn hrpow_nn) hw_nn)]
  have hrpow_le : (1 + z * t) ^ (-p) ≤ B := by
    rcases le_or_gt 0 (-p) with hp0 | hp0
    · exact le_trans (Real.rpow_le_rpow (by linarith) h1zt_ub hp0) (le_max_right _ _)
    · exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) h1zt_lb hp0.le) (le_max_left _ _)
  have hprod_le : t ^ k * (1 + z * t) ^ (-p) ≤ B := by
    calc t ^ k * (1 + z * t) ^ (-p) ≤ 1 * B := mul_le_mul htk_le hrpow_le hrpow_nn zero_le_one
      _ = B := one_mul B
  exact mul_le_mul_of_nonneg_right hprod_le hw_nn

lemma betaAux_pos {U e : ℝ} (hU : 0 < U) (he : 0 < e) (k : ℕ) (p : ℝ)
    {z : ℝ} (hz : -1 / 2 < z) :
    0 < betaAux U e k p z := by
  unfold betaAux
  have hsub : Set.Ioo (1 / 4 : ℝ) (3 / 4) ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hint := integrableOn_betaAux hU he k p hz
  have hnn : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ (t ^ k * (1 + z * t) ^ (-p)) * (t ^ (U - 1) * (1 - t) ^ (e - 1)) := by
    intro t ht
    have h1zt : 0 < 1 + z * t := by nlinarith [ht.1, ht.2]
    exact mul_nonneg (mul_nonneg (pow_nonneg ht.1.le k) (Real.rpow_nonneg h1zt.le _))
      (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _))
  -- Lower bound on `[1/4, 3/4]` where integrand has a uniform positive floor.
  let m1 : ℝ := (1 / 4 : ℝ) ^ k
  let m2 : ℝ := min ((1 / 2 : ℝ) ^ (-p)) ((2 + |z|) ^ (-p))
  let m3 : ℝ := min ((1 / 4 : ℝ) ^ (U - 1)) ((3 / 4 : ℝ) ^ (U - 1))
  let m4 : ℝ := min ((1 / 4 : ℝ) ^ (e - 1)) ((3 / 4 : ℝ) ^ (e - 1))
  have hm1 : 0 < m1 := pow_pos (by norm_num) k
  have hm2 : 0 < m2 := lt_min (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (by positivity) _)
  have hm3 : 0 < m3 := lt_min (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (by norm_num) _)
  have hm4 : 0 < m4 := lt_min (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (by norm_num) _)
  have hmono_rpow : ∀ {a b x r : ℝ}, 0 < a → a ≤ x → x ≤ b → min (a ^ r) (b ^ r) ≤ x ^ r := by
    intro a b x r ha hax hxb
    rcases le_or_gt 0 r with hr | hr
    · exact le_trans (min_le_left _ _) (Real.rpow_le_rpow ha.le hax hr)
    · exact le_trans (min_le_right _ _) (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha hax) hxb hr.le)
  have hfloor : ∀ t ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4),
      m1 * m2 * (m3 * m4) ≤ (t ^ k * (1 + z * t) ^ (-p)) * (t ^ (U - 1) * (1 - t) ^ (e - 1)) := by
    intro t ht
    have ht0 := hsub ht
    have h1 : m1 ≤ t ^ k := pow_le_pow_left₀ (by norm_num) ht.1.le k
    have hzt : z * t ≤ |z| := by
      calc z * t ≤ |z * t| := le_abs_self _
        _ = |z| * |t| := abs_mul z t
        _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left (by rw [abs_of_pos ht0.1]; exact ht0.2.le) (abs_nonneg z)
        _ = |z| := mul_one _
    have h2 : m2 ≤ (1 + z * t) ^ (-p) :=
      hmono_rpow (by norm_num) (by nlinarith [ht0.1, ht0.2]) (by linarith)
    have h3 : m3 ≤ t ^ (U - 1) := hmono_rpow (by norm_num) ht.1.le ht.2.le
    have h4 : m4 ≤ (1 - t) ^ (e - 1) :=
      hmono_rpow (by norm_num) (by linarith [ht.2]) (by linarith [ht.1])
    exact mul_le_mul (mul_le_mul h1 h2 hm2.le (pow_nonneg ht0.1.le k))
      (mul_le_mul h3 h4 hm4.le (Real.rpow_nonneg ht0.1.le _))
      (mul_nonneg hm3.le hm4.le) (mul_nonneg (pow_nonneg ht0.1.le k)
        (Real.rpow_nonneg (by nlinarith [ht0.1, ht0.2]) _))
  have hle1 : (∫ t in Set.Ioo (1 / 4 : ℝ) (3 / 4), m1 * m2 * (m3 * m4)) ≤
      ∫ t in Set.Ioo (1 / 4 : ℝ) (3 / 4),
        (t ^ k * (1 + z * t) ^ (-p)) * (t ^ (U - 1) * (1 - t) ^ (e - 1)) := by
    refine MeasureTheory.setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
      measurableSet_Ioo hfloor
  have hle2 : (∫ t in Set.Ioo (1 / 4 : ℝ) (3 / 4),
        (t ^ k * (1 + z * t) ^ (-p)) * (t ^ (U - 1) * (1 - t) ^ (e - 1))) ≤
      ∫ t in Set.Ioo (0 : ℝ) 1,
        (t ^ k * (1 + z * t) ^ (-p)) * (t ^ (U - 1) * (1 - t) ^ (e - 1)) := by
    refine MeasureTheory.setIntegral_mono_set hint
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hnn))
      (Eventually.of_forall hsub)
  have hconst_pos : 0 < ∫ t in Set.Ioo (1 / 4 : ℝ) (3 / 4), m1 * m2 * (m3 * m4) := by
    simp only [MeasureTheory.setIntegral_const, Real.volume_real_Ioo, smul_eq_mul]
    exact mul_pos (by norm_num) (mul_pos (mul_pos hm1 hm2) (mul_pos hm3 hm4))
  exact lt_of_lt_of_le hconst_pos (le_trans hle1 hle2)

/-- Differentiation under the integral sign for `betaAux`:
`(d/dz) betaAux U e k p z = -p * betaAux U e (k + 1) (p + 1) z` for all `z > -1/2`. -/
lemma hasDerivAt_betaAux {U e : ℝ} (hU : 0 < U) (he : 0 < e) (k : ℕ) (p : ℝ)
    {z₀ : ℝ} (hz₀ : -1 / 2 < z₀) :
    HasDerivAt (betaAux U e k p) (-p * betaAux U e (k + 1) (p + 1) z₀) z₀ := by
  let a₀ : ℝ := (z₀ - 1 / 2) / 2
  let b₀ : ℝ := z₀ + 1
  have ha₀_gt : -1 / 2 < a₀ := by dsimp [a₀]; linarith
  have ha₀_lt : a₀ < z₀ := by dsimp [a₀]; linarith
  have hb₀_gt : z₀ < b₀ := by dsimp [b₀]; linarith
  let s : Set ℝ := Set.Icc a₀ b₀
  have hs_nhds : s ∈ 𝓝 z₀ := Icc_mem_nhds ha₀_lt hb₀_gt
  let M_ub : ℝ := 2 + max |a₀| |b₀|
  let B : ℝ := |p| * max ((1 / 2 : ℝ) ^ (-(p + 1))) (M_ub ^ (-(p + 1)))
  let bound : ℝ → ℝ := fun t ↦ B * (t ^ (U - 1) * (1 - t) ^ (e - 1))
  let F : ℝ → ℝ → ℝ := fun z t ↦
    (t ^ k * (1 + z * t) ^ (-p)) * (t ^ (U - 1) * (1 - t) ^ (e - 1))
  let F' : ℝ → ℝ → ℝ := fun z t ↦
    (-p * (t ^ (k + 1) * (1 + z * t) ^ (-(p + 1)))) * (t ^ (U - 1) * (1 - t) ^ (e - 1))
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    filter_upwards [Ioi_mem_nhds hz₀] with z hz
    exact (integrableOn_betaAux hU he k p hz).aestronglyMeasurable
  have hF_int : Integrable (F z₀) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    integrableOn_betaAux hU he k p hz₀
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have h1 := (integrableOn_betaAux hU he (k + 1) (p + 1) hz₀).const_mul (-p)
    refine h1.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
    dsimp [F']; ring
  have hbound_int : Integrable bound (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (integrableOn_beta_Ioo hU he).const_mul B
  have h_abs_le : ∀ z ∈ s, |z| ≤ max |a₀| |b₀| := by
    intro z hz
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : -|a₀| ≤ a₀ := neg_abs_le a₀
      linarith [hz.1, le_max_left |a₀| |b₀|]
    · have : b₀ ≤ |b₀| := le_abs_self b₀
      linarith [hz.2, le_max_right |a₀| |b₀|]
  have hF'_le : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ∀ z ∈ s, ‖F' z t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht z hz
    have hza : -1 / 2 < z := lt_of_lt_of_le ha₀_gt hz.1
    have h1zt_lb : (1 / 2 : ℝ) ≤ 1 + z * t := by nlinarith [ht.1, ht.2]
    have hzt_ub : z * t ≤ max |a₀| |b₀| := by
      calc z * t ≤ |z * t| := le_abs_self _
        _ = |z| * |t| := abs_mul z t
        _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left (by rw [abs_of_pos ht.1]; exact ht.2.le) (abs_nonneg z)
        _ = |z| := mul_one _
        _ ≤ max |a₀| |b₀| := h_abs_le z hz
    have h1zt_ub : 1 + z * t ≤ M_ub := by dsimp [M_ub]; linarith
    have hw_nn : 0 ≤ t ^ (U - 1) * (1 - t) ^ (e - 1) :=
      mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)
    have hrpow_nn : 0 ≤ (1 + z * t) ^ (-(p + 1)) := Real.rpow_nonneg (by linarith) _
    have htk_nn : 0 ≤ t ^ (k + 1) := pow_nonneg ht.1.le (k + 1)
    have htk_le : t ^ (k + 1) ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
    rw [Real.norm_eq_abs]
    dsimp [F', bound]
    rw [abs_mul, abs_mul, abs_neg, abs_mul,
      abs_of_nonneg htk_nn, abs_of_nonneg hrpow_nn, abs_of_nonneg hw_nn]
    have hrpow_le : (1 + z * t) ^ (-(p + 1)) ≤ max ((1 / 2 : ℝ) ^ (-(p + 1))) (M_ub ^ (-(p + 1))) := by
      rcases le_or_gt 0 (-(p + 1)) with hq | hq
      · exact le_trans (Real.rpow_le_rpow (by linarith) h1zt_ub hq) (le_max_right _ _)
      · exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) h1zt_lb hq.le) (le_max_left _ _)
    have hmid : t ^ (k + 1) * (1 + z * t) ^ (-(p + 1)) ≤
        max ((1 / 2 : ℝ) ^ (-(p + 1))) (M_ub ^ (-(p + 1))) := by
      calc t ^ (k + 1) * (1 + z * t) ^ (-(p + 1))
          ≤ 1 * max ((1 / 2 : ℝ) ^ (-(p + 1))) (M_ub ^ (-(p + 1))) :=
            mul_le_mul htk_le hrpow_le hrpow_nn zero_le_one
        _ = _ := one_mul _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid (abs_nonneg p)) hw_nn
  have hF_deriv : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∀ z ∈ s, HasDerivAt (fun z ↦ F z t) (F' z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht z hz
    have hza : -1 / 2 < z := lt_of_lt_of_le ha₀_gt hz.1
    have h1zt : 0 < 1 + z * t := by nlinarith [ht.1, ht.2]
    have hlin : HasDerivAt (fun z : ℝ ↦ 1 + z * t) t z := by
      simpa using ((hasDerivAt_id z).mul_const t).const_add 1
    have hrpow : HasDerivAt (fun z : ℝ ↦ (1 + z * t) ^ (-p))
        (-p * (1 + z * t) ^ (-p - 1) * t) z := by
      convert hlin.rpow_const (p := -p) (Or.inl (ne_of_gt h1zt)) using 1
      ring
    have hmul1 : HasDerivAt (fun z : ℝ ↦ t ^ k * (1 + z * t) ^ (-p))
        (t ^ k * (-p * (1 + z * t) ^ (-p - 1) * t)) z := hrpow.const_mul (t ^ k)
    have hmul2 := hmul1.mul_const (t ^ (U - 1) * (1 - t) ^ (e - 1))
    convert hmul2 using 1
    dsimp [F']
    have hexp : -p - 1 = -(p + 1) := by ring
    rw [hexp, pow_succ]
    ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs_nhds hF_meas hF_int hF'_meas hF'_le hbound_int hF_deriv).2
  have hint_eq : (∫ t in Set.Ioo (0 : ℝ) 1, F' z₀ t) = -p * betaAux U e (k + 1) (p + 1) z₀ := by
    have hcongr : (∫ t in Set.Ioo (0 : ℝ) 1, F' z₀ t) =
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (-p) * ((t ^ (k + 1) * (1 + z₀ * t) ^ (-(p + 1))) * (t ^ (U - 1) * (1 - t) ^ (e - 1))) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      dsimp [F']; ring
    rw [hcongr, MeasureTheory.integral_const_mul]
    rfl
  rw [← hint_eq]
  exact hmain

/-- Explicit first derivative of `hypergeomKernel U e b` on `(-1/2, ∞)`. -/
noncomputable def hypergeomKernelDeriv1 (U e b z : ℝ) : ℝ :=
  if e = 0 then
    -(U + b) * (1 + z) ^ (-(U + b + 1))
  else
    -(U + e + b) * (ProbabilityTheory.beta U e)⁻¹ * betaAux U e 1 (U + e + b + 1) z

/-- Explicit second derivative of `hypergeomKernel U e b` on `(-1/2, ∞)`. -/
noncomputable def hypergeomKernelDeriv2 (U e b z : ℝ) : ℝ :=
  if e = 0 then
    (U + b) * (U + b + 1) * (1 + z) ^ (-(U + b + 2))
  else
    (U + e + b) * (U + e + b + 1) * (ProbabilityTheory.beta U e)⁻¹ *
      betaAux U e 2 (U + e + b + 2) z

lemma hypergeomKernel_eq_betaAux {U e b z : ℝ} (he : e ≠ 0) :
    hypergeomKernel U e b z = (ProbabilityTheory.beta U e)⁻¹ * betaAux U e 0 (U + e + b) z := by
  unfold hypergeomKernel betaAux
  rw [ite_eq_right he, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [betaPDFReal_eq_on_Ioo ht, pow_zero, one_mul]
  ring

lemma hypergeomKernel_pos {U e b z : ℝ} (hU : 0 < U) (he : 0 ≤ e) (_hb : 0 < b)
    (hz : -1 / 2 < z) :
    0 < hypergeomKernel U e b z := by
  rcases eq_or_lt_of_le he with rfl | he_pos
  · simp only [hypergeomKernel, ↓reduceIte]
    exact Real.rpow_pos_of_pos (by linarith) _
  · rw [hypergeomKernel_eq_betaAux (ne_of_gt he_pos)]
    exact mul_pos (inv_pos.mpr (ProbabilityTheory.beta_pos hU he_pos))
      (betaAux_pos hU he_pos 0 (U + e + b) hz)

lemma hypergeomKernel_zero {U e b : ℝ} (hU : 0 < U) (he : 0 ≤ e) :
    hypergeomKernel U e b 0 = 1 := by
  rcases eq_or_lt_of_le he with rfl | he_pos
  · simp [hypergeomKernel]
  · unfold hypergeomKernel
    rw [ite_eq_right (ne_of_gt he_pos)]
    have hcongr : (∫ t in Set.Ioo (0 : ℝ) 1,
          (1 + 0 * t) ^ (-(U + e + b)) * ProbabilityTheory.betaPDFReal U e t) =
        ∫ t in Set.Ioo (0 : ℝ) 1, ProbabilityTheory.betaPDFReal U e t := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      simp
    rw [hcongr, integral_betaPDFReal_Ioo_eq_one hU he_pos]

lemma hasDerivAt_hypergeomKernel {U e b z : ℝ} (hU : 0 < U) (he : 0 ≤ e)
    (hz : -1 / 2 < z) :
    HasDerivAt (hypergeomKernel U e b) (hypergeomKernelDeriv1 U e b z) z := by
  rcases eq_or_lt_of_le he with rfl | he_pos
  · have h1 : HasDerivAt (fun w : ℝ ↦ 1 + w) 1 z := by
      simpa using (hasDerivAt_id z).const_add 1
    have h2 := h1.rpow_const (p := -(U + b)) (Or.inl (by linarith))
    have hfun : hypergeomKernel U 0 b = fun w : ℝ ↦ (1 + w) ^ (-(U + b)) := by
      ext w; simp [hypergeomKernel]
    rw [hfun]
    convert h2 using 1
    simp only [hypergeomKernelDeriv1, ↓reduceIte]
    have hexp : -(U + b) - 1 = -(U + b + 1) := by ring
    rw [hexp]; ring
  · have hfun : hypergeomKernel U e b =
        fun w : ℝ ↦ (ProbabilityTheory.beta U e)⁻¹ * betaAux U e 0 (U + e + b) w := by
      ext w; exact hypergeomKernel_eq_betaAux (ne_of_gt he_pos)
    rw [hfun]
    have hd := (hasDerivAt_betaAux hU he_pos 0 (U + e + b) hz).const_mul
      (ProbabilityTheory.beta U e)⁻¹
    convert hd using 1
    unfold hypergeomKernelDeriv1
    rw [ite_eq_right (ne_of_gt he_pos)]
    have hk : (0 : ℕ) + 1 = 1 := rfl
    rw [hk]
    ring

lemma hasDerivAt_hypergeomKernelDeriv1 {U e b z : ℝ} (hU : 0 < U) (he : 0 ≤ e)
    (hz : -1 / 2 < z) :
    HasDerivAt (hypergeomKernelDeriv1 U e b) (hypergeomKernelDeriv2 U e b z) z := by
  rcases eq_or_lt_of_le he with rfl | he_pos
  · have h1 : HasDerivAt (fun w : ℝ ↦ 1 + w) 1 z := by
      simpa using (hasDerivAt_id z).const_add 1
    have h2 := (h1.rpow_const (p := -(U + b + 1)) (Or.inl (by linarith))).const_mul (-(U + b))
    have hfun : hypergeomKernelDeriv1 U 0 b =
        fun w : ℝ ↦ -(U + b) * (1 + w) ^ (-(U + b + 1)) := by
      ext w; simp [hypergeomKernelDeriv1]
    rw [hfun]
    convert h2 using 1
    simp only [hypergeomKernelDeriv2, ↓reduceIte]
    have hexp : -(U + b + 1) - 1 = -(U + b + 2) := by ring
    rw [hexp]; ring
  · have hfun : hypergeomKernelDeriv1 U e b = fun w : ℝ ↦
        (-(U + e + b) * (ProbabilityTheory.beta U e)⁻¹) * betaAux U e 1 (U + e + b + 1) w := by
      ext w; simp [hypergeomKernelDeriv1, ne_of_gt he_pos, mul_assoc]
    rw [hfun]
    have hd := (hasDerivAt_betaAux hU he_pos 1 (U + e + b + 1) hz).const_mul
      (-(U + e + b) * (ProbabilityTheory.beta U e)⁻¹)
    convert hd using 1
    unfold hypergeomKernelDeriv2
    rw [ite_eq_right (ne_of_gt he_pos)]
    have harg : U + e + b + 1 + 1 = U + e + b + 2 := by ring
    have hk : (1 : ℕ) + 1 = 2 := rfl
    rw [hk, harg]
    ring

lemma continuousOn_hypergeomKernelDeriv2 {U e b : ℝ} (hU : 0 < U) (he : 0 ≤ e) :
    ContinuousOn (hypergeomKernelDeriv2 U e b) (Set.Ioi (-1 / 2)) := by
  intro z hz
  rcases eq_or_lt_of_le he with rfl | he_pos
  · have hfun : hypergeomKernelDeriv2 U 0 b =
        fun w : ℝ ↦ (U + b) * (U + b + 1) * (1 + w) ^ (-(U + b + 2)) := by
      ext w; simp [hypergeomKernelDeriv2]
    rw [hfun]
    have h1z : (1 : ℝ) + z ≠ 0 := by linarith [mem_Ioi.mp hz]
    refine (continuousAt_const.mul (ContinuousAt.rpow
      (continuous_const.add continuous_id).continuousAt
      continuousAt_const (Or.inl h1z))).continuousWithinAt
  · have hfun : hypergeomKernelDeriv2 U e b = fun w : ℝ ↦
        ((U + e + b) * (U + e + b + 1) * (ProbabilityTheory.beta U e)⁻¹) *
          betaAux U e 2 (U + e + b + 2) w := by
      ext w; simp [hypergeomKernelDeriv2, ne_of_gt he_pos, mul_assoc]
    rw [hfun]
    exact ((hasDerivAt_betaAux hU he_pos 2 (U + e + b + 2) hz).const_mul _).continuousAt.continuousWithinAt

lemma hypergeomKernelDeriv1_neg {U e b z : ℝ} (hU : 0 < U) (he : 0 ≤ e) (hb : 0 < b)
    (hz : -1 / 2 < z) :
    hypergeomKernelDeriv1 U e b z < 0 := by
  rcases eq_or_lt_of_le he with rfl | he_pos
  · simp only [hypergeomKernelDeriv1, ↓reduceIte]
    have hpos : 0 < (1 + z) ^ (-(U + b + 1)) := Real.rpow_pos_of_pos (by linarith) _
    nlinarith
  · unfold hypergeomKernelDeriv1
    rw [ite_eq_right (ne_of_gt he_pos)]
    have h1 : 0 < U + e + b := by linarith
    have h2 : 0 < (ProbabilityTheory.beta U e)⁻¹ := inv_pos.mpr (ProbabilityTheory.beta_pos hU he_pos)
    have h3 : 0 < betaAux U e 1 (U + e + b + 1) z := betaAux_pos hU he_pos 1 _ hz
    have hprod : 0 < (U + e + b) * (ProbabilityTheory.beta U e)⁻¹ * betaAux U e 1 (U + e + b + 1) z :=
      mul_pos (mul_pos h1 h2) h3
    linarith

/-- Gauss's hypergeometric differential equation for `h(z) = hypergeomKernel U e b z` on `(-1/2, ∞)`,
proved directly via divergence integration by parts on `(0, 1)` without radius-1 power series. -/
theorem hypergeomKernel_ode {U e b z : ℝ} (hU : 0 < U) (he : 0 ≤ e) (_hb : 0 < b)
    (hz : -1 / 2 < z) :
    let C := U + e
    let M := U + e + b
    z * (1 + z) * hypergeomKernelDeriv2 U e b z +
      (C + (M + U + 1) * z) * hypergeomKernelDeriv1 U e b z +
      M * U * hypergeomKernel U e b z = 0 := by
  dsimp only
  set C := U + e
  set M := U + e + b
  rcases eq_or_lt_of_le he with rfl | he_pos
  · have hC : C = U := by simp [C]
    have hM : M = U + b := by simp [M]
    simp only [hypergeomKernel, hypergeomKernelDeriv1, hypergeomKernelDeriv2, ↓reduceIte]
    rw [hC, hM]
    have h1z : 0 < 1 + z := by linarith
    have hr1 : (1 + z) ^ (-(U + b + 1)) = (1 + z) ^ (-(U + b + 2)) * (1 + z) := by
      rw [← Real.rpow_add_one (ne_of_gt h1z)]; congr 1; ring
    have hr0 : (1 + z) ^ (-(U + b)) = (1 + z) ^ (-(U + b + 2)) * ((1 + z) * (1 + z)) := by
      rw [← mul_assoc, ← Real.rpow_add_one (ne_of_gt h1z), ← Real.rpow_add_one (ne_of_gt h1z)]
      congr 1; ring
    rw [hr0, hr1]
    ring
  · have hne : e ≠ 0 := ne_of_gt he_pos
    rw [hypergeomKernel_eq_betaAux hne]
    unfold hypergeomKernelDeriv1 hypergeomKernelDeriv2
    rw [ite_eq_right hne, ite_eq_right hne]
    change z * (1 + z) * (M * (M + 1) * (ProbabilityTheory.beta U e)⁻¹ * betaAux U e 2 (M + 2) z) +
      (C + (M + U + 1) * z) * (-M * (ProbabilityTheory.beta U e)⁻¹ * betaAux U e 1 (M + 1) z) +
      M * U * ((ProbabilityTheory.beta U e)⁻¹ * betaAux U e 0 M z) = 0
    let f2 : ℝ → ℝ := fun t ↦
      (z * (1 + z) * (M + 1)) * ((t ^ 2 * (1 + z * t) ^ (-(M + 2))) * (t ^ (U - 1) * (1 - t) ^ (e - 1)))
    let f1 : ℝ → ℝ := fun t ↦
      (C + (M + U + 1) * z) * ((t ^ 1 * (1 + z * t) ^ (-(M + 1))) * (t ^ (U - 1) * (1 - t) ^ (e - 1)))
    let f0 : ℝ → ℝ := fun t ↦
      U * ((t ^ 0 * (1 + z * t) ^ (-M)) * (t ^ (U - 1) * (1 - t) ^ (e - 1)))
    let Φ : ℝ → ℝ := fun t ↦
      (z * (1 + z) * (M + 1) * (t ^ 2 * (1 + z * t) ^ (-(M + 2))) -
        (C + (M + U + 1) * z) * (t ^ 1 * (1 + z * t) ^ (-(M + 1))) +
        U * (t ^ 0 * (1 + z * t) ^ (-M))) * (t ^ (U - 1) * (1 - t) ^ (e - 1))
    have hf2 : IntegrableOn f2 (Set.Ioo (0 : ℝ) 1) :=
      (integrableOn_betaAux hU he_pos 2 (M + 2) hz).const_mul _
    have hf1 : IntegrableOn f1 (Set.Ioo (0 : ℝ) 1) :=
      (integrableOn_betaAux hU he_pos 1 (M + 1) hz).const_mul _
    have hf0 : IntegrableOn f0 (Set.Ioo (0 : ℝ) 1) :=
      (integrableOn_betaAux hU he_pos 0 M hz).const_mul _
    have hΦ_eq : ∀ t, Φ t = f2 t - f1 t + f0 t := fun t ↦ by dsimp [Φ, f2, f1, f0]; ring
    have hΦ_int : IntegrableOn Φ (Set.Ioo (0 : ℝ) 1) :=
      ((hf2.sub hf1).add hf0).congr_fun (fun t _ ↦ (hΦ_eq t).symm) measurableSet_Ioo
    have hcomb : z * (1 + z) * (M * (M + 1) * (ProbabilityTheory.beta U e)⁻¹ * betaAux U e 2 (M + 2) z) +
        (C + (M + U + 1) * z) * (-M * (ProbabilityTheory.beta U e)⁻¹ * betaAux U e 1 (M + 1) z) +
        M * U * ((ProbabilityTheory.beta U e)⁻¹ * betaAux U e 0 M z) =
        M * (ProbabilityTheory.beta U e)⁻¹ * (∫ t in Set.Ioo (0 : ℝ) 1, Φ t) := by
      have hsplit : (∫ t in Set.Ioo (0 : ℝ) 1, Φ t) =
          z * (1 + z) * (M + 1) * betaAux U e 2 (M + 2) z -
            (C + (M + U + 1) * z) * betaAux U e 1 (M + 1) z +
            U * betaAux U e 0 M z := by
        have hf21 : IntegrableOn (fun t ↦ f2 t - f1 t) (Set.Ioo (0 : ℝ) 1) := hf2.sub hf1
        have hcongr : (∫ t in Set.Ioo (0 : ℝ) 1, Φ t) =
            ∫ t in Set.Ioo (0 : ℝ) 1, ((f2 t - f1 t) + f0 t) :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ hΦ_eq t
        rw [hcongr, MeasureTheory.integral_add hf21 hf0,
          MeasureTheory.integral_sub hf2 hf1]
        dsimp [f2, f1, f0]
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul]
        rfl
      rw [hsplit]; ring
    rw [hcomb]
    let Ψ : ℝ → ℝ := fun t ↦ t ^ U * (1 - t) ^ e * (1 + z * t) ^ (-(M + 1))
    have hΨ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Ψ (Φ t) t := by
      intro t ht
      have ht_pos : 0 < t := ht.1
      have h1mt_pos : 0 < 1 - t := by linarith [ht.2]
      have h1zt_pos : 0 < 1 + z * t := by nlinarith [ht.1, ht.2]
      have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ U) (U * t ^ (U - 1)) t := by
        simpa using (hasDerivAt_id t).rpow_const (Or.inl (ne_of_gt ht_pos))
      have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ e) (-e * (1 - t) ^ (e - 1)) t := by
        have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub 1
        convert hsub.rpow_const (p := e) (Or.inl (ne_of_gt h1mt_pos)) using 1
        ring
      have hd3 : HasDerivAt (fun s : ℝ ↦ (1 + z * s) ^ (-(M + 1)))
          (-(M + 1) * z * (1 + z * t) ^ (-(M + 2))) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ 1 + z * s) z t := by
          simpa using ((hasDerivAt_id t).const_mul z).const_add 1
        convert hlin.rpow_const (p := -(M + 1)) (Or.inl (ne_of_gt h1zt_pos)) using 1
        have hexp : -(M + 1) - 1 = -(M + 2) := by ring
        rw [hexp]; ring
      have hd12 := hd1.mul hd2
      have hd123 := hd12.mul hd3
      convert hd123 using 1
      dsimp [Φ]
      have htU : t ^ U = t ^ (U - 1) * t := by
        rw [← Real.rpow_add_one (ne_of_gt ht_pos)]; congr 1; ring
      have h1mte : (1 - t) ^ e = (1 - t) ^ (e - 1) * (1 - t) := by
        rw [← Real.rpow_add_one (ne_of_gt h1mt_pos)]; congr 1; ring
      have h1zt1 : (1 + z * t) ^ (-(M + 1)) = (1 + z * t) ^ (-(M + 2)) * (1 + z * t) := by
        rw [← Real.rpow_add_one (ne_of_gt h1zt_pos)]; congr 1; ring
      have h1zt0 : (1 + z * t) ^ (-M) = (1 + z * t) ^ (-(M + 2)) * ((1 + z * t) * (1 + z * t)) := by
        rw [← mul_assoc, ← Real.rpow_add_one (ne_of_gt h1zt_pos),
          ← Real.rpow_add_one (ne_of_gt h1zt_pos)]
        congr 1; ring
      rw [htU, h1mte, h1zt1, h1zt0]
      simp only [C]
      ring
    have hΨ_lim0 : Tendsto Ψ (𝓝[>] 0) (𝓝 0) := by
      have hc1 : ContinuousAt (fun s : ℝ ↦ s ^ U) 0 :=
        (Continuous.rpow_const continuous_id (fun _ ↦ Or.inr hU.le)).continuousAt
      have hc2 : ContinuousAt (fun s : ℝ ↦ (1 - s) ^ e) 0 :=
        (Continuous.rpow_const (continuous_const.sub continuous_id) (fun _ ↦ Or.inr he_pos.le)).continuousAt
      have hc3 : ContinuousAt (fun s : ℝ ↦ (1 + z * s) ^ (-(M + 1))) 0 :=
        ContinuousAt.rpow (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
          continuousAt_const (Or.inl (by dsimp; norm_num))
      have hcont : ContinuousAt Ψ 0 := (hc1.mul hc2).mul hc3
      have hval : Ψ 0 = 0 := by
        dsimp [Ψ]
        rw [Real.zero_rpow (ne_of_gt hU), zero_mul, zero_mul]
      have htend : Tendsto Ψ (𝓝[>] 0) (𝓝 (Ψ 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
      rwa [hval] at htend
    have hΨ_lim1 : Tendsto Ψ (𝓝[<] 1) (𝓝 0) := by
      have hc1 : ContinuousAt (fun s : ℝ ↦ s ^ U) 1 :=
        (Continuous.rpow_const continuous_id (fun _ ↦ Or.inr hU.le)).continuousAt
      have hc2 : ContinuousAt (fun s : ℝ ↦ (1 - s) ^ e) 1 :=
        (Continuous.rpow_const (continuous_const.sub continuous_id) (fun _ ↦ Or.inr he_pos.le)).continuousAt
      have hc3 : ContinuousAt (fun s : ℝ ↦ (1 + z * s) ^ (-(M + 1))) 1 :=
        ContinuousAt.rpow (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
          continuousAt_const (Or.inl (by dsimp; linarith))
      have hcont : ContinuousAt Ψ 1 := (hc1.mul hc2).mul hc3
      have hval : Ψ 1 = 0 := by
        dsimp [Ψ]
        rw [sub_self, Real.zero_rpow (ne_of_gt he_pos), mul_zero, zero_mul]
      have htend : Tendsto Ψ (𝓝[<] 1) (𝓝 (Ψ 1)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
      rwa [hval] at htend
    have hint_zero : (∫ t in Set.Ioo (0 : ℝ) 1, Φ t) = 0 := by
      rw [integral_Ioo_of_hasDerivAt_of_tendsto zero_lt_one hΨ_deriv hΦ_int hΨ_lim0 hΨ_lim1, sub_self]
    rw [hint_zero, mul_zero]

/-! ### Euler Transformation and Endpoint Asymptotics -/

/-- Euler transformation on `[0, ∞)` for `e > 0`:
`h(z) = (1 + z)^(-U) * ∫ v in (0, 1), (1 - (z / (1 + z)) v)^b * betaPDFReal U e v`. -/
theorem hypergeomKernel_euler_transform {U e b z : ℝ}
    (hU : 0 < U) (he : 0 < e) (hb : 0 < b) (hz : 0 ≤ z) :
    hypergeomKernel U e b z =
      (1 + z) ^ (-U) * ∫ v in Set.Ioo (0 : ℝ) 1,
        (1 - (z / (1 + z)) * v) ^ b * ProbabilityTheory.betaPDFReal U e v := by
  have h1z_pos : 0 < 1 + z := by linarith
  set q : ℝ := z / (1 + z)
  have hq_nn : 0 ≤ q := div_nonneg hz h1z_pos.le
  have hq_lt : q < 1 := by
    dsimp [q]; rw [div_lt_one h1z_pos]; linarith
  have h1mq : 1 - q = (1 + z)⁻¹ := by
    dsimp [q]; field_simp; ring
  have h1mq_pos : 0 < 1 - q := by linarith
  let ϕ : ℝ → ℝ := fun v ↦ ((1 - q) * v) / (1 - q * v)
  let ϕ' : ℝ → ℝ := fun v ↦ (1 - q) / (1 - q * v) ^ 2
  have hden_pos : ∀ v ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - q * v := by
    intro v hv; nlinarith [hv.1, hv.2]
  have hϕ_cont : ContinuousOn ϕ (Set.Icc (0 : ℝ) 1) := by
    intro v hv
    refine ((continuous_const.mul continuous_id).continuousAt.div
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
      (ne_of_gt (hden_pos v hv))).continuousWithinAt
  have hϕ0 : ϕ 0 = 0 := by simp [ϕ]
  have hϕ1 : ϕ 1 = 1 := by
    dsimp [ϕ]; rw [mul_one, mul_one, div_self (ne_of_gt h1mq_pos)]
  have hϕ_deriv : ∀ v ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ϕ (ϕ' v) v := by
    intro v hv
    have hd : 0 < 1 - q * v := hden_pos v ⟨hv.1.le, hv.2.le⟩
    have hn : HasDerivAt (fun x : ℝ ↦ (1 - q) * x) (1 - q) v := by
      simpa using (hasDerivAt_id' v).const_mul (1 - q)
    have hm : HasDerivAt (fun x : ℝ ↦ 1 - q * x) (-q) v := by
      simpa using ((hasDerivAt_id' v).const_mul q).const_sub 1
    convert hn.div hm (ne_of_gt hd) using 1
    dsimp [ϕ']; ring
  have hϕ'_cont : ContinuousOn ϕ' (Set.Ioo (0 : ℝ) 1) := by
    intro v hv
    have hd : 0 < 1 - q * v := hden_pos v ⟨hv.1.le, hv.2.le⟩
    exact (continuousAt_const.div
      ((continuous_const.sub (continuous_const.mul continuous_id)).pow 2).continuousAt
      (pow_ne_zero 2 (ne_of_gt hd))).continuousWithinAt
  have hϕ'_pos : ∀ v ∈ Set.Ioo (0 : ℝ) 1, 0 < ϕ' v := by
    intro v hv
    exact div_pos h1mq_pos (pow_pos (hden_pos v ⟨hv.1.le, hv.2.le⟩) 2)
  set M : ℝ := U + e + b
  let g : ℝ → ℝ := fun t ↦ (1 + z * t) ^ (-M) * (t ^ (U - 1) * (1 - t) ^ (e - 1))
  have hg_cont : ContinuousOn g (Set.Ioo (0 : ℝ) 1) := by
    intro t ht
    have h1zt : 0 < 1 + z * t := by nlinarith [ht.1, ht.2]
    have h1mt : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    refine ((ContinuousAt.rpow (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
      continuousAt_const (Or.inl (ne_of_gt h1zt))).mul
      ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt ht.1))).mul
        (ContinuousAt.rpow (continuous_const.sub continuous_id).continuousAt continuousAt_const
          (Or.inl h1mt)))).continuousWithinAt
  have hg_int : IntegrableOn g (Set.Ioo (0 : ℝ) 1) := by
    have h := integrableOn_betaAux hU he 0 M (by linarith : -1 / 2 < z)
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
    dsimp [g]; ring
  -- Pointwise algebraic simplification of `g (ϕ v) * ϕ' v` on `(0, 1)`.
  have hcomp_eq : ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      g (ϕ v) * ϕ' v = (1 + z) ^ (-U) * ((1 - q * v) ^ b * (v ^ (U - 1) * (1 - v) ^ (e - 1))) := by
    intro v hv
    have hdv : 0 < 1 - q * v := hden_pos v ⟨hv.1.le, hv.2.le⟩
    have h1mv : 0 < 1 - v := by linarith [hv.2]
    have h1mϕ : 1 - ϕ v = (1 - v) / (1 - q * v) := by
      dsimp [ϕ]; field_simp [ne_of_gt hdv]; ring
    have h1zϕ : 1 + z * ϕ v = (1 - q * v)⁻¹ := by
      have hz_eq : z = q / (1 - q) := by
        rw [h1mq]; dsimp [q]; field_simp [ne_of_gt h1z_pos]
      dsimp [ϕ]
      rw [hz_eq]
      field_simp [ne_of_gt h1mq_pos, ne_of_gt hdv]
      ring
    dsimp [g, ϕ']
    rw [h1zϕ, h1mϕ]
    have hr1 : ((1 - q * v)⁻¹) ^ (-M) = (1 - q * v) ^ M := by
      rw [Real.inv_rpow hdv.le, Real.rpow_neg hdv.le, inv_inv]
    have hr2 : (ϕ v) ^ (U - 1) = (1 - q) ^ (U - 1) * v ^ (U - 1) * (1 - q * v) ^ (-(U - 1)) := by
      dsimp [ϕ]
      rw [div_eq_mul_inv, Real.mul_rpow (mul_nonneg h1mq_pos.le hv.1.le) (inv_nonneg.mpr hdv.le),
        Real.mul_rpow h1mq_pos.le hv.1.le, Real.inv_rpow hdv.le, ← Real.rpow_neg hdv.le]
    have hr3 : ((1 - v) / (1 - q * v)) ^ (e - 1) = (1 - v) ^ (e - 1) * (1 - q * v) ^ (-(e - 1)) := by
      rw [div_eq_mul_inv, Real.mul_rpow h1mv.le (inv_nonneg.mpr hdv.le),
        Real.inv_rpow hdv.le, ← Real.rpow_neg hdv.le]
    have hr4 : (1 - q) / (1 - q * v) ^ 2 = (1 - q) * (1 - q * v) ^ (-2 : ℝ) := by
      rw [div_eq_mul_inv]
      congr 1
      have hsq : (1 - q * v) ^ (2 : ℕ) = (1 - q * v) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      rw [hsq, ← Real.rpow_neg hdv.le]
    rw [hr1, hr2, hr3, hr4]
    have hqU : (1 - q) ^ (U - 1) * (1 - q) = (1 + z) ^ (-U) := by
      rw [← Real.rpow_add_one (ne_of_gt h1mq_pos), sub_add_cancel, h1mq,
        Real.inv_rpow h1z_pos.le, ← Real.rpow_neg h1z_pos.le]
    have hcomb_dv : (1 - q * v) ^ M * (1 - q * v) ^ (-(U - 1)) *
        (1 - q * v) ^ (-(e - 1)) * (1 - q * v) ^ (-2 : ℝ) = (1 - q * v) ^ b := by
      rw [← Real.rpow_add hdv, ← Real.rpow_add hdv, ← Real.rpow_add hdv]
      congr 1
      dsimp [M]; ring
    calc (1 - q * v) ^ M *
          ((1 - q) ^ (U - 1) * v ^ (U - 1) * (1 - q * v) ^ (-(U - 1)) *
            ((1 - v) ^ (e - 1) * (1 - q * v) ^ (-(e - 1)))) *
          ((1 - q) * (1 - q * v) ^ (-2 : ℝ))
        = ((1 - q) ^ (U - 1) * (1 - q)) *
          ((1 - q * v) ^ M * (1 - q * v) ^ (-(U - 1)) *
            (1 - q * v) ^ (-(e - 1)) * (1 - q * v) ^ (-2 : ℝ)) *
          (v ^ (U - 1) * (1 - v) ^ (e - 1)) := by ring
      _ = (1 + z) ^ (-U) * ((1 - q * v) ^ b * (v ^ (U - 1) * (1 - v) ^ (e - 1))) := by
          rw [hqU, hcomb_dv]; ring
  have hRHS_int : IntegrableOn
      (fun v ↦ (1 - q * v) ^ b * (v ^ (U - 1) * (1 - v) ^ (e - 1))) (Set.Ioo (0 : ℝ) 1) := by
    have hcont : ContinuousOn
        (fun v ↦ (1 - q * v) ^ b * (v ^ (U - 1) * (1 - v) ^ (e - 1))) (Set.Ioo (0 : ℝ) 1) := by
      intro v hv
      have hdv : 0 < 1 - q * v := hden_pos v ⟨hv.1.le, hv.2.le⟩
      have h1mv : (1 : ℝ) - v ≠ 0 := by linarith [hv.2]
      refine ((ContinuousAt.rpow (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
        continuousAt_const (Or.inl (ne_of_gt hdv))).mul
        ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt hv.1))).mul
          (ContinuousAt.rpow (continuous_const.sub continuous_id).continuousAt continuousAt_const
            (Or.inl h1mv)))).continuousWithinAt
    refine Integrable.mono' (integrableOn_beta_Ioo hU he)
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hdv : 0 < 1 - q * v := hden_pos v ⟨hv.1.le, hv.2.le⟩
    have hdv_le : 1 - q * v ≤ 1 := by nlinarith [hq_nn, hv.1]
    have hw_nn : 0 ≤ v ^ (U - 1) * (1 - v) ^ (e - 1) :=
      mul_nonneg (Real.rpow_nonneg hv.1.le _) (Real.rpow_nonneg (by linarith [hv.2]) _)
    have h1_le : (1 - q * v) ^ b ≤ 1 := Real.rpow_le_one hdv.le hdv_le hb.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hdv.le b) hw_nn)]
    calc (1 - q * v) ^ b * (v ^ (U - 1) * (1 - v) ^ (e - 1))
        ≤ 1 * (v ^ (U - 1) * (1 - v) ^ (e - 1)) := mul_le_mul_of_nonneg_right h1_le hw_nn
      _ = v ^ (U - 1) * (1 - v) ^ (e - 1) := one_mul _
  have hcomp_int : IntegrableOn (fun v ↦ g (ϕ v) * ϕ' v) (Set.Ioo (0 : ℝ) 1) := by
    have h1 : IntegrableOn
        (fun v ↦ (1 + z) ^ (-U) * ((1 - q * v) ^ b * (v ^ (U - 1) * (1 - v) ^ (e - 1))))
        (Set.Ioo (0 : ℝ) 1) := hRHS_int.const_mul ((1 + z) ^ (-U))
    exact h1.congr_fun (fun v hv ↦ (hcomp_eq v hv).symm) measurableSet_Ioo
  have hsub := integral_Ioo_comp_mul_deriv hϕ_cont hϕ0 hϕ1 hϕ_deriv hϕ'_cont hϕ'_pos
    hg_cont hg_int hcomp_int
  rw [hypergeomKernel_eq_betaAux (ne_of_gt he)]
  have hbetaAux_eq : betaAux U e 0 M z = ∫ u in Set.Ioo (0 : ℝ) 1, g u := by
    unfold betaAux
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    dsimp [g]; ring
  rw [hbetaAux_eq, ← hsub]
  have hcongr2 : (∫ v in Set.Ioo (0 : ℝ) 1, g (ϕ v) * ϕ' v) =
      (1 + z) ^ (-U) * ∫ v in Set.Ioo (0 : ℝ) 1,
        (1 - q * v) ^ b * (v ^ (U - 1) * (1 - v) ^ (e - 1)) := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcomp_eq
  rw [hcongr2]
  have hcongr3 : (∫ v in Set.Ioo (0 : ℝ) 1, (1 - q * v) ^ b * ProbabilityTheory.betaPDFReal U e v) =
      (ProbabilityTheory.beta U e)⁻¹ * ∫ v in Set.Ioo (0 : ℝ) 1,
        (1 - q * v) ^ b * (v ^ (U - 1) * (1 - v) ^ (e - 1)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    rw [betaPDFReal_eq_on_Ioo hv]; ring
  rw [hcongr3]; ring

lemma hypergeomKernel_le_rpow_neg_U {U e b z : ℝ}
    (hU : 0 < U) (he : 0 ≤ e) (hb : 0 < b) (hz : 0 ≤ z) :
    hypergeomKernel U e b z ≤ (1 + z) ^ (-U) := by
  have h1z : 1 ≤ 1 + z := by linarith
  rcases eq_or_lt_of_le he with rfl | he_pos
  · simp only [hypergeomKernel, ↓reduceIte]
    exact Real.rpow_le_rpow_of_exponent_le h1z (by linarith)
  · rw [hypergeomKernel_euler_transform hU he_pos hb hz]
    set q : ℝ := z / (1 + z)
    have hq_nn : 0 ≤ q := div_nonneg hz (by linarith)
    have hq_lt : q < 1 := by dsimp [q]; rw [div_lt_one (by linarith)]; linarith
    have hint : IntegrableOn
        (fun v ↦ (1 - q * v) ^ b * ProbabilityTheory.betaPDFReal U e v) (Set.Ioo (0 : ℝ) 1) := by
      have hcont : ContinuousOn
          (fun v ↦ (1 - q * v) ^ b * ProbabilityTheory.betaPDFReal U e v) (Set.Ioo (0 : ℝ) 1) := by
        refine ContinuousOn.congr (f := fun v ↦ (ProbabilityTheory.beta U e)⁻¹ *
            ((1 - q * v) ^ b * (v ^ (U - 1) * (1 - v) ^ (e - 1)))) ?_
          (fun v hv ↦ by rw [betaPDFReal_eq_on_Ioo hv]; ring)
        intro v hv
        have hdv : 0 < 1 - q * v := by nlinarith [hv.1, hv.2]
        have h1mv : (1 : ℝ) - v ≠ 0 := by linarith [hv.2]
        exact (continuousAt_const.mul ((ContinuousAt.rpow
          (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
          continuousAt_const (Or.inl (ne_of_gt hdv))).mul
          ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt hv.1))).mul
            (ContinuousAt.rpow (continuous_const.sub continuous_id).continuousAt continuousAt_const
              (Or.inl h1mv))))).continuousWithinAt
      refine Integrable.mono' (integrableOn_betaPDFReal_Ioo hU he_pos)
        (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have hdv : 0 < 1 - q * v := by nlinarith [hv.1, hv.2]
      have hpdf : 0 < ProbabilityTheory.betaPDFReal U e v :=
        ProbabilityTheory.betaPDFReal_pos hv.1 hv.2 hU he_pos
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hdv.le b) hpdf.le)]
      calc (1 - q * v) ^ b * ProbabilityTheory.betaPDFReal U e v
          ≤ 1 * ProbabilityTheory.betaPDFReal U e v :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_one hdv.le (by nlinarith [hv.1]) hb.le) hpdf.le
        _ = ProbabilityTheory.betaPDFReal U e v := one_mul _
    have hle_one : (∫ v in Set.Ioo (0 : ℝ) 1,
        (1 - q * v) ^ b * ProbabilityTheory.betaPDFReal U e v) ≤ 1 := by
      calc (∫ v in Set.Ioo (0 : ℝ) 1, (1 - q * v) ^ b * ProbabilityTheory.betaPDFReal U e v)
          ≤ ∫ v in Set.Ioo (0 : ℝ) 1, ProbabilityTheory.betaPDFReal U e v := by
            refine MeasureTheory.setIntegral_mono_on hint (integrableOn_betaPDFReal_Ioo hU he_pos)
              measurableSet_Ioo fun v hv ↦ ?_
            have hdv : 0 < 1 - q * v := by nlinarith [hv.1, hv.2]
            have hpdf : 0 < ProbabilityTheory.betaPDFReal U e v :=
              ProbabilityTheory.betaPDFReal_pos hv.1 hv.2 hU he_pos
            calc (1 - q * v) ^ b * ProbabilityTheory.betaPDFReal U e v
                ≤ 1 * ProbabilityTheory.betaPDFReal U e v :=
                  mul_le_mul_of_nonneg_right (Real.rpow_le_one hdv.le (by nlinarith [hv.1]) hb.le) hpdf.le
              _ = ProbabilityTheory.betaPDFReal U e v := one_mul _
        _ = 1 := integral_betaPDFReal_Ioo_eq_one hU he_pos
    calc (1 + z) ^ (-U) * ∫ v in Set.Ioo (0 : ℝ) 1,
          (1 - q * v) ^ b * ProbabilityTheory.betaPDFReal U e v
        ≤ (1 + z) ^ (-U) * 1 :=
          mul_le_mul_of_nonneg_left hle_one (Real.rpow_nonneg (by linarith) _)
      _ = (1 + z) ^ (-U) := mul_one _

lemma continuousOn_profileJ_Ici {U e b s : ℝ} (hU : 0 < U) (he : 0 ≤ e) (hs : 0 ≤ s) :
    ContinuousOn (profileJ U e b s) (Set.Ici 0) := by
  have hh : ContinuousOn (hypergeomKernel U e b) (Set.Ici 0) := by
    intro z hz
    exact (hasDerivAt_hypergeomKernel hU he (by linarith [mem_Ici.mp hz])).continuousAt.continuousWithinAt
  have hzs : ContinuousOn (fun z : ℝ ↦ z ^ s) (Set.Ici 0) := by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have h1 : (fun z : ℝ ↦ z ^ (0 : ℝ)) = fun _ ↦ (1 : ℝ) := by ext z; simp
      rw [h1]; exact continuousOn_const
    · exact (Continuous.rpow_const continuous_id (fun _ ↦ Or.inr hs_pos.le)).continuousOn
  exact hzs.mul hh

lemma tendsto_profileJ_atTop_zero {U e b s : ℝ}
    (hU : 0 < U) (he : 0 ≤ e) (hb : 0 < b) (hsU : s < U) :
    Tendsto (profileJ U e b s) atTop (𝓝 0) := by
  have h0 : Tendsto (fun z : ℝ ↦ z ^ (s - U)) atTop (𝓝 0) := by
    have h1 := tendsto_rpow_neg_atTop (by linarith : 0 < U - s)
    refine h1.congr fun z ↦ ?_
    congr 1; ring
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    exact (mul_pos (Real.rpow_pos_of_pos hz s)
      (hypergeomKernel_pos hU he hb (by linarith))).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    unfold profileJ
    have hh_le : hypergeomKernel U e b z ≤ z ^ (-U) :=
      le_trans (hypergeomKernel_le_rpow_neg_U hU he hb hz.le)
        (Real.rpow_le_rpow_of_nonpos hz (by linarith) (by linarith))
    calc z ^ s * hypergeomKernel U e b z
        ≤ z ^ s * z ^ (-U) := mul_le_mul_of_nonneg_left hh_le (Real.rpow_nonneg hz.le s)
      _ = z ^ (s - U) := by rw [← Real.rpow_add hz, sub_eq_add_neg]

/-! ## Section 4: Conjugated ODE and One-Crossing Lemma for `J_s(z) = z^s h(z)` -/

/-- Explicit first derivative of `J_s(z) = z^s h(z)` on `(0, ∞)`. -/
noncomputable def profileJDeriv1 (U e b s z : ℝ) : ℝ :=
  s * z ^ (s - 1) * hypergeomKernel U e b z + z ^ s * hypergeomKernelDeriv1 U e b z

/-- Explicit second derivative of `J_s(z) = z^s h(z)` on `(0, ∞)`. -/
noncomputable def profileJDeriv2 (U e b s z : ℝ) : ℝ :=
  s * (s - 1) * z ^ (s - 2) * hypergeomKernel U e b z +
    2 * s * z ^ (s - 1) * hypergeomKernelDeriv1 U e b z +
    z ^ s * hypergeomKernelDeriv2 U e b z

lemma hasDerivAt_profileJ {U e b s z : ℝ} (hU : 0 < U) (he : 0 ≤ e) (hz : 0 < z) :
    HasDerivAt (profileJ U e b s) (profileJDeriv1 U e b s z) z := by
  have hd1 : HasDerivAt (fun w : ℝ ↦ w ^ s) (s * z ^ (s - 1)) z := by
    simpa using (hasDerivAt_id' z).rpow_const (Or.inl (ne_of_gt hz))
  have hd2 := hasDerivAt_hypergeomKernel (b := b) hU he (by linarith : -1 / 2 < z)
  convert hd1.mul hd2 using 1
  · rfl
  · unfold profileJDeriv1; ring

lemma hasDerivAt_profileJDeriv1 {U e b s z : ℝ} (hU : 0 < U) (he : 0 ≤ e) (hz : 0 < z) :
    HasDerivAt (profileJDeriv1 U e b s) (profileJDeriv2 U e b s z) z := by
  have hz' : -1 / 2 < z := by linarith
  have h1a : HasDerivAt (fun w : ℝ ↦ s * w ^ (s - 1)) (s * ((s - 1) * z ^ (s - 1 - 1))) z := by
    have h : HasDerivAt (fun w : ℝ ↦ w ^ (s - 1)) ((s - 1) * z ^ (s - 1 - 1)) z := by
      simpa using (hasDerivAt_id' z).rpow_const (p := s - 1) (Or.inl (ne_of_gt hz))
    exact h.const_mul s
  have h1b := hasDerivAt_hypergeomKernel (b := b) hU he hz'
  have h2a : HasDerivAt (fun w : ℝ ↦ w ^ s) (s * z ^ (s - 1)) z := by
    simpa using (hasDerivAt_id' z).rpow_const (Or.inl (ne_of_gt hz))
  have h2b := hasDerivAt_hypergeomKernelDeriv1 (b := b) hU he hz'
  have hsum := (h1a.mul h1b).add (h2a.mul h2b)
  convert hsum using 1
  · rfl
  · unfold profileJDeriv2
    have hexp : s - 1 - 1 = s - 2 := by ring
    rw [hexp]; ring

lemma continuousOn_profileJDeriv1 {U e b s : ℝ} (hU : 0 < U) (he : 0 ≤ e) :
    ContinuousOn (profileJDeriv1 U e b s) (Set.Ioi 0) :=
  fun _ hz ↦ (hasDerivAt_profileJDeriv1 hU he hz).continuousAt.continuousWithinAt

/-- Conjugated Gauss differential equation for `J_s(z) = z^s h(z)` on `(0, ∞)`. -/
theorem profileJ_conjugated_ode {U e b s z : ℝ}
    (hU : 0 < U) (he : 0 ≤ e) (hb : 0 < b) (hz : 0 < z) :
    let C := U + e
    let M := U + e + b
    z * (1 + z) * profileJDeriv2 U e b s z +
      (C - 2 * s + (M + U + 1 - 2 * s) * z) * profileJDeriv1 U e b s z +
      ((M - s) * (U - s) + s * (s + 1 - C) / z) * profileJ U e b s z = 0 := by
  dsimp only
  set C := U + e
  set M := U + e + b
  have hode := hypergeomKernel_ode (z := z) hU he hb (by linarith)
  dsimp only at hode
  unfold profileJ profileJDeriv1 profileJDeriv2
  have hzs1 : z ^ (s - 1) = z ^ s * z⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hz, Real.rpow_neg_one]
  have hzs2 : z ^ (s - 2) = z ^ s * (z⁻¹ * z⁻¹) := by
    have h : s - 2 = (s - 1) - 1 := by ring
    rw [h, sub_eq_add_neg (s - 1) 1, Real.rpow_add hz, hzs1, Real.rpow_neg_one, mul_assoc]
  rw [hzs1, hzs2]
  have hne : z ≠ 0 := ne_of_gt hz
  have hcalc :
      z * (1 + z) *
          (s * (s - 1) * (z ^ s * (z⁻¹ * z⁻¹)) * hypergeomKernel U e b z +
            2 * s * (z ^ s * z⁻¹) * hypergeomKernelDeriv1 U e b z +
            z ^ s * hypergeomKernelDeriv2 U e b z) +
        (C - 2 * s + (M + U + 1 - 2 * s) * z) *
          (s * (z ^ s * z⁻¹) * hypergeomKernel U e b z +
            z ^ s * hypergeomKernelDeriv1 U e b z) +
        ((M - s) * (U - s) + s * (s + 1 - C) / z) *
          (z ^ s * hypergeomKernel U e b z) =
      z ^ s * (z * (1 + z) * hypergeomKernelDeriv2 U e b z +
        (C + (M + U + 1) * z) * hypergeomKernelDeriv1 U e b z +
        M * U * hypergeomKernel U e b z) := by
    field_simp [hne]
    ring
  rw [hcalc, hode, mul_zero]

/-- For `s ≤ 0`, `J_s` strictly decreases on `(0, ∞)` (and on `[0, ∞)` when `s = 0`). -/
theorem strictAntiOn_profileJ_of_nonpos {U e b s : ℝ}
    (hU : 0 < U) (he : 0 ≤ e) (hb : 0 < b) (hs : s ≤ 0) :
    StrictAntiOn (profileJ U e b s) (Set.Ioi 0) := by
  have hcont : ContinuousOn (profileJ U e b s) (Set.Ioi 0) :=
    fun _ hz ↦ (hasDerivAt_profileJ hU he hz).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont ?_
  rw [interior_Ioi]
  intro z hz
  rw [mem_Ioi] at hz
  rw [(hasDerivAt_profileJ hU he hz).deriv]
  unfold profileJDeriv1
  have hh_pos : 0 < hypergeomKernel U e b z := hypergeomKernel_pos hU he hb (by linarith)
  have hh'_neg : hypergeomKernelDeriv1 U e b z < 0 := hypergeomKernelDeriv1_neg hU he hb (by linarith)
  have hzs_pos : 0 < z ^ s := Real.rpow_pos_of_pos hz s
  have hzs1_pos : 0 < z ^ (s - 1) := Real.rpow_pos_of_pos hz (s - 1)
  have h1 : s * z ^ (s - 1) * hypergeomKernel U e b z ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hs hzs1_pos.le) hh_pos.le
  have h2 : z ^ s * hypergeomKernelDeriv1 U e b z < 0 :=
    mul_neg_of_pos_of_neg hzs_pos hh'_neg
  linarith

theorem strictAntiOn_profileJ_zero_Ici {U e b : ℝ}
    (hU : 0 < U) (he : 0 ≤ e) (hb : 0 < b) :
    StrictAntiOn (profileJ U e b 0) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) (continuousOn_profileJ_Ici hU he le_rfl) ?_
  rw [interior_Ici]
  intro z hz
  rw [mem_Ioi] at hz
  rw [(hasDerivAt_profileJ hU he hz).deriv]
  unfold profileJDeriv1
  simp only [zero_mul, zero_add, Real.rpow_zero, one_mul]
  exact hypergeomKernelDeriv1_neg hU he hb (by linarith)

/-- Integrating factor `P_s(z) = z^(C - 2s) (1 + z)^(M + U + 1 - C) > 0` for the conjugated ODE. -/
noncomputable def profileJIntegratingFactor (U e b s z : ℝ) : ℝ :=
  z ^ (U + e - 2 * s) * (1 + z) ^ (U + b + 1)

/-- Wronskian-type weighted derivative `W_s(z) = P_s(z) J_s'(z)`. -/
noncomputable def profileJWeightedDeriv (U e b s z : ℝ) : ℝ :=
  profileJIntegratingFactor U e b s z * profileJDeriv1 U e b s z

lemma profileJIntegratingFactor_pos {U e b s z : ℝ} (hz : 0 < z) :
    0 < profileJIntegratingFactor U e b s z :=
  mul_pos (Real.rpow_pos_of_pos hz _) (Real.rpow_pos_of_pos (by linarith) _)

lemma hasDerivAt_profileJWeightedDeriv {U e b s z : ℝ}
    (hU : 0 < U) (he : 0 ≤ e) (hb : 0 < b) (hz : 0 < z) :
    let C := U + e
    let M := U + e + b
    HasDerivAt (profileJWeightedDeriv U e b s)
      (-(profileJIntegratingFactor U e b s z / (z * (1 + z))) *
        ((M - s) * (U - s) + s * (s + 1 - C) / z) * profileJ U e b s z) z := by
  dsimp only
  set C := U + e
  set M := U + e + b
  have h1z : 0 < 1 + z := by linarith
  have hdP1 : HasDerivAt (fun w : ℝ ↦ w ^ (C - 2 * s)) ((C - 2 * s) * z ^ (C - 2 * s - 1)) z := by
    simpa using (hasDerivAt_id' z).rpow_const (Or.inl (ne_of_gt hz))
  have hdP2 : HasDerivAt (fun w : ℝ ↦ (1 + w) ^ (U + b + 1))
      ((U + b + 1) * (1 + z) ^ (U + b + 1 - 1)) z := by
    have hlin : HasDerivAt (fun w : ℝ ↦ 1 + w) 1 z := by
      simpa using (hasDerivAt_id' z).const_add 1
    convert hlin.rpow_const (p := U + b + 1) (Or.inl (ne_of_gt h1z)) using 1; ring
  have hdP : HasDerivAt (profileJIntegratingFactor U e b s)
      (((C - 2 * s) * z ^ (C - 2 * s - 1)) * (1 + z) ^ (U + b + 1) +
        z ^ (C - 2 * s) * ((U + b + 1) * (1 + z) ^ (U + b + 1 - 1))) z := by
    convert hdP1.mul hdP2 using 1
    rfl
  have hdJ' := hasDerivAt_profileJDeriv1 (b := b) (s := s) hU he hz
  have hdW := hdP.mul hdJ'
  convert hdW using 1
  · rfl
  · have hode := profileJ_conjugated_ode (s := s) hU he hb hz
    dsimp only at hode
    have hJ'' : z * (1 + z) * profileJDeriv2 U e b s z =
        -((C - 2 * s + (M + U + 1 - 2 * s) * z) * profileJDeriv1 U e b s z +
          ((M - s) * (U - s) + s * (s + 1 - C) / z) * profileJ U e b s z) := by
      linarith
    unfold profileJIntegratingFactor
    have hz_pow : z ^ (C - 2 * s) = z ^ (C - 2 * s - 1) * z := by
      rw [← Real.rpow_add_one (ne_of_gt hz)]; congr 1; ring
    have h1z_pow : (1 + z) ^ (U + b + 1) = (1 + z) ^ (U + b + 1 - 1) * (1 + z) := by
      rw [← Real.rpow_add_one (ne_of_gt h1z)]; congr 1; ring
    have hne_z : z ≠ 0 := ne_of_gt hz
    have hne_1z : 1 + z ≠ 0 := ne_of_gt h1z
    change -(z ^ (C - 2 * s) * (1 + z) ^ (U + b + 1) / (z * (1 + z))) *
        ((M - s) * (U - s) + s * (s + 1 - C) / z) * profileJ U e b s z =
      (((C - 2 * s) * z ^ (C - 2 * s - 1)) * (1 + z) ^ (U + b + 1) +
        z ^ (C - 2 * s) * ((U + b + 1) * (1 + z) ^ (U + b + 1 - 1))) * profileJDeriv1 U e b s z +
        (z ^ (C - 2 * s) * (1 + z) ^ (U + b + 1)) * profileJDeriv2 U e b s z
    rw [hz_pow, h1z_pow]
    have hfactor :
        (((C - 2 * s) * z ^ (C - 2 * s - 1)) * ((1 + z) ^ (U + b + 1 - 1) * (1 + z)) +
          (z ^ (C - 2 * s - 1) * z) * ((U + b + 1) * (1 + z) ^ (U + b + 1 - 1))) *
          profileJDeriv1 U e b s z +
        ((z ^ (C - 2 * s - 1) * z) * ((1 + z) ^ (U + b + 1 - 1) * (1 + z))) *
          profileJDeriv2 U e b s z =
        z ^ (C - 2 * s - 1) * (1 + z) ^ (U + b + 1 - 1) *
          ((C - 2 * s + (M + U + 1 - 2 * s) * z) * profileJDeriv1 U e b s z +
            (z * (1 + z) * profileJDeriv2 U e b s z)) := by
      dsimp [C, M]; ring
    rw [hfactor, hJ'']
    field_simp [hne_z, hne_1z]
    ring

/-- Near `z = 0⁺`, for any `s > 0`, `J_s'(z) > 0` on `(0, δ)` for some `δ > 0`. -/
lemma eventually_pos_profileJDeriv1_near_zero {U e b s : ℝ}
    (hU : 0 < U) (he : 0 ≤ e) (hs : 0 < s) :
    ∃ δ > 0, ∀ z ∈ Set.Ioo (0 : ℝ) δ, 0 < profileJDeriv1 U e b s z := by
  let φ : ℝ → ℝ := fun z ↦ s * hypergeomKernel U e b z + z * hypergeomKernelDeriv1 U e b z
  have hφ_cont : ContinuousAt φ 0 := by
    have hc0 : ContinuousAt (hypergeomKernel U e b) 0 :=
      (hasDerivAt_hypergeomKernel (b := b) hU he (by norm_num)).continuousAt
    have hc1 : ContinuousAt (hypergeomKernelDeriv1 U e b) 0 :=
      (hasDerivAt_hypergeomKernelDeriv1 (b := b) hU he (by norm_num)).continuousAt
    exact (continuousAt_const.mul hc0).add (continuousAt_id.mul hc1)
  have hφ0 : φ 0 = s := by
    dsimp [φ]
    rw [hypergeomKernel_zero hU he, mul_one, zero_mul, add_zero]
  have hev : ∀ᶠ z in 𝓝 (0 : ℝ), 0 < φ z := by
    have hpos : 0 < φ 0 := by rw [hφ0]; exact hs
    exact hφ_cont.tendsto.eventually (Ioi_mem_nhds hpos)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
  have hφz : 0 < φ z := hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hz.1]; exact hz.2)
  have hJ' : profileJDeriv1 U e b s z = z ^ (s - 1) * φ z := by
    unfold profileJDeriv1
    dsimp [φ]
    have hzs : z ^ s = z ^ (s - 1) * z := by
      rw [← Real.rpow_add_one (ne_of_gt hz.1)]; congr 1; ring
    rw [hzs]; ring
  rw [hJ']
  exact mul_pos (Real.rpow_pos_of_pos hz.1 _) hφz

/-- **One-Crossing Theorem for `J_s`**: for every `0 < s < U`, `J_s'` has a unique zero `z_* > 0`
on `(0, ∞)`, with `J_s''(z_*) < 0`, `J_s' > 0` on `(0, z_*)`, `J_s' < 0` on `(z_*, ∞)`, strict
increase of `J_s` on `[0, z_*]`, and strict decrease of `J_s` on `[z_*, ∞)`. -/
theorem profileJ_one_crossing {U e b s : ℝ}
    (hU : 0 < U) (he : 0 ≤ e) (hb : 0 < b) (hs0 : 0 < s) (hsU : s < U) :
    ∃ zStar : ℝ, 0 < zStar ∧
      profileJDeriv1 U e b s zStar = 0 ∧
      profileJDeriv2 U e b s zStar < 0 ∧
      (∀ z ∈ Set.Ioo (0 : ℝ) zStar, 0 < profileJDeriv1 U e b s z) ∧
      (∀ z ∈ Set.Ioi zStar, profileJDeriv1 U e b s z < 0) ∧
      StrictMonoOn (profileJ U e b s) (Set.Icc 0 zStar) ∧
      StrictAntiOn (profileJ U e b s) (Set.Ici zStar) := by
  set C := U + e
  set M := U + e + b
  have hA_pos : 0 < (M - s) * (U - s) := by
    have hMs : 0 < M - s := by dsimp [M]; linarith
    have hUs : 0 < U - s := by linarith
    exact mul_pos hMs hUs
  set A := (M - s) * (U - s)
  set D := s * (s + 1 - C)
  -- Step 1: Positivity of `J_s'` (and hence `W_s`) on `(0, δ)` near `0`.
  obtain ⟨δ, hδ_pos, hδ_pos_deriv⟩ := eventually_pos_profileJDeriv1_near_zero (b := b) hU he hs0
  let z₁ : ℝ := δ / 2
  have hz₁_pos : 0 < z₁ := half_pos hδ_pos
  have hz₁_mem : z₁ ∈ Set.Ioo (0 : ℝ) δ := ⟨hz₁_pos, half_lt_self hδ_pos⟩
  have hW_z₁ : 0 < profileJWeightedDeriv U e b s z₁ :=
    mul_pos (profileJIntegratingFactor_pos hz₁_pos) (hδ_pos_deriv z₁ hz₁_mem)
  -- Step 2: Existence of `z₂ > z₁` with `J_s'(z₂) < 0` (since `J_s(z) → 0` as `z → ∞`).
  have hex_neg : ∃ z₂ > z₁, profileJDeriv1 U e b s z₂ < 0 := by
    by_contra hno
    push Not at hno
    have hmono : MonotoneOn (profileJ U e b s) (Set.Ici z₁) := by
      have hcont : ContinuousOn (profileJ U e b s) (Set.Ici z₁) :=
        (continuousOn_profileJ_Ici hU he hs0.le).mono fun z hz ↦ le_trans hz₁_pos.le hz
      have hdiff : DifferentiableOn ℝ (profileJ U e b s) (interior (Set.Ici z₁)) := by
        rw [interior_Ici]
        intro z hz
        exact (hasDerivAt_profileJ hU he (lt_trans hz₁_pos hz)).differentiableAt.differentiableWithinAt
      refine monotoneOn_of_deriv_nonneg (convex_Ici z₁) hcont hdiff ?_
      rw [interior_Ici]
      intro z hz
      rw [(hasDerivAt_profileJ hU he (lt_trans hz₁_pos hz)).deriv]
      exact hno z hz
    have hJz₁_pos : 0 < profileJ U e b s z₁ :=
      mul_pos (Real.rpow_pos_of_pos hz₁_pos s) (hypergeomKernel_pos hU he hb (by linarith))
    have htend := tendsto_profileJ_atTop_zero hU he hb hsU
    have hev_lt : ∀ᶠ z in atTop, profileJ U e b s z < profileJ U e b s z₁ :=
      htend.eventually (Iio_mem_nhds hJz₁_pos)
    obtain ⟨z, hz_lt, hz_ge⟩ := (hev_lt.and (eventually_ge_atTop z₁)).exists
    exact absurd (hmono (le_refl z₁) hz_ge hz_ge) (not_le.mpr hz_lt)
  obtain ⟨z₂, hz₂_gt, hJ'_z₂⟩ := hex_neg
  have hz₂_pos : 0 < z₂ := lt_trans hz₁_pos hz₂_gt
  have hW_z₂ : profileJWeightedDeriv U e b s z₂ < 0 :=
    mul_neg_of_pos_of_neg (profileJIntegratingFactor_pos hz₂_pos) hJ'_z₂
  -- Continuity of `W_s` on `(0, ∞)`.
  have hW_cont : ContinuousOn (profileJWeightedDeriv U e b s) (Set.Ioi 0) :=
    fun z hz ↦ (hasDerivAt_profileJWeightedDeriv hU he hb hz).continuousAt.continuousWithinAt
  -- Intermediate value theorem on `[z₁, z₂]` produces a zero `zStar` of `W_s`.
  have h0_mem : (0 : ℝ) ∈ Set.Icc (profileJWeightedDeriv U e b s z₂)
      (profileJWeightedDeriv U e b s z₁) := ⟨hW_z₂.le, hW_z₁.le⟩
  have hsub_Icc : Set.Icc z₁ z₂ ⊆ Set.Ioi (0 : ℝ) :=
    fun z hz ↦ lt_of_lt_of_le hz₁_pos hz.1
  obtain ⟨zStar, hzStar_Icc, hW_zStar⟩ :=
    intermediate_value_Icc' hz₂_gt.le (hW_cont.mono hsub_Icc) h0_mem
  have hzStar_pos : 0 < zStar := hsub_Icc hzStar_Icc
  -- Helper: sign of `W_s'` matches `-(A * z + D)` on `(0, ∞)`.
  have hW'_sign : ∀ z > 0,
      deriv (profileJWeightedDeriv U e b s) z =
        -(profileJIntegratingFactor U e b s z * profileJ U e b s z / (z ^ 2 * (1 + z))) *
          (A * z + D) := by
    intro z hz
    rw [(hasDerivAt_profileJWeightedDeriv hU he hb hz).deriv]
    have hne : z ≠ 0 := ne_of_gt hz
    have hne1 : 1 + z ≠ 0 := by linarith
    dsimp [A, D, C, M]
    field_simp [hne, hne1]
  have hfactor_pos : ∀ z > 0,
      0 < profileJIntegratingFactor U e b s z * profileJ U e b s z / (z ^ 2 * (1 + z)) := by
    intro z hz
    have hJ_pos : 0 < profileJ U e b s z :=
      mul_pos (Real.rpow_pos_of_pos hz s) (hypergeomKernel_pos hU he hb (by linarith))
    exact div_pos (mul_pos (profileJIntegratingFactor_pos hz) hJ_pos)
      (mul_pos (pow_pos hz 2) (by linarith))
  -- Split on `0 ≤ D` (always strictly decreasing `W_s`) vs `D < 0` (increases on `(0, -D/A]`, decreases on `[-D/A, ∞)`).
  have hW_signs :
      (0 < A * zStar + D) ∧
      (∀ z ∈ Set.Ioo (0 : ℝ) zStar, 0 < profileJWeightedDeriv U e b s z) ∧
      (∀ z ∈ Set.Ioi zStar, profileJWeightedDeriv U e b s z < 0) := by
    rcases le_or_gt 0 D with hD | hD
    · have hanti : StrictAntiOn (profileJWeightedDeriv U e b s) (Set.Ioi 0) := by
        refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hW_cont ?_
        rw [interior_Ioi]
        intro z hz
        rw [mem_Ioi] at hz
        rw [hW'_sign z hz]
        have hAzD : 0 < A * z + D := by nlinarith
        exact mul_neg_of_neg_of_pos (neg_neg_of_pos (hfactor_pos z hz)) hAzD
      refine ⟨by nlinarith, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · rw [← hW_zStar]; exact hanti hz.1 hzStar_pos hz.2
      · rw [← hW_zStar]; exact hanti hzStar_pos (lt_trans hzStar_pos hz) hz
    · let z₀ : ℝ := -D / A
      have hz₀_pos : 0 < z₀ := div_pos (neg_pos.mpr hD) hA_pos
      have hAz₀ : A * z₀ + D = 0 := by
        dsimp [z₀]; rw [mul_div_cancel₀ _ (ne_of_gt hA_pos)]; ring
      have hinc : StrictMonoOn (profileJWeightedDeriv U e b s) (Set.Ioc 0 z₀) := by
        refine strictMonoOn_of_deriv_pos (convex_Ioc 0 z₀)
          (hW_cont.mono fun z hz ↦ hz.1) ?_
        rw [interior_Ioc]
        intro z hz
        rw [hW'_sign z hz.1]
        have hAzD : A * z + D < 0 := by nlinarith [hz.2, hAz₀]
        exact mul_pos_of_neg_of_neg (neg_neg_of_pos (hfactor_pos z hz.1)) hAzD
      have hdec : StrictAntiOn (profileJWeightedDeriv U e b s) (Set.Ici z₀) := by
        refine strictAntiOn_of_deriv_neg (convex_Ici z₀)
          (hW_cont.mono fun z hz ↦ lt_of_lt_of_le hz₀_pos hz) ?_
        rw [interior_Ici]
        intro z hz
        rw [mem_Ioi] at hz
        have hz_pos : 0 < z := lt_trans hz₀_pos hz
        rw [hW'_sign z hz_pos]
        have hAzD : 0 < A * z + D := by nlinarith [hz, hAz₀]
        exact mul_neg_of_neg_of_pos (neg_neg_of_pos (hfactor_pos z hz_pos)) hAzD
      -- `W_s > 0` on all of `(0, z₀]` because `W_s > 0` on `(0, δ)` and `W_s` increases on `(0, z₀]`.
      have hW_pos_le_z₀ : ∀ z ∈ Set.Ioc (0 : ℝ) z₀, 0 < profileJWeightedDeriv U e b s z := by
        intro z hz
        let zs : ℝ := min (δ / 2) z / 2
        have hzs_pos : 0 < zs := half_pos (lt_min (half_pos hδ_pos) hz.1)
        have hzs_lt_δ : zs < δ := by
          have : zs < δ / 2 := lt_of_lt_of_le (half_lt_self (lt_min (half_pos hδ_pos) hz.1)) (min_le_left _ _)
          linarith
        have hzs_lt_z : zs < z :=
          lt_of_lt_of_le (half_lt_self (lt_min (half_pos hδ_pos) hz.1)) (min_le_right _ _)
        have hW_zs : 0 < profileJWeightedDeriv U e b s zs :=
          mul_pos (profileJIntegratingFactor_pos hzs_pos) (hδ_pos_deriv zs ⟨hzs_pos, hzs_lt_δ⟩)
        exact lt_trans hW_zs (hinc ⟨hzs_pos, le_trans hzs_lt_z.le hz.2⟩ hz hzs_lt_z)
      have hz₀_lt_zStar : z₀ < zStar := by
        by_contra hle
        push Not at hle
        exact absurd hW_zStar (ne_of_gt (hW_pos_le_z₀ zStar ⟨hzStar_pos, hle⟩))
      refine ⟨by nlinarith [hz₀_lt_zStar, hAz₀], fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · rcases le_or_gt z z₀ with hle | hgt
        · exact hW_pos_le_z₀ z ⟨hz.1, hle⟩
        · rw [← hW_zStar]
          exact hdec hgt.le hz₀_lt_zStar.le hz.2
      · rw [← hW_zStar]
        exact hdec hz₀_lt_zStar.le (le_trans hz₀_lt_zStar.le (le_of_lt hz)) hz
  obtain ⟨hAzStar_pos, hW_left, hW_right⟩ := hW_signs
  have hJ'_zStar : profileJDeriv1 U e b s zStar = 0 := by
    have hP := ne_of_gt (profileJIntegratingFactor_pos (U := U) (e := e) (b := b) (s := s) hzStar_pos)
    exact (mul_eq_zero.mp hW_zStar).resolve_left hP
  have hJ'_left : ∀ z ∈ Set.Ioo (0 : ℝ) zStar, 0 < profileJDeriv1 U e b s z := by
    intro z hz
    have hW := hW_left z hz
    have hP := profileJIntegratingFactor_pos (U := U) (e := e) (b := b) (s := s) hz.1
    exact pos_of_mul_pos_right hW hP.le
  have hJ'_right : ∀ z ∈ Set.Ioi zStar, profileJDeriv1 U e b s z < 0 := by
    intro z hz
    have hW := hW_right z hz
    have hP := profileJIntegratingFactor_pos (U := U) (e := e) (b := b) (s := s)
      (lt_trans hzStar_pos hz)
    exact neg_of_mul_neg_right hW hP.le
  have hJ''_zStar : profileJDeriv2 U e b s zStar < 0 := by
    have hode := profileJ_conjugated_ode (s := s) hU he hb hzStar_pos
    dsimp only at hode
    rw [hJ'_zStar, mul_zero, add_zero] at hode
    have hB_pos : 0 < (M - s) * (U - s) + s * (s + 1 - C) / zStar := by
      have h1 : (M - s) * (U - s) + s * (s + 1 - C) / zStar = (A * zStar + D) / zStar := by
        dsimp [A, D]; field_simp [ne_of_gt hzStar_pos]
      rw [h1]
      exact div_pos hAzStar_pos hzStar_pos
    have hJ_pos : 0 < profileJ U e b s zStar :=
      mul_pos (Real.rpow_pos_of_pos hzStar_pos s) (hypergeomKernel_pos hU he hb (by linarith))
    have hprod_neg : zStar * (1 + zStar) * profileJDeriv2 U e b s zStar < 0 := by
      linarith [mul_pos hB_pos hJ_pos]
    exact neg_of_mul_neg_right hprod_neg (mul_pos hzStar_pos (by linarith)).le
  have hmono_left : StrictMonoOn (profileJ U e b s) (Set.Icc 0 zStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 zStar)
      ((continuousOn_profileJ_Ici hU he hs0.le).mono fun z hz ↦ hz.1) ?_
    rw [interior_Icc]
    intro z hz
    rw [(hasDerivAt_profileJ hU he hz.1).deriv]
    exact hJ'_left z hz
  have hanti_right : StrictAntiOn (profileJ U e b s) (Set.Ici zStar) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici zStar)
      ((continuousOn_profileJ_Ici hU he hs0.le).mono fun z hz ↦ le_trans hzStar_pos.le hz) ?_
    rw [interior_Ici]
    intro z hz
    rw [(hasDerivAt_profileJ hU he (lt_trans hzStar_pos hz)).deriv]
    exact hJ'_right z hz
  exact ⟨zStar, hzStar_pos, hJ'_zStar, hJ''_zStar, hJ'_left, hJ'_right, hmono_left, hanti_right⟩

/-! ## Section 5: Factorization, Continuity, Marginals, and Joint/Boundary Modes (Theorem Part 1) -/

/-- Exact kernel form of `bivariateFDensityXY` on the entire closed quadrant `[0, ∞)²`:
`f(x, y) = K x^(a-1) y^(b-1) (1+y)^(-M) h(x/(1+y))`. -/
lemma bivariateFDensityXY_eq_kernel {n₁ n₂ ν₁ ν₂ x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let a := n₁ / 2
    let b := n₂ / 2
    let c := ν₁ / 2
    let e := (ν₂ - ν₁) / 2
    let U := a + c
    let M := U + e + b
    bivariateFDensityXY n₁ n₂ ν₁ ν₂ x y =
      bivariateFNormConst n₁ n₂ ν₁ ν₂ * x ^ (a - 1) * y ^ (b - 1) *
        (1 + y) ^ (-M) * hypergeomKernel U e b (x / (1 + y)) := by
  unfold bivariateFDensityXY hypergeomKernel
  dsimp only
  set a := n₁ / 2
  set b := n₂ / 2
  set c := ν₁ / 2
  set e := (ν₂ - ν₁) / 2
  set U := a + c
  set M := U + e + b
  have hw : 0 < 1 + y := by linarith
  rw [ite_eq_left ⟨hx, hy⟩]
  by_cases he0 : e = 0
  · rw [ite_eq_left he0, ite_eq_left he0]
    have h1yx : 1 + y + x = (1 + y) * (1 + x / (1 + y)) := by
      field_simp [ne_of_gt hw]
    have h1zx_nn : 0 ≤ 1 + x / (1 + y) := add_nonneg zero_le_one (div_nonneg hx hw.le)
    rw [h1yx, Real.mul_rpow hw.le h1zx_nn]
    have hM_eq : -M = -(U + b) := by dsimp [M]; rw [he0]; ring
    rw [hM_eq]
    ring
  · rw [ite_eq_right he0, ite_eq_right he0]
    have hpull : (∫ t in Set.Ioo (0 : ℝ) 1,
          (1 + y + t * x) ^ (-M) * ProbabilityTheory.betaPDFReal U e t) =
        (1 + y) ^ (-M) * ∫ t in Set.Ioo (0 : ℝ) 1,
          (1 + x / (1 + y) * t) ^ (-M) * ProbabilityTheory.betaPDFReal U e t := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have h1yx : 1 + y + t * x = (1 + y) * (1 + x / (1 + y) * t) := by
        field_simp [ne_of_gt hw]
      have h1zt_nn : 0 ≤ 1 + x / (1 + y) * t :=
        add_nonneg zero_le_one (mul_nonneg (div_nonneg hx hw.le) ht.1.le)
      rw [h1yx, Real.mul_rpow hw.le h1zt_nn, mul_assoc]
    rw [hpull]
    ring

/-- Exact profile factorization on the entire closed quadrant `[0, ∞)²`:
`f(x, y) = K * J_{a-1}(x / (1 + y)) * g(y)`. -/
theorem bivariateFDensityXY_factorization {n₁ n₂ ν₁ ν₂ x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let a := n₁ / 2
    let b := n₂ / 2
    let c := ν₁ / 2
    let e := (ν₂ - ν₁) / 2
    let U := a + c
    bivariateFDensityXY n₁ n₂ ν₁ ν₂ x y =
      bivariateFNormConst n₁ n₂ ν₁ ν₂ *
        profileJ U e b (a - 1) (x / (1 + y)) * profileG b c e y := by
  dsimp only
  set a := n₁ / 2
  set b := n₂ / 2
  set c := ν₁ / 2
  set e := (ν₂ - ν₁) / 2
  set U := a + c
  set M := U + e + b
  have hw : 0 < 1 + y := by linarith
  have hker := bivariateFDensityXY_eq_kernel (n₁ := n₁) (n₂ := n₂) (ν₁ := ν₁) (ν₂ := ν₂) hx hy
  dsimp only at hker
  rw [hker]
  unfold profileJ profileG
  have hxz : x = (1 + y) * (x / (1 + y)) := by field_simp [ne_of_gt hw]
  have hx_pow : x ^ (a - 1) = (1 + y) ^ (a - 1) * (x / (1 + y)) ^ (a - 1) := by
    conv_lhs => rw [hxz]
    exact Real.mul_rpow hw.le (div_nonneg hx hw.le)
  have hw_pow : (1 + y) ^ (a - 1) * (1 + y) ^ (-M) = (1 + y) ^ (-(b + c + e + 1)) := by
    rw [← Real.rpow_add hw]
    congr 1
    dsimp [M, U]; ring
  rw [hx_pow]
  calc bivariateFNormConst n₁ n₂ ν₁ ν₂ * ((1 + y) ^ (a - 1) * (x / (1 + y)) ^ (a - 1)) *
        y ^ (b - 1) * (1 + y) ^ (-M) * hypergeomKernel U e b (x / (1 + y))
      = bivariateFNormConst n₁ n₂ ν₁ ν₂ *
        ((x / (1 + y)) ^ (a - 1) * hypergeomKernel U e b (x / (1 + y))) *
        (y ^ (b - 1) * ((1 + y) ^ (a - 1) * (1 + y) ^ (-M))) := by ring
    _ = bivariateFNormConst n₁ n₂ ν₁ ν₂ *
        ((x / (1 + y)) ^ (a - 1) * hypergeomKernel U e b (x / (1 + y))) *
        (y ^ (b - 1) * (1 + y) ^ (-(b + c + e + 1))) := by rw [hw_pow]

lemma bivariateFDensity_pos {n₁ n₂ ν₁ ν₂ F₁ F₂ : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hν₁ : 0 < ν₁) (hν₂ : ν₁ ≤ ν₂)
    (hF₁ : 0 < F₁) (hF₂ : 0 < F₂) :
    0 < bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂ := by
  have hν₂_pos : 0 < ν₂ := lt_of_lt_of_le hν₁ hν₂
  have hx : 0 < n₁ * F₁ / ν₁ := div_pos (mul_pos hn₁ hF₁) hν₁
  have hy : 0 < n₂ * F₂ / ν₂ := div_pos (mul_pos hn₂ hF₂) hν₂_pos
  unfold bivariateFDensity
  rw [ite_eq_left ⟨hF₁.le, hF₂.le⟩]
  have hker := bivariateFDensityXY_eq_kernel (n₁ := n₁) (n₂ := n₂) (ν₁ := ν₁) (ν₂ := ν₂) hx.le hy.le
  dsimp only at hker
  rw [hker]
  have hU : 0 < n₁ / 2 + ν₁ / 2 := by linarith
  have he : 0 ≤ (ν₂ - ν₁) / 2 := by linarith
  have hb : 0 < n₂ / 2 := by linarith
  have hz : -1 / 2 < (n₁ * F₁ / ν₁) / (1 + n₂ * F₂ / ν₂) := by
    have : 0 < (n₁ * F₁ / ν₁) / (1 + n₂ * F₂ / ν₂) := div_pos hx (by linarith)
    linarith
  exact mul_pos (div_pos (mul_pos hn₁ hn₂) (mul_pos hν₁ hν₂_pos))
    (mul_pos (mul_pos (mul_pos (mul_pos (bivariateFNormConst_pos hn₁ hn₂ hν₁ hν₂)
      (Real.rpow_pos_of_pos hx _)) (Real.rpow_pos_of_pos hy _))
      (Real.rpow_pos_of_pos (by linarith) _))
      (hypergeomKernel_pos hU he hb hz))

lemma bivariateFDensity_nonneg {n₁ n₂ ν₁ ν₂ F₁ F₂ : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hν₁ : 0 < ν₁) (hν₂ : ν₁ ≤ ν₂) :
    0 ≤ bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂ := by
  have hν₂_pos : 0 < ν₂ := lt_of_lt_of_le hν₁ hν₂
  unfold bivariateFDensity
  by_cases hF : 0 ≤ F₁ ∧ 0 ≤ F₂
  · rw [ite_eq_left hF]
    have hx : 0 ≤ n₁ * F₁ / ν₁ := div_nonneg (mul_nonneg hn₁.le hF.1) hν₁.le
    have hy : 0 ≤ n₂ * F₂ / ν₂ := div_nonneg (mul_nonneg hn₂.le hF.2) hν₂_pos.le
    have hker := bivariateFDensityXY_eq_kernel (n₁ := n₁) (n₂ := n₂) (ν₁ := ν₁) (ν₂ := ν₂) hx hy
    dsimp only at hker
    rw [hker]
    have hU : 0 < n₁ / 2 + ν₁ / 2 := by linarith
    have he : 0 ≤ (ν₂ - ν₁) / 2 := by linarith
    have hb : 0 < n₂ / 2 := by linarith
    have hz : -1 / 2 < (n₁ * F₁ / ν₁) / (1 + n₂ * F₂ / ν₂) := by
      have : 0 ≤ (n₁ * F₁ / ν₁) / (1 + n₂ * F₂ / ν₂) := div_nonneg hx (by linarith)
      linarith
    exact mul_nonneg (div_nonneg (mul_nonneg hn₁.le hn₂.le) (mul_nonneg hν₁.le hν₂_pos.le))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (bivariateFNormConst_pos hn₁ hn₂ hν₁ hν₂).le
        (Real.rpow_nonneg hx _)) (Real.rpow_nonneg hy _))
        (Real.rpow_nonneg (by linarith) _))
        (hypergeomKernel_pos hU he hb hz).le)
  · rw [ite_eq_right hF]

/-- When `n₁, n₂ ≥ 2`, `bivariateFDensity` is continuous on the closed positive quadrant `[0, ∞)²`,
and since `closure ((0, ∞)²) = [0, ∞)²`, it is the unique continuous extension of the open-quadrant
density to `[0, ∞)²`. -/
theorem continuousOn_bivariateFDensity_closedQuadrant {n₁ n₂ ν₁ ν₂ : ℝ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hν₁ : 0 < ν₁) (hν₂ : ν₁ ≤ ν₂) :
    ContinuousOn (fun p : ℝ × ℝ ↦ bivariateFDensity n₁ n₂ ν₁ ν₂ p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) ∧
    closure (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) = Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) := by
  have hclos : closure (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) =
      Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) := by
    rw [closure_prod_eq, closure_Ioi]
  refine ⟨?_, hclos⟩
  have hν₂_pos : 0 < ν₂ := lt_of_lt_of_le hν₁ hν₂
  set a := n₁ / 2
  set b := n₂ / 2
  set c := ν₁ / 2
  set e := (ν₂ - ν₁) / 2
  set U := a + c
  have ha1 : 0 ≤ a - 1 := by dsimp [a]; linarith
  have hb1 : 0 ≤ b - 1 := by dsimp [b]; linarith
  have hU : 0 < U := by dsimp [U, a, c]; linarith
  have he : 0 ≤ e := by dsimp [e]; linarith
  have hcont_g : ContinuousOn (profileG b c e) (Set.Ici 0) := by
    have hy_pow : ContinuousOn (fun y : ℝ ↦ y ^ (b - 1)) (Set.Ici 0) := by
      rcases eq_or_lt_of_le hb1 with h0 | hpos
      · have hfun : (fun y : ℝ ↦ y ^ (b - 1)) = fun _ ↦ (1 : ℝ) := by
          ext y; rw [← h0, Real.rpow_zero]
        rw [hfun]; exact continuousOn_const
      · exact (Continuous.rpow_const continuous_id (fun _ ↦ Or.inr hpos.le)).continuousOn
    have hw_pow : ContinuousOn (fun y : ℝ ↦ (1 + y) ^ (-(b + c + e + 1))) (Set.Ici 0) := by
      intro y hy
      exact (ContinuousAt.rpow (continuous_const.add continuous_id).continuousAt
        continuousAt_const (Or.inl (by dsimp; linarith [mem_Ici.mp hy]))).continuousWithinAt
    exact hy_pow.mul hw_pow
  have hcont_J : ContinuousOn (profileJ U e b (a - 1)) (Set.Ici 0) :=
    continuousOn_profileJ_Ici hU he ha1
  let X : ℝ × ℝ → ℝ := fun p ↦ n₁ * p.1 / ν₁
  let Y : ℝ × ℝ → ℝ := fun p ↦ n₂ * p.2 / ν₂
  let Z : ℝ × ℝ → ℝ := fun p ↦ X p / (1 + Y p)
  have hX_cont : Continuous X := (continuous_const.mul continuous_fst).div_const ν₁
  have hY_cont : Continuous Y := (continuous_const.mul continuous_snd).div_const ν₂
  have hY_maps : Set.MapsTo Y (Set.Ici 0 ×ˢ Set.Ici 0) (Set.Ici 0) := by
    intro p hp
    exact div_nonneg (mul_nonneg (by linarith) hp.2) hν₂_pos.le
  have hZ_cont : ContinuousOn Z (Set.Ici 0 ×ˢ Set.Ici 0) := by
    intro p hp
    have hY_nn : 0 ≤ Y p := hY_maps hp
    exact (hX_cont.continuousAt.div (continuous_const.add hY_cont).continuousAt
      (by dsimp; linarith)).continuousWithinAt
  have hZ_maps : Set.MapsTo Z (Set.Ici 0 ×ˢ Set.Ici 0) (Set.Ici 0) := by
    intro p hp
    have hX_nn : 0 ≤ X p := div_nonneg (mul_nonneg (by linarith) hp.1) hν₁.le
    have hY_nn : 0 ≤ Y p := hY_maps hp
    exact div_nonneg hX_nn (by linarith)
  have hprod : ContinuousOn
      (fun p : ℝ × ℝ ↦ (n₁ * n₂ / (ν₁ * ν₂)) *
        (bivariateFNormConst n₁ n₂ ν₁ ν₂ * profileJ U e b (a - 1) (Z p) * profileG b c e (Y p)))
      (Set.Ici 0 ×ˢ Set.Ici 0) :=
    continuousOn_const.mul ((continuousOn_const.mul (hcont_J.comp hZ_cont hZ_maps)).mul
      (hcont_g.comp hY_cont.continuousOn hY_maps))
  refine hprod.congr fun p hp ↦ ?_
  have hX_nn : 0 ≤ X p := div_nonneg (mul_nonneg (by linarith) hp.1) hν₁.le
  have hY_nn : 0 ≤ Y p := hY_maps hp
  unfold bivariateFDensity
  rw [ite_eq_left ⟨hp.1, hp.2⟩]
  have hfac := bivariateFDensityXY_factorization (n₁ := n₁) (n₂ := n₂) (ν₁ := ν₁) (ν₂ := ν₂)
    hX_nn hY_nn
  dsimp only at hfac
  rw [hfac]

/-! ### Beta-Prime Integrability and Positive Finite Marginals -/

/-- Beta-prime kernel `y^(p - 1) (1 + y)^(-(p + q))` is integrable on `(0, ∞)` for `p, q > 0`. -/
lemma integrableOn_betaPrime_Ioi {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun y : ℝ ↦ y ^ (p - 1) * (1 + y) ^ (-(p + q))) (Set.Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn (fun y : ℝ ↦ y ^ (p - 1) * (1 + y) ^ (-(p + q))) (Set.Ioi (0 : ℝ)) := by
    intro y hy
    rw [mem_Ioi] at hy
    refine ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt hy))).mul
      (ContinuousAt.rpow (continuous_const.add continuous_id).continuousAt continuousAt_const
        (Or.inl (by dsimp; linarith)))).continuousWithinAt
  have hIoo : IntegrableOn (fun y : ℝ ↦ y ^ (p - 1) * (1 + y) ^ (-(p + q))) (Set.Ioo (0 : ℝ) 1) := by
    refine Integrable.mono' (integrableOn_rpow_Ioo_zero_one (by linarith : -1 < p - 1))
      ((hcont.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have h1y : 1 ≤ 1 + y := by linarith [hy.1]
    have hpow_le : (1 + y) ^ (-(p + q)) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_exponent_le h1y (by linarith : -(p + q) ≤ 0)
      simpa using h
    have hnn : 0 ≤ y ^ (p - 1) * (1 + y) ^ (-(p + q)) :=
      mul_nonneg (Real.rpow_nonneg hy.1.le _) (Real.rpow_nonneg (by linarith [hy.1]) _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc y ^ (p - 1) * (1 + y) ^ (-(p + q))
        ≤ y ^ (p - 1) * 1 := mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hy.1.le _)
      _ = y ^ (p - 1) := mul_one _
  have hIoc : IntegrableOn (fun y : ℝ ↦ y ^ (p - 1) * (1 + y) ^ (-(p + q))) (Set.Ioc (0 : ℝ) 1) :=
    hIoo.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hIoi1 : IntegrableOn (fun y : ℝ ↦ y ^ (p - 1) * (1 + y) ^ (-(p + q))) (Set.Ioi (1 : ℝ)) := by
    have hdom := integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + q) < -1) zero_lt_one
    refine Integrable.mono' hdom
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [mem_Ioi] at hy
    have hy_pos : 0 < y := lt_trans zero_lt_one hy
    have hnn : 0 ≤ y ^ (p - 1) * (1 + y) ^ (-(p + q)) :=
      mul_nonneg (Real.rpow_nonneg hy_pos.le _) (Real.rpow_nonneg (by linarith) _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hle : (1 + y) ^ (-(p + q)) ≤ y ^ (-(p + q)) :=
      Real.rpow_le_rpow_of_nonpos hy_pos (by linarith) (by linarith)
    calc y ^ (p - 1) * (1 + y) ^ (-(p + q))
        ≤ y ^ (p - 1) * y ^ (-(p + q)) :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hy_pos.le _)
      _ = y ^ (-(1 + q)) := by
          rw [← Real.rpow_add hy_pos]; congr 1; ring
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) = Set.Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi zero_le_one
  rw [← hunion]
  exact hIoc.union hIoi1

lemma integrableOn_and_pos_marginal_F2 {n₁ n₂ ν₁ ν₂ f₁ : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hν₁ : 0 < ν₁) (hν₂ : ν₁ ≤ ν₂) (hf₁ : 0 < f₁) :
    IntegrableOn (fun u ↦ bivariateFDensity n₁ n₂ ν₁ ν₂ f₁ u) (Set.Ioi 0) ∧
    0 < ∫ u in Set.Ioi (0 : ℝ), bivariateFDensity n₁ n₂ ν₁ ν₂ f₁ u := by
  have hν₂_pos : 0 < ν₂ := lt_of_lt_of_le hν₁ hν₂
  set a := n₁ / 2
  set b := n₂ / 2
  set c := ν₁ / 2
  set e := (ν₂ - ν₁) / 2
  set U := a + c
  set C := U + e
  set M := C + b
  set x := n₁ * f₁ / ν₁
  have hx : 0 < x := div_pos (mul_pos hn₁ hf₁) hν₁
  have hb : 0 < b := by dsimp [b]; linarith
  have hC : 0 < C := by dsimp [C, U, a, c, e]; linarith
  have hU : 0 < U := by dsimp [U, a, c]; linarith
  have he : 0 ≤ e := by dsimp [e]; linarith
  -- Majorant via `h(x / (1 + y)) ≤ 1`.
  let s_scale : ℝ := n₂ / ν₂
  have hs_pos : 0 < s_scale := div_pos hn₂ hν₂_pos
  let c0 : ℝ := (n₁ * n₂ / (ν₁ * ν₂)) * bivariateFNormConst n₁ n₂ ν₁ ν₂ * x ^ (a - 1)
  have hc0_pos : 0 < c0 := mul_pos (mul_pos (div_pos (mul_pos hn₁ hn₂) (mul_pos hν₁ hν₂_pos))
    (bivariateFNormConst_pos hn₁ hn₂ hν₁ hν₂)) (Real.rpow_pos_of_pos hx _)
  have hbp : IntegrableOn (fun u : ℝ ↦ (s_scale * u) ^ (b - 1) * (1 + s_scale * u) ^ (-(b + C)))
      (Set.Ioi 0) := by
    have h1 := integrableOn_betaPrime_Ioi hb hC
    have h2 := (integrableOn_Ioi_comp_mul_left_iff
      (fun y : ℝ ↦ y ^ (b - 1) * (1 + y) ^ (-(b + C))) 0 hs_pos).mpr
      (by simpa [mul_zero] using h1)
    exact h2
  have hcont : ContinuousOn (fun u ↦ bivariateFDensity n₁ n₂ ν₁ ν₂ f₁ u) (Set.Ioi 0) := by
    refine ContinuousOn.congr (f := fun u ↦ c0 * ((s_scale * u) ^ (b - 1) * (1 + s_scale * u) ^ (-M) *
        hypergeomKernel U e b (x / (1 + s_scale * u)))) ?_ (fun u hu ↦ ?_)
    · intro u hu
      rw [mem_Ioi] at hu
      have hy : 0 < s_scale * u := mul_pos hs_pos hu
      have hc1 : ContinuousAt (fun w : ℝ ↦ (s_scale * w) ^ (b - 1)) u :=
        ContinuousAt.rpow (continuous_const.mul continuous_id).continuousAt continuousAt_const
          (Or.inl (ne_of_gt hy))
      have hc2 : ContinuousAt (fun w : ℝ ↦ (1 + s_scale * w) ^ (-M)) u :=
        ContinuousAt.rpow (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
          continuousAt_const (Or.inl (by dsimp; linarith))
      have hc3 : ContinuousAt (fun w : ℝ ↦ hypergeomKernel U e b (x / (1 + s_scale * w))) u := by
        have harg : ContinuousAt (fun w : ℝ ↦ x / (1 + s_scale * w)) u :=
          continuousAt_const.div (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
            (by dsimp; linarith)
        have hh : ContinuousAt (hypergeomKernel U e b) (x / (1 + s_scale * u)) :=
          (hasDerivAt_hypergeomKernel hU he (by
            have : 0 < x / (1 + s_scale * u) := div_pos hx (by linarith)
            linarith)).continuousAt
        exact ContinuousAt.comp (g := hypergeomKernel U e b) hh harg
      exact (continuousAt_const.mul ((hc1.mul hc2).mul hc3)).continuousWithinAt
    · rw [mem_Ioi] at hu
      have hy : 0 ≤ s_scale * u := (mul_pos hs_pos hu).le
      unfold bivariateFDensity
      rw [ite_eq_left ⟨hf₁.le, hu.le⟩]
      have hEq : n₂ * u / ν₂ = s_scale * u := by dsimp [s_scale]; ring
      rw [hEq]
      have hker := bivariateFDensityXY_eq_kernel (n₁ := n₁) (n₂ := n₂) (ν₁ := ν₁) (ν₂ := ν₂) hx.le hy
      dsimp only at hker
      rw [hker]
      dsimp [c0, x, a, b, c, e, U, C, M]; ring
  have hint : IntegrableOn (fun u ↦ bivariateFDensity n₁ n₂ ν₁ ν₂ f₁ u) (Set.Ioi 0) := by
    refine Integrable.mono' (hbp.const_mul c0) (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [mem_Ioi] at hu
    have hy : 0 < s_scale * u := mul_pos hs_pos hu
    have hnn := bivariateFDensity_nonneg (F₁ := f₁) (F₂ := u) hn₁ hn₂ hν₁ hν₂
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    unfold bivariateFDensity
    rw [ite_eq_left ⟨hf₁.le, hu.le⟩]
    have hEq : n₂ * u / ν₂ = s_scale * u := by dsimp [s_scale]; ring
    rw [hEq]
    have hker := bivariateFDensityXY_eq_kernel (n₁ := n₁) (n₂ := n₂) (ν₁ := ν₁) (ν₂ := ν₂) hx.le hy.le
    dsimp only at hker
    rw [hker]
    have hz_nn : 0 ≤ x / (1 + s_scale * u) := div_nonneg hx.le (by linarith)
    have hh_le_one : hypergeomKernel U e b (x / (1 + s_scale * u)) ≤ 1 := by
      refine le_trans (hypergeomKernel_le_rpow_neg_U hU he hb hz_nn) ?_
      have h1z : 1 ≤ 1 + x / (1 + s_scale * u) := by linarith
      simpa using Real.rpow_le_rpow_of_exponent_le h1z (by linarith : -U ≤ 0)
    have hM_eq : -M = -(b + C) := by dsimp [M]; ring
    change (n₁ * n₂ / (ν₁ * ν₂)) *
        (bivariateFNormConst n₁ n₂ ν₁ ν₂ * x ^ (a - 1) * (s_scale * u) ^ (b - 1) *
          (1 + s_scale * u) ^ (-M) * hypergeomKernel U e b (x / (1 + s_scale * u))) ≤
      c0 * ((s_scale * u) ^ (b - 1) * (1 + s_scale * u) ^ (-(b + C)))
    rw [hM_eq]
    have hbase_nn : 0 ≤ c0 * ((s_scale * u) ^ (b - 1) * (1 + s_scale * u) ^ (-(b + C))) :=
      mul_nonneg hc0_pos.le (mul_nonneg (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg (by linarith) _))
    calc (n₁ * n₂ / (ν₁ * ν₂)) *
          (bivariateFNormConst n₁ n₂ ν₁ ν₂ * x ^ (a - 1) * (s_scale * u) ^ (b - 1) *
            (1 + s_scale * u) ^ (-(b + C)) * hypergeomKernel U e b (x / (1 + s_scale * u)))
        = (c0 * ((s_scale * u) ^ (b - 1) * (1 + s_scale * u) ^ (-(b + C)))) *
          hypergeomKernel U e b (x / (1 + s_scale * u)) := by dsimp [c0]; ring
      _ ≤ (c0 * ((s_scale * u) ^ (b - 1) * (1 + s_scale * u) ^ (-(b + C)))) * 1 :=
          mul_le_mul_of_nonneg_left hh_le_one hbase_nn
      _ = c0 * ((s_scale * u) ^ (b - 1) * (1 + s_scale * u) ^ (-(b + C))) := mul_one _
  -- Positivity of the integral via compact subinterval `[1, 2] ⊂ (0, ∞)`.
  have hpos : 0 < ∫ u in Set.Ioi (0 : ℝ), bivariateFDensity n₁ n₂ ν₁ ν₂ f₁ u := by
    have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun u hu ↦ lt_of_lt_of_le zero_lt_one hu.1
    have hcomp : IsCompact (Set.Icc (1 : ℝ) 2) := isCompact_Icc
    have hne : (Set.Icc (1 : ℝ) 2).Nonempty := nonempty_Icc.mpr (by norm_num)
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hcomp.exists_isMinOn hne (hcont.mono hsub)
    have hf_u₀ : 0 < bivariateFDensity n₁ n₂ ν₁ ν₂ f₁ u₀ :=
      bivariateFDensity_pos hn₁ hn₂ hν₁ hν₂ hf₁ (hsub hu₀_mem)
    have hle1 : (∫ _ in Set.Icc (1 : ℝ) 2, bivariateFDensity n₁ n₂ ν₁ ν₂ f₁ u₀) ≤
        ∫ u in Set.Icc (1 : ℝ) 2, bivariateFDensity n₁ n₂ ν₁ ν₂ f₁ u :=
      MeasureTheory.setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
        measurableSet_Icc (fun u hu ↦ hu₀_min hu)
    have hle2 : (∫ u in Set.Icc (1 : ℝ) 2, bivariateFDensity n₁ n₂ ν₁ ν₂ f₁ u) ≤
        ∫ u in Set.Ioi (0 : ℝ), bivariateFDensity n₁ n₂ ν₁ ν₂ f₁ u :=
      MeasureTheory.setIntegral_mono_set hint
        ((ae_restrict_iff' measurableSet_Ioi).mpr
          (Eventually.of_forall fun u _ ↦ bivariateFDensity_nonneg hn₁ hn₂ hν₁ hν₂))
        (Eventually.of_forall hsub)
    have hc_pos : 0 < ∫ _ in Set.Icc (1 : ℝ) 2, bivariateFDensity n₁ n₂ ν₁ ν₂ f₁ u₀ := by
      simp only [MeasureTheory.setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
      norm_num; exact hf_u₀
    exact lt_of_lt_of_le hc_pos (le_trans hle1 hle2)
  exact ⟨hint, hpos⟩

lemma integrableOn_and_pos_marginal_F1 {n₁ n₂ ν₁ ν₂ f₂ : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hν₁ : 0 < ν₁) (hν₂ : ν₁ ≤ ν₂) (hf₂ : 0 < f₂) :
    IntegrableOn (fun u ↦ bivariateFDensity n₁ n₂ ν₁ ν₂ u f₂) (Set.Ioi 0) ∧
    0 < ∫ u in Set.Ioi (0 : ℝ), bivariateFDensity n₁ n₂ ν₁ ν₂ u f₂ := by
  have hν₂_pos : 0 < ν₂ := lt_of_lt_of_le hν₁ hν₂
  set a := n₁ / 2
  set b := n₂ / 2
  set c := ν₁ / 2
  set e := (ν₂ - ν₁) / 2
  set U := a + c
  set y := n₂ * f₂ / ν₂
  have hy : 0 < y := div_pos (mul_pos hn₂ hf₂) hν₂_pos
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  have hU : 0 < U := by dsimp [U]; linarith
  have he : 0 ≤ e := by dsimp [e]; linarith
  let s_scale : ℝ := n₁ / (ν₁ * (1 + y))
  have hs_pos : 0 < s_scale := div_pos hn₁ (mul_pos hν₁ (by linarith))
  let c0 : ℝ := (n₁ * n₂ / (ν₁ * ν₂)) * bivariateFNormConst n₁ n₂ ν₁ ν₂ * profileG b c e y
  have hg_pos : 0 < profileG b c e y :=
    mul_pos (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos (by linarith) _)
  have hc0_pos : 0 < c0 := mul_pos (mul_pos (div_pos (mul_pos hn₁ hn₂) (mul_pos hν₁ hν₂_pos))
    (bivariateFNormConst_pos hn₁ hn₂ hν₁ hν₂)) hg_pos
  have hbp : IntegrableOn (fun u : ℝ ↦ (s_scale * u) ^ (a - 1) * (1 + s_scale * u) ^ (-(a + c)))
      (Set.Ioi 0) := by
    have h1 := integrableOn_betaPrime_Ioi ha hc
    exact (integrableOn_Ioi_comp_mul_left_iff
      (fun z : ℝ ↦ z ^ (a - 1) * (1 + z) ^ (-(a + c))) 0 hs_pos).mpr (by simpa [mul_zero] using h1)
  have hEq_slice : ∀ u > 0, bivariateFDensity n₁ n₂ ν₁ ν₂ u f₂ =
      c0 * profileJ U e b (a - 1) (s_scale * u) := by
    intro u hu
    unfold bivariateFDensity
    rw [ite_eq_left ⟨hu.le, hf₂.le⟩]
    have hx : 0 ≤ n₁ * u / ν₁ := div_nonneg (mul_nonneg hn₁.le hu.le) hν₁.le
    have hfac := bivariateFDensityXY_factorization (n₁ := n₁) (n₂ := n₂) (ν₁ := ν₁) (ν₂ := ν₂) hx hy.le
    dsimp only at hfac
    rw [hfac]
    have hz_eq : (n₁ * u / ν₁) / (1 + y) = s_scale * u := by
      dsimp [s_scale]; field_simp [ne_of_gt hν₁, ne_of_gt (by linarith : 0 < 1 + y)]
    dsimp [c0, a, b, c, e, U, y]
    rw [hz_eq]; ring
  have hcont : ContinuousOn (fun u ↦ bivariateFDensity n₁ n₂ ν₁ ν₂ u f₂) (Set.Ioi 0) := by
    refine ContinuousOn.congr (f := fun u ↦ c0 * profileJ U e b (a - 1) (s_scale * u)) ?_
      (fun u hu ↦ hEq_slice u hu)
    intro u hu
    rw [mem_Ioi] at hu
    have hz : 0 < s_scale * u := mul_pos hs_pos hu
    have hJ : ContinuousAt (profileJ U e b (a - 1)) (s_scale * u) :=
      (hasDerivAt_profileJ hU he hz).continuousAt
    exact (continuousAt_const.mul (hJ.comp (continuous_const.mul continuous_id).continuousAt)).continuousWithinAt
  have hint : IntegrableOn (fun u ↦ bivariateFDensity n₁ n₂ ν₁ ν₂ u f₂) (Set.Ioi 0) := by
    refine Integrable.mono' (hbp.const_mul c0) (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [mem_Ioi] at hu
    have hz : 0 < s_scale * u := mul_pos hs_pos hu
    have hnn := bivariateFDensity_nonneg (F₁ := u) (F₂ := f₂) hn₁ hn₂ hν₁ hν₂
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, hEq_slice u hu]
    unfold profileJ
    have hh_le := hypergeomKernel_le_rpow_neg_U hU he hb hz.le
    calc c0 * ((s_scale * u) ^ (a - 1) * hypergeomKernel U e b (s_scale * u))
        ≤ c0 * ((s_scale * u) ^ (a - 1) * (1 + s_scale * u) ^ (-U)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hh_le (Real.rpow_nonneg hz.le _)) hc0_pos.le
      _ = c0 * ((s_scale * u) ^ (a - 1) * (1 + s_scale * u) ^ (-(a + c))) := rfl
  have hpos : 0 < ∫ u in Set.Ioi (0 : ℝ), bivariateFDensity n₁ n₂ ν₁ ν₂ u f₂ := by
    have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun u hu ↦ lt_of_lt_of_le zero_lt_one hu.1
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (by norm_num)) (hcont.mono hsub)
    have hf_u₀ : 0 < bivariateFDensity n₁ n₂ ν₁ ν₂ u₀ f₂ :=
      bivariateFDensity_pos hn₁ hn₂ hν₁ hν₂ (hsub hu₀_mem) hf₂
    have hle1 : (∫ _ in Set.Icc (1 : ℝ) 2, bivariateFDensity n₁ n₂ ν₁ ν₂ u₀ f₂) ≤
        ∫ u in Set.Icc (1 : ℝ) 2, bivariateFDensity n₁ n₂ ν₁ ν₂ u f₂ :=
      MeasureTheory.setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
        measurableSet_Icc (fun u hu ↦ hu₀_min hu)
    have hle2 : (∫ u in Set.Icc (1 : ℝ) 2, bivariateFDensity n₁ n₂ ν₁ ν₂ u f₂) ≤
        ∫ u in Set.Ioi (0 : ℝ), bivariateFDensity n₁ n₂ ν₁ ν₂ u f₂ :=
      MeasureTheory.setIntegral_mono_set hint
        ((ae_restrict_iff' measurableSet_Ioi).mpr
          (Eventually.of_forall fun u _ ↦ bivariateFDensity_nonneg hn₁ hn₂ hν₁ hν₂))
        (Eventually.of_forall hsub)
    have hc_pos : 0 < ∫ _ in Set.Icc (1 : ℝ) 2, bivariateFDensity n₁ n₂ ν₁ ν₂ u₀ f₂ := by
      simp only [MeasureTheory.setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
      norm_num; exact hf_u₀
    exact lt_of_lt_of_le hc_pos (le_trans hle1 hle2)
  exact ⟨hint, hpos⟩

lemma integral_condDensityF2GivenF1_eq_one {n₁ n₂ ν₁ ν₂ f₁ : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hν₁ : 0 < ν₁) (hν₂ : ν₁ ≤ ν₂) (hf₁ : 0 < f₁) :
    (∫ f₂ in Set.Ioi (0 : ℝ), condDensityF2GivenF1 n₁ n₂ ν₁ ν₂ f₁ f₂) = 1 := by
  have hm := (integrableOn_and_pos_marginal_F2 hn₁ hn₂ hν₁ hν₂ hf₁).2
  unfold condDensityF2GivenF1
  rw [MeasureTheory.integral_div, div_self (ne_of_gt hm)]

lemma integral_condDensityF1GivenF2_eq_one {n₁ n₂ ν₁ ν₂ f₂ : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hν₁ : 0 < ν₁) (hν₂ : ν₁ ≤ ν₂) (hf₂ : 0 < f₂) :
    (∫ f₁ in Set.Ioi (0 : ℝ), condDensityF1GivenF2 n₁ n₂ ν₁ ν₂ f₂ f₁) = 1 := by
  have hm := (integrableOn_and_pos_marginal_F1 hn₁ hn₂ hν₁ hν₂ hf₂).2
  unfold condDensityF1GivenF2
  rw [MeasureTheory.integral_div, div_self (ne_of_gt hm)]

/-! ### Opposite-Direction Conditional Density Classification (`F₁ | F₂ = f₂`) -/

/-- Conditioning in the opposite direction (`F₁` given `F₂ = f₂ > 0`) always yields a strictly
decreasing density on `(0, ∞)` when `n₁ ≤ 2` and a strictly single-peaked (unimodal) density on
`(0, ∞)` with a unique mode `f₁Star > 0` when `n₁ > 2`. -/
theorem condDensityF1GivenF2_classification {n₁ n₂ ν₁ ν₂ f₂ : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hν₁ : 0 < ν₁) (hν₂ : ν₁ ≤ ν₂) (hf₂ : 0 < f₂) :
    (n₁ ≤ 2 → StrictAntiOn (condDensityF1GivenF2 n₁ n₂ ν₁ ν₂ f₂) (Set.Ioi 0)) ∧
    (2 < n₁ → ∃ f₁Star : ℝ, 0 < f₁Star ∧
      StrictMonoOn (condDensityF1GivenF2 n₁ n₂ ν₁ ν₂ f₂) (Set.Ioc 0 f₁Star) ∧
      StrictAntiOn (condDensityF1GivenF2 n₁ n₂ ν₁ ν₂ f₂) (Set.Ici f₁Star) ∧
      ∀ f₁ ∈ Set.Ioi (0 : ℝ), f₁ ≠ f₁Star →
        condDensityF1GivenF2 n₁ n₂ ν₁ ν₂ f₂ f₁ <
          condDensityF1GivenF2 n₁ n₂ ν₁ ν₂ f₂ f₁Star) := by
  have hν₂_pos : 0 < ν₂ := lt_of_lt_of_le hν₁ hν₂
  set a := n₁ / 2
  set b := n₂ / 2
  set c := ν₁ / 2
  set e := (ν₂ - ν₁) / 2
  set U := a + c
  set y := n₂ * f₂ / ν₂
  have hy : 0 < y := div_pos (mul_pos hn₂ hf₂) hν₂_pos
  have hb : 0 < b := by dsimp [b]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  have hU : 0 < U := by dsimp [U, a, c]; linarith
  have he : 0 ≤ e := by dsimp [e]; linarith
  let s_scale : ℝ := n₁ / (ν₁ * (1 + y))
  have hs_pos : 0 < s_scale := div_pos hn₁ (mul_pos hν₁ (by linarith))
  have hm_pos := (integrableOn_and_pos_marginal_F1 hn₁ hn₂ hν₁ hν₂ hf₂).2
  have hg_pos : 0 < profileG b c e y :=
    mul_pos (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos (by linarith) _)
  let κ : ℝ := ((n₁ * n₂ / (ν₁ * ν₂)) * bivariateFNormConst n₁ n₂ ν₁ ν₂ * profileG b c e y) /
    (∫ u in Set.Ioi (0 : ℝ), bivariateFDensity n₁ n₂ ν₁ ν₂ u f₂)
  have hκ_pos : 0 < κ := div_pos (mul_pos (mul_pos (div_pos (mul_pos hn₁ hn₂) (mul_pos hν₁ hν₂_pos))
    (bivariateFNormConst_pos hn₁ hn₂ hν₁ hν₂)) hg_pos) hm_pos
  have hcond_eq : ∀ f₁ > 0,
      condDensityF1GivenF2 n₁ n₂ ν₁ ν₂ f₂ f₁ = κ * profileJ U e b (a - 1) (s_scale * f₁) := by
    intro f₁ hf₁
    have hnum : bivariateFDensity n₁ n₂ ν₁ ν₂ f₁ f₂ =
        (n₁ * n₂ / (ν₁ * ν₂)) * bivariateFNormConst n₁ n₂ ν₁ ν₂ * profileG b c e y *
          profileJ U e b (a - 1) (s_scale * f₁) := by
      unfold bivariateFDensity
      rw [ite_eq_left ⟨hf₁.le, hf₂.le⟩]
      have hx : 0 ≤ n₁ * f₁ / ν₁ := div_nonneg (mul_nonneg hn₁.le hf₁.le) hν₁.le
      have hfac := bivariateFDensityXY_factorization (n₁ := n₁) (n₂ := n₂) (ν₁ := ν₁) (ν₂ := ν₂) hx hy.le
      dsimp only at hfac
      rw [hfac]
      have hz_eq : (n₁ * f₁ / ν₁) / (1 + y) = s_scale * f₁ := by
        dsimp [s_scale]; field_simp [ne_of_gt hν₁, ne_of_gt (by linarith : 0 < 1 + y)]
      dsimp [a, b, c, e, U, y]
      rw [hz_eq]; ring
    unfold condDensityF1GivenF2
    rw [hnum]
    dsimp [κ]; ring
  refine ⟨fun hn₁_le ↦ ?_, fun hn₁_gt ↦ ?_⟩
  · have ha1 : a - 1 ≤ 0 := by dsimp [a]; linarith
    have hanti := strictAntiOn_profileJ_of_nonpos hU he hb ha1
    intro u₁ hu₁ u₂ hu₂ hlt
    rw [mem_Ioi] at hu₁ hu₂
    rw [hcond_eq u₁ hu₁, hcond_eq u₂ hu₂]
    exact mul_lt_mul_of_pos_left
      (hanti (mul_pos hs_pos hu₁) (mul_pos hs_pos hu₂) (mul_lt_mul_of_pos_left hlt hs_pos)) hκ_pos
  · have ha1_pos : 0 < a - 1 := by dsimp [a]; linarith
    have ha1_lt : a - 1 < U := by dsimp [U]; linarith
    obtain ⟨zStar, hzStar_pos, _, _, _, _, hmonoJ, hantiJ⟩ :=
      profileJ_one_crossing hU he hb ha1_pos ha1_lt
    let f₁Star : ℝ := zStar / s_scale
    have hf₁Star_pos : 0 < f₁Star := div_pos hzStar_pos hs_pos
    have hsz : s_scale * f₁Star = zStar := mul_div_cancel₀ zStar (ne_of_gt hs_pos)
    have hmono : StrictMonoOn (condDensityF1GivenF2 n₁ n₂ ν₁ ν₂ f₂) (Set.Ioc 0 f₁Star) := by
      intro u₁ hu₁ u₂ hu₂ hlt
      rw [hcond_eq u₁ hu₁.1, hcond_eq u₂ hu₂.1]
      have hz₁ : s_scale * u₁ ∈ Set.Icc 0 zStar :=
        ⟨(mul_pos hs_pos hu₁.1).le, by rw [← hsz]; exact mul_le_mul_of_nonneg_left hu₁.2 hs_pos.le⟩
      have hz₂ : s_scale * u₂ ∈ Set.Icc 0 zStar :=
        ⟨(mul_pos hs_pos hu₂.1).le, by rw [← hsz]; exact mul_le_mul_of_nonneg_left hu₂.2 hs_pos.le⟩
      exact mul_lt_mul_of_pos_left (hmonoJ hz₁ hz₂ (mul_lt_mul_of_pos_left hlt hs_pos)) hκ_pos
    have hanti : StrictAntiOn (condDensityF1GivenF2 n₁ n₂ ν₁ ν₂ f₂) (Set.Ici f₁Star) := by
      intro u₁ hu₁ u₂ hu₂ hlt
      have hu₁_pos : 0 < u₁ := lt_of_lt_of_le hf₁Star_pos hu₁
      have hu₂_pos : 0 < u₂ := lt_trans hu₁_pos hlt
      rw [hcond_eq u₁ hu₁_pos, hcond_eq u₂ hu₂_pos]
      have hz₁ : s_scale * u₁ ∈ Set.Ici zStar := by
        rw [mem_Ici, ← hsz]; exact mul_le_mul_of_nonneg_left hu₁ hs_pos.le
      have hz₂ : s_scale * u₂ ∈ Set.Ici zStar := by
        rw [mem_Ici, ← hsz]; exact mul_le_mul_of_nonneg_left hu₂ hs_pos.le
      exact mul_lt_mul_of_pos_left (hantiJ hz₁ hz₂ (mul_lt_mul_of_pos_left hlt hs_pos)) hκ_pos
    refine ⟨f₁Star, hf₁Star_pos, hmono, hanti, fun f₁ hf₁ hne ↦ ?_⟩
    rcases lt_trichotomy f₁ f₁Star with hlt | rfl | hgt
    · exact hmono ⟨hf₁, hlt.le⟩ ⟨hf₁Star_pos, le_refl f₁Star⟩ hlt
    · exact absurd rfl hne
    · exact hanti (le_refl f₁Star) hgt.le hgt

/-! ### Peak Analysis of `g(y)` and Joint / Boundary Modes (Theorem Part 1) -/

lemma profileG_peak {b c e : ℝ} (hb : 1 ≤ b) (hc : 0 < c) (he : 0 ≤ e) :
    let yStar := (b - 1) / (c + e + 2)
    0 ≤ yStar ∧
    (0 < yStar ↔ 1 < b) ∧
    (yStar = 0 ↔ b = 1) ∧
    0 < profileG b c e yStar ∧
    StrictMonoOn (profileG b c e) (Set.Icc 0 yStar) ∧
    StrictAntiOn (profileG b c e) (Set.Ici yStar) ∧
    (∀ y ≥ 0, y ≠ yStar → profileG b c e y < profileG b c e yStar) := by
  dsimp only
  set γ := c + e + 2
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  set yStar := (b - 1) / γ
  have hyStar_nn : 0 ≤ yStar := div_nonneg (by linarith) hγ_pos.le
  have hyStar_pos_iff : 0 < yStar ↔ 1 < b := by
    dsimp [yStar]; rw [div_pos_iff_of_pos_right hγ_pos]; constructor <;> intro h <;> linarith
  have hyStar_zero_iff : yStar = 0 ↔ b = 1 := by
    dsimp [yStar]; rw [div_eq_zero_iff]
    constructor
    · rintro (h | h); · linarith
      · exact absurd h (ne_of_gt hγ_pos)
    · intro h; left; linarith
  have hcont_g : ContinuousOn (profileG b c e) (Set.Ici 0) := by
    have hy_pow : ContinuousOn (fun y : ℝ ↦ y ^ (b - 1)) (Set.Ici 0) := by
      rcases eq_or_lt_of_le hb with rfl | hb_gt
      · have hfun : (fun y : ℝ ↦ y ^ ((1 : ℝ) - 1)) = fun _ ↦ (1 : ℝ) := by ext y; simp
        rw [hfun]; exact continuousOn_const
      · exact (Continuous.rpow_const continuous_id (fun _ ↦ Or.inr (by linarith))).continuousOn
    have hw_pow : ContinuousOn (fun y : ℝ ↦ (1 + y) ^ (-(b + c + e + 1))) (Set.Ici 0) := by
      intro y hy
      exact (ContinuousAt.rpow (continuous_const.add continuous_id).continuousAt
        continuousAt_const (Or.inl (by dsimp; linarith [mem_Ici.mp hy]))).continuousWithinAt
    exact hy_pow.mul hw_pow
  have hg_yStar_pos : 0 < profileG b c e yStar := by
    unfold profileG
    rcases eq_or_lt_of_le hb with rfl | hb_gt
    · have hy0 : yStar = 0 := hyStar_zero_iff.mpr rfl
      rw [hy0]; simp
    · have hy_pos : 0 < yStar := hyStar_pos_iff.mpr hb_gt
      exact mul_pos (Real.rpow_pos_of_pos hy_pos _) (Real.rpow_pos_of_pos (by linarith) _)
  have hg_deriv : ∀ y > 0,
      HasDerivAt (profileG b c e)
        (y ^ (b - 2) * (1 + y) ^ (-(b + c + e + 2)) * ((b - 1) - γ * y)) y := by
    intro y hy
    have h1y : 0 < 1 + y := by linarith
    have hd1 : HasDerivAt (fun w : ℝ ↦ w ^ (b - 1)) ((b - 1) * y ^ (b - 1 - 1)) y := by
      simpa using (hasDerivAt_id' y).rpow_const (Or.inl (ne_of_gt hy))
    have hd2 : HasDerivAt (fun w : ℝ ↦ (1 + w) ^ (-(b + c + e + 1)))
        (-(b + c + e + 1) * (1 + y) ^ (-(b + c + e + 1) - 1)) y := by
      have hlin : HasDerivAt (fun w : ℝ ↦ 1 + w) 1 y := by
        simpa using (hasDerivAt_id' y).const_add 1
      convert hlin.rpow_const (p := -(b + c + e + 1)) (Or.inl (ne_of_gt h1y)) using 1; ring
    convert hd1.mul hd2 using 1
    · rfl
    · have hy1 : y ^ (b - 1) = y ^ (b - 2) * y := by
        rw [← Real.rpow_add_one (ne_of_gt hy)]; congr 1; ring
      have hy2 : y ^ (b - 1 - 1) = y ^ (b - 2) := by congr 1; ring
      have hw1 : (1 + y) ^ (-(b + c + e + 1)) = (1 + y) ^ (-(b + c + e + 2)) * (1 + y) := by
        rw [← Real.rpow_add_one (ne_of_gt h1y)]; congr 1; ring
      have hw2 : (1 + y) ^ (-(b + c + e + 1) - 1) = (1 + y) ^ (-(b + c + e + 2)) := by
        congr 1; ring
      rw [hy1, hy2, hw1, hw2]
      dsimp [γ]; ring
  have hmono : StrictMonoOn (profileG b c e) (Set.Icc 0 yStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 yStar) (hcont_g.mono fun y hy ↦ hy.1) ?_
    rw [interior_Icc]
    intro y hy
    rw [(hg_deriv y hy.1).deriv]
    have hlin_pos : 0 < (b - 1) - γ * y := by
      have : γ * y < γ * yStar := mul_lt_mul_of_pos_left hy.2 hγ_pos
      have hyS : γ * yStar = b - 1 := mul_div_cancel₀ _ (ne_of_gt hγ_pos)
      linarith
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hy.1 _)
      (Real.rpow_pos_of_pos (by linarith [hy.1]) _)) hlin_pos
  have hanti : StrictAntiOn (profileG b c e) (Set.Ici yStar) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici yStar)
      (hcont_g.mono fun y hy ↦ le_trans hyStar_nn hy) ?_
    rw [interior_Ici]
    intro y hy
    rw [mem_Ioi] at hy
    have hy_pos : 0 < y := lt_of_le_of_lt hyStar_nn hy
    rw [(hg_deriv y hy_pos).deriv]
    have hlin_neg : (b - 1) - γ * y < 0 := by
      have : γ * yStar < γ * y := mul_lt_mul_of_pos_left hy hγ_pos
      have hyS : γ * yStar = b - 1 := mul_div_cancel₀ _ (ne_of_gt hγ_pos)
      linarith
    exact mul_neg_of_pos_of_neg (mul_pos (Real.rpow_pos_of_pos hy_pos _)
      (Real.rpow_pos_of_pos (by linarith) _)) hlin_neg
  refine ⟨hyStar_nn, hyStar_pos_iff, hyStar_zero_iff, hg_yStar_pos, hmono, hanti, fun y hy hne ↦ ?_⟩
  rcases lt_trichotomy y yStar with hlt | rfl | hgt
  · exact hmono ⟨hy, hlt.le⟩ ⟨hyStar_nn, le_refl yStar⟩ hlt
  · exact absurd rfl hne
  · exact hanti (le_refl yStar) hgt.le hgt

private lemma mul_lt_mul_of_pos_left_nonneg {A₁ A₂ B₁ B₂ : ℝ}
    (hA₁ : 0 < A₁) (hB₁ : 0 < B₁) (hA₂ : 0 ≤ A₂) (hB₂ : 0 ≤ B₂)
    (hleA : A₂ ≤ A₁) (hleB : B₂ ≤ B₁) (hstrict : A₂ < A₁ ∨ B₂ < B₁) :
    A₂ * B₂ < A₁ * B₁ := by
  rcases eq_or_lt_of_le hA₂ with rfl | hA₂'
  · simp [mul_pos hA₁ hB₁]
  rcases eq_or_lt_of_le hB₂ with rfl | hB₂'
  · simp [mul_pos hA₁ hB₁]
  rcases hstrict with hA | hB
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hA hB₂') (mul_le_mul_of_nonneg_left hleB hA₁.le)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hleA hB₂'.le) (mul_lt_mul_of_pos_left hB hA₁)

/-- **Main Theorem Part 1a (Joint & Boundary Modes and Straight-Segment Descent for `n₁, n₂ ≥ 2`)**:
When `n₁, n₂ ≥ 2`, `bivariateFDensity` on `[0, ∞)²` has a unique mode `(F₁*, F₂*) ∈ [0, ∞)²`;
it is interior (`F₁* > 0 ∧ F₂* > 0`) iff `n₁ > 2 ∧ n₂ > 2`; the density decreases strictly along
every nonconstant straight segment emanating from `(F₁*, F₂*)` in `[0, ∞)²`; and when `n₁ = 2 < n₂`,
`(F₁*, F₂*) = (0, ν₂(n₂ - 2) / (n₂(ν₂ + 4)))`. -/
theorem bivariate_f_joint_and_boundary_modes {n₁ n₂ ν₁ ν₂ : ℝ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hν₁ : 0 < ν₁) (hν₂ : ν₁ ≤ ν₂) :
    ∃ F₁Star F₂Star : ℝ,
      0 ≤ F₁Star ∧ 0 ≤ F₂Star ∧
      ((0 < F₁Star ∧ 0 < F₂Star) ↔ (2 < n₁ ∧ 2 < n₂)) ∧
      (∀ F₁ F₂ : ℝ, (F₁, F₂) ≠ (F₁Star, F₂Star) →
        bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂ <
          bivariateFDensity n₁ n₂ ν₁ ν₂ F₁Star F₂Star) ∧
      (∀ F₁ F₂ : ℝ, 0 ≤ F₁ → 0 ≤ F₂ → (F₁, F₂) ≠ (F₁Star, F₂Star) →
        StrictAntiOn
          (fun t : ℝ ↦ bivariateFDensity n₁ n₂ ν₁ ν₂
            ((1 - t) * F₁Star + t * F₁) ((1 - t) * F₂Star + t * F₂))
          (Set.Icc 0 1)) ∧
      (n₁ = 2 ∧ 2 < n₂ →
        F₁Star = 0 ∧ F₂Star = ν₂ * (n₂ - 2) / (n₂ * (ν₂ + 4))) := by
  have hν₂_pos : 0 < ν₂ := lt_of_lt_of_le hν₁ hν₂
  have hn₁_pos : 0 < n₁ := by linarith
  have hn₂_pos : 0 < n₂ := by linarith
  set a := n₁ / 2
  set b := n₂ / 2
  set c := ν₁ / 2
  set e := (ν₂ - ν₁) / 2
  set U := a + c
  have ha : 1 ≤ a := by dsimp [a]; linarith
  have hb : 1 ≤ b := by dsimp [b]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  have he : 0 ≤ e := by dsimp [e]; linarith
  have hU : 0 < U := by dsimp [U]; linarith
  -- Obtain `yStar` and peak properties for `profileG b c e`.
  obtain ⟨hyStar_nn, hyStar_pos_iff, hyStar_zero_iff, hg_yStar_pos, hg_mono, hg_anti, hg_max⟩ :=
    profileG_peak hb hc he
  set yStar := (b - 1) / (c + e + 2)
  -- Obtain `zStar` and peak properties for `profileJ U e b (a - 1)`.
  have hzStar_exists :
      ∃ zStar : ℝ, 0 ≤ zStar ∧
        (0 < zStar ↔ 1 < a) ∧
        (zStar = 0 ↔ a = 1) ∧
        0 < profileJ U e b (a - 1) zStar ∧
        (∀ z ∈ Set.Icc 0 zStar, z > 0 ∨ a = 1 → 0 < profileJ U e b (a - 1) z) ∧
        StrictMonoOn (profileJ U e b (a - 1)) (Set.Icc 0 zStar) ∧
        StrictAntiOn (profileJ U e b (a - 1)) (Set.Ici zStar) ∧
        (∀ z ≥ 0, z ≠ zStar → profileJ U e b (a - 1) z < profileJ U e b (a - 1) zStar) := by
    rcases eq_or_lt_of_le ha with ha_eq | ha_gt
    · refine ⟨0, le_refl 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · constructor
        · intro h; exact absurd h (lt_irrefl 0)
        · intro h; linarith
      · constructor <;> intro _ <;> linarith
      · rw [← ha_eq, sub_self]
        unfold profileJ
        rw [Real.rpow_zero, one_mul, hypergeomKernel_zero hU he]
        exact zero_lt_one
      · intro z hz _
        rw [← ha_eq, sub_self]
        unfold profileJ
        rw [Real.rpow_zero, one_mul]
        exact hypergeomKernel_pos hU he (by linarith : 0 < b) (by linarith [hz.1])
      · intro u₁ hu₁ u₂ hu₂ hlt
        have h1 : u₁ = 0 := le_antisymm hu₁.2 hu₁.1
        have h2 : u₂ = 0 := le_antisymm hu₂.2 hu₂.1
        exact absurd (h1 ▸ h2 ▸ hlt) (lt_irrefl 0)
      · rw [← ha_eq, sub_self]
        exact strictAntiOn_profileJ_zero_Ici hU he (by linarith : 0 < b)
      · intro z hz hne
        rw [← ha_eq, sub_self]
        exact strictAntiOn_profileJ_zero_Ici hU he (by linarith : 0 < b)
          (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hz (lt_of_le_of_ne hz (Ne.symm hne))
    · have hs0 : 0 < a - 1 := by linarith
      have hsU : a - 1 < U := by dsimp [U]; linarith
      obtain ⟨zStar, hzStar_pos, _, _, _, _, hmonoJ, hantiJ⟩ :=
        profileJ_one_crossing hU he (by linarith : 0 < b) hs0 hsU
      refine ⟨zStar, hzStar_pos.le, ?_, ?_, ?_, ?_, hmonoJ, hantiJ, ?_⟩
      · constructor <;> intro _ <;> [exact ha_gt; exact hzStar_pos]
      · constructor
        · intro h; exact absurd h (ne_of_gt hzStar_pos)
        · intro h; linarith
      · exact mul_pos (Real.rpow_pos_of_pos hzStar_pos _)
          (hypergeomKernel_pos hU he (by linarith : 0 < b) (by linarith))
      · intro z _ hza
        rcases hza with hz_pos | ha1
        · exact mul_pos (Real.rpow_pos_of_pos hz_pos _)
            (hypergeomKernel_pos hU he (by linarith : 0 < b) (by linarith))
        · linarith
      · intro z hz hne
        rcases lt_trichotomy z zStar with hlt | rfl | hgt
        · exact hmonoJ ⟨hz, hlt.le⟩ ⟨hzStar_pos.le, le_refl zStar⟩ hlt
        · exact absurd rfl hne
        · exact hantiJ (le_refl zStar) hgt.le hgt
  obtain ⟨zStar, hzStar_nn, hzStar_pos_iff, hzStar_zero_iff, hJ_zStar_pos, _, hJ_mono, hJ_anti, hJ_max⟩ :=
    hzStar_exists
  let xStar : ℝ := (1 + yStar) * zStar
  have hxStar_nn : 0 ≤ xStar := mul_nonneg (by linarith) hzStar_nn
  let F₁Star : ℝ := ν₁ * xStar / n₁
  let F₂Star : ℝ := ν₂ * yStar / n₂
  have hF₁Star_nn : 0 ≤ F₁Star := div_nonneg (mul_nonneg hν₁.le hxStar_nn) hn₁_pos.le
  have hF₂Star_nn : 0 ≤ F₂Star := div_nonneg (mul_nonneg hν₂_pos.le hyStar_nn) hn₂_pos.le
  have hx_of_F₁Star : n₁ * F₁Star / ν₁ = xStar := by
    dsimp [F₁Star]; field_simp [ne_of_gt hn₁_pos, ne_of_gt hν₁]
  have hy_of_F₂Star : n₂ * F₂Star / ν₂ = yStar := by
    dsimp [F₂Star]; field_simp [ne_of_gt hn₂_pos, ne_of_gt hν₂_pos]
  have hz_of_Star : xStar / (1 + yStar) = zStar := by
    dsimp [xStar]; exact mul_div_cancel_left₀ zStar (by linarith)
  let κ : ℝ := (n₁ * n₂ / (ν₁ * ν₂)) * bivariateFNormConst n₁ n₂ ν₁ ν₂
  have hκ_pos : 0 < κ := mul_pos (div_pos (mul_pos hn₁_pos hn₂_pos) (mul_pos hν₁ hν₂_pos))
    (bivariateFNormConst_pos hn₁_pos hn₂_pos hν₁ hν₂)
  have hf_eq : ∀ F₁ F₂ : ℝ, 0 ≤ F₁ → 0 ≤ F₂ →
      bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂ =
        κ * (profileJ U e b (a - 1) ((n₁ * F₁ / ν₁) / (1 + n₂ * F₂ / ν₂)) *
          profileG b c e (n₂ * F₂ / ν₂)) := by
    intro F₁ F₂ hF₁ hF₂
    unfold bivariateFDensity
    rw [ite_eq_left ⟨hF₁, hF₂⟩]
    have hx : 0 ≤ n₁ * F₁ / ν₁ := div_nonneg (mul_nonneg hn₁_pos.le hF₁) hν₁.le
    have hy : 0 ≤ n₂ * F₂ / ν₂ := div_nonneg (mul_nonneg hn₂_pos.le hF₂) hν₂_pos.le
    have hfac := bivariateFDensityXY_factorization (n₁ := n₁) (n₂ := n₂) (ν₁ := ν₁) (ν₂ := ν₂) hx hy
    dsimp only at hfac
    rw [hfac]
    dsimp [κ, a, b, c, e, U]; ring
  have hf_Star_pos : 0 < bivariateFDensity n₁ n₂ ν₁ ν₂ F₁Star F₂Star := by
    rw [hf_eq F₁Star F₂Star hF₁Star_nn hF₂Star_nn, hx_of_F₁Star, hy_of_F₂Star, hz_of_Star]
    exact mul_pos hκ_pos (mul_pos hJ_zStar_pos hg_yStar_pos)
  -- Nonnegativity of `J_{a-1}` and `g` on `[0, ∞)` when `a, b ≥ 1`.
  have hJ_nn : ∀ z ≥ 0, 0 ≤ profileJ U e b (a - 1) z := by
    intro z hz
    unfold profileJ
    exact mul_nonneg (Real.rpow_nonneg hz _) (hypergeomKernel_pos hU he (by linarith) (by linarith)).le
  have hg_nn : ∀ y ≥ 0, 0 ≤ profileG b c e y := by
    intro y hy
    unfold profileG
    exact mul_nonneg (Real.rpow_nonneg hy _) (Real.rpow_nonneg (by linarith) _)
  refine ⟨F₁Star, F₂Star, hF₁Star_nn, hF₂Star_nn, ?_, ?_, ?_, ?_⟩
  · -- Interior iff `2 < n₁ ∧ 2 < n₂`.
    have h1 : 0 < F₁Star ↔ 2 < n₁ := by
      have hx_pos_iff : 0 < xStar ↔ 0 < zStar := by
        dsimp [xStar]; exact mul_pos_iff_of_pos_left (by linarith)
      have hF_pos_iff : 0 < F₁Star ↔ 0 < xStar := by
        dsimp [F₁Star]
        rw [div_pos_iff_of_pos_right hn₁_pos, mul_pos_iff_of_pos_left hν₁]
      rw [hF_pos_iff, hx_pos_iff, hzStar_pos_iff]
      dsimp [a]; constructor <;> intro h <;> linarith
    have h2 : 0 < F₂Star ↔ 2 < n₂ := by
      have hF_pos_iff : 0 < F₂Star ↔ 0 < yStar := by
        dsimp [F₂Star]
        rw [div_pos_iff_of_pos_right hn₂_pos, mul_pos_iff_of_pos_left hν₂_pos]
      rw [hF_pos_iff, hyStar_pos_iff]
      dsimp [b]; constructor <;> intro h <;> linarith
    rw [h1, h2]
  · -- Unique global maximizer across all `(F₁, F₂) ∈ ℝ²`.
    intro F₁ F₂ hne
    by_cases hF : 0 ≤ F₁ ∧ 0 ≤ F₂
    · rw [hf_eq F₁ F₂ hF.1 hF.2, hf_eq F₁Star F₂Star hF₁Star_nn hF₂Star_nn,
        hx_of_F₁Star, hy_of_F₂Star, hz_of_Star]
      set x := n₁ * F₁ / ν₁
      set y := n₂ * F₂ / ν₂
      set z := x / (1 + y)
      have hx_nn : 0 ≤ x := div_nonneg (mul_nonneg hn₁_pos.le hF.1) hν₁.le
      have hy_nn : 0 ≤ y := div_nonneg (mul_nonneg hn₂_pos.le hF.2) hν₂_pos.le
      have hz_nn : 0 ≤ z := div_nonneg hx_nn (by linarith)
      have hzy_ne : z ≠ zStar ∨ y ≠ yStar := by
        by_contra hboth
        push Not at hboth
        have hy_eq : y = yStar := hboth.2
        have hx_eq : x = xStar := by
          have : x / (1 + y) = zStar := hboth.1
          rw [hy_eq, div_eq_iff (by linarith : 1 + yStar ≠ 0)] at this
          dsimp [xStar]; linarith
        have hF₁_eq : F₁ = F₁Star := by
          have h1 : n₁ * F₁ / ν₁ = n₁ * F₁Star / ν₁ := hx_eq.trans hx_of_F₁Star.symm
          exact mul_left_cancel₀ (ne_of_gt hn₁_pos) ((div_left_inj' (ne_of_gt hν₁)).mp h1)
        have hF₂_eq : F₂ = F₂Star := by
          have h2 : n₂ * F₂ / ν₂ = n₂ * F₂Star / ν₂ := hy_eq.trans hy_of_F₂Star.symm
          exact mul_left_cancel₀ (ne_of_gt hn₂_pos) ((div_left_inj' (ne_of_gt hν₂_pos)).mp h2)
        exact hne (Prod.ext hF₁_eq hF₂_eq)
      have hleJ : profileJ U e b (a - 1) z ≤ profileJ U e b (a - 1) zStar := by
        by_cases h : z = zStar
        · rw [h]
        · exact (hJ_max z hz_nn h).le
      have hleg : profileG b c e y ≤ profileG b c e yStar := by
        by_cases h : y = yStar
        · rw [h]
        · exact (hg_max y hy_nn h).le
      have hstrict : profileJ U e b (a - 1) z < profileJ U e b (a - 1) zStar ∨
          profileG b c e y < profileG b c e yStar := by
        rcases hzy_ne with hz_ne | hy_ne
        · exact Or.inl (hJ_max z hz_nn hz_ne)
        · exact Or.inr (hg_max y hy_nn hy_ne)
      exact mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_left_nonneg hJ_zStar_pos hg_yStar_pos
          (hJ_nn z hz_nn) (hg_nn y hy_nn) hleJ hleg hstrict) hκ_pos
    · unfold bivariateFDensity
      rw [ite_eq_right hF]
      exact hf_Star_pos
  · -- Strict decrease along every nonconstant straight segment from `(F₁Star, F₂Star)` in `[0, ∞)²`.
    intro F₁ F₂ hF₁ hF₂ hne s hs t ht hst
    set x₁ := n₁ * F₁ / ν₁
    set y₁ := n₂ * F₂ / ν₂
    have hx₁_nn : 0 ≤ x₁ := div_nonneg (mul_nonneg hn₁_pos.le hF₁) hν₁.le
    have hy₁_nn : 0 ≤ y₁ := div_nonneg (mul_nonneg hn₂_pos.le hF₂) hν₂_pos.le
    have hxy_ne : x₁ ≠ xStar ∨ y₁ ≠ yStar := by
      by_contra hboth
      push Not at hboth
      have hF₁_eq : F₁ = F₁Star := by
        have h1 : n₁ * F₁ / ν₁ = n₁ * F₁Star / ν₁ := hboth.1.trans hx_of_F₁Star.symm
        exact mul_left_cancel₀ (ne_of_gt hn₁_pos) ((div_left_inj' (ne_of_gt hν₁)).mp h1)
      have hF₂_eq : F₂ = F₂Star := by
        have h2 : n₂ * F₂ / ν₂ = n₂ * F₂Star / ν₂ := hboth.2.trans hy_of_F₂Star.symm
        exact mul_left_cancel₀ (ne_of_gt hn₂_pos) ((div_left_inj' (ne_of_gt hν₂_pos)).mp h2)
      exact hne (Prod.ext hF₁_eq hF₂_eq)
    let Fs : ℝ × ℝ := ((1 - s) * F₁Star + s * F₁, (1 - s) * F₂Star + s * F₂)
    let Ft : ℝ × ℝ := ((1 - t) * F₁Star + t * F₁, (1 - t) * F₂Star + t * F₂)
    have hFs_nn : 0 ≤ Fs.1 ∧ 0 ≤ Fs.2 :=
      ⟨add_nonneg (mul_nonneg (by linarith [hs.2]) hF₁Star_nn) (mul_nonneg hs.1 hF₁),
       add_nonneg (mul_nonneg (by linarith [hs.2]) hF₂Star_nn) (mul_nonneg hs.1 hF₂)⟩
    have hFt_nn : 0 ≤ Ft.1 ∧ 0 ≤ Ft.2 :=
      ⟨add_nonneg (mul_nonneg (by linarith [ht.2]) hF₁Star_nn) (mul_nonneg ht.1 hF₁),
       add_nonneg (mul_nonneg (by linarith [ht.2]) hF₂Star_nn) (mul_nonneg ht.1 hF₂)⟩
    dsimp only
    rw [hf_eq Fs.1 Fs.2 hFs_nn.1 hFs_nn.2, hf_eq Ft.1 Ft.2 hFt_nn.1 hFt_nn.2]
    let xs : ℝ := (1 - s) * xStar + s * x₁
    let ys : ℝ := (1 - s) * yStar + s * y₁
    let xt : ℝ := (1 - t) * xStar + t * x₁
    let yt : ℝ := (1 - t) * yStar + t * y₁
    have hxs_eq : n₁ * Fs.1 / ν₁ = xs := by
      calc n₁ * Fs.1 / ν₁ = (1 - s) * (n₁ * F₁Star / ν₁) + s * x₁ := by dsimp [Fs, x₁]; ring
        _ = xs := by rw [hx_of_F₁Star]
    have hys_eq : n₂ * Fs.2 / ν₂ = ys := by
      calc n₂ * Fs.2 / ν₂ = (1 - s) * (n₂ * F₂Star / ν₂) + s * y₁ := by dsimp [Fs, y₁]; ring
        _ = ys := by rw [hy_of_F₂Star]
    have hxt_eq : n₁ * Ft.1 / ν₁ = xt := by
      calc n₁ * Ft.1 / ν₁ = (1 - t) * (n₁ * F₁Star / ν₁) + t * x₁ := by dsimp [Ft, x₁]; ring
        _ = xt := by rw [hx_of_F₁Star]
    have hyt_eq : n₂ * Ft.2 / ν₂ = yt := by
      calc n₂ * Ft.2 / ν₂ = (1 - t) * (n₂ * F₂Star / ν₂) + t * y₁ := by dsimp [Ft, y₁]; ring
        _ = yt := by rw [hy_of_F₂Star]
    rw [hxs_eq, hys_eq, hxt_eq, hyt_eq]
    have hxs_nn : 0 ≤ xs := add_nonneg (mul_nonneg (by linarith [hs.2]) hxStar_nn) (mul_nonneg hs.1 hx₁_nn)
    have hys_nn : 0 ≤ ys := add_nonneg (mul_nonneg (by linarith [hs.2]) hyStar_nn) (mul_nonneg hs.1 hy₁_nn)
    have hxt_nn : 0 ≤ xt := add_nonneg (mul_nonneg (by linarith [ht.2]) hxStar_nn) (mul_nonneg ht.1 hx₁_nn)
    have hyt_nn : 0 ≤ yt := add_nonneg (mul_nonneg (by linarith [ht.2]) hyStar_nn) (mul_nonneg ht.1 hy₁_nn)
    let zs : ℝ := xs / (1 + ys)
    let zt : ℝ := xt / (1 + yt)
    have hzs_nn : 0 ≤ zs := div_nonneg hxs_nn (by linarith)
    have hzt_nn : 0 ≤ zt := div_nonneg hxt_nn (by linarith)
    -- At `s < 1`, both `J_{a-1}(zs) > 0` and `g(ys) > 0`!
    have hs_lt_one : s < 1 := lt_of_lt_of_le hst ht.2
    have hJ_zs_pos : 0 < profileJ U e b (a - 1) zs := by
      rcases eq_or_lt_of_le ha with ha_eq | ha_gt
      · rw [← ha_eq, sub_self]
        unfold profileJ
        rw [Real.rpow_zero, one_mul]
        exact hypergeomKernel_pos hU he (by linarith : 0 < b) (by linarith)
      · have hzStar_pos : 0 < zStar := hzStar_pos_iff.mpr ha_gt
        have hxStar_pos : 0 < xStar := mul_pos (by linarith) hzStar_pos
        have hxs_pos : 0 < xs := by
          dsimp [xs]
          exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hxStar_pos) (mul_nonneg hs.1 hx₁_nn)
        have hzs_pos : 0 < zs := div_pos hxs_pos (by linarith)
        exact mul_pos (Real.rpow_pos_of_pos hzs_pos _)
          (hypergeomKernel_pos hU he (by linarith : 0 < b) (by linarith))
    have hg_ys_pos : 0 < profileG b c e ys := by
      rcases eq_or_lt_of_le hb with hb_eq | hb_gt
      · rw [← hb_eq]
        unfold profileG
        rw [sub_self, Real.rpow_zero, one_mul]
        exact Real.rpow_pos_of_pos (by linarith) _
      · have hyStar_pos : 0 < yStar := hyStar_pos_iff.mpr hb_gt
        have hys_pos : 0 < ys := by
          dsimp [ys]
          exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hyStar_pos) (mul_nonneg hs.1 hy₁_nn)
        exact mul_pos (Real.rpow_pos_of_pos hys_pos _) (Real.rpow_pos_of_pos (by linarith) _)
    -- Key fractional-linear identities for `z(u) - zStar` and `zt - zs`:
    have hz_diff_star : ∀ u : ℝ, 0 ≤ (1 - u) * yStar + u * y₁ →
        (((1 - u) * xStar + u * x₁) / (1 + ((1 - u) * yStar + u * y₁))) - zStar =
          u * ((x₁ - xStar) - zStar * (y₁ - yStar)) / (1 + ((1 - u) * yStar + u * y₁)) := by
      intro u hu
      have hden : 1 + ((1 - u) * yStar + u * y₁) ≠ 0 := by linarith
      field_simp [hden]
      dsimp [xStar]; ring
    have hzt_sub_zs :
        zt - zs = (t - s) * (1 + yStar) * ((x₁ - xStar) - zStar * (y₁ - yStar)) /
          ((1 + ys) * (1 + yt)) := by
      have hd1 : 1 + ys ≠ 0 := by linarith
      have hd2 : 1 + yt ≠ 0 := by linarith
      dsimp only [zs, zt]
      field_simp [hd1, hd2]
      dsimp [xs, xt, ys, yt, xStar]; ring
    set Δz := (x₁ - xStar) - zStar * (y₁ - yStar)
    set Δy := y₁ - yStar
    have hΔ_ne : Δz ≠ 0 ∨ Δy ≠ 0 := by
      by_contra h0
      push Not at h0
      have hy_eq : y₁ = yStar := by linarith [h0.2]
      have hx_eq : x₁ = xStar := by
        have : (x₁ - xStar) - zStar * 0 = 0 := by simpa [Δz, hy_eq] using h0.1
        linarith
      rcases hxy_ne with h | h <;> exact h (by assumption)
    -- Monotonicity of `J_{a-1}` along `z(u)` from `s` to `t`:
    have hJ_cmp : profileJ U e b (a - 1) zt ≤ profileJ U e b (a - 1) zs ∧
        (Δz ≠ 0 → profileJ U e b (a - 1) zt < profileJ U e b (a - 1) zs) := by
      rcases lt_trichotomy Δz 0 with hneg | hzero | hpos
      · have hzs_le : zs ≤ zStar := by
          have h := hz_diff_star s hys_nn
          change zs - zStar = s * Δz / (1 + ys) at h
          have hle : s * Δz / (1 + ys) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hs.1 hneg.le) (by linarith)
          linarith
        have hzt_lt_zs : zt < zs := by
          have hnum : (t - s) * (1 + yStar) * Δz < 0 :=
            mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) hneg
          have hdiv : (t - s) * (1 + yStar) * Δz / ((1 + ys) * (1 + yt)) < 0 :=
            div_neg_of_neg_of_pos hnum (mul_pos (by linarith) (by linarith))
          linarith [hzt_sub_zs]
        have hlt := hJ_mono ⟨hzt_nn, le_trans hzt_lt_zs.le hzs_le⟩ ⟨hzs_nn, hzs_le⟩ hzt_lt_zs
        exact ⟨hlt.le, fun _ ↦ hlt⟩
      · have heq : zt = zs := by
          have : zt - zs = 0 := by rw [hzt_sub_zs, hzero]; simp
          linarith
        rw [heq]
        exact ⟨le_rfl, fun h ↦ absurd hzero h⟩
      · have hzs_ge : zStar ≤ zs := by
          have h := hz_diff_star s hys_nn
          change zs - zStar = s * Δz / (1 + ys) at h
          have hge : 0 ≤ s * Δz / (1 + ys) :=
            div_nonneg (mul_nonneg hs.1 hpos.le) (by linarith)
          linarith
        have hzs_lt_zt : zs < zt := by
          have hnum : 0 < (t - s) * (1 + yStar) * Δz :=
            mul_pos (mul_pos (by linarith) (by linarith)) hpos
          have hdiv : 0 < (t - s) * (1 + yStar) * Δz / ((1 + ys) * (1 + yt)) :=
            div_pos hnum (mul_pos (by linarith) (by linarith))
          linarith [hzt_sub_zs]
        have hlt := hJ_anti hzs_ge (le_trans hzs_ge hzs_lt_zt.le) hzs_lt_zt
        exact ⟨hlt.le, fun _ ↦ hlt⟩
    -- Monotonicity of `g` along `y(u)` from `s` to `t`:
    have hg_cmp : profileG b c e yt ≤ profileG b c e ys ∧
        (Δy ≠ 0 → profileG b c e yt < profileG b c e ys) := by
      have hys_sub : ys - yStar = s * Δy := by dsimp [ys, Δy]; ring
      have hyt_sub_ys : yt - ys = (t - s) * Δy := by dsimp [ys, yt, Δy]; ring
      rcases lt_trichotomy Δy 0 with hneg | hzero | hpos
      · have hys_le : ys ≤ yStar := by
          have : s * Δy ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.1 hneg.le
          linarith
        have hyt_lt_ys : yt < ys := by
          have : (t - s) * Δy < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
          linarith
        have hlt := hg_mono ⟨hyt_nn, le_trans hyt_lt_ys.le hys_le⟩ ⟨hys_nn, hys_le⟩ hyt_lt_ys
        exact ⟨hlt.le, fun _ ↦ hlt⟩
      · have heq : yt = ys := by linarith [hyt_sub_ys, show (t - s) * Δy = 0 by rw [hzero, mul_zero]]
        rw [heq]
        exact ⟨le_rfl, fun h ↦ absurd hzero h⟩
      · have hys_ge : yStar ≤ ys := by
          have : 0 ≤ s * Δy := mul_nonneg hs.1 hpos.le
          linarith
        have hys_lt_yt : ys < yt := by
          have : 0 < (t - s) * Δy := mul_pos (by linarith) hpos
          linarith
        have hlt := hg_anti hys_ge (le_trans hys_ge hys_lt_yt.le) hys_lt_yt
        exact ⟨hlt.le, fun _ ↦ hlt⟩
    have hstrict : profileJ U e b (a - 1) zt < profileJ U e b (a - 1) zs ∨
        profileG b c e yt < profileG b c e ys := by
      rcases hΔ_ne with hz_ne | hy_ne
      · exact Or.inl (hJ_cmp.2 hz_ne)
      · exact Or.inr (hg_cmp.2 hy_ne)
    exact mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_left_nonneg hJ_zs_pos hg_ys_pos
        (hJ_nn zt hzt_nn) (hg_nn yt hyt_nn) hJ_cmp.1 hg_cmp.1 hstrict) hκ_pos
  · -- Explicit boundary mode formula when `n₁ = 2 < n₂`.
    rintro ⟨hn₁_eq, _⟩
    have ha_eq : a = 1 := by dsimp [a]; linarith
    have hz0 : zStar = 0 := hzStar_zero_iff.mpr ha_eq
    have hF₁0 : F₁Star = 0 := by dsimp [F₁Star, xStar]; rw [hz0]; simp
    have hF₂_val : F₂Star = ν₂ * (n₂ - 2) / (n₂ * (ν₂ + 4)) := by
      dsimp [F₂Star, yStar, b, c, e]
      have hden4 : ν₂ + 4 ≠ 0 := by linarith
      have hden_ce : ν₁ / 2 + (ν₂ - ν₁) / 2 + 2 = (ν₂ + 4) / 2 := by ring
      rw [hden_ce]
      field_simp [ne_of_gt hn₂_pos, hden4]
    exact ⟨hF₁0, hF₂_val⟩

private lemma tendsto_const_mul_rpow_nhdsGT_zero_atTop {C₀ r : ℝ} (hC₀ : 0 < C₀) (hr : r < 0) :
    Tendsto (fun t : ℝ ↦ C₀ * t ^ r) (𝓝[>] (0 : ℝ)) atTop := by
  have h1 : Tendsto (fun t : ℝ ↦ (t⁻¹) ^ (-r)) (𝓝[>] (0 : ℝ)) atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < -r)).comp tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun t : ℝ ↦ t ^ r) (𝓝[>] (0 : ℝ)) atTop := by
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Real.inv_rpow (mem_Ioi.mp ht).le,
      Real.rpow_neg (mem_Ioi.mp ht).le, inv_inv]
  exact h2.const_mul_atTop' hC₀

/-- **Main Theorem Part 1b (Axis Divergence & Absence of Finite Maximizer for `n₁ < 2` or `n₂ < 2`)**:
When `n₁ < 2`, `bivariateFDensity` diverges to `+∞` as `F₁ ↓ 0⁺` for every fixed `F₂ > 0`.
When `n₂ < 2`, `bivariateFDensity` diverges to `+∞` as `F₂ ↓ 0⁺` for every fixed `F₁ > 0`.
Consequently, whenever `n₁ < 2 ∨ n₂ < 2`, the density is unbounded above on `(0, ∞)²` and has
no finite-valued maximizer. -/
theorem bivariate_f_axis_divergence {n₁ n₂ ν₁ ν₂ : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hν₁ : 0 < ν₁) (hν₂ : ν₁ ≤ ν₂) :
    (n₁ < 2 → ∀ F₂ > 0,
      Tendsto (fun F₁ ↦ bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂) (𝓝[>] 0) atTop) ∧
    (n₂ < 2 → ∀ F₁ > 0,
      Tendsto (fun F₂ ↦ bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂) (𝓝[>] 0) atTop) ∧
    (n₁ < 2 ∨ n₂ < 2 →
      (∀ B : ℝ, ∃ F₁ > 0, ∃ F₂ > 0, B < bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂) ∧
      ¬ ∃ p : ℝ × ℝ, ∀ F₁ > 0, ∀ F₂ > 0,
        bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂ ≤ bivariateFDensity n₁ n₂ ν₁ ν₂ p.1 p.2) := by
  have hν₂_pos : 0 < ν₂ := lt_of_lt_of_le hν₁ hν₂
  set a := n₁ / 2
  set b := n₂ / 2
  set c := ν₁ / 2
  set e := (ν₂ - ν₁) / 2
  set U := a + c
  set M := U + e + b
  have hU : 0 < U := by dsimp [U, a, c]; linarith
  have he : 0 ≤ e := by dsimp [e]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hM : 0 < M := by dsimp [M, U, a, c, e, b]; linarith
  let κ : ℝ := (n₁ * n₂ / (ν₁ * ν₂)) * bivariateFNormConst n₁ n₂ ν₁ ν₂
  have hκ_pos : 0 < κ := mul_pos (div_pos (mul_pos hn₁ hn₂) (mul_pos hν₁ hν₂_pos))
    (bivariateFNormConst_pos hn₁ hn₂ hν₁ hν₂)
  -- Lower bound `hypergeomKernel U e b z ≥ (1 + z)^(-M)` for all `z ≥ 0`.
  have hh_lb : ∀ z ≥ 0, (1 + z) ^ (-M) ≤ hypergeomKernel U e b z := by
    intro z hz
    rcases eq_or_lt_of_le he with he0 | he_pos
    · unfold hypergeomKernel
      rw [ite_eq_left he0.symm]
      have hM0 : -M = -(U + b) := by dsimp [M]; rw [← he0]; ring
      rw [hM0]
    · unfold hypergeomKernel
      rw [ite_eq_right (ne_of_gt he_pos)]
      have hconst : (1 + z) ^ (-M) =
          ∫ t in Set.Ioo (0 : ℝ) 1, (1 + z) ^ (-M) * ProbabilityTheory.betaPDFReal U e t := by
        rw [MeasureTheory.integral_const_mul, integral_betaPDFReal_Ioo_eq_one hU he_pos, mul_one]
      rw [hconst]
      have hint_rhs : IntegrableOn
          (fun t ↦ (1 + z * t) ^ (-M) * ProbabilityTheory.betaPDFReal U e t) (Set.Ioo (0 : ℝ) 1) := by
        have h1 : IntegrableOn
            (fun t ↦ (ProbabilityTheory.beta U e)⁻¹ *
              ((t ^ 0 * (1 + z * t) ^ (-M)) * (t ^ (U - 1) * (1 - t) ^ (e - 1))))
            (Set.Ioo (0 : ℝ) 1) :=
          (integrableOn_betaAux hU he_pos 0 M (by linarith : -1 / 2 < z)).const_mul
            (ProbabilityTheory.beta U e)⁻¹
        refine h1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
        rw [betaPDFReal_eq_on_Ioo ht]; ring
      refine MeasureTheory.setIntegral_mono_on
        ((integrableOn_betaPDFReal_Ioo hU he_pos).const_mul _) hint_rhs measurableSet_Ioo
        fun t ht ↦ ?_
      have h1zt_pos : 0 < 1 + z * t := by nlinarith [ht.1]
      have h1zt_le : 1 + z * t ≤ 1 + z := by nlinarith [ht.2]
      have hrpow_ge : (1 + z) ^ (-M) ≤ (1 + z * t) ^ (-M) :=
        Real.rpow_le_rpow_of_nonpos h1zt_pos h1zt_le (by linarith)
      exact mul_le_mul_of_nonneg_right hrpow_ge
        (ProbabilityTheory.betaPDFReal_pos ht.1 ht.2 hU he_pos).le
  have hdiv1 : n₁ < 2 → ∀ F₂ > 0,
      Tendsto (fun F₁ ↦ bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂) (𝓝[>] 0) atTop := by
    intro hn₁_lt F₂ hF₂
    have ha_lt : a - 1 < 0 := by dsimp [a]; linarith
    set y := n₂ * F₂ / ν₂
    have hy_pos : 0 < y := div_pos (mul_pos hn₂ hF₂) hν₂_pos
    -- For `0 < F₁ ≤ ν₁ / n₁` (so `0 < x ≤ 1`), `1 + y + x ≤ 2 + y`, giving `C₀ * F₁^(a-1)` floor.
    let δ : ℝ := ν₁ / n₁
    have hδ_pos : 0 < δ := div_pos hν₁ hn₁
    let C₀ : ℝ := κ * (n₁ / ν₁) ^ (a - 1) * y ^ (b - 1) * (2 + y) ^ (-M)
    have hC₀_pos : 0 < C₀ := mul_pos (mul_pos (mul_pos hκ_pos
      (Real.rpow_pos_of_pos (div_pos hn₁ hν₁) _))
      (Real.rpow_pos_of_pos hy_pos _))
      (Real.rpow_pos_of_pos (by linarith) _)
    have htend_rpow : Tendsto (fun F₁ : ℝ ↦ C₀ * F₁ ^ (a - 1)) (𝓝[>] 0) atTop :=
      tendsto_const_mul_rpow_nhdsGT_zero_atTop hC₀_pos ha_lt
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_ htend_rpow
    have hev : Set.Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ_pos
    filter_upwards [hev] with F₁ hF₁
    set x := n₁ * F₁ / ν₁
    have hx_pos : 0 < x := div_pos (mul_pos hn₁ hF₁.1) hν₁
    have hx_le_one : x ≤ 1 := by
      dsimp [x, δ] at hF₁ ⊢
      rw [div_le_one hν₁]
      have : F₁ < ν₁ / n₁ := hF₁.2
      rw [lt_div_iff₀' hn₁] at this
      exact this.le
    unfold bivariateFDensity
    rw [ite_eq_left ⟨hF₁.1.le, hF₂.le⟩]
    have hker := bivariateFDensityXY_eq_kernel (n₁ := n₁) (n₂ := n₂) (ν₁ := ν₁) (ν₂ := ν₂) hx_pos.le hy_pos.le
    dsimp only at hker
    rw [hker]
    have hz_nn : 0 ≤ x / (1 + y) := div_nonneg hx_pos.le (by linarith)
    have hh_ge := hh_lb (x / (1 + y)) hz_nn
    have hw_comb : (1 + y) ^ (-M) * (1 + x / (1 + y)) ^ (-M) = (1 + y + x) ^ (-M) := by
      rw [← Real.mul_rpow (by linarith) (by linarith)]
      congr 1; field_simp [ne_of_gt (by linarith : 0 < 1 + y)]
    have h1yx_ge : (2 + y) ^ (-M) ≤ (1 + y + x) ^ (-M) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    have hx_pow : x ^ (a - 1) = (n₁ / ν₁) ^ (a - 1) * F₁ ^ (a - 1) := by
      have hx_eq : x = (n₁ / ν₁) * F₁ := by dsimp [x]; ring
      rw [hx_eq, Real.mul_rpow (div_nonneg hn₁.le hν₁.le) hF₁.1.le]
    change C₀ * F₁ ^ (a - 1) ≤
      (n₁ * n₂ / (ν₁ * ν₂)) *
        (bivariateFNormConst n₁ n₂ ν₁ ν₂ * x ^ (a - 1) * y ^ (b - 1) *
          (1 + y) ^ (-M) * hypergeomKernel U e b (x / (1 + y)))
    calc C₀ * F₁ ^ (a - 1)
        = κ * ((n₁ / ν₁) ^ (a - 1) * F₁ ^ (a - 1)) * y ^ (b - 1) * (2 + y) ^ (-M) := by
          dsimp [C₀]; ring
      _ = κ * x ^ (a - 1) * y ^ (b - 1) * (2 + y) ^ (-M) := by rw [← hx_pow]
      _ ≤ κ * x ^ (a - 1) * y ^ (b - 1) * (1 + y + x) ^ (-M) :=
          mul_le_mul_of_nonneg_left h1yx_ge
            (mul_nonneg (mul_nonneg hκ_pos.le (Real.rpow_nonneg hx_pos.le _))
              (Real.rpow_nonneg hy_pos.le _))
      _ = κ * x ^ (a - 1) * y ^ (b - 1) * (1 + y) ^ (-M) * (1 + x / (1 + y)) ^ (-M) := by
          rw [← hw_comb]; ring
      _ ≤ κ * x ^ (a - 1) * y ^ (b - 1) * (1 + y) ^ (-M) * hypergeomKernel U e b (x / (1 + y)) :=
          mul_le_mul_of_nonneg_left hh_ge
            (mul_nonneg (mul_nonneg (mul_nonneg hκ_pos.le (Real.rpow_nonneg hx_pos.le _))
              (Real.rpow_nonneg hy_pos.le _)) (Real.rpow_nonneg (by linarith) _))
      _ = (n₁ * n₂ / (ν₁ * ν₂)) *
          (bivariateFNormConst n₁ n₂ ν₁ ν₂ * x ^ (a - 1) * y ^ (b - 1) *
            (1 + y) ^ (-M) * hypergeomKernel U e b (x / (1 + y))) := by dsimp [κ]; ring
  have hdiv2 : n₂ < 2 → ∀ F₁ > 0,
      Tendsto (fun F₂ ↦ bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂) (𝓝[>] 0) atTop := by
    intro hn₂_lt F₁ hF₁
    have hb_lt : b - 1 < 0 := by dsimp [b]; linarith
    set x := n₁ * F₁ / ν₁
    have hx_pos : 0 < x := div_pos (mul_pos hn₁ hF₁) hν₁
    let δ : ℝ := ν₂ / n₂
    have hδ_pos : 0 < δ := div_pos hν₂_pos hn₂
    let C₀ : ℝ := κ * x ^ (a - 1) * (n₂ / ν₂) ^ (b - 1) * (2 + x) ^ (-M)
    have hC₀_pos : 0 < C₀ := mul_pos (mul_pos (mul_pos hκ_pos
      (Real.rpow_pos_of_pos hx_pos _))
      (Real.rpow_pos_of_pos (div_pos hn₂ hν₂_pos) _))
      (Real.rpow_pos_of_pos (by linarith) _)
    have htend_rpow : Tendsto (fun F₂ : ℝ ↦ C₀ * F₂ ^ (b - 1)) (𝓝[>] 0) atTop :=
      tendsto_const_mul_rpow_nhdsGT_zero_atTop hC₀_pos hb_lt
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_ htend_rpow
    have hev : Set.Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ_pos
    filter_upwards [hev] with F₂ hF₂
    set y := n₂ * F₂ / ν₂
    have hy_pos : 0 < y := div_pos (mul_pos hn₂ hF₂.1) hν₂_pos
    have hy_le_one : y ≤ 1 := by
      dsimp [y, δ] at hF₂ ⊢
      rw [div_le_one hν₂_pos]
      have : F₂ < ν₂ / n₂ := hF₂.2
      rw [lt_div_iff₀' hn₂] at this
      exact this.le
    unfold bivariateFDensity
    rw [ite_eq_left ⟨hF₁.le, hF₂.1.le⟩]
    have hker := bivariateFDensityXY_eq_kernel (n₁ := n₁) (n₂ := n₂) (ν₁ := ν₁) (ν₂ := ν₂) hx_pos.le hy_pos.le
    dsimp only at hker
    rw [hker]
    have hz_nn : 0 ≤ x / (1 + y) := div_nonneg hx_pos.le (by linarith)
    have hh_ge := hh_lb (x / (1 + y)) hz_nn
    have hw_comb : (1 + y) ^ (-M) * (1 + x / (1 + y)) ^ (-M) = (1 + y + x) ^ (-M) := by
      rw [← Real.mul_rpow (by linarith) (by linarith)]
      congr 1; field_simp [ne_of_gt (by linarith : 0 < 1 + y)]
    have h1yx_ge : (2 + x) ^ (-M) ≤ (1 + y + x) ^ (-M) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    have hy_pow : y ^ (b - 1) = (n₂ / ν₂) ^ (b - 1) * F₂ ^ (b - 1) := by
      have hy_eq : y = (n₂ / ν₂) * F₂ := by dsimp [y]; ring
      rw [hy_eq, Real.mul_rpow (div_nonneg hn₂.le hν₂_pos.le) hF₂.1.le]
    change C₀ * F₂ ^ (b - 1) ≤
      (n₁ * n₂ / (ν₁ * ν₂)) *
        (bivariateFNormConst n₁ n₂ ν₁ ν₂ * x ^ (a - 1) * y ^ (b - 1) *
          (1 + y) ^ (-M) * hypergeomKernel U e b (x / (1 + y)))
    calc C₀ * F₂ ^ (b - 1)
        = κ * x ^ (a - 1) * ((n₂ / ν₂) ^ (b - 1) * F₂ ^ (b - 1)) * (2 + x) ^ (-M) := by
          dsimp [C₀]; ring
      _ = κ * x ^ (a - 1) * y ^ (b - 1) * (2 + x) ^ (-M) := by rw [← hy_pow]
      _ ≤ κ * x ^ (a - 1) * y ^ (b - 1) * (1 + y + x) ^ (-M) :=
          mul_le_mul_of_nonneg_left h1yx_ge
            (mul_nonneg (mul_nonneg hκ_pos.le (Real.rpow_nonneg hx_pos.le _))
              (Real.rpow_nonneg hy_pos.le _))
      _ = κ * x ^ (a - 1) * y ^ (b - 1) * (1 + y) ^ (-M) * (1 + x / (1 + y)) ^ (-M) := by
          rw [← hw_comb]; ring
      _ ≤ κ * x ^ (a - 1) * y ^ (b - 1) * (1 + y) ^ (-M) * hypergeomKernel U e b (x / (1 + y)) :=
          mul_le_mul_of_nonneg_left hh_ge
            (mul_nonneg (mul_nonneg (mul_nonneg hκ_pos.le (Real.rpow_nonneg hx_pos.le _))
              (Real.rpow_nonneg hy_pos.le _)) (Real.rpow_nonneg (by linarith) _))
      _ = (n₁ * n₂ / (ν₁ * ν₂)) *
          (bivariateFNormConst n₁ n₂ ν₁ ν₂ * x ^ (a - 1) * y ^ (b - 1) *
            (1 + y) ^ (-M) * hypergeomKernel U e b (x / (1 + y))) := by dsimp [κ]; ring
  refine ⟨hdiv1, hdiv2, fun hlt ↦ ?_⟩
  have hunb : ∀ B : ℝ, ∃ F₁ > 0, ∃ F₂ > 0, B < bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂ := by
    intro B
    rcases hlt with h1 | h2
    · have ht := hdiv1 h1 1 zero_lt_one
      have hev : ∀ᶠ F₁ in 𝓝[>] (0 : ℝ), B < bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ 1 :=
        ht.eventually (eventually_gt_atTop B)
      have hmem : ∀ᶠ F₁ in 𝓝[>] (0 : ℝ), 0 < F₁ := eventually_nhdsWithin_of_forall fun _ h ↦ h
      obtain ⟨F₁, hB, hF₁⟩ := (hev.and hmem).exists
      exact ⟨F₁, hF₁, 1, zero_lt_one, hB⟩
    · have ht := hdiv2 h2 1 zero_lt_one
      have hev : ∀ᶠ F₂ in 𝓝[>] (0 : ℝ), B < bivariateFDensity n₁ n₂ ν₁ ν₂ 1 F₂ :=
        ht.eventually (eventually_gt_atTop B)
      have hmem : ∀ᶠ F₂ in 𝓝[>] (0 : ℝ), 0 < F₂ := eventually_nhdsWithin_of_forall fun _ h ↦ h
      obtain ⟨F₂, hB, hF₂⟩ := (hev.and hmem).exists
      exact ⟨1, zero_lt_one, F₂, hF₂, hB⟩
  refine ⟨hunb, ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨F₁, hF₁, F₂, hF₂, hgt⟩ := hunb (bivariateFDensity n₁ n₂ ν₁ ν₂ p.1 p.2)
  exact absurd (hp F₁ hF₁ F₂ hF₂) (not_le.mpr hgt)

/-! ## Section 6: Sharp `TP₂` Boundary (Main Theorem Part 3) -/

/-- Elasticity `R(z) = -z h'(z) / h(z)` of the hypergeometric kernel on `(-1/2, ∞)`. -/
noncomputable def kernelElasticity (U e b z : ℝ) : ℝ :=
  -(z * hypergeomKernelDeriv1 U e b z) / hypergeomKernel U e b z

/-- Explicit derivative `R'(z)` of `kernelElasticity` on `(-1/2, ∞)`. -/
noncomputable def kernelElasticityDeriv (U e b z : ℝ) : ℝ :=
  -(((hypergeomKernelDeriv1 U e b z + z * hypergeomKernelDeriv2 U e b z) *
      hypergeomKernel U e b z -
    (z * hypergeomKernelDeriv1 U e b z) * hypergeomKernelDeriv1 U e b z) /
    (hypergeomKernel U e b z) ^ 2)

lemma hasDerivAt_kernelElasticity {U e b z : ℝ}
    (hU : 0 < U) (he : 0 ≤ e) (hb : 0 < b) (hz : -1 / 2 < z) :
    HasDerivAt (kernelElasticity U e b) (kernelElasticityDeriv U e b z) z := by
  have hh_pos : 0 < hypergeomKernel U e b z := hypergeomKernel_pos hU he hb hz
  have hnum : HasDerivAt (fun w : ℝ ↦ w * hypergeomKernelDeriv1 U e b w)
      (1 * hypergeomKernelDeriv1 U e b z + z * hypergeomKernelDeriv2 U e b z) z :=
    (hasDerivAt_id' z).mul (hasDerivAt_hypergeomKernelDeriv1 hU he hz)
  have hquot := (hnum.div (hasDerivAt_hypergeomKernel hU he hz) (ne_of_gt hh_pos)).neg
  convert hquot using 1
  · ext w; unfold kernelElasticity; dsimp; ring
  · unfold kernelElasticityDeriv; ring

lemma continuousOn_kernelElasticityDeriv {U e b : ℝ}
    (hU : 0 < U) (he : 0 ≤ e) (hb : 0 < b) :
    ContinuousOn (kernelElasticityDeriv U e b) (Set.Ioi (-1 / 2)) := by
  intro z hz
  rw [mem_Ioi] at hz
  have hh_pos : 0 < hypergeomKernel U e b z := hypergeomKernel_pos hU he hb hz
  have hc0 : ContinuousAt (hypergeomKernel U e b) z :=
    (hasDerivAt_hypergeomKernel hU he hz).continuousAt
  have hc1 : ContinuousAt (hypergeomKernelDeriv1 U e b) z :=
    (hasDerivAt_hypergeomKernelDeriv1 hU he hz).continuousAt
  have hc2 : ContinuousWithinAt (hypergeomKernelDeriv2 U e b) (Set.Ioi (-1 / 2)) z :=
    continuousOn_hypergeomKernelDeriv2 hU he z hz
  unfold kernelElasticityDeriv
  refine (ContinuousWithinAt.div
    (((hc1.continuousWithinAt.add (continuousWithinAt_id.mul hc2)).mul hc0.continuousWithinAt).sub
      ((continuousWithinAt_id.mul hc1.continuousWithinAt).mul hc1.continuousWithinAt))
    (hc0.continuousWithinAt.pow 2)
    (pow_ne_zero 2 (ne_of_gt hh_pos))).neg

/-- Exact mixed logarithmic partial derivative identity on the open positive quadrant `(0, ∞)²`:
`∂_{F₁} (∂_{F₂} log f_F(F₁, F₂)) = (n₁ n₂ / (ν₁ ν₂ (1 + n₂ F₂ / ν₂)²)) * R'((n₁ F₁ / ν₁) / (1 + n₂ F₂ / ν₂))`. -/
theorem mixed_log_deriv_bivariateFDensity {n₁ n₂ ν₁ ν₂ F₁ F₂ : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hν₁ : 0 < ν₁) (hν₂ : ν₁ ≤ ν₂)
    (hF₁ : 0 < F₁) (hF₂ : 0 < F₂) :
    let a := n₁ / 2
    let b := n₂ / 2
    let c := ν₁ / 2
    let e := (ν₂ - ν₁) / 2
    let U := a + c
    deriv (fun u₁ ↦ deriv (fun u₂ ↦ Real.log (bivariateFDensity n₁ n₂ ν₁ ν₂ u₁ u₂)) F₂) F₁ =
      (n₁ * n₂ / (ν₁ * ν₂ * (1 + n₂ * F₂ / ν₂) ^ 2)) *
        kernelElasticityDeriv U e b ((n₁ * F₁ / ν₁) / (1 + n₂ * F₂ / ν₂)) := by
  dsimp only
  have hν₂_pos : 0 < ν₂ := lt_of_lt_of_le hν₁ hν₂
  set a := n₁ / 2
  set b := n₂ / 2
  set c := ν₁ / 2
  set e := (ν₂ - ν₁) / 2
  set U := a + c
  set M := U + e + b
  have hU : 0 < U := by dsimp [U, a, c]; linarith
  have he : 0 ≤ e := by dsimp [e]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  let s₁ : ℝ := n₁ / ν₁
  let s₂ : ℝ := n₂ / ν₂
  have hs₁_pos : 0 < s₁ := div_pos hn₁ hν₁
  have hs₂_pos : 0 < s₂ := div_pos hn₂ hν₂_pos
  let κ : ℝ := (n₁ * n₂ / (ν₁ * ν₂)) * bivariateFNormConst n₁ n₂ ν₁ ν₂
  have hκ_pos : 0 < κ := mul_pos (div_pos (mul_pos hn₁ hn₂) (mul_pos hν₁ hν₂_pos))
    (bivariateFNormConst_pos hn₁ hn₂ hν₁ hν₂)
  -- Step 1: Compute the inner `u₂`-derivative at `F₂` for every `u₁ > 0`.
  let β_log : ℝ → ℝ := fun u₂ ↦ Real.log ((s₂ * u₂) ^ (b - 1) * (1 + s₂ * u₂) ^ (-M))
  have hβ_diff : DifferentiableAt ℝ β_log F₂ := by
    have hy : 0 < s₂ * F₂ := mul_pos hs₂_pos hF₂
    have hd1 : DifferentiableAt ℝ (fun u₂ : ℝ ↦ (s₂ * u₂) ^ (b - 1)) F₂ :=
      ((differentiableAt_id.const_mul s₂).rpow_const (Or.inl (ne_of_gt hy)))
    have hd2 : DifferentiableAt ℝ (fun u₂ : ℝ ↦ (1 + s₂ * u₂) ^ (-M)) F₂ :=
      (((differentiableAt_id.const_mul s₂).const_add 1).rpow_const (Or.inl (by linarith)))
    exact (hd1.mul hd2).log (ne_of_gt (mul_pos (Real.rpow_pos_of_pos hy _)
      (Real.rpow_pos_of_pos (by linarith) _)))
  have hinner : ∀ u₁ > 0,
      deriv (fun u₂ ↦ Real.log (bivariateFDensity n₁ n₂ ν₁ ν₂ u₁ u₂)) F₂ =
        deriv β_log F₂ + (s₂ / (1 + s₂ * F₂)) *
          kernelElasticity U e b ((s₁ * u₁) / (1 + s₂ * F₂)) := by
    intro u₁ hu₁
    have hx₁ : 0 < s₁ * u₁ := mul_pos hs₁_pos hu₁
    have hα_pos : 0 < κ * (s₁ * u₁) ^ (a - 1) :=
      mul_pos hκ_pos (Real.rpow_pos_of_pos hx₁ _)
    have hev : (fun u₂ ↦ Real.log (bivariateFDensity n₁ n₂ ν₁ ν₂ u₁ u₂)) =ᶠ[𝓝 F₂]
        fun u₂ ↦ Real.log (κ * (s₁ * u₁) ^ (a - 1)) + β_log u₂ +
          Real.log (hypergeomKernel U e b ((s₁ * u₁) / (1 + s₂ * u₂))) := by
      filter_upwards [Ioi_mem_nhds hF₂] with u₂ hu₂
      rw [mem_Ioi] at hu₂
      have hy₂ : 0 < s₂ * u₂ := mul_pos hs₂_pos hu₂
      have hβ_pos : 0 < (s₂ * u₂) ^ (b - 1) * (1 + s₂ * u₂) ^ (-M) :=
        mul_pos (Real.rpow_pos_of_pos hy₂ _) (Real.rpow_pos_of_pos (by linarith) _)
      have hz₂ : -1 / 2 < (s₁ * u₁) / (1 + s₂ * u₂) := by
        have : 0 < (s₁ * u₁) / (1 + s₂ * u₂) := div_pos hx₁ (by linarith)
        linarith
      have hh_pos : 0 < hypergeomKernel U e b ((s₁ * u₁) / (1 + s₂ * u₂)) :=
        hypergeomKernel_pos hU he hb hz₂
      have hf_eq : bivariateFDensity n₁ n₂ ν₁ ν₂ u₁ u₂ =
          (κ * (s₁ * u₁) ^ (a - 1)) * ((s₂ * u₂) ^ (b - 1) * (1 + s₂ * u₂) ^ (-M)) *
            hypergeomKernel U e b ((s₁ * u₁) / (1 + s₂ * u₂)) := by
        unfold bivariateFDensity
        rw [ite_eq_left ⟨hu₁.le, hu₂.le⟩]
        have hx_eq : n₁ * u₁ / ν₁ = s₁ * u₁ := by dsimp [s₁]; ring
        have hy_eq : n₂ * u₂ / ν₂ = s₂ * u₂ := by dsimp [s₂]; ring
        rw [hx_eq, hy_eq]
        have hker := bivariateFDensityXY_eq_kernel (n₁ := n₁) (n₂ := n₂) (ν₁ := ν₁) (ν₂ := ν₂)
          hx₁.le hy₂.le
        dsimp only at hker
        rw [hker]
        dsimp [κ, a, b, c, e, U, M]; ring
      rw [hf_eq, Real.log_mul (ne_of_gt (mul_pos hα_pos hβ_pos)) (ne_of_gt hh_pos),
        Real.log_mul (ne_of_gt hα_pos) (ne_of_gt hβ_pos)]
    rw [hev.deriv_eq]
    have hw_pos : 0 < 1 + s₂ * F₂ := by linarith [mul_pos hs₂_pos hF₂]
    set z₁ := (s₁ * u₁) / (1 + s₂ * F₂)
    have hz₁_gt : -1 / 2 < z₁ := lt_trans (by norm_num) (div_pos hx₁ hw_pos)
    have hd_arg : HasDerivAt (fun u₂ : ℝ ↦ (s₁ * u₁) / (1 + s₂ * u₂))
        (-(s₁ * u₁ * s₂) / (1 + s₂ * F₂) ^ 2) F₂ := by
      have hd_den : HasDerivAt (fun u₂ : ℝ ↦ 1 + s₂ * u₂) s₂ F₂ := by
        simpa using ((hasDerivAt_id' F₂).const_mul s₂).const_add 1
      convert (hasDerivAt_const F₂ (s₁ * u₁)).div hd_den (ne_of_gt hw_pos) using 1
      ring
    have hh_pos : 0 < hypergeomKernel U e b z₁ := hypergeomKernel_pos hU he hb hz₁_gt
    have hd_h : HasDerivAt (fun u₂ : ℝ ↦ hypergeomKernel U e b ((s₁ * u₁) / (1 + s₂ * u₂)))
        (hypergeomKernelDeriv1 U e b z₁ * (-(s₁ * u₁ * s₂) / (1 + s₂ * F₂) ^ 2)) F₂ := by
      have h1 := hasDerivAt_hypergeomKernel (U := U) (e := e) (b := b) (z := z₁) hU he hz₁_gt
      exact HasDerivAt.comp F₂ h1 hd_arg
    have hd_log_h : HasDerivAt
        (fun u₂ : ℝ ↦ Real.log (hypergeomKernel U e b ((s₁ * u₁) / (1 + s₂ * u₂))))
        ((s₂ / (1 + s₂ * F₂)) * kernelElasticity U e b z₁) F₂ := by
      convert hd_h.log (ne_of_gt hh_pos) using 1
      unfold kernelElasticity
      dsimp [z₁]
      field_simp [ne_of_gt hw_pos, ne_of_gt hh_pos]
    have hd_total : HasDerivAt
        (fun u₂ : ℝ ↦ Real.log (κ * (s₁ * u₁) ^ (a - 1)) + β_log u₂ +
          Real.log (hypergeomKernel U e b ((s₁ * u₁) / (1 + s₂ * u₂))))
        (0 + deriv β_log F₂ + (s₂ / (1 + s₂ * F₂)) * kernelElasticity U e b z₁) F₂ :=
      ((hasDerivAt_const F₂ _).add hβ_diff.hasDerivAt).add hd_log_h
    rw [hd_total.deriv, zero_add]
  -- Step 2: Differentiate the inner derivative with respect to `u₁` at `F₁`.
  have hev_outer : (fun u₁ ↦ deriv (fun u₂ ↦ Real.log (bivariateFDensity n₁ n₂ ν₁ ν₂ u₁ u₂)) F₂) =ᶠ[𝓝 F₁]
      fun u₁ ↦ deriv β_log F₂ + (s₂ / (1 + s₂ * F₂)) *
        kernelElasticity U e b ((s₁ * u₁) / (1 + s₂ * F₂)) := by
    filter_upwards [Ioi_mem_nhds hF₁] with u₁ hu₁
    exact hinner u₁ hu₁
  rw [hev_outer.deriv_eq]
  have hw_pos : 0 < 1 + s₂ * F₂ := by linarith [mul_pos hs₂_pos hF₂]
  set z₀ := (s₁ * F₁) / (1 + s₂ * F₂)
  have hz₀_gt : -1 / 2 < z₀ := lt_trans (by norm_num) (div_pos (mul_pos hs₁_pos hF₁) hw_pos)
  have hd_lin : HasDerivAt (fun u₁ : ℝ ↦ (s₁ * u₁) / (1 + s₂ * F₂)) (s₁ / (1 + s₂ * F₂)) F₁ := by
    convert ((hasDerivAt_id' F₁).const_mul s₁).div_const (1 + s₂ * F₂) using 1; ring
  have hd_R : HasDerivAt (fun u₁ : ℝ ↦ kernelElasticity U e b ((s₁ * u₁) / (1 + s₂ * F₂)))
      (kernelElasticityDeriv U e b z₀ * (s₁ / (1 + s₂ * F₂))) F₁ := by
    have h1 := hasDerivAt_kernelElasticity (U := U) (e := e) (b := b) (z := z₀) hU he hb hz₀_gt
    exact HasDerivAt.comp F₁ h1 hd_lin
  have hd_outer : HasDerivAt
      (fun u₁ : ℝ ↦ deriv β_log F₂ + (s₂ / (1 + s₂ * F₂)) *
        kernelElasticity U e b ((s₁ * u₁) / (1 + s₂ * F₂)))
      (0 + (s₂ / (1 + s₂ * F₂)) * (kernelElasticityDeriv U e b z₀ * (s₁ / (1 + s₂ * F₂)))) F₁ :=
    (hasDerivAt_const F₁ _).add (hd_R.const_mul _)
  rw [hd_outer.deriv, zero_add]
  have hz₀_eq : z₀ = (n₁ * F₁ / ν₁) / (1 + n₂ * F₂ / ν₂) := by
    dsimp [z₀, s₁, s₂]; ring_nf
  rw [hz₀_eq]
  have hs₂_eq : s₂ * F₂ = n₂ * F₂ / ν₂ := by dsimp [s₂]; ring
  rw [hs₂_eq]
  dsimp [s₁, s₂]
  field_simp [ne_of_gt hν₁, ne_of_gt hν₂_pos, ne_of_gt (by linarith [div_pos (mul_pos hn₂ hF₂) hν₂_pos] : 0 < 1 + n₂ * F₂ / ν₂)]

/-- Relation between `2 × 2` rectangle determinants of `bivariateFDensity` and monotonicity of
`kernelElasticity` on `[z_min, z_max]`. -/
lemma rectangle_det_pos_of_elasticityDeriv_pos {n₁ n₂ ν₁ ν₂ : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hν₁ : 0 < ν₁) (hν₂ : ν₁ ≤ ν₂)
    (hR' : ∀ z > 0, 0 < kernelElasticityDeriv (n₁ / 2 + ν₁ / 2) ((ν₂ - ν₁) / 2) (n₂ / 2) z)
    {F₁ F₁' F₂ F₂' : ℝ} (hF₁ : 0 < F₁) (hF₁' : F₁ < F₁') (hF₂ : 0 < F₂) (hF₂' : F₂ < F₂') :
    0 < bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂ * bivariateFDensity n₁ n₂ ν₁ ν₂ F₁' F₂' -
      bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂' * bivariateFDensity n₁ n₂ ν₁ ν₂ F₁' F₂ := by
  have hν₂_pos : 0 < ν₂ := lt_of_lt_of_le hν₁ hν₂
  set a := n₁ / 2
  set b := n₂ / 2
  set c := ν₁ / 2
  set e := (ν₂ - ν₁) / 2
  set U := a + c
  set M := U + e + b
  have hU : 0 < U := by dsimp [U, a, c]; linarith
  have he : 0 ≤ e := by dsimp [e]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  -- Strict monotonicity of `R` on `(0, ∞)`.
  have hR_mono : StrictMonoOn (kernelElasticity U e b) (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun z hz ↦ (hasDerivAt_kernelElasticity hU he hb
        (lt_trans (by norm_num) (mem_Ioi.mp hz))).continuousAt.continuousWithinAt) ?_
    rw [interior_Ioi]
    intro z hz
    rw [mem_Ioi] at hz
    rw [(hasDerivAt_kernelElasticity hU he hb (lt_trans (by norm_num) hz)).deriv]
    exact hR' z hz
  set x₁ := n₁ * F₁ / ν₁
  set x₂ := n₁ * F₁' / ν₁
  set y₁ := n₂ * F₂ / ν₂
  set y₂ := n₂ * F₂' / ν₂
  have hx₁ : 0 < x₁ := div_pos (mul_pos hn₁ hF₁) hν₁
  have hx₁₂ : x₁ < x₂ := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hF₁' hn₁) hν₁
  have hy₁ : 0 < y₁ := div_pos (mul_pos hn₂ hF₂) hν₂_pos
  have hy₁₂ : y₁ < y₂ := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hF₂' hn₂) hν₂_pos
  have hx₂ : 0 < x₂ := lt_trans hx₁ hx₁₂
  have hy₂ : 0 < y₂ := lt_trans hy₁ hy₁₂
  -- Quotient `q(x) = h(x / (1 + y₂)) / h(x / (1 + y₁))` strictly increases on `(0, ∞)`.
  let q : ℝ → ℝ := fun x ↦
    hypergeomKernel U e b (x / (1 + y₂)) / hypergeomKernel U e b (x / (1 + y₁))
  have hq_deriv : ∀ x > 0,
      HasDerivAt q
        ((hypergeomKernel U e b (x / (1 + y₂)) / (x * hypergeomKernel U e b (x / (1 + y₁)))) *
          (kernelElasticity U e b (x / (1 + y₁)) - kernelElasticity U e b (x / (1 + y₂)))) x := by
    intro x hx
    have hw₁ : 0 < 1 + y₁ := by linarith
    have hw₂ : 0 < 1 + y₂ := by linarith
    have hz₁ : -1 / 2 < x / (1 + y₁) := lt_trans (by norm_num) (div_pos hx hw₁)
    have hz₂ : -1 / 2 < x / (1 + y₂) := lt_trans (by norm_num) (div_pos hx hw₂)
    have hh₁_pos : 0 < hypergeomKernel U e b (x / (1 + y₁)) := hypergeomKernel_pos hU he hb hz₁
    have hh₂_pos : 0 < hypergeomKernel U e b (x / (1 + y₂)) := hypergeomKernel_pos hU he hb hz₂
    have hd1 : HasDerivAt (fun u ↦ hypergeomKernel U e b (u / (1 + y₂)))
        (hypergeomKernelDeriv1 U e b (x / (1 + y₂)) * (1 / (1 + y₂))) x := by
      have hl : HasDerivAt (fun u : ℝ ↦ u / (1 + y₂)) (1 / (1 + y₂)) x := by
        simpa using (hasDerivAt_id' x).div_const (1 + y₂)
      have h1 := hasDerivAt_hypergeomKernel (U := U) (e := e) (b := b) (z := x / (1 + y₂)) hU he hz₂
      exact HasDerivAt.comp x h1 hl
    have hd2 : HasDerivAt (fun u ↦ hypergeomKernel U e b (u / (1 + y₁)))
        (hypergeomKernelDeriv1 U e b (x / (1 + y₁)) * (1 / (1 + y₁))) x := by
      have hl : HasDerivAt (fun u : ℝ ↦ u / (1 + y₁)) (1 / (1 + y₁)) x := by
        simpa using (hasDerivAt_id' x).div_const (1 + y₁)
      have h1 := hasDerivAt_hypergeomKernel (U := U) (e := e) (b := b) (z := x / (1 + y₁)) hU he hz₁
      exact HasDerivAt.comp x h1 hl
    convert hd1.div hd2 (ne_of_gt hh₁_pos) using 1
    unfold kernelElasticity
    field_simp [ne_of_gt hx, ne_of_gt hw₁, ne_of_gt hw₂, ne_of_gt hh₁_pos, ne_of_gt hh₂_pos]
    ring
  have hq_mono : StrictMonoOn q (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun x hx ↦ (hq_deriv x hx).continuousAt.continuousWithinAt) ?_
    rw [interior_Ioi]
    intro x hx
    rw [mem_Ioi] at hx
    rw [(hq_deriv x hx).deriv]
    have hw₁ : 0 < 1 + y₁ := by linarith
    have hw₂ : 0 < 1 + y₂ := by linarith
    have hz₂_pos : 0 < x / (1 + y₂) := div_pos hx hw₂
    have hz₁_pos : 0 < x / (1 + y₁) := div_pos hx hw₁
    have hz_lt : x / (1 + y₂) < x / (1 + y₁) := div_lt_div_of_pos_left hx hw₁ (by linarith)
    have hR_lt : kernelElasticity U e b (x / (1 + y₂)) < kernelElasticity U e b (x / (1 + y₁)) :=
      hR_mono hz₂_pos hz₁_pos hz_lt
    have hh₁_pos := hypergeomKernel_pos hU he hb (lt_trans (by norm_num) hz₁_pos)
    have hh₂_pos := hypergeomKernel_pos hU he hb (lt_trans (by norm_num) hz₂_pos)
    exact mul_pos (div_pos hh₂_pos (mul_pos hx hh₁_pos)) (sub_pos.mpr hR_lt)
  have hq_lt : q x₁ < q x₂ := hq_mono hx₁ hx₂ hx₁₂
  have hh₁₁ := hypergeomKernel_pos (z := x₁ / (1 + y₁)) hU he hb
    (lt_trans (by norm_num) (div_pos hx₁ (by linarith : 0 < 1 + y₁)))
  have hh₂₁ := hypergeomKernel_pos (z := x₂ / (1 + y₁)) hU he hb
    (lt_trans (by norm_num) (div_pos hx₂ (by linarith : 0 < 1 + y₁)))
  have hh_det : 0 < hypergeomKernel U e b (x₁ / (1 + y₁)) * hypergeomKernel U e b (x₂ / (1 + y₂)) -
      hypergeomKernel U e b (x₁ / (1 + y₂)) * hypergeomKernel U e b (x₂ / (1 + y₁)) := by
    dsimp [q] at hq_lt
    rw [div_lt_div_iff₀ hh₁₁ hh₂₁] at hq_lt
    linarith
  -- Multiply by the positive row/column weights.
  let κ : ℝ := (n₁ * n₂ / (ν₁ * ν₂)) * bivariateFNormConst n₁ n₂ ν₁ ν₂
  have hκ_pos : 0 < κ := mul_pos (div_pos (mul_pos hn₁ hn₂) (mul_pos hν₁ hν₂_pos))
    (bivariateFNormConst_pos hn₁ hn₂ hν₁ hν₂)
  have hf_form : ∀ u₁ u₂ : ℝ, 0 < u₁ → 0 < u₂ →
      bivariateFDensity n₁ n₂ ν₁ ν₂ u₁ u₂ =
        (κ * (n₁ * u₁ / ν₁) ^ (a - 1)) *
          ((n₂ * u₂ / ν₂) ^ (b - 1) * (1 + n₂ * u₂ / ν₂) ^ (-M)) *
          hypergeomKernel U e b ((n₁ * u₁ / ν₁) / (1 + n₂ * u₂ / ν₂)) := by
    intro u₁ u₂ hu₁ hu₂
    unfold bivariateFDensity
    rw [ite_eq_left ⟨hu₁.le, hu₂.le⟩]
    have hker := bivariateFDensityXY_eq_kernel (n₁ := n₁) (n₂ := n₂) (ν₁ := ν₁) (ν₂ := ν₂)
      (div_nonneg (mul_nonneg hn₁.le hu₁.le) hν₁.le)
      (div_nonneg (mul_nonneg hn₂.le hu₂.le) hν₂_pos.le)
    dsimp only at hker
    rw [hker]
    dsimp [κ, a, b, c, e, U, M]; ring
  have hF₁'_pos : 0 < F₁' := lt_trans hF₁ hF₁'
  have hF₂'_pos : 0 < F₂' := lt_trans hF₂ hF₂'
  rw [hf_form F₁ F₂ hF₁ hF₂, hf_form F₁' F₂' hF₁'_pos hF₂'_pos,
    hf_form F₁ F₂' hF₁ hF₂'_pos, hf_form F₁' F₂ hF₁'_pos hF₂]
  set W := (κ * x₁ ^ (a - 1)) * (κ * x₂ ^ (a - 1)) *
    (y₁ ^ (b - 1) * (1 + y₁) ^ (-M)) * (y₂ ^ (b - 1) * (1 + y₂) ^ (-M))
  have hW_pos : 0 < W := mul_pos (mul_pos (mul_pos
    (mul_pos hκ_pos (Real.rpow_pos_of_pos hx₁ _))
    (mul_pos hκ_pos (Real.rpow_pos_of_pos hx₂ _)))
    (mul_pos (Real.rpow_pos_of_pos hy₁ _) (Real.rpow_pos_of_pos (by linarith) _)))
    (mul_pos (Real.rpow_pos_of_pos hy₂ _) (Real.rpow_pos_of_pos (by linarith) _))
  have hfactor :
      (κ * x₁ ^ (a - 1) * (y₁ ^ (b - 1) * (1 + y₁) ^ (-M)) * hypergeomKernel U e b (x₁ / (1 + y₁))) *
        (κ * x₂ ^ (a - 1) * (y₂ ^ (b - 1) * (1 + y₂) ^ (-M)) * hypergeomKernel U e b (x₂ / (1 + y₂))) -
      (κ * x₁ ^ (a - 1) * (y₂ ^ (b - 1) * (1 + y₂) ^ (-M)) * hypergeomKernel U e b (x₁ / (1 + y₂))) *
        (κ * x₂ ^ (a - 1) * (y₁ ^ (b - 1) * (1 + y₁) ^ (-M)) * hypergeomKernel U e b (x₂ / (1 + y₁))) =
      W * (hypergeomKernel U e b (x₁ / (1 + y₁)) * hypergeomKernel U e b (x₂ / (1 + y₂)) -
        hypergeomKernel U e b (x₁ / (1 + y₂)) * hypergeomKernel U e b (x₂ / (1 + y₁))) := by
    dsimp [W]; ring
  change 0 < (κ * x₁ ^ (a - 1) * (y₁ ^ (b - 1) * (1 + y₁) ^ (-M)) * hypergeomKernel U e b (x₁ / (1 + y₁))) *
      (κ * x₂ ^ (a - 1) * (y₂ ^ (b - 1) * (1 + y₂) ^ (-M)) * hypergeomKernel U e b (x₂ / (1 + y₂))) -
    (κ * x₁ ^ (a - 1) * (y₂ ^ (b - 1) * (1 + y₂) ^ (-M)) * hypergeomKernel U e b (x₁ / (1 + y₂))) *
      (κ * x₂ ^ (a - 1) * (y₁ ^ (b - 1) * (1 + y₁) ^ (-M)) * hypergeomKernel U e b (x₂ / (1 + y₁)))
  rw [hfactor]
  exact mul_pos hW_pos hh_det

/-- Conversely, if `R'(z₀) < 0` at some `z₀ > 0`, there exists a nondegenerate interior rectangle
`0 < F₁ < F₁'`, `0 < F₂ < F₂'` with strictly negative `2 × 2` determinant. -/
lemma exists_rectangle_det_neg_of_elasticityDeriv_neg {n₁ n₂ ν₁ ν₂ : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hν₁ : 0 < ν₁) (hν₂ : ν₁ ≤ ν₂)
    {z₀ : ℝ} (hz₀ : 0 < z₀)
    (hR' : kernelElasticityDeriv (n₁ / 2 + ν₁ / 2) ((ν₂ - ν₁) / 2) (n₂ / 2) z₀ < 0) :
    ∃ F₁ F₁' F₂ F₂' : ℝ, 0 < F₁ ∧ F₁ < F₁' ∧ 0 < F₂ ∧ F₂ < F₂' ∧
      bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂ * bivariateFDensity n₁ n₂ ν₁ ν₂ F₁' F₂' -
        bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂' * bivariateFDensity n₁ n₂ ν₁ ν₂ F₁' F₂ < 0 := by
  have hν₂_pos : 0 < ν₂ := lt_of_lt_of_le hν₁ hν₂
  set a := n₁ / 2
  set b := n₂ / 2
  set c := ν₁ / 2
  set e := (ν₂ - ν₁) / 2
  set U := a + c
  set M := U + e + b
  have hU : 0 < U := by dsimp [U, a, c]; linarith
  have he : 0 ≤ e := by dsimp [e]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  -- By continuity of `R'`, find `δ ∈ (0, z₀ / 2)` such that `R'(z) < 0` on `[z₀ - δ, z₀ + δ]`.
  have hcont : ContinuousAt (kernelElasticityDeriv U e b) z₀ :=
    (continuousOn_kernelElasticityDeriv hU he hb).continuousAt (Ioi_mem_nhds (by linarith))
  have hev : ∀ᶠ z in 𝓝 z₀, kernelElasticityDeriv U e b z < 0 :=
    hcont.tendsto.eventually (Iio_mem_nhds hR')
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr_neg⟩ := hev
  let δ : ℝ := min (r / 2) (z₀ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos hz₀)
  have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
  have hδ_le_z₀ : δ ≤ z₀ / 2 := min_le_right _ _
  have hz_lb_pos : 0 < z₀ - δ := by linarith
  have hR_anti : StrictAntiOn (kernelElasticity U e b) (Set.Icc (z₀ - δ) (z₀ + δ)) := by
    have hcontR : ContinuousOn (kernelElasticity U e b) (Set.Icc (z₀ - δ) (z₀ + δ)) :=
      fun z hz ↦ (hasDerivAt_kernelElasticity hU he hb (by linarith [hz.1])).continuousAt.continuousWithinAt
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcontR ?_
    rw [interior_Icc]
    intro z hz
    rw [(hasDerivAt_kernelElasticity hU he hb (by linarith [hz.1])).deriv]
    refine hr_neg ?_
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  -- Construct an explicit rational-ratio rectangle whose `z = x / (1 + y)` stays inside `[z₀ - δ, z₀ + δ]`.
  let η : ℝ := δ / (2 * (z₀ + δ))
  have hη_pos : 0 < η := div_pos hδ_pos (by linarith)
  have hz₀η_lt : z₀ * η < δ := by
    dsimp [η]
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  let y₁ : ℝ := 1
  let y₂ : ℝ := 1 + 2 * η
  let x₁ : ℝ := 2 * z₀
  let x₂ : ℝ := 2 * z₀ * (1 + η)
  have hy₁ : 0 < y₁ := by dsimp [y₁]; norm_num
  have hy₁₂ : y₁ < y₂ := by dsimp [y₁, y₂]; linarith
  have hx₁ : 0 < x₁ := by dsimp [x₁]; linarith
  have hx₁₂ : x₁ < x₂ := by dsimp [x₁, x₂]; nlinarith
  have hw₁_eq : 1 + y₁ = 2 := by dsimp [y₁]; norm_num
  have hw₂_eq : 1 + y₂ = 2 * (1 + η) := by dsimp [y₂]; ring
  -- Check that for all `x ∈ [x₁, x₂]`, both `x / (1 + y₂)` and `x / (1 + y₁)` lie in `[z₀ - δ, z₀ + δ]`.
  have hmem₁ : ∀ x ∈ Set.Icc x₁ x₂, x / (1 + y₁) ∈ Set.Icc (z₀ - δ) (z₀ + δ) := by
    intro x hx
    rw [hw₁_eq]
    have hx_lo : 2 * z₀ ≤ x := hx.1
    have hx_hi : x ≤ 2 * z₀ * (1 + η) := hx.2
    exact ⟨by linarith, by linarith⟩
  have hmem₂ : ∀ x ∈ Set.Icc x₁ x₂, x / (1 + y₂) ∈ Set.Icc (z₀ - δ) (z₀ + δ) := by
    intro x hx
    rw [hw₂_eq]
    have h1η : 0 < 1 + η := by linarith
    refine ⟨?_, ?_⟩
    · have h1 : z₀ / (1 + η) ≤ x / (2 * (1 + η)) := by
        have hx_ge : 2 * z₀ ≤ x := hx.1
        calc z₀ / (1 + η) = (2 * z₀) / (2 * (1 + η)) := by field_simp
          _ ≤ x / (2 * (1 + η)) := div_le_div_of_nonneg_right hx_ge (by linarith)
      have h2 : z₀ - δ ≤ z₀ / (1 + η) := by
        rw [le_div_iff₀ h1η]
        nlinarith
      exact le_trans h2 h1
    · have hx_le : x ≤ 2 * z₀ * (1 + η) := hx.2
      have h1 : x / (2 * (1 + η)) ≤ z₀ := by
        calc x / (2 * (1 + η)) ≤ (2 * z₀ * (1 + η)) / (2 * (1 + η)) :=
              div_le_div_of_nonneg_right hx_le (by linarith)
          _ = z₀ := by field_simp [ne_of_gt h1η]
      linarith
  -- Now `q(x) = h(x / (1 + y₂)) / h(x / (1 + y₁))` strictly decreases on `[x₁, x₂]`.
  let q : ℝ → ℝ := fun x ↦
    hypergeomKernel U e b (x / (1 + y₂)) / hypergeomKernel U e b (x / (1 + y₁))
  have hq_deriv : ∀ x > 0,
      HasDerivAt q
        ((hypergeomKernel U e b (x / (1 + y₂)) / (x * hypergeomKernel U e b (x / (1 + y₁)))) *
          (kernelElasticity U e b (x / (1 + y₁)) - kernelElasticity U e b (x / (1 + y₂)))) x := by
    intro x hx
    have hw₁ : 0 < 1 + y₁ := by linarith
    have hw₂ : 0 < 1 + y₂ := by linarith
    have hz₁ : -1 / 2 < x / (1 + y₁) := lt_trans (by norm_num) (div_pos hx hw₁)
    have hz₂ : -1 / 2 < x / (1 + y₂) := lt_trans (by norm_num) (div_pos hx hw₂)
    have hh₁_pos : 0 < hypergeomKernel U e b (x / (1 + y₁)) := hypergeomKernel_pos hU he hb hz₁
    have hh₂_pos : 0 < hypergeomKernel U e b (x / (1 + y₂)) := hypergeomKernel_pos hU he hb hz₂
    have hd1 : HasDerivAt (fun u ↦ hypergeomKernel U e b (u / (1 + y₂)))
        (hypergeomKernelDeriv1 U e b (x / (1 + y₂)) * (1 / (1 + y₂))) x := by
      have hl : HasDerivAt (fun u : ℝ ↦ u / (1 + y₂)) (1 / (1 + y₂)) x := by
        simpa using (hasDerivAt_id' x).div_const (1 + y₂)
      have h1 := hasDerivAt_hypergeomKernel (U := U) (e := e) (b := b) (z := x / (1 + y₂)) hU he hz₂
      exact HasDerivAt.comp x h1 hl
    have hd2 : HasDerivAt (fun u ↦ hypergeomKernel U e b (u / (1 + y₁)))
        (hypergeomKernelDeriv1 U e b (x / (1 + y₁)) * (1 / (1 + y₁))) x := by
      have hl : HasDerivAt (fun u : ℝ ↦ u / (1 + y₁)) (1 / (1 + y₁)) x := by
        simpa using (hasDerivAt_id' x).div_const (1 + y₁)
      have h1 := hasDerivAt_hypergeomKernel (U := U) (e := e) (b := b) (z := x / (1 + y₁)) hU he hz₁
      exact HasDerivAt.comp x h1 hl
    convert hd1.div hd2 (ne_of_gt hh₁_pos) using 1
    unfold kernelElasticity
    field_simp [ne_of_gt hx, ne_of_gt hw₁, ne_of_gt hw₂, ne_of_gt hh₁_pos, ne_of_gt hh₂_pos]
    ring
  have hq_anti : StrictAntiOn q (Set.Icc x₁ x₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc x₁ x₂)
      (fun x hx ↦ (hq_deriv x (lt_of_lt_of_le hx₁ hx.1)).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro x hx
    have hx_pos : 0 < x := lt_trans hx₁ hx.1
    rw [(hq_deriv x hx_pos).deriv]
    have hw₁ : 0 < 1 + y₁ := by linarith
    have hw₂ : 0 < 1 + y₂ := by linarith
    have hz_lt : x / (1 + y₂) < x / (1 + y₁) := div_lt_div_of_pos_left hx_pos hw₁ (by linarith)
    have hR_gt : kernelElasticity U e b (x / (1 + y₁)) < kernelElasticity U e b (x / (1 + y₂)) :=
      hR_anti (hmem₂ x ⟨hx.1.le, hx.2.le⟩) (hmem₁ x ⟨hx.1.le, hx.2.le⟩) hz_lt
    have hh₁_pos := hypergeomKernel_pos (z := x / (1 + y₁)) hU he hb (lt_trans (by norm_num) (div_pos hx_pos hw₁))
    have hh₂_pos := hypergeomKernel_pos (z := x / (1 + y₂)) hU he hb (lt_trans (by norm_num) (div_pos hx_pos hw₂))
    exact mul_neg_of_pos_of_neg (div_pos hh₂_pos (mul_pos hx_pos hh₁_pos)) (sub_neg.mpr hR_gt)
  have hq_gt : q x₂ < q x₁ := hq_anti ⟨le_refl x₁, hx₁₂.le⟩ ⟨hx₁₂.le, le_refl x₂⟩ hx₁₂
  have hx₂ : 0 < x₂ := lt_trans hx₁ hx₁₂
  have hy₂ : 0 < y₂ := lt_trans hy₁ hy₁₂
  have hh₁₁ := hypergeomKernel_pos (z := x₁ / (1 + y₁)) hU he hb
    (lt_trans (by norm_num) (div_pos hx₁ (by linarith : 0 < 1 + y₁)))
  have hh₂₁ := hypergeomKernel_pos (z := x₂ / (1 + y₁)) hU he hb
    (lt_trans (by norm_num) (div_pos hx₂ (by linarith : 0 < 1 + y₁)))
  have hh_det : hypergeomKernel U e b (x₁ / (1 + y₁)) * hypergeomKernel U e b (x₂ / (1 + y₂)) -
      hypergeomKernel U e b (x₁ / (1 + y₂)) * hypergeomKernel U e b (x₂ / (1 + y₁)) < 0 := by
    dsimp [q] at hq_gt
    rw [div_lt_div_iff₀ hh₂₁ hh₁₁] at hq_gt
    linarith
  -- Convert `(x₁, x₂, y₁, y₂)` back to `(F₁, F₁', F₂, F₂')`.
  let F₁ : ℝ := ν₁ * x₁ / n₁
  let F₁' : ℝ := ν₁ * x₂ / n₁
  let F₂ : ℝ := ν₂ * y₁ / n₂
  let F₂' : ℝ := ν₂ * y₂ / n₂
  have hF₁ : 0 < F₁ := div_pos (mul_pos hν₁ hx₁) hn₁
  have hF₁' : F₁ < F₁' := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hx₁₂ hν₁) hn₁
  have hF₂ : 0 < F₂ := div_pos (mul_pos hν₂_pos hy₁) hn₂
  have hF₂' : F₂ < F₂' := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hy₁₂ hν₂_pos) hn₂
  have hx₁_back : n₁ * F₁ / ν₁ = x₁ := by dsimp [F₁]; field_simp [ne_of_gt hn₁, ne_of_gt hν₁]
  have hx₂_back : n₁ * F₁' / ν₁ = x₂ := by dsimp [F₁']; field_simp [ne_of_gt hn₁, ne_of_gt hν₁]
  have hy₁_back : n₂ * F₂ / ν₂ = y₁ := by dsimp [F₂]; field_simp [ne_of_gt hn₂, ne_of_gt hν₂_pos]
  have hy₂_back : n₂ * F₂' / ν₂ = y₂ := by dsimp [F₂']; field_simp [ne_of_gt hn₂, ne_of_gt hν₂_pos]
  let κ : ℝ := (n₁ * n₂ / (ν₁ * ν₂)) * bivariateFNormConst n₁ n₂ ν₁ ν₂
  have hκ_pos : 0 < κ := mul_pos (div_pos (mul_pos hn₁ hn₂) (mul_pos hν₁ hν₂_pos))
    (bivariateFNormConst_pos hn₁ hn₂ hν₁ hν₂)
  have hf_form : ∀ u₁ u₂ : ℝ, 0 < u₁ → 0 < u₂ →
      bivariateFDensity n₁ n₂ ν₁ ν₂ u₁ u₂ =
        (κ * (n₁ * u₁ / ν₁) ^ (a - 1)) *
          ((n₂ * u₂ / ν₂) ^ (b - 1) * (1 + n₂ * u₂ / ν₂) ^ (-M)) *
          hypergeomKernel U e b ((n₁ * u₁ / ν₁) / (1 + n₂ * u₂ / ν₂)) := by
    intro u₁ u₂ hu₁ hu₂
    unfold bivariateFDensity
    rw [ite_eq_left ⟨hu₁.le, hu₂.le⟩]
    have hker := bivariateFDensityXY_eq_kernel (n₁ := n₁) (n₂ := n₂) (ν₁ := ν₁) (ν₂ := ν₂)
      (div_nonneg (mul_nonneg hn₁.le hu₁.le) hν₁.le)
      (div_nonneg (mul_nonneg hn₂.le hu₂.le) hν₂_pos.le)
    dsimp only at hker
    rw [hker]
    dsimp [κ, a, b, c, e, U, M]; ring
  refine ⟨F₁, F₁', F₂, F₂', hF₁, hF₁', hF₂, hF₂', ?_⟩
  have hF₁'_pos : 0 < F₁' := lt_trans hF₁ hF₁'
  have hF₂'_pos : 0 < F₂' := lt_trans hF₂ hF₂'
  rw [hf_form F₁ F₂ hF₁ hF₂, hf_form F₁' F₂' hF₁'_pos hF₂'_pos,
    hf_form F₁ F₂' hF₁ hF₂'_pos, hf_form F₁' F₂ hF₁'_pos hF₂,
    hx₁_back, hx₂_back, hy₁_back, hy₂_back]
  set W := (κ * x₁ ^ (a - 1)) * (κ * x₂ ^ (a - 1)) *
    (y₁ ^ (b - 1) * (1 + y₁) ^ (-M)) * (y₂ ^ (b - 1) * (1 + y₂) ^ (-M))
  have hW_pos : 0 < W := mul_pos (mul_pos (mul_pos
    (mul_pos hκ_pos (Real.rpow_pos_of_pos hx₁ _))
    (mul_pos hκ_pos (Real.rpow_pos_of_pos hx₂ _)))
    (mul_pos (Real.rpow_pos_of_pos hy₁ _) (Real.rpow_pos_of_pos (by linarith) _)))
    (mul_pos (Real.rpow_pos_of_pos hy₂ _) (Real.rpow_pos_of_pos (by linarith) _))
  have hfactor :
      (κ * x₁ ^ (a - 1) * (y₁ ^ (b - 1) * (1 + y₁) ^ (-M)) * hypergeomKernel U e b (x₁ / (1 + y₁))) *
        (κ * x₂ ^ (a - 1) * (y₂ ^ (b - 1) * (1 + y₂) ^ (-M)) * hypergeomKernel U e b (x₂ / (1 + y₂))) -
      (κ * x₁ ^ (a - 1) * (y₂ ^ (b - 1) * (1 + y₂) ^ (-M)) * hypergeomKernel U e b (x₁ / (1 + y₂))) *
        (κ * x₂ ^ (a - 1) * (y₁ ^ (b - 1) * (1 + y₁) ^ (-M)) * hypergeomKernel U e b (x₂ / (1 + y₁))) =
      W * (hypergeomKernel U e b (x₁ / (1 + y₁)) * hypergeomKernel U e b (x₂ / (1 + y₂)) -
        hypergeomKernel U e b (x₁ / (1 + y₂)) * hypergeomKernel U e b (x₂ / (1 + y₁))) := by
    dsimp [W]; ring
  rw [hfactor]
  exact mul_neg_of_pos_of_neg hW_pos hh_det

/-- Identity `z * J_s'(z) = (s - R(z)) * J_s(z)` on `(0, ∞)`. -/
lemma mul_profileJDeriv1_eq_sub_elasticity {U e b s z : ℝ}
    (hU : 0 < U) (he : 0 ≤ e) (hb : 0 < b) (hz : 0 < z) :
    z * profileJDeriv1 U e b s z = (s - kernelElasticity U e b z) * profileJ U e b s z := by
  have hh_pos : 0 < hypergeomKernel U e b z := hypergeomKernel_pos hU he hb (by linarith)
  unfold profileJDeriv1 kernelElasticity profileJ
  have hzs : z * z ^ (s - 1) = z ^ s := by
    rw [mul_comm, ← Real.rpow_add_one (ne_of_gt hz), sub_add_cancel]
  calc z * (s * z ^ (s - 1) * hypergeomKernel U e b z + z ^ s * hypergeomKernelDeriv1 U e b z)
      = s * (z * z ^ (s - 1)) * hypergeomKernel U e b z +
        z * z ^ s * hypergeomKernelDeriv1 U e b z := by ring
    _ = s * z ^ s * hypergeomKernel U e b z + z * z ^ s * hypergeomKernelDeriv1 U e b z := by
        rw [hzs]
    _ = (s - -(z * hypergeomKernelDeriv1 U e b z) / hypergeomKernel U e b z) *
        (z ^ s * hypergeomKernel U e b z) := by
        field_simp [ne_of_gt hh_pos]; ring

/-- **TP₂ Sufficiency**: whenever `e = 0 ∨ 1 ≤ e`, `R'(z) > 0` for every `z > 0`. -/
lemma kernelElasticityDeriv_pos_of_zero_or_one_le {U e b z₀ : ℝ}
    (hU : 0 < U) (hb : 0 < b) (he_case : e = 0 ∨ 1 ≤ e) (hz₀ : 0 < z₀) :
    0 < kernelElasticityDeriv U e b z₀ := by
  rcases he_case with rfl | he1
  · -- Elementary case `e = 0`: `R(z) = (U + b) * z / (1 + z)`, `R'(z) = (U + b) / (1 + z)^2 > 0`.
    have h1z : 0 < 1 + z₀ := by linarith
    have hR_eq : ∀ z > -1 / 2, kernelElasticity U 0 b z = (U + b) * z / (1 + z) := by
      intro z hz
      have h1z' : 0 < 1 + z := by linarith
      unfold kernelElasticity hypergeomKernel hypergeomKernelDeriv1
      simp only [↓reduceIte]
      have hr : (1 + z) ^ (-(U + b)) = (1 + z) ^ (-(U + b + 1)) * (1 + z) := by
        rw [← Real.rpow_add_one (ne_of_gt h1z')]; congr 1; ring
      rw [hr]
      have hpow_ne : (1 + z) ^ (-(U + b + 1)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h1z' _)
      field_simp [hpow_ne, ne_of_gt h1z']
    have hev : kernelElasticity U 0 b =ᶠ[𝓝 z₀] fun z ↦ (U + b) * z / (1 + z) := by
      filter_upwards [Ioi_mem_nhds (by linarith : -1 / 2 < z₀)] with z hz
      exact hR_eq z hz
    have hd1 := hasDerivAt_kernelElasticity hU le_rfl hb (by linarith : -1 / 2 < z₀)
    have hd2 : HasDerivAt (fun z : ℝ ↦ (U + b) * z / (1 + z)) ((U + b) / (1 + z₀) ^ 2) z₀ := by
      have hn : HasDerivAt (fun z : ℝ ↦ (U + b) * z) (U + b) z₀ := by
        simpa using (hasDerivAt_id' z₀).const_mul (U + b)
      have hm : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 z₀ := by
        simpa using (hasDerivAt_id' z₀).const_add 1
      convert hn.div hm (ne_of_gt h1z) using 1
      ring
    have hEq : kernelElasticityDeriv U 0 b z₀ = (U + b) / (1 + z₀) ^ 2 := by
      rw [← hd1.deriv, hev.deriv_eq, hd2.deriv]
    rw [hEq]
    exact div_pos (by linarith) (pow_pos h1z 2)
  · -- Non-shared denominator `e ≥ 1`: first prove `0 < R(z₀) < U`.
    have he : 0 ≤ e := by linarith
    have hh_pos : 0 < hypergeomKernel U e b z₀ := hypergeomKernel_pos hU he hb (by linarith)
    have hh'_neg : hypergeomKernelDeriv1 U e b z₀ < 0 := hypergeomKernelDeriv1_neg hU he hb (by linarith)
    set s₀ := kernelElasticity U e b z₀
    have hs₀_pos : 0 < s₀ := by
      dsimp [s₀, kernelElasticity]
      exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hz₀ hh'_neg)) hh_pos
    -- Show `J_U'(z₀) > 0` via monotonicity of `W_U(z)` when `e ≥ 1`.
    have hJU'_pos : 0 < profileJDeriv1 U e b U z₀ := by
      obtain ⟨δ, hδ_pos, hδ_deriv⟩ := eventually_pos_profileJDeriv1_near_zero (b := b) hU he hU
      let z₁ : ℝ := min (δ / 2) z₀
      have hz₁_pos : 0 < z₁ := lt_min (half_pos hδ_pos) hz₀
      have hz₁_lt_δ : z₁ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
      have hz₁_le_z₀ : z₁ ≤ z₀ := min_le_right _ _
      have hW_z₁ : 0 < profileJWeightedDeriv U e b U z₁ :=
        mul_pos (profileJIntegratingFactor_pos hz₁_pos) (hδ_deriv z₁ ⟨hz₁_pos, hz₁_lt_δ⟩)
      have hW_mono : MonotoneOn (profileJWeightedDeriv U e b U) (Set.Ici z₁) := by
        have hcont : ContinuousOn (profileJWeightedDeriv U e b U) (Set.Ici z₁) :=
          fun z hz ↦ (hasDerivAt_profileJWeightedDeriv hU he hb (lt_of_lt_of_le hz₁_pos hz)).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ (profileJWeightedDeriv U e b U) (interior (Set.Ici z₁)) := by
          rw [interior_Ici]
          intro z hz
          exact (hasDerivAt_profileJWeightedDeriv hU he hb (lt_trans hz₁_pos hz)).differentiableAt.differentiableWithinAt
        refine monotoneOn_of_deriv_nonneg (convex_Ici z₁) hcont hdiff ?_
        rw [interior_Ici]
        intro z hz
        rw [mem_Ioi] at hz
        have hz_pos : 0 < z := lt_trans hz₁_pos hz
        rw [(hasDerivAt_profileJWeightedDeriv hU he hb hz_pos).deriv]
        have hP_pos := profileJIntegratingFactor_pos (U := U) (e := e) (b := b) (s := U) hz_pos
        have hJ_pos : 0 < profileJ U e b U z :=
          mul_pos (Real.rpow_pos_of_pos hz_pos U) (hypergeomKernel_pos hU he hb (by linarith))
        have hB_nonpos : (U + e + b - U) * (U - U) + U * (U + 1 - (U + e)) / z ≤ 0 := by
          have h1 : (U + e + b - U) * (U - U) + U * (U + 1 - (U + e)) / z = U * (1 - e) / z := by ring
          rw [h1]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hU.le (by linarith)) hz_pos.le
        have hleft_neg : -(profileJIntegratingFactor U e b U z / (z * (1 + z))) < 0 :=
          neg_neg_of_pos (div_pos hP_pos (mul_pos hz_pos (by linarith)))
        exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hleft_neg.le hB_nonpos) hJ_pos.le
      have hW_z₀ : 0 < profileJWeightedDeriv U e b U z₀ :=
        lt_of_lt_of_le hW_z₁ (hW_mono (le_refl z₁) hz₁_le_z₀ hz₁_le_z₀)
      exact pos_of_mul_pos_right hW_z₀
        (profileJIntegratingFactor_pos (U := U) (e := e) (b := b) (s := U) hz₀).le
    have hs₀_lt_U : s₀ < U := by
      have hid := mul_profileJDeriv1_eq_sub_elasticity (s := U) hU he hb hz₀
      have hJ_pos : 0 < profileJ U e b U z₀ :=
        mul_pos (Real.rpow_pos_of_pos hz₀ U) hh_pos
      have hprod_pos : 0 < (U - s₀) * profileJ U e b U z₀ := by
        dsimp [s₀]; rw [← hid]; exact mul_pos hz₀ hJU'_pos
      have : 0 < U - s₀ := pos_of_mul_pos_left hprod_pos hJ_pos.le
      linarith
    -- Now `0 < s₀ < U`, and `z₀` is the unique stationary point of `J_{s₀}`!
    have hJs₀'_zero : profileJDeriv1 U e b s₀ z₀ = 0 := by
      have hid := mul_profileJDeriv1_eq_sub_elasticity (s := s₀) hU he hb hz₀
      have hsub : s₀ - kernelElasticity U e b z₀ = 0 := sub_self s₀
      rw [hsub, zero_mul] at hid
      exact (mul_eq_zero.mp hid).resolve_left (ne_of_gt hz₀)
    obtain ⟨zStar, _, _, hJ''_neg, hJ'_left, hJ'_right, _, _⟩ :=
      profileJ_one_crossing hU he hb hs₀_pos hs₀_lt_U
    have hz₀_eq_zStar : z₀ = zStar := by
      rcases lt_trichotomy z₀ zStar with hlt | heq | hgt
      · exact absurd hJs₀'_zero (ne_of_gt (hJ'_left z₀ ⟨hz₀, hlt⟩))
      · exact heq
      · exact absurd hJs₀'_zero (ne_of_lt (hJ'_right z₀ hgt))
    have hJs₀''_z₀ : profileJDeriv2 U e b s₀ z₀ < 0 := hz₀_eq_zStar ▸ hJ''_neg
    -- Differentiate `z * J_{s₀}'(z) = (s₀ - R(z)) * J_{s₀}(z)` at `z = z₀`.
    have hd_lhs : HasDerivAt (fun z ↦ z * profileJDeriv1 U e b s₀ z)
        (1 * profileJDeriv1 U e b s₀ z₀ + z₀ * profileJDeriv2 U e b s₀ z₀) z₀ :=
      (hasDerivAt_id' z₀).mul (hasDerivAt_profileJDeriv1 hU he hz₀)
    have hd_rhs_pos : (fun z ↦ z * profileJDeriv1 U e b s₀ z) =ᶠ[𝓝 z₀]
        (fun z ↦ (s₀ - kernelElasticity U e b z) * profileJ U e b s₀ z) := by
      filter_upwards [Ioi_mem_nhds hz₀] with z hz
      exact mul_profileJDeriv1_eq_sub_elasticity hU he hb hz
    have hd_rhs : HasDerivAt (fun z ↦ (s₀ - kernelElasticity U e b z) * profileJ U e b s₀ z)
        ((-kernelElasticityDeriv U e b z₀) * profileJ U e b s₀ z₀ +
          (s₀ - kernelElasticity U e b z₀) * profileJDeriv1 U e b s₀ z₀) z₀ :=
      ((hasDerivAt_kernelElasticity hU he hb (by linarith)).const_sub s₀).mul
        (hasDerivAt_profileJ hU he hz₀)
    have hd_lhs' : HasDerivAt (fun z ↦ (s₀ - kernelElasticity U e b z) * profileJ U e b s₀ z)
        (1 * profileJDeriv1 U e b s₀ z₀ + z₀ * profileJDeriv2 U e b s₀ z₀) z₀ :=
      hd_lhs.congr_of_eventuallyEq hd_rhs_pos.symm
    have hderiv_eq := hd_lhs'.unique hd_rhs
    have hsub : s₀ - kernelElasticity U e b z₀ = 0 := sub_self s₀
    rw [hJs₀'_zero, hsub, mul_zero, zero_add, zero_mul, add_zero] at hderiv_eq
    have hJs₀_pos : 0 < profileJ U e b s₀ z₀ :=
      mul_pos (Real.rpow_pos_of_pos hz₀ s₀) hh_pos
    have hprod_neg : profileJ U e b s₀ z₀ * (-kernelElasticityDeriv U e b z₀) < 0 := by
      rw [mul_comm, ← hderiv_eq]; exact mul_neg_of_pos_of_neg hz₀ hJs₀''_z₀
    have hneg : -kernelElasticityDeriv U e b z₀ < 0 :=
      neg_of_mul_neg_right hprod_neg hJs₀_pos.le
    linarith

/-- Limit of `J_U(z)` as `z → +∞` for `e > 0`:
`lim_{z → ∞} J_U(z) = beta U (e + b) / beta U e > 0`. -/
lemma tendsto_profileJ_U_atTop {U e b : ℝ} (hU : 0 < U) (he : 0 < e) (hb : 0 < b) :
    Tendsto (profileJ U e b U) atTop
      (𝓝 (ProbabilityTheory.beta U (e + b) / ProbabilityTheory.beta U e)) := by
  -- Express `J_U(z) = (z / (1 + z))^U * ∫ v in (0, 1), (1 - (z / (1 + z)) v)^b * betaPDFReal U e v` for `z > 0`.
  have hJU_eq : ∀ z > (0 : ℝ),
      profileJ U e b U z = (z / (1 + z)) ^ U *
        ∫ v in Set.Ioo (0 : ℝ) 1,
          (1 - (z / (1 + z)) * v) ^ b * ProbabilityTheory.betaPDFReal U e v := by
    intro z hz
    unfold profileJ
    rw [hypergeomKernel_euler_transform hU he hb hz.le, ← mul_assoc]
    congr 1
    have h1z : 0 < 1 + z := by linarith
    rw [Real.rpow_neg h1z.le, ← Real.inv_rpow h1z.le, ← Real.mul_rpow hz.le (inv_nonneg.mpr h1z.le),
      ← div_eq_mul_inv]
  -- `z / (1 + z) → 1` as `z → +∞`.
  have hq_tend : Tendsto (fun z : ℝ ↦ z / (1 + z)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun z : ℝ ↦ (1 + z)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop tendsto_id)
    have hsub : Tendsto (fun z : ℝ ↦ 1 - (1 + z)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    field_simp [ne_of_gt (by linarith : 0 < 1 + z)]; ring
  have hqU_tend : Tendsto (fun z : ℝ ↦ (z / (1 + z)) ^ U) atTop (𝓝 1) := by
    have hc : ContinuousAt (fun q : ℝ ↦ q ^ U) 1 :=
      ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl one_ne_zero)
    have h1 := hc.tendsto.comp hq_tend
    rw [Real.one_rpow] at h1
    exact h1.congr (fun _ ↦ rfl)
  -- Dominated convergence for the integral along any sequence or filter `atTop`:
  -- use `tendsto_integral_filter_of_dominated_convergence` on `atTop`!
  let F : ℝ → ℝ → ℝ := fun z v ↦
    if 0 ≤ z then (1 - (z / (1 + z)) * v) ^ b * ProbabilityTheory.betaPDFReal U e v else 0
  have hF_meas : ∀ᶠ z in atTop,
      AEStronglyMeasurable (F z) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    have hcont : ContinuousOn (F z) (Set.Ioo (0 : ℝ) 1) := by
      refine ContinuousOn.congr (f := fun v ↦ (ProbabilityTheory.beta U e)⁻¹ *
          ((1 - (z / (1 + z)) * v) ^ b * (v ^ (U - 1) * (1 - v) ^ (e - 1)))) ?_
        (fun v hv ↦ by dsimp [F]; rw [ite_eq_left hz, betaPDFReal_eq_on_Ioo hv]; ring)
      intro v hv
      have hq_lt : z / (1 + z) < 1 := by rw [div_lt_one (by linarith)]; linarith
      have hdv : 0 < 1 - (z / (1 + z)) * v := by nlinarith [hv.1, hv.2, div_nonneg hz (by linarith : 0 ≤ 1 + z)]
      have h1mv : (1 : ℝ) - v ≠ 0 := by linarith [hv.2]
      exact (continuousAt_const.mul ((ContinuousAt.rpow
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
        continuousAt_const (Or.inl (ne_of_gt hdv))).mul
        ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt hv.1))).mul
          (ContinuousAt.rpow (continuous_const.sub continuous_id).continuousAt continuousAt_const
            (Or.inl h1mv))))).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have hF_bound : ∀ᶠ z in atTop, ∀ᵐ v ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ‖F z v‖ ≤ ProbabilityTheory.betaPDFReal U e v := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    dsimp [F]
    rw [ite_eq_left hz]
    have hq_nn : 0 ≤ z / (1 + z) := div_nonneg hz (by linarith)
    have hq_lt : z / (1 + z) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hdv : 0 < 1 - (z / (1 + z)) * v := by nlinarith [hv.1, hv.2]
    have hpdf := ProbabilityTheory.betaPDFReal_pos hv.1 hv.2 hU he
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hdv.le b) hpdf.le)]
    calc (1 - (z / (1 + z)) * v) ^ b * ProbabilityTheory.betaPDFReal U e v
        ≤ 1 * ProbabilityTheory.betaPDFReal U e v :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_one hdv.le (by nlinarith [hv.1]) hb.le) hpdf.le
      _ = ProbabilityTheory.betaPDFReal U e v := one_mul _
  have hF_lim : ∀ᵐ v ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      Tendsto (fun z ↦ F z v) atTop (𝓝 ((1 - v) ^ b * ProbabilityTheory.betaPDFReal U e v)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have h1mv : 0 < 1 - v := by linarith [hv.2]
    have harg : Tendsto (fun z : ℝ ↦ 1 - (z / (1 + z)) * v) atTop (𝓝 (1 - 1 * v)) :=
      tendsto_const_nhds.sub (hq_tend.mul_const v)
    rw [one_mul] at harg
    have hrpow : Tendsto (fun z : ℝ ↦ (1 - (z / (1 + z)) * v) ^ b) atTop (𝓝 ((1 - v) ^ b)) := by
      have hc : ContinuousAt (fun w : ℝ ↦ w ^ b) (1 - v) :=
        ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt h1mv))
      exact hc.tendsto.comp harg
    have hmul := hrpow.mul_const (ProbabilityTheory.betaPDFReal U e v)
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    dsimp [F]; rw [ite_eq_left hz]
  have hint_tend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (ProbabilityTheory.betaPDFReal U e) hF_meas hF_bound
    (integrableOn_betaPDFReal_Ioo hU he) hF_lim
  have hlim_val : (∫ v in Set.Ioo (0 : ℝ) 1,
      (1 - v) ^ b * ProbabilityTheory.betaPDFReal U e v) =
      ProbabilityTheory.beta U (e + b) / ProbabilityTheory.beta U e := by
    have hcongr : (∫ v in Set.Ioo (0 : ℝ) 1,
        (1 - v) ^ b * ProbabilityTheory.betaPDFReal U e v) =
        (ProbabilityTheory.beta U e)⁻¹ * ∫ v in Set.Ioo (0 : ℝ) 1,
          v ^ (U - 1) * (1 - v) ^ (e + b - 1) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
      rw [betaPDFReal_eq_on_Ioo hv]
      have h1mv : 0 < 1 - v := by linarith [hv.2]
      have hpow : (1 - v) ^ b * (1 - v) ^ (e - 1) = (1 - v) ^ (e + b - 1) := by
        rw [← Real.rpow_add h1mv]; congr 1; ring
      calc (1 - v) ^ b * ((ProbabilityTheory.beta U e)⁻¹ * (v ^ (U - 1) * (1 - v) ^ (e - 1)))
          = (ProbabilityTheory.beta U e)⁻¹ * (v ^ (U - 1) * ((1 - v) ^ b * (1 - v) ^ (e - 1))) := by ring
        _ = (ProbabilityTheory.beta U e)⁻¹ * (v ^ (U - 1) * (1 - v) ^ (e + b - 1)) := by rw [hpow]
    rw [hcongr, real_betaIntegral_eq hU (by linarith : 0 < e + b), div_eq_inv_mul]
  rw [hlim_val] at hint_tend
  have hprod := hqU_tend.mul hint_tend
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  rw [hJU_eq z hz]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
  dsimp [F]; rw [ite_eq_left hz.le]

/-- **TP₂ Necessity**: whenever `0 < e < 1`, there exists `z₀ > 0` with `R'(z₀) < 0`. -/
lemma exists_kernelElasticityDeriv_neg_of_lt_one {U e b : ℝ}
    (hU : 0 < U) (hb : 0 < b) (he0 : 0 < e) (he1 : e < 1) :
    ∃ z₀ > 0, kernelElasticityDeriv U e b z₀ < 0 := by
  set L_inf := ProbabilityTheory.beta U (e + b) / ProbabilityTheory.beta U e
  have hbeta_pos : 0 < ProbabilityTheory.beta U e := ProbabilityTheory.beta_pos hU he0
  have hL_pos : 0 < L_inf := div_pos (ProbabilityTheory.beta_pos hU (by linarith)) hbeta_pos
  -- Step 1: Choose `η ∈ (0, 1/2)` so `∫_{t ∈ (0, 1-η)} b t (1-t)^(b-1) betaPDFReal U e t > U * L_inf`.
  have hex_η : ∃ η ∈ Set.Ioo (0 : ℝ) (1 / 2),
      U * L_inf < ∫ t in Set.Ioo (0 : ℝ) (1 - η),
        b * t * (1 - t) ^ (b - 1) * ProbabilityTheory.betaPDFReal U e t := by
    let g_lim : ℝ → ℝ := fun t ↦ b * t * (1 - t) ^ (b - 1) * ProbabilityTheory.betaPDFReal U e t
    have hg_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        g_lim t = (b * (ProbabilityTheory.beta U e)⁻¹) *
          (t ^ ((U + 1) - 1) * (1 - t) ^ ((e + b - 1) - 1)) := by
      intro t ht
      dsimp [g_lim]
      rw [betaPDFReal_eq_on_Ioo ht]
      have htU : t * t ^ (U - 1) = t ^ ((U + 1) - 1) := by
        rw [mul_comm, ← Real.rpow_add_one (ne_of_gt ht.1)]; congr 1; ring
      have h1mt : (1 - t) ^ (b - 1) * (1 - t) ^ (e - 1) = (1 - t) ^ ((e + b - 1) - 1) := by
        rw [← Real.rpow_add (by linarith [ht.2] : 0 < 1 - t)]; congr 1; ring
      calc b * t * (1 - t) ^ (b - 1) *
            ((ProbabilityTheory.beta U e)⁻¹ * (t ^ (U - 1) * (1 - t) ^ (e - 1)))
          = (b * (ProbabilityTheory.beta U e)⁻¹) *
            ((t * t ^ (U - 1)) * ((1 - t) ^ (b - 1) * (1 - t) ^ (e - 1))) := by ring
        _ = _ := by rw [htU, h1mt]
    have hg_int_sub : ∀ η ∈ Set.Ioo (0 : ℝ) (1 / 2),
        IntegrableOn g_lim (Set.Ioo (0 : ℝ) (1 - η)) := by
      intro η hη
      have hsub : Set.Ioo (0 : ℝ) (1 - η) ⊆ Set.Ioo (0 : ℝ) 1 :=
        fun t ht ↦ ⟨ht.1, by linarith [ht.2, hη.1]⟩
      let M_η : ℝ := b * (ProbabilityTheory.beta U e)⁻¹ * max (η ^ (e + b - 2)) 1
      have hdom : IntegrableOn (fun t : ℝ ↦ M_η * t ^ U) (Set.Ioo (0 : ℝ) (1 - η)) :=
        ((integrableOn_rpow_Ioo_zero_one (by linarith : -1 < U)).mono_set hsub).const_mul M_η
      have hcont : ContinuousOn g_lim (Set.Ioo (0 : ℝ) (1 - η)) := by
        refine ContinuousOn.congr (f := fun t ↦ (b * (ProbabilityTheory.beta U e)⁻¹) *
            (t ^ U * (1 - t) ^ (e + b - 2))) ?_
          (fun t ht ↦ by
            have := hg_eq t (hsub ht)
            convert this using 3 <;> ring_nf)
        intro t ht
        have h1mt : (1 : ℝ) - t ≠ 0 := by linarith [ht.2, hη.1]
        exact (continuousAt_const.mul ((ContinuousAt.rpow continuousAt_id continuousAt_const
          (Or.inl (ne_of_gt ht.1))).mul
          (ContinuousAt.rpow (continuous_const.sub continuous_id).continuousAt continuousAt_const
            (Or.inl h1mt)))).continuousWithinAt
      refine Integrable.mono' hdom (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht1 := hsub ht
      rw [hg_eq t ht1]
      have hexp1 : (U + 1) - 1 = U := by ring
      have hexp2 : (e + b - 1) - 1 = e + b - 2 := by ring
      rw [hexp1, hexp2]
      have h1mt_lb : η ≤ 1 - t := by linarith [ht.2]
      have h1mt_ub : 1 - t ≤ 1 := by linarith [ht.1]
      have h1mt_nn : 0 ≤ 1 - t := le_trans hη.1.le h1mt_lb
      have hnn : 0 ≤ (b * (ProbabilityTheory.beta U e)⁻¹) * (t ^ U * (1 - t) ^ (e + b - 2)) :=
        mul_nonneg (mul_nonneg hb.le (inv_nonneg.mpr hbeta_pos.le))
          (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg h1mt_nn _))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hrpow_le : (1 - t) ^ (e + b - 2) ≤ max (η ^ (e + b - 2)) 1 := by
        rcases le_or_gt 0 (e + b - 2) with hq | hq
        · exact le_trans (Real.rpow_le_one h1mt_nn h1mt_ub hq) (le_max_right _ _)
        · exact le_trans (Real.rpow_le_rpow_of_nonpos hη.1 h1mt_lb hq.le) (le_max_left _ _)
      calc (b * (ProbabilityTheory.beta U e)⁻¹) * (t ^ U * (1 - t) ^ (e + b - 2))
          ≤ (b * (ProbabilityTheory.beta U e)⁻¹) * (t ^ U * max (η ^ (e + b - 2)) 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg ht.1.le U))
              (mul_nonneg hb.le (inv_nonneg.mpr hbeta_pos.le))
        _ = M_η * t ^ U := by dsimp [M_η]; ring
    rcases lt_or_ge 1 (e + b) with heb_gt | heb_le
    · -- Branch 1a: `e + b > 1`: full Beta integral on `(0, 1)` equals `(b / (e + b - 1)) * U * L_inf > U * L_inf`.
      have hg_int_full : IntegrableOn g_lim (Set.Ioo (0 : ℝ) 1) := by
        have h1 : IntegrableOn (fun t ↦ (b * (ProbabilityTheory.beta U e)⁻¹) *
            (t ^ ((U + 1) - 1) * (1 - t) ^ ((e + b - 1) - 1))) (Set.Ioo (0 : ℝ) 1) :=
          (integrableOn_beta_Ioo (by linarith : 0 < U + 1) (by linarith : 0 < e + b - 1)).const_mul _
        exact h1.congr_fun (fun t ht ↦ (hg_eq t ht).symm) measurableSet_Ioo
      have hfull_val : (∫ t in Set.Ioo (0 : ℝ) 1, g_lim t) = (b / (e + b - 1)) * (U * L_inf) := by
        have hcongr : (∫ t in Set.Ioo (0 : ℝ) 1, g_lim t) =
            (b * (ProbabilityTheory.beta U e)⁻¹) *
              ∫ t in Set.Ioo (0 : ℝ) 1, t ^ ((U + 1) - 1) * (1 - t) ^ ((e + b - 1) - 1) := by
          rw [← MeasureTheory.integral_const_mul]
          exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hg_eq
        rw [hcongr, real_betaIntegral_eq (by linarith : 0 < U + 1) (by linarith : 0 < e + b - 1)]
        dsimp [L_inf]
        unfold ProbabilityTheory.beta
        have hGU : Real.Gamma (U + 1) = U * Real.Gamma U := Real.Gamma_add_one (ne_of_gt hU)
        have hGeb : Real.Gamma (e + b) = (e + b - 1) * Real.Gamma (e + b - 1) := by
          have h1 : e + b = (e + b - 1) + 1 := by ring
          conv_lhs => rw [h1]
          exact Real.Gamma_add_one (by linarith)
        have hGsum : U + 1 + (e + b - 1) = U + (e + b) := by ring
        rw [hGsum, hGU, hGeb]
        have hden1 : Real.Gamma (U + (e + b)) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
        have hden2 : Real.Gamma U * Real.Gamma e / Real.Gamma (U + e) ≠ 0 := ne_of_gt hbeta_pos
        have hden3 : e + b - 1 ≠ 0 := by linarith
        field_simp [hden1, hden2, hden3]
      have hfull_gt : U * L_inf < ∫ t in Set.Ioo (0 : ℝ) 1, g_lim t := by
        rw [hfull_val]
        have hrat : 1 < b / (e + b - 1) := (one_lt_div (by linarith)).mpr (by linarith)
        calc U * L_inf = 1 * (U * L_inf) := (one_mul _).symm
          _ < (b / (e + b - 1)) * (U * L_inf) := mul_lt_mul_of_pos_right hrat (mul_pos hU hL_pos)
      -- Exhaust `(0, 1)` by `(0, 1 - 1 / (n + 3))`.
      let ηn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
      have hηn_zero : Tendsto ηn atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 3) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
      have hηn_mem : ∀ n : ℕ, ηn n ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
        intro n
        refine ⟨div_pos one_pos (by positivity), ?_⟩
        dsimp [ηn]
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      let Gn : ℕ → ℝ → ℝ := fun n ↦ (Set.Ioo (0 : ℝ) (1 - ηn n)).indicator g_lim
      have hGn_tend : Tendsto (fun n ↦ ∫ t in Set.Ioo (0 : ℝ) 1, Gn n t) atTop
          (𝓝 (∫ t in Set.Ioo (0 : ℝ) 1, g_lim t)) := by
        refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun t ↦ ‖g_lim t‖)
          (fun n ↦ hg_int_full.aestronglyMeasurable.indicator measurableSet_Ioo)
          hg_int_full.norm (fun n ↦ Eventually.of_forall fun t ↦ ?_) ?_
        · dsimp [Gn]
          by_cases ht : t ∈ Set.Ioo (0 : ℝ) (1 - ηn n)
          · rw [Set.indicator_of_mem ht]
          · rw [Set.indicator_of_notMem ht]; simp [abs_nonneg]
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have h1 : Tendsto (fun n ↦ 1 - ηn n) atTop (𝓝 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hηn_zero
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [h1.eventually (Ioi_mem_nhds ht.2)] with n hn
          dsimp [Gn]
          have hmem_t : t ∈ Set.Ioo (0 : ℝ) (1 - ηn n) := ⟨ht.1, hn⟩
          rw [Set.indicator_of_mem hmem_t]
      have hev_gt := hGn_tend.eventually (Ioi_mem_nhds hfull_gt)
      obtain ⟨n, hn⟩ := hev_gt.exists
      refine ⟨ηn n, hηn_mem n, ?_⟩
      have hind_eq : (∫ t in Set.Ioo (0 : ℝ) 1, Gn n t) =
          ∫ t in Set.Ioo (0 : ℝ) (1 - ηn n), g_lim t := by
        dsimp [Gn]
        rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo]
        have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (0 : ℝ) (1 - ηn n) =
            Set.Ioo (0 : ℝ) (1 - ηn n) :=
          Set.inter_eq_right.mpr fun t ht ↦ ⟨ht.1, by linarith [ht.2, (hηn_mem n).1]⟩
        rw [hinter]
      rwa [← hind_eq]
    · -- Branch 1b: `e + b ≤ 1`: logarithmic divergence on `(1/2, 1 - η)` with explicit `η`.
      let c_floor : ℝ := b * (ProbabilityTheory.beta U e)⁻¹ * (1 / 2 : ℝ) ^ U
      have hc_pos : 0 < c_floor := mul_pos (mul_pos hb (inv_pos.mpr hbeta_pos))
        (Real.rpow_pos_of_pos (by norm_num) U)
      let M_target : ℝ := (U * L_inf) / c_floor
      have hM_pos : 0 < M_target := div_pos (mul_pos hU hL_pos) hc_pos
      let η : ℝ := (1 / 2 : ℝ) * Real.exp (-(M_target + 1))
      have hexp_lt : Real.exp (-(M_target + 1)) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith)
      have hη_pos : 0 < η := mul_pos (by norm_num) (Real.exp_pos _)
      have hη_lt : η < 1 / 2 := by dsimp [η]; nlinarith
      have hη_lt_quarter : 1 / 2 < 1 - η := by
        have hexp_lt_half : Real.exp (-(M_target + 1)) < 1 := hexp_lt
        dsimp [η]; nlinarith
      refine ⟨η, ⟨hη_pos, hη_lt⟩, ?_⟩
      have hsub1 : Set.Ioo (1 / 2 : ℝ) (1 - η) ⊆ Set.Ioo (0 : ℝ) (1 - η) :=
        fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
      have hnn_g : ∀ t ∈ Set.Ioo (0 : ℝ) (1 - η), 0 ≤ g_lim t := by
        intro t ht
        dsimp [g_lim]
        exact mul_nonneg (mul_nonneg (mul_nonneg hb.le ht.1.le)
          (Real.rpow_nonneg (by linarith [ht.2]) _))
          (ProbabilityTheory.betaPDFReal_pos ht.1 (by linarith [ht.2]) hU he0).le
      have hle_set : (∫ t in Set.Ioo (1 / 2 : ℝ) (1 - η), g_lim t) ≤
          ∫ t in Set.Ioo (0 : ℝ) (1 - η), g_lim t :=
        MeasureTheory.setIntegral_mono_set (hg_int_sub η ⟨hη_pos, hη_lt⟩)
          ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hnn_g))
          (Eventually.of_forall hsub1)
      have hinv_int : IntegrableOn (fun t : ℝ ↦ c_floor * (1 - t)⁻¹)
          (Set.Ioo (1 / 2 : ℝ) (1 - η)) := by
        have hcont : ContinuousOn (fun t : ℝ ↦ c_floor * (1 - t)⁻¹) (Set.Icc (1 / 2 : ℝ) (1 - η)) := by
          intro t ht
          exact (continuousAt_const.mul ((continuous_const.sub continuous_id).continuousAt.inv₀
            (by dsimp; linarith [ht.2]))).continuousWithinAt
        exact (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
      have hle_pt : (∫ t in Set.Ioo (1 / 2 : ℝ) (1 - η), c_floor * (1 - t)⁻¹) ≤
          ∫ t in Set.Ioo (1 / 2 : ℝ) (1 - η), g_lim t := by
        refine MeasureTheory.setIntegral_mono_on hinv_int
          ((hg_int_sub η ⟨hη_pos, hη_lt⟩).mono_set hsub1) measurableSet_Ioo fun t ht ↦ ?_
        have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [hg_eq t ht01]
        have hexp1 : (U + 1) - 1 = U := by ring
        have hexp2 : (e + b - 1) - 1 = e + b - 2 := by ring
        rw [hexp1, hexp2]
        have htU_ge : (1 / 2 : ℝ) ^ U ≤ t ^ U :=
          Real.rpow_le_rpow (by norm_num) ht.1.le hU.le
        have h1mt_pos : 0 < 1 - t := by linarith [ht.2]
        have h1mt_le : 1 - t ≤ 1 := by linarith [ht.1]
        have h1mt_ge : (1 - t)⁻¹ ≤ (1 - t) ^ (e + b - 2) := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_ge h1mt_pos h1mt_le (by linarith)
        calc c_floor * (1 - t)⁻¹
            = (b * (ProbabilityTheory.beta U e)⁻¹) * ((1 / 2 : ℝ) ^ U * (1 - t)⁻¹) := by
              dsimp [c_floor]; ring
          _ ≤ (b * (ProbabilityTheory.beta U e)⁻¹) * (t ^ U * (1 - t) ^ (e + b - 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul htU_ge h1mt_ge (inv_nonneg.mpr h1mt_pos.le) (Real.rpow_nonneg (by linarith [ht.1]) U))
                (mul_nonneg hb.le (inv_nonneg.mpr hbeta_pos.le))
      have hlog_eval : (∫ t in Set.Ioo (1 / 2 : ℝ) (1 - η), c_floor * (1 - t)⁻¹) =
          c_floor * (M_target + 1) := by
        rw [MeasureTheory.integral_const_mul]
        congr 1
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hη_lt_quarter.le]
        let F_log : ℝ → ℝ := fun t ↦ -Real.log (1 - t)
        have hderiv : ∀ t ∈ Set.uIcc (1 / 2 : ℝ) (1 - η), HasDerivAt F_log ((1 - t)⁻¹) t := by
          intro t ht
          rw [Set.uIcc_of_le hη_lt_quarter.le] at ht
          have h1mt : 0 < 1 - t := by linarith [ht.2]
          have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
            simpa using (hasDerivAt_id' t).const_sub 1
          convert (hsub.log (ne_of_gt h1mt)).neg using 1
          field_simp [ne_of_gt h1mt]
        have hint_iv : IntervalIntegrable (fun t : ℝ ↦ (1 - t)⁻¹) volume (1 / 2) (1 - η) := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hη_lt_quarter.le]
          have hcont1 : ContinuousOn (fun t : ℝ ↦ (1 - t)⁻¹) (Set.Icc (1 / 2 : ℝ) (1 - η)) := by
            intro t ht
            exact ((continuous_const.sub continuous_id).continuousAt.inv₀
              (by dsimp; linarith [ht.2])).continuousWithinAt
          exact (hcont1.integrableOn_Icc).mono_set Ioo_subset_Icc_self
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
        dsimp [F_log, η]
        have h1 : 1 - (1 - (1 / 2 : ℝ) * Real.exp (-(M_target + 1))) =
            (1 / 2 : ℝ) * Real.exp (-(M_target + 1)) := by ring
        have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
        rw [h1, h2, Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
        ring
      have hgt : U * L_inf < c_floor * (M_target + 1) := by
        dsimp [M_target]
        rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hc_pos), mul_one]
        linarith
      exact lt_of_lt_of_le hgt (le_trans (hlog_eval ▸ hle_pt) hle_set)
  obtain ⟨η, hη_mem, hη_gt⟩ := hex_η
  -- Step 2: Take `ε = 1 / (n + 3) → 0⁺` (`q = 1 - ε`, `z = (1 - ε) / ε`) to find `z₁ > 0` with `J_U(z₁) > L_inf`.
  have hex_overshoot : ∃ z₁ > 0, L_inf < profileJ U e b U z₁ := by
    let εn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
    have hεn_zero : Tendsto εn atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 3) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
    have hεn_mem : ∀ n : ℕ, εn n ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
      intro n
      refine ⟨div_pos one_pos (by positivity), ?_⟩
      dsimp [εn]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    -- Difference quotient integral on `(0, 1 - η)` converges to `∫_{(0, 1 - η)} b t (1 - t)^(b - 1) betaPDFReal U e t`.
    let DQ : ℕ → ℝ → ℝ := fun n t ↦
      (((1 - t + εn n * t) ^ b - (1 - t) ^ b) / εn n) * ProbabilityTheory.betaPDFReal U e t
    let C_η : ℝ := b * max (η ^ (b - 1)) 1
    have hDQ_bound : ∀ n : ℕ, ∀ t ∈ Set.Ioo (0 : ℝ) (1 - η),
        0 ≤ DQ n t ∧ DQ n t ≤ C_η * ProbabilityTheory.betaPDFReal U e t := by
      intro n t ht
      have hε := hεn_mem n
      have h1mt_lb : η ≤ 1 - t := by linarith [ht.2]
      have h1mt_pos : 0 < 1 - t := lt_of_lt_of_le hη_mem.1 h1mt_lb
      have hpdf_pos := ProbabilityTheory.betaPDFReal_pos ht.1 (by linarith [ht.2, hη_mem.1]) hU he0
      -- Apply MVT to `u ↦ (1 - t + u * t)^b` on `[0, εn n]`.
      let ψ : ℝ → ℝ := fun u ↦ (1 - t + u * t) ^ b
      have hψ_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (εn n),
          HasDerivAt ψ (b * t * (1 - t + u * t) ^ (b - 1)) u := by
        intro u hu
        have hbase : 0 < 1 - t + u * t := by nlinarith [ht.1, hu.1]
        have hlin : HasDerivAt (fun w : ℝ ↦ 1 - t + w * t) t u := by
          simpa using ((hasDerivAt_id' u).mul_const t).const_add (1 - t)
        convert hlin.rpow_const (p := b) (Or.inl (ne_of_gt hbase)) using 1
        ring
      have hψ_cont : ContinuousOn ψ (Set.Icc 0 (εn n)) :=
        fun u hu ↦ (hψ_deriv u hu).continuousAt.continuousWithinAt
      have hψ_diff : ∀ u ∈ Set.Ioo (0 : ℝ) (εn n),
          HasDerivAt ψ (b * t * (1 - t + u * t) ^ (b - 1)) u :=
        fun u hu ↦ hψ_deriv u ⟨hu.1.le, hu.2.le⟩
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope ψ _ hε.1 hψ_cont hψ_diff
      dsimp [ψ] at hξ_eq
      rw [zero_mul, add_zero, sub_zero] at hξ_eq
      have hbase_ξ : η ≤ 1 - t + ξ * t := by nlinarith [ht.1, hξ_mem.1]
      have hbase_ub : 1 - t + ξ * t ≤ 1 := by
        have : ξ < 1 := lt_trans hξ_mem.2 (by linarith [hε.2])
        nlinarith [ht.1]
      have hnn_slope : 0 ≤ ((1 - t + εn n * t) ^ b - (1 - t) ^ b) / εn n := by
        rw [← hξ_eq]
        exact mul_nonneg (mul_nonneg hb.le ht.1.le) (Real.rpow_nonneg (by linarith [hη_mem.1]) _)
      have hub_rpow : (1 - t + ξ * t) ^ (b - 1) ≤ max (η ^ (b - 1)) 1 := by
        rcases le_or_gt 0 (b - 1) with hq | hq
        · exact le_trans (Real.rpow_le_one (by linarith [hη_mem.1]) hbase_ub hq) (le_max_right _ _)
        · exact le_trans (Real.rpow_le_rpow_of_nonpos hη_mem.1 hbase_ξ hq.le) (le_max_left _ _)
      have hub_slope : ((1 - t + εn n * t) ^ b - (1 - t) ^ b) / εn n ≤ C_η := by
        rw [← hξ_eq]
        have hmax_nn : 0 ≤ max (η ^ (b - 1)) 1 := le_trans zero_le_one (le_max_right _ _)
        calc b * t * (1 - t + ξ * t) ^ (b - 1)
            ≤ b * (1 * max (η ^ (b - 1)) 1) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul (ht.2.le.trans (by linarith [hη_mem.1] : 1 - η ≤ 1)) hub_rpow
                  (Real.rpow_nonneg (by linarith [hη_mem.1]) _) zero_le_one) hb.le
          _ = C_η := by dsimp [C_η]; ring
      refine ⟨mul_nonneg hnn_slope hpdf_pos.le,
        mul_le_mul_of_nonneg_right hub_slope hpdf_pos.le⟩
    have hsub_η : Set.Ioo (0 : ℝ) (1 - η) ⊆ Set.Ioo (0 : ℝ) 1 :=
      fun t ht ↦ ⟨ht.1, by linarith [ht.2, hη_mem.1]⟩
    have hDQ_tend : Tendsto (fun n ↦ ∫ t in Set.Ioo (0 : ℝ) (1 - η), DQ n t) atTop
        (𝓝 (∫ t in Set.Ioo (0 : ℝ) (1 - η),
          b * t * (1 - t) ^ (b - 1) * ProbabilityTheory.betaPDFReal U e t)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun t ↦ C_η * ProbabilityTheory.betaPDFReal U e t)
        (fun n ↦ ?_) (((integrableOn_betaPDFReal_Ioo hU he0).mono_set hsub_η).const_mul C_η)
        (fun n ↦ ?_) ?_
      · have hcont : ContinuousOn (DQ n) (Set.Ioo (0 : ℝ) (1 - η)) := by
          refine ContinuousOn.congr (f := fun t ↦
              (((1 - t + εn n * t) ^ b - (1 - t) ^ b) / εn n) *
                ((ProbabilityTheory.beta U e)⁻¹ * (t ^ (U - 1) * (1 - t) ^ (e - 1)))) ?_
            (fun t ht ↦ by dsimp [DQ]; rw [betaPDFReal_eq_on_Ioo (hsub_η ht)])
          intro t ht
          have h1mt : 0 < 1 - t := by linarith [ht.2, hη_mem.1]
          have h1mtε : 0 < 1 - t + εn n * t := by nlinarith [ht.1, (hεn_mem n).1]
          refine ((((ContinuousAt.rpow
            ((continuous_const.sub continuous_id).add (continuous_const.mul continuous_id)).continuousAt
            continuousAt_const (Or.inl (ne_of_gt h1mtε))).sub
            (ContinuousAt.rpow (continuous_const.sub continuous_id).continuousAt continuousAt_const
              (Or.inl (ne_of_gt h1mt)))).div_const _).mul
            (continuousAt_const.mul ((ContinuousAt.rpow continuousAt_id continuousAt_const
              (Or.inl (ne_of_gt ht.1))).mul
              (ContinuousAt.rpow (continuous_const.sub continuous_id).continuousAt continuousAt_const
                (Or.inl (ne_of_gt h1mt)))))).continuousWithinAt
        exact hcont.aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (hDQ_bound n t ht).1]
        exact (hDQ_bound n t ht).2
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have h1mt : 0 < 1 - t := by linarith [ht.2, hη_mem.1]
        have hd : HasDerivAt (fun u : ℝ ↦ (1 - t + u * t) ^ b) (b * t * (1 - t) ^ (b - 1)) 0 := by
          have hlin : HasDerivAt (fun u : ℝ ↦ 1 - t + u * t) t 0 := by
            simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const t).const_add (1 - t)
          have h0_ne : (1 : ℝ) - t + 0 * t ≠ 0 := by linarith [h1mt]
          convert hlin.rpow_const (p := b) (Or.inl h0_ne) using 1
          rw [zero_mul, add_zero]; ring
        have hslope := hd.tendsto_slope_zero_right.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hεn_zero
            (Eventually.of_forall fun n ↦ (hεn_mem n).1))
        have hslope' : Tendsto (fun n ↦ ((1 - t + εn n * t) ^ b - (1 - t) ^ b) / εn n) atTop
            (𝓝 (b * t * (1 - t) ^ (b - 1))) := by
          refine hslope.congr fun n ↦ ?_
          dsimp [Function.comp_def]
          rw [zero_add, zero_mul, add_zero, inv_mul_eq_div]
        exact hslope'.mul_const (ProbabilityTheory.betaPDFReal U e t)
    -- Also `((1 - εn n)^U - 1) / εn n → -U` and `(1 - εn n)^U → 1`.
    have h1mεU_tend : Tendsto (fun n ↦ (1 - εn n) ^ U) atTop (𝓝 1) := by
      have hc : ContinuousAt (fun w : ℝ ↦ w ^ U) 1 :=
        ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl one_ne_zero)
      have harg : Tendsto (fun n ↦ 1 - εn n) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hεn_zero
      have h1 := hc.tendsto.comp harg
      rw [Real.one_rpow] at h1
      exact h1.congr (fun _ ↦ rfl)
    have hU_slope : Tendsto (fun n ↦ (1 - (1 - εn n) ^ U) / εn n) atTop (𝓝 U) := by
      have hd : HasDerivAt (fun u : ℝ ↦ 1 - (1 - u) ^ U) U 0 := by
        have hlin : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).const_sub 1
        convert (hlin.rpow_const (p := U) (Or.inl (by norm_num))).const_sub 1 using 1
        simp
      have hs := hd.tendsto_slope_zero_right.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hεn_zero
          (Eventually.of_forall fun n ↦ (hεn_mem n).1))
      refine hs.congr fun n ↦ ?_
      dsimp [Function.comp_def]
      rw [zero_add, sub_zero, Real.one_rpow, sub_self, sub_zero, inv_mul_eq_div]
    -- Combine limits: `(1 - εn)^U * ∫_{(0,1-η)} DQ n - ((1 - (1 - εn)^U) / εn) * L_inf → ∫_{(0,1-η)} g_lim - U * L_inf > 0`.
    have hdiff_tend := (h1mεU_tend.mul hDQ_tend).sub (hU_slope.mul_const L_inf)
    rw [one_mul] at hdiff_tend
    have hlim_pos : 0 < (∫ t in Set.Ioo (0 : ℝ) (1 - η),
        b * t * (1 - t) ^ (b - 1) * ProbabilityTheory.betaPDFReal U e t) - U * L_inf :=
      sub_pos.mpr hη_gt
    obtain ⟨n, hn_pos⟩ := (hdiff_tend.eventually (Ioi_mem_nhds hlim_pos)).exists
    set ε := εn n
    have hε := hεn_mem n
    let q : ℝ := 1 - ε
    have hq_pos : 0 < q := by dsimp [q]; linarith [hε.2]
    let z₁ : ℝ := q / ε
    have hz₁_pos : 0 < z₁ := div_pos hq_pos hε.1
    have hε_ne : ε ≠ 0 := ne_of_gt hε.1
    have hq_of_z₁ : z₁ / (1 + z₁) = q := by
      have h1 : 1 + z₁ = ε⁻¹ := by
        dsimp [z₁, q]
        calc 1 + (1 - ε) / ε = ε / ε + (1 - ε) / ε := by rw [div_self hε_ne]
          _ = 1 / ε := by rw [← add_div]; ring
          _ = ε⁻¹ := one_div ε
      rw [h1]; dsimp [z₁]; rw [div_eq_mul_inv, inv_inv, div_mul_cancel₀ _ hε_ne]
    -- Show `(J_U(z₁) - L_inf) / ε ≥ (1 - ε)^U * ∫_{(0, 1 - η)} DQ n t - ((1 - (1 - ε)^U) / ε) * L_inf > 0`.
    have hJU_z₁ : profileJ U e b U z₁ =
        q ^ U * ∫ t in Set.Ioo (0 : ℝ) 1,
          (1 - q * t) ^ b * ProbabilityTheory.betaPDFReal U e t := by
      unfold profileJ
      rw [hypergeomKernel_euler_transform hU he0 hb hz₁_pos.le, ← mul_assoc]
      have h1z₁ : 0 < 1 + z₁ := by linarith
      have hpow : z₁ ^ U * (1 + z₁) ^ (-U) = q ^ U := by
        rw [Real.rpow_neg h1z₁.le, ← Real.inv_rpow h1z₁.le,
          ← Real.mul_rpow hz₁_pos.le (inv_nonneg.mpr h1z₁.le), ← div_eq_mul_inv, hq_of_z₁]
      rw [hpow, hq_of_z₁]
    have hL_int : L_inf = ∫ t in Set.Ioo (0 : ℝ) 1,
        (1 - t) ^ b * ProbabilityTheory.betaPDFReal U e t := by
      dsimp [L_inf]
      have hcongr : (∫ t in Set.Ioo (0 : ℝ) 1,
          (1 - t) ^ b * ProbabilityTheory.betaPDFReal U e t) =
          (ProbabilityTheory.beta U e)⁻¹ * ∫ t in Set.Ioo (0 : ℝ) 1,
            t ^ (U - 1) * (1 - t) ^ (e + b - 1) := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        rw [betaPDFReal_eq_on_Ioo ht]
        have h1mt : 0 < 1 - t := by linarith [ht.2]
        have hpow : (1 - t) ^ b * (1 - t) ^ (e - 1) = (1 - t) ^ (e + b - 1) := by
          rw [← Real.rpow_add h1mt]; congr 1; ring
        calc (1 - t) ^ b * ((ProbabilityTheory.beta U e)⁻¹ * (t ^ (U - 1) * (1 - t) ^ (e - 1)))
            = (ProbabilityTheory.beta U e)⁻¹ * (t ^ (U - 1) * ((1 - t) ^ b * (1 - t) ^ (e - 1))) := by ring
          _ = _ := by rw [hpow]
      rw [hcongr, real_betaIntegral_eq hU (by linarith), div_eq_inv_mul]
    have hint1 : IntegrableOn (fun t ↦ (1 - q * t) ^ b * ProbabilityTheory.betaPDFReal U e t)
        (Set.Ioo (0 : ℝ) 1) := by
      have hcont : ContinuousOn (fun t ↦ (1 - q * t) ^ b * ProbabilityTheory.betaPDFReal U e t)
          (Set.Ioo (0 : ℝ) 1) := by
        refine ContinuousOn.congr (f := fun t ↦ (ProbabilityTheory.beta U e)⁻¹ *
            ((1 - q * t) ^ b * (t ^ (U - 1) * (1 - t) ^ (e - 1)))) ?_
          (fun t ht ↦ by rw [betaPDFReal_eq_on_Ioo ht]; ring)
        intro t ht
        have hdv : 0 < 1 - q * t := by dsimp [q]; nlinarith [ht.1, ht.2, hε.1, hε.2]
        have h1mt : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
        exact (continuousAt_const.mul ((ContinuousAt.rpow
          (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
          continuousAt_const (Or.inl (ne_of_gt hdv))).mul
          ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt ht.1))).mul
            (ContinuousAt.rpow (continuous_const.sub continuous_id).continuousAt continuousAt_const
              (Or.inl h1mt))))).continuousWithinAt
      refine Integrable.mono' (integrableOn_betaPDFReal_Ioo hU he0)
        (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hdv : 0 < 1 - q * t := by dsimp [q]; nlinarith [ht.1, ht.2, hε.1, hε.2]
      have hpdf := ProbabilityTheory.betaPDFReal_pos ht.1 ht.2 hU he0
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hdv.le b) hpdf.le)]
      calc (1 - q * t) ^ b * ProbabilityTheory.betaPDFReal U e t
          ≤ 1 * ProbabilityTheory.betaPDFReal U e t :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_one hdv.le (by nlinarith [hq_pos, ht.1]) hb.le) hpdf.le
        _ = _ := one_mul _
    have hint0 : IntegrableOn (fun t ↦ (1 - t) ^ b * ProbabilityTheory.betaPDFReal U e t)
        (Set.Ioo (0 : ℝ) 1) := by
      have hcont : ContinuousOn (fun t ↦ (1 - t) ^ b * ProbabilityTheory.betaPDFReal U e t)
          (Set.Ioo (0 : ℝ) 1) := by
        refine ContinuousOn.congr (f := fun t ↦ (ProbabilityTheory.beta U e)⁻¹ *
            ((1 - t) ^ b * (t ^ (U - 1) * (1 - t) ^ (e - 1)))) ?_
          (fun t ht ↦ by rw [betaPDFReal_eq_on_Ioo ht]; ring)
        intro t ht
        have h1mt : 0 < 1 - t := by linarith [ht.2]
        exact (continuousAt_const.mul ((ContinuousAt.rpow
          (continuous_const.sub continuous_id).continuousAt continuousAt_const (Or.inl (ne_of_gt h1mt))).mul
          ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt ht.1))).mul
            (ContinuousAt.rpow (continuous_const.sub continuous_id).continuousAt continuousAt_const
              (Or.inl (ne_of_gt h1mt)))))).continuousWithinAt
      refine Integrable.mono' (integrableOn_betaPDFReal_Ioo hU he0)
        (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have hpdf := ProbabilityTheory.betaPDFReal_pos ht.1 ht.2 hU he0
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg h1mt.le b) hpdf.le)]
      calc (1 - t) ^ b * ProbabilityTheory.betaPDFReal U e t
          ≤ 1 * ProbabilityTheory.betaPDFReal U e t :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_one h1mt.le (by linarith [ht.1]) hb.le) hpdf.le
        _ = _ := one_mul _
    have hDQ_full_int : IntegrableOn (DQ n) (Set.Ioo (0 : ℝ) 1) := by
      have h1 : IntegrableOn (fun t ↦ (ε⁻¹) * (((1 - q * t) ^ b * ProbabilityTheory.betaPDFReal U e t) -
          ((1 - t) ^ b * ProbabilityTheory.betaPDFReal U e t))) (Set.Ioo (0 : ℝ) 1) :=
        (hint1.sub hint0).const_mul (ε⁻¹)
      refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
      dsimp [DQ, q, ε]
      have hqt : 1 - (1 - εn n) * t = 1 - t + εn n * t := by ring
      rw [hqt]; ring
    have hDQ_nn_full : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ DQ n t := by
      intro t ht
      dsimp [DQ]
      have h1mt_pos : 0 < 1 - t := by linarith [ht.2]
      have hle_pow : (1 - t) ^ b ≤ (1 - t + εn n * t) ^ b :=
        Real.rpow_le_rpow h1mt_pos.le (by nlinarith [ht.1, hε.1]) hb.le
      exact mul_nonneg (div_nonneg (sub_nonneg.mpr hle_pow) hε.1.le)
        (ProbabilityTheory.betaPDFReal_pos ht.1 ht.2 hU he0).le
    have hDQ_ge_sub : (∫ t in Set.Ioo (0 : ℝ) (1 - η), DQ n t) ≤
        ∫ t in Set.Ioo (0 : ℝ) 1, DQ n t :=
      MeasureTheory.setIntegral_mono_set hDQ_full_int
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hDQ_nn_full))
        (Eventually.of_forall hsub_η)
    have hDQ_eval : (∫ t in Set.Ioo (0 : ℝ) 1, DQ n t) =
        ((∫ t in Set.Ioo (0 : ℝ) 1, (1 - q * t) ^ b * ProbabilityTheory.betaPDFReal U e t) - L_inf) / ε := by
      rw [hL_int, ← MeasureTheory.integral_sub hint1 hint0, div_eq_inv_mul, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      dsimp [DQ, q, ε]
      have hqt : 1 - (1 - εn n) * t = 1 - t + εn n * t := by ring
      rw [hqt]; ring
    have hquot_eq : (profileJ U e b U z₁ - L_inf) / ε =
        q ^ U * (∫ t in Set.Ioo (0 : ℝ) 1, DQ n t) - ((1 - q ^ U) / ε) * L_inf := by
      rw [hJU_z₁, hDQ_eval]
      field_simp [ne_of_gt hε.1]; ring
    have hquot_pos : 0 < (profileJ U e b U z₁ - L_inf) / ε := by
      rw [hquot_eq]
      have hqU_nn : 0 ≤ q ^ U := Real.rpow_nonneg hq_pos.le U
      have hle : q ^ U * (∫ t in Set.Ioo (0 : ℝ) (1 - η), DQ n t) - ((1 - q ^ U) / ε) * L_inf ≤
          q ^ U * (∫ t in Set.Ioo (0 : ℝ) 1, DQ n t) - ((1 - q ^ U) / ε) * L_inf :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hDQ_ge_sub hqU_nn) _
      exact lt_of_lt_of_le hn_pos hle
    refine ⟨z₁, hz₁_pos, ?_⟩
    have : 0 < profileJ U e b U z₁ - L_inf := by
      have hmul := mul_pos hquot_pos hε.1
      rwa [div_mul_cancel₀ _ hε_ne] at hmul
    linarith
  obtain ⟨z₁, hz₁_pos, hJU_z₁_gt⟩ := hex_overshoot
  -- Step 3: Since `J_U(z) → L_inf < J_U(z₁)`, there exists `z₂ > z₁` with `J_U'(z₂) < 0` (`R(z₂) > U`).
  have htend_U := tendsto_profileJ_U_atTop hU he0 hb
  have hex_R_gt : ∃ z₂ > 0, U < kernelElasticity U e b z₂ := by
    have hex_deriv_neg : ∃ z₂ > z₁, profileJDeriv1 U e b U z₂ < 0 := by
      by_contra hno
      push Not at hno
      have hmono : MonotoneOn (profileJ U e b U) (Set.Ici z₁) := by
        have hcont : ContinuousOn (profileJ U e b U) (Set.Ici z₁) :=
          (continuousOn_profileJ_Ici hU he0.le hU.le).mono fun z hz ↦ le_trans hz₁_pos.le hz
        have hdiff : DifferentiableOn ℝ (profileJ U e b U) (interior (Set.Ici z₁)) := by
          rw [interior_Ici]
          intro z hz
          exact (hasDerivAt_profileJ hU he0.le (lt_trans hz₁_pos hz)).differentiableAt.differentiableWithinAt
        refine monotoneOn_of_deriv_nonneg (convex_Ici z₁) hcont hdiff ?_
        rw [interior_Ici]
        intro z hz
        rw [(hasDerivAt_profileJ hU he0.le (lt_trans hz₁_pos hz)).deriv]
        exact hno z hz
      have hev_lt : ∀ᶠ z in atTop, profileJ U e b U z < profileJ U e b U z₁ :=
        htend_U.eventually (Iio_mem_nhds hJU_z₁_gt)
      obtain ⟨z, hz_lt, hz_ge⟩ := (hev_lt.and (eventually_ge_atTop z₁)).exists
      exact absurd (hmono (le_refl z₁) hz_ge hz_ge) (not_le.mpr hz_lt)
    obtain ⟨z₂, hz₂_gt, hJ'_neg⟩ := hex_deriv_neg
    have hz₂_pos : 0 < z₂ := lt_trans hz₁_pos hz₂_gt
    refine ⟨z₂, hz₂_pos, ?_⟩
    have hid := mul_profileJDeriv1_eq_sub_elasticity (s := U) hU he0.le hb hz₂_pos
    have hJU_pos : 0 < profileJ U e b U z₂ :=
      mul_pos (Real.rpow_pos_of_pos hz₂_pos U) (hypergeomKernel_pos hU he0.le hb (by linarith))
    have hprod_neg : profileJ U e b U z₂ * (U - kernelElasticity U e b z₂) < 0 := by
      rw [mul_comm, ← hid]; exact mul_neg_of_pos_of_neg hz₂_pos hJ'_neg
    have hsub_neg : U - kernelElasticity U e b z₂ < 0 :=
      neg_of_mul_neg_right hprod_neg hJU_pos.le
    linarith
  obtain ⟨z₂, hz₂_pos, hR_z₂_gt⟩ := hex_R_gt
  -- Step 4: If `R'(z) ≥ 0` for all `z > 0`, `R(z) ≥ R(z₂) = U + δ` on `[z₂, ∞)`, forcing `J_{U+δ}`
  -- to be nonincreasing on `[z₂, ∞)`, so `J_U(z) ≤ z₂^δ J_U(z₂) z^(-δ) → 0`, contradicting `J_U(z) → L_inf > 0`.
  by_contra hno_neg
  push Not at hno_neg
  have hR_mono : MonotoneOn (kernelElasticity U e b) (Set.Ici z₂) := by
    have hcont : ContinuousOn (kernelElasticity U e b) (Set.Ici z₂) :=
      fun z hz ↦ (hasDerivAt_kernelElasticity hU he0.le hb (by linarith [lt_of_lt_of_le hz₂_pos hz])).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (kernelElasticity U e b) (interior (Set.Ici z₂)) := by
      rw [interior_Ici]
      intro z hz
      exact (hasDerivAt_kernelElasticity hU he0.le hb (by linarith [lt_trans hz₂_pos hz])).differentiableAt.differentiableWithinAt
    refine monotoneOn_of_deriv_nonneg (convex_Ici z₂) hcont hdiff ?_
    rw [interior_Ici]
    intro z hz
    have hz_pos : 0 < z := lt_trans hz₂_pos hz
    rw [(hasDerivAt_kernelElasticity hU he0.le hb (by linarith)).deriv]
    exact hno_neg z hz_pos
  set s_hi := kernelElasticity U e b z₂
  have hs_hi_pos : 0 < s_hi := lt_trans hU hR_z₂_gt
  set δ := s_hi - U
  have hδ_pos : 0 < δ := sub_pos.mpr hR_z₂_gt
  have hJ_anti : AntitoneOn (profileJ U e b s_hi) (Set.Ici z₂) := by
    have hcont : ContinuousOn (profileJ U e b s_hi) (Set.Ici z₂) :=
      (continuousOn_profileJ_Ici hU he0.le hs_hi_pos.le).mono fun z hz ↦ le_trans hz₂_pos.le hz
    have hdiff : DifferentiableOn ℝ (profileJ U e b s_hi) (interior (Set.Ici z₂)) := by
      rw [interior_Ici]
      intro z hz
      exact (hasDerivAt_profileJ hU he0.le (lt_trans hz₂_pos hz)).differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Ici z₂) hcont hdiff ?_
    rw [interior_Ici]
    intro z hz
    rw [mem_Ioi] at hz
    have hz_pos : 0 < z := lt_trans hz₂_pos hz
    rw [(hasDerivAt_profileJ hU he0.le hz_pos).deriv]
    have hid := mul_profileJDeriv1_eq_sub_elasticity (s := s_hi) hU he0.le hb hz_pos
    have hz_mem : z ∈ Set.Ici z₂ := le_of_lt hz
    have hRz_ge : s_hi ≤ kernelElasticity U e b z := hR_mono (le_refl z₂) hz_mem (le_of_lt hz)
    have hJ_pos : 0 < profileJ U e b s_hi z :=
      mul_pos (Real.rpow_pos_of_pos hz_pos s_hi) (hypergeomKernel_pos hU he0.le hb (by linarith))
    have hprod_nonpos : z * profileJDeriv1 U e b s_hi z ≤ 0 := by
      rw [hid]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hJ_pos.le
    exact nonpos_of_mul_nonpos_right hprod_nonpos hz_pos
  -- Bound `J_U(z) ≤ (profileJ U e b s_hi z₂) * z^(-δ)` on `[z₂, ∞)`.
  have hJU_zero : Tendsto (profileJ U e b U) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun z : ℝ ↦ profileJ U e b s_hi z₂ * z ^ (-δ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hδ_pos).const_mul (profileJ U e b s_hi z₂)
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      exact (mul_pos (Real.rpow_pos_of_pos hz U) (hypergeomKernel_pos hU he0.le hb (by linarith))).le
    · filter_upwards [eventually_ge_atTop z₂] with z hz
      have hz_pos : 0 < z := lt_of_lt_of_le hz₂_pos hz
      have hle := hJ_anti (le_refl z₂) hz hz
      have hrel : profileJ U e b U z = profileJ U e b s_hi z * z ^ (-δ) := by
        unfold profileJ
        have hpow : z ^ s_hi * z ^ (-δ) = z ^ U := by
          rw [← Real.rpow_add hz_pos]; congr 1; dsimp [δ]; ring
        calc z ^ U * hypergeomKernel U e b z
            = (z ^ s_hi * z ^ (-δ)) * hypergeomKernel U e b z := by rw [hpow]
          _ = (z ^ s_hi * hypergeomKernel U e b z) * z ^ (-δ) := by ring
      rw [hrel]
      exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hz_pos.le _)
  have hzero_eq_L : (0 : ℝ) = L_inf := tendsto_nhds_unique hJU_zero htend_U
  linarith

/-- **Main Theorem Part 3 (Sharp `TP₂` Boundary)**:
The El-Bassiouny–Jones bivariate F density is totally positive of order two (`TP₂`) on `(0, ∞)²`
if and only if `ν₂ - ν₁ = 0 ∨ 2 ≤ ν₂ - ν₁`.
Throughout `ν₂ - ν₁ ∈ {0} ∪ [2, ∞)`, its mixed log derivative is strictly positive at every
interior point `(F₁, F₂) ∈ (0, ∞)²`, and every nondegenerate interior rectangle has strictly
positive `2 × 2` determinant.
Whenever `0 < ν₂ - ν₁ < 2`, there exists a nondegenerate interior rectangle with strictly negative
`2 × 2` determinant. -/
theorem bivariate_f_tp2_sharp_boundary {n₁ n₂ ν₁ ν₂ : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hν₁ : 0 < ν₁) (hν₂ : ν₁ ≤ ν₂) :
    (IsTP2OnOpenQuadrant (bivariateFDensity n₁ n₂ ν₁ ν₂) ↔
      (ν₂ - ν₁ = 0 ∨ 2 ≤ ν₂ - ν₁)) ∧
    ((ν₂ - ν₁ = 0 ∨ 2 ≤ ν₂ - ν₁) →
      (∀ F₁ > 0, ∀ F₂ > 0,
        0 < deriv (fun u₁ ↦ deriv (fun u₂ ↦ Real.log (bivariateFDensity n₁ n₂ ν₁ ν₂ u₁ u₂)) F₂) F₁) ∧
      (∀ ⦃F₁ F₁' F₂ F₂' : ℝ⦄, 0 < F₁ → F₁ < F₁' → 0 < F₂ → F₂ < F₂' →
        0 < bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂ * bivariateFDensity n₁ n₂ ν₁ ν₂ F₁' F₂' -
          bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂' * bivariateFDensity n₁ n₂ ν₁ ν₂ F₁' F₂)) ∧
    (0 < ν₂ - ν₁ ∧ ν₂ - ν₁ < 2 →
      ∃ F₁ F₁' F₂ F₂' : ℝ, 0 < F₁ ∧ F₁ < F₁' ∧ 0 < F₂ ∧ F₂ < F₂' ∧
        bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂ * bivariateFDensity n₁ n₂ ν₁ ν₂ F₁' F₂' -
          bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂' * bivariateFDensity n₁ n₂ ν₁ ν₂ F₁' F₂ < 0) := by
  have hν₂_pos : 0 < ν₂ := lt_of_lt_of_le hν₁ hν₂
  have hU : 0 < n₁ / 2 + ν₁ / 2 := by linarith
  have hb : 0 < n₂ / 2 := by linarith
  have hsuff : (ν₂ - ν₁ = 0 ∨ 2 ≤ ν₂ - ν₁) →
      (∀ F₁ > 0, ∀ F₂ > 0,
        0 < deriv (fun u₁ ↦ deriv (fun u₂ ↦ Real.log (bivariateFDensity n₁ n₂ ν₁ ν₂ u₁ u₂)) F₂) F₁) ∧
      (∀ ⦃F₁ F₁' F₂ F₂' : ℝ⦄, 0 < F₁ → F₁ < F₁' → 0 < F₂ → F₂ < F₂' →
        0 < bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂ * bivariateFDensity n₁ n₂ ν₁ ν₂ F₁' F₂' -
          bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂' * bivariateFDensity n₁ n₂ ν₁ ν₂ F₁' F₂) := by
    intro hreg
    have he_case : (ν₂ - ν₁) / 2 = 0 ∨ 1 ≤ (ν₂ - ν₁) / 2 := by
      rcases hreg with h0 | h2
      · left; linarith
      · right; linarith
    have hR'_pos : ∀ z > 0,
        0 < kernelElasticityDeriv (n₁ / 2 + ν₁ / 2) ((ν₂ - ν₁) / 2) (n₂ / 2) z :=
      fun z hz ↦ kernelElasticityDeriv_pos_of_zero_or_one_le hU hb he_case hz
    refine ⟨fun F₁ hF₁ F₂ hF₂ ↦ ?_, fun F₁ F₁' F₂ F₂' hF₁ hF₁' hF₂ hF₂' ↦
      rectangle_det_pos_of_elasticityDeriv_pos hn₁ hn₂ hν₁ hν₂ hR'_pos hF₁ hF₁' hF₂ hF₂'⟩
    have hmix := mixed_log_deriv_bivariateFDensity hn₁ hn₂ hν₁ hν₂ hF₁ hF₂
    dsimp only at hmix
    rw [hmix]
    have hz_pos : 0 < (n₁ * F₁ / ν₁) / (1 + n₂ * F₂ / ν₂) :=
      div_pos (div_pos (mul_pos hn₁ hF₁) hν₁)
        (by have := div_pos (mul_pos hn₂ hF₂) hν₂_pos; linarith)
    have hscale_pos : 0 < n₁ * n₂ / (ν₁ * ν₂ * (1 + n₂ * F₂ / ν₂) ^ 2) :=
      div_pos (mul_pos hn₁ hn₂)
        (mul_pos (mul_pos hν₁ hν₂_pos)
          (pow_pos (by have := div_pos (mul_pos hn₂ hF₂) hν₂_pos; linarith) 2))
    exact mul_pos hscale_pos (hR'_pos _ hz_pos)
  have hfail : 0 < ν₂ - ν₁ ∧ ν₂ - ν₁ < 2 →
      ∃ F₁ F₁' F₂ F₂' : ℝ, 0 < F₁ ∧ F₁ < F₁' ∧ 0 < F₂ ∧ F₂ < F₂' ∧
        bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂ * bivariateFDensity n₁ n₂ ν₁ ν₂ F₁' F₂' -
          bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂' * bivariateFDensity n₁ n₂ ν₁ ν₂ F₁' F₂ < 0 := by
    rintro ⟨hgt0, hlt2⟩
    obtain ⟨z₀, hz₀_pos, hR'_neg⟩ := exists_kernelElasticityDeriv_neg_of_lt_one hU hb
      (by linarith : 0 < (ν₂ - ν₁) / 2) (by linarith : (ν₂ - ν₁) / 2 < 1)
    exact exists_rectangle_det_neg_of_elasticityDeriv_neg hn₁ hn₂ hν₁ hν₂ hz₀_pos hR'_neg
  refine ⟨⟨?_, fun hreg ↦ ?_⟩, hsuff, hfail⟩
  · intro htp2
    by_contra hnot
    push Not at hnot
    have hgap : 0 < ν₂ - ν₁ ∧ ν₂ - ν₁ < 2 :=
      ⟨lt_of_le_of_ne (sub_nonneg.mpr hν₂) (Ne.symm hnot.1), hnot.2⟩
    obtain ⟨F₁, F₁', F₂, F₂', hF₁, hF₁', hF₂, hF₂', hneg⟩ := hfail hgap
    have hle := htp2 hF₁ hF₁' hF₂ hF₂'
    linarith
  · intro F₁ F₁' F₂ F₂' hF₁ hF₁' hF₂ hF₂'
    have hpos := (hsuff hreg).2 hF₁ hF₁' hF₂ hF₂'
    linarith

/-! ## Section 7: Conditional Bimodality Counterexample (`F₂ | F₁ = 100` and Open Neighborhood) -/

/-- A function `g : ℝ → ℝ` on `(0, ∞)` has **exactly two strict modes separated by a strict
local minimum**: there exist `0 < m₁ < u < m₂` dividing `(0, ∞)` into four strict monotonicity
intervals `(0, m₁]`, `[m₁, u]`, `[u, m₂]`, `[m₂, ∞)`, making `m₁, m₂` strict local maxima on
`(0, u)` and `(u, ∞)` (and the unique local maxima of `g` on `(0, ∞)`) and `u` a strict local
minimum on `(m₁, m₂)` (and the unique local minimum of `g` on `(0, ∞)`). -/
def HasTwoStrictModesSeparatedByStrictMin (g : ℝ → ℝ) : Prop :=
  ∃ m₁ u m₂ : ℝ,
    0 < m₁ ∧ m₁ < u ∧ u < m₂ ∧
    StrictMonoOn g (Set.Ioc 0 m₁) ∧
    StrictAntiOn g (Set.Icc m₁ u) ∧
    StrictMonoOn g (Set.Icc u m₂) ∧
    StrictAntiOn g (Set.Ici m₂) ∧
    (∀ x ∈ Set.Ioo 0 u, x ≠ m₁ → g x < g m₁) ∧
    (∀ x ∈ Set.Ioo m₁ m₂, x ≠ u → g u < g x) ∧
    (∀ x ∈ Set.Ioi u, x ≠ m₂ → g x < g m₂) ∧
    (∀ x ∈ Set.Ioi (0 : ℝ), IsLocalMaxOn g (Set.Ioi 0) x ↔ (x = m₁ ∨ x = m₂)) ∧
    (∀ x ∈ Set.Ioi (0 : ℝ), IsLocalMinOn g (Set.Ioi 0) x ↔ x = u)

lemma hasTwoStrictModes_of_four_intervals {g : ℝ → ℝ} {m₁ u m₂ : ℝ}
    (hm₁ : 0 < m₁) (hmu : m₁ < u) (hum₂ : u < m₂)
    (hmono1 : StrictMonoOn g (Set.Ioc 0 m₁))
    (hanti1 : StrictAntiOn g (Set.Icc m₁ u))
    (hmono2 : StrictMonoOn g (Set.Icc u m₂))
    (hanti2 : StrictAntiOn g (Set.Ici m₂)) :
    HasTwoStrictModesSeparatedByStrictMin g := by
  have hu_pos : 0 < u := lt_trans hm₁ hmu
  have hm₂_pos : 0 < m₂ := lt_trans hu_pos hum₂
  have hpeak1 : ∀ x ∈ Set.Ioo 0 u, x ≠ m₁ → g x < g m₁ := by
    intro x hx hne
    rcases lt_trichotomy x m₁ with hlt | rfl | hgt
    · exact hmono1 ⟨hx.1, hlt.le⟩ ⟨hm₁, le_refl m₁⟩ hlt
    · exact absurd rfl hne
    · exact hanti1 ⟨le_refl m₁, hmu.le⟩ ⟨hgt.le, hx.2.le⟩ hgt
  have hvalley : ∀ x ∈ Set.Ioo m₁ m₂, x ≠ u → g u < g x := by
    intro x hx hne
    rcases lt_trichotomy x u with hlt | rfl | hgt
    · exact hanti1 ⟨hx.1.le, hlt.le⟩ ⟨hmu.le, le_refl u⟩ hlt
    · exact absurd rfl hne
    · exact hmono2 ⟨le_refl u, hum₂.le⟩ ⟨hgt.le, hx.2.le⟩ hgt
  have hpeak2 : ∀ x ∈ Set.Ioi u, x ≠ m₂ → g x < g m₂ := by
    intro x hx hne
    rw [mem_Ioi] at hx
    rcases lt_trichotomy x m₂ with hlt | rfl | hgt
    · exact hmono2 ⟨hx.le, hlt.le⟩ ⟨hum₂.le, le_refl m₂⟩ hlt
    · exact absurd rfl hne
    · exact hanti2 (le_refl m₂) hgt.le hgt
  have hnot_ext_of_mono : ∀ {a b x : ℝ}, 0 ≤ a → a < x → x < b →
      StrictMonoOn g (Set.Ioo a b) →
      ¬ IsLocalMaxOn g (Set.Ioi 0) x ∧ ¬ IsLocalMinOn g (Set.Ioi 0) x := by
    intro a b x ha hax hxb hsm
    have hx_pos : 0 < x := lt_of_le_of_lt ha hax
    constructor
    · intro hmax
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff,
        Metric.eventually_nhds_iff] at hmax
      obtain ⟨ε, hε, hball⟩ := hmax
      let x' := x + min (ε / 2) ((b - x) / 2)
      have hd_pos : 0 < min (ε / 2) ((b - x) / 2) :=
        lt_min (by linarith) (by linarith)
      have hx'_gt : x < x' := by dsimp [x']; linarith
      have hx'_lt_b : x' < b := by
        dsimp [x']; linarith [min_le_right (ε / 2) ((b - x) / 2)]
      have hx'_dist : dist x' x < ε := by
        rw [Real.dist_eq, abs_of_pos (by dsimp [x']; linarith)]
        have : x' - x ≤ ε / 2 := by dsimp [x']; linarith [min_le_left (ε / 2) ((b - x) / 2)]
        linarith
      have hle := hball hx'_dist (lt_trans hx_pos hx'_gt)
      have hlt := hsm ⟨hax, hxb⟩ ⟨lt_trans hax hx'_gt, hx'_lt_b⟩ hx'_gt
      linarith
    · intro hmin
      rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff,
        Metric.eventually_nhds_iff] at hmin
      obtain ⟨ε, hε, hball⟩ := hmin
      let x' := x - min (ε / 2) ((x - a) / 2)
      have hd_pos : 0 < min (ε / 2) ((x - a) / 2) :=
        lt_min (by linarith) (by linarith)
      have hx'_lt : x' < x := by dsimp [x']; linarith
      have ha_lt_x' : a < x' := by
        dsimp [x']; linarith [min_le_right (ε / 2) ((x - a) / 2)]
      have hx'_dist : dist x' x < ε := by
        rw [Real.dist_eq, abs_of_neg (by dsimp [x']; linarith)]
        have : x - x' ≤ ε / 2 := by dsimp [x']; linarith [min_le_left (ε / 2) ((x - a) / 2)]
        linarith
      have hge := hball hx'_dist (lt_of_le_of_lt ha ha_lt_x')
      have hlt := hsm ⟨ha_lt_x', lt_trans hx'_lt hxb⟩ ⟨hax, hxb⟩ hx'_lt
      linarith
  have hnot_ext_of_anti : ∀ {a b x : ℝ}, 0 < a → a < x → x < b →
      StrictAntiOn g (Set.Ioo a b) →
      ¬ IsLocalMaxOn g (Set.Ioi 0) x ∧ ¬ IsLocalMinOn g (Set.Ioi 0) x := by
    intro a b x ha hax hxb hsa
    have hx_pos : 0 < x := lt_trans ha hax
    constructor
    · intro hmax
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff,
        Metric.eventually_nhds_iff] at hmax
      obtain ⟨ε, hε, hball⟩ := hmax
      let x' := x - min (ε / 2) ((x - a) / 2)
      have hd_pos : 0 < min (ε / 2) ((x - a) / 2) :=
        lt_min (by linarith) (by linarith)
      have hx'_lt : x' < x := by dsimp [x']; linarith
      have ha_lt_x' : a < x' := by
        dsimp [x']; linarith [min_le_right (ε / 2) ((x - a) / 2)]
      have hx'_dist : dist x' x < ε := by
        rw [Real.dist_eq, abs_of_neg (by dsimp [x']; linarith)]
        have : x - x' ≤ ε / 2 := by dsimp [x']; linarith [min_le_left (ε / 2) ((x - a) / 2)]
        linarith
      have hle := hball hx'_dist (lt_trans ha ha_lt_x')
      have hlt := hsa ⟨ha_lt_x', lt_trans hx'_lt hxb⟩ ⟨hax, hxb⟩ hx'_lt
      linarith
    · intro hmin
      rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff,
        Metric.eventually_nhds_iff] at hmin
      obtain ⟨ε, hε, hball⟩ := hmin
      let x' := x + min (ε / 2) ((b - x) / 2)
      have hd_pos : 0 < min (ε / 2) ((b - x) / 2) :=
        lt_min (by linarith) (by linarith)
      have hx'_gt : x < x' := by dsimp [x']; linarith
      have hx'_lt_b : x' < b := by
        dsimp [x']; linarith [min_le_right (ε / 2) ((b - x) / 2)]
      have hx'_dist : dist x' x < ε := by
        rw [Real.dist_eq, abs_of_pos (by dsimp [x']; linarith)]
        have : x' - x ≤ ε / 2 := by dsimp [x']; linarith [min_le_left (ε / 2) ((b - x) / 2)]
        linarith
      have hge := hball hx'_dist (lt_trans hx_pos hx'_gt)
      have hlt := hsa ⟨hax, hxb⟩ ⟨lt_trans hax hx'_gt, hx'_lt_b⟩ hx'_gt
      linarith
  have hmax_m₁ : IsLocalMaxOn g (Set.Ioi 0) m₁ := by
    rw [IsLocalMaxOn, IsMaxFilter]
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hm₁ hmu)] with z hz
    by_cases h : z = m₁
    · subst h; exact le_rfl
    · exact (hpeak1 z hz h).le
  have hmax_m₂ : IsLocalMaxOn g (Set.Ioi 0) m₂ := by
    rw [IsLocalMaxOn, IsMaxFilter]
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hum₂)] with z hz
    by_cases h : z = m₂
    · subst h; exact le_rfl
    · exact (hpeak2 z hz h).le
  have hmin_u : IsLocalMinOn g (Set.Ioi 0) u := by
    rw [IsLocalMinOn, IsMinFilter]
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hmu hum₂)] with z hz
    by_cases h : z = u
    · subst h; exact le_rfl
    · exact (hvalley z hz h).le
  have hnot_min_m₁ : ¬ IsLocalMinOn g (Set.Ioi 0) m₁ := by
    intro hmin
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff,
      Metric.eventually_nhds_iff] at hmin
    obtain ⟨ε, hε, hball⟩ := hmin
    let x' := m₁ - min (ε / 2) (m₁ / 2)
    have hd_pos : 0 < min (ε / 2) (m₁ / 2) := lt_min (by linarith) (by linarith)
    have hx'_pos : 0 < x' := by dsimp [x']; linarith [min_le_right (ε / 2) (m₁ / 2)]
    have hx'_lt : x' < m₁ := by dsimp [x']; linarith
    have hx'_dist : dist x' m₁ < ε := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : m₁ - x' ≤ ε / 2 := by dsimp [x']; linarith [min_le_left (ε / 2) (m₁ / 2)]
      linarith
    have hge := hball hx'_dist hx'_pos
    have hlt := hpeak1 x' ⟨hx'_pos, lt_trans hx'_lt hmu⟩ (ne_of_lt hx'_lt)
    linarith
  have hnot_min_m₂ : ¬ IsLocalMinOn g (Set.Ioi 0) m₂ := by
    intro hmin
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff,
      Metric.eventually_nhds_iff] at hmin
    obtain ⟨ε, hε, hball⟩ := hmin
    let x' := m₂ + ε / 2
    have hx'_gt : m₂ < x' := by dsimp [x']; linarith
    have hx'_dist : dist x' m₂ < ε := by
      rw [Real.dist_eq, abs_of_pos (by dsimp [x']; linarith)]; dsimp [x']; linarith
    have hge := hball hx'_dist (lt_trans hm₂_pos hx'_gt)
    have hlt := hpeak2 x' (lt_trans hum₂ hx'_gt) (ne_of_gt hx'_gt)
    linarith
  have hnot_max_u : ¬ IsLocalMaxOn g (Set.Ioi 0) u := by
    intro hmax
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff,
      Metric.eventually_nhds_iff] at hmax
    obtain ⟨ε, hε, hball⟩ := hmax
    let x' := u + min (ε / 2) ((m₂ - u) / 2)
    have hd_pos : 0 < min (ε / 2) ((m₂ - u) / 2) := lt_min (by linarith) (by linarith)
    have hx'_gt : u < x' := by dsimp [x']; linarith
    have hx'_lt : x' < m₂ := by dsimp [x']; linarith [min_le_right (ε / 2) ((m₂ - u) / 2)]
    have hx'_dist : dist x' u < ε := by
      rw [Real.dist_eq, abs_of_pos (by dsimp [x']; linarith)]
      have : x' - u ≤ ε / 2 := by dsimp [x']; linarith [min_le_left (ε / 2) ((m₂ - u) / 2)]
      linarith
    have hle := hball hx'_dist (lt_trans hu_pos hx'_gt)
    have hlt := hvalley x' ⟨lt_trans hmu hx'_gt, hx'_lt⟩ (ne_of_gt hx'_gt)
    linarith
  refine ⟨m₁, u, m₂, hm₁, hmu, hum₂, hmono1, hanti1, hmono2, hanti2,
    hpeak1, hvalley, hpeak2, ?_, ?_⟩
  · intro x hx
    rw [mem_Ioi] at hx
    constructor
    · intro hmax
      rcases lt_trichotomy x m₁ with h1 | rfl | h1
      · exact False.elim ((hnot_ext_of_mono le_rfl hx h1 (hmono1.mono Ioo_subset_Ioc_self)).1 hmax)
      · exact Or.inl rfl
      · rcases lt_trichotomy x u with h2 | rfl | h2
        · exact False.elim ((hnot_ext_of_anti hm₁ h1 h2 (hanti1.mono Ioo_subset_Icc_self)).1 hmax)
        · exact False.elim (hnot_max_u hmax)
        · rcases lt_trichotomy x m₂ with h3 | rfl | h3
          · exact False.elim ((hnot_ext_of_mono hu_pos.le h2 h3 (hmono2.mono Ioo_subset_Icc_self)).1 hmax)
          · exact Or.inr rfl
          · exact False.elim ((hnot_ext_of_anti hm₂_pos h3 (lt_add_one x)
              (hanti2.mono fun z hz ↦ hz.1.le)).1 hmax)
    · rintro (rfl | rfl)
      · exact hmax_m₁
      · exact hmax_m₂
  · intro x hx
    rw [mem_Ioi] at hx
    constructor
    · intro hmin
      rcases lt_trichotomy x m₁ with h1 | rfl | h1
      · exact False.elim ((hnot_ext_of_mono le_rfl hx h1 (hmono1.mono Ioo_subset_Ioc_self)).2 hmin)
      · exact False.elim (hnot_min_m₁ hmin)
      · rcases lt_trichotomy x u with h2 | rfl | h2
        · exact False.elim ((hnot_ext_of_anti hm₁ h1 h2 (hanti1.mono Ioo_subset_Icc_self)).2 hmin)
        · rfl
        · rcases lt_trichotomy x m₂ with h3 | rfl | h3
          · exact False.elim ((hnot_ext_of_mono hu_pos.le h2 h3 (hmono2.mono Ioo_subset_Icc_self)).2 hmin)
          · exact False.elim (hnot_min_m₂ hmin)
          · exact False.elim ((hnot_ext_of_anti hm₂_pos h3 (lt_add_one x)
              (hanti2.mono fun z hz ↦ hz.1.le)).2 hmin)
    · rintro rfl; exact hmin_u



/-! ### Three-Step Rolle Variation Reduction for Degree-27 Sign Pattern `+^11 -^9 +^6 -^2` -/

def evalPoly28 (c : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 28, c i * y ^ i

def evalPoly28Deriv (c : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 28, c i * ((i : ℝ) * y ^ (i - 1))

def shiftDerivCoeff (K : ℕ) (c : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((i : ℝ) - (K : ℝ)) * c i

lemma hasDerivAt_evalPoly28 (c : ℕ → ℝ) (y : ℝ) :
    HasDerivAt (evalPoly28 c) (evalPoly28Deriv c y) y := by
  unfold evalPoly28 evalPoly28Deriv
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  rcases i with _ | m
  · simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, mul_zero]
    exact hasDerivAt_const y (c 0)
  · simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (m + 1) y).const_mul (c (m + 1))

lemma mul_evalPoly28Deriv (c : ℕ → ℝ) (y : ℝ) :
    y * evalPoly28Deriv c y = ∑ i ∈ Finset.range 28, ((i : ℝ) * c i) * y ^ i := by
  unfold evalPoly28Deriv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases i with _ | m
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ']
    ring

lemma exists_pos_root_between_shiftDeriv28 (c : ℕ → ℝ) (m : ℕ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hroot_a : evalPoly28 c a = 0) (hroot_b : evalPoly28 c b = 0) :
    ∃ ξ ∈ Set.Ioo a b, evalPoly28 (shiftDerivCoeff (m + 1) c) ξ = 0 := by
  let F : ℝ → ℝ := fun y ↦ evalPoly28 c y / (y ^ (m + 1))
  have hderiv : ∀ y > 0,
      HasDerivAt F (evalPoly28 (shiftDerivCoeff (m + 1) c) y / (y ^ (m + 2))) y := by
    intro y hy
    have hy_ne : y ≠ 0 := ne_of_gt hy
    have hpow_ne : y ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hy_ne
    have hd := (hasDerivAt_evalPoly28 c y).div (hasDerivAt_pow (m + 1) y) hpow_ne
    refine hd.congr_deriv ?_
    have hnum : y * evalPoly28Deriv c y - ((m + 1 : ℕ) : ℝ) * evalPoly28 c y =
        evalPoly28 (shiftDerivCoeff (m + 1) c) y := by
      rw [mul_evalPoly28Deriv]
      unfold evalPoly28 shiftDerivCoeff
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [← hnum]
    have h1 : evalPoly28Deriv c y * y ^ (m + 1) -
        evalPoly28 c y * (((m + 1 : ℕ) : ℝ) * y ^ (m + 1 - 1)) =
        y ^ m * (y * evalPoly28Deriv c y - ((m + 1 : ℕ) : ℝ) * evalPoly28 c y) := by
      simp only [Nat.add_sub_cancel, pow_succ']
      ring
    rw [h1]
    have hden1 : (y ^ (m + 1)) ^ 2 = y ^ m * y ^ (m + 2) := by
      calc (y ^ (m + 1)) ^ 2 = y ^ (m + 1) * y ^ (m + 1) := sq _
        _ = (y ^ m * y) * y ^ (m + 1) := by rw [pow_succ]
        _ = y ^ m * (y ^ (m + 1) * y) := by ring
        _ = y ^ m * y ^ (m + 2) := by rw [← pow_succ]
    rw [hden1, mul_div_mul_left _ _ (pow_ne_zero m hy_ne)]
  have hcont : ContinuousOn F (Set.Icc a b) := by
    intro y hy
    exact (hderiv y (lt_of_lt_of_le ha hy.1)).continuousAt.continuousWithinAt
  have hFab : F a = F b := by simp [F, hroot_a, hroot_b]
  obtain ⟨ξ, hξ_mem, hξ_zero⟩ := exists_deriv_eq_zero hab hcont hFab
  have hξ_pos : 0 < ξ := lt_trans ha hξ_mem.1
  rw [(hderiv ξ hξ_pos).deriv, div_eq_zero_iff] at hξ_zero
  refine ⟨ξ, hξ_mem, ?_⟩
  rcases hξ_zero with h0 | hpow0
  · exact h0
  · exact absurd hpow0 (pow_ne_zero (m + 2) (ne_of_gt hξ_pos))

/-- A degree-27 polynomial with coefficient sign runs `+^11, -^9, +^6, -^2` has at most three
strictly positive real roots. -/
lemma at_most_three_pos_roots_of_sign_runs {q : ℕ → ℝ}
    (hs1 : ∀ i < 11, 0 < q i)
    (hs2 : ∀ i, 11 ≤ i → i < 20 → q i < 0)
    (hs3 : ∀ i, 20 ≤ i → i < 26 → 0 < q i)
    (hs4 : ∀ i, 26 ≤ i → i < 28 → q i < 0)
    {r₀ r₁ r₂ r₃ : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃)
    (hz₀ : evalPoly28 q r₀ = 0) (hz₁ : evalPoly28 q r₁ = 0)
    (hz₂ : evalPoly28 q r₂ = 0) (hz₃ : evalPoly28 q r₃ = 0) : False := by
  let q₁ := shiftDerivCoeff 11 q
  obtain ⟨s₀, hs₀_mem, hzs₀⟩ := exists_pos_root_between_shiftDeriv28 q 10 hr₀ hr₀₁ hz₀ hz₁
  obtain ⟨s₁, hs₁_mem, hzs₁⟩ := exists_pos_root_between_shiftDeriv28 q 10
    (lt_trans hr₀ hr₀₁) hr₁₂ hz₁ hz₂
  obtain ⟨s₂, hs₂_mem, hzs₂⟩ := exists_pos_root_between_shiftDeriv28 q 10
    (lt_trans (lt_trans hr₀ hr₀₁) hr₁₂) hr₂₃ hz₂ hz₃
  have hs₀_pos : 0 < s₀ := lt_trans hr₀ hs₀_mem.1
  have hs₀₁ : s₀ < s₁ := lt_trans hs₀_mem.2 hs₁_mem.1
  have hs₁₂ : s₁ < s₂ := lt_trans hs₁_mem.2 hs₂_mem.1
  let q₂ := shiftDerivCoeff 20 q₁
  obtain ⟨u₀, hu₀_mem, hzu₀⟩ := exists_pos_root_between_shiftDeriv28 q₁ 19 hs₀_pos hs₀₁ hzs₀ hzs₁
  obtain ⟨u₁, hu₁_mem, hzu₁⟩ := exists_pos_root_between_shiftDeriv28 q₁ 19
    (lt_trans hs₀_pos hs₀₁) hs₁₂ hzs₁ hzs₂
  have hu₀_pos : 0 < u₀ := lt_trans hs₀_pos hu₀_mem.1
  have hu₀₁ : u₀ < u₁ := lt_trans hu₀_mem.2 hu₁_mem.1
  let q₃ := shiftDerivCoeff 26 q₂
  obtain ⟨v, hv_mem, hzv⟩ := exists_pos_root_between_shiftDeriv28 q₂ 25 hu₀_pos hu₀₁ hzu₀ hzu₁
  have hv_pos : 0 < v := lt_trans hu₀_pos hv_mem.1
  have hq₃_nonpos : ∀ i < 28, q₃ i ≤ 0 := by
    intro i hi
    dsimp [q₃, q₂, q₁, shiftDerivCoeff]
    by_cases h11 : i < 11
    · have hqi := hs1 i h11
      have h1 : (i : ℝ) - 11 < 0 := by exact_mod_cast Int.sub_neg_of_lt (by omega : (i : ℤ) < 11)
      have h2 : (i : ℝ) - 20 < 0 := by linarith
      have h3 : (i : ℝ) - 26 < 0 := by linarith
      have hp12 : 0 < ((i : ℝ) - 26) * ((i : ℝ) - 20) := mul_pos_of_neg_of_neg h3 h2
      have hp123 : ((i : ℝ) - 26) * (((i : ℝ) - 20) * (((i : ℝ) - 11) * q i)) < 0 := by
        have : ((i : ℝ) - 26) * (((i : ℝ) - 20) * (((i : ℝ) - 11) * q i)) =
            (((i : ℝ) - 26) * ((i : ℝ) - 20)) * (((i : ℝ) - 11) * q i) := by ring
        rw [this]
        exact mul_neg_of_pos_of_neg hp12 (mul_neg_of_neg_of_pos h1 hqi)
      exact hp123.le
    · by_cases heq11 : i = 11
      · subst heq11; norm_num
      · by_cases h20 : i < 20
        · have hqi := hs2 i (by omega) h20
          have h1 : 0 < (i : ℝ) - 11 := by
            have : (11 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 11 < i)
            linarith
          have h2 : (i : ℝ) - 20 < 0 := by
            have : (i : ℝ) < (20 : ℝ) := by exact_mod_cast h20
            linarith
          have h3 : (i : ℝ) - 26 < 0 := by linarith
          have hp : 0 < ((i : ℝ) - 26) * ((i : ℝ) - 20) * ((i : ℝ) - 11) :=
            mul_pos (mul_pos_of_neg_of_neg h3 h2) h1
          have : ((i : ℝ) - 26) * (((i : ℝ) - 20) * (((i : ℝ) - 11) * q i)) =
              (((i : ℝ) - 26) * ((i : ℝ) - 20) * ((i : ℝ) - 11)) * q i := by ring
          rw [this]
          exact (mul_neg_of_pos_of_neg hp hqi).le
        · by_cases heq20 : i = 20
          · subst heq20; norm_num
          · by_cases h26 : i < 26
            · have hqi := hs3 i (by omega) h26
              have h1 : 0 < (i : ℝ) - 11 := by
                have : (20 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 20 < i)
                linarith
              have h2 : 0 < (i : ℝ) - 20 := by
                have : (20 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 20 < i)
                linarith
              have h3 : (i : ℝ) - 26 < 0 := by
                have : (i : ℝ) < (26 : ℝ) := by exact_mod_cast h26
                linarith
              have hn : ((i : ℝ) - 26) * ((i : ℝ) - 20) * ((i : ℝ) - 11) < 0 :=
                mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h3 h2) h1
              have : ((i : ℝ) - 26) * (((i : ℝ) - 20) * (((i : ℝ) - 11) * q i)) =
                  (((i : ℝ) - 26) * ((i : ℝ) - 20) * ((i : ℝ) - 11)) * q i := by ring
              rw [this]
              exact (mul_neg_of_neg_of_pos hn hqi).le
            · by_cases heq26 : i = 26
              · subst heq26; norm_num
              · have hi27 : i = 27 := by omega
                subst hi27
                have hq27 := hs4 27 (by omega) (by omega)
                norm_num at *; nlinarith
  have hq₃_27_neg : q₃ 27 * v ^ 27 < 0 := by
    have hq27 := hs4 27 (by omega) (by omega)
    have hcoef : q₃ 27 < 0 := by
      dsimp [q₃, q₂, q₁, shiftDerivCoeff]; norm_num; linarith
    exact mul_neg_of_neg_of_pos hcoef (pow_pos hv_pos 27)
  have hsum_neg : evalPoly28 q₃ v < 0 := by
    unfold evalPoly28
    rw [Finset.sum_range_succ]
    have hle : ∑ x ∈ Finset.range 27, q₃ x * v ^ x ≤ 0 := by
      refine Finset.sum_nonpos fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      exact mul_nonpos_of_nonpos_of_nonneg (hq₃_nonpos i (by omega)) (pow_nonneg hv_pos.le i)
    linarith
  linarith


lemma continuous_evalPoly28 (c : ℕ → ℝ) : Continuous (evalPoly28 c) := by
  unfold evalPoly28
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_pow i)

lemma exists_root_Ioo_of_opposite_signs {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a < b) (hopp : (0 < f a ∧ f b < 0) ∨ (f a < 0 ∧ 0 < f b)) :
    ∃ ξ ∈ Set.Ioo a b, f ξ = 0 := by
  rcases hopp with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hmem : (0 : ℝ) ∈ Set.Ioo (f b) (f a) := ⟨hb, ha⟩
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := intermediate_value_Ioo' hab.le hf.continuousOn hmem
    exact ⟨ξ, hξ_mem, hξ_eq⟩
  · have hmem : (0 : ℝ) ∈ Set.Ioo (f a) (f b) := ⟨ha, hb⟩
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := intermediate_value_Ioo hab.le hf.continuousOn hmem
    exact ⟨ξ, hξ_mem, hξ_eq⟩

lemma sign_const_on_ordConnected_of_no_zero {f : ℝ → ℝ} (hf : Continuous f) {s : Set ℝ}
    [hs : OrdConnected s] (hno : ∀ y ∈ s, f y ≠ 0) {y₀ : ℝ} (hy₀ : y₀ ∈ s) :
    (0 < f y₀ → ∀ y ∈ s, 0 < f y) ∧ (f y₀ < 0 → ∀ y ∈ s, f y < 0) := by
  constructor
  · intro hpos y hy
    by_contra hnot
    push Not at hnot
    have hneg : f y < 0 := lt_of_le_of_ne hnot (hno y hy)
    rcases lt_trichotomy y y₀ with hlt | rfl | hgt
    · obtain ⟨ξ, hξ_mem, hξ_zero⟩ :=
        exists_root_Ioo_of_opposite_signs hf hlt (Or.inr ⟨hneg, hpos⟩)
      exact hno ξ (hs.out hy hy₀ ⟨hξ_mem.1.le, hξ_mem.2.le⟩) hξ_zero
    · linarith
    · obtain ⟨ξ, hξ_mem, hξ_zero⟩ :=
        exists_root_Ioo_of_opposite_signs hf hgt (Or.inl ⟨hpos, hneg⟩)
      exact hno ξ (hs.out hy₀ hy ⟨hξ_mem.1.le, hξ_mem.2.le⟩) hξ_zero
  · intro hneg y hy
    by_contra hnot
    push Not at hnot
    have hpos : 0 < f y := lt_of_le_of_ne hnot (Ne.symm (hno y hy))
    rcases lt_trichotomy y y₀ with hlt | rfl | hgt
    · obtain ⟨ξ, hξ_mem, hξ_zero⟩ :=
        exists_root_Ioo_of_opposite_signs hf hlt (Or.inl ⟨hpos, hneg⟩)
      exact hno ξ (hs.out hy hy₀ ⟨hξ_mem.1.le, hξ_mem.2.le⟩) hξ_zero
    · linarith
    · obtain ⟨ξ, hξ_mem, hξ_zero⟩ :=
        exists_root_Ioo_of_opposite_signs hf hgt (Or.inr ⟨hneg, hpos⟩)
      exact hno ξ (hs.out hy₀ hy ⟨hξ_mem.1.le, hξ_mem.2.le⟩) hξ_zero

lemma three_roots_and_interval_signs_of_sign_runs {q : ℕ → ℝ}
    (hs1 : ∀ i < 11, 0 < q i)
    (hs2 : ∀ i, 11 ≤ i → i < 20 → q i < 0)
    (hs3 : ∀ i, 20 ≤ i → i < 26 → 0 < q i)
    (hs4 : ∀ i, 26 ≤ i → i < 28 → q i < 0)
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (hb₁a₂ : b₁ ≤ a₂)
    (hab₂ : a₂ < b₂) (hb₂a₃ : b₂ ≤ a₃) (hab₃ : a₃ < b₃)
    (hva₁ : 0 < evalPoly28 q a₁) (hvb₁ : evalPoly28 q b₁ < 0)
    (hva₂ : evalPoly28 q a₂ < 0) (hvb₂ : 0 < evalPoly28 q b₂)
    (hva₃ : 0 < evalPoly28 q a₃) (hvb₃ : evalPoly28 q b₃ < 0) :
    ∃ y₁ y₂ y₃ : ℝ,
      y₁ ∈ Set.Ioo a₁ b₁ ∧ y₂ ∈ Set.Ioo a₂ b₂ ∧ y₃ ∈ Set.Ioo a₃ b₃ ∧
      (∀ y ∈ Set.Ioo 0 y₁, 0 < evalPoly28 q y) ∧
      (∀ y ∈ Set.Ioo y₁ y₂, evalPoly28 q y < 0) ∧
      (∀ y ∈ Set.Ioo y₂ y₃, 0 < evalPoly28 q y) ∧
      (∀ y ∈ Set.Ioi y₃, evalPoly28 q y < 0) := by
  have hcont := continuous_evalPoly28 q
  obtain ⟨y₁, hy₁_mem, hy₁_zero⟩ :=
    exists_root_Ioo_of_opposite_signs hcont hab₁ (Or.inl ⟨hva₁, hvb₁⟩)
  obtain ⟨y₂, hy₂_mem, hy₂_zero⟩ :=
    exists_root_Ioo_of_opposite_signs hcont hab₂ (Or.inr ⟨hva₂, hvb₂⟩)
  obtain ⟨y₃, hy₃_mem, hy₃_zero⟩ :=
    exists_root_Ioo_of_opposite_signs hcont hab₃ (Or.inl ⟨hva₃, hvb₃⟩)
  have hy₁_pos : 0 < y₁ := lt_trans ha₁ hy₁_mem.1
  have hy₁₂ : y₁ < y₂ := lt_of_lt_of_le hy₁_mem.2 (le_trans hb₁a₂ hy₂_mem.1.le)
  have hy₂₃ : y₂ < y₃ := lt_of_lt_of_le hy₂_mem.2 (le_trans hb₂a₃ hy₃_mem.1.le)
  have hno_other : ∀ y > 0, evalPoly28 q y = 0 → y = y₁ ∨ y = y₂ ∨ y = y₃ := by
    intro y hy hz
    by_contra hne
    push Not at hne
    rcases lt_trichotomy y y₁ with h1 | rfl | h1
    · exact at_most_three_pos_roots_of_sign_runs hs1 hs2 hs3 hs4 hy h1 hy₁₂ hy₂₃
        hz hy₁_zero hy₂_zero hy₃_zero
    · exact hne.1 rfl
    · rcases lt_trichotomy y y₂ with h2 | rfl | h2
      · exact at_most_three_pos_roots_of_sign_runs hs1 hs2 hs3 hs4 hy₁_pos h1 h2 hy₂₃
          hy₁_zero hz hy₂_zero hy₃_zero
      · exact hne.2.1 rfl
      · rcases lt_trichotomy y y₃ with h3 | rfl | h3
        · exact at_most_three_pos_roots_of_sign_runs hs1 hs2 hs3 hs4 hy₁_pos hy₁₂ h2 h3
            hy₁_zero hy₂_zero hz hy₃_zero
        · exact hne.2.2 rfl
        · exact at_most_three_pos_roots_of_sign_runs hs1 hs2 hs3 hs4 hy₁_pos hy₁₂ hy₂₃ h3
            hy₁_zero hy₂_zero hy₃_zero hz
  refine ⟨y₁, y₂, y₃, hy₁_mem, hy₂_mem, hy₃_mem, ?_, ?_, ?_, ?_⟩
  · refine (sign_const_on_ordConnected_of_no_zero (s := Set.Ioo 0 y₁) hcont ?_
      (y₀ := a₁) ⟨ha₁, hy₁_mem.1⟩).1 hva₁
    intro y hy hz
    rcases hno_other y hy.1 hz with rfl | rfl | rfl <;> linarith [hy.2]
  · refine (sign_const_on_ordConnected_of_no_zero (s := Set.Ioo y₁ y₂) hcont ?_
      (y₀ := b₁) ⟨hy₁_mem.2, lt_of_le_of_lt hb₁a₂ hy₂_mem.1⟩).2 hvb₁
    intro y hy hz
    rcases hno_other y (lt_trans hy₁_pos hy.1) hz with rfl | rfl | rfl <;> linarith [hy.1, hy.2]
  · refine (sign_const_on_ordConnected_of_no_zero (s := Set.Ioo y₂ y₃) hcont ?_
      (y₀ := b₂) ⟨hy₂_mem.2, lt_of_le_of_lt hb₂a₃ hy₃_mem.1⟩).1 hvb₂
    intro y hy hz
    rcases hno_other y (lt_trans (lt_trans hy₁_pos hy₁₂) hy.1) hz with rfl | rfl | rfl <;>
      linarith [hy.1, hy.2]
  · refine (sign_const_on_ordConnected_of_no_zero (s := Set.Ioi y₃) hcont ?_
      (y₀ := b₃) hy₃_mem.2).2 hvb₃
    intro y hy hz
    rw [mem_Ioi] at hy
    rcases hno_other y (lt_trans (lt_trans (lt_trans hy₁_pos hy₁₂) hy₂₃) hy) hz with
      rfl | rfl | rfl <;> linarith

/-! ### Exact Integer Certificate for Witness `(n₁, n₂, ν₁, ν₂) = (40, 50, 40, 41)` -/

def sumRangeZ : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => Int.add (sumRangeZ n f) (f n)

def prodRangeZ : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 1
  | n + 1, f => Int.mul (prodRangeZ n f) (f n)

lemma sumRangeZ_cast (n : ℕ) (f : ℕ → ℤ) :
    (sumRangeZ n f : ℝ) = ∑ i ∈ Finset.range n, (f i : ℝ) := by
  induction n with
  | zero => simp [sumRangeZ]
  | succ k ih =>
    change ((sumRangeZ k f + f k : ℤ) : ℝ) = _
    rw [Int.cast_add, ih, Finset.sum_range_succ]

def denomD25Z : ℤ :=
  prodRangeZ 25 (fun r => Int.add (Int.mul 2 (Int.ofNat r)) 81)

lemma denomD25Z_pos : 0 < denomD25Z := by decide

def momentScaledZ (j : ℕ) : ℤ :=
  Int.mul
    (prodRangeZ j (fun r => Int.add (Int.mul 2 (Int.ofNat r)) 1))
    (prodRangeZ (25 - j) (fun s => Int.add (Int.mul 2 (Int.ofNat (j + s))) 81))

lemma momentScaledZ_zero : momentScaledZ 0 = denomD25Z := by decide

lemma momentScaledZ_step : ∀ j : Fin 25,
    Int.mul (Int.add (Int.mul 2 (Int.ofNat j.1)) 81) (momentScaledZ (j.1 + 1)) =
      Int.mul (Int.add (Int.mul 2 (Int.ofNat j.1)) 1) (momentScaledZ j.1) := by
  decide

def witnessWeightScaledZ (j : ℕ) : ℤ :=
  Int.mul (Int.ofNat (Nat.choose 25 j)) (momentScaledZ j)

def pCoeffScaledZ (x : ℤ) (i : ℕ) : ℤ :=
  if i ≤ 25 then
    sumRangeZ (26 - i) (fun j =>
      Int.mul (Int.mul (witnessWeightScaledZ j) (Int.pow x j))
        (Int.ofNat (Nat.choose (25 - j) i)))
  else 0

def qCoeffScaledZ (x : ℤ) (i : ℕ) : ℤ :=
  Int.add
    (Int.add
      (Int.mul (Int.mul 2 (Int.ofNat (24 + i))) (Int.mul (Int.add 1 x) (pCoeffScaledZ x i)))
      (if 1 ≤ i then
        Int.mul
          (Int.add (Int.mul (Int.sub (Int.mul 2 (Int.ofNat i)) 5) x)
            (Int.sub (Int.mul 4 (Int.ofNat i)) 89))
          (pCoeffScaledZ x (i - 1))
       else 0))
    (if 2 ≤ i then
      Int.mul (Int.sub (Int.mul 2 (Int.ofNat i)) 137) (pCoeffScaledZ x (i - 2))
     else 0)

def qHomogEvalZ (x num s : ℤ) : ℤ :=
  sumRangeZ 28 (fun i =>
    Int.mul (Int.mul (qCoeffScaledZ x i) (Int.pow num i)) (Int.pow s (27 - i)))

lemma qCoeffScaledZ_100_run1 : ∀ i : Fin 11, 0 < qCoeffScaledZ 100 i.1 := by decide
lemma qCoeffScaledZ_100_run2 : ∀ k : Fin 9, qCoeffScaledZ 100 (11 + k.1) < 0 := by decide
lemma qCoeffScaledZ_100_run3 : ∀ k : Fin 6, 0 < qCoeffScaledZ 100 (20 + k.1) := by decide
lemma qCoeffScaledZ_100_run4 : ∀ k : Fin 2, qCoeffScaledZ 100 (26 + k.1) < 0 := by decide

lemma qHomogEvalZ_100_pts :
    0 < qHomogEvalZ 100 16 1 ∧
    qHomogEvalZ 100 24 1 < 0 ∧
    0 < qHomogEvalZ 100 36 1 ∧
    qHomogEvalZ 100 50 1 < 0 ∧
    0 < qHomogEvalZ 100 19744 1000 ∧
    qHomogEvalZ 100 19745 1000 < 0 ∧
    qHomogEvalZ 100 31395 1000 < 0 ∧
    0 < qHomogEvalZ 100 31396 1000 ∧
    0 < qHomogEvalZ 100 39327 1000 ∧
    qHomogEvalZ 100 39328 1000 < 0 := by
  decide

noncomputable def denomD25 : ℝ := (denomD25Z : ℝ)

lemma denomD25_pos : 0 < denomD25 := Int.cast_pos.mpr denomD25Z_pos

noncomputable def betaMomentWitness (j : ℕ) : ℝ :=
  (momentScaledZ j : ℝ) / denomD25

lemma betaMomentWitness_zero : betaMomentWitness 0 = 1 := by
  unfold betaMomentWitness
  rw [momentScaledZ_zero]
  exact div_self (ne_of_gt denomD25_pos)

lemma betaMomentWitness_succ {j : ℕ} (hj : j < 25) :
    betaMomentWitness (j + 1) =
      betaMomentWitness j * ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 81)) := by
  unfold betaMomentWitness
  have hraw := momentScaledZ_step ⟨j, hj⟩
  change ((2 * (j : ℤ) + 81) * momentScaledZ (j + 1) : ℤ) =
    ((2 * (j : ℤ) + 1) * momentScaledZ j : ℤ) at hraw
  have hstep : (2 * (j : ℝ) + 81) * (momentScaledZ (j + 1) : ℝ) =
      (2 * (j : ℝ) + 1) * (momentScaledZ j : ℝ) := by
    exact_mod_cast hraw
  have h81 : (2 * (j : ℝ) + 81) ≠ 0 := by positivity
  have hD : denomD25 ≠ 0 := ne_of_gt denomD25_pos
  field_simp [h81, hD]
  linarith

noncomputable def witnessWeightReal (j : ℕ) : ℝ :=
  (Nat.choose 25 j : ℝ) * betaMomentWitness j

lemma witnessWeightReal_eq_scaled (j : ℕ) :
    witnessWeightReal j = (witnessWeightScaledZ j : ℝ) / denomD25 := by
  unfold witnessWeightReal betaMomentWitness
  have hmul : (witnessWeightScaledZ j : ℝ) = (Nat.choose 25 j : ℝ) * (momentScaledZ j : ℝ) := by
    unfold witnessWeightScaledZ
    change (((Nat.choose 25 j : ℤ) * momentScaledZ j : ℤ) : ℝ) = _
    push_cast; rfl
  rw [hmul]; ring

noncomputable def witnessP (x y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 26, witnessWeightReal j * x ^ j * (1 + y) ^ (25 - j)

noncomputable def witnessPDeriv (x y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 25,
    witnessWeightReal j * x ^ j * ((25 - j : ℕ) : ℝ) * (1 + y) ^ (24 - j)

noncomputable def witnessQ (x y : ℝ) : ℝ :=
  (24 * (1 + y) * (1 + y + x) - (51 / 2 : ℝ) * y * (1 + y + x) - 65 * y * (1 + y)) *
    witnessP x y + y * (1 + y) * (1 + y + x) * witnessPDeriv x y

noncomputable def pCoeffReal (x : ℝ) (i : ℕ) : ℝ :=
  if i ≤ 25 then
    ∑ j ∈ Finset.range (26 - i), witnessWeightReal j * x ^ j * (Nat.choose (25 - j) i : ℝ)
  else 0

noncomputable def qCoeffReal (x : ℝ) (i : ℕ) : ℝ :=
  (24 + (i : ℝ)) * (1 + x) * pCoeffReal x i +
  (if 1 ≤ i then (((i : ℝ) - 5 / 2) * x + (2 * (i : ℝ) - 89 / 2)) * pCoeffReal x (i - 1) else 0) +
  (if 2 ≤ i then ((i : ℝ) - 137 / 2) * pCoeffReal x (i - 2) else 0)

lemma hasDerivAt_witnessP (x y : ℝ) :
    HasDerivAt (witnessP x) (witnessPDeriv x y) y := by
  have hfun : witnessP x = fun u ↦
      (∑ j ∈ Finset.range 25, witnessWeightReal j * x ^ j * (1 + u) ^ (25 - j)) +
        witnessWeightReal 25 * x ^ 25 := by
    ext u; unfold witnessP; rw [Finset.sum_range_succ]; simp
  rw [hfun]
  have hmain : HasDerivAt
      (fun u : ℝ ↦ ∑ j ∈ Finset.range 25, witnessWeightReal j * x ^ j * (1 + u) ^ (25 - j))
      (witnessPDeriv x y) y := by
    unfold witnessPDeriv
    refine HasDerivAt.fun_sum fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hsub : 25 - j = (24 - j) + 1 := by omega
    have h1y : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 y := by
      simpa using (hasDerivAt_id' y).const_add 1
    have hpow : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ (25 - j))
        (((25 - j : ℕ) : ℝ) * (1 + y) ^ (24 - j)) y := by
      rw [hsub]
      convert (h1y.pow (24 - j + 1)) using 1
      simp only [Nat.add_sub_cancel, mul_one]
    convert hpow.const_mul (witnessWeightReal j * x ^ j) using 1
    ring
  exact hmain.add_const (witnessWeightReal 25 * x ^ 25)

lemma witnessP_eq_sum_pCoeffReal (x y : ℝ) :
    witnessP x y = ∑ i ∈ Finset.range 26, pCoeffReal x i * y ^ i := by
  unfold witnessP
  have hexp : ∀ j ∈ Finset.range 26,
      witnessWeightReal j * x ^ j * (1 + y) ^ (25 - j) =
        ∑ i ∈ Finset.range 26,
          witnessWeightReal j * x ^ j * (Nat.choose (25 - j) i : ℝ) * y ^ i := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hbinom : (1 + y) ^ (25 - j) =
        ∑ i ∈ Finset.range (25 - j + 1), (Nat.choose (25 - j) i : ℝ) * y ^ i := by
      rw [add_comm (1 : ℝ) y, add_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [one_pow, mul_one, mul_comm (y ^ i)]
    rw [hbinom, Finset.mul_sum]
    have hsub : 25 - j + 1 ≤ 26 := by omega
    rw [← Finset.sum_subset (Finset.range_mono hsub)]
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
    · intro i hi hni
      rw [Finset.mem_range] at hi hni
      have hgt : 25 - j < i := by omega
      simp [Nat.choose_eq_zero_of_lt hgt]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  unfold pCoeffReal
  rw [ite_eq_left (by omega : i ≤ 25), Finset.sum_mul]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : 26 - i ≤ 26))]
  intro j hj hnj
  rw [Finset.mem_range] at hj hnj
  have hgt : 25 - j < i := by omega
  simp [Nat.choose_eq_zero_of_lt hgt]

lemma mul_witnessPDeriv_eq_sum (x y : ℝ) :
    y * witnessPDeriv x y = ∑ i ∈ Finset.range 26, ((i : ℝ) * pCoeffReal x i) * y ^ i := by
  have hd1 := hasDerivAt_witnessP x y
  have hd2 : HasDerivAt (witnessP x)
      (∑ i ∈ Finset.range 26, pCoeffReal x i * ((i : ℝ) * y ^ (i - 1))) y := by
    have hfun : witnessP x = fun u ↦ ∑ i ∈ Finset.range 26, pCoeffReal x i * u ^ i := by
      ext u; exact witnessP_eq_sum_pCoeffReal x u
    rw [hfun]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    rcases i with _ | m
    · simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, mul_zero]
      exact hasDerivAt_const y _
    · simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (m + 1) y).const_mul (pCoeffReal x (m + 1))
  rw [hd1.unique hd2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases i with _ | m
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ']; ring

lemma witnessQ_eq_evalPoly28 (x y : ℝ) :
    witnessQ x y = evalPoly28 (qCoeffReal x) y := by
  have hQ_split : witnessQ x y =
      (24 * (1 + x) + (-(3 / 2 : ℝ) * x - 85 / 2) * y - (133 / 2 : ℝ) * y ^ 2) * witnessP x y +
      ((1 + x) + (2 + x) * y + y ^ 2) * (y * witnessPDeriv x y) := by
    unfold witnessQ; ring
  rw [hQ_split, witnessP_eq_sum_pCoeffReal, mul_witnessPDeriv_eq_sum]
  have hp26 : pCoeffReal x 26 = 0 := by unfold pCoeffReal; simp
  have hp27 : pCoeffReal x 27 = 0 := by unfold pCoeffReal; simp
  have hsum0 : ∑ i ∈ Finset.range 26, (24 + (i : ℝ)) * (1 + x) * pCoeffReal x i * y ^ i =
      ∑ i ∈ Finset.range 28, (24 + (i : ℝ)) * (1 + x) * pCoeffReal x i * y ^ i := by
    rw [Finset.sum_range_succ (n := 27), Finset.sum_range_succ (n := 26), hp26, hp27]
    ring
  have hsum1 : ∑ i ∈ Finset.range 26,
        ((((i : ℝ) + 1 - 5 / 2) * x + (2 * ((i : ℝ) + 1) - 89 / 2)) * pCoeffReal x i) * y ^ (i + 1) =
      ∑ i ∈ Finset.range 28,
        (if 1 ≤ i then (((i : ℝ) - 5 / 2) * x + (2 * (i : ℝ) - 89 / 2)) * pCoeffReal x (i - 1) else 0) * y ^ i := by
    rw [Finset.sum_range_succ' (n := 27)]
    simp only [Nat.not_le_of_gt Nat.zero_lt_one, ↓reduceIte, zero_mul, add_zero]
    rw [Finset.sum_range_succ (n := 26)]
    have hlast : (if 1 ≤ 26 + 1 then ((((26 + 1 : ℕ) : ℝ) - 5 / 2) * x +
        (2 * ((26 + 1 : ℕ) : ℝ) - 89 / 2)) * pCoeffReal x (26 + 1 - 1) else 0) * y ^ (26 + 1) = 0 := by
      simp [hp26]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
    rw [ite_eq_left h1, Nat.add_sub_cancel]
    push_cast; ring
  have hsum2 : ∑ i ∈ Finset.range 26, (((i : ℝ) + 2 - 137 / 2) * pCoeffReal x i) * y ^ (i + 2) =
      ∑ i ∈ Finset.range 28,
        (if 2 ≤ i then ((i : ℝ) - 137 / 2) * pCoeffReal x (i - 2) else 0) * y ^ i := by
    rw [Finset.sum_range_succ' (n := 27)]
    simp only [show ¬ (2 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero]
    rw [Finset.sum_range_succ' (n := 26)]
    simp only [show ¬ (2 ≤ 0 + 1) by omega, ↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 : 2 ≤ i + 1 + 1 := by omega
    rw [ite_eq_left h2, show i + 1 + 1 - 2 = i by omega]
    push_cast; ring
  calc (24 * (1 + x) + (-(3 / 2 : ℝ) * x - 85 / 2) * y - (133 / 2 : ℝ) * y ^ 2) *
        (∑ i ∈ Finset.range 26, pCoeffReal x i * y ^ i) +
      ((1 + x) + (2 + x) * y + y ^ 2) *
        (∑ i ∈ Finset.range 26, ((i : ℝ) * pCoeffReal x i) * y ^ i)
      = (∑ i ∈ Finset.range 26, (24 + (i : ℝ)) * (1 + x) * pCoeffReal x i * y ^ i) +
        (∑ i ∈ Finset.range 26,
          ((((i : ℝ) + 1 - 5 / 2) * x + (2 * ((i : ℝ) + 1) - 89 / 2)) * pCoeffReal x i) * y ^ (i + 1)) +
        (∑ i ∈ Finset.range 26, (((i : ℝ) + 2 - 137 / 2) * pCoeffReal x i) * y ^ (i + 2)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_succ, pow_succ]; ring
    _ = evalPoly28 (qCoeffReal x) y := by
          rw [hsum0, hsum1, hsum2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          unfold evalPoly28 qCoeffReal
          refine Finset.sum_congr rfl fun i _ ↦ by ring

lemma pCoeffReal_int (x : ℤ) (i : ℕ) :
    denomD25 * pCoeffReal (x : ℝ) i = (pCoeffScaledZ x i : ℝ) := by
  unfold pCoeffReal pCoeffScaledZ
  by_cases hi : i ≤ 25
  · rw [ite_eq_left hi, ite_eq_left hi, sumRangeZ_cast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [witnessWeightReal_eq_scaled]
    have hD : denomD25 ≠ 0 := ne_of_gt denomD25_pos
    change denomD25 * ((witnessWeightScaledZ j : ℝ) / denomD25 * (x : ℝ) ^ j * (Nat.choose (25 - j) i : ℝ)) =
      (((witnessWeightScaledZ j * x ^ j * (Nat.choose (25 - j) i : ℤ) : ℤ)) : ℝ)
    push_cast
    field_simp [hD]
  · rw [ite_eq_right hi, ite_eq_right hi]; simp

lemma qCoeffReal_int (x : ℤ) (i : ℕ) :
    2 * denomD25 * qCoeffReal (x : ℝ) i = (qCoeffScaledZ x i : ℝ) := by
  unfold qCoeffReal qCoeffScaledZ
  have hp0 := pCoeffReal_int x i
  have hp1 := pCoeffReal_int x (i - 1)
  have hp2 := pCoeffReal_int x (i - 2)
  by_cases h1 : 1 ≤ i
  · by_cases h2 : 2 ≤ i
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h1, ite_eq_left h2]
      change 2 * denomD25 *
          ((24 + (i : ℝ)) * (1 + (x : ℝ)) * pCoeffReal (x : ℝ) i +
            (((i : ℝ) - 5 / 2) * (x : ℝ) + (2 * (i : ℝ) - 89 / 2)) * pCoeffReal (x : ℝ) (i - 1) +
            ((i : ℝ) - 137 / 2) * pCoeffReal (x : ℝ) (i - 2)) =
        (((2 * (24 + (i : ℤ)) * ((1 + x) * pCoeffScaledZ x i) +
          ((2 * (i : ℤ) - 5) * x + (4 * (i : ℤ) - 89)) * pCoeffScaledZ x (i - 1) +
          (2 * (i : ℤ) - 137) * pCoeffScaledZ x (i - 2) : ℤ)) : ℝ)
      push_cast
      linear_combination 2 * (24 + (i : ℝ)) * (1 + (x : ℝ)) * hp0 +
        ((2 * (i : ℝ) - 5) * (x : ℝ) + (4 * (i : ℝ) - 89)) * hp1 +
        (2 * (i : ℝ) - 137) * hp2
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1, ite_eq_right h2]
      change 2 * denomD25 *
          ((24 + (i : ℝ)) * (1 + (x : ℝ)) * pCoeffReal (x : ℝ) i +
            (((i : ℝ) - 5 / 2) * (x : ℝ) + (2 * (i : ℝ) - 89 / 2)) * pCoeffReal (x : ℝ) (i - 1) + 0) =
        (((2 * (24 + (i : ℤ)) * ((1 + x) * pCoeffScaledZ x i) +
          ((2 * (i : ℤ) - 5) * x + (4 * (i : ℤ) - 89)) * pCoeffScaledZ x (i - 1) + 0 : ℤ)) : ℝ)
      push_cast
      linear_combination 2 * (24 + (i : ℝ)) * (1 + (x : ℝ)) * hp0 +
        ((2 * (i : ℝ) - 5) * (x : ℝ) + (4 * (i : ℝ) - 89)) * hp1
  · have h2 : ¬ 2 ≤ i := by omega
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
    change 2 * denomD25 * ((24 + (i : ℝ)) * (1 + (x : ℝ)) * pCoeffReal (x : ℝ) i + 0 + 0) =
      (((2 * (24 + (i : ℤ)) * ((1 + x) * pCoeffScaledZ x i) + 0 + 0 : ℤ)) : ℝ)
    push_cast
    linear_combination 2 * (24 + (i : ℝ)) * (1 + (x : ℝ)) * hp0

lemma evalPoly28_qCoeffReal_rat (x num s : ℤ) (hs : 0 < s) :
    (s : ℝ) ^ 27 * (2 * denomD25) * evalPoly28 (qCoeffReal (x : ℝ)) ((num : ℝ) / (s : ℝ)) =
      (qHomogEvalZ x num s : ℝ) := by
  unfold evalPoly28 qHomogEvalZ
  rw [sumRangeZ_cast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hs_ne : (s : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hs)
  have hpow : (s : ℝ) ^ 27 * ((num : ℝ) / (s : ℝ)) ^ i =
      (num : ℝ) ^ i * (s : ℝ) ^ (27 - i) := by
    have hsplit : (s : ℝ) ^ 27 = (s : ℝ) ^ i * (s : ℝ) ^ (27 - i) := by
      rw [← pow_add, show i + (27 - i) = 27 by omega]
    rw [hsplit, div_pow]
    field_simp [pow_ne_zero i hs_ne]
  have hq := qCoeffReal_int x i
  change (s : ℝ) ^ 27 * (2 * denomD25) * (qCoeffReal (x : ℝ) i * ((num : ℝ) / (s : ℝ)) ^ i) =
    (((qCoeffScaledZ x i * num ^ i * s ^ (27 - i) : ℤ)) : ℝ)
  push_cast
  calc (s : ℝ) ^ 27 * (2 * denomD25) * (qCoeffReal (x : ℝ) i * ((num : ℝ) / (s : ℝ)) ^ i)
      = (2 * denomD25 * qCoeffReal (x : ℝ) i) * ((s : ℝ) ^ 27 * ((num : ℝ) / (s : ℝ)) ^ i) := by ring
    _ = (qCoeffScaledZ x i : ℝ) * ((num : ℝ) ^ i * (s : ℝ) ^ (27 - i)) := by rw [hq, hpow]
    _ = _ := by ring


lemma beta_step_right {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ProbabilityTheory.beta u (v + 1) = (v / (u + v)) * ProbabilityTheory.beta u v := by
  unfold ProbabilityTheory.beta
  have huv : 0 < u + v := add_pos hu hv
  have hG : Real.Gamma (u + v) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos huv)
  rw [Real.Gamma_add_one (ne_of_gt hv), ← add_assoc, Real.Gamma_add_one (ne_of_gt huv)]
  field_simp [ne_of_gt huv, hG]

lemma beta_40_half_shift_ratio : ∀ (j : ℕ), j ≤ 25 →
    ProbabilityTheory.beta 40 ((j : ℝ) + 1 / 2) / ProbabilityTheory.beta 40 (1 / 2) =
      betaMomentWitness j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Nat.cast_zero, zero_add]
    rw [div_self (ne_of_gt (ProbabilityTheory.beta_pos (by norm_num) (by norm_num))),
      betaMomentWitness_zero]
  | succ k ih =>
    intro hk
    have hk_lt : k < 25 := by omega
    rw [Nat.cast_succ, show (k : ℝ) + 1 + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 by ring,
      beta_step_right (by norm_num) (by positivity), mul_div_assoc, mul_comm (_ / _),
      ih (by omega), betaMomentWitness_succ hk_lt]
    congr 1
    have h1 : (40 : ℝ) + ((k : ℝ) + 1 / 2) ≠ 0 := by positivity
    have h2 : (2 * (k : ℝ) + 81) ≠ 0 := by positivity
    field_simp [h1, h2]
    ring

noncomputable def witnessPhi (x y : ℝ) : ℝ :=
  y ^ (24 : ℕ) * (1 + y) ^ (-(51 / 2 : ℝ)) * (1 + y + x) ^ (-(65 : ℝ)) * witnessP x y

lemma hasDerivAt_witnessPhi {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (witnessPhi x)
      (y ^ (23 : ℕ) * (1 + y) ^ (-(53 / 2 : ℝ)) * (1 + y + x) ^ (-(66 : ℝ)) * witnessQ x y) y := by
  have hw : 0 < 1 + y := by linarith
  have hwx : 0 < 1 + y + x := by linarith
  have hd1 : HasDerivAt (fun u : ℝ ↦ u ^ (24 : ℕ)) (24 * y ^ (23 : ℕ)) y := by
    simpa using hasDerivAt_pow 24 y
  have hd2 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ (-(51 / 2 : ℝ)))
      (-(51 / 2 : ℝ) * (1 + y) ^ (-(53 / 2 : ℝ))) y := by
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 y := by
      simpa using (hasDerivAt_id' y).const_add 1
    convert hlin.rpow_const (p := -(51 / 2 : ℝ)) (Or.inl (ne_of_gt hw)) using 1
    norm_num
  have hd3 : HasDerivAt (fun u : ℝ ↦ (1 + u + x) ^ (-(65 : ℝ)))
      (-(65 : ℝ) * (1 + y + x) ^ (-(66 : ℝ))) y := by
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u + x) 1 y := by
      simpa using ((hasDerivAt_id' y).const_add 1).add_const x
    convert hlin.rpow_const (p := -(65 : ℝ)) (Or.inl (ne_of_gt hwx)) using 1
    norm_num
  have hd4 := hasDerivAt_witnessP x y
  have hprod := ((hd1.mul hd2).mul hd3).mul hd4
  change HasDerivAt (witnessPhi x) _ y at hprod
  refine hprod.congr_deriv ?_
  dsimp only [Pi.mul_apply]
  have hw_split : (1 + y) ^ (-(51 / 2 : ℝ)) = (1 + y) * (1 + y) ^ (-(53 / 2 : ℝ)) := by
    calc (1 + y) ^ (-(51 / 2 : ℝ)) = (1 + y) ^ ((1 : ℝ) + (-(53 / 2 : ℝ))) := by norm_num
      _ = (1 + y) * (1 + y) ^ (-(53 / 2 : ℝ)) := by rw [Real.rpow_add hw, Real.rpow_one]
  have hwx_split : (1 + y + x) ^ (-(65 : ℝ)) = (1 + y + x) * (1 + y + x) ^ (-(66 : ℝ)) := by
    calc (1 + y + x) ^ (-(65 : ℝ)) = (1 + y + x) ^ ((1 : ℝ) + (-(66 : ℝ))) := by norm_num
      _ = (1 + y + x) * (1 + y + x) ^ (-(66 : ℝ)) := by rw [Real.rpow_add hwx, Real.rpow_one]
  have hy_split : y ^ (24 : ℕ) = y * y ^ (23 : ℕ) := by rw [pow_succ']
  unfold witnessQ
  rw [hw_split, hwx_split, hy_split]
  ring

def ValidWitnessSignPattern (x : ℝ) : Prop :=
  0 < x ∧
  (∀ i < 11, 0 < qCoeffReal x i) ∧
  (∀ i, 11 ≤ i → i < 20 → qCoeffReal x i < 0) ∧
  (∀ i, 20 ≤ i → i < 26 → 0 < qCoeffReal x i) ∧
  (∀ i, 26 ≤ i → i < 28 → qCoeffReal x i < 0) ∧
  0 < evalPoly28 (qCoeffReal x) 16 ∧
  evalPoly28 (qCoeffReal x) 24 < 0 ∧
  0 < evalPoly28 (qCoeffReal x) 36 ∧
  evalPoly28 (qCoeffReal x) 50 < 0

lemma continuous_pCoeffReal (i : ℕ) : Continuous (fun x : ℝ ↦ pCoeffReal x i) := by
  unfold pCoeffReal
  by_cases hi : i ≤ 25
  · simp only [hi, ↓reduceIte]
    exact continuous_finsetSum _ fun j _ ↦
      (continuous_const.mul (continuous_pow j)).mul continuous_const
  · simp only [hi, ↓reduceIte]
    exact continuous_const

lemma continuous_qCoeffReal (i : ℕ) : Continuous (fun x : ℝ ↦ qCoeffReal x i) := by
  unfold qCoeffReal
  have h0 : Continuous (fun x : ℝ ↦ (24 + (i : ℝ)) * (1 + x) * pCoeffReal x i) :=
    (continuous_const.mul (continuous_const.add continuous_id)).mul (continuous_pCoeffReal i)
  have h1 : Continuous (fun x : ℝ ↦
      if 1 ≤ i then (((i : ℝ) - 5 / 2) * x + (2 * (i : ℝ) - 89 / 2)) * pCoeffReal x (i - 1) else 0) := by
    by_cases hc : 1 ≤ i
    · simp only [hc, ↓reduceIte]
      exact ((continuous_const.mul continuous_id).add continuous_const).mul (continuous_pCoeffReal (i - 1))
    · simp only [hc, ↓reduceIte]; exact continuous_const
  have h2 : Continuous (fun x : ℝ ↦
      if 2 ≤ i then ((i : ℝ) - 137 / 2) * pCoeffReal x (i - 2) else 0) := by
    by_cases hc : 2 ≤ i
    · simp only [hc, ↓reduceIte]
      exact continuous_const.mul (continuous_pCoeffReal (i - 2))
    · simp only [hc, ↓reduceIte]; exact continuous_const
  exact (h0.add h1).add h2

lemma continuous_evalPoly28_qCoeffReal (y : ℝ) :
    Continuous (fun x : ℝ ↦ evalPoly28 (qCoeffReal x) y) := by
  unfold evalPoly28
  exact continuous_finsetSum _ fun i _ ↦ (continuous_qCoeffReal i).mul continuous_const

lemma qCoeffReal_100_signs :
    (∀ i < 11, 0 < qCoeffReal 100 i) ∧
    (∀ i, 11 ≤ i → i < 20 → qCoeffReal 100 i < 0) ∧
    (∀ i, 20 ≤ i → i < 26 → 0 < qCoeffReal 100 i) ∧
    (∀ i, 26 ≤ i → i < 28 → qCoeffReal 100 i < 0) := by
  have h2D : 0 < 2 * denomD25 := mul_pos two_pos denomD25_pos
  have hq : ∀ i : ℕ, 2 * denomD25 * qCoeffReal 100 i = (qCoeffScaledZ 100 i : ℝ) := by
    intro i; simpa using qCoeffReal_int 100 i
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have hpos : 0 < (qCoeffScaledZ 100 i : ℝ) :=
      Int.cast_pos.mpr (qCoeffScaledZ_100_run1 ⟨i, hi⟩)
    rw [← hq i] at hpos
    exact pos_of_mul_pos_right hpos h2D.le
  · intro i hlo hhi
    have hneg : (qCoeffScaledZ 100 i : ℝ) < 0 := by
      have hk := qCoeffScaledZ_100_run2 ⟨i - 11, by omega⟩
      have hidx : 11 + (i - 11) = i := by omega
      dsimp at hk; rw [hidx] at hk
      exact Int.cast_lt_zero.mpr hk
    rw [← hq i] at hneg
    exact neg_of_mul_neg_right hneg h2D.le
  · intro i hlo hhi
    have hpos : 0 < (qCoeffScaledZ 100 i : ℝ) := by
      have hk := qCoeffScaledZ_100_run3 ⟨i - 20, by omega⟩
      have hidx : 20 + (i - 20) = i := by omega
      dsimp at hk; rw [hidx] at hk
      exact Int.cast_pos.mpr hk
    rw [← hq i] at hpos
    exact pos_of_mul_pos_right hpos h2D.le
  · intro i hlo hhi
    have hneg : (qCoeffScaledZ 100 i : ℝ) < 0 := by
      have hk := qCoeffScaledZ_100_run4 ⟨i - 26, by omega⟩
      have hidx : 26 + (i - 26) = i := by omega
      dsimp at hk; rw [hidx] at hk
      exact Int.cast_lt_zero.mpr hk
    rw [← hq i] at hneg
    exact neg_of_mul_neg_right hneg h2D.le

lemma evalPoly28_100_signs :
    0 < evalPoly28 (qCoeffReal 100) 16 ∧
    evalPoly28 (qCoeffReal 100) 24 < 0 ∧
    0 < evalPoly28 (qCoeffReal 100) 36 ∧
    evalPoly28 (qCoeffReal 100) 50 < 0 ∧
    0 < evalPoly28 (qCoeffReal 100) (19744 / 1000) ∧
    evalPoly28 (qCoeffReal 100) (19745 / 1000) < 0 ∧
    evalPoly28 (qCoeffReal 100) (31395 / 1000) < 0 ∧
    0 < evalPoly28 (qCoeffReal 100) (31396 / 1000) ∧
    0 < evalPoly28 (qCoeffReal 100) (39327 / 1000) ∧
    evalPoly28 (qCoeffReal 100) (39328 / 1000) < 0 := by
  have h2D : 0 < 2 * denomD25 := mul_pos two_pos denomD25_pos
  have hpos_rat : ∀ (num s : ℤ), 0 < s → 0 < qHomogEvalZ 100 num s →
      0 < evalPoly28 (qCoeffReal 100) ((num : ℝ) / (s : ℝ)) := by
    intro num s hs hZ
    have hscale : 0 < (s : ℝ) ^ 27 * (2 * denomD25) :=
      mul_pos (pow_pos (Int.cast_pos.mpr hs) 27) h2D
    have hid := evalPoly28_qCoeffReal_rat 100 num s hs
    have hR : 0 < (qHomogEvalZ 100 num s : ℝ) := Int.cast_pos.mpr hZ
    rw [← hid] at hR
    exact pos_of_mul_pos_right (by simpa using hR) hscale.le
  have hneg_rat : ∀ (num s : ℤ), 0 < s → qHomogEvalZ 100 num s < 0 →
      evalPoly28 (qCoeffReal 100) ((num : ℝ) / (s : ℝ)) < 0 := by
    intro num s hs hZ
    have hscale : 0 < (s : ℝ) ^ 27 * (2 * denomD25) :=
      mul_pos (pow_pos (Int.cast_pos.mpr hs) 27) h2D
    have hid := evalPoly28_qCoeffReal_rat 100 num s hs
    have hR : (qHomogEvalZ 100 num s : ℝ) < 0 := Int.cast_lt_zero.mpr hZ
    rw [← hid] at hR
    exact neg_of_mul_neg_right (by simpa using hR) hscale.le
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10⟩ := qHomogEvalZ_100_pts
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hpos_rat 16 1 (by decide) hp1
  · simpa using hneg_rat 24 1 (by decide) hp2
  · simpa using hpos_rat 36 1 (by decide) hp3
  · simpa using hneg_rat 50 1 (by decide) hp4
  · simpa using hpos_rat 19744 1000 (by decide) hp5
  · simpa using hneg_rat 19745 1000 (by decide) hp6
  · simpa using hneg_rat 31395 1000 (by decide) hp7
  · simpa using hpos_rat 31396 1000 (by decide) hp8
  · simpa using hpos_rat 39327 1000 (by decide) hp9
  · simpa using hneg_rat 39328 1000 (by decide) hp10

lemma validWitnessSignPattern_100 : ValidWitnessSignPattern 100 := by
  obtain ⟨hc1, hc2, hc3, hc4⟩ := qCoeffReal_100_signs
  obtain ⟨hp1, hp2, hp3, hp4, _⟩ := evalPoly28_100_signs
  exact ⟨by norm_num, hc1, hc2, hc3, hc4, hp1, hp2, hp3, hp4⟩

lemma exists_open_interval_validWitnessSignPattern :
    ∃ δ > 0, ∀ f₁ ∈ Set.Ioo (100 - δ) (100 + δ), ValidWitnessSignPattern f₁ := by
  have h100 := validWitnessSignPattern_100
  have hev_x : ∀ᶠ x in 𝓝 (100 : ℝ), 0 < x :=
    continuous_id.tendsto 100 (Ioi_mem_nhds (by norm_num))
  have hev_c1 : ∀ᶠ x in 𝓝 (100 : ℝ), ∀ i ∈ Finset.range 11, 0 < qCoeffReal x i := by
    rw [eventually_all_finset]
    intro i hi; rw [Finset.mem_range] at hi
    exact (continuous_qCoeffReal i).tendsto 100 (Ioi_mem_nhds (h100.2.1 i hi))
  have hev_c2 : ∀ᶠ x in 𝓝 (100 : ℝ), ∀ i ∈ Finset.Ico 11 20, qCoeffReal x i < 0 := by
    rw [eventually_all_finset]
    intro i hi; rw [Finset.mem_Ico] at hi
    exact (continuous_qCoeffReal i).tendsto 100 (Iio_mem_nhds (h100.2.2.1 i hi.1 hi.2))
  have hev_c3 : ∀ᶠ x in 𝓝 (100 : ℝ), ∀ i ∈ Finset.Ico 20 26, 0 < qCoeffReal x i := by
    rw [eventually_all_finset]
    intro i hi; rw [Finset.mem_Ico] at hi
    exact (continuous_qCoeffReal i).tendsto 100 (Ioi_mem_nhds (h100.2.2.2.1 i hi.1 hi.2))
  have hev_c4 : ∀ᶠ x in 𝓝 (100 : ℝ), ∀ i ∈ Finset.Ico 26 28, qCoeffReal x i < 0 := by
    rw [eventually_all_finset]
    intro i hi; rw [Finset.mem_Ico] at hi
    exact (continuous_qCoeffReal i).tendsto 100 (Iio_mem_nhds (h100.2.2.2.2.1 i hi.1 hi.2))
  have hev_p1 : ∀ᶠ x in 𝓝 (100 : ℝ), 0 < evalPoly28 (qCoeffReal x) 16 :=
    (continuous_evalPoly28_qCoeffReal 16).tendsto 100 (Ioi_mem_nhds h100.2.2.2.2.2.1)
  have hev_p2 : ∀ᶠ x in 𝓝 (100 : ℝ), evalPoly28 (qCoeffReal x) 24 < 0 :=
    (continuous_evalPoly28_qCoeffReal 24).tendsto 100 (Iio_mem_nhds h100.2.2.2.2.2.2.1)
  have hev_p3 : ∀ᶠ x in 𝓝 (100 : ℝ), 0 < evalPoly28 (qCoeffReal x) 36 :=
    (continuous_evalPoly28_qCoeffReal 36).tendsto 100 (Ioi_mem_nhds h100.2.2.2.2.2.2.2.1)
  have hev_p4 : ∀ᶠ x in 𝓝 (100 : ℝ), evalPoly28 (qCoeffReal x) 50 < 0 :=
    (continuous_evalPoly28_qCoeffReal 50).tendsto 100 (Iio_mem_nhds h100.2.2.2.2.2.2.2.2)
  have hall := hev_x.and (hev_c1.and (hev_c2.and (hev_c3.and (hev_c4.and
    (hev_p1.and (hev_p2.and (hev_p3.and hev_p4)))))))
  rw [Metric.eventually_nhds_iff] at hall
  obtain ⟨δ, hδ, hball⟩ := hall
  refine ⟨δ, hδ, fun f₁ hf₁ ↦ ?_⟩
  have hdist : dist f₁ 100 < δ := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hf₁.1], by linarith [hf₁.2]⟩
  obtain ⟨hx, hc1, hc2, hc3, hc4, hp1, hp2, hp3, hp4⟩ := hball hdist
  refine ⟨hx, fun i hi ↦ hc1 i (Finset.mem_range.mpr hi),
    fun i h1 h2 ↦ hc2 i (Finset.mem_Ico.mpr ⟨h1, h2⟩),
    fun i h1 h2 ↦ hc3 i (Finset.mem_Ico.mpr ⟨h1, h2⟩),
    fun i h1 h2 ↦ hc4 i (Finset.mem_Ico.mpr ⟨h1, h2⟩), hp1, hp2, hp3, hp4⟩


lemma betaMomentWitness_eq_integral {j : ℕ} (hj : j ≤ 25) :
    (∫ v in Set.Ioo (0 : ℝ) 1,
      (1 - v) ^ j * ProbabilityTheory.betaPDFReal 40 (1 / 2) v) =
      betaMomentWitness j := by
  have hcongr : (∫ v in Set.Ioo (0 : ℝ) 1,
      (1 - v) ^ j * ProbabilityTheory.betaPDFReal 40 (1 / 2) v) =
      (ProbabilityTheory.beta 40 (1 / 2))⁻¹ *
        ∫ v in Set.Ioo (0 : ℝ) 1,
          v ^ ((40 : ℝ) - 1) * (1 - v) ^ (((j : ℝ) + 1 / 2) - 1) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    rw [betaPDFReal_eq_on_Ioo hv]
    have h1mv : 0 < 1 - v := by linarith [hv.2]
    have hpow : (1 - v) ^ j * (1 - v) ^ ((1 / 2 : ℝ) - 1) =
        (1 - v) ^ (((j : ℝ) + 1 / 2) - 1) := by
      rw [← Real.rpow_natCast (1 - v) j, ← Real.rpow_add h1mv]
      congr 1; ring
    calc (1 - v) ^ j * ((ProbabilityTheory.beta 40 (1 / 2))⁻¹ *
            (v ^ ((40 : ℝ) - 1) * (1 - v) ^ ((1 / 2 : ℝ) - 1)))
        = (ProbabilityTheory.beta 40 (1 / 2))⁻¹ *
            (v ^ ((40 : ℝ) - 1) * ((1 - v) ^ j * (1 - v) ^ ((1 / 2 : ℝ) - 1))) := by ring
      _ = _ := by rw [hpow]
  rw [hcongr, real_betaIntegral_eq (by norm_num) (by positivity), ← div_eq_inv_mul,
    beta_40_half_shift_ratio j hj]

lemma integrableOn_one_sub_pow_mul_betaPDFReal_witness (j : ℕ) :
    IntegrableOn (fun v : ℝ ↦ (1 - v) ^ j * ProbabilityTheory.betaPDFReal 40 (1 / 2) v)
      (Set.Ioo (0 : ℝ) 1) := by
  have hcont : ContinuousOn (fun v : ℝ ↦ (1 - v) ^ j * ProbabilityTheory.betaPDFReal 40 (1 / 2) v)
      (Set.Ioo (0 : ℝ) 1) := by
    refine ContinuousOn.congr (f := fun v ↦ (ProbabilityTheory.beta 40 (1 / 2))⁻¹ *
        ((1 - v) ^ j * (v ^ ((40 : ℝ) - 1) * (1 - v) ^ ((1 / 2 : ℝ) - 1)))) ?_
      (fun v hv ↦ by rw [betaPDFReal_eq_on_Ioo hv]; ring)
    intro v hv
    have h1mv : (1 : ℝ) - v ≠ 0 := by linarith [hv.2]
    exact (continuousAt_const.mul ((((continuous_const.sub continuous_id).pow j).continuousAt).mul
      ((ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (ne_of_gt hv.1))).mul
        (ContinuousAt.rpow (continuous_const.sub continuous_id).continuousAt continuousAt_const
          (Or.inl h1mv))))).continuousWithinAt
  refine Integrable.mono' (integrableOn_betaPDFReal_Ioo (u := 40) (v := 1 / 2) (by norm_num) (by norm_num))
    (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  have h1mv_pos : 0 < 1 - v := by linarith [hv.2]
  have hpdf : 0 < ProbabilityTheory.betaPDFReal 40 (1 / 2) v :=
    ProbabilityTheory.betaPDFReal_pos hv.1 hv.2 (by norm_num) (by norm_num)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg h1mv_pos.le j) hpdf.le)]
  calc (1 - v) ^ j * ProbabilityTheory.betaPDFReal 40 (1 / 2) v
      ≤ 1 * ProbabilityTheory.betaPDFReal 40 (1 / 2) v :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ h1mv_pos.le (by linarith [hv.1])) hpdf.le
    _ = _ := one_mul _

lemma witnessP_eq_beta_integral (x y : ℝ) :
    (∫ v in Set.Ioo (0 : ℝ) 1,
      (1 + y + x * (1 - v)) ^ (25 : ℕ) * ProbabilityTheory.betaPDFReal 40 (1 / 2) v) =
      witnessP x y := by
  have hexp : ∀ v : ℝ,
      (1 + y + x * (1 - v)) ^ (25 : ℕ) * ProbabilityTheory.betaPDFReal 40 (1 / 2) v =
        ∑ j ∈ Finset.range 26,
          ((Nat.choose 25 j : ℝ) * x ^ j * (1 + y) ^ (25 - j)) *
            ((1 - v) ^ j * ProbabilityTheory.betaPDFReal 40 (1 / 2) v) := by
    intro v
    rw [add_comm (1 + y) (x * (1 - v)), add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow]; ring
  have hcongr : (∫ v in Set.Ioo (0 : ℝ) 1,
      (1 + y + x * (1 - v)) ^ (25 : ℕ) * ProbabilityTheory.betaPDFReal 40 (1 / 2) v) =
      ∫ v in Set.Ioo (0 : ℝ) 1,
        ∑ j ∈ Finset.range 26,
          ((Nat.choose 25 j : ℝ) * x ^ j * (1 + y) ^ (25 - j)) *
            ((1 - v) ^ j * ProbabilityTheory.betaPDFReal 40 (1 / 2) v) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ hexp v
  rw [hcongr, MeasureTheory.integral_finsetSum _ fun j _ ↦
    (integrableOn_one_sub_pow_mul_betaPDFReal_witness j).const_mul _]
  unfold witnessP witnessWeightReal
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [MeasureTheory.integral_const_mul, betaMomentWitness_eq_integral (by omega)]
  ring

noncomputable def witnessCondScale (f₁ : ℝ) : ℝ :=
  ((40 * 50 / (40 * 41 : ℝ)) * bivariateFNormConst 40 50 40 41 * f₁ ^ (19 : ℝ)) /
    ∫ u in Set.Ioi (0 : ℝ), bivariateFDensity 40 50 40 41 f₁ u

lemma witnessCondScale_pos {f₁ : ℝ} (hf₁ : 0 < f₁) :
    0 < witnessCondScale f₁ := by
  unfold witnessCondScale
  have hm_pos := (integrableOn_and_pos_marginal_F2
    (by norm_num : (0 : ℝ) < 40) (by norm_num : (0 : ℝ) < 50)
    (by norm_num : (0 : ℝ) < 40) (by norm_num : (40 : ℝ) ≤ 41) hf₁).2
  have hK_pos := bivariateFNormConst_pos
    (by norm_num : (0 : ℝ) < 40) (by norm_num : (0 : ℝ) < 50)
    (by norm_num : (0 : ℝ) < 40) (by norm_num : (40 : ℝ) ≤ 41)
  exact div_pos
    (mul_pos (mul_pos (by norm_num) hK_pos) (Real.rpow_pos_of_pos hf₁ 19)) hm_pos

lemma condDensityF2GivenF1_witness_eq_phi {f₁ y : ℝ} (hf₁ : 0 < f₁) (hy : 0 < y) :
    condDensityF2GivenF1 40 50 40 41 f₁ ((41 / 50 : ℝ) * y) =
      witnessCondScale f₁ * witnessPhi f₁ y := by
  have hf₂ : 0 < (41 / 50 : ℝ) * y := by positivity
  have hw : 0 < 1 + y := by linarith
  have hwx : 0 < 1 + y + f₁ := by linarith
  have hz_pos : 0 < f₁ / (1 + y) := div_pos hf₁ hw
  have hnum : bivariateFDensity 40 50 40 41 f₁ ((41 / 50 : ℝ) * y) =
      ((40 * 50 / (40 * 41 : ℝ)) * bivariateFNormConst 40 50 40 41 * f₁ ^ (19 : ℝ)) *
        witnessPhi f₁ y := by
    unfold bivariateFDensity
    rw [ite_eq_left ⟨hf₁.le, hf₂.le⟩]
    have hx_arg : (40 : ℝ) * f₁ / 40 = f₁ := by ring
    have hy_arg : (50 : ℝ) * ((41 / 50 : ℝ) * y) / 41 = y := by ring
    rw [hx_arg, hy_arg]
    have hker := bivariateFDensityXY_eq_kernel (n₁ := 40) (n₂ := 50) (ν₁ := 40) (ν₂ := 41)
      hf₁.le hy.le
    dsimp only at hker
    rw [hker]
    have ha : (40 : ℝ) / 2 - 1 = 19 := by norm_num
    have hb1 : (50 : ℝ) / 2 - 1 = 24 := by norm_num
    have hU : (40 : ℝ) / 2 + 40 / 2 = 40 := by norm_num
    have he : ((41 : ℝ) - 40) / 2 = 1 / 2 := by norm_num
    have hb : (50 : ℝ) / 2 = 25 := by norm_num
    have hM : -((40 : ℝ) / 2 + 40 / 2 + (41 - 40) / 2 + 50 / 2) = -(131 / 2 : ℝ) := by norm_num
    rw [ha, hb1, hM, hU, he, hb]
    have heul := hypergeomKernel_euler_transform
      (U := 40) (e := 1 / 2) (b := 25) (z := f₁ / (1 + y))
      (by norm_num) (by norm_num) (by norm_num) hz_pos.le
    rw [heul]
    have h1z : 1 + f₁ / (1 + y) = (1 + y + f₁) / (1 + y) := by
      field_simp [ne_of_gt hw]
    have hpow_1z : (1 + f₁ / (1 + y)) ^ (-(40 : ℝ)) =
        (1 + y + f₁) ^ (-(40 : ℝ)) * (1 + y) ^ (40 : ℝ) := by
      rw [h1z, Real.rpow_neg (div_nonneg hwx.le hw.le), Real.div_rpow hwx.le hw.le,
        inv_div, div_eq_mul_inv, ← Real.rpow_neg hwx.le, mul_comm]
    have hint_eq : (∫ v in Set.Ioo (0 : ℝ) 1,
        (1 - (f₁ / (1 + y)) / (1 + f₁ / (1 + y)) * v) ^ (25 : ℝ) *
          ProbabilityTheory.betaPDFReal 40 (1 / 2) v) =
        (1 + y + f₁) ^ (-(25 : ℝ)) * witnessP f₁ y := by
      rw [← witnessP_eq_beta_integral f₁ y, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
      have harg : 1 - (f₁ / (1 + y)) / (1 + f₁ / (1 + y)) * v =
          (1 + y + f₁ * (1 - v)) / (1 + y + f₁) := by
        rw [h1z]
        field_simp [ne_of_gt hw, ne_of_gt hwx]
        ring
      have hnum_nn : 0 ≤ 1 + y + f₁ * (1 - v) := by
        have : 0 ≤ 1 - v := by linarith [hv.2]
        nlinarith
      rw [harg, Real.div_rpow hnum_nn hwx.le, div_eq_mul_inv,
        ← Real.rpow_neg hwx.le, show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, mul_comm ((1 + y + f₁ * (1 - v)) ^ (25 : ℕ)), mul_assoc]
    rw [hpow_1z, hint_eq]
    have hy24 : y ^ (24 : ℝ) = y ^ (24 : ℕ) := by
      rw [show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hw_comb : (1 + y) ^ (-(131 / 2 : ℝ)) * (1 + y) ^ (40 : ℝ) =
        (1 + y) ^ (-(51 / 2 : ℝ)) := by
      rw [← Real.rpow_add hw]; congr 1; norm_num
    have hwx_comb : (1 + y + f₁) ^ (-(40 : ℝ)) * (1 + y + f₁) ^ (-(25 : ℝ)) =
        (1 + y + f₁) ^ (-(65 : ℝ)) := by
      rw [← Real.rpow_add hwx]; congr 1; norm_num
    unfold witnessPhi
    calc (40 * 50 / (40 * 41)) *
          (bivariateFNormConst 40 50 40 41 * f₁ ^ (19 : ℝ) * y ^ (24 : ℝ) *
            (1 + y) ^ (-(131 / 2 : ℝ)) *
            ((1 + y + f₁) ^ (-(40 : ℝ)) * (1 + y) ^ (40 : ℝ) *
              ((1 + y + f₁) ^ (-(25 : ℝ)) * witnessP f₁ y)))
        = ((40 * 50 / (40 * 41)) * bivariateFNormConst 40 50 40 41 * f₁ ^ (19 : ℝ)) *
            (y ^ (24 : ℝ) * ((1 + y) ^ (-(131 / 2 : ℝ)) * (1 + y) ^ (40 : ℝ)) *
              ((1 + y + f₁) ^ (-(40 : ℝ)) * (1 + y + f₁) ^ (-(25 : ℝ))) * witnessP f₁ y) := by ring
      _ = _ := by rw [hy24, hw_comb, hwx_comb]
  unfold condDensityF2GivenF1 witnessCondScale
  rw [hnum, mul_div_right_comm]

lemma condDensityF2GivenF1_four_intervals_of_roots {f₁ y₁ y₂ y₃ : ℝ}
    (hf₁ : 0 < f₁) (hy₁ : 0 < y₁) (hy₁₂ : y₁ < y₂) (hy₂₃ : y₂ < y₃)
    (hpos1 : ∀ y ∈ Set.Ioo 0 y₁, 0 < evalPoly28 (qCoeffReal f₁) y)
    (hneg1 : ∀ y ∈ Set.Ioo y₁ y₂, evalPoly28 (qCoeffReal f₁) y < 0)
    (hpos2 : ∀ y ∈ Set.Ioo y₂ y₃, 0 < evalPoly28 (qCoeffReal f₁) y)
    (hneg2 : ∀ y ∈ Set.Ioi y₃, evalPoly28 (qCoeffReal f₁) y < 0) :
    let m₁ := (41 / 50 : ℝ) * y₁
    let u := (41 / 50 : ℝ) * y₂
    let m₂ := (41 / 50 : ℝ) * y₃
    StrictMonoOn (condDensityF2GivenF1 40 50 40 41 f₁) (Set.Ioc 0 m₁) ∧
    StrictAntiOn (condDensityF2GivenF1 40 50 40 41 f₁) (Set.Icc m₁ u) ∧
    StrictMonoOn (condDensityF2GivenF1 40 50 40 41 f₁) (Set.Icc u m₂) ∧
    StrictAntiOn (condDensityF2GivenF1 40 50 40 41 f₁) (Set.Ici m₂) := by
  have hy₂_pos : 0 < y₂ := lt_trans hy₁ hy₁₂
  have hy₃_pos : 0 < y₃ := lt_trans hy₂_pos hy₂₃
  have hcont_phi : ContinuousOn (witnessPhi f₁) (Set.Ioi 0) :=
    fun y hy ↦ (hasDerivAt_witnessPhi hf₁ hy).continuousAt.continuousWithinAt
  have hfac_pos : ∀ y > 0,
      0 < y ^ (23 : ℕ) * (1 + y) ^ (-(53 / 2 : ℝ)) * (1 + y + f₁) ^ (-(66 : ℝ)) := by
    intro y hy
    exact mul_pos (mul_pos (pow_pos hy 23) (Real.rpow_pos_of_pos (by linarith) _))
      (Real.rpow_pos_of_pos (by linarith) _)
  have hphi_mono1 : StrictMonoOn (witnessPhi f₁) (Set.Ioc 0 y₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 y₁)
      (hcont_phi.mono fun y hy ↦ hy.1) ?_
    rw [interior_Ioc]
    intro y hy
    rw [(hasDerivAt_witnessPhi hf₁ hy.1).deriv, witnessQ_eq_evalPoly28]
    exact mul_pos (hfac_pos y hy.1) (hpos1 y hy)
  have hphi_anti1 : StrictAntiOn (witnessPhi f₁) (Set.Icc y₁ y₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc y₁ y₂)
      (hcont_phi.mono fun y hy ↦ lt_of_lt_of_le hy₁ hy.1) ?_
    rw [interior_Icc]
    intro y hy
    have hy_pos : 0 < y := lt_trans hy₁ hy.1
    rw [(hasDerivAt_witnessPhi hf₁ hy_pos).deriv, witnessQ_eq_evalPoly28]
    exact mul_neg_of_pos_of_neg (hfac_pos y hy_pos) (hneg1 y hy)
  have hphi_mono2 : StrictMonoOn (witnessPhi f₁) (Set.Icc y₂ y₃) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc y₂ y₃)
      (hcont_phi.mono fun y hy ↦ lt_of_lt_of_le hy₂_pos hy.1) ?_
    rw [interior_Icc]
    intro y hy
    have hy_pos : 0 < y := lt_trans hy₂_pos hy.1
    rw [(hasDerivAt_witnessPhi hf₁ hy_pos).deriv, witnessQ_eq_evalPoly28]
    exact mul_pos (hfac_pos y hy_pos) (hpos2 y hy)
  have hphi_anti2 : StrictAntiOn (witnessPhi f₁) (Set.Ici y₃) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici y₃)
      (hcont_phi.mono fun y hy ↦ lt_of_lt_of_le hy₃_pos hy) ?_
    rw [interior_Ici]
    intro y hy
    have hy_pos : 0 < y := lt_trans hy₃_pos hy
    rw [(hasDerivAt_witnessPhi hf₁ hy_pos).deriv, witnessQ_eq_evalPoly28]
    exact mul_neg_of_pos_of_neg (hfac_pos y hy_pos) (hneg2 y hy)
  have hκ_pos := witnessCondScale_pos hf₁
  have hcond_of_y : ∀ f₂ > 0,
      condDensityF2GivenF1 40 50 40 41 f₁ f₂ =
        witnessCondScale f₁ * witnessPhi f₁ ((50 / 41 : ℝ) * f₂) := by
    intro f₂ hf₂
    have h1 : (41 / 50 : ℝ) * ((50 / 41 : ℝ) * f₂) = f₂ := by ring
    conv_lhs => rw [← h1]
    exact condDensityF2GivenF1_witness_eq_phi hf₁ (by positivity)
  have hm₁_pos : 0 < (41 / 50 : ℝ) * y₁ := by positivity
  have hu_pos : 0 < (41 / 50 : ℝ) * y₂ := by positivity
  have hm₂_pos : 0 < (41 / 50 : ℝ) * y₃ := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u₁ hu₁ u₂ hu₂ hlt
    have hu₁_pos : 0 < u₁ := hu₁.1
    have hu₂_pos : 0 < u₂ := hu₂.1
    rw [hcond_of_y u₁ hu₁_pos, hcond_of_y u₂ hu₂_pos]
    refine mul_lt_mul_of_pos_left (hphi_mono1 ⟨by positivity, ?_⟩ ⟨by positivity, ?_⟩ ?_) hκ_pos
    · linarith [hu₁.2]
    · linarith [hu₂.2]
    · linarith
  · intro u₁ hu₁ u₂ hu₂ hlt
    have hu₁_pos : 0 < u₁ := lt_of_lt_of_le hm₁_pos hu₁.1
    have hu₂_pos : 0 < u₂ := lt_trans hu₁_pos hlt
    rw [hcond_of_y u₁ hu₁_pos, hcond_of_y u₂ hu₂_pos]
    refine mul_lt_mul_of_pos_left (hphi_anti1 ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_) hκ_pos
    · linarith [hu₁.1]
    · linarith [hu₁.2]
    · linarith [hu₂.1]
    · linarith [hu₂.2]
    · linarith
  · intro u₁ hu₁ u₂ hu₂ hlt
    have hu₁_pos : 0 < u₁ := lt_of_lt_of_le hu_pos hu₁.1
    have hu₂_pos : 0 < u₂ := lt_trans hu₁_pos hlt
    rw [hcond_of_y u₁ hu₁_pos, hcond_of_y u₂ hu₂_pos]
    refine mul_lt_mul_of_pos_left (hphi_mono2 ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_) hκ_pos
    · linarith [hu₁.1]
    · linarith [hu₁.2]
    · linarith [hu₂.1]
    · linarith [hu₂.2]
    · linarith
  · intro u₁ hu₁ u₂ hu₂ hlt
    have hu₁_pos : 0 < u₁ := lt_of_lt_of_le hm₂_pos hu₁
    have hu₂_pos : 0 < u₂ := lt_trans hu₁_pos hlt
    rw [hcond_of_y u₁ hu₁_pos, hcond_of_y u₂ hu₂_pos]
    refine mul_lt_mul_of_pos_left (hphi_anti2 ?_ ?_ ?_) hκ_pos
    · show y₃ ≤ (50 / 41 : ℝ) * u₁; linarith [mem_Ici.mp hu₁]
    · show y₃ ≤ (50 / 41 : ℝ) * u₂; linarith [mem_Ici.mp hu₂]
    · linarith

lemma hasTwoStrictModes_of_validWitnessSignPattern {f₁ : ℝ}
    (hv : ValidWitnessSignPattern f₁) :
    HasTwoStrictModesSeparatedByStrictMin (condDensityF2GivenF1 40 50 40 41 f₁) := by
  obtain ⟨hf₁, hc1, hc2, hc3, hc4, hp1, hp2, hp3, hp4⟩ := hv
  obtain ⟨y₁, y₂, y₃, hy₁_mem, hy₂_mem, hy₃_mem, hpos1, hneg1, hpos2, hneg2⟩ :=
    three_roots_and_interval_signs_of_sign_runs hc1 hc2 hc3 hc4
      (a₁ := 16) (b₁ := 24) (a₂ := 24) (b₂ := 36) (a₃ := 36) (b₃ := 50)
      (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)
      hp1 hp2 hp2 hp3 hp3 hp4
  have hy₁_pos : 0 < y₁ := by linarith [hy₁_mem.1]
  have hy₁₂ : y₁ < y₂ := lt_trans hy₁_mem.2 hy₂_mem.1
  have hy₂₃ : y₂ < y₃ := lt_trans hy₂_mem.2 hy₃_mem.1
  obtain ⟨hmono1, hanti1, hmono2, hanti2⟩ :=
    condDensityF2GivenF1_four_intervals_of_roots hf₁ hy₁_pos hy₁₂ hy₂₃
      hpos1 hneg1 hpos2 hneg2
  exact hasTwoStrictModes_of_four_intervals
    (by positivity) (by linarith) (by linarith) hmono1 hanti1 hmono2 hanti2

/-- **Main Theorem Part 2a (Conditional Bimodality Counterexample & Open-Interval Persistence)**:
For `(n₁, n₂, ν₁, ν₂) = (40, 50, 40, 41)`, the normalized conditional density of `F₂` given
`F₁ = 100` on `(0, ∞)` has **exactly two strict local maxima (modes) separated by one strict local
minimum** (refuting the El-Bassiouny–Jones §2.6 belief that `F₂ | F₁` in Eq. (7) is always
monotone or unimodal), with the three stationary points isolated to width `1 / 1000` in
`y = 50 F₂ / 41 ∈ (19.744, 19.745), (31.395, 31.396), (39.327, 39.328)`.
Moreover, this exact two-strict-mode / one-strict-minimum structure holds on an open interval
`(100 - δ, 100 + δ)` of conditioning values `F₁` around `100`. -/
theorem condDensityF2GivenF1_bimodal_counterexample :
    HasTwoStrictModesSeparatedByStrictMin (condDensityF2GivenF1 40 50 40 41 100) ∧
    (∃ m₁ u m₂ : ℝ,
      50 * m₁ / 41 ∈ Set.Ioo (19744 / 1000 : ℝ) (19745 / 1000 : ℝ) ∧
      50 * u / 41 ∈ Set.Ioo (31395 / 1000 : ℝ) (31396 / 1000 : ℝ) ∧
      50 * m₂ / 41 ∈ Set.Ioo (39327 / 1000 : ℝ) (39328 / 1000 : ℝ) ∧
      StrictMonoOn (condDensityF2GivenF1 40 50 40 41 100) (Set.Ioc 0 m₁) ∧
      StrictAntiOn (condDensityF2GivenF1 40 50 40 41 100) (Set.Icc m₁ u) ∧
      StrictMonoOn (condDensityF2GivenF1 40 50 40 41 100) (Set.Icc u m₂) ∧
      StrictAntiOn (condDensityF2GivenF1 40 50 40 41 100) (Set.Ici m₂)) ∧
    (∃ δ > 0, ∀ f₁ ∈ Set.Ioo (100 - δ) (100 + δ),
      HasTwoStrictModesSeparatedByStrictMin (condDensityF2GivenF1 40 50 40 41 f₁)) := by
  refine ⟨hasTwoStrictModes_of_validWitnessSignPattern validWitnessSignPattern_100, ?_, ?_⟩
  · obtain ⟨hc1, hc2, hc3, hc4⟩ := qCoeffReal_100_signs
    obtain ⟨_, _, _, _, hp5, hp6, hp7, hp8, hp9, hp10⟩ := evalPoly28_100_signs
    obtain ⟨y₁, y₂, y₃, hy₁_mem, hy₂_mem, hy₃_mem, hpos1, hneg1, hpos2, hneg2⟩ :=
      three_roots_and_interval_signs_of_sign_runs hc1 hc2 hc3 hc4
        (a₁ := 19744 / 1000) (b₁ := 19745 / 1000)
        (a₂ := 31395 / 1000) (b₂ := 31396 / 1000)
        (a₃ := 39327 / 1000) (b₃ := 39328 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hp5 hp6 hp7 hp8 hp9 hp10
    have hy₁_pos : 0 < y₁ := by linarith [hy₁_mem.1]
    have hy₁₂ : y₁ < y₂ := by linarith [hy₁_mem.2, hy₂_mem.1]
    have hy₂₃ : y₂ < y₃ := by linarith [hy₂_mem.2, hy₃_mem.1]
    obtain ⟨hmono1, hanti1, hmono2, hanti2⟩ :=
      condDensityF2GivenF1_four_intervals_of_roots (by norm_num : (0 : ℝ) < 100)
        hy₁_pos hy₁₂ hy₂₃ hpos1 hneg1 hpos2 hneg2
    refine ⟨(41 / 50 : ℝ) * y₁, (41 / 50 : ℝ) * y₂, (41 / 50 : ℝ) * y₃, ?_, ?_, ?_,
      hmono1, hanti1, hmono2, hanti2⟩
    · convert hy₁_mem using 1; ring
    · convert hy₂_mem using 1; ring
    · convert hy₃_mem using 1; ring
  · obtain ⟨δ, hδ, hball⟩ := exists_open_interval_validWitnessSignPattern
    exact ⟨δ, hδ, fun f₁ hf₁ ↦ hasTwoStrictModes_of_validWitnessSignPattern (hball f₁ hf₁)⟩

/-- **Complete Main Theorem (`experiments/bivariate-f-modes/README.md`, Parts 1–3)**:
Bundles all three parts of the main classification theorem for the El-Bassiouny–Jones bivariate
`F` distribution across all `n₁, n₂, ν₁, ν₂ > 0` with `ν₁ ≤ ν₂`:
1. Joint and boundary modes & radial strict descent for `n₁, n₂ ≥ 2` (with continuous extension to
   `[0, ∞)²`), and axis divergence / unboundedness when `n₁ < 2` or `n₂ < 2`;
2. Conditional bimodality counterexample for `(n₁, n₂, ν₁, ν₂) = (40, 50, 40, 41)` given `F₁ = 100`
   and on an open interval of `F₁` around `100`, paired with opposite-direction (`F₁ | F₂ = f₂ > 0`)
   strict monotonicity (`n₁ ≤ 2`) or strict unimodality (`n₁ > 2`) for all parameters;
3. Sharp `TP₂` boundary `ν₂ - ν₁ ∈ {0} ∪ [2, ∞)` with strictly positive mixed log derivative and
   strictly positive `2 × 2` rectangle minors throughout `{0} ∪ [2, ∞)`, and negative `2 × 2`
   rectangle minors whenever `0 < ν₂ - ν₁ < 2`. -/
theorem bivariate_f_main_theorem :
    -- Part 1a: Continuous extension and unique joint/boundary mode for n₁, n₂ ≥ 2
    (∀ {n₁ n₂ ν₁ ν₂ : ℝ}, 2 ≤ n₁ → 2 ≤ n₂ → 0 < ν₁ → ν₁ ≤ ν₂ →
      (ContinuousOn (fun p : ℝ × ℝ ↦ bivariateFDensity n₁ n₂ ν₁ ν₂ p.1 p.2)
        (Set.Ici 0 ×ˢ Set.Ici 0) ∧
        closure (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) = Set.Ici 0 ×ˢ Set.Ici 0) ∧
      (∃ F₁Star F₂Star : ℝ,
        0 ≤ F₁Star ∧ 0 ≤ F₂Star ∧
        ((0 < F₁Star ∧ 0 < F₂Star) ↔ (2 < n₁ ∧ 2 < n₂)) ∧
        (∀ F₁ F₂ : ℝ, (F₁, F₂) ≠ (F₁Star, F₂Star) →
          bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂ < bivariateFDensity n₁ n₂ ν₁ ν₂ F₁Star F₂Star) ∧
        (∀ F₁ F₂ : ℝ, 0 ≤ F₁ → 0 ≤ F₂ → (F₁, F₂) ≠ (F₁Star, F₂Star) →
          StrictAntiOn (fun t : ℝ ↦
            bivariateFDensity n₁ n₂ ν₁ ν₂
              ((1 - t) * F₁Star + t * F₁) ((1 - t) * F₂Star + t * F₂))
            (Set.Icc 0 1)) ∧
        (n₁ = 2 ∧ 2 < n₂ → F₁Star = 0 ∧ F₂Star = ν₂ * (n₂ - 2) / (n₂ * (ν₂ + 4))))) ∧
    -- Part 1b: Axis divergence and absence of finite-valued maximizer when n₁ < 2 or n₂ < 2
    (∀ {n₁ n₂ ν₁ ν₂ : ℝ}, 0 < n₁ → 0 < n₂ → 0 < ν₁ → ν₁ ≤ ν₂ →
      (n₁ < 2 → ∀ F₂ > 0,
        Tendsto (fun F₁ ↦ bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂) (𝓝[>] 0) atTop) ∧
      (n₂ < 2 → ∀ F₁ > 0,
        Tendsto (fun F₂ ↦ bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂) (𝓝[>] 0) atTop) ∧
      (n₁ < 2 ∨ n₂ < 2 →
        (∀ B : ℝ, ∃ F₁ > 0, ∃ F₂ > 0, B < bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂) ∧
        ¬ ∃ p : ℝ × ℝ, ∀ F₁ > 0, ∀ F₂ > 0,
            bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂ ≤ bivariateFDensity n₁ n₂ ν₁ ν₂ p.1 p.2)) ∧
    -- Part 2a: Conditional bimodality counterexample for F₂ | F₁ = 100 and open neighborhood
    (HasTwoStrictModesSeparatedByStrictMin (condDensityF2GivenF1 40 50 40 41 100) ∧
      (∃ δ > 0, ∀ f₁ ∈ Set.Ioo (100 - δ) (100 + δ),
        HasTwoStrictModesSeparatedByStrictMin (condDensityF2GivenF1 40 50 40 41 f₁))) ∧
    -- Part 2b: Opposite-direction conditional density classification (F₁ | F₂ = f₂ > 0)
    (∀ {n₁ n₂ ν₁ ν₂ f₂ : ℝ}, 0 < n₁ → 0 < n₂ → 0 < ν₁ → ν₁ ≤ ν₂ → 0 < f₂ →
      (n₁ ≤ 2 → StrictAntiOn (condDensityF1GivenF2 n₁ n₂ ν₁ ν₂ f₂) (Set.Ioi 0)) ∧
      (2 < n₁ → ∃ f₁Star : ℝ, 0 < f₁Star ∧
        StrictMonoOn (condDensityF1GivenF2 n₁ n₂ ν₁ ν₂ f₂) (Set.Ioc 0 f₁Star) ∧
        StrictAntiOn (condDensityF1GivenF2 n₁ n₂ ν₁ ν₂ f₂) (Set.Ici f₁Star) ∧
        ∀ f₁ ∈ Set.Ioi (0 : ℝ), f₁ ≠ f₁Star →
          condDensityF1GivenF2 n₁ n₂ ν₁ ν₂ f₂ f₁ <
            condDensityF1GivenF2 n₁ n₂ ν₁ ν₂ f₂ f₁Star)) ∧
    -- Part 3: Sharp TP₂ boundary ν₂ - ν₁ ∈ {0} ∪ [2, ∞)
    (∀ {n₁ n₂ ν₁ ν₂ : ℝ}, 0 < n₁ → 0 < n₂ → 0 < ν₁ → ν₁ ≤ ν₂ →
      (IsTP2OnOpenQuadrant (bivariateFDensity n₁ n₂ ν₁ ν₂) ↔
        (ν₂ - ν₁ = 0 ∨ 2 ≤ ν₂ - ν₁)) ∧
      ((ν₂ - ν₁ = 0 ∨ 2 ≤ ν₂ - ν₁) →
        (∀ F₁ > 0, ∀ F₂ > 0,
          0 < deriv (fun u₁ ↦ deriv (fun u₂ ↦ Real.log (bivariateFDensity n₁ n₂ ν₁ ν₂ u₁ u₂)) F₂) F₁) ∧
        (∀ ⦃F₁ F₁' F₂ F₂' : ℝ⦄, 0 < F₁ → F₁ < F₁' → 0 < F₂ → F₂ < F₂' →
          0 < bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂ * bivariateFDensity n₁ n₂ ν₁ ν₂ F₁' F₂' -
            bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂' * bivariateFDensity n₁ n₂ ν₁ ν₂ F₁' F₂)) ∧
      (0 < ν₂ - ν₁ ∧ ν₂ - ν₁ < 2 →
        ∃ F₁ F₁' F₂ F₂' : ℝ, 0 < F₁ ∧ F₁ < F₁' ∧ 0 < F₂ ∧ F₂ < F₂' ∧
          bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂ * bivariateFDensity n₁ n₂ ν₁ ν₂ F₁' F₂' -
            bivariateFDensity n₁ n₂ ν₁ ν₂ F₁ F₂' * bivariateFDensity n₁ n₂ ν₁ ν₂ F₁' F₂ < 0)) :=
  ⟨fun hn₁ hn₂ hν₁ hν₂ ↦
    ⟨continuousOn_bivariateFDensity_closedQuadrant hn₁ hn₂ hν₁ hν₂,
      bivariate_f_joint_and_boundary_modes hn₁ hn₂ hν₁ hν₂⟩,
   fun hn₁ hn₂ hν₁ hν₂ ↦ bivariate_f_axis_divergence hn₁ hn₂ hν₁ hν₂,
   ⟨condDensityF2GivenF1_bimodal_counterexample.1,
    condDensityF2GivenF1_bimodal_counterexample.2.2⟩,
   fun hn₁ hn₂ hν₁ hν₂ hf₂ ↦ condDensityF1GivenF2_classification hn₁ hn₂ hν₁ hν₂ hf₂,
   fun hn₁ hn₂ hν₁ hν₂ ↦ bivariate_f_tp2_sharp_boundary hn₁ hn₂ hν₁ hν₂⟩

end TruthMines.BivariateFModes
