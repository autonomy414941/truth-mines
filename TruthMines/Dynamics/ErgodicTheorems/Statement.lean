/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Maximal, Pointwise, and $L^1$ Mean Ergodic Theorems

Specification module for measure-preserving and ergodic transformations on measure spaces,
building directly on Mathlib's `MeasurePreserving`, `Ergodic`, `birkhoffSum`, `birkhoffAverage`,
`MeasurableSpace.invariants`, `Integrable`, and `condExp` APIs:

1. Nonnegative maximal partial Birkhoff sums (`nonnegMaxBirkhoffSum`), algebraic/measure-preserving
   average laws, and strict `T`-invariance of conditional expectations and extended-real
   `limsup`/`liminf` of Birkhoff averages (`Claim.maximal_partial_sum_algebraic_laws`, `Claim.measure_preserving_average_and_invariants_laws`).
2. Finite-horizon sandwich maximal ergodic inequality (`Claim.maximal_ergodic_finite_sandwich`),
   finite- and infinite-horizon strict and non-strict maximal ergodic inequalities
   (`Claim.maximal_ergodic`), and almost-invariant set restrictions with upper/lower Birkhoff-average
   threshold inequalities (`Claim.maximal_ergodic_invariant_thresholds`).
3. Pointwise almost-everywhere ergodic convergence to the conditional expectation onto
   `MeasurableSpace.invariants T` (`Claim.pointwise_ergodic_condExp`) and $L^1$ mean ergodic
   convergence in Bochner-integral and `eLpNorm` forms (`Claim.mean_ergodic_L1_condExp`).
4. Ergodic constant-limit and probability-space specializations
   (`Claim.ergodic_space_average_convergence`) and measurable-set orbit visit-frequency laws
   (`Claim.ergodic_visit_frequency`).
-/

set_option autoImplicit false

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TruthMines.Dynamics.ErgodicTheorems

/-- Nonnegative maximal partial Birkhoff sum `max_{0 ≤ k ≤ n} birkhoffSum T f k x`. -/
def nonnegMaxBirkhoffSum.{u} {α : Type u} (T : α → α) (f : α → ℝ) : ℕ → α → ℝ
  | 0, _ => 0
  | n + 1, x => max (nonnegMaxBirkhoffSum T f n x) (birkhoffSum T f (n + 1) x)

/-- Pointwise algebraic and shift-invariance laws for `birkhoffSum`, `birkhoffAverage`,
`nonnegMaxBirkhoffSum`, and extended-real `limsup`/`liminf` (Garsia 1965; Walters 1982, §1.6). -/
def Claim.maximal_partial_sum_algebraic_laws.{u} : Prop :=
  (∀ {α : Type u} (T : α → α) (f : α → ℝ) (a : ℝ) (n : ℕ) (x : α),
    birkhoffSum T (fun y => f y - a) n x = birkhoffSum T f n x - (n : ℝ) * a) ∧
  (∀ {α : Type u} {T : α → α} {f : α → ℝ} {a : ℝ} {n : ℕ},
    1 ≤ n → ∀ x : α,
      (0 < birkhoffSum T (fun y => f y - a) n x ↔ a < birkhoffAverage ℝ T f n x) ∧
      (0 ≤ birkhoffSum T (fun y => f y - a) n x ↔ a ≤ birkhoffAverage ℝ T f n x)) ∧
  (∀ {α : Type u} (T : α → α) (f : α → ℝ) (n : ℕ) (x : α),
    nonnegMaxBirkhoffSum T f 0 x = 0 ∧
    nonnegMaxBirkhoffSum T f (n + 1) x =
      max (nonnegMaxBirkhoffSum T f n x) (birkhoffSum T f (n + 1) x) ∧
    0 ≤ nonnegMaxBirkhoffSum T f n x ∧
    (∀ {k : ℕ}, k ≤ n → birkhoffSum T f k x ≤ nonnegMaxBirkhoffSum T f n x) ∧
    (∀ c : ℝ, nonnegMaxBirkhoffSum T f n x ≤ c ↔ ∀ k ≤ n, birkhoffSum T f k x ≤ c) ∧
    ((∃ k ∈ Finset.Icc 1 n, 0 ≤ birkhoffSum T f k x) →
      nonnegMaxBirkhoffSum T f n x ≤ f x + nonnegMaxBirkhoffSum T f n (T x)) ∧
    ((∀ k ∈ Finset.Icc 1 n, birkhoffSum T f k x ≤ 0) →
      nonnegMaxBirkhoffSum T f n x = 0)) ∧
  (∀ {α : Type u} (T : α → α) (f : α → ℝ) (x : α),
    limsup (fun n => ((birkhoffAverage ℝ T f n (T x) : ℝ) : EReal)) atTop =
      limsup (fun n => ((birkhoffAverage ℝ T f n x : ℝ) : EReal)) atTop ∧
    liminf (fun n => ((birkhoffAverage ℝ T f n (T x) : ℝ) : EReal)) atTop =
      liminf (fun n => ((birkhoffAverage ℝ T f n x : ℝ) : EReal)) atTop)

/-- Measure-preserving composition, almost-invariant restriction, integrability, $L^1$ norm
contractivity, and `MeasurableSpace.invariants` conditional-expectation invariance laws
(Walters 1982, §1.6 and Theorem 1.14). -/
def Claim.measure_preserving_average_and_invariants_laws.{u} : Prop :=
  (∀ {α : Type u} [MeasurableSpace α] {μ : Measure α} {T : α → α},
    MeasurePreserving T μ μ →
    (∀ {f : α → ℝ}, AEStronglyMeasurable f μ → ∫ x, f (T x) ∂μ = ∫ x, f x ∂μ) ∧
    (∀ {A : Set α}, NullMeasurableSet A μ → (T ⁻¹' A =ᵐ[μ] A) →
      MeasurePreserving T (μ.restrict A) (μ.restrict A)) ∧
    (∀ {f g : α → ℝ}, (f =ᵐ[μ] g) →
      ∀ᵐ x ∂μ, ∀ n, birkhoffAverage ℝ T f n x = birkhoffAverage ℝ T g n x) ∧
    (∀ {f : α → ℝ}, Integrable f μ → ∀ n : ℕ,
      Integrable (birkhoffSum T f n) μ ∧
      Integrable (birkhoffAverage ℝ T f n) μ ∧
      Integrable (nonnegMaxBirkhoffSum T f n) μ ∧
      ∫ x, birkhoffSum T f n x ∂μ = (n : ℝ) * ∫ x, f x ∂μ ∧
      (n ≠ 0 → ∫ x, birkhoffAverage ℝ T f n x ∂μ = ∫ x, f x ∂μ) ∧
      ∫ x, |birkhoffAverage ℝ T f n x| ∂μ ≤ ∫ x, |f x| ∂μ)) ∧
  (∀ {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (T : α → α),
    IsFiniteMeasure (μ.trim (MeasurableSpace.invariants_le T)) ∧
    SigmaFinite (μ.trim (MeasurableSpace.invariants_le T))) ∧
  (∀ {α : Type u} [MeasurableSpace α] (μ : Measure α) (T : α → α) (f : α → ℝ),
    μ[f | MeasurableSpace.invariants T] ∘ T = μ[f | MeasurableSpace.invariants T])

/-- Finite-horizon maximal ergodic sandwich inequality: for any measure-preserving map `T`,
integrable `f : α → ℝ`, horizon `n : ℕ`, and null-measurable set `A` sandwiched between the strict
(`> 0`) and non-strict (`≥ 0`) positivity sets of `birkhoffSum T f k` (`1 ≤ k ≤ n`),
`0 ≤ ∫ x in A, f x ∂μ` (Hopf 1954; Garsia 1965). -/
def Claim.maximal_ergodic_finite_sandwich.{u} : Prop :=
  ∀ {α : Type u} [MeasurableSpace α] {μ : Measure α} {T : α → α},
    MeasurePreserving T μ μ →
    ∀ {f : α → ℝ}, Integrable f μ →
    ∀ (n : ℕ) {A : Set α}, NullMeasurableSet A μ →
      ({x | ∃ k ∈ Finset.Icc 1 n, 0 < birkhoffSum T f k x} ⊆ A) →
      (A ⊆ {x | ∃ k ∈ Finset.Icc 1 n, 0 ≤ birkhoffSum T f k x}) →
      0 ≤ ∫ x in A, f x ∂μ

/-- Finite- and infinite-horizon maximal ergodic inequalities on both strict (`> 0`) and
non-strict (`≥ 0`) partial-sum positivity sets (Hopf 1954; Garsia 1965). -/
def Claim.maximal_ergodic.{u} : Prop :=
  ∀ {α : Type u} [MeasurableSpace α] {μ : Measure α} {T : α → α},
    MeasurePreserving T μ μ →
    ∀ {f : α → ℝ}, Integrable f μ →
      (∀ n : ℕ, 0 ≤ ∫ x in {x | ∃ k ∈ Finset.Icc 1 n, 0 < birkhoffSum T f k x}, f x ∂μ) ∧
      (∀ n : ℕ, 0 ≤ ∫ x in {x | ∃ k ∈ Finset.Icc 1 n, 0 ≤ birkhoffSum T f k x}, f x ∂μ) ∧
      (0 ≤ ∫ x in {x | ∃ n ≥ 1, 0 < birkhoffSum T f n x}, f x ∂μ) ∧
      (0 ≤ ∫ x in {x | ∃ n ≥ 1, 0 ≤ birkhoffSum T f n x}, f x ∂μ)

/-- Almost-invariant set restriction of the maximal ergodic theorem together with upper and lower
Birkhoff-average threshold inequalities on finite-measure almost-invariant sets
(Hopf 1954; Walters 1982, §1.6; Einsiedler & Ward 2011, Proposition 2.26). -/
def Claim.maximal_ergodic_invariant_thresholds.{u} : Prop :=
  (∀ {α : Type u} [MeasurableSpace α] {μ : Measure α} {T : α → α},
    MeasurePreserving T μ μ →
    ∀ {f : α → ℝ} {A : Set α}, NullMeasurableSet A μ → (T ⁻¹' A =ᵐ[μ] A) →
      IntegrableOn f A μ →
      0 ≤ ∫ x in A ∩ {x | ∃ n ≥ 1, 0 < birkhoffSum T f n x}, f x ∂μ) ∧
  (∀ {α : Type u} [MeasurableSpace α] {μ : Measure α} {T : α → α},
    MeasurePreserving T μ μ →
    ∀ {f : α → ℝ} {A : Set α}, NullMeasurableSet A μ → (T ⁻¹' A =ᵐ[μ] A) →
      μ A ≠ ∞ → IntegrableOn f A μ →
      (∀ a : ℝ,
        0 ≤ ∫ x in A ∩ {x | ∃ n ≥ 1, a < birkhoffAverage ℝ T f n x}, (f x - a) ∂μ ∧
        a * μ.real (A ∩ {x | ∃ n ≥ 1, a < birkhoffAverage ℝ T f n x}) ≤
          ∫ x in A ∩ {x | ∃ n ≥ 1, a < birkhoffAverage ℝ T f n x}, f x ∂μ) ∧
      (∀ b : ℝ,
        ∫ x in A ∩ {x | ∃ n ≥ 1, birkhoffAverage ℝ T f n x < b}, (f x - b) ∂μ ≤ 0 ∧
        ∫ x in A ∩ {x | ∃ n ≥ 1, birkhoffAverage ℝ T f n x < b}, f x ∂μ ≤
          b * μ.real (A ∩ {x | ∃ n ≥ 1, birkhoffAverage ℝ T f n x < b})))

/-- Pointwise ergodic theorem (conditional-expectation form): for any measure-preserving map `T`
on a finite measure space `(α, μ)` and `f ∈ L¹(μ)`, `birkhoffAverage ℝ T f n x` converges
`μ`-almost everywhere to `μ[f | MeasurableSpace.invariants T] x` (Birkhoff 1931; Walters 1982,
Theorem 1.14). -/
def Claim.pointwise_ergodic_condExp.{u} : Prop :=
  ∀ {α : Type u} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {T : α → α},
    MeasurePreserving T μ μ →
    ∀ {f : α → ℝ}, Integrable f μ →
      ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop
        (𝓝 (μ[f | MeasurableSpace.invariants T] x))

/-- $L^1$ mean ergodic convergence to `μ[f | MeasurableSpace.invariants T]` on a finite measure
space, in both Bochner-integral and `eLpNorm` forms (Einsiedler & Ward 2011, Theorem 2.30). -/
def Claim.mean_ergodic_L1_condExp.{u} : Prop :=
  ∀ {α : Type u} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {T : α → α},
    MeasurePreserving T μ μ →
    ∀ {f : α → ℝ}, Integrable f μ →
      Tendsto (fun n => ∫ x, |birkhoffAverage ℝ T f n x -
          μ[f | MeasurableSpace.invariants T] x| ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (birkhoffAverage ℝ T f n -
          μ[f | MeasurableSpace.invariants T]) 1 μ) atTop (𝓝 0)

/-- Ergodic constant-limit and probability-space specializations: when `T` is ergodic on a finite
measure space, `μ[f | MeasurableSpace.invariants T]` equals `(μ Set.univ).toReal⁻¹ * ∫ x, f x ∂μ`
almost everywhere, and Birkhoff averages converge to that space average both almost everywhere and
in $L^1$ (simplifying to `∫ x, f x ∂μ` on a probability space) (Birkhoff 1931). -/
def Claim.ergodic_space_average_convergence.{u} : Prop :=
  (∀ {α : Type u} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {T : α → α},
    Ergodic T μ →
    ∀ {f : α → ℝ}, Integrable f μ →
      (μ[f | MeasurableSpace.invariants T] =ᵐ[μ]
        fun _ => (μ Set.univ).toReal⁻¹ * ∫ x, f x ∂μ) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop
        (𝓝 ((μ Set.univ).toReal⁻¹ * ∫ y, f y ∂μ))) ∧
      Tendsto (fun n => ∫ x, |birkhoffAverage ℝ T f n x -
        (μ Set.univ).toReal⁻¹ * ∫ y, f y ∂μ| ∂μ) atTop (𝓝 0)) ∧
  (∀ {α : Type u} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {T : α → α},
    Ergodic T μ →
    ∀ {f : α → ℝ}, Integrable f μ →
      ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T f n x) atTop (𝓝 (∫ y, f y ∂μ)))

/-- Asymptotic orbit visit frequencies for measurable sets under an ergodic transformation on
finite and probability measure spaces (Birkhoff 1931; Walters 1982, Theorem 1.14). -/
def Claim.ergodic_visit_frequency.{u} : Prop :=
  (∀ {α : Type u} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {T : α → α},
    Ergodic T μ →
    ∀ {s : Set α}, MeasurableSet s →
      (∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ T (s.indicator (fun _ => (1 : ℝ))) n x)
        atTop (𝓝 (μ.real s / μ.real Set.univ))) ∧
      (∀ [DecidablePred (· ∈ s)],
        ∀ᵐ x ∂μ, Tendsto
          (fun n => (((Finset.range n).filter (fun k => T^[k] x ∈ s)).card : ℝ) / (n : ℝ))
          atTop (𝓝 (μ.real s / μ.real Set.univ)))) ∧
  (∀ {α : Type u} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {T : α → α},
    Ergodic T μ →
    ∀ {s : Set α}, MeasurableSet s → [DecidablePred (· ∈ s)] →
      ∀ᵐ x ∂μ, Tendsto
        (fun n => (((Finset.range n).filter (fun k => T^[k] x ∈ s)).card : ℝ) / (n : ℝ))
        atTop (𝓝 (μ.real s)))

end TruthMines.Dynamics.ErgodicTheorems
