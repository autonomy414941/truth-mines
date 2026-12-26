module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Basic
public import TruthMines.Core.NumberTheory.Transcendence.Basic
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Spec

/-!
# Statement: Algebraic independence, relation ideals, realization, and resonance for Hadamard gap series

Specification for algebraic independence of derivatives and moments at separate algebraic
points, full polynomial relation ideals for finite-alphabet Hadamard gap series, prescribed
multiaffine derivative-relation realization, and resonance/derivative relation criteria.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory
open Arith Transcendence Transcendence.CurvePeriods
open Filter Real Polynomial MvPolynomial
open scoped Classical Topology

/-- Positive exponents with Hadamard gaps. -/
structure Hadamard (u : ℕ → ℕ) (ρ : ℝ) : Prop where
  gt : 1 < ρ
  pos : ∀ k, 0 < u k
  step : ∀ k, ρ * u k ≤ (u (k + 1) : ℝ)

/-- Logarithmic Weil heights of the nonzero terms' coefficients are
little-oh of their exponents. -/
def Small {K : Type} [Field K] [NumberField K] (u : ℕ → ℕ) (c : ℕ → K) : Prop :=
  Tendsto (fun n => height (c n) / (u n : ℝ)) atTop (𝓝 0)

/-- Coefficients of an Euler derivative, with the exponent kept separate. -/
def weight {K : Type} [Field K] (u : ℕ → ℕ) (c : ℕ → K) (l k : ℕ) : K :=
  (u k : K) ^ l * c k

/-- Value of the `l`-th Euler derivative at the specified embedding. -/
def moment {K : Type} [Field K]
    (σ : K →+* ℂ) (α : K) (u : ℕ → ℕ) (c : ℕ → K) (l : ℕ) : ℂ :=
  ∑' k, σ (weight u c l k * α ^ u k)

/-- Lacunary power series at a complex argument in the chosen embedding. -/
def series {K : Type} [Field K]
    (σ : K →+* ℂ) (u : ℕ → ℕ) (c : ℕ → K) (z : ℂ) : ℂ :=
  ∑' n, σ (c n) * z ^ u n

/-- Only independence in pairs is needed. -/
def Separate {K : Type} [Field K] [NumberField K] {ι : Type*} (u : ι → K) : Prop :=
  ∀ i j, i ≠ j → ∀ a b : ℕ, 0 < a → 0 < b → u i ^ a ≠ u j ^ b

def SameRay (x y : ℂ) : Prop := ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x ^ a = y ^ b

def points : Set ℂ := {z | IsAlgebraic ℚ z ∧ z ≠ 0 ∧ ‖z‖ < 1}

theorem algebraic_period {z : ℂ} (ha : IsAlgebraic ℚ z) : z ∈ PeriodComplex :=
  Transcendence.Curves.periodField.algebraMap_mem ⟨_, mem_algebraicClosure_iff.mpr ha⟩

def logRate (z : ℂ) : ℝ := -Real.log ‖z‖

def alphabetValue (z : ℂ) (v : ℕ → ℕ) (d : ℕ → PeriodComplex) : ℂ :=
  ∑' k, (d k : ℂ) * z ^ v k

def alphabetPrefix (z : ℂ) (v : ℕ → ℕ) (d : ℕ → PeriodComplex) (t : ℝ) : ℂ :=
  ∑' k, if (v k : ℝ) ≤ t / logRate z then (d k : ℂ) * z ^ v k else 0

/-- For sufficiently large fixed clearance, every sufficiently late
cut away from all the given supports gives the specified sum. -/
def prefixCondition {ι : Type} (z : ι → ℂ) (u : ι → ℕ → ℕ) (b : ι → ℕ → PeriodComplex)
    (I : Finset ι) (c : ι → PeriodComplex) (a : PeriodComplex) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ t in (atTop : Filter ℝ),
    (∀ i ∈ I, ∀ k, D ≤ |(u i k : ℝ) - t / logRate (z i)|) →
    ∑ i ∈ I, (c i : ℂ) * alphabetPrefix (z i) (u i) (b i) t = (a : ℂ)

namespace Realization

/-- Every variable occurs in a monomial of positive weight. -/
def Essential {ι : Type} [Fintype ι] [DecidableEq ι] (c : Finset ι → ℕ) : Prop :=
  ∀ i, ∃ s, i ∈ s ∧ 0 < c s

def form {ι : Type} [Fintype ι] {R : Type} [CommSemiring R]
    (c : Finset ι → ℕ) (x : ι → R) : R :=
  ∑ s, c s * ∏ j ∈ s, x j

/-- Each input is selected arbitrarily late. -/
def Fair {ι : Type} (ν : ℕ → ι) : Prop := ∀ i, ∃ᶠ n in atTop, ν n = i

def digit {ι : Type} [DecidableEq ι] (ν : ℕ → ι) : Option ι → ℕ → ℚ
  | none => fun _ => 1
  | some i => fun n => if ν n = i then 1 else 0

def point (b : ℕ) : ℚ := (b : ℚ)⁻¹

abbrev rat : ℚ →+* ℂ := algebraMap ℚ ℂ

abbrev Free (ι : Type) := {j : Option ι × ℕ // j ≠ (none, 1)}

/-- The prescribed ordinary derivative as a polynomial in the free coordinates. -/
def rhs {ι : Type} [Fintype ι] [DecidableEq ι] (b : ℕ) (c : Finset ι → ℕ) :
    MvPolynomial (Free ι) PeriodComplex :=
  (b : MvPolynomial (Free ι) PeriodComplex) *
    (form c (fun i => 1 + X (⟨(some i, 0), by simp⟩ : Free ι)) -
      form c (fun _ => (1 : MvPolynomial (Free ι) PeriodComplex)))

/-- The single graph equation in all the derivative variables. -/
def equation {ι : Type} [Fintype ι] [DecidableEq ι] (b : ℕ) (c : Finset ι → ℕ) :
    MvPolynomial (Option ι × ℕ) PeriodComplex :=
  X (none, 1) - rename Subtype.val (rhs b c)

/-- Two superlacunary streams with logarithmic separation within each pair. -/
structure Paired (b : ℕ) (N M : ℕ → ℕ) : Prop where
  positive : ∀ n, 0 < N n
  apart : ∀ n, n < M n - N n
  comparable : ∀ n, M n ≤ 2 * N n
  gap : ∀ n, (n + 2) * M n ≤ N (n + 1)
  below : ∀ n, b ^ (M n - N n) ≤ M n
  above : ∃ D : ℝ, ∀ n, (M n : ℝ) ≤ D * (b : ℝ) ^ (M n - N n)

/-- The input series are disjoint subseries on `N` indexed by the
schedule. The output series uses every exponent of `M`. -/
def family {ι : Type} [DecidableEq ι] (ν : ℕ → ι) (N M : ℕ → ℕ) : Option ι → ℂ → ℂ
  | none => series rat M (digit ν none)
  | some i => series rat N (digit ν (some i))

/-- All ordinary derivatives at the common argument, starting at order zero. -/
def derivatives {ι : Type} [DecidableEq ι]
    (b : ℕ) (ν : ℕ → ι) (N M : ℕ → ℕ) (j : Option ι × ℕ) : ℂ :=
  iteratedDeriv j.2 (family ν N M j.1) (rat (point b))

end Realization

namespace Resonance

abbrev Weight := Polynomial PeriodComplex

/-- The log size of a power, measured positively in the open unit disk. -/
def sizeAt (z : ℂ) (u : ℕ → ℕ) (k : ℕ) : ℝ := logRate z * u k

/-- Within each class of points with a common power, avoid bounded
neighbourhoods of integral logarithmic shifts of orders up to `D i`.
The requirement for `D i = 0` is empty. -/
def Spacing {ι : Type} (z : ι → ℂ) (u : ι → ℕ → ℕ) (D : ι → ℕ) : Prop :=
  ∀ i j, SameRay (z i) (z j) → ∀ d : ℕ, 0 < d → d ≤ D i →
    ∀ C : ℝ, ∀ᶠ k in atTop, ∀ l,
      C ≤ |sizeAt (z i) (u i) k - sizeAt (z j) (u j) l - d * log (sizeAt (z i) (u i) k)|

def digits (u : ℕ → ℕ) (q : ℕ → Weight) (k : ℕ) : PeriodComplex :=
  (q k).eval (u k : PeriodComplex)

def weightedValue (z : ℂ) (v : ℕ → ℕ) (Q : ℕ → Weight) :=
  alphabetValue z v (digits v Q)

/-- The coefficient of `z ^ u k` in the derivative of order `l` at `z`. -/
def derivativeDigit (z : ℂ) (hz : z ∈ points) (u : ℕ → ℕ) (b : ℕ → PeriodComplex)
    (l k : ℕ) : PeriodComplex :=
  (⟨z, algebraic_period hz.1⟩ : PeriodComplex)⁻¹ ^ l * b k * (u k).descFactorial l

end Resonance

end TruthMines.LacunarySeries

namespace TruthMines.Results.LacunarySeries

open Filter MvPolynomial
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open TruthMines.LacunarySeries

def Claim.algebraicIndependent_derivatives : Prop :=
  ∀ {K ι : Type} [Field K] [NumberField K]
    {α : ι → K} {u : ι → ℕ → ℕ} {c : ι → ℕ → K} {ρ : ι → ℝ}
    (σ : K →+* ℂ), (∀ i, α i ≠ 0) → (∀ i, ‖σ (α i)‖ < 1) → Separate α →
    (∀ i, Hadamard (u i) (ρ i)) → (∀ i n, c i n ≠ 0) → (∀ i, Small (u i) (c i)) →
    AlgebraicIndependent PeriodComplex
      (fun p : ι × ℕ => iteratedDeriv p.2 (series σ (u p.1) (c p.1)) (σ (α p.1)))

def Claim.algebraicIndependent_moments : Prop :=
  ∀ {K ι : Type} [Field K] [NumberField K]
    {α : ι → K} {u : ι → ℕ → ℕ} {c : ι → ℕ → K} {ρ : ι → ℝ}
    (σ : K →+* ℂ), (∀ i, α i ≠ 0) → (∀ i, ‖σ (α i)‖ < 1) → Separate α →
    (∀ i, Hadamard (u i) (ρ i)) → (∀ i n, c i n ≠ 0) → (∀ i, Small (u i) (c i)) →
    AlgebraicIndependent PeriodComplex
      (fun p : ι × ℕ => moment σ (α p.1) (u p.1) (c p.1) p.2)

def Claim.affine_iff : Prop :=
  ∀ {ι : Type} {z : ι → ℂ} {u : ι → ℕ → ℕ} {ρ : ι → ℝ} {b : ι → ℕ → PeriodComplex},
    (∀ i, z i ∈ points) → (∀ i, Hadamard (u i) (ρ i)) →
    (∀ i, (Set.range (b i)).Finite) →
    ∀ (I : Finset ι) (c : ι → PeriodComplex) (a : PeriodComplex),
    (∑ i ∈ I, c i • alphabetValue (z i) (u i) (b i) = algebraMap PeriodComplex ℂ a ↔
      prefixCondition z u b I c a)

def Claim.alphabet_relation_ideal : Prop :=
  ∀ {ι : Type} {z : ι → ℂ} {u : ι → ℕ → ℕ} {ρ : ι → ℝ} {b : ι → ℕ → PeriodComplex},
    (∀ i, z i ∈ points) → (∀ i, Hadamard (u i) (ρ i)) →
    (∀ i, (Set.range (b i)).Finite) →
    RingHom.ker (aeval (R := PeriodComplex) (fun i => alphabetValue (z i) (u i) (b i))) =
      Ideal.span {p : MvPolynomial ι PeriodComplex |
        ∃ (I : Finset ι) (c : ι → PeriodComplex) (a : PeriodComplex),
          p = (∑ i ∈ I, c i • X i) - C a ∧ prefixCondition z u b I c a}

def Claim.realize : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {b : ℕ} {c : Finset ι → ℕ} [Nonempty ι],
    1 < b → Realization.Essential c →
    ∃ (ν : ℕ → ι) (N M : ℕ → ℕ), Realization.Fair ν ∧ Realization.Paired b N M ∧
      AlgebraicIndependent PeriodComplex
        (fun j : Realization.Free ι => Realization.derivatives b ν N M j.val) ∧
      RingHom.ker (aeval (Realization.derivatives b ν N M) :
        MvPolynomial (Option ι × ℕ) PeriodComplex →ₐ[PeriodComplex] ℂ) =
        Ideal.span {Realization.equation b c}

def Claim.weighted_relation_ideal : Prop :=
  ∀ {ι : Type} {z : ι → ℂ} {u : ι → ℕ → ℕ} {ρ : ι → ℝ}
    {q : ι → ℕ → Resonance.Weight} {D : ι → ℕ},
    (∀ i, z i ∈ points) → (∀ i, Hadamard (u i) (ρ i)) →
    (∀ i, (Set.range (q i)).Finite) → (∀ i k, (q i k).natDegree ≤ D i) →
    Resonance.Spacing z u D →
    RingHom.ker (aeval (R := PeriodComplex) (fun i => Resonance.weightedValue (z i) (u i) (q i))) =
      Ideal.span {p : MvPolynomial ι PeriodComplex |
        ∃ (I : Finset ι) (c : ι → PeriodComplex) (a : PeriodComplex),
          p = (∑ i ∈ I, c i • X i) - C a ∧
            prefixCondition z u (fun i => Resonance.digits (u i) (q i)) I c a}

def Claim.derivative_relation_ideal : Prop :=
  ∀ {ι : Type} {z : ι → ℂ} {u : ι → ℕ → ℕ} {ρ : ι → ℝ}
    {b : ι → ℕ → PeriodComplex} {D : ι → ℕ},
    ∀ (hz : ∀ i, z i ∈ points), (∀ i, Hadamard (u i) (ρ i)) →
    (∀ i, (Set.range (b i)).Finite) → Resonance.Spacing z u D →
    RingHom.ker (aeval (R := PeriodComplex)
      (fun i => iteratedDeriv (D i) (fun x => alphabetValue x (u i) (b i)) (z i))) =
      Ideal.span {p : MvPolynomial ι PeriodComplex |
        ∃ (I : Finset ι) (c : ι → PeriodComplex) (a : PeriodComplex),
          p = (∑ i ∈ I, c i • X i) - C a ∧
            prefixCondition z u (fun i => Resonance.derivativeDigit (z i) (hz i) (u i) (b i) (D i)) I c a}

def Claim.derivatives_iff : Prop :=
  ∀ {ι : Type} {z : ι → ℂ} {u : ι → ℕ → ℕ} {ρ : ι → ℝ} {b : ι → ℕ → PeriodComplex},
    (∀ i, z i ∈ points) → (∀ i, Hadamard (u i) (ρ i)) →
    (∀ i, (Set.range (b i)).Finite) → (∀ d : ℕ, Resonance.Spacing z u (fun _ => d)) →
    (AlgebraicIndependent PeriodComplex (fun p : ι × ℕ =>
      iteratedDeriv p.2 (fun x => alphabetValue x (u p.1) (b p.1)) (z p.1)) ↔
      LinearIndependent PeriodComplex
        (fun i : Option ι => i.elim 1 (fun j => alphabetValue (z j) (u j) (b j))))

def Claim.common_affine : Prop :=
  ∀ {ι : Type} {z : ℂ} {u : ℕ → ℕ} {ρ : ℝ} {b : ι → ℕ → PeriodComplex},
    z ∈ points → Hadamard u ρ → (∀ i, (Set.range (b i)).Finite) →
    ∀ (I : Finset ι) (c : ι → PeriodComplex),
    (∑ i ∈ I, c i • alphabetValue z u (b i) ∈ PeriodComplex ↔
      ∀ᶠ n in atTop, ∑ i ∈ I, c i * b i n = 0)

def Claim.common_derivatives_iff : Prop :=
  ∀ {ι : Type} {z : ℂ} {u : ℕ → ℕ} {ρ : ℝ} {b : ι → ℕ → PeriodComplex},
    z ∈ points → Hadamard u ρ → (∀ i, (Set.range (b i)).Finite) →
    (AlgebraicIndependent PeriodComplex
      (fun p : ι × ℕ => iteratedDeriv p.2 (fun x => alphabetValue x u (b p.1)) z) ↔
    ∀ (I : Finset ι) (c : ι → PeriodComplex),
      (∀ᶠ n in atTop, ∑ i ∈ I, c i * b i n = 0) → ∀ i ∈ I, c i = 0)

end TruthMines.Results.LacunarySeries
