module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Real

/-!
# Definitions and Claims for Universality Criteria of Monomial Square Forms

Defines monomial square forms, integer representation, universality, universality criterion sets,
the prefix-product counterexample family `prefixSquareForm`, and all twelve headline claims
resolving Stefan Maubach's Open Problem 9 (`arXiv:2611.03057v1`).
-/

open scoped BigOperators Classical
open Finset Filter Topology

@[expose] public section

namespace TruthMines.Results.MonomialSquareForms

/-- The squared squarefree monomial `(∏_{j ∈ s} X_j)^2 ∈ MvPolynomial (Fin n) ℤ`. -/
noncomputable def monomialSq {n : ℕ} (s : Finset (Fin n)) : MvPolynomial (Fin n) ℤ :=
  (∏ j ∈ s, MvPolynomial.X j) ^ 2

/-- The monomial square form `∑_{s ∈ 𝒮} (∏_{j ∈ s} X_j)^2` associated to a finite family `𝒮`
of variable subsets. -/
noncomputable def monomialSquareForm {n : ℕ} (𝒮 : Finset (Finset (Fin n))) :
    MvPolynomial (Fin n) ℤ :=
  ∑ s ∈ 𝒮, monomialSq s

/-- `F` is a `k`-monomial square form in `n` variables if it is the sum of squares of `k`
pairwise distinct nonconstant squarefree monomials (`arXiv:2611.03057v1`, §1.1). -/
def IsKMonomialSquareForm {n : ℕ} (k : ℕ) (F : MvPolynomial (Fin n) ℤ) : Prop :=
  ∃ 𝒮 : Finset (Finset (Fin n)),
    (∀ s ∈ 𝒮, s.Nonempty) ∧ 𝒮.card = k ∧ F = monomialSquareForm 𝒮

/-- `F` is a monomial square form if it is a `k`-monomial square form for some `k ≥ 1`. -/
def IsMonomialSquareForm {n : ℕ} (F : MvPolynomial (Fin n) ℤ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ IsKMonomialSquareForm k F

/-- A polynomial `F ∈ MvPolynomial (Fin n) ℤ` represents a natural number `m` over `ℤ` if
`F(x) = m` for some integer vector `x ∈ ℤ^n`. -/
def Represents {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (m : ℕ) : Prop :=
  ∃ x : Fin n → ℤ, MvPolynomial.eval x F = (m : ℤ)

/-- A form `F ∈ MvPolynomial (Fin n) ℤ` is **universal** (`arXiv:2611.03057v1`, §1.1) if it
represents every positive integer `m ≥ 1` on integer inputs. -/
def IsUniversal {n : ℕ} (F : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → Represents F m

/-- The `i`-th prefix variable subset `{0, ..., i} ⊆ Fin k`. -/
def prefixSubset {k : ℕ} (i : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun j : Fin k => j.1 ≤ i.1)

/-- The `k`-element family `{{0}, {0, 1}, ..., {0, ..., k - 1}}` of prefix subsets of `Fin k`. -/
def prefixFamily (k : ℕ) : Finset (Finset (Fin k)) :=
  Finset.univ.image (@prefixSubset k)

/-- The `k`-monomial prefix-product square form
`H_k(X_0, ..., X_{k-1}) = ∑_{i=0}^{k-1} (∏_{j=0}^i X_j)^2 ∈ MvPolynomial (Fin k) ℤ`. -/
noncomputable def prefixSquareForm (k : ℕ) : MvPolynomial (Fin k) ℤ :=
  monomialSquareForm (prefixFamily k)

/-- Explicit exponential lower bound on the initial interval `[0, B_k]` covered by `prefixSquareForm k`. -/
def prefixCoverBound : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 6
  | k + 4 => 4 * prefixCoverBound k + 7

/-- The finite set `[0, N] ∩ H_k(ℤ^k)` of integers in `[0, N]` represented by `prefixSquareForm k`. -/
noncomputable def prefixValSet (k N : ℕ) : Finset ℕ :=
  (Finset.Iic N).filter (Represents (prefixSquareForm k))

/-- `S` is a universality criterion set for monomial square forms with monomial counts in `K`. -/
def IsUniversalityCriterionSet (K : Set ℕ) (S : Finset ℕ) : Prop :=
  (∀ m ∈ S, 1 ≤ m) ∧
    ∀ (n k : ℕ), k ∈ K → ∀ F : MvPolynomial (Fin n) ℤ,
      IsKMonomialSquareForm k F → (IsUniversal F ↔ ∀ m ∈ S, Represents F m)

/-- Selects a positive integer missed by `F` when `F` is non-universal, and `1` otherwise. -/
noncomputable def nonUniversalWitness {N : ℕ} (F : MvPolynomial (Fin N) ℤ) : ℕ :=
  if h : ∃ m : ℕ, 1 ≤ m ∧ ¬ Represents F m then Classical.choose h else 1

/-- Canonical finite universality criterion set for `k`-monomial square forms across all variable counts. -/
noncomputable def fixedKCriterionSet (k : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Finset (Finset (Fin (2 ^ k))))).image
    (fun 𝒯 => nonUniversalWitness (monomialSquareForm 𝒯))

/-- Intrinsic polynomial characterization of monomial square forms (Maubach §1.1). -/
def Claim.exists_monomialSquareForm_iff_coeff_shape : Prop :=
  ∀ {n : ℕ} (F : MvPolynomial (Fin n) ℤ),
    (∃ 𝒮 : Finset (Finset (Fin n)), (∀ s ∈ 𝒮, s.Nonempty) ∧ F = monomialSquareForm 𝒮) ↔
      (F.coeff 0 = 0 ∧
        (∀ d : Fin n →₀ ℕ, F.coeff d = 0 ∨ F.coeff d = 1) ∧
        (∀ d ∈ F.support, ∀ j : Fin n, d j = 0 ∨ d j = 2))

/-- Fingerprint compression to `2 ^ k` variables (Maubach Lemma 2.2). -/
def Claim.exists_compressed_form_fin_2_pow : Prop :=
  ∀ {n k : ℕ} {F : MvPolynomial (Fin n) ℤ},
    IsKMonomialSquareForm k F →
    ∃ F' : MvPolynomial (Fin (2 ^ k)) ℤ,
      IsKMonomialSquareForm k F' ∧ (∀ m : ℕ, Represents F m ↔ Represents F' m)

/-- Exponential initial-interval coverage of `prefixSquareForm k`. -/
def Claim.represents_prefixSquareForm_of_le_coverBound : Prop :=
  ∀ (k m : ℕ), m ≤ prefixCoverBound k → Represents (prefixSquareForm k) m

/-- Dyadic divisor-product counting bound on `prefixValSet k N`. -/
def Claim.card_prefixValSet_le : Prop :=
  ∀ (k : ℕ) {L N : ℕ}, N < (2 ^ L) ^ 2 → (prefixValSet k N).card ≤ 2 ^ L * (L + 1) ^ k

/-- Zero natural density of `prefixSquareForm k`. -/
def Claim.tendsto_represented_density_prefixSquareForm : Prop :=
  ∀ k : ℕ,
    Tendsto
      (fun X : ℕ =>
        ((((Finset.Icc 1 X).filter (Represents (prefixSquareForm k))).card : ℕ) : ℝ) / (X : ℝ))
      atTop (𝓝 0)

/-- Logarithmic counterexample form representing any given finite set `S`. -/
def Claim.exists_nonuniversal_monomialSquareForm_representing_finset : Prop :=
  ∀ S : Finset ℕ,
    ∃ (k : ℕ) (F : MvPolynomial (Fin k) ℤ),
      1 ≤ k ∧
      k ≤ 2 * Nat.log 2 (S.sup id + 2) + 1 ∧
      IsKMonomialSquareForm k F ∧
      IsMonomialSquareForm F ∧
      (∀ m ∈ S, Represents F m) ∧
      (∀ X : ℕ, Nat.sqrt X ≤ ((Finset.Icc 1 X).filter (Represents F)).card) ∧
      Tendsto
        (fun X : ℕ =>
          ((((Finset.Icc 1 X).filter (Represents F)).card : ℕ) : ℝ) / (X : ℝ))
        atTop (𝓝 0) ∧
      (∃ m : ℕ, 1 ≤ m ∧ m ≤ 4 ^ ((k + 1) * (k + 4)) ∧ ¬ Represents F m) ∧
      ¬ IsUniversal F

/-- Negative resolution of Maubach's Open Problem 9 (`IsMonomialSquareForm` formulation). -/
def Claim.no_finite_universality_criterion_set : Prop :=
  ¬ ∃ S : Finset ℕ,
      ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ),
        IsMonomialSquareForm F → (IsUniversal F ↔ ∀ m ∈ S, Represents F m)

/-- Intrinsic `MvPolynomial` formulation of the negative resolution of Maubach's Open Problem 9. -/
def Claim.no_finite_universality_criterion_set_mvPolynomial : Prop :=
  ¬ ∃ S : Finset ℕ,
      ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ),
        F ≠ 0 →
        F.coeff 0 = 0 →
        (∀ d : Fin n →₀ ℕ, F.coeff d = 0 ∨ F.coeff d = 1) →
        (∀ d ∈ F.support, ∀ j : Fin n, d j = 0 ∨ d j = 2) →
        ((∀ m : ℕ, 1 ≤ m → ∃ x : Fin n → ℤ, MvPolynomial.eval x F = (m : ℤ)) ↔
          ∀ m ∈ S, ∃ x : Fin n → ℤ, MvPolynomial.eval x F = (m : ℤ))

/-- No universality criterion set exists for all positive monomial counts `{k | 1 ≤ k}`. -/
def Claim.not_exists_universalityCriterionSet_all : Prop :=
  ¬ ∃ S : Finset ℕ, IsUniversalityCriterionSet {k : ℕ | 1 ≤ k} S

/-- Unconditional fixed-`k` universality criterion theorem. -/
def Claim.isUniversalityCriterionSet_fixedKCriterionSet : Prop :=
  ∀ k : ℕ, IsUniversalityCriterionSet {k} (fixedKCriterionSet k)

/-- Exact finite-vs-infinite monomial-count dichotomy. -/
def Claim.universality_criterion_set_exists_iff_finite : Prop :=
  ∀ K : Set ℕ, (∃ S : Finset ℕ, IsUniversalityCriterionSet K S) ↔ K.Finite

/-- Exponential growth lower bound on fixed-`k` universality criterion sets. -/
def Claim.fixed_k_criterion_max_lower_bound : Prop :=
  ∀ (k : ℕ) {S : Finset ℕ}, IsUniversalityCriterionSet {k} S →
    (∃ m ∈ S, prefixCoverBound k + 1 ≤ m) ∧
      max (k + 1) (2 ^ (k / 2 + 1) - 1) ≤ S.sup id

end TruthMines.Results.MonomialSquareForms
