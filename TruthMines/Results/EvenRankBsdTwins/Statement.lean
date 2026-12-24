module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.AdicTamagawaVolume
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.Invariants
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Finite

/-!
# Even-Rank BSD Twins, Regulator Parity, and Positive-Rank Minimal-Discriminant Indistinguishability

In *Infinitely many pairs of non-isomorphic elliptic curves sharing the same BSD invariants*
(`arXiv:2507.18574v4`, December 17, 2026), Asuka Shiga introduced the six-tuple of
Birch–Swinnerton-Dyer invariants
`BSD(E/ℚ) = (L(E, s), E(ℚ), Reg(E/ℚ), Ω_E, (c_{E/ℚ_p})_p, Ш(E/ℚ))`
without assuming the Birch–Swinnerton-Dyer conjecture or the finiteness of `Ш(E/ℚ)`, proved in
Theorem 11 that `p`-isogenous BSD twins over `ℚ` necessarily have even analytic rank, and
constructed BSD twins (and minimal-discriminant twins in Theorem 4 / Theorem 20) exclusively in
Mordell–Weil rank `0`, where Proposition 14 imposes `rank(E₁/ℚ) = 0` so that `Reg(Eᵢ/ℚ) = 1`.

This module formulates the general-rank arithmetic theory of `2`-isogenous BSD twins and
establishes positive-rank (`rank = 2`) minimal-discriminant BSD twins over `ℚ`:

1. **Unconditional Mordell–Weil rank-parity obstruction over arbitrary number fields**:
   for any `K`-rational `2`-isogeny between elliptic curves `W₁, W₂` over any number field `K`,
   equality of Néron–Tate regulators `mordellWeilRegulator W₁ = mordellWeilRegulator W₂` forces
   `Even (Module.finrank ℤ W₁.toAffine.Point)` unconditionally (the algebraic Mordell–Weil
   counterpart to Shiga's Theorem 11 on analytic rank).
2. **General arbitrary-even-rank BSD twins and Strong-BSD equivalence criterion**:
   removing the `rank(E₁/ℚ) = 0` hypothesis of Shiga's Proposition 14, for any `ℚ`-rational
   `2`-isogeny between non-isomorphic elliptic curves `W₁, W₂ / ℚ` of arbitrary Mordell–Weil rank
   with isomorphic `2`-primary rational torsion, trivial `2`-torsion in `Ш(W₁/ℚ)` and `Ш(W₂/ℚ)`
   (without assuming finiteness of odd-primary `Ш`), equal local Tamagawa numbers at every prime,
   and equal global minimal real periods, `W₁` and `W₂` have even Mordell–Weil rank, share all six
   BSD invariants (`AreBsdTwins W₁ W₂`, including equal positive-rank Néron–Tate regulators and
   group-isomorphic full Tate–Shafarevich groups), and satisfy
   `RationalStrongBSD W₁ ↔ RationalStrongBSD W₂`.
3. **Unconditional existence of positive-rank (`rank = 2`) minimal-discriminant BSD twins**:
   there exist geometrically non-isomorphic `2`-isogenous elliptic curves `W₁, W₂ / ℚ`
   (`W₁.j ≠ W₂.j`) of Mordell–Weil rank `2` sharing identical global minimal discriminants, all
   six BSD invariants (`AreBsdTwins W₁ W₂` with nontrivial rank-`2` regulator), and equivalent
   Strong BSD conjectures (`RationalStrongBSD W₁ ↔ RationalStrongBSD W₂`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Results.EvenRankBsdTwins

open NumberField WeierstrassCurve
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Classical

/-- Standard rooted Weierstrass model `y² = x³ + a x² + b x` carrying the `K`-rational `2`-torsion
point `(0, 0)`. -/
def rootedTwoIsogenySource {K : Type*} [CommRing K] (a b : K) : WeierstrassCurve K :=
  ⟨0, a, 0, b, 0⟩

/-- Vélu degree-`2` quotient Weierstrass model `y² = x³ - 2 a x² + (a² - 4 b) x` of
`rootedTwoIsogenySource a b` by `{O, (0, 0)}` (Silverman, *AEC*, III.4.5). -/
def rootedTwoIsogenyTarget {K : Type*} [CommRing K] (a b : K) : WeierstrassCurve K :=
  ⟨0, -2 * a, 0, a ^ 2 - 4 * b, 0⟩

/-- Two elliptic curves `W₁, W₂` over a field `K` of characteristic zero are connected by a
`K`-rational `2`-isogeny if, up to `K`-rational Weierstrass coordinate changes, they are a Vélu
degree-`2` pair `(y² = x³ + a x² + b x, y² = x³ - 2 a x² + (a² - 4 b) x)` with `b (a² - 4 b) ≠ 0`. -/
def AreTwoIsogenous {K : Type*} [Field K] (W₁ W₂ : WeierstrassCurve K) : Prop :=
  ∃ (a b : K) (C₁ C₂ : VariableChange K),
    b ≠ 0 ∧ a ^ 2 - 4 * b ≠ 0 ∧
    C₁ • W₁ = rootedTwoIsogenySource a b ∧
    C₂ • W₂ = rootedTwoIsogenyTarget a b

/-- The `2`-primary torsion subgroup `A[2^∞] = {x ∈ A | ∃ n : ℕ, 2ⁿ • x = 0}` of an abelian
group `A`. -/
def twoPrimaryTorsion (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {x : A | ∃ n : ℕ, (2 ^ n) • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ =>
    ⟨m + n, by
      rw [smul_add, pow_add, mul_comm (2 ^ m), mul_smul, hm, smul_zero, zero_add, mul_comm, mul_smul, hn, smul_zero]⟩
  neg_mem' := fun ⟨n, hn⟩ => ⟨n, by rw [smul_neg, hn, neg_zero]⟩

/-- A rational Weierstrass equation `W : WeierstrassCurve ℚ` is a global minimal model if its
base change to every `p`-adic completion is minimal over the `p`-adic integers. -/
def IsGloballyMinimal (W : WeierstrassCurve ℚ) : Prop :=
  ∀ z : FinPlace ℚ, (W.baseChange (z.adicCompletion ℚ)).IsMinimal (z.adicCompletionIntegers ℚ)

/-- Two rational elliptic curves `W₁, W₂` have equal global minimal real periods `Ω_{W₁} = Ω_{W₂}`
if they admit global minimal Weierstrass models whose real Haar volumes coincide at every
archimedean place of `ℚ`. -/
def HaveEqualMinimalRealPeriods (W₁ W₂ : WeierstrassCurve ℚ)
    [W₁.IsElliptic] [W₂.IsElliptic] : Prop :=
  ∃ C₁ C₂ : VariableChange ℚ,
    IsGloballyMinimal (C₁ • W₁) ∧
    IsGloballyMinimal (C₂ • W₂) ∧
    ∀ v : InfinitePlace ℚ,
      infiniteLocalGauge (C₁ • W₁) v Set.univ = infiniteLocalGauge (C₂ • W₂) v Set.univ

/-- Two rational elliptic curves `W₁, W₂` have equal global minimal discriminants
`Δ_min(W₁) = Δ_min(W₂)` if they admit global minimal Weierstrass models with identical
discriminants. -/
def HaveEqualMinimalDiscriminants (W₁ W₂ : WeierstrassCurve ℚ) : Prop :=
  ∃ C₁ C₂ : VariableChange ℚ,
    IsGloballyMinimal (C₁ • W₁) ∧
    IsGloballyMinimal (C₂ • W₂) ∧
    (C₁ • W₁).Δ = (C₂ • W₂).Δ

/-- Shiga's six-tuple BSD-twins relation `BSD(W₁/ℚ) = BSD(W₂/ℚ)` (`arXiv:2507.18574v4`, §§1.1–1.2):
`W₁` and `W₂` are non-isomorphic over `ℚ` (`¬ ∃ C : VariableChange ℚ, C • W₁ = W₂`) and share the
same Hasse–Weil `L`-series, isomorphic Mordell–Weil groups, equal Néron–Tate regulators, equal
global minimal real periods, equal local Tamagawa numbers at every prime, and isomorphic full
Tate–Shafarevich groups (without assuming finiteness of `Ш`). -/
def AreBsdTwins (W₁ W₂ : WeierstrassCurve ℚ) [W₁.IsElliptic] [W₂.IsElliptic] : Prop :=
  (¬ ∃ C : VariableChange ℚ, C • W₁ = W₂) ∧
  W₁.LSeries = W₂.LSeries ∧
  Nonempty (W₁.toAffine.Point ≃+ W₂.toAffine.Point) ∧
  mordellWeilRegulator W₁ = mordellWeilRegulator W₂ ∧
  HaveEqualMinimalRealPeriods W₁ W₂ ∧
  (∀ z : FinPlace ℚ, numberFieldLocalTamagawa W₁ z = numberFieldLocalTamagawa W₂ z) ∧
  Nonempty
    (pointSha (⊥ : IntermediateField ℚ ℂ) (W₁.baseChange (⊥ : IntermediateField ℚ ℂ)) ≃+
      pointSha (⊥ : IntermediateField ℚ ℂ) (W₂.baseChange (⊥ : IntermediateField ℚ ℂ)))

/-- `L : ℂ → ℂ` is a meromorphic continuation to `ℂ` of Mathlib's Hasse–Weil `L`-series
`W.LSeries` from `{s ∈ ℂ | 3 / 2 < s.re}`. -/
def HasMeromorphicHasseWeilL (W : WeierstrassCurve ℚ) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, (3 : ℝ) / 2 < s.re → L s = W.LSeries s

/-- Model-independent arithmetic BSD leading coefficient for `W / ℚ`, matching the locked
canonical specification `TruthMines/Results/BirchSwinnertonDyer/Statement.lean`. -/
def rationalBsdLeadingTerm (W : WeierstrassCurve ℚ) [W.IsElliptic] : ℝ :=
  ((Nat.card (pointSha (⊥ : IntermediateField ℚ ℂ)
      (W.baseChange (⊥ : IntermediateField ℚ ℂ))) : ℝ) *
    (adelicTamagawaMeasure W Set.univ).toReal *
    mordellWeilRegulator W) /
    ((Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) ^ 2)

/-- Strong Birch–Swinnerton-Dyer Conjecture predicate for `W / ℚ`, matching the locked canonical
specification `TruthMines/Results/BirchSwinnertonDyer/Statement.lean`. -/
def RationalStrongBSD (W : WeierstrassCurve ℚ) [W.IsElliptic] : Prop :=
  Finite (pointSha (⊥ : IntermediateField ℚ ℂ)
    (W.baseChange (⊥ : IntermediateField ℚ ℂ))) ∧
  ∃ L : ℂ → ℂ,
    HasMeromorphicHasseWeilL W L ∧
    meromorphicOrderAt L 1 = ((Module.finrank ℤ W.toAffine.Point : ℤ) : WithTop ℤ) ∧
    meromorphicTrailingCoeffAt L 1 = ((rationalBsdLeadingTerm W : ℝ) : ℂ)

/-- **General-Rank `2`-Isogeny BSD Twins, Mordell–Weil Rank-Parity Obstruction, and Positive-Rank
Minimal-Discriminant Twins** (advancing Shiga, `arXiv:2507.18574v4`, Proposition 14, Theorem 11,
and Theorem 4 / Theorem 20 beyond rank `0`):
1. Over any number field `K`, two `K`-rationally `2`-isogenous elliptic curves can share equal
   Néron–Tate regulators only when their Mordell–Weil rank is even.
2. Over `ℚ`, any two non-isomorphic `2`-isogenous elliptic curves of arbitrary Mordell–Weil rank
   with isomorphic `2`-primary rational torsion, trivial `2`-torsion in `Ш(W₁/ℚ)` and `Ш(W₂/ℚ)`
   (without assuming finiteness of odd-primary `Ш`), equal local Tamagawa numbers at all primes,
   and equal global minimal real periods necessarily have even Mordell–Weil rank, form a pair of
   BSD twins sharing all six BSD invariants, and have equivalent Strong BSD conjectures.
3. Unconditionally, there exist geometrically non-isomorphic `2`-isogenous elliptic curves
   `W₁, W₂ / ℚ` (`W₁.j ≠ W₂.j`) of positive Mordell–Weil rank `2` sharing identical global minimal
   discriminants, all six BSD invariants (`AreBsdTwins W₁ W₂`), and equivalent Strong BSD
   conjectures (`RationalStrongBSD W₁ ↔ RationalStrongBSD W₂`). -/
def Claim.evenRankBsdTwins : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (W₁ W₂ : WeierstrassCurve K)
      [W₁.IsElliptic] [W₂.IsElliptic],
      AreTwoIsogenous W₁ W₂ →
      mordellWeilRegulator W₁ = mordellWeilRegulator W₂ →
      Even (Module.finrank ℤ W₁.toAffine.Point)) ∧
  (∀ (W₁ W₂ : WeierstrassCurve ℚ) [W₁.IsElliptic] [W₂.IsElliptic],
      (¬ ∃ C : VariableChange ℚ, C • W₁ = W₂) →
      AreTwoIsogenous W₁ W₂ →
      Nonempty (twoPrimaryTorsion W₁.toAffine.Point ≃+ twoPrimaryTorsion W₂.toAffine.Point) →
      Subsingleton (pointShaN (⊥ : IntermediateField ℚ ℂ)
        (W₁.baseChange (⊥ : IntermediateField ℚ ℂ)) 2) →
      Subsingleton (pointShaN (⊥ : IntermediateField ℚ ℂ)
        (W₂.baseChange (⊥ : IntermediateField ℚ ℂ)) 2) →
      (∀ z : FinPlace ℚ, numberFieldLocalTamagawa W₁ z = numberFieldLocalTamagawa W₂ z) →
      HaveEqualMinimalRealPeriods W₁ W₂ →
      Even (Module.finrank ℤ W₁.toAffine.Point) ∧
        AreBsdTwins W₁ W₂ ∧
        (RationalStrongBSD W₁ ↔ RationalStrongBSD W₂)) ∧
  (∃ (W₁ W₂ : WeierstrassCurve ℚ) (h₁ : W₁.IsElliptic) (h₂ : W₂.IsElliptic),
      letI := h₁
      letI := h₂
      AreTwoIsogenous W₁ W₂ ∧
      W₁.j ≠ W₂.j ∧
      Module.finrank ℤ W₁.toAffine.Point = 2 ∧
      HaveEqualMinimalDiscriminants W₁ W₂ ∧
      AreBsdTwins W₁ W₂ ∧
      (RationalStrongBSD W₁ ↔ RationalStrongBSD W₂))

end TruthMines.Results.EvenRankBsdTwins
