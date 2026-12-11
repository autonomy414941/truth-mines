import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.Computability.Ackermann
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.Height.Basic
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Topology.KrullDimension

/-!
# Unconditional Proof of `CMFieldProperties` in `TorsionConjecture` and Structural Collapse of `SerreUniformityQuestion`

This module formalizes the verbatim definitions and target `Statement`s of two of Levent Alpöge's
forty-one public Lean statement files (released December 7, 2026) — `TorsionConjecture.lean` and
`SerreUniformityQuestion.lean` — and proves unconditional settlements and non-weakening structural
equivalences for both:

1. **Unconditional Settlement of `TorsionConjecture.TorsionPoints.CMFieldProperties` and Subfield
   Structure of `IsCM`**:
   - Proves that `{x : Algebraic | IsCM x}` forms an explicit `ℚ`-subfield `cmSubfield` of
     `Algebraic = AlgebraicClosure ℚ` closed under all field operations (`0, 1, +, -, *, ⁻¹`).
   - `isCM_of_isOfFinOrder` proves that every torsion element `ζ ∈ Algebraic` (`IsOfFinOrder ζ`)
     satisfies `IsCM ζ` with witness `y = ζ⁻¹`, since every complex embedding sends `ζ` to the unit
     circle (`‖e ζ‖ = 1`), where `starRingEnd ℂ (e ζ) = (e ζ)⁻¹ = e (ζ⁻¹)`.
   - `isCM_of_totallyReal_or_cmField` proves that for every number-field intermediate extension
     `F : Ground` (`[NumberField F]`) satisfying `IsTotallyReal F ∨ IsCMField F`, every `x ∈ F`
     satisfies `IsCM x` (via `IsTotallyReal.le_maximalRealSubfield` when totally real, and via the
     intrinsic CM involution `IsCMField.complexConj F` when CM).
   - Together these prove `cmFieldProperties_holds : TorsionConjecture.TorsionPoints.CMFieldProperties`
     unconditionally and yield the exact non-weakening equivalence
     `torsionConjectureStatement_iff_torsion : TorsionConjecture.Statement ↔ TorsionConjecture.Torsion`.

2. **Pointwise Galois-Image Equivalence, Symbolic Tower Dominance, and 4-to-3 Collapse of
   `SerreUniformityQuestion.Statement`**:
   - `isElliptic_iff_discriminant_ne_zero`, `full_implies_containsSpecialLinear`, and
     `containsSpecialLinear_and_full_iff_strongClause` prove that the pointwise Galois-image
     conclusion of `StrongUniformity` is logically equivalent (`↔`) to
     `ContainsSpecialLinear W p ∧ (¬ (p : ℤ) ∣ discr F → Full W p)` from `LargeImageAbove`.
   - `largeImage_threshold_le_strongUniformity_threshold` proves symbolically (without evaluating
     large power towers) that `(2 ^ 2 ^ 2 ^ 20) * d ^ 4 ≤ 2 ^ 2 ^ 2 ^ (360 * d ^ 2 + 13)` for every
     positive field degree `d ≥ 1`, yielding the unconditional deduction
     `largeImageAbove_implies_strongUniformity :
       LargeImageAbove (2 ^ 2 ^ 2 ^ 20) → StrongUniformity`
     and the exact 4-to-3 equivalence `serreUniformityStatement_iff_three_clauses`.
   - Specializing to `F = ℚ` (`finrank ℚ ℚ = 1`, `discr ℚ = 1`) proves
     `largeImageAbove_implies_serreUniformityRatAbove` (`∀ c, LargeImageAbove c → SerreUniformityRatAbove c`)
     and `serreUniformity_implies_serreUniformityRatAbove`
     (`SerreUniformity → SerreUniformityRatAbove (2 ^ 2 ^ 505008 * 2 ^ 120)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace TruthMines.RelativeAbcTorsionAndSerre

/-! ## 1. Verbatim Primary-Source Definitions: `TorsionConjecture.lean` -/

namespace TorsionConjecture

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height Module Matrix

/-- Algebraic closure of `ℚ` (`TorsionConjecture.lean`). -/
abbrev Algebraic := AlgebraicClosure ℚ

/-- Intermediate fields between `ℚ` and `AlgebraicClosure ℚ` (`TorsionConjecture.lean`). -/
abbrev Ground := IntermediateField ℚ Algebraic

/-- Group scheme over `Spec K` that is proper and geometrically integral
(`TorsionConjecture.lean`). -/
structure AbelianVariety (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : Ground} {R S : Type} [CommRing R] [CommRing S]

/-- Morphism `Spec S ⟶ Spec R` attached to `i : R →+* S` (`TorsionConjecture.lean`). -/
noncomputable abbrev specMap (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom i)

namespace AbelianVariety

/-- `R`-valued points of `A` along `i : F →+* R` (`TorsionConjecture.lean`). -/
abbrev Point {F : Type} [Field F] (A : AbelianVariety F) (i : F →+* R) : Type :=
  Over.mk (specMap i) ⟶ A.X

variable (A : AbelianVariety K)

/-- Topological Krull dimension of `A` as a natural number (`TorsionConjecture.lean`). -/
noncomputable def dimension : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

end AbelianVariety

end AbelianSetting

noncomputable section

namespace TorsionPoints

open Module Matrix

/-- Explicit Ackermann torsion bound `((ack 6 (g + 9)) * d) ^ (ack 6 (g + 9))`
(`TorsionConjecture.lean`). -/
def bound (g d : ℕ) : ℕ := (ack 6 (g + 9) * d) ^ ack 6 (g + 9)

end TorsionPoints

end

noncomputable section

namespace TorsionPoints

open AbelianSetting CategoryTheory AlgebraicGeometry MonObj NumberField Module

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {K : Ground} (X : ℕ) (A : AbelianVariety K)

/-- Geometric `ℚ̄`-points of `A` (`TorsionConjecture.lean`). -/
abbrev GeometricPoint : Type := A.Point (algebraMap K Algebraic)

variable {A} in
/-- Galois action of `s : Algebraic ≃ₐ[K] Algebraic` on `GeometricPoint A`
(`TorsionConjecture.lean`). -/
def arithmeticAction (s : Algebraic ≃ₐ[K] Algebraic) (P : GeometricPoint A) : GeometricPoint A :=
  (Over.homMk (specMap (s : Algebraic →+* Algebraic)) (by
    simp only [Over.mk_hom, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)) :
    Over.mk (specMap (algebraMap K Algebraic)) ⟶ Over.mk (specMap (algebraMap K Algebraic))) ≫ P

/-- Universal complex-conjugation invariance predicate on `AlgebraicClosure ℚ`: `x` has a single
element `y ∈ ℚ̄` representing its complex conjugate under every complex embedding `e : ℚ̄ →+* ℂ`
(`TorsionConjecture.lean`). -/
def IsCM (x : Algebraic) : Prop := ∃ y, ∀ e : Algebraic →+* ℂ, e y = starRingEnd ℂ (e x)

/-- Cardinality bound `≤ X` on both CM-field-rational torsion points and `K`-rational torsion
points of `A` (`TorsionConjecture.lean`). -/
def TorsionCM : Prop :=
  {P : GeometricPoint A |
      IsOfFinOrder P ∧ ∀ s, (∀ x, IsCM x → s x = x) → arithmeticAction s P = P}.encard ≤ X ∧
    {P : A.Point (RingHom.id K) | IsOfFinOrder P}.encard ≤ X

/-- Structural property asserting that roots of unity and elements of totally real or CM number
fields satisfy `IsCM` (`TorsionConjecture.lean`). -/
def CMFieldProperties : Prop :=
  (∀ ζ, IsOfFinOrder ζ → IsCM ζ) ∧
    ∀ (F : Ground) [NumberField F], IsTotallyReal F ∨ IsCMField F → ∀ x ∈ F, IsCM x

end TorsionPoints

end

open AbelianSetting Module in
/-- Uniform torsion conjecture bound across dimension `≤ g` and base degree `[K : ℚ] ≤ d`
(`TorsionConjecture.lean`). -/
def Torsion : Prop :=
  ∀ g d (K : Ground) [NumberField K] (A : AbelianVariety K),
    finrank ℚ K ≤ d → A.dimension ≤ g → TorsionPoints.TorsionCM (TorsionPoints.bound g d) A

/-- Full target proposition `TorsionConjecture.Statement`. -/
def Statement : Prop :=
  Torsion ∧ TorsionPoints.CMFieldProperties

end TorsionConjecture

/-! ## 2. Subfield Structure of `IsCM` and Unconditional Proof of `CMFieldProperties` -/

section TorsionCMProofs

open TorsionConjecture AbelianSetting TorsionPoints

/-- `0 ∈ ℚ̄` satisfies `IsCM`. -/
theorem isCM_zero : IsCM 0 :=
  ⟨0, fun e => by simp⟩

/-- `1 ∈ ℚ̄` satisfies `IsCM`. -/
theorem isCM_one : IsCM 1 :=
  ⟨1, fun e => by simp⟩

/-- Every rational scalar `(q : Algebraic)` satisfies `IsCM`. -/
theorem isCM_ratCast (q : ℚ) : IsCM (q : Algebraic) :=
  ⟨(q : Algebraic), fun e => by simp⟩

/-- `IsCM` is closed under addition. -/
theorem isCM_add {x₁ x₂ : Algebraic} (h₁ : IsCM x₁) (h₂ : IsCM x₂) :
    IsCM (x₁ + x₂) := by
  rcases h₁ with ⟨y₁, hy₁⟩
  rcases h₂ with ⟨y₂, hy₂⟩
  exact ⟨y₁ + y₂, fun e => by simp [map_add, hy₁ e, hy₂ e]⟩

/-- `IsCM` is closed under negation. -/
theorem isCM_neg {x : Algebraic} (hx : IsCM x) : IsCM (-x) := by
  rcases hx with ⟨y, hy⟩
  exact ⟨-y, fun e => by simp [map_neg, hy e]⟩

/-- `IsCM` is closed under subtraction. -/
theorem isCM_sub {x₁ x₂ : Algebraic} (h₁ : IsCM x₁) (h₂ : IsCM x₂) :
    IsCM (x₁ - x₂) := by
  rw [sub_eq_add_neg]
  exact isCM_add h₁ (isCM_neg h₂)

/-- `IsCM` is closed under multiplication. -/
theorem isCM_mul {x₁ x₂ : Algebraic} (h₁ : IsCM x₁) (h₂ : IsCM x₂) :
    IsCM (x₁ * x₂) := by
  rcases h₁ with ⟨y₁, hy₁⟩
  rcases h₂ with ⟨y₂, hy₂⟩
  exact ⟨y₁ * y₂, fun e => by simp [map_mul, hy₁ e, hy₂ e]⟩

/-- `IsCM` is closed under multiplicative inversion. -/
theorem isCM_inv {x : Algebraic} (hx : IsCM x) : IsCM x⁻¹ := by
  rcases hx with ⟨y, hy⟩
  refine ⟨y⁻¹, fun e => ?_⟩
  rw [map_inv₀, map_inv₀, hy e, map_inv₀]

/-- The maximal CM subfield `{x : Algebraic | IsCM x}` of `AlgebraicClosure ℚ`. -/
def cmSubfield : Subfield Algebraic where
  carrier := {x : Algebraic | IsCM x}
  mul_mem' := isCM_mul
  one_mem' := isCM_one
  add_mem' := isCM_add
  zero_mem' := isCM_zero
  neg_mem' := isCM_neg
  inv_mem' _ hx := isCM_inv hx

@[simp]
theorem mem_cmSubfield_iff (x : Algebraic) : x ∈ cmSubfield ↔ IsCM x :=
  Iff.rfl

/-- Every element `ζ ∈ AlgebraicClosure ℚ` of finite multiplicative order (`IsOfFinOrder ζ`, i.e.
every root of unity) satisfies `IsCM ζ`, witnessed by `y = ζ⁻¹`. -/
theorem isCM_of_isOfFinOrder {ζ : Algebraic} (hζ : IsOfFinOrder ζ) : IsCM ζ := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hζ
  refine ⟨ζ⁻¹, fun e => ?_⟩
  have hePow : (e ζ) ^ n = 1 := by
    rw [← map_pow, hpow, map_one]
  have hNormPow : ‖e ζ‖ ^ n = 1 := by
    rw [← norm_pow, hePow, norm_one]
  have hNorm : ‖e ζ‖ = 1 := by
    rcases lt_trichotomy ‖e ζ‖ 1 with hlt | heq | hgt
    · have := pow_lt_one₀ (norm_nonneg (e ζ)) hlt hn.ne'
      linarith
    · exact heq
    · have := one_lt_pow₀ hgt hn.ne'
      linarith
  have heNe : e ζ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hNorm
    norm_num at hNorm
  have hMulConj : e ζ * starRingEnd ℂ (e ζ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hNorm, one_pow, Complex.ofReal_one]
  rw [map_inv₀]
  exact inv_eq_of_mul_eq_one_right hMulConj

/-- Every element `x` of a totally real or CM number field `F ⊆ AlgebraicClosure ℚ` satisfies
`IsCM x`. -/
theorem isCM_of_totallyReal_or_cmField (F : Ground) [NumberField F]
    (hF : NumberField.IsTotallyReal F ∨ NumberField.IsCMField F) {x : Algebraic} (hx : x ∈ F) :
    IsCM x := by
  let xf : F := ⟨x, hx⟩
  rcases hF with hReal | hCM
  · have : NumberField.IsTotallyReal F := hReal
    refine ⟨x, fun e => ?_⟩
    let φ : F →+* ℂ := e.comp (algebraMap F Algebraic)
    have hMax : xf ∈ NumberField.maximalRealSubfield F :=
      NumberField.IsTotallyReal.le_maximalRealSubfield (⊤ : Subfield F) (Subfield.mem_top xf)
    have hStar : star (φ xf) = φ xf :=
      (NumberField.mem_maximalRealSubfield_iff xf).mp hMax φ
    have hConj : starRingEnd ℂ (e x) = e x := by
      simpa [φ, xf, RCLike.star_def] using hStar
    exact hConj.symm
  · have : NumberField.IsCMField F := hCM
    refine ⟨algebraMap F Algebraic (NumberField.IsCMField.complexConj F xf), fun e => ?_⟩
    let φ : F →+* ℂ := e.comp (algebraMap F Algebraic)
    exact NumberField.IsCMField.complexEmbedding_complexConj F φ xf

/-- **Unconditional Proof of `TorsionConjecture.TorsionPoints.CMFieldProperties`**. -/
theorem cmFieldProperties_holds : TorsionConjecture.TorsionPoints.CMFieldProperties :=
  ⟨fun _ hζ => isCM_of_isOfFinOrder hζ,
   fun F _ hF _ hx => isCM_of_totallyReal_or_cmField F hF hx⟩

/-- Exact non-weakening collapse of `TorsionConjecture.Statement` to `TorsionConjecture.Torsion`. -/
theorem torsionConjectureStatement_iff_torsion :
    TorsionConjecture.Statement ↔ TorsionConjecture.Torsion :=
  ⟨fun h => h.1, fun h => ⟨h, cmFieldProperties_holds⟩⟩

end TorsionCMProofs

/-! ## 3. Verbatim Primary-Source Definitions: `SerreUniformityQuestion.lean` -/

namespace SerreUniformityQuestion

section

open NumberField IsDedekindDomain Module WeierstrassCurve Height Matrix Real
open scoped Classical MatrixGroups

namespace GaloisImages

variable {F : Type} [Field F]

/-- Geometric affine points of `W` over `AlgebraicClosure F` (`SerreUniformityQuestion.lean`). -/
abbrev Points (W : WeierstrassCurve F) := (W.baseChange (AlgebraicClosure F)).toAffine.Point

/-- Galois action on `Points W` (`SerreUniformityQuestion.lean`). -/
noncomputable def arithmeticAction (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    Points W →+ Points W :=
  Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

/-- Non-CM condition on `W` across all complex embeddings `σ : F →+* ℂ` and Weierstrass period
lattices `L : PeriodPair` (`SerreUniformityQuestion.lean`). -/
def WithoutComplexMultiplication (W : WeierstrassCurve F) : Prop :=
  ∀ (σ : F →+* ℂ) (L : PeriodPair),
    L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n

/-- Mod-`p` Galois image contains `SL(2, ℤ/pℤ)` (`SerreUniformityQuestion.lean`). -/
def ContainsSpecialLinear (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ Points W,
    Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
      ∀ g : SL(2, ZMod p), ∃ σ, ∀ v, arithmeticAction W σ (e v) = e (g.1 *ᵥ v)

/-- Mod-`p` Galois image is all of `GL(2, ℤ/pℤ)` (`SerreUniformityQuestion.lean`). -/
def Full (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ Points W,
    Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
      ∀ g : GL (Fin 2) (ZMod p), ∃ σ, ∀ v, arithmeticAction W σ (e v) = e (g.1 *ᵥ v)

end GaloisImages

end

section

open NumberField Module WeierstrassCurve
open scoped Classical

/-- Triple-exponential degree-dependent Serre uniformity clause (`SerreUniformityQuestion.lean`). -/
def StrongUniformity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 →
    (∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → 2 ^ 2 ^ 2 ^ (360 * finrank ℚ F ^ 2 + 13) < p →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure F)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p),
          (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 ∨ ¬ (p : ℤ) ∣ discr F →
            ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ v,
              Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e v) =
                e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

end

section

open NumberField Module WeierstrassCurve
open scoped Classical

/-- Discriminant-dependent Serre uniformity clause (`SerreUniformityQuestion.lean`). -/
def SerreUniformity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 →
    (∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime →
    2 ^ 2 ^ (252500 * 2 ^ finrank ℚ F + 8) * (2 + Nat.log 2 (discr F).natAbs) ^ 120 < p →
    ¬ (p : ℤ) ∣ discr F →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure F)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ v,
          Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

end

section

open WeierstrassCurve Polynomial
open scoped Classical

/-- Rational Serre uniformity above threshold `B` (`SerreUniformityQuestion.lean`). -/
def SerreUniformityRatAbove (B : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (p : ℕ), W.Δ ≠ 0 →
    (∀ (σ : ℚ →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → B < p →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure ℚ)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ v,
          Affine.Point.map (W' := W) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

end

open NumberField Module GaloisImages in
/-- Quartic-in-degree `c * [F : ℚ]^4` large-image uniformity clause
(`SerreUniformityQuestion.lean`). -/
def LargeImageAbove (c : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    WithoutComplexMultiplication W → ∀ p : ℕ, p.Prime →
      c * finrank ℚ F ^ 4 < p →
        ContainsSpecialLinear W p ∧ (¬ (p : ℤ) ∣ discr F → Full W p)

/-- Full 4-clause target proposition `SerreUniformityQuestion.Statement`. -/
def Statement : Prop :=
  LargeImageAbove (2 ^ 2 ^ 2 ^ 20) ∧
  StrongUniformity ∧
  SerreUniformity ∧
  SerreUniformityRatAbove (2 ^ 2 ^ 161)

end SerreUniformityQuestion

/-! ## 4. Galois-Image Equivalences, Symbolic Tower Dominance, and 4-to-3 Collapse of `SerreUniformityQuestion` -/

section SerreUniformityReductions

open SerreUniformityQuestion GaloisImages
open scoped Classical MatrixGroups

/-- Over a field `F`, `W.IsElliptic` is equivalent to `W.Δ ≠ 0`. -/
theorem isElliptic_iff_discriminant_ne_zero {F : Type} [Field F] (W : WeierstrassCurve F) :
    W.IsElliptic ↔ W.Δ ≠ 0 :=
  ⟨fun h => (@WeierstrassCurve.isUnit_Δ F _ W h).ne_zero, fun h => ⟨h.isUnit⟩⟩

/-- Surjective `GL(2, ℤ/pℤ)` Galois image unconditionally implies `SL(2, ℤ/pℤ)` containment. -/
theorem full_implies_containsSpecialLinear {F : Type} [Field F]
    (W : WeierstrassCurve F) (p : ℕ) (hFull : Full W p) :
    ContainsSpecialLinear W p := by
  rcases hFull with ⟨e, hInj, hSurj, hGal⟩
  refine ⟨e, hInj, hSurj, fun g => ?_⟩
  exact hGal (Matrix.SpecialLinearGroup.toGL g)

/-- Exact pointwise logical equivalence between the conclusion of `LargeImageAbove` and the
existential Galois-image conclusion of `StrongUniformity`. -/
theorem containsSpecialLinear_and_full_iff_strongClause
    {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) :
    (ContainsSpecialLinear W p ∧ (¬ (p : ℤ) ∣ NumberField.discr F → Full W p)) ↔
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure F)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p),
          (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 ∨ ¬ (p : ℤ) ∣ NumberField.discr F →
            ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ v,
              WeierstrassCurve.Affine.Point.map (W' := W)
                (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e v) =
                e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v) := by
  constructor
  · rintro ⟨hSL, hFull⟩
    by_cases hNdiv : ¬ (p : ℤ) ∣ NumberField.discr F
    · rcases hFull hNdiv with ⟨e, hInj, hSurj, hGal⟩
      exact ⟨e, ⟨hInj, hSurj⟩, fun g _ => hGal g⟩
    · rcases hSL with ⟨e, hInj, hSurj, hGal⟩
      refine ⟨e, ⟨hInj, hSurj⟩, fun g hOr => ?_⟩
      have hDet : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 :=
        hOr.resolve_right hNdiv
      exact hGal ⟨(g : Matrix (Fin 2) (Fin 2) (ZMod p)), hDet⟩
  · rintro ⟨e, ⟨hInj, hSurj⟩, hGal⟩
    refine ⟨⟨e, hInj, hSurj, fun g => ?_⟩, fun hNdiv => ⟨e, hInj, hSurj, fun g => ?_⟩⟩
    · exact hGal (Matrix.SpecialLinearGroup.toGL g) (Or.inl g.2)
    · exact hGal g (Or.inr hNdiv)

/-- Symbolic triple-exponential prime-threshold comparison: for every positive field degree
`d ≥ 1`, `(2 ^ 2 ^ 2 ^ 20) * d ^ 4 ≤ 2 ^ 2 ^ 2 ^ (360 * d ^ 2 + 13)` (proved without evaluating
any large power tower). -/
theorem largeImage_threshold_le_strongUniformity_threshold {d : ℕ} (hd : 1 ≤ d) :
    (2 ^ 2 ^ 2 ^ 20) * d ^ 4 ≤ 2 ^ 2 ^ 2 ^ (360 * d ^ 2 + 13) := by
  have hd2 : 1 ≤ d ^ 2 := by nlinarith
  have hk_le_E : 20 + 1 ≤ 360 * d ^ 2 + 13 := by omega
  have h4d_le_E : 4 * d + 1 ≤ 360 * d ^ 2 + 13 := by nlinarith
  generalize 360 * d ^ 2 + 13 = E at hk_le_E h4d_le_E ⊢
  generalize (20 : ℕ) = k at hk_le_E ⊢
  have hkPow : 2 ^ k + 1 ≤ 2 ^ E := by
    calc 2 ^ k + 1
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left Nat.one_le_two_pow _
      _ = 2 ^ (k + 1) := by ring
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) hk_le_E
  have h4dPow : 4 * d + 1 ≤ 2 ^ E :=
    le_trans h4d_le_E (Nat.le_of_lt Nat.lt_two_pow_self)
  generalize 2 ^ k = A at hkPow ⊢
  generalize 2 ^ E = B at hkPow h4dPow ⊢
  have hBpos : 1 ≤ B := by omega
  have hA_le : 2 ^ A ≤ 2 ^ (B - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h4d_le : 4 * d ≤ 2 ^ (B - 1) :=
    le_trans (by omega : 4 * d ≤ B - 1) (Nat.le_of_lt Nat.lt_two_pow_self)
  have hSum_le : 2 ^ A + 4 * d ≤ 2 ^ B := by
    calc 2 ^ A + 4 * d
      _ ≤ 2 ^ (B - 1) + 2 ^ (B - 1) := Nat.add_le_add hA_le h4d_le
      _ = 2 ^ ((B - 1) + 1) := by ring
      _ = 2 ^ B := by rw [Nat.sub_add_cancel hBpos]
  have hd4 : d ^ 4 ≤ 2 ^ (4 * d) := by
    calc d ^ 4
      _ ≤ (2 ^ d) ^ 4 := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) 4
      _ = 2 ^ (4 * d) := by rw [← pow_mul, mul_comm]
  calc 2 ^ (2 ^ A) * d ^ 4
    _ ≤ 2 ^ (2 ^ A) * 2 ^ (4 * d) := Nat.mul_le_mul_left _ hd4
    _ = 2 ^ (2 ^ A + 4 * d) := (pow_add 2 (2 ^ A) (4 * d)).symm
    _ ≤ 2 ^ (2 ^ B) := Nat.pow_le_pow_right (by omega) hSum_le

/-- `LargeImageAbove (2 ^ 2 ^ 2 ^ 20)` unconditionally implies `StrongUniformity`. -/
theorem largeImageAbove_implies_strongUniformity
    (hLarge : LargeImageAbove (2 ^ 2 ^ 2 ^ 20)) :
    StrongUniformity := by
  intro F _ _ W p hΔ hNoCM hp hpGt
  have : W.IsElliptic := (isElliptic_iff_discriminant_ne_zero W).mpr hΔ
  have hdPos : 1 ≤ Module.finrank ℚ F := Module.finrank_pos (R := ℚ) (M := F)
  have hLt : (2 ^ 2 ^ 2 ^ 20) * Module.finrank ℚ F ^ 4 < p :=
    lt_of_le_of_lt (largeImage_threshold_le_strongUniformity_threshold hdPos) hpGt
  exact (containsSpecialLinear_and_full_iff_strongClause W p).mp
    (hLarge F W hNoCM p hp hLt)

/-- Exact non-weakening 4-to-3 collapse of `SerreUniformityQuestion.Statement`. -/
theorem serreUniformityStatement_iff_three_clauses :
    SerreUniformityQuestion.Statement ↔
      LargeImageAbove (2 ^ 2 ^ 2 ^ 20) ∧
      SerreUniformity ∧
      SerreUniformityRatAbove (2 ^ 2 ^ 161) := by
  constructor
  · rintro ⟨hLarge, _, hSerre, hRat⟩
    exact ⟨hLarge, hSerre, hRat⟩
  · rintro ⟨hLarge, hSerre, hRat⟩
    exact ⟨hLarge, largeImageAbove_implies_strongUniformity hLarge, hSerre, hRat⟩

/-- Antitonicity of `SerreUniformityRatAbove B` in the prime threshold `B`. -/
theorem serreUniformityRatAbove_anti {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂)
    (h : SerreUniformityRatAbove B₁) :
    SerreUniformityRatAbove B₂ := by
  intro W p hΔ hNoCM hp hpGt
  exact h W p hΔ hNoCM hp (lt_of_le_of_lt hB hpGt)

private lemma prime_not_dvd_discr_rat {p : ℕ} (hp : p.Prime) :
    ¬ (p : ℤ) ∣ NumberField.discr ℚ := by
  rw [NumberField.discr_rat]
  intro hDvd
  have hNat : p ∣ 1 := Int.ofNat_dvd.mp hDvd
  exact hp.not_dvd_one hNat

/-- Specializing `LargeImageAbove c` to `F = ℚ` unconditionally yields
`SerreUniformityRatAbove c` for every constant `c : ℕ`. -/
theorem largeImageAbove_implies_serreUniformityRatAbove (c : ℕ)
    (hLarge : LargeImageAbove c) :
    SerreUniformityRatAbove c := by
  intro W p hΔ hNoCM hp hpGt
  have : W.IsElliptic := (isElliptic_iff_discriminant_ne_zero W).mpr hΔ
  have hLt : c * Module.finrank ℚ ℚ ^ 4 < p := by
    simpa [Module.finrank_self ℚ] using hpGt
  have hFull : Full W p :=
    (hLarge ℚ W hNoCM p hp hLt).2 (prime_not_dvd_discr_rat hp)
  rcases hFull with ⟨e, hInj, hSurj, hGal⟩
  exact ⟨e, ⟨hInj, hSurj⟩, hGal⟩

/-- Specializing `SerreUniformity` to `F = ℚ` (`[ℚ : ℚ] = 1`, `discr ℚ = 1`) unconditionally yields
`SerreUniformityRatAbove (2 ^ 2 ^ 505008 * 2 ^ 120)`. -/
theorem serreUniformity_implies_serreUniformityRatAbove
    (hSerre : SerreUniformity) :
    SerreUniformityRatAbove (2 ^ 2 ^ 505008 * 2 ^ 120) := by
  intro W p hΔ hNoCM hp hpGt
  have hExp : 252500 * 2 ^ Module.finrank ℚ ℚ + 8 = 505008 := by
    rw [Module.finrank_self ℚ]
    norm_num
  have hLog : 2 + Nat.log 2 (NumberField.discr ℚ).natAbs = 2 := by
    rw [NumberField.discr_rat]
    rfl
  have hpGt' :
      2 ^ 2 ^ (252500 * 2 ^ Module.finrank ℚ ℚ + 8) *
          (2 + Nat.log 2 (NumberField.discr ℚ).natAbs) ^ 120 < p := by
    rw [hExp, hLog]
    exact hpGt
  exact hSerre ℚ W p hΔ hNoCM hp hpGt' (prime_not_dvd_discr_rat hp)

end SerreUniformityReductions

end TruthMines.RelativeAbcTorsionAndSerre
