import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Computability.Ackermann
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Cross-File `BombieriLangHypersurface` → `BombieriLangConjecture` Deduction and `UniformBombieriLang` Zero-Dimensional & Singleton Structure

This module formalizes the verbatim definitions and target `Statement` propositions of three of
Levent Alpöge's forty-one public Lean 4 statement files (released December 7, 2026) —
`BombieriLangHypersurface.lean`, `BombieriLangConjecture.lean`, and `UniformBombieriLang.lean` —
and proves pure-kernel cross-file deductions, birational classification theorems, and singleton
domination obstructions:

1. **Cross-File Deduction from `BombieriLangHypersurface` to Qualitative `BombieriLang`**:
   - `bigDivisorial_implies_isGeneralType_of_hasTrdeg` proves that `HasTrdeg k K n` together with
     `BigDivisorial k m t f` yields `IsGeneralType k K n`.
   - `oneHypersurface_and_sizedDataExist_imply_bombieriLang` and
     `oneHypersurfaceOver_and_sizedDataExist_imply_bombieriLang` prove for every growth schedule
     `G : ℕ → ℕ` that either `OneHypersurface G ∧ SizedDataExist` or
     `OneHypersurfaceOver G ∧ SizedDataExist` unconditionally implies
     `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang` across all
     positive-dimensional projective varieties of general type and all number-field extensions
     `F / k`.
   - `bombieriLangHypersurfaceStatement_implies_bombieriLang` deduces `BombieriLang` unconditionally
     from `BombieriLangHypersurface.Statement`.

2. **Zero-Dimensional `GeneralType` Classification, Universal Singleton Obstruction to `Dominates`,
   and Finite-Point `Lang` Decomposition in `UniformBombieriLang`**:
   - `regular_zero_dim` and `generalType_of_fg_algebraic` prove that every finitely generated
     algebraic field extension `K / k` (in particular `GeneralType k k`) satisfies
     `UniformBombieriLang.BirationalTypes.GeneralType k K` at `n = 0`.
   - `not_dominates_empty` and `not_dominates_singleton` prove over **every** field `k` that neither
     `∅` nor any singleton `{x₀}` (`x₀ : Fin N → k`) satisfies `Dominates δ`, isolating the exact
     role of the nontriviality guard `W ≠ ⊥` in preventing 0-dimensional `GeneralType` points from
     dominating themselves.
   - `irred_singleton_of_mem`, `cutOutInWeight_singleton`, and
     `lang_decomposition_of_points_encard_le` prove that for any `B ≥ 1` and `X ⊆ k^N` with
     `(points K X).encard ≤ B`, the singleton family `𝒵 = (fun x₀ => {x₀}) '' (points K X)`
     unconditionally satisfies all clauses of `UniformBombieriLang.UniformPoints.PointBounds.Lang`,
     so `Count` implies `Lang` on every variety whose generic specializations have `GeneralType`
     (`count_implies_lang_on_generalType_varieties`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace TruthMines.FaltingsCosetsAndBombieriLang

/-! ## 1. Verbatim Primary-Source Definitions: `BombieriLangHypersurface.lean` -/

namespace BombieriLangHypersurface

namespace Arithmetic.VojtaInequality.EffectiveForm

open MvPolynomial

def Bounded (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def Exceptional (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded e H ∧ aeval t H = 0

def AlgOfSize (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  Exceptional g fun o : Option τ => o.elim x y

def QuotOfSize (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, Bounded g a ∧ Bounded g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a

end Arithmetic.VojtaInequality.EffectiveForm

namespace Arithmetic.VojtaInequality.SchemeSetting

open MvPolynomial

structure ProjVariety (k : Type) [Field k] where
  M : ℕ
  ideal : Ideal (MvPolynomial (Fin (M + 1)) k)
  [isPrime : ideal.IsPrime]
  homogeneous : ∀ p ∈ ideal, ∀ d, homogeneousComponent d p ∈ ideal
  relevant : ∃ b, X b ∉ ideal

attribute [instance] ProjVariety.isPrime

namespace ProjVariety

variable {k : Type} [Field k] (V : ProjVariety k)

abbrev FracField : Type := FractionRing (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal)

noncomputable def coord (i : Fin (V.M + 1)) : V.FracField :=
  algebraMap _ V.FracField (Ideal.Quotient.mk V.ideal (X i))

noncomputable def functionField : IntermediateField k V.FracField :=
  IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.coord i / V.coord j}

def IsPoint {F : Type} [Field F] [Algebra k F] (x : Fin (V.M + 1) → F) : Prop :=
  x ≠ 0 ∧ ∀ p ∈ V.ideal, aeval x p = 0

instance [CharZero k] : CharZero V.functionField :=
  charZero_of_injective_algebraMap (algebraMap k V.functionField).injective

end ProjVariety

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

noncomputable def wedgeD (n : ℕ) (z : Fin n → K) : ⋀[K]^n (Ω[K⁄k]) :=
  exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (z i)

variable (K) in
abbrev PluriForm (n m : ℕ) : Type := TensorPower K m (⋀[K]^n (Ω[K⁄k]))

def IsRegularOn (n m : ℕ) (S : Set K) (ω : PluriForm k K n m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ S) ∧
    (∀ a e i, z a e i ∈ S) ∧
      ω = ∑ a, c a • (PiTensorProduct.tprod K fun e => wedgeD k n (z a e) : PluriForm k K n m)

variable (K) in
def HasTrdeg (n : ℕ) : Prop := ∃ s : Fin n → K, IsTranscendenceBasis k s

def IsDivisorial (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) k, P ≠ 0 → O.valuation (aeval z P) = 1

def IndependentRatios (n m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m) : Prop :=
  ω 0 ≠ 0 ∧ ∃ g : Fin n → K, AlgebraicIndependent k g ∧ ∀ i, ω i.succ = g i • ω 0

variable (K) in
def IsGeneralType (n : ℕ) : Prop :=
  HasTrdeg k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m), IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), IsDivisorial k n O → IsRegularOn k n m (O : Set K) (ω i)

end Arithmetic.VojtaInequality.SchemeSetting

noncomputable section

namespace Arithmetic.VojtaInequality.SchemeSetting

open NumberField Module MvPolynomial Arithmetic.VojtaInequality.EffectiveForm

def indeterminateValues {k : Type} [Field k] (V : ProjVariety k) (θ : k) {b : Fin (V.M + 1)}
    (hb : X b ∉ V.ideal) : Option (Fin (V.M + 1)) → V.functionField :=
  fun o => o.elim (algebraMap k _ θ) fun i =>
    ⟨V.coord i / V.coord b, IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩

def BigDivisorial (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) {n : ℕ}
    (t : Fin n → K) (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → PluriForm k K n m := fun i =>
    f i • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD k n t : PluriForm k K n m)
  IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), IsDivisorial k n O → IsRegularOn k n m (O : Set K) (ω i)

end Arithmetic.VojtaInequality.SchemeSetting

end

namespace Arithmetic.DivisorialModels

open NumberField Module MvPolynomial Arithmetic.VojtaInequality
  Arithmetic.VojtaInequality.EffectiveForm Arithmetic.VojtaInequality.SchemeSetting

def OneHypersurface (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVariety k)
    (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal) (n m : ℕ) (T : Fin n → Fin (V.M + 1))
    (f : Fin (n + 1) → V.functionField),
    let w := indeterminateValues V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t →
      (∀ o, AlgOfSize g t (w o)) → (∀ i, QuotOfSize g w (f i)) → BigDivisorial k m t f →
      0 < n →
      ∀ d D : ℕ, ∃ (Ψ : MvPolynomial (Fin (V.M + 1)) ℤ) (e : ℕ), Ψ.IsHomogeneous e ∧
        EffectiveForm.Bounded
          (2 ^ (G g + 3) ^ (g + 2) +
            2 ^ (20 * (d + 1) ^ 2 * (d * G (g + d) * (Nat.log 2 D + 2) + 1))) Ψ ∧
        MvPolynomial.map (Int.castRingHom k) Ψ ∉ V.ideal ∧
        ∀ (F : Type) [Field F] [NumberField F] [Algebra k F],
          finrank ℚ F ≤ d → (discr F).natAbs ≤ D →
            ∀ x : Fin (V.M + 1) → F, V.IsPoint x → aeval x Ψ = 0

end Arithmetic.DivisorialModels

namespace Arithmetic.ProjectiveHeights

open NumberField Module MvPolynomial Arithmetic.VojtaInequality
  Arithmetic.VojtaInequality.EffectiveForm Arithmetic.VojtaInequality.SchemeSetting

def GeneralOver (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVariety k)
    (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal) (n : ℕ) (T : Fin n → Fin (V.M + 1)),
    let w := indeterminateValues V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M ≤ g → AlgebraicIndependent ℚ t →
      (∀ o, AlgOfSize g t (w o)) → IsGeneralType k V.functionField n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F),
        V.IsPoint x →
        x b = 0 ∨ (Exceptional (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def OneHypersurfaceOver (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVariety k)
    (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal) (n : ℕ) (T : Fin n → Fin (V.M + 1)),
    let w := indeterminateValues V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M ≤ g → AlgebraicIndependent ℚ t →
      (∀ o, AlgOfSize g t (w o)) → IsGeneralType k V.functionField n → 0 < n →
      ∀ d D : ℕ, ∃ (Ψ : MvPolynomial (Fin (V.M + 1)) ℤ) (e : ℕ), Ψ.IsHomogeneous e ∧
        EffectiveForm.Bounded
          (2 ^ (G g + 3) ^ (g + 2) +
            2 ^ (20 * (d + 1) ^ 2 * (G (g + d) * (Nat.log 2 D + 2) + 1))) Ψ ∧
        MvPolynomial.map (Int.castRingHom k) Ψ ∉ V.ideal ∧
        ∀ (F : Type) [Field F] [NumberField F] [Algebra k F],
          finrank ℚ F ≤ d → (discr F).natAbs ≤ D →
            ∀ x : Fin (V.M + 1) → F, V.IsPoint x → aeval x Ψ = 0

end Arithmetic.ProjectiveHeights

namespace Arithmetic.VojtaInequality.SchemeSetting

open MvPolynomial Module

def SizedDataExist : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProjVariety k) (n : ℕ),
    IsGeneralType k V.functionField n →
    ∃ (θ : k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal) (m : ℕ) (T : Fin n → Fin (V.M + 1))
      (f : Fin (n + 1) → V.functionField) (g₀ : ℕ), ∀ g, g₀ ≤ g →
      let w := indeterminateValues V θ hb
      let t := fun l => w (some (T l))
      IntermediateField.adjoin ℚ {θ} = ⊤ ∧ V.M + m ≤ g ∧ AlgebraicIndependent ℚ t ∧
        (∀ o, EffectiveForm.AlgOfSize g t (w o)) ∧
        (∀ i, EffectiveForm.QuotOfSize g w (f i)) ∧ BigDivisorial k m t f

end Arithmetic.VojtaInequality.SchemeSetting

def WithForms : Prop := Arithmetic.DivisorialModels.OneHypersurface fun g => ack 17 (g + 5)

def FromEquations : Prop :=
  (Arithmetic.ProjectiveHeights.GeneralOver fun g => ack 19 (g + 6)) ∧
    Arithmetic.ProjectiveHeights.OneHypersurfaceOver fun g => ack 19 (g + 6)

def Statement : Prop :=
  WithForms ∧ FromEquations ∧ Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist

end BombieriLangHypersurface

/-! ## 2. Verbatim Primary-Source Definitions: `BombieriLangConjecture.lean` -/

namespace BombieriLangConjecture

namespace Arithmetic.VojtaInequality.EffectiveForm

open MvPolynomial

def Bounded (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def Exceptional (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded e H ∧ aeval t H = 0

def AlgOfSize (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  Exceptional g fun o : Option τ => o.elim x y

def QuotOfSize (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, Bounded g a ∧ Bounded g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a

end Arithmetic.VojtaInequality.EffectiveForm

namespace Arithmetic.VojtaInequality.SchemeSetting

open MvPolynomial Module NumberField

structure ProjVariety (k : Type) [Field k] where
  M : ℕ
  ideal : Ideal (MvPolynomial (Fin (M + 1)) k)
  [isPrime : ideal.IsPrime]
  homogeneous : ∀ p ∈ ideal, ∀ d, homogeneousComponent d p ∈ ideal
  relevant : ∃ b, X b ∉ ideal

attribute [instance] ProjVariety.isPrime

namespace ProjVariety

variable {k : Type} [Field k] (V : ProjVariety k)

abbrev FracField : Type := FractionRing (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal)

noncomputable def coord (i : Fin (V.M + 1)) : V.FracField :=
  algebraMap _ V.FracField (Ideal.Quotient.mk V.ideal (X i))

noncomputable def functionField : IntermediateField k V.FracField :=
  IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.coord i / V.coord j}

def IsPoint {F : Type} [Field F] [Algebra k F] (x : Fin (V.M + 1) → F) : Prop :=
  x ≠ 0 ∧ ∀ p ∈ V.ideal, aeval x p = 0

def PointsNotDense (F : Type) [Field F] [Algebra k F] : Prop :=
  ∃ (G : MvPolynomial (Fin (V.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ G ∉ V.ideal ∧
    ∀ x : Fin (V.M + 1) → F, V.IsPoint x → aeval x G = 0

instance [CharZero k] : CharZero V.functionField :=
  charZero_of_injective_algebraMap (algebraMap k V.functionField).injective

end ProjVariety

structure Model (k K : Type) [Field k] [Field K] [Algebra k K] where
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  adjoin_x : IntermediateField.adjoin k (Set.range x) = ⊤

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

noncomputable def wedgeD (n : ℕ) (z : Fin n → K) : ⋀[K]^n (Ω[K⁄k]) :=
  exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (z i)

variable (K) in
abbrev PluriForm (n m : ℕ) : Type := TensorPower K m (⋀[K]^n (Ω[K⁄k]))

def IsRegularOn (n m : ℕ) (S : Set K) (ω : PluriForm k K n m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ S) ∧
    (∀ a e i, z a e i ∈ S) ∧
      ω = ∑ a, c a • (PiTensorProduct.tprod K fun e => wedgeD k n (z a e) : PluriForm k K n m)

variable (K) in
def HasTrdeg (n : ℕ) : Prop := ∃ s : Fin n → K, IsTranscendenceBasis k s

def IsDivisorial (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) k, P ≠ 0 → O.valuation (aeval z P) = 1

def IndependentRatios (n m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m) : Prop :=
  ω 0 ≠ 0 ∧ ∃ g : Fin n → K, AlgebraicIndependent k g ∧ ∀ i, ω i.succ = g i • ω 0

variable (K) in
def IsGeneralType (n : ℕ) : Prop :=
  HasTrdeg k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m), IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), IsDivisorial k n O → IsRegularOn k n m (O : Set K) (ω i)

def BombieriLang : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProjVariety k) (n : ℕ), 0 < n →
    IsGeneralType k V.functionField n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.PointsNotDense F

noncomputable def indeterminateValues {k : Type} [Field k] (V : ProjVariety k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) : Option (Fin (V.M + 1)) → V.functionField :=
  fun o => o.elim (algebraMap k _ θ) fun i =>
    ⟨V.coord i / V.coord b, IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩

def BigDivisorial (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) {n : ℕ}
    (t : Fin n → K) (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → PluriForm k K n m := fun i =>
    f i • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD k n t : PluriForm k K n m)
  IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), IsDivisorial k n O → IsRegularOn k n m (O : Set K) (ω i)

def BombieriLangWith (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVariety k)
    (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal) (n m : ℕ) (T : Fin n → Fin (V.M + 1))
    (f : Fin (n + 1) → V.functionField),
    let w := indeterminateValues V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t →
      (∀ o, EffectiveForm.AlgOfSize g t (w o)) → (∀ i, EffectiveForm.QuotOfSize g w (f i)) →
      BigDivisorial k m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F),
        V.IsPoint x → x b ≠ 0 →
        (EffectiveForm.Exceptional (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end Arithmetic.VojtaInequality.SchemeSetting

noncomputable section

open MvPolynomial Arithmetic.VojtaInequality.SchemeSetting

namespace Arithmetic.Special

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def IsPointOf (Y : Model k K) {F : Type} [Field F] [Algebra k F] (y : Fin (Y.M + 1) → F) : Prop :=
  y ≠ 0 ∧ ∀ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ),
    G.IsHomogeneous e → aeval Y.x G = 0 → aeval y G = 0

end Arithmetic.Special

namespace Arithmetic.Hyperbolic

def HyperbolicFinite : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] [Algebra k ℂ] (N : ℕ)
    (G : Set (MvPolynomial (Fin N) k)), (∀ g ∈ G, ∃ e, g.IsHomogeneous e) →
    (∀ f : ℂ → Fin N → ℂ, Differentiable ℂ f → (∀ z, f z ≠ 0 ∧ ∀ g ∈ G, aeval (f z) g = 0) →
      ∀ z w i j, f z i * f w j = f z j * f w i) →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F],
      {x : Projectivization F (Fin N → F) | ∀ g ∈ G, aeval x.rep g = 0}.Finite

end Arithmetic.Hyperbolic

namespace Arithmetic.Hyperbolic.Log

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n N s : ℕ}

def OffBoundary (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K)
    (O : ValuationSubring K) : Prop :=
  ∀ b, x b ≠ 0 → (∀ i, x i / x b ∈ O) → ∃ l, 1 ≤ O.valuation (aeval x (g l) / x b ^ d)

def IsLogOn (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K)
    (O : ValuationSubring K) {p m : ℕ} (ω : PluriForm k K p m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧
    (∀ a e i, z a e i ≠ 0 ∧ (OffBoundary g d x O → O.valuation (z a e i) = 1)) ∧
    ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) •
      (PiTensorProduct.tprod K fun e => wedgeD k p (z a e) : PluriForm k K p m)

def IsLogGeneralType (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (n : ℕ) :
    Prop :=
  HasTrdeg k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m),
    IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → IsLogOn g d x O (ω i)

def LangVojtaGenerated : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : Model k K)
    (n s d : ℕ) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k),
    0 < n → (⊤ : IntermediateField ℚ k).FG →
    (∀ l, (g l).IsHomogeneous d) → (∃ l, aeval Y.x (g l) ≠ 0) → IsLogGeneralType g d Y.x n →
      ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
        ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
          {y : Projectivization F (Fin (Y.M + 1) → F) | Special.IsPointOf Y y.rep ∧
            aeval y.rep G ≠ 0 ∧
            ∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → OffBoundary g d y.rep O}.Finite

end Arithmetic.Hyperbolic.Log

end

def BombieriLangBound : Prop :=
  Arithmetic.VojtaInequality.SchemeSetting.BombieriLang ∧
    Arithmetic.VojtaInequality.SchemeSetting.BombieriLangWith fun g => ack 17 (g + 5)

def LangVojtaFiniteness : Prop :=
  Arithmetic.Hyperbolic.Log.LangVojtaGenerated ∧ Arithmetic.Hyperbolic.HyperbolicFinite

def Statement : Prop :=
  BombieriLangBound ∧ LangVojtaFiniteness

end BombieriLangConjecture

/-! ## 3. Cross-File Deductions Between `BombieriLangHypersurface` and `BombieriLangConjecture` -/

section BombieriLangCrossDeductions

open MvPolynomial

/-- `HasTrdeg k K n` combined with `BigDivisorial k m t f` yields `IsGeneralType k K n`. -/
theorem bigDivisorial_implies_isGeneralType_of_hasTrdeg
    {k K : Type} [Field k] [Field K] [Algebra k K] {n m : ℕ}
    {t : Fin n → K} {f : Fin (n + 1) → K}
    (hTr : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg k K n)
    (hBig : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial k m t f) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType k K n :=
  ⟨hTr, m, _, hBig.1, hBig.2⟩

private def toHypersurfaceProjVariety {k : Type} [Field k]
    (V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) :
    BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

private lemma isGeneralType_to_hypersurface {k : Type} [Field k]
    (V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) (n : ℕ)
    (hGT : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType
      k V.functionField n) :
    BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType
      k (toHypersurfaceProjVariety V).functionField n := by
  rcases hGT with ⟨⟨s, hs⟩, m, ω, ⟨hω0, g, hgInd, hgEq⟩, hReg⟩
  refine ⟨⟨s, hs⟩, m, ω, ⟨hω0, g, hgInd, hgEq⟩, fun i O hDiv => ?_⟩
  rcases hDiv with ⟨hAlg, hNeTop, z, hzO, hzVal⟩
  rcases hReg i O ⟨hAlg, hNeTop, z, hzO, hzVal⟩ with ⟨t, c, u, hc, hu, hEq⟩
  exact ⟨t, c, u, hc, hu, hEq⟩

private lemma isHomogeneous_map_ringHom {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {Ψ : MvPolynomial σ R} {e : ℕ} (hHom : Ψ.IsHomogeneous e) :
    (MvPolynomial.map φ Ψ).IsHomogeneous e := by
  intro d hd
  rw [MvPolynomial.coeff_map] at hd
  exact hHom (fun h0 => hd (by rw [h0, map_zero]))

private lemma aeval_map_intCast_eq_zero {σ k F : Type*} [Field k] [Field F] [Algebra k F]
    (x : σ → F) (Ψ : MvPolynomial σ ℤ) (hZero : MvPolynomial.aeval x Ψ = 0) :
    MvPolynomial.aeval x (MvPolynomial.map (Int.castRingHom k) Ψ) = 0 := by
  change MvPolynomial.eval₂ (algebraMap k F) x (MvPolynomial.map (Int.castRingHom k) Ψ) = 0
  rw [MvPolynomial.eval₂_map]
  have hHomEq : (algebraMap k F).comp (Int.castRingHom k) = algebraMap ℤ F :=
    RingHom.ext_int _ _
  rw [hHomEq]
  exact hZero

/-- For **every** growth schedule `G : ℕ → ℕ`, `OneHypersurface G` combined with `SizedDataExist`
unconditionally implies the qualitative Bombieri–Lang conjecture `BombieriLang`. -/
theorem oneHypersurface_and_sizedDataExist_imply_bombieriLang (G : ℕ → ℕ)
    (hOne : BombieriLangHypersurface.Arithmetic.DivisorialModels.OneHypersurface G)
    (hSized : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang := by
  intro k _ _ V n hn hGT F _ _ _
  let V' := toHypersurfaceProjVariety V
  have hGT' := isGeneralType_to_hypersurface V n hGT
  obtain ⟨θ, b, hb, m, T, f, g₀, hData⟩ := hSized k V' n hGT'
  obtain ⟨hθ, hMm, htInd, hAlg, hQuot, hBig⟩ := hData g₀ le_rfl
  obtain ⟨Ψ, e, hΨHom, _, hΨNotMem, hΨVanish⟩ :=
    hOne g₀ k θ V' b hb n m T f hθ hMm htInd hAlg hQuot hBig hn
      (Module.finrank ℚ F) (NumberField.discr F).natAbs
  refine ⟨MvPolynomial.map (Int.castRingHom k) Ψ, e,
    isHomogeneous_map_ringHom (Int.castRingHom k) hΨHom, hΨNotMem, ?_⟩
  intro x hx
  exact aeval_map_intCast_eq_zero x Ψ (hΨVanish F le_rfl le_rfl x hx)

/-- For **every** growth schedule `G : ℕ → ℕ`, `OneHypersurfaceOver G` combined with
`SizedDataExist` also unconditionally implies `BombieriLang`. -/
theorem oneHypersurfaceOver_and_sizedDataExist_imply_bombieriLang (G : ℕ → ℕ)
    (hOneOver : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.OneHypersurfaceOver G)
    (hSized : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang := by
  intro k _ _ V n hn hGT F _ _ _
  let V' := toHypersurfaceProjVariety V
  have hGT' := isGeneralType_to_hypersurface V n hGT
  obtain ⟨θ, b, hb, m, T, _, g₀, hData⟩ := hSized k V' n hGT'
  obtain ⟨hθ, hMm, htInd, hAlg, _, _⟩ := hData g₀ le_rfl
  have hMg : V'.M ≤ g₀ := le_trans (Nat.le_add_right V'.M m) hMm
  obtain ⟨Ψ, e, hΨHom, _, hΨNotMem, hΨVanish⟩ :=
    hOneOver g₀ k θ V' b hb n T hθ hMg htInd hAlg hGT' hn
      (Module.finrank ℚ F) (NumberField.discr F).natAbs
  refine ⟨MvPolynomial.map (Int.castRingHom k) Ψ, e,
    isHomogeneous_map_ringHom (Int.castRingHom k) hΨHom, hΨNotMem, ?_⟩
  intro x hx
  exact aeval_map_intCast_eq_zero x Ψ (hΨVanish F le_rfl le_rfl x hx)

/-- Full cross-file deduction: `BombieriLangHypersurface.Statement` unconditionally implies
`BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang`. -/
theorem bombieriLangHypersurfaceStatement_implies_bombieriLang
    (h : BombieriLangHypersurface.Statement) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang :=
  oneHypersurface_and_sizedDataExist_imply_bombieriLang _ h.1 h.2.2

end BombieriLangCrossDeductions

/-! ## 4. Verbatim Primary-Source Definitions: `UniformBombieriLang.lean` -/

namespace UniformBombieriLang

noncomputable section

namespace DynamicalSetting

open MvPolynomial

variable {k : Type} [Field k] {ι : Type}

def Closed (U Z : Set (ι → k)) : Prop :=
  ∃ T : Set (MvPolynomial ι k), Z = {x ∈ U | ∀ A ∈ T, eval x A = 0}

def Irred (U Z : Set (ι → k)) : Prop :=
  Closed U Z ∧ Z.Nonempty ∧ ∀ A B : MvPolynomial ι k,
    (∀ x ∈ Z, eval x (A * B) = 0) →
      (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0

end DynamicalSetting

namespace BirationalTypes

open MvPolynomial

variable (k K : Type) [Field k] [Field K] [Algebra k K]

variable {k K} in
def Regular {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j => D i (u j)).det ^ m

def GeneralType : Prop := (⊤ : IntermediateField k K).FG ∧
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K),
    IsTranscendenceBasis k z ∧ (Matrix.of fun i j => D i (z j)) = 1 ∧
      0 < m ∧ g ≠ 0 ∧ Regular D m g ∧ ∀ i, Regular D m (g * z i)

end BirationalTypes

namespace UniformBounds.GeneralPosition

open MvPolynomial IntermediateField BirationalTypes

variable {k : Type} [Field k] {N : ℕ}

def CutOutInWeight (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin N) k),
    (∀ A ∈ T, A.totalDegree ≤ δ) ∧ X = {x | ∀ A ∈ T, eval x A = 0}

def Dominates (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L)
    (a : Fin δ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k)
    (W : IntermediateField k L),
    (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧
    (∀ i, (a i).totalDegree ≤ δ) ∧ b.totalDegree ≤ δ ∧
    W = adjoin k (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧
    W ≠ ⊥ ∧ GeneralType k W

def points (K : Set k) (X : Set (Fin N → k)) : Set (Fin N → k) := {x ∈ X | ∀ i, x i ∈ K}

end UniformBounds.GeneralPosition

end

namespace UniformPoints.PointBounds

open MvPolynomial IntermediateField DynamicalSetting BirationalTypes
  UniformBounds.GeneralPosition Set

def Uniformly (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ), N ≤ σ →
    ∀ t : Set k, AlgebraicIndepOn ℚ id t →
      ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ σ →
        ∀ X : Set (Fin N → k), CutOutInWeight σ X → p (ack 23 (σ + 1)) (K : Set k) X

def Uniform : Prop := Uniformly fun B K X =>
  (∃ e, Dominates e X) →
    ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ points K X, eval x P = 0

def Lang : Prop := Uniformly fun B K X =>
  ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points K X ⊆ ⋃₀ 𝒵 ∧
    ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight B Z ∧ ∀ e, ¬ Dominates e Z

def Count : Prop := Uniformly fun {k _ N} B K X =>
  (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
    (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → GeneralType k (adjoin k (range ξ))) →
  (points K X).encard ≤ B

end UniformPoints.PointBounds

def Statement : Prop :=
  UniformPoints.PointBounds.Uniform ∧
  UniformPoints.PointBounds.Lang ∧
  UniformPoints.PointBounds.Count

end UniformBombieriLang

/-! ## 5. Zero-Dimensional `GeneralType`, Singleton `Dominates` Obstruction, and `Count` → `Lang` -/

section UniformBombieriLangStructure

open MvPolynomial UniformBombieriLang
open UniformBombieriLang.DynamicalSetting
open UniformBombieriLang.BirationalTypes
open UniformBombieriLang.UniformBounds.GeneralPosition
open UniformBombieriLang.UniformPoints.PointBounds

/-- At dimension `n = 0`, `Regular Fin.elim0 1 (1 : K)` holds unconditionally for every field
extension `K / k`. -/
theorem regular_zero_dim (k K : Type) [Field k] [Field K] [Algebra k K] :
    Regular (Fin.elim0 : Fin 0 → Derivation k K K) 1 (1 : K) := by
  intro O _ _
  refine ⟨(1 : O), Fin.elim0, ?_⟩
  simp

private lemma isTranscendenceBasis_finZero_of_isAlgebraic
    (k K : Type) [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] :
    IsTranscendenceBasis k (Fin.elim0 : Fin 0 → K) := by
  refine ⟨?_, ?_⟩
  · rw [algebraicIndependent_iff]
    intro p hp
    ext d
    have hd : d = 0 := Subsingleton.elim d 0
    subst hd
    have hpEq : p = MvPolynomial.C (p.coeff 0) := by
      ext d'
      have hd' : d' = 0 := Subsingleton.elim d' 0
      subst hd'
      simp
    rw [hpEq, MvPolynomial.aeval_C] at hp
    simpa using (algebraMap k K).injective (by simpa using hp)
  · intro s hInd _
    ext y
    simp only [Set.range_eq_empty, Set.mem_empty_iff_false, false_iff]
    intro hy
    obtain ⟨p, hpNe, hpEval⟩ := Algebra.IsAlgebraic.isAlgebraic (R := k) y
    let φ : Polynomial k →ₐ[k] MvPolynomial s k :=
      Polynomial.aeval (MvPolynomial.X (⟨y, hy⟩ : s))
    have hCompEval :
        ((MvPolynomial.aeval fun z : s => (z : K)).comp φ) = Polynomial.aeval y := by
      apply Polynomial.algHom_ext
      simp [φ]
    have hZeroMv : MvPolynomial.aeval (fun z : s => (z : K)) (φ p) = 0 := by
      change ((MvPolynomial.aeval fun z : s => (z : K)).comp φ) p = 0
      rw [hCompEval]
      exact hpEval
    have hφZero : φ p = 0 := (algebraicIndependent_iff.mp hInd) (φ p) hZeroMv
    have hRetract :
        ((MvPolynomial.aeval fun _ : s => (Polynomial.X : Polynomial k)).comp φ) =
          AlgHom.id k (Polynomial k) := by
      apply Polynomial.algHom_ext
      simp [φ]
    have hpZero : p = 0 := by
      calc p
        _ = (AlgHom.id k (Polynomial k)) p := rfl
        _ = ((MvPolynomial.aeval fun _ : s => (Polynomial.X : Polynomial k)).comp φ) p := by
              rw [hRetract]
        _ = (MvPolynomial.aeval fun _ : s => (Polynomial.X : Polynomial k)) (φ p) := rfl
        _ = 0 := by rw [hφZero, map_zero]
    exact hpNe hpZero

/-- Every finitely generated algebraic field extension `K / k` satisfies
`UniformBombieriLang.BirationalTypes.GeneralType k K` (via dimension `n = 0`). -/
theorem generalType_of_fg_algebraic (k K : Type) [Field k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] (hFG : (⊤ : IntermediateField k K).FG) :
    GeneralType k K := by
  refine ⟨hFG, 0, Fin.elim0, Fin.elim0, 1, 1,
    isTranscendenceBasis_finZero_of_isAlgebraic k K, ?_, Nat.zero_lt_one, one_ne_zero,
    regular_zero_dim k K, fun i => Fin.elim0 i⟩
  exact Subsingleton.elim _ _

/-- Every field `k` satisfies `GeneralType k k` over itself. -/
theorem generalType_self (k : Type) [Field k] : GeneralType k k := by
  refine generalType_of_fg_algebraic k k ⟨∅, ?_⟩
  ext x
  simp only [IntermediateField.mem_top, iff_true]
  exact (IntermediateField.algebraMap_mem _ x)

/-- The empty set `∅ ⊆ k^N` never satisfies `Dominates δ ∅` over any field `k`. -/
theorem not_dominates_empty {k : Type} [Field k] {N : ℕ} (δ : ℕ) :
    ¬ Dominates δ (∅ : Set (Fin N → k)) := by
  rintro ⟨L, iFL, iAkL, ξ, _, _, _, hIff, _, _, _, _, _⟩
  let _ : Field L := iFL
  let _ : Algebra k L := iAkL
  have h1 : MvPolynomial.aeval ξ (1 : MvPolynomial (Fin N) k) = 0 :=
    (hIff 1).mpr (fun _ hx => False.elim hx)
  rw [map_one] at h1
  exact one_ne_zero h1

/-- **Universal Singleton Obstruction to `Dominates`**:
Over **every** field `k`, no singleton `{x₀} ⊆ k^N` satisfies `Dominates δ {x₀}`, because any
generic tuple `ξ : Fin N → L` with the same vanishing ideal as `{x₀}` equals `algebraMap k L ∘ x₀`,
forcing the rational image field `W` to collapse to `⊥ : IntermediateField k L`. -/
theorem not_dominates_singleton {k : Type} [Field k] {N : ℕ} (δ : ℕ) (x₀ : Fin N → k) :
    ¬ Dominates δ ({x₀} : Set (Fin N → k)) := by
  rintro ⟨L, iFL, iAkL, ξ, a, b, W, hIff, _, _, hW_eq, hW_ne, _⟩
  let _ : Field L := iFL
  let _ : Algebra k L := iAkL
  have hξ : ξ = fun j => algebraMap k L (x₀ j) := by
    ext j
    let Pj : MvPolynomial (Fin N) k := MvPolynomial.X j - MvPolynomial.C (x₀ j)
    have hVanish : ∀ x ∈ ({x₀} : Set (Fin N → k)), MvPolynomial.eval x Pj = 0 := by
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      simp [Pj]
    have hAeval : MvPolynomial.aeval ξ Pj = 0 := (hIff Pj).mpr hVanish
    simp only [Pj, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at hAeval
    exact sub_eq_zero.mp hAeval
  have hEvalEq : ∀ Q : MvPolynomial (Fin N) k,
      MvPolynomial.aeval ξ Q = algebraMap k L (MvPolynomial.eval x₀ Q) := by
    intro Q
    rw [hξ]
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p j ih => simp [map_mul, ih]
  have hW_bot : W = ⊥ := by
    apply le_bot_iff.mp
    rw [hW_eq, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [hEvalEq (a i), hEvalEq b, ← map_div₀]
    exact IntermediateField.algebraMap_mem ⊥ _
  exact hW_ne hW_bot

/-- Every singleton `{x₀}` with `x₀ ∈ X` is Zariski-irreducible in `X` (`Irred X {x₀}`). -/
theorem irred_singleton_of_mem {k : Type} [Field k] {N : ℕ} {X : Set (Fin N → k)}
    {x₀ : Fin N → k} (hx₀ : x₀ ∈ X) : Irred X {x₀} := by
  refine ⟨?_, Set.singleton_nonempty x₀, ?_⟩
  · refine ⟨Set.range (fun j : Fin N => MvPolynomial.X j - MvPolynomial.C (x₀ j)), ?_⟩
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_sep_iff, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff]
    constructor
    · rintro rfl
      exact ⟨hx₀, fun j => by simp⟩
    · rintro ⟨_, hEq⟩
      ext j
      have hj := hEq j
      simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at hj
      exact sub_eq_zero.mp hj
  · intro A B hAB
    have hMul : MvPolynomial.eval x₀ A * MvPolynomial.eval x₀ B = 0 := by
      simpa [map_mul] using hAB x₀ (Set.mem_singleton x₀)
    rcases mul_eq_zero.mp hMul with hA | hB
    · left
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact hA
    · right
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact hB

/-- For every `B ≥ 1`, every singleton `{x₀} ⊆ k^N` satisfies `CutOutInWeight B {x₀}` via linear
equations `X j - C (x₀ j)`. -/
theorem cutOutInWeight_singleton {k : Type} [Field k] {N B : ℕ} (hB : 1 ≤ B) (x₀ : Fin N → k) :
    CutOutInWeight B ({x₀} : Set (Fin N → k)) := by
  refine ⟨Set.range (fun j : Fin N => MvPolynomial.X j - MvPolynomial.C (x₀ j)), ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    have hDegSub :
        (MvPolynomial.X j - MvPolynomial.C (x₀ j)).totalDegree ≤
          max (MvPolynomial.X (R := k) j).totalDegree
            (MvPolynomial.C (σ := Fin N) (x₀ j)).totalDegree :=
      MvPolynomial.totalDegree_sub _ _
    have hMaxLe :
        max (MvPolynomial.X (R := k) j).totalDegree
          (MvPolynomial.C (σ := Fin N) (x₀ j)).totalDegree ≤ 1 := by
      simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
    exact le_trans (le_trans hDegSub hMaxLe) hB
  · ext x
    simp only [Set.mem_singleton_iff, Set.mem_ofPred, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff]
    constructor
    · rintro rfl j
      simp
    · intro hEq
      ext j
      have hj := hEq j
      simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at hj
      exact sub_eq_zero.mp hj

/-- **Finite-Point Reduction for `UniformBombieriLang.UniformPoints.PointBounds.Lang`**:
Whenever `1 ≤ B` and `(points K X).encard ≤ B`, decomposing `points K X` into singletons
`𝒵 = (fun x₀ => {x₀}) '' (points K X)` unconditionally satisfies all clauses of `Lang` at
`(B, K, X)`. -/
theorem lang_decomposition_of_points_encard_le {k : Type} [Field k] {N B : ℕ} (hB : 1 ≤ B)
    (K : Set k) (X : Set (Fin N → k)) (hCard : (points K X).encard ≤ B) :
    ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ B ∧ points K X ⊆ ⋃₀ 𝒵 ∧
      ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight B Z ∧ ∀ e, ¬ Dominates e Z := by
  refine ⟨(fun x₀ : Fin N → k => ({x₀} : Set (Fin N → k))) '' points K X, ?_, ?_, ?_⟩
  · exact le_trans (Set.encard_image_le _ _) hCard
  · intro x hx
    exact Set.mem_sUnion.mpr ⟨{x}, ⟨x, hx, rfl⟩, Set.mem_singleton x⟩
  · rintro _ ⟨x₀, hx₀, rfl⟩
    exact ⟨irred_singleton_of_mem hx₀.1, cutOutInWeight_singleton hB x₀,
      fun e => not_dominates_singleton e x₀⟩

/-- `Count` unconditionally implies the `Lang` decomposition on every variety `X` satisfying the
generic-point `GeneralType` hypothesis of `Count`. -/
theorem count_implies_lang_on_generalType_varieties
    (hCount : Count)
    (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ) (hN : N ≤ σ)
    (t : Set k) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k)
    (hRank : Module.rank (IntermediateField.adjoin ℚ t) K ≤ σ)
    (X : Set (Fin N → k)) (hCut : CutOutInWeight σ X)
    (hGen : ∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
      (∀ P, (∀ x ∈ X, MvPolynomial.eval x P = 0) → MvPolynomial.aeval ξ P = 0) →
        GeneralType k (IntermediateField.adjoin k (Set.range ξ))) :
    ∃ 𝒵 : Set (Set (Fin N → k)),
      𝒵.encard ≤ ack 23 (σ + 1) ∧ points (K : Set k) X ⊆ ⋃₀ 𝒵 ∧
      ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight (ack 23 (σ + 1)) Z ∧ ∀ e, ¬ Dominates e Z := by
  have hB : 1 ≤ ack 23 (σ + 1) := Nat.succ_le_of_lt (ack_pos 23 (σ + 1))
  exact lang_decomposition_of_points_encard_le hB (K : Set k) X
    (hCount k σ N hN t ht K hRank X hCut hGen)

end UniformBombieriLangStructure

end TruthMines.FaltingsCosetsAndBombieriLang
