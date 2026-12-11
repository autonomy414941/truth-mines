/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.LinearCombination

/-!
# Hypersurface-to-Bombieri–Lang Deductions, Dimension-`0` Necessity, and All-Weight Genus-`0` Obstruction

This module formalizes and analyzes the projective-variety, divisorial-valuation, and pluricanonical
differential architecture across Levent Alpöge's December 7, 2026 `BombieriLangConjecture.lean`
(lines 10–145) and `BombieriLangHypersurface.lean` (lines 10–192):

1. **Two Independent Non-Weakening Deductions of `BombieriLangConjecture.BombieriLang` from
   `BombieriLangHypersurface` (`sizedDataExist_and_oneHypersurface_imp_bombieriLang`,
   `sizedDataExist_and_oneHypersurfaceOver_imp_bombieriLang`)**:
   For **every** growth function `G : ℕ → ℕ`, combining `AlpogeSizedDataExist` with either
   `AlpogeOneHypersurface G` (`BombieriLangHypersurface.WithForms`) or
   `AlpogeOneHypersurfaceOver G` (`BombieriLangHypersurface.FromEquations.2`) unconditionally
   implies `AlpogeBombieriLang` (`BombieriLangConjecture.BombieriLang`).
2. **Exact Dimension-`1` Divisorial Characterization & `BigDivisorial` $\implies$ `IsGeneralType`
   (`alpogeIsDivisorial_one_iff`, `alpogeBigDivisorial_imp_isGeneralType`)**:
   In curve dimension `n = 1`, `AlpogeIsDivisorial k 1 O` simplifies unconditionally to
   `(∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤` (every nontrivial geometric valuation subring of
   `K / k`), and `AlpogeHasTrdeg k K n → AlpogeBigDivisorial k m t f → AlpogeIsGeneralType k K n`.
3. **Sharp Dimension-`0` Point Counterexample Demonstrating Necessity of `0 < n` in `BombieriLang`
   (`projPointVariety_isGeneralType_zero_and_not_pointsNotDense`)**:
   On `projPointVariety k` (`ℙ⁰_k`, `M = 0`, `ideal = ⊥` in `MvPolynomial (Fin 1) k`),
   `AlpogeIsGeneralType k (projPointVariety k).functionField 0` **holds** (because every valuation
   subring containing `k` equals `⊤`, making `AlpogeIsDivisorial k 0 O` vacuous, while `PluriForm`
   at `n = 0, m = 0` has nonzero generator `tprod Fin.elim0`), whereas
   `(projPointVariety k).PointsNotDense F` **fails** for every field extension `F / k`. Thus
   omitting `0 < n` from `AlpogeBombieriLang` renders the conjecture false.
4. **All-Weight (`∀ m : ℕ`) Genus-`0` Obstruction to `AlpogeBigDivisorial` on `RatFunc ℚ`
   (`not_alpogeBigDivisorial_ratFunc_all_weights`)**:
   Contraction of `PluriForm ℚ (RatFunc ℚ) 1 m` against `d/dX` across all finite places
   `v : HeightOneSpectrum ℚ[X]` forces any `BigDivisorial` multiplier tuple `f : Fin 2 → RatFunc ℚ`
   to lie in `ℚ[X]`, while contraction against `-X² d/dX` at the place at infinity
   `RatFunc.inftyValuation ℚ` forces `2 * m + deg(f 0) ≤ 0` (ruling out every weight `m ≥ 1`) and
   forces `f 0, f 1 ∈ ℚ` at `m = 0` (contradicting `AlgebraicIndependent ℚ ![f 1 / f 0]`).
-/

set_option autoImplicit false

namespace TruthMines.BombieriLangBrodyAndHypersurfaceReductions

open scoped BigOperators Classical NumberField Polynomial WithZero
open IsDedekindDomain Module MvPolynomial NumberField

/-! ## 1. Verbatim `BombieriLangConjecture` & `BombieriLangHypersurface` definitions -/

/-- Verbatim `EffectiveForm.Bounded` (`BombieriLangConjecture.lean` line 12). -/
def AlpogeBounded (g : ℕ) {σ : Type*} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

/-- Verbatim `EffectiveForm.Exceptional` (`BombieriLangConjecture.lean` line 15). -/
def AlpogeExceptional (e : ℕ) {σ F : Type*} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ AlpogeBounded e H ∧ MvPolynomial.aeval t H = 0

/-- Verbatim `EffectiveForm.AlgOfSize` (`BombieriLangConjecture.lean` line 18). -/
def AlpogeAlgOfSize (g : ℕ) {τ K : Type*} [CommRing K] (y : τ → K) (x : K) : Prop :=
  AlpogeExceptional g fun o : Option τ => o.elim x y

/-- Verbatim `EffectiveForm.QuotOfSize` (`BombieriLangConjecture.lean` line 21). -/
def AlpogeQuotOfSize (g : ℕ) {τ K : Type*} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, AlpogeBounded g a ∧ AlpogeBounded g b ∧
    MvPolynomial.aeval w b ≠ 0 ∧ MvPolynomial.aeval w b * x = MvPolynomial.aeval w a

/-- Verbatim `SchemeSetting.ProjVariety` (`BombieriLangConjecture.lean` line 29). -/
structure AlpogeProjVariety (k : Type*) [Field k] where
  M : ℕ
  ideal : Ideal (MvPolynomial (Fin (M + 1)) k)
  [isPrime : ideal.IsPrime]
  homogeneous : ∀ p ∈ ideal, ∀ d, MvPolynomial.homogeneousComponent d p ∈ ideal
  relevant : ∃ b, MvPolynomial.X b ∉ ideal

attribute [instance] AlpogeProjVariety.isPrime

namespace AlpogeProjVariety

variable {k : Type*} [Field k] (V : AlpogeProjVariety k)

/-- Verbatim `ProjVariety.FracField` (line 41). -/
abbrev FracField : Type _ :=
  FractionRing (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal)

/-- Verbatim `ProjVariety.coord` (line 43). -/
noncomputable def coord (i : Fin (V.M + 1)) : V.FracField :=
  algebraMap _ V.FracField (Ideal.Quotient.mk V.ideal (MvPolynomial.X i))

/-- Verbatim `ProjVariety.functionField` (line 46). -/
noncomputable def functionField : IntermediateField k V.FracField :=
  IntermediateField.adjoin k
    {y | ∃ i j, MvPolynomial.X j ∉ V.ideal ∧ y = V.coord i / V.coord j}

/-- Verbatim `ProjVariety.IsPoint` (line 49). -/
def IsPoint {F : Type*} [Field F] [Algebra k F] (x : Fin (V.M + 1) → F) : Prop :=
  x ≠ 0 ∧ ∀ p ∈ V.ideal, MvPolynomial.aeval x p = 0

/-- Verbatim `ProjVariety.PointsNotDense` (line 52). -/
def PointsNotDense (F : Type*) [Field F] [Algebra k F] : Prop :=
  ∃ (G : MvPolynomial (Fin (V.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ G ∉ V.ideal ∧
    ∀ x : Fin (V.M + 1) → F, V.IsPoint x → MvPolynomial.aeval x G = 0

/-- Verbatim `SchemeSetting.indeterminateValues` (line 111). -/
noncomputable def indeterminateValues (θ : k) {b : Fin (V.M + 1)}
    (hb : MvPolynomial.X b ∉ V.ideal) :
    Option (Fin (V.M + 1)) → V.functionField :=
  fun o => o.elim (algebraMap k _ θ) fun i =>
    ⟨V.coord i / V.coord b, IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩

end AlpogeProjVariety

/-- Verbatim `SchemeSetting.wedgeD` (line 72). -/
noncomputable def alpogeWedgeD (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]
    (n : ℕ) (z : Fin n → K) : ⋀[K]^n (Ω[K⁄k]) :=
  exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (z i)

/-- Verbatim `SchemeSetting.PluriForm` (line 76). -/
abbrev AlpogePluriForm (k K : Type*) [Field k] [Field K] [Algebra k K] (n m : ℕ) : Type _ :=
  TensorPower K m (⋀[K]^n (Ω[K⁄k]))

/-- Verbatim `SchemeSetting.IsRegularOn` (line 78). -/
def AlpogeIsRegularOn (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]
    (n m : ℕ) (S : Set K) (ω : AlpogePluriForm k K n m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ S) ∧
    (∀ a e i, z a e i ∈ S) ∧
      ω = ∑ a, c a •
        (PiTensorProduct.tprod K (fun e => alpogeWedgeD k n (z a e)) : AlpogePluriForm k K n m)

/-- Verbatim `SchemeSetting.HasTrdeg` (line 84). -/
def AlpogeHasTrdeg (k K : Type*) [Field k] [Field K] [Algebra k K] (n : ℕ) : Prop :=
  ∃ s : Fin n → K, IsTranscendenceBasis k s

/-- Verbatim `SchemeSetting.IsDivisorial` (line 86). -/
def AlpogeIsDivisorial (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]
    (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) k, P ≠ 0 → O.valuation (MvPolynomial.aeval z P) = 1

/-- Verbatim `SchemeSetting.IndependentRatios` (line 90). -/
def AlpogeIndependentRatios (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]
    (n m : ℕ) (ω : Fin (n + 1) → AlpogePluriForm k K n m) : Prop :=
  ω 0 ≠ 0 ∧ ∃ g : Fin n → K, AlgebraicIndependent k g ∧ ∀ i, ω i.succ = g i • ω 0

/-- Verbatim `SchemeSetting.IsGeneralType` (line 94). -/
def AlpogeIsGeneralType (k K : Type*) [Field k] [Field K] [Algebra k K] (n : ℕ) : Prop :=
  AlpogeHasTrdeg k K n ∧
    ∃ (m : ℕ) (ω : Fin (n + 1) → AlpogePluriForm k K n m),
      AlpogeIndependentRatios k n m ω ∧
      ∀ i (O : ValuationSubring K),
        AlpogeIsDivisorial k n O → AlpogeIsRegularOn k n m (O : Set K) (ω i)

/-- Verbatim `SchemeSetting.BigDivisorial` (`BombieriLangConjecture.lean` line 121). -/
def AlpogeBigDivisorial (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]
    (m : ℕ) {n : ℕ} (t : Fin n → K) (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → AlpogePluriForm k K n m := fun i =>
    f i • (PiTensorProduct.tprod K (fun _ : Fin m => alpogeWedgeD k n t) : AlpogePluriForm k K n m)
  AlpogeIndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K),
      AlpogeIsDivisorial k n O → AlpogeIsRegularOn k n m (O : Set K) (ω i)

/-- Verbatim `SchemeSetting.BombieriLang` (`BombieriLangConjecture.lean` line 102). -/
def AlpogeBombieriLang : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AlpogeProjVariety k) (n : ℕ), 0 < n →
    AlpogeIsGeneralType k V.functionField n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.PointsNotDense F

/-- Verbatim `DivisorialModels.OneHypersurface` (`BombieriLangHypersurface.lean` line 118). -/
def AlpogeOneHypersurface (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : AlpogeProjVariety k)
    (b : Fin (V.M + 1)) (hb : MvPolynomial.X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.functionField),
    let w := V.indeterminateValues θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t →
      (∀ o, AlpogeAlgOfSize g t (w o)) →
      (∀ i, AlpogeQuotOfSize g w (f i)) →
      AlpogeBigDivisorial k m t f → 0 < n →
      ∀ d D : ℕ, ∃ (Ψ : MvPolynomial (Fin (V.M + 1)) ℤ) (e : ℕ),
        Ψ.IsHomogeneous e ∧
        AlpogeBounded
          (2 ^ (G g + 3) ^ (g + 2) +
            2 ^ (20 * (d + 1) ^ 2 * (d * G (g + d) * (Nat.log 2 D + 2) + 1))) Ψ ∧
        MvPolynomial.map (Int.castRingHom k) Ψ ∉ V.ideal ∧
        ∀ (F : Type) [Field F] [NumberField F] [Algebra k F],
          Module.finrank ℚ F ≤ d → (NumberField.discr F).natAbs ≤ D →
          ∀ x : Fin (V.M + 1) → F, V.IsPoint x → MvPolynomial.aeval x Ψ = 0

/-- Verbatim `ProjectiveHeights.OneHypersurfaceOver` (`BombieriLangHypersurface.lean` line 155). -/
def AlpogeOneHypersurfaceOver (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : AlpogeProjVariety k)
    (b : Fin (V.M + 1)) (hb : MvPolynomial.X b ∉ V.ideal)
    (n : ℕ) (T : Fin n → Fin (V.M + 1)),
    let w := V.indeterminateValues θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M ≤ g → AlgebraicIndependent ℚ t →
      (∀ o, AlpogeAlgOfSize g t (w o)) →
      AlpogeIsGeneralType k V.functionField n → 0 < n →
      ∀ d D : ℕ, ∃ (Ψ : MvPolynomial (Fin (V.M + 1)) ℤ) (e : ℕ),
        Ψ.IsHomogeneous e ∧
        AlpogeBounded
          (2 ^ (G g + 3) ^ (g + 2) +
            2 ^ (20 * (d + 1) ^ 2 * (G (g + d) * (Nat.log 2 D + 2) + 1))) Ψ ∧
        MvPolynomial.map (Int.castRingHom k) Ψ ∉ V.ideal ∧
        ∀ (F : Type) [Field F] [NumberField F] [Algebra k F],
          Module.finrank ℚ F ≤ d → (NumberField.discr F).natAbs ≤ D →
          ∀ x : Fin (V.M + 1) → F, V.IsPoint x → MvPolynomial.aeval x Ψ = 0

/-- Verbatim `SchemeSetting.SizedDataExist` (`BombieriLangHypersurface.lean` line 173). -/
def AlpogeSizedDataExist : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AlpogeProjVariety k) (n : ℕ),
    AlpogeIsGeneralType k V.functionField n →
    ∃ (θ : k) (b : Fin (V.M + 1)) (hb : MvPolynomial.X b ∉ V.ideal) (m : ℕ)
      (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.functionField) (g₀ : ℕ),
      ∀ g, g₀ ≤ g →
        let w := V.indeterminateValues θ hb
        let t := fun l => w (some (T l))
        IntermediateField.adjoin ℚ {θ} = ⊤ ∧ V.M + m ≤ g ∧ AlgebraicIndependent ℚ t ∧
          (∀ o, AlpogeAlgOfSize g t (w o)) ∧
          (∀ i, AlpogeQuotOfSize g w (f i)) ∧
          AlpogeBigDivisorial k m t f

/-! ## 2. Cross-file non-weakening deductions of `AlpogeBombieriLang` -/

private theorem mvPolynomial_isHomogeneous_map_int {σ k : Type*} [Field k] {e : ℕ}
    {Ψ : MvPolynomial σ ℤ} (hΨ : Ψ.IsHomogeneous e) :
    (MvPolynomial.map (Int.castRingHom k) Ψ).IsHomogeneous e := by
  intro d hd
  apply hΨ
  intro h0
  apply hd
  change Int.castRingHom k (Ψ.coeff d) = 0
  rw [h0, map_zero]

private theorem mvPolynomial_aeval_map_int_eq {σ k F : Type*} [Field k] [Field F] [Algebra k F]
    (x : σ → F) (Ψ : MvPolynomial σ ℤ) :
    MvPolynomial.aeval x (MvPolynomial.map (Int.castRingHom k) Ψ) =
      MvPolynomial.aeval x Ψ := by
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

/-- **Non-Weakening Cross-File Deduction 1 (`SizedDataExist ∧ OneHypersurface G ⟹ BombieriLang`)**:
for **every** function `G : ℕ → ℕ`, `AlpogeSizedDataExist` and `AlpogeOneHypersurface G`
unconditionally imply `AlpogeBombieriLang`. -/
theorem sizedDataExist_and_oneHypersurface_imp_bombieriLang (G : ℕ → ℕ)
    (hsized : AlpogeSizedDataExist) (hhyp : AlpogeOneHypersurface G) :
    AlpogeBombieriLang := by
  intro k _ _ V n hn hgen F _ _ _
  obtain ⟨θ, b, hb, m, T, f, g₀, hg₀⟩ := hsized k V n hgen
  obtain ⟨hθ, hMm, halg, halgSize, hquotSize, hbig⟩ := hg₀ g₀ le_rfl
  obtain ⟨Ψ, e, hhom, _, hnot_mem, hvan⟩ :=
    hhyp g₀ k θ V b hb n m T f hθ hMm halg halgSize hquotSize hbig hn
      (Module.finrank ℚ F) (NumberField.discr F).natAbs
  refine ⟨MvPolynomial.map (Int.castRingHom k) Ψ, e, mvPolynomial_isHomogeneous_map_int hhom,
    hnot_mem, fun x hx => ?_⟩
  rw [mvPolynomial_aeval_map_int_eq]
  exact hvan F le_rfl le_rfl x hx

/-- **Non-Weakening Cross-File Deduction 2 (`SizedDataExist ∧ OneHypersurfaceOver G ⟹ BombieriLang`)**:
for **every** function `G : ℕ → ℕ`, `AlpogeSizedDataExist` and `AlpogeOneHypersurfaceOver G`
unconditionally imply `AlpogeBombieriLang`. -/
theorem sizedDataExist_and_oneHypersurfaceOver_imp_bombieriLang (G : ℕ → ℕ)
    (hsized : AlpogeSizedDataExist) (hhypOver : AlpogeOneHypersurfaceOver G) :
    AlpogeBombieriLang := by
  intro k _ _ V n hn hgen F _ _ _
  obtain ⟨θ, b, hb, m, T, _, g₀, hg₀⟩ := hsized k V n hgen
  obtain ⟨hθ, hMm, halg, halgSize, _, _⟩ := hg₀ g₀ le_rfl
  have hM_le : V.M ≤ g₀ := le_trans (Nat.le_add_right V.M m) hMm
  obtain ⟨Ψ, e, hhom, _, hnot_mem, hvan⟩ :=
    hhypOver g₀ k θ V b hb n T hθ hM_le halg halgSize hgen hn
      (Module.finrank ℚ F) (NumberField.discr F).natAbs
  refine ⟨MvPolynomial.map (Int.castRingHom k) Ψ, e, mvPolynomial_isHomogeneous_map_int hhom,
    hnot_mem, fun x hx => ?_⟩
  rw [mvPolynomial_aeval_map_int_eq]
  exact hvan F le_rfl le_rfl x hx

/-! ## 3. Curve-dimension `IsDivisorial` simplification and `BigDivisorial` $\implies$ `IsGeneralType` -/

/-- In curve dimension `n = 1`, `AlpogeIsDivisorial k 1 O` is unconditionally equivalent to
`(∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤`. -/
theorem alpogeIsDivisorial_one_iff (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]
    (O : ValuationSubring K) :
    AlpogeIsDivisorial k 1 O ↔ (∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤ := by
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun ⟨hk, hne⟩ => ⟨hk, hne, Fin.elim0, fun i => Fin.elim0 i, ?_⟩⟩
  intro P hP_ne
  have hP_const : P = MvPolynomial.C (MvPolynomial.constantCoeff P) := by
    apply MvPolynomial.ext
    intro d
    have hd0 : d = 0 := by
      ext i
      exact Fin.elim0 i
    subst hd0
    simp [MvPolynomial.constantCoeff_eq]
  let c : k := MvPolynomial.constantCoeff P
  have hc_ne : c ≠ 0 := by
    intro h0
    apply hP_ne
    change MvPolynomial.constantCoeff P = 0 at h0
    rw [hP_const, h0, MvPolynomial.C_0]
  have haeval : MvPolynomial.aeval (Fin.elim0 : Fin (1 - 1) → K) P = algebraMap k K c := by
    rw [hP_const, MvPolynomial.aeval_C]
  rw [haeval]
  let u : Oˣ :=
    { val := ⟨algebraMap k K c, hk c⟩
      inv := ⟨algebraMap k K c⁻¹, hk c⁻¹⟩
      val_inv := Subtype.ext (by
        change algebraMap k K c * algebraMap k K c⁻¹ = 1
        rw [← map_mul, mul_inv_cancel₀ hc_ne, map_one])
      inv_val := Subtype.ext (by
        change algebraMap k K c⁻¹ * algebraMap k K c = 1
        rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one]) }
  exact O.valuation_unit u

/-- `AlpogeBigDivisorial` together with `AlpogeHasTrdeg` implies `AlpogeIsGeneralType`. -/
theorem alpogeBigDivisorial_imp_isGeneralType (k : Type*) {K : Type*}
    [Field k] [Field K] [Algebra k K] {n : ℕ} (htr : AlpogeHasTrdeg k K n)
    (m : ℕ) (t : Fin n → K) (f : Fin (n + 1) → K)
    (hbig : AlpogeBigDivisorial k m t f) :
    AlpogeIsGeneralType k K n :=
  ⟨htr, m, fun i => f i • PiTensorProduct.tprod K (fun _ : Fin m => alpogeWedgeD k n t),
    hbig.1, hbig.2⟩

/-! ## 4. Sharp dimension-`0` point counterexample showing necessity of `0 < n` in `BombieriLang` -/

/-- Whenever `algebraMap k K` is surjective (`K ≅ k`), `K` has no divisorial valuations of
dimension `0` over `k` and unconditionally satisfies `AlpogeIsGeneralType k K 0`. -/
theorem alpogeIsGeneralType_zero_of_surjective_algebraMap
    (k K : Type*) [Field k] [Field K] [Algebra k K]
    (hsurj : Function.Surjective (algebraMap k K)) :
    (∀ O : ValuationSubring K, ¬ AlpogeIsDivisorial k 0 O) ∧
      AlpogeIsGeneralType k K 0 := by
  have hno_div : ∀ O : ValuationSubring K, ¬ AlpogeIsDivisorial k 0 O := by
    intro O hdiv
    apply hdiv.2.1
    ext x
    simp only [ValuationSubring.mem_top, iff_true]
    obtain ⟨a, rfl⟩ := hsurj x
    exact hdiv.1 a
  have htrdeg0 : AlpogeHasTrdeg k K 0 := by
    refine ⟨Fin.elim0, ?_⟩
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_empty_type, ⟨fun x => ?_⟩⟩
    obtain ⟨a, rfl⟩ := hsurj x
    refine ⟨Polynomial.X - Polynomial.C (algebraMap k _ a),
      Polynomial.Monic.ne_zero (Polynomial.monic_X_sub_C _), by simp⟩
  have he0_ne :
      (PiTensorProduct.tprod K (Fin.elim0 : Fin 0 → ⋀[K]^0 Ω[K⁄k]) :
        AlpogePluriForm k K 0 0) ≠ 0 := by
    intro h0
    let φ := MultilinearMap.constOfIsEmpty K (fun _ : Fin 0 => ⋀[K]^0 Ω[K⁄k]) (1 : K)
    have h1 : PiTensorProduct.lift φ (PiTensorProduct.tprod K Fin.elim0) = 1 := by
      rw [PiTensorProduct.lift.tprod]
      rfl
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  refine ⟨hno_div, htrdeg0, 0, fun _ => PiTensorProduct.tprod K Fin.elim0,
    ⟨he0_ne, Fin.elim0, algebraicIndependent_empty_type, fun i => Fin.elim0 i⟩,
    fun _ O hdiv => False.elim (hno_div O hdiv)⟩

/-- The `0`-dimensional projective point `ℙ⁰_k` (`M = 0`, `ideal = ⊥` in `MvPolynomial (Fin 1) k`). -/
noncomputable abbrev projPointVariety (k : Type*) [Field k] : AlpogeProjVariety k where
  M := 0
  ideal := ⊥
  isPrime := Ideal.isPrime_bot
  homogeneous := by
    intro p hp d
    rw [Ideal.mem_bot.mp hp, map_zero]
    exact Ideal.zero_mem ⊥
  relevant := ⟨0, fun h => MvPolynomial.X_ne_zero (0 : Fin 1) (Ideal.mem_bot.mp h)⟩

/-- **Sharp Dimension-`0` Counterexample to Omitting `0 < n` in `AlpogeBombieriLang`**:
for **every** field `k`, `projPointVariety k` (`ℙ⁰_k`) satisfies:
1. `(projPointVariety k).functionField = ⊥`,
2. `∀ O, ¬ AlpogeIsDivisorial k 0 O` on `(projPointVariety k).functionField`,
3. `AlpogeIsGeneralType k (projPointVariety k).functionField 0`, and
4. for **every** field extension `F / k`, `¬ (projPointVariety k).PointsNotDense F`. -/
theorem projPointVariety_isGeneralType_zero_and_not_pointsNotDense
    (k : Type*) [Field k] :
    (projPointVariety k).functionField = ⊥ ∧
      (∀ O : ValuationSubring (projPointVariety k).functionField,
        ¬ AlpogeIsDivisorial k 0 O) ∧
      AlpogeIsGeneralType k (projPointVariety k).functionField 0 ∧
      ∀ (F : Type*) [Field F] [Algebra k F],
        ¬ (projPointVariety k).PointsNotDense F := by
  have : Subsingleton (Fin ((projPointVariety k).M + 1)) :=
    inferInstanceAs (Subsingleton (Fin 1))
  have hcoord0_ne : (projPointVariety k).coord 0 ≠ 0 := by
    unfold AlpogeProjVariety.coord
    have hq_ne :
        Ideal.Quotient.mk (projPointVariety k).ideal (MvPolynomial.X (0 : Fin 1)) ≠ 0 := by
      intro h0
      have hmem : MvPolynomial.X (0 : Fin 1) ∈ (projPointVariety k).ideal :=
        Submodule.Quotient.mk_eq_zero _ |>.mp h0
      exact MvPolynomial.X_ne_zero (0 : Fin 1) (Ideal.mem_bot.mp hmem)
    intro h0
    apply hq_ne
    exact IsFractionRing.injective _ (projPointVariety k).FracField
      (h0.trans (map_zero _).symm)
  have hff_bot : (projPointVariety k).functionField = ⊥ := by
    unfold AlpogeProjVariety.functionField
    rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
    rintro y ⟨i, j, _, rfl⟩
    have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
    have hj : j = (0 : Fin 1) := Subsingleton.elim j 0
    rw [hi, hj, div_self hcoord0_ne]
    exact IntermediateField.one_mem ⊥
  have hsurj : Function.Surjective (algebraMap k (projPointVariety k).functionField) := by
    intro x
    have hx_bot : (x : (projPointVariety k).FracField) ∈
        (⊥ : IntermediateField k (projPointVariety k).FracField) := by
      rw [← hff_bot]; exact x.2
    rcases IntermediateField.mem_bot.mp hx_bot with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    ext
    exact ha
  obtain ⟨hno_div, hgen0⟩ :=
    alpogeIsGeneralType_zero_of_surjective_algebraMap k (projPointVariety k).functionField hsurj
  refine ⟨hff_bot, hno_div, hgen0, ?_⟩
  intro F _ _ ⟨G, e, hG_hom, hG_not_bot, hG_van⟩
  have hpt : (projPointVariety k).IsPoint (fun _ : Fin 1 => (1 : F)) := by
    refine ⟨fun h0 => one_ne_zero (congrFun h0 0), fun p hp => ?_⟩
    rw [Ideal.mem_bot.mp hp, map_zero]
  have heval0 := hG_van (fun _ => 1) hpt
  have hG_mon : G = MvPolynomial.monomial (Finsupp.single 0 e) (G.coeff (Finsupp.single 0 e)) := by
    apply MvPolynomial.ext
    intro d
    have hd_eq : d = Finsupp.single 0 (d 0) := by
      ext i
      have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
      subst hi
      simp
    by_cases hde : d = Finsupp.single 0 e
    · subst hde; simp
    · simp only [MvPolynomial.coeff_monomial, Ne.symm hde, ↓reduceIte]
      by_contra hcoeff_ne
      have hdeg : Finsupp.weight 1 d = e := hG_hom hcoeff_ne
      rw [hd_eq] at hdeg
      simp [Finsupp.weight_apply, Finsupp.sum_single_index] at hdeg
      exact hde (hd_eq.trans (congrArg (Finsupp.single 0) hdeg))
  rw [hG_mon, MvPolynomial.aeval_monomial] at heval0
  simp only [Finsupp.prod_single_index, one_pow, mul_one, map_eq_zero] at heval0
  apply hG_not_bot
  rw [hG_mon, heval0, MvPolynomial.monomial_zero]
  exact Ideal.zero_mem ⊥

/-! ## 5. All-weight (`∀ m : ℕ`) genus-`0` obstruction to `AlpogeBigDivisorial` on `RatFunc ℚ` -/

private noncomputable def ratFuncDerivFun' (f : RatFunc ℚ) : RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative f.num) *
      algebraMap ℚ[X] (RatFunc ℚ) f.denom -
    algebraMap ℚ[X] (RatFunc ℚ) f.num *
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative f.denom)) /
    (algebraMap ℚ[X] (RatFunc ℚ) f.denom) ^ 2

private theorem ratFuncDerivFun'_div (p q : ℚ[X]) (hq : q ≠ 0) :
    ratFuncDerivFun' (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) =
      (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative p) *
          algebraMap ℚ[X] (RatFunc ℚ) q -
        algebraMap ℚ[X] (RatFunc ℚ) p *
          algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative q)) /
        (algebraMap ℚ[X] (RatFunc ℚ) q) ^ 2 := by
  let f : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q
  have hfd_map_ne : algebraMap ℚ[X] (RatFunc ℚ) f.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero f.denom_ne_zero
  have hq_map_ne : algebraMap ℚ[X] (RatFunc ℚ) q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have hcross_rat :
      algebraMap ℚ[X] (RatFunc ℚ) (f.num * q) =
        algebraMap ℚ[X] (RatFunc ℚ) (p * f.denom) := by
    simp only [map_mul]
    exact (div_eq_div_iff hfd_map_ne hq_map_ne).mp f.num_div_denom
  have hcross_poly : f.num * q = p * f.denom :=
    (IsFractionRing.injective ℚ[X] (RatFunc ℚ)) hcross_rat
  have hderiv_rat := congrArg (algebraMap ℚ[X] (RatFunc ℚ) ∘ Polynomial.derivative) hcross_poly
  simp only [Function.comp_apply, Polynomial.derivative_mul, map_add, map_mul] at hderiv_rat hcross_rat
  unfold ratFuncDerivFun'
  change (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative f.num) *
      algebraMap ℚ[X] (RatFunc ℚ) f.denom -
    algebraMap ℚ[X] (RatFunc ℚ) f.num *
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative f.denom)) /
    (algebraMap ℚ[X] (RatFunc ℚ) f.denom) ^ 2 = _
  rw [div_eq_div_iff (pow_ne_zero 2 hfd_map_ne) (pow_ne_zero 2 hq_map_ne)]
  linear_combination
    (algebraMap ℚ[X] (RatFunc ℚ) f.denom * algebraMap ℚ[X] (RatFunc ℚ) q) * hderiv_rat -
      (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative f.denom) *
          algebraMap ℚ[X] (RatFunc ℚ) q +
        algebraMap ℚ[X] (RatFunc ℚ) f.denom *
          algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative q)) * hcross_rat

private noncomputable def ratFuncDeriv : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ) := by
  refine Derivation.mk'
    { toFun := ratFuncDerivFun'
      map_add' := fun f g => by
        rw [← f.num_div_denom, ← g.num_div_denom]
        have hfd := RatFunc.algebraMap_ne_zero f.denom_ne_zero
        have hgd := RatFunc.algebraMap_ne_zero g.denom_ne_zero
        rw [div_add_div _ _ hfd hgd, ← map_mul, ← map_mul, ← map_add, ← map_mul,
          ratFuncDerivFun'_div _ _ (mul_ne_zero f.denom_ne_zero g.denom_ne_zero),
          ratFuncDerivFun'_div f.num f.denom f.denom_ne_zero,
          ratFuncDerivFun'_div g.num g.denom g.denom_ne_zero]
        simp only [map_add, Polynomial.derivative_mul, map_mul]
        field_simp [hfd, hgd]
        ring
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, Algebra.smul_def]
        have hc_eq : algebraMap ℚ (RatFunc ℚ) c =
            algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C c) / algebraMap ℚ[X] (RatFunc ℚ) 1 := by
          simp
        rw [hc_eq]
        nth_rw 1 [← f.num_div_denom]
        have hfd := RatFunc.algebraMap_ne_zero f.denom_ne_zero
        rw [div_mul_div_comm, ← map_mul, ← map_mul,
          ratFuncDerivFun'_div _ _ (mul_ne_zero one_ne_zero f.denom_ne_zero)]
        unfold ratFuncDerivFun'
        simp only [Polynomial.derivative_mul, Polynomial.derivative_C,
          zero_mul, zero_add, one_mul, map_mul, map_one]
        field_simp [hfd] }
    (fun f g => by
      change ratFuncDerivFun' (f * g) = f * ratFuncDerivFun' g + g * ratFuncDerivFun' f
      rw [← f.num_div_denom, ← g.num_div_denom]
      have hfd := RatFunc.algebraMap_ne_zero f.denom_ne_zero
      have hgd := RatFunc.algebraMap_ne_zero g.denom_ne_zero
      rw [div_mul_div_comm, ← map_mul, ← map_mul,
        ratFuncDerivFun'_div _ _ (mul_ne_zero f.denom_ne_zero g.denom_ne_zero),
        ratFuncDerivFun'_div f.num f.denom f.denom_ne_zero,
        ratFuncDerivFun'_div g.num g.denom g.denom_ne_zero]
      simp only [Polynomial.derivative_mul, map_add, map_mul]
      field_simp [hfd, hgd]
      ring)

/-- Contraction of `⋀[K]^1 Ω[K⁄k]` against a `k`-derivation `der`. -/
private noncomputable def oneFormContraction {k K : Type*} [Field k] [Field K] [Algebra k K]
    (der : Derivation k K K) : (⋀[K]^1 Ω[K⁄k]) →ₗ[K] K :=
  exteriorPower.alternatingMapLinearEquiv
    (AlternatingMap.ofSubsingleton K Ω[K⁄k] K (0 : Fin 1) der.liftKaehlerDifferential)

/-- Contraction of `AlpogePluriForm k K 1 m` against a `k`-derivation `der`, sending
`⨂_{e : Fin m} dz_{e,0}` to `∏_{e : Fin m} der (z e 0)`. -/
private noncomputable def pluriFormContraction {k K : Type*} [Field k] [Field K] [Algebra k K]
    (der : Derivation k K K) (m : ℕ) :
    AlpogePluriForm k K 1 m →ₗ[K] K :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra K (Fin m) K).compLinearMap fun _ => oneFormContraction der)

private theorem pluriFormContraction_tprod_wedgeD {k K : Type*} [Field k] [Field K] [Algebra k K]
    (der : Derivation k K K) (m : ℕ) (z : Fin m → Fin 1 → K) :
    pluriFormContraction der m
        (PiTensorProduct.tprod K (fun e => alpogeWedgeD k 1 (z e))) =
      ∏ e : Fin m, der (z e 0) := by
  unfold pluriFormContraction
  rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  refine Finset.prod_congr rfl fun e _ => ?_
  unfold oneFormContraction alpogeWedgeD
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change der.liftKaehlerDifferential (KaehlerDifferential.D k K (z e 0)) = der (z e 0)
  exact Derivation.liftKaehlerDifferential_comp_D der (z e 0)

private theorem pluriFormContraction_mem_of_isRegularOn {k K : Type*}
    [Field k] [Field K] [Algebra k K]
    (O : ValuationSubring K) (der : Derivation k K K)
    (hder : ∀ {x : K}, x ∈ O → der x ∈ O)
    {m : ℕ} {ω : AlpogePluriForm k K 1 m}
    (hreg : AlpogeIsRegularOn k 1 m (O : Set K) ω) :
    pluriFormContraction der m ω ∈ O := by
  rcases hreg with ⟨t, c, z, hc_mem, hz_mem, rfl⟩
  rw [map_sum]
  refine Subring.sum_mem O.toSubring fun a _ => ?_
  rw [map_smul, smul_eq_mul, pluriFormContraction_tprod_wedgeD]
  exact O.toSubring.mul_mem (hc_mem a)
    (Subring.prod_mem O.toSubring fun e _ => hder (hz_mem a e 0))

private theorem ratFunc_mem_finitePlace_imp_denom_not_mem (v : HeightOneSpectrum ℚ[X])
    {f : RatFunc ℚ} (hf : f ∈ (v.valuation (RatFunc ℚ)).valuationSubring) :
    f.denom ∉ v.asIdeal := by
  change v.valuation (RatFunc ℚ) f ≤ 1 at hf
  intro hmem
  have hcop : IsCoprime f.num f.denom := RatFunc.isCoprime_num_denom f
  have hn_not_mem : f.num ∉ v.asIdeal := by
    intro hn_mem
    rcases hcop with ⟨a, b, hab⟩
    have h1_mem : (1 : ℚ[X]) ∈ v.asIdeal := by
      rw [← hab]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left a hn_mem)
        (v.asIdeal.mul_mem_left b hmem)
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one v.asIdeal).mpr h1_mem)
  have hvn1 : v.intValuation f.num = 1 := v.intValuation_eq_one_iff.mpr hn_not_mem
  have hvd_lt1 : v.intValuation f.denom < 1 :=
    (v.intValuation_lt_one_iff_mem f.denom).mpr hmem
  have hvd_ne0 : v.intValuation f.denom ≠ 0 :=
    v.intValuation_ne_zero' ⟨f.denom, mem_nonZeroDivisors_of_ne_zero f.denom_ne_zero⟩
  rw [← f.num_div_denom, map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap,
    hvn1, one_div] at hf
  have hmul := mul_le_mul_of_nonneg_left hf (bot_le : (0 : ℤᵐ⁰) ≤ v.intValuation f.denom)
  rw [mul_inv_cancel₀ hvd_ne0, mul_one] at hmul
  exact not_lt_of_ge hmul hvd_lt1

private theorem ratFuncDeriv_preserves_finitePlace (v : HeightOneSpectrum ℚ[X])
    {f : RatFunc ℚ} (hf : f ∈ (v.valuation (RatFunc ℚ)).valuationSubring) :
    ratFuncDeriv f ∈ (v.valuation (RatFunc ℚ)).valuationSubring := by
  have hd_not_mem := ratFunc_mem_finitePlace_imp_denom_not_mem v hf
  have hvd1 : v.valuation (RatFunc ℚ) (algebraMap ℚ[X] (RatFunc ℚ) f.denom) = 1 := by
    rw [v.valuation_of_algebraMap]
    exact v.intValuation_eq_one_iff.mpr hd_not_mem
  change v.valuation (RatFunc ℚ) (ratFuncDerivFun' f) ≤ 1
  unfold ratFuncDerivFun'
  rw [← map_mul, ← map_mul, ← map_sub, map_div₀, map_pow, hvd1, one_pow, div_one]
  exact v.valuation_le_one _

private theorem ratFunc_isDivisorial_finitePlace (v : HeightOneSpectrum ℚ[X]) :
    AlpogeIsDivisorial ℚ 1 (v.valuation (RatFunc ℚ)).valuationSubring := by
  rw [alpogeIsDivisorial_one_iff]
  refine ⟨fun a => ?_, ?_⟩
  · change v.valuation (RatFunc ℚ) (algebraMap ℚ (RatFunc ℚ) a) ≤ 1
    have ha_eq : algebraMap ℚ (RatFunc ℚ) a = algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C a) := by
      simp
    rw [ha_eq]
    exact v.valuation_le_one (Polynomial.C a)
  · intro htop
    obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer (RatFunc ℚ)
    have hπ_ne : π ≠ 0 := by
      intro h0; rw [h0, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
    have hinv_mem : π⁻¹ ∈ (v.valuation (RatFunc ℚ)).valuationSubring := by
      rw [htop]; trivial
    change v.valuation (RatFunc ℚ) π⁻¹ ≤ 1 at hinv_mem
    rw [map_inv₀, hπ, ← WithZero.exp_neg, ← WithZero.exp_zero] at hinv_mem
    have := WithZero.exp_le_exp.mp hinv_mem
    omega

private theorem ratFunc_mem_all_finitePlaces_imp_denom_eq_one {f : RatFunc ℚ}
    (hall : ∀ v : HeightOneSpectrum ℚ[X], f ∈ (v.valuation (RatFunc ℚ)).valuationSubring) :
    f.denom = 1 := by
  have hmon : f.denom.Monic := RatFunc.monic_denom f
  by_contra hne1
  have hnot_unit : ¬ IsUnit f.denom := fun hu => hne1 (hmon.eq_one_of_isUnit hu)
  obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnot_unit f.denom_ne_zero
  let vq : HeightOneSpectrum ℚ[X] :=
    { asIdeal := Ideal.span ({q} : Set ℚ[X])
      isPrime := (Ideal.span_singleton_prime hq_irr.ne_zero).mpr hq_irr.prime
      ne_bot := mt Ideal.span_singleton_eq_bot.mp hq_irr.ne_zero }
  have hd_not_mem := ratFunc_mem_finitePlace_imp_denom_not_mem vq (hall vq)
  exact hd_not_mem (Ideal.mem_span_singleton.mpr hq_dvd)

private noncomputable def ratFuncInftyValuationSubring : ValuationSubring (RatFunc ℚ) :=
  (RatFunc.inftyValuation ℚ).valuationSubring

private theorem ratFunc_mem_inftyValuationSubring_iff (f : RatFunc ℚ) :
    f ∈ ratFuncInftyValuationSubring ↔ f.intDegree ≤ 0 := by
  change RatFunc.inftyValuation ℚ f ≤ 1 ↔ f.intDegree ≤ 0
  by_cases hf0 : f = 0
  · subst hf0; simp [RatFunc.intDegree_zero]
  · rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero _ hf0,
      ← WithZero.exp_zero, WithZero.exp_le_exp]

private theorem ratFunc_isDivisorial_infty :
    AlpogeIsDivisorial ℚ 1 ratFuncInftyValuationSubring := by
  rw [alpogeIsDivisorial_one_iff]
  refine ⟨fun a => ?_, ?_⟩
  · rw [ratFunc_mem_inftyValuationSubring_iff]
    have ha : algebraMap ℚ (RatFunc ℚ) a = RatFunc.C a := by simp
    rw [ha, RatFunc.intDegree_C]
  · intro htop
    have hX_mem : (RatFunc.X : RatFunc ℚ) ∈ ratFuncInftyValuationSubring := by
      rw [htop]; trivial
    rw [ratFunc_mem_inftyValuationSubring_iff, RatFunc.intDegree_X] at hX_mem
    omega

private noncomputable def ratFuncInftyDeriv : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ) :=
  (-(RatFunc.X : RatFunc ℚ) ^ 2) • ratFuncDeriv

private theorem ratFuncInftyDeriv_strict_quot_mem (R Q : ℚ[X]) (hQ : Q ≠ 0)
    (hstrict : R = 0 ∨ R.natDegree < Q.natDegree) :
    ratFuncInftyDeriv (algebraMap ℚ[X] (RatFunc ℚ) R / algebraMap ℚ[X] (RatFunc ℚ) Q) ∈
      ratFuncInftyValuationSubring := by
  rcases hstrict with rfl | hlt
  · rw [map_zero, zero_div, map_zero]
    exact ratFuncInftyValuationSubring.zero_mem
  · by_cases hR0 : R = 0
    · subst hR0
      rw [map_zero, zero_div, map_zero]
      exact ratFuncInftyValuationSubring.zero_mem
    · rw [ratFunc_mem_inftyValuationSubring_iff]
      let N : ℚ[X] :=
        -(Polynomial.X ^ 2 * (Polynomial.derivative R * Q - R * Polynomial.derivative Q))
      have heval :
          ratFuncInftyDeriv (algebraMap ℚ[X] (RatFunc ℚ) R / algebraMap ℚ[X] (RatFunc ℚ) Q) =
            algebraMap ℚ[X] (RatFunc ℚ) N / algebraMap ℚ[X] (RatFunc ℚ) (Q ^ 2) := by
        dsimp [ratFuncInftyDeriv]
        change (-(RatFunc.X : RatFunc ℚ) ^ 2) *
            ratFuncDerivFun' (algebraMap ℚ[X] (RatFunc ℚ) R / algebraMap ℚ[X] (RatFunc ℚ) Q) = _
        rw [ratFuncDerivFun'_div R Q hQ]
        dsimp [N]
        simp only [map_neg, map_mul, map_pow, map_sub, RatFunc.algebraMap_X]
        ring
      rw [heval]
      by_cases hN0 : N = 0
      · rw [hN0, map_zero, zero_div, RatFunc.intDegree_zero]
      · have hN_ne_rat : algebraMap ℚ[X] (RatFunc ℚ) N ≠ 0 := RatFunc.algebraMap_ne_zero hN0
        have hQ2_ne : Q ^ 2 ≠ 0 := pow_ne_zero 2 hQ
        have hQ2_ne_rat : algebraMap ℚ[X] (RatFunc ℚ) (Q ^ 2) ≠ 0 :=
          RatFunc.algebraMap_ne_zero hQ2_ne
        rw [div_eq_mul_inv, RatFunc.intDegree_mul hN_ne_rat (inv_ne_zero hQ2_ne_rat),
          RatFunc.intDegree_inv, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial,
          Polynomial.natDegree_pow]
        have hdeg_R'Q : (Polynomial.derivative R * Q).natDegree ≤ 2 * Q.natDegree - 2 := by
          by_cases hR'0 : Polynomial.derivative R = 0
          · rw [hR'0, zero_mul, Polynomial.natDegree_zero]; omega
          · have hR_pos : 0 < R.natDegree := by
              by_contra h0
              exact hR'0 (Polynomial.derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero (not_lt.mp h0)))
            have hR'_lt : (Polynomial.derivative R).natDegree < R.natDegree :=
              Polynomial.natDegree_derivative_lt (ne_of_gt hR_pos)
            have hmul := Polynomial.natDegree_mul_le (p := Polynomial.derivative R) (q := Q)
            omega
        have hdeg_RQ' : (R * Polynomial.derivative Q).natDegree ≤ 2 * Q.natDegree - 2 := by
          by_cases hQ'0 : Polynomial.derivative Q = 0
          · rw [hQ'0, mul_zero, Polynomial.natDegree_zero]; omega
          · have hQ_pos : 0 < Q.natDegree := by omega
            have hQ'_lt : (Polynomial.derivative Q).natDegree < Q.natDegree :=
              Polynomial.natDegree_derivative_lt (ne_of_gt hQ_pos)
            have hmul := Polynomial.natDegree_mul_le (p := R) (q := Polynomial.derivative Q)
            omega
        have hdeg_sub :
            (Polynomial.derivative R * Q - R * Polynomial.derivative Q).natDegree ≤
              2 * Q.natDegree - 2 :=
          le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_R'Q hdeg_RQ')
        have hdeg_N : N.natDegree ≤ 2 * Q.natDegree := by
          dsimp [N]
          rw [Polynomial.natDegree_neg]
          refine le_trans (Polynomial.natDegree_mul_le) ?_
          have hX2 : (Polynomial.X ^ 2 : ℚ[X]).natDegree = 2 := by simp
          rw [hX2]
          have hQ_pos : 1 ≤ Q.natDegree := by omega
          omega
        omega

private theorem ratFuncInftyDeriv_preserves_infty {f : RatFunc ℚ}
    (hf : f ∈ ratFuncInftyValuationSubring) :
    ratFuncInftyDeriv f ∈ ratFuncInftyValuationSubring := by
  rw [ratFunc_mem_inftyValuationSubring_iff] at hf
  by_cases hf0 : f = 0
  · subst hf0
    rw [map_zero]
    exact ratFuncInftyValuationSubring.zero_mem
  · have hdeg_le : f.num.natDegree ≤ f.denom.natDegree := by
      have hint : f.intDegree = (f.num.natDegree : ℤ) - (f.denom.natDegree : ℤ) := rfl
      omega
    rcases lt_or_eq_of_le hdeg_le with hlt | heq
    · rw [← f.num_div_denom]
      exact ratFuncInftyDeriv_strict_quot_mem f.num f.denom f.denom_ne_zero (Or.inr hlt)
    · let c : ℚ := f.num.leadingCoeff / f.denom.leadingCoeff
      let R : ℚ[X] := f.num - Polynomial.C c * f.denom
      have hdecomp :
          f = algebraMap ℚ (RatFunc ℚ) c +
            algebraMap ℚ[X] (RatFunc ℚ) R / algebraMap ℚ[X] (RatFunc ℚ) f.denom := by
        have hfd := RatFunc.algebraMap_ne_zero f.denom_ne_zero
        have hc_eq : algebraMap ℚ (RatFunc ℚ) c =
            algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C c) := by simp
        nth_rw 1 [← f.num_div_denom]
        rw [hc_eq]
        dsimp [R]
        simp only [map_sub, map_mul]
        field_simp [hfd]
        simp only [RatFunc.algebraMap_C]
        ring
      have hstrict : R = 0 ∨ R.natDegree < f.denom.natDegree := by
        by_cases hR0 : R = 0
        · exact Or.inl hR0
        · refine Or.inr ?_
          have hR_le : R.natDegree ≤ f.denom.natDegree := by
            dsimp [R]
            refine le_trans (Polynomial.natDegree_sub_le _ _)
              (max_le (le_of_eq heq) (Polynomial.natDegree_C_mul_le c f.denom))
          refine lt_of_le_of_ne hR_le fun hR_eq => ?_
          have hcoeff0 : R.coeff f.denom.natDegree = 0 := by
            dsimp [R, c]
            rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← Polynomial.leadingCoeff,
              div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr f.denom_ne_zero)]
            nth_rw 1 [← heq]
            rw [Polynomial.coeff_natDegree, sub_self]
          rw [← hR_eq, Polynomial.coeff_natDegree] at hcoeff0
          exact Polynomial.leadingCoeff_ne_zero.mpr hR0 hcoeff0
      rw [hdecomp, map_add, Derivation.map_algebraMap, zero_add]
      exact ratFuncInftyDeriv_strict_quot_mem R f.denom f.denom_ne_zero hstrict

private theorem ratFunc_neg_X_sq_pow_intDegree (m : ℕ) :
    ((-(RatFunc.X : RatFunc ℚ) ^ 2) ^ m).intDegree = (2 * m : ℤ) := by
  induction m with
  | zero => simp [RatFunc.intDegree_one]
  | succ k ih =>
      have hk_ne : (-(RatFunc.X : RatFunc ℚ) ^ 2) ^ k ≠ 0 :=
        pow_ne_zero k (neg_ne_zero.mpr (pow_ne_zero 2 RatFunc.X_ne_zero))
      have hbase_ne : -(RatFunc.X : RatFunc ℚ) ^ 2 ≠ 0 :=
        neg_ne_zero.mpr (pow_ne_zero 2 RatFunc.X_ne_zero)
      have hbase_deg : (-(RatFunc.X : RatFunc ℚ) ^ 2).intDegree = 2 := by
        rw [RatFunc.intDegree_neg, sq,
          RatFunc.intDegree_mul RatFunc.X_ne_zero RatFunc.X_ne_zero, RatFunc.intDegree_X]
        omega
      rw [pow_succ, RatFunc.intDegree_mul hk_ne hbase_ne, ih, hbase_deg]
      push_cast
      ring

/-- **All-Weight (`∀ m : ℕ`) Genus-`0` Obstruction to `AlpogeBigDivisorial` on `RatFunc ℚ`**:
for **every** pluricanonical weight `m : ℕ` (`m = 0` as well as all `m ≥ 1`) and **every** pair
`f : Fin 2 → RatFunc ℚ`, `¬ AlpogeBigDivisorial ℚ m ![RatFunc.X] f`. -/
theorem not_alpogeBigDivisorial_ratFunc_all_weights
    (m : ℕ) (f : Fin 2 → RatFunc ℚ) :
    ¬ AlpogeBigDivisorial ℚ m ![(RatFunc.X : RatFunc ℚ)] f := by
  rintro ⟨⟨hω0_ne, g, hg_alg, hratio⟩, hreg⟩
  let e₀ : AlpogePluriForm ℚ (RatFunc ℚ) 1 m :=
    PiTensorProduct.tprod (RatFunc ℚ)
      (fun _ : Fin m => alpogeWedgeD ℚ 1 ![(RatFunc.X : RatFunc ℚ)])
  have hderX : ratFuncDeriv (RatFunc.X : RatFunc ℚ) = 1 := by
    change ratFuncDerivFun' RatFunc.X = 1
    rw [← RatFunc.algebraMap_X, ← div_one (algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X),
      ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), ratFuncDerivFun'_div Polynomial.X 1 one_ne_zero]
    simp [Polynomial.derivative_X, Polynomial.derivative_one]
  have heval_e0 : pluriFormContraction ratFuncDeriv m e₀ = 1 := by
    dsimp [e₀]
    rw [pluriFormContraction_tprod_wedgeD]
    simp [hderX]
  have hf_poly : ∀ i : Fin 2, f i = algebraMap ℚ[X] (RatFunc ℚ) (f i).num := by
    intro i
    have hall : ∀ v : HeightOneSpectrum ℚ[X],
        f i ∈ (v.valuation (RatFunc ℚ)).valuationSubring := by
      intro v
      have hreg_v := hreg i _ (ratFunc_isDivisorial_finitePlace v)
      have hmem := pluriFormContraction_mem_of_isRegularOn _ ratFuncDeriv
        (fun hx => ratFuncDeriv_preserves_finitePlace v hx) hreg_v
      rw [map_smul, heval_e0, smul_eq_mul, mul_one] at hmem
      exact hmem
    have hd1 : (f i).denom = 1 := ratFunc_mem_all_finitePlaces_imp_denom_eq_one hall
    conv_lhs => rw [← (f i).num_div_denom, hd1, map_one, div_one]
  have hf0_ne : f 0 ≠ 0 := fun h0 => hω0_ne (by simp [h0])
  have hf0_num_ne : (f 0).num ≠ 0 := fun h0 => hf0_ne (by rw [hf_poly 0, h0, map_zero])
  have hderInftyX : ratFuncInftyDeriv (RatFunc.X : RatFunc ℚ) = -(RatFunc.X : RatFunc ℚ) ^ 2 := by
    change (-(RatFunc.X : RatFunc ℚ) ^ 2) * ratFuncDeriv RatFunc.X = _
    rw [hderX, mul_one]
  have heval_infty_e0 :
      pluriFormContraction ratFuncInftyDeriv m e₀ = (-(RatFunc.X : RatFunc ℚ) ^ 2) ^ m := by
    dsimp [e₀]
    rw [pluriFormContraction_tprod_wedgeD]
    simp [hderInftyX]
  have hinfty_mem : ∀ i : Fin 2,
      f i * (-(RatFunc.X : RatFunc ℚ) ^ 2) ^ m ∈ ratFuncInftyValuationSubring := by
    intro i
    have hreg_inf := hreg i _ ratFunc_isDivisorial_infty
    have hmem := pluriFormContraction_mem_of_isRegularOn _ ratFuncInftyDeriv
      (fun hx => ratFuncInftyDeriv_preserves_infty hx) hreg_inf
    rwa [map_smul, heval_infty_e0, smul_eq_mul] at hmem
  have hpow_ne : (-(RatFunc.X : RatFunc ℚ) ^ 2) ^ m ≠ 0 :=
    pow_ne_zero m (neg_ne_zero.mpr (pow_ne_zero 2 RatFunc.X_ne_zero))
  have hpow_deg : ((-(RatFunc.X : RatFunc ℚ) ^ 2) ^ m).intDegree = (2 * m : ℤ) :=
    ratFunc_neg_X_sq_pow_intDegree m
  have hdeg0_le0 : ((f 0).num.natDegree : ℤ) + (2 * m : ℤ) ≤ 0 := by
    have h0 := (ratFunc_mem_inftyValuationSubring_iff _).mp (hinfty_mem 0)
    rw [hf_poly 0, RatFunc.intDegree_mul (RatFunc.algebraMap_ne_zero hf0_num_ne) hpow_ne,
      RatFunc.intDegree_polynomial, hpow_deg] at h0
    exact h0
  have hm0 : m = 0 := by omega
  have hf0_deg0 : (f 0).num.natDegree = 0 := by omega
  subst hm0
  have hf0_const : f 0 = algebraMap ℚ (RatFunc ℚ) ((f 0).num.coeff 0) := by
    nth_rw 1 [hf_poly 0]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hf0_deg0]
    simp
  have hf1_const : ∃ c₁ : ℚ, f 1 = algebraMap ℚ (RatFunc ℚ) c₁ := by
    by_cases hf1_0 : (f 1).num = 0
    · refine ⟨0, ?_⟩; rw [hf_poly 1, hf1_0, map_zero, map_zero]
    · have h1 := (ratFunc_mem_inftyValuationSubring_iff _).mp (hinfty_mem 1)
      rw [pow_zero, mul_one, hf_poly 1, RatFunc.intDegree_polynomial] at h1
      have hdeg1_0 : (f 1).num.natDegree = 0 := by omega
      refine ⟨(f 1).num.coeff 0, ?_⟩
      nth_rw 1 [hf_poly 1]
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg1_0]
      simp
  obtain ⟨c₁, hf1_eq⟩ := hf1_const
  let c₀ : ℚ := (f 0).num.coeff 0
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0; apply hf0_ne; rw [hf0_const]; dsimp [c₀] at h0; rw [h0, map_zero]
  have hg0_const : g 0 = algebraMap ℚ (RatFunc ℚ) (c₁ / c₀) := by
    have hr0 := hratio 0
    have heval_diff := congrArg (pluriFormContraction ratFuncDeriv 0) hr0
    change pluriFormContraction ratFuncDeriv 0 (f 1 • e₀) =
      pluriFormContraction ratFuncDeriv 0 (g 0 • (f 0 • e₀)) at heval_diff
    rw [map_smul, map_smul, map_smul, heval_e0, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one] at heval_diff
    have hf0_map_ne : algebraMap ℚ (RatFunc ℚ) c₀ ≠ 0 :=
      (map_ne_zero (algebraMap ℚ (RatFunc ℚ))).mpr hc₀_ne
    rw [hf1_eq, hf0_const] at heval_diff
    change algebraMap ℚ (RatFunc ℚ) c₁ = g 0 * algebraMap ℚ (RatFunc ℚ) c₀ at heval_diff
    rw [map_div₀]
    exact (eq_div_iff hf0_map_ne).mpr heval_diff.symm
  let P_rel : MvPolynomial (Fin 1) ℚ :=
    MvPolynomial.X 0 - MvPolynomial.C (c₁ / c₀)
  have hP_ne : P_rel ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.aeval (fun _ : Fin 1 => c₁ / c₀ + 1)) h0
    simp [P_rel] at h1
  have hP_eval0 : MvPolynomial.aeval g P_rel = 0 := by
    simp [P_rel, hg0_const]
  exact hP_ne ((algebraicIndependent_iff.mp hg_alg) P_rel hP_eval0)

end TruthMines.BombieriLangBrodyAndHypersurfaceReductions
