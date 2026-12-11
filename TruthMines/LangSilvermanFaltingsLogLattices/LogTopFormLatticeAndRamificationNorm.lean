/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.LinearCombination

/-!
# Logarithmic Top-Form Lattices, Ramification-Normalized Valuations, and Faltings Multiplier Duality

This module formalizes and analyzes the local logarithmic top-form lattice and ramification-free
place-normalization core of Levent Alpöge's December 7, 2026 `LangSilvermanConjecture.lean`
(lines 16–101, 206–216) and `HeightConjecture.lean` (lines 15–46, 163–173, 193–200):

1. **Exact Ramification-Index Extraction & Base-Change Invariance of `normalizedLogAbs`
   (`existsUnique_ramificationFactor_of_isAbovePlace`,
   `normalizedLogAbs_eq_div_ramification_and_baseChange`)**:
   Alpöge defines `IsAbovePlace w w'` purely order-theoretically
   (`∀ c : L, w'.valuation L' (algebraMap L L' c) < 1 ↔ w.valuation L c < 1`) and defines
   `normalizedLogAbs w w' c` via the ratio
   `-(placeOrder w' c * placeOrder w (N w) / placeOrder w' (algebraMap L L' (N w))) * log (N w)`.
   We prove that `IsAbovePlace w w'` uniquely determines a positive integer ramification index
   `e ≥ 1` such that `placeOrder w' (algebraMap L L' c) = e * placeOrder w c` for **every** nonzero
   `c : L`, that both `placeOrder w (N w) > 0` and `placeOrder w' (algebraMap L L' (N w)) > 0`
   (eliminating division-by-zero), that
   `normalizedLogAbs w w' c = -((placeOrder w' c : ℝ) / (e : ℝ)) * Real.log (N w)` for all
   `c : L'`, and that `normalizedLogAbs` is strictly base-change invariant on `Lˣ`:
   `normalizedLogAbs w w' (algebraMap L L' c) = -(placeOrder w c : ℝ) * Real.log (N w)`.
2. **Universal Regular-to-Logarithmic Top-Form Inclusion & Multiplier Duality
   (`exteriorPower_ιMulti_smul_prod`, `regularOn_inv_smul_imp_inLogLattice`,
   `mem_logNormSet_of_regularOn`)**:
   In every dimension `g : ℕ`, over every field extension `K' / L'` and every valuation subring
   `O : ValuationSubring K'`, every regular top differential `RegularOn L' (O : Set K') (c⁻¹ • ω)`
   lies in Alpöge's logarithmic lattice `InLogLattice O c ω` (`c ≠ 0`). Consequently, every Néron
   or smooth regular multiplier `b ∈ L'ˣ` satisfying
   `RegularOn L' (O : Set K') (algebraMap L' K' b • ω)` places `b⁻¹ ∈ L'ˣ` into `logNormSet` with
   value `((placeOrder w' b : ℝ) / (e : ℝ)) * Real.log (N w)`.
3. **All-Dimension Logarithmic Residue Separation & Exact Multiplier Ideal Shift
   (`regularOn_smul_logTopForm_iff_div_prod_mem`, `ratFunc_logOneForm_inLogLattice_not_regularOn`)**:
   Given `g` `O`-preserving `L'`-derivations `∂₀, ..., ∂_{g-1}` and nonzero coordinates
   `t₀, ..., t_{g-1} ∈ O` whose Jacobian matrix `det (∂_i t_j)` is a unit of `O`, the logarithmic
   `g`-form `ω_t = (t₀⁻¹ dt₀) ∧ ⋯ ∧ (t_{g-1}⁻¹ dt_{g-1})` satisfies `InLogLattice O 1 ω_t`, yet
   for **every** scalar `c : K'`, `RegularOn L' (O : Set K') (c • ω_t) ↔ c * (∏ i, t i)⁻¹ ∈ O`.
   In particular, whenever `(∏ i, t i)⁻¹ ∉ O`, `¬ RegularOn L' (O : Set K') ω_t`. We instantiate
   this concretely on `RatFunc ℚ` at the `(X)`-adic valuation subring with uniformizer `RatFunc.X`,
   exhibiting an unconditional concrete witness of `InLogLattice O 1 ω ∧ ¬ RegularOn ℚ O ω`.
-/

set_option autoImplicit false

namespace TruthMines.LangSilvermanFaltingsLogLattices

open scoped BigOperators Classical NumberField Polynomial WithZero
open IsDedekindDomain Module NumberField

/-! ## 1. Verbatim `LangSilvermanConjecture` & `HeightConjecture` differential and place definitions -/

/-- Verbatim `LangSilvermanConjecture.Arithmetic.AbelianHeights.placeOrder` (line 39). -/
noncomputable def alpogePlaceOrder {L : Type*} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (c : L) : ℤ :=
  -WithZero.log (w.valuation L c)

/-- Verbatim `LangSilvermanConjecture.Arithmetic.AbelianHeights.IsAbovePlace` (line 42). -/
def AlpogeIsAbovePlace {L L' : Type*} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) : Prop :=
  ∀ c : L, w'.valuation L' (algebraMap L L' c) < 1 ↔ w.valuation L c < 1

/-- Verbatim `LangSilvermanConjecture.Arithmetic.AbelianHeights.normalizedLogAbs` (line 48). -/
noncomputable def alpogeNormalizedLogAbs {L L' : Type*} [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) (c : L') : ℝ :=
  -((alpogePlaceOrder w' c : ℝ) * alpogePlaceOrder w (Ideal.absNorm w.asIdeal : L) /
      alpogePlaceOrder w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L))) *
    Real.log (Ideal.absNorm w.asIdeal)

/-- Verbatim `LangSilvermanConjecture.Arithmetic.AbelianHeights.InLogLattice` (line 56). -/
def AlpogeInLogLattice {g : ℕ} {L' K' : Type*} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') (c : K') (ω : ⋀[K']^g Ω[K'⁄L']) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K') (u : Fin n → Fin g → K'ˣ), (∀ j, a j ∈ O) ∧
    ω = c • ∑ j, a j • exteriorPower.ιMulti K' g
      (fun i => ((u j i : K')⁻¹) • KaehlerDifferential.D L' K' (u j i : K'))

/-- Verbatim `HeightConjecture.Arithmetic.AbelianHeights.Neron.RegularOn` (line 163) and
`LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.RegularOn` (line 206). -/
def AlpogeRegularOn {g : ℕ} (L' : Type*) {K' : Type*} [Field L'] [Field K'] [Algebra L' K']
    (R : Set K') (ω : ⋀[K']^g Ω[K'⁄L']) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K') (f : Fin n → Fin g → K'), (∀ j, a j ∈ R ∧ ∀ i, f j i ∈ R) ∧
    ω = ∑ j, a j • exteriorPower.ιMulti K' g fun i => KaehlerDifferential.D L' K' (f j i)

/-- Verbatim `LangSilvermanConjecture.Arithmetic.AbelianHeights.TopFormModel.logNormSet`
(line 71), parameterized by an arbitrary top form `ω : ⋀[K']^g Ω[K'⁄L']`. -/
def alpogeLogNormSet {g : ℕ} {L L' K' : Type*} [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'] [Field K'] [Algebra L' K']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L'))
    (O : ValuationSubring K') (ω : ⋀[K']^g Ω[K'⁄L']) : Set ℝ :=
  {t : ℝ | ∃ c : L', c ≠ 0 ∧ AlpogeInLogLattice O (algebraMap L' K' c) ω ∧
    t = alpogeNormalizedLogAbs w w' c}

/-! ## 2. Exact ramification-index factorization and base-change invariance of `normalizedLogAbs` -/

private theorem valuation_eq_one_of_not_lt_of_inv_not_lt {K : Type*} [Field K]
    (v : Valuation K ℤᵐ⁰) {u : K} (hu : u ≠ 0)
    (h1 : ¬ v u < 1) (h2 : ¬ v u⁻¹ < 1) :
    v u = 1 := by
  have hge1 : (1 : ℤᵐ⁰) ≤ v u := le_of_not_gt h1
  have hge2 : (1 : ℤᵐ⁰) ≤ v u⁻¹ := le_of_not_gt h2
  rw [map_inv₀] at hge2
  have hvu_ne : v u ≠ 0 := (Valuation.ne_zero_iff v).mpr hu
  have hle1 : v u ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hge2 (bot_le : (0 : ℤᵐ⁰) ≤ v u)
    rwa [mul_one, mul_inv_cancel₀ hvu_ne] at hmul
  exact le_antisymm hle1 hge1

private theorem alpogePlaceOrder_mul {L : Type*} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    alpogePlaceOrder w (a * b) = alpogePlaceOrder w a + alpogePlaceOrder w b := by
  unfold alpogePlaceOrder
  have hva : w.valuation L a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
  have hvb : w.valuation L b ≠ 0 := (Valuation.ne_zero_iff _).mpr hb
  rw [map_mul, WithZero.log_mul hva hvb]
  omega

private theorem alpogePlaceOrder_zpow {L : Type*} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {a : L} (ha : a ≠ 0) (k : ℤ) :
    alpogePlaceOrder w (a ^ k) = k * alpogePlaceOrder w a := by
  unfold alpogePlaceOrder
  have hva : w.valuation L a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
  let m : ℤ := WithZero.log (w.valuation L a)
  have hexp : w.valuation L a = WithZero.exp m := (WithZero.exp_log hva).symm
  change -WithZero.log (w.valuation L (a ^ k)) = k * (-m)
  rw [map_zpow₀, hexp, ← WithZero.exp_zsmul, WithZero.log_exp, smul_eq_mul]
  ring

/-- **Unique Ramification-Index Extraction from `AlpogeIsAbovePlace`**:
whenever `AlpogeIsAbovePlace w w'` holds for primes `w` of `𝓞 L` and `w'` of `𝓞 L'`, there exists
a **unique** natural number `e` (`1 ≤ e`) such that
`alpogePlaceOrder w' (algebraMap L L' c) = (e : ℤ) * alpogePlaceOrder w c` for **every** nonzero
`c : L`. -/
theorem existsUnique_ramificationFactor_of_isAbovePlace
    {L L' : Type*} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    (habove : AlpogeIsAbovePlace w w') :
    ∃! e : ℕ, 1 ≤ e ∧ ∀ c : L, c ≠ 0 →
      alpogePlaceOrder w' (algebraMap L L' c) = (e : ℤ) * alpogePlaceOrder w c := by
  obtain ⟨π, hπ_val⟩ := w.valuation_exists_uniformizer L
  have hπ_ne : π ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hπ_val
    exact WithZero.exp_ne_zero hπ_val.symm
  have hπ_ord : alpogePlaceOrder w π = 1 := by
    simp [alpogePlaceOrder, hπ_val]
  have hπ_lt1 : w.valuation L π < 1 := by
    rw [hπ_val, ← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr (by omega)
  have hπ'_lt1 : w'.valuation L' (algebraMap L L' π) < 1 := (habove π).mpr hπ_lt1
  have hπ'_ne : algebraMap L L' π ≠ 0 := (map_ne_zero (algebraMap L L')).mpr hπ_ne
  have hvπ'_ne : w'.valuation L' (algebraMap L L' π) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr hπ'_ne
  have hlog_neg : WithZero.log (w'.valuation L' (algebraMap L L' π)) < 0 := by
    rw [← WithZero.exp_log hvπ'_ne, ← WithZero.exp_zero] at hπ'_lt1
    exact WithZero.exp_lt_exp.mp hπ'_lt1
  let e : ℕ := (alpogePlaceOrder w' (algebraMap L L' π)).toNat
  have he_cast : (e : ℤ) = alpogePlaceOrder w' (algebraMap L L' π) := by
    dsimp [e, alpogePlaceOrder]
    exact Int.toNat_of_nonneg (by omega)
  have he_ge1 : 1 ≤ e := by
    have hpos : (1 : ℤ) ≤ (e : ℤ) := by
      rw [he_cast]; dsimp [alpogePlaceOrder]; omega
    exact_mod_cast hpos
  have hscale : ∀ c : L, c ≠ 0 →
      alpogePlaceOrder w' (algebraMap L L' c) = (e : ℤ) * alpogePlaceOrder w c := by
    intro c hc
    let k : ℤ := alpogePlaceOrder w c
    have hvc_ne : w.valuation L c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc
    have hvc_eq : w.valuation L c = WithZero.exp (-k) := by
      dsimp [k, alpogePlaceOrder]
      rw [neg_neg, WithZero.exp_log hvc_ne]
    let u : L := c * π ^ (-k)
    have hu_ne : u ≠ 0 := mul_ne_zero hc (zpow_ne_zero (-k) hπ_ne)
    have hvu_eq1 : w.valuation L u = 1 := by
      dsimp [u]
      rw [map_mul, map_zpow₀, hvc_eq, hπ_val, ← WithZero.exp_zsmul, smul_eq_mul,
        ← WithZero.exp_add]
      have hz : -k + -k * (-1 : ℤ) = 0 := by ring
      rw [hz, WithZero.exp_zero]
    have hvu_not_lt : ¬ w.valuation L u < 1 := by rw [hvu_eq1]; exact lt_irrefl 1
    have hvu_inv_not_lt : ¬ w.valuation L u⁻¹ < 1 := by
      rw [map_inv₀, hvu_eq1, inv_one]; exact lt_irrefl 1
    have hvu'_not_lt : ¬ w'.valuation L' (algebraMap L L' u) < 1 :=
      mt (habove u).mp hvu_not_lt
    have hvu'_inv_not_lt : ¬ w'.valuation L' (algebraMap L L' u)⁻¹ < 1 := by
      rw [← map_inv₀ (algebraMap L L')]
      exact mt (habove u⁻¹).mp hvu_inv_not_lt
    have hvu'_eq1 : w'.valuation L' (algebraMap L L' u) = 1 :=
      valuation_eq_one_of_not_lt_of_inv_not_lt (w'.valuation L')
        ((map_ne_zero (algebraMap L L')).mpr hu_ne) hvu'_not_lt hvu'_inv_not_lt
    have hu'_ord0 : alpogePlaceOrder w' (algebraMap L L' u) = 0 := by
      simp [alpogePlaceOrder, hvu'_eq1]
    have hc_decomp : c = u * π ^ k := by
      dsimp [u]
      rw [mul_assoc, ← zpow_add₀ hπ_ne, neg_add_cancel, zpow_zero, mul_one]
    have hc'_decomp : algebraMap L L' c =
        algebraMap L L' u * (algebraMap L L' π) ^ k := by
      conv_lhs => rw [hc_decomp]
      rw [map_mul, map_zpow₀]
    rw [hc'_decomp,
      alpogePlaceOrder_mul w' ((map_ne_zero (algebraMap L L')).mpr hu_ne) (zpow_ne_zero k hπ'_ne),
      hu'_ord0, zero_add, alpogePlaceOrder_zpow w' hπ'_ne k, ← he_cast]
    dsimp [k]; ring
  refine ⟨e, ⟨he_ge1, hscale⟩, ?_⟩
  rintro e' ⟨_, hscale'⟩
  have h1 := hscale π hπ_ne
  have h2 := hscale' π hπ_ne
  rw [hπ_ord, mul_one] at h1 h2
  have heq : (e' : ℤ) = (e : ℤ) := h2.symm.trans h1
  exact_mod_cast heq

/-- For every prime `w : HeightOneSpectrum (𝓞 L)` of a number field `L`,
`(Ideal.absNorm w.asIdeal : L) ≠ 0` and `1 ≤ alpogePlaceOrder w (Ideal.absNorm w.asIdeal : L)`. -/
theorem alpogePlaceOrder_absNorm_pos {L : Type*} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) :
    (Ideal.absNorm w.asIdeal : L) ≠ 0 ∧
      1 ≤ alpogePlaceOrder w (Ideal.absNorm w.asIdeal : L) := by
  have hnorm_gt1 : 1 < Ideal.absNorm w.asIdeal := HeightOneSpectrum.one_lt_absNorm w
  have hnorm_ne0 : (Ideal.absNorm w.asIdeal : L) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  refine ⟨hnorm_ne0, ?_⟩
  have hmem : ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 L) ∈ w.asIdeal :=
    Ideal.absNorm_mem w.asIdeal
  have hint_lt1 : w.intValuation ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 L) < 1 :=
    (w.intValuation_lt_one_iff_mem _).mpr hmem
  have hval_eq :
      w.valuation L (Ideal.absNorm w.asIdeal : L) =
        w.intValuation ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 L) := by
    have hcast : (Ideal.absNorm w.asIdeal : L) =
        algebraMap (𝓞 L) L ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 L) := by
      simp
    rw [hcast, w.valuation_of_algebraMap]
  have hval_lt1 : w.valuation L (Ideal.absNorm w.asIdeal : L) < 1 := by
    rwa [hval_eq]
  have hv_ne0 : w.valuation L (Ideal.absNorm w.asIdeal : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr hnorm_ne0
  rw [← WithZero.exp_log hv_ne0, ← WithZero.exp_zero] at hval_lt1
  have hlog_neg : WithZero.log (w.valuation L (Ideal.absNorm w.asIdeal : L)) < 0 :=
    WithZero.exp_lt_exp.mp hval_lt1
  unfold alpogePlaceOrder
  omega

/-- **Non-Vanishing Denominator, Exact Ramification Formula, & Base-Change Invariance of
`alpogeNormalizedLogAbs`**:
if `AlpogeIsAbovePlace w w'` holds with unique ramification factor `e ≥ 1`
(`∀ c ≠ 0, alpogePlaceOrder w' (algebraMap L L' c) = e * alpogePlaceOrder w c`), then:
1. the denominator `alpogePlaceOrder w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L))` in
   `alpogeNormalizedLogAbs` is strictly positive (`> 0`),
2. for **every** `c : L'`,
   `alpogeNormalizedLogAbs w w' c = -((alpogePlaceOrder w' c : ℝ) / (e : ℝ)) * Real.log (Ideal.absNorm w.asIdeal)`, and
3. for **every** nonzero `c : L`,
   `alpogeNormalizedLogAbs w w' (algebraMap L L' c) = -(alpogePlaceOrder w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)`. -/
theorem normalizedLogAbs_eq_div_ramification_and_baseChange
    {L L' : Type*} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    {e : ℕ} (he : 1 ≤ e)
    (hscale : ∀ c : L, c ≠ 0 →
      alpogePlaceOrder w' (algebraMap L L' c) = (e : ℤ) * alpogePlaceOrder w c) :
    0 < alpogePlaceOrder w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) ∧
      (∀ c : L',
        alpogeNormalizedLogAbs w w' c =
          -((alpogePlaceOrder w' c : ℝ) / (e : ℝ)) * Real.log (Ideal.absNorm w.asIdeal)) ∧
      (∀ c : L, c ≠ 0 →
        alpogeNormalizedLogAbs w w' (algebraMap L L' c) =
          -(alpogePlaceOrder w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) := by
  obtain ⟨hN_ne0, hN_pos⟩ := alpogePlaceOrder_absNorm_pos w
  have hdenom_eq :
      alpogePlaceOrder w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) =
        (e : ℤ) * alpogePlaceOrder w (Ideal.absNorm w.asIdeal : L) :=
    hscale _ hN_ne0
  have he_pos_int : (0 : ℤ) < (e : ℤ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hdenom_pos :
      0 < alpogePlaceOrder w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) := by
    rw [hdenom_eq]
    exact mul_pos he_pos_int (by omega)
  have he_ne_real : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNw_ne_real : (alpogePlaceOrder w (Ideal.absNorm w.asIdeal : L) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (by omega)
  have hformula : ∀ c : L',
      alpogeNormalizedLogAbs w w' c =
        -((alpogePlaceOrder w' c : ℝ) / (e : ℝ)) * Real.log (Ideal.absNorm w.asIdeal) := by
    intro c
    unfold alpogeNormalizedLogAbs
    rw [hdenom_eq, Int.cast_mul, Int.cast_natCast, mul_div_mul_right _ _ hNw_ne_real]
  refine ⟨hdenom_pos, hformula, ?_⟩
  intro c hc
  rw [hformula (algebraMap L L' c), hscale c hc, Int.cast_mul, Int.cast_natCast,
    mul_div_cancel_left₀ _ he_ne_real]

/-! ## 3. Universal `RegularOn` $\implies$ `InLogLattice` inclusion and multiplier duality -/

/-- Multilinear coordinatewise scaling on exterior powers:
`(s₀ • v₀) ∧ ⋯ ∧ (s_{g-1} • v_{g-1}) = (∏ i, s i) • (v₀ ∧ ⋯ ∧ v_{g-1})`. -/
theorem exteriorPower_ιMulti_smul_prod {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (g : ℕ) (s : Fin g → R) (v : Fin g → M) :
    exteriorPower.ιMulti R g (fun i => s i • v i) =
      (∏ i : Fin g, s i) • exteriorPower.ιMulti R g v :=
  (exteriorPower.ιMulti R g).toMultilinearMap.map_smul_univ s v

/-- **Universal Regular-to-Logarithmic Top-Form Inclusion**:
in **every** dimension `g : ℕ`, over **every** field extension `K' / L'` and **every** valuation
subring `O : ValuationSubring K'`, if `c ≠ 0` and `AlpogeRegularOn L' (O : Set K') (c⁻¹ • ω)`,
then `AlpogeInLogLattice O c ω`. -/
theorem regularOn_inv_smul_imp_inLogLattice {g : ℕ} {L' K' : Type*}
    [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') {c : K'} (hc : c ≠ 0)
    {ω : ⋀[K']^g Ω[K'⁄L']}
    (hreg : AlpogeRegularOn L' (O : Set K') (c⁻¹ • ω)) :
    AlpogeInLogLattice O c ω := by
  rcases hreg with ⟨n, a, f, hmem, hω_inv⟩
  let u : Fin n → Fin g → K'ˣ := fun j i =>
    if h0 : f j i = 0 then 1 else Units.mk0 (f j i) h0
  let a' : Fin n → K' := fun j =>
    if ∃ i : Fin g, f j i = 0 then 0 else a j * ∏ i : Fin g, f j i
  have ha'_mem : ∀ j : Fin n, a' j ∈ O := by
    intro j
    dsimp [a']
    split_ifs with hex
    · exact O.zero_mem
    · refine O.toSubring.mul_mem (hmem j).1 ?_
      exact Subring.prod_mem O.toSubring fun i _ => (hmem j).2 i
  have hterm : ∀ j : Fin n,
      a j • exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.D L' K' (f j i)) =
        a' j • exteriorPower.ιMulti K' g
          (fun i => ((u j i : K')⁻¹) • KaehlerDifferential.D L' K' (u j i : K')) := by
    intro j
    by_cases hex : ∃ i : Fin g, f j i = 0
    · have ha'0 : a' j = 0 := by simp [a', hex]
      rw [ha'0, zero_smul]
      rcases hex with ⟨i₀, hi₀⟩
      have hzero_vec : (fun i => KaehlerDifferential.D L' K' (f j i)) i₀ = 0 := by
        simp [hi₀]
      rw [(exteriorPower.ιMulti K' g).map_coord_zero i₀ hzero_vec, smul_zero]
    · have ha'_eq : a' j = a j * ∏ i : Fin g, f j i := by simp [a', hex]
      have hf_ne : ∀ i : Fin g, f j i ≠ 0 := fun i h0 => hex ⟨i, h0⟩
      have hu_coe : ∀ i : Fin g, (u j i : K') = f j i := by
        intro i; simp [u, hf_ne i]
      have hvec :
          (fun i => KaehlerDifferential.D L' K' (f j i)) =
            (fun i => f j i • (((u j i : K')⁻¹) • KaehlerDifferential.D L' K' (u j i : K'))) := by
        funext i
        rw [hu_coe i, smul_smul, mul_inv_cancel₀ (hf_ne i), one_smul]
      rw [hvec, exteriorPower_ιMulti_smul_prod, smul_smul, ha'_eq]
  refine ⟨n, a', u, ha'_mem, ?_⟩
  have hsum :
      c⁻¹ • ω =
        ∑ j : Fin n, a' j • exteriorPower.ιMulti K' g
          (fun i => ((u j i : K')⁻¹) • KaehlerDifferential.D L' K' (u j i : K')) := by
    rw [hω_inv]
    exact Finset.sum_congr rfl fun j _ => hterm j
  calc ω = c • (c⁻¹ • ω) := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    _ = c • ∑ j : Fin n, a' j • exteriorPower.ιMulti K' g
          (fun i => ((u j i : K')⁻¹) • KaehlerDifferential.D L' K' (u j i : K')) := by
        rw [hsum]

/-- **Néron/Smooth Multiplier Duality into `alpogeLogNormSet`**:
every nonzero scalar `b : L'` such that `AlpogeRegularOn L' (O : Set K') (algebraMap L' K' b • ω)`
places `c = b⁻¹` into `alpogeLogNormSet w w' O ω` with value `-alpogeNormalizedLogAbs w w' b`. -/
theorem mem_logNormSet_of_regularOn
    {g : ℕ} {L L' K' : Type*} [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'] [Field K'] [Algebra L' K']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L'))
    (O : ValuationSubring K') (ω : ⋀[K']^g Ω[K'⁄L'])
    {b : L'} (hb : b ≠ 0)
    (hreg : AlpogeRegularOn L' (O : Set K') (algebraMap L' K' b • ω)) :
    (-alpogeNormalizedLogAbs w w' b) ∈ alpogeLogNormSet w w' O ω := by
  have hbinv_ne : b⁻¹ ≠ 0 := inv_ne_zero hb
  have hmap_ne : algebraMap L' K' b⁻¹ ≠ 0 := (map_ne_zero (algebraMap L' K')).mpr hbinv_ne
  have hreg_inv : AlpogeRegularOn L' (O : Set K') ((algebraMap L' K' b⁻¹)⁻¹ • ω) := by
    rwa [← map_inv₀, inv_inv]
  have hin : AlpogeInLogLattice O (algebraMap L' K' b⁻¹) ω :=
    regularOn_inv_smul_imp_inLogLattice O hmap_ne hreg_inv
  have hord_inv : alpogePlaceOrder w' b⁻¹ = -alpogePlaceOrder w' b := by
    simpa using alpogePlaceOrder_zpow w' hb (-1)
  have hnorm_inv : alpogeNormalizedLogAbs w w' b⁻¹ = -alpogeNormalizedLogAbs w w' b := by
    unfold alpogeNormalizedLogAbs
    rw [hord_inv, Int.cast_neg]
    ring
  exact ⟨b⁻¹, hbinv_ne, hin, hnorm_inv.symm⟩

/-! ## 4. All-dimension logarithmic residue separation and concrete `RatFunc ℚ` witness -/

/-- `K'`-linear top-form Jacobian evaluation map `⋀[K']^g Ω[K'⁄L'] →ₗ[K'] K'` attached to `g`
derivations `der : Fin g → Derivation L' K' K'`, sending `df₀ ∧ ⋯ ∧ df_{g-1}` to `det (der_i f_j)`. -/
noncomputable def jacobianTopFormEval {g : ℕ} {L' K' : Type*}
    [Field L'] [Field K'] [Algebra L' K']
    (der : Fin g → Derivation L' K' K') :
    (⋀[K']^g Ω[K'⁄L']) →ₗ[K'] K' :=
  let rowMap : Ω[K'⁄L'] →ₗ[K'] (Fin g → K') :=
    LinearMap.pi fun i => (der i).liftKaehlerDifferential
  exteriorPower.alternatingMapLinearEquiv
    ((Matrix.detRowAlternating : (Fin g → K') [⋀^Fin g]→ₗ[K'] K').compLinearMap rowMap)

/-- Evaluating `jacobianTopFormEval der` on `df₀ ∧ ⋯ ∧ df_{g-1}` yields
`det (fun j i => der i (f j))`. -/
theorem jacobianTopFormEval_apply_ιMulti_D {g : ℕ} {L' K' : Type*}
    [Field L'] [Field K'] [Algebra L' K']
    (der : Fin g → Derivation L' K' K') (f : Fin g → K') :
    jacobianTopFormEval der
        (exteriorPower.ιMulti K' g (fun j => KaehlerDifferential.D L' K' (f j))) =
      (Matrix.of fun j i => der i (f j)).det := by
  unfold jacobianTopFormEval
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.compLinearMap_apply]
  change (Matrix.of fun j i => (der i).liftKaehlerDifferential
    (KaehlerDifferential.D L' K' (f j))).det = _
  simp only [Derivation.liftKaehlerDifferential_comp_D]

/-- If `der i` preserves a subring `O` (`∀ i, ∀ x ∈ O, der i x ∈ O`), then `jacobianTopFormEval der`
maps **every** element of `AlpogeRegularOn L' (O : Set K')` into `O`. -/
theorem jacobianTopFormEval_mem_of_regularOn {g : ℕ} {L' K' : Type*}
    [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K')
    (der : Fin g → Derivation L' K' K')
    (hder : ∀ (i : Fin g) {x : K'}, x ∈ O → der i x ∈ O)
    {ω : ⋀[K']^g Ω[K'⁄L']} (hreg : AlpogeRegularOn L' (O : Set K') ω) :
    jacobianTopFormEval der ω ∈ O := by
  rcases hreg with ⟨n, a, f, hmem, rfl⟩
  rw [map_sum]
  refine Subring.sum_mem O.toSubring fun k _ => ?_
  rw [map_smul, smul_eq_mul, jacobianTopFormEval_apply_ιMulti_D]
  refine O.toSubring.mul_mem (hmem k).1 ?_
  let M_O : Matrix (Fin g) (Fin g) O :=
    Matrix.of fun j i => ⟨der i (f k j), hder i ((hmem k).2 j)⟩
  have hdet_coe : O.subtype M_O.det = (Matrix.of fun j i => der i (f k j)).det := by
    rw [RingHom.map_det]
    rfl
  exact hdet_coe ▸ M_O.det.2

/-- **Exact Multiplier Ideal Shift on Logarithmic `g`-Forms (`c • ω_t`)**:
let `O : ValuationSubring K'`, let `der : Fin g → Derivation L' K' K'` preserve `O`, and let
`t : Fin g → K'` satisfy `t i ∈ O`, `t i ≠ 0`, and `(Matrix.of fun j i => der i (t j)).det ≠ 0`
with `(Matrix.of fun j i => der i (t j)).det⁻¹ ∈ O` (unit Jacobian in `O`). For the logarithmic
`g`-form `ω_t = (t₀⁻¹ dt₀) ∧ ⋯ ∧ (t_{g-1}⁻¹ dt_{g-1})`:
1. `AlpogeInLogLattice O 1 ω_t` holds unconditionally, and
2. for **every** scalar `c : K'`,
   `AlpogeRegularOn L' (O : Set K') (c • ω_t) ↔ c * (∏ i : Fin g, t i)⁻¹ ∈ O`. -/
theorem regularOn_smul_logTopForm_iff_div_prod_mem
    {g : ℕ} {L' K' : Type*} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K')
    (der : Fin g → Derivation L' K' K')
    (hder : ∀ (i : Fin g) {x : K'}, x ∈ O → der i x ∈ O)
    (t : Fin g → K')
    (ht_mem : ∀ i : Fin g, t i ∈ O)
    (ht_ne : ∀ i : Fin g, t i ≠ 0)
    (hJ_ne : (Matrix.of fun j i => der i (t j)).det ≠ 0)
    (hJ_inv_mem : ((Matrix.of fun j i => der i (t j)).det)⁻¹ ∈ O) :
    let ω_t : ⋀[K']^g Ω[K'⁄L'] :=
      exteriorPower.ιMulti K' g (fun i => (t i)⁻¹ • KaehlerDifferential.D L' K' (t i))
    AlpogeInLogLattice O 1 ω_t ∧
      ∀ c : K', AlpogeRegularOn L' (O : Set K') (c • ω_t) ↔
        c * (∏ i : Fin g, t i)⁻¹ ∈ O := by
  intro ω_t
  have hω_scale :
      ω_t = (∏ i : Fin g, t i)⁻¹ •
        exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.D L' K' (t i)) := by
    dsimp [ω_t]
    rw [exteriorPower_ιMulti_smul_prod, Finset.prod_inv_distrib]
  have hinLog : AlpogeInLogLattice O 1 ω_t := by
    refine ⟨1, fun _ => 1, fun _ i => Units.mk0 (t i) (ht_ne i), fun _ => O.one_mem, ?_⟩
    simp [ω_t]
  refine ⟨hinLog, fun c => ⟨?_, ?_⟩⟩
  · intro hreg
    have heval_mem : jacobianTopFormEval der (c • ω_t) ∈ O :=
      jacobianTopFormEval_mem_of_regularOn O der hder hreg
    rw [hω_scale, smul_smul, map_smul, smul_eq_mul, jacobianTopFormEval_apply_ιMulti_D] at heval_mem
    have hmul := O.toSubring.mul_mem heval_mem hJ_inv_mem
    rwa [mul_assoc, mul_inv_cancel₀ hJ_ne, mul_one] at hmul
  · intro hquo_mem
    refine ⟨1, fun _ => c * (∏ i : Fin g, t i)⁻¹, fun _ => t,
      fun _ => ⟨hquo_mem, ht_mem⟩, ?_⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [hω_scale, smul_smul]

/-! ### Concrete instantiation on `RatFunc ℚ` at the `(X)`-adic valuation subring -/

private noncomputable def ratFuncDerivFun (f : RatFunc ℚ) : RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative f.num) *
      algebraMap ℚ[X] (RatFunc ℚ) f.denom -
    algebraMap ℚ[X] (RatFunc ℚ) f.num *
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative f.denom)) /
    (algebraMap ℚ[X] (RatFunc ℚ) f.denom) ^ 2

private theorem ratFunc_algebraMap_ne_zero {q : ℚ[X]} (hq : q ≠ 0) :
    algebraMap ℚ[X] (RatFunc ℚ) q ≠ 0 :=
  (RatFunc.algebraMap_ne_zero hq)

private theorem ratFuncDerivFun_div (p q : ℚ[X]) (hq : q ≠ 0) :
    ratFuncDerivFun (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) =
      (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative p) *
          algebraMap ℚ[X] (RatFunc ℚ) q -
        algebraMap ℚ[X] (RatFunc ℚ) p *
          algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.derivative q)) /
        (algebraMap ℚ[X] (RatFunc ℚ) q) ^ 2 := by
  let f : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q
  have hfd_ne : f.denom ≠ 0 := f.denom_ne_zero
  have hfd_map_ne : algebraMap ℚ[X] (RatFunc ℚ) f.denom ≠ 0 := ratFunc_algebraMap_ne_zero hfd_ne
  have hq_map_ne : algebraMap ℚ[X] (RatFunc ℚ) q ≠ 0 := ratFunc_algebraMap_ne_zero hq
  have hdiv_eq :
      algebraMap ℚ[X] (RatFunc ℚ) f.num / algebraMap ℚ[X] (RatFunc ℚ) f.denom =
        algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q := f.num_div_denom
  have hcross_rat :
      algebraMap ℚ[X] (RatFunc ℚ) (f.num * q) =
        algebraMap ℚ[X] (RatFunc ℚ) (p * f.denom) := by
    simp only [map_mul]
    exact (div_eq_div_iff hfd_map_ne hq_map_ne).mp hdiv_eq
  have hcross_poly : f.num * q = p * f.denom :=
    (IsFractionRing.injective ℚ[X] (RatFunc ℚ)) hcross_rat
  have hderiv_poly := congrArg Polynomial.derivative hcross_poly
  simp only [Polynomial.derivative_mul] at hderiv_poly
  have hderiv_rat := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) hderiv_poly
  simp only [map_add, map_mul] at hderiv_rat hcross_rat
  unfold ratFuncDerivFun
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

private noncomputable def ratFuncDerivation : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ) := by
  refine Derivation.mk'
    { toFun := ratFuncDerivFun
      map_add' := fun f g => by
        rw [← f.num_div_denom, ← g.num_div_denom]
        have hfd : algebraMap ℚ[X] (RatFunc ℚ) f.denom ≠ 0 :=
          ratFunc_algebraMap_ne_zero f.denom_ne_zero
        have hgd : algebraMap ℚ[X] (RatFunc ℚ) g.denom ≠ 0 :=
          ratFunc_algebraMap_ne_zero g.denom_ne_zero
        rw [div_add_div _ _ hfd hgd, ← map_mul, ← map_mul, ← map_add, ← map_mul,
          ratFuncDerivFun_div _ _ (mul_ne_zero f.denom_ne_zero g.denom_ne_zero),
          ratFuncDerivFun_div f.num f.denom f.denom_ne_zero,
          ratFuncDerivFun_div g.num g.denom g.denom_ne_zero]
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
        have hfd : algebraMap ℚ[X] (RatFunc ℚ) f.denom ≠ 0 :=
          ratFunc_algebraMap_ne_zero f.denom_ne_zero
        rw [div_mul_div_comm, ← map_mul, ← map_mul,
          ratFuncDerivFun_div _ _ (mul_ne_zero one_ne_zero f.denom_ne_zero)]
        unfold ratFuncDerivFun
        simp only [Polynomial.derivative_mul, Polynomial.derivative_C,
          zero_mul, zero_add, one_mul, map_mul, map_one]
        field_simp [hfd] }
    (fun f g => by
      change ratFuncDerivFun (f * g) = f * ratFuncDerivFun g + g * ratFuncDerivFun f
      rw [← f.num_div_denom, ← g.num_div_denom]
      have hfd : algebraMap ℚ[X] (RatFunc ℚ) f.denom ≠ 0 :=
        ratFunc_algebraMap_ne_zero f.denom_ne_zero
      have hgd : algebraMap ℚ[X] (RatFunc ℚ) g.denom ≠ 0 :=
        ratFunc_algebraMap_ne_zero g.denom_ne_zero
      rw [div_mul_div_comm, ← map_mul, ← map_mul,
        ratFuncDerivFun_div _ _ (mul_ne_zero f.denom_ne_zero g.denom_ne_zero),
        ratFuncDerivFun_div f.num f.denom f.denom_ne_zero,
        ratFuncDerivFun_div g.num g.denom g.denom_ne_zero]
      simp only [Polynomial.derivative_mul, map_add, map_mul]
      field_simp [hfd, hgd]
      ring)

/-- The `(X)`-adic height-one prime ideal `Ideal.span {Polynomial.X}` of `ℚ[X]`. -/
noncomputable def ratFuncOriginPrime : HeightOneSpectrum ℚ[X] where
  asIdeal := Ideal.span ({Polynomial.X} : Set ℚ[X])
  isPrime := Ideal.span_singleton_prime Polynomial.X_ne_zero |>.mpr Polynomial.prime_X
  ne_bot := mt Ideal.span_singleton_eq_bot.mp Polynomial.X_ne_zero

/-- The `(X)`-adic valuation subring `O_{(X)} ⊂ RatFunc ℚ`. -/
noncomputable def ratFuncOriginValuationSubring : ValuationSubring (RatFunc ℚ) :=
  (ratFuncOriginPrime.valuation (RatFunc ℚ)).valuationSubring

/-- The `(X)`-adic discrete logarithmic `1`-form `X⁻¹ dX` on `RatFunc ℚ`. -/
noncomputable def ratFuncOriginLogOneForm : ⋀[RatFunc ℚ]^1 Ω[RatFunc ℚ⁄ℚ] :=
  exteriorPower.ιMulti (RatFunc ℚ) 1
    (fun (_ : Fin 1) =>
      (RatFunc.X : RatFunc ℚ)⁻¹ • KaehlerDifferential.D ℚ (RatFunc ℚ) (RatFunc.X : RatFunc ℚ))

/-- **Concrete Semistable Logarithmic-Pole Separation Witness on `RatFunc ℚ`**:
at the `(X)`-adic discrete valuation subring `O = ratFuncOriginValuationSubring ⊂ RatFunc ℚ`, the
logarithmic `1`-form `ω_X = X⁻¹ dX ∈ ⋀[RatFunc ℚ]^1 Ω[RatFunc ℚ⁄ℚ]` satisfies:
1. `AlpogeInLogLattice O 1 ω_X`,
2. `¬ AlpogeRegularOn ℚ (O : Set (RatFunc ℚ)) ω_X`, and
3. for every `c : RatFunc ℚ`, `AlpogeRegularOn ℚ (O : Set (RatFunc ℚ)) (c • ω_X) ↔ c * (RatFunc.X)⁻¹ ∈ O`. -/
theorem ratFunc_logOneForm_inLogLattice_not_regularOn :
    AlpogeInLogLattice ratFuncOriginValuationSubring 1 ratFuncOriginLogOneForm ∧
      ¬ AlpogeRegularOn ℚ (ratFuncOriginValuationSubring : Set (RatFunc ℚ))
          ratFuncOriginLogOneForm ∧
      ∀ c : RatFunc ℚ,
        AlpogeRegularOn ℚ (ratFuncOriginValuationSubring : Set (RatFunc ℚ))
          (c • ratFuncOriginLogOneForm) ↔
          c * (RatFunc.X)⁻¹ ∈ ratFuncOriginValuationSubring := by
  let O := ratFuncOriginValuationSubring
  let ω_X := ratFuncOriginLogOneForm
  have hX_eq : (RatFunc.X : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X :=
    RatFunc.algebraMap_X.symm
  have hX_ne : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hX_mem : (RatFunc.X : RatFunc ℚ) ∈ O := by
    change ratFuncOriginPrime.valuation (RatFunc ℚ) RatFunc.X ≤ 1
    rw [hX_eq]
    exact ratFuncOriginPrime.valuation_le_one Polynomial.X
  have hX_inv_not_mem : (RatFunc.X : RatFunc ℚ)⁻¹ ∉ O := by
    change ¬ ratFuncOriginPrime.valuation (RatFunc ℚ) (RatFunc.X)⁻¹ ≤ 1
    rw [map_inv₀, hX_eq, ratFuncOriginPrime.valuation_of_algebraMap]
    have hmem : (Polynomial.X : ℚ[X]) ∈ ratFuncOriginPrime.asIdeal :=
      Ideal.mem_span_singleton_self Polynomial.X
    have hlt1 : ratFuncOriginPrime.intValuation Polynomial.X < 1 :=
      (ratFuncOriginPrime.intValuation_lt_one_iff_mem Polynomial.X).mpr hmem
    have hne0 : ratFuncOriginPrime.intValuation Polynomial.X ≠ 0 :=
      ratFuncOriginPrime.intValuation_ne_zero' ⟨Polynomial.X, mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero⟩
    intro hle1
    have hmul := mul_le_mul_of_nonneg_left hle1 (bot_le : (0 : ℤᵐ⁰) ≤ ratFuncOriginPrime.intValuation Polynomial.X)
    rw [mul_inv_cancel₀ hne0, mul_one] at hmul
    exact not_lt_of_ge hmul hlt1
  have hder_pres : ∀ {f : RatFunc ℚ}, f ∈ O → ratFuncDerivation f ∈ O := by
    intro f hf
    change ratFuncOriginPrime.valuation (RatFunc ℚ) f ≤ 1 at hf
    have hcop : IsCoprime f.num f.denom := RatFunc.isCoprime_num_denom f
    have hdenom_not_mem : f.denom ∉ ratFuncOriginPrime.asIdeal := by
      intro hmem
      have hX_dvd_d : Polynomial.X ∣ f.denom := Ideal.mem_span_singleton.mp hmem
      have hX_not_dvd_n : ¬ Polynomial.X ∣ f.num := by
        intro hX_dvd_n
        have hunit : IsUnit Polynomial.X := hcop.isUnit_of_dvd' hX_dvd_n hX_dvd_d
        exact Polynomial.not_isUnit_X hunit
      have hn_not_mem : f.num ∉ ratFuncOriginPrime.asIdeal :=
        mt Ideal.mem_span_singleton.mp hX_not_dvd_n
      have hvn1 : ratFuncOriginPrime.intValuation f.num = 1 :=
        ratFuncOriginPrime.intValuation_eq_one_iff.mpr hn_not_mem
      have hvd_lt1 : ratFuncOriginPrime.intValuation f.denom < 1 :=
        (ratFuncOriginPrime.intValuation_lt_one_iff_mem f.denom).mpr hmem
      have hvd_ne0 : ratFuncOriginPrime.intValuation f.denom ≠ 0 :=
        ratFuncOriginPrime.intValuation_ne_zero'
          ⟨f.denom, mem_nonZeroDivisors_of_ne_zero f.denom_ne_zero⟩
      rw [← f.num_div_denom, map_div₀, ratFuncOriginPrime.valuation_of_algebraMap,
        ratFuncOriginPrime.valuation_of_algebraMap, hvn1, one_div] at hf
      have hmul := mul_le_mul_of_nonneg_left hf (bot_le : (0 : ℤᵐ⁰) ≤ ratFuncOriginPrime.intValuation f.denom)
      rw [mul_inv_cancel₀ hvd_ne0, mul_one] at hmul
      exact not_lt_of_ge hmul hvd_lt1
    have hvd1 : ratFuncOriginPrime.valuation (RatFunc ℚ) (algebraMap ℚ[X] (RatFunc ℚ) f.denom) = 1 := by
      rw [ratFuncOriginPrime.valuation_of_algebraMap]
      exact ratFuncOriginPrime.intValuation_eq_one_iff.mpr hdenom_not_mem
    change ratFuncOriginPrime.valuation (RatFunc ℚ) (ratFuncDerivFun f) ≤ 1
    unfold ratFuncDerivFun
    rw [← map_mul, ← map_mul, ← map_sub, map_div₀, map_pow, hvd1, one_pow, div_one]
    exact ratFuncOriginPrime.valuation_le_one _
  have hderX : ratFuncDerivation RatFunc.X = 1 := by
    change ratFuncDerivFun RatFunc.X = 1
    rw [hX_eq, ← div_one (algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X), ← map_one (algebraMap ℚ[X] (RatFunc ℚ)),
      ratFuncDerivFun_div Polynomial.X 1 one_ne_zero]
    simp [Polynomial.derivative_X, Polynomial.derivative_one]
  have hJ1 : (Matrix.of fun (_ _ : Fin 1) => ratFuncDerivation RatFunc.X).det = 1 := by
    simp [hderX]
  have hmain :=
    regularOn_smul_logTopForm_iff_div_prod_mem (g := 1) O (fun _ => ratFuncDerivation)
      (fun _ {_} hx => hder_pres hx) (fun _ => RatFunc.X) (fun _ => hX_mem) (fun _ => hX_ne)
      (by rw [hJ1]; exact one_ne_zero) (by rw [hJ1, inv_one]; exact O.one_mem)
  have hprod_X : (∏ _ : Fin 1, (RatFunc.X : RatFunc ℚ)) = RatFunc.X := by simp
  refine ⟨hmain.1, ?_, fun c => ?_⟩
  · intro hreg1
    have h1 : (1 : RatFunc ℚ) * (∏ _ : Fin 1, (RatFunc.X : RatFunc ℚ))⁻¹ ∈ O :=
      (hmain.2 1).mp (by simpa [ratFuncOriginLogOneForm] using hreg1)
    rw [hprod_X, one_mul] at h1
    exact hX_inv_not_mem h1
  · simpa [hprod_X, ratFuncOriginLogOneForm] using hmain.2 c

end TruthMines.LangSilvermanFaltingsLogLattices
