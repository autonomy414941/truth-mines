/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Int.WithZero
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.RingTheory.LaurentSeries
import TruthMines.LogarithmicPluriformShtukaBarriers.LogarithmicPluriformLattice
import TruthMines.LogarithmicPluriformShtukaBarriers.ArchimedeanNarasimhanSimhaMass

/-!
# Pluricanonical Two-Sided Sandwich, Zero-Slope-Loss $abc$ Equivalence, and Four Shtuka Barriers

This module unites the nonarchimedean logarithmic pluriform theory
(`LogarithmicPluriformLattice.lean`) and the archimedean Narasimhan–Simha $L^{2/m}$ mass theory
(`ArchimedeanNarasimhanSimhaMass.lean`) over an arbitrary number field `F` to establish:

1. **Shifted and Scaled Nonarchimedean Gauss Valuation Subrings (`nonarchimedean_threePunctures_section_le`)**:
   Extending the $v$-adic Gauss norm to `p ↦ (p.comp (X + C c₀)).gaussNorm v r` (`r > 0`) on
   `RatFunc F` proves that **every** rational $m$-differential section regular outside
   `{0, 1, ∞}` (`s = P(X) / (X^{k₀} (X - 1)^{k₁})`, with no prior degree or pole restriction on
   `P, k₀, k₁`) satisfying Alpöge's verbatim `IsLogarithmicPluriform` (`SharpMordellConjecture.lean`
   line 413) obeys
   `v (s(x)) ≤ max(1, v x)^m * (v x)⁻¹^m * (v (x - 1))⁻¹^m` for every `x ∈ F \ {0, 1}`.
2. **Unconditional Fixed-Coordinate Two-Sided Pluricanonical Height Sandwich on
   $(\mathbb{P}^1_F, \{0, 1, \infty\}, x)$ (`p1ThreePunctures_upper_bound`,
   `p1ThreePunctures_lower_bound`)**:
   For every number field `F`, every `x ∈ F \ {0, 1}`, and every weight `m ≥ 3`, the fixed-coordinate
   predicate `P1ThreePuncturesCanonicalLe` on the split three-pointed line $(\mathbb{P}^1_F, \{0, 1, \infty\}, x)$
   in the fixed affine parameter `t = X - x` (using the single affine coordinate integral `p1Mass`)
   is unconditionally sandwiched between
   `((m : ℝ) - 3) * logHeight₁ x - [F : ℚ] * m * log (512 * m)` and
   `(m : ℝ) * logHeight₁ x + [F : ℚ] * m * log 32`.
3. **Zero-Slope-Loss $(1 + \varepsilon)$ Equivalence Between the Fixed-Coordinate Three-Puncture
   Predicate `AlpogeP1DivisorFormsAt` and the Number-Field $abc$ Conjecture
   (`sharpAbc_imp_p1DivisorForms`, `p1DivisorForms_imp_sharpAbc_at_m`,
   `p1DivisorForms_allEps_iff_sharpAbc_allEps`)**:
   Via the exact prime-ideal radical identity `badPrimesLogSum_eq_finrank_mul_logarithmicRadical`,
   the fixed-coordinate (`t = X - x`) predicate `AlpogeP1DivisorFormsAt` on the split three-pointed
   line $(\mathbb{P}^1_F, \{0, 1, \infty\}, x)$ and `AbcInequalityFields.SharpInequalityAt` are
   unconditionally equivalent across all $\varepsilon > 0$ with zero asymptotic slope loss.
   (Note: the released `CanonicalLe` and `DivisorFormsAt 0 3` in `SharpMordellConjecture.lean`
   lines 426–442, 582 quantify over every local parameter `t` at `x` with fiber-summed $L^{2/m}$
   mass; comparison across arbitrary non-affine local parameters is not claimed here.)
4. **Four Structural Barriers Against Naive Shtuka / Formal-Disc Implementations**:
   * **Barrier 1 (`p1TwoPuncturesCanonicalLe_vacuous`, `p1TwoPuncturesReducedCanonicalLe_vacuous`,
     `p1ThreePuncturesCanonicalLe_vacuous_of_m_le_two`)**:
     Vacuity of the fixed-coordinate two-puncture predicates on `Δ = {0, ∞}` (`m ≥ 1`) for Laurent
     monomials (`P1TwoPuncturesCanonicalLe`) and general reduced Laurent polynomials `P(X) / X^k`
     (`P1TwoPuncturesReducedCanonicalLe`, without claiming arbitrary-parameter `DivisorFormsAt 0 2`),
     and of `P1ThreePuncturesCanonicalLe` at low weight (`Δ = {0, 1, ∞}`, `1 ≤ m ≤ 2`).
   * **Barrier 2 (`p1SingleLineCanonicalLe_bounded_independent_of_x`, `logHeight₁_two_pow_ge`)**:
     Product-formula collapse under the common-line hypothesis of `P1SingleLineCanonicalLe` — when
     all places share a single global rational $m$-form line `F · s₀` (whereas at `m = 3` only the
     archimedean $L^{2/3}$-integrable space collapses to `X⁻² (X - 1)⁻²` while
     `P1ThreePuncturesCanonicalLe` permits independent logarithmic sections at finite places),
     bounding `P1SingleLineCanonicalLe` by an `x`-independent constant while
     `logHeight₁ ((2 : F)^N) → +∞`.
   * **Barrier 3 (`alpogeIsDisc_zero_of_ne_zero`, `alpogeHeightLe_zero_every_bound`)**:
     Unbounded-below degeneracy (`sInf = -∞`) of Alpöge's verbatim `IsDisc 0` and `HeightLe 0`
     (`SharpMordellConjecture.lean` lines 47–60) over `F⸨X⸩` via `laurentScaleAlgHom`.
   * **Barrier 4 (`bostCauchyJet_sign_reversal`, `bostCauchyJet_cannot_upper_bound_discHeight`,
     `det_balancedWronskianMatrix_eq`, `wronskian_productFormula_mu_cancellation`)**:
     Bost Cauchy-jet comparison sign reversal ($H_{\mathrm{forms}} \le m H_{\mathrm{disc}} + C m$)
     and exact $\mu$-cancellation in Hasse–Schmidt Wronskian determinants.
-/

set_option autoImplicit false

noncomputable section

namespace TruthMines.LogarithmicPluriformShtukaBarriers

open NumberField Height Polynomial MeasureTheory KaehlerDifferential Module
open scoped LaurentSeries ENNReal NNReal nonZeroDivisors

/-! ## 1. Logarithmic Product Formula and Exact Prime-Ideal Radical Identity -/

/-- **Logarithmic Product Formula over an arbitrary number field `F`**:
for every nonzero element `x ∈ F^\times`,
`(∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v x)) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0`. -/
theorem sum_infinitePlace_add_finsum_finitePlace_log_eq_zero
    {F : Type*} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v x)) +
      (∑ᶠ w : FinitePlace F, Real.log (w x)) = 0 := by
  classical
  have hfin : (fun w : FinitePlace F => w x).HasFiniteMulSupport :=
    FinitePlace.hasFiniteMulSupport hx
  let S : Finset (FinitePlace F) := hfin.toFinset
  have hmul_sub : Function.mulSupport (fun w : FinitePlace F => w x) ⊆ (S : Set (FinitePlace F)) := by
    intro w hw
    exact Set.Finite.mem_toFinset hfin |>.mpr hw
  have hadd_sub : Function.support (fun w : FinitePlace F => Real.log (w x)) ⊆
      (S : Set (FinitePlace F)) := by
    intro w hw
    rw [Function.mem_support] at hw
    refine Set.Finite.mem_toFinset hfin |>.mpr ?_
    rw [Function.mem_mulSupport]
    intro h1
    apply hw
    rw [h1, Real.log_one]
  have hprod_eq : (∏ᶠ w : FinitePlace F, w x) = ∏ w ∈ S, w x :=
    finprod_eq_prod_of_mulSupport_subset _ hmul_sub
  have hsum_eq : (∑ᶠ w : FinitePlace F, Real.log (w x)) = ∑ w ∈ S, Real.log (w x) :=
    finsum_eq_sum_of_support_subset _ hadd_sub
  have hpf := congrArg Real.log (NumberField.prod_abs_eq_one hx)
  rw [Real.log_one, hprod_eq] at hpf
  have hinf_pos : ∀ v : InfinitePlace F, 0 < v x :=
    fun v => InfinitePlace.pos_iff.mpr hx
  have hfin_pos : ∀ w : FinitePlace F, 0 < w x :=
    fun w => FinitePlace.pos_iff.mpr hx
  have hprod1_pos : 0 < ∏ v : InfinitePlace F, v x ^ v.mult :=
    Finset.prod_pos fun v _ => pow_pos (hinf_pos v) v.mult
  have hprod2_pos : 0 < ∏ w ∈ S, w x :=
    Finset.prod_pos fun w _ => hfin_pos w
  rw [Real.log_mul (ne_of_gt hprod1_pos) (ne_of_gt hprod2_pos),
    Real.log_prod (fun v _ => ne_of_gt (pow_pos (hinf_pos v) v.mult)),
    Real.log_prod (fun w _ => ne_of_gt (hfin_pos w))] at hpf
  simp only [Real.log_pow] at hpf
  rw [hsum_eq]
  exact hpf

/-- Alpöge's verbatim `absoluteLogHeight` (`AbcInequalityFields.lean` line 16). -/
def alpogeAbsoluteLogHeight {F : Type*} [Field F] [NumberField F] (x : F) : ℝ :=
  Height.logHeight₁ x / (Module.finrank ℚ F : ℝ)

/-- Alpöge's verbatim `logarithmicRadical` (`AbcInequalityFields.lean` line 18). -/
def alpogeLogarithmicRadical {F : Type*} [Field F] [NumberField F] (x : F) : ℝ :=
  (∑ᶠ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
      (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    Real.log (Ideal.absNorm v.asIdeal)) / (Module.finrank ℚ F : ℝ)

/-- Alpöge's verbatim `SharpInequalityAt` (`AbcInequalityFields.lean` line 46):
the $(1 + \varepsilon)$ number-field $abc$ inequality in degree `d` with additive constant `C`. -/
def AlpogeSharpAbcInequalityAt (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ x : F, x ≠ 0 → x ≠ 1 →
      alpogeAbsoluteLogHeight x ≤
        (1 + ε) * (alpogeLogarithmicRadical x + Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)) + C

/-- A finite place `w` of `F` takes value `≠ 1` at `y ∈ F^\times` if and only if the
corresponding maximal ideal `w.maximalIdeal` has valuation `≠ 1` at `y`. -/
theorem finitePlace_ne_one_iff_valuation_ne_one
    {F : Type*} [Field F] [NumberField F] (w : FinitePlace F) {y : F} (hy : y ≠ 0) :
    w y ≠ 1 ↔ w.maximalIdeal.valuation F y ≠ 1 := by
  have heq : w y = (WithZeroMulInt.toNNReal
      (HeightOneSpectrum.absNorm_ne_zero w.maximalIdeal)
      (w.maximalIdeal.valuation F y) : ℝ) := by
    rw [← FinitePlace.norm_embedding_eq w y, FinitePlace.norm_embedding,
      HeightOneSpectrum.adicAbv_def]
  rw [heq, ne_eq, ne_eq]
  refine not_congr ?_
  have h1 : ((WithZeroMulInt.toNNReal
      (HeightOneSpectrum.absNorm_ne_zero w.maximalIdeal)
      (w.maximalIdeal.valuation F y) : ℝ≥0) : ℝ) = 1 ↔
      WithZeroMulInt.toNNReal
        (HeightOneSpectrum.absNorm_ne_zero w.maximalIdeal)
        (w.maximalIdeal.valuation F y) = 1 := NNReal.coe_eq_one
  rw [h1]
  have _ := hy
  exact WithZeroMulInt.toNNReal_eq_one_iff
    (w.maximalIdeal.valuation F y)
    (HeightOneSpectrum.absNorm_ne_zero w.maximalIdeal)
    (ne_of_gt (HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal))

/-- The exact finite set of bad prime ideals of `(P¹_F, {0, 1, ∞}, x)` for `x ∈ F \ {0, 1}`,
matching the support of `alpogeLogarithmicRadical x`. -/
noncomputable def badPrimesThreePunctures {F : Type*} [Field F] [NumberField F] {x : F}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) := by
  classical
  exact ((FinitePlace.hasFiniteMulSupport hx0).toFinset ∪
    (FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr hx1)).toFinset).map
    FinitePlace.equivHeightOneSpectrum.toEmbedding

theorem mem_badPrimesThreePunctures_iff {F : Type*} [Field F] [NumberField F] {x : F}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    v ∈ badPrimesThreePunctures hx0 hx1 ↔
      (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) := by
  classical
  let w : FinitePlace F := FinitePlace.equivHeightOneSpectrum.symm v
  have hw_max : w.maximalIdeal = v := FinitePlace.maximalIdeal_mk v
  have hw_app : FinitePlace.equivHeightOneSpectrum w = v := hw_max
  unfold badPrimesThreePunctures
  rw [Finset.mem_map]
  constructor
  · rintro ⟨w', hw', rfl⟩
    rcases Finset.mem_union.mp hw' with h1 | h2
    · have h1' : w' x ≠ 1 :=
        Function.mem_mulSupport.mp (((FinitePlace.hasFiniteMulSupport hx0).mem_toFinset).mp h1)
      exact Or.inl ((finitePlace_ne_one_iff_valuation_ne_one w' hx0).mp h1')
    · have h2' : w' (x - 1) ≠ 1 :=
        Function.mem_mulSupport.mp
          (((FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr hx1)).mem_toFinset).mp h2)
      exact Or.inr ((finitePlace_ne_one_iff_valuation_ne_one w' (sub_ne_zero.mpr hx1)).mp h2')
  · intro hval
    refine ⟨w, Finset.mem_union.mpr ?_, hw_app⟩
    rcases hval with h1 | h2
    · refine Or.inl (((FinitePlace.hasFiniteMulSupport hx0).mem_toFinset).mpr
        (Function.mem_mulSupport.mpr ((finitePlace_ne_one_iff_valuation_ne_one w hx0).mpr ?_)))
      rwa [hw_max]
    · refine Or.inr
        (((FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr hx1)).mem_toFinset).mpr
          (Function.mem_mulSupport.mpr
            ((finitePlace_ne_one_iff_valuation_ne_one w (sub_ne_zero.mpr hx1)).mpr ?_)))
      rwa [hw_max]

/-- Exact equality between the finite bad-prime sum of `SharpMordellConjecture.bound` on
`(P¹_F, {0, 1, ∞}, x)` and `[F : ℚ] * alpogeLogarithmicRadical x`. -/
theorem badPrimesLogSum_eq_finrank_mul_logarithmicRadical
    {F : Type*} [Field F] [NumberField F] {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (∑ l ∈ badPrimesThreePunctures hx0 hx1, Real.log (Ideal.absNorm l.asIdeal)) =
      (Module.finrank ℚ F : ℝ) * alpogeLogarithmicRadical x := by
  unfold alpogeLogarithmicRadical
  have hdeg_pos : 0 < (Module.finrank ℚ F : ℝ) := by
    have : 0 < Module.finrank ℚ F := by
      rw [← NumberField.totalWeight_eq_finrank]
      exact NumberField.totalWeight_pos F
    exact Nat.cast_pos.mpr this
  rw [mul_div_cancel₀ _ (ne_of_gt hdeg_pos)]
  symm
  exact finsum_cond_eq_sum_of_cond_iff _
    (fun {v} _ => (mem_badPrimesThreePunctures_iff hx0 hx1 v).symm)

/-! ## 2. Shifted and Scaled Nonarchimedean Gauss Valuation Subrings on `RatFunc F` -/

section ShiftedScaledGauss

variable {F : Type*} [Field F]

private theorem comp_X_add_C_ne_zero {p : F[X]} (hp : p ≠ 0) (c₀ : F) :
    p.comp (Polynomial.X + Polynomial.C c₀) ≠ 0 := by
  intro h0
  have hback := congrArg (fun q : F[X] => q.comp (Polynomial.X - Polynomial.C c₀)) h0
  simp only [Polynomial.zero_comp, Polynomial.comp_assoc, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X] at hback
  exact hp hback

/-- Shifted and scaled polynomial Gauss `MonoidWithZeroHom`:
`p ↦ (p.comp (X + C c₀)).gaussNorm v r` (`r > 0`). -/
def polyShiftedGaussHom (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v)
    (c₀ : F) {r : ℝ} (hr : 0 < r) : F[X] →*₀ ℝ where
  toFun p := (p.comp (Polynomial.X + Polynomial.C c₀)).gaussNorm v r
  map_zero' := by simp
  map_one' := by
    rw [Polynomial.one_comp, ← Polynomial.C_1, Polynomial.gaussNorm_C, v.map_one]
  map_mul' p q := by
    rw [Polynomial.mul_comp, Polynomial.gaussNorm_mul hna hr]

private theorem polyShiftedGaussHom_pos (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v)
    (c₀ : F) {r : ℝ} (hr : 0 < r) {p : F[X]} (hp : p ≠ 0) :
    0 < polyShiftedGaussHom v hna c₀ hr p := by
  have hq : p.comp (Polynomial.X + Polynomial.C c₀) ≠ 0 := comp_X_add_C_ne_zero hp c₀
  have hnonneg : 0 ≤ (p.comp (Polynomial.X + Polynomial.C c₀)).gaussNorm v r :=
    (p.comp (Polynomial.X + Polynomial.C c₀)).gaussNorm_nonneg v (le_of_lt hr)
  have hne : (p.comp (Polynomial.X + Polynomial.C c₀)).gaussNorm v r ≠ 0 := by
    intro h0
    apply hq
    exact (Polynomial.gaussNorm_eq_zero_iff v _
      (fun _ hx => (AbsoluteValue.eq_zero v).mp hx) hr).mp h0
  exact lt_of_le_of_ne hnonneg hne.symm

private theorem polyShiftedGaussHom_mem_nonZeroDivisors
    (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v) (c₀ : F) {r : ℝ} (hr : 0 < r) :
    F[X]⁰ ≤ ℝ⁰.comap (polyShiftedGaussHom v hna c₀ hr) := by
  intro p hp
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
  exact ne_of_gt (polyShiftedGaussHom_pos v hna c₀ hr (mem_nonZeroDivisors_iff_ne_zero.mp hp))

/-- Extension of the shifted/scaled $v$-adic Gauss norm to `RatFunc F`. -/
def gaussRatFuncShifted (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v)
    (c₀ : F) {r : ℝ} (hr : 0 < r) : RatFunc F →*₀ ℝ :=
  RatFunc.liftMonoidWithZeroHom (polyShiftedGaussHom v hna c₀ hr)
    (polyShiftedGaussHom_mem_nonZeroDivisors v hna c₀ hr)

theorem gaussRatFuncShifted_div (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v)
    (c₀ : F) {r : ℝ} (hr : 0 < r) (p q : F[X]) :
    gaussRatFuncShifted v hna c₀ hr
      (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q) =
      (p.comp (Polynomial.X + Polynomial.C c₀)).gaussNorm v r /
        (q.comp (Polynomial.X + Polynomial.C c₀)).gaussNorm v r :=
  RatFunc.liftMonoidWithZeroHom_apply_div (polyShiftedGaussHom v hna c₀ hr)
    (polyShiftedGaussHom_mem_nonZeroDivisors v hna c₀ hr) p q

theorem gaussRatFuncShifted_algebraMap (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v)
    (c₀ : F) {r : ℝ} (hr : 0 < r) (p : F[X]) :
    gaussRatFuncShifted v hna c₀ hr (algebraMap F[X] (RatFunc F) p) =
      (p.comp (Polynomial.X + Polynomial.C c₀)).gaussNorm v r := by
  have h := gaussRatFuncShifted_div v hna c₀ hr p 1
  have h1 : (1 : F[X]).gaussNorm v r = 1 := by
    rw [← Polynomial.C_1, Polynomial.gaussNorm_C, v.map_one]
  simpa [Polynomial.one_comp, h1] using h

theorem gaussRatFuncShifted_C (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v)
    (c₀ : F) {r : ℝ} (hr : 0 < r) (a : F) :
    gaussRatFuncShifted v hna c₀ hr (algebraMap F (RatFunc F) a) = v a := by
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, gaussRatFuncShifted_algebraMap,
    Polynomial.C_comp, Polynomial.gaussNorm_C]

theorem gaussRatFuncShifted_nonneg (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v)
    (c₀ : F) {r : ℝ} (hr : 0 < r) (f : RatFunc F) :
    0 ≤ gaussRatFuncShifted v hna c₀ hr f := by
  rw [← RatFunc.num_div_denom f, gaussRatFuncShifted_div]
  exact div_nonneg ((f.num.comp _).gaussNorm_nonneg v (le_of_lt hr))
    ((f.denom.comp _).gaussNorm_nonneg v (le_of_lt hr))

theorem gaussRatFuncShifted_neg (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v)
    (c₀ : F) {r : ℝ} (hr : 0 < r) (f : RatFunc F) :
    gaussRatFuncShifted v hna c₀ hr (-f) = gaussRatFuncShifted v hna c₀ hr f := by
  have hneg1 : gaussRatFuncShifted v hna c₀ hr (-1) = 1 := by
    have : (-1 : RatFunc F) = algebraMap F (RatFunc F) (-1 : F) := by simp
    rw [this, gaussRatFuncShifted_C, v.map_neg, v.map_one]
  calc
    gaussRatFuncShifted v hna c₀ hr (-f)
        = gaussRatFuncShifted v hna c₀ hr ((-1) * f) := by ring_nf
    _ = gaussRatFuncShifted v hna c₀ hr (-1) * gaussRatFuncShifted v hna c₀ hr f := map_mul _ _ _
    _ = gaussRatFuncShifted v hna c₀ hr f := by rw [hneg1, one_mul]

theorem gaussRatFuncShifted_add_le (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v)
    (c₀ : F) {r : ℝ} (hr : 0 < r) (f g : RatFunc F) :
    gaussRatFuncShifted v hna c₀ hr (f + g) ≤
      max (gaussRatFuncShifted v hna c₀ hr f) (gaussRatFuncShifted v hna c₀ hr g) := by
  have hqf : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hqg : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hmap_qf : algebraMap F[X] (RatFunc F) f.denom ≠ 0 :=
    fun h => hqf ((RatFunc.algebraMap_injective F) (by simpa using h))
  have hmap_qg : algebraMap F[X] (RatFunc F) g.denom ≠ 0 :=
    fun h => hqg ((RatFunc.algebraMap_injective F) (by simpa using h))
  have hsum : f + g =
      algebraMap F[X] (RatFunc F) (f.num * g.denom + f.denom * g.num) /
        algebraMap F[X] (RatFunc F) (f.denom * g.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
    rw [div_add_div _ _ hmap_qf hmap_qg]
    simp [map_add, map_mul]
  have hdf_pos : 0 < (f.denom.comp (Polynomial.X + Polynomial.C c₀)).gaussNorm v r :=
    polyShiftedGaussHom_pos v hna c₀ hr hqf
  have hdg_pos : 0 < (g.denom.comp (Polynomial.X + Polynomial.C c₀)).gaussNorm v r :=
    polyShiftedGaussHom_pos v hna c₀ hr hqg
  have hden_pos : 0 < ((f.denom * g.denom).comp (Polynomial.X + Polynomial.C c₀)).gaussNorm v r := by
    rw [Polynomial.mul_comp, Polynomial.gaussNorm_mul hna hr]
    exact mul_pos hdf_pos hdg_pos
  rw [hsum, gaussRatFuncShifted_div, div_le_iff₀ hden_pos]
  calc
    ((f.num * g.denom + f.denom * g.num).comp (Polynomial.X + Polynomial.C c₀)).gaussNorm v r
        ≤ max (((f.num * g.denom).comp (Polynomial.X + Polynomial.C c₀)).gaussNorm v r)
            (((f.denom * g.num).comp (Polynomial.X + Polynomial.C c₀)).gaussNorm v r) := by
          rw [Polynomial.add_comp]
          exact Polynomial.isNonarchimedean_gaussNorm v hna (le_of_lt hr) _ _
    _ = max (gaussRatFuncShifted v hna c₀ hr f *
            ((f.denom * g.denom).comp (Polynomial.X + Polynomial.C c₀)).gaussNorm v r)
          (gaussRatFuncShifted v hna c₀ hr g *
            ((f.denom * g.denom).comp (Polynomial.X + Polynomial.C c₀)).gaussNorm v r) := by
          have hf_val : gaussRatFuncShifted v hna c₀ hr f =
              (f.num.comp (Polynomial.X + Polynomial.C c₀)).gaussNorm v r /
                (f.denom.comp (Polynomial.X + Polynomial.C c₀)).gaussNorm v r := by
            conv_lhs => rw [← RatFunc.num_div_denom f]
            exact gaussRatFuncShifted_div v hna c₀ hr f.num f.denom
          have hg_val : gaussRatFuncShifted v hna c₀ hr g =
              (g.num.comp (Polynomial.X + Polynomial.C c₀)).gaussNorm v r /
                (g.denom.comp (Polynomial.X + Polynomial.C c₀)).gaussNorm v r := by
            conv_lhs => rw [← RatFunc.num_div_denom g]
            exact gaussRatFuncShifted_div v hna c₀ hr g.num g.denom
          have h1 : ((f.num * g.denom).comp (Polynomial.X + Polynomial.C c₀)).gaussNorm v r =
              gaussRatFuncShifted v hna c₀ hr f *
                ((f.denom * g.denom).comp (Polynomial.X + Polynomial.C c₀)).gaussNorm v r := by
            rw [hf_val, Polynomial.mul_comp, Polynomial.mul_comp,
              Polynomial.gaussNorm_mul hna hr, Polynomial.gaussNorm_mul hna hr]
            field_simp [ne_of_gt hdf_pos]
          have h2 : ((f.denom * g.num).comp (Polynomial.X + Polynomial.C c₀)).gaussNorm v r =
              gaussRatFuncShifted v hna c₀ hr g *
                ((f.denom * g.denom).comp (Polynomial.X + Polynomial.C c₀)).gaussNorm v r := by
            rw [hg_val, Polynomial.mul_comp, Polynomial.mul_comp,
              Polynomial.gaussNorm_mul hna hr, Polynomial.gaussNorm_mul hna hr]
            field_simp [ne_of_gt hdg_pos]
          rw [h1, h2]
    _ = max (gaussRatFuncShifted v hna c₀ hr f) (gaussRatFuncShifted v hna c₀ hr g) *
          ((f.denom * g.denom).comp (Polynomial.X + Polynomial.C c₀)).gaussNorm v r :=
          (max_mul_of_nonneg _ _ (le_of_lt hden_pos)).symm

/-- The shifted/scaled $v$-adic Gauss valuation subring
`W_{v, c₀, r} = {f ∈ F(X) : ‖f‖_{v, c₀, r} ≤ 1}`. -/
def gaussValuationSubringShifted (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v)
    (c₀ : F) {r : ℝ} (hr : 0 < r) : ValuationSubring (RatFunc F) where
  carrier := {f : RatFunc F | gaussRatFuncShifted v hna c₀ hr f ≤ 1}
  mul_mem' {f g} hf hg := by
    change gaussRatFuncShifted v hna c₀ hr f ≤ 1 at hf
    change gaussRatFuncShifted v hna c₀ hr g ≤ 1 at hg
    change gaussRatFuncShifted v hna c₀ hr (f * g) ≤ 1
    rw [map_mul]
    have hg0 : 0 ≤ gaussRatFuncShifted v hna c₀ hr g := gaussRatFuncShifted_nonneg v hna c₀ hr g
    nlinarith
  one_mem' := by
    change gaussRatFuncShifted v hna c₀ hr 1 ≤ 1
    rw [map_one]
  add_mem' {f g} hf hg :=
    (gaussRatFuncShifted_add_le v hna c₀ hr f g).trans (max_le hf hg)
  zero_mem' := by
    change gaussRatFuncShifted v hna c₀ hr 0 ≤ 1
    rw [map_zero]
    exact zero_le_one
  neg_mem' {f} hf := by
    change gaussRatFuncShifted v hna c₀ hr (-f) ≤ 1
    rwa [gaussRatFuncShifted_neg]
  mem_or_inv_mem' f := by
    by_cases hf : gaussRatFuncShifted v hna c₀ hr f ≤ 1
    · exact Or.inl hf
    · right
      have hgt : 1 < gaussRatFuncShifted v hna c₀ hr f := lt_of_not_ge hf
      change gaussRatFuncShifted v hna c₀ hr f⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_lt hgt)

theorem algebraMap_mem_gaussValuationSubringShifted_iff
    (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v) (c₀ : F) {r : ℝ} (hr : 0 < r) (a : F) :
    algebraMap F (RatFunc F) a ∈ gaussValuationSubringShifted v hna c₀ hr ↔ v a ≤ 1 := by
  change gaussRatFuncShifted v hna c₀ hr (algebraMap F (RatFunc F) a) ≤ 1 ↔ v a ≤ 1
  rw [gaussRatFuncShifted_C]

/-- Radius-`r` nonarchimedean Gauss norm derivative bound:
`q.derivative.gaussNorm v r ≤ r⁻¹ * q.gaussNorm v r` (`r > 0`). -/
theorem poly_gaussNorm_radius_derivative_le (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v)
    {r : ℝ} (hr : 0 < r) (q : F[X]) :
    q.derivative.gaussNorm v r ≤ r⁻¹ * q.gaussNorm v r := by
  obtain ⟨i, hi⟩ := Polynomial.exists_eq_gaussNorm v r q.derivative
  rw [hi, Polynomial.coeff_derivative, ← Nat.cast_add_one, v.map_mul]
  have hnat : v ((i + 1 : ℕ) : F) ≤ 1 :=
    hna.apply_natCast_le_one (by simp) v.map_one
  have hr_pow : r ^ i = r⁻¹ * r ^ (i + 1) := by
    rw [pow_succ', inv_mul_cancel_left₀ (ne_of_gt hr)]
  calc
    v (q.coeff (i + 1)) * v ((i + 1 : ℕ) : F) * r ^ i
        ≤ v (q.coeff (i + 1)) * 1 * r ^ i := by
          gcongr
    _ = r⁻¹ * (v (q.coeff (i + 1)) * r ^ (i + 1)) := by
          rw [mul_one, hr_pow]
          ring
    _ ≤ r⁻¹ * q.gaussNorm v r :=
          mul_le_mul_of_nonneg_left (q.le_gaussNorm v (le_of_lt hr) (i + 1))
            (inv_nonneg.mpr (le_of_lt hr))

/-- Logarithmic derivative bound in the shifted/scaled Gauss norm:
`‖u⁻¹ * (du / dX)‖_{v, c₀, r} ≤ r⁻¹`. -/
theorem gaussRatFuncShifted_logDeriv_le (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v)
    (c₀ : F) {r : ℝ} (hr : 0 < r) (u : RatFunc F) :
    gaussRatFuncShifted v hna c₀ hr (u⁻¹ * ratFuncDeriv F u) ≤ r⁻¹ := by
  by_cases hu : u = 0
  · subst hu
    simp [le_of_lt (inv_pos.mpr hr)]
  · have hqu : u.denom ≠ 0 := RatFunc.denom_ne_zero u
    have hpu : u.num ≠ 0 := by
      intro h0
      apply hu
      rw [← RatFunc.num_div_denom u, h0, map_zero, zero_div]
    have hmp : algebraMap F[X] (RatFunc F) u.num ≠ 0 :=
      fun h => hpu ((RatFunc.algebraMap_injective F) (by simpa using h))
    have hmq : algebraMap F[X] (RatFunc F) u.denom ≠ 0 :=
      fun h => hqu ((RatFunc.algebraMap_injective F) (by simpa using h))
    have hlog : u⁻¹ * ratFuncDeriv F u =
        algebraMap F[X] (RatFunc F) (u.num.derivative * u.denom - u.num * u.denom.derivative) /
          algebraMap F[X] (RatFunc F) (u.num * u.denom) := by
      have hu_inv : u⁻¹ =
          (algebraMap F[X] (RatFunc F) u.num / algebraMap F[X] (RatFunc F) u.denom)⁻¹ :=
        congrArg Inv.inv (RatFunc.num_div_denom u).symm
      have hd_eq : ratFuncDeriv F u =
          algebraMap F[X] (RatFunc F) (u.num.derivative * u.denom - u.num * u.denom.derivative) /
            algebraMap F[X] (RatFunc F) (u.denom ^ 2) := rfl
      rw [hu_inv, hd_eq, inv_div, map_pow, map_mul]
      field_simp [hmp, hmq]
    let p_c := u.num.comp (Polynomial.X + Polynomial.C c₀)
    let q_c := u.denom.comp (Polynomial.X + Polynomial.C c₀)
    have hp_pos : 0 < p_c.gaussNorm v r := polyShiftedGaussHom_pos v hna c₀ hr hpu
    have hq_pos : 0 < q_c.gaussNorm v r := polyShiftedGaussHom_pos v hna c₀ hr hqu
    have hp_deriv : (u.num.derivative).comp (Polynomial.X + Polynomial.C c₀) = p_c.derivative := by
      dsimp [p_c]
      rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_C, add_zero, one_mul]
    have hq_deriv : (u.denom.derivative).comp (Polynomial.X + Polynomial.C c₀) = q_c.derivative := by
      dsimp [q_c]
      rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_C, add_zero, one_mul]
    rw [hlog, gaussRatFuncShifted_div, Polynomial.mul_comp, Polynomial.gaussNorm_mul hna hr]
    change _ / (p_c.gaussNorm v r * q_c.gaussNorm v r) ≤ r⁻¹
    rw [div_le_iff₀ (mul_pos hp_pos hq_pos)]
    have hcomp_num :
        (u.num.derivative * u.denom - u.num * u.denom.derivative).comp
            (Polynomial.X + Polynomial.C c₀) =
          p_c.derivative * q_c + (-(p_c * q_c.derivative)) := by
      rw [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.mul_comp, hp_deriv, hq_deriv,
        sub_eq_add_neg]
    have hneg_norm : (-(p_c * q_c.derivative)).gaussNorm v r =
        (p_c * q_c.derivative).gaussNorm v r := by
      have : (-(p_c * q_c.derivative)) = (-1 : F[X]) * (p_c * q_c.derivative) := by ring
      rw [this, Polynomial.gaussNorm_mul hna hr, ← Polynomial.C_1, ← Polynomial.C_neg,
        Polynomial.gaussNorm_C, v.map_neg, v.map_one, one_mul]
    calc
      ((u.num.derivative * u.denom - u.num * u.denom.derivative).comp
          (Polynomial.X + Polynomial.C c₀)).gaussNorm v r
          ≤ max ((p_c.derivative * q_c).gaussNorm v r)
              ((-(p_c * q_c.derivative)).gaussNorm v r) := by
            rw [hcomp_num]
            exact Polynomial.isNonarchimedean_gaussNorm v hna (le_of_lt hr) _ _
      _ = max (p_c.derivative.gaussNorm v r * q_c.gaussNorm v r)
            (p_c.gaussNorm v r * q_c.derivative.gaussNorm v r) := by
            rw [hneg_norm, Polynomial.gaussNorm_mul hna hr, Polynomial.gaussNorm_mul hna hr]
      _ ≤ r⁻¹ * (p_c.gaussNorm v r * q_c.gaussNorm v r) := by
            refine max_le ?_ ?_
            · calc
                p_c.derivative.gaussNorm v r * q_c.gaussNorm v r
                    ≤ (r⁻¹ * p_c.gaussNorm v r) * q_c.gaussNorm v r :=
                      mul_le_mul_of_nonneg_right
                        (poly_gaussNorm_radius_derivative_le v hna hr p_c) (le_of_lt hq_pos)
                _ = r⁻¹ * (p_c.gaussNorm v r * q_c.gaussNorm v r) := by ring
            · calc
                p_c.gaussNorm v r * q_c.derivative.gaussNorm v r
                    ≤ p_c.gaussNorm v r * (r⁻¹ * q_c.gaussNorm v r) :=
                      mul_le_mul_of_nonneg_left
                        (poly_gaussNorm_radius_derivative_le v hna hr q_c) (le_of_lt hp_pos)
                _ = r⁻¹ * (p_c.gaussNorm v r * q_c.gaussNorm v r) := by ring

/-- **Shifted/scaled Gauss norm converse for `IsLogarithmicPluriform`**:
if `s • (dX)^⊗m` is logarithmic at `v`, then `‖s‖_{v, c₀, r} ≤ (r⁻¹)^m` for every `c₀ ∈ F`
and every `r > 0`. -/
theorem isLogarithmicPluriform_imp_gaussRatFuncShifted_le
    (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v) (c₀ : F) {r : ℝ} (hr : 0 < r)
    {m : ℕ} (s : RatFunc F)
    (hlog : IsLogarithmicPluriform
      (s • pluriformPower F m (KaehlerDifferential.D F (RatFunc F) RatFunc.X)) v) :
    gaussRatFuncShifted v hna c₀ hr s ≤ (r⁻¹) ^ m := by
  obtain ⟨c, hcW, u, heq⟩ :=
    hlog (gaussValuationSubringShifted v hna c₀ hr)
      (algebraMap_mem_gaussValuationSubringShifted_iff v hna c₀ hr)
  have hcon := congrArg (contractPluriform F m) heq
  simp only [map_smul, contractPluriform_pluriformPower,
    Derivation.liftKaehlerDifferential_comp_D, ratFuncDeriv_X, one_pow,
    smul_eq_mul, mul_one] at hcon
  have hc_le : gaussRatFuncShifted v hna c₀ hr c ≤ 1 := hcW
  have hpow_le : gaussRatFuncShifted v hna c₀ hr (u⁻¹ * ratFuncDeriv F u) ^ m ≤ (r⁻¹) ^ m :=
    pow_le_pow_left₀ (gaussRatFuncShifted_nonneg v hna c₀ hr _)
      (gaussRatFuncShifted_logDeriv_le v hna c₀ hr u) m
  rw [hcon, map_mul, map_pow]
  calc
    gaussRatFuncShifted v hna c₀ hr c *
        gaussRatFuncShifted v hna c₀ hr (u⁻¹ * ratFuncDeriv F u) ^ m
        ≤ 1 * (r⁻¹) ^ m :=
          mul_le_mul hc_le hpow_le
            (pow_nonneg (gaussRatFuncShifted_nonneg v hna c₀ hr _) m) zero_le_one
    _ = (r⁻¹) ^ m := one_mul _

private theorem nonarchimedean_finset_sum_le {ι : Type*} (v : AbsoluteValue F ℝ)
    (hna : IsNonarchimedean v) (S : Finset ι) (f : ι → F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ S, v (f i) ≤ B) :
    v (∑ i ∈ S, f i) ≤ B := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hB
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hna _ _).trans
        (max_le (h a (Finset.mem_insert_self a s))
          (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Pointwise evaluation bound in the radius-`r` Gauss norm:
if `v y ≤ r` (`0 ≤ r`), then `v (q.eval y) ≤ q.gaussNorm v r`. -/
theorem abv_eval_le_gaussNorm (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v)
    (q : F[X]) {y : F} {r : ℝ} (hr : 0 ≤ r) (hy : v y ≤ r) :
    v (q.eval y) ≤ q.gaussNorm v r := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine nonarchimedean_finset_sum_le v hna q.support (fun i => q.coeff i * y ^ i)
    (q.gaussNorm_nonneg v hr) ?_
  intro i _
  rw [v.map_mul, map_pow]
  calc
    v (q.coeff i) * (v y) ^ i
        ≤ v (q.coeff i) * r ^ i :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v.nonneg y) hy i) (v.nonneg _)
    _ ≤ q.gaussNorm v r := q.le_gaussNorm v hr i

/-- Exact `r`-Gauss norm of a linear polynomial `X + C b`:
`(X + C b).gaussNorm v r = max r (v b)` for every `r ≥ 0` and every `b ∈ F`. -/
theorem gaussNorm_X_add_C (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v)
    (b : F) {r : ℝ} (hr : 0 ≤ r) :
    (Polynomial.X + Polynomial.C b).gaussNorm v r = max r (v b) := by
  have hX : (Polynomial.X : F[X]) = Polynomial.monomial 1 (1 : F) := by
    simp [Polynomial.monomial_one_one_eq_X]
  apply le_antisymm
  · calc
      (Polynomial.X + Polynomial.C b).gaussNorm v r
          ≤ max ((Polynomial.X : F[X]).gaussNorm v r) ((Polynomial.C b).gaussNorm v r) :=
            Polynomial.isNonarchimedean_gaussNorm v hna hr _ _
      _ = max r (v b) := by
            rw [hX, Polynomial.gaussNorm_monomial, v.map_one, pow_one, one_mul,
              Polynomial.gaussNorm_C]
  · refine max_le ?_ ?_
    · have h1 := (Polynomial.X + Polynomial.C b).le_gaussNorm v hr 1
      simpa using h1
    · have h0 := (Polynomial.X + Polynomial.C b).le_gaussNorm v hr 0
      simpa using h0

theorem gaussNorm_X_eq (v : AbsoluteValue F ℝ) {r : ℝ} :
    (Polynomial.X : F[X]).gaussNorm v r = r := by
  have hX : (Polynomial.X : F[X]) = Polynomial.monomial 1 (1 : F) := by
    simp [Polynomial.monomial_one_one_eq_X]
  rw [hX, Polynomial.gaussNorm_monomial, v.map_one, pow_one, one_mul]

private theorem gaussNorm_pow_eq (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v)
    {r : ℝ} (hr : 0 < r) (q : F[X]) (k : ℕ) :
    (q ^ k).gaussNorm v r = (q.gaussNorm v r) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, ← Polynomial.C_1, Polynomial.gaussNorm_C, v.map_one]
  | succ k ih => rw [pow_succ, pow_succ, Polynomial.gaussNorm_mul hna hr, ih]

/-- **Universal nonarchimedean evaluation bound for logarithmic pluriforms on `P¹ \ {0, 1, ∞}`**:
for **every** polynomial `P : F[X]` and **every** `k₀, k₁ : ℕ` (with no prior bound on `k₀`,
`k₁`, or `P.natDegree`), if `s = P(X) / (X^{k₀} (X - 1)^{k₁})` satisfies `IsLogarithmicPluriform`
at a nonarchimedean absolute value `v`, then for every `x ∈ F \ {0, 1}`,
`v (P.eval x / (x^{k₀} * (x - 1)^{k₁})) ≤ max(1, v x)^m * (v x)⁻¹^m * (v (x - 1))⁻¹^m`. -/
theorem nonarchimedean_threePunctures_section_le
    (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v) {m : ℕ}
    {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (P : F[X]) (k₀ k₁ : ℕ)
    (hlog : IsLogarithmicPluriform
      ((algebraMap F[X] (RatFunc F) P /
          (RatFunc.X ^ k₀ * (RatFunc.X - 1) ^ k₁)) •
        pluriformPower F m (KaehlerDifferential.D F (RatFunc F) RatFunc.X)) v) :
    v (P.eval x / (x ^ k₀ * (x - 1) ^ k₁)) ≤
      (max 1 (v x)) ^ m * (v x)⁻¹ ^ m * (v (x - 1))⁻¹ ^ m := by
  let D : F[X] := Polynomial.X ^ k₀ * (Polynomial.X - 1) ^ k₁
  have hD_map : algebraMap F[X] (RatFunc F) D = RatFunc.X ^ k₀ * (RatFunc.X - 1) ^ k₁ := by
    dsimp [D]
    simp [map_mul, map_pow, map_sub, RatFunc.algebraMap_X]
  let s : RatFunc F := algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) D
  have hs_eq : algebraMap F[X] (RatFunc F) P / (RatFunc.X ^ k₀ * (RatFunc.X - 1) ^ k₁) = s := by
    dsimp [s]; rw [hD_map]
  rw [hs_eq] at hlog
  have hvx_pos : 0 < v x := v.pos hx0
  have hvx1_pos : 0 < v (x - 1) := v.pos (sub_ne_zero.mpr hx1)
  have hden_pos : 0 < (v x) ^ k₀ * (v (x - 1)) ^ k₁ :=
    mul_pos (pow_pos hvx_pos k₀) (pow_pos hvx1_pos k₁)
  by_cases hvx1_eq : v x ≠ 1
  · have hstrict : v (x - 1) = max 1 (v x) := by
      have hsub : x - 1 = x + (-1 : F) := sub_eq_add_neg x 1
      have hne : v x ≠ v (-1 : F) := by simpa using hvx1_eq
      have heq := MvPowerSeries.ultrametric_strict v hna (fun a => (v.map_neg a).symm) hne
      rw [hsub, heq, v.map_neg, v.map_one, max_comm]
    have hshift := isLogarithmicPluriform_imp_gaussRatFuncShifted_le v hna 0 hvx_pos s hlog
    rw [gaussRatFuncShifted_div] at hshift
    have hP_comp : P.comp (Polynomial.X + Polynomial.C (0 : F)) = P := by simp
    have hD_comp : (D.comp (Polynomial.X + Polynomial.C (0 : F))).gaussNorm v (v x) =
        (v x) ^ k₀ * (v (x - 1)) ^ k₁ := by
      have hc : D.comp (Polynomial.X + Polynomial.C (0 : F)) = D := by simp
      rw [hc]
      dsimp [D]
      have hsub1 : (Polynomial.X - 1 : F[X]) = Polynomial.X + Polynomial.C (-1 : F) := by
        rw [sub_eq_add_neg, ← Polynomial.C_1, Polynomial.C_neg]
      rw [Polynomial.gaussNorm_mul hna hvx_pos, hsub1]
      rw [gaussNorm_pow_eq v hna hvx_pos, gaussNorm_X_eq,
        gaussNorm_pow_eq v hna hvx_pos,
        gaussNorm_X_add_C v hna (-1) (le_of_lt hvx_pos),
        v.map_neg, v.map_one, max_comm, hstrict]
    rw [hP_comp, hD_comp] at hshift
    have hPeval : v (P.eval x) ≤ P.gaussNorm v (v x) :=
      abv_eval_le_gaussNorm v hna P (le_of_lt hvx_pos) (le_refl _)
    calc
      v (P.eval x / (x ^ k₀ * (x - 1) ^ k₁))
          = v (P.eval x) / ((v x) ^ k₀ * (v (x - 1)) ^ k₁) := by
            rw [map_div₀, v.map_mul, map_pow, map_pow]
      _ ≤ P.gaussNorm v (v x) / ((v x) ^ k₀ * (v (x - 1)) ^ k₁) :=
            div_le_div_of_nonneg_right hPeval (le_of_lt hden_pos)
      _ ≤ (v x)⁻¹ ^ m := hshift
      _ = (max 1 (v x)) ^ m * (v x)⁻¹ ^ m * (v (x - 1))⁻¹ ^ m := by
            rw [hstrict]
            have hm_pos : 0 < max 1 (v x) := lt_of_lt_of_le zero_lt_one (le_max_left 1 (v x))
            rw [mul_comm ((max 1 (v x)) ^ m), mul_assoc, ← mul_pow,
              mul_inv_cancel₀ (ne_of_gt hm_pos), one_pow, mul_one]
  · rw [not_ne_iff] at hvx1_eq
    by_cases hv1_eq : v (x - 1) = 1
    · have hshift := isLogarithmicPluriform_imp_gaussRatFuncShifted_le v hna 0 zero_lt_one s hlog
      rw [gaussRatFuncShifted_div] at hshift
      have hP_comp : P.comp (Polynomial.X + Polynomial.C (0 : F)) = P := by simp
      have hD_comp : (D.comp (Polynomial.X + Polynomial.C (0 : F))).gaussNorm v 1 = 1 := by
        have hc : D.comp (Polynomial.X + Polynomial.C (0 : F)) = D := by simp
        rw [hc]
        dsimp [D]
        have hsub1 : (Polynomial.X - 1 : F[X]) = Polynomial.X + Polynomial.C (-1 : F) := by
          rw [sub_eq_add_neg, ← Polynomial.C_1, Polynomial.C_neg]
        rw [hsub1, Polynomial.gaussNorm_mul hna zero_lt_one,
          gaussNorm_pow_eq v hna zero_lt_one, gaussNorm_X_eq, one_pow,
          gaussNorm_pow_eq v hna zero_lt_one,
          gaussNorm_X_add_C v hna (-1) zero_le_one,
          v.map_neg, v.map_one, max_self, one_pow, mul_one]
      rw [hP_comp, hD_comp, div_one, inv_one, one_pow] at hshift
      have hPeval : v (P.eval x) ≤ P.gaussNorm v 1 :=
        abv_eval_le_gaussNorm v hna P zero_le_one (le_of_eq hvx1_eq)
      calc
        v (P.eval x / (x ^ k₀ * (x - 1) ^ k₁))
            = v (P.eval x) := by
              rw [map_div₀, v.map_mul, map_pow, map_pow, hvx1_eq, hv1_eq,
                one_pow, one_pow, mul_one, div_one]
        _ ≤ P.gaussNorm v 1 := hPeval
        _ ≤ 1 := hshift
        _ = (max 1 (v x)) ^ m * (v x)⁻¹ ^ m * (v (x - 1))⁻¹ ^ m := by
              rw [hvx1_eq, hv1_eq]
              simp
    · have hv1_le : v (x - 1) ≤ 1 := by
        have hsub : x - 1 = x + (-1 : F) := sub_eq_add_neg x 1
        calc
          v (x - 1) = v (x + (-1 : F)) := by rw [hsub]
          _ ≤ max (v x) (v (-1 : F)) := hna x (-1)
          _ = 1 := by rw [hvx1_eq, v.map_neg, v.map_one, max_self]
      have hshift := isLogarithmicPluriform_imp_gaussRatFuncShifted_le v hna 1 hvx1_pos s hlog
      rw [gaussRatFuncShifted_div] at hshift
      have hD_comp : (D.comp (Polynomial.X + Polynomial.C (1 : F))).gaussNorm v (v (x - 1)) =
          (v (x - 1)) ^ k₁ := by
        have hd_eq : D.comp (Polynomial.X + Polynomial.C (1 : F)) =
            (Polynomial.X + Polynomial.C (1 : F)) ^ k₀ * Polynomial.X ^ k₁ := by
          dsimp [D]
          rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp,
            Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp, Polynomial.C_1,
            add_sub_cancel_right]
        rw [hd_eq, Polynomial.gaussNorm_mul hna hvx1_pos,
          gaussNorm_pow_eq v hna hvx1_pos,
          gaussNorm_X_add_C v hna 1 (le_of_lt hvx1_pos),
          v.map_one, max_eq_right hv1_le, one_pow,
          gaussNorm_pow_eq v hna hvx1_pos, gaussNorm_X_eq, one_mul]
      rw [hD_comp] at hshift
      have hPeval_eq : P.eval x = (P.comp (Polynomial.X + Polynomial.C (1 : F))).eval (x - 1) := by
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          sub_add_cancel]
      have hPeval : v (P.eval x) ≤
          (P.comp (Polynomial.X + Polynomial.C (1 : F))).gaussNorm v (v (x - 1)) := by
        rw [hPeval_eq]
        exact abv_eval_le_gaussNorm v hna _ (le_of_lt hvx1_pos) (le_refl _)
      calc
        v (P.eval x / (x ^ k₀ * (x - 1) ^ k₁))
            = v (P.eval x) / (v (x - 1)) ^ k₁ := by
              rw [map_div₀, v.map_mul, map_pow, map_pow, hvx1_eq, one_pow, one_mul]
        _ ≤ (P.comp (Polynomial.X + Polynomial.C (1 : F))).gaussNorm v (v (x - 1)) /
              (v (x - 1)) ^ k₁ :=
              div_le_div_of_nonneg_right hPeval (pow_nonneg (le_of_lt hvx1_pos) k₁)
        _ ≤ (v (x - 1))⁻¹ ^ m := hshift
        _ = (max 1 (v x)) ^ m * (v x)⁻¹ ^ m * (v (x - 1))⁻¹ ^ m := by
              rw [hvx1_eq]
              simp


/-- A polynomial has unit-radius $v$-adic Gauss norm at most `1` if and only if every coefficient
has $v$-adic absolute value at most `1`. -/
theorem poly_gaussNorm_one_le_one_iff (v : AbsoluteValue F ℝ) (P : F[X]) :
    P.gaussNorm v 1 ≤ 1 ↔ ∀ i : ℕ, v (P.coeff i) ≤ 1 := by
  constructor
  · intro h i
    have hle := P.le_gaussNorm v zero_le_one i
    rw [one_pow, mul_one] at hle
    exact hle.trans h
  · intro h
    obtain ⟨i, hi⟩ := Polynomial.exists_eq_gaussNorm v 1 P
    rw [hi, one_pow, mul_one]
    exact h i

/-- At unit radius `r = 1`, every denominator polynomial `X^{k₀} * (X - 1)^{k₁}` has $v$-adic
Gauss norm equal to `1` for any nonarchimedean absolute value `v`. -/
theorem gaussNorm_one_X_pow_mul_X_sub_one_pow (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v)
    (k₀ k₁ : ℕ) :
    (Polynomial.X ^ k₀ * (Polynomial.X - 1) ^ k₁ : F[X]).gaussNorm v 1 = 1 := by
  have hsub1 : (Polynomial.X - 1 : F[X]) = Polynomial.X + Polynomial.C (-1 : F) := by
    rw [sub_eq_add_neg, ← Polynomial.C_1, Polynomial.C_neg]
  rw [hsub1, Polynomial.gaussNorm_mul hna zero_lt_one,
    gaussNorm_pow_eq v hna zero_lt_one, gaussNorm_X_eq, one_pow,
    gaussNorm_pow_eq v hna zero_lt_one,
    gaussNorm_X_add_C v hna (-1) zero_le_one,
    v.map_neg, v.map_one, max_self, one_pow, mul_one]

/-- **Exact finite-place coefficient characterization on $(\mathbb{P}^1_F, \{0, 1, \infty\})$**:
for any nonarchimedean absolute value `v` on `F` and any polynomial `P : F[X]` of degree at most
`m`, the logarithmic candidate `ω = (P(X) / (X^m * (X - 1)^m)) • (dX)^⊗m` satisfies Alpöge's
all-valuation-ring predicate `IsLogarithmicPluriform` at `v` if and only if every coefficient of
`P` satisfies `v (P.coeff i) ≤ 1`. Necessity follows from the unit-radius Gauss contraction bound,
while sufficiency chooses a single valuation-ring witness (`u = X - 1` when `X⁻¹ ∈ W` and `u = X`
when `(X - 1)⁻¹ ∈ W`) uniformly across all monomials of `P`. -/
theorem threePuncturesNormalizedPluriform_isLogarithmicPluriform_iff_of_natDegree_le
    (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v) {m : ℕ}
    {P : F[X]} (hdeg : P.natDegree ≤ m) :
    IsLogarithmicPluriform
      ((algebraMap F[X] (RatFunc F) P /
          (RatFunc.X ^ m * (RatFunc.X - 1) ^ m)) •
        pluriformPower F m (KaehlerDifferential.D F (RatFunc F) RatFunc.X)) v ↔
      ∀ i : ℕ, v (P.coeff i) ≤ 1 := by
  constructor
  · intro hlog
    let D : F[X] := Polynomial.X ^ m * (Polynomial.X - 1) ^ m
    have hD_map : algebraMap F[X] (RatFunc F) D = RatFunc.X ^ m * (RatFunc.X - 1) ^ m := by
      dsimp [D]
      simp [map_mul, map_pow, map_sub, RatFunc.algebraMap_X]
    rw [← hD_map] at hlog
    have hgauss := isLogarithmicPluriform_imp_gaussRatFunc_le_one v hna
      (algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) D) hlog
    rw [gaussRatFunc_div, gaussNorm_one_X_pow_mul_X_sub_one_pow v hna m m, div_one] at hgauss
    exact (poly_gaussNorm_one_le_one_iff v P).mp hgauss
  · intro hcoeff W hW
    let z : RatFunc F := RatFunc.X
    have hz0 : z ≠ 0 := ratFunc_X_ne_zero F
    have hz1 : z - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero F
    have hP_sum : P = ∑ i ∈ Finset.range (m + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ i :=
      P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hdeg)
    have hC_eq : ∀ a : F,
        algebraMap F[X] (RatFunc F) (Polynomial.C a) = algebraMap F (RatFunc F) a := by
      intro a
      rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
    have hP_map : algebraMap F[X] (RatFunc F) P =
        ∑ i ∈ Finset.range (m + 1), algebraMap F (RatFunc F) (P.coeff i) * z ^ i := by
      conv_lhs => rw [hP_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [z]
      rw [map_mul, map_pow, hC_eq, RatFunc.algebraMap_X]
    rcases inv_mem_or_sub_one_inv_mem W z with hz0_inv | hz1_inv
    · let c : RatFunc F :=
        ∑ i ∈ Finset.range (m + 1),
          algebraMap F (RatFunc F) (P.coeff i) * (z⁻¹) ^ (m - i)
      have hcW : c ∈ W :=
        sum_mem fun i _ =>
          mul_mem ((hW (P.coeff i)).mpr (hcoeff i)) (pow_mem hz0_inv (m - i))
      refine ⟨c, hcW, z - 1, ?_⟩
      have hDz : KaehlerDifferential.D F (RatFunc F) (z - 1) =
          KaehlerDifferential.D F (RatFunc F) z := by
        rw [map_sub, Derivation.map_one_eq_zero, sub_zero]
      rw [hDz, pluriformPower_smul, smul_smul, inv_pow]
      change (algebraMap F[X] (RatFunc F) P / (z ^ m * (z - 1) ^ m)) •
          pluriformPower F m (KaehlerDifferential.D F (RatFunc F) z) =
        (c * ((z - 1) ^ m)⁻¹) •
          pluriformPower F m (KaehlerDifferential.D F (RatFunc F) z)
      congr 1
      rw [hP_map, Finset.sum_div]
      dsimp [c]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow_split : z ^ m = z ^ i * z ^ (m - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi_le]
      have hterm : z ^ i / (z ^ m * (z - 1) ^ m) = (z⁻¹) ^ (m - i) * ((z - 1) ^ m)⁻¹ := by
        have hcancel : z ^ i * (z ^ i)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero i hz0)
        rw [hpow_split, div_eq_mul_inv, mul_inv, mul_inv, inv_pow]
        calc
          z ^ i * (((z ^ i)⁻¹ * (z ^ (m - i))⁻¹) * ((z - 1) ^ m)⁻¹)
              = (z ^ i * (z ^ i)⁻¹) * ((z ^ (m - i))⁻¹ * ((z - 1) ^ m)⁻¹) := by ring
          _ = (z ^ (m - i))⁻¹ * ((z - 1) ^ m)⁻¹ := by rw [hcancel, one_mul]
      calc
        algebraMap F (RatFunc F) (P.coeff i) * z ^ i / (z ^ m * (z - 1) ^ m)
            = algebraMap F (RatFunc F) (P.coeff i) * (z ^ i / (z ^ m * (z - 1) ^ m)) := by
              simp only [div_eq_mul_inv]; ring
        _ = algebraMap F (RatFunc F) (P.coeff i) * (z⁻¹) ^ (m - i) * ((z - 1) ^ m)⁻¹ := by
              rw [hterm]; ring
    · let c : RatFunc F :=
        ∑ i ∈ Finset.range (m + 1),
          algebraMap F (RatFunc F) (P.coeff i) *
            ((1 + (z - 1)⁻¹) ^ i * ((z - 1)⁻¹) ^ (m - i))
      have hcW : c ∈ W :=
        sum_mem fun i _ =>
          mul_mem ((hW (P.coeff i)).mpr (hcoeff i))
            (mul_mem (pow_mem (add_mem W.one_mem hz1_inv) i) (pow_mem hz1_inv (m - i)))
      refine ⟨c, hcW, z, ?_⟩
      rw [pluriformPower_smul, smul_smul, inv_pow]
      change (algebraMap F[X] (RatFunc F) P / (z ^ m * (z - 1) ^ m)) •
          pluriformPower F m (KaehlerDifferential.D F (RatFunc F) z) =
        (c * (z ^ m)⁻¹) •
          pluriformPower F m (KaehlerDifferential.D F (RatFunc F) z)
      congr 1
      have h1z : 1 + (z - 1)⁻¹ = z * (z - 1)⁻¹ := by
        calc
          1 + (z - 1)⁻¹ = (z - 1) * (z - 1)⁻¹ + 1 * (z - 1)⁻¹ := by
            rw [mul_inv_cancel₀ hz1, one_mul]
          _ = z * (z - 1)⁻¹ := by
            rw [← add_mul, sub_add_cancel]
      rw [hP_map, Finset.sum_div]
      dsimp [c]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hterm : ((1 + (z - 1)⁻¹) ^ i * ((z - 1)⁻¹) ^ (m - i)) * (z ^ m)⁻¹ =
          z ^ i / (z ^ m * (z - 1) ^ m) := by
        rw [h1z, mul_pow, mul_assoc (z ^ i), ← pow_add, Nat.add_sub_of_le hi_le,
          inv_pow, div_eq_mul_inv, mul_inv]
        ring
      calc
        algebraMap F (RatFunc F) (P.coeff i) * z ^ i / (z ^ m * (z - 1) ^ m)
            = algebraMap F (RatFunc F) (P.coeff i) * (z ^ i / (z ^ m * (z - 1) ^ m)) := by
              simp only [div_eq_mul_inv]; ring
        _ = algebraMap F (RatFunc F) (P.coeff i) *
              ((1 + (z - 1)⁻¹) ^ i * ((z - 1)⁻¹) ^ (m - i)) * (z ^ m)⁻¹ := by
              rw [← hterm]; ring

/-- **Specialization to all allowed pole orders on $(\mathbb{P}^1_F, \{0, 1, \infty\})$**:
for any nonarchimedean absolute value `v` on `F`, any allowed pole orders `k₀ ≤ m` and `k₁ ≤ m`
at `0` and `1`, and any polynomial `P : F[X]` satisfying the allowed pole-order bound at `∞`
(`P.natDegree + m ≤ k₀ + k₁`), the pluriform
`ω = (P(X) / (X^{k₀} * (X - 1)^{k₁})) • (dX)^⊗m` satisfies `IsLogarithmicPluriform` at `v`
if and only if every coefficient of `P` has $v$-adic absolute value at most `1`. This replaces
the universal quantifier over all valuation rings of `RatFunc F` with a finite coefficient test. -/
theorem threePuncturesAllowedPoles_isLogarithmicPluriform_iff
    (v : AbsoluteValue F ℝ) (hna : IsNonarchimedean v) {m k₀ k₁ : ℕ}
    (hk₀ : k₀ ≤ m) (hk₁ : k₁ ≤ m)
    {P : F[X]} (hdeg : P.natDegree + m ≤ k₀ + k₁) :
    IsLogarithmicPluriform
      ((algebraMap F[X] (RatFunc F) P /
          (RatFunc.X ^ k₀ * (RatFunc.X - 1) ^ k₁)) •
        pluriformPower F m (KaehlerDifferential.D F (RatFunc F) RatFunc.X)) v ↔
      ∀ i : ℕ, v (P.coeff i) ≤ 1 := by
  let E_pad : F[X] := Polynomial.X ^ (m - k₀) * (Polynomial.X - 1) ^ (m - k₁)
  let Q : F[X] := P * E_pad
  have hQ_deg : Q.natDegree ≤ m := by
    by_cases hP : P = 0
    · simp [Q, hP]
    · have hX1 : (Polynomial.X - 1 : F[X]) = Polynomial.X - Polynomial.C 1 := by simp
      have hE_deg : E_pad.natDegree ≤ (m - k₀) + (m - k₁) := by
        dsimp [E_pad]
        refine Polynomial.natDegree_mul_le.trans ?_
        have h1 : (Polynomial.X ^ (m - k₀) : F[X]).natDegree ≤ m - k₀ :=
          Polynomial.natDegree_X_pow_le (m - k₀)
        have h2 : ((Polynomial.X - 1 : F[X]) ^ (m - k₁)).natDegree ≤ m - k₁ := by
          calc
            ((Polynomial.X - 1 : F[X]) ^ (m - k₁)).natDegree
                ≤ (m - k₁) * (Polynomial.X - 1 : F[X]).natDegree :=
                  Polynomial.natDegree_pow_le
            _ ≤ (m - k₁) * 1 := by
                  rw [hX1]
                  exact Nat.mul_le_mul_left _ (Polynomial.natDegree_X_sub_C_le 1)
            _ = m - k₁ := Nat.mul_one _
        omega
      have hQ_le : Q.natDegree ≤ P.natDegree + E_pad.natDegree := Polynomial.natDegree_mul_le
      omega
  have hfrac : algebraMap F[X] (RatFunc F) P / (RatFunc.X ^ k₀ * (RatFunc.X - 1) ^ k₁) =
      algebraMap F[X] (RatFunc F) Q / (RatFunc.X ^ m * (RatFunc.X - 1) ^ m) := by
    let z : RatFunc F := RatFunc.X
    have hz0 : z ≠ 0 := ratFunc_X_ne_zero F
    have hz1 : z - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero F
    have hE_map : algebraMap F[X] (RatFunc F) E_pad = z ^ (m - k₀) * (z - 1) ^ (m - k₁) := by
      dsimp [E_pad, z]
      simp [map_mul, map_pow, map_sub, RatFunc.algebraMap_X]
    have hQ_map : algebraMap F[X] (RatFunc F) Q =
        algebraMap F[X] (RatFunc F) P * (z ^ (m - k₀) * (z - 1) ^ (m - k₁)) := by
      dsimp [Q]
      rw [map_mul, hE_map]
    have hzm : z ^ m = z ^ k₀ * z ^ (m - k₀) := by
      rw [← pow_add, Nat.add_sub_of_le hk₀]
    have hz1m : (z - 1) ^ m = (z - 1) ^ k₁ * (z - 1) ^ (m - k₁) := by
      rw [← pow_add, Nat.add_sub_of_le hk₁]
    change algebraMap F[X] (RatFunc F) P / (z ^ k₀ * (z - 1) ^ k₁) =
      algebraMap F[X] (RatFunc F) Q / (z ^ m * (z - 1) ^ m)
    rw [hQ_map, hzm, hz1m]
    have hden_eq : (z ^ k₀ * z ^ (m - k₀)) * ((z - 1) ^ k₁ * (z - 1) ^ (m - k₁)) =
        (z ^ k₀ * (z - 1) ^ k₁) * (z ^ (m - k₀) * (z - 1) ^ (m - k₁)) := by ring
    rw [hden_eq, mul_div_mul_right _ _
      (mul_ne_zero (pow_ne_zero _ hz0) (pow_ne_zero _ hz1))]
  have hgauss_eq : Q.gaussNorm v 1 = P.gaussNorm v 1 := by
    dsimp [Q, E_pad]
    rw [Polynomial.gaussNorm_mul hna zero_lt_one,
      gaussNorm_one_X_pow_mul_X_sub_one_pow v hna (m - k₀) (m - k₁), mul_one]
  rw [hfrac,
    threePuncturesNormalizedPluriform_isLogarithmicPluriform_iff_of_natDegree_le v hna hQ_deg,
    ← poly_gaussNorm_one_le_one_iff v Q, hgauss_eq, poly_gaussNorm_one_le_one_iff v P]

end ShiftedScaledGauss

/-! ## 3. Pluricanonical Two-Sided Sandwich on $(\mathbb{P}^1_F, \{0, 1, \infty\}, x)$ and $abc$ Equivalence -/

/-- Canonical complex evaluation of a rational function `s : RatFunc F` under an embedding
`σ : F →+* ℂ`, defined intrinsically via `s.num` and `s.denom`. -/
def ratFuncComplexEval {F : Type*} [Field F] (σ : F →+* ℂ) (s : RatFunc F) (z : ℂ) : ℂ :=
  (s.num.map σ).eval z / (s.denom.map σ).eval z

/-- Replacing `s.num / s.denom` by any fraction presentation `P / Q` (`Q ≠ 0`) changes
`ratFuncComplexEval σ s` on at most finitely many complex points (the roots of `s.denom` and `Q`)
and therefore leaves the Narasimhan–Simha $L^{2/m}$ mass `p1Mass m` unchanged. -/
theorem p1Mass_ratFuncComplexEval_eq {F : Type*} [Field F] (σ : F →+* ℂ) (m : ℕ)
    (P Q : F[X]) (hQ : Q ≠ 0) :
    p1Mass m (ratFuncComplexEval σ
      (algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) Q)) =
      p1Mass m (fun z => (P.map σ).eval z / (Q.map σ).eval z) := by
  let s : RatFunc F := algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) Q
  have hsd : s.denom ≠ 0 := RatFunc.denom_ne_zero s
  have hmap_sd : algebraMap F[X] (RatFunc F) s.denom ≠ 0 :=
    fun h => hsd ((RatFunc.algebraMap_injective F) (by simpa using h))
  have hmap_Q : algebraMap F[X] (RatFunc F) Q ≠ 0 :=
    fun h => hQ ((RatFunc.algebraMap_injective F) (by simpa using h))
  have hcross : s.num * Q = P * s.denom := by
    have heq : algebraMap F[X] (RatFunc F) s.num / algebraMap F[X] (RatFunc F) s.denom =
        algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) Q :=
      RatFunc.num_div_denom s
    refine RatFunc.algebraMap_injective F ?_
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hmap_sd hmap_Q).mp heq
  have hsd_C : s.denom.map σ ≠ 0 := Polynomial.map_ne_zero hsd
  have hQ_C : Q.map σ ≠ 0 := Polynomial.map_ne_zero hQ
  have hbad_fin : {z : ℂ | (s.denom.map σ).eval z = 0 ∨ (Q.map σ).eval z = 0}.Finite := by
    refine ((s.denom.map σ).roots.finite_toSet.union (Q.map σ).roots.finite_toSet).subset ?_
    rintro z (hz1 | hz2)
    · exact Or.inl ((Polynomial.mem_roots hsd_C).mpr hz1)
    · exact Or.inr ((Polynomial.mem_roots hQ_C).mpr hz2)
  have hae : (fun z : ℂ => ‖ratFuncComplexEval σ s z‖ₑ ^ (2 / (m : ℝ))) =ᵐ[volume]
      (fun z : ℂ => ‖(P.map σ).eval z / (Q.map σ).eval z‖ₑ ^ (2 / (m : ℝ))) := by
    filter_upwards [compl_mem_ae_iff.mpr (hbad_fin.measure_zero volume)] with z hz
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or] at hz
    have hcross_z := congrArg (fun p : F[X] => (p.map σ).eval z) hcross
    simp only [Polynomial.map_mul, Polynomial.eval_mul] at hcross_z
    have hdiv_eq : ratFuncComplexEval σ s z = (P.map σ).eval z / (Q.map σ).eval z := by
      unfold ratFuncComplexEval
      exact (div_eq_div_iff hz.1 hz.2).mpr hcross_z
    rw [hdiv_eq]
  exact lintegral_congr_ae hae

/-- Coordinate presentation of Alpöge's `IsSection x {0, 1, ∞} m (X - x) s a` on `P¹_F`:
`s • (dX)^⊗m` is regular on `P¹_F \ {0, 1, ∞} = Spec F[X, X⁻¹, (X - 1)⁻¹]` and evaluates
to `a ∈ F^\times` at `x ∈ F \ {0, 1}`. -/
def IsP1ThreePuncturesSection {F : Type*} [Field F] (x : F) (s : RatFunc F) (a : F) : Prop :=
  a ≠ 0 ∧ ∃ (P : F[X]) (k₀ k₁ : ℕ),
    s = algebraMap F[X] (RatFunc F) P / (RatFunc.X ^ k₀ * (RatFunc.X - 1) ^ k₁) ∧
      a = P.eval x / (x ^ k₀ * (x - 1) ^ k₁)

/-- Every `IsP1ThreePuncturesSection x s a` (`x ≠ 0`, `x ≠ 1`) admits a reduced presentation
`(P, k₀, k₁)` where `k₀ = 0 ∨ P.eval 0 ≠ 0` and `k₁ = 0 ∨ P.eval 1 ≠ 0` and `P ≠ 0`. -/
theorem IsP1ThreePuncturesSection.exists_reduced {F : Type*} [Field F]
    {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) {s : RatFunc F} {a : F}
    (hsec : IsP1ThreePuncturesSection x s a) :
    ∃ (P : F[X]) (k₀ k₁ : ℕ), P ≠ 0 ∧
      (k₀ = 0 ∨ P.eval 0 ≠ 0) ∧ (k₁ = 0 ∨ P.eval 1 ≠ 0) ∧
      s = algebraMap F[X] (RatFunc F) P / (RatFunc.X ^ k₀ * (RatFunc.X - 1) ^ k₁) ∧
      a = P.eval x / (x ^ k₀ * (x - 1) ^ k₁) := by
  rcases hsec with ⟨ha, P₀, k₀, k₁, hs₀, ha₀⟩
  suffices ∀ N : ℕ, ∀ (P : F[X]) (j₀ j₁ : ℕ), j₀ + j₁ ≤ N →
      s = algebraMap F[X] (RatFunc F) P / (RatFunc.X ^ j₀ * (RatFunc.X - 1) ^ j₁) →
      a = P.eval x / (x ^ j₀ * (x - 1) ^ j₁) →
      ∃ (Q : F[X]) (r₀ r₁ : ℕ), Q ≠ 0 ∧
        (r₀ = 0 ∨ Q.eval 0 ≠ 0) ∧ (r₁ = 0 ∨ Q.eval 1 ≠ 0) ∧
        s = algebraMap F[X] (RatFunc F) Q / (RatFunc.X ^ r₀ * (RatFunc.X - 1) ^ r₁) ∧
        a = Q.eval x / (x ^ r₀ * (x - 1) ^ r₁) from
    this (k₀ + k₁) P₀ k₀ k₁ (le_refl _) hs₀ ha₀
  intro N
  induction N with
  | zero =>
      intro P j₀ j₁ hle hs ha_eq
      have hj₀ : j₀ = 0 := by omega
      have hj₁ : j₁ = 0 := by omega
      subst hj₀; subst hj₁
      have hP : P ≠ 0 := by
        intro h0; subst h0; simp at ha_eq; exact ha ha_eq
      exact ⟨P, 0, 0, hP, Or.inl rfl, Or.inl rfl, hs, ha_eq⟩
  | succ N ih =>
      intro P j₀ j₁ hle hs ha_eq
      by_cases hc₀ : j₀ ≠ 0 ∧ P.eval 0 = 0
      · obtain ⟨j₀', rfl⟩ : ∃ j₀', j₀ = j₀' + 1 := ⟨j₀ - 1, by omega⟩
        have hdvd : Polynomial.X ∣ P := by
          simpa using (Polynomial.dvd_iff_isRoot (p := P) (a := (0 : F))).mpr hc₀.2
        obtain ⟨P', rfl⟩ := hdvd
        have hX_rf : (RatFunc.X : RatFunc F) ≠ 0 := ratFunc_X_ne_zero F
        have hs' : s = algebraMap F[X] (RatFunc F) P' /
            (RatFunc.X ^ j₀' * (RatFunc.X - 1) ^ j₁) := by
          rw [hs, map_mul, RatFunc.algebraMap_X, pow_succ']
          rw [show RatFunc.X * RatFunc.X ^ j₀' * (RatFunc.X - 1) ^ j₁ =
            RatFunc.X * (RatFunc.X ^ j₀' * (RatFunc.X - 1) ^ j₁) by ring]
          exact mul_div_mul_left _ _ hX_rf
        have ha' : a = P'.eval x / (x ^ j₀' * (x - 1) ^ j₁) := by
          rw [ha_eq, Polynomial.eval_mul, Polynomial.eval_X, pow_succ',
            show x * x ^ j₀' * (x - 1) ^ j₁ = x * (x ^ j₀' * (x - 1) ^ j₁) by ring]
          exact mul_div_mul_left _ _ hx0
        exact ih P' j₀' j₁ (by omega) hs' ha'
      · by_cases hc₁ : j₁ ≠ 0 ∧ P.eval 1 = 0
        · obtain ⟨j₁', rfl⟩ : ∃ j₁', j₁ = j₁' + 1 := ⟨j₁ - 1, by omega⟩
          have hdvd : (Polynomial.X - 1 : F[X]) ∣ P := by
            simpa using (Polynomial.dvd_iff_isRoot (p := P) (a := (1 : F))).mpr hc₁.2
          obtain ⟨P', rfl⟩ := hdvd
          have hX1_rf : (RatFunc.X : RatFunc F) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero F
          have hs' : s = algebraMap F[X] (RatFunc F) P' /
              (RatFunc.X ^ j₀ * (RatFunc.X - 1) ^ j₁') := by
            rw [hs, map_mul, map_sub, RatFunc.algebraMap_X, map_one, pow_succ']
            rw [show RatFunc.X ^ j₀ * ((RatFunc.X - 1) * (RatFunc.X - 1) ^ j₁') =
              (RatFunc.X - 1) * (RatFunc.X ^ j₀ * (RatFunc.X - 1) ^ j₁') by ring]
            exact mul_div_mul_left _ _ hX1_rf
          have ha' : a = P'.eval x / (x ^ j₀ * (x - 1) ^ j₁') := by
            rw [ha_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_one, pow_succ',
              show x ^ j₀ * ((x - 1) * (x - 1) ^ j₁') =
                (x - 1) * (x ^ j₀ * (x - 1) ^ j₁') by ring]
            exact mul_div_mul_left _ _ (sub_ne_zero.mpr hx1)
          exact ih P' j₀ j₁' (by omega) hs' ha'
        · have hP : P ≠ 0 := by
            intro h0; subst h0
            simp only [Polynomial.eval_zero, zero_div] at ha_eq
            exact ha ha_eq
          have hr₀ : j₀ = 0 ∨ P.eval 0 ≠ 0 := by
            by_cases hj : j₀ = 0
            · exact Or.inl hj
            · exact Or.inr fun h0 => hc₀ ⟨hj, h0⟩
          have hr₁ : j₁ = 0 ∨ P.eval 1 ≠ 0 := by
            by_cases hj : j₁ = 0
            · exact Or.inl hj
            · exact Or.inr fun h1 => hc₁ ⟨hj, h1⟩
          exact ⟨P, j₀, j₁, hP, hr₀, hr₁, hs, ha_eq⟩

/-- Fixed-coordinate pluricanonical bound predicate on the split three-pointed line
`(P¹_F, {0, 1, ∞}, x)` in the fixed affine local parameter `t = X - x` (`dt = dX`), using the
single affine coordinate integral `p1Mass` (unlike the released `CanonicalLe` in
`SharpMordellConjecture.lean` lines 426–442, which quantifies over every local parameter `t` at `x`
and sums the $L^{2/m}$ mass over the fibers of `t`). -/
def P1ThreePuncturesCanonicalLe {F : Type*} [Field F] [NumberField F]
    (x : F) (m : ℕ) (h : ℝ) : Prop :=
  ∀ (s : InfinitePlace F → RatFunc F) (a : InfinitePlace F → F)
    (s' : FinitePlace F → RatFunc F) (a' : FinitePlace F → F),
    (∀ v : InfinitePlace F, IsP1ThreePuncturesSection x (s v) (a v) ∧
      ∀ σ : F →+* ℂ, InfinitePlace.mk σ = v →
        p1Mass m (ratFuncComplexEval σ (s v)) ≤ 1) →
    (∀ w : FinitePlace F, IsP1ThreePuncturesSection x (s' w) (a' w) ∧
      IsLogarithmicPluriform
        ((s' w) • pluriformPower F m (KaehlerDifferential.D F (RatFunc F) RatFunc.X)) w.1) →
    {w : FinitePlace F | w (a' w) ≠ 1}.Finite →
      (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v))) +
        (∑ᶠ w : FinitePlace F, Real.log (w (a' w))) ≤ h

/-- **Unconditional Pluricanonical Upper Bound on `(P¹_F, {0, 1, ∞}, x)`**:
for every number field `F`, every `x ∈ F \ {0, 1}`, and every weight `m ≥ 1`,
`P1ThreePuncturesCanonicalLe x m ((m : ℝ) * logHeight₁ x + [F : ℚ] * m * Real.log 32)` holds. -/
theorem p1ThreePunctures_upper_bound {F : Type*} [Field F] [NumberField F]
    {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) {m : ℕ} (hm : 0 < m) :
    P1ThreePuncturesCanonicalLe x m
      ((m : ℝ) * Height.logHeight₁ x + (Module.finrank ℚ F : ℝ) * (m : ℝ) * Real.log 32) := by
  classical
  intro s a s' a' harch hnonarch hfin_a'
  have harch_log : ∀ v : InfinitePlace F,
      Real.log (v (a v)) ≤
        (m : ℝ) * Real.posLog (v x) - (m : ℝ) * Real.log (v x) -
          (m : ℝ) * Real.log (v (x - 1)) + (m : ℝ) * Real.log 32 := by
    intro v
    obtain ⟨P, k₀, k₁, hP_ne, hk₀_root, hk₁_root, hs_eq, ha_eq⟩ :=
      (harch v).1.exists_reduced hx0 hx1
    let σ : F →+* ℂ := v.embedding
    have hmk : InfinitePlace.mk σ = v := InfinitePlace.mk_embedding v
    have hmass_le : p1Mass m (ratFuncComplexEval σ (s v)) ≤ 1 := (harch v).2 σ hmk
    let D : F[X] := Polynomial.X ^ k₀ * (Polynomial.X - 1) ^ k₁
    have hD_ne : D ≠ 0 :=
      mul_ne_zero (pow_ne_zero k₀ Polynomial.X_ne_zero)
        (pow_ne_zero k₁ (Polynomial.X_sub_C_ne_zero 1))
    have hs_div : s v = algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) D := by
      rw [hs_eq]
      dsimp [D]
      simp [map_mul, map_pow, map_sub, RatFunc.algebraMap_X]
    have hD_eval : ∀ z : ℂ, (D.map σ).eval z = z ^ k₀ * (z - 1) ^ k₁ := by
      intro z
      dsimp [D]
      simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]
    have hmass_P : p1Mass m (fun z : ℂ => (P.map σ).eval z / (z ^ k₀ * (z - 1) ^ k₁)) ≤ 1 := by
      have heq := p1Mass_ratFuncComplexEval_eq σ m P D hD_ne
      rw [← hs_div] at heq
      simpa [hD_eval] using heq.symm.le.trans hmass_le
    have hPσ_ne : P.map σ ≠ 0 := Polynomial.map_ne_zero hP_ne
    have hPσ0 : k₀ = 0 ∨ (P.map σ).eval 0 ≠ 0 := by
      rcases hk₀_root with h0 | h0
      · exact Or.inl h0
      · right
        rw [show (0 : ℂ) = σ 0 from (map_zero σ).symm, Polynomial.eval_map_apply]
        exact fun h => h0 (σ.injective (by simpa using h))
    have hPσ1 : k₁ = 0 ∨ (P.map σ).eval 1 ≠ 0 := by
      rcases hk₁_root with h1 | h1
      · exact Or.inl h1
      · right
        rw [show (1 : ℂ) = σ 1 from (map_one σ).symm, Polynomial.eval_map_apply]
        exact fun h => h1 (σ.injective (by simpa using h))
    have hfin_mass : p1Mass m (fun z : ℂ => (P.map σ).eval z / (z ^ k₀ * (z - 1) ^ k₁)) < ⊤ :=
      lt_of_le_of_lt hmass_P ENNReal.one_lt_top
    obtain ⟨hk₀_le, hk₁_le, hdeg_sum⟩ :=
      finite_p1Mass_three_punctures_constraints hm hPσ_ne hPσ0 hPσ1 hfin_mass
    let Q : ℂ[X] := (P.map σ) * Polynomial.X ^ (m - k₀) * (Polynomial.X - 1) ^ (m - k₁)
    have hQ_deg : Q.natDegree ≤ m := by
      calc
        Q.natDegree
            ≤ ((P.map σ) * Polynomial.X ^ (m - k₀)).natDegree +
                ((Polynomial.X - 1 : ℂ[X]) ^ (m - k₁)).natDegree :=
              Polynomial.natDegree_mul_le
        _ ≤ (P.map σ).natDegree + (Polynomial.X ^ (m - k₀) : ℂ[X]).natDegree +
              ((Polynomial.X - 1 : ℂ[X]) ^ (m - k₁)).natDegree :=
              Nat.add_le_add_right Polynomial.natDegree_mul_le _
        _ = (P.map σ).natDegree + (m - k₀) + (m - k₁) := by
              rw [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one,
                Polynomial.natDegree_pow,
                show (Polynomial.X - 1 : ℂ[X]) = Polynomial.X - Polynomial.C 1 by simp,
                Polynomial.natDegree_X_sub_C, mul_one]
        _ ≤ m := by omega
    have hQ_mass : p1Mass m (fun z : ℂ => Q.eval z / (z ^ m * (z - 1) ^ m)) ≤ 1 := by
      have hae : (fun z : ℂ => ‖Q.eval z / (z ^ m * (z - 1) ^ m)‖ₑ ^ (2 / (m : ℝ))) =ᵐ[volume]
          (fun z : ℂ => ‖(P.map σ).eval z / (z ^ k₀ * (z - 1) ^ k₁)‖ₑ ^ (2 / (m : ℝ))) := by
        have hfin01 : ({0, 1} : Set ℂ).Finite := by simp
        filter_upwards [compl_mem_ae_iff.mpr (hfin01.measure_zero volume)] with z hz
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
        have hzm : z ^ m = z ^ (m - k₀) * z ^ k₀ := by
          rw [← pow_add]; congr 1; omega
        have hz1m : (z - 1) ^ m = (z - 1) ^ (m - k₁) * (z - 1) ^ k₁ := by
          rw [← pow_add]; congr 1; omega
        have hz_ne : z ^ (m - k₀) * (z - 1) ^ (m - k₁) ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ hz.1) (pow_ne_zero _ (sub_ne_zero.mpr hz.2))
        have hdiv : Q.eval z / (z ^ m * (z - 1) ^ m) =
            (P.map σ).eval z / (z ^ k₀ * (z - 1) ^ k₁) := by
          dsimp [Q]
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_sub, Polynomial.eval_one]
          rw [hzm, hz1m,
            show (P.map σ).eval z * z ^ (m - k₀) * (z - 1) ^ (m - k₁) =
              (z ^ (m - k₀) * (z - 1) ^ (m - k₁)) * (P.map σ).eval z by ring,
            show z ^ (m - k₀) * z ^ k₀ * ((z - 1) ^ (m - k₁) * (z - 1) ^ k₁) =
              (z ^ (m - k₀) * (z - 1) ^ (m - k₁)) * (z ^ k₀ * (z - 1) ^ k₁) by ring]
          exact mul_div_mul_left _ _ hz_ne
        rw [hdiv]
      exact (lintegral_congr_ae hae).le.trans hmass_P
    have hQ_bound := norm_eval_poly_le_of_p1Mass_le_one hm hQ_deg (le_refl m) (le_refl m)
      hQ_mass (σ x)
    have hσx : ‖σ x‖ = v x := InfinitePlace.norm_embedding_eq v x
    have hσx1 : ‖σ x - 1‖ = v (x - 1) := by
      have : σ x - 1 = σ (x - 1) := by simp
      rw [this, InfinitePlace.norm_embedding_eq]
    have hσa : ‖σ (a v)‖ = v (a v) := InfinitePlace.norm_embedding_eq v (a v)
    have hQ_eval_x : ‖Q.eval (σ x)‖ = v (a v) * (v x) ^ m * (v (x - 1)) ^ m := by
      have ha_σ : σ (a v) = (P.map σ).eval (σ x) / ((σ x) ^ k₀ * (σ x - 1) ^ k₁) := by
        rw [ha_eq, map_div₀, Polynomial.eval_map_apply, map_mul, map_pow, map_pow, map_sub, map_one]
      have hzm : (v x) ^ m = (v x) ^ (m - k₀) * (v x) ^ k₀ := by
        rw [← pow_add]; congr 1; omega
      have hz1m : (v (x - 1)) ^ m = (v (x - 1)) ^ (m - k₁) * (v (x - 1)) ^ k₁ := by
        rw [← pow_add]; congr 1; omega
      have hvx_ne : (v x) ^ k₀ * (v (x - 1)) ^ k₁ ≠ 0 :=
        ne_of_gt (mul_pos (pow_pos (InfinitePlace.pos_iff.mpr hx0) k₀)
          (pow_pos (InfinitePlace.pos_iff.mpr (sub_ne_zero.mpr hx1)) k₁))
      dsimp [Q]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_sub, Polynomial.eval_one, norm_mul, norm_pow, hσx, hσx1]
      rw [← hσa, ha_σ, norm_div, norm_mul, norm_pow, norm_pow, hσx, hσx1, hzm, hz1m]
      have hreorder :
          (‖(P.map σ).eval (σ x)‖ / ((v x) ^ k₀ * (v (x - 1)) ^ k₁)) *
              ((v x) ^ (m - k₀) * (v x) ^ k₀) *
              ((v (x - 1)) ^ (m - k₁) * (v (x - 1)) ^ k₁) =
            (‖(P.map σ).eval (σ x)‖ * (v x) ^ (m - k₀) * (v (x - 1)) ^ (m - k₁)) *
              (((v x) ^ k₀ * (v (x - 1)) ^ k₁) / ((v x) ^ k₀ * (v (x - 1)) ^ k₁)) := by
        ring
      rw [hreorder, div_self hvx_ne, mul_one]
    rw [hQ_eval_x, hσx] at hQ_bound
    have hvx_pos : 0 < v x := InfinitePlace.pos_iff.mpr hx0
    have hvx1_pos : 0 < v (x - 1) := InfinitePlace.pos_iff.mpr (sub_ne_zero.mpr hx1)
    have hva_pos : 0 < v (a v) := InfinitePlace.pos_iff.mpr (harch v).1.1
    have hlog_le := Real.log_le_log
      (mul_pos (mul_pos hva_pos (pow_pos hvx_pos m)) (pow_pos hvx1_pos m)) hQ_bound
    have hmax_pos : 0 < max 1 (v x) := lt_of_lt_of_le zero_lt_one (le_max_left 1 (v x))
    rw [Real.log_mul (ne_of_gt (mul_pos hva_pos (pow_pos hvx_pos m)))
        (ne_of_gt (pow_pos hvx1_pos m)),
      Real.log_mul (ne_of_gt hva_pos) (ne_of_gt (pow_pos hvx_pos m)),
      Real.log_mul (by positivity) (ne_of_gt (pow_pos hmax_pos m)),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog_le
    rw [Real.posLog_eq_log_max_one (le_of_lt hvx_pos)]
    linarith
  have hnonarch_log : ∀ w : FinitePlace F,
      Real.log (w (a' w)) ≤
        (m : ℝ) * Real.posLog (w x) - (m : ℝ) * Real.log (w x) -
          (m : ℝ) * Real.log (w (x - 1)) := by
    intro w
    rcases (hnonarch w).1 with ⟨ha', P, k₀, k₁, hs', ha'_eq⟩
    have hlog_w := (hnonarch w).2
    rw [hs'] at hlog_w
    have habv := nonarchimedean_threePunctures_section_le w.1 (FinitePlace.add_le w)
      hx0 hx1 P k₀ k₁ hlog_w
    have hw_coe : ∀ y : F, w.1 y = w y := fun _ => rfl
    simp only [hw_coe] at habv
    rw [← ha'_eq] at habv
    have hwx_pos : 0 < w x := FinitePlace.pos_iff.mpr hx0
    have hwx1_pos : 0 < w (x - 1) := FinitePlace.pos_iff.mpr (sub_ne_zero.mpr hx1)
    have hwa_pos : 0 < w (a' w) := FinitePlace.pos_iff.mpr ha'
    have hmax_pos : 0 < max 1 (w x) := lt_of_lt_of_le zero_lt_one (le_max_left 1 (w x))
    have hlog_le := Real.log_le_log hwa_pos habv
    rw [Real.log_mul (ne_of_gt (mul_pos (pow_pos hmax_pos m) (pow_pos (inv_pos.mpr hwx_pos) m)))
        (ne_of_gt (pow_pos (inv_pos.mpr hwx1_pos) m)),
      Real.log_mul (ne_of_gt (pow_pos hmax_pos m))
        (ne_of_gt (pow_pos (inv_pos.mpr hwx_pos) m)),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv, Real.log_inv] at hlog_le
    rw [Real.posLog_eq_log_max_one (le_of_lt hwx_pos)]
    linarith
  let S : Finset (FinitePlace F) :=
    hfin_a'.toFinset ∪ (FinitePlace.hasFiniteMulSupport hx0).toFinset ∪
      (FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr hx1)).toFinset
  have hsum_a' : (∑ᶠ w : FinitePlace F, Real.log (w (a' w))) = ∑ w ∈ S, Real.log (w (a' w)) := by
    refine finsum_eq_sum_of_support_subset _ ?_
    intro w hw
    rw [Function.mem_support] at hw
    have hne1 : w (a' w) ≠ 1 := fun h1 => hw (by rw [h1, Real.log_one])
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (hfin_a'.mem_toFinset.mpr hne1))
  have hsum_posLog : (∑ᶠ w : FinitePlace F, Real.posLog (w x)) =
      ∑ w ∈ S, Real.posLog (w x) := by
    refine finsum_eq_sum_of_support_subset _ ?_
    intro w hw
    rw [Function.mem_support] at hw
    have hne1 : w x ≠ 1 := fun h1 => hw (by rw [h1, Real.posLog_one])
    exact Finset.mem_union_left _
      (Finset.mem_union_right _ ((FinitePlace.hasFiniteMulSupport hx0).mem_toFinset.mpr hne1))
  have hsum_logx : (∑ᶠ w : FinitePlace F, Real.log (w x)) = ∑ w ∈ S, Real.log (w x) := by
    refine finsum_eq_sum_of_support_subset _ ?_
    intro w hw
    rw [Function.mem_support] at hw
    have hne1 : w x ≠ 1 := fun h1 => hw (by rw [h1, Real.log_one])
    exact Finset.mem_union_left _
      (Finset.mem_union_right _ ((FinitePlace.hasFiniteMulSupport hx0).mem_toFinset.mpr hne1))
  have hsum_logx1 : (∑ᶠ w : FinitePlace F, Real.log (w (x - 1))) =
      ∑ w ∈ S, Real.log (w (x - 1)) := by
    refine finsum_eq_sum_of_support_subset _ ?_
    intro w hw
    rw [Function.mem_support] at hw
    have hne1 : w (x - 1) ≠ 1 := fun h1 => hw (by rw [h1, Real.log_one])
    exact Finset.mem_union_right _
      ((FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr hx1)).mem_toFinset.mpr hne1)
  have harch_sum :
      (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v))) ≤
        (m : ℝ) * (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x)) -
          (m : ℝ) * (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v x)) -
          (m : ℝ) * (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x - 1))) +
          (Module.finrank ℚ F : ℝ) * (m : ℝ) * Real.log 32 := by
    have hle : (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v))) ≤
        ∑ v : InfinitePlace F, (v.mult : ℝ) *
          ((m : ℝ) * Real.posLog (v x) - (m : ℝ) * Real.log (v x) -
            (m : ℝ) * Real.log (v (x - 1)) + (m : ℝ) * Real.log 32) :=
      Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (harch_log v) (Nat.cast_nonneg v.mult)
    have hmult_sum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = (Module.finrank ℚ F : ℝ) := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hterm : ∀ v : InfinitePlace F,
        (v.mult : ℝ) * ((m : ℝ) * Real.posLog (v x) - (m : ℝ) * Real.log (v x) -
          (m : ℝ) * Real.log (v (x - 1)) + (m : ℝ) * Real.log 32) =
        (m : ℝ) * ((v.mult : ℝ) * Real.posLog (v x)) -
          (m : ℝ) * ((v.mult : ℝ) * Real.log (v x)) -
          (m : ℝ) * ((v.mult : ℝ) * Real.log (v (x - 1))) +
          (v.mult : ℝ) * ((m : ℝ) * Real.log 32) := fun _ => by ring
    have hrhs : (∑ v : InfinitePlace F, (v.mult : ℝ) *
        ((m : ℝ) * Real.posLog (v x) - (m : ℝ) * Real.log (v x) -
          (m : ℝ) * Real.log (v (x - 1)) + (m : ℝ) * Real.log 32)) =
        (m : ℝ) * (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x)) -
          (m : ℝ) * (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v x)) -
          (m : ℝ) * (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x - 1))) +
          (∑ v : InfinitePlace F, (v.mult : ℝ)) * ((m : ℝ) * Real.log 32) := by
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hrhs, hmult_sum] at hle
    linarith
  have hfin_sum :
      (∑ᶠ w : FinitePlace F, Real.log (w (a' w))) ≤
        (m : ℝ) * (∑ᶠ w : FinitePlace F, Real.posLog (w x)) -
          (m : ℝ) * (∑ᶠ w : FinitePlace F, Real.log (w x)) -
          (m : ℝ) * (∑ᶠ w : FinitePlace F, Real.log (w (x - 1))) := by
    rw [hsum_a', hsum_posLog, hsum_logx, hsum_logx1]
    have hle := Finset.sum_le_sum fun w (_ : w ∈ S) => hnonarch_log w
    simpa [Finset.sum_sub_distrib, ← Finset.mul_sum] using hle
  have hm_pf0 := congrArg ((m : ℝ) * ·) (sum_infinitePlace_add_finsum_finitePlace_log_eq_zero hx0)
  have hm_pf1 := congrArg ((m : ℝ) * ·)
    (sum_infinitePlace_add_finsum_finitePlace_log_eq_zero (sub_ne_zero.mpr hx1))
  have hm_ht := congrArg ((m : ℝ) * ·) (NumberField.logHeight₁_eq x)
  simp only [mul_add, mul_zero] at hm_pf0 hm_pf1 hm_ht
  linarith

/-- **Unconditional Pluricanonical Lower Bound on `(P¹_F, {0, 1, ∞}, x)`**:
for every number field `F`, every `x ∈ F \ {0, 1}`, every weight `m ≥ 3`, and every `h : ℝ`,
`P1ThreePuncturesCanonicalLe x m h` implies
`((m : ℝ) - 3) * logHeight₁ x - [F : ℚ] * m * Real.log (512 * m) ≤ h`. -/
theorem p1ThreePunctures_lower_bound {F : Type*} [Field F] [NumberField F]
    {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) {m : ℕ} (hm : 3 ≤ m) {h : ℝ}
    (hcan : P1ThreePuncturesCanonicalLe x m h) :
    ((m : ℝ) - 3) * Height.logHeight₁ x -
      (Module.finrank ℚ F : ℝ) * (m : ℝ) * Real.log (512 * (m : ℝ)) ≤ h := by
  classical
  have hm_pos : 0 < m := by omega
  let pickCorner (u₀ u₁ : ℝ) : ℕ × ℕ :=
    let valA := -((m : ℝ) - 1) * u₀ - ((m : ℝ) - 1) * u₁
    let valB := -2 * u₀ - ((m : ℝ) - 1) * u₁
    let valC := -((m : ℝ) - 1) * u₀ - 2 * u₁
    if valB ≤ valA ∧ valC ≤ valA then (m - 1, m - 1)
    else if valC ≤ valB then (2, m - 1)
    else (m - 1, 2)
  have hcorner_adm : ∀ u₀ u₁ : ℝ,
      (pickCorner u₀ u₁).1 ≤ m - 1 ∧ (pickCorner u₀ u₁).2 ≤ m - 1 ∧
        m + 1 ≤ (pickCorner u₀ u₁).1 + (pickCorner u₀ u₁).2 := by
    intro u₀ u₁
    dsimp [pickCorner]
    split_ifs <;> omega
  have hcorner_val : ∀ u₀ u₁ : ℝ,
      -((pickCorner u₀ u₁).1 : ℝ) * u₀ - ((pickCorner u₀ u₁).2 : ℝ) * u₁ =
        ((m : ℝ) - 3) * max 0 (max u₀ u₁) - ((m : ℝ) - 1) * (u₀ + u₁) := by
    intro u₀ u₁
    have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hmax := threeCornerLogMax_eq hm u₀ u₁
    dsimp [pickCorner]
    split_ifs with h1 h2
    · simp only [hm1_cast]
      have : max (-((m : ℝ) - 1) * u₀ - ((m : ℝ) - 1) * u₁)
          (max (-2 * u₀ - ((m : ℝ) - 1) * u₁) (-((m : ℝ) - 1) * u₀ - 2 * u₁)) =
          -((m : ℝ) - 1) * u₀ - ((m : ℝ) - 1) * u₁ :=
        max_eq_left (max_le h1.1 h1.2)
      linarith
    · simp only [hm1_cast, Nat.cast_ofNat]
      push Not at h1
      have : max (-((m : ℝ) - 1) * u₀ - ((m : ℝ) - 1) * u₁)
          (max (-2 * u₀ - ((m : ℝ) - 1) * u₁) (-((m : ℝ) - 1) * u₀ - 2 * u₁)) =
          -2 * u₀ - ((m : ℝ) - 1) * u₁ := by
        rw [max_eq_left h2, max_eq_right]
        by_cases hba : -2 * u₀ - ((m : ℝ) - 1) * u₁ ≤ -((m : ℝ) - 1) * u₀ - ((m : ℝ) - 1) * u₁
        · linarith [h1 hba]
        · linarith
      linarith
    · simp only [hm1_cast, Nat.cast_ofNat]
      push Not at h1 h2
      have : max (-((m : ℝ) - 1) * u₀ - ((m : ℝ) - 1) * u₁)
          (max (-2 * u₀ - ((m : ℝ) - 1) * u₁) (-((m : ℝ) - 1) * u₀ - 2 * u₁)) =
          -((m : ℝ) - 1) * u₀ - 2 * u₁ := by
        rw [max_eq_right (le_of_lt h2), max_eq_right]
        by_cases hba : -2 * u₀ - ((m : ℝ) - 1) * u₁ ≤ -((m : ℝ) - 1) * u₀ - ((m : ℝ) - 1) * u₁
        · linarith [h1 hba]
        · linarith
      linarith
  let N_scale : ℕ := 512 * m
  have hN_pos : 0 < N_scale := by dsimp [N_scale]; omega
  let r_m : F := ((N_scale : F)⁻¹) ^ m
  have hr_m_ne : r_m ≠ 0 :=
    pow_ne_zero m (inv_ne_zero (Nat.cast_ne_zero.mpr (ne_of_gt hN_pos)))
  let s (v : InfinitePlace F) : RatFunc F :=
    let p := pickCorner (Real.log (v x)) (Real.log (v (x - 1)))
    algebraMap F[X] (RatFunc F) (Polynomial.C r_m) /
      (RatFunc.X ^ p.1 * (RatFunc.X - 1) ^ p.2)
  let a (v : InfinitePlace F) : F :=
    let p := pickCorner (Real.log (v x)) (Real.log (v (x - 1)))
    r_m / (x ^ p.1 * (x - 1) ^ p.2)
  let s' (w : FinitePlace F) : RatFunc F :=
    let p := pickCorner (Real.log (w x)) (Real.log (w (x - 1)))
    algebraMap F[X] (RatFunc F) (1 : F[X]) /
      (RatFunc.X ^ p.1 * (RatFunc.X - 1) ^ p.2)
  let a' (w : FinitePlace F) : F :=
    let p := pickCorner (Real.log (w x)) (Real.log (w (x - 1)))
    1 / (x ^ p.1 * (x - 1) ^ p.2)
  have harch_valid : ∀ v : InfinitePlace F,
      IsP1ThreePuncturesSection x (s v) (a v) ∧
        ∀ σ : F →+* ℂ, InfinitePlace.mk σ = v →
          p1Mass m (ratFuncComplexEval σ (s v)) ≤ 1 := by
    intro v
    let p := pickCorner (Real.log (v x)) (Real.log (v (x - 1)))
    obtain ⟨hp1, hp2, hpsum⟩ := hcorner_adm (Real.log (v x)) (Real.log (v (x - 1)))
    refine ⟨⟨?_, Polynomial.C r_m, p.1, p.2, rfl, ?_⟩, ?_⟩
    · exact div_ne_zero hr_m_ne
        (mul_ne_zero (pow_ne_zero _ hx0) (pow_ne_zero _ (sub_ne_zero.mpr hx1)))
    · simp [a, p]
    · intro σ _
      let D : F[X] := Polynomial.X ^ p.1 * (Polynomial.X - 1) ^ p.2
      have hD_ne : D ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
          (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 1))
      have hs_div : s v =
          algebraMap F[X] (RatFunc F) (Polynomial.C r_m) / algebraMap F[X] (RatFunc F) D := by
        dsimp [s, p, D]
        simp [map_mul, map_pow, map_sub, RatFunc.algebraMap_X]
      rw [hs_div, p1Mass_ratFuncComplexEval_eq σ m (Polynomial.C r_m) D hD_ne]
      have hfun : (fun z : ℂ => ((Polynomial.C r_m).map σ).eval z / (D.map σ).eval z) =
          (fun z : ℂ => (σ r_m) * ((z ^ p.1)⁻¹ * ((z - 1) ^ p.2)⁻¹)) := by
        ext z
        dsimp [D]
        simp only [Polynomial.map_C, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
          Polynomial.map_X, Polynomial.map_one, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
          div_eq_mul_inv, mul_inv_rev]
        ring
      rw [hfun, p1Mass_smul hm_pos (σ r_m)]
      have hmono_le := (p1Mass_monomial_pos_and_le hm hp1 hp2 hpsum).2
      have hσ_norm : ‖σ r_m‖ = ((512 * (m : ℝ))⁻¹) ^ m := by
        dsimp [r_m, N_scale]
        rw [map_pow, map_inv₀, map_natCast, norm_pow, norm_inv, Complex.norm_natCast]
        push_cast
        rfl
      have h512_pos : 0 < 512 * (m : ℝ) := by positivity
      have hrpow_norm : ‖σ r_m‖ₑ ^ (2 / (m : ℝ)) =
          ENNReal.ofReal (((512 * (m : ℝ))⁻¹) ^ 2) := by
        rw [p1Mass_integrand_eq_ofReal hm_pos (σ r_m), hσ_norm,
          ← Real.rpow_natCast _ m, ← Real.rpow_mul (by positivity)]
        have : (m : ℝ) * (2 / (m : ℝ)) = (2 : ℕ) := by
          field_simp [show (m : ℝ) ≠ 0 by positivity]
          norm_cast
        rw [this, Real.rpow_natCast]
      calc
        ‖σ r_m‖ₑ ^ (2 / (m : ℝ)) *
            p1Mass m (fun z : ℂ => (z ^ p.1)⁻¹ * ((z - 1) ^ p.2)⁻¹)
            ≤ ENNReal.ofReal (((512 * (m : ℝ))⁻¹) ^ 2) *
                ENNReal.ofReal (128 * Real.pi * (m : ℝ)) := by
              rw [hrpow_norm]
              exact mul_le_mul_of_nonneg_left hmono_le zero_le
        _ = ENNReal.ofReal ((((512 * (m : ℝ))⁻¹) ^ 2) * (128 * Real.pi * (m : ℝ))) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
        _ ≤ 1 := by
              rw [← ENNReal.ofReal_one]
              refine ENNReal.ofReal_le_ofReal ?_
              have hpi4 : 128 * Real.pi * (m : ℝ) ≤ 512 * (m : ℝ) := by
                nlinarith [Real.pi_lt_four, show (0 : ℝ) < m by positivity]
              have hge1 : 1 ≤ 512 * (m : ℝ) := by
                have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
                linarith
              calc
                (((512 * (m : ℝ))⁻¹) ^ 2) * (128 * Real.pi * (m : ℝ))
                    ≤ (((512 * (m : ℝ))⁻¹) ^ 2) * (512 * (m : ℝ)) :=
                      mul_le_mul_of_nonneg_left hpi4 (by positivity)
                _ = (512 * (m : ℝ))⁻¹ := by
                      field_simp [ne_of_gt h512_pos]
                _ ≤ 1 := inv_le_one_of_one_le₀ hge1
  have hnonarch_valid : ∀ w : FinitePlace F,
      IsP1ThreePuncturesSection x (s' w) (a' w) ∧
        IsLogarithmicPluriform
          ((s' w) • pluriformPower F m (KaehlerDifferential.D F (RatFunc F) RatFunc.X)) w.1 := by
    intro w
    let p := pickCorner (Real.log (w x)) (Real.log (w (x - 1)))
    obtain ⟨hp1, hp2, hpsum⟩ := hcorner_adm (Real.log (w x)) (Real.log (w (x - 1)))
    refine ⟨⟨?_, 1, p.1, p.2, rfl, ?_⟩, ?_⟩
    · exact div_ne_zero one_ne_zero
        (mul_ne_zero (pow_ne_zero _ hx0) (pow_ne_zero _ (sub_ne_zero.mpr hx1)))
    · simp [a', p]
    · have hs'_mono : (s' w) • pluriformPower F m
          (KaehlerDifferential.D F (RatFunc F) RatFunc.X) =
          monomialPluriform F m p.1 p.2 := by
        unfold monomialPluriform monomialSection
        dsimp [s', p]
        congr 1
        simp only [map_one, div_eq_mul_inv, mul_inv_rev, one_mul]
        ring
      rw [hs'_mono]
      have hp1' : p.1 ≤ m - 1 := hp1
      have hp2' : p.2 ≤ m - 1 := hp2
      have hpsum' : m + 1 ≤ p.1 + p.2 := hpsum
      exact monomialPluriform_isLogarithmicPluriform F
        (by omega) (by omega) (by omega) w.1
  have hfin_a' : {w : FinitePlace F | w (a' w) ≠ 1}.Finite := by
    refine ((FinitePlace.hasFiniteMulSupport hx0).union
      (FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr hx1))).subset ?_
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw
    by_contra hnot
    simp only [Set.mem_union, Function.mem_mulSupport, not_or, Decidable.not_not] at hnot
    apply hw
    dsimp [a']
    rw [map_div₀, map_one, map_mul, map_pow, map_pow, hnot.1, hnot.2,
      one_pow, one_pow, mul_one, div_one]
  have hmain := hcan s a s' a' harch_valid hnonarch_valid hfin_a'
  have hposLog_max : ∀ (u₀ u₁ : ℝ), (0 : ℝ) ≤ max 0 (max u₀ u₁) :=
    fun _ _ => le_max_left 0 _
  have harch_eq : ∀ v : InfinitePlace F,
      Real.log (v (a v)) =
        ((m : ℝ) - 3) * max 0 (max (Real.log (v x)) (Real.log (v (x - 1)))) -
          ((m : ℝ) - 1) * (Real.log (v x) + Real.log (v (x - 1))) -
          (m : ℝ) * Real.log (512 * (m : ℝ)) := by
    intro v
    let p := pickCorner (Real.log (v x)) (Real.log (v (x - 1)))
    have hvx_pos : 0 < v x := InfinitePlace.pos_iff.mpr hx0
    have hvx1_pos : 0 < v (x - 1) := InfinitePlace.pos_iff.mpr (sub_ne_zero.mpr hx1)
    have hvr_m : v r_m = ((512 * (m : ℝ))⁻¹) ^ m := by
      rw [← InfinitePlace.norm_embedding_eq v r_m]
      dsimp [r_m, N_scale]
      rw [map_pow, map_inv₀, map_natCast, norm_pow, norm_inv, Complex.norm_natCast]
      push_cast
      rfl
    have hcval : -(p.1 : ℝ) * Real.log (v x) - (p.2 : ℝ) * Real.log (v (x - 1)) =
        ((m : ℝ) - 3) * max 0 (max (Real.log (v x)) (Real.log (v (x - 1)))) -
          ((m : ℝ) - 1) * (Real.log (v x) + Real.log (v (x - 1))) :=
      hcorner_val (Real.log (v x)) (Real.log (v (x - 1)))
    change Real.log (v (r_m / (x ^ p.1 * (x - 1) ^ p.2))) = _
    rw [map_div₀, hvr_m, map_mul, map_pow, map_pow,
      Real.log_div (by positivity) (ne_of_gt (mul_pos (pow_pos hvx_pos _) (pow_pos hvx1_pos _))),
      Real.log_pow, Real.log_inv,
      Real.log_mul (ne_of_gt (pow_pos hvx_pos _)) (ne_of_gt (pow_pos hvx1_pos _)),
      Real.log_pow, Real.log_pow]
    linarith
  have hnonarch_eq : ∀ w : FinitePlace F,
      Real.log (w (a' w)) =
        ((m : ℝ) - 3) * Real.posLog (w x) -
          ((m : ℝ) - 1) * (Real.log (w x) + Real.log (w (x - 1))) := by
    intro w
    let p := pickCorner (Real.log (w x)) (Real.log (w (x - 1)))
    have hwx_pos : 0 < w x := FinitePlace.pos_iff.mpr hx0
    have hwx1_pos : 0 < w (x - 1) := FinitePlace.pos_iff.mpr (sub_ne_zero.mpr hx1)
    have hcval := hcorner_val (Real.log (w x)) (Real.log (w (x - 1)))
    have hna_x1 : Real.log (w (x - 1)) ≤ max 0 (Real.log (w x)) := by
      have hsub : w (x - 1) ≤ max (w x) 1 := by
        calc
          w (x - 1) = w (x + (-1 : F)) := by rw [sub_eq_add_neg]
          _ ≤ max (w x) (w (-1 : F)) := FinitePlace.add_le w x (-1)
          _ = max (w x) 1 := by simp
      have hlog := Real.log_le_log hwx1_pos hsub
      rcases le_total (w x) 1 with hle1 | hge1
      · rw [max_eq_right hle1, Real.log_one] at hlog
        exact hlog.trans (le_max_left 0 _)
      · rw [max_eq_left hge1] at hlog
        exact hlog.trans (le_max_right 0 _)
    have hmax_posLog : max 0 (max (Real.log (w x)) (Real.log (w (x - 1)))) =
        Real.posLog (w x) := by
      have h1 : max 0 (max (Real.log (w x)) (Real.log (w (x - 1)))) =
          max 0 (Real.log (w x)) := by
        apply le_antisymm
        · exact max_le (le_max_left 0 _) (max_le (le_max_right 0 _) hna_x1)
        · exact max_le (le_max_left 0 _) ((le_max_left _ _).trans (le_max_right 0 _))
      rw [h1, Real.posLog_eq_log_max_one (le_of_lt hwx_pos)]
      rcases le_total 1 (w x) with hge | hle
      · rw [max_eq_right hge, max_eq_right (Real.log_nonneg hge)]
      · rw [max_eq_left hle, Real.log_one, max_eq_left (Real.log_nonpos (le_of_lt hwx_pos) hle)]
    dsimp [a']
    change Real.log (w (1 / (x ^ p.1 * (x - 1) ^ p.2))) = _
    rw [map_div₀, map_one, map_mul, map_pow, map_pow,
      Real.log_div one_ne_zero (ne_of_gt (mul_pos (pow_pos hwx_pos _) (pow_pos hwx1_pos _))),
      Real.log_one, Real.log_mul (ne_of_gt (pow_pos hwx_pos _)) (ne_of_gt (pow_pos hwx1_pos _)),
      Real.log_pow, Real.log_pow, ← hmax_posLog]
    linarith
  have hm3_nonneg : 0 ≤ (m : ℝ) - 3 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have harch_ge : ∀ v : InfinitePlace F,
      ((m : ℝ) - 3) * Real.posLog (v x) -
          ((m : ℝ) - 1) * (Real.log (v x) + Real.log (v (x - 1))) -
          (m : ℝ) * Real.log (512 * (m : ℝ)) ≤
        Real.log (v (a v)) := by
    intro v
    rw [harch_eq v]
    have hvx_pos : 0 < v x := InfinitePlace.pos_iff.mpr hx0
    have hpos_le : Real.posLog (v x) ≤
        max 0 (max (Real.log (v x)) (Real.log (v (x - 1)))) := by
      rw [Real.posLog_eq_log_max_one (le_of_lt hvx_pos)]
      rcases le_total 1 (v x) with hge | hle
      · rw [max_eq_right hge]
        exact (le_max_left _ _).trans (le_max_right 0 _)
      · rw [max_eq_left hle, Real.log_one]
        exact hposLog_max _ _
    have := mul_le_mul_of_nonneg_left hpos_le hm3_nonneg
    linarith
  let S : Finset (FinitePlace F) :=
    hfin_a'.toFinset ∪ (FinitePlace.hasFiniteMulSupport hx0).toFinset ∪
      (FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr hx1)).toFinset
  have hsum_a' : (∑ᶠ w : FinitePlace F, Real.log (w (a' w))) = ∑ w ∈ S, Real.log (w (a' w)) := by
    refine finsum_eq_sum_of_support_subset _ ?_
    intro w hw
    rw [Function.mem_support] at hw
    have hne1 : w (a' w) ≠ 1 := fun h1 => hw (by rw [h1, Real.log_one])
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (hfin_a'.mem_toFinset.mpr hne1))
  have hsum_posLog : (∑ᶠ w : FinitePlace F, Real.posLog (w x)) =
      ∑ w ∈ S, Real.posLog (w x) := by
    refine finsum_eq_sum_of_support_subset _ ?_
    intro w hw
    rw [Function.mem_support] at hw
    have hne1 : w x ≠ 1 := fun h1 => hw (by rw [h1, Real.posLog_one])
    exact Finset.mem_union_left _
      (Finset.mem_union_right _ ((FinitePlace.hasFiniteMulSupport hx0).mem_toFinset.mpr hne1))
  have hsum_logx : (∑ᶠ w : FinitePlace F, Real.log (w x)) = ∑ w ∈ S, Real.log (w x) := by
    refine finsum_eq_sum_of_support_subset _ ?_
    intro w hw
    rw [Function.mem_support] at hw
    have hne1 : w x ≠ 1 := fun h1 => hw (by rw [h1, Real.log_one])
    exact Finset.mem_union_left _
      (Finset.mem_union_right _ ((FinitePlace.hasFiniteMulSupport hx0).mem_toFinset.mpr hne1))
  have hsum_logx1 : (∑ᶠ w : FinitePlace F, Real.log (w (x - 1))) =
      ∑ w ∈ S, Real.log (w (x - 1)) := by
    refine finsum_eq_sum_of_support_subset _ ?_
    intro w hw
    rw [Function.mem_support] at hw
    have hne1 : w (x - 1) ≠ 1 := fun h1 => hw (by rw [h1, Real.log_one])
    exact Finset.mem_union_right _
      ((FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr hx1)).mem_toFinset.mpr hne1)
  have hfin_eq :
      (∑ᶠ w : FinitePlace F, Real.log (w (a' w))) =
        ((m : ℝ) - 3) * (∑ᶠ w : FinitePlace F, Real.posLog (w x)) -
          ((m : ℝ) - 1) * ((∑ᶠ w : FinitePlace F, Real.log (w x)) +
            (∑ᶠ w : FinitePlace F, Real.log (w (x - 1)))) := by
    rw [hsum_a', hsum_posLog, hsum_logx, hsum_logx1]
    simp only [hnonarch_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have harch_sum_ge :
      ((m : ℝ) - 3) * (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x)) -
          ((m : ℝ) - 1) * ((∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v x)) +
            (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x - 1)))) -
          (Module.finrank ℚ F : ℝ) * (m : ℝ) * Real.log (512 * (m : ℝ)) ≤
        (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v))) := by
    have hle := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (harch_ge v) (Nat.cast_nonneg v.mult)
    have hmult_sum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = (Module.finrank ℚ F : ℝ) := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hterm : ∀ v : InfinitePlace F,
        (v.mult : ℝ) * (((m : ℝ) - 3) * Real.posLog (v x) -
          ((m : ℝ) - 1) * (Real.log (v x) + Real.log (v (x - 1))) -
          (m : ℝ) * Real.log (512 * (m : ℝ))) =
        ((m : ℝ) - 3) * ((v.mult : ℝ) * Real.posLog (v x)) -
          ((m : ℝ) - 1) * ((v.mult : ℝ) * Real.log (v x) + (v.mult : ℝ) * Real.log (v (x - 1))) -
          (v.mult : ℝ) * ((m : ℝ) * Real.log (512 * (m : ℝ))) := fun _ => by ring
    have hlhs : (∑ v : InfinitePlace F, (v.mult : ℝ) *
        (((m : ℝ) - 3) * Real.posLog (v x) -
          ((m : ℝ) - 1) * (Real.log (v x) + Real.log (v (x - 1))) -
          (m : ℝ) * Real.log (512 * (m : ℝ)))) =
        ((m : ℝ) - 3) * (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x)) -
          ((m : ℝ) - 1) * ((∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v x)) +
            (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x - 1)))) -
          (∑ v : InfinitePlace F, (v.mult : ℝ)) * ((m : ℝ) * Real.log (512 * (m : ℝ))) := by
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hlhs, hmult_sum] at hle
    linarith
  have hm_pf0 := congrArg (((m : ℝ) - 1) * ·)
    (sum_infinitePlace_add_finsum_finitePlace_log_eq_zero hx0)
  have hm_pf1 := congrArg (((m : ℝ) - 1) * ·)
    (sum_infinitePlace_add_finsum_finitePlace_log_eq_zero (sub_ne_zero.mpr hx1))
  have hm_ht := congrArg (((m : ℝ) - 3) * ·) (NumberField.logHeight₁_eq x)
  simp only [mul_add, mul_zero] at hm_pf0 hm_pf1 hm_ht
  linarith

/-- Fixed-coordinate (`t = X - x`) three-puncture pluricanonical bound predicate on the split
three-pointed line `(P¹_F, {0, 1, ∞}, x)` over number fields of exact degree `d`, defined in terms
of `P1ThreePuncturesCanonicalLe` (distinct from the released `DivisorFormsAt 0 3` in
`SharpMordellConjecture.lean` line 582, whose `CanonicalLe` quantifies over all local parameters
and fiber-summed masses). -/
def AlpogeP1DivisorFormsAt (d : ℕ) (ε B : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (x : F) (hx0 : x ≠ 0) (hx1 : x ≠ 1), ∀ m : ℕ, 0 < m →
      P1ThreePuncturesCanonicalLe x m
        ((m : ℝ) * ((1 + ε) *
          ((∑ l ∈ badPrimesThreePunctures hx0 hx1, Real.log (Ideal.absNorm l.asIdeal)) +
            Real.log |(NumberField.discr F : ℝ)|) + B))

theorem P1ThreePuncturesCanonicalLe.mono {F : Type*} [Field F] [NumberField F]
    {x : F} {m : ℕ} {h₁ h₂ : ℝ} (hle : h₁ ≤ h₂)
    (h1 : P1ThreePuncturesCanonicalLe x m h₁) :
    P1ThreePuncturesCanonicalLe x m h₂ :=
  fun s a s' a' ha hna hf => (h1 s a s' a' ha hna hf).trans hle

/-- **Zero-slope-loss implication `(1 + ε)` $abc$ $\implies$ fixed-coordinate `AlpogeP1DivisorFormsAt`**:
`AlpogeSharpAbcInequalityAt d ε C` implies the fixed-coordinate (`t = X - x`) split three-pointed
line bound `AlpogeP1DivisorFormsAt d ε (d * (C + log 32))` with the **exact same** $\varepsilon$. -/
theorem sharpAbc_imp_p1DivisorForms (d : ℕ) (ε C : ℝ)
    (habc : AlpogeSharpAbcInequalityAt d ε C) :
    AlpogeP1DivisorFormsAt d ε ((d : ℝ) * (C + Real.log 32)) := by
  intro F _ _ hd x hx0 hx1 m hm
  have hupper := p1ThreePunctures_upper_bound hx0 hx1 hm
  refine hupper.mono ?_
  have hd_pos : 0 < (d : ℝ) := by
    have : 0 < Module.finrank ℚ F := by
      rw [← NumberField.totalWeight_eq_finrank]
      exact NumberField.totalWeight_pos F
    rw [← hd]; exact Nat.cast_pos.mpr this
  have hx_abc := habc F hd x hx0 hx1
  unfold alpogeAbsoluteLogHeight at hx_abc
  rw [hd] at hx_abc ⊢
  rw [badPrimesLogSum_eq_finrank_mul_logarithmicRadical hx0 hx1, hd]
  have hmul_d := mul_le_mul_of_nonneg_left hx_abc (le_of_lt hd_pos)
  rw [mul_div_cancel₀ _ (ne_of_gt hd_pos)] at hmul_d
  have hrad_eq : (d : ℝ) * ((1 + ε) *
      (alpogeLogarithmicRadical x + Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)) + C) =
      (1 + ε) * ((d : ℝ) * alpogeLogarithmicRadical x + Real.log |(NumberField.discr F : ℝ)|) +
        (d : ℝ) * C := by
    field_simp [ne_of_gt hd_pos]
  rw [hrad_eq] at hmul_d
  have hm_nonneg : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hmul_m := mul_le_mul_of_nonneg_left hmul_d hm_nonneg
  linarith

/-- **Quantitative reverse implication fixed-coordinate `AlpogeP1DivisorFormsAt` $\implies$ $abc$ at weight `m ≥ 4`**:
`AlpogeP1DivisorFormsAt d ε₀ B₀` (fixed parameter `t = X - x`) evaluated at weight `m ≥ 4` yields
`AlpogeSharpAbcInequalityAt` with slope `(m / (m - 3)) * (1 + ε₀)` (converging to `1 + ε₀` as `m → ∞`). -/
theorem p1DivisorForms_imp_sharpAbc_at_m {d m : ℕ} (hd : 1 ≤ d) (hm : 4 ≤ m)
    (ε₀ B₀ : ℝ) (hdiv : AlpogeP1DivisorFormsAt d ε₀ B₀) :
    AlpogeSharpAbcInequalityAt d
      (((m : ℝ) / ((m : ℝ) - 3)) * (1 + ε₀) - 1)
      (((m : ℝ) / ((m : ℝ) - 3)) * (B₀ / (d : ℝ) + Real.log (512 * (m : ℝ)))) := by
  intro F _ _ hdeg x hx0 hx1
  have hm3 : 3 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hcan := hdiv F hdeg x hx0 hx1 m hm_pos
  have hlow := p1ThreePunctures_lower_bound hx0 hx1 hm3 hcan
  rw [badPrimesLogSum_eq_finrank_mul_logarithmicRadical hx0 hx1, hdeg] at hlow
  unfold alpogeAbsoluteLogHeight
  rw [hdeg]
  have hd_pos : 0 < (d : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hm3_pos : 0 < (m : ℝ) - 3 := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hht_le : Height.logHeight₁ x ≤
      (m : ℝ) * ((1 + ε₀) *
          ((d : ℝ) * alpogeLogarithmicRadical x + Real.log |(NumberField.discr F : ℝ)|) + B₀) /
        ((m : ℝ) - 3) +
      (d : ℝ) * (m : ℝ) * Real.log (512 * (m : ℝ)) / ((m : ℝ) - 3) := by
    rw [← add_div, le_div_iff₀ hm3_pos]
    linarith
  have hdiv_d := div_le_div_of_nonneg_right hht_le (le_of_lt hd_pos)
  refine hdiv_d.trans (le_of_eq ?_)
  field_simp [ne_of_gt hd_pos, ne_of_gt hm3_pos]
  ring

/-- **Full $(1 + \varepsilon)$ Zero-Slope-Loss Equivalence (Fixed-Coordinate `AlpogeP1DivisorFormsAt` $\iff$ Number-Field $abc$)**:
for every degree `d ≥ 1`, the fixed-coordinate (`t = X - x`) split three-pointed line predicate
`AlpogeP1DivisorFormsAt d` holds for all `ε > 0` if and only if `AlpogeSharpAbcInequalityAt d`
holds for all `ε > 0`. -/
theorem p1DivisorForms_allEps_iff_sharpAbc_allEps {d : ℕ} (hd : 1 ≤ d) :
    (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, AlpogeP1DivisorFormsAt d ε B) ↔
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, AlpogeSharpAbcInequalityAt d ε C) := by
  constructor
  · intro hdiv ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨B₀, hB₀⟩ := hdiv (ε / 2) hε2
    obtain ⟨K, hK⟩ := exists_nat_gt (3 * (1 + ε / 2) / (ε / 2) + 4)
    let m : ℕ := max 4 K
    have hm4 : 4 ≤ m := le_max_left 4 K
    have hm_gt : 3 * (1 + ε / 2) / (ε / 2) + 4 < (m : ℝ) := by
      have hKm : (K : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right 4 K)
      linarith
    have hm3_pos : 0 < (m : ℝ) - 3 := by
      have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
      linarith
    have hslope_le : ((m : ℝ) / ((m : ℝ) - 3)) * (1 + ε / 2) - 1 ≤ ε := by
      have h1 : 3 * (1 + ε / 2) < ((m : ℝ) - 3) * (ε / 2) := by
        have := (div_lt_iff₀ hε2).mp (by linarith : 3 * (1 + ε / 2) / (ε / 2) < (m : ℝ) - 3)
        linarith
      rw [div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ hm3_pos]
      linarith
    have habc_m := p1DivisorForms_imp_sharpAbc_at_m hd hm4 (ε / 2) B₀ hB₀
    refine ⟨((m : ℝ) / ((m : ℝ) - 3)) * (B₀ / (d : ℝ) + Real.log (512 * (m : ℝ))), ?_⟩
    intro F _ _ hdeg x hx0 hx1
    have hstep := habc_m F hdeg x hx0 hx1
    have hd_pos : 0 < (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hrad_nonneg : 0 ≤ alpogeLogarithmicRadical x := by
      have hsum_eq := (badPrimesLogSum_eq_finrank_mul_logarithmicRadical hx0 hx1).symm
      rw [hdeg] at hsum_eq
      have hsum_nonneg : 0 ≤ ∑ l ∈ badPrimesThreePunctures hx0 hx1,
          Real.log (Ideal.absNorm l.asIdeal) := by
        refine Finset.sum_nonneg fun l _ => Real.log_nonneg ?_
        have : 1 < Ideal.absNorm l.asIdeal := HeightOneSpectrum.one_lt_absNorm l
        exact_mod_cast le_of_lt this
      rw [← hsum_eq] at hsum_nonneg
      exact nonneg_of_mul_nonneg_right hsum_nonneg hd_pos
    have hdiscr_nonneg : 0 ≤ Real.log |(NumberField.discr F : ℝ)| / (d : ℝ) := by
      refine div_nonneg (Real.log_nonneg ?_) (le_of_lt hd_pos)
      have hne : NumberField.discr F ≠ 0 := NumberField.discr_ne_zero F
      have hint : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs hne
      have hcast : (1 : ℝ) ≤ ((|NumberField.discr F| : ℤ) : ℝ) := by exact_mod_cast hint
      simpa [Int.cast_abs] using hcast
    have hcond_nonneg : 0 ≤ alpogeLogarithmicRadical x +
        Real.log |(NumberField.discr F : ℝ)| / (d : ℝ) :=
      add_nonneg hrad_nonneg hdiscr_nonneg
    have hmono := mul_le_mul_of_nonneg_right (add_le_add_left hslope_le 1) hcond_nonneg
    linarith
  · intro habc ε hε
    obtain ⟨C, hC⟩ := habc ε hε
    exact ⟨(d : ℝ) * (C + Real.log 32), sharpAbc_imp_p1DivisorForms d ε C hC⟩

/-! ## 4. Barrier 1 & Barrier 2: Vacuity (`n = 2`, `m ≤ 2`) and Single-Line / `m = 3` Product-Formula Collapse -/

/-- Fixed-coordinate Laurent-monomial section predicate on `(P¹_F, {0, ∞}, x)` (`c * X^d`, `d ∈ ℤ`). -/
def IsP1TwoPuncturesSection {F : Type*} [Field F] (x : F) (s : RatFunc F) (a : F) : Prop :=
  a ≠ 0 ∧ ∃ (c : F) (d : ℤ),
    s = algebraMap F (RatFunc F) c * (RatFunc.X : RatFunc F) ^ d ∧ a = c * x ^ d

/-- Fixed-coordinate Laurent-monomial `CanonicalLe` on `(P¹_F, {0, ∞}, x)` using `ratFuncComplexEval`
(admitting single Laurent monomials `c * X^d`; see `P1TwoPuncturesLaurentCanonicalLe` below for
arbitrary Laurent polynomials `P(X) / X^k` in the fixed coordinate `X`). -/
def P1TwoPuncturesCanonicalLe {F : Type*} [Field F] [NumberField F]
    (x : F) (m : ℕ) (h : ℝ) : Prop :=
  ∀ (s : InfinitePlace F → RatFunc F) (a : InfinitePlace F → F)
    (s' : FinitePlace F → RatFunc F) (a' : FinitePlace F → F),
    (∀ v : InfinitePlace F, IsP1TwoPuncturesSection x (s v) (a v) ∧
      ∀ σ : F →+* ℂ, InfinitePlace.mk σ = v →
        p1Mass m (ratFuncComplexEval σ (s v)) ≤ 1) →
    (∀ w : FinitePlace F, IsP1TwoPuncturesSection x (s' w) (a' w) ∧
      IsLogarithmicPluriform
        ((s' w) • pluriformPower F m (KaehlerDifferential.D F (RatFunc F) RatFunc.X)) w.1) →
    {w : FinitePlace F | w (a' w) ≠ 1}.Finite →
      (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v))) +
        (∑ᶠ w : FinitePlace F, Real.log (w (a' w))) ≤ h

/-- **Barrier 1a (Fixed-Coordinate Two-Puncture Laurent-Monomial Vacuity)**:
on `(P¹_F, {0, ∞}, x)` (`x ≠ 0`, `m ≥ 1`), every nonzero Laurent monomial in the fixed coordinate
`X` has `p1Mass m = ⊤`, so `P1TwoPuncturesCanonicalLe x m h` holds vacuously for **every** `h : ℝ`. -/
theorem p1TwoPuncturesCanonicalLe_vacuous {F : Type*} [Field F] [NumberField F]
    {x : F} (hx0 : x ≠ 0) {m : ℕ} (hm : 0 < m) (h : ℝ) :
    P1TwoPuncturesCanonicalLe x m h := by
  intro s a _ _ harch _ _
  have : Inhabited (InfinitePlace F) := Classical.inhabited_of_nonempty'
  let v₀ : InfinitePlace F := default
  rcases (harch v₀).1 with ⟨ha, c, d, hs_eq, ha_eq⟩
  have hc_ne : c ≠ 0 := by
    intro hc0; subst hc0; simp at ha_eq; exact ha ha_eq
  let σ : F →+* ℂ := v₀.embedding
  have hmass_le := (harch v₀).2 σ (InfinitePlace.mk_embedding v₀)
  have hσc_ne : σ c ≠ 0 := fun h0 => hc_ne (σ.injective (by simpa using h0))
  have hmass_top : p1Mass m (ratFuncComplexEval σ (s v₀)) = ⊤ := by
    by_cases hd : 0 ≤ d
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = (n : ℤ) := ⟨d.toNat, by omega⟩
      have hs_div : s v₀ =
          algebraMap F[X] (RatFunc F) (Polynomial.C c * Polynomial.X ^ n) /
            algebraMap F[X] (RatFunc F) 1 := by
        rw [hs_eq, zpow_natCast, map_one, div_one, map_mul, map_pow,
          RatFunc.algebraMap_C, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
      rw [hs_div, p1Mass_ratFuncComplexEval_eq σ m _ 1 one_ne_zero]
      have hfun : (fun z : ℂ => (((Polynomial.C c * Polynomial.X ^ n).map σ).eval z) /
          ((1 : F[X]).map σ).eval z) = (fun z : ℂ => (σ c) * z ^ (n : ℤ)) := by
        ext z
        simp
      rw [hfun]
      exact p1Mass_laurentMonomial_eq_top hm hσc_ne (n : ℤ)
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, d = -(n : ℤ) := ⟨(-d).toNat, by omega⟩
      subst hn
      have hs_div : s v₀ =
          algebraMap F[X] (RatFunc F) (Polynomial.C c) /
            algebraMap F[X] (RatFunc F) (Polynomial.X ^ n) := by
        rw [hs_eq, zpow_neg, zpow_natCast, div_eq_mul_inv, map_pow,
          RatFunc.algebraMap_C, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
      rw [hs_div, p1Mass_ratFuncComplexEval_eq σ m _ _ (pow_ne_zero n Polynomial.X_ne_zero)]
      have hfun : (fun z : ℂ => ((Polynomial.C c).map σ).eval z /
          ((Polynomial.X ^ n : F[X]).map σ).eval z) =
          (fun z : ℂ => (σ c) * z ^ (-(n : ℤ))) := by
        ext z
        simp [zpow_neg, zpow_natCast, div_eq_mul_inv]
      rw [hfun]
      exact p1Mass_laurentMonomial_eq_top hm hσc_ne (-(n : ℤ))
  have _ := hx0
  rw [hmass_top] at hmass_le
  exact False.elim ((not_lt_of_ge hmass_le) ENNReal.one_lt_top)

/-- General fixed-coordinate Laurent-polynomial section predicate on `(P¹_F, {0, ∞}, x)`
(`P(X) / X^k` for arbitrary `P : F[X]` and `k : ℕ`, evaluating at `x ≠ 0` to `a = P(x) / x^k ≠ 0`). -/
def IsP1TwoPuncturesLaurentSection {F : Type*} [Field F] (x : F) (s : RatFunc F) (a : F) : Prop :=
  a ≠ 0 ∧ ∃ (P : F[X]) (k : ℕ),
    s = algebraMap F[X] (RatFunc F) P / (RatFunc.X : RatFunc F) ^ k ∧ a = P.eval x / x ^ k

private theorem IsP1TwoPuncturesLaurentSection.exists_reduced {F : Type*} [Field F]
    {x : F} (hx0 : x ≠ 0) {s : RatFunc F} {a : F}
    (h : IsP1TwoPuncturesLaurentSection x s a) :
    ∃ (P : F[X]) (k : ℕ), P ≠ 0 ∧ (k = 0 ∨ P.eval 0 ≠ 0) ∧
      s = algebraMap F[X] (RatFunc F) P / (RatFunc.X : RatFunc F) ^ k ∧
      a = P.eval x / x ^ k := by
  rcases h with ⟨ha, P₀, k₀, hs₀, ha₀⟩
  suffices ∀ n : ℕ, ∀ (P : F[X]) (k : ℕ), k ≤ n →
      s = algebraMap F[X] (RatFunc F) P / (RatFunc.X : RatFunc F) ^ k →
      a = P.eval x / x ^ k →
      ∃ (Q : F[X]) (j : ℕ), Q ≠ 0 ∧ (j = 0 ∨ Q.eval 0 ≠ 0) ∧
        s = algebraMap F[X] (RatFunc F) Q / (RatFunc.X : RatFunc F) ^ j ∧
        a = Q.eval x / x ^ j from
    this k₀ P₀ k₀ le_rfl hs₀ ha₀
  intro n
  induction n with
  | zero =>
      intro P k hk hs ha_eq
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      have hP : P ≠ 0 := by
        intro h0; subst h0; simp only [Polynomial.eval_zero, zero_div] at ha_eq; exact ha ha_eq
      exact ⟨P, 0, hP, Or.inl rfl, hs, ha_eq⟩
  | succ n ih =>
      intro P k hk hs ha_eq
      by_cases hc : k ≠ 0 ∧ P.eval 0 = 0
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hdvd : Polynomial.X ∣ P := by
          simpa using (Polynomial.dvd_iff_isRoot (p := P) (a := (0 : F))).mpr hc.2
        obtain ⟨P', rfl⟩ := hdvd
        have hX_rf : (RatFunc.X : RatFunc F) ≠ 0 := ratFunc_X_ne_zero F
        have hs' : s = algebraMap F[X] (RatFunc F) P' / (RatFunc.X : RatFunc F) ^ k' := by
          rw [hs, map_mul, RatFunc.algebraMap_X, pow_succ']
          exact mul_div_mul_left _ _ hX_rf
        have ha' : a = P'.eval x / x ^ k' := by
          rw [ha_eq, Polynomial.eval_mul, Polynomial.eval_X, pow_succ']
          exact mul_div_mul_left _ _ hx0
        exact ih P' k' (by omega) hs' ha'
      · have hP : P ≠ 0 := by
          intro h0; subst h0; simp only [Polynomial.eval_zero, zero_div] at ha_eq; exact ha ha_eq
        have hr : k = 0 ∨ P.eval 0 ≠ 0 := by
          by_cases hk0 : k = 0
          · exact Or.inl hk0
          · exact Or.inr fun h0 => hc ⟨hk0, h0⟩
        exact ⟨P, k, hP, hr, hs, ha_eq⟩

/-- General fixed-coordinate two-puncture `CanonicalLe` on `(P¹_F, {0, ∞}, x)` admitting arbitrary
Laurent polynomials `P(X) / X^k` in the fixed coordinate `X` (unlike the released `DivisorFormsAt 0 2`,
which quantifies over arbitrary local parameters `t` at `x` with fiber-summed `mass`). -/
def P1TwoPuncturesLaurentCanonicalLe {F : Type*} [Field F] [NumberField F]
    (x : F) (m : ℕ) (h : ℝ) : Prop :=
  ∀ (s : InfinitePlace F → RatFunc F) (a : InfinitePlace F → F)
    (s' : FinitePlace F → RatFunc F) (a' : FinitePlace F → F),
    (∀ v : InfinitePlace F, IsP1TwoPuncturesLaurentSection x (s v) (a v) ∧
      ∀ σ : F →+* ℂ, InfinitePlace.mk σ = v →
        p1Mass m (ratFuncComplexEval σ (s v)) ≤ 1) →
    (∀ w : FinitePlace F, IsP1TwoPuncturesLaurentSection x (s' w) (a' w) ∧
      IsLogarithmicPluriform
        ((s' w) • pluriformPower F m (KaehlerDifferential.D F (RatFunc F) RatFunc.X)) w.1) →
    {w : FinitePlace F | w (a' w) ≠ 1}.Finite →
      (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v))) +
        (∑ᶠ w : FinitePlace F, Real.log (w (a' w))) ≤ h

/-- **Barrier 1a' (General Fixed-Coordinate Two-Puncture Laurent-Polynomial Vacuity)**:
on `(P¹_F, {0, ∞}, x)` (`x ≠ 0`, `m ≥ 1`), every nonzero Laurent polynomial `P(X) / X^k` in the
fixed coordinate `X` has `p1Mass m = ⊤`, so `P1TwoPuncturesLaurentCanonicalLe x m h` holds
vacuously for **every** `h : ℝ`. -/
theorem p1TwoPuncturesLaurentCanonicalLe_vacuous {F : Type*} [Field F] [NumberField F]
    {x : F} (hx0 : x ≠ 0) {m : ℕ} (hm : 0 < m) (h : ℝ) :
    P1TwoPuncturesLaurentCanonicalLe x m h := by
  intro s a _ _ harch _ _
  have : Inhabited (InfinitePlace F) := Classical.inhabited_of_nonempty'
  let v₀ : InfinitePlace F := default
  obtain ⟨P, k, hP_ne, hk_root, hs_eq, _⟩ := (harch v₀).1.exists_reduced hx0
  let σ : F →+* ℂ := v₀.embedding
  have hmass_le := (harch v₀).2 σ (InfinitePlace.mk_embedding v₀)
  let D : F[X] := Polynomial.X ^ k
  have hD_ne : D ≠ 0 := pow_ne_zero k Polynomial.X_ne_zero
  have hs_div : s v₀ = algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) D := by
    rw [hs_eq]; dsimp [D]; simp [map_pow, RatFunc.algebraMap_X]
  have hPσ_ne : P.map σ ≠ 0 := Polynomial.map_ne_zero hP_ne
  have hPσ0 : k = 0 ∨ (P.map σ).eval 0 ≠ 0 :=
    hk_root.imp id fun h0 h => h0 (σ.injective (by
      rw [show (0 : ℂ) = σ 0 from (map_zero σ).symm, Polynomial.eval_map_apply] at h
      simpa using h))
  have hD_eval : ∀ z : ℂ, (D.map σ).eval z = z ^ k := by
    intro z; dsimp [D]; simp [Polynomial.map_pow]
  have heq := p1Mass_ratFuncComplexEval_eq σ m P D hD_ne
  rw [← hs_div] at heq
  simp_rw [hD_eval] at heq
  rw [heq, p1Mass_two_punctures_reduced_eq_top hm hPσ_ne hPσ0] at hmass_le
  exact False.elim ((not_lt_of_ge hmass_le) ENNReal.one_lt_top)

/-- **Barrier 1b (Low-Weight Three-Puncture Vacuity, `1 ≤ m ≤ 2`)**:
on `(P¹_F, {0, 1, ∞}, x)` (`x ∉ {0, 1}`), when `1 ≤ m ≤ 2`, every nonzero section has
`p1Mass m = ⊤`, so `P1ThreePuncturesCanonicalLe x m h` holds vacuously for **every** `h : ℝ`. -/
theorem p1ThreePuncturesCanonicalLe_vacuous_of_m_le_two {F : Type*} [Field F] [NumberField F]
    {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) {m : ℕ} (hm_pos : 0 < m) (hm_le : m ≤ 2) (h : ℝ) :
    P1ThreePuncturesCanonicalLe x m h := by
  intro s a _ _ harch _ _
  have : Inhabited (InfinitePlace F) := Classical.inhabited_of_nonempty'
  let v₀ : InfinitePlace F := default
  obtain ⟨P, k₀, k₁, hP_ne, hk₀_root, hk₁_root, hs_eq, _⟩ :=
    (harch v₀).1.exists_reduced hx0 hx1
  let σ : F →+* ℂ := v₀.embedding
  have hmass_le := (harch v₀).2 σ (InfinitePlace.mk_embedding v₀)
  let D : F[X] := Polynomial.X ^ k₀ * (Polynomial.X - 1) ^ k₁
  have hD_ne : D ≠ 0 :=
    mul_ne_zero (pow_ne_zero k₀ Polynomial.X_ne_zero)
      (pow_ne_zero k₁ (Polynomial.X_sub_C_ne_zero 1))
  have hs_div : s v₀ = algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) D := by
    rw [hs_eq]
    dsimp [D]
    simp [map_mul, map_pow, map_sub, RatFunc.algebraMap_X]
  have hPσ_ne : P.map σ ≠ 0 := Polynomial.map_ne_zero hP_ne
  have hPσ0 : k₀ = 0 ∨ (P.map σ).eval 0 ≠ 0 :=
    hk₀_root.imp id fun h0 h => h0 (σ.injective (by
      rw [show (0 : ℂ) = σ 0 from (map_zero σ).symm, Polynomial.eval_map_apply] at h
      simpa using h))
  have hPσ1 : k₁ = 0 ∨ (P.map σ).eval 1 ≠ 0 :=
    hk₁_root.imp id fun h1 h => h1 (σ.injective (by
      rw [show (1 : ℂ) = σ 1 from (map_one σ).symm, Polynomial.eval_map_apply] at h
      simpa using h))
  have hD_eval : ∀ z : ℂ, (D.map σ).eval z = z ^ k₀ * (z - 1) ^ k₁ := by
    intro z; dsimp [D]; simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]
  have heq := p1Mass_ratFuncComplexEval_eq σ m P D hD_ne
  rw [← hs_div] at heq
  simp_rw [hD_eval] at heq
  rw [heq, p1Mass_three_punctures_eq_top_of_m_le_two hm_pos hm_le hPσ_ne hPσ0 hPσ1] at hmass_le
  exact False.elim ((not_lt_of_ge hmass_le) ENNReal.one_lt_top)

/-- Common-line specialization of `CanonicalLe`: all archimedean and nonarchimedean places scale a
single fixed global rational $m$-form template `s₀ : RatFunc F` (`s_v = c_v • s₀`, `s'_w = c'_w • s₀`,
evaluating at `x` to `a_v = c_v * val_x`, `a'_w = c'_w * val_x` for `val_x ∈ F^\times`).
(At `m = 3` on `(P¹_F, {0, 1, ∞})`, `finite_p1Mass_m_eq_three_unique_exponents` forces every nonzero
reduced presentation with finite *archimedean* $L^{2/3}$ mass onto `s₀ = X⁻² (X - 1)⁻²`, whereas
`P1ThreePuncturesCanonicalLe` still permits independent logarithmic sections at finite places;
`P1SingleLineCanonicalLe` imposes the common-line restriction across all places.) -/
def P1SingleLineCanonicalLe {F : Type*} [Field F] [NumberField F]
    (s₀ : RatFunc F) (val_x : F) (m : ℕ) (h : ℝ) : Prop :=
  ∀ (c : InfinitePlace F → F) (c' : FinitePlace F → F),
    (∀ v : InfinitePlace F, c v ≠ 0 ∧
      ∀ σ : F →+* ℂ, InfinitePlace.mk σ = v →
        p1Mass m (fun z => (σ (c v)) * ratFuncComplexEval σ s₀ z) ≤ 1) →
    (∀ w : FinitePlace F, c' w ≠ 0 ∧
      IsLogarithmicPluriform
        ((algebraMap F (RatFunc F) (c' w) * s₀) •
          pluriformPower F m (KaehlerDifferential.D F (RatFunc F) RatFunc.X)) w.1) →
    {w : FinitePlace F | w (c' w * val_x) ≠ 1}.Finite →
      (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (c v * val_x))) +
        (∑ᶠ w : FinitePlace F, Real.log (w (c' w * val_x))) ≤ h

/-- **Barrier 2 (Common-Line `P1SingleLineCanonicalLe` Product-Formula Collapse)**:
for any fixed nonzero template `s₀ : RatFunc F` whose complex evaluations have finite positive
$L^{2/m}$ mass (`0 < p1Mass < ⊤`), there exists a constant `B₀ : ℝ` **completely independent of
`x` and `val_x`** such that `P1SingleLineCanonicalLe s₀ val_x m B₀` holds for **every**
`val_x ∈ F^\times`! -/
theorem p1SingleLineCanonicalLe_bounded_independent_of_x
    {F : Type*} [Field F] [NumberField F] {m : ℕ} (hm : 0 < m)
    {s₀ : RatFunc F} (hs₀ : s₀ ≠ 0)
    (hmass_pos : ∀ v : InfinitePlace F, 0 < p1Mass m (ratFuncComplexEval v.embedding s₀))
    (hmass_fin : ∀ v : InfinitePlace F, p1Mass m (ratFuncComplexEval v.embedding s₀) ≠ ⊤) :
    ∃ B₀ : ℝ, ∀ val_x : F, val_x ≠ 0 → P1SingleLineCanonicalLe s₀ val_x m B₀ := by
  classical
  have hnum_ne : s₀.num ≠ 0 := by
    intro h0; apply hs₀; rw [← RatFunc.num_div_denom s₀, h0, map_zero, zero_div]
  have hden_ne : s₀.denom ≠ 0 := RatFunc.denom_ne_zero s₀
  let coeffSet : Finset F :=
    (s₀.num.support.image s₀.num.coeff ∪ s₀.denom.support.image s₀.denom.coeff).filter (· ≠ 0)
  let placeSupport (y : F) : Finset (FinitePlace F) :=
    if hy : y = 0 then ∅
    else (show (Function.mulSupport fun w : FinitePlace F => w y).Finite from
      FinitePlace.hasFiniteMulSupport hy).toFinset
  have hmem_placeSupport : ∀ {y : F} (hy : y ≠ 0) (w : FinitePlace F),
      w y ≠ 1 → w ∈ placeSupport y := by
    intro y hy w hne1
    dsimp [placeSupport]
    split_ifs with h0
    · exact False.elim (hy h0)
    · exact Set.Finite.mem_toFinset _ |>.mpr hne1
  let S₀ : Finset (FinitePlace F) := coeffSet.biUnion placeSupport
  have hgauss_eq_one_outside : ∀ w : FinitePlace F, w ∉ S₀ →
      gaussRatFunc w.val (FinitePlace.add_le w) s₀ = 1 := by
    intro w hw_not
    have hpoly_one : ∀ q : F[X], q ≠ 0 →
        (∀ i ∈ q.support, q.coeff i ∈ coeffSet) →
        q.gaussNorm w.val 1 = 1 := by
      intro q hq hmem
      apply le_antisymm
      · obtain ⟨i, hi⟩ := Polynomial.exists_eq_gaussNorm w.val 1 q
        rw [hi, one_pow, mul_one]
        by_cases hci : q.coeff i = 0
        · rw [hci, map_zero]; exact zero_le_one
        · have hsupp : i ∈ q.support := Polynomial.mem_support_iff.mpr hci
          have hcs : q.coeff i ∈ coeffSet := hmem i hsupp
          have hw_one : w (q.coeff i) = 1 := by
            by_contra hne1
            apply hw_not
            rw [Finset.mem_biUnion]
            exact ⟨q.coeff i, hcs, hmem_placeSupport hci w hne1⟩
          exact le_of_eq hw_one
      · have hlc_ne : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
        have hsupp : q.natDegree ∈ q.support := Polynomial.mem_support_iff.mpr hlc_ne
        have hcs : q.coeff q.natDegree ∈ coeffSet := hmem q.natDegree hsupp
        have hw_one : w (q.coeff q.natDegree) = 1 := by
          by_contra hne1
          apply hw_not
          rw [Finset.mem_biUnion]
          exact ⟨q.coeff q.natDegree, hcs, hmem_placeSupport hlc_ne w hne1⟩
        have hle := q.le_gaussNorm w.val zero_le_one q.natDegree
        rw [one_pow, mul_one] at hle
        have : w.val (q.coeff q.natDegree) = w (q.coeff q.natDegree) := rfl
        rw [this, hw_one] at hle
        exact hle
    conv_lhs => rw [← RatFunc.num_div_denom s₀]
    rw [gaussRatFunc_div w.val (FinitePlace.add_le w)]
    have hn1 : s₀.num.gaussNorm w.1 1 = 1 := by
      refine hpoly_one s₀.num hnum_ne fun i hi => ?_
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi),
        Polynomial.mem_support_iff.mp hi⟩
    have hd1 : s₀.denom.gaussNorm w.1 1 = 1 := by
      refine hpoly_one s₀.denom hden_ne fun i hi => ?_
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi),
        Polynomial.mem_support_iff.mp hi⟩
    rw [hn1, hd1, div_one]
  let B_arch : ℝ :=
    ∑ v : InfinitePlace F, (v.mult : ℝ) *
      Real.log (((p1Mass m (ratFuncComplexEval v.embedding s₀)).toReal) ^ (-((m : ℝ) / 2)))
  let B_fin : ℝ :=
    ∑ w ∈ S₀, max 0 (-Real.log (gaussRatFunc w.1 (FinitePlace.add_le w) s₀))
  refine ⟨B_arch + B_fin, ?_⟩
  intro val_x hval_x c c' harch hnonarch hfin_prod
  have harch_le : ∀ v : InfinitePlace F,
      Real.log (v (c v * val_x)) ≤
        Real.log (((p1Mass m (ratFuncComplexEval v.embedding s₀)).toReal) ^ (-((m : ℝ) / 2))) +
          Real.log (v val_x) := by
    intro v
    have hmass_le := (harch v).2 v.embedding (InfinitePlace.mk_embedding v)
    have hc_bound := norm_le_of_p1Mass_smul_le_one hm (hmass_pos v) (hmass_fin v) hmass_le
    rw [InfinitePlace.norm_embedding_eq v (c v)] at hc_bound
    have hvc_pos : 0 < v (c v) := InfinitePlace.pos_iff.mpr (harch v).1
    have hvval_pos : 0 < v val_x := InfinitePlace.pos_iff.mpr hval_x
    rw [map_mul, Real.log_mul (ne_of_gt hvc_pos) (ne_of_gt hvval_pos)]
    gcongr
  have hnonarch_le : ∀ w : FinitePlace F,
      Real.log (w (c' w * val_x)) ≤
        -Real.log (gaussRatFunc w.1 (FinitePlace.add_le w) s₀) + Real.log (w val_x) := by
    intro w
    have hcw_le := isLogarithmicPluriform_globalLine_le w.1 (FinitePlace.add_le w)
      hs₀ (c' w) (hnonarch w).2
    have hwc_pos : 0 < w (c' w) := FinitePlace.pos_iff.mpr (hnonarch w).1
    have hwval_pos : 0 < w val_x := FinitePlace.pos_iff.mpr hval_x
    have hle_log := Real.log_le_log hwc_pos hcw_le
    rw [Real.log_inv] at hle_log
    rw [map_mul, Real.log_mul (ne_of_gt hwc_pos) (ne_of_gt hwval_pos)]
    linarith
  let S : Finset (FinitePlace F) :=
    S₀ ∪ hfin_prod.toFinset ∪ (FinitePlace.hasFiniteMulSupport hval_x).toFinset
  have hsum_prod : (∑ᶠ w : FinitePlace F, Real.log (w (c' w * val_x))) =
      ∑ w ∈ S, Real.log (w (c' w * val_x)) := by
    refine finsum_eq_sum_of_support_subset _ ?_
    intro w hw
    rw [Function.mem_support] at hw
    have hne1 : w (c' w * val_x) ≠ 1 := fun h1 => hw (by rw [h1, Real.log_one])
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (hfin_prod.mem_toFinset.mpr hne1))
  have hsum_val : (∑ᶠ w : FinitePlace F, Real.log (w val_x)) =
      ∑ w ∈ S, Real.log (w val_x) := by
    refine finsum_eq_sum_of_support_subset _ ?_
    intro w hw
    rw [Function.mem_support] at hw
    have hne1 : w val_x ≠ 1 := fun h1 => hw (by rw [h1, Real.log_one])
    exact Finset.mem_union_right _
      ((FinitePlace.hasFiniteMulSupport hval_x).mem_toFinset.mpr hne1)
  have hfin_cap : (∑ w ∈ S, -Real.log (gaussRatFunc w.1 (FinitePlace.add_le w) s₀)) ≤ B_fin := by
    have hsub : S₀ ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
    calc
      (∑ w ∈ S, -Real.log (gaussRatFunc w.1 (FinitePlace.add_le w) s₀))
          ≤ ∑ w ∈ S, max 0 (-Real.log (gaussRatFunc w.1 (FinitePlace.add_le w) s₀)) :=
            Finset.sum_le_sum fun w _ => le_max_right 0 _
      _ = ∑ w ∈ S₀, max 0 (-Real.log (gaussRatFunc w.1 (FinitePlace.add_le w) s₀)) := by
            symm
            refine Finset.sum_subset hsub ?_
            intro w _ hw_not
            rw [hgauss_eq_one_outside w hw_not, Real.log_one, neg_zero, max_self]
  have hfin_sum_le :
      (∑ᶠ w : FinitePlace F, Real.log (w (c' w * val_x))) ≤
        B_fin + (∑ᶠ w : FinitePlace F, Real.log (w val_x)) := by
    rw [hsum_prod, hsum_val]
    calc
      (∑ w ∈ S, Real.log (w (c' w * val_x)))
          ≤ ∑ w ∈ S, (-Real.log (gaussRatFunc w.1 (FinitePlace.add_le w) s₀) +
              Real.log (w val_x)) :=
            Finset.sum_le_sum fun w _ => hnonarch_le w
      _ = (∑ w ∈ S, -Real.log (gaussRatFunc w.1 (FinitePlace.add_le w) s₀)) +
            (∑ w ∈ S, Real.log (w val_x)) := Finset.sum_add_distrib
      _ ≤ B_fin + (∑ w ∈ S, Real.log (w val_x)) := by gcongr
  have harch_sum_le :
      (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (c v * val_x))) ≤
        B_arch + (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v val_x)) := by
    calc
      (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (c v * val_x)))
          ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) *
              (Real.log (((p1Mass m (ratFuncComplexEval v.embedding s₀)).toReal) ^
                (-((m : ℝ) / 2))) + Real.log (v val_x)) :=
            Finset.sum_le_sum fun v _ =>
              mul_le_mul_of_nonneg_left (harch_le v) (Nat.cast_nonneg v.mult)
      _ = B_arch + (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v val_x)) := by
            simp only [mul_add, Finset.sum_add_distrib]
            rfl
  have hpf := sum_infinitePlace_add_finsum_finitePlace_log_eq_zero hval_x
  linarith

/-- Unbounded growth of `logHeight₁ ((2 : F)^N)` along `x_N = 2^N ∈ F \ {0, 1}` (`N ≥ 1`),
contrasting directly with the `x`-independent constant `B₀` of
`p1SingleLineCanonicalLe_bounded_independent_of_x`. -/
theorem logHeight₁_two_pow_ge {F : Type*} [Field F] [NumberField F] (N : ℕ) :
    (N : ℝ) * (Module.finrank ℚ F : ℝ) * Real.log 2 ≤ Height.logHeight₁ ((2 : F) ^ N) := by
  rw [Height.logHeight₁_pow]
  have hfin_nonneg : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w (2 : F)) := by
    classical
    by_cases hsupp : (Function.support fun w : FinitePlace F => Real.posLog (w (2 : F))).Finite
    · rw [finsum_eq_sum _ hsupp]
      exact Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    · rw [finsum_of_infinite_support hsupp]
  have harch_eq : (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v (2 : F))) =
      (Module.finrank ℚ F : ℝ) * Real.log 2 := by
    have hv2 : ∀ v : InfinitePlace F, v (2 : F) = 2 := by
      intro v
      rw [← InfinitePlace.norm_embedding_eq v 2, map_ofNat, Complex.norm_ofNat]
    have hposLog2 : Real.posLog (2 : ℝ) = Real.log 2 := by
      rw [Real.posLog_eq_log_max_one (by norm_num), max_eq_right (by norm_num)]
    simp only [hv2, hposLog2, ← Finset.sum_mul]
    have hmult : (∑ v : InfinitePlace F, (v.mult : ℝ)) = (Module.finrank ℚ F : ℝ) := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [hmult]
  have hbase : (Module.finrank ℚ F : ℝ) * Real.log 2 ≤ Height.logHeight₁ (2 : F) := by
    rw [NumberField.logHeight₁_eq, harch_eq]
    linarith
  have := mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg N)
  linarith

/-! ## 5. Barrier 3: Verbatim `IsDisc 0` and `HeightLe 0` Unbounded-Below Degeneracy on `F⸨X⸩` -/

/-- Alpöge's verbatim `IsDisc g` (`SharpMordellConjecture.lean` lines 47–50) over `F⸨X⸩`. -/
def AlpogeIsDisc {F E : Type*} [Field F] [Field E] [Algebra F E]
    (g : ℕ) {A : Subalgebra F F⸨X⸩} (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) : Prop :=
  μ ≠ 0 ∧
    (∀ f : A, (ι f).order = f.1.order ∧
      (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) ∧
    ∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ f ∈ Submodule.span E (Set.range ι),
      f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧ ∀ n : ℤ, v (f.coeff n) ≤ 1

/-- Alpöge's verbatim `HeightLe g A h` (`SharpMordellConjecture.lean` lines 56–60). -/
def AlpogeHeightLe {F : Type} [Field F] (g : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (μ : InfinitePlace E → E) (ν : FinitePlace E → E),
    (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, AlpogeIsDisc g v.1 ι (μ v)) ∧
    (∀ w, ∃ ι : A →ₐ[F] E⸨X⸩, AlpogeIsDisc g w.1 ι (ν w)) ∧
    {w : FinitePlace E | w (ν w) ≠ 1}.Finite ∧
    -((∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v))) +
      (∑ᶠ w : FinitePlace E, Real.log (w (ν w)))) ≤ (Module.finrank F E : ℝ) * h

private def laurentScaleFun {F E : Type*} [Field F] [Field E] [Algebra F E]
    (μ : E) (f : F⸨X⸩) : E⸨X⸩ where
  coeff n := μ ^ n * algebraMap F E (f.coeff n)
  isPWO_support' := by
    refine f.isPWO_support.mono ?_
    intro n hn
    rw [Function.mem_support] at hn
    rw [HahnSeries.mem_support]
    exact fun h0 => hn (by simp [h0])

@[simp]
private theorem laurentScaleFun_coeff {F E : Type*} [Field F] [Field E] [Algebra F E]
    (μ : E) (f : F⸨X⸩) (n : ℤ) :
    (laurentScaleFun (F := F) μ f).coeff n = μ ^ n * algebraMap F E (f.coeff n) := rfl

private theorem laurentScaleFun_support {F E : Type*} [Field F] [Field E] [Algebra F E]
    {μ : E} (hμ : μ ≠ 0) (f : F⸨X⸩) :
    (laurentScaleFun (F := F) μ f).support = f.support := by
  ext n
  simp [HahnSeries.mem_support, zpow_ne_zero n hμ]

/-- Formal coordinate scaling `X ↦ μ X` (`coeff n ↦ μ^n * algebraMap F E (f.coeff n)`) as an
`F`-algebra homomorphism `F⸨X⸩ →ₐ[F] E⸨X⸩` for any `μ ∈ E^\times`. -/
def laurentScaleAlgHom {F E : Type*} [Field F] [Field E] [Algebra F E]
    {μ : E} (hμ : μ ≠ 0) : F⸨X⸩ →ₐ[F] E⸨X⸩ where
  toFun := laurentScaleFun μ
  map_one' := by
    ext n
    simp only [laurentScaleFun_coeff, HahnSeries.coeff_one]
    split_ifs with hn
    · subst hn; simp
    · simp
  map_mul' x y := by
    ext n
    simp only [laurentScaleFun_coeff, HahnSeries.coeff_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun ij _ => ij) ?_ ?_ ?_ ?_
    · intro ij hij
      rw [Finset.mem_antidiagonal] at hij ⊢
      rwa [laurentScaleFun_support hμ x, laurentScaleFun_support hμ y]
    · intro _ _ _ _ h; exact h
    · intro ij hij
      refine ⟨ij, ?_, rfl⟩
      rw [Finset.mem_antidiagonal] at hij ⊢
      rwa [laurentScaleFun_support hμ x, laurentScaleFun_support hμ y] at hij
    · intro ij hij
      rw [Finset.mem_antidiagonal] at hij
      rw [← hij.2.2, zpow_add₀ hμ, map_mul]
      ring
  map_zero' := by
    ext n
    simp
  map_add' x y := by
    ext n
    simp [HahnSeries.coeff_add, map_add, mul_add]
  commutes' r := by
    ext n
    rw [laurentScaleFun_coeff]
    have hF : (algebraMap F F⸨X⸩ r).coeff n = if n = 0 then r else 0 := by
      change (HahnSeries.ofPowerSeries ℤ F (algebraMap F (PowerSeries F) r)).coeff n = _
      rw [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
        HahnSeries.C_apply, HahnSeries.coeff_single]
      split_ifs <;> rfl
    have hE : (algebraMap F E⸨X⸩ r).coeff n = if n = 0 then algebraMap F E r else 0 := by
      change (HahnSeries.ofPowerSeries ℤ E (algebraMap F (PowerSeries E) r)).coeff n = _
      rw [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
        HahnSeries.C_apply, HahnSeries.coeff_single]
      split_ifs <;> rfl
    rw [hF, hE]
    split_ifs with hn
    · subst hn; simp
    · simp

theorem laurentScaleAlgHom_support {F E : Type*} [Field F] [Field E] [Algebra F E]
    {μ : E} (hμ : μ ≠ 0) (f : F⸨X⸩) :
    (laurentScaleAlgHom (F := F) hμ f).support = f.support :=
  laurentScaleFun_support hμ f

theorem laurentScaleAlgHom_order {F E : Type*} [Field F] [Field E] [Algebra F E]
    {μ : E} (hμ : μ ≠ 0) (f : F⸨X⸩) :
    (laurentScaleAlgHom (F := F) hμ f).order = f.order := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hsf : laurentScaleAlgHom (F := F) hμ f ≠ 0 := by
      intro h0
      apply hf
      rw [← HahnSeries.support_eq_empty_iff, ← laurentScaleAlgHom_support hμ f, h0,
        HahnSeries.support_zero]
    apply le_antisymm
    · refine HahnSeries.order_le_of_coeff_ne_zero ?_
      have hne : f.coeff f.order ≠ 0 := fun h0 => hf (HahnSeries.coeff_order_eq_zero.mp h0)
      change μ ^ f.order * algebraMap F E (f.coeff f.order) ≠ 0
      exact mul_ne_zero (zpow_ne_zero _ hμ) (by simpa using hne)
    · refine HahnSeries.order_le_of_coeff_ne_zero ?_
      let g := laurentScaleAlgHom (F := F) hμ f
      have hne : g.coeff g.order ≠ 0 := fun h0 => hsf (HahnSeries.coeff_order_eq_zero.mp h0)
      change μ ^ g.order * algebraMap F E (f.coeff g.order) ≠ 0 at hne
      intro h0
      have h0' : f.coeff g.order = 0 := h0
      rw [h0', map_zero, mul_zero] at hne
      exact hne rfl

theorem laurentScaleAlgHom_leadingCoeff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {μ : E} (hμ : μ ≠ 0) (f : F⸨X⸩) :
    (laurentScaleAlgHom (F := F) hμ f).leadingCoeff =
      μ ^ f.order * algebraMap F E f.leadingCoeff := by
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, laurentScaleAlgHom_order hμ f]
  rfl

/-- **Barrier 3a (`AlpogeIsDisc 0` Universal Admissibility)**:
at genus `g = 0`, `Set.Icc (2 * 0) (4 * 0) = {0}` only constrains pole order `k = 0`, which is
witnessed by `1 = ι 1 ∈ E⸨X⸩` for **every** nonzero `μ ∈ E^\times` and **every** `v`. -/
theorem alpogeIsDisc_zero_of_ne_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    (A : Subalgebra F F⸨X⸩) (v : AbsoluteValue E ℝ) {μ : E} (hμ : μ ≠ 0) :
    AlpogeIsDisc 0 v ((laurentScaleAlgHom (F := F) hμ).comp A.val) μ := by
  refine ⟨hμ, ?_, ?_⟩
  · intro f
    exact ⟨laurentScaleAlgHom_order hμ f.1, laurentScaleAlgHom_leadingCoeff hμ f.1⟩
  · intro k hk
    have hk0 : k = 0 := by
      simp only [mul_zero, Set.mem_Icc, nonpos_iff_eq_zero] at hk
      exact hk.2
    subst hk0
    refine ⟨(1 : E⸨X⸩), ?_, ?_, HahnSeries.leadingCoeff_one, ?_⟩
    · refine Submodule.subset_span ⟨(1 : A), ?_⟩
      exact map_one _
    · simp
    · intro n
      rw [HahnSeries.coeff_one]
      split_ifs
      · rw [v.map_one]
      · rw [v.map_zero]; exact zero_le_one

/-- **Barrier 3b (`AlpogeHeightLe 0` Unbounded-Below Degeneracy)**:
for every number field `F`, every subalgebra `A : Subalgebra F F⸨X⸩`, and **every** real threshold
`h : ℝ` (arbitrarily negative, so `sInf {h | AlpogeHeightLe 0 A h} = -∞`),
`AlpogeHeightLe 0 A h` holds unconditionally! -/
theorem alpogeHeightLe_zero_every_bound {F : Type} [Field F] [NumberField F]
    (A : Subalgebra F F⸨X⸩) (h : ℝ) :
    AlpogeHeightLe 0 A h := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (-h) + 1)
  have hN_pos : 0 < N := by
    have : 0 < Real.exp (-h) + 1 := by positivity
    have hlt : 0 < (N : ℝ) := lt_trans this hN
    exact Nat.cast_pos.mp hlt
  have hNF_ne : ((N : F)) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN_pos)
  refine ⟨F, inferInstance, inferInstance, inferInstance,
    fun _ => (N : F), fun _ => (1 : F), ?_, ?_, ?_, ?_⟩
  · intro v
    exact ⟨(laurentScaleAlgHom hNF_ne).comp A.val, alpogeIsDisc_zero_of_ne_zero A v.1 hNF_ne⟩
  · intro w
    exact ⟨(laurentScaleAlgHom one_ne_zero).comp A.val, alpogeIsDisc_zero_of_ne_zero A w.1 one_ne_zero⟩
  · simp
  · have hfin0 : (∑ᶠ w : FinitePlace F, Real.log (w (1 : F))) = 0 := by
      simp [map_one, Real.log_one]
    have hvN : ∀ v : InfinitePlace F, v (N : F) = (N : ℝ) := by
      intro v
      rw [← InfinitePlace.norm_embedding_eq v (N : F), map_natCast, Complex.norm_natCast]
    rw [hfin0, add_zero]
    simp only [hvN, ← Finset.sum_mul]
    have hmult : (∑ v : InfinitePlace F, (v.mult : ℝ)) = (Module.finrank ℚ F : ℝ) := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hfr_self : Module.finrank F F = 1 := Module.finrank_self F
    rw [hmult, hfr_self, Nat.cast_one, one_mul]
    have hlogN : -h ≤ Real.log (N : ℝ) := by
      rw [← Real.log_exp (-h)]
      exact Real.log_le_log (Real.exp_pos _) (by linarith)
    have hd_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ F : ℝ) := by
      have hpos : 1 ≤ Module.finrank ℚ F := by
        rw [← NumberField.totalWeight_eq_finrank]
        exact NumberField.totalWeight_pos F
      exact_mod_cast hpos
    have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := by
      refine Real.log_nonneg ?_
      have : 1 ≤ Real.exp (-h) + 1 := by linarith [Real.exp_pos (-h)]
      linarith
    have : -h ≤ (Module.finrank ℚ F : ℝ) * Real.log (N : ℝ) := by
      calc
        -h ≤ 1 * Real.log (N : ℝ) := by linarith
        _ ≤ (Module.finrank ℚ F : ℝ) * Real.log (N : ℝ) :=
              mul_le_mul_of_nonneg_right hd_ge1 hlogN_nonneg
    linarith

/-! ## 6. Barrier 4: Bost Cauchy-Jet Sign Reversal and Hasse–Schmidt Wronskian Weight-Zero Cancellation -/

/-- Logarithmic formal-disc height functional of a placewise parameter assignment `(μ, ν)`
(`SharpMordellConjecture.lean` line 60). -/
def formalDiscLogHeight {F : Type*} [Field F] [NumberField F]
    (μ : InfinitePlace F → F) (ν : FinitePlace F → F) : ℝ :=
  -((∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (μ v))) +
    (∑ᶠ w : FinitePlace F, Real.log (w (ν w))))

/-- **Barrier 4a (Bost Cauchy-Jet Comparison Sign Reversal)**:
applying Cauchy / ultrametric jet bounds on local formal discs of radii `|μ_v|_v` and `|ν_w|_w`
(`v (a v) ≤ C_arch^m * (v (μ v))⁻¹^m` and `w (a' w) ≤ (w (ν w))⁻¹^m`) yields
`H_forms ≤ m * formalDiscLogHeight μ ν + [F : ℚ] * m * log C_arch` — the **upper** bound on
`H_forms` in terms of `H_disc`, strictly opposite to the `DiscsOfWeil` lower-bound direction
needed to upper-bound `H_disc` from `H_forms`. -/
theorem bostCauchyJet_sign_reversal {F : Type*} [Field F] [NumberField F]
    {m : ℕ} {C_arch : ℝ} (hC : 1 ≤ C_arch)
    (μ : InfinitePlace F → F) (ν : FinitePlace F → F)
    (hμ : ∀ v, μ v ≠ 0) (hν : ∀ w, ν w ≠ 0)
    (hfin_ν : {w : FinitePlace F | w (ν w) ≠ 1}.Finite)
    (a : InfinitePlace F → F) (a' : FinitePlace F → F)
    (ha : ∀ v, a v ≠ 0) (ha' : ∀ w, a' w ≠ 0)
    (hfin_a' : {w : FinitePlace F | w (a' w) ≠ 1}.Finite)
    (hcauchy_arch : ∀ v : InfinitePlace F, v (a v) ≤ C_arch ^ m * (v (μ v))⁻¹ ^ m)
    (hcauchy_fin : ∀ w : FinitePlace F, w (a' w) ≤ (w (ν w))⁻¹ ^ m) :
    (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v))) +
      (∑ᶠ w : FinitePlace F, Real.log (w (a' w))) ≤
      (m : ℝ) * formalDiscLogHeight μ ν +
        (Module.finrank ℚ F : ℝ) * (m : ℝ) * Real.log C_arch := by
  classical
  have hC_pos : 0 < C_arch := lt_of_lt_of_le zero_lt_one hC
  have harch_log : ∀ v : InfinitePlace F,
      Real.log (v (a v)) ≤ -(m : ℝ) * Real.log (v (μ v)) + (m : ℝ) * Real.log C_arch := by
    intro v
    have hva_pos : 0 < v (a v) := InfinitePlace.pos_iff.mpr (ha v)
    have hvμ_pos : 0 < v (μ v) := InfinitePlace.pos_iff.mpr (hμ v)
    have hle := Real.log_le_log hva_pos (hcauchy_arch v)
    rw [Real.log_mul (ne_of_gt (pow_pos hC_pos m)) (ne_of_gt (pow_pos (inv_pos.mpr hvμ_pos) m)),
      Real.log_pow, Real.log_pow, Real.log_inv] at hle
    linarith
  have hfin_log : ∀ w : FinitePlace F,
      Real.log (w (a' w)) ≤ -(m : ℝ) * Real.log (w (ν w)) := by
    intro w
    have hwa_pos : 0 < w (a' w) := FinitePlace.pos_iff.mpr (ha' w)
    have hwν_pos : 0 < w (ν w) := FinitePlace.pos_iff.mpr (hν w)
    have hle := Real.log_le_log hwa_pos (hcauchy_fin w)
    rw [Real.log_pow, Real.log_inv] at hle
    linarith
  let S : Finset (FinitePlace F) := hfin_a'.toFinset ∪ hfin_ν.toFinset
  have hsum_a' : (∑ᶠ w : FinitePlace F, Real.log (w (a' w))) = ∑ w ∈ S, Real.log (w (a' w)) := by
    refine finsum_eq_sum_of_support_subset _ ?_
    intro w hw
    rw [Function.mem_support] at hw
    have hne1 : w (a' w) ≠ 1 := fun h1 => hw (by rw [h1, Real.log_one])
    exact Finset.mem_union_left _ (hfin_a'.mem_toFinset.mpr hne1)
  have hsum_ν : (∑ᶠ w : FinitePlace F, Real.log (w (ν w))) = ∑ w ∈ S, Real.log (w (ν w)) := by
    refine finsum_eq_sum_of_support_subset _ ?_
    intro w hw
    rw [Function.mem_support] at hw
    have hne1 : w (ν w) ≠ 1 := fun h1 => hw (by rw [h1, Real.log_one])
    exact Finset.mem_union_right _ (hfin_ν.mem_toFinset.mpr hne1)
  have hfin_sum : (∑ᶠ w : FinitePlace F, Real.log (w (a' w))) ≤
      -(m : ℝ) * (∑ᶠ w : FinitePlace F, Real.log (w (ν w))) := by
    rw [hsum_a', hsum_ν]
    have hle := Finset.sum_le_sum fun w (_ : w ∈ S) => hfin_log w
    simpa [← Finset.mul_sum] using hle
  have harch_sum :
      (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v))) ≤
        -(m : ℝ) * (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (μ v))) +
          (Module.finrank ℚ F : ℝ) * (m : ℝ) * Real.log C_arch := by
    have hle := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (harch_log v) (Nat.cast_nonneg v.mult)
    have hmult : (∑ v : InfinitePlace F, (v.mult : ℝ)) = (Module.finrank ℚ F : ℝ) := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hrhs : (∑ v : InfinitePlace F, (v.mult : ℝ) *
        (-(m : ℝ) * Real.log (v (μ v)) + (m : ℝ) * Real.log C_arch)) =
        -(m : ℝ) * (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (μ v))) +
          (∑ v : InfinitePlace F, (v.mult : ℝ)) * ((m : ℝ) * Real.log C_arch) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      have : (∑ x : InfinitePlace F, (x.mult : ℝ) * (-(m : ℝ) * Real.log (x (μ x)))) =
          -(m : ℝ) * (∑ x : InfinitePlace F, (x.mult : ℝ) * Real.log (x (μ x))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [this]
    rw [hrhs, hmult] at hle
    linarith
  unfold formalDiscLogHeight
  linarith

/-- **Sign-Reversal Witness (`formalDiscLogHeight → +∞` while Cauchy-Jet Hypotheses Hold at `H_forms = 0`)**:
for **every** threshold `K : ℝ`, there exist nonzero disc parameters `(μ, ν)` satisfying the
Cauchy-jet hypotheses with `a = 1`, `a' = 1` (`H_forms = 0`, `C_arch = 1`) while
`formalDiscLogHeight μ ν > K` — proving no reverse inequality `H_disc ≤ α * H_forms + B` can
follow from Cauchy-jet bounds alone. -/
theorem bostCauchyJet_cannot_upper_bound_discHeight
    {F : Type*} [Field F] [NumberField F] (m : ℕ) (K : ℝ) :
    ∃ (μ : InfinitePlace F → F) (ν : FinitePlace F → F),
      (∀ v, μ v ≠ 0) ∧ (∀ w, ν w ≠ 0) ∧
      {w : FinitePlace F | w (ν w) ≠ 1}.Finite ∧
      (∀ v : InfinitePlace F, v (1 : F) ≤ (1 : ℝ) ^ m * (v (μ v))⁻¹ ^ m) ∧
      (∀ w : FinitePlace F, w (1 : F) ≤ (w (ν w))⁻¹ ^ m) ∧
      K < formalDiscLogHeight μ ν := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (max 0 K) + 2)
  have hN_ge2 : 2 ≤ N := by
    have : 2 < (N : ℝ) := lt_trans (by linarith [Real.exp_pos (max 0 K)]) hN
    exact_mod_cast le_of_lt this
  have hN_pos : 0 < N := by omega
  have hNF_ne : ((N : F))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (ne_of_gt hN_pos))
  refine ⟨fun _ => ((N : F))⁻¹, fun _ => (1 : F),
    fun _ => hNF_ne, fun _ => one_ne_zero, by simp, ?_, ?_, ?_⟩
  · intro v
    have hvN : v ((N : F)⁻¹) = ((N : ℝ))⁻¹ := by
      rw [map_inv₀, ← InfinitePlace.norm_embedding_eq v (N : F), map_natCast, Complex.norm_natCast]
    rw [map_one, one_pow, one_mul, hvN, inv_inv]
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ N by omega))
  · intro w
    simp
  · unfold formalDiscLogHeight
    have hfin0 : (∑ᶠ w : FinitePlace F, Real.log (w (1 : F))) = 0 := by
      simp [map_one, Real.log_one]
    have hvN : ∀ v : InfinitePlace F, v ((N : F)⁻¹) = ((N : ℝ))⁻¹ := by
      intro v
      rw [map_inv₀, ← InfinitePlace.norm_embedding_eq v (N : F), map_natCast, Complex.norm_natCast]
    rw [hfin0, add_zero]
    simp only [hvN, Real.log_inv, mul_neg, Finset.sum_neg_distrib, neg_neg, ← Finset.sum_mul]
    have hmult : (∑ v : InfinitePlace F, (v.mult : ℝ)) = (Module.finrank ℚ F : ℝ) := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hd_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ F : ℝ) := by
      have hpos : 1 ≤ Module.finrank ℚ F := by
        rw [← NumberField.totalWeight_eq_finrank]
        exact NumberField.totalWeight_pos F
      exact_mod_cast hpos
    rw [hmult]
    have hlogN_gt : max 0 K < Real.log (N : ℝ) := by
      rw [← Real.log_exp (max 0 K)]
      exact Real.log_lt_log (Real.exp_pos _) (by linarith)
    have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_le_of_lt (le_max_left 0 K) hlogN_gt
    calc
      K ≤ max 0 K := le_max_right 0 K
      _ < 1 * Real.log (N : ℝ) := by linarith
      _ ≤ (Module.finrank ℚ F : ℝ) * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_right hd_ge1 (le_of_lt hlogN_pos)

/-- Hasse–Schmidt differential-jet matrix under formal parameter scaling `T = μ X` and
differential frame change `(dT)^⊗m = μ^m (dX)^⊗m`: entry `(i, j)` scales by `μ^(j - m)`. -/
def hasseSchmidtDiffJetMatrix {E : Type*} [Field E] {r : ℕ}
    (J : Matrix (Fin r) (Fin r) E) (μ : E) (m : ℕ) : Matrix (Fin r) (Fin r) E :=
  Matrix.of fun i j => μ ^ (((j : ℕ) : ℤ) - (m : ℤ)) * J i j

/-- Pole-normalized / balanced Hasse–Schmidt Wronskian matrix where the frame weight `-m`,
jet weight `+j`, and pole/residue normalization `+(m - j)` sum to `0`
(`w_frame + w_jet + w_pole = -m + j + (m - j) = 0`). -/
def balancedWronskianMatrix {E : Type*} [Field E] {r : ℕ}
    (J : Matrix (Fin r) (Fin r) E) (μ : E) (m : ℕ) : Matrix (Fin r) (Fin r) E :=
  Matrix.of fun i j =>
    μ ^ (-(m : ℤ)) * (μ ^ ((j : ℕ) : ℤ) * (μ ^ ((m : ℤ) - ((j : ℕ) : ℤ)) * J i j))

/-- **Barrier 4b-i (Exact Algebraic Weight-Zero Cancellation in Balanced Wronskian Determinants)**:
for every nonzero disc parameter `μ ∈ E^\times`, `det (balancedWronskianMatrix J μ m) = det J`
identically — `μ` cancels out of every entry and out of the determinant. -/
theorem det_balancedWronskianMatrix_eq {E : Type*} [Field E] {r : ℕ}
    (J : Matrix (Fin r) (Fin r) E) {μ : E} (hμ : μ ≠ 0) (m : ℕ) :
    (balancedWronskianMatrix J μ m).det = J.det := by
  congr 1
  ext i j
  dsimp [balancedWronskianMatrix]
  rw [← mul_assoc, ← mul_assoc, ← zpow_add₀ hμ, ← zpow_add₀ hμ]
  have hexp : -(m : ℤ) + ((j : ℕ) : ℤ) + ((m : ℤ) - ((j : ℕ) : ℤ)) = 0 := by ring
  rw [hexp, zpow_zero, one_mul]

/-- Exact determinant scaling law of the unnormalized Hasse–Schmidt differential-jet matrix
`hasseSchmidtDiffJetMatrix J μ m`:
`det (hasseSchmidtDiffJetMatrix J μ m) = μ ^ (∑ j : Fin r, ((j : ℤ) - (m : ℤ))) * det J`. -/
theorem det_hasseSchmidtDiffJetMatrix {E : Type*} [Field E] {r : ℕ}
    (J : Matrix (Fin r) (Fin r) E) {μ : E} (hμ : μ ≠ 0) (m : ℕ) :
    (hasseSchmidtDiffJetMatrix J μ m).det =
      μ ^ (∑ j : Fin r, (((j : ℕ) : ℤ) - (m : ℤ))) * J.det := by
  have hmul : hasseSchmidtDiffJetMatrix J μ m =
      J * Matrix.diagonal (fun j : Fin r => μ ^ (((j : ℕ) : ℤ) - (m : ℤ))) := by
    ext i j
    simp [hasseSchmidtDiffJetMatrix, Matrix.mul_diagonal, mul_comm]
  rw [hmul, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : (∏ j : Fin r, μ ^ (((j : ℕ) : ℤ) - (m : ℤ))) =
      μ ^ (∑ j : Fin r, (((j : ℕ) : ℤ) - (m : ℤ))) := by
    induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hμ, ih]
  rw [hprod, mul_comm]

/-- **Barrier 4b-ii (Global Wronskian Product-Formula `μ`-Cancellation)**:
even for the unnormalized differential-jet matrix `hasseSchmidtDiffJetMatrix J μ m` (where
`∑ j, (j - m) ≠ 0`), under any global parameter rescaling `μ ∈ F^\times` on a nonzero Wronskian
(`J.det ≠ 0`), the global placewise logarithmic determinant sum is **completely invariant
under `μ`** (`= 0`, identical to `J.det` itself) by the Product Formula! -/
theorem wronskian_productFormula_mu_cancellation
    {F : Type*} [Field F] [NumberField F] {r : ℕ}
    (J : Matrix (Fin r) (Fin r) F) (hdet : J.det ≠ 0)
    {μ : F} (hμ : μ ≠ 0) (m : ℕ) :
    (∑ v : InfinitePlace F, (v.mult : ℝ) *
        Real.log (v (hasseSchmidtDiffJetMatrix J μ m).det)) +
      (∑ᶠ w : FinitePlace F,
        Real.log (w (hasseSchmidtDiffJetMatrix J μ m).det)) = 0 := by
  have hdet_scaled : (hasseSchmidtDiffJetMatrix J μ m).det ≠ 0 := by
    rw [det_hasseSchmidtDiffJetMatrix J hμ m]
    exact mul_ne_zero (zpow_ne_zero _ hμ) hdet
  exact sum_infinitePlace_add_finsum_finitePlace_log_eq_zero hdet_scaled

end TruthMines.LogarithmicPluriformShtukaBarriers

end
