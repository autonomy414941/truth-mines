/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.RankOneCharacters
public import TruthMines.Core.NumberTheory.Automorphic.Global.CompressedCharacter
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSummand
public import TruthMines.Core.NumberTheory.Automorphic.Global.WhittakerPeriod
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.UnramifiedEqualRank
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.RepresentedHermitian
public import TruthMines.Core.NumberTheory.Automorphic.SatakeEulerUniqueness
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.CartanBasis
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.AdelicParameter
public import TruthMines.Core.NumberTheory.Arith.Prime.Summable
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial Rankin–Selberg Euler products and Hilbert Schur dichotomy

We establish two foundation components connecting `Global/RankinSelberg/`,
`RankinSelberg/UnramifiedEqualRank`, `Global/WhittakerPeriod`,
`Global/CompressedCharacter`, `Global/CuspidalSummand`, and
`SatakeEulerUniqueness`:

1. **Partial Rankin–Selberg Euler products (`partialRankinSelbergL`):**
   raw infinite Euler product outside a finite set `S` of finite places,
   meaningful as an Euler product only in its half-plane of absolute
   convergence (`Re(s) > σ₀ + τ₀ + 1`) — not a meromorphic continuation
   (outside convergence, Mathlib's `tprod_eq_one_of_not_multipliable` returns
   `1`). Within the convergence half-plane we prove absolute convergence,
   nonvanishing, holomorphy (`FinPlace.summable_absNorm` and
   `Summable.multipliableLocallyUniformlyOn_one_add`), positivity for Hermitian
   self-pairs (`partialRankinSelbergL_self_real_ge_one` via
   `RankinSelberg.powerTrace`), restriction compatibility of
   `globalGenericChar` with `StandardCharacter.standardGenericCharacter`
   (`globalGenericChar_comp_placeUnipotentEmbed_eq_standardGeneric`), and
   matching of each unramified local factor with the normalized local
   equal-rank Rankin–Selberg integral
   (`equalRankZeta_unramified_represented`,
   `partialRankinSelbergL_eq_prod_unramifiedEqualRank`).
2. **Unconditional Hilbert Schur dichotomy (`cuspidalSummand_unitaryEquiv_or_orthogonal`):**
   any two nonzero closed irreducible `cuspHilbertAction`-invariant subspaces of
   `cuspHilbert μ` are either unitarily equivalent as `AdelicGL (n + 1) K`-representations
   (sharing identical `IsAdelicSatakeParameter`s at every finite place via
   `adelicSatake_iff_of_unitaryEquiv`) or orthogonal in the Petersson inner product.

Scope note: this module does not construct meromorphic continuations of
partial Rankin–Selberg Euler products and does not assert Strong Multiplicity
One.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory Set NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped BigOperators ComplexConjugate InnerProductSpace TruthMines.Core.NumberTheory.Automorphic.Spherical

namespace TruthMines.Core.NumberTheory.Automorphic.Global

section PartialEulerProduct

variable {K : Type*} [Field K] [NumberField K]

/-- Partial Rankin–Selberg Euler product `L^S(s, a × b)` outside a finite set `S`
of finite places, defined directly from `SatakeParameter.tensor` and
`SatakeParameter.eulerDen`.

This is a raw `∏'`, meaningful as an Euler product only in its half-plane of
absolute convergence (`Re(s) > σ₀ + τ₀ + 1`); it is **not** a meromorphic
continuation (outside convergence, Mathlib's `tprod_eq_one_of_not_multipliable`
returns `1`). -/
def partialRankinSelbergL {m n : ℕ} (S : Finset (FinPlace K))
    (a : FinPlace K → SatakeParameter m) (b : FinPlace K → SatakeParameter n)
    (s : ℂ) : ℂ :=
  ∏' v : {v : FinPlace K // v ∉ S}, (((a v.1).tensor (b v.1)).eulerDen v.1 s)⁻¹

/-- Partial Euler products depend only on the parameters outside `S`. -/
theorem partialRankinSelbergL_eq_of_eq_outside {m n : ℕ} (S : Finset (FinPlace K))
    {a₁ a₂ : FinPlace K → SatakeParameter m} {b₁ b₂ : FinPlace K → SatakeParameter n}
    (ha : ∀ v ∉ S, a₁ v = a₂ v) (hb : ∀ v ∉ S, b₁ v = b₂ v) :
    partialRankinSelbergL S a₁ b₁ = partialRankinSelbergL S a₂ b₂ := by
  funext s
  unfold partialRankinSelbergL
  apply tprod_congr
  intro v
  rw [ha v.1 v.2, hb v.1 v.2]

private theorem tensor_complexEigenvalues_eq_bind {m n : ℕ}
    (a : SatakeParameter m) (b : SatakeParameter n) :
    (a.tensor b).complexEigenvalues =
      a.complexEigenvalues.bind fun x => b.complexEigenvalues.map fun y => x * y := by
  have hgen : ∀ (u w : Multiset ℂˣ),
      ((u ×ˢ w).map fun p => p.1 * p.2).map Units.val =
        (u.map Units.val).bind fun x => (w.map Units.val).map fun y => x * y := by
    intro u w
    induction u using Multiset.induction_on with
    | empty => simp
    | cons c s ih =>
      rw [Multiset.cons_product, Multiset.map_add, Multiset.map_add,
        Multiset.map_cons, Multiset.cons_bind, ih]
      congr 1
      simp [Multiset.map_map, Units.val_mul]
  exact hgen a.eigenvalues b.eigenvalues

private theorem eulerDen_tensor_eval_eq_prod {m n : ℕ} (v : FinPlace K)
    (a : SatakeParameter m) (b : SatakeParameter n) (s : ℂ) :
    (a.tensor b).eulerDen v s =
      ((a.complexEigenvalues.bind fun x => b.complexEigenvalues.map fun y => x * y).map
        fun z => 1 - z * (spectralUnit v s : ℂ)).prod := by
  unfold SatakeParameter.eulerDen SatakeParameter.eulerPolynomial
  rw [Polynomial.eval_multiset_prod, Multiset.map_map, ← tensor_complexEigenvalues_eq_bind]
  unfold SatakeParameter.complexEigenvalues
  rw [Multiset.map_map]
  simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, spectralUnit_val]

private theorem multiset_prod_inv : ∀ u : Multiset ℂ, u.prod⁻¹ = (u.map Inv.inv).prod := by
  intro u; induction u using Multiset.induction_on with
  | empty => simp
  | cons z r ih => simp [mul_inv_rev, ih, mul_comm]

private theorem norm_inv_prod_sub_one_le (t : Multiset ℂ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hbd : ∀ z ∈ t, ‖z‖ ≤ δ) :
    ‖((t.map fun z => 1 - z).prod)⁻¹ - 1‖ ≤ (4 : ℝ) ^ t.card * (t.card : ℝ) * δ := by
  have h1_sub_lb : ∀ z ∈ t, 1 / 2 ≤ ‖1 - z‖ := fun z hz => by
    have := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at this
    linarith [hbd z hz]
  have hprod_lb : ∀ u : Multiset ℂ, (∀ z ∈ u, 1 / 2 ≤ ‖1 - z‖) →
      (1 / 2 : ℝ) ^ u.card ≤ ‖(u.map fun z => 1 - z).prod‖ := by
    intro u
    induction u using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hu
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul]
      exact mul_le_mul (hu a (Multiset.mem_cons_self _ _))
        (ih fun z hz => hu z (Multiset.mem_cons_of_mem hz))
        (by positivity) (by linarith [hu a (Multiset.mem_cons_self _ _)])
  have hdiff : ∀ u : Multiset ℂ, (∀ z ∈ u, ‖z‖ ≤ δ) →
      ‖1 - (u.map fun z => 1 - z).prod‖ ≤ (2 : ℝ) ^ u.card * (u.card : ℝ) * δ := by
    intro u
    induction u using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hu
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, pow_succ']
      have hsp : 1 - (1 - a) * (s.map fun z => 1 - z).prod =
          a + (1 - a) * (1 - (s.map fun z => 1 - z).prod) := by ring
      rw [hsp]
      have ha : ‖a‖ ≤ δ := hu a (Multiset.mem_cons_self _ _)
      have h1a : ‖1 - a‖ ≤ 2 := by
        calc ‖1 - a‖ ≤ ‖(1 : ℂ)‖ + ‖a‖ := norm_sub_le _ _
          _ ≤ 1 + δ := by rw [norm_one]; linarith
          _ ≤ 2 := by linarith
      have hIH := ih fun z hz => hu z (Multiset.mem_cons_of_mem hz)
      have h1_le : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ s.card := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ s.card := one_le_pow₀ (by norm_num)
        linarith
      calc ‖a + (1 - a) * (1 - (s.map fun z => 1 - z).prod)‖
          ≤ ‖a‖ + ‖1 - a‖ * ‖1 - (s.map fun z => 1 - z).prod‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ δ + 2 * ((2 : ℝ) ^ s.card * (s.card : ℝ) * δ) :=
            add_le_add ha (mul_le_mul h1a hIH (norm_nonneg _) (by norm_num))
        _ ≤ (2 * (2 : ℝ) ^ s.card) * δ + (2 * (2 : ℝ) ^ s.card) * (s.card : ℝ) * δ := by
            have := mul_le_mul_of_nonneg_right h1_le hδ0
            linarith
        _ = 2 * (2 : ℝ) ^ s.card * ((s.card : ℝ) + 1) * δ := by ring
  have hlb := hprod_lb t h1_sub_lb
  have hpos : 0 < ‖(t.map fun z => 1 - z).prod‖ := lt_of_lt_of_le (by positivity) hlb
  have hne : (t.map fun z => 1 - z).prod ≠ 0 := norm_pos_iff.mp hpos
  rw [show ((t.map fun z => 1 - z).prod)⁻¹ - 1 =
      (1 - (t.map fun z => 1 - z).prod) / (t.map fun z => 1 - z).prod by field_simp [hne], norm_div]
  calc ‖1 - (t.map fun z => 1 - z).prod‖ / ‖(t.map fun z => 1 - z).prod‖
      ≤ ((2 : ℝ) ^ t.card * (t.card : ℝ) * δ) / (1 / 2 : ℝ) ^ t.card :=
        div_le_div₀ (by positivity) (hdiff t hbd) (by positivity) hlb
    _ = (4 : ℝ) ^ t.card * (t.card : ℝ) * δ := by
        rw [one_div, inv_pow, div_inv_eq_mul]
        have : (2 : ℝ) ^ t.card * (2 : ℝ) ^ t.card = (4 : ℝ) ^ t.card := by
          rw [← mul_pow]; norm_num
        calc (2 : ℝ) ^ t.card * (t.card : ℝ) * δ * (2 : ℝ) ^ t.card
            = ((2 : ℝ) ^ t.card * (2 : ℝ) ^ t.card) * (t.card : ℝ) * δ := by ring
          _ = _ := by rw [this]

/-- Absolute convergence and nonvanishing of the partial Rankin–Selberg Euler product
`L^S(s, a × b)` on the half-plane `Re(s) > σ₀ + τ₀ + 1`. -/
theorem partialRankinSelbergL_hasProd_and_ne_zero {m n : ℕ} (S : Finset (FinPlace K))
    (a : FinPlace K → SatakeParameter m) (b : FinPlace K → SatakeParameter n)
    {σ₀ τ₀ : ℝ}
    (ha : ∀ v ∉ S, ∀ α ∈ (a v).eigenvalues, ‖(α : ℂ)‖ ≤ (v.asIdeal.absNorm : ℝ) ^ σ₀)
    (hb : ∀ v ∉ S, ∀ β ∈ (b v).eigenvalues, ‖(β : ℂ)‖ ≤ (v.asIdeal.absNorm : ℝ) ^ τ₀)
    {s : ℂ} (hs : σ₀ + τ₀ + 1 < s.re) :
    HasProd (fun v : {v : FinPlace K // v ∉ S} => (((a v.1).tensor (b v.1)).eulerDen v.1 s)⁻¹)
      (partialRankinSelbergL S a b s) ∧
    partialRankinSelbergL S a b s ≠ 0 := by
  let U := {s : ℂ | σ₀ + τ₀ + 1 < s.re}
  let r := (σ₀ + τ₀ + 1 + s.re) / 2
  have hr_gt : 1 < r - σ₀ - τ₀ := by dsimp [r]; linarith
  have hs_r : r < s.re := by dsimp [r]; linarith
  let ε : ℝ := r - σ₀ - τ₀
  have hε_gt : 1 < ε := hr_gt
  have hterm_bd (v : {v : FinPlace K // v ∉ S}) (hv : (v.1.asIdeal.absNorm : ℝ) ^ (-ε) ≤ 1 / 2) :
      ‖(((a v.1).tensor (b v.1)).eulerDen v.1 s)⁻¹ - 1‖ ≤
        (4 : ℝ) ^ (m * n) * ((m * n : ℕ) : ℝ) * (v.1.asIdeal.absNorm : ℝ) ^ (-ε) := by
    let t := ((a v.1).complexEigenvalues.bind fun x =>
      (b v.1).complexEigenvalues.map fun y => x * y).map fun z => z * (spectralUnit v.1 s : ℂ)
    have ht_eq : ((a v.1).tensor (b v.1)).eulerDen v.1 s = (t.map fun w => 1 - w).prod := by
      rw [eulerDen_tensor_eval_eq_prod]
      simp [t, Multiset.map_map]
    have ht_card : t.card = m * n := by
      simp [t, SatakeParameter.complexEigenvalues, SatakeParameter.card_eigenvalues]
    have hq_pos : (0 : ℝ) < (v.1.asIdeal.absNorm : ℝ) := by
      exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.1))
    have ht_bd : ∀ w ∈ t, ‖w‖ ≤ (v.1.asIdeal.absNorm : ℝ) ^ (-ε) := by
      intro w hw
      simp only [t, Multiset.mem_map, Multiset.mem_bind, SatakeParameter.complexEigenvalues] at hw
      obtain ⟨_, ⟨_, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, rfl⟩, rfl⟩ := hw
      rw [norm_mul, norm_mul, finitePlaceSpectralUnit_norm]
      calc ‖(α : ℂ)‖ * ‖(β : ℂ)‖ * (v.1.asIdeal.absNorm : ℝ) ^ (-s.re)
          ≤ (v.1.asIdeal.absNorm : ℝ) ^ σ₀ * (v.1.asIdeal.absNorm : ℝ) ^ τ₀ *
              (v.1.asIdeal.absNorm : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (ha v.1 v.2 α hα) (hb v.1 v.2 β hβ) (norm_nonneg _)
                (Real.rpow_nonneg hq_pos.le _))
              (Real.rpow_nonneg hq_pos.le _)
        _ = (v.1.asIdeal.absNorm : ℝ) ^ (σ₀ + τ₀ - s.re) := by
            rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, sub_eq_add_neg]
        _ ≤ (v.1.asIdeal.absNorm : ℝ) ^ (-ε) :=
            Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.1).le)
              (by dsimp [ε]; linarith)
    rw [ht_eq, ← ht_card]
    exact norm_inv_prod_sub_one_le t (Real.rpow_nonneg hq_pos.le _) hv ht_bd
  have hsmall_fin : {v : {v : FinPlace K // v ∉ S} |
      ¬ ((v.1.asIdeal.absNorm : ℝ) ^ (-ε) ≤ 1 / 2)}.Finite := by
    have hsub : {v : FinPlace K | ¬ ((v.asIdeal.absNorm : ℝ) ^ (-ε) ≤ 1 / 2)}.Finite := by
      have hsum := FinPlace.summable_absNorm K hε_gt
      have htend := hsum.tendsto_cofinite_zero
      have hev : ∀ᶠ v : FinPlace K in cofinite, (v.asIdeal.absNorm : ℝ) ^ (-ε) ≤ 1 / 2 :=
        (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ hv => hv.le
      exact Filter.eventually_cofinite.mp hev
    exact hsub.preimage (Subtype.val_injective.injOn)
  have hfac_ne (v : {v : FinPlace K // v ∉ S}) :
      (((a v.1).tensor (b v.1)).eulerDen v.1 s)⁻¹ ≠ 0 := by
    apply inv_ne_zero
    rw [eulerDen_tensor_eval_eq_prod]
    apply Multiset.prod_ne_zero
    simp only [Multiset.mem_map, Multiset.mem_bind, SatakeParameter.complexEigenvalues]
    rintro ⟨_, ⟨_, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, rfl⟩, h0⟩
    have hq1 : (1 : ℝ) < (v.1.asIdeal.absNorm : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.1
    have hq0 : 0 < (v.1.asIdeal.absNorm : ℝ) := lt_trans zero_lt_one hq1
    have h1 : (α : ℂ) * (β : ℂ) * (spectralUnit v.1 s : ℂ) = 1 := (sub_eq_zero.mp h0).symm
    have hlt : ‖(α : ℂ) * (β : ℂ) * (spectralUnit v.1 s : ℂ)‖ < 1 := by
      rw [norm_mul, norm_mul, finitePlaceSpectralUnit_norm]
      calc ‖(α : ℂ)‖ * ‖(β : ℂ)‖ * (v.1.asIdeal.absNorm : ℝ) ^ (-s.re)
          ≤ (v.1.asIdeal.absNorm : ℝ) ^ (σ₀ + τ₀ - s.re) := by
            rw [Real.rpow_sub hq0, Real.rpow_add hq0, div_eq_mul_inv, ← Real.rpow_neg hq0.le]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (ha v.1 v.2 α hα) (hb v.1 v.2 β hβ) (norm_nonneg _)
                (Real.rpow_nonneg hq0.le _))
              (Real.rpow_nonneg hq0.le _)
        _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)
    rw [h1, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hsum_norm : Summable (fun v : {v : FinPlace K // v ∉ S} =>
      ‖(((a v.1).tensor (b v.1)).eulerDen v.1 s)⁻¹ - 1‖) := by
    classical
    have htail : Summable (fun v : {v : FinPlace K // v ∉ S} =>
        (4 : ℝ) ^ (m * n) * ((m * n : ℕ) : ℝ) * (v.1.asIdeal.absNorm : ℝ) ^ (-ε)) :=
      ((FinPlace.summable_absNorm K hε_gt).comp_injective Subtype.val_injective).mul_left _
    let F₀ : Finset {v : FinPlace K // v ∉ S} := hsmall_fin.toFinset
    let hfin_term (v : {v : FinPlace K // v ∉ S}) : ℝ :=
      if v ∈ F₀ then ‖(((a v.1).tensor (b v.1)).eulerDen v.1 s)⁻¹ - 1‖ else 0
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_)
      (htail.add (summable_of_ne_finset_zero (s := F₀) (f := hfin_term)
        (fun v hv => by simp [hfin_term, hv])))
    by_cases hv : (v.1.asIdeal.absNorm : ℝ) ^ (-ε) ≤ 1 / 2
    · have hnn : 0 ≤ hfin_term v := by
        by_cases hm : v ∈ F₀ <;> simp [hfin_term, hm]
      exact (hterm_bd v hv).trans (le_add_of_nonneg_right hnn)
    · have hmem : v ∈ F₀ := hsmall_fin.mem_toFinset.mpr hv
      have hterm : hfin_term v = ‖(((a v.1).tensor (b v.1)).eulerDen v.1 s)⁻¹ - 1‖ := by
        simp [hfin_term, hmem]
      rw [hterm]
      exact le_add_of_nonneg_left (by positivity)
  have hmul : Multipliable (fun v : {v : FinPlace K // v ∉ S} =>
      (((a v.1).tensor (b v.1)).eulerDen v.1 s)⁻¹) := by
    have heq : (fun v : {v : FinPlace K // v ∉ S} =>
        (((a v.1).tensor (b v.1)).eulerDen v.1 s)⁻¹) =
      fun v => 1 + ((((a v.1).tensor (b v.1)).eulerDen v.1 s)⁻¹ - 1) := by
      funext v; ring
    rw [heq]
    exact Complex.multipliable_one_add_of_summable hsum_norm.of_norm
  refine ⟨hmul.hasProd, ?_⟩
  have heq : (fun v : {v : FinPlace K // v ∉ S} =>
      (((a v.1).tensor (b v.1)).eulerDen v.1 s)⁻¹) =
    fun v => 1 + ((((a v.1).tensor (b v.1)).eulerDen v.1 s)⁻¹ - 1) := by
    funext v; ring
  unfold partialRankinSelbergL
  rw [heq]
  exact tprod_one_add_ne_zero_of_summable (fun v => by simpa [sub_eq_add_neg] using hfac_ne v) hsum_norm

/-- Holomorphy of the partial Rankin–Selberg Euler product on `Re(s) > σ₀ + τ₀ + 1`. -/
theorem partialRankinSelbergL_analyticAt {m n : ℕ} (S : Finset (FinPlace K))
    (a : FinPlace K → SatakeParameter m) (b : FinPlace K → SatakeParameter n)
    {σ₀ τ₀ : ℝ}
    (ha : ∀ v ∉ S, ∀ α ∈ (a v).eigenvalues, ‖(α : ℂ)‖ ≤ (v.asIdeal.absNorm : ℝ) ^ σ₀)
    (hb : ∀ v ∉ S, ∀ β ∈ (b v).eigenvalues, ‖(β : ℂ)‖ ≤ (v.asIdeal.absNorm : ℝ) ^ τ₀)
    {s : ℂ} (hs : σ₀ + τ₀ + 1 < s.re) :
    AnalyticAt ℂ (partialRankinSelbergL S a b) s := by
  classical
  let r := (σ₀ + τ₀ + 1 + s.re) / 2
  let ε : ℝ := r - σ₀ - τ₀
  have hε_gt : 1 < ε := by dsimp [ε, r]; linarith
  let H : Set ℂ := {z : ℂ | r < z.re}
  have hH_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hs_H : s ∈ H := by dsimp [H, r]; linarith
  let f (v : {v : FinPlace K // v ∉ S}) (z : ℂ) : ℂ :=
    (((a v.1).tensor (b v.1)).eulerDen v.1 z)⁻¹ - 1
  have hsmall_fin : {v : {v : FinPlace K // v ∉ S} |
      ¬ ((v.1.asIdeal.absNorm : ℝ) ^ (-ε) ≤ 1 / 2)}.Finite := by
    have hsub : {v : FinPlace K | ¬ ((v.asIdeal.absNorm : ℝ) ^ (-ε) ≤ 1 / 2)}.Finite :=
      Filter.eventually_cofinite.mp
        (((FinPlace.summable_absNorm K hε_gt).tendsto_cofinite_zero.eventually
          (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ hv => hv.le)
    exact hsub.preimage (Subtype.val_injective.injOn)
  let tail := {v : {v : FinPlace K // v ∉ S} // v ∉ hsmall_fin.toFinset}
  let u (v : tail) : ℝ :=
    (4 : ℝ) ^ (m * n) * ((m * n : ℕ) : ℝ) * (v.1.1.asIdeal.absNorm : ℝ) ^ (-ε)
  have hu_sum : Summable u :=
    (((FinPlace.summable_absNorm K hε_gt).comp_injective
      (Subtype.val_injective.comp Subtype.val_injective)).mul_left _)
  have hf_diff (v : {v : FinPlace K // v ∉ S}) : DifferentiableOn ℂ (fun z => 1 + f v z) H := by
    have heq : (fun z => 1 + f v z) = fun z => (((a v.1).tensor (b v.1)).eulerDen v.1 z)⁻¹ := by
      funext z; dsimp [f]; ring
    rw [heq]
    intro z hz
    have hden_diff : DifferentiableAt ℂ (fun w => ((a v.1).tensor (b v.1)).eulerDen v.1 w) z := by
      have hq_ne : (v.1.asIdeal.absNorm : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.1)).ne'
      have hpoly : DifferentiableAt ℂ (fun w : ℂ => ((a v.1).tensor (b v.1)).eulerPolynomial.eval
          ((v.1.asIdeal.absNorm : ℂ) ^ (-w))) z :=
        (((a v.1).tensor (b v.1)).eulerPolynomial.differentiableAt).comp z
          (differentiableAt_id.neg.const_cpow (Or.inl hq_ne))
      exact hpoly
    have hden_ne : ((a v.1).tensor (b v.1)).eulerDen v.1 z ≠ 0 := by
      rw [eulerDen_tensor_eval_eq_prod]
      apply Multiset.prod_ne_zero
      simp only [Multiset.mem_map, Multiset.mem_bind, SatakeParameter.complexEigenvalues]
      rintro ⟨_, ⟨_, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, rfl⟩, h0⟩
      have hq1 : (1 : ℝ) < (v.1.asIdeal.absNorm : ℝ) := by
        exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.1
      have hq0 : 0 < (v.1.asIdeal.absNorm : ℝ) := lt_trans zero_lt_one hq1
      have hlt : ‖(α : ℂ) * (β : ℂ) * (spectralUnit v.1 z : ℂ)‖ < 1 := by
        rw [norm_mul, norm_mul, finitePlaceSpectralUnit_norm]
        calc ‖(α : ℂ)‖ * ‖(β : ℂ)‖ * (v.1.asIdeal.absNorm : ℝ) ^ (-z.re)
            ≤ (v.1.asIdeal.absNorm : ℝ) ^ (σ₀ + τ₀ - z.re) := by
              rw [Real.rpow_sub hq0, Real.rpow_add hq0, div_eq_mul_inv, ← Real.rpow_neg hq0.le]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (ha v.1 v.2 α hα) (hb v.1 v.2 β hβ) (norm_nonneg _)
                  (Real.rpow_nonneg hq0.le _))
                (Real.rpow_nonneg hq0.le _)
          _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (by have : r < z.re := hz; dsimp [ε] at hε_gt; linarith)
      rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt
      exact lt_irrefl 1 hlt
    exact (hden_diff.inv hden_ne).differentiableWithinAt
  have hf_bd : ∀ᶠ v : {v : FinPlace K // v ∉ S} in cofinite, ∀ z ∈ H,
      ‖f v z‖ ≤ (4 : ℝ) ^ (m * n) * ((m * n : ℕ) : ℝ) * (v.1.asIdeal.absNorm : ℝ) ^ (-ε) := by
    filter_upwards [Filter.eventually_cofinite.mpr hsmall_fin] with v hv z hz
    have hv_le : (v.1.asIdeal.absNorm : ℝ) ^ (-ε) ≤ 1 / 2 := hv
    let t := ((a v.1).complexEigenvalues.bind fun x =>
      (b v.1).complexEigenvalues.map fun y => x * y).map fun w => w * (spectralUnit v.1 z : ℂ)
    have ht_eq : ((a v.1).tensor (b v.1)).eulerDen v.1 z = (t.map fun w => 1 - w).prod := by
      rw [eulerDen_tensor_eval_eq_prod]; simp [t, Multiset.map_map]
    have ht_card : t.card = m * n := by
      simp [t, SatakeParameter.complexEigenvalues, SatakeParameter.card_eigenvalues]
    have hq_pos : (0 : ℝ) < (v.1.asIdeal.absNorm : ℝ) := by
      exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.1))
    have ht_bd : ∀ w ∈ t, ‖w‖ ≤ (v.1.asIdeal.absNorm : ℝ) ^ (-ε) := by
      intro w hw
      simp only [t, Multiset.mem_map, Multiset.mem_bind, SatakeParameter.complexEigenvalues] at hw
      obtain ⟨_, ⟨_, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, rfl⟩, rfl⟩ := hw
      rw [norm_mul, norm_mul, finitePlaceSpectralUnit_norm]
      calc ‖(α : ℂ)‖ * ‖(β : ℂ)‖ * (v.1.asIdeal.absNorm : ℝ) ^ (-z.re)
          ≤ (v.1.asIdeal.absNorm : ℝ) ^ (σ₀ + τ₀ - z.re) := by
            rw [Real.rpow_sub hq_pos, Real.rpow_add hq_pos, div_eq_mul_inv, ← Real.rpow_neg hq_pos.le]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (ha v.1 v.2 α hα) (hb v.1 v.2 β hβ) (norm_nonneg _)
                (Real.rpow_nonneg hq_pos.le _))
              (Real.rpow_nonneg hq_pos.le _)
        _ ≤ (v.1.asIdeal.absNorm : ℝ) ^ (-ε) :=
            Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.1).le)
              (by have : r < z.re := hz; dsimp [ε]; linarith)
    dsimp [f]
    rw [ht_eq, ← ht_card]
    exact norm_inv_prod_sub_one_le t (Real.rpow_nonneg hq_pos.le _) hv_le ht_bd
  -- Apply `multipliableLocallyUniformlyOn_one_add` using a summable dominating function.
  let F₀ : Finset {v : FinPlace K // v ∉ S} := hsmall_fin.toFinset
  let U_fn (v : {v : FinPlace K // v ∉ S}) : ℝ :=
    if v ∈ F₀ then 0
    else (4 : ℝ) ^ (m * n) * ((m * n : ℕ) : ℝ) * (v.1.asIdeal.absNorm : ℝ) ^ (-ε)
  let g (v : {v : FinPlace K // v ∉ S}) (z : ℂ) : ℂ :=
    if v ∈ F₀ then 0 else f v z
  have hU_sum : Summable U_fn :=
    Summable.of_nonneg_of_le (fun v => by dsimp only [U_fn]; split_ifs <;> positivity)
      (fun v => by
        dsimp only [U_fn]
        split_ifs
        · exact mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        · exact le_rfl)
      (((FinPlace.summable_absNorm K hε_gt).comp_injective Subtype.val_injective).mul_left
        ((4 : ℝ) ^ (m * n) * ((m * n : ℕ) : ℝ)))
  have hprod_split (z : ℂ) (hz : z ∈ H) :
      partialRankinSelbergL S a b z =
        (∏ v ∈ F₀, (1 + f v z)) * (∏' v : {v : FinPlace K // v ∉ S}, (1 + g v z)) := by
    obtain ⟨hhas, _⟩ := partialRankinSelbergL_hasProd_and_ne_zero S a b ha hb
      (by have : r < z.re := hz; dsimp [r] at *; linarith)
    rw [← hhas.tprod_eq]
    have hrew : (fun v : {v : FinPlace K // v ∉ S} => (((a v.1).tensor (b v.1)).eulerDen v.1 z)⁻¹) =
        fun v => 1 + f v z := by funext v; dsimp only [f]; ring
    rw [hrew]
    let g₁ (v : {v : FinPlace K // v ∉ S}) : ℂ := if v ∈ F₀ then 1 + f v z else 1
    let g₂ (v : {v : FinPlace K // v ∉ S}) : ℂ := 1 + g v z
    have hmul_eq : (fun v => 1 + f v z) = fun v => g₁ v * g₂ v := by
      funext v; dsimp only [g₁, g₂, g]
      by_cases hv : v ∈ F₀
      · simp [hv]
      · simp [hv]
    have hmg₁ : Multipliable g₁ :=
      multipliable_of_ne_finset_one (s := F₀) fun v hv => by simp [g₁, hv]
    have hmg₂ : Multipliable g₂ := by
      refine Complex.multipliable_one_add_of_summable (Summable.of_norm ?_)
      have hle : ∀ v : {v : FinPlace K // v ∉ S}, ‖g v z‖ ≤ U_fn v := fun v => by
        dsimp only [g, U_fn]
        by_cases hv : v ∈ F₀
        · simp [hv]
        · rw [ite_eq_right hv, ite_eq_right hv]
          have hv' : (v.1.asIdeal.absNorm : ℝ) ^ (-ε) ≤ 1 / 2 :=
            not_not.mp (fun hc => hv (hsmall_fin.mem_toFinset.mpr hc))
          let t := ((a v.1).complexEigenvalues.bind fun x =>
            (b v.1).complexEigenvalues.map fun y => x * y).map fun w => w * (spectralUnit v.1 z : ℂ)
          have ht_eq : ((a v.1).tensor (b v.1)).eulerDen v.1 z = (t.map fun w => 1 - w).prod := by
            rw [eulerDen_tensor_eval_eq_prod]; simp [t, Multiset.map_map]
          have ht_card : t.card = m * n := by
            simp [t, SatakeParameter.complexEigenvalues, SatakeParameter.card_eigenvalues]
          have hq_pos : (0 : ℝ) < (v.1.asIdeal.absNorm : ℝ) := by
            exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.1))
          dsimp only [f]
          rw [ht_eq, ← ht_card]
          exact norm_inv_prod_sub_one_le t (Real.rpow_nonneg hq_pos.le _) hv' fun w hw => by
            simp only [t, Multiset.mem_map, Multiset.mem_bind, SatakeParameter.complexEigenvalues] at hw
            obtain ⟨_, ⟨_, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, rfl⟩, rfl⟩ := hw
            rw [norm_mul, norm_mul, finitePlaceSpectralUnit_norm]
            calc ‖(α : ℂ)‖ * ‖(β : ℂ)‖ * (v.1.asIdeal.absNorm : ℝ) ^ (-z.re)
                ≤ (v.1.asIdeal.absNorm : ℝ) ^ σ₀ * (v.1.asIdeal.absNorm : ℝ) ^ τ₀ *
                    (v.1.asIdeal.absNorm : ℝ) ^ (-z.re) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul (ha v.1 v.2 α hα) (hb v.1 v.2 β hβ) (norm_nonneg _)
                      (Real.rpow_nonneg hq_pos.le _))
                    (Real.rpow_nonneg hq_pos.le _)
              _ = (v.1.asIdeal.absNorm : ℝ) ^ (σ₀ + τ₀ - z.re) := by
                  rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, sub_eq_add_neg]
              _ ≤ (v.1.asIdeal.absNorm : ℝ) ^ (-ε) :=
                  Real.rpow_le_rpow_of_exponent_le
                    (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.1).le)
                    (by have : r < z.re := hz; dsimp [ε]; linarith)
      exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hU_sum
    calc ∏' v, (1 + f v z)
        = ∏' v, (g₁ v * g₂ v) := by rw [hmul_eq]
      _ = (∏' v, g₁ v) * (∏' v, g₂ v) := hmg₁.tprod_mul hmg₂
      _ = (∏ v ∈ F₀, g₁ v) * (∏' v, g₂ v) := by
          rw [tprod_eq_prod (s := F₀) fun v hv => by simp [g₁, hv]]
      _ = (∏ v ∈ F₀, (1 + f v z)) * (∏' v, (1 + g v z)) := by
          congr 1; apply Finset.prod_congr rfl; intro v hv; simp [g₁, hv]
  have hg_bd : ∀ᶠ v in cofinite, ∀ z ∈ H, ‖g v z‖ ≤ U_fn v := by
    filter_upwards [hf_bd] with v hv z hz
    dsimp only [g, U_fn]
    by_cases hm : v ∈ F₀
    · simp [hm]
    · rw [ite_eq_right hm, ite_eq_right hm]
      exact hv z hz
  have hg_cont : ∀ v, ContinuousOn (g v) H := fun v => by
    dsimp only [g]
    by_cases hv : v ∈ F₀
    · simpa [hv] using (continuousOn_const : ContinuousOn (fun _ : ℂ => (0 : ℂ)) H)
    · have heq : (fun z => if v ∈ F₀ then 0 else f v z) = f v := funext fun z => ite_eq_right hv
      rw [heq]
      exact ((hf_diff v).sub (differentiableOn_const (1 : ℂ))).continuousOn.congr fun z _ => by
        change f v z = (1 + f v z) - 1; ring
  have hg_loc : MultipliableLocallyUniformlyOn (fun v z => 1 + g v z) H :=
    Summable.multipliableLocallyUniformlyOn_one_add hH_open hU_sum hg_bd hg_cont
  have htail_diff : DifferentiableOn ℂ (fun z => ∏' v, (1 + g v z)) H :=
    hg_loc.hasProdLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall fun F =>
        DifferentiableOn.fun_finsetProd fun v _ => by
          by_cases hv : v ∈ F₀
          · simp [g, hv]
          · simpa [g, hv] using hf_diff v)
      hH_open
  have hfin_diff : DifferentiableOn ℂ (fun z => ∏ v ∈ F₀, (1 + f v z)) H :=
    DifferentiableOn.fun_finsetProd fun v _ => hf_diff v
  have hfull_diff : DifferentiableOn ℂ (partialRankinSelbergL S a b) H :=
    (hfin_diff.mul htail_diff).congr fun z hz => hprod_split z hz
  exact hfull_diff.analyticAt (hH_open.mem_nhds hs_H)

/-- **Positivity of Hermitian self-Rankin–Selberg partial Euler products**
(Jacquet–Shalika II, §1): for any family `a` of rank `n + 1` Satake parameters
bounded by `q_v^{σ₀}` outside `S` and any real `σ > 2 σ₀ + 1`, the partial Euler
product `L^S(σ, a × ā)` is a real number `≥ 1`. -/
theorem partialRankinSelbergL_self_real_ge_one {n : ℕ} (S : Finset (FinPlace K))
    (a : FinPlace K → SatakeParameter (n + 1)) {σ₀ σ : ℝ}
    (ha : ∀ v ∉ S, ∀ α ∈ (a v).eigenvalues, ‖(α : ℂ)‖ ≤ (v.asIdeal.absNorm : ℝ) ^ σ₀)
    (hσ : 2 * σ₀ + 1 < σ) :
    ∃ r : ℝ, 1 ≤ r ∧
      partialRankinSelbergL S a (fun v => (a v).conj) (σ : ℂ) = (r : ℂ) := by
  have hconj_bd : ∀ v ∉ S, ∀ β ∈ ((a v).conj).eigenvalues,
      ‖(β : ℂ)‖ ≤ (v.asIdeal.absNorm : ℝ) ^ σ₀ := by
    intro v hv β hβ
    have hmem : ∃ α ∈ (a v).eigenvalues, (β : ℂ) = star (α : ℂ) := by
      simp only [SatakeParameter.conj, SatakeParameter.eigenvalues, Multiset.mem_map] at hβ
      obtain ⟨α, hα, rfl⟩ := hβ
      exact ⟨α, hα, rfl⟩
    obtain ⟨α, hα, heq⟩ := hmem
    rw [heq, norm_star]
    exact ha v hv α hα
  have hlocal_pos (v : {v : FinPlace K // v ∉ S}) :
      ∃ r : ℝ, 1 ≤ r ∧
        (((a v.1).tensor (a v.1).conj).eulerDen v.1 (σ : ℂ))⁻¹ = (r : ℂ) := by
    let q : ℝ := (v.1.asIdeal.absNorm : ℝ)
    have hq1 : 1 < q := by dsimp [q]; exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.1
    have hq0 : 0 < q := lt_trans zero_lt_one hq1
    let x : ℝ := q ^ (-σ)
    have hx_pos : 0 < x := Real.rpow_pos_of_pos hq0 _
    let t := eigenProducts (a v.1).complexEigenvalues (a v.1).complexEigenvalues
    have hden_eq : ((a v.1).tensor (a v.1).conj).eulerDen v.1 (σ : ℂ) =
        (t.map fun z => 1 - z * (x : ℂ)).prod := by
      rw [eulerDen_tensor_eval_eq_prod]
      have hsp : (spectralUnit v.1 (σ : ℂ) : ℂ) = (x : ℂ) := by
        rw [spectralUnit_val]
        dsimp [x, q]
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hq0.le]
      rw [hsp]
      have hten : ((a v.1).complexEigenvalues.bind fun u =>
          ((a v.1).conj).complexEigenvalues.map fun w => u * w) = t := by
        rw [← tensor_complexEigenvalues_eq_bind]
        exact SatakeParameter.complexEigenvalues_tensor_conj (a v.1) (a v.1)
      rw [hten]
    have ht_lt (z : ℂ) (hz : z ∈ t) : ‖z * (x : ℂ)‖ < 1 := by
      simp only [t, eigenProducts, Multiset.mem_map, Multiset.mem_product,
        SatakeParameter.complexEigenvalues] at hz
      obtain ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩ := hz
      obtain ⟨α, hα, rfl⟩ := hu
      obtain ⟨β, hβ, rfl⟩ := hw
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
      calc ‖(α : ℂ)‖ * ‖(β : ℂ)‖ * q ^ (-σ)
          ≤ q ^ (σ₀ + σ₀ - σ) := by
            rw [Real.rpow_sub hq0, Real.rpow_add hq0, div_eq_mul_inv, ← Real.rpow_neg hq0.le]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (ha v.1 v.2 α hα) (ha v.1 v.2 β hβ) (norm_nonneg _)
                (Real.rpow_nonneg hq0.le _))
              (Real.rpow_nonneg hq0.le _)
        _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)
    -- Use `exp (- log (1 - w)) = (1 - w)⁻¹` and `∑' k, w^{k+1}/(k+1) = -log(1 - w)`.
    let s_real (k : ℕ) : ℝ := (x ^ (k + 1) / (k + 1 : ℝ)) *
      ‖powerTrace (a v.1).complexEigenvalues (k + 1)‖ ^ 2
    have hs_eq (k : ℕ) :
        ((s_real k : ℝ) : ℂ) = (t.map fun z => (z * (x : ℂ)) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)).sum := by
      have hpt : (t.map fun z => z ^ (k + 1)).sum =
          ((‖powerTrace (a v.1).complexEigenvalues (k + 1)‖ ^ 2 : ℝ) : ℂ) := by
        have htrace_gen : ∀ u w : Multiset ℂ,
            powerTrace (eigenProducts u w) (k + 1) =
              powerTrace u (k + 1) * star (powerTrace w (k + 1)) := by
          intro u w
          induction u using Multiset.induction_on with
          | empty => simp [eigenProducts, powerTrace]
          | cons x r ih =>
            have hs : eigenProducts (x ::ₘ r) w =
                (w.map fun y => x * star y) + eigenProducts r w := by
              simp only [eigenProducts, Multiset.cons_product, Multiset.map_add,
                Multiset.map_map, Function.comp_def]
            rw [hs]
            change (Multiset.map (fun z => z ^ (k + 1))
                ((w.map fun y => x * star y) + eigenProducts r w)).sum = _
            rw [Multiset.map_add, Multiset.sum_add,
              show (Multiset.map (fun z => z ^ (k + 1)) (eigenProducts r w)).sum =
                powerTrace (eigenProducts r w) (k + 1) from rfl, ih]
            have hrow : (Multiset.map (fun z => z ^ (k + 1)) (w.map fun y => x * star y)).sum =
                x ^ (k + 1) * star (powerTrace w (k + 1)) := by
              unfold powerTrace
              clear ih hs
              induction w using Multiset.induction_on with
              | empty => simp
              | cons y r ihr =>
                simp only [Multiset.map_cons, Multiset.sum_cons, star_add, mul_add, mul_pow,
                  star_pow, ihr]
            rw [hrow]
            have hcons : powerTrace (x ::ₘ r) (k + 1) = x ^ (k + 1) + powerTrace r (k + 1) := by
              simp [powerTrace]
            rw [hcons, add_mul]
        have htrace := htrace_gen (a v.1).complexEigenvalues (a v.1).complexEigenvalues
        change powerTrace t (k + 1) =
          powerTrace (a v.1).complexEigenvalues (k + 1) *
            starRingEnd ℂ (powerTrace (a v.1).complexEigenvalues (k + 1)) at htrace
        rw [Complex.mul_conj'] at htrace
        exact htrace.trans (Complex.ofReal_pow _ _).symm
      dsimp [s_real]
      rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add,
        Complex.ofReal_natCast, Complex.ofReal_one,
        mul_comm, ← hpt, mul_comm, ← Multiset.sum_map_mul_left]
      simp [mul_pow, mul_div_assoc, mul_comm, Nat.cast_add, Nat.cast_one]
    have hlog_sum (z : ℂ) (hz : ‖z‖ < 1) :
        HasSum (fun k : ℕ => z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) (-Complex.log (1 - z)) := by
      simpa [Nat.cast_add, Nat.cast_one] using Complex.hasSum_taylorSeries_neg_log' hz
    have hexp_ms : ∀ u : Multiset ℂ, Complex.exp u.sum = (u.map Complex.exp).prod := by
      intro u; induction u using Multiset.induction_on with
      | empty => simp
      | cons z r ih => simp [Complex.exp_add, ih]
    have hprod_exp :
        ((t.map fun z => 1 - z * (x : ℂ)).prod)⁻¹ =
          Complex.exp ((∑' k : ℕ, s_real k : ℝ) : ℂ) := by
      have h1 : ((t.map fun z => 1 - z * (x : ℂ)).prod)⁻¹ =
          Complex.exp ((t.map fun z => -Complex.log (1 - z * (x : ℂ))).sum) := by
        rw [multiset_prod_inv, hexp_ms, Multiset.map_map, Multiset.map_map]
        congr 1
        apply Multiset.map_congr rfl
        intro z hz
        dsimp only [Function.comp_apply]
        rw [Complex.exp_neg, Complex.exp_log]
        intro h0; have := ht_lt z hz; rw [(sub_eq_zero.mp h0).symm, norm_one] at this; exact lt_irrefl 1 this
      rw [h1]
      congr 1
      have hsum_gen : ∀ u : Multiset ℂ, (∀ w ∈ u, ‖w * (x : ℂ)‖ < 1) →
          HasSum (fun k : ℕ =>
            (u.map fun z => (z * (x : ℂ)) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)).sum)
            ((u.map fun z => -Complex.log (1 - z * (x : ℂ))).sum) := by
        intro u
        induction u using Multiset.induction_on with
        | empty => intro _; simp [hasSum_zero]
        | cons z u ih =>
          intro hu
          simp only [Multiset.map_cons, Multiset.sum_cons]
          exact (hlog_sum (z * (x : ℂ)) (hu z (Multiset.mem_cons_self _ _))).add
            (ih fun w hw => hu w (Multiset.mem_cons_of_mem hw))
      have hsum_t := hsum_gen t ht_lt
      have hsum_r : HasSum (fun k : ℕ => ((s_real k : ℝ) : ℂ))
          ((t.map fun z => -Complex.log (1 - z * (x : ℂ))).sum) := by
        simpa only [hs_eq] using hsum_t
      rw [Complex.ofReal_tsum]
      exact hsum_r.tsum_eq.symm
    refine ⟨Real.exp (∑' k : ℕ, s_real k),
      Real.one_le_exp (tsum_nonneg fun k => by dsimp [s_real]; positivity), ?_⟩
    rw [hden_eq, hprod_exp, Complex.ofReal_exp]
  choose locR hlocR_ge hlocR_eq using hlocal_pos
  obtain ⟨hhas, _⟩ := partialRankinSelbergL_hasProd_and_ne_zero S a (fun v => (a v).conj)
    ha hconj_bd (s := (σ : ℂ)) (by change σ₀ + σ₀ + 1 < σ; linarith)
  have hhasR : HasProd locR (partialRankinSelbergL S a (fun v => (a v).conj) (σ : ℂ)).re := by
    have hre := Complex.continuous_re.tendsto _ |>.comp hhas
    have heq : (fun F : Finset {v : FinPlace K // v ∉ S} =>
        (∏ v ∈ F, (((a v.1).tensor (a v.1).conj).eulerDen v.1 (σ : ℂ))⁻¹).re) =
      fun F => ∏ v ∈ F, locR v := by
      funext F
      simp_rw [hlocR_eq]
      rw [← Complex.ofReal_prod, Complex.ofReal_re]
    simpa only [HasProd, Function.comp_def, heq] using hre
  have hge1 : 1 ≤ (partialRankinSelbergL S a (fun v => (a v).conj) (σ : ℂ)).re := by
    apply ge_of_tendsto hhasR
    refine Filter.Eventually.of_forall fun F =>
      Finset.one_le_prod₀ fun v _ => hlocR_ge v
  have him0 : (partialRankinSelbergL S a (fun v => (a v).conj) (σ : ℂ)).im = 0 := by
    have him := Complex.continuous_im.tendsto _ |>.comp hhas
    have heq : (fun F : Finset {v : FinPlace K // v ∉ S} =>
        (∏ v ∈ F, (((a v.1).tensor (a v.1).conj).eulerDen v.1 (σ : ℂ))⁻¹).im) = fun _ => 0 := by
      funext F
      simp_rw [hlocR_eq]
      rw [← Complex.ofReal_prod, Complex.ofReal_im]
    exact tendsto_nhds_unique (by simpa only [Function.comp_def, heq] using him) tendsto_const_nhds
  exact ⟨(partialRankinSelbergL S a (fun v => (a v).conj) (σ : ℂ)).re, hge1,
    Complex.ext rfl (by simpa using him0)⟩

/-- Identifies the normalized unramified equal-rank Rankin–Selberg integral
for chosen inducing tuples `α, β` (matching `a` and the Satake parameter `d` of
the Hilbert contragredient of `ρ₂`) with the local Euler factor on
`RankinSelberg.eigenProducts a.complexEigenvalues b.complexEigenvalues` via
`RepresentedHermitian.represented_tensor_eigenProducts`. -/
theorem equalRankZeta_unramified_represented {n : ℕ} (v : FinPlace K)
    {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {ρ₂ : AdelicGL (n + 1) K →* (E₂ →L[ℂ] E₂)}
    (hu₂ : ∀ g, (ρ₂ g).adjoint = ρ₂ g⁻¹)
    (a : SatakeParameter (n + 1)) {b d : SatakeParameter (n + 1)}
    (hb : IsAdelicSatakeParameter ρ₂ v b)
    (hd : IsAdelicSatakeParameter (hilbertContragredient ρ₂) v d)
    (α β : Fin (n + 1) → ℂˣ)
    (hα_eq : Multiset.ofList (List.ofFn α) = a.eigenvalues)
    (hβ_eq : Multiset.ofList (List.ofFn β) = d.eigenvalues)
    (ψ : Intertwining.inversionUnipotent (Place.Completion (Place.fin v))
      (Fin.revPerm (n := n + 1)) →* ℂˣ)
    (hψ : IsConductorZero v ψ) (s : ℂ)
    (hα_ne : casselmanShalikaEuler v α ≠ 0) (hβ_ne : casselmanShalikaEuler v β ≠ 0)
    (hs : ∀ i j : Fin (n + 1), ‖(α i : ℂ) * (β j : ℂ) * (spectralUnit v s : ℂ)‖ < 1) :
    ∫ q, normalizedSphericalWhittaker v α ψ hψ q.out⁻¹ *
        normalizedSphericalWhittaker v β ψ⁻¹ (isConductorZero_inv v hψ) q.out⁻¹ *
        basicVec (Fin (n + 1)) v (lastMatrixRow q.out⁻¹) *
        (finitePlaceDetModule v q.out⁻¹ : ℂ) ^ s
        ∂leftUnipotentQuotientMeasure (n + 1) v =
      ((eigenProducts a.complexEigenvalues b.complexEigenvalues).map
        fun z : ℂ => (1 - z * (spectralUnit v s : ℂ))⁻¹).prod := by
  rw [equalRankZeta_unramified_normalized v α β ψ hψ s hα_ne hβ_ne hs]
  have htensor := represented_tensor_eigenProducts hu₂ a hb hd
  rw [← htensor]
  have hofFn (γ : Fin (n + 1) → ℂˣ) :
      Multiset.ofList (List.ofFn γ) = (Finset.univ : Finset (Fin (n + 1))).val.map γ := by
    change Multiset.ofList (List.ofFn γ) = Multiset.map γ (Multiset.ofList (List.finRange (n + 1)))
    rw [List.ofFn_eq_map]; rfl
  have hmap_prod_ms : ∀ (m₁ m₂ : Multiset (Fin (n + 1))),
      (m₁.map α) ×ˢ (m₂.map β) = (m₁ ×ˢ m₂).map (fun ij => (α ij.1, β ij.2)) := by
    intro m₁ m₂
    induction m₁ using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.cons_product, Multiset.cons_product,
        Multiset.map_add, Multiset.map_map, Multiset.map_map, ih]; rfl
  have hprod_eq :
      (∏ i : Fin (n + 1), ∏ j : Fin (n + 1),
        (1 - (α i : ℂ) * (β j : ℂ) * (spectralUnit v s : ℂ))⁻¹) =
      (((Multiset.ofList (List.ofFn α) ×ˢ Multiset.ofList (List.ofFn β)).map
          fun p : ℂˣ × ℂˣ => (p.1 * p.2 : ℂˣ)).map
        fun z : ℂˣ => (1 - (z : ℂ) * (spectralUnit v s : ℂ))⁻¹).prod := by
    rw [hofFn α, hofFn β, hmap_prod_ms]
    rw [Multiset.map_map, Multiset.map_map]
    symm
    change ∏ ij ∈ (Finset.univ : Finset (Fin (n + 1))) ×ˢ (Finset.univ : Finset (Fin (n + 1))),
      (1 - ((α ij.1 * β ij.2 : ℂˣ) : ℂ) * (spectralUnit v s : ℂ))⁻¹ = _
    rw [Finset.prod_product]
    simp [Units.val_mul]
  rw [hprod_eq, hα_eq, hβ_eq]
  congr 1
  unfold SatakeParameter.complexEigenvalues SatakeParameter.tensor SatakeParameter.eigenvalues
  rw [Multiset.map_map, Multiset.map_map]
  simp [Function.comp_def]

/-- Local–global compatibility between `globalGenericChar` restricted along
`placeUnipotentEmbed` and `StandardCharacter.standardGenericCharacter`. -/
theorem globalGenericChar_comp_placeUnipotentEmbed_eq_standardGeneric
    (m : ℕ) (v : FinPlace K)
    (u : Intertwining.inversionUnipotent (Place.Completion (Place.fin v))
      (Fin.revPerm (n := m))) :
    ((globalGenericChar m K).comp (placeUnipotentEmbed m (Place.fin v)))
      (Subgroup.inclusion
        (Exhaustion.longestInversion_eq_upperUnipotent
          (F := Place.Completion (Place.fin v)) (n := m)).le u) =
      StandardCharacter.standardGenericCharacter (n := m) v u := by
  rw [globalGenericChar_comp_placeUnipotentEmbed,
    standardGenericCharacter_eq_upperUnipotent_comp_inclusion]

/-- Local–global compatibility: each unramified factor of `partialRankinSelbergL`
equals the normalized local equal-rank Rankin–Selberg integral
(`equalRankZeta_unramified_represented`) for `StandardCharacter.standardGenericCharacter`,
which coincides with the restriction of `globalGenericChar (n + 1) K` at `v` by
`globalGenericChar_comp_placeUnipotentEmbed_eq_standardGeneric`. -/
theorem partialRankinSelbergL_eq_prod_unramifiedEqualRank {n : ℕ}
    (S : Finset (FinPlace K))
    (hS : ∀ v ∉ S, Place.dualBall (Place.fin v) = Metric.closedBall 0 1)
    {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {ρ₂ : AdelicGL (n + 1) K →* (E₂ →L[ℂ] E₂)}
    (hu₂ : ∀ g, (ρ₂ g).adjoint = ρ₂ g⁻¹)
    (a b d : FinPlace K → SatakeParameter (n + 1))
    (hb : ∀ v ∉ S, IsAdelicSatakeParameter ρ₂ v (b v))
    (hd : ∀ v ∉ S, IsAdelicSatakeParameter (hilbertContragredient ρ₂) v (d v))
    (α β : ∀ _v : FinPlace K, Fin (n + 1) → ℂˣ)
    (hα_eq : ∀ v ∉ S, Multiset.ofList (List.ofFn (α v)) = (a v).eigenvalues)
    (hβ_eq : ∀ v ∉ S, Multiset.ofList (List.ofFn (β v)) = (d v).eigenvalues)
    (hα_ne : ∀ v ∉ S, casselmanShalikaEuler v (α v) ≠ 0)
    (hβ_ne : ∀ v ∉ S, casselmanShalikaEuler v (β v) ≠ 0)
    (s : ℂ)
    (hs : ∀ v ∉ S, ∀ i j : Fin (n + 1),
      ‖(α v i : ℂ) * (β v j : ℂ) * (spectralUnit v s : ℂ)‖ < 1) :
    partialRankinSelbergL S a d s =
      ∏' v : {v : FinPlace K // v ∉ S},
        ∫ q, normalizedSphericalWhittaker v.1 (α v.1)
              (StandardCharacter.standardGenericCharacter v.1)
              (isConductorZero_standardGeneric_of_dualBall v.1 (hS v.1 v.2)) q.out⁻¹ *
            normalizedSphericalWhittaker v.1 (β v.1)
              (StandardCharacter.standardGenericCharacter v.1)⁻¹
              (isConductorZero_inv v.1 (isConductorZero_standardGeneric_of_dualBall v.1 (hS v.1 v.2)))
              q.out⁻¹ *
            basicVec (Fin (n + 1)) v.1 (lastMatrixRow q.out⁻¹) *
            (finitePlaceDetModule v.1 q.out⁻¹ : ℂ) ^ s
          ∂leftUnipotentQuotientMeasure (n + 1) v.1 := by
  unfold partialRankinSelbergL
  apply tprod_congr
  intro v
  have hrep := equalRankZeta_unramified_represented v.1 hu₂ (a v.1) (hb v.1 v.2) (hd v.1 v.2)
    (α v.1) (β v.1) (hα_eq v.1 v.2) (hβ_eq v.1 v.2)
    (StandardCharacter.standardGenericCharacter v.1)
    (isConductorZero_standardGeneric_of_dualBall v.1 (hS v.1 v.2))
    s (hα_ne v.1 v.2) (hβ_ne v.1 v.2) (hs v.1 v.2)
  rw [hrep, ← represented_tensor_eigenProducts hu₂ (a v.1) (hb v.1 v.2) (hd v.1 v.2),
    eulerDen_tensor_eval_eq_prod, ← tensor_complexEigenvalues_eq_bind,
    multiset_prod_inv, Multiset.map_map]
  rfl

end PartialEulerProduct

section HilbertSchurDichotomy

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL (n + 1) K)) [μ.IsHaarMeasure]
variable (χ : Multiplicative ℝ →* Circle)

private theorem inner_proj_comp_proj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S₁ S₂ : Submodule ℂ E) [S₁.HasOrthogonalProjection] [S₂.HasOrthogonalProjection]
    (x y : E) (hx : x ∈ S₁) :
    ⟪x, (S₁.orthogonalProjectionOnto (S₂.orthogonalProjectionOnto y : E) : E)⟫_ℂ =
      ⟪(S₂.orthogonalProjectionOnto x : E), (S₂.orthogonalProjectionOnto y : E)⟫_ℂ := by
  have hy : (S₂.orthogonalProjectionOnto y : E) -
      (S₁.orthogonalProjectionOnto (S₂.orthogonalProjectionOnto y : E) : E) ∈ S₁ᗮ := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    exact Submodule.sub_starProjection_mem_orthogonal _
  have h0 : ⟪x, (S₂.orthogonalProjectionOnto y : E) -
      (S₁.orthogonalProjectionOnto (S₂.orthogonalProjectionOnto y : E) : E)⟫_ℂ = 0 := hy x hx
  rw [inner_sub_right, sub_eq_zero] at h0
  rw [← h0]
  have hx' : x - (S₂.orthogonalProjectionOnto x : E) ∈ S₂ᗮ := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    exact Submodule.sub_starProjection_mem_orthogonal _
  have h0' : ⟪x - (S₂.orthogonalProjectionOnto x : E), (S₂.orthogonalProjectionOnto y : E)⟫_ℂ = 0 := by
    rw [inner_eq_zero_symm]; exact hx' _ (S₂.orthogonalProjectionOnto y).property
  rw [inner_sub_left, sub_eq_zero] at h0'
  exact h0'

private theorem selfAdjoint_eq_scalar_of_irreducible {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (ρ : G →* (H →L[ℂ] H))
    (hirr : ∀ x : H, x ≠ 0 →
      (Submodule.span ℂ (Set.range fun g : G => ρ g x)).topologicalClosure = ⊤)
    (a : H →L[ℂ] H) (ha : IsSelfAdjoint a) (hc : ∀ g : G, ∀ x : H, a (ρ g x) = ρ g (a x)) :
    ∃ c : ℝ, ∀ x : H, a x = (c : ℂ) • x := by
  let Ftop : Submodule ℂ H := ⊤
  have : CompleteSpace Ftop := by
    change CompleteSpace (⊤ : Submodule ℂ H)
    exact (Submodule.top_coe (R := ℂ) (M := H) ▸ isClosed_univ).completeSpace_coe
  have : Nontrivial Ftop := by
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
    exact ⟨⟨x₀, trivial⟩, ⟨0, trivial⟩, fun h => hx₀ (congrArg Subtype.val h)⟩
  let Qtop := Ftop.orthogonalProjectionOnto
  let atop : Ftop →L[ℂ] Ftop := Qtop.comp (a.comp Ftop.subtypeL)
  have hatop_val (x : Ftop) : (atop x : H) = a x.val :=
    congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := Ftop) ⟨a x.val, trivial⟩)
  have hatop_sa : IsSelfAdjoint atop := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪(atop x : H), y.val⟫_ℂ = ⟪x.val, (atop y : H)⟫_ℂ
    rw [hatop_val, hatop_val]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ha) x.val y.val
  have hatop_comm (g : G) : Commute atop (orbitCompression ρ Ftop g) := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    have h1 : (orbitCompression ρ Ftop g x : H) = ρ g x.val :=
      congrArg Subtype.val
        (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := Ftop) ⟨ρ g x.val, trivial⟩)
    have h2 : (orbitCompression ρ Ftop g (atop x) : H) = ρ g (a x.val) :=
      (congrArg Subtype.val
        (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := Ftop) ⟨ρ g (atop x).val, trivial⟩)).trans
        (congrArg (ρ g) (hatop_val x))
    change (atop (orbitCompression ρ Ftop g x) : H) = (orbitCompression ρ Ftop g (atop x) : H)
    rw [hatop_val, h1, h2, hc]
  obtain ⟨c, hc_eq⟩ := compressed_selfAdjoint_eq_scalar ρ Ftop hirr atop hatop_sa hatop_comm
  refine ⟨c, fun x => ?_⟩
  have h := congrArg (fun z : Ftop => (z : H)) (DFunLike.congr_fun hc_eq ⟨x, trivial⟩)
  rwa [hatop_val] at h

private theorem hilbert_schur_dichotomy {G E : Type*} [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : G →* (E →L[ℂ] E)) (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    (S₁ S₂ : Submodule ℂ E) [CompleteSpace S₁] [CompleteSpace S₂]
    (hS₁ : ∀ g x, x ∈ S₁ → ρ g x ∈ S₁)
    (hS₂ : ∀ g x, x ∈ S₂ → ρ g x ∈ S₂)
    [Nontrivial S₁] [Nontrivial S₂]
    (ρ₁ : G →* (S₁ →L[ℂ] S₁)) (hρ₁ : ∀ g (x : S₁), (ρ₁ g x : E) = ρ g x.val)
    (ρ₂ : G →* (S₂ →L[ℂ] S₂)) (hρ₂ : ∀ g (y : S₂), (ρ₂ g y : E) = ρ g y.val)
    (hirr₁ : ∀ x : S₁, x ≠ 0 →
      (Submodule.span ℂ (Set.range fun g : G => ρ₁ g x)).topologicalClosure = ⊤)
    (hirr₂ : ∀ y : S₂, y ≠ 0 →
      (Submodule.span ℂ (Set.range fun g : G => ρ₂ g y)).topologicalClosure = ⊤) :
    (∃ U : S₁ ≃ₗᵢ[ℂ] S₂, ∀ g x, U (ρ₁ g x) = ρ₂ g (U x)) ∨
    (∀ x ∈ S₁, ∀ y ∈ S₂, ⟪x, y⟫_ℂ = 0) := by
  let P₁ := S₁.orthogonalProjectionOnto
  let P₂ := S₂.orthogonalProjectionOnto
  have hP_int (S : Submodule ℂ E) [CompleteSpace S]
      (hS : ∀ g x, x ∈ S → ρ g x ∈ S) (g : G) (x : E) :
      (S.orthogonalProjectionOnto (ρ g x) : E) = ρ g (S.orthogonalProjectionOnto x : E) := by
    let Q := S.orthogonalProjectionOnto
    have h1 : ∀ z ∈ S, ⟪(Q (ρ g x) : E), z⟫_ℂ = ⟪ρ g (Q x : E), z⟫_ℂ := by
      intro z hz
      have hproj1 : ⟪(Q (ρ g x) : E), z⟫_ℂ = ⟪ρ g x, z⟫_ℂ := by
        have hsub : ρ g x - (Q (ρ g x) : E) ∈ Sᗮ := by
          rw [Submodule.coe_orthogonalProjectionOnto_apply]
          exact Submodule.sub_starProjection_mem_orthogonal _
        have h0 : ⟪ρ g x - (Q (ρ g x) : E), z⟫_ℂ = 0 := by
          rw [inner_eq_zero_symm]; exact hsub z hz
        rw [inner_sub_left, sub_eq_zero] at h0; exact h0.symm
      have hproj2 : ⟪(Q x : E), ρ g⁻¹ z⟫_ℂ = ⟪x, ρ g⁻¹ z⟫_ℂ := by
        have hsub : x - (Q x : E) ∈ Sᗮ := by
          rw [Submodule.coe_orthogonalProjectionOnto_apply]
          exact Submodule.sub_starProjection_mem_orthogonal _
        have h0 : ⟪x - (Q x : E), ρ g⁻¹ z⟫_ℂ = 0 := by
          rw [inner_eq_zero_symm]; exact hsub _ (hS g⁻¹ z hz)
        rw [inner_sub_left, sub_eq_zero] at h0; exact h0.symm
      calc ⟪(Q (ρ g x) : E), z⟫_ℂ = ⟪ρ g x, z⟫_ℂ := hproj1
        _ = ⟪x, (ρ g).adjoint z⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right (ρ g) x z).symm
        _ = ⟪x, ρ g⁻¹ z⟫_ℂ := by rw [hu]
        _ = ⟪(Q x : E), ρ g⁻¹ z⟫_ℂ := hproj2.symm
        _ = ⟪(Q x : E), (ρ g).adjoint z⟫_ℂ := by rw [hu]
        _ = ⟪ρ g (Q x : E), z⟫_ℂ := ContinuousLinearMap.adjoint_inner_right (ρ g) (Q x : E) z
    have hdiff : (Q (ρ g x) : E) - ρ g (Q x : E) = 0 := by
      have hmem : (Q (ρ g x) : E) - ρ g (Q x : E) ∈ S :=
        S.sub_mem (Q (ρ g x)).property (hS g _ (Q x).property)
      have h0 : ⟪(Q (ρ g x) : E) - ρ g (Q x : E), (Q (ρ g x) : E) - ρ g (Q x : E)⟫_ℂ = 0 := by
        rw [inner_sub_left, h1 _ hmem, sub_self]
      exact inner_self_eq_zero.mp h0
    exact sub_eq_zero.mp hdiff
  have hP₁_int := hP_int S₁ hS₁
  have hP₂_int := hP_int S₂ hS₂
  let A : E →L[ℂ] E := S₁.subtypeL.comp (P₁.comp (S₂.subtypeL.comp P₂))
  have hA_inner (x y : E) (hx : x ∈ S₁) :
      ⟪x, A y⟫_ℂ = ⟪(P₂ x : E), (P₂ y : E)⟫_ℂ :=
    inner_proj_comp_proj S₁ S₂ x y hx
  have hA_comm (g : G) (x : E) : A (ρ g x) = ρ g (A x) := by
    have h1 := hP₂_int g x
    have h2 := hP₁_int g (P₂ x : E)
    change (P₁ (P₂ (ρ g x) : E) : E) = ρ g (P₁ (P₂ x : E) : E)
    exact (congrArg (fun z : E => (P₁ z : E)) h1).trans h2
  let A₁ : S₁ →L[ℂ] S₁ := P₁.comp (S₂.subtypeL.comp (P₂.comp S₁.subtypeL))
  have hA₁_sa : IsSelfAdjoint A₁ := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    have h1 := hA_inner y.val x.val y.property
    have h2 := hA_inner x.val y.val x.property
    change ⟪A x.val, y.val⟫_ℂ = ⟪x.val, A y.val⟫_ℂ
    rw [← inner_conj_symm (A x.val) y.val, h1, inner_conj_symm, h2]
  have hA₁_comm (g : G) (x : S₁) : A₁ (ρ₁ g x) = ρ₁ g (A₁ x) := by
    apply Subtype.ext
    change A (ρ₁ g x : E) = (ρ₁ g (A₁ x) : E)
    rw [hρ₁, hρ₁, hA_comm]
    rfl
  obtain ⟨c, hc⟩ := selfAdjoint_eq_scalar_of_irreducible ρ₁ hirr₁ A₁ hA₁_sa hA₁_comm
  have hA_eq (x : S₁) : A x.val = (c : ℂ) • x.val := congrArg Subtype.val (hc x)
  have hnorm_sq (x : S₁) : ‖(P₂ x.val : E)‖ ^ 2 = c * ‖x.val‖ ^ 2 := by
    have h1 : ⟪(P₂ x.val : E), (P₂ x.val : E)⟫_ℂ = ⟪x.val, A x.val⟫_ℂ :=
      (hA_inner x.val x.val x.property).symm
    rw [hA_eq x, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    simpa [pow_two] using congrArg Complex.re h1
  by_cases hc0 : c = 0
  · right
    intro x hx y hy
    have hTx : (P₂ x : E) = 0 := by
      have := hnorm_sq ⟨x, hx⟩
      rw [hc0, zero_mul] at this
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    have hmem : x - (P₂ x : E) ∈ S₂ᗮ := by
      simp [P₂, Submodule.coe_orthogonalProjectionOnto_apply]
    rw [hTx, sub_zero] at hmem
    have := hmem y hy
    rw [inner_eq_zero_symm] at this
    exact this
  · left
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : S₁)
    have hc_pos : 0 < c := by
      have hx_pos : 0 < ‖x₀.val‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h => hx₀ (Subtype.ext h))
      have hge : 0 ≤ c * ‖x₀.val‖ ^ 2 := (hnorm_sq x₀).symm ▸ sq_nonneg ‖(P₂ x₀.val : E)‖
      exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hge hx_pos) (Ne.symm hc0)
    let r : ℝ := (Real.sqrt c)⁻¹
    let V : S₁ →ₗᵢ[ℂ] S₂ :=
      { toFun := fun x => ⟨(r : ℂ) • (P₂ x.val : E), S₂.smul_mem _ (P₂ x.val).property⟩
        map_add' := fun x y => Subtype.ext (by
          change (r : ℂ) • (P₂ (x.val + y.val) : E) = (r : ℂ) • (P₂ x.val : E) + (r : ℂ) • (P₂ y.val : E)
          rw [map_add, Submodule.coe_add, smul_add])
        map_smul' := fun a x => Subtype.ext (by
          change (r : ℂ) • (P₂ (a • x.val) : E) = a • ((r : ℂ) • (P₂ x.val : E))
          rw [map_smul, Submodule.coe_smul, smul_comm])
        norm_map' := fun x => by
          change ‖(r : ℂ) • (P₂ x.val : E)‖ = ‖x.val‖
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg c))]
          have hsq : (r * ‖(P₂ x.val : E)‖) ^ 2 = ‖x.val‖ ^ 2 := by
            rw [mul_pow, hnorm_sq]
            dsimp [r]
            rw [inv_pow, Real.sq_sqrt hc_pos.le, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
          exact sq_eq_sq₀ (by positivity) (norm_nonneg x.val) |>.mp hsq }
    have hV_int (g : G) (x : S₁) : V (ρ₁ g x) = ρ₂ g (V x) := by
      apply Subtype.ext
      change (r : ℂ) • (P₂ (ρ₁ g x : E) : E) = (ρ₂ g (V x) : E)
      rw [hρ₁, hρ₂, hP₂_int, ← map_smul]
      rfl
    have hV_surj : Function.Surjective V := by
      let R : Submodule ℂ S₂ := V.toLinearMap.range
      have hR_closed : IsClosed (R : Set S₂) := V.isometry.isClosedEmbedding.isClosed_range
      have hR_ne : V x₀ ≠ 0 := fun h0 => hx₀ (V.injective (by simpa using h0))
      have hspan : Submodule.span ℂ (Set.range fun g : G => ρ₂ g (V x₀)) ≤ R := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨g, rfl⟩
        exact ⟨ρ₁ g x₀, hV_int g x₀⟩
      have htop : (⊤ : Submodule ℂ S₂) ≤ R := by
        rw [← hirr₂ (V x₀) hR_ne]
        exact Submodule.topologicalClosure_minimal _ hspan hR_closed
      intro y
      exact htop trivial
    exact ⟨LinearIsometryEquiv.ofSurjective V hV_surj, fun g x => hV_int g x⟩

private def restrictSubmoduleAction {G E : Type*} [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : G →* (E →L[ℂ] E)) (S : Submodule ℂ E) (hS : ∀ g x, x ∈ S → ρ g x ∈ S) :
    G →* (S →L[ℂ] S) where
  toFun g :=
    { toLinearMap :=
        { toFun := fun x => ⟨ρ g x.val, hS g x.val x.property⟩
          map_add' := fun x y => Subtype.ext (map_add (ρ g) x.val y.val)
          map_smul' := fun c x => Subtype.ext (map_smul (ρ g) c x.val) }
      cont := ((ρ g).continuous.comp continuous_subtype_val).subtype_mk _ }
  map_one' := ContinuousLinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (map_one ρ) x.val)
  map_mul' g h := ContinuousLinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (map_mul ρ g h) x.val)

private theorem restrict_action_irreducible {G E : Type*} [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : ClosedSubmodule ℂ E)
    (τ : G →* (S →L[ℂ] S))
    (τ' : G →* (S.toSubmodule →L[ℂ] S.toSubmodule))
    (hτ : ∀ g (x : S), (τ g x : E) = (τ' g ⟨x.val, x.property⟩ : E))
    (hirr : ∀ x : S, x ≠ 0 →
      (Submodule.span ℂ (Set.range fun g : G => τ g x)).topologicalClosure = ⊤) :
    ∀ x : S.toSubmodule, x ≠ 0 →
      (Submodule.span ℂ (Set.range fun g : G => τ' g x)).topologicalClosure = ⊤ := by
  intro x hx
  let T : Submodule ℂ S.toSubmodule :=
    Submodule.span ℂ (Set.range fun g : G => τ' g x)
  let C : Submodule ℂ S :=
    { carrier := { z : S | (⟨z.val, z.property⟩ : S.toSubmodule) ∈ T.topologicalClosure }
      add_mem' := fun ha hb => T.topologicalClosure.add_mem ha hb
      zero_mem' := T.topologicalClosure.zero_mem
      smul_mem' := fun c _ ha => T.topologicalClosure.smul_mem c ha }
  have hC_closed : IsClosed (C : Set S) :=
    T.isClosed_topologicalClosure.preimage (continuous_subtype_val.subtype_mk _)
  have hspan_le : Submodule.span ℂ (Set.range fun g : G => τ g ⟨x.val, x.property⟩) ≤ C := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    exact Submodule.le_topologicalClosure T (Submodule.subset_span ⟨g, Subtype.ext (hτ g ⟨x.val, x.property⟩).symm⟩)
  have hne : (⟨x.val, x.property⟩ : S) ≠ 0 := fun h0 => hx (Subtype.ext (congrArg Subtype.val h0))
  have hC_top : (⊤ : Submodule ℂ S) ≤ C :=
    (hirr ⟨x.val, x.property⟩ hne) ▸ Submodule.topologicalClosure_minimal _ hspan_le hC_closed
  exact top_unique fun y _ => hC_top (show (⟨y.val, y.property⟩ : S) ∈ (⊤ : Submodule ℂ S) from trivial)

private theorem closedSubmodule_schur_dichotomy {G E : Type*} [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : G →* (E →L[ℂ] E)) (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    (S₁ S₂ : ClosedSubmodule ℂ E)
    (hS₁ : ∀ g x, x ∈ S₁ → ρ g x ∈ S₁)
    (hS₂ : ∀ g x, x ∈ S₂ → ρ g x ∈ S₂)
    [Nontrivial S₁] [Nontrivial S₂]
    (τ₁ : G →* (S₁ →L[ℂ] S₁)) (τ₂ : G →* (S₂ →L[ℂ] S₂))
    (hτ₁ : ∀ g (x : S₁), (τ₁ g x : E) = ρ g x.val)
    (hτ₂ : ∀ g (y : S₂), (τ₂ g y : E) = ρ g y.val)
    (hirr₁ : ∀ x : S₁, x ≠ 0 →
      (Submodule.span ℂ (Set.range fun g : G => τ₁ g x)).topologicalClosure = ⊤)
    (hirr₂ : ∀ y : S₂, y ≠ 0 →
      (Submodule.span ℂ (Set.range fun g : G => τ₂ g y)).topologicalClosure = ⊤) :
    (∃ U : S₁ ≃ₗᵢ[ℂ] S₂, ∀ g x, U (τ₁ g x) = τ₂ g (U x)) ∨
    (∀ x ∈ S₁, ∀ y ∈ S₂, ⟪x, y⟫_ℂ = 0) := by
  have : CompleteSpace S₁.toSubmodule := S₁.isClosed.completeSpace_coe
  have : CompleteSpace S₂.toSubmodule := S₂.isClosed.completeSpace_coe
  have : Nontrivial S₁.toSubmodule := inferInstanceAs (Nontrivial S₁)
  have : Nontrivial S₂.toSubmodule := inferInstanceAs (Nontrivial S₂)
  let ρ₁ := restrictSubmoduleAction ρ S₁.toSubmodule hS₁
  let ρ₂ := restrictSubmoduleAction ρ S₂.toSubmodule hS₂
  rcases hilbert_schur_dichotomy ρ hu S₁.toSubmodule S₂.toSubmodule hS₁ hS₂
      ρ₁ (fun _ _ => rfl) ρ₂ (fun _ _ => rfl)
      (restrict_action_irreducible S₁ τ₁ ρ₁ hτ₁ hirr₁)
      (restrict_action_irreducible S₂ τ₂ ρ₂ hτ₂ hirr₂) with
    ⟨U, hU⟩ | horth
  · left
    let U' : S₁ ≃ₗᵢ[ℂ] S₂ :=
      { toFun := fun x => ⟨(U ⟨x.val, x.property⟩).val, (U ⟨x.val, x.property⟩).property⟩
        invFun := fun y => ⟨(U.symm ⟨y.val, y.property⟩).val, (U.symm ⟨y.val, y.property⟩).property⟩
        left_inv := fun x => Subtype.ext (congrArg Subtype.val (U.symm_apply_apply ⟨x.val, x.property⟩))
        right_inv := fun y => Subtype.ext (congrArg Subtype.val (U.apply_symm_apply ⟨y.val, y.property⟩))
        map_add' := fun x y => Subtype.ext (congrArg Subtype.val (U.map_add ⟨x.val, x.property⟩ ⟨y.val, y.property⟩))
        map_smul' := fun c x => Subtype.ext (congrArg Subtype.val (U.map_smul c ⟨x.val, x.property⟩))
        norm_map' := fun x => U.norm_map ⟨x.val, x.property⟩ }
    refine ⟨U', fun g x => Subtype.ext ?_⟩
    rw [hτ₂]
    have hx : (⟨(τ₁ g x).val, (τ₁ g x).property⟩ : S₁.toSubmodule) = ρ₁ g ⟨x.val, x.property⟩ :=
      Subtype.ext (hτ₁ g x)
    change (U ⟨(τ₁ g x).val, (τ₁ g x).property⟩).val = ρ g (U ⟨x.val, x.property⟩).val
    rw [hx]
    exact congrArg Subtype.val (hU g ⟨x.val, x.property⟩)
  · exact Or.inr horth

/-- **Unconditional Hilbert Schur dichotomy for cuspidal summands** (all ranks `n + 1 ≥ 1`):
any two nonzero closed irreducible `cuspHilbertAction`-invariant subspaces of `cuspHilbert μ`
are either unitarily equivalent as `AdelicGL (n + 1) K`-representations or orthogonal in the
Petersson inner product. -/
theorem cuspidalSummand_unitaryEquiv_or_orthogonal
    (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
    (hS₁ : ∀ g x, x ∈ S₁ → cuspHilbertAction μ (Nat.succ_pos n) χ g x ∈ S₁)
    (hS₂ : ∀ g x, x ∈ S₂ → cuspHilbertAction μ (Nat.succ_pos n) χ g x ∈ S₂)
    [Nontrivial S₁] [Nontrivial S₂]
    (hirr₁ : ∀ x : S₁, x ≠ 0 →
      (Submodule.span ℂ (Set.range fun g : AdelicGL (n + 1) K =>
        cuspidalSummandAction μ χ S₁ hS₁ g x)).topologicalClosure = ⊤)
    (hirr₂ : ∀ y : S₂, y ≠ 0 →
      (Submodule.span ℂ (Set.range fun g : AdelicGL (n + 1) K =>
        cuspidalSummandAction μ χ S₂ hS₂ g y)).topologicalClosure = ⊤) :
    (∃ U : S₁ ≃ₗᵢ[ℂ] S₂, ∀ g x,
      U (cuspidalSummandAction μ χ S₁ hS₁ g x) = cuspidalSummandAction μ χ S₂ hS₂ g (U x)) ∨
    (∀ x ∈ S₁, ∀ y ∈ S₂, ⟪x, y⟫_ℂ = 0) :=
  closedSubmodule_schur_dichotomy
    (cuspHilbertAction μ (Nat.succ_pos n) χ)
    (cuspHilbertAction_unitary μ (Nat.succ_pos n) χ)
    S₁ S₂ hS₁ hS₂
    (cuspidalSummandAction μ χ S₁ hS₁) (cuspidalSummandAction μ χ S₂ hS₂)
    (fun _ _ => rfl) (fun _ _ => rfl) hirr₁ hirr₂

open CompactOpenHecke in
private theorem adelicSatake_imp_of_unitaryEquiv
    {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    {τ₁ : AdelicGL (n + 1) K →* (F₁ →L[ℂ] F₁)}
    {τ₂ : AdelicGL (n + 1) K →* (F₂ →L[ℂ] F₂)}
    (W : F₁ ≃ₗᵢ[ℂ] F₂) (hW : ∀ g x, W (τ₁ g x) = τ₂ g (W x))
    (v : FinPlace K) (a : SatakeParameter (n + 1)) :
    IsAdelicSatakeParameter τ₁ v a → IsAdelicSatakeParameter τ₂ v a := by
  rintro ⟨hnt, hact⟩
  let e : hilbertFixed (τ₁.comp (placeGLEmbed (n + 1) (.fin v))) (Hyperspecial (n + 1) v) ≃ₗ[ℂ]
      hilbertFixed (τ₂.comp (placeGLEmbed (n + 1) (.fin v))) (Hyperspecial (n + 1) v) :=
    { toFun := fun x => ⟨W x.val, fun k => by
        change τ₂ (placeGLEmbed (n + 1) (.fin v) k.val) (W x.val) = W x.val
        rw [← hW]
        exact congrArg W (x.property k)⟩
      invFun := fun y => ⟨W.symm y.val, fun k => by
        apply W.injective
        change W (τ₁ (placeGLEmbed (n + 1) (.fin v) k.val) (W.symm y.val)) = W (W.symm y.val)
        rw [hW, W.apply_symm_apply]
        exact y.property k⟩
      left_inv := fun x => Subtype.ext (W.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (W.apply_symm_apply y.val)
      map_add' := fun x y => Subtype.ext (W.map_add x.val y.val)
      map_smul' := fun c x => Subtype.ext (W.map_smul c x.val) }
  have hnt₂ : Nontrivial (hilbertFixed (τ₂.comp (placeGLEmbed (n + 1) (.fin v)))
      (Hyperspecial (n + 1) v)) := e.symm.toEquiv.nontrivial
  let : Nontrivial (hilbertFixed (τ₂.comp (placeGLEmbed (n + 1) (.fin v)))
      (Hyperspecial (n + 1) v)) := hnt₂
  refine ⟨hnt₂, ?_⟩
  have hdc (g : FinitePlaceGL (n + 1) v)
      (y : hilbertFixed (τ₂.comp (placeGLEmbed (n + 1) (.fin v))) (Hyperspecial (n + 1) v)) :
      fixedAction (Hyperspecial (n + 1) v)
        (underlyingRepresentation (τ₂.comp (placeGLEmbed (n + 1) (.fin v))))
        (trueDoubleCoset ℂ (Hyperspecial (n + 1) v) g (sphericalCosetSupport_finite v g)) y =
      parameterCharacter a (finitePlaceNormalizedSatake n v
        (trueDoubleCoset ℂ (Hyperspecial (n + 1) v) g (sphericalCosetSupport_finite v g))) • y := by
    apply Subtype.ext
    rw [show fixedAction (Hyperspecial (n + 1) v)
        (underlyingRepresentation (τ₂.comp (placeGLEmbed (n + 1) (.fin v))))
        (trueDoubleCoset ℂ (Hyperspecial (n + 1) v) g (sphericalCosetSupport_finite v g)) y =
      doubleCosetOperator (Hyperspecial (n + 1) v) g (sphericalCosetSupport_finite v g)
        (underlyingRepresentation (τ₂.comp (placeGLEmbed (n + 1) (.fin v)))) y from
      trueDoubleCoset_acts _ g _ _ y]
    have hcs := IsAdelicSatakeParameter.cosetSum ⟨hnt, hact⟩ g (e.symm y)
    have hmap := congrArg W hcs
    rw [map_sum, map_smul] at hmap
    change (∑ c ∈ (sphericalCosetSupport_finite v g).toFinset,
      τ₂ (placeGLEmbed (n + 1) (.fin v) (Quotient.out c)) y.val) = _
    have hL : (∑ c ∈ (sphericalCosetSupport_finite v g).toFinset,
        τ₂ (placeGLEmbed (n + 1) (.fin v) (Quotient.out c)) y.val) =
      ∑ c ∈ (sphericalCosetSupport_finite v g).toFinset,
        W (τ₁ (placeGLEmbed (n + 1) (.fin v) (Quotient.out c)) (W.symm y.val)) :=
      Finset.sum_congr rfl fun c _ => by rw [hW, W.apply_symm_apply]
    rw [hL]
    simpa [e] using hmap
  intro t
  apply LinearMap.ext; intro y
  -- Decompose `t` via `cartanCoefficients` into a finite linear combination of `cartanOperator`s.
  have ht_eq : t = ∑ ell ∈ (Spherical.cartanCoefficients v t).support,
      (Spherical.cartanCoefficients v t ell) • Spherical.cartanOperator v ell := by
    apply (Spherical.cartanCoefficients v).injective
    rw [map_sum]
    conv_rhs =>
      arg 2; ext ell
      rw [map_smul, Spherical.cartanCoefficients_operator]
    simpa [Finsupp.sum] using (Finsupp.sum_single (Spherical.cartanCoefficients v t)).symm
  have hsp : t ∈ Submodule.span ℂ {u | ∃ g : FinitePlaceGL (n + 1) v,
      u = trueDoubleCoset ℂ (Hyperspecial (n + 1) v) g (sphericalCosetSupport_finite v g)} := by
    rw [ht_eq]
    exact Submodule.sum_mem _ fun ell _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Spherical.uniformizerDiagonal v ell.val, rfl⟩)
  clear ht_eq
  induction hsp using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨g, rfl⟩ := hu
    simpa [Algebra.algebraMap_eq_smul_one] using hdc g y
  | zero => simp
  | add x z _ _ hx hz => simp [map_add, hx, hz]
  | smul c x _ hx =>
    rw [map_smul, LinearMap.smul_apply, hx, map_smul, map_smul]
    change c • (parameterCharacter a (finitePlaceNormalizedSatake n v x) • y) =
      (c * parameterCharacter a (finitePlaceNormalizedSatake n v x)) • y
    rw [smul_smul]

/-- Unitary equivalence between two `AdelicGL (n + 1) K` Hilbert representations
preserves `IsAdelicSatakeParameter` at every finite place. -/
theorem adelicSatake_iff_of_unitaryEquiv
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {ρ₁ : AdelicGL (n + 1) K →* (E₁ →L[ℂ] E₁)}
    {ρ₂ : AdelicGL (n + 1) K →* (E₂ →L[ℂ] E₂)}
    (U : E₁ ≃ₗᵢ[ℂ] E₂) (hU : ∀ g x, U (ρ₁ g x) = ρ₂ g (U x))
    (v : FinPlace K) (a : SatakeParameter (n + 1)) :
    IsAdelicSatakeParameter ρ₁ v a ↔ IsAdelicSatakeParameter ρ₂ v a :=
  ⟨adelicSatake_imp_of_unitaryEquiv U hU v a,
    adelicSatake_imp_of_unitaryEquiv U.symm (fun g y => by
      apply U.injective; rw [U.apply_symm_apply, hU, U.apply_symm_apply]) v a⟩

end HilbertSchurDichotomy

section Witnesses

variable {K : Type*} [Field K] [NumberField K]

/-- Non-vacuous witness of `partialRankinSelbergL` at every rank `n + 1`:
the trivial family converges, is analytic, nonzero, and real `≥ 1` at `s = 2`. -/
theorem partialRankinSelbergL_witness_trivial (n : ℕ) :
    let a : FinPlace K → SatakeParameter (n + 1) := fun _ =>
      ⟨Multiset.replicate (n + 1) (1 : ℂˣ), by simp⟩
    HasProd (fun v : {v : FinPlace K // v ∉ (∅ : Finset (FinPlace K))} =>
        (((a v.1).tensor (a v.1)).eulerDen v.1 (2 : ℂ))⁻¹)
      (partialRankinSelbergL ∅ a a (2 : ℂ)) ∧
    partialRankinSelbergL ∅ a a (2 : ℂ) ≠ 0 ∧
    AnalyticAt ℂ (partialRankinSelbergL ∅ a a) (2 : ℂ) ∧
    ∃ r : ℝ, 1 ≤ r ∧ partialRankinSelbergL ∅ a a (2 : ℂ) = (r : ℂ) := by
  intro a
  have hbd : ∀ v ∉ (∅ : Finset (FinPlace K)), ∀ α ∈ (a v).eigenvalues,
      ‖(α : ℂ)‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (0 : ℝ) := by
    intro v _ α hα
    have h1 : α = 1 := (Multiset.mem_replicate.mp hα).2
    rw [h1, Units.val_one, norm_one, Real.rpow_zero]
  have hconj : (fun v => (a v).conj) = a := by
    funext v
    apply Subtype.ext
    change (Multiset.replicate (n + 1) (1 : ℂˣ)).map _ = Multiset.replicate (n + 1) (1 : ℂˣ)
    simp
  obtain ⟨hhas, hne⟩ := partialRankinSelbergL_hasProd_and_ne_zero ∅ a a hbd hbd (s := (2 : ℂ)) (by norm_num)
  have han := partialRankinSelbergL_analyticAt ∅ a a hbd hbd (s := (2 : ℂ)) (by norm_num)
  have hpos := partialRankinSelbergL_self_real_ge_one ∅ a hbd (σ := 2) (by norm_num)
  rw [hconj] at hpos
  exact ⟨hhas, hne, han, hpos⟩

private def rankOneCuspVec (μ : Measure (normOneGL 1 K)) [μ.IsHaarMeasure] : cuspHilbert μ :=
  ⟨cuspToL2 μ (rankOneUnitCusp μ), Submodule.le_topologicalClosure _ ⟨rankOneUnitCusp μ, rfl⟩⟩

private theorem rankOneCuspVec_ne_zero (μ : Measure (normOneGL 1 K)) [μ.IsHaarMeasure] :
    rankOneCuspVec μ ≠ 0 := by
  intro h0
  have hv := (cuspToL2_eq_iff μ (rankOneUnitCusp μ) 0).mp
    (by simpa [rankOneCuspVec] using congrArg Subtype.val h0) (1 : normOneGL 1 K)
  exact one_ne_zero hv

private def lineSubmodule {E : Type*} [AddCommGroup E] [Module ℂ E] (x : E) :
    Submodule ℂ E where
  carrier := Set.range (fun c : ℂ => c • x)
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, add_smul a b x⟩
  zero_mem' := ⟨0, zero_smul ℂ x⟩
  smul_mem' := by
    rintro r _ ⟨a, rfl⟩
    exact ⟨r * a, mul_smul r a x⟩

private theorem isClosed_lineSubmodule_of_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : E) (hx : x ≠ 0) :
    IsClosed (lineSubmodule x : Set E) := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hanti : AntilipschitzWith (Real.toNNReal ‖x‖⁻¹) (fun c : ℂ => c • x) := by
    refine AntilipschitzWith.of_le_mul_dist fun c₁ c₂ => ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hpos.le), dist_eq_norm, dist_eq_norm, ← sub_smul,
      norm_smul, mul_comm ‖c₁ - c₂‖ ‖x‖, inv_mul_cancel_left₀ hpos.ne']
  have hlip : LipschitzWith (Real.toNNReal ‖x‖) (fun c : ℂ => c • x) := by
    refine LipschitzWith.of_dist_le_mul fun c₁ c₂ => ?_
    rw [Real.coe_toNNReal _ hpos.le, dist_eq_norm, dist_eq_norm, ← sub_smul,
      norm_smul, mul_comm]
  exact (hanti.isClosedEmbedding hlip.uniformContinuous).isClosed_range

private theorem mem_lineSubmodule_map {E : Type*} [AddCommGroup E] [Module ℂ E]
    (T : E →ₗ[ℂ] E) (x : E) (a : ℂ) (hT : T x = a • x)
    {y : E} (hy : y ∈ lineSubmodule x) :
    T y ∈ lineSubmodule x := by
  obtain ⟨c, rfl⟩ := hy
  exact ⟨c * a, by rw [map_smul, hT, smul_smul]⟩

private theorem closedSubmodule_line_orbit_dense
    {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : ClosedSubmodule ℂ E) (x : E) (hmem : ∀ z : S, ∃ c : ℂ, c • x = z.val)
    (σ : G →* (S →L[ℂ] S)) (y : S) (hy : y ≠ 0) :
    (Submodule.span ℂ (Set.range fun g : G => σ g y)).topologicalClosure = ⊤ := by
  have hy_in : y ∈ Submodule.span ℂ (Set.range fun g : G => σ g y) :=
    Submodule.subset_span ⟨1, by dsimp only; rw [map_one]; rfl⟩
  obtain ⟨c, hc⟩ := hmem y
  have hc_ne : c ≠ 0 := by
    intro h0; apply hy; apply Subtype.ext; change y.val = 0; rw [← hc, h0, zero_smul]
  have htop : Submodule.span ℂ (Set.range fun g : G => σ g y) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨d, hd⟩ := hmem z
    have hz_eq : z = (d * c⁻¹) • y := by
      apply Subtype.ext
      change z.val = (d * c⁻¹) • y.val
      rw [← hd, ← hc, smul_smul, mul_assoc, inv_mul_cancel₀ hc_ne, mul_one]
    rw [hz_eq]
    exact Submodule.smul_mem _ _ hy_in
  rw [htop]
  exact eq_top_iff.mpr (Submodule.le_topologicalClosure ⊤)

private def rankOneCuspLine (μ : Measure (normOneGL 1 K)) [μ.IsHaarMeasure] :
    ClosedSubmodule ℂ (cuspHilbert μ) :=
  ⟨lineSubmodule (rankOneCuspVec μ),
    isClosed_lineSubmodule_of_ne_zero (rankOneCuspVec μ) (rankOneCuspVec_ne_zero μ)⟩

private theorem rankOneCuspVec_eig (μ : Measure (normOneGL 1 K)) [μ.IsHaarMeasure]
    (χ : Multiplicative ℝ →* Circle) (g : AdelicGL 1 K) :
    cuspHilbertAction μ (Nat.succ_pos 0) χ g (rankOneCuspVec μ) =
      (χ (Multiplicative.ofAdd (Real.log (determinantModulus 1 K g))) : ℂ) • rankOneCuspVec μ := by
  have hreg : normOneRightRegular μ (normOneProjection (K := K) (Nat.succ_pos 0) g)
      (cuspToL2 μ (rankOneUnitCusp μ)) = cuspToL2 μ (rankOneUnitCusp μ) := by
    rw [cuspToL2_intertwines]
    exact congrArg (cuspToL2 μ) (Subtype.ext (Subtype.ext (funext fun _ => rfl)))
  apply Subtype.ext
  rw [cuspHilbertAction_apply]
  exact congrArg ((χ (Multiplicative.ofAdd (Real.log (determinantModulus 1 K g))) : ℂ) • ·) hreg

private theorem rankOneCuspLine_stable (μ : Measure (normOneGL 1 K)) [μ.IsHaarMeasure]
    (χ : Multiplicative ℝ →* Circle) (g : AdelicGL 1 K) (y : cuspHilbert μ)
    (hy : y ∈ rankOneCuspLine μ) :
    cuspHilbertAction μ (Nat.succ_pos 0) χ g y ∈ rankOneCuspLine μ :=
  mem_lineSubmodule_map (cuspHilbertAction μ (Nat.succ_pos 0) χ g).toLinearMap
    (rankOneCuspVec μ) _ (rankOneCuspVec_eig μ χ g) hy

/-- Non-vacuous witness satisfying all hypotheses of
`cuspidalSummand_unitaryEquiv_or_orthogonal` on a genuine rank-one cuspidal
summand: the one-dimensional closed line spanned by `rankOneUnitCusp μ` is
nonzero, `cuspHilbertAction`-invariant, and irreducible for every unitary
central character `χ : Multiplicative ℝ →* Circle`. -/
theorem cuspidalSummand_dichotomy_witness_rankOne
    (μ : Measure (normOneGL 1 K)) [μ.IsHaarMeasure]
    (χ : Multiplicative ℝ →* Circle) :
    ∃ (f : squareIntegrableCusp μ) (S : ClosedSubmodule ℂ (cuspHilbert μ))
      (hS : ∀ g x, x ∈ S → cuspHilbertAction μ (Nat.succ_pos 0) χ g x ∈ S),
      cuspToL2 μ f ≠ 0 ∧
      (⟨cuspToL2 μ f, Submodule.le_topologicalClosure _ ⟨f, rfl⟩⟩ : cuspHilbert μ) ∈ S ∧
      Nontrivial S ∧
      (∀ y : S, y ≠ 0 →
        (Submodule.span ℂ (Set.range fun g : AdelicGL 1 K =>
          cuspidalSummandAction μ χ S hS g y)).topologicalClosure = ⊤) := by
  have hx_mem : rankOneCuspVec μ ∈ rankOneCuspLine μ := ⟨1, one_smul ℂ _⟩
  refine ⟨rankOneUnitCusp μ, rankOneCuspLine μ, rankOneCuspLine_stable μ χ,
    fun h => rankOneCuspVec_ne_zero μ (Subtype.ext h), hx_mem,
    ⟨⟨rankOneCuspVec μ, hx_mem⟩, ⟨0, (rankOneCuspLine μ).zero_mem⟩,
      fun h => rankOneCuspVec_ne_zero μ (congrArg Subtype.val h)⟩, ?_⟩
  intro y hy
  exact closedSubmodule_line_orbit_dense (rankOneCuspLine μ) (rankOneCuspVec μ)
    (fun z => z.property)
    (cuspidalSummandAction μ χ (rankOneCuspLine μ) (rankOneCuspLine_stable μ χ)) y hy

end Witnesses

end TruthMines.Core.NumberTheory.Automorphic.Global
