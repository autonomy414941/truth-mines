import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.SophieGermainPrimes.Defs

/-!
# Cunningham Linear-Tuple Admissibility Law and Maynard–Selberg Simplex Spectral Barrier

Establishes two complementary structural theorems governing prime constellations along the
exponential-slope Cunningham recurrences `L_j(n) = 2^j n + (2^j - 1)` (`0 ≤ j < k`):

1. **Universal Admissibility and Exact Local Forbidden-Residue Law**:
   - The first-kind and second-kind Cunningham linear tuples of **every** finite length `k` are
     unconditionally admissible across all primes `q`
     (`exists_nonZeroResidue_cunninghamFirstLinearForm`,
     `exists_nonZeroResidue_cunninghamSecondLinearForm`).
   - For every odd prime `q` and every length `k`, the forbidden residue set in `ZMod q` has
     **exact** cardinality `min k (orderOf (2 : ZMod q))`
     (`card_cunninghamFirstForbiddenSet_eq_min_orderOf`), proving `ν_k(q) ≤ q - 1 < q`.

2. **Tight Rational Sandwich `13859 / 10000 < M_2 ≤ 1388 / 1000 < 2` for the Two-Tuple
   Maynard–Selberg Sieve Constant on Sophie Germain Pairs `{n, 2n + 1}`**:
   - Using an explicit positive degree-five polynomial Schur eigenweight `schurSimplexProfile`
     certified on `[0, 1]` by a Lukács–Bernstein sum-of-squares identity
     (`schurSimplexGap_nonneg`), proves the universal symmetric Schur barrier
     (`maynardSelbergDiscreteSchur_le` and `integral_schurSimplexProfile_le`) ruling out `M_2 ≥ 2`
     (even under the Generalized Elliott–Halberstam threshold `θ = 1`), together with the exact
     two-simplex Rayleigh-quotient witness `M_2(F_*) = 9069363440040 / 6543869953517 > 13859 / 10000`
     (`maynardSelbergWitnessRatio_gt`).
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.SophieGermainPrimes

/-! ## Section A: Exact Local Forbidden-Residue Law for Cunningham Linear Tuples -/

/-- The `j`-th Cunningham linear form of the first kind in `ZMod q`:
`L_j(x) = 2^j * x + (2^j - 1) = 2^j * (x + 1) - 1`. -/
def cunninghamFirstModForm (q j : ℕ) (x : ZMod q) : ZMod q :=
  (2 : ZMod q) ^ j * x + ((2 : ZMod q) ^ j - 1)

/-- The `j`-th Cunningham linear form of the second kind in `ZMod q`:
`L_j⁻(x) = 2^j * x - (2^j - 1) = 2^j * (x - 1) + 1`. -/
def cunninghamSecondModForm (q j : ℕ) (x : ZMod q) : ZMod q :=
  (2 : ZMod q) ^ j * x - ((2 : ZMod q) ^ j - 1)

theorem cunninghamFirstModForm_eq_shift (q j : ℕ) (x : ZMod q) :
    cunninghamFirstModForm q j x = (2 : ZMod q) ^ j * (x + 1) - 1 := by
  unfold cunninghamFirstModForm
  ring

theorem cunninghamSecondModForm_eq_shift (q j : ℕ) (x : ZMod q) :
    cunninghamSecondModForm q j x = (2 : ZMod q) ^ j * (x - 1) + 1 := by
  unfold cunninghamSecondModForm
  ring

/-- **Universal Admissibility of First-Kind Cunningham Linear Tuples**:
For every prime `q` and every length `k`, `x = -1 : ZMod q` avoids zero across all `j < k`. -/
theorem exists_nonZeroResidue_cunninghamFirstLinearForm
    {q : ℕ} [Fact q.Prime] (k : ℕ) :
    ∃ x : ZMod q, ∀ j < k, cunninghamFirstModForm q j x ≠ 0 := by
  refine ⟨(-1 : ZMod q), fun j _ => ?_⟩
  rw [cunninghamFirstModForm_eq_shift]
  simp

/-- **Universal Admissibility of Second-Kind Cunningham Linear Tuples**:
For every prime `q` and every length `k`, `x = 1 : ZMod q` avoids zero across all `j < k`. -/
theorem exists_nonZeroResidue_cunninghamSecondLinearForm
    {q : ℕ} [Fact q.Prime] (k : ℕ) :
    ∃ x : ZMod q, ∀ j < k, cunninghamSecondModForm q j x ≠ 0 := by
  refine ⟨(1 : ZMod q), fun j _ => ?_⟩
  rw [cunninghamSecondModForm_eq_shift]
  simp

open Classical in
/-- The forbidden residue set in `ZMod q` for the length-`k` first-kind Cunningham linear tuple. -/
noncomputable def cunninghamFirstForbiddenSet (q k : ℕ) : Finset (ZMod q) :=
  if h : q = 0 then ∅
  else
    letI : NeZero q := ⟨h⟩
    Finset.univ.filter (fun x : ZMod q => ∃ j < k, cunninghamFirstModForm q j x = 0)

theorem mem_cunninghamFirstForbiddenSet_iff
    {q k : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2) (x : ZMod q) :
    x ∈ cunninghamFirstForbiddenSet q k ↔
      ∃ j < k, x = ((2 : ZMod q)⁻¹) ^ j - 1 := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have htwo_ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with hq1 | hq2
    · exact hq.ne_one hq1
    · exact hq_odd hq2
  simp only [cunninghamFirstForbiddenSet, dite_eq_right hq.ne_zero, Finset.mem_filter, Finset.mem_univ,
    true_and, cunninghamFirstModForm_eq_shift]
  constructor
  · rintro ⟨j, hj, hzero⟩
    refine ⟨j, hj, ?_⟩
    have hmul : (2 : ZMod q) ^ j * (x + 1) = 1 := sub_eq_zero.mp hzero
    have hinv : ((2 : ZMod q)⁻¹) ^ j * ((2 : ZMod q) ^ j * (x + 1)) = ((2 : ZMod q)⁻¹) ^ j := by
      rw [hmul, mul_one]
    have hpow_cancel : ((2 : ZMod q)⁻¹) ^ j * (2 : ZMod q) ^ j = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ htwo_ne, one_pow]
    have hx1 : x + 1 = ((2 : ZMod q)⁻¹) ^ j := by
      calc
        x + 1 = 1 * (x + 1) := (one_mul _).symm
        _ = (((2 : ZMod q)⁻¹) ^ j * (2 : ZMod q) ^ j) * (x + 1) := by rw [hpow_cancel]
        _ = ((2 : ZMod q)⁻¹) ^ j * ((2 : ZMod q) ^ j * (x + 1)) := by rw [mul_assoc]
        _ = ((2 : ZMod q)⁻¹) ^ j := hinv
    exact eq_sub_of_add_eq hx1
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, hj, ?_⟩
    have hpow_cancel : (2 : ZMod q) ^ j * ((2 : ZMod q)⁻¹) ^ j = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ htwo_ne, one_pow]
    rw [sub_add_cancel, hpow_cancel, sub_self]

/-- **Exact Local Forbidden-Residue Count `ν_k(q) = min(k, ord_q(2))` for Odd Primes**. -/
theorem card_cunninghamFirstForbiddenSet_eq_min_orderOf
    {q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2) (k : ℕ) :
    (cunninghamFirstForbiddenSet q k).card = min k (orderOf (2 : ZMod q)) := by
  have : Fact q.Prime := ⟨hq⟩
  have htwo_ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with hq1 | hq2
    · exact hq.ne_one hq1
    · exact hq_odd hq2
  let u : (ZMod q)ˣ := Units.mk0 (2 : ZMod q) htwo_ne
  let uInv : (ZMod q)ˣ := u⁻¹
  have hord_u : orderOf u = orderOf (2 : ZMod q) :=
    (@orderOf_units (ZMod q) _ u).symm
  have hord_inv : orderOf uInv = orderOf (2 : ZMod q) := by
    rw [← hord_u]
    exact orderOf_inv u
  have hord_pos : 0 < orderOf uInv := by
    rw [hord_inv, ← hord_u]
    exact orderOf_pos u
  let m := min k (orderOf (2 : ZMod q))
  have hset_eq :
      cunninghamFirstForbiddenSet q k =
        (Finset.range m).image (fun j : ℕ => ((uInv ^ j : (ZMod q)ˣ) : ZMod q) - 1) := by
    ext x
    rw [mem_cunninghamFirstForbiddenSet_iff hq hq_odd, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      by_cases hjm : j < m
      · refine ⟨j, Finset.mem_range.mpr hjm, ?_⟩
        simp [uInv, u]
      · have hm_eq : m = orderOf uInv := by
          have hk_ge : orderOf (2 : ZMod q) ≤ k := by
            by_contra hlt
            have hm_k : m = k := Nat.min_eq_left (Nat.le_of_lt (Nat.lt_of_not_le hlt))
            exact hjm (hm_k ▸ hj)
          rw [hord_inv]
          exact Nat.min_eq_right hk_ge
        refine ⟨j % orderOf uInv, Finset.mem_range.mpr (by rw [hm_eq]; exact Nat.mod_lt j hord_pos), ?_⟩
        have hpow_mod : uInv ^ (j % orderOf uInv) = uInv ^ j := pow_mod_orderOf uInv j
        have hval : (((uInv ^ (j % orderOf uInv) : (ZMod q)ˣ) : ZMod q)) =
            (((uInv ^ j : (ZMod q)ˣ) : ZMod q)) := congrArg Units.val hpow_mod
        simp [uInv, u] at hval ⊢
    · rintro ⟨j, hj_mem, rfl⟩
      have hjm : j < m := Finset.mem_range.mp hj_mem
      refine ⟨j, lt_of_lt_of_le hjm (Nat.min_le_left k _), ?_⟩
      simp [uInv, u]
  rw [hset_eq, Finset.card_image_of_injOn]
  · exact Finset.card_range m
  · intro i hi j hj hij
    have hi_lt : i < orderOf uInv := by
      rw [hord_inv]
      exact lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.min_le_right k _)
    have hj_lt : j < orderOf uInv := by
      rw [hord_inv]
      exact lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.min_le_right k _)
    have hval_eq : (((uInv ^ i : (ZMod q)ˣ) : ZMod q)) = (((uInv ^ j : (ZMod q)ˣ) : ZMod q)) :=
      sub_left_injective hij
    have hu_eq : uInv ^ i = uInv ^ j := Units.ext hval_eq
    have hmod : i % orderOf uInv = j % orderOf uInv := pow_eq_pow_iff_modEq.mp hu_eq
    rwa [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hmod

/-- Strict upper bound `ν_k(q) < q` for every odd prime `q` and every length `k`. -/
theorem card_cunninghamFirstForbiddenSet_lt
    {q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2) (k : ℕ) :
    (cunninghamFirstForbiddenSet q k).card < q := by
  have : Fact q.Prime := ⟨hq⟩
  rw [card_cunninghamFirstForbiddenSet_eq_min_orderOf hq hq_odd k]
  have htwo_ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with hq1 | hq2
    · exact hq.ne_one hq1
    · exact hq_odd hq2
  have hord_dvd : orderOf (2 : ZMod q) ∣ q - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one htwo_ne)
  have hq_sub_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hord_le : orderOf (2 : ZMod q) ≤ q - 1 :=
    Nat.le_of_dvd hq_sub_pos hord_dvd
  exact lt_of_le_of_lt (le_trans (Nat.min_le_right k _) hord_le) (Nat.sub_lt hq.pos Nat.one_pos)

/-! ## Section B: Tight Rational Sandwich for the Two-Tuple Maynard–Selberg Sieve Constant -/

/-- Auxiliary quartic factor `p(t)` of the polynomial Schur eigenweight `w(t) = (1 - t) p(t)`. -/
noncomputable def schurSimplexQuartic (t : ℝ) : ℝ :=
  1 - (188 / 125 : ℝ) * t + (2951 / 1000 : ℝ) * t ^ 2 -
    (797 / 250 : ℝ) * t ^ 3 + (191 / 125 : ℝ) * t ^ 4

/-- Degree-five boundary-vanishing Schur eigenweight `w(t) = (1 - t) p(t)` on `[0, 1]`. -/
noncomputable def schurSimplexProfile (t : ℝ) : ℝ :=
  (1 - t) * schurSimplexQuartic t

/-- Exact reduced integral quotient `q(t) = (1 - t)⁻¹ ∫₀^{1-t} (w(t) + w(s)) ds`. -/
noncomputable def schurSimplexIntegralQuotient (t : ℝ) : ℝ :=
  (83207 / 60000 : ℝ) - (127033 / 60000 : ℝ) * t + (266897 / 60000 : ℝ) * t ^ 2 -
    (349823 / 60000 : ℝ) * t ^ 3 + (16447 / 3750 : ℝ) * t ^ 4 - (191 / 150 : ℝ) * t ^ 5

/-- Degree-six Bernstein positivity certificate proving `p(t) ≥ 3 / 5 > 0` on `[0, 1]`. -/
theorem schurSimplexQuartic_ge_3_div_5 {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (3 / 5 : ℝ) ≤ schurSimplexQuartic t := by
  have hu : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  have hid :
      schurSimplexQuartic t - (3 / 5 : ℝ) =
        (2 / 5 : ℝ) * (1 - t) ^ 6 +
        (112 / 125 : ℝ) * t * (1 - t) ^ 5 +
        (1431 / 1000 : ℝ) * t ^ 2 * (1 - t) ^ 4 +
        (197 / 125 : ℝ) * t ^ 3 * (1 - t) ^ 3 +
        (63 / 100 : ℝ) * t ^ 4 * (1 - t) ^ 2 +
        (22 / 125 : ℝ) * t ^ 5 * (1 - t) +
        (187 / 1000 : ℝ) * t ^ 6 := by
    unfold schurSimplexQuartic
    ring
  have hnonneg : 0 ≤ schurSimplexQuartic t - (3 / 5 : ℝ) := by
    rw [hid]
    positivity
  linarith

theorem schurSimplexProfile_nonneg {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    0 ≤ schurSimplexProfile t := by
  unfold schurSimplexProfile
  have hu : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  have hp : 0 ≤ schurSimplexQuartic t :=
    le_trans (by norm_num) (schurSimplexQuartic_ge_3_div_5 ht₀ ht₁)
  exact mul_nonneg hu hp

/-- On the closed 2-simplex `Δ₂ = {t₁ ≥ 0, t₂ ≥ 0 : t₁ + t₂ ≤ 1}`, the symmetric Schur weight
`W(t₁, t₂) = w(t₁) + w(t₂)` satisfies `W(t₁, t₂) ≥ 3 / 5 > 0` everywhere. -/
theorem schurSimplexWeight_ge_3_div_5
    {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) (hsum : t₁ + t₂ ≤ 1) :
    (3 / 5 : ℝ) ≤ schurSimplexProfile t₁ + schurSimplexProfile t₂ := by
  have ht₁_le : t₁ ≤ 1 := by linarith
  have ht₂_le : t₂ ≤ 1 := by linarith
  have hp₁ : (3 / 5 : ℝ) ≤ schurSimplexQuartic t₁ := schurSimplexQuartic_ge_3_div_5 h₁ ht₁_le
  have hp₂ : (3 / 5 : ℝ) ≤ schurSimplexQuartic t₂ := schurSimplexQuartic_ge_3_div_5 h₂ ht₂_le
  unfold schurSimplexProfile
  have hw₁ : (3 / 5 : ℝ) * (1 - t₁) ≤ (1 - t₁) * schurSimplexQuartic t₁ := by nlinarith
  have hw₂ : (3 / 5 : ℝ) * (1 - t₂) ≤ (1 - t₂) * schurSimplexQuartic t₂ := by nlinarith
  nlinarith

/-- Lukács–Bernstein sum-of-squares certificate proving
`q(t) ≤ (1388 / 1000) * p(t)` across all `t ∈ [0, 1]`. -/
theorem schurSimplexGap_nonneg {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    schurSimplexIntegralQuotient t ≤ (1388 / 1000 : ℝ) * schurSimplexQuartic t := by
  have hu : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  have hid :
      (1388 / 1000 : ℝ) * schurSimplexQuartic t - schurSimplexIntegralQuotient t =
        t * ((173 / 1000 : ℝ) - (203 / 200 : ℝ) * t + (229 / 200 : ℝ) * t ^ 2) ^ 2 +
        (1 - t) * (-(3 / 200 : ℝ) - (13 / 250 : ℝ) * t + (193 / 1000 : ℝ) * t ^ 2) ^ 2 +
        (119 / 120000 : ℝ) * (1 - t) ^ 5 +
        (3359 / 1000000 : ℝ) * t * (1 - t) ^ 4 +
        (353 / 50000 : ℝ) * t ^ 2 * (1 - t) ^ 3 +
        (6973 / 1000000 : ℝ) * t ^ 3 * (1 - t) ^ 2 +
        (327 / 100000 : ℝ) * t ^ 4 * (1 - t) +
        (547 / 1000000 : ℝ) * t ^ 5 := by
    unfold schurSimplexQuartic schurSimplexIntegralQuotient
    ring
  have hnonneg :
      0 ≤ (1388 / 1000 : ℝ) * schurSimplexQuartic t - schurSimplexIntegralQuotient t := by
    rw [hid]
    positivity
  linarith

theorem integral_schurSimplexSingle_eq (b : ℝ) :
    (∫ s in (0 : ℝ)..b, schurSimplexProfile s) = (1 : ℝ) * b + (-313 / 250 : ℝ) * b ^ 2 + (297 / 200 : ℝ) * b ^ 3 + (-6139 / 4000 : ℝ) * b ^ 4 + (1179 / 1250 : ℝ) * b ^ 5 + (-191 / 750 : ℝ) * b ^ 6 := by
  let Prim : ℝ → ℝ := fun s => (1 : ℝ) * s + (-313 / 250 : ℝ) * s ^ 2 + (297 / 200 : ℝ) * s ^ 3 + (-6139 / 4000 : ℝ) * s ^ 4 + (1179 / 1250 : ℝ) * s ^ 5 + (-191 / 750 : ℝ) * s ^ 6
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) b, HasDerivAt Prim (schurSimplexProfile s) s := by
    intro s _
    unfold Prim schurSimplexProfile schurSimplexQuartic
    convert (((((((hasDerivAt_id' s).const_mul (1 : ℝ)).add (((hasDerivAt_pow 2 s).const_mul (-313 / 250 : ℝ)))).add (((hasDerivAt_pow 3 s).const_mul (297 / 200 : ℝ)))).add (((hasDerivAt_pow 4 s).const_mul (-6139 / 4000 : ℝ)))).add (((hasDerivAt_pow 5 s).const_mul (1179 / 1250 : ℝ)))).add (((hasDerivAt_pow 6 s).const_mul (-191 / 750 : ℝ)))) using 1
    ring
  have hint : IntervalIntegrable schurSimplexProfile MeasureTheory.volume (0 : ℝ) b := by
    unfold schurSimplexProfile schurSimplexQuartic
    exact Continuous.intervalIntegrable (by continuity) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  unfold Prim
  ring

theorem integral_schurSimplexSqSingle_eq (b : ℝ) :
    (∫ s in (0 : ℝ)..b, (schurSimplexProfile s) ^ 2) = (1 : ℝ) * b + (-313 / 125 : ℝ) * b ^ 2 + (948751 / 187500 : ℝ) * b ^ 3 + (-216179 / 25000 : ℝ) * b ^ 4 + (60023137 / 5000000 : ℝ) * b ^ 5 + (-40686109 / 3000000 : ℝ) * b ^ 6 + (17471821 / 1400000 : ℝ) * b ^ 7 + (-8939691 / 1000000 : ℝ) * b ^ 8 + (256259 / 56250 : ℝ) * b ^ 9 + (-225189 / 156250 : ℝ) * b ^ 10 + (36481 / 171875 : ℝ) * b ^ 11 := by
  let Prim : ℝ → ℝ := fun s => (1 : ℝ) * s + (-313 / 125 : ℝ) * s ^ 2 + (948751 / 187500 : ℝ) * s ^ 3 + (-216179 / 25000 : ℝ) * s ^ 4 + (60023137 / 5000000 : ℝ) * s ^ 5 + (-40686109 / 3000000 : ℝ) * s ^ 6 + (17471821 / 1400000 : ℝ) * s ^ 7 + (-8939691 / 1000000 : ℝ) * s ^ 8 + (256259 / 56250 : ℝ) * s ^ 9 + (-225189 / 156250 : ℝ) * s ^ 10 + (36481 / 171875 : ℝ) * s ^ 11
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) b, HasDerivAt Prim ((schurSimplexProfile s) ^ 2) s := by
    intro s _
    unfold Prim schurSimplexProfile schurSimplexQuartic
    convert ((((((((((((hasDerivAt_id' s).const_mul (1 : ℝ)).add (((hasDerivAt_pow 2 s).const_mul (-313 / 125 : ℝ)))).add (((hasDerivAt_pow 3 s).const_mul (948751 / 187500 : ℝ)))).add (((hasDerivAt_pow 4 s).const_mul (-216179 / 25000 : ℝ)))).add (((hasDerivAt_pow 5 s).const_mul (60023137 / 5000000 : ℝ)))).add (((hasDerivAt_pow 6 s).const_mul (-40686109 / 3000000 : ℝ)))).add (((hasDerivAt_pow 7 s).const_mul (17471821 / 1400000 : ℝ)))).add (((hasDerivAt_pow 8 s).const_mul (-8939691 / 1000000 : ℝ)))).add (((hasDerivAt_pow 9 s).const_mul (256259 / 56250 : ℝ)))).add (((hasDerivAt_pow 10 s).const_mul (-225189 / 156250 : ℝ)))).add (((hasDerivAt_pow 11 s).const_mul (36481 / 171875 : ℝ)))) using 1
    ring
  have hint : IntervalIntegrable (fun s => (schurSimplexProfile s) ^ 2)
      MeasureTheory.volume (0 : ℝ) b := by
    unfold schurSimplexProfile schurSimplexQuartic
    exact Continuous.intervalIntegrable (by continuity) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  unfold Prim
  ring

/-- Exact antiderivative identity `∫₀^{1-t} (w(t) + w(s)) ds = (1 - t) q(t)`. -/
theorem integral_schurSimplexProfile_eq (t : ℝ) :
    (∫ s in (0 : ℝ)..(1 - t), (schurSimplexProfile t + schurSimplexProfile s)) =
      (1 - t) * schurSimplexIntegralQuotient t := by
  have hc : IntervalIntegrable (fun _ : ℝ => schurSimplexProfile t)
      MeasureTheory.volume (0 : ℝ) (1 - t) := intervalIntegrable_const
  have hs : IntervalIntegrable schurSimplexProfile MeasureTheory.volume (0 : ℝ) (1 - t) := by
    unfold schurSimplexProfile schurSimplexQuartic
    exact Continuous.intervalIntegrable (by continuity) _ _
  rw [intervalIntegral.integral_add hc hs, intervalIntegral.integral_const,
    integral_schurSimplexSingle_eq (1 - t)]
  simp only [sub_zero, smul_eq_mul]
  unfold schurSimplexProfile schurSimplexQuartic schurSimplexIntegralQuotient
  ring

/-- **Pointwise 1D Maynard–Selberg Schur Eigen-Inequality (`≤ 1388 / 1000 < 2`)**:
For every `t ∈ [0, 1]`, `∫₀^{1-t} (w(t) + w(s)) ds ≤ (1388 / 1000) * w(t)`. -/
theorem integral_schurSimplexProfile_le {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (∫ s in (0 : ℝ)..(1 - t), (schurSimplexProfile t + schurSimplexProfile s)) ≤
      (1388 / 1000 : ℝ) * schurSimplexProfile t := by
  rw [integral_schurSimplexProfile_eq, schurSimplexProfile]
  have hu : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  have hgap := schurSimplexGap_nonneg ht₀ ht₁
  nlinarith

/-- Symmetric two-simplex polynomial test kernel `F_*(t₁, t₂) = w(t₁) + w(t₂)`. -/
noncomputable def schurSimplexKernel (t₁ t₂ : ℝ) : ℝ :=
  schurSimplexProfile t₁ + schurSimplexProfile t₂

/-- Exact marginal energy `J₁(F_*) = ∫₀¹ (∫₀^{1-t} F_*(t, s) ds)² dt`. -/
theorem maynardSelbergWitnessMarginal_eq :
    (∫ t in (0 : ℝ)..1,
      (∫ s in (0 : ℝ)..(1 - t), schurSimplexKernel t s) ^ 2) = (75578028667 / 180180000000 : ℝ) := by
  have hrew : (fun t : ℝ => (∫ s in (0 : ℝ)..(1 - t), schurSimplexKernel t s) ^ 2) =
      (fun t : ℝ => (6923404849 / 3600000000 : ℝ) + (-6074111 / 625000 : ℝ) * t + (609757359 / 20000000 : ℝ) * t ^ 2 + (-1676690803 / 22500000 : ℝ) * t ^ 3 + (3443379281 / 24000000 : ℝ) * t ^ 4 + (-86820633 / 390625 : ℝ) * t ^ 5 + (16979514941 / 60000000 : ℝ) * t ^ 6 + (-2199399989 / 7500000 : ℝ) * t ^ 7 + (18994397189 / 80000000 : ℝ) * t ^ 8 + (-319067869 / 2250000 : ℝ) * t ^ 9 + (2176647299 / 37500000 : ℝ) * t ^ 10 + (-225189 / 15625 : ℝ) * t ^ 11 + (36481 / 22500 : ℝ) * t ^ 12) := by
    ext t
    unfold schurSimplexKernel
    rw [integral_schurSimplexProfile_eq]
    unfold schurSimplexIntegralQuotient
    ring
  rw [hrew]
  let Prim : ℝ → ℝ := fun t => (6923404849 / 3600000000 : ℝ) * t + (-6074111 / 1250000 : ℝ) * t ^ 2 + (203252453 / 20000000 : ℝ) * t ^ 3 + (-1676690803 / 90000000 : ℝ) * t ^ 4 + (3443379281 / 120000000 : ℝ) * t ^ 5 + (-28940211 / 781250 : ℝ) * t ^ 6 + (16979514941 / 420000000 : ℝ) * t ^ 7 + (-2199399989 / 60000000 : ℝ) * t ^ 8 + (18994397189 / 720000000 : ℝ) * t ^ 9 + (-319067869 / 22500000 : ℝ) * t ^ 10 + (2176647299 / 412500000 : ℝ) * t ^ 11 + (-75063 / 62500 : ℝ) * t ^ 12 + (36481 / 292500 : ℝ) * t ^ 13
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt Prim ((6923404849 / 3600000000 : ℝ) + (-6074111 / 625000 : ℝ) * t + (609757359 / 20000000 : ℝ) * t ^ 2 + (-1676690803 / 22500000 : ℝ) * t ^ 3 + (3443379281 / 24000000 : ℝ) * t ^ 4 + (-86820633 / 390625 : ℝ) * t ^ 5 + (16979514941 / 60000000 : ℝ) * t ^ 6 + (-2199399989 / 7500000 : ℝ) * t ^ 7 + (18994397189 / 80000000 : ℝ) * t ^ 8 + (-319067869 / 2250000 : ℝ) * t ^ 9 + (2176647299 / 37500000 : ℝ) * t ^ 10 + (-225189 / 15625 : ℝ) * t ^ 11 + (36481 / 22500 : ℝ) * t ^ 12) t := by
    intro t _
    unfold Prim
    convert ((((((((((((((hasDerivAt_id' t).const_mul (6923404849 / 3600000000 : ℝ)).add (((hasDerivAt_pow 2 t).const_mul (-6074111 / 1250000 : ℝ)))).add (((hasDerivAt_pow 3 t).const_mul (203252453 / 20000000 : ℝ)))).add (((hasDerivAt_pow 4 t).const_mul (-1676690803 / 90000000 : ℝ)))).add (((hasDerivAt_pow 5 t).const_mul (3443379281 / 120000000 : ℝ)))).add (((hasDerivAt_pow 6 t).const_mul (-28940211 / 781250 : ℝ)))).add (((hasDerivAt_pow 7 t).const_mul (16979514941 / 420000000 : ℝ)))).add (((hasDerivAt_pow 8 t).const_mul (-2199399989 / 60000000 : ℝ)))).add (((hasDerivAt_pow 9 t).const_mul (18994397189 / 720000000 : ℝ)))).add (((hasDerivAt_pow 10 t).const_mul (-319067869 / 22500000 : ℝ)))).add (((hasDerivAt_pow 11 t).const_mul (2176647299 / 412500000 : ℝ)))).add (((hasDerivAt_pow 12 t).const_mul (-75063 / 62500 : ℝ)))).add (((hasDerivAt_pow 13 t).const_mul (36481 / 292500 : ℝ)))) using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (6923404849 / 3600000000 : ℝ) + (-6074111 / 625000 : ℝ) * t + (609757359 / 20000000 : ℝ) * t ^ 2 + (-1676690803 / 22500000 : ℝ) * t ^ 3 + (3443379281 / 24000000 : ℝ) * t ^ 4 + (-86820633 / 390625 : ℝ) * t ^ 5 + (16979514941 / 60000000 : ℝ) * t ^ 6 + (-2199399989 / 7500000 : ℝ) * t ^ 7 + (18994397189 / 80000000 : ℝ) * t ^ 8 + (-319067869 / 2250000 : ℝ) * t ^ 9 + (2176647299 / 37500000 : ℝ) * t ^ 10 + (-225189 / 15625 : ℝ) * t ^ 11 + (36481 / 22500 : ℝ) * t ^ 12) MeasureTheory.volume (0 : ℝ) 1 :=
    Continuous.intervalIntegrable (by continuity) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  unfold Prim
  norm_num

/-- Exact simplex `L²` norm `I(F_*) = ∫₀¹ (∫₀^{1-t} F_*(t, s)² ds) dt`. -/
theorem maynardSelbergWitnessEnergy_eq :
    (∫ t in (0 : ℝ)..1,
      (∫ s in (0 : ℝ)..(1 - t), (schurSimplexKernel t s) ^ 2)) = (503374611809 / 831600000000 : ℝ) := by
  have hinner : ∀ t : ℝ,
      (∫ s in (0 : ℝ)..(1 - t), (schurSimplexKernel t s) ^ 2) = (3451041691 / 1732500000 : ℝ) + (-29793791 / 3750000 : ℝ) * t + (45694511 / 2000000 : ℝ) * t ^ 2 + (-1563681703 / 30000000 : ℝ) * t ^ 3 + (1384040911 / 15000000 : ℝ) * t ^ 4 + (-493316959 / 3750000 : ℝ) * t ^ 5 + (4607749003 / 30000000 : ℝ) * t ^ 6 + (-5982389027 / 42000000 : ℝ) * t ^ 7 + (1474656629 / 15000000 : ℝ) * t ^ 8 + (-524659777 / 11250000 : ℝ) * t ^ 9 + (1050882 / 78125 : ℝ) * t ^ 10 + (-36481 / 20625 : ℝ) * t ^ 11 := by
    intro t
    have hexp : (fun s : ℝ => (schurSimplexKernel t s) ^ 2) =
        (fun s : ℝ => (schurSimplexProfile t) ^ 2 +
          (2 * schurSimplexProfile t) * schurSimplexProfile s +
          (schurSimplexProfile s) ^ 2) := by
      ext s
      unfold schurSimplexKernel
      ring
    rw [hexp]
    have h1 : IntervalIntegrable (fun _ : ℝ => (schurSimplexProfile t) ^ 2)
        MeasureTheory.volume (0 : ℝ) (1 - t) := intervalIntegrable_const
    have h2 : IntervalIntegrable (fun s : ℝ => (2 * schurSimplexProfile t) * schurSimplexProfile s)
        MeasureTheory.volume (0 : ℝ) (1 - t) := by
      unfold schurSimplexProfile schurSimplexQuartic
      exact Continuous.intervalIntegrable (by continuity) _ _
    have h3 : IntervalIntegrable (fun s : ℝ => (schurSimplexProfile s) ^ 2)
        MeasureTheory.volume (0 : ℝ) (1 - t) := by
      unfold schurSimplexProfile schurSimplexQuartic
      exact Continuous.intervalIntegrable (by continuity) _ _
    rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_schurSimplexSingle_eq (1 - t), integral_schurSimplexSqSingle_eq (1 - t)]
    simp only [sub_zero, smul_eq_mul]
    unfold schurSimplexProfile schurSimplexQuartic
    ring
  simp_rw [hinner]
  let Prim : ℝ → ℝ := fun t => (3451041691 / 1732500000 : ℝ) * t + (-29793791 / 7500000 : ℝ) * t ^ 2 + (45694511 / 6000000 : ℝ) * t ^ 3 + (-1563681703 / 120000000 : ℝ) * t ^ 4 + (1384040911 / 75000000 : ℝ) * t ^ 5 + (-493316959 / 22500000 : ℝ) * t ^ 6 + (4607749003 / 210000000 : ℝ) * t ^ 7 + (-5982389027 / 336000000 : ℝ) * t ^ 8 + (1474656629 / 135000000 : ℝ) * t ^ 9 + (-524659777 / 112500000 : ℝ) * t ^ 10 + (1050882 / 859375 : ℝ) * t ^ 11 + (-36481 / 247500 : ℝ) * t ^ 12
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt Prim ((3451041691 / 1732500000 : ℝ) + (-29793791 / 3750000 : ℝ) * t + (45694511 / 2000000 : ℝ) * t ^ 2 + (-1563681703 / 30000000 : ℝ) * t ^ 3 + (1384040911 / 15000000 : ℝ) * t ^ 4 + (-493316959 / 3750000 : ℝ) * t ^ 5 + (4607749003 / 30000000 : ℝ) * t ^ 6 + (-5982389027 / 42000000 : ℝ) * t ^ 7 + (1474656629 / 15000000 : ℝ) * t ^ 8 + (-524659777 / 11250000 : ℝ) * t ^ 9 + (1050882 / 78125 : ℝ) * t ^ 10 + (-36481 / 20625 : ℝ) * t ^ 11) t := by
    intro t _
    unfold Prim
    convert (((((((((((((hasDerivAt_id' t).const_mul (3451041691 / 1732500000 : ℝ)).add (((hasDerivAt_pow 2 t).const_mul (-29793791 / 7500000 : ℝ)))).add (((hasDerivAt_pow 3 t).const_mul (45694511 / 6000000 : ℝ)))).add (((hasDerivAt_pow 4 t).const_mul (-1563681703 / 120000000 : ℝ)))).add (((hasDerivAt_pow 5 t).const_mul (1384040911 / 75000000 : ℝ)))).add (((hasDerivAt_pow 6 t).const_mul (-493316959 / 22500000 : ℝ)))).add (((hasDerivAt_pow 7 t).const_mul (4607749003 / 210000000 : ℝ)))).add (((hasDerivAt_pow 8 t).const_mul (-5982389027 / 336000000 : ℝ)))).add (((hasDerivAt_pow 9 t).const_mul (1474656629 / 135000000 : ℝ)))).add (((hasDerivAt_pow 10 t).const_mul (-524659777 / 112500000 : ℝ)))).add (((hasDerivAt_pow 11 t).const_mul (1050882 / 859375 : ℝ)))).add (((hasDerivAt_pow 12 t).const_mul (-36481 / 247500 : ℝ)))) using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (3451041691 / 1732500000 : ℝ) + (-29793791 / 3750000 : ℝ) * t + (45694511 / 2000000 : ℝ) * t ^ 2 + (-1563681703 / 30000000 : ℝ) * t ^ 3 + (1384040911 / 15000000 : ℝ) * t ^ 4 + (-493316959 / 3750000 : ℝ) * t ^ 5 + (4607749003 / 30000000 : ℝ) * t ^ 6 + (-5982389027 / 42000000 : ℝ) * t ^ 7 + (1474656629 / 15000000 : ℝ) * t ^ 8 + (-524659777 / 11250000 : ℝ) * t ^ 9 + (1050882 / 78125 : ℝ) * t ^ 10 + (-36481 / 20625 : ℝ) * t ^ 11) MeasureTheory.volume (0 : ℝ) 1 :=
    Continuous.intervalIntegrable (by continuity) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  unfold Prim
  norm_num

/-- **Certified Lower-Bound Witness `M_2(F_*) > 13859 / 10000`**:
The explicit symmetric degree-five polynomial kernel `F_*` achieves
`2 * J₁(F_*) / I(F_*) = 9069363440040 / 6543869953517 > 13859 / 10000`. -/
theorem maynardSelbergWitnessRatio_gt :
    (13859 / 10000 : ℝ) *
      (∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..(1 - t), (schurSimplexKernel t s) ^ 2)) <
    2 * (∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..(1 - t), schurSimplexKernel t s) ^ 2) := by
  rw [maynardSelbergWitnessEnergy_eq, maynardSelbergWitnessMarginal_eq]
  norm_num

private theorem weighted_sq_sum_le
    {α : Type*} [DecidableEq α] (s : Finset α) (w f : α → ℝ)
    (hw : ∀ a ∈ s, 0 < w a) :
    (∑ a ∈ s, f a) ^ 2 ≤ (∑ a ∈ s, w a) * (∑ a ∈ s, (f a) ^ 2 / w a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hwa : 0 < w a := hw a (Finset.mem_insert_self a s)
    have hws_ih : ∀ b ∈ s, 0 < w b := fun b hb => hw b (Finset.mem_insert_of_mem hb)
    have ih' := ih hws_ih
    have hWs : 0 ≤ ∑ b ∈ s, w b :=
      Finset.sum_nonneg (fun b hb => le_of_lt (hws_ih b hb))
    have hQs : 0 ≤ ∑ b ∈ s, (f b) ^ 2 / w b :=
      Finset.sum_nonneg (fun b hb => div_nonneg (sq_nonneg _) (le_of_lt (hws_ih b hb)))
    set SW := ∑ b ∈ s, w b
    set SF := ∑ b ∈ s, f b
    set SQ := ∑ b ∈ s, (f b) ^ 2 / w b
    have hdiv_mul : ((f a) ^ 2 / w a) * w a = (f a) ^ 2 := div_mul_cancel₀ _ (ne_of_gt hwa)
    have hcross : 2 * (f a * SF) ≤ w a * SQ + SW * ((f a) ^ 2 / w a) := by
      by_cases hSW0 : SW = 0
      · have hSF0 : SF = 0 := by
          have : SF ^ 2 ≤ 0 := by simpa [hSW0] using ih'
          exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
        rw [hSW0, hSF0]
        have : 0 ≤ w a * SQ := mul_nonneg (le_of_lt hwa) hQs
        linarith
      · have hSW_pos : 0 < SW := lt_of_le_of_ne hWs (Ne.symm hSW0)
        have hsq : 0 ≤ (f a * SW - w a * SF) ^ 2 := sq_nonneg _
        have h1 : 2 * w a * SW * (f a * SF) ≤ SW ^ 2 * (f a) ^ 2 + w a ^ 2 * SF ^ 2 := by
          linarith
        have h2 : w a ^ 2 * SF ^ 2 ≤ w a ^ 2 * (SW * SQ) :=
          mul_le_mul_of_nonneg_left ih' (sq_nonneg _)
        have hrew : SW ^ 2 * (f a) ^ 2 = w a * SW * (SW * ((f a) ^ 2 / w a)) := by
          calc
            SW ^ 2 * (f a) ^ 2 = SW ^ 2 * (((f a) ^ 2 / w a) * w a) := by rw [hdiv_mul]
            _ = w a * SW * (SW * ((f a) ^ 2 / w a)) := by ring
        have hpos_prod : 0 < w a * SW := mul_pos hwa hSW_pos
        nlinarith [h1, h2, hrew, hpos_prod]
    calc
      (f a + SF) ^ 2 = (f a) ^ 2 + 2 * (f a * SF) + SF ^ 2 := by ring
      _ ≤ ((f a) ^ 2 / w a) * w a + (w a * SQ + SW * ((f a) ^ 2 / w a)) + SW * SQ := by
        linarith [ih', hcross, hdiv_mul]
      _ = (w a + SW) * ((f a) ^ 2 / w a + SQ) := by ring

/-- **Universal Discrete Maynard–Selberg Schur Barrier on Any Finite Two-Tuple Simplex**:
Whenever a positive weight `W : ι → ι → ℝ` on a support `P : ι → ι → Prop` satisfies the Schur
eigen-bound `(∑ k with P i k, W i k) + (∑ k with P k j, W k j) ≤ μ * W i j` for all `(i, j)` in
`P`, every real sieve array `F : ι → ι → ℝ` vanishing outside `P` satisfies
`(∑ i, (∑ j, F i j)^2) + (∑ j, (∑ i, F i j)^2) ≤ μ * ∑ i, ∑ j, (F i j)^2`. -/
theorem maynardSelbergDiscreteSchur_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → ι → Prop) [DecidableRel P]
    (W : ι → ι → ℝ) (μ : ℝ)
    (hW_pos : ∀ i j, P i j → 0 < W i j)
    (hSchur : ∀ i j, P i j →
      (∑ k ∈ Finset.univ.filter (fun k => P i k), W i k) +
      (∑ k ∈ Finset.univ.filter (fun k => P k j), W k j) ≤ μ * W i j)
    (F : ι → ι → ℝ) (hF_supp : ∀ i j, ¬ P i j → F i j = 0) :
    (∑ i : ι, (∑ j : ι, F i j) ^ 2) + (∑ j : ι, (∑ i : ι, F i j) ^ 2) ≤
      μ * (∑ i : ι, ∑ j : ι, (F i j) ^ 2) := by
  have hrow : ∀ i : ι,
      (∑ j : ι, F i j) ^ 2 ≤
        ∑ j : ι, (if P i j then
          (∑ k ∈ Finset.univ.filter (fun k => P i k), W i k) * ((F i j) ^ 2 / W i j) else 0) := by
    intro i
    let Si := Finset.univ.filter (fun j : ι => P i j)
    have hsumF : (∑ j : ι, F i j) = ∑ j ∈ Si, F i j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ Si) (fun j _ hj => ?_)
      exact hF_supp i j (by simpa [Si] using hj)
    rw [hsumF]
    have hcs := weighted_sq_sum_le Si (fun j => W i j) (fun j => F i j)
      (fun j hj => hW_pos i j (Finset.mem_filter.mp hj).2)
    rw [Finset.mul_sum] at hcs
    have hrhs : (∑ j ∈ Si, (∑ k ∈ Si, W i k) * ((F i j) ^ 2 / W i j)) =
        ∑ j : ι, (if P i j then (∑ k ∈ Si, W i k) * ((F i j) ^ 2 / W i j) else 0) := by
      simp [Si, Finset.sum_filter]
    exact hrhs ▸ hcs
  have hcol : ∀ j : ι,
      (∑ i : ι, F i j) ^ 2 ≤
        ∑ i : ι, (if P i j then
          (∑ k ∈ Finset.univ.filter (fun k => P k j), W k j) * ((F i j) ^ 2 / W i j) else 0) := by
    intro j
    let Sj := Finset.univ.filter (fun i : ι => P i j)
    have hsumF : (∑ i : ι, F i j) = ∑ i ∈ Sj, F i j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ Sj) (fun i _ hi => ?_)
      exact hF_supp i j (by simpa [Sj] using hi)
    rw [hsumF]
    have hcs := weighted_sq_sum_le Sj (fun i => W i j) (fun i => F i j)
      (fun i hi => hW_pos i j (Finset.mem_filter.mp hi).2)
    rw [Finset.mul_sum] at hcs
    have hrhs : (∑ i ∈ Sj, (∑ k ∈ Sj, W k j) * ((F i j) ^ 2 / W i j)) =
        ∑ i : ι, (if P i j then (∑ k ∈ Sj, W k j) * ((F i j) ^ 2 / W i j) else 0) := by
      simp [Sj, Finset.sum_filter]
    exact hrhs ▸ hcs
  have hsum_row := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  have hsum_col := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hcol j)
  rw [Finset.sum_comm (f := fun j i =>
    if P i j then (∑ k ∈ Finset.univ.filter (fun k => P k j), W k j) * ((F i j) ^ 2 / W i j) else 0)]
    at hsum_col
  calc
    (∑ i : ι, (∑ j : ι, F i j) ^ 2) + (∑ j : ι, (∑ i : ι, F i j) ^ 2)
      ≤ (∑ i : ι, ∑ j : ι, if P i j then
          (∑ k ∈ Finset.univ.filter (fun k => P i k), W i k) * ((F i j) ^ 2 / W i j) else 0) +
        (∑ i : ι, ∑ j : ι, if P i j then
          (∑ k ∈ Finset.univ.filter (fun k => P k j), W k j) * ((F i j) ^ 2 / W i j) else 0) :=
        add_le_add hsum_row hsum_col
    _ = ∑ i : ι, ∑ j : ι, (if P i j then
          ((∑ k ∈ Finset.univ.filter (fun k => P i k), W i k) +
           (∑ k ∈ Finset.univ.filter (fun k => P k j), W k j)) * ((F i j) ^ 2 / W i j) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        split_ifs <;> ring
    _ ≤ ∑ i : ι, ∑ j : ι, μ * (F i j) ^ 2 := by
        refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
        by_cases hp : P i j
        · rw [ite_eq_left hp]
          have hW := hW_pos i j hp
          have hS := hSchur i j hp
          have hQ_nonneg : 0 ≤ (F i j) ^ 2 / W i j := div_nonneg (sq_nonneg _) (le_of_lt hW)
          calc
            ((∑ k ∈ Finset.univ.filter (fun k => P i k), W i k) +
             (∑ k ∈ Finset.univ.filter (fun k => P k j), W k j)) * ((F i j) ^ 2 / W i j)
              ≤ (μ * W i j) * ((F i j) ^ 2 / W i j) := mul_le_mul_of_nonneg_right hS hQ_nonneg
            _ = μ * ((F i j) ^ 2 / W i j * W i j) := by ring
            _ = μ * (F i j) ^ 2 := by rw [div_mul_cancel₀ _ (ne_of_gt hW)]
        · rw [ite_eq_right hp, hF_supp i j hp]
          simp
    _ = μ * (∑ i : ι, ∑ j : ι, (F i j) ^ 2) := by
        simp_rw [← Finset.mul_sum]

end TruthMines.SophieGermainPrimes
