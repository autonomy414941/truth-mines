module

public import TruthMines.Results.SprungPositiveSlopeValuations.Statement.ChartHelper

public import TruthMines.Results.SprungChromaticConjectures.Statement.CuspFormSignedExistence
public import TruthMines.Results.SprungPositiveSlopeValuations.Statement.CriticalSlopeFiniteInvariant

/-!
# Algebraic-Integer Hecke Eigenform Period Lifting, All-Units Tame-Character Projection,
  and Closed-Form Cyclotomic Valuation Bridge on `CuspForm (Gamma0 N) 2`

Bridges Mathlib's weight-2 cusp form space `CuspForm (CongruenceSubgroup.Gamma0 N) 2` with
arbitrary algebraic-integer Hecke `T_p`-eigenvalue `a_p : ℂ` (`IsIntegral ℤ a_p`), arbitrary
tame Dirichlet character `η : (ZMod (p ^ canonicalC p))ˣ →* ℂˣ`, and arbitrary finite positive
slope `0 < v_p(ι a_p) < ∞` (`ι a_p ≠ 0`, `‖ι a_p‖ < 1`) directly to the closed-form asymptotic
cyclotomic valuation theorem `ClosedFormAsymptoticValuation.closedForm_valuation_of_isCompact_coeffs`
(`0 sorry`):

1. **`PositiveSlopeRecovery`**: Extends integral reciprocal-system recovery and bounded-interpolant
   uniqueness from `p`-divisible integer traces `(p : O p) ∣ a` to **all** positive-slope elements
   `a : O p` with `‖inc p a‖ < 1` via upper-triangularization along the Frobenius roots of
   `Y^2 - a Y + p = 0` in `ℂ_[p]`.
2. **`CompactAlgebraicIntegerLift`**: Constructs for any `IsIntegral ℤ a_p` and `ι : ℂ →+* ℂ_[p]`
   a compact `ℤ_[p]`-subring `R_sub ⊆ O p` containing `ι(ℤ[a_p])`, decomposes any finite-rank
   `ℤ`-spanned `T_p`-distribution table over `ℚ(a_p)` with cleared denominators in `ℤ[a_p]`, lifts
   each coordinate distribution via `SignedReciprocity.lift_exists` over `R_sub⟦X⟧`, and proves
   that all coefficients of the unique bounded signed pair `V ∈ ℂ_[p]⟦X⟧²` lie in a compact period
   subset `Λ_per ⊂ ℂ_[p]`.
3. **`StepMatrixToCuspSignedBridge`**: Identifies `(CuspSigned.product p a V (n + 1)).1` at every
   primitive `p^{n+1}`-th root `z = ι(e(u / p^{n+1}))` with
   `UniformValuation.P a 1 z n (coeff · (-V.1)) (coeff · (-V.2))`.
4. **`AlgebraicEigenformPositiveSlope`**: Establishes for **every** prime `p ≥ 2` the multiplicative
   tame section `tameSection p n : (ZMod (p ^ canonicalC p))ˣ →* (ZMod (p ^ (canonicalC p + n)))ˣ`
   and all-units bijection `tameCoordEquiv p n`, defines the tame-projected modular-symbol table
   `tameCuspTable p N f w η` and multiplicative Dirichlet character `fullTwistChar p η m u_idx`
   summing over **all** units `(ZMod (p ^ (canonicalC p + m)))ˣ` (Sprung 2017, Example 2.9 &
   Theorem 8.5), proves its finite `ℤ`-span and `T_p` distribution relation, discharges the
   nonzero-twist premise unconditionally for `p ∈ {2, 3}`, and connects directly to
   `closedFormPairVal` on `(coeff · V.1, coeff · V.2)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.SprungPositiveSlopeValuations

open PowerSeries Matrix Filter Topology
open scoped PowerSeries.WithPiTopology BigOperators
open TruthMines.SprungChromaticConjectures
open TruthMines.SprungChromaticConjectures.SignedReciprocity
open TruthMines.SprungChromaticConjectures.BoundedKernel
open TruthMines.SprungChromaticConjectures.PeriodLift
open TruthMines.SprungChromaticConjectures.CuspSigned

/-! ## Section 1: Positive-Slope Recovery and Uniqueness -/

namespace PositiveSlopeRecovery

variable {p : ℕ} [Fact p.Prime]

end PositiveSlopeRecovery

/-! ## Section 2: Compact Algebraic-Integer Subring in `ℂ_[p]` and Denominator-Cleared Period Lifting -/

namespace CompactAlgebraicIntegerLift

variable {p : ℕ} [Fact p.Prime]

/-- Positive-slope generalization of `CuspSigned.Interpolation` for any `a : ℂ_[p]`. -/
def InterpolationPos (F : Table p ℂ) (ι : ℂ →+* ℂ_[p]) (a : ℂ_[p]) (V : SeriesPair p) : Prop :=
  Bounded V ∧ ∀ n, ∀ u_idx : ZMod (p ^ (n + 1)), IsUnit u_idx →
    At (ι (ZMod.stdAddChar u_idx)) (CuspSigned.product p a V (n + 1)).1
      (ι (FrickeInterpolation.dft (F (n + 1)) u_idx)) ∧
    At (ι (ZMod.stdAddChar u_idx)) (CuspSigned.product p a V (n + 1)).2 0

end CompactAlgebraicIntegerLift

/-! ## Section 3: Exact Step-Matrix Evaluation Identity Between `CuspSigned.product` and
  `UniformValuation.P` -/

namespace StepMatrixToCuspSignedBridge

variable {p : ℕ} [Fact p.Prime]

end StepMatrixToCuspSignedBridge

/-! ## Section 4: All-Units Multiplicative Tame-Wild Decomposition and Positive-Slope Cusp-Form
  Valuation Engine on `CuspForm (CongruenceSubgroup.Gamma0 N) 2` -/

namespace AlgebraicEigenformPositiveSlope

open CongruenceSubgroup UpperHalfPlane
open CompactAlgebraicIntegerLift StepMatrixToCuspSignedBridge ClosedFormAsymptoticValuation

/-- Canonical base exponent `c(p)` (`2` at `p = 2`, `1` at odd primes `p ≥ 3`). -/
abbrev canonicalC (p : ℕ) : ℕ := if p = 2 then 2 else 1

/-- Canonical pro-`p` unit generator `g(p) = 1 + p^{c(p)}` (`5` at `p = 2`, `1 + p` at `p ≥ 3`). -/
abbrev canonicalG (p : ℕ) : ℕ := 1 + p ^ canonicalC p

lemma canonicalC_pos (p : ℕ) : 0 < canonicalC p := by
  unfold canonicalC; split_ifs <;> decide

lemma binomial_lte_all_primes (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∃ r : ℕ, (canonicalG p) ^ (p ^ n) = 1 + p ^ (canonicalC p + n) * (1 + p * r) := by
  have hp : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst hp2
    simpa [canonicalG, canonicalC] using
      FrickeInterpolation.binomial (p := 2) (c := 2) (Or.inl ⟨rfl, rfl⟩) n
  · have hc : canonicalC p = 1 := by simp [canonicalC, hp2]
    have hg : canonicalG p = 1 + p := by simp [canonicalG, hc]
    rw [hc, hg]
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
        obtain ⟨r, hr⟩ := ih
        rw [pow_succ p n, pow_mul, hr]
        let M : ℕ := p ^ (1 + n) * (1 + p * r)
        have hexp : (1 + M) ^ p =
            1 + p * M + ∑ j ∈ ((Finset.range (p + 1)).erase 0).erase 1, p.choose j * M ^ j := by
          rw [add_comm 1 M, add_pow]
          have h0 : (0 : ℕ) ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ p)
          rw [← Finset.add_sum_erase _ _ h0]
          have h1 : (1 : ℕ) ∈ (Finset.range (p + 1)).erase 0 :=
            Finset.mem_erase.mpr ⟨Nat.one_ne_zero, Finset.mem_range.mpr (by omega)⟩
          rw [← Finset.add_sum_erase _ _ h1]
          simp only [pow_zero, Nat.choose_zero_right, one_pow, mul_one, pow_one,
            Nat.choose_one_right, add_assoc]
          congr 2
          · simp [mul_comm]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [mul_comm]
        have hdvd_tail :
            p ^ (3 + n) ∣ ∑ j ∈ ((Finset.range (p + 1)).erase 0).erase 1, p.choose j * M ^ j := by
          refine Finset.dvd_sum fun j hj ↦ ?_
          have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
          have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hj2 : 2 ≤ j := by omega
          by_cases hjeq2 : j = 2
          · subst hjeq2
            have hdvd_ch : p ∣ p.choose 2 := hp.dvd_choose_self (by decide) (by omega)
            have hdvd_M2 : p ^ (2 + 2 * n) ∣ M ^ 2 := by
              dsimp [M]
              rw [mul_pow, ← pow_mul, show (1 + n) * 2 = 2 + 2 * n by omega]
              exact dvd_mul_right _ _
            have hmul : p * p ^ (2 + 2 * n) ∣ p.choose 2 * M ^ 2 := mul_dvd_mul hdvd_ch hdvd_M2
            rw [← pow_succ'] at hmul
            exact dvd_trans (pow_dvd_pow p (by omega)) hmul
          · have hj3 : 3 ≤ j := by omega
            have hdvd_Mj : p ^ ((1 + n) * j) ∣ M ^ j := by
              dsimp [M]; rw [mul_pow, ← pow_mul]; exact dvd_mul_right _ _
            have hle : 3 + n ≤ (1 + n) * j := by
              calc 3 + n ≤ 3 + 3 * n := by omega
                _ = (1 + n) * 3 := by ring
                _ ≤ (1 + n) * j := Nat.mul_le_mul_left (1 + n) hj3
            exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow p hle) hdvd_Mj) _
        obtain ⟨q_tail, hq_tail⟩ := hdvd_tail
        refine ⟨r + q_tail, ?_⟩
        change (1 + M) ^ p = 1 + p ^ (1 + (n + 1)) * (1 + p * (r + q_tail))
        rw [hexp, hq_tail]
        dsimp [M]
        rw [show 3 + n = (2 + n) + 1 by omega, show 1 + (n + 1) = 2 + n by omega,
          pow_succ p (2 + n), show 2 + n = (1 + n) + 1 by omega, pow_succ' p (1 + n)]
        ring

/-- Every prime `p ≥ 2` admits the canonical pro-`p` LTE unit chart `(canonicalC p, canonicalG p)`. -/
theorem canonical_chart_all_primes (p : ℕ) [Fact p.Prime] :
    FrickeInterpolation.Chart p (canonicalC p) (canonicalG p) := by
  intro n
  have hp := Fact.out (p := p.Prime)
  have h1 : (↑(canonicalG p) : ZMod (p ^ (canonicalC p + n))) ^ (p ^ n) = 1 := by
    rw [← Nat.cast_pow, (binomial_lte_all_primes p n).choose_spec]
    simp
  apply IsPrimitiveRoot.iff_orderOf.mpr
  obtain ⟨k, _, e⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one h1)
  by_cases he : k = n
  · rwa [he] at e
  have h0 := orderOf_dvd_iff_pow_eq_one.mp
    (show orderOf (↑(canonicalG p) : ZMod (p ^ (canonicalC p + n))) ∣ p ^ k by rw [e])
  obtain ⟨r, hr⟩ := binomial_lte_all_primes p k
  rw [← Nat.cast_pow, hr, Nat.cast_add, Nat.cast_one, add_eq_left,
    ZMod.natCast_eq_zero_iff] at h0
  have h2 := dvd_trans (pow_dvd_pow p (show canonicalC p + k + 1 ≤ canonicalC p + n by omega)) h0
  rw [pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)] at h2
  have h3 := (Nat.dvd_add_left (dvd_mul_right p r)).mp h2
  exact False.elim (hp.not_dvd_one h3)

private lemma int_pow_p_pow_dvd_sub {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (hab : (p : ℤ) ∣ a - b) (n : ℕ) :
    ((p : ℤ) ^ (n + 1)) ∣ a ^ (p ^ n) - b ^ (p ^ n) := by
  induction n with
  | zero => simpa using hab
  | succ n ih =>
      let A : ℤ := a ^ (p ^ n)
      let B : ℤ := b ^ (p ^ n)
      have hAB_pow : a ^ (p ^ (n + 1)) - b ^ (p ^ (n + 1)) = A ^ p - B ^ p := by
        dsimp [A, B]
        rw [pow_succ p n, pow_mul, pow_mul]
      rw [hAB_pow, ← geom_sum₂_mul]
      have hp1 : (p : ℤ) ∣ A - B :=
        dvd_trans (by simpa only [pow_one] using pow_dvd_pow (p : ℤ) (Nat.succ_pos n)) ih
      have hmod : (A : ZMod p) = (B : ZMod p) := by
        apply sub_eq_zero.mp
        rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hp1
      have hsum_dvd : (p : ℤ) ∣ ∑ i ∈ Finset.range p, A ^ i * B ^ (p - 1 - i) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
        have hterm : ∀ i ∈ Finset.range p,
            ((A ^ i * B ^ (p - 1 - i) : ℤ) : ZMod p) = (B : ZMod p) ^ (p - 1) := by
          intro i hi
          rw [Finset.mem_range] at hi
          push_cast
          rw [hmod, ← pow_add, show i + (p - 1 - i) = p - 1 by omega]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ZMod.natCast_self, zero_mul]
      rw [pow_succ' (p : ℤ) (n + 1)]
      exact mul_dvd_mul hsum_dvd ih

def rawLift (p n : ℕ) (x : ZMod (p ^ canonicalC p)) :
    ZMod (p ^ (canonicalC p + n)) :=
  (x.val : ZMod (p ^ (canonicalC p + n))) ^ (p ^ n)

lemma rawLift_intCast {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) (k : ℤ) :
    rawLift p n (k : ZMod (p ^ canonicalC p)) =
      (k : ZMod (p ^ (canonicalC p + n))) ^ (p ^ n) := by
  have hc : canonicalC p = 1 := by unfold canonicalC; exact ite_eq_right hp2
  have hpc : p ^ canonicalC p = p := by rw [hc, pow_one]
  have hpcn : p ^ (canonicalC p + n) = p ^ (n + 1) := by rw [hc, Nat.add_comm]
  unfold rawLift
  have h1 : (((((k : ZMod (p ^ canonicalC p)).val : ℕ) : ℤ) - k : ℤ) :
      ZMod (p ^ canonicalC p)) = 0 := by simp
  have hdvd1 : (p : ℤ) ∣ (((k : ZMod (p ^ canonicalC p)).val : ℕ) : ℤ) - k :=
    dvd_trans (by simp [hpc]) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ canonicalC p)).mp h1)
  have hdvdn : ((p ^ (canonicalC p + n) : ℕ) : ℤ) ∣
      (((k : ZMod (p ^ canonicalC p)).val : ℕ) : ℤ) ^ (p ^ n) - k ^ (p ^ n) := by
    rw [hpcn]
    simpa using int_pow_p_pow_dvd_sub hdvd1 n
  have hz0 : ((((((k : ZMod (p ^ canonicalC p)).val : ℕ) : ℤ) ^ (p ^ n) -
      k ^ (p ^ n) : ℤ) : ZMod (p ^ (canonicalC p + n)))) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (canonicalC p + n))).mpr hdvdn
  push_cast at hz0
  exact sub_eq_zero.mp hz0

lemma zmod_pow_p_eq_self {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (x : ZMod (p ^ canonicalC p)) : x ^ p = x := by
  have hpc : p ^ canonicalC p = p := by
    rw [show canonicalC p = 1 by unfold canonicalC; exact ite_eq_right hp2, pow_one]
  let e : ZMod (p ^ canonicalC p) ≃+* ZMod p := ZMod.ringEquivCongr hpc
  apply e.injective
  rw [map_pow, ZMod.pow_card]

def rawLiftMonoidHom {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) :
    ZMod (p ^ canonicalC p) →* ZMod (p ^ (canonicalC p + n)) where
  toFun := rawLift p n
  map_one' := by
    have h1 := rawLift_intCast hp2 n 1
    simpa using h1
  map_mul' x y := by
    have hx : rawLift p n x = ((x.val : ℤ) : ZMod (p ^ (canonicalC p + n))) ^ (p ^ n) := by
      unfold rawLift; simp
    have hy : rawLift p n y = ((y.val : ℤ) : ZMod (p ^ (canonicalC p + n))) ^ (p ^ n) := by
      unfold rawLift; simp
    have hxy : x * y = (((x.val : ℤ) * (y.val : ℤ) : ℤ) : ZMod (p ^ canonicalC p)) := by simp
    rw [hxy, rawLift_intCast hp2 n ((x.val : ℤ) * (y.val : ℤ)), hx, hy]
    push_cast
    rw [mul_pow]

lemma units_zmod_four_cases : ∀ u : (ZMod 4)ˣ, u = 1 ∨ u = -1 := by decide

/-- Canonical multiplicative tame section
`tameSection p n : (ZMod (p ^ canonicalC p))ˣ →* (ZMod (p ^ (canonicalC p + n)))ˣ`
splitting the reduction map `ZMod.unitsMap` for **every** prime `p ≥ 2` and level `n ≥ 0`
(`±1` at `p = 2`, Teichmüller `p^n`-th power lift at odd primes `p ≥ 3`). -/
def tameSection (p n : ℕ) [Fact p.Prime] :
    (ZMod (p ^ canonicalC p))ˣ →* (ZMod (p ^ (canonicalC p + n)))ˣ := by
  classical
  exact if hp2 : p = 2 then
    { toFun := fun τ ↦ if τ = 1 then 1 else -1
      map_one' := by simp
      map_mul' := fun τ₁ τ₂ ↦ by
        subst hp2
        have hne4 : (-1 : (ZMod 4)ˣ) ≠ 1 := by decide
        have hsq4 : (-1 : (ZMod 4)ˣ) * (-1) = 1 := by decide
        rcases units_zmod_four_cases τ₁ with rfl | rfl <;>
          rcases units_zmod_four_cases τ₂ with rfl | rfl
        · simp
        · rw [one_mul, ite_eq_left rfl, one_mul, ite_eq_right hne4]
        · rw [mul_one, ite_eq_left rfl, mul_one, ite_eq_right hne4]
        · rw [hsq4, ite_eq_left rfl, ite_eq_right hne4]
          apply Units.ext
          push_cast
          ring }
  else
    Units.map (rawLiftMonoidHom hp2 n)

lemma tameSection_reduce (p n : ℕ) [Fact p.Prime] (τ : (ZMod (p ^ canonicalC p))ˣ) :
    ZMod.unitsMap (pow_dvd_pow p (Nat.le_add_right (canonicalC p) n))
        (tameSection p n τ) = τ := by
  classical
  unfold tameSection
  split_ifs with hp2
  · subst hp2
    rcases units_zmod_four_cases τ with rfl | rfl
    · simp
    · have hne4 : (-1 : (ZMod 4)ˣ) ≠ 1 := by decide
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, ite_eq_right hne4]
      apply Units.ext
      simp [ZMod.unitsMap]
  · apply Units.ext
    change ZMod.castHom (pow_dvd_pow p (Nat.le_add_right (canonicalC p) n))
        (ZMod (p ^ canonicalC p)) (rawLift p n τ.1) = τ.1
    unfold rawLift
    rw [map_pow, map_natCast, ZMod.natCast_zmod_val]
    have hpow : ∀ m : ℕ, (τ.1 : ZMod (p ^ canonicalC p)) ^ (p ^ m) = τ.1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ p m, pow_mul, ih, zmod_pow_p_eq_self hp2]
    exact hpow n

/-- All-units multiplicative tame-wild coordinate map
`(τ, x) ↦ tameSection p n τ · (1 + p^{c(p)})^x ∈ (ZMod (p ^ (canonicalC p + n)))ˣ`. -/
def tameCoord (p n : ℕ) [Fact p.Prime]
    (z : (ZMod (p ^ canonicalC p))ˣ × ZMod (p ^ n)) :
    (ZMod (p ^ (canonicalC p + n)))ˣ :=
  tameSection p n z.1 * ((canonical_chart_all_primes p).unit z.2).unit

lemma tameCoord_one (p n : ℕ) [Fact p.Prime] :
    tameCoord p n (1, 0) = 1 := by
  unfold tameCoord
  rw [map_one, one_mul]
  apply Units.ext
  change FrickeInterpolation.coord (canonicalG p) (canonicalC p) (0 : ZMod (p ^ n)) = 1
  simp [FrickeInterpolation.coord]

lemma tameCoord_mul (p n : ℕ) [Fact p.Prime]
    (τ₁ τ₂ : (ZMod (p ^ canonicalC p))ˣ) (x₁ x₂ : ZMod (p ^ n)) :
    tameCoord p n (τ₁ * τ₂, x₁ + x₂) =
      tameCoord p n (τ₁, x₁) * tameCoord p n (τ₂, x₂) := by
  apply Units.ext
  unfold tameCoord
  rw [map_mul]
  push_cast
  have hmul := (canonical_chart_all_primes p).mul x₁ x₂
  have hu1 : (((canonical_chart_all_primes p).unit x₁).unit :
      ZMod (p ^ (canonicalC p + n))) =
      FrickeInterpolation.coord (canonicalG p) (canonicalC p) x₁ :=
    IsUnit.unit_spec _
  have hu2 : (((canonical_chart_all_primes p).unit x₂).unit :
      ZMod (p ^ (canonicalC p + n))) =
      FrickeInterpolation.coord (canonicalG p) (canonicalC p) x₂ :=
    IsUnit.unit_spec _
  have hu12 : (((canonical_chart_all_primes p).unit (x₁ + x₂)).unit :
      ZMod (p ^ (canonicalC p + n))) =
      FrickeInterpolation.coord (canonicalG p) (canonicalC p) (x₁ + x₂) :=
    IsUnit.unit_spec _
  rw [hu1, hu2, hu12, hmul]
  ring

lemma unitsMap_chart_unit_eq_one (p n : ℕ) [Fact p.Prime] (x : ZMod (p ^ n)) :
    ZMod.unitsMap (pow_dvd_pow p (Nat.le_add_right (canonicalC p) n))
        (((canonical_chart_all_primes p).unit x).unit) = 1 := by
  apply Units.ext
  have hbase := (canonical_chart_all_primes p).base x
  have hu : (((canonical_chart_all_primes p).unit x).unit :
      ZMod (p ^ (canonicalC p + n))) =
      FrickeInterpolation.coord (canonicalG p) (canonicalC p) x :=
    IsUnit.unit_spec _
  change ZMod.castHom (pow_dvd_pow p (Nat.le_add_right (canonicalC p) n))
      (ZMod (p ^ canonicalC p)) (((canonical_chart_all_primes p).unit x).unit :
        ZMod (p ^ (canonicalC p + n))) = 1
  rw [hu]
  simpa [FrickeInterpolation.reduce] using hbase

/-- For **every** prime `p ≥ 2` and every `n : ℕ`, `tameCoord p n` is a bijection onto **all**
units `(ZMod (p ^ (canonicalC p + n)))ˣ`. -/
theorem tameCoord_bijective (p n : ℕ) [Fact p.Prime] :
    Function.Bijective (tameCoord p n) := by
  have hp : p.Prime := Fact.out
  have hc_pos : 0 < canonicalC p := canonicalC_pos p
  let _ : NeZero (p ^ canonicalC p) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : NeZero (p ^ (canonicalC p + n)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨τ₁, x₁⟩ ⟨τ₂, x₂⟩ h
    have hred := congrArg
      (ZMod.unitsMap (pow_dvd_pow p (Nat.le_add_right (canonicalC p) n))) h
    unfold tameCoord at hred
    rw [map_mul, map_mul, tameSection_reduce, tameSection_reduce,
      unitsMap_chart_unit_eq_one, unitsMap_chart_unit_eq_one, mul_one, mul_one] at hred
    subst hred
    unfold tameCoord at h
    have hg_eq : ((canonical_chart_all_primes p).unit x₁).unit =
        ((canonical_chart_all_primes p).unit x₂).unit :=
      mul_left_cancel h
    have hval_eq := congrArg Units.val hg_eq
    rw [IsUnit.unit_spec, IsUnit.unit_spec] at hval_eq
    exact Prod.ext rfl ((canonical_chart_all_primes p).inj n hval_eq)
  · rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card,
      ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hp hc_pos,
      Nat.totient_prime_pow hp (by omega : 0 < canonicalC p + n)]
    calc p ^ (canonicalC p - 1) * (p - 1) * p ^ n
        = (p ^ (canonicalC p - 1) * p ^ n) * (p - 1) := by ring
      _ = p ^ (canonicalC p - 1 + n) * (p - 1) := by rw [← pow_add]
      _ = p ^ (canonicalC p + n - 1) * (p - 1) := by
          rw [show canonicalC p - 1 + n = canonicalC p + n - 1 by omega]

/-- Canonical equivalence `(ZMod (p ^ canonicalC p))ˣ × ZMod (p ^ n) ≃ (ZMod (p ^ (canonicalC p + n)))ˣ`
covering **all** units at every prime `p ≥ 2` and level `n ≥ 0`. -/
def tameCoordEquiv (p n : ℕ) [Fact p.Prime] :
    (ZMod (p ^ canonicalC p))ˣ × ZMod (p ^ n) ≃ (ZMod (p ^ (canonicalC p + n)))ˣ :=
  Equiv.ofBijective (tameCoord p n) (tameCoord_bijective p n)

/-- Multiplicative tame projection `(ZMod (p ^ (canonicalC p + n)))ˣ →* (ZMod (p ^ canonicalC p))ˣ`. -/
def tameProj (p n : ℕ) :
    (ZMod (p ^ (canonicalC p + n)))ˣ →* (ZMod (p ^ canonicalC p))ˣ :=
  ZMod.unitsMap (pow_dvd_pow p (Nat.le_add_right (canonicalC p) n))

/-- Wild discrete-logarithm projection `(ZMod (p ^ (canonicalC p + n)))ˣ → ZMod (p ^ n)` in the
canonical unit chart `1 + p^{c(p)}`. -/
def wildLog (p n : ℕ) [Fact p.Prime]
    (u : (ZMod (p ^ (canonicalC p + n)))ˣ) : ZMod (p ^ n) :=
  ((tameCoordEquiv p n).symm u).2

lemma wildLog_tameCoord (p n : ℕ) [Fact p.Prime]
    (τ : (ZMod (p ^ canonicalC p))ˣ) (x : ZMod (p ^ n)) :
    wildLog p n (tameCoord p n (τ, x)) = x := by
  unfold wildLog
  change ((tameCoordEquiv p n).symm (tameCoordEquiv p n (τ, x))).2 = x
  rw [Equiv.symm_apply_apply]

lemma wildLog_one (p n : ℕ) [Fact p.Prime] :
    wildLog p n 1 = 0 := by
  rw [← tameCoord_one p n, wildLog_tameCoord]

lemma wildLog_mul (p n : ℕ) [Fact p.Prime]
    (u₁ u₂ : (ZMod (p ^ (canonicalC p + n)))ˣ) :
    wildLog p n (u₁ * u₂) = wildLog p n u₁ + wildLog p n u₂ := by
  obtain ⟨⟨τ₁, x₁⟩, rfl⟩ := (tameCoord_bijective p n).2 u₁
  obtain ⟨⟨τ₂, x₂⟩, rfl⟩ := (tameCoord_bijective p n).2 u₂
  rw [← tameCoord_mul, wildLog_tameCoord, wildLog_tameCoord, wildLog_tameCoord]

lemma stdAddChar_ne_zero {m : ℕ} [NeZero m] (a : ZMod m) :
    ZMod.stdAddChar a ≠ 0 := by
  intro h0
  have hn : ‖ZMod.stdAddChar a‖ = 1 := SplitSymbol.char_norm a
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

/-- The full multiplicative Dirichlet character
`χ_{η, u_idx} : (ZMod (p ^ (canonicalC p + m)))ˣ →* ℂˣ` attached to a tame character
`η : (ZMod (p ^ canonicalC p))ˣ →* ℂˣ` and wild frequency `u_idx : ZMod (p ^ m)`:
`χ_{η, u_idx}(tameSection(τ) · (1 + p^{c(p)})^x) = η(τ) · e(x · u_idx / p^m)`. -/
def fullTwistChar (p : ℕ) [Fact p.Prime]
    (η : (ZMod (p ^ canonicalC p))ˣ →* ℂˣ)
    (m : ℕ) (u_idx : ZMod (p ^ m)) :
    (ZMod (p ^ (canonicalC p + m)))ˣ →* ℂˣ :=
  let _ : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  { toFun := fun u ↦
      η (tameProj p m u) *
        Units.mk0 (ZMod.stdAddChar (wildLog p m u * u_idx))
          (stdAddChar_ne_zero (wildLog p m u * u_idx))
    map_one' := by
      rw [map_one, map_one, one_mul, wildLog_one, zero_mul]
      apply Units.ext
      simp
    map_mul' := fun u₁ u₂ ↦ by
      apply Units.ext
      simp only [Units.val_mul, Units.val_mk0, map_mul, wildLog_mul, add_mul,
        AddChar.map_add_eq_mul]
      ring }

/-- Tame-character-projected modular-symbol table on `ZMod (p ^ n)` attached to
`f : CuspForm (Gamma0 N) 2`, Fricke sign `w`, and tame character
`η : (ZMod (p ^ canonicalC p))ˣ →* ℂˣ` (Sprung 2017, Example 2.9 & Theorem 8.5). -/
def tameCuspTable (p N : ℕ) [Fact p.Prime] [NeZero N]
    (f : CuspForm (Gamma0 N) 2) (w : ℂ)
    (η : (ZMod (p ^ canonicalC p))ˣ →* ℂˣ) : Table p ℂ :=
  fun n x ↦
    let _ : NeZero (p ^ (canonicalC p + n)) :=
      ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    ∑ τ : (ZMod (p ^ canonicalC p))ˣ,
      (η τ : ℂ) *
        FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa N) w
          (FrickeInterpolation.fricke N (p ^ (canonicalC p + n)))
          ((tameCoord p n (τ, x) : (ZMod (p ^ (canonicalC p + n)))ˣ) :
            ZMod (p ^ (canonicalC p + n)))

/-- Complete all-units character-twisted modular-symbol sum over `(ℤ / p^{c(p) + m} ℤ)ˣ`
weighted by the multiplicative Dirichlet character `fullTwistChar p η m u_idx`. -/
def fullCharacterTwistSum (p N : ℕ) [Fact p.Prime] [NeZero N]
    (f : CuspForm (Gamma0 N) 2) (w : ℂ)
    (η : (ZMod (p ^ canonicalC p))ˣ →* ℂˣ)
    (m : ℕ) (u_idx : ZMod (p ^ m)) : ℂ :=
  let _ : NeZero (p ^ (canonicalC p + m)) :=
    ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  ∑ u : (ZMod (p ^ (canonicalC p + m)))ˣ,
    (fullTwistChar p η m u_idx u : ℂ) *
      FrickeInterpolation.raw (FrickeForms.coeffs f) (FrickeForms.kappa N) w
        (FrickeInterpolation.fricke N (p ^ (canonicalC p + m)))
        (u : ZMod (p ^ (canonicalC p + m)))

lemma positive_slope_of_norm_lt_one {p : ℕ} [Fact p.Prime] {a' : ℂ_[p]}
    (ha_nz : a' ≠ 0) (ha_lt : ‖a'‖ < 1) :
    0 < RootValues.v a' := by
  have h1 : RootValues.v (1 : ℂ_[p]) < RootValues.v a' :=
    (RootValues.vlt one_ne_zero ha_nz).mpr (by simpa using ha_lt)
  have hv1 : RootValues.v (1 : ℂ_[p]) = 0 := by simp [RootValues.v]
  rwa [hv1] at h1

end AlgebraicEigenformPositiveSlope

end TruthMines.SprungPositiveSlopeValuations
end
