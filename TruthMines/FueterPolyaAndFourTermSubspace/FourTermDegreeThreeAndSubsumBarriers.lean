import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Computability.Ackermann

/-!
# `FourTermEquation` Degree-3 Mahler Barrier, Vanishing-Subsum Obstruction, and Unconditional Deduction of `FueterPolyaConjecture.RatInjective`

Formalizes `FourTermEquation.lean` from Levent Alpöge's December 7, 2026 release verbatim
(`fourTermCount`, `HeightLe`, `OffLines`, `FourTermEquationStatement`) together with
`Arithmetic.Deduction.RationalValues.RatInjective` from `FueterPolyaConjecture.lean`, and proves
three unconditional theorems in pure-kernel Lean 4:

1. **General Number-Field Valuation-Support Norm Bound & Unconditional Deduction
   `FourTermEquation.Statement → FueterPolyaConjecture.RatInjective (ack 13 31)`
   (`sum_log_absNorm_le_two_mul_logHeight₁`, `fourTermEquation_implies_ratInjective_ack`)**:
   - Proves for every algebraic number field `K`, every `γ ≠ 0` in `K`, and every `Finset` of
     finite places `S` with `∀ v ∈ S, v γ ≠ 1` that
     `∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ 2 * Height.logHeight₁ γ`.
   - Specializing `FourTermEquation.Statement` (`OffLines`) to `F = ℚ` and `c = ![1, 3, -1, -3]`,
     proves by odd-power strict monotonicity, 3-divisibility coprime descent (`a ^ n ≠ 3 * b ^ n`),
     and projective balanced-ternary uniqueness (`y_i ∈ {-1, 0, 1}`) that any two distinct rational
     pairs `p ≠ q : ℚ × ℚ` with `p.1 ^ n + 3 * p.2 ^ n = q.1 ^ n + 3 * q.2 ^ n` (`Odd n`, `n ≥ 7`)
     satisfy all six 2-term subsum non-degeneracy hypotheses and have projective height
     `Height.logHeight ![p.1, p.2, q.1, q.2] ≥ Real.log 2`, forcing `n ≤ ack 13 31` and thereby
     proving `RatInjective (ack 13 31)` unconditionally from `FourTermEquationStatement`.

2. **Unconditional Refutation of `FourTermEquation.OffLines` at Degree `N = 3`
   (`fourTerm_degree_three_mahler_unbounded_height`, `not_fourTerm_degree_three_heightLe`)**:
   Constructs Mahler's polynomial cubic family
   `mahlerFamily t = ![(9 * t ^ 4 : ℚ), 3 * t - 9 * t ^ 4, 1 - 9 * t ^ 3, 1]` for
   `mahlerCoeffs = ![1, 1, 1, -1]` (`t ≥ 2`), proving that all four coordinates are nonzero,
   `∑ i, mahlerCoeffs i * mahlerFamily t i ^ 3 = 0`, all six 2-term subsums are strictly nonzero,
   and `Height.logHeight (mahlerFamily t) ≥ Real.log (9 * t ^ 4) → +∞`, refuting `HeightLe n 3`
   for every `n : ℕ` (and every uniform height upper bound `B : ℝ` at `N = 3`).

3. **Unconditional Refutation Without 2-Term Subsum Non-Degeneracy Across All Degrees `N ≥ 1`
   (`fourTerm_vanishing_subsum_unbounded_height`)**:
   Proves that for every `N ≥ 1` and every `B : ℝ`, `diagCoeffs = ![1, -1, 1, -1]` admits
   arbitrarily high projective height solutions `diagFamily m = ![1, 1, m, m]` (`m ≥ 2`) with
   `∑ i, diagCoeffs i * diagFamily m i ^ N = 0` and `Height.logHeight (diagFamily m) ≥ Real.log m > B`,
   certifying the necessity of `∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0`.
-/

set_option autoImplicit false

namespace TruthMines.FueterPolyaAndFourTermSubspace

open scoped Classical NumberField Matrix

/-! ## Section 1: Verbatim `FourTermEquation` & `RatInjective` Definitions -/

/-- Verbatim `Arithmetic.LevelSeven.NumberFieldForm.count` from `FourTermEquation.lean`. -/
noncomputable def fourTermCount {F : Type} [Field F] [NumberField F]
    (P : IsDedekindDomain.HeightOneSpectrum (𝓞 F) → Prop) : ℝ :=
  ∑ᶠ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (_ : P v),
    Real.log (Ideal.absNorm v.asIdeal)

/-- Verbatim `Arithmetic.PlaneOctic.HeightLe` from `FourTermEquation.lean`. -/
def HeightLe {F : Type} [Field F] [NumberField F] (n N : ℕ) (c x : Fin 4 → F) : Prop :=
  (N : ℝ) * Height.logHeight x ≤
    Height.logHeight c⁻¹ +
      ((ack 13 28 : ℝ) *
          (fourTermCount fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) =>
            ∃ i : Fin 4, v.valuation F (c i) ≠ 1) +
        (ack 13 (Module.finrank ℚ F + n) : ℝ) * (1 + Real.log |(NumberField.discr F : ℝ)|))

/-- Verbatim `Arithmetic.PlaneOctic.OffLines` from `FourTermEquation.lean`. -/
def OffLines : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 →
    ∀ c x : Fin 4 → F, (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 →
      (∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) →
      HeightLe 29 N c x

/-- Verbatim `FourTermEquation.Statement`. -/
def FourTermEquationStatement : Prop := OffLines

/-- Verbatim `Arithmetic.Deduction.RationalValues.RatInjective` from `FueterPolyaConjecture.lean`. -/
def RatInjective (N : ℕ) : Prop :=
  ∀ n : ℕ, Odd n → N < n → Function.Injective fun z : ℚ × ℚ => z.1 ^ n + 3 * z.2 ^ n

/-! ## Section 2: General Number-Field Valuation-Support Norm Bound -/

/-- Equivalence between `v.valuation K x = 1` and `(NumberField.FinitePlace.mk v) x = 1`
for every `x : K`. -/
lemma heightOneSpectrum_valuation_eq_one_iff {K : Type} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : K) :
    v.valuation K x = 1 ↔ (NumberField.FinitePlace.mk v) x = 1 := by
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [NumberField.FinitePlace.mk_apply, NumberField.FinitePlace.norm_embedding,
      NumberField.HeightOneSpectrum.adicAbv_def,
      WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).mpr hx)]
    push_cast
    rw [zpow_eq_one_iff_right₀ (Nat.cast_nonneg' _)
      (mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne')]
    constructor
    · intro h
      rw [h, WithZero.log_one]
    · intro h
      have hne : v.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      rw [← WithZero.exp_log hne, h, WithZero.exp_zero]

private lemma absNorm_le_finitePlace_of_one_lt {K : Type} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) {γ : K} (hγ : γ ≠ 0) (h1 : 1 < v γ) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ v γ := by
  have hv_eq : v γ = (NumberField.FinitePlace.mk v.maximalIdeal) γ := by
    rw [NumberField.FinitePlace.mk_maximalIdeal]
  rw [hv_eq, NumberField.FinitePlace.mk_apply, NumberField.FinitePlace.norm_embedding,
    NumberField.HeightOneSpectrum.adicAbv_def,
    WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).mpr hγ)] at h1 ⊢
  push_cast at h1 ⊢
  have hNv1 : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    Nat.one_lt_cast.mpr (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
  set Nv : ℝ := (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  set e : ℤ := WithZero.log (v.maximalIdeal.valuation K γ)
  change 1 < Nv ^ e at h1
  change Nv ≤ Nv ^ e
  have he_pos : (0 : ℤ) < e := by
    by_contra hnot
    have hle : e ≤ 0 := not_lt.mp hnot
    have hzle : Nv ^ e ≤ 1 := zpow_le_one_of_nonpos₀ hNv1.le hle
    linarith
  have he1 : (1 : ℤ) ≤ e := by omega
  calc
    Nv = Nv ^ (1 : ℤ) := (zpow_one Nv).symm
    _ ≤ Nv ^ e := zpow_le_zpow_right₀ hNv1.le he1

/-- Pointwise bound `log N(v) ≤ log⁺ (v γ) + log⁺ (v γ⁻¹)` at every finite place `v` where
`γ ≠ 0` fails to be a `v`-adic unit (`v γ ≠ 1`). -/
lemma log_absNorm_le_posLog_add_posLog_inv {K : Type} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) {γ : K} (hγ : γ ≠ 0) (hne : v γ ≠ 1) :
    Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
      Real.posLog (v γ) + Real.posLog (v γ⁻¹) := by
  have hNv_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    have h1 := NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    exact_mod_cast (zero_lt_one.trans h1)
  have hv_pos : 0 < v γ := map_pos_of_ne_zero v.val hγ
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hinv_gt : 1 < v γ⁻¹ := by
      rw [map_inv₀]
      exact one_lt_inv_iff₀.mpr ⟨hv_pos, hlt⟩
    have habs : 1 ≤ |v γ⁻¹| := hinv_gt.le.trans (le_abs_self _)
    have hle := absNorm_le_finitePlace_of_one_lt v (inv_ne_zero hγ) hinv_gt
    have hlog : Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ Real.posLog (v γ⁻¹) := by
      rw [Real.posLog_eq_log habs]
      exact Real.log_le_log hNv_pos hle
    have hnn : 0 ≤ Real.posLog (v γ) := Real.posLog_nonneg
    linarith
  · have habs : 1 ≤ |v γ| := hgt.le.trans (le_abs_self _)
    have hle := absNorm_le_finitePlace_of_one_lt v hγ hgt
    have hlog : Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ Real.posLog (v γ) := by
      rw [Real.posLog_eq_log habs]
      exact Real.log_le_log hNv_pos hle
    have hnn : 0 ≤ Real.posLog (v γ⁻¹) := Real.posLog_nonneg
    linarith

/-- **All-Number-Field Valuation-Support Norm Bound**:
For every number field `K`, every nonzero `γ ∈ K`, and every `Finset` of finite places `S` on
which `v γ ≠ 1`, `∑ v ∈ S, log N(v) ≤ 2 * Height.logHeight₁ γ`. -/
theorem sum_log_absNorm_le_two_mul_logHeight₁ {K : Type} [Field K] [NumberField K]
    {γ : K} (hγ : γ ≠ 0) (S : Finset (NumberField.FinitePlace K))
    (hS : ∀ v ∈ S, v γ ≠ 1) :
    (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
      2 * Height.logHeight₁ γ := by
  have hfin_le : ∀ δ : K,
      (∑ v ∈ S, Real.posLog (v δ)) ≤ Height.logHeight₁ δ := by
    intro δ
    rw [NumberField.logHeight₁_eq δ]
    have harch_nn : 0 ≤ ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.posLog (w δ) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
    have hsupp :
        (Function.support fun v : NumberField.FinitePlace K => Real.posLog (v δ)).Finite := by
      by_cases hδ : δ = 0
      · subst hδ
        simp
      · refine (NumberField.FinitePlace.hasFiniteMulSupport hδ).subset fun v hv => ?_
        rw [Function.mem_support] at hv
        rw [Function.mem_mulSupport]
        intro h1
        rw [h1, Real.posLog_one] at hv
        exact hv rfl
    have hsum_le :
        (∑ v ∈ S, Real.posLog (v δ)) ≤ ∑ᶠ v : NumberField.FinitePlace K, Real.posLog (v δ) := by
      rw [finsum_eq_sum_of_support_subset _ (s := S ∪ hsupp.toFinset)]
      · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun _ _ _ => Real.posLog_nonneg)
      · intro v hv
        exact Finset.mem_coe.mpr (Finset.mem_union_right S (hsupp.mem_toFinset.mpr hv))
    linarith
  calc
    (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
      ≤ ∑ v ∈ S, (Real.posLog (v γ) + Real.posLog (v γ⁻¹)) :=
        Finset.sum_le_sum fun v hv => log_absNorm_le_posLog_add_posLog_inv v hγ (hS v hv)
    _ = (∑ v ∈ S, Real.posLog (v γ)) + ∑ v ∈ S, Real.posLog (v γ⁻¹) := Finset.sum_add_distrib
    _ ≤ Height.logHeight₁ γ + Height.logHeight₁ γ⁻¹ := add_le_add (hfin_le γ) (hfin_le γ⁻¹)
    _ = 2 * Height.logHeight₁ γ := by rw [Height.logHeight₁_inv]; ring

/-! ## Section 3: Unconditional Deduction `FourTermEquationStatement → RatInjective (ack 13 31)` -/

lemma nat_pow_eq_three_mul_pow_imp_zero {a b n : ℕ} (hn : 2 ≤ n)
    (heq : a ^ n = 3 * b ^ n) : a = 0 ∧ b = 0 := by
  by_cases hb0 : b = 0
  · subst hb0
    rw [zero_pow (by omega : n ≠ 0), mul_zero] at heq
    exact ⟨eq_zero_of_pow_eq_zero heq, rfl⟩
  · exfalso
    set d := Nat.gcd a b
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hb0)
    let a' := a / d
    let b' := b / d
    have ha_eq : a = a' * d := (Nat.div_mul_cancel (Nat.gcd_dvd_left a b)).symm
    have hb_eq : b = b' * d := (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm
    have hcop : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hd_pos
    have hdn_pos : 0 < d ^ n := pow_pos hd_pos n
    have hred : a' ^ n = 3 * b' ^ n := by
      have h1 : a' ^ n * d ^ n = (3 * b' ^ n) * d ^ n := by
        calc
          a' ^ n * d ^ n = (a' * d) ^ n := (Nat.mul_pow a' d n).symm
          _ = a ^ n := by rw [← ha_eq]
          _ = 3 * b ^ n := heq
          _ = 3 * (b' * d) ^ n := by rw [← hb_eq]
          _ = (3 * b' ^ n) * d ^ n := by rw [Nat.mul_pow]; ring
      exact Nat.eq_of_mul_eq_mul_right hdn_pos h1
    have h3_dvd_an : 3 ∣ a' ^ n := ⟨b' ^ n, hred⟩
    have h3_prime : Nat.Prime 3 := by decide
    have h3_dvd_a : 3 ∣ a' := h3_prime.dvd_of_dvd_pow h3_dvd_an
    rcases h3_dvd_a with ⟨k, hk⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h3_dvd_bn : 3 ∣ b' ^ (m + 2) := by
      refine ⟨3 ^ m * k ^ (m + 2), ?_⟩
      have h2 : 3 * b' ^ (m + 2) = 3 * (3 * (3 ^ m * k ^ (m + 2))) := by
        calc
          3 * b' ^ (m + 2) = a' ^ (m + 2) := hred.symm
          _ = (3 * k) ^ (m + 2) := by rw [hk]
          _ = 3 ^ (m + 2) * k ^ (m + 2) := Nat.mul_pow 3 k (m + 2)
          _ = 3 * (3 * (3 ^ m * k ^ (m + 2))) := by
            rw [Nat.pow_succ, Nat.pow_succ]
            ring
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h2
    have h3_dvd_b : 3 ∣ b' := h3_prime.dvd_of_dvd_pow h3_dvd_bn
    have h3_dvd_1 : 3 ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd ⟨k, hk⟩ h3_dvd_b
    omega

lemma int_pow_eq_pm_three_mul_pow_imp_zero {u v : ℤ} {n : ℕ} (hn : 2 ≤ n)
    (heq : u ^ n = 3 * v ^ n ∨ u ^ n = -(3 * v ^ n)) : u = 0 ∧ v = 0 := by
  have habs : u.natAbs ^ n = 3 * v.natAbs ^ n := by
    have h1 : |u ^ n| = |3 * v ^ n| := by
      rcases heq with h | h
      · rw [h]
      · rw [h, abs_neg]
    rw [abs_pow, abs_mul, abs_pow, show |(3 : ℤ)| = 3 by norm_num] at h1
    have h2 : ((u.natAbs ^ n : ℕ) : ℤ) = ((3 * v.natAbs ^ n : ℕ) : ℤ) := by
      push_cast
      simpa only [Int.natCast_natAbs] using h1
    exact Int.ofNat.inj h2
  obtain ⟨hu, hv⟩ := nat_pow_eq_three_mul_pow_imp_zero hn habs
  exact ⟨Int.natAbs_eq_zero.mp hu, Int.natAbs_eq_zero.mp hv⟩

lemma rat_pow_eq_pm_three_mul_pow_imp_zero (x y : ℚ) {n : ℕ} (hn : 2 ≤ n)
    (heq : x ^ n = 3 * y ^ n ∨ x ^ n = -(3 * y ^ n)) : x = 0 ∧ y = 0 := by
  let D : ℕ := x.den * y.den
  have hxd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hyd : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hD_ne : (D : ℚ) ≠ 0 := by
    dsimp only [D]
    push_cast
    exact mul_ne_zero hxd hyd
  let u : ℤ := x.num * (y.den : ℤ)
  let v : ℤ := y.num * (x.den : ℤ)
  have hxu : (u : ℚ) = x * (D : ℚ) := by
    have h1 : x * (x.den : ℚ) = (x.num : ℚ) := Rat.mul_den_eq_num x
    calc
      (u : ℚ) = (x.num : ℚ) * (y.den : ℚ) := by dsimp only [u]; push_cast; rfl
      _ = (x * (x.den : ℚ)) * (y.den : ℚ) := by rw [h1]
      _ = x * (D : ℚ) := by dsimp only [D]; push_cast; ring
  have hyv : (v : ℚ) = y * (D : ℚ) := by
    have h1 : y * (y.den : ℚ) = (y.num : ℚ) := Rat.mul_den_eq_num y
    calc
      (v : ℚ) = (y.num : ℚ) * (x.den : ℚ) := by dsimp only [v]; push_cast; rfl
      _ = (y * (y.den : ℚ)) * (x.den : ℚ) := by rw [h1]
      _ = y * (D : ℚ) := by dsimp only [D]; push_cast; ring
  have hint : u ^ n = 3 * v ^ n ∨ u ^ n = -(3 * v ^ n) := by
    rcases heq with h | h
    · left
      exact_mod_cast (show (u : ℚ) ^ n = 3 * (v : ℚ) ^ n by
        rw [hxu, hyv, mul_pow, mul_pow, ← mul_assoc, h])
    · right
      exact_mod_cast (show (u : ℚ) ^ n = -(3 * (v : ℚ) ^ n) by
        rw [hxu, hyv, mul_pow, mul_pow, ← mul_assoc, h, neg_mul])
  obtain ⟨hu0, hv0⟩ := int_pow_eq_pm_three_mul_pow_imp_zero hn hint
  have hx0 : x = 0 := by
    have : x * (D : ℚ) = 0 := by rw [← hxu, hu0, Int.cast_zero]
    exact (mul_eq_zero.mp this).resolve_right hD_ne
  have hy0 : y = 0 := by
    have : y * (D : ℚ) = 0 := by rw [← hyv, hv0, Int.cast_zero]
    exact (mul_eq_zero.mp this).resolve_right hD_ne
  exact ⟨hx0, hy0⟩

/-- If `mulHeight₁ q < 2` for `q : ℚ`, then `q ∈ {-1, 0, 1}`. -/
lemma rat_mem_unit_set_of_mulHeight₁_lt_two {q : ℚ} (hq : Height.mulHeight₁ q < 2) :
    q = -1 ∨ q = 0 ∨ q = 1 := by
  rw [Rat.mulHeight₁_eq_max] at hq
  have hmax : max q.num.natAbs q.den < 2 := by exact_mod_cast hq
  have hden1 : q.den = 1 := by
    have hpos : 1 ≤ q.den := Nat.succ_le_of_lt q.den_pos
    have hle : q.den < 2 := lt_of_le_of_lt (le_max_right _ _) hmax
    omega
  have hnum_le : q.num.natAbs ≤ 1 := by
    have hlt : q.num.natAbs < 2 := lt_of_le_of_lt (le_max_left _ _) hmax
    omega
  rw [← Rat.num_div_den q, hden1, Nat.cast_one, div_one]
  have habs : |q.num| ≤ 1 := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hnum_le
  have hcases : q.num = -1 ∨ q.num = 0 ∨ q.num = 1 := by omega
  rcases hcases with h | h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (Or.inl (by simp [h]))
  · exact Or.inr (Or.inr (by simp [h]))

private lemma unit_odd_pow_eq_self {q : ℚ} (hq : q = -1 ∨ q = 0 ∨ q = 1)
    {n : ℕ} (hodd : Odd n) : q ^ n = q := by
  rcases hq with rfl | rfl | rfl
  · exact hodd.neg_one_pow
  · exact zero_pow hodd.pos.ne'
  · exact one_pow n

/-- Projective height lower bound `Real.log 2 ≤ Height.logHeight ![p.1, p.2, q.1, q.2]` for every
distinct collision `p ≠ q : ℚ × ℚ` of `z ↦ z.1 ^ n + 3 * z.2 ^ n` at odd `n`. -/
lemma logHeight_ge_log_two_of_odd_collision {p q : ℚ × ℚ} (hpq : p ≠ q)
    {n : ℕ} (hodd : Odd n) (heq : p.1 ^ n + 3 * p.2 ^ n = q.1 ^ n + 3 * q.2 ^ n) :
    Real.log 2 ≤ Height.logHeight ![p.1, p.2, q.1, q.2] := by
  set x : Fin 4 → ℚ := ![p.1, p.2, q.1, q.2]
  suffices hmul : 2 ≤ Height.mulHeight x by
    rw [Height.logHeight_eq_log_mulHeight]
    exact Real.log_le_log (by norm_num) hmul
  by_contra hnot
  have hlt : Height.mulHeight x < 2 := not_le.mp hnot
  have hx_ne : x ≠ 0 := by
    intro h0
    have hp1 : p.1 = 0 := congr_fun h0 0
    have hp2 : p.2 = 0 := congr_fun h0 1
    have hq1 : q.1 = 0 := congr_fun h0 2
    have hq2 : q.2 = 0 := congr_fun h0 3
    apply hpq
    ext <;> simp [hp1, hp2, hq1, hq2]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 4, x i₀ ≠ 0 := Function.ne_iff.mp hx_ne
  let y : Fin 4 → ℚ := (x i₀)⁻¹ • x
  have hy_i0 : y i₀ = 1 := inv_mul_cancel₀ hi₀
  have hmul_y : Height.mulHeight y < 2 := by
    dsimp only [y]
    rwa [Height.mulHeight_smul_eq_mulHeight x (inv_ne_zero hi₀)]
  have hy_unit : ∀ i : Fin 4, y i = -1 ∨ y i = 0 ∨ y i = 1 := by
    intro i
    refine rat_mem_unit_set_of_mulHeight₁_lt_two ?_
    rw [Height.mulHeight₁_eq_mulHeight]
    have hpair : ![y i, (1 : ℚ)] = y ∘ ![i, i₀] := by
      ext j
      fin_cases j
      · rfl
      · simp [hy_i0]
    rw [hpair]
    exact (Height.mulHeight_comp_le ![i, i₀] y).trans_lt hmul_y
  have hy_eq : (y 0) ^ n + 3 * (y 1) ^ n = (y 2) ^ n + 3 * (y 3) ^ n := by
    dsimp only [y, Pi.smul_apply, smul_eq_mul]
    simp only [mul_pow]
    have hscale : ((x i₀)⁻¹) ^ n * (x 0 ^ n + 3 * x 1 ^ n) =
        ((x i₀)⁻¹) ^ n * (x 2 ^ n + 3 * x 3 ^ n) := by
      dsimp only [x]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      change ((x i₀)⁻¹) ^ n * (p.1 ^ n + 3 * p.2 ^ n) =
          ((x i₀)⁻¹) ^ n * (q.1 ^ n + 3 * q.2 ^ n)
      rw [heq]
    linarith
  rw [unit_odd_pow_eq_self (hy_unit 0) hodd,
      unit_odd_pow_eq_self (hy_unit 1) hodd,
      unit_odd_pow_eq_self (hy_unit 2) hodd,
      unit_odd_pow_eq_self (hy_unit 3) hodd] at hy_eq
  have hy02 : y 0 = y 2 ∧ y 1 = y 3 := by
    rcases hy_unit 0 with h0 | h0 | h0 <;>
    rcases hy_unit 1 with h1 | h1 | h1 <;>
    rcases hy_unit 2 with h2 | h2 | h2 <;>
    rcases hy_unit 3 with h3 | h3 | h3 <;>
    (rw [h0, h1, h2, h3] at hy_eq ⊢; try norm_num at hy_eq; try simp)
  have hx02 : p.1 = q.1 := by
    have : x 0 = x 2 := by
      calc
        x 0 = x i₀ * y 0 := by dsimp only [y, Pi.smul_apply, smul_eq_mul]; field_simp [hi₀]
        _ = x i₀ * y 2 := by rw [hy02.1]
        _ = x 2 := by dsimp only [y, Pi.smul_apply, smul_eq_mul]; field_simp [hi₀]
    exact this
  have hx13 : p.2 = q.2 := by
    have : x 1 = x 3 := by
      calc
        x 1 = x i₀ * y 1 := by dsimp only [y, Pi.smul_apply, smul_eq_mul]; field_simp [hi₀]
        _ = x i₀ * y 3 := by rw [hy02.2]
        _ = x 3 := by dsimp only [y, Pi.smul_apply, smul_eq_mul]; field_simp [hi₀]
    exact this
  apply hpq
  ext
  · exact hx02
  · exact hx13

/-- Non-vanishing of all six 2-term subsums of `(p.1^n, 3*p.2^n, -q.1^n, -3*q.2^n)` for any
distinct rational collision `p ≠ q` at odd `n ≥ 3`. -/
lemma fourTerm_subsums_ne_zero_of_odd_collision {p q : ℚ × ℚ} (hpq : p ≠ q)
    {n : ℕ} (hodd : Odd n) (hn3 : 3 ≤ n)
    (heq : p.1 ^ n + 3 * p.2 ^ n = q.1 ^ n + 3 * q.2 ^ n) :
    let c : Fin 4 → ℚ := ![1, 3, -1, -3]
    let x : Fin 4 → ℚ := ![p.1, p.2, q.1, q.2]
    ∀ i j : Fin 4, i ≠ j → c i * x i ^ n + c j * x j ^ n ≠ 0 := by
  intro c x i j hij hsub
  have hn2 : 2 ≤ n := by omega
  have hinj_pow : Function.Injective (fun r : ℚ => r ^ n) := hodd.strictMono_pow.injective
  have hcase01 : p.1 ^ n + 3 * p.2 ^ n ≠ 0 := by
    intro h0
    obtain ⟨hp1, hp2⟩ := rat_pow_eq_pm_three_mul_pow_imp_zero p.1 p.2 hn2 (Or.inr (by linarith))
    have hq_zero : q.1 ^ n = -(3 * q.2 ^ n) := by
      rw [hp1, hp2, zero_pow (by omega), mul_zero, add_zero] at heq
      linarith
    obtain ⟨hq1, hq2⟩ := rat_pow_eq_pm_three_mul_pow_imp_zero q.1 q.2 hn2 (Or.inr hq_zero)
    exact hpq (Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm))
  have hcase02 : p.1 ^ n - q.1 ^ n ≠ 0 := by
    intro h0
    have hpq1 : p.1 = q.1 := hinj_pow (show p.1 ^ n = q.1 ^ n by linarith)
    have hpq2 : p.2 = q.2 := hinj_pow (show p.2 ^ n = q.2 ^ n by rw [hpq1] at heq; linarith)
    exact hpq (Prod.ext hpq1 hpq2)
  have hcase03 : p.1 ^ n - 3 * q.2 ^ n ≠ 0 := by
    intro h0
    obtain ⟨hp1, hq2⟩ := rat_pow_eq_pm_three_mul_pow_imp_zero p.1 q.2 hn2 (Or.inl (by linarith))
    have hrem : q.1 ^ n = 3 * p.2 ^ n := by
      rw [hp1, hq2, zero_pow (by omega), mul_zero, zero_add, add_zero] at heq
      exact heq.symm
    obtain ⟨hq1, hp2⟩ := rat_pow_eq_pm_three_mul_pow_imp_zero q.1 p.2 hn2 (Or.inl hrem)
    exact hpq (Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm))
  have hcase12 : 3 * p.2 ^ n - q.1 ^ n ≠ 0 := by
    intro h0
    obtain ⟨hq1, hp2⟩ := rat_pow_eq_pm_three_mul_pow_imp_zero q.1 p.2 hn2 (Or.inl (by linarith))
    have hrem : p.1 ^ n = 3 * q.2 ^ n := by
      rw [hq1, hp2, zero_pow (by omega), mul_zero, add_zero, zero_add] at heq
      exact heq
    obtain ⟨hp1, hq2⟩ := rat_pow_eq_pm_three_mul_pow_imp_zero p.1 q.2 hn2 (Or.inl hrem)
    exact hpq (Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm))
  have hcase13 : 3 * p.2 ^ n - 3 * q.2 ^ n ≠ 0 := by
    intro h0
    have hpq2 : p.2 = q.2 := hinj_pow (show p.2 ^ n = q.2 ^ n by linarith)
    have hpq1 : p.1 = q.1 := hinj_pow (show p.1 ^ n = q.1 ^ n by rw [hpq2] at heq; linarith)
    exact hpq (Prod.ext hpq1 hpq2)
  have hcase23 : -q.1 ^ n - 3 * q.2 ^ n ≠ 0 := by
    intro h0
    obtain ⟨hq1, hq2⟩ := rat_pow_eq_pm_three_mul_pow_imp_zero q.1 q.2 hn2 (Or.inr (by linarith))
    have hp_zero : p.1 ^ n = -(3 * p.2 ^ n) := by
      rw [hq1, hq2, zero_pow (by omega), mul_zero, add_zero] at heq
      linarith
    obtain ⟨hp1, hp2⟩ := rat_pow_eq_pm_three_mul_pow_imp_zero p.1 p.2 hn2 (Or.inr hp_zero)
    exact hpq (Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm))
  fin_cases i <;> fin_cases j <;> simp [c, x] at hij hsub
  · exact hcase01 (by linarith)
  · exact hcase02 (by linarith)
  · exact hcase03 (by linarith)
  · exact hcase01 (by linarith)
  · exact hcase12 (by linarith)
  · exact hcase13 (by linarith)
  · exact hcase02 (by linarith)
  · exact hcase12 (by linarith)
  · exact hcase23 (by linarith)
  · exact hcase03 (by linarith)
  · exact hcase13 (by linarith)
  · exact hcase23 (by linarith)

private lemma one_lt_two_mul_log_two : (1 : ℝ) < 2 * Real.log 2 := by
  have h1 : (2 : ℝ) / 3 ≤ Real.exp (-(1 : ℝ) / 3) := by
    have := Real.add_one_le_exp (-(1 : ℝ) / 3)
    linarith
  have hcube : ((2 : ℝ) / 3) ^ (3 : ℕ) ≤ (Real.exp (-(1 : ℝ) / 3)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) h1 3
  rw [← Real.exp_nat_mul] at hcube
  have hexp_neg1 : (Real.exp (-(1 : ℝ) / 3 * 3)) = (Real.exp 1)⁻¹ := by
    rw [show (-(1 : ℝ) / 3) * (3 : ℝ) = -1 by ring, Real.exp_neg]
  change ((2 : ℝ) / 3) ^ 3 ≤ Real.exp ((3 : ℝ) * (-(1 : ℝ) / 3)) at hcube
  rw [show (3 : ℝ) * (-(1 : ℝ) / 3) = -1 by ring, Real.exp_neg] at hcube
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_lt4 : Real.exp 1 < 4 := by
    have h8 : (8 : ℝ) / 27 * Real.exp 1 ≤ 1 := by
      calc
        (8 : ℝ) / 27 * Real.exp 1 = ((2 : ℝ) / 3) ^ 3 * Real.exp 1 := by norm_num
        _ ≤ (Real.exp 1)⁻¹ * Real.exp 1 :=
          mul_le_mul_of_nonneg_right hcube hexp_pos.le
        _ = 1 := inv_mul_cancel₀ hexp_pos.ne'
    linarith
  have hlog : Real.log (Real.exp 1) < Real.log ((2 : ℝ) ^ (2 : ℕ)) := by
    refine Real.log_lt_log hexp_pos ?_
    norm_num
    exact hexp_lt4
  rwa [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog

/-- **Unconditional Bridge From `FourTermEquation.Statement` to `FueterPolyaConjecture.RatInjective`**:
Alpöge's `FourTermEquation.Statement` (`OffLines`) over `F = ℚ` unconditionally implies
`RatInjective (ack 13 31)`: for every odd `n > ack 13 31`, `(x, y) ↦ x ^ n + 3 * y ^ n` is
injective on `ℚ × ℚ`. -/
theorem fourTermEquation_implies_ratInjective_ack
    (hFour : FourTermEquationStatement) : RatInjective (ack 13 31) := by
  intro n hodd hn p q heq
  by_contra hpq
  have hack_ge : 7 ≤ ack 13 31 := by
    have h1 := add_add_one_le_ack 13 31
    omega
  have hn7 : 7 ≤ n := by omega
  have hn8 : n ≠ 8 := by
    rintro rfl
    rcases hodd with ⟨k, hk⟩
    omega
  let c : Fin 4 → ℚ := ![1, 3, -1, -3]
  let x : Fin 4 → ℚ := ![p.1, p.2, q.1, q.2]
  have hc_ne : ∀ i : Fin 4, c i ≠ 0 := by
    intro i
    fin_cases i <;> simp [c]
  have hsum : ∑ i : Fin 4, c i * x i ^ n = 0 := by
    simp [Fin.sum_univ_four, c, x]
    linarith
  have hsub : ∀ i j : Fin 4, i ≠ j → c i * x i ^ n + c j * x j ^ n ≠ 0 :=
    fourTerm_subsums_ne_zero_of_odd_collision hpq hodd (by omega) heq
  have hbound : HeightLe 29 n c x := hFour ℚ n hn7 hn8 c x hc_ne hsum hsub
  unfold HeightLe at hbound
  -- Lower bound on LHS: n * log 2 ≤ n * logHeight x
  have hlhs : (n : ℝ) * Real.log 2 ≤ (n : ℝ) * Height.logHeight x :=
    mul_le_mul_of_nonneg_left (logHeight_ge_log_two_of_odd_collision hpq hodd heq)
      (Nat.cast_nonneg n)
  -- Upper bound on logHeight c⁻¹ ≤ log 3 via decide on gcd ![3, 1, -3, -1] = 1
  have hcinv_height : Height.logHeight c⁻¹ ≤ Real.log 3 := by
    let z : Fin 4 → ℤ := ![3, 1, -3, -1]
    have hcinv_eq : c⁻¹ = (3⁻¹ : ℚ) • ((Int.cast : ℤ → ℚ) ∘ z) := by
      ext i
      fin_cases i <;> simp [c, z]
    rw [hcinv_eq, Height.logHeight_smul_eq_logHeight _ (by norm_num : (3⁻¹ : ℚ) ≠ 0)]
    have hgcd : (Finset.univ : Finset (Fin 4)).gcd z = 1 := by decide
    rw [Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd]
    have hsup : (⨆ i : Fin 4, |z i|) ≤ 3 := by
      refine ciSup_le fun i => ?_
      fin_cases i <;> norm_num [z]
    have hsup_pos : (0 : ℝ) < ((⨆ i : Fin 4, |z i| : ℤ) : ℝ) := by
      have h1 : (1 : ℤ) ≤ ⨆ i : Fin 4, |z i| :=
        Finite.le_ciSup_of_le (1 : Fin 4) (by norm_num [z])
      exact_mod_cast (zero_lt_one.trans_le h1)
    exact Real.log_le_log hsup_pos (by exact_mod_cast hsup)
  have hcount_le :
      (fourTermCount fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) =>
        ∃ i : Fin 4, v.valuation ℚ (c i) ≠ 1) ≤ 2 * Real.log 3 := by
    unfold fourTermCount
    have hif :
        (∑ᶠ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
          (_ : ∃ i : Fin 4, v.valuation ℚ (c i) ≠ 1),
          Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
        ∑ᶠ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)),
          if ∃ i : Fin 4, v.valuation ℚ (c i) ≠ 1 then
            Real.log (Ideal.absNorm v.asIdeal : ℝ)
          else 0 := by
      refine finsum_congr fun v => ?_
      by_cases hv : ∃ i : Fin 4, v.valuation ℚ (c i) ≠ 1 <;> simp [hv]
    rw [hif, ← finsum_comp_equiv (NumberField.FinitePlace.equivHeightOneSpectrum (K := ℚ))]
    have hfin3 : (Function.mulSupport fun w : NumberField.FinitePlace ℚ => w (3 : ℚ)).Finite :=
      NumberField.FinitePlace.hasFiniteMulSupport (by norm_num : (3 : ℚ) ≠ 0)
    let S3 : Finset (NumberField.FinitePlace ℚ) := hfin3.toFinset
    have hterm :
        (fun w : NumberField.FinitePlace ℚ =>
          if ∃ i : Fin 4,
              (NumberField.FinitePlace.equivHeightOneSpectrum w).valuation ℚ (c i) ≠ 1 then
            Real.log (Ideal.absNorm (NumberField.FinitePlace.equivHeightOneSpectrum w).asIdeal : ℝ)
          else 0) =
        (fun w : NumberField.FinitePlace ℚ =>
          if w ∈ S3 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) else 0) := by
      ext w
      rw [NumberField.FinitePlace.equivHeightOneSpectrum_apply]
      have hiff : (∃ i : Fin 4, w.maximalIdeal.valuation ℚ (c i) ≠ 1) ↔ w ∈ S3 := by
        have hw3 : w.maximalIdeal.valuation ℚ (3 : ℚ) ≠ 1 ↔ w ∈ S3 := by
          rw [ne_eq, heightOneSpectrum_valuation_eq_one_iff,
            NumberField.FinitePlace.mk_maximalIdeal]
          rw [Set.Finite.mem_toFinset hfin3, Function.mem_mulSupport]
        rw [← hw3]
        constructor
        · rintro ⟨i, hi⟩
          fin_cases i
          · simp [c] at hi
          · simpa [c] using hi
          · simp [c, Valuation.map_neg] at hi
          · simpa [c, Valuation.map_neg] using hi
        · intro h3
          exact ⟨1, by simpa [c] using h3⟩
      by_cases hw : w ∈ S3
      · simp [hw, hiff.mpr hw]
      · have hnot : ¬ ∃ i : Fin 4, w.maximalIdeal.valuation ℚ (c i) ≠ 1 :=
          fun h => hw (hiff.mp h)
        simp [hw, hnot]
    rw [hterm, finsum_eq_sum_of_support_subset _ (s := S3)]
    · have hsum_S3 :
          (∑ w ∈ S3, if w ∈ S3 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) else 0) =
            ∑ w ∈ S3, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) :=
        Finset.sum_congr rfl fun w hw => by simp [hw]
      rw [hsum_S3]
      have h3_height : Height.logHeight₁ (3 : ℚ) = Real.log 3 := by
        simpa using Rat.logHeight₁_natCast 3
      calc
        (∑ w ∈ S3, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ))
          ≤ 2 * Height.logHeight₁ (3 : ℚ) :=
            sum_log_absNorm_le_two_mul_logHeight₁ (by norm_num) S3
              (fun w hw => (Function.mem_mulSupport).mp ((Set.Finite.mem_toFinset hfin3).mp hw))
        _ = 2 * Real.log 3 := by rw [h3_height]
    · intro w hw
      rw [Function.mem_support] at hw
      by_contra hnot
      have hw_not : w ∉ S3 := fun hm => hnot (Finset.mem_coe.mpr hm)
      simp [hw_not] at hw
  rw [Module.finrank_self ℚ, NumberField.discr_rat, Int.cast_one, abs_one, Real.log_one, add_zero,
    mul_one] at hbound
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_lt : Real.log 3 < 2 * Real.log 2 := by
    have : Real.log 3 < Real.log ((2 : ℝ) ^ (2 : ℕ)) := Real.log_lt_log (by norm_num) (by norm_num)
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have h1_lt : (1 : ℝ) < 2 * Real.log 2 := one_lt_two_mul_log_two
  have hrhs_lt :
      Height.logHeight c⁻¹ +
        ((ack 13 28 : ℝ) *
          (fourTermCount fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) =>
            ∃ i : Fin 4, v.valuation ℚ (c i) ≠ 1) +
          (ack 13 (1 + 29) : ℝ)) ≤
        ((2 + 4 * ack 13 28 + 2 * ack 13 30 : ℕ) : ℝ) * Real.log 2 := by
    push_cast
    have ha28 : (0 : ℝ) ≤ (ack 13 28 : ℝ) := Nat.cast_nonneg _
    have ha30 : (0 : ℝ) ≤ (ack 13 30 : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hn_real : (n : ℝ) ≤ (2 + 4 * ack 13 28 + 2 * ack 13 30 : ℕ) := by
    have hmul_le : (n : ℝ) * Real.log 2 ≤
        ((2 + 4 * ack 13 28 + 2 * ack 13 30 : ℕ) : ℝ) * Real.log 2 :=
      (hlhs.trans hbound).trans hrhs_lt
    exact le_of_mul_le_mul_right hmul_le hlog2_pos
  have hn_nat : n ≤ 2 + 4 * ack 13 28 + 2 * ack 13 30 := by exact_mod_cast hn_real
  -- Compare 2 + 4 * ack 13 28 + 2 * ack 13 30 ≤ ack 13 31
  have ha28_le : ack 13 28 ≤ ack 13 30 := ack_mono_right 13 (by omega)
  have ha30_ge : 4 ≤ ack 13 30 := by
    have := add_add_one_le_ack 13 30
    omega
  have h8_le : 2 + 4 * ack 13 28 + 2 * ack 13 30 ≤ 8 * ack 13 30 := by omega
  have h8_ack3 : 8 * ack 13 30 ≤ ack 3 (ack 13 30) := by
    set A := ack 13 30
    rw [ack_three]
    have hA4 : 4 ≤ A := ha30_ge
    have hpow : 8 * A + 3 ≤ 2 ^ (A + 3) := by
      have hsplit : A + 3 = 7 + (A - 4) := by omega
      rw [hsplit, Nat.pow_add]
      have hlt : A - 4 < 2 ^ (A - 4) := Nat.lt_two_pow_self
      have h1 : 1 ≤ 2 ^ (A - 4) := Nat.one_le_two_pow
      have h128 : 2 ^ 7 = 128 := by norm_num
      rw [h128]
      nlinarith
    omega
  have hack31 : ack 3 (ack 13 30) ≤ ack 13 31 := by
    calc
      ack 3 (ack 13 30) ≤ ack 12 (ack 13 30) := ack_le_ack (by omega) le_rfl
      _ = ack 13 31 := (ack_succ_succ 12 30).symm
  omega

/-! ## Section 4: Degree-`N = 3` Mahler Family Refutation & Vanishing-Subsum Obstruction -/

/-- Coefficient tuple `(1, 1, 1, -1)` for Mahler's degree-3 identity. -/
def mahlerCoeffs : Fin 4 → ℚ := ![1, 1, 1, -1]

/-- Mahler's 1-parameter cubic family `(9 t⁴, 3 t - 9 t⁴, 1 - 9 t³, 1)`. -/
def mahlerFamily (t : ℕ) : Fin 4 → ℚ :=
  ![9 * (t : ℚ) ^ 4, 3 * (t : ℚ) - 9 * (t : ℚ) ^ 4, 1 - 9 * (t : ℚ) ^ 3, 1]

lemma mahlerFamily_sum_cubes (t : ℕ) :
    ∑ i : Fin 4, mahlerCoeffs i * (mahlerFamily t i) ^ 3 = 0 := by
  simp [Fin.sum_univ_four, mahlerCoeffs, mahlerFamily]
  ring

lemma mahlerFamily_subsums_ne_zero {t : ℕ} (ht : 2 ≤ t) :
    ∀ i j : Fin 4, i ≠ j →
      mahlerCoeffs i * (mahlerFamily t i) ^ 3 + mahlerCoeffs j * (mahlerFamily t j) ^ 3 ≠ 0 := by
  have ht_q : (2 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
  have ht3 : (8 : ℚ) ≤ (t : ℚ) ^ 3 := by
    have : (2 : ℚ) ^ 3 ≤ (t : ℚ) ^ 3 := pow_le_pow_left₀ (by norm_num) ht_q 3
    linarith
  have ht4_gt : (t : ℚ) ^ 3 * 2 ≤ (t : ℚ) ^ 4 := by
    calc
      (t : ℚ) ^ 3 * 2 ≤ (t : ℚ) ^ 3 * (t : ℚ) :=
        mul_le_mul_of_nonneg_left ht_q (by positivity)
      _ = (t : ℚ) ^ 4 := by ring
  have hord1 : (1 : ℚ) < 9 * (t : ℚ) ^ 3 - 1 := by linarith
  have hord2 : 9 * (t : ℚ) ^ 3 - 1 < 9 * (t : ℚ) ^ 4 - 3 * (t : ℚ) := by nlinarith
  have hord3 : 9 * (t : ℚ) ^ 4 - 3 * (t : ℚ) < 9 * (t : ℚ) ^ 4 := by linarith
  have hpow_lt : ∀ {a b : ℚ}, 0 ≤ a → a < b → a ^ 3 < b ^ 3 := fun ha hab =>
    pow_lt_pow_left₀ hab ha (by decide)
  have hc1 : (1 : ℚ) ^ 3 < (9 * (t : ℚ) ^ 3 - 1) ^ 3 := hpow_lt (by norm_num) hord1
  have hc2 : (9 * (t : ℚ) ^ 3 - 1) ^ 3 < (9 * (t : ℚ) ^ 4 - 3 * (t : ℚ)) ^ 3 :=
    hpow_lt (by linarith) hord2
  have hc3 : (9 * (t : ℚ) ^ 4 - 3 * (t : ℚ)) ^ 3 < (9 * (t : ℚ) ^ 4) ^ 3 :=
    hpow_lt (by linarith) hord3
  have hneg1 : (3 * (t : ℚ) - 9 * (t : ℚ) ^ 4) ^ 3 = -((9 * (t : ℚ) ^ 4 - 3 * (t : ℚ)) ^ 3) := by
    ring
  have hneg2 : (1 - 9 * (t : ℚ) ^ 3) ^ 3 = -((9 * (t : ℚ) ^ 3 - 1) ^ 3) := by ring
  intro i j hij h0
  fin_cases i <;> fin_cases j <;> simp [mahlerCoeffs, mahlerFamily] at hij h0 <;> linarith

lemma mahlerFamily_logHeight_ge {t : ℕ} (ht : 1 ≤ t) :
    Real.log (9 * (t : ℝ) ^ 4) ≤ Height.logHeight (mahlerFamily t) := by
  have hproj : ![(9 * (t : ℚ) ^ 4), (1 : ℚ)] = mahlerFamily t ∘ ![0, 3] := by
    ext j
    fin_cases j <;> rfl
  have hle : Height.logHeight₁ (9 * (t : ℚ) ^ 4) ≤ Height.logHeight (mahlerFamily t) := by
    rw [Height.logHeight₁_eq_logHeight, hproj]
    exact Height.logHeight_comp_le ![0, 3] (mahlerFamily t)
  have hnat : (9 * (t : ℚ) ^ 4) = ((9 * t ^ 4 : ℕ) : ℚ) := by push_cast; ring
  have hnz : NeZero (9 * t ^ 4) := ⟨by positivity⟩
  rw [hnat, Rat.logHeight₁_natCast (9 * t ^ 4)] at hle
  simpa [Nat.cast_mul, Nat.cast_pow] using hle

/-- **Degree-`N = 3` Mahler Barrier Against `FourTermEquation.OffLines`**:
At `N = 3`, for every real bound `B : ℝ`, there exists `t ≥ 2` such that `mahlerFamily t` over `ℚ`
satisfies all hypotheses of `OffLines` (`∀ i, c i ≠ 0`, `∑ i, c i * x i ^ 3 = 0`, and all six
2-term subsums `c i * x i ^ 3 + c j * x j ^ 3 ≠ 0`), while `B < Height.logHeight (mahlerFamily t)`. -/
theorem fourTerm_degree_three_mahler_unbounded_height (B : ℝ) :
    ∃ t : ℕ, 2 ≤ t ∧
      (∀ i : Fin 4, mahlerCoeffs i ≠ 0) ∧
      (∑ i : Fin 4, mahlerCoeffs i * (mahlerFamily t i) ^ 3 = 0) ∧
      (∀ i j : Fin 4, i ≠ j →
        mahlerCoeffs i * (mahlerFamily t i) ^ 3 +
          mahlerCoeffs j * (mahlerFamily t j) ^ 3 ≠ 0) ∧
      B < Height.logHeight (mahlerFamily t) := by
  obtain ⟨t, ht_gt⟩ := exists_nat_gt (max 2 (Real.exp B))
  have ht2 : 2 ≤ t := by
    have : (2 : ℝ) < (t : ℝ) := (le_max_left _ _).trans_lt ht_gt
    exact_mod_cast this.le
  refine ⟨t, ht2, fun i => by fin_cases i <;> simp [mahlerCoeffs],
    mahlerFamily_sum_cubes t, mahlerFamily_subsums_ne_zero ht2, ?_⟩
  have hexp_lt : Real.exp B < 9 * (t : ℝ) ^ 4 := by
    have ht_exp : Real.exp B < (t : ℝ) := (le_max_right _ _).trans_lt ht_gt
    have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    have ht3_ge1 : (1 : ℝ) ≤ (t : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have ht4 : (t : ℝ) ≤ 9 * (t : ℝ) ^ 4 := by nlinarith
    linarith
  have hB_lt : B < Real.log (9 * (t : ℝ) ^ 4) := by
    rw [← Real.log_exp B]
    exact Real.log_lt_log (Real.exp_pos B) hexp_lt
  exact hB_lt.trans_le (mahlerFamily_logHeight_ge (by omega))

/-- In particular, for every `n : ℕ`, `HeightLe n 3` fails on `mahlerCoeffs` and `mahlerFamily t`
for suitable `t ≥ 2`. -/
theorem not_fourTerm_degree_three_heightLe (n : ℕ) :
    ∃ t : ℕ, 2 ≤ t ∧
      (∀ i : Fin 4, mahlerCoeffs i ≠ 0) ∧
      (∑ i : Fin 4, mahlerCoeffs i * (mahlerFamily t i) ^ 3 = 0) ∧
      (∀ i j : Fin 4, i ≠ j →
        mahlerCoeffs i * (mahlerFamily t i) ^ 3 +
          mahlerCoeffs j * (mahlerFamily t j) ^ 3 ≠ 0) ∧
      ¬ HeightLe n 3 mahlerCoeffs (mahlerFamily t) := by
  let RHS : ℝ :=
    Height.logHeight mahlerCoeffs⁻¹ +
      ((ack 13 28 : ℝ) *
          (fourTermCount fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) =>
            ∃ i : Fin 4, v.valuation ℚ (mahlerCoeffs i) ≠ 1) +
        (ack 13 (Module.finrank ℚ ℚ + n) : ℝ) * (1 + Real.log |(NumberField.discr ℚ : ℝ)|))
  obtain ⟨t, ht2, hc, hsum, hsub, hgt⟩ := fourTerm_degree_three_mahler_unbounded_height RHS
  refine ⟨t, ht2, hc, hsum, hsub, ?_⟩
  unfold HeightLe
  change ¬ ((3 : ℝ) * Height.logHeight (mahlerFamily t) ≤ RHS)
  have hnn : 0 ≤ Height.logHeight (mahlerFamily t) := Height.logHeight_nonneg _
  linarith

/-- Diagonal coefficients `(1, -1, 1, -1)` and family `(1, 1, m, m)` demonstrating necessity of
the 6-pair subsum non-degeneracy hypothesis for all exponents `N ≥ 1`. -/
def diagCoeffs : Fin 4 → ℚ := ![1, -1, 1, -1]

def diagFamily (m : ℕ) : Fin 4 → ℚ := ![1, 1, (m : ℚ), (m : ℚ)]

theorem fourTerm_vanishing_subsum_unbounded_height (N : ℕ) (B : ℝ) :
    ∃ m : ℕ, 2 ≤ m ∧
      (∀ i : Fin 4, diagCoeffs i ≠ 0) ∧
      (∑ i : Fin 4, diagCoeffs i * (diagFamily m i) ^ N = 0) ∧
      B < Height.logHeight (diagFamily m) := by
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (max 2 (Real.exp B))
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) < (m : ℝ) := (le_max_left _ _).trans_lt hm_gt
    exact_mod_cast this.le
  refine ⟨m, hm2, fun i => by fin_cases i <;> simp [diagCoeffs], ?_, ?_⟩
  · simp [Fin.sum_univ_four, diagCoeffs, diagFamily]
  · have hproj : ![(m : ℚ), (1 : ℚ)] = diagFamily m ∘ ![2, 0] := by
      ext j
      fin_cases j <;> rfl
    have hle : Height.logHeight₁ (m : ℚ) ≤ Height.logHeight (diagFamily m) := by
      rw [Height.logHeight₁_eq_logHeight, hproj]
      exact Height.logHeight_comp_le ![2, 0] (diagFamily m)
    have hnz : NeZero m := ⟨by omega⟩
    rw [Rat.logHeight₁_natCast m] at hle
    have hB_lt : B < Real.log (m : ℝ) := by
      rw [← Real.log_exp B]
      exact Real.log_lt_log (Real.exp_pos B) ((le_max_right _ _).trans_lt hm_gt)
    exact hB_lt.trans_le hle

end TruthMines.FueterPolyaAndFourTermSubspace
