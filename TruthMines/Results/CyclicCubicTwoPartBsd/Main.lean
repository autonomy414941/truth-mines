module

public import TruthMines.Results.CyclicCubicTwoPartBsd.Defs
public import TruthMines.Results.CyclicCubicTwoPartBsd.CyclicCubicStructureAndClassOne
public import TruthMines.Results.CyclicCubicTwoPartBsd.NumberFieldTwoDescentEquivalence
public import TruthMines.Results.CyclicCubicTwoPartBsd.NumberFieldTamagawaAndTorsion
public import TruthMines.Results.CyclicCubicTwoPartBsd.X024ModularSymbolsAndTwistDichotomy

/-!
# Cubic/Sextic Twist Central `L`-Value Mod-`2` Dichotomy, `2`-Descent / Class-Number Parity Equivalence, and `2`-Adic BSD Leading-Term Valuation Over Totally Real Cyclic Cubic Fields

Establishes four theorems on entire Hasse–Weil `L`-continuations, central `L`-value mod-`2`
factorizations, bidirectional `2`-descent / class-number parity equivalences on
`ContinuousCohomology.tateShafarevich`, `2`-adic BSD leading-coefficient valuation identities, and
conditional / finitely instantiated `2`-part Strong Birch–Swinnerton-Dyer formulas over
prime-conductor totally real cyclic cubic number fields `CyclicCubicField p ⊂ ℚ(ζ_p)^+`
(`p` prime, `p ≡ 1 (mod 3)`):

1. **`x024_cubicTwist_entireL_and_analyticNat`**:
   Directly from the explicit weight-`2` level-`24` theta-block cusp form `x024CuspForm ∈ S₂(Γ₀(24))`
   and cubic character twists in `S₂(Γ₁(24 p²))` (with zero Wiles–BCDT or cyclic base-change
   hypotheses), both `x024Curve` (`X₀(24)`, Cremona `24a1`) over `ℚ` and
   `E_p := x024Curve.baseChange (CyclicCubicField p)` over every prime-conductor cyclic cubic field
   `K_p = CyclicCubicField p` (`p % 3 = 1`) are global minimal Weierstrass models admitting entire
   Hasse–Weil `L`-continuations (`modularHasseWeilL 24 x024CuspForm` and
   `x024CyclicCubicEntireL p hp3`) satisfying `(8 : ℂ) * L(X₀(24) / ℚ, 1) = Ω_ℝ(X₀(24))` and
   `(8 : ℂ) * L(X₀(24) / K_p, 1) = N_p · Ω(X₀(24) / K_p)` for the canonical Eisenstein-norm factor
   `N_p = x024CyclicCubicFactor p hp3 : ℕ`, with explicit values `(N_7, N_{13}, N_{19}) = (1, 1, 9)`.
2. **`x024_sexticTwist_mod_two_dichotomy`**:
   - **Purely over `ℚ` (`p`-independent normalization & non-triviality)**: For every prime `q` with
     `q % 24 = 5`, `x024Twist q` is a global minimal model over `ℚ` with positive real period and
     entire Hasse–Weil `L`-continuation `x024TwistEntireL q` satisfying
     `x024TwistEntireL q 1 = M_q · Ω_ℝ(x024Twist q)` for the canonical `p`-independent odd integer
     `M_q = x024TwistRatFactor q : ℤ` (`¬ ((2 : ℤ) ∣ M_q)`), with explicit values
     `(M_5, M_{29}, M_{53}, M_{101}) = (1, 1, 9, 1)` (`M_{53} = 9 ≠ 1`).
   - **Over `K_p = CyclicCubicField p`**: For every prime `p` (`p % 3 = 1`) and every prime `q ≠ p`
     (`q % 24 = 5`), `E_{p, q} := (x024Twist q).baseChange K_p` is a global minimal model over
     `𝓞 K_p` whose entire Hasse–Weil `L`-continuation `x024TwistCyclicCubicEntireL p q hp3` satisfies
     `L(E_{p, q} / K_p, 1) = (M_q · N_{p, q}) · Ω(E_{p, q} / K_p)` for the **same `p`-independent
     `M_q = x024TwistRatFactor q`** and `N_{p, q} = x024SexticFactor p q hp3 : ℕ`, with
     `4 ∣ N_{p, q}` whenever `q` splits in `K_p` and
     `¬ (2 ∣ N_{p, q}) ↔ ¬ (2 ∣ x024CyclicCubicFactor p hp3)` whenever `q` is inert in `K_p`.
3. **`cyclicCubic_twoDescent_classNumber_equiv_and_twoPartStrongBsd`**:
   Whenever `p` is prime with `p % 3 = 1` and `2, 3` are inert in `K_p = CyclicCubicField p`:
   - `E_p` has `(numberFieldGlobalTamagawa E_p, numberFieldTorsionCard E_p) = (8, 8)` and satisfies
     the exact bidirectional `2`-descent / class-number parity equivalence
     `¬ (2 ∣ NumberField.classNumber K_p) ↔ ((∀ P, IsOfFinAddOrder P) ∧ Subsingleton (numberFieldShaPrimary E_p 2))`,
     while for every prime `q ≠ p` (`q % 24 = 5`) inert in `K_p`, `E_{p, q}` has
     `(numberFieldGlobalTamagawa E_{p, q}, numberFieldTorsionCard E_{p, q}) = (16, 4)` and satisfies
     `¬ (2 ∣ NumberField.classNumber K_p) ↔ ((∀ P, IsOfFinAddOrder P) ∧ Subsingleton (numberFieldShaPrimary E_{p, q} 2))`;
   - Under the explicit parity hypotheses `¬ (2 ∣ NumberField.classNumber K_p)` and
     `¬ (2 ∣ x024CyclicCubicFactor p hp3)` (in addition to `2, 3` inert in `K_p`), `E_p` has
     explicit Mordell–Weil rank `0`
     (`IsNumberFieldMordellWeilBasisModTorsion E_p (emptyMordellWeilBasis E_p)`),
     `Subsingleton (numberFieldShaPrimary E_p 2)`, `NumberFieldWeakBsdFor E_p`, and
     `NumberFieldStrongBsdAtPrimeFor E_p 2`; moreover, every inert prime `q ≠ p` (`q % 24 = 5`)
     gives `E_{p, q}` with explicit Mordell–Weil rank `0`,
     `Subsingleton (numberFieldShaPrimary E_{p, q} 2)`, `NumberFieldWeakBsdFor E_{p, q}`, exact
     `2`-adic leading-coefficient valuation equality
     `padicValRat 2 (M_q · N_{p, q}) = padicValRat 2 ((#Ш[2^∞] · Tam) / (#E_tors)²)`, and
     positivity-conditioned `0 < x024TwistRatFactor q → NumberFieldStrongBsdAtPrimeFor E_{p, q} 2`.
4. **`infinite_nonIsomorphic_nonCm_bsd_over_cyclicCubic`**:
   Under `2, 3` inert in `K_p`, `¬ (2 ∣ NumberField.classNumber K_p)`, and
   `¬ (2 ∣ x024CyclicCubicFactor p hp3)`, establishes infinitude, non-integrality of
   `j = 35152 / 9` (non-CM), explicit rank `0`, `Subsingleton (numberFieldShaPrimary · 2)`,
   `NumberFieldWeakBsdFor`, exact `padicValRat 2` leading-coefficient valuation equality,
   positivity-conditioned `0 < x024TwistRatFactor q → NumberFieldStrongBsdAtPrimeFor · 2`, and
   pairwise `K_p`-non-isomorphism across
   `S_p = {q | q.Prime ∧ q ≠ p ∧ q % 24 = 5 ∧ IsInertPrimeInNumberField K_p q}`, together with
   complete hypothesis-free `NumberFieldStrongBsdAtPrimeFor · 2` on the finite explicit family of
   `3` untwisted base curves (`p ∈ {7, 13, 19}`, where `[K_p : ℚ] = 3`, `h(K_p) = 1`, `2, 3` inert,
   `(N_7, N_{13}, N_{19}) = (1, 1, 9)`) and all `9` explicit inert twisted pairs
   `(p, q) ∈ {(7, 5), (7, 53), (7, 101), (13, 29), (13, 101), (19, 5), (19, 29), (19, 53), (19, 101)}`
   (`M_q ∈ {1, 9} > 0`, `12` curves in total).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine NumberField
open scoped Classical

namespace TruthMines.CyclicCubicTwoPartBsd

private instance instFactTwoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
/-- **Main Theorem 1 (Unconditional Entire Hasse–Weil `L`-Continuation and Canonical Central
`L`-Value Normalization Over `ℚ` and `CyclicCubicField p`)**:
1. Over `ℚ`, `x024Curve` (`X₀(24)`, Cremona `24a1`) is a global minimal Weierstrass model with
   `0 < realWeierstrassPeriod (x024Curve.map (algebraMap ℚ ℝ))`, entire Hasse–Weil `L`-continuation
   `modularHasseWeilL 24 x024CuspForm`, and exact period identity
   `(8 : ℂ) * modularHasseWeilL 24 x024CuspForm 1 = realWeierstrassPeriod (x024Curve.map (algebraMap ℚ ℝ))`.
2. For every prime `p` with `p % 3 = 1`, `E_p := x024Curve.baseChange (CyclicCubicField p)` is a
   global minimal Weierstrass model over `𝓞 (CyclicCubicField p)` whose native Mathlib Hasse–Weil
   `L`-series `E_p.LSeries` admits the entire analytic continuation `x024CyclicCubicEntireL p hp3`
   satisfying
   `(8 : ℂ) * x024CyclicCubicEntireL p hp3 1 = ((x024CyclicCubicFactor p hp3 : ℝ) * globalMinimalArchimedeanPeriod E_p : ℂ)`.
3. On the explicit conductors `p ∈ {7, 13, 19}`,
   `(x024CyclicCubicFactor 7 _, x024CyclicCubicFactor 13 _, x024CyclicCubicFactor 19 _) = (1, 1, 9)`. -/
theorem x024_cubicTwist_entireL_and_analyticNat :
    (IsNumberFieldGlobalMinimalModel x024Curve ∧
      0 < realWeierstrassPeriod (x024Curve.map (algebraMap ℚ ℝ)) ∧
      HasEntireNumberFieldHasseWeilL x024Curve (modularHasseWeilL 24 x024CuspForm) ∧
      (8 : ℂ) * modularHasseWeilL 24 x024CuspForm 1 =
        (realWeierstrassPeriod (x024Curve.map (algebraMap ℚ ℝ)) : ℂ)) ∧
    (∀ (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1),
      letI : NeZero p := ⟨hp.out.ne_zero⟩
      let E_p : WeierstrassCurve (CyclicCubicField p) :=
        x024Curve.baseChange (CyclicCubicField p)
      IsNumberFieldGlobalMinimalModel E_p ∧
      HasEntireNumberFieldHasseWeilL E_p (x024CyclicCubicEntireL p hp3) ∧
      (8 : ℂ) * x024CyclicCubicEntireL p hp3 1 =
        (((x024CyclicCubicFactor p hp3 : ℝ) * globalMinimalArchimedeanPeriod E_p : ℝ) : ℂ)) ∧
    (letI : Fact (Nat.Prime 7) := ⟨by decide⟩
     letI : Fact (Nat.Prime 13) := ⟨by decide⟩
     letI : Fact (Nat.Prime 19) := ⟨by decide⟩
     x024CyclicCubicFactor 7 (by decide) = 1 ∧
     x024CyclicCubicFactor 13 (by decide) = 1 ∧
     x024CyclicCubicFactor 19 (by decide) = 9) := by
  refine ⟨⟨isNumberFieldGlobalMinimalModel_x024Curve_rat,
    realWeierstrassPeriod_x024Curve_pos,
    hasEntireNumberFieldHasseWeilL_x024Curve,
    eight_mul_modularHasseWeilL_x024CuspForm_one⟩, ?_, x024CyclicCubicFactor_explicit⟩
  intro p hp hp3
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  exact ⟨isNumberFieldGlobalMinimalModel_x024Curve_cyclicCubic p hp3,
    hasEntireNumberFieldHasseWeilL_x024Curve_cyclicCubic p hp3,
    eight_mul_x024CyclicCubicEntireL_one_eq p hp3⟩

/-- **Main Theorem 2 (`p`-Independent Rational Quadratic-Twist Factor `x024TwistRatFactor q` and
Mod-`2` Sextic-Twist Hecke–Euler Dichotomy Over `CyclicCubicField p`)**:
1. **Purely over `ℚ` (`p`-independent normalization & explicit non-triviality)**: For every prime
   `q` with `q % 24 = 5`, `x024Twist q` is a global minimal model over `ℚ` with
   `0 < realWeierstrassPeriod ((x024Twist q).map (algebraMap ℚ ℝ))`, odd integer central factor
   `x024TwistRatFactor q : ℤ` (`¬ ((2 : ℤ) ∣ x024TwistRatFactor q)`), and entire Hasse–Weil
   `L`-continuation `x024TwistEntireL q` satisfying
   `x024TwistEntireL q 1 = ((x024TwistRatFactor q : ℝ) * realWeierstrassPeriod ((x024Twist q).map (algebraMap ℚ ℝ)) : ℂ)`
   (uniquely pinning down `x024TwistRatFactor q` over `ℚ` independently of `p`), with explicit
   values `(x024TwistRatFactor 5, x024TwistRatFactor 29, x024TwistRatFactor 53, x024TwistRatFactor 101) = (1, 1, 9, 1)`
   (in particular `x024TwistRatFactor 53 = 9 ≠ 1`).
2. **Over `CyclicCubicField p`**: For every prime `p` (`p % 3 = 1`) and every prime `q ≠ p`
   (`q % 24 = 5`), `E_{p, q} := (x024Twist q).baseChange (CyclicCubicField p)` is a global minimal
   model over `𝓞 (CyclicCubicField p)` with entire Hasse–Weil `L`-continuation
   `x024TwistCyclicCubicEntireL p q hp3` satisfying, for the **same `p`-independent
   `x024TwistRatFactor q`** and `x024SexticFactor p q hp3 : ℕ`,
   `x024TwistCyclicCubicEntireL p q hp3 1 = (((x024TwistRatFactor q * (x024SexticFactor p q hp3 : ℤ) : ℤ) : ℝ) * globalMinimalArchimedeanPeriod E_{p, q} : ℂ)`,
   `4 ∣ x024SexticFactor p q hp3` if `q` is not inert in `CyclicCubicField p`, and
   `¬ (2 ∣ x024SexticFactor p q hp3) ↔ ¬ (2 ∣ x024CyclicCubicFactor p hp3)` if `q` is inert in
   `CyclicCubicField p`. -/
theorem x024_sexticTwist_mod_two_dichotomy :
    ((∀ (q : ℕ) [hq : Fact q.Prime], q % 24 = 5 →
      IsNumberFieldGlobalMinimalModel (x024Twist q) ∧
      0 < realWeierstrassPeriod ((x024Twist q).map (algebraMap ℚ ℝ)) ∧
      ¬ ((2 : ℤ) ∣ x024TwistRatFactor q) ∧
      HasEntireNumberFieldHasseWeilL (x024Twist q) (x024TwistEntireL q) ∧
      x024TwistEntireL q 1 =
        (((x024TwistRatFactor q : ℝ) *
          realWeierstrassPeriod ((x024Twist q).map (algebraMap ℚ ℝ)) : ℝ) : ℂ)) ∧
     (letI : Fact (Nat.Prime 5) := ⟨by decide⟩
      letI : Fact (Nat.Prime 29) := ⟨by decide⟩
      letI : Fact (Nat.Prime 53) := ⟨by decide⟩
      letI : Fact (Nat.Prime 101) := ⟨by decide⟩
      x024TwistRatFactor 5 = 1 ∧
      x024TwistRatFactor 29 = 1 ∧
      x024TwistRatFactor 53 = 9 ∧
      x024TwistRatFactor 101 = 1)) ∧
    (∀ (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
      (hp3 : p % 3 = 1), q ≠ p → q % 24 = 5 →
      letI : NeZero p := ⟨hp.out.ne_zero⟩
      let E_pq : WeierstrassCurve (CyclicCubicField p) :=
        (x024Twist q).baseChange (CyclicCubicField p)
      IsNumberFieldGlobalMinimalModel E_pq ∧
      HasEntireNumberFieldHasseWeilL E_pq (x024TwistCyclicCubicEntireL p q hp3) ∧
      x024TwistCyclicCubicEntireL p q hp3 1 =
        ((((x024TwistRatFactor q * (x024SexticFactor p q hp3 : ℤ) : ℤ) : ℝ) *
          globalMinimalArchimedeanPeriod E_pq : ℝ) : ℂ) ∧
      (¬ IsInertPrimeInNumberField (CyclicCubicField p) q → 4 ∣ x024SexticFactor p q hp3) ∧
      (IsInertPrimeInNumberField (CyclicCubicField p) q →
        (¬ (2 ∣ x024SexticFactor p q hp3) ↔ ¬ (2 ∣ x024CyclicCubicFactor p hp3)))) := by
  refine ⟨⟨?_, x024TwistRatFactor_explicit⟩, ?_⟩
  · intro q hq hq24
    obtain ⟨hper, hL1⟩ := x024TwistEntireL_one_eq_x024TwistRatFactor q hq24
    exact ⟨isNumberFieldGlobalMinimalModel_x024Twist_rat q (by omega) (by omega),
      hper, not_two_dvd_x024TwistRatFactor q hq24,
      hasEntireNumberFieldHasseWeilL_x024Twist_rat q hq24, hL1⟩
  · intro p q hp hq hp3 hqp hq24
    let _ : NeZero p := ⟨hp.out.ne_zero⟩
    obtain ⟨hsplit, hinert⟩ := x024SexticFactor_mod_two_dichotomy p q hp3 hqp hq24
    exact ⟨isNumberFieldGlobalMinimalModel_x024Twist_cyclicCubic p q hp3 hqp hq24,
      hasEntireNumberFieldHasseWeilL_x024Twist_cyclicCubic p q hp3 hqp hq24,
      x024TwistCyclicCubicEntireL_one_eq p q hp3 hqp hq24, hsplit, hinert⟩
private theorem padicValRat_two_div_eight_of_odd {N : ℕ} (hN_odd : ¬ (2 ∣ N)) :
    padicValRat 2 ((N : ℚ) / 8) = padicValRat 2 (1 / 8 : ℚ) := by
  have hN_ne : N ≠ 0 := fun h0 ↦ hN_odd (h0 ▸ dvd_zero 2)
  have hdiv : ((N : ℚ) / 8) = (N : ℚ) * (1 / 8 : ℚ) := by ring
  rw [hdiv, padicValRat.mul (Nat.cast_ne_zero.mpr hN_ne) (by norm_num),
    padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hN_odd, Nat.cast_zero, zero_add]

private theorem padicValRat_two_mul_of_odd {M : ℤ} {N : ℕ}
    (hM_odd : ¬ ((2 : ℤ) ∣ M)) (hN_odd : ¬ (2 ∣ N)) :
    padicValRat 2 ((M : ℚ) * (N : ℚ)) = 0 := by
  have hM_ne : M ≠ 0 := fun h0 ↦ hM_odd (h0 ▸ dvd_zero (2 : ℤ))
  have hN_ne : N ≠ 0 := fun h0 ↦ hN_odd (h0 ▸ dvd_zero 2)
  have hM_abs_odd : ¬ (2 ∣ M.natAbs) := fun hd ↦ hM_odd (Int.ofNat_dvd_left.mpr hd)
  have hvalM : padicValRat 2 (M : ℚ) = 0 := by
    have hval_abs : padicValRat 2 ((M.natAbs : ℕ) : ℚ) = 0 := by
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hM_abs_odd, Nat.cast_zero]
    rcases Int.natAbs_eq M with hEq | hEq
    · rw [hEq, Int.cast_natCast, hval_abs]
    · rw [hEq, Int.cast_neg, Int.cast_natCast, padicValRat.neg, hval_abs]
  rw [padicValRat.mul (Int.cast_ne_zero.mpr hM_ne) (Nat.cast_ne_zero.mpr hN_ne),
    hvalM, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hN_odd, Nat.cast_zero, add_zero]

/-- **Main Theorem 3 (Bidirectional `2`-Descent / Class-Number Parity Equivalence and
Parity- and Sign-Conditioned `2`-Part Strong BSD Over `CyclicCubicField p` When `2, 3` Are Inert)**:
For every prime `p` with `p % 3 = 1` such that `2` and `3` are inert in `K_p = CyclicCubicField p`:
1. **Bidirectional `2`-descent / class-number parity equivalence & exact Tamagawa/torsion invariants**:
   - `E_p := x024Curve.baseChange K_p` has `numberFieldGlobalTamagawa E_p = 8`,
     `numberFieldTorsionCard E_p = 8`, and satisfies
     `¬ (2 ∣ NumberField.classNumber K_p) ↔ ((∀ P : E_p.toAffine.Point, IsOfFinAddOrder P) ∧ Subsingleton (numberFieldShaPrimary E_p 2))`;
   - For every prime `q ≠ p` with `q % 24 = 5` inert in `K_p`,
     `E_{p, q} := (x024Twist q).baseChange K_p` has `numberFieldGlobalTamagawa E_{p, q} = 16`,
     `numberFieldTorsionCard E_{p, q} = 4`, and satisfies
     `¬ (2 ∣ NumberField.classNumber K_p) ↔ ((∀ P : E_{p, q}.toAffine.Point, IsOfFinAddOrder P) ∧ Subsingleton (numberFieldShaPrimary E_{p, q} 2))`.
2. **Explicit Mordell–Weil rank zero, Weak BSD, and `2`-part Strong BSD**:
   Whenever `¬ (2 ∣ NumberField.classNumber K_p)` and `¬ (2 ∣ x024CyclicCubicFactor p hp3)`:
   - `E_p` has explicit rank `0` (`(∀ P, IsOfFinAddOrder P)` and
     `IsNumberFieldMordellWeilBasisModTorsion E_p (emptyMordellWeilBasis E_p)`),
     `Subsingleton (numberFieldShaPrimary E_p 2)`, `NumberFieldWeakBsdFor E_p`, and
     `NumberFieldStrongBsdAtPrimeFor E_p 2`;
   - For every prime `q ≠ p` with `q % 24 = 5` inert in `K_p`, `E_{p, q}` has explicit rank `0`
     (`(∀ P, IsOfFinAddOrder P)` and
     `IsNumberFieldMordellWeilBasisModTorsion E_{p, q} (emptyMordellWeilBasis E_{p, q})`),
     `Subsingleton (numberFieldShaPrimary E_{p, q} 2)`, `NumberFieldWeakBsdFor E_{p, q}`,
     `padicValRat 2 ((x024TwistRatFactor q : ℚ) * (x024SexticFactor p q hp3 : ℚ)) = padicValRat 2 (((numberFieldShaPrimaryCard E_{p, q} 2 : ℚ) * (numberFieldGlobalTamagawa E_{p, q} : ℚ)) / ((numberFieldTorsionCard E_{p, q} : ℚ) ^ 2))`,
     and `0 < x024TwistRatFactor q → NumberFieldStrongBsdAtPrimeFor E_{p, q} 2`. -/
theorem cyclicCubic_twoDescent_classNumber_equiv_and_twoPartStrongBsd
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (h2 : letI : NeZero p := ⟨hp.out.ne_zero⟩
      IsInertPrimeInNumberField (CyclicCubicField p) 2)
    (h3 : letI : NeZero p := ⟨hp.out.ne_zero⟩
      IsInertPrimeInNumberField (CyclicCubicField p) 3) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    let E_p : WeierstrassCurve (CyclicCubicField p) :=
      x024Curve.baseChange (CyclicCubicField p)
    (((¬ (2 ∣ NumberField.classNumber (CyclicCubicField p)) ↔
        ((∀ P : E_p.toAffine.Point, IsOfFinAddOrder P) ∧
         Subsingleton (numberFieldShaPrimary E_p 2))) ∧
      numberFieldGlobalTamagawa E_p = 8 ∧
      numberFieldTorsionCard E_p = 8) ∧
     (∀ (q : ℕ) [hq : Fact q.Prime],
       q ≠ p → q % 24 = 5 → IsInertPrimeInNumberField (CyclicCubicField p) q →
       letI : NeZero q := ⟨hq.out.ne_zero⟩
       let E_pq : WeierstrassCurve (CyclicCubicField p) :=
         (x024Twist q).baseChange (CyclicCubicField p)
       (¬ (2 ∣ NumberField.classNumber (CyclicCubicField p)) ↔
         ((∀ P : E_pq.toAffine.Point, IsOfFinAddOrder P) ∧
          Subsingleton (numberFieldShaPrimary E_pq 2))) ∧
       numberFieldGlobalTamagawa E_pq = 16 ∧
       numberFieldTorsionCard E_pq = 4)) ∧
    (¬ (2 ∣ NumberField.classNumber (CyclicCubicField p)) →
      ¬ (2 ∣ x024CyclicCubicFactor p hp3) →
      ((∀ P : E_p.toAffine.Point, IsOfFinAddOrder P) ∧
        IsNumberFieldMordellWeilBasisModTorsion E_p (emptyMordellWeilBasis E_p) ∧
        Subsingleton (numberFieldShaPrimary E_p 2) ∧
        NumberFieldWeakBsdFor E_p ∧
        NumberFieldStrongBsdAtPrimeFor E_p 2) ∧
      (∀ (q : ℕ) [hq : Fact q.Prime],
        q ≠ p → q % 24 = 5 → IsInertPrimeInNumberField (CyclicCubicField p) q →
        letI : NeZero q := ⟨hq.out.ne_zero⟩
        let E_pq : WeierstrassCurve (CyclicCubicField p) :=
          (x024Twist q).baseChange (CyclicCubicField p)
        (∀ P : E_pq.toAffine.Point, IsOfFinAddOrder P) ∧
        IsNumberFieldMordellWeilBasisModTorsion E_pq (emptyMordellWeilBasis E_pq) ∧
        Subsingleton (numberFieldShaPrimary E_pq 2) ∧
        NumberFieldWeakBsdFor E_pq ∧
        padicValRat 2 ((x024TwistRatFactor q : ℚ) * (x024SexticFactor p q hp3 : ℚ)) =
          padicValRat 2 (((numberFieldShaPrimaryCard E_pq 2 : ℚ) *
            (numberFieldGlobalTamagawa E_pq : ℚ)) / ((numberFieldTorsionCard E_pq : ℚ) ^ 2)) ∧
        (0 < x024TwistRatFactor q → NumberFieldStrongBsdAtPrimeFor E_pq 2))) := by
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  let E_p : WeierstrassCurve (CyclicCubicField p) :=
    x024Curve.baseChange (CyclicCubicField p)
  have hEp_equiv :
      ¬ (2 ∣ NumberField.classNumber (CyclicCubicField p)) ↔
        ((∀ P : E_p.toAffine.Point, IsOfFinAddOrder P) ∧
         Subsingleton (numberFieldShaPrimary E_p 2)) := by
    convert x024Curve_twoDescent_iff_odd_classNumber p hp3 h2 h3
  obtain ⟨hEp_tam_fin, hEp_tam⟩ := numberFieldGlobalTamagawa_x024Curve_cyclicCubic p hp3 h2 h3
  obtain ⟨hEp_tors_fin, hEp_tors⟩ := numberFieldTorsionCard_x024Curve_cyclicCubic p hp3 h2 h3
  refine ⟨⟨⟨hEp_equiv, hEp_tam, hEp_tors⟩, ?_⟩, ?_⟩
  · intro q hq hqp hq24 hq_in
    let _ : NeZero q := ⟨hq.out.ne_zero⟩
    let E_pq : WeierstrassCurve (CyclicCubicField p) :=
      (x024Twist q).baseChange (CyclicCubicField p)
    have hEpq_equiv :
        ¬ (2 ∣ NumberField.classNumber (CyclicCubicField p)) ↔
          ((∀ P : E_pq.toAffine.Point, IsOfFinAddOrder P) ∧
           Subsingleton (numberFieldShaPrimary E_pq 2)) := by
      convert x024Twist_twoDescent_iff_odd_classNumber p q hp3 hq24 h2 h3 hq_in
    exact ⟨hEpq_equiv,
      (numberFieldGlobalTamagawa_x024Twist_cyclicCubic p q hp3 hqp hq24 h2 h3 hq_in).2,
      (numberFieldTorsionCard_x024Twist_cyclicCubic p q hp3 hq24 h2).2⟩
  · intro hh hN_odd
    obtain ⟨hEp_rk0, hEp_sha⟩ := hEp_equiv.mp hh
    have hN_ne : x024CyclicCubicFactor p hp3 ≠ 0 := fun h0 ↦ hN_odd (h0 ▸ dvd_zero 2)
    have hN_pos : 0 < x024CyclicCubicFactor p hp3 := Nat.pos_of_ne_zero hN_ne
    have hq_Ep_pos : (0 : ℚ) < (x024CyclicCubicFactor p hp3 : ℚ) / 8 := by positivity
    have hper_Ep_pos : 0 < globalMinimalArchimedeanPeriod E_p := by
      change 0 < globalMinimalArchimedeanPeriod (x024Curve.baseChange (CyclicCubicField p))
      rw [globalMinimalArchimedeanPeriod_baseChange_cyclicCubicField x024Curve p hp3]
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
      have hper0 := realPeriod_x024Curve_pos
      positivity
    have hL1_Ep : x024CyclicCubicEntireL p hp3 1 =
        (((((x024CyclicCubicFactor p hp3 : ℚ) / 8 : ℚ) : ℝ) *
          globalMinimalArchimedeanPeriod E_p : ℝ) : ℂ) := by
      apply mul_left_cancel₀ (by norm_num : (8 : ℂ) ≠ 0)
      have h8 := eight_mul_x024CyclicCubicEntireL_one_eq p hp3
      change (8 : ℂ) * x024CyclicCubicEntireL p hp3 1 = _ at h8 ⊢
      rw [h8]
      push_cast
      ring
    obtain ⟨hEp_weak, hEp_strong_fn⟩ :=
      rankZero_weakBsd_and_twoPartStrongBsd E_p
        (isNumberFieldGlobalMinimalModel_x024Curve_cyclicCubic p hp3)
        (fun Q ↦ by convert hEp_rk0 Q) (by convert hEp_tors_fin) hEp_sha hEp_tam_fin
        (hasEntireNumberFieldHasseWeilL_x024Curve_cyclicCubic p hp3)
        hq_Ep_pos.ne' hper_Ep_pos hL1_Ep
    have hEp_padic :
        padicValRat 2 ((x024CyclicCubicFactor p hp3 : ℚ) / 8) =
          padicValRat 2 (((numberFieldShaPrimaryCard E_p 2 : ℚ) *
            (numberFieldGlobalTamagawa E_p : ℚ)) / ((numberFieldTorsionCard E_p : ℚ) ^ 2)) := by
      rw [numberFieldShaPrimaryCard_eq_one_of_subsingleton E_p 2 hEp_sha, hEp_tam, hEp_tors]
      have hrhs : (((1 : ℕ) : ℚ) * ((8 : ℕ) : ℚ)) / (((8 : ℕ) : ℚ) ^ 2) = (1 / 8 : ℚ) := by
        norm_num
      rw [hrhs]
      exact padicValRat_two_div_eight_of_odd hN_odd
    refine ⟨⟨hEp_rk0, isNumberFieldMordellWeilBasisModTorsion_empty E_p
        (fun Q ↦ by convert hEp_rk0 Q),
      hEp_sha, hEp_weak, hEp_strong_fn hEp_padic hq_Ep_pos⟩, ?_⟩
    intro q hq hqp hq24 hq_in
    let _ : NeZero q := ⟨hq.out.ne_zero⟩
    let E_pq : WeierstrassCurve (CyclicCubicField p) :=
      (x024Twist q).baseChange (CyclicCubicField p)
    have hEpq_equiv :
        ¬ (2 ∣ NumberField.classNumber (CyclicCubicField p)) ↔
          ((∀ P : E_pq.toAffine.Point, IsOfFinAddOrder P) ∧
           Subsingleton (numberFieldShaPrimary E_pq 2)) := by
      convert x024Twist_twoDescent_iff_odd_classNumber p q hp3 hq24 h2 h3 hq_in
    obtain ⟨hEpq_rk0, hEpq_sha⟩ := hEpq_equiv.mp hh
    obtain ⟨hEpq_tam_fin, hEpq_tam⟩ :=
      numberFieldGlobalTamagawa_x024Twist_cyclicCubic p q hp3 hqp hq24 h2 h3 hq_in
    obtain ⟨hEpq_tors_fin, hEpq_tors⟩ :=
      numberFieldTorsionCard_x024Twist_cyclicCubic p q hp3 hq24 h2
    have hM_odd : ¬ ((2 : ℤ) ∣ x024TwistRatFactor q) :=
      not_two_dvd_x024TwistRatFactor q hq24
    have hNpq_odd : ¬ (2 ∣ x024SexticFactor p q hp3) :=
      ((x024SexticFactor_mod_two_dichotomy p q hp3 hqp hq24).2 hq_in).mpr hN_odd
    have hM_ne : x024TwistRatFactor q ≠ 0 := fun h0 ↦ hM_odd (h0 ▸ dvd_zero (2 : ℤ))
    have hNpq_ne : x024SexticFactor p q hp3 ≠ 0 := fun h0 ↦ hNpq_odd (h0 ▸ dvd_zero 2)
    have hq_Epq_ne : ((x024TwistRatFactor q : ℚ) * (x024SexticFactor p q hp3 : ℚ)) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hM_ne) (Nat.cast_ne_zero.mpr hNpq_ne)
    have hper_Epq_pos : 0 < globalMinimalArchimedeanPeriod E_pq := by
      change 0 < globalMinimalArchimedeanPeriod ((x024Twist q).baseChange (CyclicCubicField p))
      rw [(globalMinimalArchimedeanPeriod_x024Twist_eq p q hp3 hq.out.pos).2]
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.out.pos
      have hper0 := realPeriod_x024Curve_pos
      positivity
    have hL1_Epq : x024TwistCyclicCubicEntireL p q hp3 1 =
        (((((x024TwistRatFactor q : ℚ) * (x024SexticFactor p q hp3 : ℚ) : ℚ) : ℝ) *
          globalMinimalArchimedeanPeriod E_pq : ℝ) : ℂ) := by
      have h1 := x024TwistCyclicCubicEntireL_one_eq p q hp3 hqp hq24
      change x024TwistCyclicCubicEntireL p q hp3 1 = _ at h1 ⊢
      rw [h1]
      push_cast
      ring
    obtain ⟨hEpq_weak, hEpq_strong_fn⟩ :=
      rankZero_weakBsd_and_twoPartStrongBsd E_pq
        (isNumberFieldGlobalMinimalModel_x024Twist_cyclicCubic p q hp3 hqp hq24)
        (fun Q ↦ by convert hEpq_rk0 Q) (by convert hEpq_tors_fin) hEpq_sha hEpq_tam_fin
        (hasEntireNumberFieldHasseWeilL_x024Twist_cyclicCubic p q hp3 hqp hq24)
        hq_Epq_ne hper_Epq_pos hL1_Epq
    have hEpq_padic :
        padicValRat 2 ((x024TwistRatFactor q : ℚ) * (x024SexticFactor p q hp3 : ℚ)) =
          padicValRat 2 (((numberFieldShaPrimaryCard E_pq 2 : ℚ) *
            (numberFieldGlobalTamagawa E_pq : ℚ)) / ((numberFieldTorsionCard E_pq : ℚ) ^ 2)) := by
      rw [numberFieldShaPrimaryCard_eq_one_of_subsingleton E_pq 2 hEpq_sha, hEpq_tam, hEpq_tors]
      have hrhs :
          (((1 : ℕ) : ℚ) * ((16 : ℕ) : ℚ)) / (((4 : ℕ) : ℚ) ^ 2) = ((1 : ℕ) : ℚ) := by
        norm_num
      rw [hrhs, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by decide : ¬ (2 ∣ 1)),
        Nat.cast_zero]
      exact padicValRat_two_mul_of_odd hM_odd hNpq_odd
    refine ⟨hEpq_rk0, isNumberFieldMordellWeilBasisModTorsion_empty E_pq
        (fun Q ↦ by convert hEpq_rk0 Q),
      hEpq_sha, hEpq_weak, hEpq_padic, fun hM_pos ↦ hEpq_strong_fn hEpq_padic ?_⟩
    exact mul_pos (Int.cast_pos.mpr hM_pos) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNpq_ne))
/-- **Main Theorem 4 (Infinite Pairwise-Non-Isomorphic Non-CM Twist Family With Exact `2`-Adic
Valuation Over `CyclicCubicField p`, and Finite Hypothesis-Free `2`-Part Strong BSD Realizations
Over `K_7, K_{13}, K_{19}`)**:
1. For every prime `p` (`p % 3 = 1`) with `2, 3` inert in `K_p = CyclicCubicField p`,
   `¬ (2 ∣ NumberField.classNumber K_p)`, and `¬ (2 ∣ x024CyclicCubicFactor p hp3)`, the set
   `S_p = {q : ℕ | q.Prime ∧ q ≠ p ∧ q % 24 = 5 ∧ IsInertPrimeInNumberField K_p q}` is infinite;
   every member `E_{p, q} = (x024Twist q).baseChange K_p` (`q ∈ S_p`) has non-integral
   `j`-invariant in `K_p` (hence no complex multiplication), explicit rank `0`
   (`(∀ P, IsOfFinAddOrder P)` and
   `IsNumberFieldMordellWeilBasisModTorsion E_{p, q} (emptyMordellWeilBasis E_{p, q})`),
   `Subsingleton (numberFieldShaPrimary E_{p, q} 2)`, `NumberFieldWeakBsdFor E_{p, q}`,
   `padicValRat 2` leading-coefficient valuation equality, and
   `0 < x024TwistRatFactor q → NumberFieldStrongBsdAtPrimeFor E_{p, q} 2`, and is pairwise
   `K_p`-non-isomorphic across distinct `q₁ ≠ q₂` in `S_p`.
2. Every `p ∈ ({7, 13, 19} : Set ℕ)` satisfies `p.Prime`, `p % 3 = 1`,
   `Module.finrank ℚ (CyclicCubicField p) = 3`, `2` and `3` inert in `CyclicCubicField p`,
   `NumberField.classNumber (CyclicCubicField p) = 1`, and `¬ (2 ∣ x024CyclicCubicFactor p _)`,
   giving completely hypothesis-free `NumberFieldWeakBsdFor` and `NumberFieldStrongBsdAtPrimeFor · 2`
   for the `3` untwisted base curves `x024Curve.baseChange (CyclicCubicField p)` and infinitude of
   `S_p`, and every `(p, q)` in the explicit `9`-pair set
   `{(7, 5), (7, 53), (7, 101), (13, 29), (13, 101), (19, 5), (19, 29), (19, 53), (19, 101)}`
   unconditionally satisfies `IsInertPrimeInNumberField (CyclicCubicField p) q`,
   `NumberFieldWeakBsdFor ((x024Twist q).baseChange (CyclicCubicField p))`, and
   `NumberFieldStrongBsdAtPrimeFor ((x024Twist q).baseChange (CyclicCubicField p)) 2` (`12`
   completely hypothesis-free curves in total). -/
theorem infinite_nonIsomorphic_nonCm_bsd_over_cyclicCubic :
    (∀ (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1),
      letI : NeZero p := ⟨hp.out.ne_zero⟩
      IsInertPrimeInNumberField (CyclicCubicField p) 2 →
      IsInertPrimeInNumberField (CyclicCubicField p) 3 →
      ¬ (2 ∣ NumberField.classNumber (CyclicCubicField p)) →
      ¬ (2 ∣ x024CyclicCubicFactor p hp3) →
      let S_p : Set ℕ :=
        {q : ℕ | q.Prime ∧ q ≠ p ∧ q % 24 = 5 ∧
          IsInertPrimeInNumberField (CyclicCubicField p) q}
      S_p.Infinite ∧
      (∀ q (hqS : q ∈ S_p),
        letI : Fact q.Prime := ⟨hqS.1⟩
        letI : NeZero q := ⟨hqS.1.ne_zero⟩
        let E_pq : WeierstrassCurve (CyclicCubicField p) :=
          (x024Twist q).baseChange (CyclicCubicField p)
        (¬ ∃ r : 𝓞 (CyclicCubicField p),
          algebraMap (𝓞 (CyclicCubicField p)) (CyclicCubicField p) r = E_pq.j) ∧
        (∀ P : E_pq.toAffine.Point, IsOfFinAddOrder P) ∧
        IsNumberFieldMordellWeilBasisModTorsion E_pq (emptyMordellWeilBasis E_pq) ∧
        Subsingleton (numberFieldShaPrimary E_pq 2) ∧
        NumberFieldWeakBsdFor E_pq ∧
        padicValRat 2 ((x024TwistRatFactor q : ℚ) * (x024SexticFactor p q hp3 : ℚ)) =
          padicValRat 2 (((numberFieldShaPrimaryCard E_pq 2 : ℚ) *
            (numberFieldGlobalTamagawa E_pq : ℚ)) / ((numberFieldTorsionCard E_pq : ℚ) ^ 2)) ∧
        (0 < x024TwistRatFactor q → NumberFieldStrongBsdAtPrimeFor E_pq 2)) ∧
      (∀ q₁ ∈ S_p, ∀ q₂ ∈ S_p, q₁ ≠ q₂ →
        ¬ ∃ C : VariableChange (CyclicCubicField p),
          C • ((x024Twist q₁).baseChange (CyclicCubicField p)) =
            (x024Twist q₂).baseChange (CyclicCubicField p))) ∧
    (∀ p ∈ ({7, 13, 19} : Set ℕ),
      ∃ (hp : Fact p.Prime) (hp3 : p % 3 = 1),
        letI : NeZero p := ⟨hp.out.ne_zero⟩
        Module.finrank ℚ (CyclicCubicField p) = 3 ∧
        IsInertPrimeInNumberField (CyclicCubicField p) 2 ∧
        IsInertPrimeInNumberField (CyclicCubicField p) 3 ∧
        NumberField.classNumber (CyclicCubicField p) = 1 ∧
        ¬ (2 ∣ x024CyclicCubicFactor p hp3) ∧
        NumberFieldWeakBsdFor (x024Curve.baseChange (CyclicCubicField p)) ∧
        NumberFieldStrongBsdAtPrimeFor (x024Curve.baseChange (CyclicCubicField p)) 2 ∧
        {q : ℕ | q.Prime ∧ q ≠ p ∧ q % 24 = 5 ∧
          IsInertPrimeInNumberField (CyclicCubicField p) q}.Infinite) ∧
    (∀ pq ∈ ({(7, 5), (7, 53), (7, 101), (13, 29), (13, 101),
        (19, 5), (19, 29), (19, 53), (19, 101)} : Set (ℕ × ℕ)),
      ∃ (hp : Fact pq.1.Prime) (hq : Fact pq.2.Prime),
        letI : NeZero pq.1 := ⟨hp.out.ne_zero⟩
        letI : NeZero pq.2 := ⟨hq.out.ne_zero⟩
        pq.1 % 3 = 1 ∧
        pq.2 ≠ pq.1 ∧
        pq.2 % 24 = 5 ∧
        IsInertPrimeInNumberField (CyclicCubicField pq.1) pq.2 ∧
        NumberFieldWeakBsdFor ((x024Twist pq.2).baseChange (CyclicCubicField pq.1)) ∧
        NumberFieldStrongBsdAtPrimeFor ((x024Twist pq.2).baseChange (CyclicCubicField pq.1)) 2) := by
  have hbase :
      ∀ p ∈ ({7, 13, 19} : Set ℕ),
        ∃ (hp : Fact p.Prime) (hp3 : p % 3 = 1),
          letI : NeZero p := ⟨hp.out.ne_zero⟩
          Module.finrank ℚ (CyclicCubicField p) = 3 ∧
          IsInertPrimeInNumberField (CyclicCubicField p) 2 ∧
          IsInertPrimeInNumberField (CyclicCubicField p) 3 ∧
          NumberField.classNumber (CyclicCubicField p) = 1 ∧
          ¬ (2 ∣ x024CyclicCubicFactor p hp3) ∧
          NumberFieldWeakBsdFor (x024Curve.baseChange (CyclicCubicField p)) ∧
          NumberFieldStrongBsdAtPrimeFor (x024Curve.baseChange (CyclicCubicField p)) 2 ∧
          {q : ℕ | q.Prime ∧ q ≠ p ∧ q % 24 = 5 ∧
            IsInertPrimeInNumberField (CyclicCubicField p) q}.Infinite ∧
          (∀ q ∈ ({5, 29, 53, 101} : Set ℕ),
            IsInertPrimeInNumberField (CyclicCubicField p) q →
            ∃ hq : Fact q.Prime,
              letI : NeZero q := ⟨hq.out.ne_zero⟩
              NumberFieldWeakBsdFor ((x024Twist q).baseChange (CyclicCubicField p)) ∧
              NumberFieldStrongBsdAtPrimeFor ((x024Twist q).baseChange (CyclicCubicField p)) 2) := by
    intro p hp_mem
    obtain ⟨hp, hp3, hdeg, h2, h3, hh1⟩ := cyclicCubicField_seven_thirteen_nineteen p hp_mem
    let _ : Fact p.Prime := hp
    let _ : NeZero p := ⟨hp.out.ne_zero⟩
    have hh_odd : ¬ (2 ∣ NumberField.classNumber (CyclicCubicField p)) := by
      rw [hh1]; decide
    have hN_exp := x024CyclicCubicFactor_explicit
    have hN_odd : ¬ (2 ∣ x024CyclicCubicFactor p hp3) := by
      let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
      let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
      let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
      rcases hp_mem with rfl | rfl | rfl
      · rw [hN_exp.1]; decide
      · rw [hN_exp.2.1]; decide
      · rw [hN_exp.2.2]; decide
    have hbsd :=
      (cyclicCubic_twoDescent_classNumber_equiv_and_twoPartStrongBsd p hp3 h2 h3).2 hh_odd hN_odd
    refine ⟨hp, hp3, hdeg, h2, h3, hh1, hN_odd, hbsd.1.2.2.2.1, hbsd.1.2.2.2.2,
      infinite_inert_primes_mod24_eq_five p hp3, ?_⟩
    intro q hq_mem hq_in
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 53) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 101) := ⟨by decide⟩
    have hM_exp := x024TwistRatFactor_explicit
    rcases hq_mem with rfl | rfl | rfl | rfl
    · have hqp : (5 : ℕ) ≠ p := by rcases hp_mem with rfl | rfl | rfl <;> decide
      have hq_bsd := hbsd.2 5 hqp (by decide) hq_in
      exact ⟨⟨by decide⟩, hq_bsd.2.2.2.1, hq_bsd.2.2.2.2.2 (by rw [hM_exp.1]; norm_num)⟩
    · have hqp : (29 : ℕ) ≠ p := by rcases hp_mem with rfl | rfl | rfl <;> decide
      have hq_bsd := hbsd.2 29 hqp (by decide) hq_in
      exact ⟨⟨by decide⟩, hq_bsd.2.2.2.1, hq_bsd.2.2.2.2.2 (by rw [hM_exp.2.1]; norm_num)⟩
    · have hqp : (53 : ℕ) ≠ p := by rcases hp_mem with rfl | rfl | rfl <;> decide
      have hq_bsd := hbsd.2 53 hqp (by decide) hq_in
      exact ⟨⟨by decide⟩, hq_bsd.2.2.2.1, hq_bsd.2.2.2.2.2 (by rw [hM_exp.2.2.1]; norm_num)⟩
    · have hqp : (101 : ℕ) ≠ p := by rcases hp_mem with rfl | rfl | rfl <;> decide
      have hq_bsd := hbsd.2 101 hqp (by decide) hq_in
      exact ⟨⟨by decide⟩, hq_bsd.2.2.2.1, hq_bsd.2.2.2.2.2 (by rw [hM_exp.2.2.2]; norm_num)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hp3 h2 h3 hh hN_odd
    let _ : NeZero p := ⟨hp.out.ne_zero⟩
    have hmain3 :=
      (cyclicCubic_twoDescent_classNumber_equiv_and_twoPartStrongBsd p hp3 h2 h3).2 hh hN_odd
    refine ⟨infinite_inert_primes_mod24_eq_five p hp3, ?_, ?_⟩
    · intro q hqS
      let _ : Fact q.Prime := ⟨hqS.1⟩
      let _ : NeZero q := ⟨hqS.1.ne_zero⟩
      exact ⟨x024Twist_j_not_integral_cyclicCubic p hp3 q,
        hmain3.2 q hqS.2.1 hqS.2.2.1 hqS.2.2.2⟩
    · intro q₁ hq₁S q₂ hq₂S hne
      let _ : Fact q₁.Prime := ⟨hq₁S.1⟩
      let _ : Fact q₂.Prime := ⟨hq₂S.1⟩
      exact x024Twist_not_isomorphic_cyclicCubic p q₁ q₂ hp3
        hq₁S.2.1 hq₂S.2.1 hq₁S.2.2.1 hq₂S.2.2.1 hne
  · intro p hp_mem
    obtain ⟨hp, hp3, hdeg, h2, h3, hh1, hN_odd, hw, hs, hinf, _⟩ := hbase p hp_mem
    exact ⟨hp, hp3, hdeg, h2, h3, hh1, hN_odd, hw, hs, hinf⟩
  · have hpair : ∀ (p q : ℕ), p ∈ ({7, 13, 19} : Set ℕ) → q ∈ ({5, 29, 53, 101} : Set ℕ) →
        (hp : Fact p.Prime) → (hq : Fact q.Prime) → (hp3 : p % 3 = 1) →
        (hqp : q ≠ p) → q % 24 = 5 → (q : ZMod p) ^ ((p - 1) / 3) ≠ 1 →
        ∃ (hp' : Fact p.Prime) (hq' : Fact q.Prime),
          letI : NeZero p := ⟨hp'.out.ne_zero⟩
          letI : NeZero q := ⟨hq'.out.ne_zero⟩
          p % 3 = 1 ∧ q ≠ p ∧ q % 24 = 5 ∧
          IsInertPrimeInNumberField (CyclicCubicField p) q ∧
          NumberFieldWeakBsdFor ((x024Twist q).baseChange (CyclicCubicField p)) ∧
          NumberFieldStrongBsdAtPrimeFor ((x024Twist q).baseChange (CyclicCubicField p)) 2 := by
      intro p q hp_mem hq_mem hp hq hp3 hqp hq24 hpow
      let _ : Fact p.Prime := hp
      let _ : Fact q.Prime := hq
      let _ : NeZero p := ⟨hp.out.ne_zero⟩
      let _ : NeZero q := ⟨hq.out.ne_zero⟩
      have hin : IsInertPrimeInNumberField (CyclicCubicField p) q :=
        (isInertPrimeInNumberField_cyclicCubic_iff p hp3 hqp).mpr ⟨hq.out, hpow⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, htw⟩ := hbase p hp_mem
      obtain ⟨_, hweak, hstrong⟩ := htw q hq_mem hin
      exact ⟨hp, hq, hp3, hqp, hq24, hin, hweak, hstrong⟩
    intro pq hpq
    rcases hpq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpair 7 5 (by simp) (by simp) ⟨by decide⟩ ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide)
    · exact hpair 7 53 (by simp) (by simp) ⟨by decide⟩ ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide)
    · exact hpair 7 101 (by simp) (by simp) ⟨by decide⟩ ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide)
    · exact hpair 13 29 (by simp) (by simp) ⟨by decide⟩ ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide)
    · exact hpair 13 101 (by simp) (by simp) ⟨by decide⟩ ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide)
    · exact hpair 19 5 (by simp) (by simp) ⟨by decide⟩ ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide)
    · exact hpair 19 29 (by simp) (by simp) ⟨by decide⟩ ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide)
    · exact hpair 19 53 (by simp) (by simp) ⟨by decide⟩ ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide)
    · exact hpair 19 101 (by simp) (by simp) ⟨by decide⟩ ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide)

end TruthMines.CyclicCubicTwoPartBsd

end
