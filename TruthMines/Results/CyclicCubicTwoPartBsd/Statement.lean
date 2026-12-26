module

public import TruthMines.Results.CyclicCubicTwoPartBsd.Statement.Defs
public import TruthMines.Results.CyclicCubicTwoPartBsd.Statement.CyclicCubicStructureAndClassOne
public import TruthMines.Results.CyclicCubicTwoPartBsd.Statement.X024ModularFormAndPeriod
public import TruthMines.Results.CyclicCubicTwoPartBsd.Statement.X024CharacterTwistsAndCyclicCubicLSeries
public import TruthMines.Results.CyclicCubicTwoPartBsd.Statement.X024ModularSymbolsAndTwistDichotomy

@[expose] public section

set_option autoImplicit false

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine NumberField TruthMines.CyclicCubicTwoPartBsd
open scoped Classical

namespace TruthMines.Results.CyclicCubicTwoPartBsd.Claim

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
def x024_cubicTwist_entireL_and_analyticNat : Prop :=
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
     x024CyclicCubicFactor 19 (by decide) = 9)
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
def x024_sexticTwist_mod_two_dichotomy : Prop :=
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
        (¬ (2 ∣ x024SexticFactor p q hp3) ↔ ¬ (2 ∣ x024CyclicCubicFactor p hp3))))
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
def cyclicCubic_twoDescent_classNumber_equiv_and_twoPartStrongBsd : Prop :=
  ∀ (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (_h2 : letI : NeZero p := ⟨hp.out.ne_zero⟩
      IsInertPrimeInNumberField (CyclicCubicField p) 2)
    (_h3 : letI : NeZero p := ⟨hp.out.ne_zero⟩
      IsInertPrimeInNumberField (CyclicCubicField p) 3),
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
        (0 < x024TwistRatFactor q → NumberFieldStrongBsdAtPrimeFor E_pq 2)))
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
def infinite_nonIsomorphic_nonCm_bsd_over_cyclicCubic : Prop :=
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
        NumberFieldStrongBsdAtPrimeFor ((x024Twist pq.2).baseChange (CyclicCubicField pq.1)) 2)

end TruthMines.Results.CyclicCubicTwoPartBsd.Claim
end
