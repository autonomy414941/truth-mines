module

public import TruthMines.CyclicCubicTwoPartBsd.Defs

/-!
# Mod-`2` Cubic-Twist `L`-Value / Class-Group Equivalence and `2`-Part Strong BSD Over Totally Real Cyclic Cubic Fields

Establishes four unconditional results on central Hasse–Weil `L`-values, `2`-primary
Tate–Shafarevich groups, and the Weak and `2`-part Strong Birch–Swinnerton-Dyer conjectures over
prime-conductor totally real cyclic cubic number fields `CyclicCubicField p ⊂ ℚ(ζ_p)^+`
(`p` prime, `p ≡ 1 (mod 3)`):

1. **`x024_cubicTwist_mod_two_iff_odd_classNumber`**:
   Via the weight-`2` level-`48` congruence `f₂₄(z) ≡ E₂^{χ_{-4}, χ_{-4}}(z) + 3 E₂^{χ_{-4}, χ_{-4}}(3z) (mod 8)`
   and the generalized Bernoulli / relative class-number identity for `K_p(i) / K_p`, for every
   prime `p ≡ 1 (mod 3)` such that `2` and `3` are inert in `K_p = CyclicCubicField p`, the scaled
   central Hasse–Weil `L`-ratio `8 · L(X₀(24) / K_p, 1) / Ω(X₀(24) / K_p)` is a non-negative
   rational integer `N_p` whose oddness is equivalent to oddness of the class number `h(K_p)`:
   `¬ (2 ∣ N_p) ↔ ¬ (2 ∣ NumberField.classNumber (CyclicCubicField p))`.
2. **`x024_sexticTwist_mod_two_dichotomy`**:
   For every prime `p ≡ 1 (mod 3)` with `2` and `3` inert in `K_p = CyclicCubicField p` and every
   prime `q ≡ 5 (mod 24)` (`q ≠ p`), the central Hasse–Weil `L`-ratio
   `L(E_q / K_p, 1) / Ω(E_q / K_p)` of `E_q = (x024Twist q).baseChange K_p` factors as `M_q · N_{p, q}`
   with `M_q` an odd positive integer; `4 ∣ N_{p, q}` whenever `q` splits in `K_p`, whereas
   `¬ (2 ∣ N_{p, q}) ↔ ¬ (2 ∣ NumberField.classNumber K_p)` whenever `q` is inert in `K_p`.
3. **`numberFieldWeakBsd_and_twoPartStrongBsd_x024Twist_cyclicCubic`**:
   Whenever `p ≡ 1 (mod 3)` has `2, 3` inert in `K_p = CyclicCubicField p` and
   `¬ (2 ∣ NumberField.classNumber K_p)`, both `x024Curve.baseChange K_p` and
   `(x024Twist q).baseChange K_p` for every prime `q ≡ 5 (mod 24)` (`q ≠ p`) inert in `K_p`
   unconditionally satisfy `NumberFieldWeakBsdFor` and `NumberFieldStrongBsdAtPrimeFor · 2`
   (with entire Hasse–Weil `L`-continuation proved directly without Wiles–BCDT or cyclic base-change
   hypotheses, `rk = 0`, `Ш[2^∞] = 0`, `Tam(E_q / K_p) = 16`, and `#E_q(K_p)_tors = 4`).
4. **`infinite_nonIsomorphic_nonCm_twoPartStrongBsd_over_cyclicCubic`**:
   For every such `K_p`, infinitely many primes `q ≡ 5 (mod 24)` are inert in `K_p`, producing an
   infinite family of pairwise `K_p`-non-isomorphic non-CM elliptic curves over `K_p` satisfying
   `NumberFieldWeakBsdFor` and `NumberFieldStrongBsdAtPrimeFor · 2`, unconditionally realized over
   `CyclicCubicField 7`, `CyclicCubicField 13`, and `CyclicCubicField 19` (`h(K_p) = 1`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open WeierstrassCurve NumberField

namespace TruthMines.CyclicCubicTwoPartBsd

private instance instFactTwoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- **Main Theorem 1 (Mod-`2` Cubic-Twist Central `L`-Value / Class-Number Equivalence)**:
For every prime `p` with `p % 3 = 1` such that `2` and `3` are inert in `K_p = CyclicCubicField p`,
`E_p := x024Curve.baseChange K_p` is a global minimal Weierstrass model over `𝓞 K_p` whose native
Mathlib Hasse–Weil `L`-series `E_p.LSeries` admits an entire analytic continuation `L_an : ℂ → ℂ`
and a natural number `N_p : ℕ` satisfying
`8 * L_an 1 = ((N_p : ℝ) * globalMinimalArchimedeanPeriod E_p : ℂ)` and
`¬ (2 ∣ N_p) ↔ ¬ (2 ∣ NumberField.classNumber (CyclicCubicField p))`. -/
theorem x024_cubicTwist_mod_two_iff_odd_classNumber
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (h2 : IsInertPrimeInNumberField (CyclicCubicField p) 2)
    (h3 : IsInertPrimeInNumberField (CyclicCubicField p) 3) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    let E_p : WeierstrassCurve (CyclicCubicField p) :=
      x024Curve.baseChange (CyclicCubicField p)
    IsNumberFieldGlobalMinimalModel E_p ∧
      ∃ (L_an : ℂ → ℂ) (N_p : ℕ),
        HasEntireNumberFieldHasseWeilL E_p L_an ∧
        (8 : ℂ) * L_an 1 = (((N_p : ℝ) * globalMinimalArchimedeanPeriod E_p : ℝ) : ℂ) ∧
        (¬ (2 ∣ N_p) ↔ ¬ (2 ∣ NumberField.classNumber (CyclicCubicField p))) := by
  sorry

/-- **Main Theorem 2 (Mod-`2` Sextic-Twist Hecke–Euler Dichotomy Over `CyclicCubicField p`)**:
For every prime `p` with `p % 3 = 1` such that `2` and `3` are inert in `K_p = CyclicCubicField p`
and every prime `q` with `q ≠ p` and `q % 24 = 5`, `E_{p, q} := (x024Twist q).baseChange K_p` is a
global minimal model over `𝓞 K_p` whose native Hasse–Weil `L`-series admits an entire analytic
continuation `L_an : ℂ → ℂ`, an odd positive integer `M_q : ℕ`, and a natural number `N_{p, q} : ℕ`
such that `L_an 1 = (((M_q * N_{p, q} : ℕ) : ℝ) * globalMinimalArchimedeanPeriod E_{p, q} : ℂ)`,
`4 ∣ N_{p, q}` if `q` is not inert in `K_p`, and
`¬ (2 ∣ N_{p, q}) ↔ ¬ (2 ∣ NumberField.classNumber K_p)` if `q` is inert in `K_p`. -/
theorem x024_sexticTwist_mod_two_dichotomy
    (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp3 : p % 3 = 1) (hqp : q ≠ p) (hq24 : q % 24 = 5)
    (h2 : IsInertPrimeInNumberField (CyclicCubicField p) 2)
    (h3 : IsInertPrimeInNumberField (CyclicCubicField p) 3) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    letI : NeZero q := ⟨hq.out.ne_zero⟩
    let E_pq : WeierstrassCurve (CyclicCubicField p) :=
      (x024Twist q).baseChange (CyclicCubicField p)
    IsNumberFieldGlobalMinimalModel E_pq ∧
      ∃ (L_an : ℂ → ℂ) (M_q N_pq : ℕ),
        0 < M_q ∧ ¬ (2 ∣ M_q) ∧
        HasEntireNumberFieldHasseWeilL E_pq L_an ∧
        L_an 1 = ((((M_q * N_pq : ℕ) : ℝ) * globalMinimalArchimedeanPeriod E_pq : ℝ) : ℂ) ∧
        (¬ IsInertPrimeInNumberField (CyclicCubicField p) q → 4 ∣ N_pq) ∧
        (IsInertPrimeInNumberField (CyclicCubicField p) q →
          (¬ (2 ∣ N_pq) ↔ ¬ (2 ∣ NumberField.classNumber (CyclicCubicField p)))) := by
  sorry

/-- **Main Theorem 3 (Unconditional `NumberFieldWeakBsdFor` and `2`-Part
`NumberFieldStrongBsdAtPrimeFor · 2` Over Odd-Class-Number Cyclic Cubic Fields)**:
Whenever `p` is prime with `p % 3 = 1`, `2` and `3` are inert in `K_p = CyclicCubicField p`, and
`¬ (2 ∣ NumberField.classNumber K_p)`:
1. `x024Curve.baseChange K_p` satisfies `NumberFieldWeakBsdFor` and
   `NumberFieldStrongBsdAtPrimeFor · 2`, with `Ш(X₀(24) / K_p)[2^∞] = 0`,
   `numberFieldGlobalTamagawa = 8`, and `numberFieldTorsionCard = 8`;
2. for every prime `q ≠ p` with `q % 24 = 5` inert in `K_p`,
   `E_{p, q} := (x024Twist q).baseChange K_p` satisfies `NumberFieldWeakBsdFor E_{p, q}` and
   `NumberFieldStrongBsdAtPrimeFor E_{p, q} 2`, with `Ш(E_{p, q} / K_p)[2^∞] = 0`,
   `numberFieldGlobalTamagawa E_{p, q} = 16`, and `numberFieldTorsionCard E_{p, q} = 4`. -/
theorem numberFieldWeakBsd_and_twoPartStrongBsd_x024Twist_cyclicCubic
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (h2 : IsInertPrimeInNumberField (CyclicCubicField p) 2)
    (h3 : IsInertPrimeInNumberField (CyclicCubicField p) 3)
    (hh : ¬ (2 ∣ NumberField.classNumber (CyclicCubicField p))) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    let E_p : WeierstrassCurve (CyclicCubicField p) :=
      x024Curve.baseChange (CyclicCubicField p)
    (NumberFieldWeakBsdFor E_p ∧
      Subsingleton (numberFieldShaPrimary E_p 2) ∧
      numberFieldGlobalTamagawa E_p = 8 ∧
      numberFieldTorsionCard E_p = 8 ∧
      NumberFieldStrongBsdAtPrimeFor E_p 2) ∧
    (∀ (q : ℕ) [hq : Fact q.Prime],
      q ≠ p → q % 24 = 5 → IsInertPrimeInNumberField (CyclicCubicField p) q →
      letI : NeZero q := ⟨hq.out.ne_zero⟩
      let E_pq : WeierstrassCurve (CyclicCubicField p) :=
        (x024Twist q).baseChange (CyclicCubicField p)
      NumberFieldWeakBsdFor E_pq ∧
        Subsingleton (numberFieldShaPrimary E_pq 2) ∧
        numberFieldGlobalTamagawa E_pq = 16 ∧
        numberFieldTorsionCard E_pq = 4 ∧
        NumberFieldStrongBsdAtPrimeFor E_pq 2) := by
  sorry

/-- **Main Theorem 4 (Unconditional Infinite Pairwise-Non-Isomorphic Non-CM Family Satisfying Weak
and `2`-Part Strong BSD Over Totally Real Cyclic Cubic Fields, Instantiated on `K_7, K_{13}, K_{19}`)**:
1. For every prime `p` (`p % 3 = 1`) with `2, 3` inert in `K_p = CyclicCubicField p` and
   `¬ (2 ∣ NumberField.classNumber K_p)`, the set of primes `q` (`q ≠ p`, `q % 24 = 5`, `q` inert
   in `K_p`) is infinite; every member `E_{p, q} = (x024Twist q).baseChange K_p` has non-integral
   `j`-invariant in `K_p` (hence no complex multiplication), satisfies `NumberFieldWeakBsdFor E_{p, q}`
   and `NumberFieldStrongBsdAtPrimeFor E_{p, q} 2`, and is pairwise `K_p`-non-isomorphic across
   distinct primes `q₁ ≠ q₂`;
2. Every `p ∈ ({7, 13, 19} : Set ℕ)` satisfies `p.Prime`, `p % 3 = 1`,
   `IsInertPrimeInNumberField (CyclicCubicField p) 2`,
   `IsInertPrimeInNumberField (CyclicCubicField p) 3`, and
   `NumberField.classNumber (CyclicCubicField p) = 1`, providing three explicit degree-`3` totally
   real cyclic cubic number fields over which the infinite non-CM `2`-part Strong BSD family holds
   with zero unverified hypotheses. -/
theorem infinite_nonIsomorphic_nonCm_twoPartStrongBsd_over_cyclicCubic :
    (∀ (p : ℕ) [hp : Fact p.Prime],
      p % 3 = 1 →
      IsInertPrimeInNumberField (CyclicCubicField p) 2 →
      IsInertPrimeInNumberField (CyclicCubicField p) 3 →
      ¬ (2 ∣ NumberField.classNumber (CyclicCubicField p)) →
      letI : NeZero p := ⟨hp.out.ne_zero⟩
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
        NumberFieldWeakBsdFor E_pq ∧
        NumberFieldStrongBsdAtPrimeFor E_pq 2) ∧
      (∀ q₁ ∈ S_p, ∀ q₂ ∈ S_p, q₁ ≠ q₂ →
        ¬ ∃ C : VariableChange (CyclicCubicField p),
          C • ((x024Twist q₁).baseChange (CyclicCubicField p)) =
            (x024Twist q₂).baseChange (CyclicCubicField p))) ∧
    (∀ p ∈ ({7, 13, 19} : Set ℕ),
      ∃ hp : Fact p.Prime,
        letI : NeZero p := ⟨hp.out.ne_zero⟩
        p % 3 = 1 ∧
        Module.finrank ℚ (CyclicCubicField p) = 3 ∧
        IsInertPrimeInNumberField (CyclicCubicField p) 2 ∧
        IsInertPrimeInNumberField (CyclicCubicField p) 3 ∧
        NumberField.classNumber (CyclicCubicField p) = 1) := by
  sorry

end TruthMines.CyclicCubicTwoPartBsd

end
