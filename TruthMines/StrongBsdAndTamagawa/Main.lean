module

public import TruthMines.StrongBsdAndTamagawa.X021ModularFormAndPeriod

/-!
# Unconditional `2`-Part Strong Birch–Swinnerton-Dyer Formula and Central `L`-Non-Vanishing for an Infinite Semistable Non-CM Quadratic-Twist Family with Full Rational `2`-Torsion (`X₀(21) = 21a1`)

Establishes four machine-verified headline results over `ℚ`:

1. **Unconditional All-Places Strong BSD Equivalence & Classical Completion Fidelity**
   (`strongBsdFor_iff_strongBsdAtInfty_and_forall_strongBsdAtPrime`, `0 sorry`):
   For **every** rational elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), without
   pre-assuming `Finite (ellipticTateShafarevich W)`,
   `StrongBsdFor W ↔ (StrongBsdAtInfty W ∧ ∀ (p : ℕ) [Fact p.Prime], StrongBsdAtPrime W p)`,
   and `ellipticTateShafarevich W = classicalCompletionTateShafarevich W` across `ℝ` and every
   `ℚ_[p]` (formalizing Proposition 2.4 of Banwait & Huang, *Res. Number Theory* 2026,
   `arXiv:2601.16044v3`).

2. **Universal Split-Conductor `2`-Torsion Halving Obstruction**
   (`eight_dvd_card_splitCubicCurve_of_split_odd_primes` in `NonCmFullTwoTorsionBsd.lean`, `0 sorry`):
   Proves that on any split cubic `y² = (x - e₁)(x - e₂)(x - e₃)` over `ℤ` with coprime root
   differences, every prime `q ≡ 1 (mod 4)` splitting all odd prime divisors of
   `(e₂ - e₁)(e₃ - e₂)(e₃ - e₁)` forces `8 ∣ #E(𝔽_q)`, explaining why split-conductor `2`-part
   twist criteria fail in the full rational `2`-torsion setting (Theorem 2.14, Remark 2.15, and
   §2.7 of `arXiv:2601.16044v3`).

3. **General Full-Rational-`2`-Torsion `2`-Part Strong BSD Criterion with Explicit Cusp-Form Period
   Hypothesis** (`inert_full_two_torsion_strongBsdAtPrime_two_of_cuspForm_period` in
   `NonCmX021TwoSelmerTamagawaAndTorsion.lean`, `0 sorry`):
   Provides the general full-rational-`2`-torsion criterion (`E(ℚ)[2] ≅ ℤ/2ℤ × ℤ/2ℤ`) alongside
   Cases (1)–(3) of Theorem 2.14 of Banwait & Huang (`arXiv:2601.16044v3`), with the weight-`2`
   cusp-form and `2`-adic unit period-ratio input stated explicitly in the theorem type.

4. **Unconditional Instantiation on the Semistable Non-CM Modular Curve `X₀(21)` (`Cremona 21a1`,
   conductor `N = 21 < 46`) Across Infinitely Many Primes `q ≡ 5, 17, 41 (mod 84)`**
   (`infinite_primes_x021_admissible` and
   `x021TwistMin_semistable_full_two_torsion_strongBsdAtPrime_two`, zero analytic or modular
   hypotheses):
   Across the infinite set `{q : ℕ | IsX021AdmissiblePrime q}`, every minimal quadratic twist
   `x021TwistMin q : y² + x y = x³ + ((q - 1) / 4) x² - 4 q² x - q³` of `X₀(21)` (`21a1`) satisfies:
   * non-integral `j`-invariant `(x021TwistMin q).j = 7189057 / 3969 ∉ ℤ` (hence **non-CM**);
   * global `ℤ`-minimality `IsGlobalMinimalModel (x021TwistMin q)` with minimal discriminant
     `3969 · q^6 = 3^4 · 7^2 · q^6` (good reduction at `2`, multiplicative reduction at `3` and `7`);
   * full rational `2`-torsion `Nat.card (nsmulTorsionSubgroup (x021TwistMin q).toAffine.Point 2) = 4`,
     `torsionCard (x021TwistMin q) = 4`, and algebraic Mordell–Weil rank `0`
     (`IsMordellWeilBasisModTorsion (x021TwistMin q) ![]`);
   * exact local Tamagawa numbers `c₂ = 1`, `c₃ = 2`, `c₇ = 2`, `c_q = 4`, and
     `globalTamagawaProduct (x021TwistMin q) = 16`;
   * entire Hasse–Weil `L`-continuation and central `L`-value non-vanishing
     `∃ L_an : ℂ → ℂ, HasEntireHasseWeilL (x021TwistMin q) L_an ∧ L_an 1 ≠ 0`;
   * unconditional `2`-primary Shafarevich–Tate triviality `shaPrimary (x021TwistMin q) 2 = ⊥` and
     `primaryTorsionSubgroup (classicalCompletionTateShafarevich (x021TwistMin q)) 2 = ⊥`; and
   * both `StrongBsdAtInfty (x021TwistMin q)` and **`StrongBsdAtPrime (x021TwistMin q) 2`**.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical Real

namespace TruthMines.StrongBsdAndTamagawa

/-! ## Section 1: Unconditional All-Places Strong BSD Equivalence (Proposition 2.4 of `arXiv:2601.16044v3`) -/

/-- **Unconditional All-Places Strong BSD Equivalence and Classical Completion Fidelity (`0 sorry`)**:
For every rational elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), without pre-assuming
finiteness of `Ш(W/ℚ)`, the full Strong Birch–Swinnerton-Dyer leading-coefficient formula
`StrongBsdFor W` holds if and only if `StrongBsdAtInfty W` and `∀ p, StrongBsdAtPrime W p` hold;
moreover `ellipticTateShafarevich W` agrees identically with `classicalCompletionTateShafarevich W`
across `ℝ` and all `ℚ_[p]`. -/
theorem strongBsdFor_iff_strongBsdAtInfty_and_forall_strongBsdAtPrime
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    (StrongBsdFor W ↔
      (StrongBsdAtInfty W ∧ ∀ (p : ℕ) [Fact p.Prime], StrongBsdAtPrime W p)) ∧
    ellipticTateShafarevich W = classicalCompletionTateShafarevich W :=
  ⟨strongBsdFor_iff_analyticBsdData_and_forall_strongBsdAtPrime W
      (isOfFinAddOrder_ellipticTateShafarevich W)
      (globalTamagawaProduct_pos W),
   ellipticTateShafarevich_eq_classicalCompletionTateShafarevich W⟩

/-! ## Section 2: Unconditional Semistable Full-Rational-`2`-Torsion Non-CM Headline Theorem on `X₀(21)` (`21a1`) -/

/-- **Unconditional Central `L`-Non-Vanishing and `2`-Part Strong Birch–Swinnerton-Dyer Formula for
the Infinite Semistable Non-CM Full-Rational-`2`-Torsion Twist Family `(21a1)^{(q)}`
(`q` Prime, `q ≡ 5, 17, 41 mod 84`)**:
Instantiates `inert_full_two_torsion_strongBsdAtPrime_two_of_cuspForm_period` unconditionally (with
zero analytic or modular hypotheses) across the infinite family of primes
`{q : ℕ | IsX021AdmissiblePrime q}` (`infinite_primes_x021_admissible`) on the semistable modular
curve `X₀(21)` (`Cremona 21a1`, conductor `N = 21 < 46`), supplying the missing analytic
non-vanishing (`L((21a1)_q, 1) ≠ 0`) and `2`-part BSD (`StrongBsdAtPrime (x021TwistMin q) 2`)
inputs for semistable full-`2`-torsion twists noted in Theorem 2.13, Theorem 2.14, and Remark 2.15
of Banwait & Huang (*Res. Number Theory* 2026, `arXiv:2601.16044v3`). -/
theorem x021TwistMin_semistable_full_two_torsion_strongBsdAtPrime_two
    (q : ℕ) (hadm : IsX021AdmissiblePrime q) :
    letI : (x021TwistMin q).IsElliptic := x021TwistMin_isElliptic hadm.1.ne_zero
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    letI : Fact q.Prime := ⟨hadm.1⟩
    ((x021TwistMin q).j = (7189057 : ℚ) / 3969 ∧ ¬ ∃ m : ℤ, (x021TwistMin q).j = (m : ℚ)) ∧
    IsGlobalMinimalModel (x021TwistMin q) ∧
    Nat.card (nsmulTorsionSubgroup (x021TwistMin q).toAffine.Point 2) = 4 ∧
    torsionCard (x021TwistMin q) = 4 ∧
    IsMordellWeilBasisModTorsion (x021TwistMin q) ![] ∧
    (localTamagawaNumber (x021TwistMin q) 2 = 1 ∧
     localTamagawaNumber (x021TwistMin q) 3 = 2 ∧
     localTamagawaNumber (x021TwistMin q) 7 = 2 ∧
     localTamagawaNumber (x021TwistMin q) q = 4 ∧
     globalTamagawaProduct (x021TwistMin q) = 16) ∧
    (∃ L_an : ℂ → ℂ, HasEntireHasseWeilL (x021TwistMin q) L_an ∧ L_an 1 ≠ 0) ∧
    shaPrimary (x021TwistMin q) 2 = ⊥ ∧
    primaryTorsionSubgroup (classicalCompletionTateShafarevich (x021TwistMin q)) 2 = ⊥ ∧
    StrongBsdAtInfty (x021TwistMin q) ∧
    StrongBsdAtPrime (x021TwistMin q) 2 := by
  obtain ⟨hq_prime, hq4, hq3, hq7⟩ := isX021AdmissiblePrime_iff_mod.mp hadm
  let _ : (x021TwistMin q).IsElliptic := x021TwistMin_isElliptic hq_prime.ne_zero
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ : Fact q.Prime := ⟨hq_prime⟩
  let _ : NeZero (21 * q ^ 2) :=
    ⟨Nat.mul_ne_zero (by decide) (pow_ne_zero 2 hq_prime.ne_zero)⟩
  have hj := x021TwistMin_j_eq_and_not_int hq_prime.ne_zero
  have hmin : IsGlobalMinimalModel (x021TwistMin q) :=
    x021TwistMin_isGlobalMinimalModel q hq4 (by omega) (by omega)
  have hminFor : IsGlobalMinimalModelFor (x021TwistMin q) (x021TwistMin q) :=
    ⟨⟨1, one_smul _ _⟩, hmin⟩
  have h2tors : Nat.card (nsmulTorsionSubgroup (x021TwistMin q).toAffine.Point 2) = 4 :=
    x021TwistMin_card_two_torsion hq_prime.pos
  have hdesc := x021TwistMin_twoSelmer_shaTwo_rankZero q hadm
  have htors := (x021TwistMin_torsionCard q hadm).1
  have hc2 := x021TwistMin_localTamagawaNumber_two hadm
  obtain ⟨hc3, hc7, hcq, htam⟩ := x021TwistMin_local_and_globalTamagawaProduct q hadm
  have htam_tors :
      (padicValNat 2 (globalTamagawaProduct (x021TwistMin q)) : ℤ) =
        2 * (padicValNat 2 (torsionCard (x021TwistMin q)) : ℤ) := by
    rw [htam, htors]
    have hv16 : padicValNat 2 (16 : ℕ) = 4 := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, padicValNat.prime_pow]
    have hv4 : padicValNat 2 (4 : ℕ) = 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
    rw [hv16, hv4]
    norm_num
  obtain ⟨f_q, q_per, hq_exp, hq_pos, hper_int, hper_unit⟩ :=
    x021TwistMin_exists_twistedCuspForm_and_unit_two_period q hadm
  have hgen :=
    inert_full_two_torsion_strongBsdAtPrime_two_of_cuspForm_period (x021TwistMin q)
      hminFor h2tors hdesc.1 hdesc.2.1.le htam_tors (21 * q ^ 2) f_q hq_exp hq_pos hper_int hper_unit
  exact ⟨⟨hj.1, fun ⟨m, hm⟩ ↦ hj.2 ⟨m, hm.symm⟩⟩, hmin, h2tors, htors, hgen.2.2.1,
    ⟨hc2, hc3, hc7, hcq, htam⟩, hgen.2.2.2.1, hgen.2.2.2.2.1, hgen.2.2.2.2.2.1,
    hgen.2.2.2.2.2.2.1, hgen.2.2.2.2.2.2.2⟩

end TruthMines.StrongBsdAndTamagawa

end
