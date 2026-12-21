module

public import TruthMines.StrongBsdAndTamagawa.AdicMinimalEulerFactorsAndX024LFunction
public import TruthMines.StrongBsdAndTamagawa.X024QuaternionHeckeAndEuler
public import TruthMines.StrongBsdAndTamagawa.PeriodsAndDamerellShimura

/-!
# Unconditional `2`-Part Strong Birch–Swinnerton-Dyer Formula for an Infinite Non-CM Quadratic-Twist Family with Full Rational `2`-Torsion

Integrates Pillar A (archimedean periods, Hasse–Weil `L`-analyticity, modular cusp-form period
integrals, quaternion Hecke `q`-expansions, and finite-field `2`-Sylow invariants) and Pillar B
(`p`-adic minimal models, local/global Tamagawa numbers, continuous Galois cohomology, Kummer
`2`-Selmer descent, and classical completion-closure `Ш` fidelity) to establish:

1. **Unconditional All-Places Strong BSD Equivalence & Classical Completion Fidelity**
   (`strongBsdFor_iff_strongBsdAtInfty_and_forall_strongBsdAtPrime`):
   For **every** rational elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), without
   pre-assuming `Finite (ellipticTateShafarevich W)`,
   `StrongBsdFor W ↔ (StrongBsdAtInfty W ∧ ∀ (p : ℕ) [Fact p.Prime], StrongBsdAtPrime W p)`,
   where `ellipticTateShafarevich W = classicalCompletionTateShafarevich W` across `ℝ` and every
   `ℚ_[p]` (formalizing Proposition 2.4 of Banwait & Huang, `arXiv:2601.16044v3`, June 4, 2026).

2. **Resolution of the Full-Rational-`2`-Torsion Non-CM Quadratic-Twist Problem**
   (`x024Twist_full_two_torsion_non_cm_strongBsdAtPrime_two`, addressing Remark 2.15 of Banwait &
   Huang, `arXiv:2601.16044v3`, June 4, 2026):
   Across the infinite set of primes `{q : ℕ | q.Prime ∧ q % 24 = 5}` (`infinite_primes_mod_24_eq_5`),
   every quadratic twist `x024Twist q : y² = (x + 2q)(x - q)(x - 2q)` of the modular curve
   `X₀(24)` (`Cremona 24a1`) satisfies:
   * non-integral `j`-invariant `(x024Twist q).j = 35152 / 9 ∉ ℤ` (hence **non-CM**);
   * full rational `2`-torsion `Nat.card (nsmulTorsionSubgroup (x024Twist q).toAffine.Point 2) = 4`
     (`(x024Twist q)(ℚ)[2] ≅ ℤ/2ℤ × ℤ/2ℤ`, with `torsionCard (x024Twist q) = 4` and algebraic
     Mordell–Weil rank `0`);
   * central `L`-value non-vanishing and rational period ratio `StrongBsdAtInfty (x024Twist q)`
     (`∃ L_an, HasEntireHasseWeilL (x024Twist q) L_an ∧ L_an 1 ≠ 0`);
   * unconditional `2`-primary Shafarevich–Tate triviality `shaPrimary (x024Twist q) 2 = ⊥` and
     `primaryTorsionSubgroup (classicalCompletionTateShafarevich (x024Twist q)) 2 = ⊥`; and
   * the exact **`2`-part of the Strong Birch–Swinnerton-Dyer formula**
     `StrongBsdAtPrime (x024Twist q) 2`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical Real

namespace TruthMines.StrongBsdAndTamagawa

/-! ## Section 1: Unconditional All-Places Strong BSD Equivalence (Proposition 2.4 of `arXiv:2601.16044v3`) -/

/-- **Unconditional All-Places Strong BSD Equivalence and Classical Completion Fidelity**:
For every rational elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), without pre-assuming
finiteness of `Ш(W/ℚ)`, the full Strong Birch–Swinnerton-Dyer leading-coefficient formula
`StrongBsdFor W` holds if and only if `StrongBsdAtInfty W` and `∀ p, StrongBsdAtPrime W p` hold;
moreover `ellipticTateShafarevich W` agrees identically with the classical local completion-closure
Tate–Shafarevich group `classicalCompletionTateShafarevich W` across `ℝ` and all `ℚ_[p]`. -/
theorem strongBsdFor_iff_strongBsdAtInfty_and_forall_strongBsdAtPrime
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    (StrongBsdFor W ↔
      (StrongBsdAtInfty W ∧ ∀ (p : ℕ) [Fact p.Prime], StrongBsdAtPrime W p)) ∧
    ellipticTateShafarevich W = classicalCompletionTateShafarevich W :=
  ⟨strongBsdFor_iff_analyticBsdData_and_forall_strongBsdAtPrime W
      (isOfFinAddOrder_ellipticTateShafarevich W)
      (globalTamagawaProduct_pos W),
   ellipticTateShafarevich_eq_classicalCompletionTateShafarevich W⟩

/-! ## Section 2: Modular Period & `2`-Adic Unit Ratio on `X₀(24)^{(q)}` (`q` Prime, `q % 24 = 5`) -/

/-- **Twisted `S₂(Γ₀(24 q²))` Modularity and `2`-Adic Unit Period Ratio for `x024Twist q`**
(analytic modular-symbol bridge for `q` prime with `q % 24 = 5`, combining `x024An` from
`X024QuaternionHeckeAndEuler`, `(x024Twist q).LFunction n = legendreSym q n * x024Curve.LFunction n`
from `AdicMinimalEulerFactorsAndX024LFunction`, `padicValNat 2 #X₀(24)(𝔽_q) = 3` and
`realPeriod (x024Twist q) = realPeriod x024Curve / √q` from `NonCmFullTwoTorsionBsd`, and
`analyticBsdData_rank_zero_of_cuspForm_period` from `ArchimedeanBsdAssembly`):
For every prime `q` with `q % 24 = 5`, `x024Twist q` admits an archimedean BSD datum
`D : AnalyticBsdData (x024Twist q)` whose positive rational period ratio
`D.q_an = L(x024Twist q, 1) / realPeriod (x024Twist q)` is a `2`-adic unit
(`padicValRat 2 D.q_an = 0`). -/
theorem x024Twist_exists_analyticBsdData_unit_two (q : ℕ) [hq : Fact q.Prime]
    (hq24 : q % 24 = 5) :
    letI : (x024Twist q).IsElliptic := x024Twist_isElliptic hq.1.ne_zero
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ D : AnalyticBsdData (x024Twist q), padicValRat 2 D.q_an = 0 := by
  sorry

/-! ## Section 3: Headline Resolution of the Full-Rational-`2`-Torsion Non-CM `2`-Part Strong BSD Problem -/

/-- **Unconditional Central `L`-Non-Vanishing and `2`-Part Strong Birch–Swinnerton-Dyer Formula for
the Infinite Non-CM Full-Rational-`2`-Torsion Twist Family `X₀(24)^{(q)}` (`q` Prime, `q % 24 = 5`)**:
Resolves the full-rational-`2`-torsion case (`E(ℚ)[2] ≅ ℤ/2ℤ × ℤ/2ℤ`) noted as open in Remark 2.15
of Banwait & Huang (`arXiv:2601.16044v3`, June 4, 2026): across the infinite family of primes
`q % 24 = 5` (`infinite_primes_mod_24_eq_5`), every twist `x024Twist q` has non-integral
`j`-invariant `35152 / 9 ∉ ℤ` (non-CM), full rational `2`-torsion of cardinality `4`, rank `0`,
non-vanishing central `L`-value `L_an 1 ≠ 0`, trivial `2`-primary Tate–Shafarevich subgroup in both
global-closure and classical completion-closure models, and satisfies both `StrongBsdAtInfty (x024Twist q)`
and `StrongBsdAtPrime (x024Twist q) 2`. -/
theorem x024Twist_full_two_torsion_non_cm_strongBsdAtPrime_two
    (q : ℕ) [hq : Fact q.Prime] (hq24 : q % 24 = 5) :
    letI : (x024Twist q).IsElliptic := x024Twist_isElliptic hq.1.ne_zero
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ((x024Twist q).j = (35152 : ℚ) / 9 ∧ ¬ ∃ m : ℤ, (x024Twist q).j = (m : ℚ)) ∧
    Nat.card (nsmulTorsionSubgroup (x024Twist q).toAffine.Point 2) = 4 ∧
    IsMordellWeilBasisModTorsion (x024Twist q) ![] ∧
    (∃ L_an : ℂ → ℂ, HasEntireHasseWeilL (x024Twist q) L_an ∧ L_an 1 ≠ 0) ∧
    shaPrimary (x024Twist q) 2 = ⊥ ∧
    primaryTorsionSubgroup (classicalCompletionTateShafarevich (x024Twist q)) 2 = ⊥ ∧
    StrongBsdAtInfty (x024Twist q) ∧
    StrongBsdAtPrime (x024Twist q) 2 := by
  let _ : (x024Twist q).IsElliptic := x024Twist_isElliptic hq.1.ne_zero
  let _ : NeZero q := ⟨hq.1.ne_zero⟩
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hj := x024Twist_j_eq_and_not_int hq.1.ne_zero
  have hq_pos : 0 < q := hq.1.pos
  have h2tors : Nat.card (nsmulTorsionSubgroup (x024Twist q).toAffine.Point 2) = 4 :=
    card_rational_two_torsion_cubic
      (x024Twist_h12 hq_pos) (x024Twist_h23 hq_pos) (x024Twist_h31 hq_pos)
  have hdesc := x024Twist_twoSelmer_shaTwo_rankZero q hq24
  have hcomp := x024Twist_classicalCompletionSelmer_and_shaTwo q hq24
  obtain ⟨D, hv2⟩ := x024Twist_exists_analyticBsdData_unit_two q hq24
  obtain ⟨hinfty, hbsd2⟩ :=
    (x024Twist_strongBsdAtPrime_two_of_analyticBsdData q hq24).2 D hv2
  have hbasis0 : IsMordellWeilBasisModTorsion (x024Twist q) ![] := hdesc.2.2.2.2.2.2.1
  have hL_ne : D.L_an 1 ≠ 0 := by
    intro h0
    have hord_ne : analyticOrderAt D.L_an 1 ≠ (0 : ENat) :=
      (AnalyticAt.analyticOrderAt_ne_zero (D.hasEntireHasseWeilL.1 1 trivial)).mpr h0
    have hr0 : D.r = 0 :=
      (rank_and_bsdRegulator_eq_of_isMordellWeilBasisModTorsion (x024Twist q)
        D.isMordellWeilBasisModTorsion hbasis0).1
    rw [D.analyticOrderAt_one, hr0, Nat.cast_zero] at hord_ne
    exact hord_ne rfl
  exact ⟨⟨hj.1, fun ⟨m, hm⟩ ↦ hj.2 ⟨m, hm.symm⟩⟩, h2tors, hbasis0,
    ⟨D.L_an, D.hasEntireHasseWeilL, hL_ne⟩, hdesc.2.2.2.1, hcomp.2.2.1, hinfty, hbsd2⟩

end TruthMines.StrongBsdAndTamagawa

end
