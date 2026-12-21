# Central `L`-Non-Vanishing and the `2`-Part of the Strong Birch–Swinnerton-Dyer Formula for an Infinite Non-CM Quadratic-Twist Family with Full Rational `2`-Torsion

Lean 4 package establishing the unconditional all-places Strong Birch–Swinnerton-Dyer decomposition
over `ℚ`, classical local completion-closure fidelity of `m`-Selmer and Tate–Shafarevich groups,
the universal split-conductor `2`-torsion halving obstruction, and central `L`-value non-vanishing
together with the exact `2`-part of the Strong Birch–Swinnerton-Dyer formula (`StrongBsdAtPrime (x024Twist q) 2`)
across the infinite non-CM full-rational-`2`-torsion quadratic-twist family
`X₀(24)^{(q)} : y² = (x + 2q)(x - q)(x - 2q)` (`q` prime, `q ≡ 5 (mod 24)`).

*(Draft status: all 14 algebraic, cohomological, local-completion fidelity, minimal-model, Tamagawa,
`LFunction`-twist, Hasse-bound, Sturm/Hecke, and `2`-Sylow modules compile with `0 sorry`; only the
single twisted modular-symbol assembly lemma `x024Twist_exists_analyticBsdData_unit_two` in
`Main.lean` carries a draft `sorry` while `X024ModularFormAndPeriod.lean` is finalized.)*

### Headline Theorems (`Main.lean` and `NonCmFullTwoTorsionBsd.lean`)

- **Unconditional all-places Strong BSD equivalence and completion-closure `Ш` fidelity**
  (`strongBsdFor_iff_strongBsdAtInfty_and_forall_strongBsdAtPrime` in `Main.lean`, `0 sorry`):
  for every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), without pre-assuming
  `Finite (ellipticTateShafarevich W)`,
  `StrongBsdFor W ↔ (StrongBsdAtInfty W ∧ ∀ (p : ℕ) [Fact p.Prime], StrongBsdAtPrime W p)`
  (formalizing Proposition 2.4 of B. S. Banwait and X. Huang, *Res. Number Theory* (2026), [`doi:10.1007/s40993-026-00800-8`](https://doi.org/10.1007/s40993-026-00800-8), [`arXiv:2601.16044v3`](https://arxiv.org/abs/2601.16044v3), June 4, 2026),
  and `ellipticTateShafarevich W = classicalCompletionTateShafarevich W` across `ℝ` and all `ℚ_[p]`
  (proved without scheme-theoretic Greenberg approximation in `LocalCompletionKummerAndShaFidelity.lean`).
- **Universal split-conductor `2`-torsion halving obstruction**
  (`eight_dvd_card_splitCubicCurve_of_split_odd_primes` in `NonCmFullTwoTorsionBsd.lean`, `0 sorry`):
  for any split cubic `y² = (x - e₁)(x - e₂)(x - e₃)` over `ℤ` with coprime root differences and any
  good prime `q ≡ 1 (mod 4)` splitting every odd prime divisor of `(e₂ - e₁)(e₃ - e₂)(e₃ - e₁)`,
  the unique `2`-torsion point at odd distance from both other roots halves in `E(𝔽_q)`, forcing
  `8 ∣ #E(𝔽_q)` and explaining why split-conductor `2`-part twist methods fail when
  `E(ℚ)[2] ≅ ℤ/2ℤ × ℤ/2ℤ` (Theorem 2.14 and Remark 2.15 of `arXiv:2601.16044v3`).
- **Infinite non-CM full-rational-`2`-torsion quadratic-twist family satisfying `L(E_q, 1) ≠ 0` and `BSD(E_q / ℚ, 2)`**
  (`infinite_primes_mod_24_eq_5` and `x024Twist_full_two_torsion_non_cm_strongBsdAtPrime_two` in `Main.lean`):
  across the infinite set of primes `q ≡ 5 (mod 24)`, every quadratic twist
  `x024Twist q : y² = (x + 2q)(x - q)(x - 2q)` of `X₀(24)` (`Cremona 24a1`) has non-integral
  `j`-invariant `35152 / 9 ∉ ℤ` (hence is **non-CM**), full rational `2`-torsion
  `(x024Twist q)(ℚ)[2] ≅ ℤ/2ℤ × ℤ/2ℤ` (`torsionCard = 4`), algebraic Mordell–Weil rank `0`,
  global minimal discriminant `2^8 · 3^2 · q^6`, exact local Tamagawa numbers `c₂ = 2`, `c₃ = 2`,
  `c_q = 4` (`globalTamagawaProduct = 16`), trivial `2`-primary Shafarevich–Tate group
  `shaPrimary (x024Twist q) 2 = ⊥` (both in `ContinuousCohomology.tateShafarevich` and in
  `classicalCompletionTateShafarevich`), non-vanishing central `L`-value `L_an 1 ≠ 0`, and satisfies
  both `StrongBsdAtInfty (x024Twist q)` and `StrongBsdAtPrime (x024Twist q) 2`.

### Invariant Conventions (`Defs.lean`)

- **Hasse–Weil `L`-series (`W.LSeries` and `HasEntireHasseWeilL`)**: anchored directly to Mathlib's
  `WeierstrassCurve.LSeries` (`Mathlib.AlgebraicGeometry.EllipticCurve.LFunction`), defined via
  local minimal models over the adic completions of `ℚ` at all finite primes, and proved invariant
  under arbitrary `VariableChange ℚ` in `AnalyticLAndContinuation.lean`.
- **Archimedean Néron real period and BSD regulator (`realPeriod W_min * bsdRegulator W P`)**:
  `realPeriod W_min` (`∫_{W_min(ℝ)} |ω_min|`) already incorporates the real connected-component
  factor `c_∞ = [W_min(ℝ) : W_min⁰(ℝ)] ∈ {1, 2}` (`c_∞ = 2` on every split cubic curve), while
  `bsdRegulator W P` equals the standard BSD / LMFDB regulator `Reg(W/ℚ)` directly (`bsdRegulator W ![] = 1`
  at rank `0`).
- **Tamagawa numbers and Shafarevich–Tate group**: `localTamagawaNumber W p` is the subgroup index
  `[W_min(ℚ_[p]) : W_{min,0}(ℚ_[p])]` on a global minimal Weierstrass model `W_min`, and
  `ellipticTateShafarevich W` is `ContinuousCohomology.tateShafarevich ratCompletion (ellipticTopRep W) 1`,
  proved equal to `classicalCompletionTateShafarevich W` across `ℝ` and every `ℚ_[p]`.

### Comparison with Closest Prior Art

- **B. S. Banwait and X. Huang (*Res. Number Theory* (2026), [`doi:10.1007/s40993-026-00800-8`](https://doi.org/10.1007/s40993-026-00800-8), [`arXiv:2601.16044v3`](https://arxiv.org/abs/2601.16044v3), June 4, 2026), S. Zhai (*Asian J. Math.* **20**(3), 475–502, 2016), and L. Cai, C. Li, and S. Zhai (*J. Lond. Math. Soc.* **101**(2), 714–734, 2020, [`arXiv:1712.01271v2`](https://arxiv.org/abs/1712.01271v2))**:
  Zhai (2016) established infinite non-CM rank-`0` quadratic-twist families satisfying `L(E_d, 1) ≠ 0`
  and `BSD(E_d / ℚ, 2)` when `E(ℚ)[2] = 0`; Cai–Li–Zhai (2020) and Banwait–Huang (2026, Theorem 2.14)
  established analogues when `E(ℚ)[2] ≅ ℤ/2ℤ`. Remark 2.15 of Banwait–Huang (`arXiv:2601.16044v3`)
  explicitly records that no analogue was available in the full rational `2`-torsion case
  `E(ℚ)[2] ≅ ℤ/2ℤ × ℤ/2ℤ`. Choosing primes `q ≡ 5 (mod 24)`—inert at both `3` and `ℚ(√2)` on
  `X₀(24)` rather than split at the odd conductor prime `3`—circumvents the split-conductor halving
  obstruction (`padicValNat 2 #X₀(24)(𝔽_q) = 3` cleanly matches `L(X₀(24), 1) / Ω⁺ = 1 / 8` and
  `(c₂ · c₃ · c_q) / (#E_tors)² = 16 / 16 = 1`), yielding an infinite non-CM full-rational-`2`-torsion
  family satisfying `L(E_q, 1) ≠ 0` and `StrongBsdAtPrime (x024Twist q) 2`.
- **A. Burungale and M. Flach (*Camb. J. Math.* **12**(2), 357–415, 2024) and X. Wan, Z. Xiang, and C. Xu ([`arXiv:2611.29641v1`](https://arxiv.org/abs/2611.29641v1), Nov 22, 2026)**:
  establish the exact Strong BSD formula (including the `2`-part) for **CM** elliptic curves over `ℚ`
  of analytic rank `0` and `1` respectively (such as congruent-number curves `y² = x³ - d² x` with
  `j = 1728 ∈ ℤ`). Every curve `x024Twist q` has non-integral `j`-invariant `35152 / 9 ∉ ℤ` and
  therefore has multiplicative reduction at `2` and `3` and **no complex multiplication**.
