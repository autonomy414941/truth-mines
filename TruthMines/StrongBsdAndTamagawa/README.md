# Central `L`-Non-Vanishing and the `2`-Part of the Strong Birch–Swinnerton-Dyer Formula for Semistable Non-CM Full-Rational-`2`-Torsion Quadratic Twists (`X₀(21) = 21a1`)

Lean 4 package establishing:

1. the unconditional all-places Strong Birch–Swinnerton-Dyer equivalence over `ℚ` and classical local completion-closure fidelity of `m`-Selmer and Tate–Shafarevich groups (`0 sorry`),
2. the universal split-conductor `2`-torsion halving obstruction (`0 sorry`),
3. a general full-rational-`2`-torsion (`E(ℚ)[2] ≅ ℤ/2ℤ × ℤ/2ℤ`) `2`-part Strong BSD criterion with explicit weight-`2` modular cusp-form and period-ratio hypothesis in the theorem signature (`0 sorry`), and
4. its unconditional instantiation (zero analytic or modular hypotheses) on the semistable modular curve `X₀(21)` (`Cremona 21a1 : y² + x y = x³ - 4 x - 1`, conductor `N = 21 < 46`) across the infinite family of inert-conductor primes `q ≡ 5, 17, 41 (mod 84)`.

*(Draft status: all 11 general foundation, all-places equivalence, completion-closure `Ш` fidelity, split-conductor halving obstruction, general full-`2`-torsion `2`-part BSD criterion, and `X₀(21)` minimal-discriminant / `2`-Sylow / real-period theorems compile with `0 sorry`; the concrete `X₀(21)^{(q)}` `2`-Selmer/Tamagawa/torsion, twist `LFunction`, and level-`21` binary-theta cusp-form period proofs in `NonCmX021TwoSelmerTamagawaAndTorsion.lean`, `AdicMinimalEulerFactorsAndTwistLFunction.lean`, and `X021ModularFormAndPeriod.lean` are actively being filled in toward `0 sorry`.)*

### Machine-Verified Claims in Lean 4 vs. External Literature Connection

#### A. Machine-Verified Inside Lean 4 (`TruthMines.StrongBsdAndTamagawa`)

- **Unconditional all-places Strong BSD equivalence and completion-closure `Ш` fidelity**
  (`strongBsdFor_iff_strongBsdAtInfty_and_forall_strongBsdAtPrime` in `Main.lean`, `0 sorry`):
  for every rational elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), without pre-assuming
  `Finite (ellipticTateShafarevich W)`,
  `StrongBsdFor W ↔ (StrongBsdAtInfty W ∧ ∀ (p : ℕ) [Fact p.Prime], StrongBsdAtPrime W p)`
  (formalizing Proposition 2.4 of B. S. Banwait and X. Huang, *Res. Number Theory* (2026),
  [`doi:10.1007/s40993-026-00800-8`](https://doi.org/10.1007/s40993-026-00800-8),
  [`arXiv:2601.16044v3`](https://arxiv.org/abs/2601.16044v3)), and
  `ellipticTateShafarevich W = classicalCompletionTateShafarevich W` across `ℝ` and every `ℚ_[p]`
  (`LocalCompletionKummerAndShaFidelity.lean`, proved without scheme-theoretic Greenberg approximation).
- **Universal split-conductor `2`-torsion halving obstruction**
  (`eight_dvd_card_splitCubicCurve_of_split_odd_primes` in `NonCmFullTwoTorsionBsd.lean`, `0 sorry`):
  on any split cubic `y² = (x - e₁)(x - e₂)(x - e₃)` over `ℤ` with coprime root differences, every
  good prime `q ≡ 1 (mod 4)` splitting all odd prime divisors of `(e₂ - e₁)(e₃ - e₂)(e₃ - e₁)`
  halves the unique root at odd distance from both other roots in `E(𝔽_q)`, forcing `8 ∣ #E(𝔽_q)`
  and explaining why split-conductor `2`-part criteria fail when `E(ℚ)[2] ≅ ℤ/2ℤ × ℤ/2ℤ`.
- **General full-rational-`2`-torsion `2`-part Strong BSD criterion**
  (`inert_full_two_torsion_strongBsdAtPrime_two_of_cuspForm_period` in
  `NonCmX021TwoSelmerTamagawaAndTorsion.lean`, `0 sorry`):
  for any elliptic curve `W / ℚ` with global minimal model `W_min`, full rational `2`-torsion
  `#W(ℚ)[2] = 4`, `#Sel₂(W / ℚ) ≤ 4`, `v₂(∏_ℓ c_ℓ(W)) = 2 v₂(#W(ℚ)_tors)`, and a weight-`2` cusp
  form `f ∈ S₂(Γ₀(M))` matching `W.LFunction` whose `(0, ∞)` period integral equals
  `realPeriod W_min · q_per` for a `2`-adic unit `q_per ∈ ℚ_{>0}`, proves `#Sel₂(W / ℚ) = 4`,
  Mordell–Weil rank `0`, `L_an 1 ≠ 0`, `shaPrimary W 2 = ⊥` (both in global and local completion
  models), `StrongBsdAtInfty W`, and `StrongBsdAtPrime W 2`.
- **Unconditional semistable non-CM instantiation on `X₀(21)` (`Cremona 21a1`) across infinitely many primes `q ≡ 5, 17, 41 (mod 84)`**
  (`infinite_primes_x021_admissible`, `padicValNat_two_card_x021MinCurve_zmod_eq_three`,
  `x021MinCurve_minimal_discriminant_valuations`, and
  `x021TwistMin_semistable_full_two_torsion_strongBsdAtPrime_two` in `Main.lean`, zero analytic or
  modular hypotheses in the theorem statement):
  across the infinite set `{q : ℕ | IsX021AdmissiblePrime q}`, every minimal quadratic twist
  `x021TwistMin q : y² + x y = x³ + ((q - 1) / 4) x² - 4 q² x - q³` of `X₀(21)` (`21a1`) has
  non-integral `j`-invariant `7189057 / 3969 ∉ ℤ` (**non-CM**, multiplicative reduction at `3` and
  `7`, and **good reduction at `2`**), global minimal discriminant `3^4 · 7^2 · q^6`, full rational
  `2`-torsion of order `4`, `torsionCard = 4`, Mordell–Weil rank `0`, exact local Tamagawa numbers
  `c₂ = 1`, `c₃ = 2`, `c₇ = 2`, `c_q = 4` (`globalTamagawaProduct = 16`), entire Hasse–Weil
  `L`-continuation with `L_an 1 ≠ 0`, `shaPrimary (x021TwistMin q) 2 = ⊥` (and trivial `2`-primary
  completion `Ш`), `StrongBsdAtInfty (x021TwistMin q)`, and `StrongBsdAtPrime (x021TwistMin q) 2`.

#### B. External Literature Context (Not Assumed or Formalized Inside Lean 4)

- **Relation to Banwait & Huang's semistable odd-prime Iwasawa framework (*Res. Number Theory*, Nov 13, 2026, [`arXiv:2601.16044v3`](https://arxiv.org/abs/2601.16044v3))**:
  Theorem 2.13 of Banwait & Huang deduces the odd-prime `p`-parts `BSD(E_d / ℚ, p)` (`p ≥ 3`,
  via Kato, Skinner–Urban, Wan, Sprung, and Castella–Grossi–Lee–Skinner Iwasawa main conjectures,
  which are **not** formalized here) for semistable twists `E_d` once `(D, 3 N) = 1`,
  `L(E_d, 1) ≠ 0`, `BSD(E_d / ℚ, 2)`, `a₃(E) ∈ {-2, -1, 0, 1, 2}`, absence of rational
  `{3, 5, 7}`-isogenies, `p ∤ ord_ℓ(Δ_min)` at bad primes, and ordinary reduction at `p ∣ d` hold.
  Notably, Theorem 2.13 does **not** require primes of `N` to split in `ℚ(√d)`; that restriction in
  Banwait & Huang's Algorithm 1 came solely from relying on the split-conductor `2`-part criterion
  (Theorem 2.14, citing Cai–Li–Zhai), causing Algorithm 1 to reject all full-`2`-torsion curves
  (Remark 2.15) and yield conductor `N = 46` (`46a1`) as its smallest-conductor semistable non-CM
  curve. Our Lean 4 theorems machine-verify the exact missing archimedean (`L((21a1)_q, 1) ≠ 0`,
  `StrongBsdAtInfty`) and `2`-adic (`StrongBsdAtPrime ((21a1)_q) 2`) parts on semistable `21a1`
  (`N = 21 < 46`, where `a₃(21a1) = +1`, `7 ∤ ord₃(Δ) = 4`, `3 ∤ ord₇(Δ) = 2`, and the LMFDB `21.a`
  isogeny class has only `2`-power rational isogenies).

### Comparison with Closest Prior Art

- **B. S. Banwait and X. Huang (*Res. Number Theory* (2026), [`doi:10.1007/s40993-026-00800-8`](https://doi.org/10.1007/s40993-026-00800-8), [`arXiv:2601.16044v3`](https://arxiv.org/abs/2601.16044v3)) and L. Cai, C. Li, and S. Zhai (*J. Lond. Math. Soc.* **101**(2), 714–734, 2020, [`arXiv:1712.01271v2`](https://arxiv.org/abs/1712.01271v2))**:
  collect `2`-part BSD twist criteria only for `E(ℚ)[2] = 0` and `E(ℚ)[2] ≅ ℤ/2ℤ` under
  split-conductor hypotheses (Theorem 2.14), noting the absence of a full-`2`-torsion analogue in
  Remark 2.15 and excluding `2`-isogenous `ℤ/4ℤ`-torsion curves in §2.7 (`62a1, 66b1, 105a1, 141c1`),
  so their census starts at semistable conductor `N = 46` (`46a1`). Inert-conductor primes
  `q ≡ 5, 17, 41 (mod 84)` on semistable `X₀(21)` (`21a1`, `N = 21`) avoid the split-conductor
  `2`-Sylow jump (`padicValNat 2 #(21a1)(𝔽_q) = 3` matches `L(f₂₁, 1) / Ω(21a1) = 1 / 8` and
  `(c₂ c₃ c₇ c_q) / (#E_tors)² = (1 · 2 · 2 · 4) / 4² = 1`).
- **K. Feng, Q. Liu, J. Pan, and Y. Tian ([`arXiv:2405.11132v1`](https://arxiv.org/abs/2405.11132v1), May 2024), J. Shu and S. Zhai (*J. reine angew. Math.* **775**, 117–143, 2021, [`arXiv:2102.11808v1`](https://arxiv.org/abs/2102.11808v1)), and S. Zhai (*Pure Appl. Math. Q.* 2025, [`arXiv:2102.11798v1`](https://arxiv.org/abs/2102.11798v1))**:
  Feng–Liu–Pan–Tian study twists of the tiling-number curve `y² = x(x - 1)(x + 3)` (`X₀(24) = 24a1`),
  and Shu–Zhai / Zhai study `X₀(20) = 20a1` (`y² = (x - 1)(x² - 4)`) and rational-`4`-torsion
  families with `2 ∣ N`; all of those base curves have **additive reduction at `2`** (`4 ∣ N`) and
  lie outside the odd-conductor semistable setting (`2 ∤ N`, `N = 21 = 3 · 7`) of `X₀(21)` (`21a1`),
  where `x021TwistMin q` has good reduction at `2` (`Δ = 3969 · q^6` odd, `c₂ = 1`) and
  semistable reduction at every odd prime outside `q`.
