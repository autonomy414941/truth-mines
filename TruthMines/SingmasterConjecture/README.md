# Singmaster's Conjecture: Boundary-Strip Reductions, `10^10` Census, Interior Sharpness, and Method Barriers

This package (`TruthMines.SingmasterConjecture`) develops a pure-kernel Lean 4 formalization of
structural reductions, infinite collision families, certified finite-cutoff classifications, and
analytic/local method obstructions for **Singmaster's Conjecture** (D. Singmaster, *Amer. Math.
Monthly* 78 (1971), 385–386), complementing existing Lean 4 upper-bound and interior formalizations
(C. Marín, $N(t) \le 2 \lfloor \log_2 t \rfloor$; M. Razeghi, `doi:10.5281/zenodo.24758073`,
Dec 2026, $N(t) \le C (\log t)^{1/2}$ and the MRSTT interior theorem).

## Main Formalized Results

1. **Exact Column Injectivity, Parity Characterization, and Non-Weakening Boundary-Strip Reduction**
   (`DefsAndColumnDecomposition.lean`):
   - `choose_strictMono_row`, `choose_row_inj`, `centralChoose_strictMono`, `leftHalf_col_inj`:
     strict row monotonicity and injectivity of every fixed Pascal column $k \ge 1$ on $n \ge k$
     (establishing at most one left-half solution $(n, k)$ with $2k \le n$ per column $k \ge 1$)
     and strict monotonicity of central binomial coefficients $\binom{2m}{m}$.
   - `pascalMultiplicity_eq_two_mul_strictLeft_add_central` and
     `odd_pascalMultiplicity_iff_exists_centralChoose`:
     exact reflection decomposition $N(t) = 2 \cdot \#\mathrm{strictLeft}(t) + \#\mathrm{central}(t)$
     and parity characterization $\mathrm{Odd}(N(t)) \iff \exists m \ge 1,\; \binom{2m}{m} = t$.
   - `pascalMultiplicity_eq_two_add_boundary_add_interior`,
     `singmasterBoundedMultiplicity_iff_boundaryStrip_of_interiorBound`, and
     `eventual_pascalMultiplicity_le_eight_of_single_boundary_and_mrstt`:
     for any boundary profile $W : \mathbb{N} \to \mathbb{N}$ admitting an eventual interior bound
     $\#\mathrm{interior}_W(t) \le B_{\mathrm{int}}$ ($t \ge T_{\mathrm{int}}$, as proved with
     $B_{\mathrm{int}} = 4$ for $W(n) = \lceil \exp((\log n)^{2/3 + \varepsilon}) \rceil$ by
     Matomäki, Radziwiłł, Shao, Tao, and Teräväinen, *Quart. J. Math.* 73 (2022), 1137–1177,
     `arXiv:2106.03335`), full `SingmasterBoundedMultiplicity` is strictly equivalent ($\iff$) to a
     uniform bound on `#nontrivialBoundaryStripSet W t`, and eventual finiteness of multi-column
     left-half boundary collisions implies $N(t) \le 8$ eventually.

2. **Lind–Singmaster Fibonacci Collisions, MRSTT Interior `4`-Bound Sharpness, and Arbitrary-Gap Falling-Factorial Collisions**
   (`FibonacciCollisionsAndInteriorSharpness.lean`):
   - `fib_cassini_pair`, `lind_choose_collision`,
     `four_le_linearInterior_and_six_le_pascalMultiplicity_lindEntry`,
     `mrstt_interior_four_bound_sharp`:
     pure-$\mathbb{N}$ proof of the infinite Lind–Singmaster Fibonacci collision family
     $$\binom{F_{2i+2} F_{2i+3}}{F_{2i} F_{2i+3}} = \binom{F_{2i+2} F_{2i+3} - 1}{F_{2i} F_{2i+3} + 1} \qquad (i \ge 1)$$
     (D. A. Lind, *Fibonacci Quart.* 6 (1968), 86–93; D. Singmaster, *Fibonacci Quart.* 13 (1975),
     295–298), proving unconditionally that for every sublinear boundary profile $W(n) \le n / 3$
     ($n \ge n_0$), infinitely many integers $t$ achieve at least $4$ interior solutions and at
     least $6$ total solutions—so the MRSTT interior bound $\le 4$ (`arXiv:2106.03335`, Theorem 1.3)
     cannot be lowered to $3$.
   - `mrstt_descFactorial_collision`, `infinite_arbitraryGap_descFactorial_collisions`:
     formalizes the MRSTT two-parameter falling-factorial collision family (`arXiv:2106.03335`,
     Eq. (1.5)): for every length gap $r = \ell - m \ge 1$ and scale $m \ge 1$, infinitely many pairs
     $(x, y)$ satisfy $(x)_{\ell} = (y)_m$ with arbitrarily large scale separation $y - x$,
     demonstrating why division by $k!$ (the non-Archimedean Kummer carry structure) is essential to
     interior boundedness.

3. **Certified `10^10` Multiplicity Classification and `m ≤ 34` Central Binomial Census**
   (`TenBillionCutoffAndCentralBinomialCensus.lean`):
   - Uses a division-free, `WellFounded`-free pure-kernel bracket verifier (`decide +kernel`, zero
     `native_decide`) over all non-trivial left-half candidates up to $10^{10}$ ($5{,}275$ pairs
     across $2 \le k \le 18$, $n \le 141{,}422$) to prove:
     - `pascalMultiplicity_three_thousand_three`: $N(3003) = 8$.
     - `pascalMultiplicity_six_sporadics`: $N(t) = 6$ for every
       $t \in \{120, 210, 1540, 7140, 11628, 24310\}$.
     - `ten_billion_multiplicity_classification`: for every integer $2 \le t \le 10^{10}$,
       $N(t) \le 8$, $5 \le N(t) \iff t \in \{120, 210, 1540, 3003, 7140, 11628, 24310\}$,
       $7 \le N(t) \iff t = 3003$, and $N(t) \ne 5 \land N(t) \ne 7$ (certifying the de Weger / Blom
       table in pure kernel up to $10^{10}$).
     - `pascalMultiplicity_centralChoose_eq_three`: for every $2 \le m \le 34$ (reaching
       $\binom{68}{34} = 28{,}453{,}041{,}475{,}240{,}576{,}740 > 2.84 \times 10^{19}$ via $528$
       certified column brackets), $N(\binom{2m}{m}) = 3$.

4. **Analytic Prime-Scale and All-Moduli Local Congruence Obstructions**
   (`MethodBarriersAndLocalObstructions.lean`, `Questions.lean`):
   - `no_admissibleVinogradovPrimeScale_below_twoThirds_threshold` and
     `admissibleVinogradovPrimeScale_iff_eq_at_twoThirds_threshold`:
     by the cubic concavity identity
     $(v - x) u^3 + (x - u) v^3 - (v - u) x^3 = (x - u)(v - x)(v - u)(u + x + v)$, the coupled
     MRSTT Kummer-carry balance inequalities $\eta \le c_{\mathrm{VK}} x^3 / L^2$ and
     $x - \log m + \eta \le c_{\mathrm{VK}} x^3 / L^2$ admit **no** prime scale
     $x = \log P \in (0, L]$ ($L = \log n$) below $c_{\mathrm{VK}} (\log m)^3 < \eta L^2$
     (with $\log m < (1 - c_{\mathrm{VK}}) L + \eta$), and admit the **unique** scale $x = x_0$
     ($P = m$) at the exact $2/3$-exponent threshold $c_{\mathrm{VK}} x_0^3 = \eta L^2$.
   - `no_admissibleGRHPrimeScale_below_logSquared_threshold` and
     `admissibleGRHPrimeScale_iff_eq_at_logSquared_threshold`:
     even under GRH square-root prime-sum cancellation $x / 2 - \log\log n$, no prime scale $x$
     satisfies $\eta \le x / 2 - \log\log n$ and $x - \log m + \eta \le x / 2 - \log\log n$
     whenever $\log m < 2(\log\log n + \eta)$ ($m < e^{2\eta} (\log n)^2$), with unique scale
     $x = 2(\log\log n + \eta)$ at threshold.
   - `choose_column_periodic_modEq`, `dvd_choose_factorial_mul`,
     `unbounded_local_multiplicity_across_arbitrary_columns`, and
     `highRow_four_leftColumn_local_lifts_three_thousand_three`:
     proves exact column periodicity $\binom{k! M u + b}{k} \equiv \binom{b}{k} \pmod M$ ($b \ge k$)
     and $M \mid \binom{k! M w}{k}$ ($w \ge 1$), deducing that for every modulus $M \ge 2$ (any
     finite Chinese Remainder congruence sieve), every column count $R$, and every height cutoff
     $N_0$, infinitely many targets $t = M v \ge 2$ simultaneously admit strict left-half congruences
     $\binom{n_k}{k} \equiv t \pmod M$ ($n_k \ge N_0$, $2k < n_k$) across all columns
     $1 \le k \le R$, while $t = 3003$ admits arbitrarily high strict left-half local lifts modulo
     every $M \ge 1$ simultaneously on all four left-half columns $k \in \{1, 2, 5, 6\}$.

## Verification

All five modules compile directly with Lean `v4.35.0` under `-DwarningAsError=true -DautoImplicit=false`
with zero `sorry`, zero `native_decide`, zero custom axioms (`[propext, Classical.choice, Quot.sound]`
only), and targeted `Mathlib.*` imports:

```bash
python3 tools/verify_lean.py TruthMines/SingmasterConjecture/*.lean
```
