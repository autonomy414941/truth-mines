# Alpern's Symmetric Rendezvous Value on the Line

## Main results

Two identical players start at distance $2$ on the real line $\mathbb{R}$ with independent uniform
initial orientations $\sigma_1, \sigma_2 \in \{-1, +1\}$, move at maximum speed $1$ along
continuous trajectories (`PureStrategy`, equipped with the compact-open/pointwise Borel
$\sigma$-algebra), and must use the same Borel probability measure `x : MixedStrategy` over
`PureStrategy`. The **symmetric rendezvous value** on the line is
$$R^s = \inf_{x} \mathbb{E}_{s_1, s_2 \sim x}\!\left[\frac{1}{4}\sum_{\sigma_1, \sigma_2 \in \{\pm 1\}} \inf\{t \ge 0 : \sigma_1 s_1(t) = 2 + \sigma_2 s_2(t)\}\right],$$
and the **directed-line rendezvous value** $R_U$ is the corresponding infimum when both players
share the same orientation ($\sigma_1 = \sigma_2$, satisfying $R_U \le R^s$).

This directory formally verifies new lower and upper bounds that simultaneously beat **both**
endpoints of the published benchmark interval $(4.1520, 4.2574)$ of Q. Han, D. Du, J. C. Vera, and
L. F. Zuluaga (*Operations Research* 56(3), 2008, pp. 772–782, DOI `10.1287/opre.1070.0439`),
cutting **47.3%** of that published gap (and also exceeding the $4.1820$ lower bound cited without
a published derivation in Richard Weber's research notes by $+0.0170$, cutting $26.4\%$ of
$(4.1820, 4.2574)$):

| Quantity | Previous published benchmark (Han–Du–Vera–Zuluaga 2008) | New formally proved bound | Improvement |
| :--- | :--- | :--- | :--- |
| Lower bound on $R_U$ and $R^s$ | $4.1520$ ($n = 7$, SDP) | $\frac{4199}{1000} = 4.199$ ($n = 9$, exact integer Cholesky) | **$+0.0470$** |
| Upper bound on $R^s$ | $4.2574$ ($n = 15$, 128 generators) | $\frac{425452}{100000} = 4.25452$ ($n = 18$, 372 generators, exact $\frac{1697999546}{399105172} \approx 4.25451652$) | **$-0.00288$** |
| Open interval width | $0.1054$ | $0.05552$ | **$-47.3\%$** |

Lean 4 verifies all headline theorems with zero `sorry`, zero `native_decide`, zero warnings,
narrow Mathlib imports, and only the three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- `TruthMines.Results.AlpernRendezvous.alpernDirectedRendezvousLowerBound`
- `TruthMines.Results.AlpernRendezvous.alpernSymmetricRendezvousLowerBound`
- `TruthMines.Results.AlpernRendezvous.alpernSymmetricRendezvousUpperBound`

## Mathematical context and proof architecture

Steve Alpern (1995) introduced the symmetric rendezvous problem on the line and proved $R^s \le 5$.
Subsequent upper bounds were given by Anderson and Essegaier (1995: $4.5678$), Baston (1999:
$4.4182$), and Uthaisombut (2006 working paper: $4.3931$). Han, Du, Vera, and Zuluaga
(*Operations Research* 56(3), 2008) reduced the directed-line lower bound to a finite-horizon
fractional quadratic program on integer grid strategies and proved $4.1520 < R_U \le R^s < 4.2574$,
conjecturing $R^s = 4.25$.

Our formalization consists of two independent halves built on the same continuous-time definitions:

### 1. Lower bound ($4.199 \le R_U \le R^s$)
1. **Continuous-time foundation (`Defs.lean`)**: defines `PureStrategy`, `MixedStrategy`,
   `orientedMeetingTime`, `symmMeetingTime`, `dirMeetingTime`, `symmetricRendezvousValue`,
   `directedRendezvousValue`, proves $R_U \le R^s$ (`directedRendezvousValue_le_symmetricRendezvousValue`),
   and sets up integer grid paths `GridSeq` / `gridToPure`.
2. **Directed-Line Grid Domination (`GridDomination.lean`)**: proves the directed-line case of
   Han et al.'s grid domination theorem (sufficient for $R_U \le R^s$; Han et al. Theorem 1
   handles all four orientations on the undirected line) via diagonal coordinates
   $u(t) = (t + s(t)) / 2$, $v(t) = (t - s(t)) / 2$, constructing a Borel-measurable projection
   `gridProject : PureStrategy → GridSeq` that pointwise dominates `dirMeetingTime`.
3. **Finite-Horizon Reduction & $\mathbb{Z}_2$ Copositive Cholesky Duality (`DirectedLower.lean`)**:
   proves Han et al. Lemma 4 for every probability measure on `GridSeq` using elementary
   restricted-measure normalization (requiring neither disintegration nor existence of an optimal
   mixed strategy), and proves weak duality from exact integer factor matrices $L_+, L_-$
   certifying the **entrywise** inequalities (a copositive PSD-plus-nonnegative decomposition)
   $$2q(L_+ L_+^\top + L_- L_-^\top) \le_{\text{entrywise}} B^2\bigl(q A_4 - 4p(J - I)\bigr), \qquad
     2q(L_+ L_+^\top - L_- L_-^\top) \le_{\text{entrywise}} B^2\bigl(q C_4 - 4p J\bigr).$$
4. **Pure-Kernel Kronecker Verification (`KroneckerDot.lean`, `LowerCertData.lean`,
   `LowerCertPrefix*.lean`, `LowerCert.lean`)**: stores the lower-triangular factors $L_+, L_-$ in
   compact 20-bit triangular form, unpacks each 256-entry row via Horner recursion into 49-bit
   Kronecker polynomials, and computes all 65,792 Gram dot products (32,896 upper-triangular pairs
   across both factors $L_+, L_-$, certifying all 65,536 entries of each block by symmetry) via
   single GMP `Nat.mul` / `Nat.div` / `Nat.mod` operations inside `decide +kernel` across 11
   zero-Mathlib-import dyadic-prefix shards.

### 2. Upper bound ($R^s \le 4.25452$)
1. **General $n$-Markovian Renewal Theorem (`MarkovianUpper.lean`)**: given any finite weighted
   family of length-$n$ grid generators that is pairwise *distance-preserving* (whenever two oriented
   blocks fail to meet by step $n$, their signed displacements match), constructs the i.i.d.
   re-randomized $n$-Markovian mixed strategy over `Measure.infinitePi` and proves via truncated
   meeting times and monotone convergence that
   $$R^s \le \frac{\sum_{i,j} w_i w_j m_4(i, j)}{4 D^2 - \sum_{i,j} w_i w_j p_4(i, j)}.$$
2. **Pure-Kernel Distance-Preserving Clique Verification (`UpperCertData.lean`,
   `UpperCertPrefix*.lean`, `UpperCert.lean`)**: verifies a 372-generator length-18 clique
   ($D = 10000$, $\mathrm{numM} = 1697999546$, $\mathrm{numP} = 894828$) using base-$(10^7, 10^{13})$
   packed pure-`Nat` row sums across 12 zero-Mathlib-import dyadic-prefix shards under
   `decide +kernel`, yielding $R^s \le \frac{1697999546}{399105172} < \frac{425452}{100000}$.

## Module structure

1. `Defs.lean` — Continuous-time rendezvous definitions, Borel measurability, $R_U \le R^s$, and
   grid strategies.
2. `GridDomination.lean` — Diagonal-coordinate Borel projection `gridProject` and
   `directedRendezvousValue_eq_gridInf`.
3. `DirectedLower.lean` — Finite-horizon inequality and $\mathbb{Z}_2$ copositive Cholesky weak
   duality (`directedRendezvousValue_ge_of_cholesky_blocks`,
   `symmetricRendezvousValue_ge_of_cholesky_blocks`).
4. `LowerCertData.lean` — Zero-Mathlib compact 20-bit $n = 9$ Cholesky data and pure-`Nat`
   directed-line pair checker built on `TruthMines.Core.Verification.KroneckerPacking`.
5. `LowerCertPrefixMMMM.lean` … `LowerCertPrefixPP.lean` (11 files) — Zero-Mathlib `decide +kernel`
   shards verifying all 32,896 upper-triangular Cholesky pairs via `KroneckerPacking.checkUpperRange`.
6. `KroneckerDot.lean` — Trajectory equivalence, block symmetry, and `checkPair_sound`, delegating
   Kronecker substitution, Horner unpacker, and range-checker soundness to `TruthMines.Core.Verification.KroneckerPackingSoundness`.
7. `LowerCert.lean` — Assembles the 11 lower-bound shards into `lowerCert_hA` and `lowerCert_hC`.
8. `MarkovianUpper.lean` — Infinite-product $n$-Markovian renewal upper bound
   (`symmetricRendezvousValue_le_markov`).
9. `UpperCertData.lean` — Zero-import $n = 18$ 372-generator clique table and packed pure-`Nat`
   orientation scanners.
10. `UpperCertPrefixMMMM.lean` … `UpperCertPrefixPMMM.lean` (12 files) — Zero-Mathlib-import
    `decide +kernel` shards verifying all 372 rows of the clique.
11. `UpperCert.lean` — Base-$(10^7, 10^{13})$ decoding soundness and `symmetricRendezvousValue_le`.
12. `Questions.lean` — Headline theorems (`directedRendezvousValue_ge`, `symmetricRendezvousValue_ge`,
    `symmetricRendezvousValue_bounds`) in `Statement.lean` / `Solution.lean`, and open conjectures in `Questions.lean`.

## Verification

Run from the repository root:

```bash
lake build TruthMines
python3 tools/verify_lean.py --compiled --allow-no-theorems --json TruthMines/Results/AlpernRendezvous/*.lean
python3 experiments/alpern-rendezvous/verify_alpern_bounds.py
```
