# Krzyż's Eighth-Coefficient Conjecture (`TruthMines.Results.KrzyzEighthExact`)

Jan Krzyż conjectured in 1968 (*Annales Universitatis Mariae Curie-Skłodowska, Sectio A*,
22/23/24, 1968/1970, Problem 1, p. 215) that for every holomorphic nonvanishing function
$f : \mathbb{D} \to \mathbb{D}$ ($0 < |f(z)| \le 1$ on $|z| < 1$) with Taylor series
$f(z) = \sum_{n \ge 0} a_n z^n$, every index $n \ge 1$ satisfies

$$|a_n| \le \frac{2}{e} \approx 0.7357588823,$$

attained up to rotations by $F_n(z) = \exp\!\bigl(-\frac{1 + z^n}{1 - z^n}\bigr)$. Individual
indices were previously established for $1 \le n \le 5$ classically (Krzyż–Reade 1967, MacGregor,
Tan 1983, Brown 1987, Samaris 2003) and for $n = 6$ (Wikström 2026, `arXiv:2610.15206`) and
$n = 7$ (Xie 2026, `arXiv:2611.00397`; Wikström `arXiv:2610.15206v2`), leaving $n = 8$ as the
smallest open index.

## Pure-Kernel Lean 4 Theorems vs. Bundled Exact-Integer Certificate Verification

Following repository Claim-to-Lean and Claim-to-Artifact parity rules, this package separates what
is proved unconditionally inside Lean 4's kernel from the multi-atom ($N = 4, 5$) root-to-leaf
dyadic Laurent-SOS subdivision trees bundled in plain-text JSON and replayed in exact integer
arithmetic, while leaving $N \in \{6, 7\}$ explicitly open:

1. **Unconditional Pure-Kernel Reduction to $4 \le N \le 7$ Deficient Support
   (`krzyz_eighth_four_to_seven_dichotomy`, `krzyz_eighth_of_four_to_seven_trees`):**
   Across all holomorphic nonvanishing $f : \mathbb{D} \to \mathbb{D}$, Lean 4's kernel discharges:
   * **General Herglotz measures & $N \ge 9$:** Carathéodory–Toeplitz truncation and compactness of
     the 8-slot atomic configuration space (`exists_extremal_atomicConfig_or_proved`), together
     with the total-mass envelope $t \ge 8 \implies |a_8| \le \sqrt{B_0(8)} < 2/e$
     (`sqrt_bL2Sq_eight_lt_two_div_e`).
   * **Full support $N = 8$:** Pure-kernel proof of the degree-8 Agler–McCarthy simple-root
     polynomial entropy inequality (`simple_root_entropy_eight_le_two_div_e` in
     `SimpleRootEntropy.lean`, adapting Lei–Zhang 2026 `arXiv:2605.03949`) combined with KKT
     boundary double-root factorization (`extremizer_N_eq_eight_impossible`).
   * **KKT individual and total mass lower bounds ($1 \le N \le 7$):** Fejér–Riesz factorization of
     the non-negative KKT trigonometric polynomial proves $m_j \ge 1/8$ for every active atom
     (`extremizer_mass_ge_one_eighth`), and boundary phase-slope reciprocals prove
     $\sum_{j=1}^N m_j \ge 8 / N$ (`extremizer_total_mass_ge_eight_div_N`), immediately ruling out
     $N \in \{1, 2\}$ against $t < 7/2$.
   * **Total mass $t \ge 7/2$:** 46 rank-1 Laguerre polynomial-completion interval cells on
     $[7/2, 113/16)$ plus monotonicity of $B_0$ on $[113/16, \infty)$ certify $|a_8| < 0.735 < 2/e$
     (`herglotz_exp_eighth_lt_two_div_e_of_ge_seven_halves` in `OneDimTables.lean`).
   * **Three-atom deficient support $N = 3$:** 273 three-variable trigonometric Laurent
     sum-of-squares corner witnesses and a 439-node dyadic bisection tree with concave
     $T$-operator coordinate elimination certify $|a_8| < 7357/10000 < 2/e$ across all stationary
     three-atom configurations inside Lean 4's kernel (`three_atom_subdiv_tree_exists`,
     `three_atom_deficient_support_lt` in `ThreeAtomExclusion.lean`).
   * **Soundness of $4 \le N \le 7$ dyadic subdivision trees:** `deficient_support_bound_of_tree`
     and `krzyz_eighth_of_four_to_seven_trees` prove inside Lean 4's kernel that valid
     `SubdivTree N` certificates (`SubdivTreeValid` at threshold $7357/10000 < 2/e$ on
     $[0, 7/2 - N/8]^N$) for $4 \le N \le 7$ imply `KrzyzEighthBoundProp`
     ($\|f^{(8)}(0)/8!\| \le 2/e$ for all nonvanishing holomorphic $f : \mathbb{D} \to \mathbb{D}$).

2. **Bundled Exact-Integer Verification of Complete $N = 3, 4, 5$ Subdivision Trees
   (`experiments/krzyz-uniform-bound/verify_krzyz_eighth_exact.py`):**
   Using 100% arbitrary-precision Python `int` arithmetic (zero floating-point operations in any
   certificate inequality, strict exact-`int` and non-negative remainder-radius checks, and direct
   endpoint verification against `tail_ub_nano`) with exact $2^{-30}$ outward-rounded binary
   exponentiation, verified 496-cell rank-3 $B_2$ directional curvature bounds, and 64-bit
   limb-packed Laurent Gram matrices $Q_+ Q_+^\top, Q_- Q_-^\top$, the committed certificate bundle
   `krzyz-eighth-certificates.json` (with four descriptive $N = 5$ SOS shards) replays complete
   root-box partition coverage for $N \in \{3, 4, 5\}$:
   * $N = 3$: 237 collapsed tree nodes (71 `.interp` leaves, 180 SOS + 55 1D vertices),
     $\max \text{ub}_9 = 734{,}415{,}369 < 735{,}700{,}000 < 10^9 \cdot (2/e)$ (also verified inside Lean 4's kernel).
   * $N = 4$: 1,051 collapsed tree nodes (349 `.interp` leaves, 1,025 SOS + 327 1D vertices),
     $\max \text{ub}_9 = 735{,}072{,}373 < 735{,}700{,}000$.
   * $N = 5$: 5,213 collapsed tree nodes (2,016 `.interp` leaves, 7,893 SOS + 1,937 1D vertices),
     $\max \text{ub}_9 = 735{,}125{,}482 < 735{,}700{,}000$.
   * Deficient-support atom counts $N \in \{6, 7\}$ (and pure-kernel inlining of $4 \le N \le 7$
     under `FourToSevenSubdivTreesKernelInlining` in `Questions.lean`) remain open.

## Module Structure

| Module | Contents |
| --- | --- |
| `CayleyLaguerre.lean` | Cayley–Laguerre polynomials $p_k(x)$, differential recurrences, $B_\ell(x)$ envelopes, and polynomial-completion norm bounds (`poly_completion_mul_bound`) |
| `LaguerreTransfer.lean` | Contraction transfer from Herglotz functions to 1D Laguerre envelopes (`herglotz_exp_eighth_le_bL2`) and multi-atom directional second derivatives |
| `SimpleRootEntropy.lean` | Degree-8 Agler–McCarthy simple-root polynomial entropy inequality (`jensen_part_ge`, `remainder_part_eight_ge`, `simple_root_entropy_eight_le_two_div_e`) |
| `ExtremizerExistence.lean` | Elementary rational $e$ bounds, canonical $F_8$ extremal (`extremalEight`), and compact 8-slot KKT extremizer reduction (`exists_extremal_atomicConfig_or_proved`) |
| `OneDimTables.lean` | Outward-rounded $2^{-30}$ binary exponentiation, 46-cell 1D tail completion ($t \ge 7/2 \implies |a_8| < 2/e$), and 496-cell rank-3 $B_2$ table (`allB2IntervalBounds_ray`) |
| `ExtremizerAndMassBounds.lean` | Fejér–Riesz KKT factorization, $m_j \ge 1/8$, $\sum m_j \ge 8/N$, exclusion of $N \in \{1, 2, 8\}$, and reduction to $3 \le N \le 7$ (`krzyz_eighth_of_deficient_support_bound`) |
| `LaurentSosAndInterpolation.lean` | Multi-variable trigonometric Laurent SOS corner bounds, concave $T$-operator box elimination, and `SubdivTreeValid` soundness (`krzyz_eighth_of_subdiv_trees`) |
| `ThreeAtomCertificateChecker.lean` | Pure-integer three-variable Laurent SOS and dyadic tree checker plus soundness proofs (`checkThreeAtomSos_sound`, `checkThreeAtomTree_sound`) |
| `ThreeAtomSosZeroFirst.lean` | Kernel-checked $N = 3$ Laurent SOS corner witnesses with $U_0 = 0$ |
| `ThreeAtomSosMidFirst.lean` | Kernel-checked $N = 3$ Laurent SOS corner witnesses with $0 < U_0 \le 100$ |
| `ThreeAtomSosOuterAndTree.lean` | Kernel-checked $N = 3$ Laurent SOS corner witnesses with $U_0 > 100$ and the 439-node dyadic bisection tree |
| `ThreeAtomExclusion.lean` | Assembly of all 273 $N = 3$ SOS witnesses, `three_atom_deficient_support_lt`, and `krzyz_eighth_of_four_to_seven_trees` |
| `Statement.lean` / `Solution.lean` | Canonical `Claim.*` statements and machine-checked proofs for the settled `n = 8` bounds |
| `Questions.lean` | Open follow-up questions (`FourToSevenSubdivTreesKernelInlining`, `KrzyzNinthCoefficientConjecture`) |
