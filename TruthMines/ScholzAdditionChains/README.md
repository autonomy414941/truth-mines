# Scholz's Conjecture on Addition Chains (`TruthMines.ScholzAdditionChains`)

Pure-kernel Lean 4 (`v4.35.0`) formalization of constructive reductions, exact dynamic-programming
decision algorithms, analytic-combinatorial lower bounds, and machine-verified method obstructions
for **Arnold Scholz's Conjecture on Addition Chains** (*Jahresber. Deutsch. Math.-Verein.* 47
(1937), Abt. II, 41–42):

$$\ell(2^n - 1) \le n - 1 + \ell(n) \qquad (n \ge 1),$$

where $\ell(n)$ denotes the minimum length $r$ of an addition chain
$1 = a_0, a_1, \dots, a_r = n$ with $a_i = a_j + a_k$ ($0 \le j, k < i$).

All proofs compile purely in the Lean 4 kernel (`0 sorry`, `0 native_decide`, zero custom axioms
beyond `[propext, Classical.choice, Quot.sound]`, `-DwarningAsError=true -DautoImplicit=false`).

## Architecture and Module Summary

| Module | Lines | Main Kernel-Verified Contributions |
| :--- | ---: | :--- |
| `DefsAndFactorBounds.lean` | 850 | General addition chains (`IsAdditionChain`), strictly increasing chains (`IsStrictAdditionChain`), Brauer star chains (`IsStarChain`), and Hansen underlined chains (`IsHansenUnderlinedChain`); minimum length hierarchy $\ell(n) \le \ell^0(n) \le \ell^*(n)$; factor bounds $\ell(ab) \le \ell(a) + \ell(b)$ and $\ell^*(ab) \le \ell^*(a) + \ell^*(b)$; binary popcount subadditivity and **Schönhage's strict integer potential lower bound** $4 m \cdot 6^s < 5 \cdot 2^r \cdot 5^s$ with $\nu(m) \le 2^s$. |
| `BrauerAndHansenMersenneLifts.lean` | 436 | Symbolic shifted-Mersenne identity $2^{a+s}(2^b - 1) + 2^s(2^a - 1) = 2^s(2^{a+b} - 1)$ and chain-extension builders; **Alfred Brauer's theorem (1939)** $\ell^*(2^n - 1) \le n - 1 + \ell^*(n)$; **Walter Hansen's theorem (1959)** $\ell(2^n - 1) \le n - 1 + \ell^0(n)$; unconditional Scholz bounds for all Hansen numbers ($\ell(n) = \ell^0(n)$), all $n = 2^k$, and all two-bit numbers $n = 2^a + 2^b$ ($b < a$, Gioia–Subbarao–Sugunamma 1962). |
| `PolynomialHansenCheckAndBarriers.lean` | 1,174 | Exact polynomial-time dynamic-programming characterization `checkHansenChainBool_eq_true_iff` of Hansen's $\ell^0$ underlined-chain property; certification of Knuth's minimal non-Brauer number $12{,}509$ as a length-$17$ Hansen number ($\ell(2^{12509} - 1) \le 12{,}525$); upper bound $\ell(5{,}784{,}689) \le 27$ and non-Hansen certification across Clift's **$16$ listed length-$27$ chains** for $n = 5{,}784{,}689$ (whose optimality and exhaustiveness are external branch-and-bound results of Clift 2011); general **incomparable-branch carry-free DAG doubling-budget obstruction** (`incomparable_branches_doubling_budget_obstruction`) under `IsCarryFreeDAGLabeling` and its instantiation across all summand-pair orientations of the fixed length-$41$ chain `cliftMonsterChain` for $32{,}428{,}466{,}573$. |
| `CliftFortySevenAndNineMillionChains.lean` | 588 | Universal general-to-strictly-increasing chain compression (`strictAdditionChain_compression`) preserving all entries $\le n$; exhaustive waypoint-pruned DFS proving $\ell(47) = 8$ over all general addition chains and proving that **no optimal chain for $47$ contains both $11$ and $24$**, contrasted against Clift's length-$54$ Mersenne chain building $2^{47} - 1$ from $2^3(2^{11}-1)$, $2^2(2^{23}-1)$, and $2^{24}-1$; unconditional symbolic verification of Clift's **strict-inequality Mersenne bound** $\ell(2^{9307543} - 1) \le 9{,}307{,}570$, $\ell(9{,}307{,}543) \le 29$, and the non-weakening reduction $29 \le \ell(9{,}307{,}543) \implies \ell(2^{9307543} - 1) < 9{,}307{,}543 - 1 + \ell(9{,}307{,}543)$. |
| `Questions.lean` | 186 | `@[open_question, search_keys ...]` milestone registry (`#frontier`) exporting three settled theorem bundles and three open frontier propositions (`ScholzMersenneAdditionChainConjecture`, `StrictScholzInequalityAtNineMillionWitness`, `InfinitelyManyNonHansenNumbersConjecture`). |

## Highlights of Verified Method Obstructions and Reductions

1. **Polynomial-Time Hansen Decision & Non-Hansen Certification on Clift's 16 Listed Chains for $n = 5{,}784{,}689$**:
   Rather than testing up to $2^{r-1}$ Boolean underlinings by brute force, `hansenActiveAt` tracks
   the exact reachable set of most-recent underlined indices `maxUnderlinedBefore u (m + 1)` via a
   forward dynamic-programming pass (scanning surviving candidate indices against prior summands in
   polynomial time). `checkHansenChainBool_eq_true_iff` proves exact soundness and completeness
   for every strictly increasing chain, allowing `decide +kernel` to certify Knuth's
   $n = 12{,}509$ positive rescue, the upper bound $\ell(5{,}784{,}689) \le 27$, and the
   simultaneous failure of Hansen's $\ell^0$ criterion on all $16$ listed length-$27$ chains in
   `cliftSixteenOptimalChains` for $n = 5{,}784{,}689$ (where $\ell(5{,}784{,}689) = 27$ and the
   exhaustiveness of those $16$ chains are external branch-and-bound results of Clift 2011 rather
   than kernel-proved coverage theorems).
2. **Parallel-Diamond Carry-Free DAG Obstruction on `cliftMonsterChain` ($n = 32{,}428{,}466{,}573$)**:
   In the carry-free bit-path DAG labeling model `IsCarryFreeDAGLabeling` (subsuming Brauer star
   and Hansen underlined lifts), lifting a fixed addition-chain DAG for $n$ to an addition chain
   for $2^n - 1$ requires the $n$ source-to-sink bit-paths to have distinct edge-label sums with
   maximum $n - 1$. `incomparable_branches_doubling_budget_obstruction` proves that whenever two
   path-incomparable non-sink vertex subsets each force positive outgoing doubling demand, every
   critical path of weight $n - 1$ misses at least one subset, forcing total vertex doubling demand
   $\ge n > n - 1$ in that carry-free labeling model. On the single fixed length-$41$ chain
   `cliftMonsterChain` for $32{,}428{,}466{,}573$ (identified externally by Clift),
   `cliftMonsterChain_unique_dag_audit` certifies that every step $1 \le i \le 41$ within this
   fixed chain has a unique unordered summand pair, and the path-incomparable reconvergent branches
   $\{14\}$ ($1536 + 1536 = 3072$) and $\{10, 11\}$ ($396 \to 793$ vs. $396 \to 397 \to 793$)
   obstruct every `IsCarryFreeDAGLabeling` across all summand-pair DAG orientations of
   `cliftMonsterChain`.
3. **Impossible Building Blocks ($m = 47$) and Symbolic $n = 9{,}307{,}543$ Strict-Gap Chain**:
   Exhaustive kernel DFS proves $\ell(47) = 8$ and proves that no length-$8$ chain for $47$ contains
   both $11$ and $24$. Nevertheless, Clift's length-$54$ chain for $2^{47} - 1$ achieves
   $54 = 47 - 1 + \ell(47)$ while simultaneously containing $2^3(2^{11} - 1)$, $2^2(2^{23} - 1)$,
   and $2^{24} - 1$. Extending this prefix symbolically via `isAdditionChain_shifted_step` and
   `isAdditionChain_mersenne_iterated_doubling` proves unconditionally in the pure kernel—without
   materializing multi-million-element lists or multi-million-bit integers—that
   $\ell(2^{9307543} - 1) \le 9{,}307{,}570$, reducing strict inequality
   $\ell(2^{9307543} - 1) < 9{,}307{,}543 - 1 + \ell(9{,}307{,}543)$ to the single finite lower
   bound $\ell(9{,}307{,}543) \ge 29$.

## Verification

```bash
python3 tools/verify_lean.py --standalone TruthMines/ScholzAdditionChains
```

## References

- Arnold Scholz, Aufgabe 253, *Jahresber. Deutsch. Math.-Verein.* **47** (1937), Abt. II, 41–42.
- Alfred Brauer, "On addition chains," *Bull. Amer. Math. Soc.* **45** (1939), 736–739.
- Walter Hansen, "Zum Scholz-Brauerschen Problem," *J. Reine Angew. Math.* **202** (1959), 129–136.
- A. A. Gioia, M. V. Subbarao, and M. Sugunamma, "The Scholz-Brauer problem in addition chains,"
  *Duke Math. J.* **29** (1962), 481–487.
- Arnold Schönhage, "A lower bound for the length of addition chains," *Theoret. Comput. Sci.*
  **1** (1975), 1–12.
- Donald E. Knuth, *The Art of Computer Programming*, Vol. 2: *Seminumerical Algorithms*, 3rd ed.,
  Addison-Wesley, 1998, §4.6.3, Exercise 43 (`[M50]`).
- Neill M. Clift, "Calculating optimal addition chains," *Computing* **91**(3) (2011), 265–284; see
  also `https://additionchains.com/ScholzBrauer.html` and
  `https://www.additionchains.com/ExactScholz1.html`.
