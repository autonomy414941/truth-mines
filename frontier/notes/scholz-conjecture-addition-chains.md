---
status: active
related: [scholz-conjecture-addition-chains]
summary: Pure-kernel Lean 4 formalization of Brauer and Hansen Mersenne chain lifts, Schonhage's strict integer potential lower bound, an exact dynamic-programming Hansen decision procedure, carry-free DAG and m = 47 building-block obstructions on Clift's chains, and the symbolic n = 9,307,543 Mersenne bound l(2^9307543 - 1) <= 9,307,570.
---

# Scholz's Conjecture on Addition Chains

Arnold Scholz (1937) conjectured that for every integer $n \ge 1$, the minimum addition-chain
length $\ell(2^n - 1)$ satisfies

$$\ell(2^n - 1) \le n - 1 + \ell(n).$$

In `TruthMines/ScholzAdditionChains/`, we formalize the classical constructive upper-bound
hierarchy $\ell(n) \le \ell^0(n) \le \ell^*(n)$ of Brauer (1939) and Hansen (1959), Schönhage's
(1975) strict integer potential lower bound $4 m \cdot 6^s < 5 \cdot 2^r \cdot 5^s$ with binary
popcount control $\nu(m) \le 2^s$, an exact polynomial-time dynamic-programming decision procedure
for Hansen's $\ell^0$ underlined chains, and three machine-verified structural obstructions and
higher-order Mersenne constructions discovered by Neill M. Clift (2009–2011).

## Verified obstructions

- **Non-Hansen certification across Clift's $16$ listed length-$27$ chains for $n = 5{,}784{,}689$.**
  Using the kernel-proved equivalence `checkHansenChainBool_eq_true_iff`, we certify that Knuth's
  minimal non-Brauer number $12{,}509$ admits a length-$17$ Hansen underlining
  ($\ell(2^{12509} - 1) \le 12{,}525$), establish the upper bound $\ell(5{,}784{,}689) \le 27$, and
  verify that all $16$ listed length-$27$ addition chains in `cliftSixteenOptimalChains` for
  $5{,}784{,}689$ (`clift_sixteen_chains_valid_and_nonHansen`) admit **zero** valid Hansen
  underlinings. Combined with Clift's external branch-and-bound enumeration (*Computing* 91 (2011),
  265–284) showing $\ell(5{,}784{,}689) = 27$ and exhaustiveness of those $16$ chains (neither of
  which is proved in the kernel here), Hansen's 1959 theorem cannot be applied directly to an
  optimal chain of $5{,}784{,}689$.
- **Parallel-diamond carry-free DAG doubling-budget obstruction on `cliftMonsterChain` ($n = 32{,}428{,}466{,}573$).**
  Generalizing Brauer's and Hansen's constructions to carry-free bit-path labelings of a formal
  addition-chain DAG (`IsCarryFreeDAGLabeling`, where $n$ source-to-sink bit-paths carry distinct
  edge-label sums reaching $n - 1$), `incomparable_branches_doubling_budget_obstruction` proves
  that any two path-incomparable non-sink vertex subsets each carrying positive doubling demand
  force the total vertex doubling demand in that carry-free labeling model to be at least $n$
  (strictly exceeding $n - 1$). On the fixed length-$41$ chain `cliftMonsterChain` for
  $32{,}428{,}466{,}573$ (sourced from Clift's external search), every step $1 \le i \le 41$ within
  this fixed chain has a unique unordered summand pair, and the path-incomparable reconvergent
  branches $\{14\}$ and $\{10, 11\}$ obstruct **every** `IsCarryFreeDAGLabeling` across all
  summand-pair orientations of `cliftMonsterChain`
  (`clift_thirtyTwoBillion_unique_dag_doubling_obstruction`).
- **Impossible optimal building-block exponents at $m = 47$ and Clift's symbolic $n = 9{,}307{,}543$ strict-gap chain.**
  Universal chain compression (`strictAdditionChain_compression`) and exhaustive waypoint-pruned
  kernel DFS (`chainLength_fortySeven_eq_eight`,
  `no_optimal_fortySeven_chain_contains_eleven_and_twentyFour`) prove $\ell(47) = 8$ over all
  general addition chains and establish that **no** optimal chain for $47$ contains both $11$ and
  $24$, even though Clift's length-$54$ chain for $2^{47} - 1$ achieves $54 = 46 + \ell(47)$ using
  the shifted Mersenne blocks $2^3(2^{11}-1)$, $2^2(2^{23}-1)$, and $2^{24}-1$. Chaining symbolic
  shifted-Mersenne steps from this prefix (`clift_nineMillion_mersenne_upper_bound`) proves
  unconditionally in the pure kernel that $\ell(2^{9307543} - 1) \le 9{,}307{,}570$ alongside
  $\ell(9{,}307{,}543) \le 29$, reducing strict inequality
  $\ell(2^{9307543} - 1) < 9{,}307{,}543 - 1 + \ell(9{,}307{,}543)$ to the single finite lower
  bound $\ell(9{,}307{,}543) \ge 29$.

## Open hypotheses

- **Global Scholz inequality $\ell(2^n - 1) \le n - 1 + \ell(n)$ (`ScholzMersenneAdditionChainConjecture`).**
  Establishing Scholz's inequality for general integers requires constructions beyond direct
  carry-free bit-path labelings (`IsCarryFreeDAGLabeling`, subsuming Brauer star and Hansen
  underlined lifts) on a single chain for $n$, as illustrated on `cliftMonsterChain` at
  $n = 32{,}428{,}466{,}573$ and by the shifted-block reorganization at $m = 47$.
- **Pure-kernel discharge of $\ell(9{,}307{,}543) \ge 29$ (`StrictScholzInequalityAtNineMillionWitness`).**
  Combining Schönhage/Thurber–Clift branch-and-bound pruning certificates in the pure kernel to
  discharge $29 \le \ell(9{,}307{,}543)$ would unconditionally settle
  $\ell(2^{9307543} - 1) < 9{,}307{,}543 - 1 + \ell(9{,}307{,}543)$ inside `TruthMines`, formally
  refuting universal equality in Knuth's *TAOCP* Vol. 2, §4.6.3, Exercise 43.
- **Infinitude of non-Hansen numbers $\ell(n) < \ell^0(n)$ (`InfinitelyManyNonHansenNumbersConjecture`).**
  Proving unconditionally (including pure-kernel lower-bound and coverage certificates) that
  infinitely many integers $n$ satisfy $\ell(n) < \ell^0(n)$.
