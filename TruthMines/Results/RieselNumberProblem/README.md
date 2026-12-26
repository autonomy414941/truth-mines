# TruthMines.Results.RieselNumberProblem

Pure-kernel Lean 4 formalization of unconditional covering barriers, exact odd-square Riesel families avoiding small primes, smallest base-$b$ Riesel numbers, and quantitative high-order prime barriers on the remaining open PrimeGrid Riesel candidates for the **Riesel Number Problem** ($k \cdot 2^n - 1$).

## Modules

1. `TruthMines.Results.RieselNumberProblem.OddSquareAndBaseRieselFamilies`
   - Core definitions (`IsRieselPrimeCoveringSet`, `IsBaseRieselNumber`, `IsBaseRieselPrimeCoveringSet`) and bridge `isRieselNumber_of_isRieselPrimeCoveringSet`.
   - Quadratic-reciprocity obstruction for odd squares (`mod_8_eq_1_or_7_of_dvd_odd_sq_riesel_odd_exp`: any odd prime dividing $m^2 \cdot 2^{2t+1} - 1$ satisfies $p \equiv \pm 1 \pmod 8$), forcing any covering set of an odd square to avoid $3$ and $5$ on odd exponents.
   - Explicit 20-prime table (`oddSqRieselTable`) covering all **odd** exponents $n$ with period $720$, combined with difference-of-squares factorization $(m \cdot 2^r - 1)(m \cdot 2^r + 1)$ on all **even** exponents $n = 2r$, proving `isRieselNumber_odd_sq_progression`: every root $m = \mathrm{oddSqRieselBaseRoot} + t \cdot \mathrm{oddSqRieselRootStep}$ satisfies $15 \mid m$, and every odd square $k = m^2$ is a Riesel number whose sequence terms $m^2 \cdot 2^n - 1$ are coprime to $15$ (never divisible by $3$ or $5$).
   - Exact smallest base-$b$ Riesel numbers and strict minimality (`not_isBaseRieselNumber_*`) for $b = 20$ ($k^* = 8$), $b = 32$ ($k^* = 10$), and $b = 8$ ($k^* = 14$).

2. `TruthMines.Results.RieselNumberProblem.MinimumCoveringCardinalityBarrier`
   - **Unconditional Six-Prime Minimum Covering Cardinality Barrier**: `six_le_card_of_isRieselPrimeCoveringSet` and `six_le_card_of_isPrimeCoveringSet` prove that every Riesel (and every Sierpiński) prime covering set $S$ for any odd integer $k \ge 1$ satisfies $6 \le |S|$.
   - **Sharpness**: `card_6_riesel_covering_landmark` verifies Riesel's $k = 509203$ with the 6-prime covering set $\{3, 5, 7, 13, 17, 241\}$ of period $24$.

3. `TruthMines.Results.RieselNumberProblem.RieselSignedSliceValuationEngine`
   - Signed-slice valuation engine for $Q = |k - 2^e|$ (`rieselSliceDiff k e`), unifying $k < 2^e$ and $k > 2^e$ via the common congruence $k^h \equiv 2^{eh} \pmod r$.
   - Zero-loop and bounded-scan rational-window cardinality bounds (`card_lt_of_riesel_zero_loop_window`, `card_lt_of_riesel_scanned_window`), CRT covering map (`exists_riesel_crt_covering_map`), and second-/third-order prime-counting lower bounds (`card_primes_sq_dvd_multOrderTwo_riesel_ge`, `card_primes_cube_dvd_multOrderTwo_riesel_ge`).

4. `TruthMines.Results.RieselNumberProblem.PrimeGridRieselCandidateBarriers`
   - Pratt primality certificates and quantitative high-order covering-set lower bounds for five open PrimeGrid Riesel candidates ($k < 509203$):
     - $k = 23669$ ($e = 72$, $P = 7365083296027$): $\ge 8{,}051{,}910{,}836{,}802{,}838{,}693{,}919{,}063$ ($> 8.05 \times 10^{24}$) primes with $P^2 \mid \operatorname{ord}_r(2)$.
     - $k = 31859$ ($e = 12$, $P = 661$): $\ge 64{,}778$ primes with $P^2 \mid \operatorname{ord}_r(2)$.
     - $k = 81041$ ($e = 26$, $P = 33513911$): $\ge 519{,}471{,}653{,}003{,}980$ ($P^2 \mid \operatorname{ord}_r(2)$) and $\ge 7{,}293{,}177{,}618{,}656{,}599{,}084{,}266$ ($> 7.29 \times 10^{21}$, $P^3 \mid \operatorname{ord}_r(2)$).
     - $k = 121889$ ($e = 40$, $P = 23902424041$): $\ge 232{,}101{,}136{,}430{,}768{,}445{,}914$ ($P^2 \mid \operatorname{ord}_r(2)$) and $\ge 1{,}493{,}633{,}013{,}314{,}520{,}208{,}287{,}467{,}705{,}232$ ($> 1.49 \times 10^{30}$, $P^3 \mid \operatorname{ord}_r(2)$).
     - $k = 129007$ ($e = 7$, $P = 64439$): $\ge 1{,}823{,}817{,}017$ ($P^2 \mid \operatorname{ord}_r(2)$) and $\ge 42{,}269{,}329{,}822{,}029$ ($P^3 \mid \operatorname{ord}_r(2)$).

5. `TruthMines.Results.RieselNumberProblem.Questions`
   - `@[open_question]` declarations for settled barriers (`RieselMinimumCoveringCardinalityBarrier`, `OddSquareProgressionRieselFamily`, `PrimeGridRieselCandidatesOrderBarrier`) and open minimality conjectures (`RieselSmallestNumberConjecture`, `ClavierSmallestBrierNumberConjecture` asking whether Clavier's `3316923598096294713661`, proved to be a Brier number in `isBrierNumber_clavier`, is the smallest Brier number).

## Axioms and Verification

All modules compile cleanly with `0 sorry`, `0 native_decide`, `-DwarningAsError=true -DautoImplicit=false`, and standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`).
