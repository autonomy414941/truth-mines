# Erdős Problem 203: 2^k·3^l·m + 1 never prime (covering route)

Status: parked

## Target
Erdős #203 (erdosproblems.com/203; formal-conjectures `Erdos203.erdos_203`, category research open) asks whether some m with gcd(m, 6) = 1 makes every 2^k·3^l·m + 1 (k, l ≥ 0) composite. The only known way to show a "yes" is a covering certificate. That means finitely many primes p ∤ 6 with targets, so that every (k, l) has p | 2^k·3^l·m + 1 for one of them. When m = x^D, algebraic factorizations can be added.

**External state (18 Dec 2026).**
- The prior-art tool found no claimed solution.
- The lefttosolve / open-math-agents reduction tree reduces the problem to two open covering hypotheses, both unsolved there:
  - R1: prime-only coverings;
  - R2: coverings plus x^D algebraic factors.
- This card evaluates that covering route.

## Reformulation (argument)
**Prime events.** A prime p ≥ 5 with target t covers C_p(t) = {(k,l) : 2^k·3^l ≡ t (mod p)}.
- This set is a coset of the lattice L_p = {(k,l) : 2^k·3^l ≡ 1 (mod p)}.
- L_p has index n_p = |⟨2,3⟩ mod p| = lcm(ord_p 2, ord_p 3), and Z²/L_p is cyclic.
- Write 2 = g^a, 3 = g^b for a generator g of ⟨2,3⟩ mod p. Then C_p(t) = {a·k + b·l ≡ c (mod n_p)}.

**Periods.** A covering with period dividing N in both k and l can only use primes p | G(N) = gcd(2^N − 1, 3^N − 1), i.e. those with n_p | N.
- p = 3 only acts on the line l = 0, and p = 2 only on k = 0. Periodicity makes both useless.
- Necessary condition: S(N) = Σ_{p | G(N)} 1/n_p ≥ 1.
- Note the 2D mass of a prime is 1/n_p, not the 1/ord_p 2 it has in the Sierpiński problem.

**Algebraic events (m = x^D).** The extra events are:
- E_d = dZ² for each odd d | D (from y^d + 1);
- E_A = {k ≡ 2 (mod 4), l ≡ 0 (mod 4)} when 4 | D (from 4y⁴ + 1 = (2y²+2y+1)(2y²−2y+1)).

These force each target to satisfy that −1/t_p is a D-th power mod p.

**1D reductions.** Suppose all lattices used contain a common primitive direction v, i.e. the image of Z² is cyclic. Then the problem becomes an ordinary covering system, as for Sierpiński numbers.
- L_p contains exactly one direction mod n_p, namely (b : −a).
- So the best 1D-reducible family is a maximum-weight clique of pairwise direction-compatible primes.

## Results (provenance marked)
**R1 (exact computation).** Values of S(N):

| N | S(N) |
|---|---|
| 2520 | 0.9171 |
| 5040 | 1.0214 (first above 1) |
| 55440 | 1.1630 |
| 720720 | 1.2490 |
| 21,621,600 | ≥ 1.343 |
| 3.2·10¹¹ | ≥ 1.552 |

- At N = 2520, S < 1, so **no covering of any kind has period dividing 2520**.
- G(N) was factored completely (cofactor 1) for N ∈ {5040, 10080, 27720, 55440, 110880, 166320, 277200, 720720}.
- The last two S values are lower bounds: they only count primes below 2·10⁷.
- S(N) diverges like log log N (Σ 1/(p−1)), so density alone can never exclude coverings.

**R2 (exact computation + Hunter–Worsley inequality).** P(∪A_i) ≤ Σ P(A_i) − Σ_{(i,j)∈T} P(A_i∩A_j) for any spanning tree T.
- If L_p + L_q = Z², then |C_p ∩ C_q| = 1/(n_p·n_q) for every choice of targets.
- Maximum spanning trees over these forced overlaps bound the covered fraction:

| N | Bound on covered fraction |
|---|---|
| 5040 | 0.8424 |
| 55440 | 0.9503 |
| 110880 | 0.9613 |
| 166320 | 0.9721 |
| 277200 | 0.9860 |
| 360360 | 0.9331 |
| 720720 | 1.0171 (inconclusive) |

- **So no prime-only covering has a period dividing 277200 or 360360.**

**R3 (exact computation).** Maximum direction density, i.e. the exact maximum-weight clique over all directions:

| N | Max direction density |
|---|---|
| 5040 | 0.3550 |
| 55440 to 277200 | 0.4459 |
| 360360 | 0.4261 |
| 720720 | 0.4469 |

- The best family is {5, 19, 23, 71, 97} (n = 4, 18, 11, 35, 48), plus 1873 at 720720.
- So no 1D-reducible covering exists at these periods. Small primes clash: for example, 5 is direction-incompatible with 7, 11 and 13.

**R4 (heuristic computation).** Greedy plus local search, run exactly at 5040 and by Monte Carlo on 4·10⁶ points elsewhere, leaves this fraction uncovered:

| N | Uncovered |
|---|---|
| 5040 | 0.282 |
| 55440 | 0.239 |
| 720720 | 0.213 |
| 21,621,600 | 0.187 |

- This is about 0.75·e^(−S) at every period.
- Calibration: the same greedy finds 1D Sierpiński coverings for 2^k·m + 1 immediately, at N = 24 with p = 3 and at N = 720 without p = 3. So the gap comes from the 2D structure, not from the search.
- With m = x^D the greedy at 5040 is worse: 0.299 for D = 3 and 0.297 for D = 105. The forced D-th-power targets cost more than E_d covers.
- The event encoding was checked against direct evaluation of 2^k·3^l mod p, with 0 mismatches.

**Interpretation (heuristic).** In 2D the per-prime mass is 1/lcm(ord 2, ord 3). Cosets with different slopes overlap at a forced rate, and families sharing one slope stay below density 0.45.
- A covering, if one exists at all, needs S well above 1.5, i.e. periods N ≳ 10¹¹ and probably far more.
- The expected answer is "no such m". Proving that would require primes in {2^k·3^l·m + 1}, which is out of reach.
- A proof that **no covering certificate exists for any period** would be a genuine result, and would block both external reductions R1 and R2.

## Next steps
- Prove the 1D-reducible density is bounded for all N. Then turn the forced cross-slope overlaps into a 2D distortion or Hunter argument that holds for every N.
- Sharpen R2 to exclude 720720. Use pigeonhole collisions inside shared quotients: more than d primes with the same direction mod d must collide. Alternatively, optimize a small-prime core exactly, modulo translations.
- For R2-type certificates, bound the joint effect of the x^D target restriction and the E_d / E_A events exactly, not just by greedy.

## Branch / PR
No submission: these are route-level results, not progress on the problem statement itself. Reproduction scripts (prime-order table, completeness check, Hunter–Worsley and clique bounds, greedy heuristics with 1D calibration) are on fork branch `w-5/erdos-203-covering-route`, folder `certificates/erdos-203-two-three-covering/`. No PR.
