# Signed automorphisms of Hadamard matrices

At order $2676 = 12 \times 223$, the orbit constraints leave 19 possible odd prime
orders for a signed automorphism. A $12 \times 12$ odd integer orbit frame exists.
Realizing such a frame by cyclic sign blocks, and existence of a Hadamard matrix
at this order, remain open.

The catalogue counts below refer to the 78 open Hadamard orders up to 10000 as of December 2026; the Lean stabilizer bound also applies to composite $p$.

## Modules and Main Theorems

- [`Proof/SignedAutomorphisms.lean`](Proof/SignedAutomorphisms.lean)
  - `hadamard_order_one_or_two_or_four_dvd`: any positive Hadamard order is $1$, $2$, or a
    multiple of $4$.
  - `SignedPerm.exists_diag_conj_ofPerm_of_prime_pow_eq_one` and `exists_unsignedPrimeAutData`:
    every odd-prime signed automorphism $(g_L, g_R) \in \mathrm{Aut}_{\pm}(H)$ of a Hadamard
    matrix $H$ normalizes via diagonal $\{\pm 1\}$ conjugation to an unsigned permutation
    automorphism $(\sigma_L, \sigma_R)$ with equal row and column fixed-point counts $f < n$ and
    $q \mid (n - f)$ (extending classical prime-automorphism fixed-point and orbit-matrix theory
    for symmetric designs and Hadamard matrices due to Hughes 1957, Aschbacher 1971, and
    Tonchev 1983, 1985).
  - `UnsignedPrimeAutData.orbitCount_dominance_and_mod_eight`: universal orbit-dominance inequality
    $f \le k = (n - f)/q$ (equivalently $f(q + 1) \le n$) and universal congruence
    $8 \mid (q - 1)(k - f)$ for all $n \ge 4$ and every odd prime $q$.
  - `UnsignedPrimeAutData.split_orthogonality_of_fixedPoints_lt_prime` and
    `free_prime_automorphism_orbit_matrix`: assume $0 < f < q$. Then $f = 1$, $f = 2$, or $4 \mid f$.
    In this range, $f \ge 2$ implies $f \le k$ and $2 \mid k$, and $f \ge 3$ implies $4 \mid k$.
    When $n = t p$ with $p$ an odd prime and $1 \le t < p$, an order-$p$ signed automorphism
    forces $f = 0$ and the existence of a $t \times t$ all-odd integer matrix $A$ satisfying
    $A A^{\mathsf{T}} = (t p) I_t$.
  - `order2676_prime_automorphism_spectrum`: eliminates $367$ of the $386$ odd primes $\le 2676$
    and all primes $q > 223$, proving that any odd-prime signed automorphism of an order-$2676$
    Hadamard matrix has order in the $19$-prime candidate superset `order2676CandidateOddPrimes`
    $= \{3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 83, 107, 167, 191, 223\}$ (an upper
    bound on possible odd-prime automorphism orders, as existence at order $2676$ and realizability
    of individual primes remain open), with primes $q > 47$ restricted to
    $(q, f) \in \{(83, 20), (107, 1), (167, 4), (191, 2), (223, 0)\}$.
- [`Proof/NormalizerObstructions.lean`](Proof/NormalizerObstructions.lean)
  - `normalizer_multiplier_orbit_matrix_congruence`: if an order-$t p$ Hadamard matrix ($1 \le t < p$)
    with $p$ an odd prime admits a nontrivial order-$p$ signed automorphism normalized by an odd-prime order-$\ell$ signed
    automorphism with $t < \ell$ and nontrivial conjugation multiplier ($p \nmid m$ and
    $p \nmid (m - 1)$), then there is an all-odd $t \times t$
    orbit frame $A$ ($A A^{\mathsf{T}} = (t p) I_t$) whose entries satisfy
    $A(i, j) \equiv \pm 1 \pmod{2\ell}$.
  - `not_normalizer_centralizer_of_lt_prime`: closes the centralizing case $p \mid (m - 1)$
    ($C_p \times C_\ell$), proving that for odd primes $p \ne \ell$ with $1 \le t < p$ and
    $t < \ell$, no nontrivial order-$\ell$ signed automorphism can commute with a nontrivial
    order-$p$ signed automorphism of an order-$t p$ Hadamard matrix.
  - `not_sylow_normalizer_prime_of_no_congruent_odd_square_sum` and
    `not_sylow_normalizer_prime_of_two_mul_sub_one_sq_gt`: unify the $p \mid m$, $p \mid (m - 1)$,
    and $p \nmid m(m - 1)$ branches into unconditional Sylow-normalizer prime obstructions (valid
    for every exponent $m \in \mathbb{N}$ under $1 \le t < p$, $t < \ell$, and $\ell \ne p$). Across
    the $78$ catalogue entries, restricting to orders $n = t p \le 10000$ ($1 \le t < p$) and odd primes
    $\ell \mid (p - 1)$ with $t < \ell$, the closed-form bound $(2\ell - 1)^2 > t p$ rules out
    $59$ triples $(n, p, \ell)$, while the exact congruent odd $t$-square sum test rules out $75$
    triples ($16$ additional triples with $(2\ell - 1)^2 \le t p$).
  - `order2676_no_prime37_normalizer_of_prime223`,
    `order2876_no_prime359_normalizer_of_prime719`,
    `order4460_no_prime37_normalizer_of_prime223`,
    `order3788_no_prime11_normalizer_of_prime947`, and
    `order5308_no_prime13_or_17_normalizer_of_prime1327`: unconditional exclusion (for all
    $m \in \mathbb{N}$, both centralizing and metacyclic) of $\ell = 37$ from
    $\vert N_G(P_{223})\vert$ at open orders $2676$ and $4460$, $\ell = 359$ from
    $\vert N_G(P_{719})\vert$ at $2876$, $\ell = 11$ from $\vert N_G(P_{947})\vert$ at $3788$, and
    $\ell \in \{13, 17\}$ from $\vert N_G(P_{1327})\vert$ at $5308$.
  - `fourOddFrame_stabilizer_card_le_eight`, `fourOddFrame_stabilizer_eq_one_of_odd_pow`, and
    `hurwitzFrameOrder44_stabilizer_attains_eight`: sharp $2$-group bound
    $\vert\mathrm{Stab}_{\pm}(A)\vert \le 8$ (with triviality of every odd-order stabilizer element)
    on the two-sided signed-permutation stabilizer of any $4 \times 4$ odd frame of scale $4p$
    whenever $p \equiv 11 \pmod{12}$ (covering $38$ catalogue entries $4p$ with prime $p$, from
    $2876 = 4 \times 719$ to $9836 = 4 \times 2459$), with sharpness witnessed at $p = 11$
    ($n = 44$) by the Hurwitz quaternion frame.
- [`Proof/OrbitFrameLift.lean`](Proof/OrbitFrameLift.lean)
  - `blockDiagThree_mul_hadamard_isOddOrbitFrame`, `paleyHadamardOrder12_isHadamard`,
    `paleyQuaternionOrbitFrame2676_isOddOrbitFrame`, and `exists_oddOrbitFrameOrder2676`:
    proves that for any $4 \times 4$ integer matrix $Q$ with $Q Q^{\mathsf{T}} = m I_4$ and odd row
    sums and any order-$12$ Hadamard matrix $H_{12}$, the product
    $A = \operatorname{diag}(Q, Q, Q) H_{12}$ is a $12 \times 12$ all-odd integer matrix satisfying
    $A A^{\mathsf{T}} = (12 m) I_{12}$. Instantiating $Q = L(14, 5, 1, 1)$
    ($14^2 + 5^2 + 1^2 + 1^2 = 223$, $Q Q^{\mathsf{T}} = 223 I_4$) and $H_{12}$ with the Paley
    order-$12$ Hadamard matrix resolves `OddOrbitFrameOrder2676Exists` positively (showing that no
    Gram/parity obstruction exists at the $12 \times 12$ orbit-sum level, while not by itself
    constructing an order-$2676$ Hadamard matrix).
  - `isOddOrbitFrame_of_blockCirculantHadamardLift`,
    `exists_blockCirculantHadamardLift_of_prime_automorphism`,
    `exists_hadamard_with_prime_automorphism_of_blockCirculantLift`, and
    `order2676_prime223_automorphism_iff_orbitLift`: proves the exact equivalence (for odd prime
    $p$ and $1 \le t < p$) between existence of an order-$(t p)$ Hadamard matrix admitting a
    nontrivial order-$p$ signed automorphism and existence of a $t \times t$ all-odd orbit frame
    $A$ ($A A^{\mathsf{T}} = (t p) I_t$) that lifts to a $t \times t$ family of length-$p$
    $\{\pm 1\}$ cyclic blocks $B$ ($\sum_x B_{i,j}(x) = A_{i,j}$) with vanishing periodic row
    cross-correlations off $(i = j, d = 0)$.
- [`Statement.lean`](Statement.lean) and [`Theorem.lean`](Theorem.lean)
  - Declare and prove the four settled claims `Claim.oddOrbitFrameOrder2676Exists_proved`, `Claim.order2676PrimeAutomorphismSpectrumTheorem_proved`, `Claim.openHadamardOrdersForbiddenSylowNormalizersTheorem_proved`, and `Claim.fourOddFrameStabilizerSharpBoundEightTheorem_proved`.

## References

- R. E. A. C. Paley, *On orthogonal matrices*, J. Math. Phys. **12** (1933), 311–320.
- D. R. Hughes, *Collineations and generalized incidence matrices*, Trans. Amer. Math. Soc. **86** (1957), 284–296.
- M. Aschbacher, *On collineation groups of symmetric block designs*, J. Combin. Theory Ser. A **11** (1971), 272–281.
- V. D. Tonchev, *Hadamard matrices of order 28 with automorphisms of order 13*, J. Combin. Theory Ser. A **35** (1983), 43–57; *Hadamard matrices of order 28 with automorphisms of order 7*, J. Combin. Theory Ser. A **40** (1985), 62–81.
- R. Egan, I. Kotsireas, S. London, and P. Ó Catháin, [*Recent progress in the construction of Hadamard matrices*](https://arxiv.org/abs/2610.27175v2), November 2026.
- R. Hanson, [*A Hadamard Matrix of Order 2396*](https://doi.org/10.5281/zenodo.24761030), Zenodo, 2 December 2026.

## Landmark and Verification

Landmark record: [`landmarks/hadamard-open-orders.json`](../../../landmarks/hadamard-open-orders.json).

```sh
lake build TruthMines.Combinatorics.HadamardOpenOrders.Theorem
python3 tools/verify_lean.py --compiled --require-compiled \
  TruthMines/Combinatorics/HadamardOpenOrders/Statement.lean \
  TruthMines/Combinatorics/HadamardOpenOrders/Theorem.lean \
  TruthMines/Combinatorics/HadamardOpenOrders/Proof/SignedAutomorphisms.lean \
  TruthMines/Combinatorics/HadamardOpenOrders/Proof/NormalizerObstructions.lean \
  TruthMines/Combinatorics/HadamardOpenOrders/Proof/OrbitFrameLift.lean
python3 tools/check_concepts.py
```
