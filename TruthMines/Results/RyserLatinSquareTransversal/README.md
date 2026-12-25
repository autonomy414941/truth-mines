# Integer weights and transversals of Latin squares

This package formalizes signed integer weights on Latin squares and prime-order symmetry arguments for unsigned transversals. Formal claim specifications (`Claim.*`) live in [Statement.lean](Statement.lean) and their machine-checked proofs in [Solution.lean](Solution.lean).

## Pula's signed-weight questions

A signed integer weight assigns an integer to each cell. Its margins are the sums along each row, column, and symbol. A $k$-weight has every margin equal to $k$. The two questions in §5 of [Pula's paper](https://arxiv.org/pdf/1008.0176) have affirmative answers.

* **Prescribed missing row and column.** In any Latin square, choose a row and a column. There is an integer weight whose margins are zero at this row, this column, and one symbol, and one everywhere else (`Claim.every_latin_square_has_near_one_weight`). On a reduced square of order $n$, exactly $n/|H|$ missing symbols are possible for each chosen pair (`Claim.card_nearOneWeight_missing_symbols_reduced`).
* **Odd-weight obstruction.** A square has no odd integer weight exactly when it has an odd-sized block pattern over an even cyclic group (`Claim.no_odd_weight_iff_odd_cyclic_block_pattern`). The cyclic group can be chosen to have order equal to the largest power of two dividing $n$. Pula's Theorem 4 proves that the block pattern obstructs odd weights. The converse follows from the margin criterion below.

For a reduced square $L$, let $H$ be the abelian group with generators $g_i$ and relations $g_0=0$ and $g_i+g_j=g_{L(i,j)}$. An integer weight has prescribed row, column, and symbol margins $u,v,s$ exactly when their totals agree and $\sum_i(u_i+v_i-s_i)g_i=0$ in $H$ (`Claim.attainableMargins_iff_reduced`). The labels cover $H$ with equal multiplicity. In particular, a missing row $i$ and missing column $j$ allow precisely the symbols $k$ with $g_k=g_i+g_j-\sum_t g_t$.

[UniversalAbelianQuotient.lean](UniversalAbelianQuotient.lean) proves the margin criterion and the fiber count. [NearAndOddWeights.lean](NearAndOddWeights.lean) deduces the two answers and recovers Pula's Theorem 3 on 2-weights and odd-order 1-weights (packaged in `Claim.signed_weights_complete_characterization`). The finite abelian group lemmas on involutions and cyclic 2-primary quotients are in [FiniteAbelianTwoTorsion.lean](../../Core/GroupTheory/FiniteAbelianTwoTorsion.lean).

## Unsigned transversals

A transversal selects one cell in each row, column, and symbol class. [SubsquareAndAutotopisms.lean](SubsquareAndAutotopisms.lean) proves the following existence results:

* At order $2f+1$, an order-$f$ subsquare with a transversal gives a transversal of the whole square (`Claim.transversal_of_maximal_subsquare`). Heinrich uses this observation in the proof of Theorem 2 of [A covering problem for idempotent Latin squares](https://doi.org/10.4153/CMB-1983-023-7).
* At odd prime order $p$, a square with an autotopism of order $p$ has a transversal (`Claim.transversal_of_odd_prime_self_autotopism`).
* For a prime-order autotopism of order $p$, a transversal of its fixed subsquare guarantees a transversal of the whole square at order $p+f$ for $1\le f<p$ (`Claim.transversal_of_prime_autotopism_one_moving_cycle`), and at order $2p+f$ for odd $1\le f<p$ (`Claim.transversal_of_prime_autotopism_two_moving_cycles`).

## Open next questions

Ryser's odd-order transversal conjecture (every odd-order Latin square has a transversal), the all-orders Brualdi–Stein near-transversal conjecture (every Latin square of order $n \ge 1$ has a $\{0, 1\}$-valued near-transversal), and Pula's unsigned odd-plex block-pattern question remain open. Montgomery proves the near-transversal conjecture for all sufficiently large orders in [A proof of the Ryser–Brualdi–Stein conjecture for large even n](https://arxiv.org/abs/2310.19779).
