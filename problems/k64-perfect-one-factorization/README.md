# Perfect 1-factorization of K_64 (Kotzig's conjecture, smallest open case)

Status: open

## Target
Kotzig (1964): every K_{2n} has a perfect 1-factorization (P1F: union of any two factors is a Hamiltonian cycle). Smallest open order is 2n = 64. Sources: Pike, arXiv:1810.08734 (K_56 settled; K_64 now smallest open); Maciosowski, arXiv:2610.20408 (K_92 settled via multiplier-invariant starters; open orders up to 100: 64, 66, 70, 76, 78, 88, 96, 100). Cheng–Sgueglia arXiv:2607.09459 (asymptotic version) still lists 64 as smallest open.

## Plan (this turn)
Search for a starter in Z_63 inducing a P1F (one-rotational construction), with incremental Hamiltonicity pruning on the 31 unions F_0 ∪ F_d; estimate tree size and solution counts with Knuth's estimator after calibration on smaller moduli.
