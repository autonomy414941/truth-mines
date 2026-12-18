# Multiplier obstructions for skew-Hadamard 404 and Hadamard 2676 (exploratory, not for merge)

This is search code backing two board cards, `skew-hadamard-404` and `hadamard-order-2676` (R7). No Lean claim is made. The scripts need Python 3 with numpy.

## Constructions
- **Negaperiodic Golay pair (NGP) of length n.** These are ±1 sequences a, b with NPAF_a + NPAF_b = 0 off zero. With A, B the negacyclic matrices, [[A, B], [−Bᵀ, Aᵀ]] is Hadamard of order 2n. It is skew-Hadamard if a_0 = 1 and a_i = −a_{n−i}.
- **Multipliers.** A multiplier symmetry acts on the extended sequence ã on Z_{2n} (ã_{j+n} = −ã_j) by ã_{hj} = c·(−1)^{ej}·ã_j.

## Files
- `nega2.py`: core library. It provides orbit variables under a twisted multiplier group, frequency classes, and the skew meet-in-the-middle search with a PSD filter and exact NPAF verification.
- `ngp_plain.py`: plain (non-skew) NGP search over the cyclic multiplier groups of a given order. Usage: `python3 ngp_plain.py n maxbits order...`.
- `ngp_mixed.py`: pairs a and b invariant under different groups.
- `run202.py`: skew NGP runs at n = 202, which give order 404. Output is in `run10.log`.
- `ngp1338.log`: NGP runs at n = 1338, which give order 2676 (orders 222, 111, 74).
- `h37.py`: exact check of the H37 small-frequency reduction at n = 1338. The card gives the Parseval argument that makes it a proof.
- `gauss.py`, `parity.py`: congruence and row-sum checks (Gaussian integers at x = i; GS and Szekeres parities for 404).
- `small.py`, `nega_small.py`, `test_small.py`, `test2.py`, `test_plain.py`: validation against brute force at small n.
  - Szekeres ℓ = 5, 9, 13.
  - Skew NGP n = 2, 4, 6, 10.
  - n = 10 plain count 5,600 = 11,200/2.
  - n = 14: per-group counts match the filtered full search.
