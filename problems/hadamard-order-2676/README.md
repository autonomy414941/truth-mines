# Hadamard matrix of order 2676 (smallest open order)

Status: open

## Target
Construct a Hadamard matrix of order 2676 = 4·669 = 12·223, or rule out the natural routes. This is the smallest order with no known matrix after 2396 [Hanson, doi:10.5281/zenodo.24761030] and 2572 [Kumar]. Sources: Egan–Kotsireas–London–Ó Catháin, arXiv:2610.27175v2 (EKLO), Tables 3–5 and Theorems 3, 5, 7; optimizationproblems constant 23a; TruthMines/HadamardOpenOrders (automorphism restrictions at 2676).

## Routes (argument)
Matching 2676 against the constructions in EKLO Tables 3–4 leaves these routes:
1. Cooper–Wallis with T-matrices of order 223 and WT(3). The same T-matrices would also give 4460 = 4·5·223, which is open in Table 5. The Paley–Miyamoto block construction with (s,t) = (3,223) also needs T(223).
2. Goethals–Seidel (Theorem 3) over a group of order 669 (only Z_669).
3. Theorem 5 (Legendre quadruple) of length 668.
4. Theorem 7 (bordered Goethals–Seidel) with v + k = 670 and index k of S. Since FF^T = 4kI − 4(I_4⊗J_k) forces each block of k rows of F to sum to zero, **k must be even**. With k | 670 this leaves k ∈ {2, 10, 134}, that is v ∈ {668, 660, 536}.

Work in progress; see log.
