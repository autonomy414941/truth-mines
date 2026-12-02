# Generalized matrix commutators

This directory holds the exact finite-field computational verifier and unit test suite accompanying the Lean 4 proof in `TruthMines/MatrixGeneralizedCommutator/` for the `R = M_n(F)` part of Question 7.2 (`q:CSA subspace`) of de Mello and Saini (`arXiv:2610.04466`). The universal theorem for every field $F$ and every $n$ is proved in Lean; this Python script runs exhaustive and deterministic sampled checks on the specified finite prime fields $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5$ for
$$\Phi_{A, B}(X, Y) = A X Y - B Y X$$
and its three-way subspace classification:
$$\operatorname{Im}(\Phi_{A, B}) = \begin{cases} A \cdot \mathfrak{sl}_n(F) = \{Z \in M_n(F) : \operatorname{tr}(A^{-1} Z) = 0\} & \text{if } A = B \text{ is invertible}, \\ A M_n(F) & \text{if } A = B \text{ is singular}, \\ A M_n(F) + B M_n(F) & \text{if } A \ne B. \end{cases}$$

## Files

- `verify_generalized_commutator.py` implements exact $\mathbb{F}_p$ linear algebra and direct constructive witness algorithms (without brute-force search over $X \in \mathrm{GL}_n(\mathbb{F}_p)$) for all three regimes: the Krylov-permutation block-shift Albert–Muckenhoupt–Shoda commutator factorization ($M = XY - YX$ for every trace-zero $M \in \mathfrak{sl}_n(\mathbb{F}_p)$), the rank-1 trace-1 kernel-shift witness for singular $A = B$, and the invertible slice witness $X_0 \in \mathrm{GL}_n(\mathbb{F}_p)$ for every distinct pair $A \ne B$. It uses pure Python stdlib arithmetic modulo prime $p$ with no floating-point arithmetic and no `assert` statements.
- `test_verify_generalized_commutator.py` runs `unittest` checks covering $\mathbb{F}_p$ matrix primitives, Krylov-permutation block-shift factorizations (including scalar trace-zero matrices in characteristic $p \mid n$, irreducible companions over $\mathbb{F}_2$, and multi-block matrices), brute-force ground-truth image comparisons over $M_2(\mathbb{F}_2)$, all five structural subcases of $A \ne B$, tampering detection under both normal and `-O` execution, adversarial input validation, and frozen report dataclass forgery/shadowing checks.

## Verified claims

The script `verify_generalized_commutator.py` runs four independent exact checks over finite prime fields (without brute-force search over $X \in \mathrm{GL}_n(\mathbb{F}_p)$):

1. **Exhaustive $M_1(\mathbb{F}_p)^2$ classification ($p \in \{2, 3, 5\}$).**
   - Verifies all $2^2 + 3^2 + 5^2 = 38$ pairs ($7$ equal invertible, $3$ equal singular, $28$ distinct), confirming boundary behavior at $n = 1$.
2. **Equal-pair constructions ($A = B$ invertible and singular).**
   - Verifies the Krylov-permutation block-shift factorization $M = X Y - Y X$ exhaustively across all $8$ trace-zero matrices in $\mathfrak{sl}_2(\mathbb{F}_2)$ and all $27$ in $\mathfrak{sl}_2(\mathbb{F}_3)$, and on deterministic distinct samples including every scalar trace-zero matrix $c I_n$ ($p$ scalars when $p \mid n$, $1$ scalar `0` otherwise) and companion matrices across $\mathfrak{sl}_3(\mathbb{F}_2)$, $\mathfrak{sl}_3(\mathbb{F}_3)$, $\mathfrak{sl}_3(\mathbb{F}_5)$, $\mathfrak{sl}_4(\mathbb{F}_2)$, $\mathfrak{sl}_4(\mathbb{F}_3)$, and $\mathfrak{sl}_5(\mathbb{F}_2)$, together with $\operatorname{tr}(A^{-1} \Phi_{A, A}(X, Y)) = 0$ for invertible $A$.
   - Verifies the rank-1 trace-1 kernel-shift construction across singular matrices of ranks $0, 1, n - 1$, explicitly realizing every basis vector of $A M_n(\mathbb{F}_p)$ as $\Phi_{A, A}(X, Y)$ and verifying containment via the left annihilator of $A$.
3. **Exhaustive $M_2(\mathbb{F}_2)^2$ classification (all $16 \times 16 = 256$ pairs).**
   - All $6$ invertible equal pairs ($48$ trace-zero realizations), all $10$ singular equal pairs ($18$ basis realizations plus the zero matrix), and all $240$ distinct pairs spanning all four dimension-2 subcases (`r<n`: $36$, `A_inv`: $90$, `B_inv`: $60$, `both_sing_d2=0`: $54$, `both_sing_d2>0`: $0$).
   - For every distinct pair $(A, B)$, verifies $\det(X_0) \ne 0 \pmod p$, explicit invertibility $X_0 X_0^{-1} = I_n$, containment $\operatorname{Im}(\psi_{X_0}^{A, B}) \subseteq A M_n(\mathbb{F}_p) + B M_n(\mathbb{F}_p)$ via the left nullspace of $[A \mid B]$, and exact rank $\operatorname{rank}(\psi_{X_0}^{A, B}) = n \cdot \dim(\operatorname{col}(A) + \operatorname{col}(B))$.
4. **Deterministic multi-prime stress suite (`seed=202610`).**
   - Runs $798$ distinct-pair checks ($789$ unique pairs) and $28$ equal-pair checks across $M_2(\mathbb{F}_3)$, $M_3(\mathbb{F}_2)$, $M_3(\mathbb{F}_3)$, $M_3(\mathbb{F}_5)$, $M_4(\mathbb{F}_2)$, $M_4(\mathbb{F}_3)$, and $M_5(\mathbb{F}_2)$, exercising all five structural subcases (`r<n`, `A_inv`, `B_inv`, `both_sing_d2=0`, `both_sing_d2>0`) in each listed $n \in \{3, 4, 5\}$ configuration.

## Running the verifier

Run the verifier and unit tests from the repository root:

```bash
python3 -B experiments/matrix-generalized-commutator/verify_generalized_commutator.py
python3 -O -B experiments/matrix-generalized-commutator/verify_generalized_commutator.py
python3 -B -m unittest discover -s experiments/matrix-generalized-commutator -p 'test_*.py' -v
python3 -O -B -m unittest discover -s experiments/matrix-generalized-commutator -p 'test_*.py' -v
```
