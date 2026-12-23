# FPT versus W[1]: statement of the `k`-Clique question

Work in progress on a backup branch. Nothing here proves or refutes that `k`-Clique is fixed-parameter tractable.

## Files

- [Statement.lean](Statement.lean) states the problem on Mathlib's `Turing.FinTM2`. `KCliqueFPT` says that one machine decides every instance, a number `k` and a graph on `n` vertices, within `f k * (n + 1) ^ C` steps, for a computable `f` and a constant `C`. An instance is written as `k` in unary, a separator, and the adjacency matrix in row-major order.
- [Robustness.lean](Robustness.lean) checks the statement. `kCliqueFPT_iff_length` shows that the bound may be stated in the length of the input word. `kCliqueFPT_of_cliqueInP` shows that a polynomial-time machine for the clique problem with `k` in the input is a fixed-parameter algorithm, so a refutation of `KCliqueFPT` is a superpolynomial lower bound for the clique problem on the same machines.

## References

- R. G. Downey, M. R. Fellows, *Fixed-parameter tractability and completeness II: on completeness for W[1]*, Theoretical Computer Science 141 (1995).
- J. Chen, X. Huang, I. A. Kanj, G. Xia, *Strong computational lower bounds via parameterized complexity*, Journal of Computer and System Sciences 72 (2006).
