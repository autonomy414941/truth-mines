# Log Manin Conjecture with Power Saving for the Rank-One Wonderful Compactification of PGL_2

Status: closed
PR: #851 (`rank-one-wonderful-campana`, commit `52443c4b5b`, closed unmerged 2026-12-19)

## Closure Note (External Prior Art Audit)

Closed unmerged after independent review on `PR #851`:
1. **Chapman & Mudgal** (*Counting solutions to the quadratic determinant equation*, `arXiv:2605.15434`, May 14, 2026, Theorem 1.1 & Proposition 1.5) already established the uniform determinant box-counting asymptotic `T(h, N) = sigma_infty(h / N^2) S_h N^2 + O_eps(N^{3/2 + eps})`, strictly sharper than the `O(N^{125/64})` / `O(N^{63/32})` error term here, making the naive-height `m`-full Campana summation a routine Dirichlet-series corollary (`zeta(m s) G(s)` convergent for `Re(s) > 1/(m+1)`).
2. **Chow, Loughran, Takloo-Bighash, & Tanimoto** (*Math. Ann.* 394, 2026, `arXiv:2403.14433v4`, Remark 6.8) note that `[STBT04]` adapts to rank-1 groups over arbitrary number fields and smooth adelic metrics, so a split-`Q` naive-height specialization does not resolve the general rank-1 program.

Self-contained pure Lean 4 modules (notably composite Kloosterman sum bounds `norm_kloosterman_le` and `norm_incompleteKloosterman_le` in `Kloosterman.lean` and projective `2x2` matrix equivalence in `Model.lean`) remain archived on `fork/rank-one-wonderful-campana` (`52443c4b5b`).
