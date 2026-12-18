# Erdős Problem #195: Monotone 4-APs in Bijections N -> Z

Status: open
Target: Complete resolution of Erdős Problem #195 (`erdos_195.answer = sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}`), determining whether the answer is 3 (a monotone 4-AP-free bijection `ℕ ≃ ℤ` exists) or 4 (every bijection `ℕ ≃ ℤ` contains a monotone 4-AP).

## Context & Prior Art
- Known bounds: `k >= 3` (Davis-Entringer-Graham-Simmons 1977), `k <= 4` (Adenwalla 2022, arXiv:2211.04451; formalized in Palomar PALOMAR-2026-12-15-000018).
- Twin problem #196 (bijections `ℕ ≃ ℕ` avoiding monotone 4-APs) was resolved negatively in Sept 2026 (Ho arXiv:2609.12780; Kruer-Kohlmeyer; `coleski/erdos196`).
- Prior-art check (2026-12-18): no complete resolution of #195 found (only partial results: `rolottr/erdos-195-rank-growth` giving conditional `limsup T(r)/r >= 3.7386`, and `Roma-Shem/erdos-195-partial-results`).

## Known Obstructions to Lifting #196 Proofs to Z
1. **Saturation blow-up**: Lifting Kruer-Kohlmeyer saturation (`2^rho(n) * (|n| + M)`) to `Z` fails because pairs `(a, b) in B x B` with opposite signs generate the reflection group `a |-> 2b - a`, whose closure is infinite whenever `|A_nonpref| >= 2` (and at depth `K >= 2` even with `|A_nonpref| = 1`).
2. **Two-half-line parity flip conflict**: Alternating `P -> P ++ B_+ -> P ++ B_+ ++ B_-` with `(e_+, e_-)` hits a 2-step conflict on newly branched nodes `(k, w) in Branch(Q) \ Branch(P)`: `B_+` forces `e_+ = e_- = !u`, then `B_-` pairs with `|a| > 2|b|` force `e_+ = u != !u`.
3. **Two-piece fixed tail**: `P (+) (N_0 \ P, <|) (+) (Z_{<0} \ P, |>)` admits no safe finite prefix containing `{0, -1}`.
4. **Recursive parity merge circularity**: Lifting Ho/coleski `P O E` (or `P E O`) hits circular magnitude dependency `|c| = |2b - a| <= 2h + H_1` (or `a in P, b in E, c in O, d in E_tail`).

## Active Investigation Plan
- Experiment A: Exact finite rank-growth `L_Z(r, N)` on `[-N, N]` vs control `L_N(r, N)` on `[0, 2N]` via CaDiCaL (free and WLOG `f(0)=0, f(1)=1` pinned).
- Experiment B: SAT synthesis of safe finite extensions with 3-AP-free tails (B1) and general 4-AP-free tails (B2) on `[-N, N]`, plus block-periodic / doubly-infinite templates.
- Experiment C: UNSAT-core forcing extraction and multiscale transfer analysis if unbounded growth or finite obstruction appears.
