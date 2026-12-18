# Erdős Problem #195: Monotone 4-APs in Bijections N -> Z

Status: parked
Target: Complete resolution of Erdős Problem #195 (`erdos_195.answer = sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}`), determining whether the answer is 3 (a monotone 4-AP-free bijection `ℕ ≃ ℤ` exists) or 4 (every bijection `ℕ ≃ ℤ` contains a monotone 4-AP).

## Context & Prior Art
- Known bounds: `k >= 3` (Davis-Entringer-Graham-Simmons 1977), `k <= 4` (Adenwalla 2022, arXiv:2211.04451).
- Twin problem #196 (bijections `ℕ ≃ ℕ` avoiding monotone 4-APs) was resolved negatively in Sept 2026 (Ho arXiv:2609.12780; Kruer-Kohlmeyer; `coleski/erdos196`).
- Prior art on #195: partial results only (`rolottr/erdos-195-rank-growth` conditional `limsup T(r)/r >= 3.7386`; `Roma-Shem/erdos-195-partial-results`; `Alex-lop` partial analyses). No complete resolution exists.

## Verified Obstructions (2026-12-18)
1. **Exact SAT prefix-tail cascade (`3^k / (1 - 3^k)` barrier)**: Exact CaDiCaL experiments on `[-N, N]` show that safe finite prefixes coupled with monotone 3-AP-free / 4-AP-free tails force a rigid cascade with minimum prefix length `minK = 6 + floor(log_3 N)`, matching the `3^k / (1 - 3^k)` geometric reflection/progression cascade rather than a bounded-growth constructive template.
2. **Stage-1 `(e, ¬e)` parity-clash proof**: Alternating two-half-line extensions `P -> P ++ B_+ -> P ++ B_+ ++ B_-` with parity choices `(e, ¬e)` hit an unavoidable Stage-1 parity clash on newly branched nodes: `B_+` forces `e_+ = e_- = !u`, while `B_-` pairs with `|a| > 2|b|` force `e_+ = u != !u`.
3. **Failure to lift #196 proofs to `Z`**:
   - Kruer-Kohlmeyer saturation blows up under two-sided reflections `a |-> 2b - a`.
   - Two-piece fixed tails `P (+) (N_0 \ P, <|) (+) (Z_{<0} \ P, |>)` admit no safe finite prefix containing `{0, -1}`.
   - Recursive parity-merge (`P O E` / `P E O`) hits circular magnitude dependency `|c| = |2b - a| <= 2h + H_1`.

## Disposition
Parked cleanly after recording obstructions; no constructive bijection template survived finite SAT probing, and proving universal existence of a monotone 4-AP in all bijections `ℕ ≃ ℤ` remains genuinely open.
