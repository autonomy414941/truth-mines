# birch-swinnerton-dyer

Status: open
Target: General Birch-Swinnerton-Dyer Conjecture over Q (ord_{s=1} L(E, s) = rank_Z E(Q), finiteness of Sha(E/Q), and higher-order vanishing / point-supply bridge beyond Selmer corank <= 1).

## Landscape & Prior-Art Audit (`argument` / primary-source check)

- **Canonical Lean 4 specification (`argument`)**: In Mathlib (`Mathlib.NumberTheory.LSeries.Basic`), `WeierstrassCurve.LSeries E s` is defined via `tsum` (`Summable`, i.e., absolute convergence on `Re s > 3/2`) and returns junk `0` at `s = 1` whenever the Dirichlet series is not absolutely summable. Faithful BSD statements must therefore quantify over an analytic/meromorphic continuation `L : C -> C` agreeing with `E.LSeries` on `Re s > 3/2` (`meromorphicOrderAt L 1 = Module.finrank Z E.Point`), matching `FormalConjectures/Millennium/BSD.lean` and `HasseWeil.lean` rather than evaluating raw `E.LSeries 1`.
- **External 2026 boundary (`argument`)**:
  - `openai/math` `002` (Oct 2026, PDF only, no Lean) proves full BSD when `corank_{Z_q} Sel_{q^infty}(E/Q) in {0, 1}` for some prime `q`; `006` proves Goldfeld's twist density conjecture (giving full BSD for density-1 quadratic twists).
  - Fan-Wan (`hexagon:2612.02256v1` and `hexagon:2612.01654v1`, Dec 13-15, 2026, non-Lean) prove nondegeneracy of Schneider's cyclotomic `p`-adic height (using arithmetic tensor bounds on division-point grids) and the integral cyclotomic Iwasawa main conjecture at good ordinary `p` with irreducible `E[p]`, yielding the `p`-adic BSD formula up to a `p`-adic unit in arbitrary rank **conditional on finiteness of `Sha(E/Q)[p^infty]`**.
  - Alpoge-Anonymous-Claude (41 verified Lean 4 statements, Dec 14, 2026) covers `ERH`, `ArtinHolomorphy`, `abc`/`Szpiro`/`Vojta`/`ZilberPink`, `EffectiveFaltings`, `TorsionConjecture`, and `SerreUniformity`, but does **not** resolve BSD or unboundedness/parity of `rank E(Q)`.
- **Central Unsolved Gaps (`argument`)**:
  1. **Algebraic-to-analytic higher vanishing (`rank_Z E(Q) <= ord_{s=1} L(E, s)` for `rank >= 3`)**: Unconditionally over `Q`, `rank >= 1 => L(E, 1) = 0` and `rank >= 2 => L(E, 1) = L'(E, 1) = 0`, while even `rank_Z E(Q) >= 3 => L''(E, 1) = 0` (and general `r_alg <= r_an`) remains open over number fields.
  2. **Analytic-to-algebraic point supply & non-divisibility of `Sha[p^infty]` in rank `>= 2`**: Eliminating `Z_p`-divisible towers `(Q_p/Z_p)^delta` inside `Sha(E/Q)[p^infty]` when `corank Sel_{p^infty} >= 2`, and bridging complex archimedean vanishing `ord_{s=1} L(E, s) >= 2` to `r` independent global points without `Sha` finiteness hypotheses.

## Next Steps

- Inspect `openai/math` `002` (`Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank`, `The-Selmer-converse-for-elliptic-curves-at-every-prime`), `lean/docs/{382,383,384}.md` (arithmetic tensor / adelic rank-jump machinery), and `1337isnot1337/alpoge-lean-deobfuscated` (`Guides/` on adelic frames and L-function machinery) to isolate why `002` breaks at Selmer corank `2` and whether arithmetic tensor / adelic comparison or auxiliary-twist derivative identities can attack `r_alg <= r_an` (`rank >= 3 => L''(E, 1) = 0`) or non-divisibility of `Sha[p^infty]`.
