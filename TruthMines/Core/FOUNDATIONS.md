# Maintainer-Approved Core Foundation Tracks

This file is the canonical registry of active maintainer-approved foundation tracks under `TruthMines/Core/` (see [AGENTS.md](../../AGENTS.md) and [REVIEW.md](../../REVIEW.md)). Edits to this file require maintainer review.

A foundation PR must:
- reference an active track listed below on `main`,
- follow [TruthMines/Core/README.md](README.md) conventions (`module`, narrow `public import`, `@[expose] public section`, no upward imports),
- connect directly to existing `TruthMines/Core/` definitions rather than introducing parallel proxies, and
- unconditionally prove at least one substantive established theorem from the standard literature for its track (standard Lean kernel axioms only, zero `sorry`).

For a new track's first PR, opening a Draft PR with the core types and downstream interface signatures is encouraged before heavy proof work.

---

## Active Tracks

### 1. Adelic $\mathrm{GL}_n(\mathbb{A}_F)$ Automorphic Representations (`gln-automorphic`)

- **Status:** active
- **Namespace:** `TruthMines.Core.NumberTheory.Automorphic` (following [TruthMines/Core/README.md](README.md))
- **Unblocks:** Unconditional non-abelian Global Langlands Functoriality over number fields (including non-normal quintic automorphic transfer into $\mathrm{GL}_5(\mathbb{A}_F)$, higher solvable and non-solvable Strong Artin conjectures, and $\mathrm{GL}_n$ automorphic $L$-functions).
- **Required integration:** Build directly on existing `TruthMines.Core.NumberTheory.Arith` (`Adele`, `CFT`, `Thesis`, `Artin`) and `TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis` (avoiding duplicate adele, local-field, CFT, or Dedekind-zeta models).
- **Target classical theorems (staged PRs; module layout, ordering, and proof design left to contributors):**
  1. **Automorphic representations & Strong Multiplicity One:** Cuspidal and isobaric automorphic representations of $\mathrm{GL}_n(\mathbb{A}_F)$ ($n \ge 2$), unramified Satake parameters, and Strong Multiplicity One (Jacquet–Shalika).
  2. **Completed Rankin–Selberg $L$-functions & converse theorems:** Completed Rankin–Selberg $L$-functions (meromorphic/analytic continuation, functional equation, finite order, pole characterization), Euler-product positivity comparison where needed, and the $\mathrm{GL}_2 / \mathrm{GL}_3$ converse theorems (Jacquet–Langlands, Jacquet–Piatetski-Shapiro–Shalika).
  3. **Prime-degree cyclic automorphic induction and descent:** Prime-degree cyclic automorphic induction and quadratic base change / descent for $\mathrm{GL}_n(\mathbb{A}_F)$, including characterization of the descent fiber (Arthur–Clozel).
