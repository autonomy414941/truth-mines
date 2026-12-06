# Adversarial Audit Summary

This directory (`experiments/weight-monodromy-determinantal-lifting-formality/`) underwent ten rounds of independent cross-vendor adversarial review across two orthogonal tracks:

- **Track A (Mathematical Proofs, Literature Attribution, Citations, and Novelty/Scope Honesty):** independent line-by-line verification of Sections 1–5 of `README.md`, `sources.md`, and `prior-work.md` across two distinct external model families (Claude and Codex).
- **Track B (Computational Verifiers, In-Memory Mutation Testing, Section 6 Sync, and Public Hygiene):** independent live execution under `python3 -E -B -O -W error` and extensive in-memory mutation testing of `verify.py` and `independent.py`, together with exact synchronization against `README.md` Section 6 and public-safety checks across two distinct external model families (Claude and Codex).

## Final Cross-Vendor Verdicts on Committed Head

| Track | Auditor | Scope Covered | Critical | Major | Minor | Verdict |
| :--- | :--- | :--- | ---: | ---: | ---: | :--- |
| **Track A** | Codex (Round 6) | `README.md` §§1–5, `sources.md`, `prior-work.md` (byte-identical to committed head) | 0 | 0 | 6 | **ACCEPT** |
| **Track A** | Claude (Round 6) | `README.md` §§1–5, `sources.md`, `prior-work.md` (byte-identical to committed head) | 0 | 0 | 4 | **ACCEPT** |
| **Track B** | Codex (Round 10) | `verify.py`, `independent.py`, `README.md` §6, `sources.md`, `prior-work.md` (exact committed head) | 0 | 0 | 0 | **ACCEPT** |
| **Track B** | Claude (Round 10) | `verify.py`, `independent.py`, `README.md` §6, `sources.md`, `prior-work.md` (exact committed head) | 0 | 0 | 3 | **ACCEPT** |

Zero `CRITICAL` issues were reported across all rounds on either track.

## Live Verifier Execution & Submission Gate

- `python3 -E -B -O -W error verify.py`: exit code `0`, `0` warnings, `0` bytes stderr, ~8.0 s — `PASS verify.py: T1=25, T2=48, T3A=60, T3B=10, P4A=9, T4B=4, TOTAL=156`.
- `python3 -E -B -O -W error independent.py`: exit code `0`, `0` warnings, `0` bytes stderr, ~0.64 s — `PASS independent.py: T1=5, T2=2, T3A=2, T3B=2, T4=5, TOTAL=16`.
- Static & runtime hygiene: standard library only, zero bare `assert` statements, zero `try/except` blocks, zero floating-point literals or intermediates (verified both by AST inspection and runtime arithmetic instrumentation), Python 3.9+ compatible, 27/27 citation keys in 1-to-1 sync and strict case-insensitive alphabetical order in `sources.md`, 12/12 venues `ok` in `prior-work.md`, zero private paths, hostnames, or credentials.

## Summary of Key Refinements Across Audit Rounds

1. **Prior-art attribution and theorem framing (Rounds 1–6, Track A):**
   - Verified primary metadata and numbering against live arXiv/Zenodo/Numdam/CrossRef records, including `[Hen26]` (Zenodo v1 record `24493910`, concept DOI `10.5281/zenodo.24493909`), `[Ito04]` (IMRN 2004 / arXiv `math/0212109v3`), `[Ito05b]` (arXiv `math/0308141v2`), `[KNU25a, Propositions 4.9 & 4.10(1)–(2)]`, `[KS06, Theorem 13.2.8, dual on p. 329]`, `[Lur17, Propositions 4.1.7.4, 7.1.4.10 & 7.1.4.11]`, `[NS18, Proposition A.5]`, and `[SGA7, Exposés I & IX]`.
   - Tightened Theorem 2A's localized existential quantifier and proof Step 3 selection of the assumed $E_1$-summand, clarified both-sided strong lifting hypotheses ($\mathrm{SL}_1^{\mathrm{str}}(m)$ on $V$ and $\mathrm{SL}_1^{\mathrm{str}}(2n-m)$ on $W$) in Theorem 3B summaries, and ensured clear separation between unconditional algebraic theorems (Theorems 1, 3A, 3B, Proposition 4A, Theorem 4B) and Log-Tate-conditional geometric statements (Theorems 2A–2B, Corollary 2C).
2. **Verifier hardening and mutation resistance (Rounds 2–10, Track B):**
   - **Theorem 1:** Added reversing-and-shearing basis-change invariance and exterior-derivation Leibniz identity checks on $\bigwedge^2 V$ and $\bigwedge^3 V$ (killing both `sign = 1` and adjacent-only inversion mutations), direct `check_dsl_matrix` rejection of `eigenvalue_level_separation`, and dynamic spectrum discovery in both `verify.py` and `independent.py`.
   - **Theorem 2:** Upgraded `is_pure_weil_weight` to a pure boolean arbitrary-degree rational-root + self-reciprocality + Joukowsky–Sturm decision procedure with branch-isolated multi-degree (`deg = 2, 3, 4, 6`) pure/impure self-tests; enforced Poincaré pairing graded symmetry $P_{\mathrm{deg}}^T = (-1)^{\mathrm{deg}(2\delta-\mathrm{deg})} P_{2\delta-\mathrm{deg}}$ and extraneous zero-dimensional map rejection in `StratumModel`; expanded union-find monoid saturation to cover all `720` pairs in $B_1 \times (\{0\} \cup \{\text{generators}\})$ with strict 1-hot generator, uniqueness, and total-count guards; extended `independent.py` T2 index checks across $0 \le n \le 5$ ($\ge 196$ tuples).
   - **Theorems 3A–3B:** Replaced bounded eigenvalue sweeps with unbounded Bareiss + Lagrange rational-root spectrum discovery; added explicit $N\varphi = q\varphi N$ checks on both $V'$ and $W'$; certified every rank of the 105 skew-symmetric matrices via linearly independent kernel vectors ($\operatorname{rank} \le r$) and nonzero $r \times r$ Bareiss principal minors whenever $r > 0$ ($\operatorname{rank} \ge r$), with nonzero ($\ge 80$) and rank $\ge 4$ ($\ge 40$) guards.
   - **Proposition 4A & Theorem 4B:** Added strict basis-degree bounds, exact cohomology Betti dimensions, non-semisimple $\varphi_a$, and grading/monodromy-commuting inertia involution checks in `verify.py`; constructed the full-axiom 16-dimensional acyclic-ideal extension $A_{16}$ exercising nontrivial $Z^3$ perturbations of $u$ and $v$ with tracked shifts in $p, q', h$, and $N(h)$ cancelling in $c$; added cocycle-support checks in `proj_h4` and explicit unit preservation $\pi(1) = 1$ and ideal annihilation $\pi(I) = 0$ on Negative Control 2 in `independent.py`.
