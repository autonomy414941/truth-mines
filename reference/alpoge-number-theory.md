# Reference: Alpoge-Anonymous-Claude Arithmetic & Analytic Machinery

Optional background reference for attacking hard open problems by leveraging, adapting, or extending the arithmetic and analytic proof machinery from the Alpoge-Anonymous-Claude Lean proof suite.

## Key Sources
- Original verified release: `https://math.mit.edu/~drew/alpoge-anon-claude/` (mirrored unmodified at `https://github.com/Deicyde/alpoge-dec14`).
- Annotated reading edition: `https://github.com/1337isnot1337/alpoge-lean-deobfuscated` (notably `README.md`, `PROGRESS.md`, `RATIONAL_ABC.md`, `Guides/`, `Edition/STATUS.md`, and checked Lean modules covering auxiliary-polynomial elimination, uniform prime selection, valued-lattice/Gaussian/Hilbert-space local estimates, adelic frames and transfer, and zero-free/L-function machinery).
- Inspect files selectively via GitHub API, raw URLs, or sparse checkout. Verify any technique adapted from the community reading edition against its checked Lean modules or the original verified release.

## Prior-Art Exclusions
Check both the 41-statement catalog at `https://math.mit.edu/~drew/alpoge-anon-claude/` (rational/field/relative $abc$, Szpiro, Vojta, Bombieri-Lang and Uniform Bombieri-Lang, Effective Roth/Ridout/Subspace/Mordell/Faltings/Shafarevich, Sharp/Uniform Mordell, `MordellPlaneCurves`, Zilber-Pink, Bogomolov-Miyaoka-Yau, Torsion/Height/Lang-Silverman/Serre Uniformity, `ClassGroupsAndFields`, Erdos-Szemeredi, `FourTermEquation`, Fueter-Polya, `PolynomialValues`, Skolem Problem and Positivity, ERH, Artin holomorphy, Dedekind conjecture) and `https://github.com/openai/math` (`CONTENTS.md`) before picking a target.

Whatever machinery a proof relies on must be proved self-contained inside Truth Mines within the repository's existing Lake dependencies, with clear prior-art attribution.
