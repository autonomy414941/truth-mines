# Reference: Euclidean & Arithmetic Tensor Geometry

Optional background reference for attacking hard open problems using the Euclidean Tensor Geometry and Arithmetic Tensor Geometry framework published in `https://github.com/openai/math`.

## Key Sources
- `https://github.com/openai/math` — inspect selectively via GitHub API, raw URLs, or sparse checkout rather than full-cloning.
- Notable catalog entries: `README.md`, `CONTENTS.md`, and `lean/docs/{379,382,383,384,385}.md` (metric/Hilbert/CAT(0) tensor prices in the asymptotic spectrum of tensors, mean-width/wire inequalities, adelic Archimedean/$2^q\mathbb{Z}$ comparison and rank-jump machinery, simultaneous adelic comparison, and absolute spectral height inequalities on $\mathbb{P}^1$).

## Prior-Art Exclusions
Check both `https://github.com/openai/math` (`CONTENTS.md`) and the 41-statement catalog at `https://math.mit.edu/~drew/alpoge-anon-claude/` before selecting a target so you do not pick an already-proved theorem, routine corollary, or re-formalization (including $\omega=9/4$, $\alpha=1/2$, algebraic circuit separations, DFT/integer multiplication bounds, sunflower bounds, Schanuel/MZV/Leopoldt/Gross-Kuz'min/Mumford-Tate, effective $abc$/Vojta/Bombieri-Lang/Zilber-Pink, Beal/FLT/positive Nagell-Ljunggren/signed rational Catalan/Erdos-Mollin-Walsh, Bogomolov-Miyaoka-Yau/Serre uniformity/Torsion/Lang-Silverman/Skolem/Erdos-Szemeredi/Fueter-Polya, or ERH/RH/GRH/Artin/Dedekind).

Whatever tensor-geometry machinery a proof relies on must be proved self-contained inside Truth Mines within the repository's existing Lake dependencies, with clear prior-art attribution.
