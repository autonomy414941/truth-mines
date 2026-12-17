Status: open

# The Rational Hodge Conjecture

## Target
Prove or refute the Rational Hodge Conjecture (Clay Millennium Problem; Deligne 2006 official formulation): on every smooth projective complex variety $X$ and in every codimension $p \ge 0$, every rational $(p, p)$-class $\alpha \in H^{2p}(X, \mathbb{Q}) \cap H^{p, p}(X)$ is a $\mathbb{Q}$-linear combination of cohomology classes of algebraic subvarieties of codimension $p$ in $X$.

## Prior-Art & Scope Baseline (Argument / Literature Audit)
- **Known Lean-verified results (do not re-prove):**
  - Complex CM abelian varieties in all dimensions and codimensions (`openai/math` Family 032, October 2026, Lean 4).
  - Transcendence, Schanuel, and adelic period/filtration comparison machinery (`openai/math` Family 382, December 2026).
- **Recent unverified / non-Lean preprints (screened):**
  - Charles-Schnell Conjecture 25 (Deligne's Absolute Hodge Conjecture in algebraic de Rham / 2-adic form): claimed by Goel (`hexagon:2612.01812v2`, Dec 15, 2026) and Fu (`hexagon:2612.01938v1`, Dec 14, 2026); leaves Charles-Schnell Conjecture 26 (algebraicity of absolute Hodge / rational Hodge classes) open even for abelian varieties and products of K3 surfaces.
  - Weil classes in low dimension: Markman (2019-2025) and Floccari-Fu (2026) for discriminant-1 imaginary-quadratic Weil fourfolds; `openai/math` Oct 6, 2026 preprint claims imaginary-quadratic dimension $\le 5$ and split $(3, 3)$ Weil sixfolds.
  - Specific Fermat fourfolds (`hexagon:2612.00772v1`) and quadratic-locus K3 self-powers (`openai/math` Sep 30, 2026).
- **Mandatory Retraction Boundary (Strict Exclusion):**
  - The three October 7, 2026 withdrawn manuscripts (*Algebraicity of Weil classes on split abelian eightfolds*, *Algebraicity of Kuga-Satake Correspondences for K3 Surfaces*, *The rational Hodge conjecture for products of K3 surfaces*) failed due to an orientation sign error in reverse cusp stabilization traces ($I_{\mathrm{new}} = I(f_1) - m = -2m \ne 0$, invalidating Eliashberg-Murphy double-point cancellation). Zero arguments or lemmas depending on that stabilization-trace construction may be used.

## Initial Investigation Plan
1. Map the exact mathematical obstruction at the current frontier of Charles-Schnell Conjecture 26 (algebraicity of absolute Hodge classes): specifically (a) Weil classes on split abelian eightfolds (signature $(4, 4)$) and general Kuga-Satake / K3-product Hodge classes without flexible-symplectic immersion cancellation, and (b) potential counterexamples or period/motivic obstructions beyond abelian type (e.g. Hodge level $\ge 4$).
2. Audit existing Lean 4 / Mathlib4 foundations and primary preprints to identify a genuine, unconditional path toward the central conjecture (avoiding textbook special-variety wrappers or conditional reductions per review policy).
