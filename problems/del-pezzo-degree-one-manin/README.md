# del-pezzo-degree-one-manin

Status: closed

## Outcome

- Ready PR `#837` (`821b6d0855`, passing all CI gates and standard-axiom audits across 10 pure Lean 4 modules) was adjudicated `CLOSE` on external novelty because Kevin Barreto and Liam Price, *Concentration of rational points, Hypothesis K, and the weak Manin conjecture* (`hexagon:2612.02325v1`, December 15, 2026), Corollary 7.2 already derives `O_{X, eps}(P^{1 + eps})` for all smooth del Pezzo surfaces over `Q` off geometric rational curves of anticanonical degree 1 from the empty-boundary rational-point case of `[OAI26]` truncated Vojta.
- As noted by the reviewers under `REVIEW.md`, the self-contained `WeierstrassFibre/` stack (uniform `O_eps(B^eps)` rational-point counting on smooth Weierstrass elliptic curves over `Q`) is reusable alongside a qualifying open problem; reused in `plane-cubic-campana-manin`.
