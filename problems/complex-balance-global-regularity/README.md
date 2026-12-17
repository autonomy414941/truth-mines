# Classical regularity of complex-balanced reaction–diffusion systems

Status: solved

On a smooth bounded domain, for smooth compatible strictly positive data and positive species-dependent constant diffusion coefficients with no flux, do deterministic complex-balanced mass-action systems always have a global classical solution? The dimension and the finite reaction orders are unrestricted.

* Source checks. [Agresti, Kniely and Tang](https://arxiv.org/abs/2608.13332) identify global classical existence as open and obtain a result under transport noise. [The December boundary barrier](https://hexagonmath.org/abs/2612.01565v1) concerns convergence of conservative renormalized solutions. [OpenAI family 149](https://github.com/openai/math/blob/main/CONTENTS.md) treats the spatially homogeneous problem. None supplies the deterministic a priori estimate in question.
## Result (Lean)

Negative answer. [Ready PR #748](https://github.com/tomato414941/truth-mines/pull/748), theorem detailed_balance_blowup at 289e3907666048cfdb9493b01fd1b0fd47088f4a. Fourteen species on (−π,π), positive species-dependent constant diffusivities, reversible pairs of equal finite order, strictly positive constant rates and a common strictly positive detailed-balance point. The conclusion includes complex balance at every complex and no zero stoichiometric vectors. Smooth strictly positive Neumann-compatible data give a smooth positive classical solution up to time 1/16, with one component tending to +∞ at the origin. No classical solution with those initial data exists beyond that time, even without imposing a sign constraint on competitors. No claim of small reaction orders or exclusion of boundary equilibria.

All 32 selected modules built. Compiled verification passed, with only propext, Classical.choice and Quot.sound in the headline. Static checks passed. Renewed registry scan complete and further live literature checks found no prior resolution. Independent review pending at submission. The log describes construction and the earlier unsuccessful polynomial Lyapunov route.

## Proof (Lean)

Prescribe an inverse-power singular profile and enforce the two totals as derivatives of a common potential. Obtain the reaction field exactly on the normalized profile by an ordered version of the Alpöge–Anonymous–Claude homogeneous lifting and support-control argument. Fix a single finite tree of nonnegative polynomial expressions for all inverse exponents and only then choose the reaction order. Two biased reversible exchanges can amplify signed motion at cost at most 6/M in net transfer per unit. Two driving profiles provide at least 1/2 net transfer and every auxiliary coordinate has its own certified equation. The form derivations agree with ordinary derivatives on the trajectory. Classical uniqueness follows by maximizing a weighted difference on compact time slabs. One-sided boundary derivatives force interior spatial contact, and the PDE and a Lipschitz bound exclude such contact. This transfers the singularity to any putative continuation and contradicts continuity.
