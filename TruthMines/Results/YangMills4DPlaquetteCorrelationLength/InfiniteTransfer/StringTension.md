# The static potential and the string tension

Fix a rank `N ≥ 1`, a coupling `β > 0` and the Wilson weight `exp (β ∑ Re tr U_p / N)` on `ℤ⁴`. Let
`P` be a weak limit of the periodic Wilson laws along tori whose four side lengths are even and tend
to infinity (`IsEvenPeriodicLimit`; such limits exist by `exists_isEvenPeriodicLimit`). Let `W a b`
be the mean of `Re tr U / N` over an axis-parallel `a × b` rectangle in a fixed coordinate plane.
[StringTension.lean](StringTension.lean) proves:

* **Positivity.** `0 < W a b ≤ 1` (`wilsonLoopMean_pos`). The plaquette satisfies
  `W 1 1 ≥ β exp (-13 β) v_N`, where `v_N > 0` is the Haar mean of `(Re tr g / N)²`
  (`wilsonLoopMean_plaquette_ge`).
* **Static potential.** The limit `V b = lim -log (W a b) / a` as `a → ∞` exists and is finite
  (`tendsto_staticPotential`). `V` is concave (`staticPotential_concave`), and
  `W a b ≤ exp (-V b * a)` for every `a` and `b` (`wilsonLoopMean_le_exp_staticPotential`).
* **String tension.** The limit `σ = lim -log (W a b) / (a b)` exists as `a, b → ∞` independently
  (`tendsto_stringTension`), and `0 ≤ σ ≤ -log (W 1 1) < ∞` (`stringTension_mem_Icc`). It is also the
  limit of `V b / b` (`tendsto_staticPotential_div`), and `W a b ≤ exp (-σ a b)` for every rectangle
  (`wilsonLoopMean_le_exp_stringTension`).

If `N ≥ 2` and `6 tanh β ≤ 1`, the [area law](AreaLaw.md) gives `σ ≥ -log (6 tanh β)`
(`neg_log_le_stringTension`). Hence `W a b ≤ (6 tanh β) ^ (a b)` for every rank `N ≥ 2` and every
rectangle (`wilsonLoopMean_le_pow`). For odd rank the direct bound has an additional factor
`(2 / √3) ^ R`. The new bound has none, but it is a statement about the mean of the real part, while the
direct bound holds for the modulus of the complex mean.

## What is not proved

`σ = 0` is not excluded outside the strong-coupling range. Reflection positivity gives the existence
of the limits for theories without confinement too, such as `U(1)` at weak coupling, so the result
is no evidence for confinement at intermediate or weak coupling. `P` need not be unique, and `σ` may depend on `P` and on the plane.
Even side lengths are used in the proof. Where the infinite-volume law is unique, for example for
[`18 tanh β < 1`](StrongCoupling.md), every periodic limit is of this kind; whether the parity can be
dropped elsewhere is not addressed. Nothing is
claimed about a continuum limit or a mass gap.

## Proof

1. **Log-convexity** ([WilsonLoopReflection.lean](../../../Core/MeasureTheory/GaugeTheory/WilsonLoopReflection.lean)).
   Cut the rectangle by a reflection plane orthogonal to the side `a`. The halves are open lines
   `H_m` and `H_n`, and the loop of length `m + n` is the sum over matrix entries of `H_n` times the
   reflection of `H_m`. Reflection positivity in a plane of sites, applied to `s H_n + H_{n+1}` for
   real `s`, gives `W (2n+1) ² ≤ W (2n) W (2n+2)`. A plane between sites gives the same inequality
   for the odd lengths. In this case the open lines are not gauge invariant, only the loop is. The
   existing link-reflection theorem is extended to such observables
   (`wilsonExpectationC_linkReflect_sum_pos` in
   [LinkReflectionPositivity.lean](../../../Core/MeasureTheory/GaugeTheory/LinkReflectionPositivity.lean)).
   All coordinate planes follow by permuting the axes.
2. **The plaquette.** Let `f = Re tr U_p / N` for one plaquette `p`. Reflect in the plane between
   sites through the middle of `p`. The law stays reflection positive if the coupling of the
   crossing plaquette `p` is switched off, so the mean of `f exp (-β f)` is nonnegative
   (`wilsonExpectation_plaquette_mul_exp_nonneg`). Since
   `f - f exp (-β f) ≥ β exp (-β) f²` for `|f| ≤ 1`, the mean of `f` is at least `β exp (-β)` times
   the mean of `f²`. The single-link equation at one link of `p`, whose energy varies by at most
   `12 β`, bounds the mean of `f²` below by `exp (-12 β) v_N`.
3. **Positivity.** `W 0 b = 1`, `W 1 1 > 0` and log-convexity give `W a b > 0` for all sides.
4. **Limits** ([ConcaveSequence.lean](ConcaveSequence.lean)). `-log W` is
   nonnegative, vanishes on both axes and is concave in each side. Hence `-log (W a b) / (a b)`
   decreases in `a` and in `b`, and converges to its infimum.

## Scope

The argument is classical. [Seiler, *Upper bound on the color-confining potential*, Phys. Rev. D 18
(1978), 482–483](https://doi.org/10.1103/PhysRevD.18.482) shows that the potential cannot rise faster
than linearly, and [Bachas, *Concavity of the quarkonium potential*, Phys. Rev. D 33 (1986),
2723–2725](https://doi.org/10.1103/PhysRevD.33.2723) shows that it is concave. No new external result
is claimed.

Three recent papers of L. Eriksson overlap with this file; only their abstracts were consulted, and
no code or text is shared.

* [ARR-2026-7F4AQ1WAN58NQBDM](https://airr.science/papers/ARR-2026-7F4AQ1WAN58NQBDM/) and
  [ARR-2026-5X5WNY29FY9HD9T9](https://airr.science/papers/ARR-2026-5X5WNY29FY9HD9T9/) state strict
  positivity, log-convexity in both sides and `W R T ≥ (W 1 1) ^ (R T)` at every `β > 0` on finite
  even tori, and concavity of the potential.
* [ARR-2026-0S6S760J5H85380B](https://airr.science/papers/ARR-2026-0S6S760J5H85380B/) reports a Lean
  proof of the static potential, the joint limit and a positive string tension in infinite volume,
  for `N ≥ 2` and `0 < β ≤ ¼ log (393 / 392)`.
