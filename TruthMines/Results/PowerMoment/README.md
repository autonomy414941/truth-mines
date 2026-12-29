# Sixth moment, six-variable diagonal bounds, and sums of three powers for all degrees ℓ ≥ 3

For every integer $\ell \ge 3$ and every $\varepsilon > 0$, this directory establishes three quantitative Diophantine theorems in Lean 4:

1. **Sixth moment of Weyl sums** ([`sixth_moment`](Moment.lean), derived from [`energy_bound`](Moment.lean)): there exists $C > 0$ (depending on $\ell$ and $\varepsilon$) such that for every integer $B \ge 1$,

   $$
   \#\bigl\{(x, y) \in [1, B]^3 \times [1, B]^3 : x_1^\ell + x_2^\ell + x_3^\ell = y_1^\ell + y_2^\ell + y_3^\ell\bigr\}
   \le C B^{3+\varepsilon}.
   $$

2. **Coefficient-uniform six-variable diagonal bound** ([`diagonal`](Diagonal.lean)): there exists $C > 0$ (depending only on $\ell$ and $\varepsilon$, independent of the coefficients and shift) such that for every integer $B \ge 1$, every $c : \mathrm{Fin}\,6 \to \mathbb{Z}$ with $c_i \ne 0$ for all $i$, every $r \in \mathbb{Z}$, and every finite set $s \subseteq \mathbb{Z}^6$ of solutions satisfying $|x_i| \le B$ and $\sum_{i=1}^6 c_i x_i^\ell = r$,

   $$
   \#s \le C B^{3+\varepsilon}.
   $$

   Zero and negative coordinates as well as all linear spaces contained in the diagonal hypersurface are included.

3. **Distinct sums of three positive $\ell$-th powers** ([`three_powers`](ThreePowers.lean)): there exists $c > 0$ (depending on $\ell$ and $\varepsilon$) such that for every integer $N \ge 3$,

   $$
   \#\bigl\{n \in [1, N] : \exists\, x_1, x_2, x_3 \in [1, N],\ x_1^\ell + x_2^\ell + x_3^\ell = n\bigr\}
   \ge c N^{3/\ell - \varepsilon}.
   $$

All implied constants are ineffective.

## Comparison with known results

* **Davidson–Wooley (Dec 2026) and relation to this development.** Morley Davidson and Trevor D. Wooley, [*Bombieri–Lang, Hypothesis $K^*$, and Waring's problem*](https://hexagonmath.org/2612.01182v2) (Hexagon preprint `hexagon:2612.01182v2`, Dec 2026, Theorem 1.2) prove the $2k$-th moment bound $M_k(P) \ll_{k,d} P^{k+2/d}$ for all integers $k \ge 3$ and $d \ge 2$, establishing Hypothesis $K^*$ and Waring bounds ($G(k) \le 2k+1$ when $k$ is not a power of $2$, $G(k) = 4k$ when $k \ge 4$ is a power of $2$, including $G(8) = 32$). As pointed out in review, for every $\ell \ge 3$, appending the same ordered $(\ell - 3)$-tuple from $[1, B]^{\ell - 3}$ to both sides of every six-variable solution produces $B^{\ell - 3}$ distinct solutions of the $2\ell$-variable equation; choosing $2/d \le \varepsilon$ therefore shows that Davidson–Wooley Theorem 1.2 already implies the mathematical $O_{\ell,\varepsilon}(B^{3+\varepsilon})$ sixth-moment bound (and hence, via Cauchy–Schwarz and signed mixed-energy rearrangement, also implies the $\gg_{\ell,\varepsilon} N^{3/\ell - \varepsilon}$ lower bound for sums of three positive $\ell$-th powers and the six-variable coefficient-uniform diagonal bound). Their Theorem 4.3 proves the $2k$-variable diagonal bound $\ll_{a,k,d} P^{k+2/d}$ uniformly in the shift $n \in \mathbb{Q}$ for fixed nonzero $a_1, \dots, a_{2k} \in \mathbb{Q}^\times$, with the implied constant depending on the fixed coefficient vector $a$. A companion December 15, 2026 Lean checkpoint ([`morley988/bombieri-lang-to-warings-problem-classical-lean`](https://github.com/morley988/bombieri-lang-to-warings-problem-classical-lean)) formalizes the cubic sixth moment ($\ell = 3$, `WaringClosed.sixth_explicit`), `HypothesisKstar k`, and Waring bounds on top of the external Alpöge–Anonymous–Claude `UniformBombieriLangProved` statement (`w823025.w765667`, Lean 4.34.1; its README records that the combined build importing the real upstream proof and final axiom audits are pending), and does not state the all-degree $\ell \ge 3$ sixth moment, three-power density lower bound, or coefficient-uniform six-variable diagonal bound.

  Relative to Davidson–Wooley, this Lean development makes three distinct contributions:
  1. **Self-contained, end-to-end kernel-checked Lean 4 proof:** all 55 modules of `TruthMines/Results/PowerMoment/` and all transitive `TruthMines/Core/` dependencies compile together in this repository (Lean 4.35.0) with zero `sorry` and only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
  2. **Direct three-variable proof bypassing weak Bombieri–Lang and family uniformity:** rather than lifting $k$-variable blocks via degree-$d$ maps $\mathbb{A}^{dk-2} \to \mathbb{A}^k$ to families of $(dk - 3)$-dimensional hypersurfaces of general type with canonical singularities and applying weak Bombieri–Lang upgraded via Hilbert schemes (Kollár), resolution of singularities in families, Siu's invariance of plurigenera, and Abramovich's fibered-power theorem and Lang map (Davidson–Wooley Proposition 2.1), this proof works directly on primitive triples in $[1, B]^3$ using short-relation diagonal conics and long-relation relative-Jacobian charts.
  3. **Explicit formalized consequences for all degrees $\ell \ge 3$:** kernel-checked proofs of the all-degree sixth moment and subset-energy bounds ([`sixth_moment`](Moment.lean), [`energy_bound`](Moment.lean)), the coefficient- and shift-uniform six-variable diagonal bound ([`diagonal`](Diagonal.lean), with $C(\ell, \varepsilon)$ independent of all nonzero $c_i \in \mathbb{Z}$ and $r \in \mathbb{Z}$, including zero/negative coordinates and linear spaces), and the distinct three-power representation lower bound ([`three_powers`](ThreePowers.lean)).
* **Classical cubes ($\ell = 3$).** Prior to December 2026, bounding the sixth moment of the cubic Weyl sum by $O_\varepsilon(B^{3+\varepsilon})$ (Hypothesis $K^*$ in mean square) was known conditionally on unproved analytic hypotheses for Hasse–Weil $L$-functions of cubic threefolds/surfaces (Hypothesis HW) by Hooley (1986, 1997) and Heath-Brown (1998). Unconditionally, the classical Hua/Vaughan/Wooley sixth-moment exponent remained $7/2$, and unconditional lower bounds on integers in $[1, N]$ representable as sums of three positive cubes (Wooley, *Sums of three cubes, II*, Acta Arith. 170 (2015), $N^{0.917\dots}$; Maynard, *Sums of three positive cubes*, J. London Math. Soc. (2026)) remained strictly below $N^{1-\varepsilon}$.
* **Classical higher degrees ($\ell \ge 4$).** Determinant-method paucity arguments established $O_{\ell,\varepsilon}(B^3)$ unconditionally for sufficiently large degrees—Browning and Heath-Brown (*Equal sums of three powers*, Invent. Math. 157 (2004), 553–573) proved paucity for $\ell \ge 33$, with subsequent determinant-method refinements by Salberger—leaving the $O_{\ell,\varepsilon}(B^{3+\varepsilon})$ sixth moment and $\gg_{\ell,\varepsilon} N^{3/\ell - \varepsilon}$ representation count open unconditionally across low degrees $\ell \ge 3$.
* **Uniformity in coefficients.** [`diagonal`](Diagonal.lean) bounds arbitrary nonzero-coefficient six-variable diagonal equations $\sum_{i=1}^6 c_i x_i^\ell = r$ uniformly in both $c$ and $r$ by splitting off signs and zero coordinates ([`Signed.lean`](Signed.lean)) and applying Cauchy–Schwarz rearrangement ([`Mix.lean`](Mix.lean), [`MixedEnergy.lean`](MixedEnergy.lean), [`Six.lean`](Six.lean)) to reduce directly to [`sixth_moment`](Moment.lean).

## Proof architecture

Primitive positive triples $x = (x_1, x_2, x_3) \in [1, B]^3$ are stratified by the height of the shortest full-support integer linear relation among $x_1^\ell, x_2^\ell, x_3^\ell$ ([`Triples.lean`](Triples.lean), [`Shells.lean`](Shells.lean)).

1. **Short-relation regime** ([`Short.lean`](Short.lean)).
   * [`support_count`](Support.lean) adapts the uniform linear-forms cluster estimate in [`Core/NumberTheory/AbcCounting`](../../Core/NumberTheory/AbcCounting/RatioCount.lean) so that a common bad-prime radical divisor $D$ shared across a cluster is paid only once. Combined with [`Outside.lean`](Outside.lean) and [`Projection.lean`](Projection.lean), [`curve_bound`](Curves.lean) bounds primitive points on diagonal curves uniformly in their coefficients.
   * Averaging over varying short relations via diagonal conic geometry ([`Arc.lean`](Arc.lean), [`Volume.lean`](Volume.lean), [`Spacing.lean`](Spacing.lean), [`Colors.lean`](Colors.lean), [`SimplePrimes.lean`](SimplePrimes.lean), [`Separation.lean`](Separation.lean), [`ConicBound.lean`](ConicBound.lean), [`Decomposition.lean`](Decomposition.lean), [`Factors.lean`](Factors.lean), [`RateSum.lean`](RateSum.lean), [`Unweighted.lean`](Unweighted.lean)) and the divisor/prime-factor growth estimates from [`UniformSquarefree/Costs.lean`](../UniformSquarefree/Costs.lean) ([`Average.lean`](Average.lean)) proves [`short_bound`](Short.lean).
2. **Long-relation fiber regime** ([`FarBound.lean`](FarBound.lean)).
   * On a level set $x_1^\ell + x_2^\ell + x_3^\ell = n$ of primitive triples without short relations, pigeonhole modulo a large prime produces a large residue class with thin coordinate fibers ([`Residues.lean`](Residues.lean), [`Fibers.lean`](Fibers.lean), [`Cluster.lean`](Cluster.lean)).
   * Passing to an ultrafilter limit ([`Samples.lean`](Samples.lean), [`Selection.lean`](Selection.lean)) selects independent pairs or singletons over a finitely generated base ([`Generated.lean`](Generated.lean), [`Descent.lean`](Descent.lean), [`Free.lean`](Free.lean), [`Tangent.lean`](Tangent.lean), [`Charts.lean`](Charts.lean), [`Partials.lean`](Partials.lean), [`Columns.lean`](Columns.lean), [`Minors.lean`](Minors.lean)).
   * Applying the relative Jacobian theorem simultaneously across charts ([`Packet.lean`](Packet.lean), [`Transfer.lean`](Transfer.lean), [`Estimate.lean`](Estimate.lean), [`Specialize.lean`](Specialize.lean)) and balancing finite-place gains—where the common prime modulus pays the chart penalty only once ([`Units.lean`](Units.lean), [`Normalize.lean`](Normalize.lean), [`Finite.lean`](Finite.lean))—against archimedean tangent-relation savings ([`Infinity.lean`](Infinity.lean), [`Local.lean`](Local.lean)) contradicts failure of the fiber bound for large height, establishing [`far_bound`](FarBound.lean).
3. **Assembly and consequences.**
   * Combining short-relation and long-relation shells ([`Powers.lean`](Powers.lean)) gives the primitive sixth moment ([`primitive_bound`](Primitive.lean)). Summing over content $g = \gcd(x_1, x_2, x_3)$ via [`Energy.lean`](Energy.lean) and [`Content.lean`](Content.lean) yields [`energy_bound`](Moment.lean) and [`sixth_moment`](Moment.lean).
   * Cauchy–Schwarz on representation counts gives [`three_powers`](ThreePowers.lean), and mixed-energy rearrangement gives [`diagonal`](Diagonal.lean).

## Trust base and dependencies

This formalization relies on shared modules in `TruthMines/Core/NumberTheory/Vojta/` adapted from `openai/math` (commit `0a7d702b`), as documented in [`../../Core/NOTICE`](../../Core/NOTICE). Comparing its inputs against Davidson–Wooley (`hexagon:2612.01182v2`):

* **Shared upstream lineage, strictly different logical inputs.** Both OpenAI's December 12, 2026 manuscript (*Vojta's conjecture and strong Bombieri–Lang*, Theorem C, which Davidson–Wooley cite for weak Bombieri–Lang over $\mathbb{Q}$) and `TruthMines/Core/NumberTheory/Vojta/` originate from the `openai/math` (`0a7d702b`) codebase. However, `TruthMines/Core/NumberTheory/Vojta/` in this repository does **not** contain weak or strong Bombieri–Lang, nor any variety-of-general-type, plurigenera, Hilbert-scheme, or fibered-power machinery.
* **Exact Core Vojta theorems used here.** `TruthMines/Results/PowerMoment/` invokes strictly two lower-level, kernel-checked theorems from `Core/NumberTheory/Vojta/`:
  1. `Vojta.Unbounded.LinearForms.uniformFormsBound` (imported in [`Support.lean`](Support.lean)) — the uniform linear-forms / joint-radical bound driving the short-relation diagonal-conic regime ([`Short.lean`](Short.lean));
  2. `Vojta.Unbounded.relativeJacobianBound` (imported via [`../../Core/NumberTheory/SurfaceSieve/ShearedJacobian.lean`](../../Core/NumberTheory/SurfaceSieve/ShearedJacobian.lean) and invoked in [`Estimate.lean`](Estimate.lean) over `F = E = ℚ`) — the relative arithmetic Jacobian inequality on finitely generated ultrafilter limits driving the long-relation fiber regime ([`FarBound.lean`](FarBound.lean)).
* **Other shared in-repo modules.** The proof also reuses [`../../Core/NumberTheory/AbcCounting/RatioCount.lean`](../../Core/NumberTheory/AbcCounting/RatioCount.lean), [`../../Core/NumberTheory/AdelicPlaceCharges.lean`](../../Core/NumberTheory/AdelicPlaceCharges.lean), [`../../Core/NumberTheory/SurfaceSieve/ShearedJacobian.lean`](../../Core/NumberTheory/SurfaceSieve/ShearedJacobian.lean), and [`../UniformSquarefree/Costs.lean`](../UniformSquarefree/Costs.lean).

All 55 Lean modules compile with zero `sorry` and depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Verification

```bash
lake build TruthMines.Results.PowerMoment.Moment TruthMines.Results.PowerMoment.Diagonal TruthMines.Results.PowerMoment.ThreePowers
```
