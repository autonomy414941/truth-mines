# The Wilson area law at strong coupling

Fix a rank `N ≥ 2` and the Wilson weight `exp (β ∑ Re tr U_p / N)` on `ℤ⁴`. Let `U_{R × T}` be the
holonomy of an axis-parallel `R × T` rectangle. If `0 ≤ β` and `6 tanh β ≤ 1`, then
[AreaLaw.lean](AreaLaw.lean) proves, for every probability law on `ℤ⁴` which satisfies the
single-link Wilson equations:

* `norm_integral_wilsonLoop_le`: `|⟨tr U_{R × T} / N⟩| ≤ (2 / √3 * (6 tanh β) ^ T) ^ R`;
* `norm_integral_wilsonLoop_le_of_even`: `|⟨tr U_{R × T} / N⟩| ≤ (6 tanh β) ^ (R * T)` for even `N`;
* `exists_forall_norm_integral_wilsonLoop_le_exp`: if `0 < β` and `σ < -log (6 tanh β)`, there is a
  `T₀`, depending only on `β` and `σ`, with `|⟨tr U_{R × T} / N⟩| ≤ exp (-σ R T)` for all `R` and all
  `T ≥ T₀`.

The single-link equations hold for every weak limit of periodic Wilson laws, so there are two
statements without this hypothesis:

* `norm_integral_wilsonLoop_le_of_tendsto`: the first bound holds for every weak limit along
  tori growing in all four directions. Uniqueness of the limit is not used and not claimed for
  these `β`; it is proved for [`18 tanh β < 1`](StrongCoupling.md).
* `eventually_norm_wilsonExpectationC_loop_lt`: for a fixed rectangle and `ε > 0`, the ordinary
  Wilson expectation on the periodic torus is below the first bound plus `ε` on all large tori.

Let `0 < β` and `6 tanh β < 1`, that is `β < 0.1682…`. For even `N` the bound decays exponentially in
the area for every rectangle. For general `N` the factor `(2 / √3) ^ R` spoils this for small `T`:
the first bound is useful only if `2 / √3 * (6 tanh β) ^ T < 1`. The third statement gives the area
law for all `T ≥ T₀`. Exchanging the two directions replaces the trace by its complex conjugate, so
the area law also holds for all `R ≥ T₀`; only rectangles with both sides shorter than `T₀` are left
out. In both cases every lower limit of `-log |⟨tr U_{R × T} / N⟩| / (R T)` as `T → ∞` is at least
`-log (6 tanh β) > 0`. The existence of a limit is not claimed here.

[StringTension.md](StringTension.md) treats a different quantity, the mean of the real part
`Re tr U_{R × T} / N`, for limits along even tori. There `-log ⟨Re tr U_{R × T} / N⟩ / (R T)` converges
to `V(R) / R` as `T → ∞` at fixed `R`, where `V` is the static potential, and to the string tension as
`R` and `T` both tend to infinity.

## Proof

1. **Layers.** Let the sides of length `R` point in direction `μ` and those of length `T` in
   direction `ν`. The links in direction `μ` between two neighbouring hyperplanes `x_μ = c` and
   `x_μ = c + 1` form a layer. Among the eighteen neighbours of such a link, six lie in its layer
   and none in another layer (`card_linkNeighbour_linkLayer_le`, `linkNeighbour_parallel` in
   [SingleLinkGibbs.lean](SingleLinkGibbs.lean)). Given all other links, a layer is a
   three-dimensional nonlinear `σ`-model.
2. **Resampling** (`FiniteRangeInteraction.exists_resampling` in
   [DobrushinComparison.lean](../../../Core/MeasureTheory/GaugeTheory/DobrushinComparison.lean)).
   The top side of the rectangle has one link `f` in each of `R` layers. Average the matrix
   `U_f⁻¹` repeatedly over links of its layer which lie strictly above the bottom side. Each average
   passes on at most the fraction `6 tanh β` of an oscillation inside the layer, and `f` is `T`
   steps above the bottom. The result is a matrix `G` whose oscillations inside the layer sum to
   at most `2 (6 tanh β) ^ T`, for all values of the other links.
3. **Center symmetry.** Multiplying a whole layer by a center element `z` leaves the energy of its
   links unchanged and multiplies `G` by a phase. Hence `|1 - z| ‖G‖ ≤ 2 (6 tanh β) ^ T` pointwise.
   There is a `z` with `|1 - z| = 2` for even `N` and with `|1 - z| ≥ √3` for every `N ≥ 2`.
4. **Induction over the layers.** The links averaged in one layer do not occur in the other
   factors of the loop, so the single-link equations allow `U_f⁻¹` to be replaced by `G` inside
   the trace. `G` does not depend on the links of the other layers. The `R` layers can therefore
   be treated one after the other, and each contributes one factor.

The rectangle on `ℤ⁴` is defined in
[InfiniteWilsonLoop.lean](../../../Core/MeasureTheory/GaugeTheory/InfiniteWilsonLoop.lean).
`rectangleHolonomyZ4_periodicLiftConfig` identifies it, for periodic configurations, with the
[rectangle on the torus](../../../Core/MeasureTheory/GaugeTheory/WilsonBlockSpin/Holonomy.lean).

## Scope

The area law at strong coupling is classical: [Osterwalder and Seiler, *Gauge field theories on a
lattice*, Ann. Phys. 110 (1978), 440–471](https://doi.org/10.1016/0003-4916(78)90039-8) obtain it
from a cluster expansion. The reduction to `σ`-models in one dimension less is due to [Durhuus and
Fröhlich, *A connection between ν-dimensional Yang–Mills theory and (ν−1)-dimensional, non-linear
σ-models*, Commun. Math. Phys. 75 (1980), 103–151](https://doi.org/10.1007/BF01222514). Cao, Nissim
and Sheffield use it with a Bakry–Émery estimate for the `σ`-model in [*Dynamical approach to area
law for lattice Yang–Mills*](https://arxiv.org/abs/2509.04688). Here a Dobrushin estimate replaces
the estimate on the `σ`-model. No new external result is claimed, and the range is not optimal.

Independent Lean proofs of an area law exist. L. Eriksson, [*The Wilson area law at strong coupling
in four dimensions*](https://airr.science/papers/ARR-2026-1J66B9WCZJ9CHVJS/), reports the bound
`(6 β / log 2) ^ (R T)` for every `N ≥ 2` and `0 < β ≤ ¼ log (393 / 392)`, by a different argument
with center twists. No code or text is shared.

The method cannot reach weak coupling as it stands. If all links outside a layer are trivial, the
layer is a three-dimensional `σ`-model with values in `SU(N)`, and such a model is expected to have
long-range order at large `β`; the bound in step 2 has to hold for this configuration too. Nothing
is claimed for intermediate or weak coupling or about a continuum limit.
