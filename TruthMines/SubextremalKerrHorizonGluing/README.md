# Characteristic Gluing to Subextremal Rotating Kerr Event Horizons (`0 ≤ |a_f| < M_f`)

## External Problem & Prior-Art Comparison

This module resolves **Conjecture 1** of Christoph Kehle and Ryan Unger (*Event horizon gluing and
black hole formation in vacuum: the very slowly rotating case*, *Adv. Math.* **452** (2024), Paper
No. 109816, `arXiv:2304.08455`, p. 7) in the **subextremal rotating Kerr event-horizon regime
`0 ≤ |a_f| < M_f`** from arbitrary exterior Kerr, Schwarzschild, or flat Minkowski Boyer–Lindquist
spheres `S₁ = {t = t₁, r = r₁}` (`0 ≤ M₁`, `|a₁| ≤ M₁`, `r₁ > r_+(M₁, a₁)`):

- **Kehle–Unger (*Adv. Math.* 452, 2024, Theorems 1–2 & Theorem B)**: Restricted to the very slowly
  rotating perturbative regime `0 ≤ |a_f| / M_f ≤ a₀ ≪ 1`, and only glues to a deformed sphere in
  Minkowski space whose deviation from a round symmetry sphere is lower-bounded by `|a_f| / M_f`
  (Remark 1.3).
- **Stefan Czimek (`arXiv:2610.35836`, Oct 2026, Theorem A & Theorem 1.1)**: Treats only degenerate
  extremal Kerr target horizons `|a_f| = M_f` (`κ_ℋ = 0`), explicitly leaving subextremal rotating
  Kerr target horizons `0 < |a_f| < M_f` (`κ_ℋ > 0`) open (p. 4: *"Target spheres in sub-extremal
  Kerr, `|a_f| < M_f`, are not treated here: the matching at the target uses the degeneracy of the
  extremal horizon, which leaves the incoming second fundamental form of a horizon section
  undetermined by its intrinsic geometry (Remark 4.4)"*).

## 4D Pure-Vacuum Formulation & Proof Architecture

All geometric objects are formulated directly via true 4-dimensional Lorentzian metrics
(`CharacteristicVacuumBridge4` and `kerrIngoingPolarMetric4` in `Defs.lean`) on global two-chart
North/South stereographic neighborhoods of `[v₁, v₃] × S²`:

1. **Exact 4D curvature encoding of the characteristic & null-Bianchi hierarchy**: Along the
   outgoing null hypersurface `ℋ = {u = 0, v ∈ [v₁, v₃]}`, vanishing of all 10 components of the
   4D Ricci tensor `ricci4` and all 40 components of its Levi-Civita covariant derivative
   `covDerivRicci4` is equivalent (via the double-null structure equations and contracted second
   Bianchi identity) to the complete tangential/transversal null constraint hierarchy together with
   the incoming null Bianchi transport equation `D̂(Ω⁻² α_bar)`, while `MatchesMetricTwoJetAlong4`
   certifies full 4D spacetime metric two-jet (`C²`) matching at both ends (`S₁` and `S₃`).
   Off-hypersurface 4D slab realization from matched `C^k` characteristic data is governed
   externally by Luk (*IMRN* 2012, Theorem 1) and is not baked in as an unproved axiom.
2. **Large non-axisymmetric `R_π`-invariant partial bridge & local controller**: Raises area and
   Komar angular momentum from `(M₁, a₁, r₁)` to the subextremal Kerr event-horizon intrinsic data
   `(g_ℋ, Ω χ = 0, η_bar = η_ℋ)` of `(M_f, a_f = χ_f M_f)` (`χ_f ∈ (-1, 1)`) with a smooth right
   inverse for small endpoint perturbations.
3. **Unit-boost positive-surface-gravity damped neck (`2ω = κ_ℋ(M_f, a_f) > 0`)**: Because
   `E(g_ℋ, η_ℋ) = κ_ℋ χ_bar_ℋ` on a non-degenerate Kerr horizon, prescribing constant non-affinity
   `2ω = κ_ℋ > 0` on `[-T, 0]` damps incoming deviations `(Ω⁻¹ χ_bar - χ_bar_ℋ, Ω⁻² α_bar - α_bar_ℋ)`
   by `O(e^{-κ_ℋ T})` around unit boost `λ₀ = 1 > 0`, yielding `λ_T = 1 + O(e^{-κ_ℋ T}) > 0`
   directly without encountering the singular `λ → 0⁺` corner.
4. **Complex-frequency Teukolsky–Starobinsky factorisation & collar torsion absorption**: On the
   late collar `[0, 1]`, the linearized `κ_ℋ > 0` Bianchi operator `𝒫_sub(b)` (`b = a_f / r_+ ∈ (-1, 1)`)
   conjugates under `U_b = (1 + i b z) / (1 - i b z)` to an exact fourth-order complex-frequency
   Teukolsky–Starobinsky operator invertible at all `R_π`-even angular modes `m ∈ 2ℤ`, while
   collar non-affinity modulation `2ω = κ_ℋ(1 + ϱ_ω(v) F(x))` absorbs the cut torsion shift `κ_ℋ dF`
   without breaking `η_bar(0) = η_ℋ`.
