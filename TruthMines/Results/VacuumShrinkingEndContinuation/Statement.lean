module

public import TruthMines.Results.VacuumShrinkingEndContinuation.Statement.Defs

/-!
# Statement for Shrinking-Cone Vacuum End Continuation

Declares the headline claim extracted verbatim from `Main.lean`.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set Topology

namespace TruthMines.Results.VacuumShrinkingEndContinuation

open TruthMines.VacuumShrinkingEndContinuation

/-- **Logarithmically Averaged Small Deformation Forces Continuation at a Shrinking 4D Vacuum End.**

For every uniform geometric control constant `Λ ≥ 2`, there exists `ε > 0` depending **only** on
`Λ` such that for **every** connected, Hausdorff, second-countable, smooth oriented time-oriented
maximal globally hyperbolic 4-dimensional Einstein vacuum development `(M, dev)`
(`Ric^{(4)}(g) = 0`), every cone height `R > 0`, and every admissible shrinking-cone window
`Φ : D(R) → M` (`ShrinkingVacuumEndWindow4 dev R Λ Φ`), if the scale-invariant logarithmic
deformation average satisfies `HasSmallLogDeformationAvg4 dev R Φ ε`
(`limsup_{r ↓ 0} (∫_r^R τ H(-τ)² dτ) / log(R / r) < ε²`), then there exists a point `p ∈ M` in the
**original** maximal development to which `Φ(t, x)` converges uniformly on `D(R)` as `t ↑ 0`:
every neighborhood `O ∈ 𝓝 p` contains `Φ(t, x)` for all `(t, x) ∈ D(R)` with `-a < t` for some
`a > 0`. -/
def Claim.shrinking_vacuum_end_continuation.{u} : Prop :=
  ∀ (Λ : ℝ) (_hΛ : (2 : ℝ) ≤ Λ),
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [ConnectedSpace M]
        (dev : VacuumDevelopment4 M),
        IsMaximalVacuumDevelopment4 dev →
        ∀ (R : ℝ) (_hR : 0 < R) (Φ : SpacetimePt4 → M)
          (_W : ShrinkingVacuumEndWindow4 dev R Λ Φ),
          HasSmallLogDeformationAvg4 dev R Φ ε →
          ∃ p : M, ∀ O ∈ nhds p, ∃ a : ℝ, 0 < a ∧
            ∀ q ∈ shrinkingCone4 R, -a < q 0 → Φ q ∈ O

end TruthMines.Results.VacuumShrinkingEndContinuation
