module

public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyWellPosedness
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc

/-!
# Strong energy solutions of the nonautonomous variational wave equation

This is the specification proved by `variationalWaveStrongEnergy_holds` in
`CauchyStrongWellPosedness` for the original variational Cauchy problem. Continuous
maps from the compact slab carry their actual uniform norm. The clamped extension
`IccExtend` is only for evaluating representatives in Lebesgue integrals.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Set
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational

/-- Strong energy regularity of every weak solution, including its two-sided values at
exceptional times. The operator norm controls the entire trajectory in `C(V) × C(H)`.
The kinematic and momentum equations still come from `IsEnergySolution`, not from an
assumed a priori bound or energy identity. -/
def variationalWaveStrongEnergy (V H : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] : Prop :=
  ∀ (J : V →L[ℝ] H), Function.Injective J → DenseRange J → ∀ (s t : ℝ) (hst : s < t),
  ∀ G : PrincipalForms J s t,
  ∃ S : (V × H × TimeL2 H s t) →L[ℝ] (C(Icc s t, V) × C(Icc s t, H)),
  ∀ (u₀ : V) (w₀ : H) (f : TimeL2 H s t),
    let pair := S (u₀,w₀,f)
    let U : ℝ → V := IccExtend hst.le (fun a => pair.1 a)
    let W : ℝ → H := IccExtend hst.le (fun a => pair.2 a)
    let energy : ℝ → ℝ := fun r => (G.mass r (W r) (W r) + G.stiffness r (U r) (U r)) / 2
    U s = u₀ ∧ W s = w₀ ∧
      (∀ (u : TimeL2 V s t) (w : TimeL2 H s t),
        IsEnergySolution G u₀ w₀ f u w ↔ (⇑u =ᵐ[slab s t] U ∧ ⇑w =ᵐ[slab s t] W)) ∧
      ∀ a ∈ Icc s t, ∀ b ∈ Icc s t, energy b - energy a =
        ∫ r in a..b, inner ℝ (f r) (W r) +
          ((deriv G.stiffness r) (U r) (U r) - (deriv G.mass r) (W r) (W r)) / 2

end TruthMines.Core.Analysis.HyperbolicPDE.Variational
