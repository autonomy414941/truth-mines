module

public import TruthMines.Core.Geometry.Lorentzian.LoweredRiemann
public import TruthMines.Core.Geometry.Lorentzian.Vacuum
public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonDominant

/-!
# Bel–Robinson superenergy of the actual vacuum spacetime curvature

The Weyl tensor in the formula is lowered Levi–Civita curvature, not a
separately supplied algebraic four-tensor. The theorem is pointwise; it
asserts neither global flatness nor a differential conservation law.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian
open CurvatureOperator

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

/-- Senovilla's dominant superenergy inequality and rigidity of the observer
energy, now for actual vacuum geometry. A *single* compatible smooth torsion-free
connection witnesses the curvature at every point. -/
def VacuumCurvatureSuperenergy (g : LorentzianMetric I₀ M) : Prop :=
  ∃ (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (_ : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U),
    ∀ p : M, ricciTensor D hs ht p = 0 ∧
      let W := loweredRiemann g.toPseudoRiemannianMetric D hs ht p
      IsWeylAt g W ∧
        (∀ t : TangentSpace I₀ p, g.form p t t = -1 →
          (belRobinson g W t t t t = 0 ↔ curvatureTensor D hs ht p = 0)) ∧
        (∀ t u v w z : TangentSpace I₀ p, g.form p t t = -1 →
          g.FutureCausalAt t u → g.FutureCausalAt t v → g.FutureCausalAt t w → g.FutureCausalAt t z →
          0 ≤ belRobinson g W u v w z)

/-- Complete target: all smooth four-dimensional Lorentzian vacuum metrics,
without global orientability, global time orientation or a supplied Weyl tensor. -/
def VacuumCurvatureSuperenergyTheorem (g : LorentzianMetric I₀ M) : Prop :=
  Module.finrank ℝ E = 4 → g.IsVacuum → VacuumCurvatureSuperenergy g

/-- The physical superenergy theorem with no independently assumed algebraic
curvature: take the very connection that witnesses intrinsic vacuum. -/
theorem vacuumCurvatureSuperenergy_holds (g : LorentzianMetric I₀ M) :
    VacuumCurvatureSuperenergyTheorem g := by
  rintro hdim ⟨D,hc,ht,hs,hRic⟩
  refine ⟨D,hc,ht,hs,?_⟩
  intro p
  let W := loweredRiemann g.toPseudoRiemannianMetric D hs ht p
  have hW : IsWeylAt g W := loweredRiemann_isWeylAt g D hs ht hc p (hRic p)
  refine ⟨hRic p,hW,?_,?_⟩
  · intro t htim
    exact (BelRobinson.observer_energy g hdim W t hW htim).2.2.trans
      (loweredRiemann_eq_zero_iff g.toPseudoRiemannianMetric D hs ht p)
  · intro t u v w z htim hu hv hw hz
    exact BelRobinson.dominant_property g hdim W t u v w z hW htim hu hv hw hz

end TruthMines.Core.Geometry.Lorentzian
