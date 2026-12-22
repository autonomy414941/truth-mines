module

public import TruthMines.BlackHoleUniqueness.IntrinsicPolarVacuum
public import TruthMines.Core.Geometry.Lorentzian.VacuumSuperenergy

/-!
# Bel–Robinson superenergy on the original distorted extremal Kerr collars
This uses the same signed metric witness as the coefficient and Killing
identifications, separately on the two polar charts, with one common radius.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set
open scoped Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.BlackHoleUniqueness.ManifoldConnection
namespace TruthMines.BlackHoleUniqueness.ManifoldVacuum
local notation "I₄" => 𝓘(ℝ,Vec4)

/-- The two original polar coefficient fields have one positive common collar
radius. Each actual realizing metric carries its Killing generator and satisfies
both the full curvature-superenergy inequality and pointwise rigidity. -/
theorem exists_polarCollar_vacuumSuperenergy {a₀ : ℝ} (ha₀ : 0 < a₀) (N : ℕ) (q : ℕ → ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ U : TopologicalSpace.Opens Vec4,
      (U : Set Vec4) = {z : Vec4 | |z 1| < r} ∧
      ∀ b : Bool, ∃ g : LorentzianMetric I₄ U,
        (∀ x : U, ∀ z ∈ U, metricInChart4 g.toPseudoRiemannianMetric (chartAt Vec4 x) z =
          distortedExtremalKerrPolarMetric4 b a₀ N q z) ∧
        g.toPseudoRiemannianMetric.IsIntrinsicKillingOn (fun _ : U => basisVec4 0) Set.univ ∧
        VacuumCurvatureSuperenergy g := by
  obtain ⟨r,hr,U,hU,hp⟩ := exists_polarCollar_intrinsicVacuum ha₀ N q
  refine ⟨r,hr,U,hU,?_⟩
  intro b
  obtain ⟨g,rep,hv,hK⟩ := hp b
  exact ⟨g,rep,hK,vacuumCurvatureSuperenergy_holds g (by simp [Vec4]) hv⟩

end TruthMines.BlackHoleUniqueness.ManifoldVacuum
