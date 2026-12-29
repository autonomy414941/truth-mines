module

public import TruthMines.Results.BlackHoleUniqueness.IntrinsicPolarVacuum
public import TruthMines.Results.BlackHoleUniqueness.ManifoldVacuumBianchi

/-!
# Source-free Riemann curvature on the two original Kerr collars

A single positive radius works for both original polar coefficient fields.
Each field is realized by a signed vacuum metric; the displayed Killing
generator and the vanishing curvature divergence hold for that same metric.
No identification of the two abstract collar manifolds is asserted.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set
open scoped Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.BlackHoleUniqueness.ManifoldConnection
namespace TruthMines.BlackHoleUniqueness.ManifoldVacuumBianchi
local notation "I₄" => 𝓘(ℝ,Vec4)

/-- The same geometries that realize the application's distorted extremal
Kerr coefficients carry a vacuum connection whose actual Riemann tensor
satisfies the source-free differential Bianchi equation on arbitrary fields. -/
theorem exists_polarCollar_sourceFreeCurvature {a₀ : ℝ} (ha₀ : 0 < a₀) (N : ℕ) (q : ℕ → ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ U : TopologicalSpace.Opens Vec4,
      (U : Set Vec4) = {z : Vec4 | |z 1| < r} ∧
      ∀ b : Bool, ∃ g : LorentzianMetric I₄ U,
        (∀ x : U, ∀ z ∈ U, metricInChart4 g.toPseudoRiemannianMetric (chartAt Vec4 x) z =
          distortedExtremalKerrPolarMetric4 b a₀ N q z) ∧
        g.toPseudoRiemannianMetric.IsIntrinsicKillingOn (fun _ : U => basisVec4 0) Set.univ ∧
        HasSourceFreeCurvature4 g := by
  obtain ⟨r,hr,U,hU,hp⟩ := ManifoldVacuum.exists_polarCollar_intrinsicVacuum ha₀ N q
  refine ⟨r,hr,U,hU,?_⟩
  intro b
  obtain ⟨g,rep,hv,hK⟩ := hp b
  exact ⟨g,rep,hK,vacuumDifferentialBianchi4_holds g hv⟩

end TruthMines.BlackHoleUniqueness.ManifoldVacuumBianchi
