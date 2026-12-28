module

public import TruthMines.Results.BlackHoleUniqueness.IntrinsicVacuumRealization
public import TruthMines.Results.BlackHoleUniqueness.IntrinsicPolarKilling

/-!
# Ricci-flat signed Lorentzian polar metrics for distorted extremal Kerr
The result realizes both original coefficient fields as genuinely Lorentzian,
intrinsically vacuum metrics on the same positive-radius open collar. This
is chartwise; it does not assert an additional global gluing result.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.BlackHoleUniqueness.ManifoldConnection
namespace TruthMines.BlackHoleUniqueness.ManifoldVacuum
local notation "I₄" => 𝓘(ℝ,Vec4)

/-- Both distorted-extremal-Kerr polar coefficient fields are realized, on a
common open collar, by actual index-one smooth Lorentzian metrics with vanishing
intrinsic Ricci tensor and the original intrinsic Killing generator. -/
theorem exists_polarCollar_intrinsicVacuum {a₀ : ℝ} (ha₀ : 0 < a₀) (N : ℕ) (q : ℕ → ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ U : TopologicalSpace.Opens Vec4,
      (U : Set Vec4) = {z : Vec4 | |z 1| < r} ∧
      ∀ b : Bool, ∃ g : LorentzianMetric I₄ U,
        (∀ x : U, ∀ z ∈ U, metricInChart4 g.toPseudoRiemannianMetric (chartAt Vec4 x) z =
          distortedExtremalKerrPolarMetric4 b a₀ N q z) ∧
        g.IsVacuum ∧ g.toPseudoRiemannianMetric.IsIntrinsicKillingOn (fun _ : U => basisVec4 0) Set.univ := by
  obtain ⟨r,hr,hpolar,_⟩ := exists_polarCollar_distortedExtremalKerr ha₀ N q
  let U : TopologicalSpace.Opens Vec4 := ⟨{z : Vec4 | |z 1| < r}, (hpolar true).1.isOpen_domain⟩
  refine ⟨r,hr,U,rfl,?_⟩
  intro b
  let h := distortedExtremalKerrPolarMetric4 b a₀ N q
  obtain ⟨g,rep,hv⟩ := (signedVacuumRealization4_holds U h).1 (hpolar b).1
  have hzero : (0 : Vec4) ∈ U := by change |(0 : Vec4) 1| < r; simpa using hr
  let p : U := ⟨0,hzero⟩
  exact ⟨g,rep,hv, ManifoldKilling.constantField_intrinsicKilling_of_components U p
    (basisVec4 0) g.toPseudoRiemannianMetric h (rep p) (hpolar b).2.killing⟩

end TruthMines.BlackHoleUniqueness.ManifoldVacuum
