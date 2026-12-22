module

public import TruthMines.Core.Geometry.Lorentzian.SpacelikeMarking
import TruthMines.Core.Geometry.Lorentzian.MetricConnection

/-!
# Normal derivative and the signed second fundamental form

Metric compatibility and differentiation of actual orthogonality along a
marked hypersurface show that the signed second form depends on the values of
the tangent fields, not on how they are extended away from the hypersurface.
-/
@[expose] public section
noncomputable section
open Set Filter Bundle
open scoped Topology ContDiff Manifold
namespace TruthMines.Core.Geometry.Lorentzian
set_option autoImplicit false
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
variable {S M : Type*} [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M] {G : LorentzianMetric 𝓘(ℝ,V) M}

/-- Differentiating orthogonality along the original marking identifies the
signed second fundamental form with minus the differentiated normal. The
ambient fields need agree with the prescribed fields only along the marking. -/
theorem SpacelikeMarking.signed_pairing_eq_normal_derivative (m : SpacelikeMarking G X S)
    (D : CovariantDerivative 𝓘(ℝ,V) V (TangentSpace 𝓘(ℝ,V) : M → Type _))
    (compatible : G.toPseudoRiemannianMetric.Compatible D) (p : S)
    (N Y : (x : M) → TangentSpace 𝓘(ℝ,V) x) (W : (s : S) → TangentSpace 𝓘(ℝ,X) s)
    (sn : MDifferentiableAt 𝓘(ℝ,V) (𝓘(ℝ,V)).tangent (fun x => TotalSpace.mk' V x (N x)) (m.map p))
    (sy : MDifferentiableAt 𝓘(ℝ,V) (𝓘(ℝ,V)).tangent (fun x => TotalSpace.mk' V x (Y x)) (m.map p))
    (normal : ∀ᶠ s in 𝓝 p, N (m.map s) = m.normal s)
    (tangent : ∀ᶠ s in 𝓝 p, Y (m.map s) = mfderiv 𝓘(ℝ,X) 𝓘(ℝ,V) m.map s (W s))
    (v : TangentSpace 𝓘(ℝ,X) p) :
    G.form (m.map p) (m.normal p) (D Y (m.map p) (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,V) m.map p v)) =
      -(G.form (m.map p) (D N (m.map p) (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,V) m.map p v))
        (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,V) m.map p (W p))) := by
  let g := G.toPseudoRiemannianMetric
  have vanishes : g.pairField N Y ∘ m.map =ᶠ[𝓝 p] fun _ => (0:ℝ) := by
    filter_upwards [normal,tangent] with q hn ht
    change G.form (m.map q) (N (m.map q)) (Y (m.map q)) = 0
    rw [hn,ht]
    exact m.orth q (W q)
  have comp := mfderiv_comp_apply (f := m.map) (g := g.pairField N Y) p
    (g.pairField_mdifferentiableAt N Y (m.map p) sn sy)
    (m.embedded.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) v
  rw [vanishes.mfderiv_eq (I := 𝓘(ℝ,X)) (I' := 𝓘(ℝ,ℝ)),mfderiv_const] at comp
  have compat := compatible (m.map p) N Y sn sy (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,V) m.map p v)
  change (0:ℝ) = _ at comp
  rw [←comp,tangent.self_of_nhds,normal.self_of_nhds,G.symmetric _ (D Y _ _) _] at compat
  exact eq_neg_of_add_eq_zero_right compat.symm

end TruthMines.Core.Geometry.Lorentzian
