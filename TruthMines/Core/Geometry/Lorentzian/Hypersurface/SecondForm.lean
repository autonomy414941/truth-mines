module

public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.InducedMetric
public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.AdaptedFrame
public import TruthMines.Core.Geometry.Lorentzian.CurvatureDivergence

/-! # The native second fundamental form

The signed second form is the negative metric pairing of the tangential
derivative of the actual unit normal with the pushed-forward tangent.
The auxiliary extensions of the fields are used only to evaluate the
native ambient covariant derivative. Its defining geometric pairing,
independence of extension, smoothness and symmetry are derived.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Bundle
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Geometry.Lorentzian
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  {S M : Type*} [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  {G : LorentzianMetric 𝓘(ℝ,V) M}
local notation "Iₛ" => 𝓘(ℝ,X)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Bilin" => (X →L[ℝ] X →L[ℝ] ℝ)
local notation "Conn" => CovariantDerivative Iₘ V (TangentSpace Iₘ : M → Type _)
local notation "Field" => PseudoRiemannianMetric.TangentField Iₘ M

namespace SpacelikeMarking
variable (m : SpacelikeMarking G X S)

/-- The signed second form obtained from an ambient extension of the normal.
The next theorem proves its geometric characterization whenever the extension
really agrees with the marked normal along the slice. -/
def normalDerivativeForm (D : Conn) (N : Field) (s : S) :
    TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ :=
  - (G.form (m.map s)).bilinearComp
    ((D N (m.map s)).comp (mfderiv Iₛ Iₘ m.map s)) (mfderiv Iₛ Iₘ m.map s)

omit [CompleteSpace X] [FiniteDimensional ℝ X] in
theorem normalDerivativeForm_spec (D : Conn)
    (hmet : G.toPseudoRiemannianMetric.Compatible D)
    (s : S) (u : TangentSpace Iₛ s) (W : ∀ s : S, TangentSpace Iₛ s) (N Y : Field)
    (hN : MDiffAt (T% N) (m.map s)) (hY : MDiffAt (T% Y) (m.map s))
    (nEq : ∀ᶠ q in 𝓝 s, N (m.map q) = m.normal q)
    (yEq : ∀ᶠ q in 𝓝 s, Y (m.map q) = mfderiv Iₛ Iₘ m.map q (W q)) :
    m.normalDerivativeForm D N s u (W s) =
      G.form (m.map s) (m.normal s) (D Y (m.map s) (mfderiv Iₛ Iₘ m.map s u)) := by
  let g := G.toPseudoRiemannianMetric
  have eq : g.pairField N Y ∘ m.map =ᶠ[𝓝 s] (fun _ => (0:ℝ)) := by
    filter_upwards [nEq,yEq] with q nq yq
    change G.form (m.map q) (N (m.map q)) (Y (m.map q)) = 0
    rw [nq,yq]
    exact m.orth q (W q)
  have dz : mvfderiv Iₛ (g.pairField N Y ∘ m.map) s u = 0 := by
    unfold mvfderiv
    rw [eq.mfderiv_eq (I := Iₛ) (I' := 𝓘(ℝ,ℝ))]
    simp
  have chain := mvfderiv_comp_apply (g := g.pairField N Y) (f := m.map) s
    (g.pairField_mdifferentiableAt _ _ _ hN hY)
    (m.embedded.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) u
  rw [dz] at chain
  change 0 = mfderiv Iₘ 𝓘(ℝ,ℝ) (g.pairField N Y) (m.map s) (mfderiv Iₛ Iₘ m.map s u) at chain
  rw [hmet (m.map s) N Y hN hY,nEq.self_of_nhds,yEq.self_of_nhds] at chain
  change -G.form (m.map s) (D N (m.map s) (mfderiv Iₛ Iₘ m.map s u))
    (mfderiv Iₛ Iₘ m.map s (W s)) =
    G.form (m.map s) (m.normal s) (D Y (m.map s) (mfderiv Iₛ Iₘ m.map s u))
  rw [G.symmetric (m.map s) (m.normal s)]
  change 0 = G.form (m.map s) (D N (m.map s) (mfderiv Iₛ Iₘ m.map s u))
    (mfderiv Iₛ Iₘ m.map s (W s)) +
    G.form (m.map s) (D Y (m.map s) (mfderiv Iₛ Iₘ m.map s u)) (m.normal s) at chain
  exact neg_eq_iff_add_eq_zero.mpr chain.symm

namespace GaussianPatch
variable {m : SpacelikeMarking G X S}
  {D : CovariantDerivative 𝓘(ℝ,V) V (TangentSpace 𝓘(ℝ,V) : M → Type _)}
  (A : GaussianPatch m D) (L : (ℝ × X) ≃L[ℝ] V)

omit [CompleteSpace X] [FiniteDimensional ℝ X] in
theorem normal_germ (s : S) (hs : s ∈ A.domain) :
    ∀ᶠ q in 𝓝 s, A.adaptedField L (1,0) (m.map q) = m.normal q := by
  filter_upwards [A.open_domain.mem_nhds hs] with q hq
  exact A.normal_field_slice L q hq

theorem spatial_germ (s : S) (hs : s ∈ A.domain) (v : X) :
    ∀ᶠ q in 𝓝 s, A.adaptedField L (0,v) (m.map q) =
      mfderiv Iₛ Iₘ m.map q (AtlasChart.field A.u v q) := by
  filter_upwards [A.open_domain.mem_nhds hs] with q hq
  exact A.spatial_field_slice L q hq v

omit [CompleteSpace X] [FiniteDimensional ℝ X] in
theorem adapted_smooth (z : M) (hz : z ∈ (A.ambientChart L).source) (v : ℝ × X) :
    ContMDiffAt Iₘ (𝓘(ℝ,V)).tangent ∞ (fun q => TotalSpace.mk' V q (A.adaptedField L v q)) z :=
  AtlasChart.field_smooth _ (A.ambientChart_atlas L) _ hz

/-- The normal-extension expression is independent of which genuine
Gaussian patch supplies the extension. -/
theorem normalDerivativeForm_eq (B : GaussianPatch m D)
    (hmet : G.toPseudoRiemannianMetric.Compatible D)
    (s : S) (ha : s ∈ A.domain) (hb : s ∈ B.domain) :
    m.normalDerivativeForm D (A.adaptedField L (1,0)) s =
      m.normalDerivativeForm D (B.adaptedField L (1,0)) s := by
  ext u v
  let w := mfderiv Iₛ Iₛ A.u s v
  let W := AtlasChart.field A.u w
  let Y := A.adaptedField L (0,w)
  have fw : W s = v := by
    apply (AtlasChart.deriv_invertible A.u A.u_atlas ha.1).injective
    exact AtlasChart.push_field A.u A.u_atlas w ha.1
  have dy : MDiffAt (T% Y) (m.map s) :=
    (A.adapted_smooth L (m.map s) (A.ambientChart_point L s ha) (0,w)).mdifferentiableAt (by simp)
  have hhA := m.normalDerivativeForm_spec D hmet s u W
    (A.adaptedField L (1,0)) Y
    ((A.adapted_smooth L (m.map s) (A.ambientChart_point L s ha) (1,0)).mdifferentiableAt (by simp))
    dy (A.normal_germ L s ha) (A.spatial_germ L s ha w)
  have hhB := m.normalDerivativeForm_spec D hmet s u W
    (B.adaptedField L (1,0)) Y
    ((B.adapted_smooth L (m.map s) (B.ambientChart_point L s hb) (1,0)).mdifferentiableAt (by simp))
    dy (B.normal_germ L s hb) (A.spatial_germ L s ha w)
  rw [fw] at hhA hhB
  exact hhA.trans hhB.symm

/-- Symmetry of the evaluated second form is actual ambient torsion-freeness
on two commuting coordinate fields. -/
theorem normalDerivativeForm_symmetric (hmet : G.toPseudoRiemannianMetric.Compatible D)
    (htor : D.torsion = 0) (s : S) (hs : s ∈ A.domain) (u v : TangentSpace Iₛ s) :
    m.normalDerivativeForm D (A.adaptedField L (1,0)) s u v =
      m.normalDerivativeForm D (A.adaptedField L (1,0)) s v u := by
  let a := mfderiv Iₛ Iₛ A.u s u
  let b := mfderiv Iₛ Iₛ A.u s v
  let Y := A.adaptedField L (0,a)
  let Z := A.adaptedField L (0,b)
  have ap := A.ambientChart_point L s hs
  have dN := (A.adapted_smooth L (m.map s) ap (1,0)).mdifferentiableAt (by simp)
  have dY : MDiffAt (T% Y) (m.map s) := (A.adapted_smooth L _ ap (0,a)).mdifferentiableAt (by simp)
  have dZ : MDiffAt (T% Z) (m.map s) := (A.adapted_smooth L _ ap (0,b)).mdifferentiableAt (by simp)
  have fa : AtlasChart.field A.u a s = u :=
    (AtlasChart.deriv_invertible A.u A.u_atlas hs.1).injective (AtlasChart.push_field A.u A.u_atlas a hs.1)
  have fb : AtlasChart.field A.u b s = v :=
    (AtlasChart.deriv_invertible A.u A.u_atlas hs.1).injective (AtlasChart.push_field A.u A.u_atlas b hs.1)
  have e₁ := m.normalDerivativeForm_spec D hmet s u (AtlasChart.field A.u b)
    (A.adaptedField L (1,0)) Z dN dZ (A.normal_germ L s hs) (A.spatial_germ L s hs b)
  have e₂ := m.normalDerivativeForm_spec D hmet s v (AtlasChart.field A.u a)
    (A.adaptedField L (1,0)) Y dN dY (A.normal_germ L s hs) (A.spatial_germ L s hs a)
  rw [fa] at e₂
  rw [fb] at e₁
  have ey : Y (m.map s) = mfderiv Iₛ Iₘ m.map s u :=
    (A.spatial_field_slice L s hs a).trans (congrArg (mfderiv Iₛ Iₘ m.map s) fa)
  have ez : Z (m.map s) = mfderiv Iₛ Iₘ m.map s v :=
    (A.spatial_field_slice L s hs b).trans (congrArg (mfderiv Iₛ Iₘ m.map s) fb)
  rw [← ey] at e₁
  rw [← ez] at e₂
  have tor := D.torsion_eq_zero_iff.mp htor dY dZ
  have bracket : VectorField.mlieBracket Iₘ Y Z (m.map s) = 0 :=
    AtlasChart.field_bracket _ (A.ambientChart_atlas L) _ _ ap
  rw [bracket,sub_eq_zero] at tor
  exact e₁.trans ((congrArg (G.form (m.map s) (m.normal s)) tor).trans e₂.symm)

end GaussianPatch
end SpacelikeMarking
end TruthMines.Core.Geometry.Lorentzian
