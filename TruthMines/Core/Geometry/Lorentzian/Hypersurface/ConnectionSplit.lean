module

public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.InitialForms

/-! # Gauss-Weingarten connection equations

The spatial projection of the ambient Levi-Civita derivative is the
native induced Levi-Civita derivative. Its normal coefficient and the
tangential derivative of the unit normal are precisely the signed
second fundamental form and its raised-index endomorphism.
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
local notation "ConnS" => CovariantDerivative Iₛ X (TangentSpace Iₛ : S → Type _)
local notation "Conn" => CovariantDerivative Iₘ V (TangentSpace Iₘ : M → Type _)

namespace SpacelikeMarking
variable (m : SpacelikeMarking G X S)

/-- The native shape endomorphism is obtained by raising the actual signed
second form using the actual positive induced metric. -/
def shape (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ)
    (s : S) (u : TangentSpace Iₛ s) : TangentSpace Iₛ s :=
  (m.inducedMetric.form s).inverse (K s u)

omit [CompleteSpace V] [FiniteDimensional ℝ V] in
theorem shape_pair (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ)
    (s : S) (u v : TangentSpace Iₛ s) : m.inducedMetric.form s (m.shape K s u) v = K s u v := by
  exact congrArg (fun L : TangentSpace Iₛ s →L[ℝ] ℝ => L v)
    ((m.inducedMetric.form_isInvertible s).self_apply_inverse (K s u))

namespace GaussianPatch
variable {m : SpacelikeMarking G X S}
  {D : CovariantDerivative 𝓘(ℝ,V) V (TangentSpace 𝓘(ℝ,V) : M → Type _)}
  (A : GaussianPatch m D) (L : (ℝ × X) ≃L[ℝ] V)

/-- The actual ambient symbol in the product model of the Gaussian chart. -/
def productSymbol (p : M) (v w : ℝ × X) : ℝ × X :=
  L.symm (AtlasChart.connectionSymbol (Module.finBasis ℝ V) (A.ambientChart L) D p (L v) (L w))

omit [CompleteSpace X] [FiniteDimensional ℝ X] in
theorem productSymbol_field (p : M) (hp : p ∈ (A.ambientChart L).source) (v w : ℝ × X) :
    A.adaptedField L (A.productSymbol L p v w) p =
      D (A.adaptedField L v) p (A.adaptedField L w p) := by
  unfold adaptedField productSymbol
  rw [L.apply_symm_apply]
  apply (AtlasChart.deriv_invertible _ (A.ambientChart_atlas L) hp).injective
  rw [AtlasChart.push_field _ (A.ambientChart_atlas L) _ hp]
  exact AtlasChart.connectionSymbol_apply (Module.finBasis ℝ V) _ (A.ambientChart_atlas L) D hp (L v) (L w)

/-- Full metric pairing in the genuine adapted frame at the marking. -/
theorem initial_pair (s : S) (hs : s ∈ A.domain) (v w : ℝ × X) :
    G.form (m.map s) (A.adaptedField L v (m.map s)) (A.adaptedField L w (m.map s)) =
      -(v.1*w.1) + m.inducedMetric.form s (AtlasChart.field A.u v.2 s) (AtlasChart.field A.u w.2 s) := by
  let z : ℝ × X := (0,A.u s)
  have hz : z ∈ A.e.target := (A.adapted.slice _ hs.2).2.1
  have mark : A.e.symm z = m.map s := by exact A.slice s hs
  have sp := A.adapted_pair L z hz (0,v.2) (0,w.2)
  have all := A.adapted_pair L z hz v w
  rw [mark] at sp all
  rw [A.spatial_field_slice L s hs,A.spatial_field_slice L s hs] at sp
  change m.inducedMetric.form s (AtlasChart.field A.u v.2 s) (AtlasChart.field A.u w.2 s) =
    -((0:ℝ)*0) + G.productSliceMetric A.e z v.2 w.2 at sp
  simp only [zero_mul,neg_zero,zero_add] at sp
  rw [← sp] at all
  exact all

omit [CompleteSpace X] [FiniteDimensional ℝ X] [CompleteSpace V] [FiniteDimensional ℝ V] in
private theorem field_zero (s : S) : AtlasChart.field A.u 0 s = 0 := by
  change (mfderiv Iₛ Iₛ A.u s).inverse 0 = 0
  exact map_zero _

/-- Differentiating a metric pairing in a tangential frame direction
commutes with restriction to the genuine marked hypersurface. -/
theorem tangential_metricRate (s : S) (hs : s ∈ A.domain) (a b c : X) :
    G.toPseudoRiemannianMetric.metricRate (A.adaptedField L (0,a)) (A.adaptedField L (0,b))
        (A.adaptedField L (0,c)) (m.map s) =
      m.inducedMetric.metricRate (AtlasChart.field A.u a) (AtlasChart.field A.u b)
        (AtlasChart.field A.u c) s := by
  let U := AtlasChart.field A.u a
  let Y := A.adaptedField L (0,b)
  let Z := A.adaptedField L (0,c)
  let g := G.toPseudoRiemannianMetric
  let h := m.inducedMetric
  have eq : g.pairField Y Z ∘ m.map =ᶠ[𝓝 s]
      h.pairField (AtlasChart.field A.u b) (AtlasChart.field A.u c) := by
    filter_upwards [A.spatial_germ L s hs b,A.spatial_germ L s hs c] with q qb qc
    change G.form (m.map q) (A.adaptedField L (0,b) (m.map q)) (A.adaptedField L (0,c) (m.map q)) = _
    rw [qb,qc]
    rfl
  have ap := A.ambientChart_point L s hs
  have ch := mvfderiv_comp_apply (g := g.pairField Y Z) (f := m.map) s
    (g.pairField_mdifferentiableAt _ _ _
      ((A.adapted_smooth L _ ap (0,b)).mdifferentiableAt (by simp))
      ((A.adapted_smooth L _ ap (0,c)).mdifferentiableAt (by simp)))
    (m.embedded.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) (U s)
  unfold PseudoRiemannianMetric.metricRate
  rw [A.spatial_field_slice L s hs a]
  calc
    _ = mvfderiv Iₛ (g.pairField Y Z ∘ m.map) s (U s) := ch.symm
    _ = _ := by unfold mvfderiv; rw [eq.mfderiv_eq (I := Iₛ) (I' := 𝓘(ℝ,ℝ))]; rfl

variable (K : ∀ s : S, TangentSpace 𝓘(ℝ,X) s →L[ℝ] TangentSpace 𝓘(ℝ,X) s →L[ℝ] ℝ)
  (C : CovariantDerivative 𝓘(ℝ,X) X (TangentSpace 𝓘(ℝ,X) : S → Type _))

/-- Gauss' equation for the native first covariant derivatives, including
the normal component: the spatial component is the actual Levi-Civita
symbol of the induced metric. -/
theorem spatial_symbol_split
    (hmet : G.toPseudoRiemannianMetric.Compatible D) (htor : D.torsion = 0)
    (smet : m.inducedMetric.Compatible C) (stor : C.torsion = 0)
    (hK : m.HasSecondForm K) (s : S) (hs : s ∈ A.domain) (v w : X) :
    A.productSymbol L (m.map s) (0,v) (0,w) =
      (-K s (AtlasChart.field A.u w s) (AtlasChart.field A.u v s),
        AtlasChart.connectionSymbol (Module.finBasis ℝ X) A.u C s v w) := by
  let a := A.productSymbol L (m.map s) (0,v) (0,w)
  let b := AtlasChart.connectionSymbol (Module.finBasis ℝ X) A.u C s v w
  have ap := A.ambientChart_point L s hs
  have hn := hK D hmet htor s (AtlasChart.field A.u w s) (AtlasChart.field A.u v)
    (A.adaptedField L (0,v)) (AtlasChart.field_smooth A.u A.u_atlas v hs.1)
    (A.adapted_smooth L _ ap (0,v)) (A.spatial_germ L s hs v)
  rw [← A.normal_field_slice L s hs,← A.spatial_field_slice L s hs w,
    ← A.productSymbol_field L _ ap (0,v) (0,w)] at hn
  change G.form (m.map s) (A.adaptedField L (1,0) (m.map s)) (A.adaptedField L a (m.map s)) = _ at hn
  rw [A.initial_pair L s hs,A.field_zero] at hn
  have first : a.1 = -K s (AtlasChart.field A.u w s) (AtlasChart.field A.u v s) := by
    simp only [one_mul,map_zero,zero_apply,add_zero] at hn
    linarith
  have sp (k : X) : m.inducedMetric.form s (AtlasChart.field A.u a.2 s) (AtlasChart.field A.u k s) =
      m.inducedMetric.form s (AtlasChart.field A.u b s) (AtlasChart.field A.u k s) := by
    have amb := AtlasChart.koszul _ (A.ambientChart_atlas L) G.toPseudoRiemannianMetric D hmet htor ap
      (L (0,w)) (L (0,v)) (L (0,k))
    have spa := AtlasChart.koszul A.u A.u_atlas m.inducedMetric C smet stor hs.1 w v k
    change 2 * G.form (m.map s)
      (D (A.adaptedField L (0,v)) (m.map s) (A.adaptedField L (0,w) (m.map s)))
      (A.adaptedField L (0,k) (m.map s)) = _ at amb
    rw [← A.productSymbol_field L _ ap (0,v) (0,w)] at amb
    change 2 * G.form (m.map s) (A.adaptedField L a (m.map s))
      (A.adaptedField L (0,k) (m.map s)) =
      G.toPseudoRiemannianMetric.metricRate (A.adaptedField L (0,w)) (A.adaptedField L (0,v)) (A.adaptedField L (0,k)) (m.map s) +
      G.toPseudoRiemannianMetric.metricRate (A.adaptedField L (0,v)) (A.adaptedField L (0,k)) (A.adaptedField L (0,w)) (m.map s) -
      G.toPseudoRiemannianMetric.metricRate (A.adaptedField L (0,k)) (A.adaptedField L (0,w)) (A.adaptedField L (0,v)) (m.map s) at amb
    rw [A.initial_pair L s hs,A.tangential_metricRate L s hs,A.tangential_metricRate L s hs,A.tangential_metricRate L s hs] at amb
    have fieldB : AtlasChart.field A.u b s = C (AtlasChart.field A.u v) s (AtlasChart.field A.u w s) := by
      apply (AtlasChart.deriv_invertible A.u A.u_atlas hs.1).injective
      rw [AtlasChart.push_field A.u A.u_atlas b hs.1]
      exact AtlasChart.connectionSymbol_apply (Module.finBasis ℝ X) A.u A.u_atlas C hs.1 v w
    rw [← fieldB] at spa
    change 2 * m.inducedMetric.form s (AtlasChart.field A.u b s) (AtlasChart.field A.u k s) = _ at spa
    simp only [mul_zero,neg_zero,zero_add] at amb
    linarith
  have he : AtlasChart.field A.u a.2 s = AtlasChart.field A.u b s := by
    apply m.inducedMetric.eq_of_form_eq (x := s)
    intro k
    have heq : AtlasChart.field A.u (mfderiv Iₛ Iₛ A.u s k) s = k :=
      (AtlasChart.deriv_invertible A.u A.u_atlas hs.1).injective (AtlasChart.push_field A.u A.u_atlas _ hs.1)
    rw [← heq]
    exact sp _
  have second : a.2 = b :=
    (AtlasChart.push_field A.u A.u_atlas a.2 hs.1).symm.trans
      ((congrArg (mfderiv Iₛ Iₛ A.u s) he).trans (AtlasChart.push_field A.u A.u_atlas b hs.1))
  exact Prod.ext first second

/-- Weingarten equation: the covariant derivative of the unit normal in a
tangent direction is tangential and is minus the true raised-index second
fundamental form. -/
theorem normal_symbol_split
    (hmet : G.toPseudoRiemannianMetric.Compatible D)
    (s : S) (hs : s ∈ A.domain)
    (eqK : K s = m.normalDerivativeForm D (A.adaptedField L (1,0)) s) (w : X) :
    A.productSymbol L (m.map s) (1,0) (0,w) =
      (0,-mfderiv Iₛ Iₛ A.u s (m.shape K s (AtlasChart.field A.u w s))) := by
  let a := A.productSymbol L (m.map s) (1,0) (0,w)
  let N := A.adaptedField L (1,0)
  let Y := A.adaptedField L (0,w)
  let g := G.toPseudoRiemannianMetric
  have ap := A.ambientChart_point L s hs
  have nd : MDiffAt (T% N) (m.map s) :=
    (A.adapted_smooth L _ ap (1,0)).mdifferentiableAt (by simp)
  have eqN : g.pairField N N ∘ m.map =ᶠ[𝓝 s] (fun _ => (-1:ℝ)) := by
    filter_upwards [A.normal_germ L s hs] with q nq
    change G.form (m.map q) (A.adaptedField L (1,0) (m.map q)) (A.adaptedField L (1,0) (m.map q)) = -1
    rw [nq]
    exact m.unit q
  have dz : mvfderiv Iₛ (g.pairField N N ∘ m.map) s (AtlasChart.field A.u w s) = 0 := by
    unfold mvfderiv
    rw [eqN.mfderiv_eq (I := Iₛ) (I' := 𝓘(ℝ,ℝ))]
    simp
  have chain := mvfderiv_comp_apply (g := g.pairField N N) (f := m.map) s
    (g.pairField_mdifferentiableAt _ _ _ nd nd)
    (m.embedded.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) (AtlasChart.field A.u w s)
  rw [dz] at chain
  change 0 = mfderiv Iₘ 𝓘(ℝ,ℝ) (g.pairField N N) (m.map s)
    (mfderiv Iₛ Iₘ m.map s (AtlasChart.field A.u w s)) at chain
  rw [hmet (m.map s) N N nd nd,← A.spatial_field_slice L s hs w,
    ← A.productSymbol_field L _ ap (1,0) (0,w)] at chain
  change 0 = G.form (m.map s) (A.adaptedField L a (m.map s)) (A.adaptedField L (1,0) (m.map s)) +
    G.form (m.map s) (A.adaptedField L a (m.map s)) (A.adaptedField L (1,0) (m.map s)) at chain
  rw [A.initial_pair L s hs,A.field_zero] at chain
  have first : a.1 = 0 := by simp only [mul_one,map_zero] at chain; linarith
  have sp (k : X) :
      m.inducedMetric.form s (AtlasChart.field A.u a.2 s) (AtlasChart.field A.u k s) =
      -K s (AtlasChart.field A.u w s) (AtlasChart.field A.u k s) := by
    have hh := congrArg (fun B : TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ =>
      B (AtlasChart.field A.u w s) (AtlasChart.field A.u k s)) eqK
    change K s (AtlasChart.field A.u w s) (AtlasChart.field A.u k s) =
      -G.form (m.map s) (D N (m.map s) (mfderiv Iₛ Iₘ m.map s (AtlasChart.field A.u w s)))
        (mfderiv Iₛ Iₘ m.map s (AtlasChart.field A.u k s)) at hh
    rw [← A.spatial_field_slice L s hs w,← A.spatial_field_slice L s hs k,
      ← A.productSymbol_field L _ ap (1,0) (0,w)] at hh
    change _ = -G.form (m.map s) (A.adaptedField L a (m.map s)) (A.adaptedField L (0,k) (m.map s)) at hh
    rw [A.initial_pair L s hs] at hh
    simp only [mul_zero,neg_zero,zero_add] at hh
    linarith
  have he : AtlasChart.field A.u a.2 s = -m.shape K s (AtlasChart.field A.u w s) := by
    apply m.inducedMetric.eq_of_form_eq (x := s)
    intro k
    have heq : AtlasChart.field A.u (mfderiv Iₛ Iₛ A.u s k) s = k :=
      (AtlasChart.deriv_invertible A.u A.u_atlas hs.1).injective (AtlasChart.push_field A.u A.u_atlas _ hs.1)
    calc
      _ = -K s (AtlasChart.field A.u w s) k := (congrArg (fun x => m.inducedMetric.form s (AtlasChart.field A.u a.2 s) x) heq).symm.trans
        ((sp (mfderiv Iₛ Iₛ A.u s k)).trans (congrArg (fun x => -K s (AtlasChart.field A.u w s) x) heq))
      _ = _ := by rw [map_neg,neg_apply,m.shape_pair K]
  have second : a.2 = -mfderiv Iₛ Iₛ A.u s (m.shape K s (AtlasChart.field A.u w s)) := by
    rw [← AtlasChart.push_field A.u A.u_atlas a.2 hs.1,he,map_neg]
  exact Prod.ext first second

end GaussianPatch
end SpacelikeMarking
end TruthMines.Core.Geometry.Lorentzian
