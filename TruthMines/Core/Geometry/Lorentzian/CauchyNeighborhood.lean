module

public import TruthMines.Core.Geometry.Lorentzian.SpacelikeCausalChart
public import TruthMines.Core.Geometry.Lorentzian.NeighborhoodGluing
public import TruthMines.Core.Geometry.Lorentzian.OrientedSide

/-!
# Small Cauchy neighborhoods of embedded spacelike hypersurfaces

We construct local product diamonds of arbitrary size from the metric,
the time orientation and the marking. Parameterized timelike curves are
the actual native curves on the manifold, not a prescribed flow family.
-/
@[expose] public section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian
noncomputable section
set_option autoImplicit false
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  {S M : Type*} [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  {G : LorentzianMetric 𝓘(ℝ,V) M}
local notation "Iₛ" => 𝓘(ℝ,X)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Iₚ" => 𝓘(ℝ,ℝ × X)

/-- A constructed coordinate diamond, including the local Cauchy theorem and
coorientation needed when comparing it to neighboring diamonds. -/
structure SpacelikeMarking.CausalPatch (m : SpacelikeMarking G X S) (T : TimeOrientation G) where
  domain : Set M
  chart : OpenPartialHomeomorph M (ℝ × X)
  open_domain : IsOpen domain
  preconnected : IsPreconnected domain
  inside : domain ⊆ chart.source
  smooth : ContMDiffOn Iₘ Iₚ ∞ (chart : M → ℝ × X) chart.source
  inverse : ContMDiffOn Iₚ Iₘ ∞ (chart.symm : ℝ × X → M) chart.target
  locus : ∀ x ∈ domain, x ∈ range m.map ↔ (chart x).1 = 0
  normal : ∀ s, m.map s ∈ domain →
    mfderiv Iₚ Iₘ chart.symm (chart (m.map s)) ((1:ℝ),(0:X)) = m.normal s
  increasing : ∀ x ∈ domain, ∀ w : TangentSpace Iₘ x,
    G.form x w w < 0 → G.form x (T.field x) w < 0 → 0 < (mfderiv Iₘ Iₚ chart x w).1
  cauchy : T.IsCauchyOn (range m.map ∩ domain) domain

/-- Bär–Ginoux–Pfäffle, Appendix A, Lemma A.5.6 (smooth timelike Cauchy
convention): every point of any genuinely embedded spacelike hypersurface
admits arbitrarily small open neighborhoods where the actual section is
Cauchy. No causality, global hyperbolicity, adapted chart or uniform speed
bound is assumed of the ambient spacetime. -/
theorem SpacelikeMarking.exists_causalPatch (m : SpacelikeMarking G X S) (T : TimeOrientation G)
    (dim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    (orient : ∀ s : S, G.form (m.map s) (T.field (m.map s)) (m.normal s) < 0)
    (p : S) {P : Set M} (op : IsOpen P) (hp : m.map p ∈ P) :
    ∃ B : m.CausalPatch T, m.map p ∈ B.domain ∧ B.domain ⊆ P := by
  let u := chartAt X p
  have hu : u ∈ IsManifold.maximalAtlas Iₛ ∞ S := IsManifold.chart_mem_maximalAtlas p
  have pu : p ∈ u.source := mem_chart_source X p
  obtain ⟨e,D,dp,h⟩ := m.exists_normalCoordinatesOn dim u hu pu
  obtain ⟨O,oO,pO,_,mark,norm⟩ := h.marked_patch pu dp
  obtain ⟨U,oU,pU,ut,c,hc,vel⟩ := h.cone_near T orient dp
  let z : ℝ × X := (0,u p)
  have ez : z ∈ e.target := (h.slice _ dp).2.1
  have ep : e.symm z = m.map p := ((h.slice _ dp).2.2.1).trans (congrArg m.map (u.left_inv pu))
  let B := U ∩ (e.target ∩ e.symm ⁻¹' (O ∩ P))
  have ob : IsOpen B := oU.inter (e.symm.continuousOn.isOpen_inter_preimage e.open_target (oO.inter op))
  have bz : z ∈ B := ⟨pU,ez,by change e.symm z ∈ O ∩ P; rw [ep]; exact ⟨pO,hp⟩⟩
  obtain ⟨r,hr,small⟩ := CausalDiamond.region_basis (u p) c hc (ob.mem_nhds bz)
  let Dm := CausalDiamond.region (u p) c r
  let W := e.source ∩ e ⁻¹' Dm
  have wsub {x : M} (hx : x ∈ W) : x ∈ O ∩ P := by
    have inv : e.symm (e x) ∈ O ∩ P := (small hx.2).2.2
    rwa [e.left_inv hx.1] at inv
  have cd : T.IsCauchyOn (W ∩ {x | (e x).1 = 0}) W :=
    T.isCauchyOn_chart_diamond e h.smooth (u p) c r (fun _ hv => ut (small hv).1)
      (fun x hx w tv fv => vel x hx.1 (small hx.2).1 w tv fv)
  have zero : W ∩ {x | (e x).1 = 0} = range m.map ∩ W := by
    ext x
    exact ⟨fun q => ⟨(mark x (wsub q.1).1).2 q.2,q.1⟩,
      fun q => ⟨q.2,(mark x (wsub q.2).1).1 q.1⟩⟩
  have pre : IsPreconnected W := by
    have sub : Dm ⊆ e.target := fun _ hv => ut (small hv).1
    have eq : e.symm '' Dm = W := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨e.map_target (sub hz),by change e (e.symm z) ∈ Dm; rwa [e.right_inv (sub hz)]⟩
      · intro hx
        exact ⟨e x,hx.2,e.left_inv hx.1⟩
    exact eq ▸ (CausalDiamond.convex_region (u p) c r hc.le).isPreconnected.image e.symm
      (e.symm.continuousOn.mono sub)
  refine ⟨⟨W,e,e.continuousOn.isOpen_inter_preimage e.open_source (CausalDiamond.isOpen_region _ _ _),
    pre,fun _ hx => hx.1,h.smooth,h.inverse,fun x hx => mark x (wsub hx).1,
    fun s hs => (norm s (wsub hs).1).2,
    fun x hx v vt vf => (vel x hx.1 (small hx.2).1 v vt vf).1,zero ▸ cd⟩,?_,fun _ hx => (wsub hx).2⟩
  have center : z ∈ Dm := by
    change ‖u p - u p‖ + c * |(0 : ℝ)| < r
    simpa using hr
  have es : e (m.map p) = z := by rw [← ep,e.right_inv ez]
  refine ⟨ep ▸ e.map_target ez,?_⟩
  change e (m.map p) ∈ Dm
  rwa [es]

end
end TruthMines.Core.Geometry.Lorentzian
