module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.Converse
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The complex structures on the actual quotients

A change of local lifts of a quotient chart is locally translation by a
lattice vector. We use this to give Mathlib's analytic manifold structure
on the actual quotient and certify that the Riemann period normalization
and its inverse are analytic.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open scoped Manifold Topology ContDiff
open Set Filter

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {L : Submodule ℤ V} [DiscreteTopology L]

omit [NormedSpace ℂ V] in
/-- Two continuous maps whose difference lies in a discrete lattice locally differ by a
constant lattice vector. -/
public theorem eventually_eq_add_of_lattice_displacement {W : Type*} [TopologicalSpace W]
    {s : Set W} (hs : IsOpen s) {f g : W → V}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hL : ∀ x ∈ s, f x - g x ∈ L) {x : W} (hx : x ∈ s) :
    f =ᶠ[𝓝 x] fun y => g y + (f x - g x) := by
  let δ : s → L := fun y => ⟨f y - g y, hL y y.property⟩
  have hδ : Continuous δ :=
    (hf.domRestrict.sub hg.domRestrict).subtype_mk _
  let U : Set s := δ ⁻¹' {δ ⟨x, hx⟩}
  have hU : IsOpen U := (isOpen_discrete _).preimage hδ
  have hU' : IsOpen (Subtype.val '' U : Set W) := hs.isOpenMap_subtype_val _ hU
  have hxU : x ∈ (Subtype.val '' U : Set W) := ⟨⟨x, hx⟩, rfl, rfl⟩
  filter_upwards [hU'.mem_nhds hxU] with y hy
  obtain ⟨y',hy',rfl⟩ := hy
  have hd : f (y' : W) - g (y' : W) = f x - g x := congrArg Subtype.val hy'
  rw [← hd, add_sub_cancel]

omit [NormedSpace ℂ V] in
private theorem contDiffOn_of_lattice_displacement {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 V] {r : ℕ∞ω} {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {s : Set W} (hs : IsOpen s) {f g : W → V}
    (hf : ContinuousOn f s) (hg : ContDiffOn 𝕜 r g s)
    (hL : ∀ x ∈ s, f x - g x ∈ L) : ContDiffOn 𝕜 r f s := by
  intro x hx
  have heq := eventually_eq_add_of_lattice_displacement hs hf hg.continuousOn hL hx
  have h : ContDiffWithinAt 𝕜 r (fun y : W => g y + (f x - g x)) s x :=
    (hg x hx).add contDiffWithinAt_const
  exact h.congr_of_eventuallyEq_of_mem (heq.filter_mono nhdsWithin_le_nhds) hx

omit [NormedSpace ℂ V] in
private theorem chart_transition (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 V] (r : ℕ∞ω)
    (e f : OpenPartialHomeomorph (ComplexTorus L) V)
    (he : (e.symm : V → ComplexTorus L) = QuotientAddGroup.mk)
    (hf : (f.symm : V → ComplexTorus L) = QuotientAddGroup.mk) :
    ContDiffOn 𝕜 r (e.symm.trans f) (e.symm.trans f).source := by
  let p := QuotientAddGroup.mk' L.toAddSubgroup
  have hr (x : V) (hx : x ∈ (e.symm.trans f).source) :
      p ((e.symm.trans f) x) = p x := by
    have hx' : e.symm x ∈ f.source := hx.2
    change QuotientAddGroup.mk (s := L.toAddSubgroup) (f (e.symm x)) = QuotientAddGroup.mk x
    rw [← congrFun he x, ← congrFun hf (f (e.symm x)), f.left_inv hx']
  apply contDiffOn_of_lattice_displacement (L := L)
    (e.symm.trans f).open_source (e.symm.trans f).continuousOn (g := id) contDiff_id.contDiffOn
  intro x hx
  change ((e.symm.trans f) x - x) ∈ L.toAddSubgroup
  apply (QuotientAddGroup.eq_zero_iff _).1
  show p ((e.symm.trans f) x - x) = 0
  rw [map_sub, hr x hx, sub_self]

omit [NormedSpace ℂ V] in
private theorem torus_atlas_inverse (L : Submodule ℤ V) [DiscreteTopology L] :
    let charts := torusChartedSpace L
    ∀ (e : OpenPartialHomeomorph (ComplexTorus L) V),
      e ∈ @atlas V _ (ComplexTorus L) _ charts →
      (e.symm : V → ComplexTorus L) = QuotientAddGroup.mk := by
  let _ := torusChartedSpace L
  let p : V → ComplexTorus L := QuotientAddGroup.mk
  let hf : IsLocalHomeomorph p := (torus_projection_covering L).isLocalHomeomorph
  let lift : ComplexTorus L → V := Quotient.mk_surjective.hasRightInverse.choose
  dsimp only
  intro e he
  change ∃ q : ComplexTorus L, (hf.localInverseAt (lift q)).trans (chartAt V (lift q)) = e at he
  obtain ⟨q,rfl⟩ := he
  rw [chartAt_self_eq, OpenPartialHomeomorph.trans_refl]
  exact hf.localInverseAt_symm (lift q)

omit [NormedSpace ℂ V] in
/-- Every chosen local lift in the covering atlas has the quotient projection as inverse. -/
public theorem torus_chartAt_symm (L : Submodule ℤ V) [DiscreteTopology L] (q : ComplexTorus L) :
    let _ := torusChartedSpace L
    ((chartAt V q).symm : V → ComplexTorus L) = QuotientAddGroup.mk := by
  let _ := torusChartedSpace L
  exact torus_atlas_inverse L _ (chart_mem_atlas V q)

omit [NormedSpace ℂ V] in
private theorem torus_isManifold_of_scalar (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 V] (r : ℕ∞ω) (L : Submodule ℤ V) [DiscreteTopology L] :
    let charts := torusChartedSpace L
    @IsManifold 𝕜 _ V _ _ V _ 𝓘(𝕜, V) r (ComplexTorus L) _ charts := by
  let _ := torusChartedSpace L
  apply isManifold_of_contDiffOn
  intro e f he hf'
  have h := chart_transition 𝕜 r e f (torus_atlas_inverse L e he) (torus_atlas_inverse L f hf')
  simpa [Function.comp_def, ModelWithCorners.Boundaryless.range_eq_univ] using h

/-- Every change of charts on the actual quotient is locally translation by a lattice vector. -/
public theorem torus_isManifold (L : Submodule ℤ V) [DiscreteTopology L] :
    let charts := torusChartedSpace L
    @IsManifold ℂ _ V _ _ V _ 𝓘(ℂ, V) ω (ComplexTorus L) _ charts :=
  torus_isManifold_of_scalar ℂ ω L

omit [NormedSpace ℂ V] in
/-- The same covering atlas supplies the underlying real smooth manifold. -/
public theorem torus_isRealManifold [NormedSpace ℝ V] (L : Submodule ℤ V) [DiscreteTopology L] :
    let charts := torusChartedSpace L
    @IsManifold ℝ _ V _ _ V _ 𝓘(ℝ, V) ∞ (ComplexTorus L) _ charts :=
  torus_isManifold_of_scalar ℝ ∞ L

omit [NormedSpace ℂ V] in
private theorem chart_projection_displacement (L : Submodule ℤ V) [DiscreteTopology L]
    (q : ComplexTorus L) (x : V) :
    let _ := torusChartedSpace L
    QuotientAddGroup.mk x ∈ (chartAt V q).source →
      chartAt V q (QuotientAddGroup.mk x) - x ∈ L := by
  let _ := torusChartedSpace L
  let p := QuotientAddGroup.mk' L.toAddSubgroup
  dsimp only
  intro hx
  change chartAt V q (p x) - x ∈ L.toAddSubgroup
  apply (QuotientAddGroup.eq_zero_iff _).1
  show p (chartAt V q (p x) - x) = 0
  rw [map_sub, sub_eq_zero]
  exact (congrFun (torus_chartAt_symm L q) _).symm.trans ((chartAt V q).left_inv hx)

omit [NormedSpace ℂ V] in
private theorem torus_projection_contMDiff (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 V] (r : ℕ∞ω) (L : Submodule ℤ V) [DiscreteTopology L] :
    let _ := torusChartedSpace L
    ContMDiff 𝓘(𝕜, V) 𝓘(𝕜, V) r (QuotientAddGroup.mk (s := L.toAddSubgroup)) := by
  let _ := torusChartedSpace L
  let _ := torus_isManifold_of_scalar 𝕜 r L
  let p := QuotientAddGroup.mk' L.toAddSubgroup
  have hp : Continuous p := QuotientAddGroup.continuous_mk
  apply contMDiff_iff_target.2
  refine ⟨hp, ?_⟩
  intro y
  let e := chartAt V y
  let U := p ⁻¹' e.source
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl]
  rw [contMDiffOn_iff_contDiffOn]
  change ContDiffOn 𝕜 r (e ∘ p) U
  have hU : IsOpen U := e.open_source.preimage hp
  apply contDiffOn_of_lattice_displacement (L := L) hU
    (e.continuousOn.comp hp.continuousOn (fun _ hx => hx)) contDiff_id.contDiffOn
  exact fun x hx => chart_projection_displacement L y x hx

/-- The covering projection of a discrete complex lattice quotient is analytic. -/
public theorem torus_projection_analytic (L : Submodule ℤ V) [DiscreteTopology L] :
    let _ := torusChartedSpace L
    ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, V) ω (QuotientAddGroup.mk (s := L.toAddSubgroup)) :=
  torus_projection_contMDiff ℂ ω L

omit [NormedSpace ℂ V] in
/-- The covering projection is smooth for the very same atlas over the real scalars. -/
public theorem torus_projection_smooth [NormedSpace ℝ V] (L : Submodule ℤ V) [DiscreteTopology L] :
    let _ := torusChartedSpace L
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (QuotientAddGroup.mk (s := L.toAddSubgroup)) :=
  torus_projection_contMDiff ℝ ∞ L

omit [NormedSpace ℂ V] in
/-- The genuine manifold derivative of the projection is the identity in the tangent
coordinates of this covering atlas. In particular these coordinates are the same at
every possible lift of a point. -/
public theorem torus_mfderiv_projection [NormedSpace ℝ V] (L : Submodule ℤ V)
    [DiscreteTopology L] (x : V) :
    let _ := torusChartedSpace L
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (QuotientAddGroup.mk (s := L.toAddSubgroup)) x =
      ContinuousLinearMap.id ℝ V := by
  let _ := torusChartedSpace L
  let p := QuotientAddGroup.mk' L.toAddSubgroup
  let e := chartAt V (p x)
  let U := p ⁻¹' e.source
  have hp : Continuous p := QuotientAddGroup.continuous_mk
  have hU : IsOpen U := e.open_source.preimage hp
  have hx : x ∈ U := mem_chart_source V (p x)
  have hloc := eventually_eq_add_of_lattice_displacement (L := L) (g := id) hU
    (e.continuousOn.comp hp.continuousOn (fun _ hy => hy)) continuous_id.continuousOn
    (fun y hy => chart_projection_displacement L (p x) y hy) hx
  have hd : HasFDerivAt (e ∘ p) (ContinuousLinearMap.id ℝ V) x := by
    apply ((hasFDerivAt_id x).add_const ((e ∘ p) x - x)).congr_of_eventuallyEq
    simpa only [id_eq] using hloc
  apply HasMFDerivAt.mfderiv
  refine ⟨hp.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, extChartAt,
    OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl,
    ModelWithCorners.Boundaryless.range_eq_univ]
  exact hd.hasFDerivWithinAt

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- A continuous lift of an analytic map along a discrete lattice quotient is analytic. -/
public theorem torus_contDiff_of_continuous_lift {K : Submodule ℤ W} [DiscreteTopology K]
    {h : V → ComplexTorus K} {g : V → W} (hg : Continuous g)
    (hh : let _ := torusChartedSpace K; ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, W) ω h)
    (hlift : ∀ x, QuotientAddGroup.mk (s := K.toAddSubgroup) (g x) = h x) :
    ContDiff ℂ ω g := by
  let _ := torusChartedSpace K
  let _ := torus_isManifold K
  apply contDiff_iff_contDiffAt.2
  intro x
  let e := chartAt W (h x)
  let U := h ⁻¹' e.source
  have hU : IsOpen U := e.open_source.preimage hh.continuous
  have hx : x ∈ U := mem_chart_source W (h x)
  have he := torus_atlas_inverse K e (chart_mem_atlas W (h x))
  have hF := (contMDiff_iff_target.1 hh).2 (h x)
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl] at hF
  rw [contMDiffOn_iff_contDiffOn] at hF
  have hd : ContDiffOn ℂ ω g U := by
    apply contDiffOn_of_lattice_displacement (L := K) hU hg.continuousOn hF
    intro y hy
    let p := QuotientAddGroup.mk' K.toAddSubgroup
    change g y - e (h y) ∈ K.toAddSubgroup
    apply (QuotientAddGroup.eq_zero_iff _).1
    show p (g y - e (h y)) = 0
    rw [map_sub, sub_eq_zero]
    exact (hlift y).trans ((congrFun he _).symm.trans (e.left_inv hy)).symm
  exact hd.contDiffAt (hU.mem_nhds hx)

omit [NormedSpace ℂ V] [NormedSpace ℂ W] in
private theorem torus_contMDiff_of_contDiff_lift (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 V] [NormedSpace 𝕜 W] (r : ℕ∞ω) (L : Submodule ℤ V) (K : Submodule ℤ W)
    [DiscreteTopology L] [DiscreteTopology K]
    (q : ComplexTorus L → ComplexTorus K) (g : V → W) (hg : ContDiff 𝕜 r g)
    (hq : ∀ x, q (QuotientAddGroup.mk x) = QuotientAddGroup.mk (g x)) :
    let _ := torusChartedSpace L
    let _ := torusChartedSpace K
    ContMDiff 𝓘(𝕜, V) 𝓘(𝕜, W) r q := by
  let _ := torusChartedSpace L
  let _ := torusChartedSpace K
  let _ := torus_isManifold_of_scalar 𝕜 r L
  let _ := torus_isManifold_of_scalar 𝕜 r K
  have hqcont : Continuous q := by
    apply (QuotientAddGroup.isQuotientMap_mk L.toAddSubgroup).continuous_iff.2
    have heq : q ∘ QuotientAddGroup.mk = (QuotientAddGroup.mk (s := K.toAddSubgroup)) ∘ g :=
      funext hq
    rw [heq]
    exact QuotientAddGroup.continuous_mk.comp hg.continuous
  apply contMDiff_iff.2
  refine ⟨hqcont, ?_⟩
  intro x y
  let e := chartAt V x
  let e' := chartAt W y
  let s := e.target ∩ e.symm ⁻¹' q ⁻¹' e'.source
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl]
  change ContDiffOn 𝕜 r (e' ∘ q ∘ e.symm) s
  have hs : IsOpen s := e.isOpen_inter_preimage_symm (e'.open_source.preimage hqcont)
  have hcont : ContinuousOn (e' ∘ q ∘ e.symm) s :=
    e'.continuousOn.comp (hqcont.comp_continuousOn (e.symm.continuousOn.mono inter_subset_left))
      (fun _ h => h.2)
  apply contDiffOn_of_lattice_displacement (L := K) hs hcont hg.contDiffOn
  intro z hz
  let p := QuotientAddGroup.mk' K.toAddSubgroup
  change ((e' ∘ q ∘ e.symm) z - g z) ∈ K.toAddSubgroup
  apply (QuotientAddGroup.eq_zero_iff _).1
  show p ((e' ∘ q ∘ e.symm) z - g z) = 0
  rw [map_sub, sub_eq_zero]
  have he := torus_atlas_inverse L e (chart_mem_atlas V x)
  have he' := torus_atlas_inverse K e' (chart_mem_atlas W y)
  change QuotientAddGroup.mk (e' (q (e.symm z))) = QuotientAddGroup.mk (g z)
  calc
    QuotientAddGroup.mk (e' (q (e.symm z))) = q (e.symm z) :=
      (congrFun he' _).symm.trans (e'.left_inv hz.2)
    _ = q (QuotientAddGroup.mk z) := congrArg q (congrFun he z)
    _ = _ := hq z

/-- A map of actual torus quotients induced by an analytic lift is analytic. -/
public theorem torus_contMDiff_of_analytic_lift (L : Submodule ℤ V) (K : Submodule ℤ W)
    [DiscreteTopology L] [DiscreteTopology K]
    (q : ComplexTorus L → ComplexTorus K) (g : V → W) (hg : ContDiff ℂ ω g)
    (hq : ∀ x, q (QuotientAddGroup.mk x) = QuotientAddGroup.mk (g x)) :
    let _ := torusChartedSpace L
    let _ := torusChartedSpace K
    ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, W) ω q :=
  torus_contMDiff_of_contDiff_lift ℂ ω L K q g hg hq

omit [NormedSpace ℂ V] in
/-- Translations of the actual quotient are smooth for its real covering atlas. -/
public theorem torus_rightTranslation_smooth [NormedSpace ℝ V] (L : Submodule ℤ V)
    [DiscreteTopology L] (t : ComplexTorus L) :
    let _ := torusChartedSpace L
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (fun q : ComplexTorus L => q + t) := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective t
  let p := QuotientAddGroup.mk' L.toAddSubgroup
  apply torus_contMDiff_of_contDiff_lift ℝ ∞ L L _ (fun x : V => x + v)
  · exact contDiff_id.add contDiff_const
  · exact fun x => (map_add p x v).symm

omit [NormedSpace ℂ V] in
/-- The manifold derivative of a quotient translation is the identity in
the real tangent coordinates supplied by the covering atlas. -/
public theorem torus_mfderiv_rightTranslation [NormedSpace ℝ V] (L : Submodule ℤ V)
    [DiscreteTopology L] (t q : ComplexTorus L) :
    let _ := torusChartedSpace L
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun y : ComplexTorus L => y + t) q =
      ContinuousLinearMap.id ℝ V := by
  let _ := torusChartedSpace L
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective t
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  let p := QuotientAddGroup.mk' L.toAddSubgroup
  let T := fun y : ComplexTorus L => y + p v
  let A := fun y : V => y + v
  have hp (z : V) : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) p z :=
    (torus_projection_smooth L).mdifferentiableAt (by simp)
  have hT : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) T (p x) :=
    (torus_rightTranslation_smooth L (p v)).mdifferentiableAt (by simp)
  have hA : HasFDerivAt A (ContinuousLinearMap.id ℝ V) x := (hasFDerivAt_id x).add_const v
  have hAmf : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V) A x (ContinuousLinearMap.id ℝ V) :=
    hA.hasMFDerivAt
  have heq : T ∘ p = p ∘ A := funext fun y => (map_add p y v).symm
  let D (g : V → ComplexTorus L) (z : V) : V →L[ℝ] V :=
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) g z
  let DT : V →L[ℝ] V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) T (p x)
  let DA : V →L[ℝ] V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) A x
  have hpd (z : V) : D p z = ContinuousLinearMap.id ℝ V := torus_mfderiv_projection L z
  have hda : DA = ContinuousLinearMap.id ℝ V := hAmf.mfderiv
  have h1 : D (T ∘ p) x = DT.comp (D p x) := mfderiv_comp x hT (hp x)
  have h2 : D (p ∘ A) x = (D p (A x)).comp DA :=
    mfderiv_comp x (hp (A x)) hAmf.mdifferentiableAt
  rw [hpd x, ContinuousLinearMap.comp_id, heq] at h1
  rw [hpd (A x), ContinuousLinearMap.id_comp, hda] at h2
  exact h1.symm.trans h2

/-- A map of actual torus quotients induced by a continuous complex-linear lift is analytic. -/
public theorem torus_contMDiff_of_lift (L : Submodule ℤ V) (K : Submodule ℤ W)
    [DiscreteTopology L] [DiscreteTopology K]
    (q : ComplexTorus L → ComplexTorus K) (g : V →L[ℂ] W)
    (hq : ∀ x, q (QuotientAddGroup.mk x) = QuotientAddGroup.mk (g x)) :
    let _ := torusChartedSpace L
    let _ := torusChartedSpace K
    ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, W) ω q :=
  torus_contMDiff_of_analytic_lift L K q g g.contDiff hq

/-- A map out of a product of lattice quotients is analytic if the product
of the covering projections pulls it back from an analytic ambient map. -/
public theorem torus_contMDiff_of_analytic_prod_lift
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (L : Submodule ℤ V) (K : Submodule ℤ W) (M : Submodule ℤ X)
    [DiscreteTopology L] [DiscreteTopology K] [DiscreteTopology M]
    (q : ComplexTorus L × ComplexTorus K → ComplexTorus M)
    (g : V × W → X) (hg : ContDiff ℂ ω g)
    (hq : ∀ z, q (QuotientAddGroup.mk z.1, QuotientAddGroup.mk z.2) =
      QuotientAddGroup.mk (g z)) :
    let _ := torusChartedSpace L
    let _ := torusChartedSpace K
    let _ := torusChartedSpace M
    ContMDiff (𝓘(ℂ, V).prod 𝓘(ℂ, W)) 𝓘(ℂ, X) ω q := by
  let _ := torusChartedSpace L
  let _ := torusChartedSpace K
  let _ := torusChartedSpace M
  let _ := torus_isManifold L
  let _ := torus_isManifold K
  let _ := torus_isManifold M
  let p : V × W → ComplexTorus L × ComplexTorus K :=
    Prod.map QuotientAddGroup.mk QuotientAddGroup.mk
  let r : X → ComplexTorus M := QuotientAddGroup.mk
  have hpOpen : IsOpenMap p :=
    (torus_projection_covering L).isLocalHomeomorph.isOpenMap.prodMap
      (torus_projection_covering K).isLocalHomeomorph.isOpenMap
  have hpCont : Continuous p := QuotientAddGroup.continuous_mk.prodMap
    QuotientAddGroup.continuous_mk
  have hpSurj : Function.Surjective p :=
    QuotientAddGroup.mk_surjective.prodMap QuotientAddGroup.mk_surjective
  have hqp : q ∘ p = r ∘ g := funext hq
  have hqcont : Continuous q :=
    (hpOpen.isQuotientMap hpCont hpSurj).continuous_iff.2 <|
      hqp.symm ▸ QuotientAddGroup.continuous_mk.comp hg.continuous
  have hrg : ContMDiff 𝓘(ℂ, V × W) 𝓘(ℂ, X) ω (r ∘ g) :=
    (torus_projection_analytic M).comp hg.contMDiff
  apply contMDiff_iff.2
  refine ⟨hqcont, ?_⟩
  intro x y
  let e := chartAt (ModelProd V W) x
  let e' := chartAt X y
  have hsrc : (e.symm : V × W → ComplexTorus L × ComplexTorus K) = p := by
    have hL := torus_atlas_inverse L (chartAt V x.1) (chart_mem_atlas V x.1)
    have hK := torus_atlas_inverse K (chartAt W x.2) (chart_mem_atlas W x.2)
    rw [show e = (chartAt V x.1).prod (chartAt W x.2) from prodChartedSpace_chartAt,
      OpenPartialHomeomorph.prod_symm]
    funext z
    exact Prod.ext (congrFun hL z.1) (congrFun hK z.2)
  have heq : q ∘ (e.symm : V × W → ComplexTorus L × ComplexTorus K) = r ∘ g :=
    hsrc.symm ▸ hqp
  have ht := (contMDiff_iff_target.1 hrg).2 y
  rw [contMDiffOn_iff_contDiffOn] at ht
  simp only [extChartAt_prod]
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl] at ht ⊢
  change ContDiffOn (E := V × W) ℂ ω
    (e' ∘ q ∘ (e.symm : V × W → ComplexTorus L × ComplexTorus K))
    ((e.target : Set (V × W)) ∩ e.symm ⁻¹' q ⁻¹' e'.source)
  rw [heq]
  exact ht.mono (fun z hz => by
    change (r ∘ g) z ∈ e'.source
    rw [← heq]
    exact hz.2)

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedSpace ℝ V] [FiniteDimensional ℂ V]
variable {R : RiemannForm L} {B : PrincipalMarking R ι}

/-- The quotient equivalence in the normalized period data is analytic in both
directions for the manifold structures induced by the lattice projections. -/
public theorem PeriodNormalForm.bianalytic (N : PeriodNormalForm B)
    [DiscreteTopology (periodLattice (markedPeriodMatrix B N.coord))] :
    let _ := torusChartedSpace L
    let _ := torusChartedSpace (periodLattice (markedPeriodMatrix B N.coord))
    ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, ι → ℂ) ω N.torusEquiv ∧
      ContMDiff 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, V) ω N.torusEquiv.symm := by
  constructor
  · exact torus_contMDiff_of_lift _ _ N.torusEquiv
      N.coord.toLinearMap.toContinuousLinearMap N.torusLift
  · refine torus_contMDiff_of_lift _ _ N.torusEquiv.symm
      N.coord.symm.toLinearMap.toContinuousLinearMap ?_
    intro z
    apply N.torusEquiv.injective
    rw [N.torusEquiv.apply_symm_apply]
    change (QuotientAddGroup.mk' (periodLattice (markedPeriodMatrix B N.coord)).toAddSubgroup) z =
      N.torusEquiv ((QuotientAddGroup.mk' L.toAddSubgroup) (N.coord.symm z))
    rw [N.torusLift, N.coord.apply_symm_apply]

variable [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

/-- The genuine complex torus has a normalized period model, with a biholomorphic
additive equivalence. Discreteness of the normalized lattice is supplied by the
converse period theorem, not an additional assumption. -/
public theorem riemannPeriodBianalytic (L : Submodule ℤ V)
    [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (B : PrincipalMarking R ι) :
    ∃ N : PeriodNormalForm B, ∃ h : DiscreteTopology (periodLattice (markedPeriodMatrix B N.coord)),
      let _ := h
      let _ := torusChartedSpace L
      let _ := torusChartedSpace (periodLattice (markedPeriodMatrix B N.coord))
      ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, ι → ℂ) ω N.torusEquiv ∧
        ContMDiff 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, V) ω N.torusEquiv.symm := by
  obtain ⟨N⟩ := riemannPeriodForward (ι := ι) (V := V) L R B
  obtain ⟨h, _⟩ := riemannPeriodConverse (ι := ι)
    _ N.symmetric N.positive_im
  let _ := h
  exact ⟨N, h, N.bianalytic⟩

end

end
end TruthMines.Core.AlgebraicGeometry.Hodge
