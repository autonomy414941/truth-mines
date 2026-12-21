module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.Converse
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The complex structures on the actual quotients

A change of local lifts of a quotient chart is locally translation by a
lattice vector. We use this to give Mathlib's analytic manifold structure
on the actual quotient and certify that the Riemann period normalization
and its inverse are analytic.
-/

namespace TruthMines.Core.Geometry.Hodge

open scoped Manifold Topology ContDiff
open Set Filter

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {L : Submodule ℤ V} [DiscreteTopology L]

private theorem contDiffOn_of_lattice_displacement {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {s : Set W} (hs : IsOpen s) {f g : W → V}
    (hf : ContinuousOn f s) (hg : ContDiffOn ℂ ω g s)
    (hL : ∀ x ∈ s, f x - g x ∈ L) : ContDiffOn ℂ ω f s := by
  intro x hx
  let δ : s → L := fun y => ⟨f y - g y, hL y y.property⟩
  have hδ : Continuous δ :=
    (hf.domRestrict.sub (hg.continuousOn.domRestrict)).subtype_mk _
  let U : Set s := δ ⁻¹' {δ ⟨x, hx⟩}
  have hU : IsOpen U := (isOpen_discrete _).preimage hδ
  have hU' : IsOpen (Subtype.val '' U : Set W) := hs.isOpenMap_subtype_val _ hU
  have hxU : x ∈ (Subtype.val '' U : Set W) := ⟨⟨x, hx⟩, rfl, rfl⟩
  have heq : f =ᶠ[𝓝 x] fun y => g y + (f x - g x) := by
    filter_upwards [hU'.mem_nhds hxU] with y hy
    obtain ⟨y',hy',rfl⟩ := hy
    have hd : f (y' : W) - g (y' : W) = f x - g x := congrArg Subtype.val hy'
    rw [← hd, add_sub_cancel]
  have h : ContDiffWithinAt ℂ ω (fun y : W => g y + (f x - g x)) s x :=
    (hg x hx).add contDiffWithinAt_const
  exact h.congr_of_eventuallyEq_of_mem (heq.filter_mono nhdsWithin_le_nhds) hx

private theorem chart_transition
    (e f : OpenPartialHomeomorph (ComplexTorus L) V)
    (he : (e.symm : V → ComplexTorus L) = QuotientAddGroup.mk)
    (hf : (f.symm : V → ComplexTorus L) = QuotientAddGroup.mk) :
    ContDiffOn ℂ ω (e.symm.trans f) (e.symm.trans f).source := by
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

/-- Every change of charts on the actual quotient is locally translation by a lattice vector. -/
public theorem torus_isManifold (L : Submodule ℤ V) [DiscreteTopology L] :
    let charts := torusChartedSpace L
    @IsManifold ℂ _ V _ _ V _ 𝓘(ℂ, V) ω (ComplexTorus L) _ charts := by
  let _ := torusChartedSpace L
  apply isManifold_of_contDiffOn
  intro e f he hf'
  have h := chart_transition e f (torus_atlas_inverse L e he) (torus_atlas_inverse L f hf')
  simpa [Function.comp_def, ModelWithCorners.Boundaryless.range_eq_univ] using h

/-- The covering projection of a discrete complex lattice quotient is analytic. -/
public theorem torus_projection_analytic (L : Submodule ℤ V) [DiscreteTopology L] :
    let _ := torusChartedSpace L
    ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, V) ω (QuotientAddGroup.mk (s := L.toAddSubgroup)) := by
  let _ := torusChartedSpace L
  let _ := torus_isManifold L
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
  change ContDiffOn ℂ ω (e ∘ p) U
  have hU : IsOpen U := e.open_source.preimage hp
  have he := torus_atlas_inverse L e (chart_mem_atlas V y)
  apply contDiffOn_of_lattice_displacement (L := L) hU
    (e.continuousOn.comp hp.continuousOn (fun _ hx => hx)) contDiff_id.contDiffOn
  intro x hx
  change e (p x) - x ∈ L.toAddSubgroup
  apply (QuotientAddGroup.eq_zero_iff _).1
  show p (e (p x) - x) = 0
  rw [map_sub, sub_eq_zero]
  exact (congrFun he _).symm.trans (e.left_inv hx)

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

/-- A map of actual torus quotients induced by an analytic lift is analytic. -/
public theorem torus_contMDiff_of_analytic_lift (L : Submodule ℤ V) (K : Submodule ℤ W)
    [DiscreteTopology L] [DiscreteTopology K]
    (q : ComplexTorus L → ComplexTorus K) (g : V → W) (hg : ContDiff ℂ ω g)
    (hq : ∀ x, q (QuotientAddGroup.mk x) = QuotientAddGroup.mk (g x)) :
    let _ := torusChartedSpace L
    let _ := torusChartedSpace K
    ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, W) ω q := by
  let _ := torusChartedSpace L
  let _ := torusChartedSpace K
  let _ := torus_isManifold L
  let _ := torus_isManifold K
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
  change ContDiffOn ℂ ω (e' ∘ q ∘ e.symm) s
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
end TruthMines.Core.Geometry.Hodge
