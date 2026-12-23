module

public import TruthMines.VacuumTrappedSurfaces.RestrictWholeDevelopment
public import TruthMines.VacuumTrappedSurfaces.WholeInitialData

/-!
# Existence of a smooth vacuum Cauchy development of entire abstract data

This is the existence clause of Sbierski, Theorem 2.6. One obtains a
connected, time-oriented, Ricci-flat four-dimensional neighborhood of the
whole zero section of the ordinary product, realizing the intrinsic first
and signed second forms. Every inextendible future timelike curve meets the
zero section exactly once. Uniform lifespan, an ambient spacetime, and a
maximal development are not hypotheses.
-/
@[expose] public section
noncomputable section
open Set Filter Bundle
open scoped Topology ContDiff Manifold
open scoped TruthMines.VacuumTrappedSurfaces.ProductSpacetime
open TruthMines.BlackHoleUniqueness TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
open TruthMines.VacuumTrappedSurfaces.ProductSpacetime
namespace TruthMines.VacuumTrappedSurfaces.GlobalExistence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
  {h : PseudoRiemannianMetric I₃ S}
  {k : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ}

theorem WholeVacuumNeighborhood.vertical_norm_continuous (Z : WholeVacuumNeighborhood h k) :
    Continuous (fun q : Z.N => Z.metric.form q (timeVectorOn Z.N q) (timeVectorOn Z.N q)) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  have sm := (timeVectorOn_smooth Z.N q).mdifferentiableAt (by simp)
  exact (Z.metric.toPseudoRiemannianMetric.pairField_mdifferentiableAt
    (timeVectorOn Z.N) (timeVectorOn Z.N) q sm sm).continuousAt

theorem WholeVacuumNeighborhood.cut_vertical_norm [Nonempty S] (Z : WholeVacuumNeighborhood h k)
    {U : TopologicalSpace.Opens (ℝ × S)} (sub : U ≤ Z.N) (full : ∀ s : S, ((0:ℝ),s) ∈ U) (q : U) :
    let j := OpenRestriction.inclusionMap sub (sectionNonempty full)
    (Z.cut U sub full).metric.form q (timeVectorOn U q) (timeVectorOn U q) =
      Z.metric.form (j q) (timeVectorOn Z.N (j q)) (timeVectorOn Z.N (j q)) := by
  let nb := sectionNonempty full
  have z := (OpenRestriction.isometry Z.metric sub nb).2.2 q (OpenRestriction.inclusionMap_source sub nb ▸ mem_univ q)
    (timeVectorOn U q) (timeVectorOn U q)
  rw [inclusion_time_vector sub nb] at z
  exact z.symm

/-- For a time orientation represented by the actual vertical vector, the
marked normal is future-directed, with pairing exactly minus one. -/
theorem vertical_orientation_of_marking (Z : WholeVacuumNeighborhood h k)
    (m : SpacelikeMarking Z.metric Vec3 S) (map : m.map = Z.zero)
    (normal : ∀ s, (m.normal s : Vec4) = timeVectorOn Z.N (Z.zero s))
    (T : TimeOrientation Z.metric) (field : ∀ x, T.field x = timeVectorOn Z.N x) (s : S) :
    Z.metric.form (m.map s) (T.field (m.map s)) (m.normal s) < 0 := by
  have eq : T.field (m.map s) = m.normal s := (field _).trans
    ((congrArg (fun q : Z.N => (timeVectorOn Z.N q : Vec4)) (congrFun map s)).trans (normal s).symm)
  rw [eq,m.unit]
  norm_num

/-- No finite atlas, compact initial manifold, uniform existence time or
spacetime variable is supplied. This theorem does not assert maximality. -/
theorem whole_initial_data_vacuum_cauchy [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] :
    WholeInitialDataVacuumCauchyGoal S := by
  intro h k data
  let Z := (data.whole_vacuum_neighborhood).some
  let B : Set Z.N := {q | Z.metric.form q (timeVectorOn Z.N q) (timeVectorOn Z.N q) < 0}
  have oB : IsOpen B := isOpen_lt Z.vertical_norm_continuous continuous_const
  let U : TopologicalSpace.Opens (ℝ × S) := ⟨Subtype.val '' B,Z.N.isOpen.isOpenMap_subtype_val B oB⟩
  have sub : U ≤ Z.N := by rintro _ ⟨z,_,rfl⟩; exact z.prop
  have full (s : S) : ((0:ℝ),s) ∈ U := by
    refine ⟨Z.zero s,?_,rfl⟩
    change Z.metric.form (Z.zero s) _ _ < 0
    rw [(Z.initial_frame s).some.unit]
    norm_num
  let Z₁ := Z.cut U sub full
  let j := OpenRestriction.inclusionMap sub (sectionNonempty full)
  let T : TimeOrientation Z₁.metric := {
    field := timeVectorOn U
    continuous := (timeVectorOn_smooth U).continuous
    timelike := by
      intro q
      obtain ⟨z,bz,hz⟩ := q.prop
      have eq : j q = z := Subtype.ext hz.symm
      exact (Z.cut_vertical_norm sub full q).trans_lt (eq.symm ▸ bz) }
  obtain ⟨m,mp,mn,_,_⟩ := Z₁.marked data
  have ori := vertical_orientation_of_marking Z₁ m mp mn T (fun _ => rfl)
  obtain ⟨C,oC,mC,_,connected,cc⟩ := m.exists_cauchy_neighborhood T
    splitChart.symm.toLinearEquiv.finrank_eq ori isOpen_univ (subset_univ _)
  let V : TopologicalSpace.Opens (ℝ × S) := ⟨Subtype.val '' C,U.isOpen.isOpenMap_subtype_val C oC⟩
  have subV : V ≤ U := by rintro _ ⟨z,_,rfl⟩; exact z.prop
  have fullV (s : S) : ((0:ℝ),s) ∈ V := by
    exact ⟨m.map s,mC (mem_range_self _),congrArg Subtype.val (congrFun mp s)⟩
  let nb := sectionNonempty fullV
  let e := OpenRestriction.inclusionMap subV nb
  let Z₂ := Z₁.cut V subV fullV
  have iso : Z₂.metric.IsLocalIsometry Z₁.metric e := OpenRestriction.isometry _ subV nb
  let T₂ : TimeOrientation Z₂.metric := {
    field := timeVectorOn V
    continuous := (timeVectorOn_smooth V).continuous
    timelike := fun q => (Z₁.cut_vertical_norm subV fullV q).trans_lt (T.timelike (e q)) }
  have preserves : T₂.Preserves T e := by
    intro x _
    change Z₁.metric.form (e x) (timeVectorOn U (e x)) (mfderiv I₄ I₄ e x (timeVectorOn V x)) < 0
    rw [inclusion_time_vector subV nb]
    exact T.timelike (e x)
  obtain ⟨m₂,mp₂,mn₂,first,second⟩ := Z₂.marked data
  have source : e.source = univ := OpenRestriction.inclusionMap_source subV nb
  have target : e.target = C := by
    ext y
    rw [OpenRestriction.inclusionMap_mem_target subV nb]
    constructor
    · rintro ⟨w,hw,eq⟩
      exact (Subtype.ext eq : w = y) ▸ hw
    · intro hy; exact ⟨y,hy,rfl⟩
  have marked (s : S) : e (m₂.map s) = m.map s := by
    apply Subtype.ext
    rw [OpenRestriction.inclusionMap_val,mp,mp₂]
    rfl
  have same : e.symm '' range m.map = range m₂.map := by
    ext y
    constructor
    · rintro ⟨_,⟨s,rfl⟩,rfl⟩
      exact ⟨s,((marked s) ▸ e.left_inv (show m₂.map s ∈ e.source from source ▸ mem_univ _)).symm⟩
    · rintro ⟨s,rfl⟩
      exact ⟨m.map s,mem_range_self _,(marked s) ▸ e.left_inv (show m₂.map s ∈ e.source from source ▸ mem_univ _)⟩
  have domainC : T.IsCauchyOn (range m.map) e.symm.source := by
    change T.IsCauchyOn (range m.map) e.target
    rwa [target]
  have transferred := domainC.image_isometry iso.inverse (preserves.inverse iso)
  have cau : T₂.IsCauchyOn (range m₂.map) univ := by
    change T₂.IsCauchyOn (e.symm '' range m.map) e.source at transferred
    rwa [same,source] at transferred
  refine ⟨V,Z₂.metric,m₂,T₂,(connected inferInstance).image _ continuous_subtype_val.continuousOn,
    fun s => congrArg Subtype.val (congrFun mp₂ s),Z₂.vacuum,?_,first,second,cau⟩
  exact vertical_orientation_of_marking Z₂ m₂ mp₂ mn₂ T₂ (fun _ => rfl)

end TruthMines.VacuumTrappedSurfaces.GlobalExistence
