module

public import TruthMines.Results.VacuumTrappedSurfaces.WholeSliceForms

/-! # Existence of vacuum developments of a whole initial hypersurface

This is the existence part of the classical smooth Einstein Cauchy problem
in dimension 3+1 (Fourès-Bruhat; Sbierski, Theorem 2.6). The intrinsic
constrained initial data are arbitrary smooth data on a Hausdorff,
second-countable three-manifold. Construct actual spacetime
charts, a vacuum Lorentzian metric, its marked first and second forms,
a time orientation and a whole-slice Cauchy neighborhood in the existing
smooth timelike-curve sense. No common spacetime, compactness, global
spatial chart, maximal development, or uniqueness of maximal extensions
is taken as an additional hypothesis.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Finset Bundle Matrix
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.BlackHoleUniqueness TruthMines.Core.Geometry.Lorentzian
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.Core.Geometry.Lorentzian.OpenMetricRealization
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
open TruthMines.VacuumTrappedSurfaces.GaussianData
namespace TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S] [Nonempty S]

/-- The true pairing with the unit Gaussian normal is minus the time
component of a tangent vector. -/
theorem gaussianNormal_pair (m : Mat3) (v : Vec4) :
    matrixPair (border (-1) 0 m) (basisVec4 0) v = -v 0 := by
  conv_lhs => rw [vec4_eq_sum_basisVec4 v]
  simp [map_sum,map_smul,smul_eq_mul,TruthMines.BlackHoleUniqueness.ManifoldVacuum.matrixPair_on_basisVec4,GaussianData.split_time]

namespace WholeSliceRealization
variable {a : VacuumInitialData Vec3 S} (A : WholeSliceRealization a)
local notation "Conn" => CovariantDerivative I₄ Vec4 (TangentSpace I₄ : A.N → Type _)

/-- Both coordinate and native second forms evaluate the same ambient
Levi-Civita connection against the actual marked unit normal. -/
theorem second_coordinate_pair (D : Conn) (hm : A.G.toPseudoRiemannianMetric.Compatible D)
    (ht : D.torsion = 0) (s i : S) (ip : ((0:ℝ),s)∈(A.P i).domain)
    (eq : A.B =ᶠ[𝓝 ((0:ℝ),s)] (A.P i).form) (j k : Fin 3) :
    A.G.form (A.marking.map s) (A.marking.normal s)
      (D (AtlasChart.field (A.chart i) (basisVec4 k.succ)) (A.marking.map s)
        (AtlasChart.field (A.chart i) (basisVec4 j.succ) (A.marking.map s))) =
      a.second s (AtlasChart.field (A.P i).c (basisVec3 j) s) (AtlasChart.field (A.P i).c (basisVec3 k) s) := by
  let p := wholeSlice A.N A.covers s
  let P := A.P i
  let C := A.chart i
  have cs := P.mem_slice s |>.1 ip
  have pC : p∈C.source := A.chart_source ip
  have hC := A.chart_mem i
  have cp : C p = initialSlice (P.c s) := by
    apply splitChart.injective
    change splitChart (splitChart.symm (0,P.c s)) = _
    rw [splitChart.apply_symm_apply,split_initial]
  have time : A.marking.normal s = AtlasChart.field C (basisVec4 0) p :=
    wholeTime_eq A.N A.nonempty p P.c P.atlas_mem cs.1
  have normal (w : TangentSpace I₄ p) : A.G.form p (A.marking.normal s) w = -(mvfderiv I₄ C p w) 0 := by
    rw [A.pair i p ip eq,time,AtlasChart.push_field C hC _ pC,cp,(P.initial _ cs.2).1]
    exact gaussianNormal_pair _ _
  change A.G.form p (A.marking.normal s)
    (D (AtlasChart.field C (basisVec4 k.succ)) p (AtlasChart.field C (basisVec4 j.succ) p)) = _
  rw [normal]
  change -connectionComponent4 D C p 0 j.succ k.succ = _
  rw [connectionComponent4_eq_christoffel4 A.G.toPseudoRiemannianMetric D hm ht C hC pC]
  have rep : metricInChart4 A.G.toPseudoRiemannianMetric C =ᶠ[𝓝 (C p)] P.h :=
    metricGerm_of_local P A.N A.nonempty A.B A.G A.metric_eq (p := p) ip eq
  obtain ⟨U,eqU,oU,pU⟩ := mem_nhds_iff.mp rep
  rw [christoffel4_congr_open oU eqU pU,cp,(P.initial _ cs.2).2 j k]
  unfold InitialDataChart.second EmbeddedDevelopment.formCoordinates
  rw [P.c.left_inv cs.1]

/-- The second form is the prescribed native bilinear field, tested against
all allowed smooth ambient extensions, not a coordinate proxy. -/
theorem second_form : A.marking.HasSecondForm a.second := by
  intro D hm ht s u W Y hW hY yEq
  let p := wholeSlice A.N A.covers s
  obtain ⟨i,ip,eq⟩ := A.local_rep p.val p.property
  let P := A.P i
  let C := A.chart i
  let Nf := AtlasChart.field C (basisVec4 0)
  have cs := ((P.mem_slice s).1 ip)
  have hc : P.c ∈ IsManifold.maximalAtlas I₃ ∞ S := IsManifold.subset_maximalAtlas P.atlas_mem
  have pC : p∈C.source := A.chart_source ip
  have hC := A.chart_mem i
  have hN := (AtlasChart.field_smooth C hC (basisVec4 0) pC).mdifferentiableAt (by simp)
  have nEq : ∀ᶠ z in 𝓝 s, Nf (A.marking.map z) = A.marking.normal z := by
    filter_upwards [P.c.open_source.mem_nhds cs.1] with z hz
    exact (wholeTime_eq A.N A.nonempty (wholeSlice A.N A.covers z) P.c P.atlas_mem hz).symm
  have K : A.marking.normalDerivativeForm D Nf s = a.second s := by
    apply spatial_bilinear_ext P.c hc s cs.1
    intro j k
    let Z := AtlasChart.field P.c (basisVec3 k)
    let E := AtlasChart.field C (basisVec4 k.succ)
    have hE := (AtlasChart.field_smooth C hC (basisVec4 k.succ) pC).mdifferentiableAt (by simp)
    have zEq : ∀ᶠ y in 𝓝 s,E (A.marking.map y) = mfderiv I₃ I₄ A.marking.map y (Z y) := by
      filter_upwards [P.c.open_source.mem_nhds cs.1] with y hy
      exact (wholeSlice_frame A.N A.nonempty A.covers P.c P.atlas_mem y hy k).symm
    have H := A.marking.normalDerivativeForm_spec D hm s (AtlasChart.field P.c (basisVec3 j) s) Z Nf E hN hE nEq zEq
    change A.marking.normalDerivativeForm D Nf s (AtlasChart.field P.c (basisVec3 j) s) (AtlasChart.field P.c (basisVec3 k) s) = _ at H
    rw [H]
    have push : mfderiv I₃ I₄ A.marking.map s (AtlasChart.field P.c (basisVec3 j) s) = AtlasChart.field C (basisVec4 j.succ) p :=
      wholeSlice_frame A.N A.nonempty A.covers P.c P.atlas_mem s cs.1 j
    rw [push]
    exact A.second_coordinate_pair D hm ht s i ip eq j k
  have H := A.marking.normalDerivativeForm_spec D hm s u W Nf Y hN (hY.mdifferentiableAt (by simp)) nEq yEq
  rw [K] at H
  exact H.symm

end WholeSliceRealization

variable [T2Space S] [SecondCountableTopology S]

/-- Construct the complete intrinsic vacuum realization over the whole
initial manifold. -/
theorem exists_wholeSliceRealization (a : VacuumInitialData Vec3 S) : Nonempty (WholeSliceRealization a) := by
  obtain ⟨P,N,B,covers,loc⟩ := exists_glued_vacuum_tensor a
  have hn : Nonempty N := ⟨wholeSlice N covers (Classical.choice inferInstance)⟩
  obtain ⟨G,eq,vac⟩ := realize_glued_vacuum P N hn B loc
  exact ⟨⟨P,N,covers,B,loc,G,eq,vac⟩⟩

/-- Smooth whole-initial-surface Cauchy existence for the vacuum Einstein
equation in dimension 3+1, with exact intrinsic first and second forms.
The Cauchy neighborhood may shrink nonuniformly along a noncompact slice.
The conclusion uses the repository's smooth timelike-curve Cauchy criterion;
no maximality or comparison with alternative causal criteria is asserted. -/
theorem vacuumInitialData_has_cauchy_development (a : VacuumInitialData Vec3 S) :
    ∃ (N : TopologicalSpace.Opens (ℝ × S)) (G : LorentzianMetric I₄ N)
      (m : SpacelikeMarking G Vec3 S) (T : TimeOrientation G) (U : Set N),
      G.IsVacuum ∧ (∀ s : S,(m.map s).val = (0,s)) ∧
      (∀ s u v,G.sliceFlat I₃ m.map s u v = a.metric.form s u v) ∧ m.HasSecondForm a.second ∧
      ContMDiff I₄ (I₄).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (T.field q)) ∧
      (∀ s,G.form (m.map s) (T.field (m.map s)) (m.normal s) < 0) ∧
      IsOpen U ∧ range m.map ⊆ U ∧ (ConnectedSpace S → IsConnected U) ∧ T.IsCauchyOn (range m.map) U := by
  obtain ⟨A⟩ := exists_wholeSliceRealization a
  obtain ⟨U,oU,subU,_,conn,cauchy⟩ := A.marking.exists_cauchy_neighborhood A.timeOrientation
    splitChart.symm.toLinearEquiv.finrank_eq A.oriented isOpen_univ (subset_univ _)
  exact ⟨A.N,A.G,A.marking,A.timeOrientation,U,A.vacuum,fun _ => rfl,A.first_form,A.second_form,wholeTime_smooth A.N A.nonempty,A.oriented,oU,subU,conn,cauchy⟩

end TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
