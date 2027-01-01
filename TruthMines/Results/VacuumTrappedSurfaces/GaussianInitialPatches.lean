module

public import TruthMines.Results.VacuumTrappedSurfaces.SpacetimeProductChart

/-! # Local Gaussian vacuum patches over arbitrary intrinsic initial data

On overlap the two metric germs coincide after the actual spatial
transition. Both tensors are compared in the same atlas chart, using the
full vacuum geometric uniqueness theorem and the Gaussian-gauge rigidity.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Finset Matrix Bundle
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.BlackHoleUniqueness TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
open TruthMines.VacuumTrappedSurfaces.GaussianData
open TruthMines.VacuumTrappedSurfaces.WaveCoordinates
open TruthMines.Core.Geometry.Lorentzian.OpenMetricRealization
open TruthMines.BlackHoleUniqueness.ManifoldVacuum
namespace TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]

/-- A real local vacuum solution in a spatial atlas chart of the given
initial manifold. Its domain is a genuine Gaussian product neighborhood. -/
structure GaussianInitialPatch (a : VacuumInitialData Vec3 S) where
  c : OpenPartialHomeomorph S Vec3
  atlas_mem : c∈atlas Vec3 S
  δ : ℝ
  W : Set Vec3
  h : Sym2Field4
  δ_pos : 0 < δ
  openW : IsOpen W
  subW : W ⊆ c.target
  vacuum : SatisfiesEinsteinVacuum4 h (box δ W)
  block : IsGaussianBlock h (box δ W)
  initial : ∀ y∈W,h (initialSlice y) = border (-1) 0 (InitialDataChart.metric a c y) ∧
    ∀ i j : Fin 3,-christoffel4 h (initialSlice y) 0 i.succ j.succ = InitialDataChart.second a c y i j

namespace GaussianInitialPatch
variable {a : VacuumInitialData Vec3 S}

def domain (P : GaussianInitialPatch a) : Set (ℝ × S) :=
  (productChart P.c).source ∩ (productChart P.c) ⁻¹' box P.δ P.W

theorem open_domain (P : GaussianInitialPatch a) : IsOpen P.domain :=
  (productChart P.c).isOpen_inter_preimage P.vacuum.isOpen_domain

theorem mem_slice (P : GaussianInitialPatch a) (s : S) :
    ((0:ℝ),s)∈P.domain ↔ s∈P.c.source ∧ P.c s∈P.W := by
  rw [domain,mem_inter_iff,productChart_source,Set.mem_preimage,productChart_apply,box,Set.mem_preimage,splitChart.apply_symm_apply]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,⟨neg_lt_zero.mpr P.δ_pos,P.δ_pos⟩,h.2⟩⟩

/-- Every point of the entire initial manifold has such a local solution. -/
theorem exists_patch (a : VacuumInitialData Vec3 S) (s : S) :
    ∃ P : GaussianInitialPatch a, ((0:ℝ),s)∈P.domain := by
  let c := chartAt Vec3 s
  have hc : c ∈ IsManifold.maximalAtlas I₃ ∞ S := IsManifold.chart_mem_maximalAtlas s
  have hreg := InitialDataChart.chart_smooth a c hc
  have cons := InitialDataChart.chart_constraints a c hc
  obtain ⟨δ,W,h,hδ,oW,pW,subW,vac,block,ini⟩ := local_gaussian_vacuum c.open_target hreg.1 hreg.2 cons
    (c.map_source (mem_chart_source Vec3 s))
  let P : GaussianInitialPatch a := ⟨c,chart_mem_atlas Vec3 s,δ,W,h,hδ,oW,subW,vac,block,ini⟩
  exact ⟨P,(P.mem_slice s).2 ⟨mem_chart_source Vec3 s,pW⟩⟩

end GaussianInitialPatch

/-- Preservation of the Gaussian block through an arbitrary smooth spatial
transition with injective differential. -/
theorem gaussianBlock_pullback {φ : Vec3 → Vec3} {h : Sym2Field4} {O V : Set Vec4}
    (B : IsGaussianBlock h V) (maps : MapsTo (liftSpatial φ) O V)
    (diff : ∀ z∈O,DifferentiableAt ℝ φ (splitChart z).2)
    (inj : ∀ z∈O,Function.Injective (fderiv ℝ φ (splitChart z).2)) :
    IsGaussianBlock (pullbackSym2_4 (liftSpatial φ) h) O := by
  have pair (z : Vec4) (hz : z∈O) (v w : Vec4) :
      matrixPair (pullbackSym2_4 (liftSpatial φ) h z) v w =
        matrixPair (h (liftSpatial φ z)) (fderiv ℝ (liftSpatial φ) z v) (fderiv ℝ (liftSpatial φ) z w) := by
    have E := pullbackSym2_4_to_bilinForm4 (g₁ := pullbackSym2_4 (liftSpatial φ) h) (g₂ := h)
      (liftSpatial_hasFDerivAt (diff z hz)).differentiableAt rfl v w
    rw [←matrixPair4_eq_bilinForm4,←matrixPair4_eq_bilinForm4] at E
    exact E.symm
  have time (z : Vec4) (hz : z∈O) : fderiv ℝ (liftSpatial φ) z (basisVec4 0) = basisVec4 0 := by
    rw [liftSpatial_derivative (diff z hz),basisVec4,split_time_axis,map_zero,←split_time_axis,splitChart.symm_apply_apply]
  have space (z : Vec4) (hz : z∈O) (v : Vec3) :
      fderiv ℝ (liftSpatial φ) z (splitChart.symm (0,v)) = splitChart.symm (0,fderiv ℝ φ (splitChart z).2 v) := by
    rw [liftSpatial_derivative (diff z hz),splitChart.apply_symm_apply]
  have ort (z : Vec4) (hz : z∈O) (v : Vec3) :
      matrixPair (h (liftSpatial φ z)) (basisVec4 0) (splitChart.symm (0,v)) = 0 := by
    rw [spatial_expansion]
    simp only [map_sum,map_smul,TruthMines.BlackHoleUniqueness.ManifoldVacuum.matrixPair_on_basisVec4,B.orthogonal _ (maps hz),smul_zero,sum_const_zero]
  refine ⟨?_,?_,?_⟩
  · intro z hz
    rw [←TruthMines.BlackHoleUniqueness.ManifoldVacuum.matrixPair_on_basisVec4 (pullbackSym2_4 (liftSpatial φ) h z) 0 0,pair z hz,time z hz,TruthMines.BlackHoleUniqueness.ManifoldVacuum.matrixPair_on_basisVec4]
    exact B.unit _ (maps hz)
  · intro z hz i
    rw [←TruthMines.BlackHoleUniqueness.ManifoldVacuum.matrixPair_on_basisVec4 (pullbackSym2_4 (liftSpatial φ) h z) 0 i.succ,pair z hz,time z hz]
    have bx : basisVec4 i.succ = splitChart.symm (0,basisVec3 i) := by
      apply splitChart.injective
      rw [basisVec4,split_spatial_axis,splitChart.apply_symm_apply]
      rfl
    rw [bx,space z hz]
    exact ort z hz _
  · intro z hz v hv
    rw [pair z hz,space z hz]
    have nv : fderiv ℝ φ (splitChart z).2 v ≠ 0 := fun e => hv ((inj z hz) (e.trans (map_zero _).symm))
    exact B.positive _ (maps hz) _ nv

namespace GaussianInitialPatch
variable {a : VacuumInitialData Vec3 S}

/-- Two local Gaussian solutions have the same actual metric germ when
expressed in one common spatial chart. -/
theorem coordinate_agree (P Q : GaussianInitialPatch a) (s : S)
    (hs : ((0:ℝ),s)∈P.domain) (ht : ((0:ℝ),s)∈Q.domain) :
    P.h =ᶠ[𝓝 (initialSlice (P.c s))] pullbackSym2_4 (liftSpatial (P.c.symm.trans Q.c)) Q.h := by
  let e := P.c.symm.trans Q.c
  let A := spatialChart e
  let O := A.source ∩ box P.δ P.W ∩ A ⁻¹' box Q.δ Q.W
  let Ω := (e.source ∩ e ⁻¹' Q.W) ∩ P.W
  have hc : P.c ∈ IsManifold.maximalAtlas I₃ ∞ S := IsManifold.subset_maximalAtlas P.atlas_mem
  have hd : Q.c ∈ IsManifold.maximalAtlas I₃ ∞ S := IsManifold.subset_maximalAtlas Q.atlas_mem
  have se := initialTransition_smooth P.c Q.c hc hd
  have si : ContDiffOn ℝ ∞ (e.symm : Vec3 → Vec3) e.target := initialTransition_smooth Q.c P.c hd hc
  have sm := spatialChart_smooth e se si
  have oO : IsOpen O := by
    rw [show O = (A.source ∩ A ⁻¹' box Q.δ Q.W) ∩ box P.δ P.W by ext z; simp [O,and_assoc,and_comm]]
    exact (A.isOpen_inter_preimage Q.vacuum.isOpen_domain).inter P.vacuum.isOpen_domain
  have oΩ : IsOpen Ω := (e.isOpen_inter_preimage Q.openW).inter P.openW
  have Pmem := (P.mem_slice s).1 hs
  have Qmem := (Q.mem_slice s).1 ht
  have ey : P.c s∈e.source := by
    refine ⟨P.c.map_source Pmem.1,?_⟩
    change P.c.symm (P.c s) ∈ Q.c.source
    rw [P.c.left_inv Pmem.1]
    exact Qmem.1
  have eqy : e (P.c s) = Q.c s := by change Q.c (P.c.symm (P.c s)) = _; rw [P.c.left_inv Pmem.1]
  have pp : P.c s∈Ω := by
    refine ⟨⟨ey,?_⟩,Pmem.2⟩
    change e (P.c s)∈Q.W
    rw [eqy]
    exact Qmem.2
  have sourceP : initialSlice (P.c s)∈box P.δ P.W := by
    rw [box,Set.mem_preimage,split_initial]
    exact ⟨⟨neg_lt_zero.mpr P.δ_pos,P.δ_pos⟩,Pmem.2⟩
  have sourceQ : initialSlice (Q.c s)∈box Q.δ Q.W := by
    rw [box,Set.mem_preimage,split_initial]
    exact ⟨⟨neg_lt_zero.mpr Q.δ_pos,Q.δ_pos⟩,Qmem.2⟩
  have pO : initialSlice (P.c s)∈O := by
    refine ⟨⟨?_,sourceP⟩,?_⟩
    · simpa only [A,spatialChart_source,Set.mem_ofPred_eq,split_initial] using ey
    · change liftSpatial e (initialSlice (P.c s))∈box Q.δ Q.W
      rw [liftSpatial_slice,eqy]; exact sourceQ
  have maps : MapsTo (liftSpatial e) O (box Q.δ Q.W) := fun _ hz => hz.2
  have smO : ContDiffOn ℝ ∞ (liftSpatial e) O := sm.1.mono (fun _ hz => hz.1.1)
  have jd (z : Vec4) (hz : z∈O) : (jacobianMat4 (liftSpatial e) z).det ≠ 0 :=
    (jacobian_inverse A sm.1 sm.2 hz.1.1).2.2.1
  have edom (z : Vec4) (hz : z∈O) : (splitChart z).2∈e.source := by
    simpa only [A,spatialChart_source,Set.mem_ofPred_eq] using hz.1.1
  have diff (z : Vec4) (hz : z∈O) := (se.contDiffAt (e.open_source.mem_nhds (edom z hz))).differentiableAt (by simp)
  have inj (z : Vec4) (hz : z∈O) := initialTransition_injective P.c Q.c hc hd (edom z hz)
  let h := pullbackSym2_4 (liftSpatial e) Q.h
  have hv : SatisfiesEinsteinVacuum4 h O := vacuum_pullback Q.vacuum oO maps smO jd
  have hb : IsGaussianBlock h O := gaussianBlock_pullback Q.block maps diff inj
  have pcons := InitialDataChart.chart_constraints a P.c hc
  apply gaussian_vacuum_germ_unique oΩ pp (InitialDataChart.metric a P.c) (InitialDataChart.second a P.c)
    (fun y hy => pcons.riemannian y (P.subW hy.2)) P.h h P.vacuum hv P.block hb sourceP pO
  · exact fun y hy _ => P.initial y hy.2
  · intro y hy zy
    have iy := Q.initial (e y) hy.1.2
    have dz := diff (initialSlice y) zy
    have dz' : DifferentiableAt ℝ (e : Vec3 → Vec3) y := by simpa only [split_initial] using dz
    refine ⟨?_,?_⟩
    · ext i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact hb.unit _ zy
      · exact hb.orthogonal _ zy j
      · rw [(hv.lorentzian _ zy).isSymm.apply 0 i.succ]
        exact hb.orthogonal _ zy i
      · change pullbackSym2_4 (liftSpatial e) Q.h (initialSlice y) i.succ j.succ = _
        rw [liftSpatial_pullback_spatial dz,split_initial,liftSpatial_slice,iy.1]
        simp only [border_ss]
        simpa only [InitialDataChart.metric] using (initialTransition_tensor a.metric.form P.c Q.c hc hd hy.1.1 i j).symm
    · intro i j
      change -christoffel4 (pullbackSym2_4 (liftSpatial e) Q.h) (initialSlice y) 0 i.succ j.succ = _
      rw [liftSpatial_second Q.vacuum oO maps smO zy dz (isUnit_iff_ne_zero.2 (jd _ zy)),split_initial,liftSpatial_slice]
      simp_rw [iy.2]
      simpa only [InitialDataChart.second] using (initialTransition_tensor a.second P.c Q.c hc hd hy.1.1 i j).symm

end GaussianInitialPatch
end TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
