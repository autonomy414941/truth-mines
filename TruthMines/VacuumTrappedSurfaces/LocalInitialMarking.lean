module

public import TruthMines.VacuumTrappedSurfaces.AbstractInitialData
public import TruthMines.VacuumTrappedSurfaces.IntrinsicSecondFormRealization
import TruthMines.Core.Geometry.Lorentzian.ChartCurvature

/-!
# Intrinsic realization on a whole spatial patch of a local Einstein development

The spatial parametrization can be any smooth chart whose source is the
spatial patch. The map, its smooth embedding, its future-choice unit normal,
and equality of both native tensors are proved from the actual metric values
and connection values returned by the Einstein initial-data theorem.
-/
@[expose] public section
noncomputable section
open Set Filter Finset Bundle
open scoped Topology Manifold ContDiff
open TruthMines.Core.Geometry.Lorentzian TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldKilling.OpenModel
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
open TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment (formCoordinates)
namespace TruthMines.VacuumTrappedSurfaces.GlobalExistence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]

private theorem initialSlice_split (y : Vec3) : initialSlice y = splitChart.symm ((0:ℝ),y) :=
  splitChart.injective (by rw [split_initial,splitChart.apply_symm_apply])

omit [IsManifold I₃ ∞ S] in
private theorem slice_embedding (U : TopologicalSpace.Opens Vec4)
    (u : OpenPartialHomeomorph S Vec3) (hu : u ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (full : u.source = univ) (inside : ∀ s, initialSlice (u s) ∈ U) :
    Manifold.IsSmoothEmbedding I₃ I₄ ∞ (fun s : S => (⟨initialSlice (u s),inside s⟩ : U)) := by
  let f : S → U := fun s => ⟨initialSlice (u s),inside s⟩
  have i : Topology.IsEmbedding initialSlice := by
    have eq : initialSlice = splitChart.symm ∘ (fun y : Vec3 => ((0:ℝ),y)) := funext initialSlice_split
    rw [eq]
    exact splitChart.symm.toHomeomorph.isEmbedding.comp (isEmbedding_prodMkRight (0:ℝ))
  have emb : Topology.IsEmbedding f := Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    (i.comp (u.isOpenEmbedding full).isEmbedding)
  let e : (Vec3 × ℝ) ≃L[ℝ] Vec4 := (ContinuousLinearEquiv.prodComm ℝ Vec3 ℝ).trans splitChart.symm
  refine ⟨(show Manifold.IsImmersionOfComplement ℝ I₃ I₄ ∞ f from ?_).isImmersion,emb⟩
  intro p
  apply Manifold.IsImmersionAtOfComplement.mk_of_continuousAt emb.continuous.continuousAt e u
    (chartAt Vec4 (f p)) (full ▸ mem_univ _) (mem_chart_source _ _) hu (IsManifold.chart_mem_maximalAtlas _)
  intro y hy
  have tgt : y ∈ u.target := by simpa [mfld_simps] using hy
  change initialSlice (u (u.symm y)) = splitChart.symm ((0:ℝ),y)
  rw [u.right_inv tgt,initialSlice_split]

/-- The chart-normalized metric from the local existence theorem carries a
true spacelike marked initial patch with no frame- or extension-restricted
weakening of the second fundamental form. -/
theorem marking_of_local_forms (U : TopologicalSpace.Opens Vec4) (G : LorentzianMetric I₄ U)
    (u : OpenPartialHomeomorph S Vec3) (hu : u ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (full : u.source = univ) (p₀ : S) (inside : ∀ s, initialSlice (u s) ∈ U)
    (h k : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ)
    (positive : ∀ s (v : TangentSpace I₃ s), v ≠ 0 → 0 < h s v v)
    (forms : ∀ s, GaussianData.HasInitialFormsAt G ⟨initialSlice (u s),inside s⟩
      (formCoordinates u h (u s)) (formCoordinates u k (u s))) :
    ∃ m : EmbeddedDevelopment.SpacelikeMarking G S, (∀ s, (m.map s).val = initialSlice (u s)) ∧
      (∀ s, m.normal s = basisVec4 0) ∧
      (∀ s (v w : TangentSpace I₃ s), G.sliceFlat I₃ m.map s v w = h s v w) ∧ m.HasSecondForm k := by
  let f : S → U := fun s => ⟨initialSlice (u s),inside s⟩
  have emb := slice_embedding U u hu full inside
  let a := chartAt Vec4 (f p₀)
  have ha : a ∈ IsManifold.maximalAtlas I₄ ∞ U := IsManifold.chart_mem_maximalAtlas (f p₀)
  have all (q : S) : q ∈ u.source := full ▸ mem_univ _
  have src (q : U) : q ∈ a.source := mem_chart_source Vec4 q
  let n : (q : U) → TangentSpace I₄ q := AtlasChart.field a (basisVec4 0)
  let X (i : Fin 3) (q : S) := AtlasChart.field u (basisVec3 i) q
  have axes (p : S) (i : Fin 3) : mfderiv I₃ I₄ f p (X i p) = basisVec4 i.succ := by
    let L := splitChart.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ Vec3)
    have rep : (Subtype.val : U → Vec4) ∘ f = L ∘ (u : S → Vec3) := funext fun q => initialSlice_split (u q)
    have dc : mfderiv I₄ I₄ (Subtype.val : U → Vec4) (f p) = ContinuousLinearMap.id ℝ Vec4 :=
      mfderiv_extChartAt_self (I := I₄) (x := f p)
    have raw := congrArg (fun F : S → Vec4 => mvfderiv I₃ F p (X i p)) rep
    rw [mvfderiv_comp_apply p ((contMDiff_subtype_val (I := I₄) (U := U) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp))
      (emb.contMDiff.contMDiffAt.mdifferentiableAt (by simp)),
      mvfderiv_comp_apply p L.differentiableAt.mdifferentiableAt
        ((contMDiffAt_of_mem_maximalAtlas hu (all p)).mdifferentiableAt (by simp)),mvfderiv_eq_fderiv,
      L.fderiv] at raw
    have uv := AtlasChart.push_field u hu (basisVec3 i) (all p)
    change mfderiv I₄ I₄ (Subtype.val : U → Vec4) (f p) (mfderiv I₃ I₄ f p (X i p)) =
      L (mfderiv I₃ I₃ (u : S → Vec3) p (X i p)) at raw
    rw [dc,show mfderiv I₃ I₃ (u : S → Vec3) p (X i p) = basisVec3 i from uv] at raw
    apply splitChart.injective
    rw [show mfderiv I₃ I₄ f p (X i p) = L (basisVec3 i) from raw]
    change splitChart (splitChart.symm ((0:ℝ),basisVec3 i)) = splitChart (basisVec4 i.succ)
    rw [splitChart.apply_symm_apply,show splitChart (basisVec4 i.succ) = ((0:ℝ),basisVec3 i) from split_spatial_axis i]
  have coeff (s : S) :
      G.form (f s) (n (f s)) (n (f s)) = -1 ∧
      (∀ i : Fin 3, G.form (f s) (n (f s)) (basisVec4 i.succ) = 0) ∧
      ∀ i j : Fin 3, G.form (f s) (basisVec4 i.succ) (basisVec4 j.succ) = h s (X i s) (X j s) := by
    obtain ⟨unit,orth,first,_⟩ := forms s
    refine ⟨?_,?_,?_⟩
    · simpa [n,a,f,open_frame] using unit
    · intro i; simpa [n,a,f,open_frame] using orth i
    · have back : u.symm (u s) = s := u.left_inv (all s)
      intro i j
      have r := first i j
      change G.form (f s) _ _ = h (u.symm (u s)) _ _ at r
      rw [back] at r
      simpa only [open_frame,X] using r
  have span (s : S) (v : TangentSpace I₃ s) : ∃ cs : Fin 3 → ℝ, v = ∑ i, cs i • X i s := by
    obtain ⟨b,hb,_⟩ := AtlasChart.tangentBasis_of_chart (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis u hu (all s)
    refine ⟨fun i => b.repr v i,?_⟩
    have frame (i : Fin 3) : b i = X i s := by
      rw [hb]
      change AtlasChart.field u ((EuclideanSpace.basisFun (Fin 3) ℝ) i) s = _
      rw [EuclideanSpace.basisFun_apply]; rfl
    simpa only [frame] using (b.sum_repr v).symm
  have nativeFirst (s : S) (v w : TangentSpace I₃ s) : G.sliceFlat I₃ f s v w = h s v w := by
    obtain ⟨cv,ev⟩ := span s v
    obtain ⟨cw,ew⟩ := span s w
    let L : Vec3 →L[ℝ] Vec4 := mfderiv I₃ I₄ f s
    let A : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := G.form (f s)
    let B := A.bilinearComp L L
    have val (i j : Fin 3) : B (X i s) (X j s) = h s (X i s) (X j s) := by
      change G.form (f s) (mfderiv I₃ I₄ f s (X i s)) (mfderiv I₃ I₄ f s (X j s)) = _
      rw [axes,axes]; exact (coeff s).2.2 i j
    change B v w = h s v w
    rw [ev,ew]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum,val]
  let m : EmbeddedDevelopment.SpacelikeMarking G S := {
    map := f
    embedded := emb
    normal := fun s => n (f s)
    smoothNormal := fun s => (AtlasChart.field_smooth a ha _ (src (f s))).comp s emb.contMDiff.contMDiffAt
    unit := fun s => (coeff s).1
    orth := by
      intro s v
      obtain ⟨cv,ev⟩ := span s v
      let l := (G.form (f s) (n (f s))).comp (mfderiv I₃ I₄ f s)
      have val (i : Fin 3) : l (X i s) = 0 := by
        change G.form (f s) (n (f s)) (mfderiv I₃ I₄ f s (X i s)) = 0
        rw [axes]; exact (coeff s).2.1 i
      change l v = 0
      rw [ev]; simp only [map_sum,map_smul,val,smul_zero,sum_const_zero]
    spacelike := fun s v hv => nativeFirst s v v ▸ positive s v hv }
  have adapt : EmbeddedDevelopment.SpacelikeMarking.Adapted m u a u.target := by
    refine ⟨ha,u.open_target,?_⟩
    intro y hy
    refine ⟨hy,src _,?_,?_⟩
    · change initialSlice (u (u.symm y)) = initialSlice y
      rw [u.right_inv hy]
    · exact AtlasChart.push_field a ha _ (src _)
  refine ⟨m,fun _ => rfl,fun s => open_frame U _,nativeFirst,?_⟩
  apply EmbeddedDevelopment.SpacelikeMarking.hasSecondForm_of_adapted_frames
  intro s
  refine ⟨u,a,u.target,hu,all s,u.map_source (all s),adapt,?_⟩
  intro D compatible torsion i j
  have z := (forms s).2.2.2 D compatible torsion i j
  have same (v : Vec4) : AtlasChart.field (chartAt Vec4 (f s)) v = AtlasChart.field a v :=
    funext fun x => (open_frame U _).trans (open_frame U _).symm
  change G.form (f s) (n (f s)) (D (AtlasChart.field a (basisVec4 j.succ)) (f s)
    (AtlasChart.field a (basisVec4 i.succ) (f s))) = k s (X i s) (X j s)
  have back : u.symm (u s) = s := u.left_inv (all s)
  change G.form (f s) (AtlasChart.field (chartAt Vec4 (f s)) (basisVec4 0) (f s))
    (D (AtlasChart.field (chartAt Vec4 (f s)) (basisVec4 j.succ)) (f s)
      (AtlasChart.field (chartAt Vec4 (f s)) (basisVec4 i.succ) (f s))) = k (u.symm (u s)) _ _ at z
  rw [back,same,same,same] at z
  exact z

end TruthMines.VacuumTrappedSurfaces.GlobalExistence
