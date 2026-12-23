module

public import TruthMines.VacuumTrappedSurfaces.IntrinsicSecondFormRealization

/-!
# Reconstructing both intrinsic fundamental forms from genuine chart data

The embedding and its specified normal need not already form a spacelike
marking. Local coordinate data, including the signed connection pairing,
are sufficient to construct such a marking, with all tangential directions
and all admissible ambient extensions included.
-/
@[expose] public section
noncomputable section
open Set Filter Bundle Finset
open scoped Topology Manifold ContDiff
open TruthMines.Core.Geometry.Lorentzian TruthMines.BlackHoleUniqueness
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
namespace TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {S M : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
  [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]

structure InitialFrameAt (G : LorentzianMetric I₄ M) (f : S → M)
    (n : (s : S) → TangentSpace I₄ (f s))
    (h k : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ) (p : S) where
  u : OpenPartialHomeomorph S Vec3
  a : OpenPartialHomeomorph M Vec4
  hu : u ∈ IsManifold.maximalAtlas I₃ ∞ S
  ha : a ∈ IsManifold.maximalAtlas I₄ ∞ M
  pu : p ∈ u.source
  germ : ∀ᶠ q in 𝓝 p, f q ∈ a.source ∧ a (f q) = initialSlice (u q) ∧
    mvfderiv I₄ a (f q) (n q) = basisVec4 0
  unit : G.form (f p) (n p) (n p) = -1
  orth : ∀ i : Fin 3, G.form (f p) (n p) (AtlasChart.field a (basisVec4 i.succ) (f p)) = 0
  first : ∀ i j : Fin 3, G.form (f p) (AtlasChart.field a (basisVec4 i.succ) (f p))
    (AtlasChart.field a (basisVec4 j.succ) (f p)) =
      h p (AtlasChart.field u (basisVec3 i) p) (AtlasChart.field u (basisVec3 j) p)
  second : ∀ D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _),
    G.toPseudoRiemannianMetric.Compatible D → D.torsion = 0 → ∀ i j : Fin 3,
    G.form (f p) (n p) (D (AtlasChart.field a (basisVec4 j.succ)) (f p)
      (AtlasChart.field a (basisVec4 i.succ) (f p))) =
      k p (AtlasChart.field u (basisVec3 i) p) (AtlasChart.field u (basisVec3 j) p)

theorem marking_of_local_initial_frames (G : LorentzianMetric I₄ M) (f : S → M)
    (emb : Manifold.IsSmoothEmbedding I₃ I₄ ∞ f) (n : (s : S) → TangentSpace I₄ (f s))
    (sn : ContMDiff I₃ (I₄).tangent ∞ (fun s => (TotalSpace.mk' Vec4 (f s) (n s) : TangentBundle I₄ M)))
    (h k : (s : S) → TangentSpace I₃ s →L[ℝ] TangentSpace I₃ s →L[ℝ] ℝ)
    (positive : ∀ s (v : TangentSpace I₃ s), v ≠ 0 → 0 < h s v v)
    (frames : ∀ s : S, Nonempty (InitialFrameAt G f n h k s)) :
    ∃ m : SpacelikeMarking G S, m.map = f ∧ (∀ s, (m.normal s : Vec4) = (n s : Vec4)) ∧
      (∀ s v w, G.sliceFlat I₃ m.map s v w = h s v w) ∧ m.HasSecondForm k := by
  let J := fun s => (frames s).some
  have axes (s : S) (i : Fin 3) :
      mfderiv I₃ I₄ f s (AtlasChart.field (J s).u (basisVec3 i) s) =
        AtlasChart.field (J s).a (basisVec4 i.succ) (f s) :=
    push_spatial_of_initial_germ f (J s).u (J s).a (J s).hu (J s).ha (J s).pu
      (J s).germ.self_of_nhds.1 (emb.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      ((J s).germ.mono fun _ hx => hx.2.1) i
  have first (s : S) (v w : TangentSpace I₃ s) : G.sliceFlat I₃ f s v w = h s v w := by
    let X := fun i => AtlasChart.field (J s).u (basisVec3 i) s
    let L : Vec3 →L[ℝ] Vec4 := mfderiv I₃ I₄ f s
    let B := (G.form (f s)).bilinearComp L L
    have coeff (i j : Fin 3) : B (X i) (X j) = h s (X i) (X j) := by
      change G.form (f s) (mfderiv I₃ I₄ f s (X i)) (mfderiv I₃ I₄ f s (X j)) = _
      rw [show mfderiv I₃ I₄ f s (X i) = _ from axes s i,show mfderiv I₃ I₄ f s (X j) = _ from axes s j]
      exact (J s).first i j
    obtain ⟨cv,ev⟩ := spatial_frame_span (J s).u (J s).hu (J s).pu v
    obtain ⟨cw,ew⟩ := spatial_frame_span (J s).u (J s).hu (J s).pu w
    change B v w = h s v w
    change v = ∑ i, cv i • X i at ev
    change w = ∑ i, cw i • X i at ew
    rw [ev,ew]; simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum,coeff]
  let m : SpacelikeMarking G S := {
    map := f, embedded := emb, normal := n, smoothNormal := sn
    unit := fun s => (J s).unit
    orth := by
      intro s v
      let X := fun i => AtlasChart.field (J s).u (basisVec3 i) s
      let L := (G.form (f s) (n s)).comp (mfderiv I₃ I₄ f s)
      have z (i : Fin 3) : L (X i) = 0 := by
        change G.form (f s) (n s) (mfderiv I₃ I₄ f s (X i)) = 0
        rw [show mfderiv I₃ I₄ f s (X i) = _ from axes s i]
        exact (J s).orth i
      obtain ⟨cv,ev⟩ := spatial_frame_span (J s).u (J s).hu (J s).pu v
      change v = ∑ i, cv i • X i at ev
      change L v = 0
      rw [ev]; simp only [map_sum,map_smul,z,smul_zero,sum_const_zero]
    spacelike := fun s v hv => first s v v ▸ positive s v hv }
  refine ⟨m,rfl,fun _ => rfl,first,?_⟩
  apply SpacelikeMarking.hasSecondForm_of_adapted_frames
  intro p
  let Jp := J p
  obtain ⟨V,sub,oV,pV⟩ := mem_nhds_iff.mp Jp.germ
  let D := Jp.u.target ∩ Jp.u.symm ⁻¹' V
  have oD : IsOpen D := Jp.u.symm.isOpen_inter_preimage oV
  have pD : Jp.u p ∈ D := ⟨Jp.u.map_source Jp.pu,by
    change Jp.u.symm (Jp.u p) ∈ V
    rwa [Jp.u.left_inv Jp.pu]⟩
  refine ⟨Jp.u,Jp.a,D,Jp.hu,Jp.pu,pD,⟨Jp.ha,oD,?_⟩,Jp.second⟩
  intro y hy
  have idq := sub hy.2
  exact ⟨hy.1,idq.1,idq.2.1.trans (congrArg initialSlice (Jp.u.right_inv hy.1)),idq.2.2⟩

end TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment
