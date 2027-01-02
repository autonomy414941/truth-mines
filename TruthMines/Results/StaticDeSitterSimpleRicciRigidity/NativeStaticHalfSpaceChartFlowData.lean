/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticInwardHalfSpaceFlow
public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticEigenlineBoundary
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! # Genuine inward chart velocity at the boundary

The sign follows from the actual nonnegative scalar vanishing at the
boundary and its positive directional derivative. The chart cutoff
only extends the coordinate vector field outside its genuine domain;
it is identically one on the admitted local chart. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Bundle
open scoped Topology ContDiff Manifold NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

abbrev HalfSpaceTangentialEuc := EuclideanSpace ℝ (Fin 2)

def halfSpacePack : Euc3 ≃L[ℝ] (ℝ×HalfSpaceTangentialEuc) :=
  (LinearEquiv.ofBijective
    ({ toFun := fun x : Euc3 => (x 0,halfSpaceProj 2 x)
       map_add' := by intro x y; simp
       map_smul' := by intro c x; simp } : Euc3 →ₗ[ℝ] (ℝ×HalfSpaceTangentialEuc))
    (by
      constructor
      · intro x y h
        ext i
        rcases Fin.eq_zero_or_eq_succ i with rfl|⟨j,rfl⟩
        · exact congrArg Prod.fst h
        · exact congrArg (fun z : ℝ×HalfSpaceTangentialEuc=>z.2 j) h
      · intro z
        refine ⟨WithLp.toLp 2 (Fin.cons z.1 z.2.ofLp),?_⟩
        apply Prod.ext
        · rfl
        · ext i; rfl)).toContinuousLinearEquiv

@[simp]
theorem halfSpacePack_fst (x : Euc3) : (halfSpacePack x).1=x 0 := rfl

@[simp]
theorem halfSpacePack_snd (x : Euc3) : (halfSpacePack x).2=halfSpaceProj 2 x := rfl

theorem halfSpacePack_mem (x : Euc3) :
    halfSpacePack x∈positiveHalfSpace HalfSpaceTangentialEuc ↔ x∈range I3 := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  simp [positiveHalfSpace]

section Native
variable {N : Type*} [TopologicalSpace N] [ChartedSpace HalfSpace3 N] [IsManifold I3 ∞ N]
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 N
local notation "I₀" => 𝓘(ℝ,Euc3)

theorem halfSpaceChartVelocity_smooth (e : OpenPartialHomeomorph N HalfSpace3)
    (he : e∈IsManifold.maximalAtlas I3 ∞ N) (Y : Fld)
    (hY : ContMDiff I3 I3.tangent ∞ (T% Y)) :
    ContMDiffOn I3 I₀ ∞ (halfSpaceChartVelocity e Y) e.source := by
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  have ht := (e.contMDiffAt_extend he hp).contMDiffAt_tangentMap
    (X := ⟨p,Y p⟩) (by simp : (∞ : ℕ∞ω)+1≤∞)
  exact (contMDiff_snd_tangentBundle_modelSpace Euc3 I₀).contMDiffAt.comp p (ht.comp p (hY p))

omit [IsManifold I3 ∞ N] in
theorem halfSpaceChartVelocity_inward (e : OpenPartialHomeomorph N HalfSpace3)
    (he : e∈IsManifold.maximalAtlas I3 ∞ N) {p : N} (hp : p∈e.source)
    (F : N→ℝ) (hF : ContMDiff I3 𝓘(ℝ,ℝ) ∞ F)
    (hF0 : F p=0) (hFnon : ∀ q,0≤F q) (Y : Fld)
    (hpos : 0<mvfderiv I3 F p (Y p)) :
    0<halfSpaceChartVelocity e Y p 0 := by
  let a := e.extend I3 p
  let v := halfSpaceChartVelocity e Y p
  let g := F ∘ (e.extend I3).symm
  have hp' : p∈(e.extend I3).source := by rwa [e.extend_source]
  have ha : a∈(e.extend I3).target := (e.extend I3).map_source hp'
  have haR : a∈range I3 := e.extend_target_subset_range ha
  have hae : (e.extend I3).symm a=p := e.extend_left_inv hp
  have he1 := IsManifold.maximalAtlas_subset_of_le (by simp : (1:ℕ∞ω)≤∞) he
  have hDm : mfderivWithin I₀ (𝓘(ℝ,ℝ)) g (range I3) a v=mvfderiv I3 F p (Y p) := by
    rw [show g=F∘(e.extend I3).symm from rfl,
      mfderiv_comp_mfderivWithin_of_eq (g:=F) (f:=(e.extend I3).symm)
        ((hF p).mdifferentiableAt (by simp))
        (mdifferentiableWithinAt_extend_symm he1 ha)
        (I3.uniqueMDiffOn _ haR) hae]
    change (mfderiv I3 𝓘(ℝ,ℝ) F p)
      ((mfderivWithin I₀ I3 (e.extend I3).symm (range I3) a) v)=_
    unfold v halfSpaceChartVelocity mvfderiv
    have hd := congrArg (fun A=>A (Y p)) (mfderivWithin_extend_symm_comp_mfderiv_extend' he1 hp)
    change mfderivWithin I₀ I3 (e.extend I3).symm (range I3) a
      (mfderiv I3 I₀ (e.extend I3) p (Y p))=Y p at hd
    rw [hd]
    rfl
  have hD : fderivWithin ℝ g (range I3) a v=mvfderiv I3 F p (Y p) := by
    rw [mfderivWithin_eq_fderivWithin] at hDm
    exact hDm
  by_contra! hn
  change v 0≤0 at hn
  have hcone : -v∈posTangentConeAt (range I3) a := by
    refine mem_tangentConeAt_of_add_smul_mem
      (l:=𝓝[>] (0:ℝ≥0)) (c:=id) (tendsto_id'.mpr (nhdsGT_le_nhdsNE 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [range_modelWithCornersEuclideanHalfSpace] at haR ⊢
    change 0≤a 0 at haR
    change 0≤(a+t • -v) 0
    simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.neg_apply,NNReal.smul_def,smul_eq_mul]
    exact add_nonneg haR (mul_nonneg t.coe_nonneg (neg_nonneg.mpr hn))
  have hmin : IsLocalMinOn g (range I3) a := by
    unfold IsLocalMinOn IsMinFilter
    filter_upwards with z
    change F ((e.extend I3).symm a)≤F ((e.extend I3).symm z)
    rw [hae,hF0]
    exact hFnon _
  have hh := hmin.fderivWithin_nonneg hcone
  rw [map_neg,hD] at hh
  linarith

theorem halfSpaceChartVelocity_cutoff (e : OpenPartialHomeomorph N HalfSpace3)
    (he : e∈IsManifold.maximalAtlas I3 ∞ N) {p : N} (hp : p∈e.source)
    (Y : Fld) (hY : ContMDiff I3 I3.tangent ∞ (T% Y)) :
    ∃ (X : (ℝ×HalfSpaceTangentialEuc)→(ℝ×HalfSpaceTangentialEuc)) (R : ℝ),
      0<R ∧ ContDiffOn ℝ ∞ X (positiveHalfSpace HalfSpaceTangentialEuc) ∧
      ∀ z∈ball (halfSpacePack (e.extend I3 p)) R ∩ positiveHalfSpace HalfSpaceTangentialEuc,
        halfSpacePack.symm z∈(e.extend I3).target ∧
        X z=halfSpacePack (halfSpaceChartVelocity e Y ((e.extend I3).symm (halfSpacePack.symm z))) := by
  let a := e.extend I3 p
  let U : Set Euc3 := I3.symm ⁻¹' e.target
  have hU : IsOpen U := I3.continuous_symm.isOpen_preimage _ e.open_target
  have ha : a∈(e.extend I3).target := (e.extend I3).map_source (by rwa [e.extend_source])
  have heq : (e.extend I3).target=U∩range I3 := e.extend_target
  have haU : a∈U := (heq ▸ ha).1
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds haU)
  let b : ContDiffBump a := ⟨r/4,r/2,by linarith,by linarith⟩
  let V : Euc3→Euc3 := halfSpaceChartVelocity e Y ∘ (e.extend I3).symm
  have hV : ContDiffOn ℝ ∞ V (e.extend I3).target := by
    apply ContMDiffOn.contDiffOn
    have hi := contMDiffOn_extend_symm (I:=I3) he
    rw [←e.extend_target'] at hi
    exact (halfSpaceChartVelocity_smooth e he Y hY).comp hi
      (fun z hz=>by change (e.extend I3).symm z∈e.source; simpa only [e.extend_source] using (e.extend I3).map_target hz)
  have hVc : ContDiffOn ℝ ∞ (fun z=>b z • V z) (range I3) := by
    intro z hz
    by_cases hzu : z∈U
    · have hzt : z∈(e.extend I3).target := heq.symm ▸ ⟨hzu,hz⟩
      have hloc : (e.extend I3).target∈𝓝[range I3] z := by
        rw [heq]
        exact inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hzu)) self_mem_nhdsWithin
      exact (b.contDiffWithinAt.smul (hV z hzt)).mono_of_mem_nhdsWithin hloc
    · have hzr : z∉closedBall a (r/2) := fun h=>hzu (hrU (by
        exact lt_of_le_of_lt (mem_closedBall.mp h) (by linarith)))
      have hN := isClosed_closedBall.isOpen_compl.mem_nhds hzr
      apply (contDiffWithinAt_const (c:=(0:Euc3))).congr_of_eventuallyEq_of_mem _ hz
      filter_upwards [mem_nhdsWithin_of_mem_nhds hN] with w hw
      have hb0 : b w=0 := b.zero_of_le_dist (by
        change ¬ dist w a≤r/2 at hw
        exact (lt_of_not_ge hw).le)
      simp [hb0]
  let X : (ℝ×HalfSpaceTangentialEuc)→(ℝ×HalfSpaceTangentialEuc) :=
    fun z=>halfSpacePack (b (halfSpacePack.symm z) • V (halfSpacePack.symm z))
  have hMap : MapsTo halfSpacePack.symm (positiveHalfSpace HalfSpaceTangentialEuc) (range I3) := by
    intro z hz
    apply (halfSpacePack_mem _).mp
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hz
  have hX : ContDiffOn ℝ ∞ X (positiveHalfSpace HalfSpaceTangentialEuc) :=
    halfSpacePack.contDiff.contDiffOn.comp (hVc.comp halfSpacePack.symm.contDiff.contDiffOn hMap)
      (mapsTo_univ _ _)
  have hR : halfSpacePack.symm ⁻¹' ball a (r/4) ∈ 𝓝 (halfSpacePack a) :=
    halfSpacePack.symm.continuous.continuousAt.preimage_mem_nhds (by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using ball_mem_nhds a (show 0<r/4 by linarith))
  obtain ⟨R,hR0,hRsub⟩ := Metric.mem_nhds_iff.mp hR
  refine ⟨X,R,hR0,hX,?_⟩
  intro z hz
  have hza : halfSpacePack.symm z∈ball a (r/4) := hRsub hz.1
  have hzu := hrU (ball_subset_ball (by linarith : r/4≤r) hza)
  have hzt : halfSpacePack.symm z∈(e.extend I3).target := heq.symm ▸ ⟨hzu,hMap hz.2⟩
  have hzb : b (halfSpacePack.symm z)=1 := b.one_of_mem_closedBall (ball_subset_closedBall hza)
  exact ⟨hzt,by simp [X,hzb,V]⟩

end Native

namespace StaticEigenlineCover

variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M] (S : CompactOrientedStaticDeSitterTriple M) (hgap : HasSimpleLeastRicciSpectrum S)
local notation "C" => StaticEigenlineCover S hgap

theorem conformalLapse_nonneg (z : C) : 0≤conformalLapse S hgap z := by
  by_cases hz : z∈I3.boundary C
  · rw [conformalLapse_zero S hgap hz]
  · apply (conformalLapse_pos S hgap _).le
    rw [←I3.compl_boundary]
    exact hz

end StaticEigenlineCover
end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
