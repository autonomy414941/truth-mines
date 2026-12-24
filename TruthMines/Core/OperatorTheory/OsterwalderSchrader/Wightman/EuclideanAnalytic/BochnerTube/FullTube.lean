module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.StageInduction
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.TubeGrowth
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticSpectrum

/-! Corrected OS II Theorem 4.3: the actual full joint complex time tube
and its all-arity polynomial estimate, starting from primitive Schwinger
data. The exact real trace identifies the already proved tempered,
relativistic Fourier--Laplace boundary. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter Complex MeasureTheory
open scoped Topology BigOperators NNReal InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

private theorem glue_native_time_stages {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {k : ℕ} (hk : 0<k) {M B : ℕ} {C : ℝ}
    (J : ℕ→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ)
    (hJ : ∀ N,StageArityData h (angleStage N) M B C (N+1) k (J N)) :
    ∃ G : (Fin k→SpatialGap)→(Fin k→ℂ)→ℂ,
      (∀ x,AnalyticOnNhd ℂ (G x) (positiveProductTube k)) ∧
      ContinuousOn (fun w : (Fin k→SpatialGap)×(Fin k→ℂ) => G w.1 w.2)
        (univ×ˢpositiveProductTube k) ∧
      (∀ N x,EqOn (G x) (J N x) (rightArgumentDomain (angleStage N k))) ∧
      ∀ x t,(∀ i,0<t i) → G x (realVectorCutoff t)=actualRealSchwinger h t x := by
  classical
  let U (N : ℕ) := rightArgumentDomain (angleStage N k)
  have hU (N : ℕ) : IsOpen (U N) := rightArgumentDomain_open (stage_props N k).open'
  have hCover (z : Fin k→ℂ) (hz : z∈positiveProductTube k) : ∃ N,z∈U N := by
    obtain ⟨N,he,hw,hEq,_⟩ := quantitative_tube_stage hk z hz
    refine ⟨N,?_⟩
    rw [←hEq]
    exact rightArgumentDomain_shift (stage_props N k).solid he.le hw
  have hAgree (N L : ℕ) (x : Fin k→SpatialGap) : EqOn (J N x) (J L x) (U N∩U L) := by
    intro z hz
    exact eq_of_real_along_physical_vertical ((hU N).inter (hU L))
      ((hJ N).analytic x |>.differentiableOn.mono inter_subset_left)
      ((hJ L).analytic x |>.differentiableOn.mono inter_subset_right)
      (fun t ht => by
        have hT : ∀ i,0<t i := ht.1.1
        exact ((hJ N).trace x t hT).trans ((hJ L).trace x t hT).symm)
      (fun s hs => ⟨rightArgumentDomain_vertical (fun _ hx _ hy => (stage_props N k).solid hx hy) hz.1 hs,
        rightArgumentDomain_vertical (fun _ hx _ hy => (stage_props L k).solid hx hy) hz.2 hs⟩)
  let G (x : Fin k→SpatialGap) (z : Fin k→ℂ) :=
    if e : ∃ N,z∈U N then J e.choose x z else 0
  have hEq (N : ℕ) (x : Fin k→SpatialGap) : EqOn (G x) (J N x) (U N) := by
    intro z hz
    let e : ∃ M,z∈U M := ⟨N,hz⟩
    simp only [G,dite_eq_left e]
    exact hAgree e.choose N x ⟨e.choose_spec,hz⟩
  refine ⟨G,?_,?_,hEq,?_⟩
  · intro x z hz
    obtain ⟨N,hn⟩ := hCover z hz
    apply ((hJ N).analytic x z hn).congr
    filter_upwards [(hU N).mem_nhds hn] with w hw
    exact (hEq N x hw).symm
  · intro z hz
    obtain ⟨N,hn⟩ := hCover z.2 hz.2
    have hOpen : IsOpen ((univ : Set (Fin k→SpatialGap))×ˢU N) := isOpen_univ.prod (hU N)
    have hN := hOpen.mem_nhds (show z∈(univ : Set (Fin k→SpatialGap))×ˢU N from ⟨mem_univ _,hn⟩)
    apply ContinuousAt.continuousWithinAt
    apply (((hJ N).joint z ⟨mem_univ _,hn⟩).continuousAt hN).congr
    filter_upwards [hN] with w hw
    exact (hEq N w.1 hw.2).symm
  · intro x t ht
    exact (hEq 0 x (real_mem_rightArgumentDomain (stage_props 0 k).zero ht)).trans ((hJ 0).trace x t ht)

private theorem native_time_tube_from_stages {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {M B : ℕ} {C : ℝ} (hC : 0≤C)
    (J : ℕ→(k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ)
    (hJ : ∀ N k,0<k → StageArityData h (angleStage N) M B C (N+1) k (J N k)) :
    ∃ T : TimeTubeFamily,
      (∀ k x,AnalyticOnNhd ℂ (fun z=>T.eval k z x) (positiveProductTube k)) ∧
      ∀ k x t,(∀ i,0<t i) → T.eval k (realVectorCutoff t) x=actualRealSchwinger h t x := by
  classical
  have hE (k : ℕ) (hk : 0<k) := glue_native_time_stages h hk (fun N=>J N k) (fun N=>hJ N k hk)
  let R₀ := actualRealSchwinger h (0 : Fin 0→ℝ) (0 : Fin 0→SpatialGap)
  let a := max 1 ‖R₀‖
  let F' (k : ℕ) (x : Fin k→SpatialGap) (z : Fin k→ℂ) :=
    if hk : 0<k then (hE k hk).choose x z else R₀
  have hEq (k : ℕ) (hk : 0<k) : F' k=(hE k hk).choose := by
    funext x z; simp only [F',dite_eq_left hk]
  have hA : 0<a := zero_lt_one.trans_le (le_max_left _ _)
  have hRate : 0≤tubeGrowthRate C B M := by unfold tubeGrowthRate; positivity
  let T : TimeTubeFamily :=
    { eval := fun k z x=>F' k x z
      time_hol := by
        intro k x
        by_cases hk : 0<k
        · rw [hEq k hk]; exact ((hE k hk).choose_spec.1 x).differentiableOn
        · simp only [F',dite_eq_right hk]; exact differentiableOn_const _
      joint_cont := by
        intro k
        by_cases hk : 0<k
        · rw [hEq k hk]
          apply (hE k hk).choose_spec.2.1.comp continuous_swap.continuousOn
          exact fun _ hz=>⟨hz.2,hz.1⟩
        · simp only [F',dite_eq_right hk]; exact continuousOn_const
      order := M+3*B
      amplitude := a
      rate := tubeGrowthRate C B M
      amplitude_pos := hA
      rate_nonneg := hRate
      bound := by
        intro k z hz x
        by_cases hk : 0<k
        · rw [hEq k hk]
          obtain ⟨N,he,hw,hZ,hN⟩ := quantitative_tube_stage hk z hz
          have hzN : z∈rightArgumentDomain (angleStage N k) := by
            rw [←hZ]
            exact rightArgumentDomain_shift (stage_props N k).solid he.le hw
          have hEqN := (hE k hk).choose_spec.2.2.1 N x hzN
          rw [hEqN]
          have hb := (hJ N k hk).bound x (1/(2*inverseTime z)) he _ hw
          rw [hZ] at hb
          have hBound := joint_tube_bound_of_angular_stage hC M B hk hz x (J N k x z) hN hb
          change ‖J N k x z‖ ≤ a*Real.exp (tubeGrowthRate C B M*(k:ℝ)^2)*
            (((1+‖x‖)*timeSize z)*inverseTime z)^((M+3*B)*k)
          refine hBound.trans ?_
          exact mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_left (Real.exp_nonneg _) (le_max_left 1 ‖R₀‖))
            (by have hA := timeSize_ge_one z; have hI := inverseTime_ge_one z hz; positivity)
        · have hk₀ : k=0 := by omega
          subst k
          simp only [F',Nat.lt_irrefl,dite_false,Nat.cast_zero,zero_pow (by decide : (2:ℕ)≠0),
            mul_zero,Real.exp_zero,mul_one,pow_zero]
          exact le_max_right _ _ }
  refine ⟨T,?_,?_⟩
  · intro k x
    change AnalyticOnNhd ℂ (F' k x) (positiveProductTube k)
    by_cases hk : 0<k
    · rw [hEq k hk]; exact (hE k hk).choose_spec.1 x
    · simp only [F',dite_eq_right hk]; exact analyticOnNhd_const
  intro k x t ht
  change F' k x (realVectorCutoff t)=_
  by_cases hk : 0<k
  · rw [hEq k hk]
    exact (hE k hk).choose_spec.2.2.2 x t ht
  · have hk₀ : k=0 := by omega
    subst k
    rw [show t=0 from Subsingleton.elim _ _,show x=0 from Subsingleton.elim _ _]
    rfl

private theorem actual_euclidean_trace {S : FlatScalarFamily} {F : ScalarFamily}
    (h : ScalarOSAnalyticInput F) (hReal : PrimitiveOSRealSliceData S h)
    (T : TimeTubeFamily)
    (hT : ∀ k x t,(∀ i,0<t i) → T.eval k (realVectorCutoff t) x=actualRealSchwinger h t x) :
    EuclideanTrace T F := by
  refine ⟨?_,?_⟩
  · intro n R hR f hc hinj
    have hf : CollisionFlat f := RotatedCut.collisionFlat_of_injective_support f hinj
    exact (h.rotations n _ f hf R hR).symm
  · intro k f hc hs
    have hf : ChronologicalFlat f := chronologicalFlat_of_tsupport f (fun x hx =>
      (chronological_iff_positive_relativeTimes x).mpr (hs x hx))
    rw [hReal.extension (k+1) _ ⟨f,hf.collisionFlat⟩,(hReal.trace k f hf).2]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x∈tsupport (f : Tuples (k+1)→ℂ)
    · have ht : ∀ i,0<relativeTimes x i := hs x hx
      have hTime : realVectorCutoff (relativeTimes x)=timeGaps x := by
        funext i
        simp only [relativeTimes,timeGaps,realVectorCutoff,Complex.ofReal_re]
      rw [←hTime,hT _ _ _ ht]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp

/-- The actual primitive OS II E0-prime/E1/E2 Schwinger family yields
the complete joint positive-real-part time tube, with the exact
chronological trace, and the already formalized unique tempered
relativistic covariant Fourier--Laplace boundary with full spectrum.
This is the analytic continuation part of the corrected OS theorem;
the transfer of positivity, locality and clustering is separate. -/
theorem primitive_OS_full_time_tube {S : FlatScalarFamily} (hS : FlatScalarOSAnalyticInput S) :
    ∃ (F : ScalarFamily) (h : ScalarOSAnalyticInput F) (T : TimeTubeFamily),
      PrimitiveOSRealSliceData S h ∧
      (∀ k x,AnalyticOnNhd ℂ (fun z=>T.eval k z x) (positiveProductTube k)) ∧
      (∀ k x t,(∀ i,0<t i) → T.eval k (realVectorCutoff t) x=actualRealSchwinger h t x) ∧
      EuclideanTrace T F ∧
      ∃! W : DistributionFamily, FourierLaplaceBoundary T W ∧
        (∀ (g : Poincare) (n : ℕ) (f : Test n), W n (actTest g n f)=W n f) ∧ DistributionSpectrum W := by
  obtain ⟨F,h,V,M,B,C,J,W,hReal,hV,hM,hC,hJ,hW⟩ := primitive_OS_first_native_packets hS
  have hStage := native_angular_stage_induction h hV hC.le hJ hW
  choose G U hG hU using hStage
  obtain ⟨T,hTa,hT⟩ := native_time_tube_from_stages h hC.le G hG
  have hTrace := actual_euclidean_trace h hReal T hT
  exact ⟨F,h,T,hReal,hTa,hT,hTrace,relativistic_time_tube_boundary T F hTrace⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
