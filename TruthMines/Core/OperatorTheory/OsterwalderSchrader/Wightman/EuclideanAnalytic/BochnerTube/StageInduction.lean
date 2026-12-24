module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativeCutBounds

/-! The corrected OS II scalar and native Hilbert angular induction, with
the true common-cutoff estimates at every positive arity. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter Complex
open scoped Topology BigOperators NNReal InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

private theorem next_scalar_stage_arity {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    {M B N : ℕ} {C : ℝ} (hC : 0≤C)
    {J : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ}
    (hJ : ∀ k,0<k → StageArityData h (angleStage N) M B C (N+1) k (J k))
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hW : NativeStageData h V (angleStage N) J W) (k : ℕ) (hk : 0<k) :
    ∃ K,StageArityData h (angleStage (N+1)) M B C (N+2) k K := by
  let A := angleStage N
  let U := angleStage (N+1) k
  let D (j : TimeCut k) := rightArgumentDomain (cutBase A j)
  let s (x : Fin k→SpatialGap) := 1+‖x‖
  let cst := stageEnvelope C B k (N+2)
  let R (x : Fin k→SpatialGap) (t : Fin k→ℝ) := actualRealSchwinger h t x
  have hU : U=convexHull ℝ (⋃ j : TimeCut k,cutBase A j) := by simp [U,A,angleStage,ne_of_gt hk]
  have hsc : Continuous s := continuous_const.add continuous_norm
  have hs (p : Fin k→SpatialGap) : 0<s p := by dsimp [s]; positivity
  have hcst : 0≤cst := by dsimp [cst,stageEnvelope]; positivity
  let j₀ : TimeCut k := ⟨0,k-1,by omega⟩
  have hE (e : ℝ) (he : 0<e) : ∃ G : (Fin k→SpatialGap)→(Fin k→ℂ)→ℂ,
      (∀ p,AnalyticOnNhd ℂ (G p) (rightArgumentDomain U)) ∧
      ContinuousOn (fun w : (Fin k→SpatialGap)×(Fin k→ℂ) => G w.1 w.2)
        (univ×ˢrightArgumentDomain U) ∧
      (∀ p (t : RealLog k),G p (fun i=>((Real.exp (t i):ℝ):ℂ))=
        R p (fun i=>Real.exp (t i)+e) /
          stageHolFactor M e (s p) (realVectorCutoff (fun i=>Real.exp (t i)+e))) ∧
      ∀ p z,z∈rightArgumentDomain U→‖G p z‖≤cst := by
    let F (j : TimeCut k) (p : Fin k→SpatialGap) (z : Fin k→ℂ) :=
      nativeCut h W j p (addCommonRealGap e z) / stageHolFactor M e (s p) (addCommonRealGap e z)
    let g (p : Fin k→SpatialGap) (t : RealLog k) :=
      R p (fun i=>Real.exp (t i)+e) / stageHolFactor M e (s p) (realVectorCutoff (fun i=>Real.exp (t i)+e))
    have hShift (j : TimeCut k) {z : Fin k→ℂ} (hz : z∈D j) : addCommonRealGap e z∈D j :=
      rightArgumentDomain_shift (cut_props (stage_props N) j).solid he.le hz
    have hNZ (j : TimeCut k) (p : Fin k→SpatialGap) {z : Fin k→ℂ} (hz : z∈D j) :
        stageHolFactor M e (s p) (addCommonRealGap e z)≠0 :=
      stageHolFactor_ne_zero hk M he (hs p) (hShift j hz).1
    have hF (j : TimeCut k) (p : Fin k→SpatialGap) : DifferentiableOn ℂ (F j p) (D j) := by
      have hNum : DifferentiableOn ℂ (fun z => nativeCut h W j p (addCommonRealGap e z)) (D j) :=
        (nativeCut_holomorphic h (stage_props N) hW j p).comp
          (fun z _ => (addCommonRealGap_analytic e z).differentiableAt.differentiableWithinAt)
          (fun _ hz=>hShift j hz)
      change DifferentiableOn ℂ (fun z=>nativeCut h W j p (addCommonRealGap e z) /
        stageHolFactor M e (s p) (addCommonRealGap e z)) (D j)
      have hDen : DifferentiableOn ℂ (fun z => stageHolFactor M e (s p) (addCommonRealGap e z)) (D j) :=
        fun z _ => ((stageHolFactor_analytic M e (s p) _).comp
          (addCommonRealGap_analytic e z)).differentiableAt.differentiableWithinAt
      simp_rw [div_eq_mul_inv]
      exact hNum.mul (hDen.inv (fun z hz=>hNZ j p hz))
    have hFa (j : TimeCut k) : ContinuousOn (fun w : (Fin k→SpatialGap)×(Fin k→ℂ) => F j w.1 w.2)
        (univ×ˢD j) := by
      let E (w : (Fin k→SpatialGap)×(Fin k→ℂ)) := (w.1,addCommonRealGap e w.2)
      have hEc : Continuous E := continuous_fst.prodMk
        ((continuous_iff_continuousAt.mpr fun z => (addCommonRealGap_analytic e z).continuousAt).comp continuous_snd)
      exact ((nativeCut_joint h (stage_props N) hW j).comp hEc.continuousOn
        (fun w hw=>⟨mem_univ _,hShift j hw.2⟩)).div
        ((stageHolFactor_joint_continuous M e hsc).comp hEc).continuousOn
        (fun w hw => hNZ j w.1 hw.2)
    have hReal (j : TimeCut k) (p : Fin k→SpatialGap) (t : RealLog k) :
        F j p (fun i=>((Real.exp (t i):ℝ):ℂ))=g p t := by
      have ht (i : Fin k) : 0<Real.exp (t i)+e := add_pos (Real.exp_pos _) he
      have hEq : addCommonRealGap e (fun i=>((Real.exp (t i):ℝ):ℂ)) =
          realVectorCutoff (fun i=>Real.exp (t i)+e) := by funext i; exact Complex.ofReal_add _ _ |>.symm
      simp only [F,g,hEq,nativeCut_real h hV hW j p _ ht,R]
    have hBound (j : TimeCut k) (p : Fin k→SpatialGap) (z : Fin k→ℂ) (hz : z∈D j) :
        ‖F j p z‖≤cst := by
      rw [show F j p z=nativeCut h W j p (addCommonRealGap e z) /
        stageHolFactor M e (s p) (addCommonRealGap e z) from rfl,norm_div,
        div_le_iff₀ (norm_pos_iff.mpr (hNZ j p hz)),norm_stageHolFactor M he (hs p).le]
      exact nativeCut_bound h (stage_props N) hC hJ hW j p hz he
    rw [hU]
    exact actual_physical_open_cut_envelope j₀ (cutBase A)
      (fun j=>(cut_props (stage_props N) j).open') (fun j=>(cut_props (stage_props N) j).convex')
      (fun j=>(cut_props (stage_props N) j).zero) (fun j=>(cut_props (stage_props N) j).right)
      F g hF hFa hReal hcst hBound
  obtain ⟨K,hKa,hKc,hKr,hKb⟩ := actual_stage_from_physical_envelopes hk
    (stage_props (N+1) k).open' (fun _ hx _ hy => (stage_props (N+1) k).solid hx hy)
    M hsc hs R hE
  exact ⟨K,⟨hKa,hKc,fun x t ht => hKr x t (real_mem_rightArgumentDomain
    (stage_props (N+1) k).zero ht),fun x e he z hz=>hKb e he x z hz⟩⟩

/-- Simultaneously continue all scalar arities, then reconstruct the
native Hilbert vectors on their exact doubled diagonal domain. -/
theorem native_angular_stage_induction {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    {M B : ℕ} {C : ℝ} (hC : 0≤C)
    {J₀ : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ}
    {W₀ : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hJ₀ : ∀ k,0<k → FirstAngularArityData h V M B C k (J₀ k))
    (hW₀ : FirstNativePacketsData h V J₀ W₀) :
    ∀ N,∃ (J : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ)
      (W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData),
      (∀ k,0<k → StageArityData h (angleStage N) M B C (N+1) k (J k)) ∧
      NativeStageData h V (angleStage N) J W := by
  classical
  intro N
  induction N with
  | zero => exact ⟨J₀,W₀,first_native_stage h hJ₀ hW₀⟩
  | succ N ih =>
    obtain ⟨J,W,hJ,hW⟩ := ih
    have hE := next_scalar_stage_arity h hV hC hJ hW
    let K (k : ℕ) := if hk : 0<k then (hE k hk).choose else (fun _ _ => 0)
    have hK (k : ℕ) (hk : 0<k) : StageArityData h (angleStage (N+1)) M B C (N+2) k (K k) := by
      rw [show K k=(hE k hk).choose by simp only [K,dite_eq_left hk]]
      exact (hE k hk).choose_spec
    obtain ⟨U,hU⟩ := native_stage_from_scalar h hV (stage_props (N+1)) hK
    exact ⟨K,U,hK,hU⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
