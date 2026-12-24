module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativeStages

/-! Actual cut coefficients on all angular stages, with a common physical
Hilbert space and the genuine holomorphic central-time semigroup. -/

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
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ReflectedHolomorphy

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

theorem real_mem_rightArgumentDomain {k : ℕ} {A : Set (Fin k→ℝ)} (h₀ : 0∈A)
    {t : Fin k→ℝ} (ht : ∀ i,0<t i) : realVectorCutoff t∈rightArgumentDomain A := by
  refine ⟨realVectorCutoff_mem ht,?_⟩
  rw [show (fun i => (realVectorCutoff t i).arg)=0 from
    funext fun i => Complex.arg_ofReal_of_nonneg (ht i).le]
  exact h₀

def nativeCut {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    (W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData)
    {k : ℕ} (j : TimeCut k) (x : Fin k→SpatialGap) (z : Fin k→ℂ) : ℂ :=
  fullGap h.reflectedTimeData
    (fun a => W j.left a (0,j.leftSpace x) (star (j.leftCLM z)))
    (fun a => W j.right a (j.middleSpace x,j.rightSpace x) (j.rightCLM z))
    (j.centerCLM z)

/-- The complex cut is genuinely jointly holomorphic. Fix the positive
anchor on a neighborhood, use operator-norm holomorphy of the central
semigroup, and compensate the conjugated left variables by the
conjugate-linearity of the Hilbert inner product. -/
theorem nativeCut_holomorphic {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData}
    {A : (k : ℕ)→Set (Fin k→ℝ)} (hA : ∀ k,AngleProps (A k))
    {J : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ}
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hW : NativeStageData h V A J W)
    {k : ℕ} (j : TimeCut k) (x : Fin k→SpatialGap) :
    DifferentiableOn ℂ (nativeCut h W j x) (rightArgumentDomain (cutBase A j)) := by
  let D := rightArgumentDomain (cutBase A j)
  have hD : IsOpen D := rightArgumentDomain_open (cut_props hA j).open'
  intro z hz
  obtain ⟨⟨hL,hR⟩,hc⟩ := (cutAngle_iff j).mp hz
  let c := j.centerCLM z
  let a := chosenAnchor c
  have ha : 0<a := chosenAnchor_pos hc
  have hac : 2*(a:ℝ)<c.re := chosenAnchor_valid hc
  let C := (starL ℂ : (Fin k→ℂ) ≃L⋆[ℂ] (Fin k→ℂ)).toContinuousLinearMap
  let CR := (starL' ℝ : (Fin k→ℂ) ≃L[ℝ] (Fin k→ℂ)).toContinuousLinearMap
  let U (q : Fin k→ℂ) := W j.left a (0,j.leftSpace x) (j.leftCLM q)
  let T (q : Fin k→ℂ) := intrinsicHol h.reflectedTimeData (j.centerCLM q-2*realComplex a)
  let R (q : Fin k→ℂ) := T q (W j.right a (j.middleSpace x,j.rightSpace x) (j.rightCLM q))
  have hCC (q : Fin k→ℂ) : CR q=C q := by funext i; rfl
  have hCL (q : Fin k→ℂ) : j.leftCLM (C q)=star (j.leftCLM q) := by funext i; rfl
  have hLeft : j.leftCLM (C z)∈rightArgumentDomain (stateBase A j.left) := hCL z ▸ hL
  have hUa : DifferentiableAt ℂ U (C z) :=
    ((hW.holomorphic _ a ha _ _ hLeft).differentiableAt
      ((rightArgumentDomain_open (state_props hA j.left).open').mem_nhds hLeft)).comp
      (C z) (j.leftCLM : (Fin k→ℂ)→L[ℂ](Fin j.left→ℂ)).differentiableAt
  have hShift : j.centerCLM z-2*realComplex a∈openHalf := by
    change 0<(j.centerCLM z-2*realComplex a).re
    simpa [realComplex,c] using sub_pos.mpr hac
  have hTa : DifferentiableAt ℂ T z :=
    (((intrinsicHol_semigroup h.reflectedTimeData).2.2.2.1 _ hShift).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hShift)).comp z
      ((j.centerCLM : (Fin k→ℂ)→L[ℂ]ℂ).differentiableAt.sub_const (2*realComplex a))
  have hWa : DifferentiableAt ℂ (fun q : Fin k→ℂ =>
      W j.right a (j.middleSpace x,j.rightSpace x) (j.rightCLM q)) z :=
    ((hW.holomorphic _ a ha (j.middleSpace x,j.rightSpace x) _ hR).differentiableAt
      ((rightArgumentDomain_open (state_props hA j.right).open').mem_nhds hR)).comp z
      (j.rightCLM : (Fin k→ℂ)→L[ℂ](Fin j.right→ℂ)).differentiableAt
  have hRa : DifferentiableAt ℂ R z := hTa.clm_apply hWa
  have hFixed := reflected_inner_differentiableAt C CR hCC hUa hRa
  apply (hFixed.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hD.mem_nhds hz,
    (isOpen_lt continuous_const (Complex.continuous_re.comp j.centerCLM.continuous)).mem_nhds hac] with w hw hwa
  obtain ⟨⟨hl,hr⟩,hc'⟩ := (cutAngle_iff j).mp hw
  symm
  change inner ℂ (U (C w)) (R w)=nativeCut h W j x w
  rw [nativeCut,fullGap_eq_of_anchor _ _ _
    (fun b s hb => hW.advance _ b s _ _ hb hl)
    (fun b s hb => hW.advance _ b s _ _ hb hr) ha hc' hwa.le]
  exact congrArg (fun v => inner ℂ v (R w)) (congrArg (W j.left a (0,j.leftSpace x)) (hCL w))

set_option maxHeartbeats 400000 in
/-- The cut coefficient has joint continuity in the actual spatial
variables and all complex internal and central times. -/
theorem nativeCut_joint {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData}
    {A : (k : ℕ)→Set (Fin k→ℝ)} (hA : ∀ k,AngleProps (A k))
    {J : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ}
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hW : NativeStageData h V A J W) {k : ℕ} (j : TimeCut k) :
    ContinuousOn (fun q : (Fin k→SpatialGap)×(Fin k→ℂ) => nativeCut h W j q.1 q.2)
      (univ×ˢrightArgumentDomain (cutBase A j)) := by
  let D := rightArgumentDomain (cutBase A j)
  let S := (univ : Set (Fin k→SpatialGap))×ˢD
  have hS : IsOpen S := isOpen_univ.prod (rightArgumentDomain_open (cut_props hA j).open')
  let L : (Fin k→ℂ)→L[ℂ](Fin j.left→ℂ) := j.leftCLM
  let R : (Fin k→ℂ)→L[ℂ](Fin j.right→ℂ) := j.rightCLM
  let T : (Fin k→ℂ)→L[ℂ]ℂ := j.centerCLM
  have hSpaceL : Continuous (j.leftSpace : (Fin k→SpatialGap)→_) := by
    apply continuous_pi; intro i; exact (continuous_apply _).neg
  have hSpaceR : Continuous (j.rightSpace : (Fin k→SpatialGap)→_) := by
    apply continuous_pi; intro i; exact continuous_apply _
  have hSpaceM : Continuous (j.middleSpace : (Fin k→SpatialGap)→_) := continuous_apply _
  let U (a : ℝ≥0) (q : (Fin k→SpatialGap)×(Fin k→ℂ)) := W j.left a (0,j.leftSpace q.1) (star (L q.2))
  let V' (a : ℝ≥0) (q : (Fin k→SpatialGap)×(Fin k→ℂ)) := W j.right a (j.middleSpace q.1,j.rightSpace q.1) (R q.2)
  have hUC (a : ℝ≥0) (ha : 0<a) : ContinuousOn (U a) S := by
    let EL (q : (Fin k→SpatialGap)×(Fin k→ℂ)) : ℝ≥0×PacketSpace j.left×(Fin j.left→ℂ) :=
      (a,(0,j.leftSpace q.1),star (L q.2))
    have hEL : Continuous EL :=
      continuous_const.prodMk ((continuous_const.prodMk (hSpaceL.comp continuous_fst)).prodMk
        (continuous_star.comp (L.continuous.comp continuous_snd)))
    have hLm : MapsTo EL S (Ioi (0:ℝ≥0)×ˢ((univ : Set (PacketSpace j.left))×ˢrightArgumentDomain (stateBase A j.left))) :=
      fun q hq => ⟨ha,mem_univ _,((cutAngle_iff j).mp hq.2).1.1⟩
    exact (hW.joint j.left).comp hEL.continuousOn hLm
  have hVC (a : ℝ≥0) (ha : 0<a) : ContinuousOn (V' a) S := by
    let ER (q : (Fin k→SpatialGap)×(Fin k→ℂ)) : ℝ≥0×PacketSpace j.right×(Fin j.right→ℂ) :=
      (a,(j.middleSpace q.1,j.rightSpace q.1),R q.2)
    have hER : Continuous ER :=
      continuous_const.prodMk (((hSpaceM.comp continuous_fst).prodMk
        (hSpaceR.comp continuous_fst)).prodMk (R.continuous.comp continuous_snd))
    have hRm : MapsTo ER S (Ioi (0:ℝ≥0)×ˢ((univ : Set (PacketSpace j.right))×ˢrightArgumentDomain (stateBase A j.right))) :=
      fun q hq => ⟨ha,mem_univ _,((cutAngle_iff j).mp hq.2).1.2⟩
    exact (hW.joint j.right).comp hER.continuousOn hRm
  have hU' (q : (Fin k→SpatialGap)×(Fin k→ℂ)) (hq : q∈S) (a b : ℝ≥0) (ha : 0<a) :
      U (a+b) q=intrinsicT_reflected h.reflectedTimeData b (U a q) :=
    hW.advance j.left a b (0,j.leftSpace q.1) _ ha ((cutAngle_iff j).mp hq.2).1.1
  have hV' (q : (Fin k→SpatialGap)×(Fin k→ℂ)) (hq : q∈S) (a b : ℝ≥0) (ha : 0<a) :
      V' (a+b) q=intrinsicT_reflected h.reflectedTimeData b (V' a q) :=
    hW.advance j.right a b (j.middleSpace q.1,j.rightSpace q.1) _ ha ((cutAngle_iff j).mp hq.2).1.2
  exact fullGap_continuousOn_parametric h.reflectedTimeData S hS U V' hUC hVC hU' hV'
    (fun q=>T q.2) (T.continuous.comp continuous_snd) (fun q hq => ((cutAngle_iff j).mp hq.2).2)

/-- The cut's real restriction is precisely the original density, by
the same half-anchor identity already used for the first axis. -/
theorem nativeCut_real {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    {A : (k : ℕ)→Set (Fin k→ℝ)}
    {J : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ}
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hW : NativeStageData h V A J W) {k : ℕ} (j : TimeCut k)
    (x : Fin k→SpatialGap) (t : Fin k→ℝ) (ht : ∀ i,0<t i) :
    nativeCut h W j x (realVectorCutoff t)=actualRealSchwinger h t x := by
  have hL : star (j.leftCLM (realVectorCutoff t))=realVectorCutoff (axisLeft j t) := by
    funext i
    change (starRingEnd ℂ) ((axisLeft j t i:ℝ):ℂ)=_
    exact Complex.conj_ofReal _
  have hR : j.rightCLM (realVectorCutoff t)=realVectorCutoff (axisRight j t) := rfl
  rw [nativeCut,hL,hR]
  change fullGap h.reflectedTimeData (fun a=>W j.left a (0,j.leftSpace x) (realVectorCutoff (axisLeft j t)))
    (fun a=>W j.right a (j.middleSpace x,j.rightSpace x) (realVectorCutoff (axisRight j t)))
    (t (axisMiddle j):ℂ)=_
  exact nativeAxisRaw_real h.reflectedTimeData (fun k x t=>actualRealSchwinger h t x)
    (fun m a p t=>W m a p (realVectorCutoff t))
    (fun m a s ha p t ht=>by
      rw [hW.real m (a+s) p t (lt_of_lt_of_le ha (self_le_add_right _ _)) ht,hW.real m a p t ha ht]
      exact hV.advance a s p t ha ht)
    (fun m n a ha p q t v ht hv=>by
      rw [hW.real m a p t ha ht,hW.real n a q v ha hv]
      simpa only [two_mul,independentCutSpace] using hV.gram a a p q t v ha ha ht hv)
    j x t ht

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
