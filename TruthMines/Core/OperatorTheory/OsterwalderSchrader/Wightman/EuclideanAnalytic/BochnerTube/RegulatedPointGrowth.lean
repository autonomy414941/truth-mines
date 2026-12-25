module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.RegulatedMinkowskiPoints

/-! Strong continuity and polynomial norm bounds for the actual
positive-cutoff Minkowski Hilbert vectors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter Complex MeasureTheory
open scoped Topology BigOperators NNReal InnerProductSpace SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

private theorem continuous_absoluteNativeSpace (k : ℕ) :
    Continuous (absoluteNativeSpace : AbsoluteTuple (k+1)→PacketSpace k) := by
  have hFirst : Continuous (fun x : AbsoluteTuple (k+1)=>spatialPart (x 0)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3=>ℝ)).comp
      (continuous_pi fun i => (PiLp.continuous_apply 2 _ i.succ).comp (continuous_apply 0))
  exact hFirst.prodMk (continuous_snd.comp (absoluteRead k).continuous)

private theorem continuous_absoluteNativeTime (k : ℕ) (e : ℝ) :
    Continuous (absoluteNativeTime e : AbsoluteTuple (k+1)→(Fin k→ℂ)) := by
  apply continuous_pi
  intro i
  exact continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp
    ((continuous_apply i).comp (continuous_fst.comp (absoluteRead k).continuous))))

/-- Strong continuity suffices for the imaginary-time unitary action on
the varying native vectors; operator-norm continuity at imaginary time
is neither assumed nor needed. -/
theorem regulated_point_continuous {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {T : TimeTubeFamily}
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hW : FullNativePacketsData h T W) (k : ℕ) {e : ℝ} (he : 0<e) :
    Continuous (regulatedMinkowskiPoint h W e : AbsoluteTuple (k+1)→Hilb h.reflectedTimeData) := by
  let P := AbsoluteTuple (k+1)
  let U (x : P) := W k (pointAnchor e) (absoluteNativeSpace x) (absoluteNativeTime e x)
  let Z (x : P) := timePhase (x 0 0)
  let B := intrinsicHol h.reflectedTimeData
  let E (x : P) := (pointAnchor e,absoluteNativeSpace x,absoluteNativeTime e x)
  have hE : Continuous E := continuous_const.prodMk
    ((continuous_absoluteNativeSpace k).prodMk (continuous_absoluteNativeTime k e))
  have hEm : MapsTo E univ (Ioi (0:ℝ≥0)×ˢ((univ : Set (PacketSpace k))×ˢpositiveProductTube k)) :=
    fun x _=>⟨pointAnchor_pos he,mem_univ _,absoluteNativeTime_mem he x⟩
  have hU : Continuous U := continuousOn_univ.mp ((hW.joint k).comp hE.continuousOn hEm)
  have hZ : Continuous Z := continuous_const.mul (Complex.continuous_ofReal.comp
    ((PiLp.continuous_apply 2 _ 0).comp (continuous_apply 0)))
  have hS := intrinsicHol_semigroup h.reflectedTimeData
  have hz (x : P) : Z x∈closedHalf := timePhase_closed _
  have hB (x : P) : ‖B (Z x)‖≤1 := hS.1 _ (hz x)
  apply continuous_iff_continuousAt.mpr
  intro x
  have hFixed : Continuous (fun y : P=>B (Z y) (U x)) :=
    continuousOn_univ.mp ((hS.2.2.2.2.1 (U x)).comp hZ.continuousOn (fun y _=>hz y))
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ₁,hδ₁,h₁⟩ := Metric.continuousAt_iff.mp (hU.continuousAt (x:=x)) (ε/2) (by positivity)
  obtain ⟨δ₂,hδ₂,h₂⟩ := Metric.continuousAt_iff.mp (hFixed.continuousAt (x:=x)) (ε/2) (by positivity)
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro y hy
  have h₁' : dist (U y) (U x)<ε/2 := h₁ (hy.trans_le (min_le_left _ _))
  have h₂' : dist (B (Z y) (U x)) (B (Z x) (U x))<ε/2 := h₂ (hy.trans_le (min_le_right _ _))
  rw [dist_eq_norm] at h₁' h₂' ⊢
  change ‖B (Z y) (U y)-B (Z x) (U x)‖<ε
  calc
    _ = ‖B (Z y) (U y-U x)+(B (Z y) (U x)-B (Z x) (U x))‖ := by rw [map_sub]; congr 1; abel
    _ ≤ ‖B (Z y) (U y-U x)‖+‖B (Z y) (U x)-B (Z x) (U x)‖ := norm_add_le _ _
    _ ≤ ‖U y-U x‖+‖B (Z y) (U x)-B (Z x) (U x)‖ :=
      by linarith [((B (Z y)).le_opNorm (U y-U x)).trans (mul_le_of_le_one_left (norm_nonneg _) (hB y))]
    _ < ε := by linarith

private theorem mixedRealCutoffs_same (m n : ℕ) (e : ℝ) :
    mixedRealCutoffs m n e e=fun _=>e := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [mixedRealCutoffs]
  · refine Fin.cases ?_ (fun j=>?_) j
    · simp only [mixedRealCutoffs,Fin.append_right,Fin.cons_zero]; ring
    · simp [mixedRealCutoffs]

private theorem norm_joined_self_le {m : ℕ} (x : AbsoluteTuple (m+1)) :
    ‖normalizedJoinedSlots x x‖≤‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
  intro i
  change ‖Fin.append (fun j : Fin (m+1)=>x j.rev) x (Fin.cast (normalizedCutSlots_arity m m) i)‖≤‖x‖
  refine Fin.addCases (fun j=>?_) (fun j=>?_) (Fin.cast (normalizedCutSlots_arity m m) i)
  · simp only [Fin.append_left]; exact norm_le_pi_norm x _
  · simp only [Fin.append_right]; exact norm_le_pi_norm x _

/-- For fixed positive cutoff the actual Hilbert point norm has a
polynomial bound in the full absolute tuple norm, obtained directly
from the true scalar reflected diagonal and the existing joint tube
bound. This is enough for genuine Schwartz Bochner smearing. -/
theorem regulated_point_norm_bound {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {T : TimeTubeFamily}
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hW : FullNativePacketsData h T W) (m : ℕ) {e : ℝ} (he : 0<e) :
    ∃ C : ℝ,0≤C ∧ ∃ N : ℕ,∀ x : AbsoluteTuple (m+1),
      ‖regulatedMinkowskiPoint h W e x‖≤C*(1+‖x‖)^N := by
  let k := m+(m+1)
  let z : Fin k→ℂ := realVectorCutoff (fun _=>e)
  let p := T.order*k
  let C := (T.amplitude*Real.exp (T.rate*(k:ℝ)^2)*(2*(1+2*(k:ℝ)))^p)*
    (1+‖z‖)^p*(1+∑ i,(z i).re⁻¹)^p
  have hz : z∈positiveProductTube k := realVectorCutoff_mem (fun _=>he)
  have hC : 0≤C := by
    have hSum : 0≤∑ i,(z i).re⁻¹ := Finset.sum_nonneg fun i _=>inv_nonneg.mpr (hz i).le
    have hAmp := T.amplitude_pos
    dsimp [C]; positivity
  refine ⟨1+C,by positivity,2*p,fun x=>?_⟩
  have hGram := congrArg norm (regulated_point_gram h hW he he x x)
  rw [mixedRealCutoffs_same,inner_self_eq_norm_sq_to_K (𝕜:=ℂ),norm_pow] at hGram
  change ‖((‖regulatedMinkowskiPoint h W e x‖:ℝ):ℂ)‖^2 = ‖absoluteValue T k z (normalizedJoinedSlots x x)‖ at hGram
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hGram
  have hb := absoluteValue_bound T k z hz (normalizedJoinedSlots x x)
  rw [←hGram] at hb
  change ‖regulatedMinkowskiPoint h W e x‖^2≤C*(1+‖normalizedJoinedSlots x x‖)^(2*p) at hb
  have hB : ‖regulatedMinkowskiPoint h W e x‖^2≤C*(1+‖x‖)^(2*p) :=
    hb.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith [norm_joined_self_le x]) _) hC)
  have hPow : 1≤(1+‖x‖)^(2*p) := one_le_pow₀ (by linarith [norm_nonneg x])
  nlinarith [sq_nonneg (‖regulatedMinkowskiPoint h W e x‖-1)]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
