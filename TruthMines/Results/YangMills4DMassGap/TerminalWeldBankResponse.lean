/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TerminalWeldResponse
import Mathlib.Tactic

/-! Every actual common-bank L1 limit has bounded nonnegative
representatives, independently of the choice of its subsequence.
The proof takes a further common-bank extraction and uses actual
L1 uniqueness, not merely equality of the scalar partition values. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory Finset
open scoped Topology BoundedContinuousFunction
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.Probability.StatMech
open TruthMines.Results.YangMills4DMassGap.MandatoryCover
open TruthMines.Results.YangMills4DMassGap.TerminalPrecompactness
namespace TruthMines.Results.YangMills4DMassGap.TwoSeam

private theorem L1_unique_of_common_sequence {Ω:Type*}[MeasurableSpace Ω]
    (μ:Measure Ω)(q:ℕ→Ω→ℝ)(f g:Ω→ℝ)
    (hq:∀ n,Integrable (q n) μ)(hf:Integrable f μ)(hg:Integrable g μ)
    (h1:Tendsto (fun n=>∫ x,|q n x-f x| ∂μ) atTop (𝓝 0))
    (h2:Tendsto (fun n=>∫ x,|q n x-g x| ∂μ) atTop (𝓝 0)):
    f=ᵐ[μ]g:=by
  have hInt:Integrable (fun x=>|f x-g x|) μ:=(hf.sub hg).abs
  have hle(n:ℕ):(∫ x,|f x-g x| ∂μ)≤
      (∫ x,|q n x-f x| ∂μ)+(∫ x,|q n x-g x| ∂μ):=by
    have ha:Integrable (fun x=>|q n x-f x|) μ:=((hq n).sub hf).abs
    have hb:Integrable (fun x=>|q n x-g x|) μ:=((hq n).sub hg).abs
    rw [←integral_add ha hb]
    refine integral_mono hInt (ha.add hb) fun x=>?_
    change |f x-g x|≤|q n x-f x|+|q n x-g x|
    rw [show f x-g x=(f x-q n x)+(q n x-g x) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_sub_comm (f x) (q n x)])
  have hz: (∫ x,|f x-g x| ∂μ)=0:=
    le_antisymm (by simpa only [add_zero] using ge_of_tendsto (h1.add h2) (Eventually.of_forall hle))
      (integral_nonneg fun _=>abs_nonneg _)
  have H: (fun x=>|f x-g x|)=ᵐ[μ]0 :=
    (integral_eq_zero_iff_of_nonneg (fun _=>abs_nonneg _) hInt).mp hz
  exact H.mono fun x hx=>sub_eq_zero.mp (abs_eq_zero.mp hx)

private theorem terminalBoundedRepresentative {Ω X P:Type*}
    [TopologicalSpace Ω][CompactSpace Ω][MeasurableSpace Ω][BorelSpace Ω]
    [DecidableEq X]
    (polymers:Finset P)(support:P→Finset X)(bad:Ω→Finset X)
    (hbad:∀ Γ,MeasurableSet {x | bad x⊆covered support Γ})
    (A:Ω→ᵇℝ)(K:P→Ω→ᵇℝ):
    Measurable (terminalDensity polymers support bad A K) ∧
      ∃ B≥0,∀ x,|terminalDensity polymers support bad A K x|≤B:=by
  classical
  let S : Finset (Finset P) := polymers.powerset.filter fun (Γ:Finset P)=>(supportGraph support).IsIndepSet (Γ:Set P)
  have hF:terminalDensity polymers support bad A K=
      fun x=>∑ Γ∈S,Set.indicator {y | bad y⊆covered support Γ} (weightedFamily A K Γ) x:=
    terminalDensity_eq_indicator_fun _ _ _ _ _
  rw [hF]
  refine ⟨Finset.measurable_sum _ (fun Γ _=>((weightedFamily A K Γ).continuous.measurable).indicator (hbad Γ)),
    ∑ Γ∈S,‖weightedFamily A K Γ‖,sum_nonneg (fun Γ _=>norm_nonneg _),fun x=>?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Γ _=>?_)
  rw [Set.indicator_apply]
  split
  · simpa only [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (weightedFamily A K Γ) x
  · simp

variable {I J:Type*}{X:I→Type*}[∀ i,TopologicalSpace (X i)]
  [Countable I][∀ i,CompactSpace (X i)]

variable (L:ℕ)(Ksp:Fin 3→ℕ)[NeZero L][NeZero (2*L)]
  [∀ i,NeZero (shortLengths L Ksp i)][∀ i,NeZero (shortLengths (2*L) Ksp i)]

def pairLengths (b:Bool):Fin 4→ℕ:=if b then shortLengths (2*L) Ksp else shortLengths L Ksp

instance pairLengths_neZero (b:Bool)(i:Fin 4):NeZero (pairLengths L Ksp b i):=by
  cases b
  · change NeZero (shortLengths L Ksp i)
    infer_instance
  · change NeZero (shortLengths (2*L) Ksp i)
    infer_instance

omit [NeZero L] [NeZero (2*L)] in
theorem bank_actual_limit_representatives
    (D:∀ b,TorusData X (pairLengths L Ksp b))(K:ℕ→KernelBank X)
    (hb:∀ i,∃ M:ℝ,∀ n,‖K n i‖≤M)
    (he:∀ i,Equicontinuous ((↑):(range (fun n=>K n i))→X i→ℝ))
    (hbound:∀ n b q V,‖(D b).polymerKernel (K n) q V‖≤‖(D b).z q‖)
    (hnonneg:∀ n b,∀ᵐ V∂configHaar 2 (pairLengths L Ksp b),0≤(D b).density (K n) V)
    (hdefect:∀ n,0≤2*Real.log ((D false).partition (K n))-Real.log ((D true).partition (K n)))
    (P:ActualDensityPair L Ksp)
    (hP:SimultaneousLimit
      (fun n=>bankDensityPair (J:=Unit) (Ls:=fun _=>pairLengths L Ksp) (fun _ b=>D b)
        (K n) () (hbound n) (hnonneg n)) P):
    Nonempty (BoundedDensityRepresentatives L Ksp P):=by
  obtain ⟨φ,hφ,hP⟩:=hP
  let K' := fun n=>K (φ n)
  have hb' (i:I):∃ M:ℝ,∀ n,‖K' n i‖≤M:=by
    obtain ⟨M,hM⟩:=hb i
    exact ⟨M,fun n=>hM (φ n)⟩
  have he' (i:I):Equicontinuous ((↑):(range (fun n=>K' n i))→X i→ℝ):=by
    let f : Set.range (fun n=>K' n i)→Set.range (fun n=>K n i) :=
      fun q=>⟨q.1,by obtain ⟨n,hn⟩:=q.2;exact ⟨φ n,hn⟩⟩
    exact (he i).comp f
  obtain ⟨ψ,Kl,hψ,_,_,hlim,_⟩:=terminal_precompactness
    (J := Unit) (Ls := fun _=>pairLengths L Ksp) (fun _ b=>D b) K' hb' he'
    (fun n _=>hbound (φ n)) (fun n _=>hnonneg (φ n)) (fun n _=>hdefect (φ n))
  have hnon (b:Bool):∀ᵐ V∂configHaar 2 (pairLengths L Ksp b),0≤(D b).density Kl V:=
    uniform_nonneg_ae _ (fun n=>hnonneg (φ (ψ n)) b) (hlim () b).1
  have hs:=L1_unique_of_common_sequence (configHaar 2 (shortLengths L Ksp))
    (fun n=>(D false).density (K (φ (ψ n)))) P.short ((D false).density Kl)
    (fun n=>(D false).density_integrable _) P.short_integrable ((D false).density_integrable Kl)
    (hP.1.comp hψ.tendsto_atTop) (hlim () false).2.1
  have hd:=L1_unique_of_common_sequence (configHaar 2 (shortLengths (2*L) Ksp))
    (fun n=>(D true).density (K (φ (ψ n)))) P.double ((D true).density Kl)
    (fun n=>(D true).density_integrable _) P.double_integrable ((D true).density_integrable Kl)
    (hP.2.comp hψ.tendsto_atTop) (hlim () true).2.1
  have hbnd(b:Bool):Measurable ((D b).density Kl)∧∃ B≥0,∀ q,|(D b).density Kl q|≤B:=
    terminalBoundedRepresentative (D b).polymers (D b).support (D b).bad (D b).bad_measurable
      ((D b).action Kl) ((D b).polymerKernel Kl)
  obtain ⟨hms,Bs,hBs,hbs⟩:=hbnd false
  obtain ⟨hmd,Bd,hBd,hbd⟩:=hbnd true
  refine ⟨{
    short:=fun q=>max 0 ((D false).density Kl q)
    double:=fun q=>max 0 ((D true).density Kl q)
    short_ae:=?_
    double_ae:=?_
    short_measurable:=measurable_const.max hms
    double_measurable:=measurable_const.max hmd
    short_nonneg:=fun _=>le_max_left _ _
    double_nonneg:=fun _=>le_max_left _ _
    B:=max Bs Bd
    B_nonneg:=hBs.trans (le_max_left _ _)
    short_bound:=?_
    double_bound:=?_ }⟩
  · have h : (fun q=>max 0 ((D false).density Kl q))=ᵐ[configHaar 2 (shortLengths L Ksp)] (D false).density Kl := by
      filter_upwards [hnon false] with q hq
      exact max_eq_right hq
    exact h.trans hs.symm
  · have h : (fun q=>max 0 ((D true).density Kl q))=ᵐ[configHaar 2 (shortLengths (2*L) Ksp)] (D true).density Kl := by
      filter_upwards [hnon true] with q hq
      exact max_eq_right hq
    exact h.trans hd.symm
  · exact fun q=>(max_le hBs ((le_abs_self _).trans (hbs q))).trans (le_max_left _ _)
  · exact fun q=>(max_le hBd ((le_abs_self _).trans (hbd q))).trans (le_max_right _ _)


theorem bank_actual_strict_weld
    (D:∀ b,TorusData X (pairLengths L Ksp b))(K:ℕ→KernelBank X)
    (hb:∀ i,∃ M:ℝ,∀ n,‖K n i‖≤M)
    (he:∀ i,Equicontinuous ((↑):(Set.range (fun n=>K n i))→X i→ℝ))
    (hbound:∀ n b q V,‖(D b).polymerKernel (K n) q V‖≤‖(D b).z q‖)
    (hnonneg:∀ n b,∀ᵐ V∂configHaar 2 (pairLengths L Ksp b),0≤(D b).density (K n) V)
    (hdefect:∀ n,0≤2*Real.log ((D false).partition (K n))-Real.log ((D true).partition (K n))) :
    let F:=fun n=>bankDensityPair (J:=Unit) (Ls:=fun _=>pairLengths L Ksp) (fun _ b=>D b)
        (K n) () (hbound n) (hnonneg n)
    (∃ N0:ℕ,sSup ((fun n=>(F n).defect) '' Ici N0)<(3/50:ℝ)) ↔
      (∃ η>0,∀ P,SimultaneousLimit F P→∃ b,IsBoundaryResponse L Ksp P b ∧ b≤(3/25:ℝ)-η) :=by
  let F:=fun n=>bankDensityPair (J:=Unit) (Ls:=fun _=>pairLengths L Ksp) (fun _ b=>D b)
        (K n) () (hbound n) (hnonneg n)
  have hPre:SimultaneousPrecompact F:=bankDensityPairs_precompact
    (J:=Unit) (Ls:=fun _=>pairLengths L Ksp) (fun _ b=>D b) K hb he
    (fun n _=>hbound n) (fun n _=>hnonneg n) (fun n _=>hdefect n) ()
  exact strict_weld_actual_response_iff L Ksp F hPre
    (bank_actual_limit_representatives L Ksp D K hb he hbound hnonneg hdefect)

end TruthMines.Results.YangMills4DMassGap.TwoSeam
end
