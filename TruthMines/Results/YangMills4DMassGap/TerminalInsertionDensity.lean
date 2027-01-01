/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TerminalLogPath
import Mathlib.Tactic

/-! # Literal normalized insertion density

The residual action is a finite sum of local terms, and the
monomer-subtracted weights are the actual finite objects of the
hard-core graph. Normalized action and polymer insertions use
the native partition, and mark each local term at all of its
support sites with reciprocal support cardinality. Their sum
equals the actual partition logarithmic derivative. -/

@[expose] public noncomputable section
open Set Filter Finset MeasureTheory
open scoped Topology
open TruthMines.Core.Probability.StatMech
namespace TruthMines.Results.YangMills4DMassGap.TerminalSignedGas

variable {A B X Ω:Type*}[DecidableEq A][Fintype A][DecidableEq B][DecidableEq X]
  [Fintype X][MeasurableSpace Ω]

def normalizedActionInsertion (μ:Measure Ω)(G:SimpleGraph A)(Λ:Finset A)
    (u:Ω→InterpolationParams A)(R:Ω→ℂ)(t:ℂ):ℂ:=
  (∫ x,R x*interpWeight G Λ t (u x) ∂μ)/terminalPartition μ G Λ u t

def polymerInsertionIntegrand (G:SimpleGraph A)(Λ:Finset A)(p:A)(t:ℂ)
    (u:InterpolationParams A):ℂ:=
  u.1*Complex.exp (-t*u.2.1)* (u.2.2 p*scaledGas G (afterInsertion G Λ p) u.2.2 t)

def normalizedPolymerInsertion (μ:Measure Ω)(G:SimpleGraph A)(Λ:Finset A)
    (u:Ω→InterpolationParams A)(p:A)(t:ℂ):ℂ:=
  (∫ x,polymerInsertionIntegrand G Λ p t (u x) ∂μ)/terminalPartition μ G Λ u t

private theorem integrable_cont_bounded {E:Type*}[NormedAddCommGroup E][ProperSpace E]
    [MeasurableSpace E][BorelSpace E] (μ:Measure Ω)[IsFiniteMeasure μ]
    (v:Ω→E)(hv:Measurable v){M:ℝ}(hb:∀ᵐ x ∂μ,‖v x‖≤M)
    (f:E→ℂ)(hf:Continuous f):Integrable (fun x=>f (v x)) μ:=by
  obtain ⟨C,hC⟩:=((isCompact_closedBall (0:E) M).image hf).isBounded.exists_norm_le
  refine (integrable_const C).mono' (hf.measurable.comp hv).aestronglyMeasurable ?_
  filter_upwards [hb] with x hx
  exact hC _ ⟨v x,by simpa using hx,rfl⟩

omit [DecidableEq A] [DecidableEq B] in
theorem terminalPartitionRate_insertions (μ:Measure Ω)[IsFiniteMeasure μ]
    (G:SimpleGraph A)(Λ:Finset A)(u:Ω→InterpolationParams A)
    (hu:Measurable u){M:ℝ}(hb:∀ᵐ x ∂μ,‖u x‖≤M)
    (F:Finset B)(R:B→Ω→ℂ)(hR:∀ b∈F,Measurable (R b))
    (hRb:∀ b∈F,∃ C:ℝ,∀ᵐ x ∂μ,‖R b x‖≤C)
    (hSum:∀ᵐ x ∂μ,(u x).2.1=∑ b∈F,R b x)(t:ℂ):
    terminalPartitionRate μ G Λ u t/terminalPartition μ G Λ u t=
      -(∑ b∈F,normalizedActionInsertion μ G Λ u (R b) t)+
      ∑ p∈Λ,normalizedPolymerInsertion μ G Λ u p t:=by
  have hA(b:B)(hb':b∈F):Integrable (fun x=>R b x*interpWeight G Λ t (u x)) μ:=by
    obtain ⟨C,hC⟩:=hRb b hb'
    let v:=fun x=>(R b x,u x)
    have hv:Measurable v:=(hR b hb').prodMk hu
    have hbound:∀ᵐ x ∂μ,‖v x‖≤max C M:=by
      filter_upwards [hC,hb] with x hx hy
      exact max_le (hx.trans (le_max_left _ _)) (hy.trans (le_max_right _ _))
    have hc:Continuous (fun v:ℂ×InterpolationParams A=>v.1*interpWeight G Λ t v.2):=
      continuous_fst.mul ((interpWeight_joint_continuous G Λ).comp
        (continuous_const.prodMk continuous_snd))
    exact integrable_cont_bounded μ v hv hbound _ hc
  have hP(p:A):Integrable (fun x=>polymerInsertionIntegrand G Λ p t (u x)) μ:=by
    apply integrable_cont_bounded μ u hu hb
    unfold polymerInsertionIntegrand scaledGas polymerPartition
    fun_prop
  have hi:(fun x=>interpRate G Λ t (u x))=ᵐ[μ]
      fun x=>-(∑ b∈F,R b x*interpWeight G Λ t (u x))+
        ∑ p∈Λ,polymerInsertionIntegrand G Λ p t (u x):=by
    filter_upwards [hSum] with x hx
    simp only [interpRate,interpWeight,polymerInsertionIntegrand,mul_add,←mul_sum,
      hx,←Finset.sum_mul]
    ring
  have ha:Integrable (fun x=>∑ b∈F,R b x*interpWeight G Λ t (u x)) μ:=
    integrable_finsetSum F hA
  have hp:Integrable (fun x=>∑ p∈Λ,polymerInsertionIntegrand G Λ p t (u x)) μ:=
    integrable_finsetSum Λ (fun p _=>hP p)
  have hI: (∫ x,-(∑ b∈F,R b x*interpWeight G Λ t (u x))+
           ∑ p∈Λ,polymerInsertionIntegrand G Λ p t (u x) ∂μ)=
      -(∫ x,∑ b∈F,R b x*interpWeight G Λ t (u x) ∂μ)+
        ∫ x,∑ p∈Λ,polymerInsertionIntegrand G Λ p t (u x) ∂μ:=by
    simpa only [Pi.neg_apply,integral_neg] using integral_add ha.neg hp
  unfold terminalPartitionRate normalizedActionInsertion normalizedPolymerInsertion
  rw [integral_congr_ae hi,hI,integral_finsetSum F hA,integral_finsetSum Λ (fun p _=>hP p),
    add_div,neg_div,Finset.sum_div,Finset.sum_div]

/-- Each local insertion is marked at every site of its support. -/
def siteInsertionSum {C:Type*}(F:Finset C)(support:C→Finset X)(a:C→ℂ)(x:X):ℂ:=
  ∑ v∈F,if x∈support v then a v/(support v).card else 0

theorem siteInsertionSum_total {C:Type*}(F:Finset C)(support:C→Finset X)(a:C→ℂ)
    (hs:∀ v∈F,(support v).Nonempty):
    ∑ x:X,siteInsertionSum F support a x=∑ v∈F,a v:=by
  classical
  unfold siteInsertionSum
  rw [sum_comm]
  refine sum_congr rfl fun v hv=>?_
  rw [←sum_filter]
  have hf:(Finset.univ:Finset X).filter (fun x=>x∈support v)=support v:=by ext x;simp
  rw [hf,sum_const,nsmul_eq_mul]
  have hc:(support v).card≠0:=card_ne_zero.mpr (hs v hv)
  field_simp

def terminalSiteDensity (μ:Measure Ω)(G:SimpleGraph A)(Λ:Finset A)
    (u:Ω→InterpolationParams A)(F:Finset B)(R:B→Ω→ℂ)
    (s:B→Finset X)(k:A→Finset X)(x:X)(t:ℂ):ℂ:=
  -siteInsertionSum F s (fun b=>normalizedActionInsertion μ G Λ u (R b) t) x+
    siteInsertionSum Λ k (fun p=>normalizedPolymerInsertion μ G Λ u p t) x

omit [DecidableEq A] [DecidableEq B] in
theorem terminalRate_eq_siteDensity (μ:Measure Ω)[IsFiniteMeasure μ]
    (G:SimpleGraph A)(Λ:Finset A)(u:Ω→InterpolationParams A)
    (hu:Measurable u){M:ℝ}(hb:∀ᵐ x ∂μ,‖u x‖≤M)
    (F:Finset B)(R:B→Ω→ℂ)(hR:∀ b∈F,Measurable (R b))
    (hRb:∀ b∈F,∃ C:ℝ,∀ᵐ x ∂μ,‖R b x‖≤C)
    (hSum:∀ᵐ x ∂μ,(u x).2.1=∑ b∈F,R b x)
    (s:B→Finset X)(k:A→Finset X)
    (hs:∀ b∈F,(s b).Nonempty)(hk:∀ p∈Λ,(k p).Nonempty)(t:ℂ):
    terminalPartitionRate μ G Λ u t/terminalPartition μ G Λ u t=
      ∑ x:X,terminalSiteDensity μ G Λ u F R s k x t:=by
  rw [terminalPartitionRate_insertions μ G Λ u hu hb F R hR hRb hSum]
  unfold terminalSiteDensity
  rw [sum_add_distrib,sum_neg_distrib,siteInsertionSum_total _ _ _ hs,siteInsertionSum_total _ _ _ hk]

end TruthMines.Results.YangMills4DMassGap.TerminalSignedGas
end
