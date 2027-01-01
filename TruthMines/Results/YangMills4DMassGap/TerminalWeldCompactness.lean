/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TerminalPrecompactness
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic

/-! # Attainment of the terminal limsup on all simultaneous density limits

Compactness means positive-partition L¹ convergence of actual integrable
density functions along a further subsequence of every subsequence.
No selected accumulation point is privileged. The strict threshold is
eventual in N, not a bound from an arbitrarily prescribed finite index. -/

@[expose] public noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology
namespace TruthMines.Results.YangMills4DMassGap.TwoSeam

variable {Ωs Ωd : Type*} [MeasurableSpace Ωs] [MeasurableSpace Ωd]

structure DensityPair (μs : Measure Ωs) (μd : Measure Ωd) where
  short : Ωs → ℝ
  double : Ωd → ℝ
  short_integrable : Integrable short μs
  double_integrable : Integrable double μd
  short_pos : 0 < ∫ x, short x ∂μs
  double_pos : 0 < ∫ x, double x ∂μd

variable {μs : Measure Ωs} {μd : Measure Ωd}

def DensityPair.defect (P : DensityPair μs μd) : ℝ :=
  2*Real.log (∫ x, P.short x ∂μs)-Real.log (∫ x, P.double x ∂μd)

def L1Converges (F : ℕ → DensityPair μs μd) (P : DensityPair μs μd) (φ : ℕ → ℕ) : Prop :=
  Tendsto (fun n => ∫ x, |(F (φ n)).short x-P.short x| ∂μs) atTop (𝓝 0) ∧
  Tendsto (fun n => ∫ x, |(F (φ n)).double x-P.double x| ∂μd) atTop (𝓝 0)

def SimultaneousLimit (F : ℕ → DensityPair μs μd) (P : DensityPair μs μd) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ L1Converges F P φ

def SimultaneousPrecompact (F : ℕ → DensityPair μs μd) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (P : DensityPair μs μd),
    StrictMono ψ ∧ L1Converges F P (φ∘ψ)

private theorem integral_tendsto_of_L1_diff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (q : ℕ → Ω → ℝ) (r : Ω → ℝ)
    (hq : ∀ n, Integrable (q n) μ) (hr : Integrable r μ)
    (h : Tendsto (fun n => ∫ x, |q n x-r x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, q n x ∂μ) atTop (𝓝 (∫ x, r x ∂μ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _=>norm_nonneg _) (Eventually.of_forall fun n=>?_ )
  rw [←integral_sub (hq n) hr]
  exact norm_integral_le_integral_norm _

theorem L1Converges.defect_tendsto {F : ℕ → DensityPair μs μd}
    {P : DensityPair μs μd} {φ : ℕ → ℕ} (h : L1Converges F P φ) :
    Tendsto (fun n => (F (φ n)).defect) atTop (𝓝 P.defect) := by
  have hs := integral_tendsto_of_L1_diff μs (fun n => (F (φ n)).short) P.short
    (fun n => (F (φ n)).short_integrable) P.short_integrable h.1
  have hd := integral_tendsto_of_L1_diff μd (fun n => (F (φ n)).double) P.double
    (fun n => (F (φ n)).double_integrable) P.double_integrable h.2
  exact (tendsto_const_nhds.mul ((Real.continuousAt_log P.short_pos.ne').tendsto.comp hs)).sub
    ((Real.continuousAt_log P.double_pos.ne').tendsto.comp hd)

private theorem subseq_frequently_ge {a : ℕ→ℝ} {φ : ℕ→ℕ} (hφ : StrictMono φ)
    {b c : ℝ} (h : Tendsto (a∘φ) atTop (𝓝 b)) (hc:c<b) :
    ∃ᶠ n in atTop, c≤a n := by
  by_contra H
  have hlt : ∀ᶠ n in atTop, a n<c := by
    simpa only [Filter.not_frequently,not_le] using H
  have hlt' := hφ.tendsto_atTop.eventually hlt
  exact hc.not_ge (le_of_tendsto h (hlt'.mono fun n hn=>hn.le))

/-- Every subsequence has a genuine positive L¹ sublimit, so an
extended-real limsup is finite and is attained at a simultaneous limit.
The output includes the eventual upper bounds needed for the strict
threshold, not merely upper bounds for one selected subsequence. -/
theorem simultaneous_limsup_attained (F : ℕ → DensityPair μs μd)
    (hF : SimultaneousPrecompact F) :
    ∃ P : DensityPair μs μd, SimultaneousLimit F P ∧
      limsup (fun n => (F n).defect) atTop = P.defect ∧
      (∀ Q, SimultaneousLimit F Q → Q.defect≤P.defect) ∧
      ∀ c>P.defect,∀ᶠ n in atTop,(F n).defect<c := by
  let a := fun n => (F n).defect
  let e := fun n => (a n : EReal)
  obtain ⟨φ,hφ,hφtop⟩ := exists_seq_tendsto_limsup (u:=e) (f:=atTop)
  obtain ⟨ψ,hψ,hφψ⟩ := strictMono_subseq_of_tendsto_atTop hφtop
  obtain ⟨θ,P,hθ,hP⟩ := hF (φ∘ψ) hφψ
  let ζ := (φ∘ψ)∘θ
  have hζ : StrictMono ζ := hφψ.comp hθ
  have hA : Tendsto (a∘ζ) atTop (𝓝 P.defect) := hP.defect_tendsto
  have heA : Tendsto (e∘ζ) atTop (𝓝 (P.defect : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hA
  have heL : Tendsto (e∘ζ) atTop (𝓝 (limsup e atTop)) :=
    (hφ.comp hψ.tendsto_atTop).comp hθ.tendsto_atTop
  have heq : limsup e atTop = (P.defect : EReal) := tendsto_nhds_unique heL heA
  have hUp (c : ℝ) (hc:P.defect<c) : ∀ᶠ n in atTop,a n<c := by
    have H : ∀ᶠ n in atTop,e n<(c:EReal) :=
      eventually_lt_of_limsup_lt (by rw [heq];exact_mod_cast hc)
    exact H.mono fun n hn=>by change (a n:EReal)<(c:EReal) at hn;exact_mod_cast hn
  have hBound : (atTop : Filter ℕ).IsBoundedUnder (·≤·) a :=
    ⟨P.defect+1,(hUp _ (by linarith)).mono fun n hn=>hn.le⟩
  have hCob : (atTop : Filter ℕ).IsCoboundedUnder (·≤·) a :=
    IsCoboundedUnder.of_frequently_ge (subseq_frequently_ge hζ hA (show P.defect-1<P.defect by linarith))
  have hlimle : limsup a atTop≤P.defect := by
    by_contra! h
    let c := (P.defect+limsup a atTop)/2
    have hc : P.defect<c := by dsimp [c];linarith
    have hc' : c<limsup a atTop := by dsimp [c];linarith
    exact hc'.not_ge (limsup_le_of_le hCob ((hUp c hc).mono fun n hn=>hn.le))
  have hlimge : P.defect≤limsup a atTop :=
    le_limsup_of_le hBound fun b hb=>le_of_tendsto hA (hζ.tendsto_atTop.eventually hb)
  refine ⟨P,⟨ζ,hζ,hP⟩,le_antisymm hlimle hlimge,?_,hUp⟩
  intro Q hQ
  obtain ⟨η,hη,hQ⟩:=hQ
  by_contra! h
  let c := (P.defect+Q.defect)/2
  have hc : P.defect<c := by dsimp [c];linarith
  have hc' : c<Q.defect := by dsimp [c];linarith
  exact hc'.not_ge (le_of_tendsto hQ.defect_tendsto
    ((hη.tendsto_atTop.eventually (hUp c hc)).mono fun n hn=>hn.le))

/-- Proposition 1.1, with the real limsup as the actual maximum of
the simultaneous limiting defect values. -/
theorem simultaneous_limsup_isGreatest (F : ℕ → DensityPair μs μd)
    (hF : SimultaneousPrecompact F) :
    IsGreatest {d:ℝ | ∃ P, SimultaneousLimit F P ∧ d=P.defect}
      (limsup (fun n=>(F n).defect) atTop) := by
  obtain ⟨P,hP,hlim,hmax,_⟩:=simultaneous_limsup_attained F hF
  rw [hlim]
  exact ⟨⟨P,hP,rfl⟩,fun d ⟨Q,hQ,h⟩=>h.le.trans (hmax Q hQ)⟩

/-- After allowing a strictly positive margin and some common eventual
index, the signed boundary-response criterion is exactly equivalent
to the terminal entry bound. The response equals twice the defect;
its actual mixed-integral realization is furnished by the two-seam theorem. -/
theorem simultaneous_strict_weld_iff (F : ℕ → DensityPair μs μd)
    (hF : SimultaneousPrecompact F) (τ : ℝ) :
    (∃ N0 : ℕ, ∃ δ : ℝ, 0<δ ∧ ∀ N≥N0, (F N).defect≤τ-δ) ↔
      (∃ η : ℝ, 0<η ∧ ∀ P, SimultaneousLimit F P → 2*P.defect≤2*τ-η) := by
  obtain ⟨P,hP,_,hmax,hUp⟩ := simultaneous_limsup_attained F hF
  constructor
  · rintro ⟨N0,δ,hδ,ha⟩
    refine ⟨2*δ,by positivity,fun Q hQ=>?_⟩
    obtain ⟨φ,hφ,h⟩:=hQ
    have hQb : Q.defect≤τ-δ := le_of_tendsto h.defect_tendsto
      ((hφ.tendsto_atTop.eventually (eventually_ge_atTop N0)).mono fun n hn=>ha (φ n) hn)
    linarith
  · rintro ⟨η,hη,hall⟩
    have hp : P.defect≤τ-η/2 := by linarith [hall P hP]
    have h : P.defect<τ-η/4 := by linarith
    obtain ⟨N0,hN0⟩ := eventually_atTop.mp (hUp _ h)
    exact ⟨N0,η/4,by positivity,fun N hN=>(hN0 N hN).le⟩

theorem simultaneous_strict_tail_sup_iff (F : ℕ → DensityPair μs μd)
    (hF : SimultaneousPrecompact F) (τ : ℝ) :
    (∃ N0 : ℕ, sSup ( (fun n=>(F n).defect) '' Ici N0) < τ) ↔
      (∃ η : ℝ,0<η ∧ ∀ P,SimultaneousLimit F P → 2*P.defect≤2*τ-η) := by
  rw [← simultaneous_strict_weld_iff F hF τ]
  obtain ⟨P,_,_,_,hUp⟩:=simultaneous_limsup_attained F hF
  obtain ⟨N1,hN1⟩ := eventually_atTop.mp (hUp (P.defect+1) (by linarith))
  have hBound : BddAbove (range fun n=>(F n).defect) := by
    let B := max (P.defect+1) (∑ n∈Finset.range N1, |(F n).defect|)
    refine ⟨B,?_⟩
    rintro _ ⟨n,rfl⟩
    by_cases h:n<N1
    · exact (le_abs_self _).trans ((Finset.single_le_sum (fun i _=>abs_nonneg ((F i).defect))
        (Finset.mem_range.mpr h)).trans (le_max_right _ _))
    · exact (hN1 n (le_of_not_gt h)).le.trans (le_max_left _ _)
  constructor
  · rintro ⟨N0,hN0⟩
    refine ⟨N0,τ-sSup ((fun n=>(F n).defect) '' Ici N0),sub_pos.mpr hN0,?_⟩
    intro N hN
    have h : (F N).defect≤sSup ((fun n=>(F n).defect) '' Ici N0) :=
      le_csSup (hBound.mono (image_subset_range _ _)) (mem_image_of_mem _ hN)
    linarith only [h]
  · rintro ⟨N0,δ,hδ,hN0⟩
    refine ⟨N0,?_⟩
    have h : sSup ((fun n=>(F n).defect) '' Ici N0)≤τ-δ :=
      csSup_le ⟨(F N0).defect,mem_image_of_mem _ (le_refl N0)⟩
        (fun d hd=>by obtain ⟨n,hn,rfl⟩:=hd;exact hN0 n hn)
    linarith

end TruthMines.Results.YangMills4DMassGap.TwoSeam
end
