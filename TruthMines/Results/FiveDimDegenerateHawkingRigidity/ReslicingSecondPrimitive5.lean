/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingAngularMean5

@[expose] public noncomputable section

open Filter Finset Function MeasureTheory Metric Real Set
open scoped ContDiff Real Topology

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

local instance : NormedAddCommGroup Grad4 := inferInstanceAs (NormedAddCommGroup (Vec4→L[ℝ] ℝ))
local instance : NormedSpace ℝ Grad4 := inferInstanceAs (NormedSpace ℝ (Vec4→L[ℝ] ℝ))
local instance : NormedAddCommGroup Hess4 := inferInstanceAs (NormedAddCommGroup (Vec4→L[ℝ] Vec4→L[ℝ] ℝ))
local instance : NormedSpace ℝ Hess4 := inferInstanceAs (NormedSpace ℝ (Vec4→L[ℝ] Vec4→L[ℝ] ℝ))

lemma source_hess_component_bound {S : CompactT2HorizonShell3}
    [CompactSpace S.crossSectionSet3] (c d : SectionSource S) (q : S.crossSectionSet3) :
    ‖(c q).1-(d q).1‖≤‖c-d‖ := by
  calc
    ‖(c q).1-(d q).1‖≤‖c q-d q‖ := by
      change ‖(c q-d q).1‖≤‖c q-d q‖
      exact norm_fst_le (c q-d q)
    _=‖(c-d) q‖ := rfl
    _≤‖c-d‖ := ContinuousMap.norm_coe_le_norm _ _

/-- The actual second cohomological equation, uniformly for all irrational
angular ratios including Liouville ratios. The closed-image argument uses
the full native intrinsic Hessian system, not a small-divisor estimate. -/
theorem exists_native_secondPrimitive {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) :
    ∃ w : Vec4→ℝ, ContDiffOn ℝ (⊤ : ℕ∞) w (smallerNativeShell S) ∧
      (∀ q∈smallerNativeShell S, w (retractSection S q)=w q) ∧
      ∀ q∈S.crossSectionSet3, ambientDrift Ω₁ Ω₂ w q=1-radialConstantA S g q := by
  classical
  let _ : CompactSpace S.crossSectionSet3 := isCompact_iff_compactSpace.mp (compact_crossSection S)
  let U := smallerNativeShell S
  let K := S.crossSectionSet3
  let r := retractSection S
  let q₀ := S.chart 0 0 0
  have hq₀ : q₀∈K := S.chart_mem_section 0 (by norm_num) 0 0
  have hU : IsOpen U := smallerNativeShell_open S
  have hKU : K⊆U := section_subset_smallerNativeShell S
  have hK : IsCompact K := compact_crossSection S
  have hr : MapsTo r U K := retractSection_on_smallerNativeShell S
  have hrs : ContDiffOn ℝ (⊤ : ℕ∞) r U := (retractSection_smooth S).mono (fun _ h => h.1)
  obtain ⟨L,hL,hpath⟩ := nativeSection_threePaths S
  obtain ⟨c,hc,hC⟩ := radialGradientCorrection_bounded D
  obtain ⟨cr,hcr,hrb⟩ := retractSection_deriv_bounded S
  let C := radialGradientCorrectionCLM S g
  have hCs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec4×Grad4 => C p.1 p.2) (U×ˢ univ) :=
    (radialGradientCorrection_joint_smooth D).mono (fun _ h => ⟨h.1.1,h.2⟩)
  let m := sectionSourceMean D
  have hm : m∈closure (realizableSource S g Ω₁ Ω₂ q₀) :=
    sourceMean_in_closure D hΩ₁ hIrr q₀
  obtain ⟨seq,hseq,hmseq⟩ := mem_closure_iff_seq_limit.mp hm
  choose F hF hFr hF0 hpair using hseq
  -- We only use the restrictions on U; define arbitrary values outside it.
  let R' := fun n x => if hx : x∈U then pullHess (fderiv ℝ r x) (seq n ⟨r x,hr hx⟩).1 else 0
  let H := fun x => pullHess (fderiv ℝ r x) (angularMeanHess S g (r x))
  have hR : TendstoUniformlyOn R' H atTop U := by
    rw [tendstoUniformlyOn_norm_iff]
    intro ε hε
    let δ := ε/(cr^2+1)
    have hδ : 0<δ := div_pos hε (by positivity)
    have hclose : ∀ᶠ n in atTop, ‖seq n-m‖<δ := by
      have h := (Metric.tendsto_nhds.mp hmseq) δ hδ
      simpa only [dist_eq_norm] using h
    filter_upwards [hclose] with n hn
    intro x hx
    have hq : r x∈K := hr hx
    have hqmean := sectionSourceMean_hess D ⟨r x,hq⟩
    have hco := source_hess_component_bound (seq n) m ⟨r x,hq⟩
    unfold R' H
    rw [dite_eq_left hx,←hqmean,←pullHess_sub]
    calc
      ‖pullHess (fderiv ℝ r x) ((seq n ⟨r x,hq⟩).1-(m ⟨r x,hq⟩).1)‖≤
          ‖fderiv ℝ r x‖^2*‖(seq n ⟨r x,hq⟩).1-(m ⟨r x,hq⟩).1‖ := norm_pullHess_le _ _
      _≤cr^2*‖seq n-m‖ := by
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hrb x hx) _) hco (norm_nonneg _) (sq_nonneg _)
      _<ε := by
        have hp := mul_lt_mul_of_pos_left hn (show 0<cr^2+1 by positivity)
        have he : (cr^2+1)*δ=ε := by dsimp [δ]; field_simp
        linarith [norm_nonneg (seq n-m),he]
  have hDr : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ r) U :=
    hrs.fderiv_of_isOpen hU (by simp)
  have hMean : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => angularMeanHess S g (r x)) U := by
    change ContDiffOn ℝ (⊤ : ℕ∞) (angularMeanHess S g ∘ r) U
    exact (angularMeanHess_smooth D.vacuum).comp hrs (fun _ hx => (hr hx).1)
  have hHs : ContDiffOn ℝ (⊤ : ℕ∞) H U := pullHess_smooth hDr hMean
  have hFe (n : ℕ) (x : Vec4) (hx : x∈U) :
      fderiv ℝ (fderiv ℝ (F n)) x=C x (fderiv ℝ (F n) (r x))+R' n x := by
    have he := horizonP_radialEquation (g:=g) (hF n) (hFr n) hx.1
    have hsrc := congr_arg Prod.fst (hpair n ⟨r x,hr hx⟩)
    change (seq n ⟨r x,hr hx⟩).1=horizonP S g (F n) (r x) at hsrc
    simpa only [C,R',dite_eq_left hx,hsrc] using he
  obtain ⟨w,hws,hwlim,hwdlim,hwr,hw0,hwe⟩ :=
    normalizedHessian_closedRange hU hKU hK hq₀ hr hrs hL hc hcr hrb hpath hC hCs hR hHs
      (fun n => (hF n).mono (fun _ h => h.1)) (fun n x hx => hFr n x hx.1) hF0 hFe
      (fun _ hq => retractSection_eq_self S hq)
  refine ⟨w,hws,hwr,?_⟩
  intro q hq
  let Q := (⟨q,hq⟩ : K)
  let ev : Grad4→L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (stationaryTorusGen4 Ω₁ Ω₂ q)
  have hlim1 : Tendsto (fun n => ambientDrift Ω₁ Ω₂ (F n) q) atTop (𝓝 (ambientDrift Ω₁ Ω₂ w q)) :=
    (ev.continuous.tendsto _).comp (hwdlim.tendsto_at (hKU hq))
  let ev' : SectionSource S→L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ Hess4 ℝ).comp (ContinuousMap.evalCLM ℝ Q)
  have hlim2 : Tendsto (fun n => (seq n Q).2) atTop (𝓝 (m Q).2) :=
    (ev'.continuous.tendsto _).comp hmseq
  have he (n : ℕ) : (seq n Q).2=ambientDrift Ω₁ Ω₂ (F n) q := congr_arg Prod.snd (hpair n Q)
  rw [←sectionSourceMean_drift D Q]
  exact tendsto_nhds_unique hlim1 (hlim2.congr he)

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
