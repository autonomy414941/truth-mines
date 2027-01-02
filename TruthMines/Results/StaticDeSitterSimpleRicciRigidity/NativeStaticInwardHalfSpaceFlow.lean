/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticFiniteReflectionExtension
public import TruthMines.Core.Analysis.ODE.SmoothFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Inward half-space flows

A continuously differentiable extension gives an honest local flow. At
each point of its initial face every finite-order reflection extension
gives the same inward germ by ordinary ODE uniqueness. This proves
relative smoothness of the actual solution on that face, not the
existence of a single infinitely differentiable reflected vector field. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology ContDiff

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
open TruthMines.Core.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem inward_flow_positive {Y : (ℝ×E)→(ℝ×E)} {U : Set (ℝ×E)}
    {a : ℝ×E} {δ r : ℝ} (hδ : 0<δ)
    (hY : ∀ z∈U, 0<(Y z).1) (φ : ℝ→(ℝ×E)→(ℝ×E))
    (hmem : ∀ {t x}, t∈Ioo (-δ) δ → x∈ball a r → φ t x∈U)
    (hzero : ∀ {x}, x∈ball a r → φ 0 x=x)
    (hder : ∀ {t x}, t∈Ioo (-δ) δ → x∈ball a r →
      HasDerivAt (fun s=>φ s x) (Y (φ t x)) t)
    {x : ℝ×E} (hx : x∈ball a r) (hx₁ : 0≤x.1)
    {t : ℝ} (ht : t∈Ico 0 δ) :
    φ t x∈positiveHalfSpace E ∧ (0<t → 0<(φ t x).1) := by
  have htime : ∀ s∈Icc 0 t, s∈Ioo (-δ) δ := by
    intro s hs
    exact ⟨by linarith [hs.1], hs.2.trans_lt ht.2⟩
  have hd : ∀ s∈Icc 0 t, HasDerivAt (fun v=>(φ v x).1) (Y (φ s x)).1 s := by
    intro s hs
    exact (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt s
      (hder (htime s hs) hx)
  have hmono : StrictMonoOn (fun s=>(φ s x).1) (Icc 0 t) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 t)
      (fun s hs=>(hd s hs).continuousAt.continuousWithinAt) (by
        intro s hs
        have hs' := interior_subset hs
        rw [(hd s hs').deriv]
        exact hY _ (hmem (htime s hs') hx))
  have hpos : 0<t → 0<(φ t x).1 := by
    intro hp
    have hh := hmono (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) hp
    change (φ 0 x).1 < (φ t x).1 at hh
    rw [hzero hx] at hh
    exact hx₁.trans_lt hh
  have hn : 0≤(φ t x).1 := by
    rcases ht.1.eq_or_lt with he|he
    · rw [← he,hzero hx]; exact hx₁
    · exact (hpos he).le
  exact ⟨⟨hn,mem_univ _⟩,hpos⟩

/-- C¹ signed-time extension flow, actual positive-time solutions, and
    relative C∞ regularity on the initial face of the half-space. -/
theorem inward_halfSpace_smooth_initial_flow (X : (ℝ×E)→(ℝ×E))
    (hX : ContDiffOn ℝ ∞ X (positiveHalfSpace E)) {a : ℝ×E}
    (ha : a∈positiveHalfSpace E) (haX : 0<(X a).1) :
    ∃ (φ : ℝ→(ℝ×E)→(ℝ×E)) (δ r : ℝ), 0<δ ∧ 0<r ∧
      ContDiffOn ℝ 1 (fun q : ℝ × (ℝ×E)=>φ q.1 q.2)
        (Ioo (-δ) δ ×ˢ ball a r) ∧
      (∀ x∈ball a r, φ 0 x=x) ∧
      (∀ x∈ball a r ∩ positiveHalfSpace E, ∀ t∈Ico 0 δ,
        φ t x∈positiveHalfSpace E ∧
        (0<t → 0<(φ t x).1) ∧ HasDerivAt (fun s=>φ s x) (X (φ t x)) t) ∧
      (∀ x∈ball a r ∩ positiveHalfSpace E,
        ContDiffWithinAt ℝ ∞ (fun q : ℝ × (ℝ×E)=>φ q.1 q.2)
          (Ico 0 δ ×ˢ (ball a r ∩ positiveHalfSpace E)) (0,x)) := by
  obtain ⟨Y,hY,hYX⟩ := finite_halfSpace_extension 1 X
    (hX.of_le (by simp))
  obtain ⟨K,W,hW,hLip⟩ := hY.contDiffAt (x:=a) |>.exists_lipschitzOnWith
  obtain ⟨O,hOW,hO,haO⟩ := _root_.mem_nhds_iff.mp hW
  let U : Set (ℝ×E) := O ∩ {z|0<(Y z).1}
  have hU : IsOpen U := hO.inter (isOpen_lt continuous_const (continuous_fst.comp hY.continuous))
  have haU : a∈U := ⟨haO, by change 0<(Y a).1; rwa [hYX ha]⟩
  have hUY : ∀ z∈U, 0<(Y z).1 := fun _ h=>h.2
  have hUW : U⊆W := fun _ h=>hOW h.1
  obtain ⟨φ,δ,r,hδ,hr,hball,hmem,hzero,hder,hadd,hadd',hC⟩ :=
    exists_autonomous_smooth_flow (n:=1) le_rfl (by simp) hU hY.contDiffOn haU
  let D := Ico 0 δ ×ˢ (ball a r ∩ positiveHalfSpace E)
  have hactual : ∀ x∈ball a r ∩ positiveHalfSpace E, ∀ t∈Ico 0 δ,
      φ t x∈positiveHalfSpace E ∧
      (0<t → 0<(φ t x).1) ∧ HasDerivAt (fun s=>φ s x) (X (φ t x)) t := by
    intro x hx t ht
    have hh := inward_flow_positive hδ hUY φ hmem hzero hder hx.1 hx.2.1 ht
    exact ⟨hh.1,hh.2, by
      rw [← hYX hh.1]
      exact hder ⟨by linarith [ht.1],ht.2⟩ hx.1⟩
  refine ⟨φ,δ,r,hδ,hr,hC,fun _ h=>hzero h,hactual,?_⟩
  intro x hx
  change ContDiffWithinAt ℝ ∞ (fun q : ℝ × (ℝ×E)=>φ q.1 q.2) D (0,x)
  refine contDiffWithinAt_infty.mpr fun k=>?_
  let l := max k 1
  have hl : k≤l := le_max_left _ _
  have hl' : 1≤l := le_max_right _ _
  obtain ⟨Z,hZ,hZX⟩ := finite_halfSpace_extension l X
    (hX.of_le (by simp))
  let U' : Set (ℝ×E) := U ∩ {z|0<(Z z).1}
  have hU' : IsOpen U' := hU.inter (isOpen_lt continuous_const
    (continuous_fst.comp hZ.continuous))
  have hxU : x∈U := hball hx.1
  have hxU' : x∈U' := ⟨hxU,by change 0<(Z x).1; rw [hZX hx.2,←hYX hx.2]; exact hUY x hxU⟩
  obtain ⟨ψ,ε,ρ,hε,hρ,hball',hmem',hzero',hder',hadd₂,hadd₂',hC'⟩ :=
    exists_autonomous_smooth_flow (n:=(l:ℕ∞ω)) (by exact_mod_cast hl') (by simp)
      hU' hZ.contDiffOn hxU'
  have hlocal : ∀ q∈D ∩ (Ioo (-ε) ε ×ˢ ball x ρ), φ q.1 q.2=ψ q.1 q.2 := by
    rintro ⟨t,y⟩ ⟨h₁,h₂⟩
    have hy : y∈ball a r ∩ positiveHalfSpace E := h₁.2
    have ht : t∈Ico 0 δ := h₁.1
    have hty : ∀ s∈Icc 0 t, s∈Ioo (-δ) δ ∧ s∈Ioo (-ε) ε := by
      intro s hs
      exact ⟨⟨by linarith [hs.1], hs.2.trans_lt ht.2⟩,
        ⟨by linarith [hs.1], hs.2.trans_lt h₂.1.2⟩⟩
    have hψ : ∀ s∈Icc 0 t, ψ s y∈positiveHalfSpace E :=
      fun s hs => (inward_flow_positive hε (fun z hz=>hz.2) ψ hmem' hzero' hder'
        h₂.2 hy.2.1 ⟨hs.1,(hty s hs).2.2⟩).1
    have hφ : ∀ s∈Icc 0 t, φ s y∈positiveHalfSpace E :=
      fun s hs => (hactual y hy s ⟨hs.1,(hty s hs).1.2⟩).1
    have hEq := ODE_solution_unique_of_mem_Icc_right
      (K:=K) (v:=fun (_ : ℝ)=>Y) (s:=fun _=>W)
      (f:=fun s=>φ s y) (g:=fun s=>ψ s y) (a:=0) (b:=t)
      (fun _ _=>hLip)
      (fun s hs=>(hder (hty s hs).1 hy.1).continuousAt.continuousWithinAt)
      (fun s hs=>(hder (hty s (Ico_subset_Icc_self hs)).1 hy.1).hasDerivWithinAt)
      (fun s hs=>hUW (hmem (hty s (Ico_subset_Icc_self hs)).1 hy.1))
      (fun s hs=>(hder' (hty s hs).2 h₂.2).continuousAt.continuousWithinAt)
      (fun s hs=>by
        have hs' := Ico_subset_Icc_self hs
        rw [hYX (hψ s hs'),←hZX (hψ s hs')]
        exact (hder' (hty s hs').2 h₂.2).hasDerivWithinAt)
      (fun s hs=>hUW (hmem' (hty s (Ico_subset_Icc_self hs)).2 h₂.2).1)
      ((hzero hy.1).trans (hzero' h₂.2).symm)
    exact hEq (right_mem_Icc.mpr ht.1)
  have hO' : IsOpen (Ioo (-ε) ε ×ˢ ball x ρ) := isOpen_Ioo.prod isOpen_ball
  have hxO' : (0,x)∈Ioo (-ε) ε ×ˢ ball x ρ :=
    ⟨⟨by linarith,hε⟩,mem_ball_self hρ⟩
  have hEq : (fun q : ℝ × (ℝ×E)=>φ q.1 q.2) =ᶠ[𝓝[D] (0,x)]
      (fun q : ℝ × (ℝ×E)=>ψ q.1 q.2) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hO'.mem_nhds hxO')] with q hq hq'
    exact hlocal q ⟨hq,hq'⟩
  refine ((hC'.contDiffAt (hO'.mem_nhds hxO')).contDiffWithinAt.of_le
    (by exact_mod_cast hl)).congr_of_eventuallyEq_of_mem hEq ?_
  exact ⟨⟨le_rfl,hδ⟩,hx⟩

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
