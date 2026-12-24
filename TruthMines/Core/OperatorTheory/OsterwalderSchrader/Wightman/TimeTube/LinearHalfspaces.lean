module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.CompactCutoff
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Distribution.Support

/-!
# Smooth support localization by finite real linear probes

The compact support argument for the temporal orthant applies without
change to a finite family of real continuous linear functionals on a
normed space. The relativistic spectral condition uses this same
localization with finitely many boosted time components.
-/

public section

set_option autoImplicit false

noncomputable section

open Set Filter Complex
open scoped Topology ContDiff SchwartzMap BigOperators

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.CompactCutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

private def negativeMass (L : ι→E→L[ℝ]ℝ) (p : E) : ℝ := ∑ i,max 0 (-L i p)

private theorem negativeMass_positive (L : ι→E→L[ℝ]ℝ) {p : E}
    (hp : ∃ i,L i p<0) : 0<negativeMass L p := by
  obtain ⟨i,hi⟩ := hp
  have hx : 0<max 0 (-L i p) := (neg_pos.mpr hi).trans_le (le_max_right _ _)
  exact hx.trans_le (Finset.single_le_sum (f:=fun j : ι=>max 0 (-L j p))
    (fun j _=>le_max_left _ _) (Finset.mem_univ i))

private theorem negativeMass_continuous (L : ι→E→L[ℝ]ℝ) : Continuous (negativeMass L) :=
  continuous_finsetSum _ (fun i _ => continuous_const.max (L i).continuous.neg)

private theorem compact_negative_margin (L : ι→E→L[ℝ]ℝ) {g : 𝓢(E,ℂ)}
    (hg : HasCompactSupport (g:E→ℂ)) (hne : (tsupport (g:E→ℂ)).Nonempty)
    (hs : ∀ p∈tsupport (g:E→ℂ), ∃ i,L i p<0) :
    ∃ δ : ℝ, 0<δ ∧ ∀ p∈tsupport (g:E→ℂ), ∃ i,L i p≤-δ := by
  obtain ⟨x,hx,hmin⟩ := hg.exists_isMinOn hne (negativeMass_continuous L).continuousOn
  let δ := negativeMass L x/((Fintype.card ι:ℝ)+1)
  have hx0 := negativeMass_positive L (hs x hx)
  have hδ : 0<δ := div_pos hx0 (by positivity)
  refine ⟨δ,hδ,fun p hp=>?_⟩
  by_contra! h
  have hB : negativeMass L p ≤ (Fintype.card ι:ℝ)*δ := by
    unfold negativeMass
    calc
      _ ≤ ∑ _i : ι, δ := Finset.sum_le_sum fun i _=>max_le hδ.le (by linarith [h i])
      _ = _ := by simp [nsmul_eq_mul]
  have hminp : negativeMass L x≤negativeMass L p := hmin hp
  have he : negativeMass L x=δ*((Fintype.card ι:ℝ)+1) := by dsimp [δ]; field_simp
  nlinarith [hδ,hB,hminp,he]

private def probeMask (L : ι→E→L[ℝ]ℝ) (δ : ℝ) (i : ι) (p : E) : ℂ :=
  (Real.smoothTransition ((-L i p-δ/2)/(δ/2)):ℂ)

omit [Fintype ι] in
private theorem probeMask_smooth (L : ι→E→L[ℝ]ℝ) (δ : ℝ) (i : ι) :
    ContDiff ℝ ∞ (probeMask L δ i) := by
  unfold probeMask
  have h : ContDiff ℝ ∞ (fun p : E=>L i p) := (L i).contDiff
  have h' : ContDiff ℝ ∞ (fun p : E=>(-L i p-δ/2)/(δ/2)) :=
    (h.neg.sub (contDiff_const : ContDiff ℝ ∞ (fun _ : E=>δ/2))).div_const _
  exact Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp h')

omit [Fintype ι] in
private theorem probeMask_zero (L : ι→E→L[ℝ]ℝ) {δ : ℝ} (hδ : 0<δ)
    (i : ι) (p : E) (h : -δ/2≤L i p) : probeMask L δ i p=0 := by
  unfold probeMask
  rw [Real.smoothTransition.zero_of_nonpos,Complex.ofReal_zero]
  apply div_nonpos_of_nonpos_of_nonneg <;> linarith

omit [Fintype ι] in
private theorem probeMask_one (L : ι→E→L[ℝ]ℝ) {δ : ℝ} (hδ : 0<δ)
    (i : ι) (p : E) (h : L i p≤-δ) : probeMask L δ i p=1 := by
  unfold probeMask
  rw [Real.smoothTransition.one_of_one_le,Complex.ofReal_one]
  apply (le_div_iff₀ (by positivity : 0<δ/2)).2
  linarith

private def remainderMask (L : ι→E→L[ℝ]ℝ) (δ : ℝ) (s : Finset ι) (p : E) : ℂ :=
  ∏ i∈s, (1-probeMask L δ i p)

private theorem remainderMask_smooth (L : ι→E→L[ℝ]ℝ) (δ : ℝ) (s : Finset ι) :
    ContDiff ℝ ∞ (remainderMask L δ s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : remainderMask L δ (∅:Finset ι) = fun _ => (1:ℂ) := by funext p; simp [remainderMask]
    rw [e]
    exact contDiff_const
  | insert i s hi ih =>
    have e : remainderMask L δ (insert i s) = fun p => (1-probeMask L δ i p)*remainderMask L δ s p := by
      funext p
      simp [remainderMask,Finset.prod_insert hi]
    rw [e]
    exact ((contDiff_const : ContDiff ℝ ∞ (fun _ : E=>(1:ℂ))).sub
      (probeMask_smooth L δ i)).mul ih

private def compactRemainder (L : ι→E→L[ℝ]ℝ) (δ : ℝ) (s : Finset ι)
    (g : 𝓢(E,ℂ)) (hg : HasCompactSupport (g:E→ℂ)) :
    𝓢(E,ℂ) :=
  hg.mul_right.toSchwartzMap (g.smooth'.mul (remainderMask_smooth L δ s))

private theorem compactRemainder_apply (L : ι→E→L[ℝ]ℝ) (δ : ℝ) (s : Finset ι)
    (g : 𝓢(E,ℂ)) (hg : HasCompactSupport (g:E→ℂ)) (p : E) :
    compactRemainder L δ s g hg p=g p*remainderMask L δ s p := rfl

private theorem compactRemainder_compact (L : ι→E→L[ℝ]ℝ) (δ : ℝ) (s : Finset ι)
    (g : 𝓢(E,ℂ)) (hg : HasCompactSupport (g:E→ℂ)) :
    HasCompactSupport (compactRemainder L δ s g hg:E→ℂ) := hg.mul_right

private theorem compactRemainder_difference_support (L : ι→E→L[ℝ]ℝ) {δ : ℝ} (hδ : 0<δ)
    (s : Finset ι) (i : ι) [DecidableEq ι] (hi : i∉s)
    (g : 𝓢(E,ℂ)) (hg : HasCompactSupport (g:E→ℂ)) :
    ∀ p ∈ tsupport ((compactRemainder L δ s g hg-compactRemainder L δ (insert i s) g hg:
      𝓢(E,ℂ)):E→ℂ), L i p≤-(δ/2) := by
  apply closure_minimal _ (isClosed_le (L i).continuous continuous_const)
  intro p hp
  by_contra! h
  change ¬L i p≤-(δ/2) at h
  have hz := probeMask_zero L hδ i p (by linarith [lt_of_not_ge h])
  have he : (compactRemainder L δ s g hg-compactRemainder L δ (insert i s) g hg) p=0 := by
    simp only [sub_apply,compactRemainder_apply,remainderMask,Finset.prod_insert hi,hz,
      sub_zero,one_mul,sub_self]
  exact hp he

/-- A tempered distribution vanishing on compact tests strictly in
each negative linear halfspace vanishes on every compact test whose
support is covered by those halfspaces. -/
theorem compact_linear_halfspaces_vanishing (L : ι→E→L[ℝ]ℝ) (D : 𝓢'(E,ℂ))
    (hcompact : ∀ i (g : 𝓢(E,ℂ)), HasCompactSupport (g:E→ℂ) →
      ∀ δ>0, (∀ p∈tsupport (g:E→ℂ), L i p≤-δ) → D g=0)
    (g : 𝓢(E,ℂ)) (hg : HasCompactSupport (g:E→ℂ))
    (hs : ∀ p∈tsupport (g:E→ℂ), ∃ i,L i p<0) : D g=0 := by
  classical
  by_cases hne : (tsupport (g:E→ℂ)).Nonempty
  · obtain ⟨δ,hδ,hGap⟩ := compact_negative_margin L hg hne hs
    have hR (s : Finset ι) : D (compactRemainder L δ s g hg)=D g := by
      induction s using Finset.induction_on with
      | empty =>
        have he : compactRemainder L δ ∅ g hg=g := by
          ext p
          simp [compactRemainder_apply,remainderMask]
        rw [he]
      | insert i s hi ih =>
        let d := compactRemainder L δ s g hg-compactRemainder L δ (insert i s) g hg
        have hd : HasCompactSupport (d:E→ℂ) :=
          (compactRemainder_compact L δ s g hg).sub (compactRemainder_compact L δ (insert i s) g hg)
        have hZ := hcompact i d hd (δ/2) (by positivity)
          (compactRemainder_difference_support L hδ s i hi g hg)
        change D (compactRemainder L δ s g hg-compactRemainder L δ (insert i s) g hg)=0 at hZ
        have heq : D (compactRemainder L δ s g hg)=D (compactRemainder L δ (insert i s) g hg) :=
          sub_eq_zero.mp (by simpa only [map_sub] using hZ)
        exact heq.symm.trans ih
    have hZ : compactRemainder L δ Finset.univ g hg=0 := by
      ext p
      rw [compactRemainder_apply]
      by_cases hp : p∈tsupport (g:E→ℂ)
      · obtain ⟨i,hi⟩ := hGap p hp
        have hOne := probeMask_one L hδ i p hi
        have hP : remainderMask L δ Finset.univ p=0 := by
          unfold remainderMask
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hOne,sub_self])
        simp [hP]
      · simp [image_eq_zero_of_notMem_tsupport hp]
    have h := hR Finset.univ
    rw [hZ,map_zero] at h
    exact h.symm
  · have hZ : g=0 := by
      ext p
      exact image_eq_zero_of_notMem_tsupport (fun hp=>hne ⟨p,hp⟩)
    simp [hZ]

/-- Full Schwartz convergence of compact cutoffs preserves the support
condition for a continuous functional, including distributions. -/
theorem continuous_zero_on_of_compact [FiniteDimensional ℝ E] (T : 𝓢(E,ℂ)→ℂ) (hT : Continuous T)
    (U : Set E)
    (hcompact : ∀ g : 𝓢(E,ℂ), HasCompactSupport (g:E→ℂ) → tsupport (g:E→ℂ)⊆U → T g=0)
    (g : 𝓢(E,ℂ)) (hs : tsupport (g:E→ℂ)⊆U) : T g=0 := by
  let b : ContDiffBump (0:E) := ⟨1,2,by norm_num,by norm_num⟩
  let c : E→ℂ := fun x=>(b x:ℂ)
  have hc : HasCompactSupport c := by
    apply HasCompactSupport.of_support_subset_isCompact b.hasCompactSupport
    intro x hx
    apply subset_closure
    simpa [c,Function.mem_support] using hx
  have hcd : ContDiff ℝ ∞ c := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hc0 : c 0=1 := by
    simp [c,b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num : (0:ℝ)≤1))]
  have hLim := hT.tendsto g |>.comp
    ((dilationSchwartzCutoff_tendsto c hc hcd hc0 g).mono_left
      (show 𝓝[≠] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))
  have hZ : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), T (dilationSchwartzCutoff c hc hcd g t)=0 := by
    filter_upwards [self_mem_nhdsWithin (s:=({0}:Set ℝ)ᶜ)] with t ht
    have hde : (dilationSchwartzCutoff c hc hcd g t:E→ℂ)=
        fun x=>c (t•x)*g x := funext (dilationSchwartzCutoff_apply c hc hcd hc0 g t)
    apply hcompact _ (compactSupport_dilationSchwartzCutoff c hc hcd g ht)
    rw [hde]
    exact tsupport_mul_subset_right.trans hs
  exact tendsto_nhds_unique hLim ((tendsto_const_nhds (x:=(0:ℂ))).congr' (hZ.mono fun _ h=>h.symm))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
