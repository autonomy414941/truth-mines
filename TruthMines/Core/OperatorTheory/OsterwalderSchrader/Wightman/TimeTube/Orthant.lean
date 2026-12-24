module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube.TemporalMomentum
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.CompactCutoff
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Distribution.Support

/-!
# Joint support in the time-momentum orthant

A compact test disjoint from the positive orthant has a uniform
strictly negative coordinate at every support point. Finite smooth
cutoff splitting and actual Schwartz compact cutoff density yield
vanishing on the whole complement, not only coordinatewise tests.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Complex
open scoped Topology ContDiff SchwartzMap BigOperators

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.CompactCutoff

def positiveTimeOrthant (k : ℕ) : Set (TemporalMomentum k) :=
  {p | ∀ i, 0≤p i}

private def negativeMass {k : ℕ} (p : TemporalMomentum k) : ℝ :=
  ∑ i, max 0 (-p i)

private theorem negativeMass_positive {k : ℕ} {p : TemporalMomentum k}
    (hp : p∉positiveTimeOrthant k) : 0<negativeMass p := by
  have h : ¬∀ i, 0≤p i := hp
  push_neg at h
  obtain ⟨i,hi⟩ := h
  have hx : 0<max 0 (-p i) := (neg_pos.mpr hi).trans_le (le_max_right _ _)
  exact hx.trans_le (Finset.single_le_sum (f:=fun j : Fin k=>max 0 (-p j))
    (fun j _=>le_max_left _ _) (Finset.mem_univ i))

private theorem negativeMass_continuous (k : ℕ) : Continuous (negativeMass (k:=k)) :=
  continuous_finsetSum _ (fun i _ => continuous_const.max (EuclideanSpace.proj i).continuous.neg)

private theorem compact_negative_margin {k : ℕ} {g : 𝓢(TemporalMomentum k,ℂ)}
    (hg : HasCompactSupport (g:TemporalMomentum k→ℂ))
    (hne : (tsupport (g:TemporalMomentum k→ℂ)).Nonempty)
    (hs : tsupport (g:TemporalMomentum k→ℂ) ⊆ (positiveTimeOrthant k)ᶜ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ p∈tsupport (g:TemporalMomentum k→ℂ), ∃ i, p i≤-δ := by
  obtain ⟨x,hx,hmin⟩ := hg.exists_isMinOn hne (negativeMass_continuous k).continuousOn
  let δ := negativeMass x/((k:ℝ)+1)
  have hx0 := negativeMass_positive (hs hx)
  have hδ : 0<δ := div_pos hx0 (by positivity)
  refine ⟨δ,hδ,fun p hp=>?_⟩
  by_contra! h
  have hB : negativeMass p ≤ (k:ℝ)*δ := by
    unfold negativeMass
    calc
      _ ≤ ∑ _i : Fin k, δ := Finset.sum_le_sum fun i _=> max_le hδ.le (by linarith [h i])
      _ = _ := by simp [nsmul_eq_mul]
  have hminp : negativeMass x≤negativeMass p := hmin hp
  have he : negativeMass x=δ*((k:ℝ)+1) := by dsimp [δ]; field_simp
  nlinarith [hδ,hB,hminp,he]

private def coordMask {k : ℕ} (δ : ℝ) (i : Fin k) (p : TemporalMomentum k) : ℂ :=
  (Real.smoothTransition ((-p i-δ/2)/(δ/2)):ℂ)

private theorem coordMask_smooth {k : ℕ} (δ : ℝ) (i : Fin k) :
    ContDiff ℝ ∞ (coordMask δ i) := by
  unfold coordMask
  have h : ContDiff ℝ ∞ (fun p : TemporalMomentum k => p i) :=
    (EuclideanSpace.proj i : TemporalMomentum k→L[ℝ]ℝ).contDiff
  have h' : ContDiff ℝ ∞ (fun p : TemporalMomentum k => (-p i-δ/2)/(δ/2)) :=
    (h.neg.sub (contDiff_const : ContDiff ℝ ∞ (fun _ : TemporalMomentum k=>δ/2))).div_const _
  exact Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp h')

private theorem coordMask_zero {k : ℕ} {δ : ℝ} (hδ : 0<δ)
    (i : Fin k) (p : TemporalMomentum k) (h : -δ/2≤p i) : coordMask δ i p=0 := by
  unfold coordMask
  rw [Real.smoothTransition.zero_of_nonpos,Complex.ofReal_zero]
  apply div_nonpos_of_nonpos_of_nonneg <;> linarith

private theorem coordMask_one {k : ℕ} {δ : ℝ} (hδ : 0<δ)
    (i : Fin k) (p : TemporalMomentum k) (h : p i≤-δ) : coordMask δ i p=1 := by
  unfold coordMask
  rw [Real.smoothTransition.one_of_one_le,Complex.ofReal_one]
  apply (le_div_iff₀ (by positivity : 0<δ/2)).2
  linarith

private def remainderMask {k : ℕ} (δ : ℝ) (s : Finset (Fin k)) (p : TemporalMomentum k) : ℂ :=
  ∏ i∈s, (1-coordMask δ i p)

private theorem remainderMask_smooth {k : ℕ} (δ : ℝ) (s : Finset (Fin k)) :
    ContDiff ℝ ∞ (remainderMask δ s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : remainderMask δ (∅ : Finset (Fin k)) = fun _ => (1:ℂ) := by funext p; simp [remainderMask]
    rw [e]
    exact contDiff_const
  | insert i s hi ih =>
    have e : remainderMask δ (insert i s) = fun p => (1-coordMask δ i p)*remainderMask δ s p := by
      funext p
      simp [remainderMask,Finset.prod_insert hi]
    rw [e]
    exact ((contDiff_const : ContDiff ℝ ∞ (fun _ : TemporalMomentum k => (1:ℂ))).sub
      (coordMask_smooth δ i)).mul ih

private def compactRemainder {k : ℕ} (δ : ℝ) (s : Finset (Fin k))
    (g : 𝓢(TemporalMomentum k,ℂ)) (hg : HasCompactSupport (g:TemporalMomentum k→ℂ)) :
    𝓢(TemporalMomentum k,ℂ) :=
  hg.mul_right.toSchwartzMap (g.smooth'.mul (remainderMask_smooth δ s))

private theorem compactRemainder_apply {k : ℕ} (δ : ℝ) (s : Finset (Fin k))
    (g : 𝓢(TemporalMomentum k,ℂ)) (hg : HasCompactSupport (g:TemporalMomentum k→ℂ))
    (p : TemporalMomentum k) :
    compactRemainder δ s g hg p=g p*remainderMask δ s p := rfl

private theorem compactRemainder_compact {k : ℕ} (δ : ℝ) (s : Finset (Fin k))
    (g : 𝓢(TemporalMomentum k,ℂ)) (hg : HasCompactSupport (g:TemporalMomentum k→ℂ)) :
    HasCompactSupport (compactRemainder δ s g hg:TemporalMomentum k→ℂ) := hg.mul_right

private theorem compactRemainder_difference_support {k : ℕ} {δ : ℝ} (hδ : 0<δ)
    (s : Finset (Fin k)) (i : Fin k) (hi : i∉s)
    (g : 𝓢(TemporalMomentum k,ℂ)) (hg : HasCompactSupport (g:TemporalMomentum k→ℂ)) :
    ∀ p ∈ tsupport ((compactRemainder δ s g hg-compactRemainder δ (insert i s) g hg:
      𝓢(TemporalMomentum k,ℂ)):TemporalMomentum k→ℂ), p i≤-(δ/2) := by
  classical
  apply closure_minimal _ (isClosed_le (EuclideanSpace.proj i).continuous continuous_const)
  intro p hp
  by_contra! h
  change ¬p i≤-(δ/2) at h
  have hz := coordMask_zero hδ i p (by linarith [lt_of_not_ge h])
  have he : (compactRemainder δ s g hg-compactRemainder δ (insert i s) g hg) p=0 := by
    simp only [SchwartzMap.sub_apply,compactRemainder_apply,remainderMask,Finset.prod_insert hi,hz,
      sub_zero,one_mul,sub_self]
  exact hp he

private theorem compact_orthant_vanishing {k : ℕ} (D : 𝓢'(TemporalMomentum k,ℂ))
    (hcompact : ∀ i (g : 𝓢(TemporalMomentum k,ℂ)), HasCompactSupport (g:TemporalMomentum k→ℂ) →
      ∀ δ>0, (∀ p∈tsupport (g:TemporalMomentum k→ℂ), p i≤-δ) → D g=0)
    (g : 𝓢(TemporalMomentum k,ℂ)) (hg : HasCompactSupport (g:TemporalMomentum k→ℂ))
    (hs : tsupport (g:TemporalMomentum k→ℂ) ⊆ (positiveTimeOrthant k)ᶜ) : D g=0 := by
  classical
  by_cases hne : (tsupport (g:TemporalMomentum k→ℂ)).Nonempty
  · obtain ⟨δ,hδ,hGap⟩ := compact_negative_margin hg hne hs
    have hR (s : Finset (Fin k)) : D (compactRemainder δ s g hg)=D g := by
      induction s using Finset.induction_on with
      | empty =>
        have he : compactRemainder δ ∅ g hg=g := by
          ext p
          simp [compactRemainder_apply,remainderMask]
        rw [he]
      | insert i s hi ih =>
        let d := compactRemainder δ s g hg-compactRemainder δ (insert i s) g hg
        have hd : HasCompactSupport (d:TemporalMomentum k→ℂ) :=
          (compactRemainder_compact δ s g hg).sub (compactRemainder_compact δ (insert i s) g hg)
        have hZ := hcompact i d hd (δ/2) (by positivity)
          (compactRemainder_difference_support hδ s i hi g hg)
        change D (compactRemainder δ s g hg-compactRemainder δ (insert i s) g hg)=0 at hZ
        have heq : D (compactRemainder δ s g hg)=D (compactRemainder δ (insert i s) g hg) :=
          sub_eq_zero.mp (by simpa only [map_sub] using hZ)
        exact heq.symm.trans ih
    have hZ : compactRemainder δ Finset.univ g hg=0 := by
      ext p
      rw [compactRemainder_apply]
      by_cases hp : p∈tsupport (g:TemporalMomentum k→ℂ)
      · obtain ⟨i,hi⟩ := hGap p hp
        have hOne := coordMask_one hδ i p hi
        have hP : remainderMask δ Finset.univ p=0 := by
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

/-- Genuine distributional vanishing on the entire complement of
the joint closed time-momentum orthant, from compact tests in each
strictly negative coordinate region. -/
theorem orthant_vanishing {k : ℕ} (D : 𝓢'(TemporalMomentum k,ℂ))
    (hcompact : ∀ i (g : 𝓢(TemporalMomentum k,ℂ)), HasCompactSupport (g:TemporalMomentum k→ℂ) →
      ∀ δ>0, (∀ p∈tsupport (g:TemporalMomentum k→ℂ), p i≤-δ) → D g=0) :
    Distribution.IsVanishingOn D (positiveTimeOrthant k)ᶜ := by
  intro g hs
  let b : ContDiffBump (0:TemporalMomentum k) := ⟨1,2,by norm_num,by norm_num⟩
  let c : TemporalMomentum k→ℂ := fun x=>(b x:ℂ)
  have hc : HasCompactSupport c := by
    apply HasCompactSupport.of_support_subset_isCompact b.hasCompactSupport
    intro x hx
    apply subset_closure
    simpa [c,Function.mem_support] using hx
  have hcd : ContDiff ℝ ∞ c := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hc0 : c 0=1 := by
    simp [c,b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num : (0:ℝ)≤1))]
  have hT := D.continuous.tendsto g |>.comp
    ((dilationSchwartzCutoff_tendsto c hc hcd hc0 g).mono_left
      (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  have hZ : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), D (dilationSchwartzCutoff c hc hcd g t)=0 := by
    filter_upwards [self_mem_nhdsWithin (s:=({0}:Set ℝ)ᶜ)] with t ht
    have hde : (dilationSchwartzCutoff c hc hcd g t:TemporalMomentum k→ℂ) =
        fun x=>c (t • x)*g x := funext (dilationSchwartzCutoff_apply c hc hcd hc0 g t)
    apply compact_orthant_vanishing D hcompact _ (compactSupport_dilationSchwartzCutoff c hc hcd g ht)
    rw [hde]
    exact tsupport_mul_subset_right.trans hs
  exact tendsto_nhds_unique hT ((tendsto_const_nhds (x:=(0:ℂ))).congr' (hZ.mono fun _ h=>h.symm))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
