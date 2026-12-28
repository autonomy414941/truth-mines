module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarExtension
public import TruthMines.Results.SubextremalKerrHorizonGluing.ParametricAreaJunction

/-!
# Exact expanding-radius junction geometry

The interpolated positive speed is integrated once over the common
generator, and returns each existing optical radius exactly on its
boundary collar. The same cutoff and integral normalizer are used
when comparing the two angular charts.
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics AreaJunction TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P Q : Patch} {s : ℕ} {a b δ : ℝ} {dL dR f : Field X} {A B : Data X}

lemma Rep.extendedContinuous (h : Rep P s f) (hf : Fixed f)
    (hδ : 0<δ) (hl : P.lo<a-2*δ) (hu : a+2*δ<P.hi) :
    ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4 → Continuous
      (fun t=>f x (mkVec4 0 (collarClamp a δ t) p.1 p.2)) := by
  filter_upwards [h.smoothFixed (k:=1) (by omega) hf] with x hx p hp
  let G (t : ℝ) := mkVec4 0 (collarClamp a δ t) p.1 p.2
  have hG : ContDiff ℝ ∞ G := by
    have he : G=fun t:ℝ=>collarClamp a δ t•basisVec4 1+p.1•basisVec4 2+p.2•basisVec4 3 := by
      funext t; ext i; fin_cases i <;> simp [G,basisVec4_apply]
    rw [he]; exact (((collarClamp_smooth a δ).smul contDiff_const).add contDiff_const).add contDiff_const
  have hm : MapsTo G univ (cylH4 P.lo P.hi) := by
    intro t _
    have ht := abs_le.mp (collarClamp_range (a:=a) hδ t)
    exact ⟨by change collarClamp a δ t∈Ioo P.lo P.hi; exact ⟨by linarith,by linarith⟩,
      by simpa [G,normSq2] using hp⟩
  exact continuousOn_univ.mp (hx.continuousOn.comp hG.continuous.continuousOn hm)

lemma Rep.extendedFixed (hf : Fixed f) {ψ : ℝ → ℝ} :
    Fixed (fun x z=>f x (generatorChange ψ z)) := by
  intro x z
  change f x (generatorChange ψ (projH4 z))=f x (generatorChange ψ z)
  rw [generatorChange_proj,hf]

lemma junctionRadius_left_exact (hδ : 0<δ) (hsep : a+2*δ<b-2*δ)
    {x : X} {p : Pt2} {t : ℝ} (ht : |t-a|≤δ)
    (hcL : Continuous (fun v=>dL x (mkVec4 0 v p.1 p.2)))
    (hcR : Continuous (fun v=>dR x (mkVec4 0 v p.1 p.2)))
    {u : ℝ → ℝ} (ha : u a=A x p)
    (hu : ∀ v∈uIcc a t,HasDerivAt u (dL x (mkVec4 0 v p.1 p.2)) v) :
    junctionRadius a b δ A B dL dR x (mkVec4 0 t p.1 p.2)=u t := by
  rw [junction_model]
  apply join_left_collar (leftCut_smooth a δ).continuous (rightCut_smooth b δ).continuous hcL hcR ha hu
  intro v hv
  have hv' := mem_uIcc.mp hv
  have ht' := abs_le.mp ht
  refine ⟨leftCut_one hδ ?_,rightCut_zero hδ ?_⟩
  · rcases hv' with h|h <;> linarith [h.2,h.1]
  · rcases hv' with h|h <;> linarith [h.2,h.1]

lemma junctionRadius_right_exact (hδ : 0<δ) (hsep : a+2*δ<b-2*δ)
    {x : X} {p : Pt2} {t : ℝ} (ht : |t-b|≤δ)
    (hcL : Continuous (fun v=>dL x (mkVec4 0 v p.1 p.2)))
    (hcR : Continuous (fun v=>dR x (mkVec4 0 v p.1 p.2)))
    {u : ℝ → ℝ} (hb : u b=B x p)
    (hu : ∀ v∈uIcc t b,HasDerivAt u (dR x (mkVec4 0 v p.1 p.2)) v) :
    junctionRadius a b δ A B dL dR x (mkVec4 0 t p.1 p.2)=u t := by
  rw [junction_model]
  apply join_right_collar (leftCut_smooth a δ).continuous (rightCut_smooth b δ).continuous hcL hcR hb
    (cutMiddle_posIntegral hδ hsep).ne' hu
  intro v hv
  have hv' := mem_uIcc.mp hv
  have ht' := abs_le.mp ht
  refine ⟨leftCut_zero hδ ?_,rightCut_one hδ ?_⟩
  · rcases hv' with h|h <;> linarith [h.2,h.1]
  · rcases hv' with h|h <;> linarith [h.2,h.1]

lemma junctionRadius_lower_after (ha : a∈Ioo P.lo P.hi)
    (hA : CutLower P.chart A) (hV : Lower P (junctionVelocity a b δ A B dL dR))
    (hcL : ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4 → Continuous (fun v=>dL x (mkVec4 0 v p.1 p.2)))
    (hcR : ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4 → Continuous (fun v=>dR x (mkVec4 0 v p.1 p.2))) :
    ∃ d>0,∀ᶠ x in 𝓝 0,∀ z∈P.face,a≤z 1 → d≤junctionRadius a b δ A B dL dR x z := by
  obtain ⟨d,hd,hAd⟩ := hA
  refine ⟨d,hd,?_⟩
  filter_upwards [hAd,near_iff.mp hV.pos,hcL,hcR] with x hAx hVx hLc hRc z hz ht
  let p:=angle z
  have hcut := hAx p hz.1.2
  have hi : 0≤∫ t in a..z 1,junctionVelocity a b δ A B dL dR x (mkVec4 0 t p.1 p.2) := by
    apply intervalIntegral.integral_nonneg ht
    intro t hτ
    apply le_of_lt (hVx _ ?_)
    exact ⟨⟨by simpa using ⟨ha.1.trans_le hτ.1,hτ.2.trans_lt hz.1.1.2⟩,
      by simpa [p,angle,normSq2] using hz.1.2⟩,by simp⟩
  unfold junctionRadius rayIntegral
  exact hcut.trans (le_add_of_nonneg_right hi)

lemma junctionRadius_time_eq (hφ : Rep P s (junctionRadius a b δ A B dL dR))
    (hLf : Fixed dL) (hRf : Fixed dR)
    (hcL : ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4 → Continuous (fun v=>dL x (mkVec4 0 v p.1 p.2)))
    (hcR : ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4 → Continuous (fun v=>dR x (mkVec4 0 v p.1 p.2))) :
    ∀ᶠ q in P.near X,partialField 1 (junctionRadius a b δ A B dL dR) q.1 q.2=
      junctionVelocity a b δ A B dL dR q.1 q.2 := by
  apply near_iff.mpr
  filter_upwards [near_iff.mp (hφ.diffFixed junctionRadius_fixed),hcL,hcR] with x hx hL hR z hz
  exact junction_radius_time (hx z hz) (hL (angle z) hz.1.2) (hR (angle z) hz.1.2) hLf hRf

end TruthMines.SubextremalKerrHorizonGluing.Collar
