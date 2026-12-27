module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarExtension
public import TruthMines.Results.SubextremalKerrHorizonGluing.AffinePulseRadius

/-!
# Controlled small-width junctions

A positive area gap remains adequate when transition collars must
be shorter than the neighborhoods on which the original data are
already known to be smooth and strictly expanding.
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition AreaJunction TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P Q : Patch} {s : ℕ}
    {dL dR : Field X} {A B : Data X} {a b δ : ℝ}

lemma Rep.restrictPatch {f : Field X} (h : Rep P s f) (hc : P.chart=Q.chart) (hsub : Q.face⊆P.face) :
    Rep Q s f := by
  obtain ⟨U,hU,he⟩ := h
  refine ⟨U,hU,near_iff.mpr ?_⟩
  filter_upwards [near_iff.mp he] with x hx z hz
  simpa only [read,hc] using hx z (hsub hz)

lemma Lower.restrictPatch {f : Field X} (h : Lower P f) (hsub : Q.face⊆P.face) :
    Lower Q f := by
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d,hd,near_iff.mpr ((near_iff.mp h).mono fun x hx z hz=>hx z (hsub hz))⟩

theorem junction_slope_positive_small (ha : a∈Ioo P.lo P.hi) (hb : b∈Ioo P.lo P.hi) (hab : a<b)
    {cap : ℝ} (hcap : 0<cap)
    (hA : CutRep P.chart s A) (hB : CutRep P.chart s B)
    (hL : Rep P s dL) (hR : Rep P s dR)
    (hgap : CutLower P.chart (fun x p=>B x p-A x p))
    (hcL : ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→Continuous (fun t=>dL x (mkVec4 0 t p.1 p.2)))
    (hcR : ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4→Continuous (fun t=>dR x (mkVec4 0 t p.1 p.2))) :
    ∃ δ>0,δ≤cap ∧ a+2*δ<b-2*δ ∧ CutLower P.chart (junctionSlope a b δ A B dL dR) := by
  obtain ⟨g,hg,hgap'⟩ := hgap
  obtain ⟨BL,hBL,hBL'⟩ := hL.uniform_abs (ha.1.trans ha.2)
  obtain ⟨BR,hBR,hBR'⟩ := hR.uniform_abs (ha.1.trans ha.2)
  let K := max BL BR
  have hK : 0<K := hBL.trans_le (le_max_left _ _)
  let δ := min cap (min ((b-a)/8) (g/(8*(K+1))))
  have hδ : 0<δ := lt_min hcap (lt_min (div_pos (sub_pos.mpr hab) (by norm_num)) (div_pos hg (by positivity)))
  have hδ₁ : δ≤(b-a)/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂ : δ≤g/(8*(K+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hsep : a+2*δ<b-2*δ := by linarith
  let Z := ∫ t in a..b,middleWeight (leftCut a δ) (rightCut b δ) t
  have hZ : 0<Z := cutMiddle_posIntegral hδ hsep
  refine ⟨δ,hδ,min_le_left _ _,hsep,⟨g/(2*Z),div_pos hg (mul_pos (by norm_num) hZ),?_⟩⟩
  filter_upwards [hgap',hBL',hBR',hcL,hcR] with x hgapx hLx hRx hdL hdR p hp
  have hbound (t : ℝ) (ht : t∈Icc a b) : mkVec4 0 t p.1 p.2∈P.face :=
    ⟨⟨by simpa using ⟨ha.1.trans_le ht.1,ht.2.trans_lt hb.2⟩,by simpa [normSq2] using hp⟩,rfl⟩
  have hL' (t : ℝ) (ht : t∈Icc a b) : dL x (mkVec4 0 t p.1 p.2)≤K :=
    (le_abs_self _).trans ((hLx _ (hbound t ht)).trans (le_max_left _ _))
  have hR' (t : ℝ) (ht : t∈Icc a b) : dR x (mkVec4 0 t p.1 p.2)≤K :=
    (le_abs_self _).trans ((hRx _ (hbound t ht)).trans (le_max_right _ _))
  have hnum := cutCollar_integral_le hδ hK.le hsep.le (hdL p hp) (hdR p hp) hL' hR'
  have hδ₃ := (le_div_iff₀ (show 0<8*(K+1) by positivity)).mp hδ₂
  have hgap'' := hgapx p hp
  unfold junctionSlope
  change g/(2*Z)≤(B x p-A x p-rayIntegral (fun _=>a) (junctionCollar a b δ dL dR) x (mkVec4 0 b p.1 p.2))/Z
  rw [show g/(2*Z)=(g/2)/Z by ring]
  apply div_le_div_of_nonneg_right _ hZ.le
  simp only [rayIntegral,mkVec4_one,mkVec4_two,mkVec4_three,junctionCollar]
  change _≤B x p-A x p-(∫ t in a..b,collarVelocity (leftCut a δ) (rightCut b δ)
    (fun v=>dL x (mkVec4 0 v p.1 p.2)) (fun v=>dR x (mkVec4 0 v p.1 p.2)) t)
  nlinarith [mul_nonneg hδ.le hK.le]

end TruthMines.SubextremalKerrHorizonGluing.Collar

