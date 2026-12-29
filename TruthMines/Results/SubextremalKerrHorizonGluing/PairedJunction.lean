module

public import TruthMines.Results.SubextremalKerrHorizonGluing.JunctionIntrinsic
public import TruthMines.Results.SubextremalKerrHorizonGluing.EndpointExtension

/-!
# Matching the lapse across both charts
-/

@[expose] public section
noncomputable section

open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

/-! ## Matching the true positive vacuum lapses when intrinsic germs agree -/

section IntrinsicLapseMatch

open Filter Set Topology
open Superposition Optics TruthMines.BlackHoleUniqueness
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : Patch} {s : ℕ} {a : ℝ}
    {Ω Ω' φ φ' L M N l m n : Field X}

lemma ExpandingGeometry.intrinsic_match_cyl (h : ExpandingGeometry P s Ω φ L M N)
    (h' : ExpandingGeometry P s Ω' φ' l m n)
    (he : ∀ᶠ x in 𝓝 0,∀ z∈P.face,φ x z=φ' x z ∧
      L x z=l x z ∧ M x z=m x z ∧ N x z=n x z) :
    ∀ᶠ x in 𝓝 0,∀ z∈cylH4 P.lo P.hi,φ x z=φ' x z ∧
      L x z=l x z ∧ M x z=m x z ∧ N x z=n x z := by
  filter_upwards [he] with x hx z hz
  simpa only [h.radiusFixed x z,h'.radiusFixed x z,h.xxFixed x z,h'.xxFixed x z,
    h.xyFixed x z,h'.xyFixed x z,h.yyFixed x z,h'.yyFixed x z] using hx (projH4 z) (Patch.project hz)

lemma ExpandingGeometry.intrinsic_match_speed (h : ExpandingGeometry P s Ω φ L M N)
    (h' : ExpandingGeometry P s Ω' φ' l m n)
    (he : ∀ᶠ x in 𝓝 0,∀ z∈P.face,φ x z=φ' x z ∧
      L x z=l x z ∧ M x z=m x z ∧ N x z=n x z) :
    ∀ᶠ x in 𝓝 0,∀ z∈P.face,partialField 1 φ x z=partialField 1 φ' x z := by
  filter_upwards [h.intrinsic_match_cyl h' he] with x hx z hz
  have hb : ∀ᶠ w in 𝓝 z,w∈cylH4 P.lo P.hi := (isOpen_cylH4 _ _).mem_nhds hz.1
  exact pderiv4_eq_of_eventuallyEq (hb.mono fun w hw=>(hx w hw).1) 1

theorem ExpandingGeometry.lapse_match (h : ExpandingGeometry P s Ω φ L M N)
    (h' : ExpandingGeometry P s Ω' φ' l m n) (hs : 1≤s) (ha : a∈Ioo P.lo P.hi)
    (he : ∀ᶠ x in 𝓝 0,∀ z∈P.face,φ x z=φ' x z ∧
      L x z=l x z ∧ M x z=m x z ∧ N x z=n x z)
    (hcut : ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4 → onCut (fun _=>a) Ω x p=onCut (fun _=>a) Ω' x p) :
    ∀ᶠ x in 𝓝 0,EqOn (Ω x) (Ω' x) (cylH4 P.lo P.hi) := by
  have hR : ∀ᶠ x in 𝓝 0,∀ z∈P.face,ricci4 (jetDoubleNullMetric4
      (stage0JetData4 (Ω' x) (fun w=>φ x w^2*L x w) (fun w=>φ x w^2*M x w)
        (fun w=>φ x w^2*N x w))) z 1 1=0 := by
    filter_upwards [h.intrinsic_match_cyl h' he,h'.ray] with x hx hR z hz
    let J:=stage0JetData4 (Ω' x) (fun w=>φ x w^2*L x w) (fun w=>φ x w^2*M x w)
      (fun w=>φ x w^2*N x w)
    let K:=stage0JetData4 (Ω' x) (fun w=>φ' x w^2*l x w) (fun w=>φ' x w^2*m x w)
      (fun w=>φ' x w^2*n x w)
    have hEq : JetDataEqOn4 (cylH4 P.lo P.hi) J K := by
      intro w hw
      obtain ⟨e0,e1,e2,e3⟩ := hx w hw
      exact ⟨rfl,by simp [J,K,stage0JetData4,e0,e1],by simp [J,K,stage0JetData4,e0,e2],
        by simp [J,K,stage0JetData4,e0,e3],rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have hh := jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 (fun _ hw=>projH4_mem_cylH4.mpr hw) hEq
    change ricci4 (jetDoubleNullMetric4 J) z 1 1=0
    rw [(ricci4_and_pderiv4_eq_on_open (isOpen_cylH4 _ _) hh).1 z hz.1]
    exact hR z hz
  exact expanding_lapse_match hs ha h.lapse h'.lapse h.radius h.xx h.xy h.yy
    h.lapseFixed h'.lapseFixed h.radiusFixed h.xxFixed h.xyFixed h.yyFixed
    h.lapsePos h'.lapsePos h.radiusPos h.speedPos h.xxPos h.detPos h.detEq h.ray hR hcut

theorem JoinedIntrinsic.algebraicGeometry {φ L M N : Field X}
    (h : JoinedIntrinsic P s φ L M N) (hs : 1≤s) (ha : a∈Ioo P.lo P.hi)
    {C : Data X} (hC : CutRep P.chart s C) (hCp : CutLower P.chart C) :
    ExpandingGeometry P s (algebraicLapse (fun _=>a) C φ L M N) φ L M N := by
  have hD := roundDet_time h.xx h.xy h.yy h.xxFixed h.xyFixed h.yyFixed h.detEq
  exact ⟨algebraic_lapse_rep contDiff_const ha hC h.radius h.xx h.xy h.yy
      h.radiusFixed h.xxFixed h.xyFixed h.yyFixed h.speedPos h.detPos,
    h.radius,h.xx,h.xy,h.yy,algebraicLapse_fixed _ _ _ _ _ _,h.radiusFixed,h.xxFixed,h.xyFixed,h.yyFixed,
    algebraic_lapse_lower contDiff_const ha hCp h.radius h.xx h.xy h.yy
      h.radiusFixed h.xxFixed h.xyFixed h.yyFixed h.speedPos h.detPos,
    h.radiusPos,h.speedPos,h.xxPos,h.detPos,h.detEq,
    expanding_ray_equation hs contDiff_const ha hC hCp h.radius h.xx h.xy h.yy
      h.radiusFixed h.xxFixed h.xyFixed h.yyFixed h.radiusPos h.speedPos h.xxPos h.detPos hD⟩

theorem ExpandingGeometry.algebraicAnchor_match
    (h : ExpandingGeometry P s Ω φ L M N) (g : JoinedIntrinsic P s φ' l m n)
    (hs : 1≤s) (ha : a∈Ioo P.lo P.hi)
    (he : ∀ᶠ x in 𝓝 0,∀ z∈P.face,φ x z=φ' x z ∧
      L x z=l x z ∧ M x z=m x z ∧ N x z=n x z) :
    let Ω' := algebraicLapse (fun _=>a) (anchorLapse a Ω φ) φ' l m n
    ExpandingGeometry P s Ω' φ' l m n ∧ ∀ᶠ x in 𝓝 0,EqOn (Ω x) (Ω' x) (cylH4 P.lo P.hi) := by
  let C:=anchorLapse a Ω φ
  let Ω':=algebraicLapse (fun _=>a) C φ' l m n
  have hC := anchorLapse_rep h ha
  have g' := g.algebraicGeometry hs ha hC.1 hC.2
  have hcut : ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4 → onCut (fun _=>a) Ω x p=onCut (fun _=>a) Ω' x p := by
    filter_upwards [h.intrinsic_match_speed g' he,near_iff.mp h.speedPos.pos] with x hx hp' p hp
    let z:=mkVec4 0 a p.1 p.2
    have hz : z∈P.face := ⟨⟨by simpa [z] using ha,by simpa [z,normSq2] using hp⟩,by simp [z]⟩
    have hspeed : onCut (fun _=>a) (partialField 1 φ) x p=
        onCut (fun _=>a) (partialField 1 φ') x p := hx z hz
    have hpos : 0<onCut (fun _=>a) (partialField 1 φ) x p := hp' z hz
    change _=onCut (fun _=>a) (algebraicLapse (fun _=>a) C φ' l m n) x p
    rw [anchorLapse_at,← hspeed]
    unfold C anchorLapse
    field_simp [(Real.sqrt_pos.mpr hpos).ne']
  exact ⟨g',h.lapse_match g' hs ha he hcut⟩

end IntrinsicLapseMatch

/-! ## A single positive transition width on both stereographic charts -/

section JunctionSlopeUniform

open Filter Set Topology MeasureTheory
open Superposition AreaJunction TruthMines.BlackHoleUniqueness
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch} {s : ℕ}
    {dL dR : Field X} {A B : Data X} {a b : ℝ}

theorem junction_slope_uniform_width (ha : a∈Ioo P.lo P.hi) (hb : b∈Ioo P.lo P.hi) (hab : a<b)
    {cap : ℝ} (hcap : 0<cap)
    (hA : CutRep P.chart s A) (hB : CutRep P.chart s B)
    (hL : Rep P s dL) (hR : Rep P s dR)
    (hgap : CutLower P.chart (fun x p=>B x p-A x p))
    (hcL : ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4 → Continuous (fun t=>dL x (mkVec4 0 t p.1 p.2)))
    (hcR : ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4 → Continuous (fun t=>dR x (mkVec4 0 t p.1 p.2))) :
    ∃ δ₀>0,δ₀≤cap ∧ ∀ δ>0,δ≤δ₀ → a+2*δ<b-2*δ ∧ CutLower P.chart (junctionSlope a b δ A B dL dR) := by
  obtain ⟨g,hg,hgap'⟩ := hgap
  obtain ⟨BL,hBL,hBL'⟩ := hL.uniform_abs (ha.1.trans ha.2)
  obtain ⟨BR,hBR,hBR'⟩ := hR.uniform_abs (ha.1.trans ha.2)
  let K := max BL BR
  have hK : 0<K := hBL.trans_le (le_max_left _ _)
  let δ₀ := min cap (min ((b-a)/8) (g/(8*(K+1))))
  have hδ₀ : 0<δ₀ := lt_min hcap (lt_min (div_pos (sub_pos.mpr hab) (by norm_num)) (div_pos hg (by positivity)))
  refine ⟨δ₀,hδ₀,min_le_left _ _,?_⟩
  intro δ hδ hδle
  have hδ₁ : δ≤(b-a)/8 := hδle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₂ : δ≤g/(8*(K+1)) := hδle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsep : a+2*δ<b-2*δ := by linarith
  let Z := ∫ t in a..b,middleWeight (leftCut a δ) (rightCut b δ) t
  have hZ : 0<Z := cutMiddle_posIntegral hδ hsep
  refine ⟨hsep,⟨g/(2*Z),div_pos hg (mul_pos (by norm_num) hZ),?_⟩⟩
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

end JunctionSlopeUniform

/-! ## Synchronized width choice and exact anchored vacuum lapse on the junction -/

open Filter Set Topology
open Superposition Optics AreaJunction TruthMines.BlackHoleUniqueness
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}

theorem sharedJunction_width {a b εL εR : ℝ} {P Q : Bool → Patch}
    {Ω Ω' φL φR L M N l m n : Bool → Field X}
    (hab : a<b)
    (hL : ∀ c,ExpandingGeometry (P c) s (Ω c) (φL c) (L c) (M c) (N c))
    (hR : ∀ c,ExpandingGeometry (Q c) s (Ω' c) (φR c) (l c) (m c) (n c))
    (hcL : ∀ c,(P c).chart=c) (hcR : ∀ c,(Q c).chart=c)
    (heL : 0<εL) (heR : 0<εR)
    (hloL : ∀ c,(P c).lo<a-2*εL) (hhiL : ∀ c,a+2*εL<(P c).hi)
    (hloR : ∀ c,(Q c).lo<b-2*εR) (hhiR : ∀ c,b+2*εR<(Q c).hi)
    (hgap : ∀ c,CutLower c (fun x p=>onCut (fun _=>b) (φR c) x p-onCut (fun _=>a) (φL c) x p)) :
    ∃ δ>0,δ≤εL ∧ δ≤εR ∧ δ≤1 ∧ a+2*δ<b-2*δ ∧
      ∀ c,CutLower c (junctionSlope a b δ (onCut (fun _=>a) (φL c)) (onCut (fun _=>b) (φR c))
        (extendCollarField a εL (ExpandingGeometry.speedField (φL c)))
        (extendCollarField b εR (ExpandingGeometry.speedField (φR c)))) := by
  let cap:=min εL (min εR 1)
  let A (c : Bool):=onCut (fun _=>a) (φL c)
  let B (c : Bool):=onCut (fun _=>b) (φR c)
  let dL (c : Bool):=extendCollarField a εL (ExpandingGeometry.speedField (φL c))
  let dR (c : Bool):=extendCollarField b εR (ExpandingGeometry.speedField (φR c))
  have hcap : 0<cap := lt_min heL (lt_min heR zero_lt_one)
  have h (c : Bool) :
      ∃ δ₀>0,δ₀≤cap ∧ ∀ δ>0,δ≤δ₀ → a+2*δ<b-2*δ ∧ CutLower c
        (junctionSlope a b δ (A c) (B c) (dL c) (dR c)) := by
    let W:=joinWide c a b
    have ha : a∈Ioo (P c).lo (P c).hi := ⟨by linarith [hloL c],by linarith [hhiL c]⟩
    have hb : b∈Ioo (Q c).lo (Q c).hi := ⟨by linarith [hloR c],by linarith [hhiR c]⟩
    have hWa : a∈Ioo W.lo W.hi := ⟨by change a-1<a; linarith,by change a<b+1; linarith⟩
    have hWb : b∈Ioo W.lo W.hi := ⟨by change a-1<b; linarith,by change b<b+1; linarith⟩
    have hA : CutRep c s (A c) := by simpa [hcL c] using (hL c).radius.cut (a:=fun _=>a) contDiff_const ha
    have hB : CutRep c s (B c) := by simpa [hcR c] using (hR c).radius.cut (a:=fun _=>b) contDiff_const hb
    exact junction_slope_uniform_width (P:=W) hWa hWb hab hcap hA hB
      (extendCollarField_rep (hL c).speedField_rep (hcL c) heL (hloL c) (hhiL c))
      (extendCollarField_rep (hR c).speedField_rep (hcR c) heR (hloR c) (hhiR c)) (hgap c)
      (extendCollarField_continuous (hL c).speedField_rep ExpandingGeometry.speedField_fixed heL (hloL c) (hhiL c))
      (extendCollarField_continuous (hR c).speedField_rep ExpandingGeometry.speedField_fixed heR (hloR c) (hhiR c))
  obtain ⟨d₀,hd₀,hc₀,h₀⟩ := h false
  obtain ⟨d₁,hd₁,hc₁,h₁⟩ := h true
  let δ:=min d₀ d₁
  have hd : 0<δ := lt_min hd₀ hd₁
  have hD : δ≤cap := (min_le_left _ _).trans hc₀
  have hsep := (h₀ δ hd (min_le_left _ _)).1
  refine ⟨δ,hd,hD.trans (min_le_left _ _),hD.trans ((min_le_right _ _).trans (min_le_left _ _)),
    hD.trans ((min_le_right _ _).trans (min_le_right _ _)),hsep,?_⟩
  intro c
  cases c
  · exact (h₀ δ hd (min_le_left _ _)).2
  · exact (h₁ δ hd (min_le_right _ _)).2

variable {P Q : Patch} {a : ℝ} {Ω φ L M N : Field X}

lemma JoinedIntrinsic.restrict (h : JoinedIntrinsic P s φ L M N)
    (hc : P.chart=Q.chart) (hsub : Q.face⊆P.face) :
    JoinedIntrinsic Q s φ L M N :=
  ⟨h.radius.restrictPatch hc hsub,h.xx.restrictPatch hc hsub,h.xy.restrictPatch hc hsub,h.yy.restrictPatch hc hsub,
    h.radiusFixed,h.xxFixed,h.xyFixed,h.yyFixed,h.radiusPos.restrictPatch hsub,h.speedPos.restrictPatch hsub,
    h.xxPos.restrictPatch hsub,h.detPos.restrictPatch hsub,h.detEq.mono fun x hx z hz=>hx z (hsub hz)⟩

theorem JoinedIntrinsic.anchor {E T V : Patch} {Ω₀ φ₀ L₀ M₀ N₀ : Field X}
    (h : JoinedIntrinsic T s φ L M N) (g : ExpandingGeometry E s Ω₀ φ₀ L₀ M₀ N₀)
    (hs : 1≤s) (haT : a∈Ioo T.lo T.hi) (haE : a∈Ioo E.lo E.hi) (haV : a∈Ioo V.lo V.hi)
    (hc : E.chart=T.chart) (hcV : E.chart=V.chart)
    (hsubT : V.face⊆T.face) (hsubE : V.face⊆E.face)
    (he : ∀ᶠ x in 𝓝 0,∀ z∈V.face,φ₀ x z=φ x z ∧ L₀ x z=L x z ∧ M₀ x z=M x z ∧ N₀ x z=N x z) :
    let Ω:=algebraicLapse (fun _=>a) (anchorLapse a Ω₀ φ₀) φ L M N
    ExpandingGeometry T s Ω φ L M N ∧ ∀ᶠ x in 𝓝 0,EqOn (Ω₀ x) (Ω x) (cylH4 V.lo V.hi) := by
  have hC := anchorLapse_rep g haE
  have hC' : CutRep T.chart s (anchorLapse a Ω₀ φ₀) := hc ▸ hC.1
  have hCp' : CutLower T.chart (anchorLapse a Ω₀ φ₀) := hc ▸ hC.2
  have hg := h.algebraicGeometry hs haT hC' hCp'
  have hh := (g.restrict hcV hsubE).algebraicAnchor_match (h.restrict (hc.symm.trans hcV) hsubT) hs haV he
  exact ⟨hg,hh.2⟩

end TruthMines.SubextremalKerrHorizonGluing.Collar
