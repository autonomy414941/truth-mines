module

public import TruthMines.Results.SubextremalKerrHorizonGluing.EndpointExtension

/-!
# Construct the intervening radius and shape from the actual endpoint data

The requested common width is supplied by the uniform slope bound.
The radius has a positive derivative everywhere, and both endpoint
germs of all optical shape components are recovered exactly.
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics AreaJunction TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}

def joinPatch (c : Bool) (a b δ : ℝ) : Patch := ⟨c,a-δ/2,b+δ/2⟩
def joinWide (c : Bool) (a b : ℝ) : Patch := ⟨c,a-1,b+1⟩

def joinedRadius (a b εL εR δ : ℝ) (φL φR : Field X) : Field X :=
  junctionRadius a b δ (onCut (fun _=>a) φL) (onCut (fun _=>b) φR)
    (extendCollarField a εL (ExpandingGeometry.speedField φL))
    (extendCollarField b εR (ExpandingGeometry.speedField φR))

def joinedShape (a b εL εR δ : ℝ) (L M N l m n : Field X) (i : Fin 3) : Field X :=
  junctionShape a δ (extendCollarField a εL L) (extendCollarField a εL M) (extendCollarField a εL N)
    (extendCollarField b εR l) (extendCollarField b εR m) (extendCollarField b εR n) i

structure JoinedIntrinsic (P : Patch) (s : ℕ) (φ L M N : Field X) : Prop where
  radius : Rep P s φ
  xx : Rep P s L
  xy : Rep P s M
  yy : Rep P s N
  radiusFixed : Fixed φ
  xxFixed : Fixed L
  xyFixed : Fixed M
  yyFixed : Fixed N
  radiusPos : Lower P φ
  speedPos : Lower P (partialField 1 φ)
  xxPos : Lower P L
  detPos : Lower P (area L M N)
  detEq : ∀ᶠ x in 𝓝 (0:X),∀ z∈P.face,area L M N x z=(roundWeight4 z)^2

variable {P Q : Patch} {a b εL εR δ : ℝ} {c : Bool}
    {Ω Ω' φL φR L M N l m n : Field X}

theorem joined_intrinsic (hL : ExpandingGeometry P s Ω φL L M N)
    (hR : ExpandingGeometry Q s Ω' φR l m n)
    (hcL : P.chart=c) (hcR : Q.chart=c)
    (heL : 0<εL) (heR : 0<εR)
    (hloL : P.lo<a-2*εL) (hhiL : a+2*εL<P.hi)
    (hloR : Q.lo<b-2*εR) (hhiR : b+2*εR<Q.hi)
    (hδ : 0<δ) (hδL : δ≤εL) (hδR : δ≤εR) (hδ1 : δ≤1)
    (hsep : a+2*δ<b-2*δ)
    (hS : CutLower c (junctionSlope a b δ (onCut (fun _=>a) φL) (onCut (fun _=>b) φR)
      (extendCollarField a εL (ExpandingGeometry.speedField φL))
      (extendCollarField b εR (ExpandingGeometry.speedField φR)))) :
    let φ:=joinedRadius a b εL εR δ φL φR
    let S:=joinedShape a b εL εR δ L M N l m n
    JoinedIntrinsic (joinPatch c a b δ) s φ (S 0) (S 1) (S 2) ∧
      (∀ᶠ x in 𝓝 0,∀ z∈(joinPatch c a b δ).face,|z 1-a|≤δ  → 
        φ x z=φL x z ∧ S 0 x z=L x z ∧ S 1 x z=M x z ∧ S 2 x z=N x z) ∧
      (∀ᶠ x in 𝓝 0,∀ z∈(joinPatch c a b δ).face,|z 1-b|≤δ  → 
        φ x z=φR x z ∧ S 0 x z=l x z ∧ S 1 x z=m x z ∧ S 2 x z=n x z) := by
  let W:=joinWide c a b
  let T:=joinPatch c a b δ
  let A:=onCut (fun _=>a) φL
  let B:=onCut (fun _=>b) φR
  let dL:=extendCollarField a εL (ExpandingGeometry.speedField φL)
  let dR:=extendCollarField b εR (ExpandingGeometry.speedField φR)
  let φ:=joinedRadius a b εL εR δ φL φR
  let S:=joinedShape a b εL εR δ L M N l m n
  have hab : a<b := by linarith
  have hWa : a∈Ioo W.lo W.hi := ⟨by change a-1<a; linarith,by change a<b+1; linarith⟩
  have hWb : b∈Ioo W.lo W.hi := ⟨by change a-1<b; linarith,by change b<b+1; linarith⟩
  have ha : a∈Ioo P.lo P.hi := ⟨by linarith,by linarith⟩
  have hb : b∈Ioo Q.lo Q.hi := ⟨by linarith,by linarith⟩
  have hsub : T.face⊆W.face := by
    intro z hz
    have ht : a-δ/2<z 1 ∧ z 1<b+δ/2 := hz.1.1
    exact ⟨⟨⟨by change a-1<z 1; linarith [ht.1],by change z 1<b+1; linarith [ht.2]⟩,hz.1.2⟩,hz.2⟩
  have hA : CutRep W.chart s A := by simpa [W,joinWide,hcL] using hL.radius.cut (a:=fun _=>a) contDiff_const ha
  have hB : CutRep W.chart s B := by simpa [W,joinWide,hcR] using hR.radius.cut (a:=fun _=>b) contDiff_const hb
  have hAr : CutLower W.chart A := by simpa [W,joinWide,hcL] using hL.radiusPos.cut ha
  have hdl : Rep W s dL := extendCollarField_rep hL.speedField_rep hcL heL hloL hhiL
  have hdr : Rep W s dR := extendCollarField_rep hR.speedField_rep hcR heR hloR hhiR
  have hdlp : Lower W dL := extendCollarField_lower hL.speedField_lower heL hloL hhiL
  have hdrp : Lower W dR := extendCollarField_lower hR.speedField_lower heR hloR hhiR
  have hcDL := extendCollarField_continuous hL.speedField_rep (ExpandingGeometry.speedField_fixed (φ:=φL)) heL hloL hhiL
  have hcDR := extendCollarField_continuous hR.speedField_rep (ExpandingGeometry.speedField_fixed (φ:=φR)) heR hloR hhiR
  have hφ : Rep W s φ := junctionRadius_rep hWa hWb hA hB hdl hdr
  have hdLf : Fixed dL := extendCollarField_fixed ExpandingGeometry.speedField_fixed
  have hdRf : Fixed dR := extendCollarField_fixed ExpandingGeometry.speedField_fixed
  have hφf : Fixed φ := junctionRadius_fixed
  obtain ⟨d₁,hd₁,he₁⟩ := hdlp
  obtain ⟨d₂,hd₂,he₂⟩ := hdrp
  let d:=min d₁ d₂
  have hd : 0<d := lt_min hd₁ hd₂
  have hVL : ∀ᶠ x in 𝓝 (0:X),∀ z∈W.face,0<leftCut a δ (z 1) → d≤dL x z :=
    (near_iff.mp he₁).mono fun x hx z hz _=>(min_le_left _ _).trans (hx z hz)
  have hVR : ∀ᶠ x in 𝓝 (0:X),∀ z∈W.face,0<rightCut b δ (z 1) → d≤dR x z :=
    (near_iff.mp he₂).mono fun x hx z hz _=>(min_le_right _ _).trans (hx z hz)
  have hV := junction_velocity_lower hδ hsep.le hS hd hVL hVR
  have hv : Lower W (partialField 1 φ) :=
    hV.congr ((junctionRadius_time_eq hφ hdLf hdRf hcDL hcDR).mono fun q hq=>hq.symm)
  have hLeftR : ∀ᶠ x in 𝓝 0,∀ z∈T.face,|z 1-a|≤δ → φ x z=φL x z := by
    filter_upwards [hcDL,hcDR,radius_ray_deriv hL heL hloL hhiL] with x hcl hcr hd' z hz ht
    let p:=angle z
    have hp : normSq2 p<4 := hz.1.2
    have hz' : mkVec4 0 (z 1) p.1 p.2=z := by simpa [p,angle] using (projH4_eq_mkVec4 z).symm.trans (projH4_eq_self hz.2)
    rw [← hz']
    apply junctionRadius_left_exact hδ hsep ht (hcl p hp) (hcr p hp) (u:=fun t=>φL x (mkVec4 0 t p.1 p.2)) rfl
    intro t htu
    have htu' := mem_uIcc.mp htu
    have ht' := abs_le.mp ht
    apply hd' p t ?_ hp
    rcases htu' with h|h <;> exact ⟨by linarith [h.1,h.2,ht'.1,ht'.2],by linarith [h.1,h.2,ht'.1,ht'.2]⟩
  have hRightR : ∀ᶠ x in 𝓝 0,∀ z∈T.face,|z 1-b|≤δ → φ x z=φR x z := by
    filter_upwards [hcDL,hcDR,radius_ray_deriv hR heR hloR hhiR] with x hcl hcr hd' z hz ht
    let p:=angle z
    have hp : normSq2 p<4 := hz.1.2
    have hz' : mkVec4 0 (z 1) p.1 p.2=z := by simpa [p,angle] using (projH4_eq_mkVec4 z).symm.trans (projH4_eq_self hz.2)
    rw [← hz']
    apply junctionRadius_right_exact hδ hsep ht (hcl p hp) (hcr p hp) (u:=fun t=>φR x (mkVec4 0 t p.1 p.2)) rfl
    intro t htu
    have htu' := mem_uIcc.mp htu
    have ht' := abs_le.mp ht
    apply hd' p t ?_ hp
    rcases htu' with h|h <;> exact ⟨by linarith [h.1,h.2,ht'.1,ht'.2],by linarith [h.1,h.2,ht'.1,ht'.2]⟩
  obtain ⟨d₃,hd₃,he₃⟩ := junctionRadius_lower_after hWa hAr hV hcDL hcDR
  obtain ⟨d₄,hd₄,he₄⟩ := hL.radiusPos
  have hφp : Lower T φ := by
    refine ⟨min d₃ d₄,lt_min hd₃ hd₄,near_iff.mpr ?_⟩
    filter_upwards [he₃,near_iff.mp he₄,hLeftR] with x hx hy he z hz
    by_cases ht : a≤z 1
    · exact (min_le_left _ _).trans (hx z (hsub hz) ht)
    · have ht' : a-δ/2<z 1 := hz.1.1.1
      have hh : |z 1-a|≤δ := abs_le.mpr ⟨by linarith,by linarith⟩
      rw [he z hz hh]
      exact (min_le_right _ _).trans (hy z ⟨⟨⟨by linarith,by linarith⟩,hz.1.2⟩,hz.2⟩)
  have hSL (F : Field X) (hF : Rep P s F) : Rep W s (extendCollarField a εL F) :=
    extendCollarField_rep hF hcL heL hloL hhiL
  have hSR (F : Field X) (hF : Rep Q s F) : Rep W s (extendCollarField b εR F) :=
    extendCollarField_rep hF hcR heR hloR hhiR
  have hSg := junctionShape_geometry (a:=a) (δ:=δ) (hWa.1.trans hWa.2)
    (hSL L hL.xx) (hSL M hL.xy) (hSL N hL.yy) (hSR l hR.xx) (hSR m hR.xy) (hSR n hR.yy)
    (extendCollarField_lower hL.xxPos heL hloL hhiL) (extendCollarField_lower hR.xxPos heR hloR hhiR)
    (extendCollarField_det_lower hL heL hloL hhiL) (extendCollarField_det_lower hR heR hloR hhiR)
  have hSf (i : Fin 3) : Fixed (S i) :=
    junctionShape_fixed (extendCollarField_fixed hL.xxFixed) (extendCollarField_fixed hL.xyFixed)
      (extendCollarField_fixed hL.yyFixed) (extendCollarField_fixed hR.xxFixed) (extendCollarField_fixed hR.xyFixed)
      (extendCollarField_fixed hR.yyFixed) i
  refine ⟨⟨hφ.restrictPatch rfl hsub,(hSg.1 0).restrictPatch rfl hsub,(hSg.1 1).restrictPatch rfl hsub,
    (hSg.1 2).restrictPatch rfl hsub,hφf,hSf 0,hSf 1,hSf 2,hφp,hv.restrictPatch hsub,
    hSg.2.1.restrictPatch hsub,hSg.2.2.1.restrictPatch hsub,hSg.2.2.2.mono fun x hx z hz=>hx z (hsub hz)⟩,?_,?_⟩
  · filter_upwards [hLeftR,extendCollarField_det (Q:=W) hL heL hloL hhiL,
      near_iff.mp (extendCollarField_det_lower (Q:=W) hL heL hloL hhiL).pos] with x hx hd' hp z hz ht
    have hh := abs_le.mp ht
    have hzE : |z 1-a|≤εL := ht.trans hδL
    have he := junctionShape_left (a:=a) (δ:=δ) (l:=extendCollarField b εR l)
      (m:=extendCollarField b εR m) (n:=extendCollarField b εR n) hδ (by linarith)
      (hd' z (hsub hz)) (hp z (hsub hz))
    exact ⟨hx z hz ht,by simpa [S,joinedShape,extendCollarField_eq heL x hzE] using he⟩
  · filter_upwards [hRightR,extendCollarField_det (Q:=W) hR heR hloR hhiR,
      near_iff.mp (extendCollarField_det_lower (Q:=W) hR heR hloR hhiR).pos] with x hx hd' hp z hz ht
    have hh := abs_le.mp ht
    have hzE : |z 1-b|≤εR := ht.trans hδR
    have he := junctionShape_right (a:=a) (δ:=δ) (L:=extendCollarField a εL L)
      (M:=extendCollarField a εL M) (N:=extendCollarField a εL N) hδ (by linarith)
      (hd' z (hsub hz)) (hp z (hsub hz))
    exact ⟨hx z hz ht,by simpa [S,joinedShape,extendCollarField_eq heR x hzE] using he⟩

end TruthMines.SubextremalKerrHorizonGluing.Collar

