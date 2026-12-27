module

public import TruthMines.Results.SubextremalKerrHorizonGluing.IntrinsicLapseMatch
public import TruthMines.Results.SubextremalKerrHorizonGluing.JunctionSlopeUniform

/-! Synchronized width choice and exact anchored vacuum lapse on the junction. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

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

