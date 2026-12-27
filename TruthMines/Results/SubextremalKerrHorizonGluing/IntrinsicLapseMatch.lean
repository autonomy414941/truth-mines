module

public import TruthMines.Results.SubextremalKerrHorizonGluing.JunctionIntrinsic

/-! Matching the true positive vacuum lapses when intrinsic germs agree. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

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

end TruthMines.SubextremalKerrHorizonGluing.Collar

