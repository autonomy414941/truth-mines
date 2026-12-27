module
public import TruthMines.Results.SubextremalKerrHorizonGluing.TailQuietPair

/-! Construct the two expanding bridges, with a common round central radius scale. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics Polarization Correction AreaJunction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace RayFields

lemma Pair.cut_upper {F : Bool→RayFields X} {l u t : ℝ} {s : ℕ}
    (h : Pair F l u s) (ht : t∈Ioo l u) :
    ∃ C>0,∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→|onCut (fun _=>t) (F c).φ x p|≤C := by
  have h' (c : Bool) := ((h.geo c).radius.cut contDiff_const ht).uniform_bound
  obtain ⟨C₀,h₀,hA⟩:=h' false
  obtain ⟨C₁,h₁,hB⟩:=h' true
  refine ⟨max C₀ C₁,h₀.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hA,hB] with x hx hy c p hp
  cases c
  · exact (hx p hp).trans (le_max_left _ _)
  · exact (hy p hp).trans (le_max_right _ _)

lemma Pair.cut_positive {F : Bool→RayFields X} {l u t : ℝ} {s : ℕ}
    (h : Pair F l u s) (ht : t∈Ioo l u) :
    ∃ d>0,∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→d≤onCut (fun _=>t) (F c).φ x p := by
  have h' (c : Bool) := (h.geo c).radiusPos.cut ht
  obtain ⟨d₀,h₀,hA⟩:=h' false
  obtain ⟨d₁,h₁,hB⟩:=h' true
  refine ⟨min d₀ d₁,lt_min h₀ h₁,?_⟩
  filter_upwards [hA,hB] with x hx hy c p hp
  cases c
  · exact (min_le_left _ _).trans (hx p hp)
  · exact (min_le_right _ _).trans (hy p hp)

structure Connectors (F G : Bool→RayFields X) (s : ℕ) (μ σ : ℝ) where
  δL : ℝ
  δR : ℝ
  δLpos : 0<δL
  δRpos : 0<δR
  δLsmall : δL≤1/16
  δRsmall : δR≤1/16
  left : Bool→RayFields X
  right : Bool→RayFields X
  leftPair : Pair left (-4-δL/2) (-1+δL/2) s
  rightPair : Pair right (14-δR/2) (35/2+δR/2) s
  initial : ∀ c,AnchorGerm ((F c).scale μ) (left c) c (-4) δL
  centerStart : ∀ c,EndpointGerm (quiet σ (-1)) (left c) c (-1) δL
  centerEnd : ∀ c,EndpointGerm (quiet σ 14) (right c) c 14 δR
  tail : ∀ c,AnchorGerm (G c) (right c) c (35/2) δR

theorem exists_connectors {F G : Bool→RayFields X} {s : ℕ} {e f : ℝ}
    (he : 0<e) (hf : 0<f) (hs : 1≤s)
    (hF : Pair F (-4-e) (-4+e) s) (hG : Pair G (35/2-f) (35/2+f) s) :
    ∃ σ>0,∃ μ₀>0,∀ μ>0,μ≤μ₀→Nonempty (Connectors F G s μ σ) := by
  have ha : (-4:ℝ)∈Ioo (-4-e) (-4+e) := ⟨by linarith,by linarith⟩
  have hb : (35/2:ℝ)∈Ioo (35/2-f) (35/2+f) := ⟨by linarith,by linarith⟩
  obtain ⟨C,hC,hCB⟩:=hF.cut_upper ha
  obtain ⟨d,hd,hDB⟩:=hG.cut_positive hb
  let σ:=d/(4*Real.exp 7)
  have hσ : 0<σ := by dsimp [σ]; positivity
  let μ₀:=σ*Real.exp (-1/2)/(2*C)
  have hμ₀ : 0<μ₀ := by dsimp [μ₀]; positivity
  refine ⟨σ,hσ,μ₀,hμ₀,?_⟩
  intro μ hμ hμsmall
  let eL:=min (e/4) (1/16)
  let eR:=min (f/4) (1/16)
  have hEL : 0<eL := lt_min (by linarith) (by norm_num)
  have hER : 0<eR := lt_min (by linarith) (by norm_num)
  have heL : eL≤e/4 := min_le_left _ _
  have heR : eR≤f/4 := min_le_left _ _
  have hQ₁ : Pair (fun _=>quiet (X:=X) σ (-1)) (-1-1/4) (-1+1/4) s :=
    quiet_pair hσ hs (by norm_num)
  have hQ₂ : Pair (fun _=>quiet (X:=X) σ 14) (14-1/4) (14+1/4) s :=
    quiet_pair hσ hs (by norm_num)
  have hμC : μ*C≤σ*Real.exp (-1/2)/2 := by
    have hh:=mul_le_mul_of_nonneg_right hμsmall hC.le
    have hE : μ₀*C=σ*Real.exp (-1/2)/2 := by unfold μ₀; field_simp [hC.ne']
    rwa [hE] at hh
  have hGapL (c : Bool) : CutLower c (fun x p=>onCut (fun _=>(-1:ℝ)) (quiet σ (-1)).φ x p-
      onCut (fun _=>(-4:ℝ)) ((F c).scale μ).φ x p) := by
    refine ⟨σ*Real.exp (-1/2)/2,by positivity,?_⟩
    filter_upwards [hCB] with x hx p hp
    have hV := (le_abs_self _).trans (hx c p hp)
    have hW := (mul_le_mul_of_nonneg_left hV hμ.le).trans hμC
    change μ*(F c).φ x (rayPt p (-4))≤σ*Real.exp (-1/2)/2 at hW
    change _≤σ*Real.exp (-1/2)-μ*(F c).φ x (rayPt p (-4))
    linarith
  have hσD : σ*Real.exp 7=d/4 := by unfold σ; field_simp [Real.exp_ne_zero 7]
  have hGapR (c : Bool) : CutLower c (fun x p=>onCut (fun _=>35/2) (G c).φ x p-
      onCut (fun _=>(14:ℝ)) (quiet σ 14).φ x p) := by
    refine ⟨d/2,half_pos hd,?_⟩
    filter_upwards [hDB] with x hx p hp
    have hV:=hx c p hp
    change d≤(G c).φ x (rayPt p (35/2)) at hV
    change _≤(G c).φ x (rayPt p (35/2))-σ*Real.exp (14/2)
    norm_num at *
    linarith
  obtain ⟨δL,hδL,hδLe,hδQ,_,_,hJL,hAL,hQL,hAL'⟩:=
    (hF.scale hμ).join_exists hQ₁ hs (a:= -4) (b:= -1) (eL:=eL) (eR:=1/16)
      (by norm_num) hEL (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) hGapL true
  obtain ⟨δR,hδR,hδQ',hδRe,_,_,hJR,hQR,hAR,hAR'⟩:=
    hQ₂.join_exists hG hs (a:=14) (b:=35/2) (eL:=1/16) (eR:=eR)
      (by norm_num) (by norm_num) hER (by norm_num) (by norm_num) (by linarith) (by linarith) hGapR false
  exact ⟨⟨δL,δR,hδL,hδR,hδQ,hδQ',
    _,_,hJL,hJR,hAL',hQL,hQR,hAR'⟩⟩

end RayFields

end TruthMines.SubextremalKerrHorizonGluing.Collar
