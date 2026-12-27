module

public import TruthMines.Results.SubextremalKerrHorizonGluing.OpticalPasting
public import TruthMines.Results.SubextremalKerrHorizonGluing.JetUniqueness

/-!
# Exact patching of the smooth optical vacuum characteristic data
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Pulse Optics AreaJunction TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {P Q T : Patch} {s : ℕ} {Ω L M N Ω' L' M' N' : Field X} {a δ : ℝ}

structure OpticalPiece (P : Patch) (s : ℕ) (Ω L M N : Field X) : Prop where
  seed : Seed P s Ω L M N
  lapseFixed : Fixed Ω
  xxFixed : Fixed L
  xyFixed : Fixed M
  yyFixed : Fixed N
  ray : ∀ᶠ x in 𝓝 0,∀ z∈P.face,
    ricci4 (jetDoubleNullMetric4 (stage0JetData4 (Ω x) (L x) (M x) (N x))) z 1 1=0

lemma pastedField_agreement_left {F G : Field X} (hδ : 0<δ)
    (hl : P.lo=T.lo) (hLp : a+4*δ<P.hi) (hRq : Q.lo<a-2*δ) (hQhi : a+4*δ<Q.hi)
    {x : X} (h : ∀ z∈cylH4 Q.lo P.hi, z 1<Q.hi→z 1>P.lo→F x z=G x z) :
    EqOn (pastedField a δ F G x) (F x) (cylH4 T.lo (a+3*δ)) := by
  intro z hz
  by_cases htime : z 1≤a+δ
  · exact pastedField_left hδ htime
  · apply pastedField_middle hδ ⟨by linarith,hz.1.2.le⟩
    exact h z ⟨⟨by linarith,by linarith [hz.1.2]⟩,hz.2⟩
      (by linarith [hz.1.2]) (by simpa [hl] using hz.1.1)

lemma pastedField_agreement_right {F G : Field X} (hδ : 0<δ)
    (hh : Q.hi=T.hi) (hLp : a+4*δ<P.hi) (hRq : Q.lo<a-2*δ) (hPlo : P.lo<a-2*δ)
    {x : X} (h : ∀ z∈cylH4 Q.lo P.hi,z 1<Q.hi→z 1>P.lo→F x z=G x z) :
    EqOn (pastedField a δ F G x) (G x) (cylH4 (a-δ) T.hi) := by
  intro z hz
  by_cases htime : a+2*δ≤z 1
  · exact pastedField_right hδ htime
  · have he := h z ⟨⟨by linarith [hz.1.1],by linarith⟩,hz.2⟩
      (by simpa [hh] using hz.1.2) (by linarith [hz.1.1])
    exact (pastedField_middle hδ ⟨hz.1.1.le,by linarith⟩ he).trans he

theorem OpticalPiece.paste (hF : OpticalPiece P s Ω L M N) (hG : OpticalPiece Q s Ω' L' M' N')
    (hδ : 0<δ) (hpc : P.chart=T.chart) (hqc : Q.chart=T.chart)
    (hlo : P.lo=T.lo) (hhi : Q.hi=T.hi)
    (hPL : P.lo<a-2*δ) (hPH : a+4*δ<P.hi)
    (hQL : Q.lo<a-2*δ) (hQH : a+4*δ<Q.hi)
    (he : ∀ᶠ x in 𝓝 0,∀ z∈cylH4 Q.lo P.hi,z 1<Q.hi→z 1>P.lo→
      Ω x z=Ω' x z ∧ L x z=L' x z ∧ M x z=M' x z ∧ N x z=N' x z) :
    OpticalPiece T s (pastedField a δ Ω Ω') (pastedField a δ L L')
      (pastedField a δ M M') (pastedField a δ N N') := by
  have hm₁ := paste_upper_map (P:=P) (T:=T) hδ hlo (by linarith) hPH
  have hm₂ := paste_lower_map (Q:=Q) (T:=T) hδ hhi hQL (by linarith)
  have hχ (t : ℝ) : 0≤leftCut a δ t ∧ leftCut a δ t≤1 :=
    ⟨leftCut_nonneg _ _ _,leftCut_le_one _ _ _⟩
  have hrep {F G : Field X} (hF : Rep P s F) (hG : Rep Q s G) :
      Rep T s (pastedField a δ F G) :=
    pastedField_rep hδ hpc hqc hlo hhi (by linarith) hPH hQL (by linarith) hF hG
  have hlow {F G : Field X} (hF : Lower P F) (hG : Lower Q G) :
      Lower T (pastedField a δ F G) :=
    blendAngular_lower hχ (hF.timeCompose hm₁) (hG.timeCompose hm₂)
  have hdet : Lower T (area (pastedField a δ L L') (pastedField a δ M M') (pastedField a δ N N')) :=
    blendAngular_det_lower hχ (hF.seed.elliptic.timeCompose hm₁) (hG.seed.elliptic.timeCompose hm₂)
      (hF.seed.det.timeCompose hm₁) (hG.seed.det.timeCompose hm₂)
  have hseed : Seed T s (pastedField a δ Ω Ω') (pastedField a δ L L')
      (pastedField a δ M M') (pastedField a δ N N') :=
    ⟨Order.of_rep (hrep (hF.seed.lapse.rep s (by omega)) (hG.seed.lapse.rep s (by omega))) le_rfl (by omega),
      Order.of_rep (hrep (hF.seed.xx.rep s (by omega)) (hG.seed.xx.rep s (by omega))) le_rfl (by omega),
      Order.of_rep (hrep (hF.seed.xy.rep s (by omega)) (hG.seed.xy.rep s (by omega))) le_rfl (by omega),
      Order.of_rep (hrep (hF.seed.yy.rep s (by omega)) (hG.seed.yy.rep s (by omega))) le_rfl (by omega),
      hlow hF.seed.pos hG.seed.pos,hlow hF.seed.elliptic hG.seed.elliptic,hdet⟩
  refine ⟨hseed,pastedField_fixed hF.lapseFixed hG.lapseFixed,
    pastedField_fixed hF.xxFixed hG.xxFixed,pastedField_fixed hF.xyFixed hG.xyFixed,
    pastedField_fixed hF.yyFixed hG.yyFixed,?_⟩
  filter_upwards [he,hF.ray,hG.ray] with x hx hRayF hRayG z hz
  let A := stage0JetData4 (pastedField a δ Ω Ω' x) (pastedField a δ L L' x)
    (pastedField a δ M M' x) (pastedField a δ N N' x)
  let B := stage0JetData4 (Ω x) (L x) (M x) (N x)
  let C := stage0JetData4 (Ω' x) (L' x) (M' x) (N' x)
  have hLeft : JetDataEqOn4 (cylH4 T.lo (a+3*δ)) A B := by
    intro w hw
    exact ⟨pastedField_agreement_left hδ hlo hPH hQL hQH (fun z hz h₁ h₂=>(hx z hz h₁ h₂).1) hw,
      pastedField_agreement_left hδ hlo hPH hQL hQH (fun z hz h₁ h₂=>(hx z hz h₁ h₂).2.1) hw,
      pastedField_agreement_left hδ hlo hPH hQL hQH (fun z hz h₁ h₂=>(hx z hz h₁ h₂).2.2.1) hw,
      pastedField_agreement_left hδ hlo hPH hQL hQH (fun z hz h₁ h₂=>(hx z hz h₁ h₂).2.2.2) hw,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hRight : JetDataEqOn4 (cylH4 (a-δ) T.hi) A C := by
    intro w hw
    exact ⟨pastedField_agreement_right hδ hhi hPH hQL hPL (fun z hz h₁ h₂=>(hx z hz h₁ h₂).1) hw,
      pastedField_agreement_right hδ hhi hPH hQL hPL (fun z hz h₁ h₂=>(hx z hz h₁ h₂).2.1) hw,
      pastedField_agreement_right hδ hhi hPH hQL hPL (fun z hz h₁ h₂=>(hx z hz h₁ h₂).2.2.1) hw,
      pastedField_agreement_right hδ hhi hPH hQL hPL (fun z hz h₁ h₂=>(hx z hz h₁ h₂).2.2.2) hw,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  change ricci4 (jetDoubleNullMetric4 A) z 1 1=0
  by_cases htime : z 1<a+3*δ
  · have hz' : z∈cylH4 T.lo (a+3*δ) := ⟨⟨hz.1.1.1,htime⟩,hz.1.2⟩
    have hEq := jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 (fun _ hw=>projH4_mem_cylH4.mpr hw) hLeft
    rw [(ricci4_and_pderiv4_eq_on_open (isOpen_cylH4 _ _) hEq).1 z hz' 1 1]
    exact hRayF z ⟨⟨⟨by simpa [hlo] using hz.1.1.1,by linarith⟩,hz.1.2⟩,hz.2⟩
  · have hz' : z∈cylH4 (a-δ) T.hi := ⟨⟨by linarith,hz.1.1.2⟩,hz.1.2⟩
    have hEq := jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 (fun _ hw=>projH4_mem_cylH4.mpr hw) hRight
    rw [(ricci4_and_pderiv4_eq_on_open (isOpen_cylH4 _ _) hEq).1 z hz' 1 1]
    exact hRayG z ⟨⟨⟨by linarith,by simpa [hhi] using hz.1.1.2⟩,hz.1.2⟩,hz.2⟩

end TruthMines.SubextremalKerrHorizonGluing.Collar

