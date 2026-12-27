module
public import TruthMines.Results.SubextremalKerrHorizonGluing.CascadeEquations

/-! Ricci and its normal derivative have zero first variation when the lower jets do. -/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse

open TruthMines.BlackHoleUniqueness Collar

lemma ZeroVariation.derivative {U : Set Vec4} {n : ℕ} {F : Family}
    (h : ZeroVariation U n F) {z : Vec4} (hz : z∈U) :
    HasDerivAt (fun t=>F t z) 0 0 := by
  have he:=variation_spec ((h.smooth z hz).lower (by norm_num : (1:WithTop ℕ∞)≤(n+1:ℕ))).pointDiff
  rw [h.zero z hz] at he
  exact he

lemma zeroJetMetric {l u : ℝ} {F : ℝ→DoubleNullJetData4}
    (h : ∀ i : Fin 19, ZeroVariation (cylH4 l u) 3 (fun t=>jetComponent (F t) i)) :
    ∀ i j : Fin 4,ZeroVariation (cylH4 l u) 3 (fun t z=>jetDoubleNullMetric4 (F t) z i j) := by
  let S:=cylH4 l u
  have hm : MapsTo projH4 S S := fun _ hz=>projH4_mem_cylH4.mpr hz
  have U : ZeroVariation S 3 (fun _ z=>z 0) :=
    ZeroVariation.static fun _ _=>(coordCLM4 0).contDiff.contDiffAt
  have h0 : ZeroVariation S 3 (fun t z=>(F t).Ω₀ (projH4 z)) := (h 0).project hm
  have h1 : ZeroVariation S 3 (fun t z=>(F t).g22 (projH4 z)) := (h 1).project hm
  have h2 : ZeroVariation S 3 (fun t z=>(F t).g23 (projH4 z)) := (h 2).project hm
  have h3 : ZeroVariation S 3 (fun t z=>(F t).g33 (projH4 z)) := (h 3).project hm
  have h4 : ZeroVariation S 3 (fun t z=>(F t).b12 (projH4 z)) := (h 4).project hm
  have h5 : ZeroVariation S 3 (fun t z=>(F t).b13 (projH4 z)) := (h 5).project hm
  have h6 : ZeroVariation S 3 (fun t z=>(F t).k22 (projH4 z)) := (h 6).project hm
  have h7 : ZeroVariation S 3 (fun t z=>(F t).k23 (projH4 z)) := (h 7).project hm
  have h8 : ZeroVariation S 3 (fun t z=>(F t).k33 (projH4 z)) := (h 8).project hm
  have h9 : ZeroVariation S 3 (fun t z=>(F t).w1 (projH4 z)) := (h 9).project hm
  have h10 : ZeroVariation S 3 (fun t z=>(F t).b22 (projH4 z)) := (h 10).project hm
  have h11 : ZeroVariation S 3 (fun t z=>(F t).b23 (projH4 z)) := (h 11).project hm
  have h12 : ZeroVariation S 3 (fun t z=>(F t).h22 (projH4 z)) := (h 12).project hm
  have h13 : ZeroVariation S 3 (fun t z=>(F t).h23 (projH4 z)) := (h 13).project hm
  have h14 : ZeroVariation S 3 (fun t z=>(F t).h33 (projH4 z)) := (h 14).project hm
  have h15 : ZeroVariation S 3 (fun t z=>(F t).w2 (projH4 z)) := (h 15).project hm
  have h16 : ZeroVariation S 3 (fun t z=>(F t).b32 (projH4 z)) := (h 16).project hm
  have h17 : ZeroVariation S 3 (fun t z=>(F t).b33 (projH4 z)) := (h 17).project hm
  have h18 : ZeroVariation S 3 (fun t z=>(F t).tau3 (projH4 z)) := (h 18).project hm
  have hΩ : ZeroVariation S 3 (fun t=>jetOmega4 (F t)) :=
    h0.times (((U.times h9).plus (((U.pow 2).scale (1/2)).times h15)).exp)
  have hB2 : ZeroVariation S 3 (fun t=>jetBeta2 (F t)) :=
    ((U.times h4).plus (((U.pow 2).scale (1/2)).times h10)).plus (((U.pow 3).scale (1/6)).times h16)
  have hB3 : ZeroVariation S 3 (fun t=>jetBeta3 (F t)) :=
    ((U.times h5).plus (((U.pow 2).scale (1/2)).times h11)).plus (((U.pow 3).scale (1/6)).times h17)
  have hG22 : ZeroVariation S 3 (fun t=>jetGamma22 (F t)) :=
    ((h1.plus (U.times h6)).plus (((U.pow 2).scale (1/2)).times h12)).plus
      ((((U.pow 3).scale (1/12)).times h18).times h1)
  have hG23 : ZeroVariation S 3 (fun t=>jetGamma23 (F t)) :=
    ((h2.plus (U.times h7)).plus (((U.pow 2).scale (1/2)).times h13)).plus
      ((((U.pow 3).scale (1/12)).times h18).times h2)
  have hG33 : ZeroVariation S 3 (fun t=>jetGamma33 (F t)) :=
    ((h3.plus (U.times h8)).plus (((U.pow 2).scale (1/2)).times h14)).plus
      ((((U.pow 3).scale (1/12)).times h18).times h3)
  have hmΩ := (hΩ.pow 2).scale (-2)
  have hx := ((hG22.times hB2).plus (hG23.times hB3)).neg
  have hy := ((hG23.times hB2).plus (hG33.times hB3)).neg
  have h11' := ((hG22.times (hB2.pow 2)).plus (((hG23.scale 2).times hB2).times hB3)).plus (hG33.times (hB3.pow 2))
  intro i j
  fin_cases i <;> fin_cases j
  · exact ZeroVariation.const 0
  · exact hmΩ
  · exact ZeroVariation.const 0
  · exact ZeroVariation.const 0
  · exact hmΩ
  · exact h11'
  · exact hx
  · exact hy
  · exact ZeroVariation.const 0
  · exact hx
  · exact hG22
  · exact hG23
  · exact ZeroVariation.const 0
  · exact hy
  · exact hG23
  · exact hG33


lemma zeroJetRicci {l u : ℝ} {F : ℝ→DoubleNullJetData4}
    (h : ∀ i : Fin 19, ZeroVariation (cylH4 l u) 3 (fun t=>jetComponent (F t) i))
    (hc : JetDataContDiffOn4 3 l u (F 0))
    (hΩ : ∀ z∈cylH4 l u,0<(F 0).Ω₀ z)
    {z : Vec4} (hz : z∈cylH4 l u) (hz0 : z 0=0)
    (hxx : 0<(F 0).g22 z) (hd : 0<(F 0).g22 z*(F 0).g33 z-(F 0).g23 z^2)
    (i j : Fin 4) :
    HasDerivAt (fun t=>ricci4 (jetDoubleNullMetric4 (F t)) z i j) 0 0 ∧
    ∀ k : Fin 4,HasDerivAt (fun t=>pderiv4 k (fun q=>ricci4 (jetDoubleNullMetric4 (F t)) q i j) z) 0 0 := by
  let W:=jetDoubleNullDomain4 l u (F 0)
  have hW : IsOpen W := isOpen_jetDoubleNullDomain4 hc
  have hsub : W⊆cylH4 l u:=fun _ h=>h.1
  have hzW : z∈W:=mem_jetDoubleNullDomain4_of_zero hz hz0 hxx hd
  have hRic : ZeroVariation W 1 (fun t z=>ricci4 (jetDoubleNullMetric4 (F t)) z i j) :=
    ZeroVariation.ricci hW (fun i j=>(zeroJetMetric h i j).restrict hsub)
      (fun z hz=>det_jetDoubleNullMetric4_ne_zero hΩ hz) i j
  exact ⟨hRic.derivative hzW,fun k=>(hRic.pd_closed hW k).derivative hzW⟩

lemma zeroComponentOf {U : Set Vec4} {F G : ℝ→DoubleNullJetData4} {d : ℕ}
    (h : ∀ i : Fin 19,i.val<d→ZeroVariation U 3 (fun t=>jetComponent (F t) i))
    (he : ∀ t i,jetComponent (G t) i=if i.val<d then jetComponent (F t) i else fun _=>0)
    (i : Fin 19) : ZeroVariation U 3 (fun t=>jetComponent (G t) i) := by
  by_cases hi : i.val<d
  · rw [show (fun t=>jetComponent (G t) i)=(fun t=>jetComponent (F t) i) from
      funext fun t=>by rw [he,if_pos hi]]
    exact h i hi
  · rw [show (fun t=>jetComponent (G t) i)=(fun _ _=>0) from
      funext fun t=>by rw [he,if_neg hi]]
    exact ZeroVariation.const 0

lemma stage0_component (J : DoubleNullJetData4) (i : Fin 19) :
    jetComponent J.toStage0 i=if i.val<4 then jetComponent J i else fun _=>0 := by
  fin_cases i <;> rfl

lemma zeroStage0 {U : Set Vec4} {F : ℝ→DoubleNullJetData4}
    (h : ∀ i : Fin 19,i.val<4→ZeroVariation U 3 (fun t=>jetComponent (F t) i)) :
    ∀ i : Fin 19,ZeroVariation U 3 (fun t=>jetComponent (F t).toStage0 i) :=
  zeroComponentOf h (fun t=>stage0_component (F t))

lemma stage1_component (J : DoubleNullJetData4) (i : Fin 19) :
    jetComponent J.toStage1 i=if i.val<6 then jetComponent J i else fun _=>0 := by
  fin_cases i <;> rfl

lemma zeroStage1 {U : Set Vec4} {F : ℝ→DoubleNullJetData4}
    (h : ∀ i : Fin 19,i.val<6→ZeroVariation U 3 (fun t=>jetComponent (F t) i)) :
    ∀ i : Fin 19,ZeroVariation U 3 (fun t=>jetComponent (F t).toStage1 i) :=
  zeroComponentOf h (fun t=>stage1_component (F t))

lemma stage2_component (J : DoubleNullJetData4) (i : Fin 19) :
    jetComponent J.toStage2 i=if i.val<9 then jetComponent J i else fun _=>0 := by
  fin_cases i <;> rfl

lemma zeroStage2 {U : Set Vec4} {F : ℝ→DoubleNullJetData4}
    (h : ∀ i : Fin 19,i.val<9→ZeroVariation U 3 (fun t=>jetComponent (F t) i)) :
    ∀ i : Fin 19,ZeroVariation U 3 (fun t=>jetComponent (F t).toStage2 i) :=
  zeroComponentOf h (fun t=>stage2_component (F t))

lemma stage3_component (J : DoubleNullJetData4) (i : Fin 19) :
    jetComponent J.toStage3 i=if i.val<10 then jetComponent J i else fun _=>0 := by
  fin_cases i <;> rfl

lemma zeroStage3 {U : Set Vec4} {F : ℝ→DoubleNullJetData4}
    (h : ∀ i : Fin 19,i.val<10→ZeroVariation U 3 (fun t=>jetComponent (F t) i)) :
    ∀ i : Fin 19,ZeroVariation U 3 (fun t=>jetComponent (F t).toStage3 i) :=
  zeroComponentOf h (fun t=>stage3_component (F t))

lemma stage4_component (J : DoubleNullJetData4) (i : Fin 19) :
    jetComponent J.toStage4 i=if i.val<12 then jetComponent J i else fun _=>0 := by
  fin_cases i <;> rfl

lemma zeroStage4 {U : Set Vec4} {F : ℝ→DoubleNullJetData4}
    (h : ∀ i : Fin 19,i.val<12→ZeroVariation U 3 (fun t=>jetComponent (F t) i)) :
    ∀ i : Fin 19,ZeroVariation U 3 (fun t=>jetComponent (F t).toStage4 i) :=
  zeroComponentOf h (fun t=>stage4_component (F t))

end TruthMines.SubextremalKerrHorizonGluing.Pulse
