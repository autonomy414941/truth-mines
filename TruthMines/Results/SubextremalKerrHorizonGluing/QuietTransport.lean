module

public import TruthMines.Results.SubextremalKerrHorizonGluing.StationaryCalculus
public import TruthMines.Results.SubextremalKerrHorizonGluing.StereoJetInvolution

/-!
# Vacuum jets on a stationary interval
-/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse

/-! ## Ricci and its normal derivative have zero first variation when the lower jets do -/

section QuietJetCalculus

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
      funext fun t=>by rw [he,ite_eq_left hi]]
    exact h i hi
  · rw [show (fun t=>jetComponent (G t) i)=(fun _ _=>0) from
      funext fun t=>by rw [he,ite_eq_right hi]]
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

end QuietJetCalculus

/-! ## Stationary optical coefficients annihilate the linear response of the homogeneous transport matrices -/

open TruthMines.BlackHoleUniqueness Optics

structure QuietSeed (l u : ℝ) (F : ℝ→DoubleNullJetData4) : Prop where
  Ω : ZeroVariation (cylH4 l u) 3 (fun t=>(F t).Ω₀)
  xx : ZeroVariation (cylH4 l u) 3 (fun t=>(F t).g22)
  xy : ZeroVariation (cylH4 l u) 3 (fun t=>(F t).g23)
  yy : ZeroVariation (cylH4 l u) 3 (fun t=>(F t).g33)
  pos : ∀ z∈cylH4 l u,0<(F 0).Ω₀ z
  posXX : ∀ z∈cylH4 l u,0<(F 0).g22 z
  det : ∀ z∈cylH4 l u,0<(F 0).g22 z*(F 0).g33 z-(F 0).g23 z^2
  stationary : ∀ z∈cylH4 l u,pderiv4 1 (F 0).Ω₀ z=0 ∧ pderiv4 1 (F 0).g22 z=0 ∧
    pderiv4 1 (F 0).g23 z=0 ∧ pderiv4 1 (F 0).g33 z=0

namespace QuietSeed

variable {l u : ℝ} {F : ℝ→DoubleNullJetData4} (h : QuietSeed l u F)
include h

lemma drift : ZeroVariation (cylH4 l u) 2 (fun t=>stage1Drift4 (F t).Ω₀ (F t).g22 (F t).g23 (F t).g33) := by
  have ho:=isOpen_cylH4 l u
  have hm : MapsTo projH4 (cylH4 l u) (cylH4 l u):=fun _ hz=>projH4_mem_cylH4.mpr hz
  have L:=h.xx.low (m:=2) (by omega)
  have M:=h.xy.low (m:=2) (by omega)
  have N:=h.yy.low (m:=2) (by omega)
  have Ω:=h.Ω.low (m:=2) (by omega)
  have dL:=h.xx.pd_closed ho 1
  have dM:=h.xy.pd_closed ho 1
  have dN:=h.yy.pd_closed ho 1
  have dΩ:=h.Ω.pd_closed ho 1
  have Δ:=((L.times N).minus (M.pow 2)).scale 2
  have hΔ : ∀ z∈cylH4 l u,2*((F 0).g22 z*(F 0).g33 z-(F 0).g23 z^2)≠0 :=
    fun z hz=>mul_ne_zero (by norm_num) (h.det z hz).ne'
  have he:=((dΩ.scale 2).quotient Ω (fun z hz=>(h.pos z hz).ne')).minus
    ((((N.times dL).plus (L.times dN)).minus ((M.scale 2).times dM)).quotient Δ hΔ)
  exact he.project hm

lemma drift_base {z : Vec4} (hz : z∈cylH4 l u) :
    stage1Drift4 (F 0).Ω₀ (F 0).g22 (F 0).g23 (F 0).g33 z=0 := by
  obtain ⟨hΩ,hL,hM,hN⟩:=h.stationary _ (projH4_mem_cylH4.mpr hz)
  simp [stage1Drift4,hΩ,hL,hM,hN]

lemma matrix2 (i j : Fin 3) :
    ZeroVariation (cylH4 l u) 2 (fun t=>stage2ODE_Mat4 (F t).g22 (F t).g23 (F t).g33 i j) := by
  have ho:=isOpen_cylH4 l u
  have hm : MapsTo projH4 (cylH4 l u) (cylH4 l u):=fun _ hz=>projH4_mem_cylH4.mpr hz
  have L:=h.xx.low (m:=2) (by omega)
  have M:=h.xy.low (m:=2) (by omega)
  have N:=h.yy.low (m:=2) (by omega)
  have dL:=h.xx.pd_closed ho 1
  have dM:=h.xy.pd_closed ho 1
  have dN:=h.yy.pd_closed ho 1
  have Δ:=((L.times N).minus (M.pow 2)).scale 4
  have hΔ : ∀ z∈cylH4 l u,4*((F 0).g22 z*(F 0).g33 z-(F 0).g23 z^2)≠0 :=
    fun z hz=>mul_ne_zero (by norm_num) (h.det z hz).ne'
  fin_cases i <;> fin_cases j
  · exact ((((L.times dN).plus ((M.scale 2).times dM)).minus ((N.scale 2).times dL)).neg.quotient Δ hΔ).project hm
  · exact (((((L.scale (-4)).times dM).plus ((M.scale 2).times dL))).neg.quotient Δ hΔ).project hm
  · exact ((L.times dL).neg.quotient Δ hΔ).project hm
  · exact ((((M.scale 2).times dN).minus (N.times dM)).neg.quotient Δ hΔ).project hm
  · exact (((L.neg.times dN).minus (N.times dL)).neg.quotient Δ hΔ).project hm
  · exact (((L.neg.times dM).plus ((M.scale 2).times dL)).neg.quotient Δ hΔ).project hm
  · exact ((N.times dN).neg.quotient Δ hΔ).project hm
  · exact ((((M.scale 2).times dN).minus ((N.scale 4).times dM)).neg.quotient Δ hΔ).project hm
  · exact (((((L.scale (-2)).times dN).plus ((M.scale 2).times dM)).plus (N.times dL)).neg.quotient Δ hΔ).project hm

lemma matrix2_base (i j : Fin 3) {z : Vec4} (hz : z∈cylH4 l u) :
    stage2ODE_Mat4 (F 0).g22 (F 0).g23 (F 0).g33 i j z=0 := by
  obtain ⟨_,hL,hM,hN⟩:=h.stationary _ (projH4_mem_cylH4.mpr hz)
  fin_cases i <;> fin_cases j <;> simp [stage2ODE_Mat4,hL,hM,hN]

lemma matrix5 (i j : Fin 2) :
    ZeroVariation (cylH4 l u) 2 (fun t=>stage5ODE_Mat4 (F t).g22 (F t).g23 (F t).g33 i j) := by
  have ho:=isOpen_cylH4 l u
  have hm : MapsTo projH4 (cylH4 l u) (cylH4 l u):=fun _ hz=>projH4_mem_cylH4.mpr hz
  have L:=h.xx.low (m:=2) (by omega)
  have M:=h.xy.low (m:=2) (by omega)
  have N:=h.yy.low (m:=2) (by omega)
  have dL:=h.xx.pd_closed ho 1
  have dM:=h.xy.pd_closed ho 1
  have dN:=h.yy.pd_closed ho 1
  have Δ:=((L.times N).minus (M.pow 2)).scale 4
  have hΔ : ∀ z∈cylH4 l u,4*((F 0).g22 z*(F 0).g33 z-(F 0).g23 z^2)≠0 :=
    fun z hz=>mul_ne_zero (by norm_num) (h.det z hz).ne'
  have hL : ∀ z∈cylH4 l u,(F 0).g22 z≠0:=fun z hz=>(h.posXX z hz).ne'
  fin_cases i <;> fin_cases j
  · exact ((((L.times dN).plus ((M.scale 2).times dM)).minus ((N.scale 3).times dL)).neg.quotient Δ hΔ).project hm
  · exact ((((L.scale (-4)).times dM).plus ((M.scale 4).times dL)).neg.quotient Δ hΔ).project hm
  · exact ((((M.scale 2).times dN).minus ((((M.scale 2).times N).times dL).quotient L hL)).neg.quotient Δ hΔ).project hm
  · exact (((((L.neg.times dN).minus ((M.scale 2).times dM)).minus (N.times dL)).plus
      ((((M.pow 2).scale 4).times dL).quotient L hL)).neg.quotient Δ hΔ).project hm

lemma matrix5_base (i j : Fin 2) {z : Vec4} (hz : z∈cylH4 l u) :
    stage5ODE_Mat4 (F 0).g22 (F 0).g23 (F 0).g33 i j z=0 := by
  obtain ⟨_,hL,hM,hN⟩:=h.stationary _ (projH4_mem_cylH4.mpr hz)
  fin_cases i <;> fin_cases j <;> simp [stage5ODE_Mat4,hL,hM,hN]

end QuietSeed

lemma derivative_product_zero {f g : ℝ→ℝ}
    (hf : HasDerivAt f 0 0) (h0 : f 0=0) (hg : DifferentiableAt ℝ g 0) :
    HasDerivAt (fun t=>f t*g t) 0 0 := by
  simpa [h0] using hf.fun_mul hg.hasDerivAt

lemma variation_transport_deriv {F : Family} {z : Vec4}
    (hs : AtSmooth 2 F z) (he : HasDerivAt (fun t=>pd 1 F t z) 0 0) :
    pderiv4 1 (variation F) z=0 := by
  rw [←variation_partial 1 hs]
  exact (variation_spec ((hs.partialDeriv (m:=1) 1).pointDiff)).unique he

lemma quiet_ray_constant {l u ε t : ℝ} {f : Vec4→ℝ} (he : ε∈Ioo l u) (ht : t∈Ioo l u)
    (p : Pt2) (hp : normSq2 p<4)
    (hc : ∀ z∈cylH4 l u,DifferentiableAt ℝ f z)
    (hf : ∀ z∈cylH4 l u,z 0=0→pderiv4 1 f z=0) :
    f (mkVec4 0 t p.1 p.2)=f (mkVec4 0 ε p.1 p.2) := by
  let γ (r : ℝ) := mkVec4 0 r p.1 p.2
  have hγ : γ=(fun r : ℝ=>mkVec4 0 0 p.1 p.2+r•basisVec4 1) := by
    funext r
    ext j
    fin_cases j <;> simp [γ,basisVec4_apply]
  have hd (r : ℝ) (hr : r∈uIcc ε t) : HasDerivAt (f ∘ γ) 0 r := by
    have hm : γ r∈cylH4 l u :=
      ⟨by
        rcases le_total ε t with hst|hts
        · rw [uIcc_of_le hst] at hr
          exact ⟨he.1.trans_le hr.1,hr.2.trans_lt ht.2⟩
        · rw [uIcc_of_ge hts] at hr
          exact ⟨ht.1.trans_le hr.1,hr.2.trans_lt he.2⟩,
        by simpa [γ,normSq2] using hp⟩
    have hγ' : HasDerivAt γ (basisVec4 1) r := by rw [hγ]; exact hasDerivAt_shift_basisVec4 _ 1 r
    have he := (hc _ hm).hasFDerivAt.comp_hasDerivAt r hγ'
    change HasDerivAt (f ∘ γ) (pderiv4 1 f (γ r)) r at he
    rw [hf _ hm (by simp [γ])] at he
    exact he
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr=>hd r hr)
    (intervalIntegrable_const (c:=(0:ℝ)) (a:=ε) (b:=t))
  simp only [intervalIntegral.integral_const,smul_zero,Function.comp_apply] at heq
  exact sub_eq_zero.mp heq.symm

lemma quiet_propagate {l u ε : ℝ} {F : Family} (he : ε∈Ioo l u)
    (hs : ∀ z∈cylH4 l u,AtSmooth 4 F z)
    (hp : ∀ᶠ t in 𝓝 0,∀ z∈cylH4 l u,F t (projH4 z)=F t z)
    (hd : ∀ z∈cylH4 l u,z 0=0→HasDerivAt (fun t=>pd 1 F t z) 0 0)
    (hi : ∀ p : Pt2,normSq2 p<4→variation F (mkVec4 0 ε p.1 p.2)=0) :
    ZeroVariation (cylH4 l u) 3 F := by
  refine ⟨hs,fun z hz=>?_⟩
  have hz' : projH4 z∈cylH4 l u:=projH4_mem_cylH4.mpr hz
  have hproj : variation F (projH4 z)=variation F z :=
    (variation_spec ((hs (projH4 z) hz').lower (by norm_num)).pointDiff).unique
      ((variation_spec ((hs z hz).lower (by norm_num)).pointDiff).congr_of_eventuallyEq
        (hp.mono fun _ ht=>ht z hz))
  let p : Pt2 := (z 2,z 3)
  have hp' : normSq2 p<4:=by simpa [p,normSq2] using hz.2
  have hR := quiet_ray_constant he hz.1 p hp'
    (fun z hz=>(variation_regular (m:=3) (hs z hz)).differentiableAt (by norm_num))
    (fun z hz h0=>variation_transport_deriv ((hs z hz).lower (by norm_num)) (hd z hz h0))
  rw [←hproj,show projH4 z=mkVec4 0 (z 1) p.1 p.2 by ext i;fin_cases i<;>simp [p],hR,hi p hp']

end TruthMines.SubextremalKerrHorizonGluing.Pulse
