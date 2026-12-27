module
public import TruthMines.Results.SubextremalKerrHorizonGluing.QuietJetCalculus

/-! Stationary optical coefficients annihilate the linear response of the homogeneous transport matrices. -/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse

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
