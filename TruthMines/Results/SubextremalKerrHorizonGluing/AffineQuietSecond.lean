module
public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineQuietShear

/-! The second angular response vanishes on the early affine cylinder. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup

open Superposition Collar OpticalFields Optics Polarization Rotation AreaJunction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : ℝ} {hb : |b|<1} {s : ℕ} {R : X→L[ℝ] Potentials (s+8)}
    {a : State X s→ℝ} {M₁ a₁ r₁ vK μ : ℝ}
variable (E : EntranceSetup (X:=X) b hb s R a M₁ a₁ r₁ vK)
variable (D : RayFields.Connectors E.native.rays E.tail (s+1) μ E.σ)
variable (C : CentralControl (E.leftHistory D) (E.rightHistory D) s E.σ)
variable (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    (hμ : 0<μ) (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) (hs : 24≤s+1)

include hM ha₁ hr₁ hμ ha ha0 hs

theorem affine_b2_quiet (w : State X s) (hw : ∀ t : ℝ,a (t•w)=0) (c : Bool) :
    ZeroVariation (quietAffine b) 3 (fun t=>(shots (E.affineHistory D C) w c t).b22) ∧
    ZeroVariation (quietAffine b) 3 (fun t=>(shots (E.affineHistory D C) w c t).b23) := by
  let F:=shots (E.affineHistory D C) w c
  have e:=E.affine_quietVac D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have h:=E.affine_quietSeed D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have h3:=E.affine_stage3_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  have hS1 (z : Vec4) (hz : z∈quietAffine b) : AtSmooth 4 (fun t=>(F t).b22) z :=
    E.affine_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c 10 (quietAffine_subset b hb c hz)
  have hS2 (z : Vec4) (hz : z∈quietAffine b) : AtSmooth 4 (fun t=>(F t).b23) z :=
    E.affine_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c 11 (quietAffine_subset b hb c hz)
  have hface (z : Vec4) (hz : z∈quietAffine b) (hz0 : z 0=0) :
      variation (fun t=>(F t).b22) z=0 ∧ variation (fun t=>(F t).b23) z=0 := by
    have hΩ:=h.Ω.derivative hz
    have hX:=h.xx.derivative hz
    have hY:=h.xy.derivative hz
    have hZ:=h.yy.derivative hz
    have hB1:=variation_spec ((hS1 z hz).differentiableAt (by norm_num))
    have hB2:=variation_spec ((hS2 z hz).differentiableAt (by norm_num))
    have hR1:=(E.affine_ricci_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w c 3 h3 hz hz0 0 2).1
    have hR2:=(E.affine_ricci_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w c 3 h3 hz hz0 0 3).1
    have hd1 : HasDerivAt (fun t=>-4*(F t).Ω₀ z^2*ricci4 (jetDoubleNullMetric4 (F t).toStage3) z 0 2) 0 0 := by
      simpa [F,truncStage] using ((hΩ.pow 2).const_mul (-4)).fun_mul hR1
    have hd2 : HasDerivAt (fun t=>-4*(F t).Ω₀ z^2*ricci4 (jetDoubleNullMetric4 (F t).toStage3) z 0 3) 0 0 := by
      simpa [F,truncStage] using ((hΩ.pow 2).const_mul (-4)).fun_mul hR2
    have he1 : HasDerivAt (fun t=>(F t).g22 z*(F t).b22 z+(F t).g23 z*(F t).b23 z) 0 0 :=
      hd1.congr_of_eventuallyEq (e.mono fun t ht=>(ht.shift2_algebra le_rfl hz hz0).1)
    have he2 : HasDerivAt (fun t=>(F t).g23 z*(F t).b22 z+(F t).g33 z*(F t).b23 z) 0 0 :=
      hd2.congr_of_eventuallyEq (e.mono fun t ht=>(ht.shift2_algebra le_rfl hz hz0).2)
    have H1 := ((hX.fun_mul hB1).fun_add (hY.fun_mul hB2)).unique he1
    have H2 := ((hY.fun_mul hB1).fun_add (hZ.fun_mul hB2)).unique he2
    simp only [zero_mul,zero_add] at H1 H2
    have h1 : ((F 0).g22 z*(F 0).g33 z-(F 0).g23 z^2)*variation (fun t=>(F t).b22) z=0 := by
      linear_combination (F 0).g33 z*H1-(F 0).g23 z*H2
    have h2 : ((F 0).g22 z*(F 0).g33 z-(F 0).g23 z^2)*variation (fun t=>(F t).b23) z=0 := by
      linear_combination (F 0).g22 z*H2-(F 0).g23 z*H1
    exact ⟨(mul_eq_zero.mp h1).resolve_left (h.det z hz).ne',(mul_eq_zero.mp h2).resolve_left (h.det z hz).ne'⟩
  constructor
  · refine ⟨hS1,fun z hz=>?_⟩
    have hz' : projH4 z∈quietAffine b:=projH4_mem_cylH4.mpr hz
    have hEq := (variation_spec ((hS1 z hz).differentiableAt (by norm_num))).unique
      ((variation_spec ((hS1 (projH4 z) hz').differentiableAt (by norm_num))).congr_of_eventuallyEq
        ((E.affine_quiet_proj D C hM ha₁ hr₁ hμ ha ha0 hs w c 10).mono fun _ ht=>(ht z hz).symm))
    exact hEq.trans (hface _ hz' (projH4_zero z)).1
  · refine ⟨hS2,fun z hz=>?_⟩
    have hz' : projH4 z∈quietAffine b:=projH4_mem_cylH4.mpr hz
    have hEq := (variation_spec ((hS2 z hz).differentiableAt (by norm_num))).unique
      ((variation_spec ((hS2 (projH4 z) hz').differentiableAt (by norm_num))).congr_of_eventuallyEq
        ((E.affine_quiet_proj D C hM ha₁ hr₁ hμ ha ha0 hs w c 11).mono fun _ ht=>(ht z hz).symm))
    exact hEq.trans (hface _ hz' (projH4_zero z)).2

theorem affine_stage4_quiet (w : State X s) (hw : ∀ t : ℝ,a (t•w)=0) (c : Bool) :
    ∀ i : Fin 19,i.val<12→ZeroVariation (quietAffine b) 3
      (fun t=>jetComponent (shots (E.affineHistory D C) w c t) i) := by
  have h3:=E.affine_stage3_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  have hB:=E.affine_b2_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  intro i hi
  by_cases h : i.val<10
  · exact h3 i h
  · fin_cases i <;> norm_num at h <;> norm_num at hi
    · exact hB.1
    · exact hB.2

theorem affine_H_smooth (w : State X s) (c : Bool) (i : Fin 2) {z : Vec4} (hz : z∈quietAffine b) :
    AtSmooth 4 (fun t=>curvaturePair (shots (E.affineHistory D C) w c t) i) z := by
  have h:=E.affine_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have hz' := quietAffine_subset b hb c hz
  fin_cases i
  · exact h 12 hz'
  · exact h 13 hz'

theorem affine_H_quiet (w : State X s) (hw : ∀ t : ℝ,a (t•w)=0) (c : Bool) (i : Fin 2) :
    ZeroVariation (quietAffine b) 3 (fun t=>curvaturePair (shots (E.affineHistory D C) w c t) i) := by
  let F:=shots (E.affineHistory D C) w c
  have e:=E.affine_quietVac D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have h:=E.affine_quietSeed D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have h3:=E.affine_stage3_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  have h4:=E.affine_stage4_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  have hS (i : Fin 2) (z : Vec4) (hz : z∈quietAffine b):=E.affine_H_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c i hz
  have hProj : ∀ᶠ t in 𝓝 0,∀ z∈quietAffine b,curvaturePair (F t) i (projH4 z)=curvaturePair (F t) i z := by
    filter_upwards [e] with t ht z hz
    fin_cases i
    · exact (ht.proj z hz).2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact (ht.proj z hz).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply quiet_propagate (ε:=0) (⟨by norm_num,Real.exp_pos _⟩) (hS i) hProj
  · intro z hz hz0
    have hΩ:=h.Ω.derivative hz
    have q1:=((h.xx.pd_closed (isOpen_cylH4 _ _) 1).derivative hz)
    have q2:=((h.xy.pd_closed (isOpen_cylH4 _ _) 1).derivative hz)
    have hτ:=(E.affine_ricci_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w c 3 h3 hz hz0 0 0).1
    have hR (i j : Fin 4) := (E.affine_ricci_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w c 4 h4 hz hz0 i j).2 0
    have hForce : HasDerivAt (fun t=>stage5ODE_F4 (F t).toStage3 (F t).toStage4 z i) 0 0 := by
      fin_cases i
      · simpa [F,truncStage,pd,one_div,DoubleNullJetData4.toStage3,DoubleNullJetData4.toStage4,stage5ODE_F4,stage4Tau2,projH4_eq_self hz0] using
          (((hΩ.pow 2).const_mul (-2)).fun_mul (hR 2 2)).fun_sub ((hτ.const_mul ((2:ℝ)⁻¹)).fun_mul q1)
      · have hh:=((((h.xy.derivative hz).const_mul 2).fun_mul q1).div (h.xx.derivative hz) (h.posXX z hz).ne')
        simpa [F,truncStage,pd,one_div,DoubleNullJetData4.toStage3,DoubleNullJetData4.toStage4,stage5ODE_F4,stage4Tau2,projH4_eq_self hz0] using
          (((hΩ.pow 2).const_mul (-2)).fun_mul (hR 2 3)).fun_add ((hτ.const_mul ((2:ℝ)⁻¹)).fun_mul (q2.fun_sub hh))
    have hHom (j : Fin 2) := derivative_product_zero ((h.matrix5 i j).derivative hz) (h.matrix5_base i j hz)
      (variation_spec ((hS j z hz).differentiableAt (by norm_num))).differentiableAt
    have hSum : HasDerivAt (fun t=>∑ j : Fin 2,stage5ODE_Mat4 (F t).g22 (F t).g23 (F t).g33 i j z*curvaturePair (F t) j z) 0 0 := by
      simpa only [Fin.sum_univ_two,zero_add,F] using (hHom 0).fun_add (hHom 1)
    have hD : HasDerivAt (fun t=>(∑ j : Fin 2,stage5ODE_Mat4 (F t).g22 (F t).g23 (F t).g33 i j z*curvaturePair (F t) j z)+stage5ODE_F4 (F t).toStage3 (F t).toStage4 z i) 0 0 := by
      simpa using hSum.fun_add hForce
    apply hD.congr_of_eventuallyEq
    filter_upwards [e] with t ht
    exact ht.angular_evolution le_rfl hz hz0 i
  · intro p hp
    let z:=rayPt p 0
    have hz : z∈quietAffine b := rayPt_mem hp ⟨by norm_num,Real.exp_pos _⟩
    apply variation_fixed ((hS i z hz).lower (by norm_num)) 0
    filter_upwards [E.affine_initial_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c p hp] with t ht
    fin_cases i
    · exact ht.2.2.2.2.1
    · exact ht.2.2.2.2.2

theorem affine_H33_quiet (w : State X s) (hw : ∀ t : ℝ,a (t•w)=0) (c : Bool) :
    ZeroVariation (quietAffine b) 3 (fun t=>(shots (E.affineHistory D C) w c t).h33) := by
  let F:=shots (E.affineHistory D C) w c
  have e:=E.affine_quietVac D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have h:=E.affine_quietSeed D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have h3:=E.affine_stage3_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  have hH:=E.affine_H_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  have hS (z : Vec4) (hz : z∈quietAffine b) : AtSmooth 4 (fun t=>(F t).h33) z :=
    E.affine_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c 14 (quietAffine_subset b hb c hz)
  have hface (z : Vec4) (hz : z∈quietAffine b) (hz0 : z 0=0) :
      variation (fun t=>(F t).h33) z=0 := by
    have hR:=(E.affine_ricci_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w c 3 h3 hz hz0 0 0).1
    have hΔ:=((h.xx.times h.yy).minus (h.xy.pow 2)).derivative hz
    have h1:=(hH 0).derivative hz
    have h2:=(hH 1).derivative hz
    have he : HasDerivAt (fun t=>(2*((F t).g22 z*(F t).g33 z-(F t).g23 z^2)*
        ricci4 (jetDoubleNullMetric4 (F t).toStage3) z 0 0-(F t).g33 z*(F t).h22 z+
        2*(F t).g23 z*(F t).h23 z)/(F t).g22 z) 0 0 := by
      simpa [F,truncStage,curvaturePair] using (((((hΔ.const_mul 2).fun_mul hR).fun_sub ((h.yy.derivative hz).fun_mul h1)).fun_add
        (((h.xy.derivative hz).const_mul 2).fun_mul h2)).fun_div (h.xx.derivative hz) (h.posXX z hz).ne')
    exact (variation_spec ((hS z hz).differentiableAt (by norm_num))).unique
      (he.congr_of_eventuallyEq (e.mono fun _ ht=>ht.angularTrace le_rfl hz hz0))
  refine ⟨hS,fun z hz=>?_⟩
  have hz' : projH4 z∈quietAffine b:=projH4_mem_cylH4.mpr hz
  have hEq := (variation_spec ((hS z hz).differentiableAt (by norm_num))).unique
    ((variation_spec ((hS (projH4 z) hz').differentiableAt (by norm_num))).congr_of_eventuallyEq
      ((E.affine_quiet_proj D C hM ha₁ hr₁ hμ ha ha0 hs w c 14).mono fun _ ht=>(ht z hz).symm))
  exact hEq.trans (hface _ hz' (projH4_zero z))

end TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup
