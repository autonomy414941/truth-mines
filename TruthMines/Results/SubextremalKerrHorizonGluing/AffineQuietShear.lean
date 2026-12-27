module
public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineQuietShift

/-! First transverse metric and lapse responses propagate from the zero affine cut. -/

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

theorem affine_K_smooth (w : State X s) (c : Bool) (i : Fin 3) {z : Vec4} (hz : z∈quietAffine b) :
    AtSmooth 4 (fun t=>K (shots (E.affineHistory D C) w c t) i) z := by
  have h:=E.affine_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have hz' := quietAffine_subset b hb c hz
  fin_cases i
  · exact h 6 hz'
  · exact h 7 hz'
  · exact h 8 hz'

theorem affine_K_quiet (w : State X s) (hw : ∀ t : ℝ,a (t•w)=0) (c : Bool) (i : Fin 3) :
    ZeroVariation (quietAffine b) 3 (fun t=>K (shots (E.affineHistory D C) w c t) i) := by
  let F:=shots (E.affineHistory D C) w c
  have e:=E.affine_quietVac D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have h:=E.affine_quietSeed D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have h1:=E.affine_lower_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have hS (i : Fin 3) (z : Vec4) (hz : z∈quietAffine b):=E.affine_K_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c i hz
  have hProj : ∀ᶠ t in 𝓝 0,∀ z∈quietAffine b,K (F t) i (projH4 z)=K (F t) i z := by
    filter_upwards [e] with t ht z hz
    obtain ⟨_,_,_,_,_,_,k1,k2,k3,_⟩:=ht.proj z hz
    fin_cases i
    · exact k1
    · exact k2
    · exact k3
  apply quiet_propagate (ε:=0) (⟨by norm_num,Real.exp_pos _⟩) (hS i) hProj
  · intro z hz hz0
    have hΩ:=h.Ω.derivative hz
    have hR (i j : Fin 4) := (E.affine_ricci_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w c 1 h1 hz hz0 i j).1
    have hForce : HasDerivAt (fun t=>stage2ODE_F4 (F t).toStage1 z i) 0 0 := by
      fin_cases i
      · simpa [F,truncStage,DoubleNullJetData4.toStage1,stage2ODE_F4,projH4_eq_self hz0] using ((hΩ.pow 2).const_mul (-2)).fun_mul (hR 2 2)
      · simpa [F,truncStage,DoubleNullJetData4.toStage1,stage2ODE_F4,projH4_eq_self hz0] using ((hΩ.pow 2).const_mul (-2)).fun_mul (hR 2 3)
      · simpa [F,truncStage,DoubleNullJetData4.toStage1,stage2ODE_F4,projH4_eq_self hz0] using ((hΩ.pow 2).const_mul (-2)).fun_mul (hR 3 3)
    have hHom (j : Fin 3) := derivative_product_zero ((h.matrix2 i j).derivative hz) (h.matrix2_base i j hz)
      (variation_spec ((hS j z hz).differentiableAt (by norm_num))).differentiableAt
    have hSum : HasDerivAt (fun t=>∑ j : Fin 3,stage2ODE_Mat4 (F t).g22 (F t).g23 (F t).g33 i j z*K (F t) j z) 0 0 := by
      simpa only [Fin.sum_univ_three,zero_add,F] using ((hHom 0).fun_add (hHom 1)).fun_add (hHom 2)
    have hD : HasDerivAt (fun t=>(∑ j : Fin 3,stage2ODE_Mat4 (F t).g22 (F t).g23 (F t).g33 i j z*K (F t) j z)+stage2ODE_F4 (F t).toStage1 z i) 0 0 := by
      simpa using hSum.fun_add hForce
    apply hD.congr_of_eventuallyEq
    filter_upwards [e] with t ht
    exact ht.curvature_evolution le_rfl hz hz0 i
  · intro p hp
    let z:=rayPt p 0
    have hz : z∈quietAffine b := rayPt_mem hp ⟨by norm_num,Real.exp_pos _⟩
    apply variation_fixed ((hS i z hz).lower (by norm_num)) 0
    filter_upwards [E.affine_initial_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c p hp] with t ht
    fin_cases i
    · exact ht.1
    · exact ht.2.1
    · exact ht.2.2.1

theorem affine_stage2_quiet (w : State X s) (hw : ∀ t : ℝ,a (t•w)=0) (c : Bool) :
    ∀ i : Fin 19,i.val<9→ZeroVariation (quietAffine b) 3
      (fun t=>jetComponent (shots (E.affineHistory D C) w c t) i) := by
  have h1:=E.affine_lower_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have hK:=E.affine_K_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  intro i hi
  by_cases h : i.val<6
  · exact h1 i h
  · fin_cases i <;> norm_num at h <;> norm_num at hi
    · exact hK 0
    · exact hK 1
    · exact hK 2

theorem affine_w1_quiet (w : State X s) (hw : ∀ t : ℝ,a (t•w)=0) (c : Bool) :
    ZeroVariation (quietAffine b) 3 (fun t=>(shots (E.affineHistory D C) w c t).w1) := by
  let F:=shots (E.affineHistory D C) w c
  have e:=E.affine_quietVac D C hM ha₁ hr₁ hμ ha ha0 hs w c
  have h2:=E.affine_stage2_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  have hS (z : Vec4) (hz : z∈quietAffine b) : AtSmooth 4 (fun t=>(F t).w1) z :=
    E.affine_smooth D C hM ha₁ hr₁ hμ ha ha0 hs w c 9 (quietAffine_subset b hb c hz)
  apply quiet_propagate (ε:=0) (⟨by norm_num,Real.exp_pos _⟩) hS
    (E.affine_quiet_proj D C hM ha₁ hr₁ hμ ha ha0 hs w c 9)
  · intro z hz hz0
    have hR:=(E.affine_ricci_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w c 2 h2 hz hz0 0 1).1
    have hD : HasDerivAt (fun t=>(1/2:ℝ)*ricci4 (jetDoubleNullMetric4 (F t).toStage2) z 0 1) 0 0 := by
      have hR' : HasDerivAt (fun t=>ricci4 (jetDoubleNullMetric4 (F t).toStage2) z 0 1) 0 0 := hR
      simpa only [mul_zero] using hR'.const_mul (1/2:ℝ)
    apply hD.congr_of_eventuallyEq
    filter_upwards [e] with t ht
    exact ht.lapse_evolution le_rfl hz hz0
  · intro p hp
    let z:=rayPt p 0
    have hz : z∈quietAffine b := rayPt_mem hp ⟨by norm_num,Real.exp_pos _⟩
    apply variation_fixed ((hS z hz).lower (by norm_num)) 0
    filter_upwards [E.affine_initial_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c p hp] with t ht
    exact ht.2.2.2.1

theorem affine_stage3_quiet (w : State X s) (hw : ∀ t : ℝ,a (t•w)=0) (c : Bool) :
    ∀ i : Fin 19,i.val<10→ZeroVariation (quietAffine b) 3
      (fun t=>jetComponent (shots (E.affineHistory D C) w c t) i) := by
  have h2:=E.affine_stage2_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  have hW:=E.affine_w1_quiet D C hM ha₁ hr₁ hμ ha ha0 hs w hw c
  intro i hi
  by_cases h : i.val<9
  · exact h2 i h
  · fin_cases i <;> norm_num at h <;> norm_num at hi
    exact hW

end TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup
