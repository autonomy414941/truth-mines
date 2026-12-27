module
public import TruthMines.Results.SubextremalKerrHorizonGluing.Statement
public import TruthMines.Results.SubextremalKerrHorizonGluing.AssembledPhysical
public import TruthMines.Results.SubextremalKerrHorizonGluing.TerminalCorrection
public import TruthMines.Results.SubextremalKerrHorizonGluing.SpinRange
public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrHorizon

/-!
# Subextremal Kerr event-horizon characteristic gluing

The full two-chart characteristic bridge is obtained by exact central torsion
matching, nonlinear correction of the two terminal transverse tensors, and
positive-neck vacuum-jet pasting. The final positive normal and outgoing
coordinate gauges restore the physical Kerr mass and Killing generator.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.Results.SubextremalKerrHorizonGluing

open TruthMines.SubextremalKerrHorizonGluing
open TruthMines.SubextremalKerrHorizonGluing.Correction
open TruthMines.SubextremalKerrHorizonGluing.Optics
open TruthMines.SubextremalKerrHorizonGluing.Collar
open TruthMines.SubextremalKerrHorizonGluing.Pulse
open TruthMines.BlackHoleUniqueness

theorem subextremal_kerr_event_horizon_characteristic_gluing :
    Claim.subextremal_kerr_event_horizon_characteristic_gluing := by
  intro k hk M₁ a₁ vK r₁ χ hM ha₁ hr₁ hχ
  obtain ⟨b,hb,hSpin⟩:=exists_unitKerrSpin_eq χ hχ
  let n:=k+40
  let s:=n+5
  let X:=ℝ × Potentials (s+8)
  letI : NormedAddCommGroup X:=inferInstanceAs (NormedAddCommGroup (ℝ × Potentials (s+8)))
  letI : NormedSpace ℝ X:=inferInstanceAs (NormedSpace ℝ (ℝ × Potentials (s+8)))
  let R : X→L[ℝ] Potentials (s+8):=ContinuousLinearMap.snd ℝ _ _
  let j : Potentials (s+8)→L[ℝ] X:=ContinuousLinearMap.inr ℝ _ _
  let a : State X s→ℝ:=fun x=>(show ℝ × Potentials (s+8) from x.1).1
  have ha : ContDiff ℝ ∞ a := by unfold a;fun_prop
  have ha0 : a 0=0:=rfl
  have hj (u : Potentials (s+8)) : R (j u)=u:=rfl
  have haj (u : Potentials (s+8)) (q : Control s) : a (j u,q)=0:=rfl
  have hk3 : 3≤k:=by omega
  have hs : k+21≤s+1:=by dsimp [s,n];omega
  have hs' : k+11+21≤s+1:=by dsimp [s,n];omega
  have hs24 : 24≤s+1:=by dsimp [s,n];omega
  obtain ⟨E⟩:=exists_entranceSetup b hb s R a M₁ a₁ r₁ vK hM ha₁ hr₁ ha ha0
  refine ⟨E.μ₀⁻¹,inv_pos.mpr E.μ₀pos,?_⟩
  intro σ hσ0
  have hσ : 0<σ:=(inv_pos.mpr E.μ₀pos).trans_le hσ0
  let μ:=σ⁻¹
  have hμ : 0<μ:=inv_pos.mpr hσ
  have hμle : μ≤E.μ₀:=by
    change σ⁻¹≤E.μ₀
    rw [inv_eq_one_div,div_le_iff₀ hσ]
    have he:=mul_le_mul_of_nonneg_right hσ0 E.μ₀pos.le
    rw [inv_mul_cancel₀ E.μ₀pos.ne'] at he
    simpa [mul_comm] using he
  obtain ⟨D⟩:=E.connectors μ hμ hμle
  obtain ⟨C⟩:=E.exists_control D hM ha₁ hr₁ ha ha0 hk3 hs
  have hNative:=E.nativeHistory_spec D C hM ha₁ hr₁ hμ ha ha0 hk3 hs
  have hPulse:=E.native_pulseData D C hM ha₁ hr₁ hμ ha ha0 hs24 j hj haj
  have hJoin:=E.joined_history_spec D C hM ha₁ hr₁ hμ ha ha0 hk3 hs
  have hInit:=E.full_initial_fit D C hM ha₁ hr₁ hμ ha ha0 hk3 hs
  have hEnd:=E.endHistory_spec D C hM ha₁ hr₁ hμ ha ha0 (by omega : 3≤k+11) hs'
  have hFit:=E.native_terminal_fit D C hM ha₁ hr₁ hμ ha ha0 hs24
  have hAll:=hJoin.and (hInit.and (hEnd.and hFit))
  have hCorr:=endpoint (s:=n) hNative.1 (hNative.2.mono fun _ h=>h.2) hPulse hAll
  have ht : Tendsto (fun t : ℝ=>((t,0):X)) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ=>((t,0):X)) := by fun_prop
    exact h.continuousAt
  have htCorr:=ht.eventually hCorr
  obtain ⟨ε,hε,hball⟩:=Metric.mem_nhds_iff.mp htCorr
  let τ:=killingTime (unitKerrKappa b) 0
  have hτ : 0<τ:=Real.exp_pos _
  let t:=min ε τ/2
  have htpos : 0<t:=half_pos (lt_min hε hτ)
  have htε : t<ε:=lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)) (by linarith)
  have htτ : t<τ:=lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)) (by linarith)
  have htb : t∈Metric.ball 0 ε:=by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos htpos];exact htε
  obtain ⟨q,hGood,hK,hH⟩:=hball htb
  let x : State X s:=((t,0),q)
  have hx : 0<a x:=htpos
  have hx' : a x<killingTime (unitKerrKappa b) 0:=htτ
  have hJ:=hGood.1 hx hx'
  have hF:=hGood.2.1
  have hE:=hGood.2.2.1
  have hT:=hGood.2.2.2 hK hH
  obtain ⟨Φ₁,hS,hS'⟩:=E.entrancePhysical_match D C hk3 hσ
    (show σ*μ=1 from mul_inv_cancel₀ hσ.ne') hM ha₁ hr₁ (EntranceSetup.lateHi_large (hb:=hb) hx hx')
    hJ.1 hJ.2.2.1 hF
  obtain ⟨Φ₃,hQ,hQ'⟩:=E.unit_end_match D C hk3 hT hE.1 hE.2
  have hBridge:=E.assembled_physical_bridge D C hk3 hσ hx hx' hJ.1 hJ.2.1 hJ.2.2.2 hE.1 hS hS' hQ hQ'
  have hχσ : |χ*σ|<σ := by rw [abs_mul,abs_of_pos hσ];nlinarith
  refine ⟨fun c=>polarVacuum c M₁ a₁,polarTransition M₁ a₁,targetHorizon hσ hχσ,?_⟩
  rw [show χ*σ=σ*unitKerrSpin b by rw [hSpin,mul_comm]]
  exact hBridge

end TruthMines.Results.SubextremalKerrHorizonGluing
