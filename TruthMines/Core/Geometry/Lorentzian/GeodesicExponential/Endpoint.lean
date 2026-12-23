module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.SprayFlow
public import TruthMines.Core.Geometry.Lorentzian.SpacelikeCollar
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-! # Local geodesic endpoints and their differential at the zero velocity -/
@[expose] public noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.SprayFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {Γ : E → E →L[ℝ] E →L[ℝ] E} {U : Set E} {x₀ : E}
variable (F : SprayFlow Γ U x₀)

/-- Taking a short time τ from initial velocity v/τ gives the endpoint
at unit affine time for velocity v. -/
def endpoint (τ : ℝ) (x v : E) : E :=
  (F.flow τ (x,τ⁻¹ • v)).1

def endpointDomain (τ : ℝ) : Set (E × E) :=
  (scalePhase (E := E) τ⁻¹) ⁻¹' ball (x₀,0) F.r

theorem endpointDomain_open (τ : ℝ) : IsOpen (F.endpointDomain τ) :=
  (scalePhase (E := E) τ⁻¹).continuous.isOpen_preimage _ isOpen_ball

theorem endpointDomain_zero (τ : ℝ) : (x₀,0) ∈ F.endpointDomain τ := by
  change scalePhase τ⁻¹ (x₀,(0:E)) ∈ ball (x₀,0) F.r
  simpa [scalePhase] using mem_ball_self (x := (x₀,(0 : E))) F.r_pos

theorem endpoint_smooth {τ : ℝ} (ht : τ ∈ Ioo (-F.δ) F.δ) :
    ContDiffOn ℝ ∞ (fun q : E × E => F.endpoint τ q.1 q.2) (F.endpointDomain τ) := by
  have h := F.smooth.comp (contDiff_const.prodMk (scalePhase (E := E) τ⁻¹).contDiff).contDiffOn
    (fun q hq => ⟨ht,hq⟩)
  exact contDiff_fst.comp_contDiffOn h

theorem endpoint_zero (hU : IsOpen U) (hSpray : ContDiffOn ℝ ∞ (spray Γ) (U ×ˢ (univ : Set E)))
    {τ : ℝ} (ht : τ ∈ Ioo (-F.δ) F.δ)
    {x : E} (hx : (x,(0:E)) ∈ ball (x₀,0) F.r) :
    F.endpoint τ x 0 = x := by
  simp [endpoint,F.zero_velocity hU hSpray hx ht]

/-- The full Fréchet derivative of the genuine normalized endpoint with
respect to the initial velocity is the identity at zero. The proof uses
affine scaling of the trajectory, not a pointwise formal Taylor series. -/
theorem endpoint_hasFDerivAt_zero (hU : IsOpen U) (hSpray : ContDiffOn ℝ ∞ (spray Γ) (U ×ˢ (univ : Set E)))
    {τ : ℝ} (ht : τ ∈ Ioo (-F.δ) F.δ) (hτ : τ ≠ 0)
    {x : E} (hx : (x,(0:E)) ∈ ball (x₀,0) F.r) :
    HasFDerivAt (F.endpoint τ x) (ContinuousLinearMap.id ℝ E) 0 := by
  have hmem : (x,0) ∈ F.endpointDomain τ := by simpa [endpointDomain,scalePhase] using hx
  have hs := (F.endpoint_smooth ht).contDiffAt ((F.endpointDomain_open τ).mem_nhds hmem)
  have hg : ContDiffAt ℝ ∞ (F.endpoint τ x) 0 :=
    hs.comp 0 (contDiff_const.prodMk contDiff_id).contDiffAt
  have hd := hg.differentiableAt (by simp)
  let L := fderiv ℝ (F.endpoint τ x) 0
  have hL : L = ContinuousLinearMap.id ℝ E := by
    ext u
    have hc0 : ContinuousAt (fun s : ℝ => (x,τ⁻¹ • (s • u))) 0 :=
      continuous_const.continuousAt.prodMk (continuous_const.smul (continuous_id.smul continuous_const)).continuousAt
    have hn : ∀ᶠ s : ℝ in 𝓝 0, (x,τ⁻¹ • (s • u)) ∈ ball (x₀,0) F.r :=
      hc0.preimage_mem_nhds (by simpa using isOpen_ball.mem_nhds hx)
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hn
    let c : ℝ := ε/2
    have hc : 0 < c := by dsimp [c]; linarith
    have hcb : c ∈ ball (0:ℝ) ε := by
      rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hc]
      dsimp [c]; linarith
    let w := c • u
    let z : E × E := (x,τ⁻¹ • w)
    have hz : z ∈ ball (x₀,0) F.r := he hcb
    have hzero : (0 : ℝ) ∈ Ioo (-F.δ) F.δ := ⟨by linarith [F.δ_pos],F.δ_pos⟩
    have hscale : ∀ᶠ a : ℝ in 𝓝 0, F.endpoint τ x (a • w) = (F.flow (a*τ) z).1 := by
      have hscl : ContinuousAt (fun a : ℝ => (x,a • (τ⁻¹ • w))) 0 :=
        continuous_const.continuousAt.prodMk (continuous_id.smul continuous_const).continuousAt
      have hn' : ∀ᶠ a : ℝ in 𝓝 0, (x,a • (τ⁻¹ • w)) ∈ ball (x₀,0) F.r :=
        hscl.preimage_mem_nhds (by simpa using isOpen_ball.mem_nhds hx)
      filter_upwards [hn', isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Ioo (-1) 1 by norm_num)] with a ha ha'
      have habs : |a| ≤ 1 := (abs_lt.mpr ha').le
      have hza : scalePhase a z ∈ ball (x₀,0) F.r := by simpa [z,scalePhase] using ha
      have e := congrArg Prod.fst (F.scale_flow hU hSpray hz habs hza ht)
      simpa [endpoint,z,scalePhase,smul_comm τ⁻¹ a w] using e
    have hv : HasDerivAt (fun a : ℝ => a • w) w 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const w
    have hl : HasDerivAt (fun a : ℝ => F.endpoint τ x (a • w)) (L w) 0 := by
      simpa [L,Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp)
    have hf := F.derivative hzero hz
    rw [F.zero_time hz] at hf
    have hfst : HasDerivAt (fun s => (F.flow s z).1) (τ⁻¹ • w) 0 := by
      simpa [spray,z,Function.comp_def] using
        (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt 0 hf
    have ha : HasDerivAt (fun a : ℝ => a*τ) τ 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).mul_const τ
    have hr : HasDerivAt (fun a : ℝ => (F.flow (a*τ) z).1) w 0 := by
      have hcomp := hfst.scomp_of_eq 0 ha (by simp)
      simpa [Function.comp_def,smul_smul,mul_inv_cancel₀ hτ] using hcomp
    have hw : L w = w := hl.unique (hr.congr_of_eventuallyEq hscale)
    change L u = u
    exact (smul_right_injective E hc.ne') (by simpa [w,map_smul] using hw)
  rw [← hL]
  exact hd.hasFDerivAt

/-- The local endpoint is a smooth invertible map at zero initial
velocity. This is the exact exponential-map differential and local
inverse function conclusion in the chart. -/
theorem endpoint_local_diffeomorphism (hU : IsOpen U) (hSpray : ContDiffOn ℝ ∞ (spray Γ) (U ×ˢ (univ : Set E)))
    {τ : ℝ} (ht : τ ∈ Ioo (-F.δ) F.δ) (hτ : τ ≠ 0)
    {x : E} (hx : (x,(0:E)) ∈ ball (x₀,0) F.r) :
    ∃ e : OpenPartialHomeomorph E E,
      (e : E → E) = F.endpoint τ x ∧ 0 ∈ e.source ∧ e 0 = x ∧
      (∀ v ∈ e.source, (x,v) ∈ F.endpointDomain τ) ∧
      e.target ⊆ U ∧ ContDiffOn ℝ ∞ (e : E → E) e.source ∧
      ContDiffOn ℝ ∞ (e.symm : E → E) e.target := by
  let W := (fun v : E => (x,v)) ⁻¹' F.endpointDomain τ
  have hW : IsOpen W := (continuous_const.prodMk continuous_id).isOpen_preimage _ (F.endpointDomain_open τ)
  have h0 : (0:E) ∈ W := by simpa [W,endpointDomain,scalePhase] using hx
  have hs : ContDiffOn ℝ ∞ (F.endpoint τ x) W :=
    (F.endpoint_smooth ht).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => h)
  obtain ⟨e,he,h0e,hsub,hreg,hinv⟩ := SpacelikeCollar.smoothInverseOn
    hW hs h0 (ContinuousLinearEquiv.refl ℝ E) (F.endpoint_hasFDerivAt_zero hU hSpray ht hτ hx)
  refine ⟨e,he,h0e,?_,hsub,?_,hreg,hinv⟩
  · rw [show e 0 = F.endpoint τ x 0 from congrFun he 0]
    exact F.endpoint_zero hU hSpray ht hx
  · intro y hy
    have hpre := hsub (e.map_target hy)
    have hp : (x,τ⁻¹ • e.symm y) ∈ ball (x₀,0) F.r := hpre
    have hm := F.mem_domain ht hp
    change F.endpoint τ x (e.symm y) ∈ U at hm
    rw [← he,e.right_inv hy] at hm
    exact hm

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.SprayFlow
