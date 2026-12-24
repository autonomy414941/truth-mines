module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube.TemporalSlice
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Fourier modulation and dilation of compact Schwartz packets give
an exact approximate point test for polynomial-growth kernels. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Complex Function MeasureTheory FourierTransform
open scoped Topology BigOperators ContDiff SchwartzMap FourierTransform InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def pointPhase (x : E) : E→L[ℝ]ℂ := -Complex.I • transportMultiplier x

theorem pointPhase_apply (x p : E) :
    pointPhase x p=((2*Real.pi*inner ℝ p x:ℝ):ℂ)*Complex.I := by
  simp [pointPhase,transportMultiplier_apply,smul_eq_mul,mul_comm]

def compactDilation (q : 𝓢(E,ℂ)) (hq : HasCompactSupport (q:E→ℂ))
    (t : ℝ) (ht : 0<t) : 𝓢(E,ℂ) :=
  (hq.comp_smul ht.ne').toSchwartzMap (q.smooth'.comp (contDiff_const.smul contDiff_id))

theorem compactDilation_support (q : 𝓢(E,ℂ)) (hq : HasCompactSupport (q:E→ℂ))
    (t : ℝ) (ht : 0<t) : HasCompactSupport (compactDilation q hq t ht:E→ℂ) :=
  hq.comp_smul ht.ne'

def pointPacket (q : 𝓢(E,ℂ)) (hq : HasCompactSupport (q:E→ℂ))
    (x : E) (t : ℝ) (ht : 0<t) : 𝓢(E,ℂ) :=
  compactExp (compactDilation q hq t ht) (compactDilation_support q hq t ht) (pointPhase x) 1

theorem pointPacket_compact (q : 𝓢(E,ℂ)) (hq : HasCompactSupport (q:E→ℂ))
    (x : E) (t : ℝ) (ht : 0<t) : HasCompactSupport (pointPacket q hq x t ht:E→ℂ) :=
  compactExp_compact _ (compactDilation_support q hq t ht) _ _

theorem pointPacket_apply (q : 𝓢(E,ℂ)) (hq : HasCompactSupport (q:E→ℂ))
    (x : E) (t : ℝ) (ht : 0<t) (p : E) :
    pointPacket q hq x t ht p=q (t•p)*Complex.exp (pointPhase x p) := by
  change q (t•p)*Complex.exp ((1:ℝ) • pointPhase x p)=_
  rw [one_smul]

theorem fourier_pointPacket (q : 𝓢(E,ℂ)) (hq : HasCompactSupport (q:E→ℂ))
    (x z : E) (t : ℝ) (ht : 0<t) :
    (𝓕 (pointPacket q hq x t ht)) (x+t•z)=
      (t^Module.finrank ℝ E)⁻¹ • (𝓕 q) z := by
  rw [SchwartzMap.fourier_coe,Real.fourier_eq']
  have he (p : E) :
      Complex.exp ((↑(-2*Real.pi*inner ℝ p (x+t•z)))*I)*pointPacket q hq x t ht p =
        Complex.exp ((↑(-2*Real.pi*inner ℝ (t•p) z))*I)*q (t•p) := by
    rw [pointPacket_apply,pointPhase_apply]
    calc
      _ = (Complex.exp ((↑(-2*Real.pi*inner ℝ p (x+t•z)))*I)*
          Complex.exp ((↑(2*Real.pi*inner ℝ p x))*I))*q (t•p) := by ring
      _ = _ := by
        rw [←Complex.exp_add]
        congr 2
        rw [inner_add_right,real_inner_smul_left,real_inner_smul_right]
        push_cast
        ring
  simp only [smul_eq_mul]
  simp_rw [he]
  rw [Measure.integral_comp_smul_of_nonneg volume
    (fun p : E=>Complex.exp ((↑(-2*Real.pi*inner ℝ p z))*I)*q p) t (hR:=ht.le)]
  rw [SchwartzMap.fourier_coe,Real.fourier_eq']
  rfl

theorem weighted_pointPacket_pair (q : 𝓢(E,ℂ)) (hq : HasCompactSupport (q:E→ℂ))
    (x : E) (t : ℝ) (ht : 0<t) (K : E→ℂ) :
    (∫ y,K y*(𝓕 (pointPacket q hq x t ht)) y)=∫ z,K (x+t•z)*(𝓕 q) z := by
  let F := fun y : E=>K y*(𝓕 (pointPacket q hq x t ht)) y
  let c := (t^Module.finrank ℝ E)⁻¹
  have hc : c≠0 := inv_ne_zero (pow_ne_zero _ ht.ne')
  have h := Measure.integral_comp_smul_of_nonneg volume (fun y=>F (x+y)) t (hR:=ht.le)
  have hR : (∫ y,F (x+y))=∫ y,F y := by
    simpa only [add_comm] using integral_add_right_eq_self F x
  rw [hR] at h
  have hF (y : E) : F (x+t•y)=c • (K (x+t•y)*(𝓕 q) y) := by
    rw [show F (x+t•y)=K (x+t•y)*(𝓕 (pointPacket q hq x t ht)) (x+t•y) from rfl,
      fourier_pointPacket]
    exact (mul_smul_comm _ _ _)
  simp_rw [hF] at h
  rw [integral_smul] at h
  change c • (∫ z,K (x+t•z)*(𝓕 q) z)=c • (∫ y,F y) at h
  have hh := congrArg (fun z : ℂ=>c⁻¹ • z) h
  simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using hh.symm

def packetRadius (n : ℕ) : ℝ := (n+1:ℝ)⁻¹
theorem packetRadius_pos (n : ℕ) : 0<packetRadius n := by unfold packetRadius; positivity

theorem packetRadius_tendsto : Tendsto packetRadius atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0)
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))

/-- The point test uses compact frequency packets, as required by
Fourier--Laplace identification on the native time slice. -/
theorem weighted_pointPacket_tendsto (q : 𝓢(E,ℂ)) (hq : HasCompactSupport (q:E→ℂ))
    (hq0 : q 0=1) (x : E) (K : E→ℂ) (hK : Continuous K)
    (C : ℝ) (hC : 0≤C) (N : ℕ) (hB : ∀ y,‖K y‖≤C*(1+‖y‖)^N) :
    Tendsto (fun n : ℕ=>∫ y,K y*(𝓕 (pointPacket q hq x (packetRadius n) (packetRadius_pos n))) y)
      atTop (𝓝 (K x)) := by
  simp_rw [weighted_pointPacket_pair]
  let F := fun (n : ℕ) (z : E)=>K (x+packetRadius n • z)*(𝓕 q) z
  let B := C*(1+‖x‖)^N
  have hB0 : 0≤B := by dsimp [B]; positivity
  have hGI : Integrable (fun z : E=>B*((1+‖z‖)^N*‖(𝓕 q) z‖)) :=
    (weightedSchwartz_integrable N (𝓕 q)).const_mul B
  have hM : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) volume := by
    exact Eventually.of_forall fun n=>((hK.comp (continuous_const.add
      (continuous_const.smul continuous_id))).mul (𝓕 q : 𝓢(E,ℂ)).continuous).aestronglyMeasurable
  have hBd : ∀ᶠ n in atTop,∀ᵐ z : E ∂volume,‖F n z‖≤B*((1+‖z‖)^N*‖(𝓕 q) z‖) := by
    apply Eventually.of_forall
    intro n
    apply Eventually.of_forall
    intro z
    have ht : packetRadius n≤1 := by unfold packetRadius; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    have hN : 1+‖x+packetRadius n • z‖≤(1+‖x‖)*(1+‖z‖) := by
      have h := norm_add_le x (packetRadius n • z)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (packetRadius_pos n)] at h
      nlinarith [mul_le_mul_of_nonneg_right ht (norm_nonneg z),
        mul_nonneg (norm_nonneg x) (norm_nonneg z)]
    rw [show ‖F n z‖=‖K (x+packetRadius n • z)‖*‖(𝓕 q) z‖ by simp [F,norm_mul]]
    refine (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)).trans ?_
    calc
      _ ≤ C*((1+‖x‖)*(1+‖z‖))^N*‖(𝓕 q) z‖ := by gcongr
      _ = _ := by dsimp [B]; rw [mul_pow]; ring
  have hL : ∀ᵐ z : E ∂volume,Tendsto (fun n=>F n z) atTop (𝓝 (K x*(𝓕 q) z)) :=
    Eventually.of_forall fun z=>by
      have h : Tendsto (fun n=>x+packetRadius n • z) atTop (𝓝 x) := by
        have h₁ : Tendsto (fun _ : ℕ=>x) atTop (𝓝 x) := tendsto_const_nhds
        have h₂ : Tendsto (fun _ : ℕ=>z) atTop (𝓝 z) := tendsto_const_nhds
        simpa only [zero_smul,add_zero] using h₁.add (packetRadius_tendsto.smul h₂)
      exact ((hK.continuousAt.tendsto.comp h).mul_const _)
  have h := tendsto_integral_filter_of_dominated_convergence _ hM hBd hGI hL
  have hI : (∫ z : E,K x*(𝓕 q) z)=K x := by
    rw [integral_const_mul]
    have he₀ : (𝓕⁻ (𝓕 q : 𝓢(E,ℂ)) : 𝓢(E,ℂ))=q := fourierInv_fourier_eq q
    have he := congrArg (fun f : 𝓢(E,ℂ)=>f 0) he₀
    rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq'] at he
    have hq' : ∫ a : E,(𝓕 q) a=1 := by simpa [hq0] using he
    rw [hq',mul_one]
  simpa [F,hI] using h

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube
