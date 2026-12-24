module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube.ExponentialPacket

/-! Complex Fréchet analyticity of the Fourier--Laplace evaluation of a
tempered distribution, derived from uniform Schwartz remainder bounds. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Complex Function Asymptotics
open scoped Topology BigOperators ContDiff SchwartzMap

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]

/-- The phase is real-linear in momentum and complex-linear in the
holomorphic coordinates. No distribution-valued integration is used. -/
def localLaplacePacket (P : F →L[ℝ] (E →L[ℝ] ℂ))
    (χ : E → ℂ) (hχ : HasTemperateGrowth χ) (O : Set F)
    (A a : ℝ) (ha : 0<a)
    (hm : ∀ w∈O,∀ p∈tsupport χ,(P w p).re≤A-a*‖p‖) (w : F) : 𝓢(E,ℂ) := by
  classical
  exact if hw : w∈O then exponentialPacket χ hχ (P w) A a ha (hm w hw) else 0

theorem localLaplacePacket_eval
    (P : F →L[ℝ] (E →L[ℝ] ℂ)) (χ : E → ℂ) (hχ : HasTemperateGrowth χ)
    (O : Set F) (A a : ℝ) (ha : 0<a)
    (hm : ∀ w∈O,∀ p∈tsupport χ,(P w p).re≤A-a*‖p‖) {w : F} (hw : w∈O) (p : E) :
    localLaplacePacket P χ hχ O A a ha hm w p=χ p*Complex.exp (P w p) := by
  classical
  simp [localLaplacePacket,hw]

private def linearizedPacket (P : F →L[ℝ] (E →L[ℝ] ℂ))
    (f : 𝓢(E,ℂ)) (h : F) : 𝓢(E,ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (P h : E→ℂ) f

private theorem linearizedPacket_apply (P : F →L[ℝ] (E →L[ℝ] ℂ))
    (f : 𝓢(E,ℂ)) (h : F) (p : E) :
    linearizedPacket P f h p=P h p*f p := by
  rw [linearizedPacket,SchwartzMap.smulLeftCLM_apply_apply (P h).hasTemperateGrowth,smul_eq_mul]

private def laplaceDerivative (P : F →L[ℝ] (E →L[ℝ] ℂ))
    (hcomplex : ∀ (c : ℂ) (w : F) (p : E),P (c • w) p=c*P w p)
    (D : 𝓢(E,ℂ)→L[ℂ]ℂ) (f : 𝓢(E,ℂ)) : F →L[ℂ] ℂ :=
  ({ toFun := fun h=>D (linearizedPacket P f h)
     map_add' := by
       intro h g
       rw [←map_add]
       congr 1
       ext p
       simp [linearizedPacket_apply,add_mul]
     map_smul' := by
       intro c h
       simp only [RingHom.id_apply,←map_smul]
       congr 1
       ext p
       simp [linearizedPacket_apply,hcomplex,smul_eq_mul,mul_assoc] } : F →ₗ[ℂ] ℂ).toContinuousLinearMap

/-- Distributional Fourier--Laplace evaluations are jointly holomorphic
on every open domain with a uniform positive exponential reserve. -/
theorem localLaplace_differentiableOn (P : F →L[ℝ] (E →L[ℝ] ℂ))
    (hcomplex : ∀ (c : ℂ) (w : F) (p : E),P (c • w) p=c*P w p)
    (D : 𝓢(E,ℂ)→L[ℂ]ℂ) (χ : E → ℂ) (hχ : HasTemperateGrowth χ)
    (O : Set F) (hO : IsOpen O) (A a : ℝ) (ha : 0<a)
    (hm : ∀ w∈O,∀ p∈tsupport χ,(P w p).re≤A-a*‖p‖) :
    DifferentiableOn ℂ (fun w=>D (localLaplacePacket P χ hχ O A a ha hm w)) O := by
  classical
  intro w hw
  let q := localLaplacePacket P χ hχ O A a ha hm
  let D' := laplaceDerivative P hcomplex D (q w)
  change DifferentiableWithinAt ℂ (fun w=>D (q w)) O w
  suffices h : HasFDerivAt (fun w=>D (q w)) D' w from h.differentiableAt.differentiableWithinAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let r (h : F) : 𝓢(E,ℂ) := q (w+h)-q w-linearizedPacket P (q w) h
  have he (h : F) : D (q (w+h))-D (q w)-D' h=D (r h) := by
    simp [D',laplaceDerivative,r]
  simp_rw [he]
  refine (show (fun h : F=>D (r h)) =O[𝓝 0] fun h=>‖h‖^2 from ?_).trans_isLittleO
    (isLittleO_norm_pow_id (by decide : 1<2))
  let Q : Seminorm ℂ (𝓢(E,ℂ)) := (normSeminorm ℂ ℂ).comp D.toLinearMap
  have hQ : Continuous Q := continuous_norm.comp D.continuous
  obtain ⟨S,B,hB,hBD⟩ := Seminorm.bound_sum_of_continuous
    (schwartz_withSeminorms ℂ E ℂ) Q hQ
  let b := a/2
  have hb : 0<b := by dsimp [b]; linarith
  have hba : b<a := by dsimp [b]; linarith
  choose C hC0 hC using fun i : ℕ×ℕ=>
    exponentialPacket_remainder_bound χ hχ (P w) A a b hb hba (hm w hw) i.1 i.2
  refine IsBigO.of_bound ((B:ℝ)*(∑ i∈S,C i)*‖P‖^2) ?_
  have hsmall : ∀ᶠ h in 𝓝 (0:F),w+h∈O ∧ ‖P h‖≤1 ∧ ‖P h‖≤b := by
    have h₁ : ∀ᶠ h in 𝓝 (0:F),w+h∈O :=
      ((continuous_const.add continuous_id).continuousAt.tendsto (show O∈𝓝 (w+(0:F)) by simpa using hO.mem_nhds hw))
    have h₂ : Tendsto (fun h : F=>‖P h‖) (𝓝 0) (𝓝 0) := by
      simpa using (P.continuous.norm.continuousAt (x:=0)).tendsto
    filter_upwards [h₁,h₂.eventually (gt_mem_nhds zero_lt_one),h₂.eventually (gt_mem_nhds hb)] with h h₁ h₂ h₃
    exact ⟨h₁,h₂.le,h₃.le⟩
  filter_upwards [hsmall] with h hh
  obtain ⟨hwh,hMh,hMhb⟩ := hh
  have hr (p : E) : r h p=(χ p*Complex.exp (P w p))*(Complex.exp (P h p)-1-P h p) := by
    simp only [r,SchwartzMap.sub_apply,q,localLaplacePacket_eval P χ hχ O A a ha hm hw,
      localLaplacePacket_eval P χ hχ O A a ha hm hwh,linearizedPacket_apply,
      map_add,ContinuousLinearMap.add_apply,Complex.exp_add]
    ring
  have hS : ∑ i∈S,schwartzSeminormFamily ℂ E ℂ i (r h)≤(∑ i∈S,C i)*‖P h‖^2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _=>hC i (P h) hMh hMhb (r h) hr
  have hD : ‖D (r h)‖≤(B:ℝ)*(∑ i∈S,schwartzSeminormFamily ℂ E ℂ i (r h)) := by
    have hh := hBD (r h)
    simpa [Q,Seminorm.comp_apply,Seminorm.smul_apply,NNReal.smul_def] using hh
  have hp : ‖P h‖≤‖P‖*‖h‖ := P.le_opNorm h
  calc
    _ ≤ (B:ℝ)*((∑ i∈S,C i)*‖P h‖^2) := hD.trans (mul_le_mul_of_nonneg_left hS B.2)
    _ ≤ (B:ℝ)*((∑ i∈S,C i)*(‖P‖*‖h‖)^2) := by
      gcongr
      exact Finset.sum_nonneg fun i _=>hC0 i
    _ = _ := by rw [norm_pow,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg h),mul_pow]; ring

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube
