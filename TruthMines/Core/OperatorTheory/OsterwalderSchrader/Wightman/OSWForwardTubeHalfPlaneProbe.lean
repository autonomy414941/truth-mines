import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeWavePacketProbe
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap FourierTransform

namespace OSWForwardTubeWavePacket

private def decay (t : ℝ) : ℝ := (1+t^2)⁻¹
private theorem decay_nonneg (t : ℝ) : 0 ≤ decay t := by unfold decay; positivity
private theorem decay_integrable : Integrable decay := integrable_inv_one_add_sq

private theorem decay_atTop : Tendsto decay atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t^2) atTop atTop :=
    tendsto_pow_atTop (by decide : (2:ℕ)≠0)
  exact tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop h)

private theorem decay_atBot : Tendsto decay atBot (𝓝 0) := by
  unfold decay
  simpa only [Function.comp_def,decay,neg_sq] using decay_atTop.comp tendsto_neg_atBot_atTop

/-- The same time-tube kernel has zero Fourier pairing against every
compact packet of strictly negative frequency. The contour moves
within the actual half-plane, and the polynomial growth in height
is dominated by the strictly negative test support margin. -/
theorem polynomial_right_halfplane_negative_pairing
    (K : ℂ→ℂ) (hK : DifferentiableOn ℂ K {z | 0<z.re})
    {a A δ : ℝ} (ha : 0<a) (hA : 0≤A) (hδ : 0<δ) (q : ℕ)
    (hP : ∀ z, a≤z.re → ‖K z‖≤A*(1+‖z‖)^q)
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (g : ℝ→ℂ))
    (hgs : tsupport (g : ℝ→ℂ) ⊆ Iic (-δ)) :
    (∫ t : ℝ,(𝓕 g) t*K ((a:ℂ)-I*(t:ℂ)))=0 := by
  obtain ⟨C,hC,hCw⟩ := wave_negative_support_rapid g hg hgs (q+2)
  let σ := (2:ℝ)*Real.pi
  have hσ : 1≤σ := by dsimp [σ]; linarith [Real.pi_gt_three]
  let Z (w : ℂ) := (a:ℂ)-I*w
  let Q (w : ℂ) := -(σ:ℂ)*I*w
  let F (w : ℂ) := K (Z w)*wave g (Q w)
  have hZ (t v : ℝ) : Z ((t:ℂ)+v*I)=((a+v:ℝ):ℂ)-(t:ℂ)*I := by
    apply Complex.ext <;> simp [Z,Complex.mul_re,Complex.mul_im]
  have hQ (t v : ℝ) : Q ((t:ℂ)+v*I)=((σ*v:ℝ):ℂ)-((σ*t:ℝ):ℂ)*I := by
    apply Complex.ext <;> simp [Q,Complex.mul_re,Complex.mul_im]
  have hPz (t v : ℝ) (hv : 0≤v) : ‖Z ((t:ℂ)+v*I)‖≤a+v+|t| := by
    rw [hZ]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (ha.le.trans (le_add_of_nonneg_right hv))]
  have hFhol (y : ℝ) (hy : 0≤y) :
      DifferentiableOn ℂ F {z | z.im∈Icc 0 y} := by
    have hzd : Differentiable ℂ Z := by unfold Z; fun_prop
    have hqd : Differentiable ℂ Q := by unfold Q; fun_prop
    refine (hK.comp hzd.differentiableOn (fun z hz=>?_)).mul
      ((wave_entire g.continuous hg).comp hqd).differentiableOn
    change 0<(Z z).re
    simp only [Z,Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.I_im,zero_mul,one_mul,zero_sub,sub_neg_eq_add]
    exact add_pos_of_pos_of_nonneg ha hz.1
  let B (v : ℝ) := A*C*(1+a+v)^q * Real.exp (-(δ*σ)*v)
  have hB (v : ℝ) (hv : 0≤v) : 0≤B v := by dsimp [B]; positivity
  have hBD (t v : ℝ) (hv : 0≤v) :
      ‖F ((t:ℂ)+v*I)‖≤B v*decay t := by
    let X := 1+|t|
    let w := (t:ℂ)+v*I
    have hQv : (Q w).re=σ*v := by simp [w,hQ,Complex.mul_re]
    have hQt : |(Q w).im|=σ*|t| := by
      simp [w,hQ,Complex.mul_im,abs_mul,abs_of_nonneg (zero_le_one.trans hσ)]
    have hz : a≤(Z w).re := by simpa [w,hZ,Complex.mul_re] using hv
    have hX : X≤1+|(Q w).im| := by
      rw [hQt]
      dsimp [X]
      linarith [mul_le_mul_of_nonneg_right hσ (abs_nonneg t)]
    have hW : X^(q+2)*‖wave g (Q w)‖≤C*Real.exp (-(δ*σ)*v) := by
      have he : -δ*(Q w).re=-(δ*σ)*v := by rw [hQv]; ring
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by dsimp [X]; positivity) hX _)
        (norm_nonneg _)).trans
        (by rw [←he]; exact hCw _ (by rw [hQv]; positivity))
    have hK' : ‖K (Z w)‖≤A*((1+a+v)*X)^q := by
      apply (hP (Z w) hz).trans
      apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hA
      have hZ' := hPz t v hv
      dsimp [w] at *
      dsimp [X]
      nlinarith [mul_nonneg (show 0≤a+v by positivity) (abs_nonneg t)]
    have hL : ‖F w‖*X^2≤B v := by
      rw [show F w=K (Z w)*wave g (Q w) by rfl,norm_mul]
      calc
        _ ≤ A*((1+a+v)*X)^q*‖wave g (Q w)‖*X^2 := by gcongr
        _ = A*(1+a+v)^q*(X^(q+2)*‖wave g (Q w)‖) := by rw [mul_pow,pow_add]; ring
        _ ≤ A*(1+a+v)^q*(C*Real.exp (-(δ*σ)*v)) :=
          mul_le_mul_of_nonneg_left hW (by positivity)
        _ = B v := by dsimp [B]; ring
    rw [decay,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_left ?_ (norm_nonneg (F w))).trans hL
    dsimp [X]
    nlinarith [sq_abs t,abs_nonneg t]
  let J (v : ℝ) := ∫ t : ℝ,F ((t:ℂ)+v*I)
  have hCont (v : ℝ) (hv : 0≤v) : Continuous (fun t : ℝ=>F ((t:ℂ)+v*I)) :=
    (hFhol v hv).continuousOn.comp_continuous (by fun_prop)
      (fun t=>by simpa using hv)
  have hInt (v : ℝ) (hv : 0≤v) : Integrable (fun t : ℝ=>F ((t:ℂ)+v*I)) :=
    (decay_integrable.const_mul (B v)).mono' (hCont v hv).aestronglyMeasurable
      (Eventually.of_forall fun t=>hBD t v hv)
  have hJ (v : ℝ) (hv : 0≤v) : J 0=J v := by
    let M := fun t : ℝ => (A*C*(1+a+v)^q)*decay t
    have hB' (t s : ℝ) (hs : s∈Icc 0 v) :
        ‖F ((t:ℂ)+s*I)‖≤M t := by
      apply (hBD t s hs.1).trans
      apply mul_le_mul_of_nonneg_right _ (decay_nonneg t)
      have hE : Real.exp (-(δ*σ)*s)≤1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hδ.le (by linarith))) hs.1)
      have hS₀ : 0≤1+a+s := by linarith [ha,hs.1]
      exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hA hC) (pow_nonneg hS₀ _)) hE).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS₀ (by linarith [hs.2]) _) (mul_nonneg hA hC))
    simpa [J] using OSWGaussianTube.horizontal_contour_shift F hv (hFhol v hv)
      (by simpa using hInt 0 le_rfl) (hInt v hv) M hB'
      (by simpa [M] using decay_atTop.const_mul (A*C*(1+a+v)^q))
      (by simpa [M] using decay_atBot.const_mul (A*C*(1+a+v)^q))
  have hBLim : Tendsto B atTop (𝓝 0) := by
    let c := δ*σ
    have hc : 0<c := mul_pos hδ (zero_lt_one.trans_le hσ)
    have ht : Tendsto (fun v : ℝ => 1+a+v) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_id
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q:ℝ) c hc).comp ht).const_mul
      (A*C*Real.exp (c*(1+a)))
    simp only [mul_zero,Function.comp_def,Real.rpow_natCast] at h
    apply h.congr
    intro v
    have ex : Real.exp (c*(1+a))*Real.exp (-c*(1+a+v))=Real.exp (-c*v) := by
      rw [←Real.exp_add]
      congr 1
      ring
    change A*C*Real.exp (c*(1+a))*((1+a+v)^q*Real.exp (-c*(1+a+v)))=B v
    calc
      _ = A*C*(1+a+v)^q*(Real.exp (c*(1+a))*Real.exp (-c*(1+a+v))) := by ring
      _ = _ := by rw [ex] <;> rfl
  have hJlim : Tendsto J atTop (𝓝 0) := by
    apply (tendsto_zero_iff_norm_tendsto_zero).mpr
    have hComp : ∀ᶠ v : ℝ in atTop, ‖J v‖≤B v*(∫ t : ℝ,decay t) := by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with v hv
      calc
        _ ≤ ∫ t : ℝ,‖F ((t:ℂ)+v*I)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ,B v*decay t := integral_mono (hInt v hv).norm
          (decay_integrable.const_mul _) (fun t=>hBD t v hv)
        _ = _ := integral_const_mul _ _
    exact squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) hComp
      (by simpa only [zero_mul] using hBLim.mul_const (∫ t : ℝ,decay t))
  have h0 : J 0=0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop (0:ℝ)] with v hv; exact hJ v hv))
    hJlim
  have he (t : ℝ) : F ((t:ℂ)+(0:ℝ)*I)=(𝓕 g) t*K ((a:ℂ)-I*(t:ℂ)) := by
    simp only [F,Z,Q,Complex.ofReal_zero,zero_mul,add_zero]
    rw [show -(σ:ℂ)*I*(t:ℂ)=-(2:ℂ)*Real.pi*I*(t:ℂ) by simp [σ]]
    rw [wave_real_fourier,mul_comm]
  simpa only [J,he] using h0

#print axioms polynomial_right_halfplane_negative_pairing
end OSWForwardTubeWavePacket
