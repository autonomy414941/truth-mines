import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualNativeVacuum
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
open Set Function MeasureTheory Filter Complex Metric
open scoped Topology SchwartzMap FourierTransform

namespace OSWForwardTubeWavePacket

/-- Fourier-Laplace transform of a fixed compact frequency test. Its
imaginary trace is the usual Fourier transform, with the factor 2π
put into the argument rather than the spectral coordinate. -/
def wave (g : ℝ→ℂ) (z : ℂ) : ℂ := ∫ p : ℝ, g p * Complex.exp ((p:ℂ)*z)

private theorem support_of_wave_integrand {g : ℝ→ℂ} (hg : HasCompactSupport g) (z : ℂ) :
    HasCompactSupport (fun p : ℝ => g p * Complex.exp ((p:ℂ)*z)) := hg.mul_right

theorem wave_entire {g : ℝ→ℂ} (hc : Continuous g) (hg : HasCompactSupport g) :
    Differentiable ℂ (wave g) := by
  intro z
  obtain ⟨R,hR⟩ := hg.isBounded.subset_closedBall (0:ℝ)
  let C := 1+|R|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hP (p : ℝ) (hp : p∈tsupport g) : |p|≤C := by
    have h := hR hp
    rw [mem_closedBall,Real.dist_eq,sub_zero] at h
    exact h.trans (by dsimp [C]; linarith [le_abs_self R])
  let F (w : ℂ) (p : ℝ) := g p * Complex.exp ((p:ℂ)*w)
  let D (w : ℂ) (p : ℝ) := (g p * Complex.exp ((p:ℂ)*w))*(p:ℂ)
  let M := C*Real.exp (C*(‖z‖+1))
  have hdif (w : ℂ) (p : ℝ) : HasDerivAt (F · p) (D w p) w := by
    simpa only [F,D,mul_assoc,Function.comp_apply,id_eq,mul_one] using
      (((Complex.hasDerivAt_exp _).comp w ((hasDerivAt_id w).const_mul (p:ℂ))).const_mul (g p))
  have hfC (w : ℂ) : Continuous (F w) := by unfold F; fun_prop
  have hDC (w : ℂ) : Continuous (D w) := by unfold D; fun_prop
  have hgc : Integrable g (volume : Measure ℝ) := hc.integrable_of_hasCompactSupport hg
  have hI : Integrable (F z) := (hfC z).integrable_of_hasCompactSupport (support_of_wave_integrand hg z)
  have hD (p : ℝ) (w : ℂ) (hw : w∈ball z 1) : ‖D w p‖ ≤ ‖g p‖*M := by
    by_cases hp : p∈tsupport g
    · have hp' := hP p hp
      have hw' : ‖w‖≤‖z‖+1 := by
        rw [mem_ball,dist_eq_norm] at hw
        calc
          _ = ‖(w-z)+z‖ := by rw [sub_add_cancel]
          _ ≤ ‖w-z‖+‖z‖ := norm_add_le _ _
          _ ≤ _ := by linarith
      have hre : ((p:ℂ)*w).re ≤ C*(‖z‖+1) := by
        apply (Complex.re_le_norm _).trans
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul hp' hw' (norm_nonneg _) hC
      simp only [D,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,M]
      rw [mul_assoc,mul_comm (Real.exp _) |p|]
      gcongr
    · simp [D,image_eq_zero_of_notMem_tsupport hp]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun w => (hfC w).aestronglyMeasurable)
    hI (hDC z).aestronglyMeasurable
    (Eventually.of_forall hD) (hgc.norm.mul_const M)
    (Eventually.of_forall fun p w _ => hdif w p)
  exact h.2.differentiableAt

private theorem deriv_wave_integration_by_parts {g : ℝ→ℂ} (hg : HasCompactSupport g)
    (hc : ContDiff ℝ 1 g) (z : ℂ) :
    z*wave g z = -wave (deriv g) z := by
  let u (p : ℝ) := g p
  let v (p : ℝ) := Complex.exp ((p:ℂ)*z)
  have hu (p : ℝ) : HasDerivAt u (deriv g p) p :=
    (hc.differentiable (by norm_num) p).hasDerivAt
  have hv (p : ℝ) : HasDerivAt v (z*v p) p := by
    have h0 : HasDerivAt (fun w : ℂ => Complex.exp (w*z))
        (Complex.exp ((p:ℂ)*z)*z) (p:ℂ) := by
      simpa using ((hasDerivAt_id (p:ℂ)).mul_const z).cexp
    simpa [v,mul_comm] using h0.comp_ofReal
  have huv : Integrable (u*v) :=
    (hc.continuous.mul (by unfold v; fun_prop)).integrable_of_hasCompactSupport hg.mul_right
  have huv' : Integrable (u*fun p=>z*v p) :=
    (hc.continuous.mul (by unfold v; fun_prop)).integrable_of_hasCompactSupport hg.mul_right
  have hu'v : Integrable (deriv g*v) :=
    ((hc.continuous_deriv le_rfl).mul (by unfold v; fun_prop)).integrable_of_hasCompactSupport
      hg.deriv.mul_right
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (fun p _=>hu p) (fun p _=>hv p)
    huv' hu'v huv
  have e (p : ℝ) : u p*(z*v p)=z*(g p*v p) := by dsimp [u]; ring
  change (∫ p : ℝ, u p*(z*v p)) = -wave (deriv g) z at h
  simp_rw [e,integral_const_mul] at h
  exact h

theorem wave_negative_support_bound {g : ℝ→ℂ} (hg : Integrable g)
    {δ : ℝ} (hs : tsupport g ⊆ Iic (-δ)) {z : ℂ} (hz : 0≤z.re) :
    ‖wave g z‖ ≤ (∫ p : ℝ,‖g p‖)*Real.exp (-δ*z.re) := by
  let E := Real.exp (-δ*z.re)
  have h (p : ℝ) : ‖g p*Complex.exp ((p:ℂ)*z)‖ ≤ ‖g p‖*E := by
    by_cases hp : p∈tsupport g
    · have hp' : p ≤ -δ := hs hp
      rw [norm_mul,Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simp only [E,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hp' hz)
    · simp [image_eq_zero_of_notMem_tsupport hp]
  calc
    _ ≤ ∫ p : ℝ,‖g p*Complex.exp ((p:ℂ)*z)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ p : ℝ,‖g p‖*E :=
      integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) (hg.norm.mul_const E)
        (Eventually.of_forall h)
    _ = _ := integral_mul_const _ _

theorem wave_real_fourier (g : 𝓢(ℝ,ℂ)) (t : ℝ) :
    wave g (-(2:ℂ)*Real.pi*I*(t:ℂ)) = (𝓕 g) t := by
  change wave g (-(2:ℂ)*Real.pi*I*(t:ℂ)) = 𝓕 (g:ℝ→ℂ) t
  rw [wave,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with p
  simp only [smul_eq_mul,real_inner_comm,Real.inner_apply]
  have h : (p:ℂ)*(-(2:ℂ)*Real.pi*I*(t:ℂ)) =
      ((-2*Real.pi*(t*p):ℝ):ℂ)*I := by push_cast; ring
  rw [h]; ring

private def waveJet (g : 𝓢(ℝ,ℂ)) : ℕ→𝓢(ℝ,ℂ)
  | 0 => g
  | n+1 => SchwartzMap.derivCLM ℂ ℂ (waveJet g n)

private theorem waveJet_support (g : 𝓢(ℝ,ℂ)) (n : ℕ) :
    tsupport (waveJet g n : ℝ→ℂ) ⊆ tsupport (g : ℝ→ℂ) := by
  induction n with
  | zero => exact subset_rfl
  | succ n ih =>
    have he : (waveJet g (n+1) : ℝ→ℂ)=deriv (waveJet g n : ℝ→ℂ) :=
      funext (SchwartzMap.derivCLM_apply ℂ (waveJet g n))
    rw [he]
    exact tsupport_deriv_subset.trans ih

private theorem waveJet_eq_mul (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (g : ℝ→ℂ))
    (n : ℕ) (z : ℂ) :
    z^n*wave g z=(-1)^n*wave (waveJet g n) z := by
  induction n with
  | zero => simp [waveJet]
  | succ n ih =>
    have hK : HasCompactSupport (waveJet g n : ℝ→ℂ) :=
      hg.of_isClosed_subset (isClosed_tsupport _) (waveJet_support g n)
    have hStep : z*wave (waveJet g n) z = -wave (waveJet g (n+1)) z := by
      have he : (waveJet g (n+1) : ℝ→ℂ)=deriv (waveJet g n : ℝ→ℂ) :=
        funext (SchwartzMap.derivCLM_apply ℂ (waveJet g n))
      rw [he]
      exact deriv_wave_integration_by_parts hK ((waveJet g n).smooth 1) z
    calc
      _ = z*(z^n*wave g z) := by rw [pow_succ',mul_assoc]
      _ = (-1)^n*(z*wave (waveJet g n) z) := by rw [ih]; ring
      _ = _ := by rw [hStep,pow_succ]; ring

/-- Uniform rapid decay of a compact negative-frequency packet on every
horizontal translate. The same positive spectral margin survives all
the integration-by-parts derivatives. -/
theorem wave_negative_support_rapid (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (g : ℝ→ℂ))
    {δ : ℝ} (hs : tsupport (g : ℝ→ℂ) ⊆ Iic (-δ)) (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ z : ℂ, 0≤z.re →
      (1+|z.im|)^n*‖wave g z‖ ≤ C*Real.exp (-δ*z.re) := by
  let S₀ := ∫ p : ℝ,‖g p‖
  let Sₙ := ∫ p : ℝ,‖waveJet g n p‖
  have hS₀ : 0≤S₀ := integral_nonneg fun _=>norm_nonneg _
  have hSₙ : 0≤Sₙ := integral_nonneg fun _=>norm_nonneg _
  let C := (2:ℝ)^n*(S₀+Sₙ)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro z hz
  have h0 := wave_negative_support_bound g.integrable hs hz
  have hn := wave_negative_support_bound (waveJet g n).integrable ((waveJet_support g n).trans hs) hz
  have hmul : ‖z‖^n*‖wave g z‖ ≤ Sₙ*Real.exp (-δ*z.re) := by
    have he := congrArg norm (waveJet_eq_mul g hg n z)
    simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at he
    exact he.trans_le hn
  by_cases hI : |z.im| ≤ 1
  · calc
      _ ≤ (2:ℝ)^n*‖wave g z‖ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (norm_nonneg _)
      _ ≤ (2:ℝ)^n*(S₀*Real.exp (-δ*z.re)) := mul_le_mul_of_nonneg_left h0 (by positivity)
      _ ≤ _ := by dsimp [C]; rw [←mul_assoc]; gcongr; exact le_add_of_nonneg_right hSₙ
  · have hI' : 1≤|z.im| := (not_le.mp hI).le
    have hZ : |z.im|≤‖z‖ := Complex.abs_im_le_norm _
    have hle : 1+|z.im|≤2*‖z‖ := by linarith
    calc
      _ ≤ ((2:ℝ)*‖z‖)^n*‖wave g z‖ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hle _) (norm_nonneg _)
      _ = (2:ℝ)^n*(‖z‖^n*‖wave g z‖) := by rw [mul_pow,mul_assoc]
      _ ≤ (2:ℝ)^n*(Sₙ*Real.exp (-δ*z.re)) := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ ≤ _ := by dsimp [C]; rw [←mul_assoc]; gcongr; exact le_add_of_nonneg_left hS₀

#print axioms wave_entire
#print axioms deriv_wave_integration_by_parts
#print axioms wave_negative_support_bound
#print axioms wave_real_fourier
#print axioms wave_negative_support_rapid
end OSWForwardTubeWavePacket
