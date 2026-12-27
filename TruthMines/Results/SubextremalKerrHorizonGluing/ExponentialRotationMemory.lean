module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RotatingPoleProfile

/-!
# Exact four-pulse memory at exponential area

On an exponential-area interval, the four starting times log(1),
log(2), log(3), log(4), measured after the common starting time,
have relative weights 1,2,3,4. The two middle spin phases differ by
pi. The weighted symmetric reading cancels exactly while the
antisymmetric reading adds. This is the version compatible with
the same optical cost and torsion windows as the scalar quadratures.
-/
@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation

def expReading (τ : ℝ) (f : ℝ→ℝ) :=
  ∫ t in (0:ℝ)..1,Real.exp (τ*t)*f t

lemma expReading_add (τ : ℝ) {f g : ℝ→ℝ} (hf : Continuous f) (hg : Continuous g) :
    expReading τ (fun t=>f t+g t)=expReading τ f+expReading τ g := by
  have h : Continuous (fun t : ℝ=>Real.exp (τ*t)) := by fun_prop
  unfold expReading
  simp_rw [mul_add]
  exact intervalIntegral.integral_add ((h.mul hf).intervalIntegrable _ _) ((h.mul hg).intervalIntegrable _ _)

lemma expReading_scale (τ a : ℝ) (f : ℝ→ℝ) :
    expReading τ (fun t=>a*f t)=a*expReading τ f := by
  unfold expReading
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  ring

def expFour (τ : ℝ) (ρ χ : ℝ→ℝ) (i j : Fin 2) :=
  expReading τ (fun t=>logarithmicVelocity (ρ t) (χ t) (deriv ρ t) (deriv χ t) i j)+
  2*expReading τ (fun t=>logarithmicVelocity (ρ t) (χ t+Real.pi) (deriv ρ t) (deriv χ t) i j)+
  3*expReading τ (fun t=>logarithmicVelocity (ρ t) (χ t+Real.pi) (deriv ρ t) (deriv χ t) i j)+
  4*expReading τ (fun t=>logarithmicVelocity (ρ t) (χ t) (deriv ρ t) (deriv χ t) i j)

theorem expFour_memory (τ : ℝ) {ρ χ : ℝ→ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hχ : ContDiff ℝ ∞ χ) (i j : Fin 2) :
    expFour τ ρ χ i j=10*expReading τ (fun t=>deriv χ t*(Real.sinh (ρ t))^2)*
      (!![0,-1;1,0]:Matrix (Fin 2) (Fin 2) ℝ) i j := by
  let f := fun t=>symmetricPart (ρ t) (χ t) (deriv ρ t) (deriv χ t) i j
  let g := fun t=>deriv χ t*(Real.sinh (ρ t))^2
  let k := (!![0,-1;1,0]:Matrix (Fin 2) (Fin 2) ℝ) i j
  have h₁ := (contDiff_infty_iff_deriv.mp hρ).2.continuous
  have h₂ := (contDiff_infty_iff_deriv.mp hχ).2.continuous
  have hf : Continuous f := by fin_cases i <;> fin_cases j <;> simp [f,symmetricPart] <;> fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hgk : Continuous (fun t=>k*g t) := continuous_const.mul hg
  have hp t : logarithmicVelocity (ρ t) (χ t) (deriv ρ t) (deriv χ t) i j=f t+k*g t := by
    rw [logarithmic_decompose]
    change f t+g t*k=f t+k*g t
    ring
  have hn t : logarithmicVelocity (ρ t) (χ t+Real.pi) (deriv ρ t) (deriv χ t) i j=(-1:ℝ)*f t+k*g t := by
    rw [logarithmic_decompose,symmetric_shift]
    change -f t+g t*k=(-1:ℝ)*f t+k*g t
    ring
  unfold expFour
  simp_rw [hp,hn]
  have hneg : Continuous (fun t=>(-1:ℝ)*f t) := continuous_const.mul hf
  rw [expReading_add τ hf hgk,expReading_add τ hneg hgk,
    expReading_scale,expReading_scale]
  change _=10*expReading τ g*k
  ring

def expTurnFactor (τ : ℝ) := 10*expReading τ (deriv turnPhase)

theorem expTurnFactor_pos {τ : ℝ} (hτ : 0≤τ) : 0<expTurnFactor τ := by
  have hd := (contDiff_infty_iff_deriv.mp turnPhase_smooth).2.continuous
  have h : (∫ t in (0:ℝ)..1,deriv turnPhase t)≤expReading τ (deriv turnPhase) := by
    apply intervalIntegral.integral_mono_on zero_le_one (hd.intervalIntegrable _ _)
      (((by fun_prop : Continuous (fun t : ℝ=>Real.exp (τ*t))).mul hd).intervalIntegrable _ _)
    intro t ht
    exact le_mul_of_one_le_left (turnPhase_deriv_nonneg t) (Real.one_le_exp (mul_nonneg hτ ht.1))
  rw [turnPhase_integral] at h
  exact mul_pos (by norm_num) (lt_of_lt_of_le (mul_pos (by norm_num) Real.pi_pos) h)

/-- Arbitrary signed smooth amplitudes may use the exact square
of their hyperbolic sine, not a cutoff approximation. -/
theorem expPole_memory (τ A σ : ℝ) (i j : Fin 2) :
    expFour τ (pulseRho A) (fun t=>σ*turnPhase t) i j=
      σ*expTurnFactor τ*A^2*(!![0,-1;1,0]:Matrix (Fin 2) (Fin 2) ℝ) i j := by
  rw [expFour_memory τ (pulseRho_smooth A) (contDiff_const.mul turnPhase_smooth)]
  have h (t : ℝ) : deriv (fun t=>σ*turnPhase t) t*(Real.sinh (pulseRho A t))^2=
      (σ*A^2)*deriv turnPhase t := by
    rw [((turnPhase_smooth.differentiable (by simp) t).hasDerivAt.const_mul σ).deriv,pulseRho_sinh]
    by_cases hl : (1/4:ℝ)≤t
    · by_cases hr : t≤3/4
      · rw [amplitudeCut_one hl hr,mul_one]; ring
      · rw [turnPhase_deriv_zero_right (by linarith : (5/8:ℝ)<t)]; ring
    · rw [turnPhase_deriv_zero_left (by linarith : t<3/8)]; ring
  simp_rw [h,expReading_scale]
  unfold expTurnFactor
  ring

lemma expFour_offsets (o : ℝ) :
    Real.exp (o+Real.log 1)-Real.exp (o+Real.log 2)-
      Real.exp (o+Real.log 3)+Real.exp (o+Real.log 4)=0 := by
  simp [Real.exp_add,Real.exp_log (show 0<(2:ℝ) by norm_num),
    Real.exp_log (show 0<(3:ℝ) by norm_num),Real.exp_log (show 0<(4:ℝ) by norm_num)]
  ring

end TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation
