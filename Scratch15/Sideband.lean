module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp

/-! The two diagonal characters of a rotating quaternion are opposite.
Testing at one frequency retains one copy. The averaging interval can
start anywhere. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Complex

namespace Projection.Sideband

def wave (v t : ℝ) := Complex.exp (v * I * t)

theorem wave_add (v x y : ℝ) : wave v (x+y) = wave v x * wave v y := by
  simp [wave, mul_add, Complex.exp_add]

theorem wave_shift (v x l : ℝ) : (wave v x)⁻¹ * wave v (x+l) = wave v l := by
  rw [wave_add, inv_mul_cancel_left₀ (show wave v x ≠ 0 from exp_ne_zero _)]

theorem lag_real (v x l : ℝ) :
    ((wave v x)⁻¹ * wave v (x+l)).re = Real.cos (v*l) := by
  rw [wave_shift]
  simp [wave, Complex.exp_re]

theorem wave_period {v : ℝ} (hv : 0 < v) :
    ∃ H : ℝ, 0 < H ∧ wave v H = 1 := by
  refine ⟨2*Real.pi/v, by positivity, ?_⟩
  unfold wave
  rw [← exp_two_pi_mul_I]
  congr 1
  push_cast
  have h : (v:ℂ) ≠ 0 := ofReal_ne_zero.mpr hv.ne'
  field_simp

theorem retain (v a : ℝ) {T : ℝ} (ht : 0 < T) :
    (∫ x in a..a+T, (wave v x)⁻¹ * wave v x)/(T:ℂ) = 1 := by
  simp_rw [wave, inv_mul_cancel₀ (exp_ne_zero _)]
  simp [ht.ne']

theorem reject {v T : ℝ} (hv : 0 < v) (hp : wave v T = 1) (a : ℝ) :
    (∫ x in a..a+T, (wave v x)⁻¹ * wave (-v) x)/(T:ℂ) = 0 := by
  let c := -(v:ℂ) * I - (v:ℂ) * I
  have he (x : ℝ) : (wave v x)⁻¹ * wave (-v) x = exp (c*x) := by
    simp only [wave, ← Complex.exp_neg, ← Complex.exp_add, ofReal_neg, c]
    congr 1
    ring
  have hc : c ≠ 0 := by
    rw [show c = -2 * v * I by dsimp [c]; ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hv.ne')) I_ne_zero
  have ht : exp (c*T) = 1 := by
    rw [← he, hp, show wave (-v) T = (wave v T)⁻¹ by simp [wave, Complex.exp_neg], hp]
    simp
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [mul_add, Complex.exp_add, ht]

theorem wave_nat (v H : ℝ) (hp : wave v H = 1) (k : ℕ) : wave v (k*H) = 1 := by
  induction k with
  | zero => simp [wave]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, wave_add, ih, hp, one_mul]

/-- At step size c/N the radial rescaling translates the incoming waves by
2 log(t c / N). Choosing a subsequence keeps the required phase. -/
theorem aligned {v A : ℝ} (hv : 0 < v) (ha : 0 < A) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
      Tendsto (fun k => wave v (2 * Real.log (A / N k))) atTop (𝓝 1) := by
  obtain ⟨H,hH,hp⟩ := wave_period hv
  let X (k : ℕ) := A * Real.exp (k*(H/2))
  let N (k : ℕ) := ⌈X k⌉₊
  have hx : Tendsto X atTop atTop := (Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < H/2))).const_mul_atTop ha
  have hn : Tendsto N atTop atTop := tendsto_nat_ceil_atTop.comp hx
  have hr : Tendsto (fun k => (N k : ℝ)/X k) atTop (𝓝 1) :=
    tendsto_nat_ceil_div_atTop.comp hx
  have hc : ContinuousAt (fun x => wave v (-2*Real.log x)) 1 := by
    unfold wave
    fun_prop (disch := norm_num)
  have hw : Tendsto (fun k => wave v (-2*Real.log (N k / X k))) atTop (𝓝 1) := by
    simpa [Function.comp_def, show wave v 0 = 1 by simp [wave]] using hc.tendsto.comp hr
  refine ⟨N,hn,hw.congr' ?_⟩
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with k hk
  have hn' : (N k : ℝ) ≠ 0 := by exact_mod_cast (show N k ≠ 0 by omega)
  have hx' : X k ≠ 0 := mul_ne_zero ha.ne' (Real.exp_pos _).ne'
  rw [show -2*Real.log (N k / X k) = 2*Real.log (A / N k) + k * H by
    rw [Real.log_div hn' hx', Real.log_div ha.ne' hn']
    dsimp [X]
    rw [Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring, wave_add, wave_nat v H hp, mul_one]

end Projection.Sideband
