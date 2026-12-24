module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Hybrid scales for the Ingham density argument

The mollifier length, the left integration line, the Riesz length,
and the logarithm are fixed explicitly. The same choices work
throughout the complete interval of real parts.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

noncomputable def inghamScale (Q:ℕ) (T:ℝ) : ℝ := (Q:ℝ)^2*(T+1)
noncomputable def inghamLog (Q:ℕ) (T:ℝ) : ℝ := 1+Real.log (inghamScale Q T)
noncomputable def inghamMollifierLength (Q:ℕ) (T:ℝ) : ℕ := ⌈inghamScale Q T⌉₊
noncomputable def inghamDelta (Q:ℕ) (T:ℝ) : ℝ := 1/(4*inghamLog Q T)
noncomputable def inghamAlpha (Q:ℕ) (T:ℝ) : ℝ := 1/2-inghamDelta Q T
noncomputable def inghamRieszLength (A:ℝ) (Q:ℕ) (T σ:ℝ) : ℝ :=
  A*(inghamScale Q T)^(3/(4-2*σ))

theorem inghamScale_ge_two {Q:ℕ} {T:ℝ} (hQ:1≤Q) (hT:1≤T) :
    2 ≤ inghamScale Q T := by
  have hQ' : (1:ℝ)≤Q := by exact_mod_cast hQ
  unfold inghamScale
  have hQ2 : (1:ℝ)≤(Q:ℝ)^2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hQ2) (show 0≤T+1 by linarith)]

theorem inghamScale_ge_conductor {Q:ℕ} {T:ℝ} (hQ:1≤Q) (hT:1≤T) :
    (Q:ℝ) ≤ inghamScale Q T := by
  have hQ' : (1:ℝ)≤Q := by exact_mod_cast hQ
  unfold inghamScale
  calc
    _ ≤ (Q:ℝ)^2 := by nlinarith
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)

theorem inghamScale_ge_height {Q:ℕ} {T:ℝ} (hQ:1≤Q) (hT:1≤T) :
    T+1 ≤ inghamScale Q T := by
  have hQ' : (1:ℝ)≤Q := by exact_mod_cast hQ
  unfold inghamScale
  exact le_mul_of_one_le_left (by linarith) (by nlinarith)

theorem inghamLog_ge_one {Q:ℕ} {T:ℝ} (hQ:1≤Q) (hT:1≤T) :
    1 ≤ inghamLog Q T := by
  unfold inghamLog
  linarith [Real.log_nonneg (show 1≤ inghamScale Q T from (by norm_num : (1:ℝ)≤2).trans (inghamScale_ge_two hQ hT))]

theorem inghamLog_le_scale {Q:ℕ} {T:ℝ} (hQ:1≤Q) (hT:1≤T) :
    inghamLog Q T ≤ inghamScale Q T := by
  unfold inghamLog
  have h : 0< inghamScale Q T := by linarith [inghamScale_ge_two hQ hT]
  linarith [Real.log_le_sub_one_of_pos h]

theorem inghamMollifierLength_bounds {Q:ℕ} {T:ℝ} (hQ:1≤Q) (hT:1≤T) :
    1 ≤ inghamMollifierLength Q T ∧ inghamScale Q T ≤ inghamMollifierLength Q T ∧
      (inghamMollifierLength Q T:ℝ)≤2*inghamScale Q T := by
  have hB:=inghamScale_ge_two hQ hT
  unfold inghamMollifierLength
  have hle:=Nat.le_ceil (inghamScale Q T)
  refine ⟨?_,hle,?_⟩
  · exact_mod_cast (show (1:ℝ)≤⌈inghamScale Q T⌉₊ by linarith)
  · have h:=Nat.ceil_lt_add_one (show 0≤ inghamScale Q T by linarith)
    linarith

theorem inghamDelta_bounds {Q:ℕ} {T:ℝ} (hQ:1≤Q) (hT:1≤T) :
    0 < inghamDelta Q T ∧ inghamDelta Q T ≤ 1/4 := by
  have hL:=inghamLog_ge_one hQ hT
  unfold inghamDelta
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem inghamAlpha_bounds {Q:ℕ} {T:ℝ} (hQ:1≤Q) (hT:1≤T) :
    1/4 ≤ inghamAlpha Q T ∧ inghamAlpha Q T < 1/2 := by
  have h:=inghamDelta_bounds hQ hT
  unfold inghamAlpha
  exact ⟨by linarith [h.2],by linarith [h.1]⟩

/-- The logarithm on the polynomial-height window is dominated by a
fixed multiple of the original hybrid logarithm. -/
theorem ingham_height_log_le {K:ℝ} (hK:1≤K) {Q:ℕ} {T v:ℝ}
    (hQ:1≤Q) (hT:1≤T) (hv:|v|≤K*(inghamScale Q T)^3+1) :
    1+Real.log ((Q:ℝ)*(1+(T+1+|v|))) ≤
      (1+Real.log (K+3)+4)*inghamLog Q T := by
  let B:=inghamScale Q T
  have hB : 2≤B := inghamScale_ge_two hQ hT
  have hQb : (Q:ℝ)≤B := inghamScale_ge_conductor hQ hT
  have hTb : T+1≤B := inghamScale_ge_height hQ hT
  have hB3 : B≤B^3 := by
    nlinarith [mul_nonneg (show 0≤B by linarith) (show 0≤B^2-1 by nlinarith)]
  have hH : 1+(T+1+|v|)≤(K+3)*B^3 := by
    have h : |v|≤K*B^3+1 := hv
    nlinarith
  have hQ1 : (1:ℝ)≤Q := by exact_mod_cast hQ
  have hprod : (Q:ℝ)*(1+(T+1+|v|))≤(K+3)*B^4 := by
    calc
      _ ≤ B*((K+3)*B^3) := mul_le_mul hQb hH (by positivity) (by linarith)
      _ = _ := by ring
  have hl := Real.log_le_log (show 0<(Q:ℝ)*(1+(T+1+|v|)) by positivity) hprod
  have he : Real.log ((K+3)*B^4)=Real.log (K+3)+4*Real.log B := by
    rw [Real.log_mul (by linarith) (by positivity),Real.log_pow]; norm_num
  rw [he] at hl
  change _ ≤ (1+Real.log (K+3)+4)*(1+Real.log B)
  nlinarith [Real.log_nonneg (show 1≤K+3 by linarith),Real.log_nonneg (show 1≤B by linarith)]

end TruthMines.Core.NumberTheory.Analytic
