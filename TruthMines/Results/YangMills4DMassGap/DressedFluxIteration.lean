/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-! # Conditional quadratic defect iteration

The physical comparison giving this recurrence, including a uniform
valid bound on its coefficient, is an explicit hypothesis. The numerical
rate uses an exact real exponential-series certificate, not a floating
point estimate of the physical transfer map.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.DressedFlux

/-- Scalar error propagation of Theorem A. -/
theorem quadratic_iteration {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (x E : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j) (hE : ∀ j, 0 ≤ E j)
    (hx0 : x 0 ≤ ρ^2) (hE0 : E 0 ≤ ρ*(1-ρ)*ρ^2)
    (hstep : ∀ j, x (j+1) ≤ x j^2+E j)
    (herror : ∀ j, E (j+1) ≤ E j^2) :
    ∀ j, x j ≤ ρ*ρ^(2^j) ∧ E j ≤ ρ*(1-ρ)*ρ^(2^(j+1)) := by
  have hC : 0 ≤ ρ*(1-ρ) := mul_nonneg hρ.le (by linarith)
  have hC1 : ρ*(1-ρ) ≤ 1 := by nlinarith [sq_nonneg (ρ-1/2)]
  intro j
  induction j with
  | zero => simpa [pow_two] using And.intro hx0 hE0
  | succ j ih =>
    obtain ⟨h1,h2⟩ := ih
    have he := pow_le_pow_left₀ (hE j) h2 2
    have hs := pow_le_pow_left₀ (hx j) h1 2
    refine ⟨(hstep j).trans ?_,(herror j).trans (he.trans ?_)⟩
    · rw [pow_succ (2:ℕ) j, pow_mul]
      rw [pow_succ (2:ℕ) j,pow_mul] at h2
      nlinarith only [hs,h2]
    · rw [show 2^(j+1+1)=(2:ℕ)^(j+1)*2 by rw [pow_succ],pow_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hC (sub_nonneg.mpr hC1)])
        (sq_nonneg _)

/-- Exact comparison used to certify the decimal logarithmic rate. -/
theorem seed_rate_exact : (256/10000:ℝ) ≤ Real.log (1/(95/100:ℝ))/2 := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x:=(512/10000:ℝ)) (n:=4)
    (by norm_num) (by decide))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have he : Real.exp (512/10000:ℝ) ≤ 1/(95/100:ℝ) := by linarith
  have hl := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp] at hl
  linarith

/-- The exact exponential rate for a physical recurrence with a proved
coefficient K and a squared error recurrence. -/
theorem dyadic_defect_exponential {K L₀ : ℝ} (hK : 0 < K) (hL : 0 < L₀)
    (δ ε : ℕ → ℝ) (hδ : ∀ j, 0 ≤ δ j) (hε : ∀ j, 0 ≤ ε j)
    (hseed : K*δ 0 ≤ 95/100) (hsmall : 14*K*ε 0 ≤
      Real.sqrt (95/100)*(1-Real.sqrt (95/100))*(95/100))
    (hstep : ∀ j, δ (j+1) ≤ K*δ j^2+14*ε j)
    (herror : ∀ j, 14*K*ε (j+1) ≤ (14*K*ε j)^2) :
    ∃ C κ : ℝ, 0 < C ∧ (256/10000)/L₀ ≤ κ ∧
      ∀ j, δ j ≤ C*Real.exp (-κ*(L₀*2^j)) := by
  let ρ : ℝ := Real.sqrt (95/100)
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by norm_num)
  have hρ2 : ρ^2 = 95/100 := Real.sq_sqrt (by norm_num)
  have hρ' : ρ < 1 := by nlinarith
  have hs : K*δ 0 ≤ ρ^2 := hρ2 ▸ hseed
  have he : 14*K*ε 0 ≤ ρ*(1-ρ)*ρ^2 := by rw [hρ2]; exact hsmall
  have h := quadratic_iteration hρ hρ' (fun j=>K*δ j) (fun j=>14*K*ε j)
    (fun j=>mul_nonneg hK.le (hδ j)) (fun j=>mul_nonneg (by positivity) (hε j))
    hs he (fun j=>by
      have h := mul_le_mul_of_nonneg_left (hstep j) hK.le
      convert h using 1; ring) herror
  let κ := Real.log (1/(95/100:ℝ))/(2*L₀)
  refine ⟨ρ/K,κ,div_pos hρ hK,?_,?_⟩
  · unfold κ
    rw [← div_div]
    exact div_le_div_of_nonneg_right seed_rate_exact hL.le
  · intro j
    have hj := (h j).1
    have heq : Real.exp (-κ*(L₀*2^j)) = ρ^(2^j) := by
      have hlog : Real.log (1/(95/100:ℝ)) = -2*Real.log ρ := by
        rw [one_div,Real.log_inv,← hρ2,Real.log_pow]
        ring
      rw [← Real.exp_log hρ,← Real.exp_nat_mul]
      congr 1
      unfold κ
      rw [hlog]
      push_cast
      field_simp
    rw [heq]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hK).2
    convert hj using 1; ring

/-- The actual dyadic Peierls error has the form C L² q^(L/16).
The squared error recurrence needs the displayed prefactor inequality,
not an assumed decay in L. -/
theorem dyadic_peierls_error_square {C L q : ℝ} (hC : 0 ≤ C)
    (hq : 0 < q) (hlarge : 4 ≤ C*L^2) :
    C*(2*L)^2*q^((2*L)/16) ≤ (C*L^2*q^(L/16))^2 := by
  have he : q^((2*L)/16) = (q^(L/16))^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hq.le]
    push_cast
    congr 1
    ring
  rw [he]
  nlinarith only [mul_nonneg (mul_nonneg hC (sq_nonneg L))
    (mul_nonneg (sub_nonneg.mpr hlarge) (sq_nonneg (q^(L/16))))]

/-- Exact vacuum-versus-dressed seed conversion from section 0.
A vacuum seed alone cannot be substituted for the ordinary dressed
defect without the two actual electric-average factors. -/
theorem vacuum_dressed_seed_identity {ZS ZD aS aD : ℝ}
    (hS : 0 < ZS) (hD : 0 < ZD) (haS : 0 < aS) (haD : 0 < aD) :
    2*Real.log ZS-Real.log ZD =
      (2*Real.log (aS*ZS)-Real.log (aD*ZD))+
        2*Real.log (1/aS)-Real.log (1/aD) := by
  rw [Real.log_mul haS.ne' hS.ne',Real.log_mul haD.ne' hD.ne',
    one_div,one_div,Real.log_inv,Real.log_inv]
  ring


end TruthMines.Results.YangMills4DMassGap.DressedFlux
