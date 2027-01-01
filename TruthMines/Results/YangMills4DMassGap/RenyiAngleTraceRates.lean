module

public import TruthMines.Results.YangMills4DMassGap.RenyiAngleSpectral
public import TruthMines.Results.YangMills4DMassGap.RenyiAngleWindows
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Log-purity form and the exact derivative chain

The static estimate is unconditional for the actual thermal spectral data
and width-one insertion. The derivative connector below makes the two
trace differentiation formulas explicit inputs: identifying the insertions
with the coupling derivative of the projected Wilson transfer still
requires a separate trace-differentiation and slab-realization theorem.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.YangMills4DMassGap.RenyiAngle

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H)

/-- Logarithm of reciprocal purity for the same transfer at two periods. -/
def logPurity (p : ℕ) : ℝ := 2 * Real.log (T.Z p) - Real.log (T.Z (2*p))

theorem logPurity_eq {p : ℕ} (hp : 0<p) :
    logPurity T p = -Real.log (purity T p) := by
  unfold logPurity purity
  rw [Real.log_div (T.pos _ (by omega)).ne' (pow_ne_zero _ (T.pos _ hp).ne'), Real.log_pow]
  norm_num

theorem logPurity_nonneg {p : ℕ} (hp : 0<p) : 0≤logPurity T p := by
  rw [logPurity_eq T hp]
  exact neg_nonneg.mpr (Real.log_nonpos (purity_pos T hp).le (purity_le_one T hp))

theorem logPurity_factor {p : ℕ} (hp : 0<p) :
    Real.exp (logPurity T p/2) - 1 = (Real.sqrt (purity T p))⁻¹-1 := by
  let s := purity T p
  have hs : 0<s := purity_pos T hp
  have h : Real.log s = 2*Real.log (Real.sqrt s) := by
    nth_rw 1 [← Real.sq_sqrt hs.le]
    rw [Real.log_pow]
    norm_num
  rw [logPurity_eq T hp]
  change Real.exp (-Real.log s/2)-1=_
  rw [h,show -(2*Real.log (Real.sqrt s))/2 = -Real.log (Real.sqrt s) by ring,
    Real.exp_neg,Real.exp_log (Real.sqrt_pos.2 hs)]

/-- The exact Theorem 1 static inequalities in the log-purity coordinate. -/
theorem logPurity_insertionContrast_bounds {p n : ℕ} (hp : 2+n<p) (A : H →L[ℂ] H) :
    |insertionContrast T p A|≤2*Real.sqrt (Real.exp (logPurity T p/2)-1)*
      Real.sqrt (scoreVariance T p A) ∧
    2*Real.sqrt (Real.exp (logPurity T p/2)-1)*Real.sqrt (scoreVariance T p A)≤
      2*Real.sqrt (Real.exp (logPurity T p/2)-1)*((p:ℝ)*Real.sqrt (T.covariance p 1 n A).re) := by
  rw [logPurity_factor T (by omega)]
  simpa only [mul_assoc] using insertionContrast_bounds T hp A

/-- The two actual trace derivatives yield the log-partition contrast
without differentiating individual eigenvalues. -/
theorem logPartition_derivative_of_trace_rates {p : ℕ} (hp : 0<p)
    (A : H →L[ℂ] H) (P Q : ℝ→ℝ) (b : ℝ)
    (hP : P b=T.Z p) (hQ : Q b=T.Z (2*p))
    (dP : HasDerivAt P ((p:ℝ)*(T.mean p 1 A).re*T.Z p) b)
    (dQ : HasDerivAt Q (2*(p:ℝ)*(T.mean (2*p) 1 A).re*T.Z (2*p)) b) :
    HasDerivAt (fun x => 2*Real.log (P x)-Real.log (Q x)) (insertionContrast T p A) b := by
  have ha : 0<P b := hP.symm ▸ T.pos p hp
  have hb : 0<Q b := hQ.symm ▸ T.pos (2*p) (by omega)
  convert ((dP.log ha.ne').const_mul 2).sub (dQ.log hb.ne') using 1
  rw [hP,hQ]
  unfold insertionContrast
  field_simp [(T.pos p hp).ne',(T.pos (2*p) (by omega)).ne']

/-- On a positive log-purity window, the exact angular derivative has
the stated long-time covariance bound as soon as the two trace
differentiation identities have been established. -/
theorem partition_angle_covariance_of_trace_rates {p n : ℕ} (hp : 2+n<p)
    (A : H →L[ℂ] H) (P Q : ℝ→ℝ) (b : ℝ)
    (hP : P b=T.Z p) (hQ : Q b=T.Z (2*p))
    (dP : HasDerivAt P ((p:ℝ)*(T.mean p 1 A).re*T.Z p) b)
    (dQ : HasDerivAt Q (2*(p:ℝ)*(T.mean (2*p) 1 A).re*T.Z (2*p)) b)
    (hpos : 0<logPurity T p) :
    HasDerivAt (fun x => angle (2*Real.log (P x)-Real.log (Q x)))
      (insertionContrast T p A/(2*Real.sqrt (Real.exp (logPurity T p/2)-1))) b ∧
    |insertionContrast T p A/(2*Real.sqrt (Real.exp (logPurity T p/2)-1))| ≤
      (p:ℝ)*Real.sqrt (T.covariance p 1 n A).re := by
  let α : ℝ→ℝ := fun x => 2*Real.log (P x)-Real.log (Q x)
  have ha : α b=logPurity T p := by simp [α,hP,hQ,logPurity]
  have h := logPurity_insertionContrast_bounds T hp A
  have hd : |insertionContrast T p A|≤2*Real.sqrt (Real.exp (α b/2)-1)*
      ((p:ℝ)*Real.sqrt (T.covariance p 1 n A).re) := by
    rw [ha]; exact h.1.trans h.2
  have he := angle_rate_bound (logPartition_derivative_of_trace_rates T (by omega) A P Q b hP hQ dP dQ)
    (show 0<α b by rw [ha]; exact hpos) hd
  change 2*Real.log (P b)-Real.log (Q b)=logPurity T p at ha
  rw [ha] at he
  exact he

end

end TruthMines.Results.YangMills4DMassGap.RenyiAngle
