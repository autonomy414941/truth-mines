module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.Torus
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.FlowCalculus
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopEquation.Derivative

/-! # The trace-polynomial Casimir on the actual SU(N) group

The projected skew-Hermitian frame and both completeness relations are
the existing finite-N Makeenko–Migdal frame. The cut-and-join formulas
here are the actual first and second derivatives of signed trace powers,
with the exact determinant-one correction.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Matrix Finset MeasureTheory Set Filter
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration

open TruthMines.Core.LinearAlgebra

open WilsonLoopEquation WilsonGradient

variable {N : ℕ}

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
abbrev FrameIndex (N : ℕ) := Fin N × Fin N

/-- The existing traceless-frame exponential on the special unitary group. -/
def groupMotion (hN : 0 < N) (a : FrameIndex N) (s : ℝ) : SUN N :=
  sunExp (tracelessFrame a) (tracelessFrame_hermitian a) (tracelessFrame_trace hN a) s

@[simp] theorem groupMotion_zero (hN : 0 < N) (a : FrameIndex N) :
    groupMotion hN a 0 = 1 := Subtype.ext (unitaryExp_zero _)

theorem continuous_groupMotion (hN : 0 < N) (a : FrameIndex N) :
    Continuous (groupMotion hN a) := by
  apply Continuous.subtype_mk
  have hc : Continuous (fun t => (1 : Mat N) * unitaryExp (tracelessFrame a) t) :=
    continuous_unitaryExpCurve (1 : Mat N) (tracelessFrame a)
  simpa [groupMotion,sunExp] using hc

private theorem hasDerivAt_movedMatrix (hN : 0 < N) (a : FrameIndex N) (g : SUN N) (s : ℝ) :
    HasDerivAt (fun r => (g * groupMotion hN a r).val)
      ((g * groupMotion hN a s).val * generator a) s := by
  apply hasDerivAt_pi.2
  intro i
  apply hasDerivAt_pi.2
  intro j
  exact hasDerivAt_unitaryExpCurve_entry g.val (tracelessFrame a) i j s

private theorem hasDerivAt_mulMat {A B : ℝ → Mat N} {t : ℝ} {A' B' : Mat N}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s => A s * B s) (A' * B t + A t * B') t :=
  (hasDerivWithinAt_matrix_mul (s := univ) hA.hasDerivWithinAt hB.hasDerivWithinAt).hasDerivAt univ_mem

private def powerDerivative (U X : Mat N) (n : ℕ) : Mat N :=
  ∑ r ∈ Finset.range n, U^(r+1) * X * U^(n-1-r)

private theorem hasDerivAt_powerMatrix (hN : 0 < N) (a : FrameIndex N)
    (g : SUN N) (s : ℝ) (n : ℕ) :
    HasDerivAt (fun r => (g * groupMotion hN a r).val ^ n)
      (powerDerivative (g * groupMotion hN a s).val (generator a) n) s := by
  let U := (g * groupMotion hN a s).val
  induction n with
  | zero => simp only [pow_zero,powerDerivative,Finset.range_zero,Finset.sum_empty]; exact hasDerivAt_const s _
  | succ n ih =>
    have hh := hasDerivAt_mulMat ih (hasDerivAt_movedMatrix hN a g s)
    have he : powerDerivative U (generator a) (n+1) =
        powerDerivative U (generator a) n * U + U^n * (U * generator a) := by
      simp only [powerDerivative, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
        pow_zero,mul_one,Matrix.sum_mul]
      rw [← Matrix.mul_assoc (U^n) U (generator a), ← pow_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      rw [Matrix.mul_assoc (U^(r+1)*generator a), ← pow_succ]
      congr 2
      have hr' := Finset.mem_range.mp hr
      omega
    rw [show powerDerivative (g * groupMotion hN a s).val (generator a) (n+1) =
      _ from he]
    simpa only [pow_succ] using hh

/-- Signed trace powers of the actual group matrix. -/
def tracePower (m : ℤ) : C(SUN N,ℂ) where
  toFun g := (g^m).val.trace
  continuous_toFun := by
    have hc : Continuous (fun g : SUN N => (g^m).val) :=
      continuous_subtype_val.comp (continuous_zpow m)
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp hc)

/-- A fixed matrix insertion before the signed trace. -/
def markedTrace (X : Mat N) (m : ℤ) : C(SUN N,ℂ) where
  toFun g := (X * (g^m).val).trace
  continuous_toFun := by
    have hc : Continuous (fun g : SUN N => X * (g^m).val) :=
      continuous_const.mul (continuous_subtype_val.comp (continuous_zpow m))
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp hc)

@[simp] theorem tracePower_apply (m : ℤ) (g : SUN N) :
    tracePower m g = (g^m).val.trace := rfl

@[simp] theorem markedTrace_apply (X : Mat N) (m : ℤ) (g : SUN N) :
    markedTrace X m g = (X * (g^m).val).trace := rfl

@[simp] theorem tracePower_zero : tracePower (N := N) 0 = ContinuousMap.const _ (N : ℂ) := by
  ext g
  simp [tracePower]

theorem tracePower_neg (m : ℤ) :
    tracePower (N := N) (-m) = star (tracePower m) := by
  ext g
  change (g^(-m)).val.trace = star ((g^m).val.trace)
  rw [_root_.zpow_neg, ← Matrix.trace_conjTranspose]
  rfl

theorem markedTrace_neg {X : Mat N} (hX : Xᴴ = -X) (m : ℤ) :
    markedTrace X (-m) = -star (markedTrace X m) := by
  ext g
  change (X * (g^(-m)).val).trace = -star ((X * (g^m).val).trace)
  rw [_root_.zpow_neg, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX, mul_neg,
    Matrix.trace_neg, neg_neg, Matrix.trace_mul_comm]
  rfl

/-- The exact first derivative of a signed trace power in a frame direction. -/
def tracePrime (a : FrameIndex N) (m : ℤ) : C(SUN N,ℂ) :=
  (m : ℂ) • markedTrace (generator a) m

private theorem trace_powerDerivative (U X : Mat N) (n : ℕ) :
    (powerDerivative U X n).trace = (n : ℂ) * (X * U^n).trace := by
  simp only [powerDerivative, Matrix.trace_sum]
  calc
    _ = ∑ _r ∈ Finset.range n, (X * U^n).trace := by
      apply Finset.sum_congr rfl
      intro r hr
      have hr' := Finset.mem_range.mp hr
      rw [Matrix.trace_mul_cycle, ← pow_add, show n-1-r+(r+1)=n by omega, Matrix.trace_mul_comm]
    _ = _ := by simp

private theorem tracePrime_nat (hN : 0 < N) (a : FrameIndex N) (n : ℕ) :
    Along (groupMotion hN a) (tracePower (n : ℤ)) (tracePrime a (n : ℤ)) := by
  intro g s
  have h := hasDerivAt_traceMat (hasDerivAt_powerMatrix hN a g s n)
  rw [trace_powerDerivative] at h
  simpa [tracePrime, zpow_natCast] using h

theorem tracePrime_neg (a : FrameIndex N) (m : ℤ) :
    tracePrime a (-m) = star (tracePrime a m) := by
  rw [tracePrime, tracePrime, markedTrace_neg (generator_skew a), star_smul,
    Int.cast_neg, neg_smul, smul_neg, neg_neg, star_intCast]

theorem tracePrime_spec (hN : 0 < N) (a : FrameIndex N) (m : ℤ) :
    Along (groupMotion hN a) (tracePower m) (tracePrime a m) := by
  cases m with
  | ofNat n => exact tracePrime_nat hN a n
  | negSucc n =>
    change Along (groupMotion hN a) (tracePower (-(↑(n+1):ℤ))) (tracePrime a (-(↑(n+1):ℤ)))
    rw [tracePower_neg, tracePrime_neg]
    exact (tracePrime_nat hN a (n+1)).star

/-- The second derivative of a nonnegative trace power. -/
def traceSecondNat (a : FrameIndex N) (n : ℕ) : C(SUN N,ℂ) :=
  (n : ℂ) • ∑ r ∈ Finset.range n,
    ⟨fun g => (generator a * g.val^(r+1) * generator a * g.val^(n-1-r)).trace, by
      have hc : Continuous (fun g : SUN N => g.val) := continuous_subtype_val
      have hm : Continuous (fun g : SUN N => generator a * g.val^(r+1) * generator a * g.val^(n-1-r)) :=
        ((continuous_const.mul (hc.pow _)).mul continuous_const).mul (hc.pow _)
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp hm)⟩

private theorem traceSecondNat_spec (hN : 0 < N) (a : FrameIndex N) (n : ℕ) :
    Along (groupMotion hN a) (tracePrime a (n : ℤ)) (traceSecondNat a n) := by
  intro g s
  have h := hasDerivAt_mulMat (hasDerivAt_const s (generator a))
    (hasDerivAt_powerMatrix hN a g s n)
  have hh := (hasDerivAt_traceMat h).const_mul (n : ℂ)
  simp only [zero_mul,zero_add, powerDerivative, Matrix.mul_sum, Matrix.trace_sum] at hh
  simpa [tracePrime, traceSecondNat, zpow_natCast, Matrix.mul_assoc] using hh

/-- The actual second derivative, including negative powers by conjugation. -/
def traceSecond (a : FrameIndex N) : ℤ → C(SUN N,ℂ)
  | .ofNat n => traceSecondNat a n
  | .negSucc n => star (traceSecondNat a (n+1))

theorem traceSecond_spec (hN : 0 < N) (a : FrameIndex N) (m : ℤ) :
    Along (groupMotion hN a) (tracePrime a m) (traceSecond a m) := by
  cases m with
  | ofNat n => exact traceSecondNat_spec hN a n
  | negSucc n =>
    change Along (groupMotion hN a) (tracePrime a (-(↑(n+1):ℤ))) (star (traceSecondNat a (n+1)))
    rw [tracePrime_neg]
    exact (traceSecondNat_spec hN a (n+1)).star

/-- The cut-and-join Casimir on a nonnegative trace power.
The final summand uses the actual trace of the identity, namely N. -/
def traceLaplaceNat (N n : ℕ) : C(SUN N,ℂ) :=
  ((n : ℂ)^2 / (N : ℂ)) • tracePower (n : ℤ) -
    (n : ℂ) • ∑ r ∈ Finset.range n, tracePower ((r+1 : ℕ) : ℤ) * tracePower ((n-1-r : ℕ) : ℤ)

/-- The cut-and-join Casimir for signed powers, with negative powers
obtained by conjugation. -/
def traceLaplace (N : ℕ) : ℤ → C(SUN N,ℂ)
  | .ofNat n => traceLaplaceNat N n
  | .negSucc n => star (traceLaplaceNat N (n+1))

private theorem sum_traceSecondNat (hN : 0 < N) (n : ℕ) :
    (∑ a : FrameIndex N, traceSecondNat a n) = traceLaplaceNat N n := by
  ext g
  let U := g.val
  have hcontract (r : ℕ) (hr : r ∈ Finset.range n) :
      (∑ a : FrameIndex N, (generator a * U^(r+1) * generator a * U^(n-1-r)).trace) =
        -(U^(r+1)).trace * (U^(n-1-r)).trace + (N : ℂ)⁻¹ * (U^n).trace := by
    have hr' := Finset.mem_range.mp hr
    rw [← Matrix.trace_sum, ← Matrix.sum_mul, generator_sandwich hN,
      Matrix.add_mul, Matrix.smul_mul, one_mul, Matrix.smul_mul,
      ← pow_add, show r+1+(n-1-r)=n by omega]
    simp [Matrix.trace_add, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
  simp only [traceSecondNat, traceLaplaceNat, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    ContinuousMap.sub_apply, ContinuousMap.mul_apply, smul_eq_mul,
    ContinuousMap.coe_mk, tracePower_apply, zpow_natCast]
  change (∑ a : FrameIndex N, (n : ℂ) * ∑ r ∈ Finset.range n,
    (generator a * U^(r+1) * generator a * U^(n-1-r)).trace) =
     ((n : ℂ)^2 / (N : ℂ)) * (U^n).trace -
      (n : ℂ) * ∑ r ∈ Finset.range n, (U^(r+1)).trace * (U^(n-1-r)).trace
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [Finset.sum_congr rfl hcontract]
  rw [Finset.sum_add_distrib]
  simp only [neg_mul,Finset.sum_neg_distrib,Finset.sum_const,Finset.card_range, nsmul_eq_mul]
  ring

/-- The sum of the actual second frame derivatives is the exact
finite-rank special-unitary trace Casimir. -/
theorem sum_traceSecond (hN : 0 < N) (m : ℤ) :
    (∑ a : FrameIndex N, traceSecond a m) = traceLaplace N m := by
  cases m with
  | ofNat n => exact sum_traceSecondNat hN n
  | negSucc n =>
    change (∑ a : FrameIndex N, star (traceSecondNat a (n+1))) =
      star (traceLaplaceNat N (n+1))
    rw [← star_sum, sum_traceSecondNat hN]

/-- The signed trace-square cross contraction. The central trace
subtraction is present at every rank. -/
def traceCross (m n : ℤ) : C(SUN N,ℂ) :=
  ((m : ℂ) * (n : ℂ)) • (-(tracePower (m+n)) + (N : ℂ)⁻¹ • (tracePower m * tracePower n))

theorem sum_tracePrime_mul (hN : 0 < N) (m n : ℤ) :
    (∑ a : FrameIndex N, tracePrime a m * tracePrime a n) = traceCross m n := by
  ext g
  simp only [ContinuousMap.sum_apply, ContinuousMap.mul_apply, tracePrime, ContinuousMap.smul_apply,
    smul_eq_mul, markedTrace_apply,traceCross,ContinuousMap.add_apply, ContinuousMap.neg_apply,
    tracePower_apply]
  simp_rw [show ∀ x y : ℂ, ((m : ℂ)*x)*((n : ℂ)*y) = ((m : ℂ)*(n : ℂ))*(x*y) by
    intro x y; ring]
  rw [← Finset.mul_sum, generator_trace_pair hN]
  congr 1
  rw [div_eq_mul_inv, mul_comm _ (N : ℂ)⁻¹]
  congr 2
  rw [_root_.zpow_add]
  rfl

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration
