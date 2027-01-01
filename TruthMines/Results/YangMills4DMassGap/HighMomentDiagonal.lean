module

public import TruthMines.Results.YangMills4DMassGap.RenyiAngleSpectral
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-! # Even insertion moments without a commutation assumption

The diagonal estimate is the scalar spectral Jensen inequality. We prove it
directly from log-convexity of the actual Hilbert norms of powers, so no
spectral decomposition of the inserted operator is required. -/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.YangMills4DMassGap.HighMoment

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped InnerProductSpace

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem inner_power_step (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (n : ℕ) (x : H) :
    ⟪(A^n) x, (A^(n+2)) x⟫_ℂ = (‖(A^(n+1)) x‖ : ℂ)^2 := by
  have ha : A.adjoint = A := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hA
  calc
    _ = ⟪(A^n) x,A.adjoint ((A^(n+1)) x)⟫_ℂ := by
      rw [ha,pow_succ' A (n+1),mul_apply_eq_comp]
    _ = ⟪A ((A^n) x),(A^(n+1)) x⟫_ℂ := ContinuousLinearMap.adjoint_inner_right A _ _
    _ = _ := by rw [← mul_apply_eq_comp,← pow_succ',inner_self_eq_norm_sq_to_K]; rfl

/-- Jensen for the even moments of an arbitrary bounded self-adjoint operator.
In particular, the vector need not be an eigenvector of this operator. -/
theorem diagonal_even_moment_le (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (x : H) (hx : ‖x‖=1) (k : ℕ) :
    |(⟪x,A x⟫_ℂ).re|^(2*k) ≤ ‖(A^k) x‖^2 := by
  let a : ℕ → ℝ := fun n=>‖(A^n) x‖^2
  have hn (n : ℕ) : 0≤a n := sq_nonneg _
  have h0 : a 0=1 := by simp [a,hx]
  have h1 : |(⟪x,A x⟫_ℂ).re|^2≤a 1 := by
    have hh := (Complex.abs_re_le_norm ⟪x,A x⟫_ℂ).trans (norm_inner_le_norm (𝕜:=ℂ) x (A x))
    rw [hx,one_mul] at hh
    simpa [a] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hlog (n : ℕ) : (a (n+1))^2≤a n*a (n+2) := by
    have hh := norm_inner_le_norm (𝕜:=ℂ) ((A^n) x) ((A^(n+2)) x)
    rw [inner_power_step A hA n x, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)] at hh
    have hsq := pow_le_pow_left₀ (sq_nonneg _) hh 2
    simpa only [a,mul_pow] using hsq
  have hp (n : ℕ) : (a 1)^n≤a n := by
    by_cases hz : a 1=0
    · cases n with
      | zero => simp [h0]
      | succ n => simpa [hz] using hn (n+1)
    · have ha1 : 0<a 1 := lt_of_le_of_ne (hn 1) (Ne.symm hz)
      have hstep (j : ℕ) : 0<a j ∧ a 1*a j≤a (j+1) := by
        induction j with
        | zero => simp [h0]
        | succ j ih =>
          have hj : 0<a (j+1) := (mul_pos ha1 ih.1).trans_le ih.2
          refine ⟨hj, (le_of_mul_le_mul_right ?_ ih.1)⟩
          calc
            a 1*a (j+1)*a j = (a 1*a j)*a (j+1) := by ring
            _ ≤ a (j+1)*a (j+1) := mul_le_mul_of_nonneg_right ih.2 hj.le
            _ ≤ a j*a (j+2) := by simpa only [sq] using hlog j
            _ = a (j+2)*a j := mul_comm _ _
      induction n with
      | zero => simp [h0]
      | succ n ih =>
        rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left ih ha1.le).trans (hstep n).2
  rw [pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) h1 k).trans (hp k)

/-- The actual positive trace-class even power has squared-norm diagonal. -/
theorem even_inner_eq (A : H→L[ℂ]H) (hA : IsSelfAdjoint A) (k : ℕ) (x : H) :
    ⟪x,(A^(2*k)) x⟫_ℂ = (‖(A^k) x‖ : ℂ)^2 := by
  have ha : star (A^k)=A^k := hA.pow k
  rw [ContinuousLinearMap.star_eq_adjoint] at ha
  calc
    _ = ⟪x,(A^k).adjoint ((A^k) x)⟫_ℂ := by rw [ha,two_mul,pow_add,mul_apply_eq_comp]
    _ = _ := by rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]; rfl

/-- The native continuous-functional-calculus operator absolute value. -/
def operatorAbsolute (A : H→L[ℂ]H) : H→L[ℂ]H := CFC.abs A

/-- The actual operator absolute value has identical even powers. -/
theorem abs_even_power (A : H→L[ℂ]H) (hA : IsSelfAdjoint A) (k : ℕ) :
    (operatorAbsolute A)^(2*k)=A^(2*k) := by
  unfold operatorAbsolute
  rw [pow_mul,pow_two,CFC.abs_mul_abs,hA.star_eq,← pow_two,← pow_mul]

variable (T : ThermalTransfer H)

/-- A normalized diagonal score at the actual thickness of the insertion.
Its totalized value at a null eigenvector has zero probability. -/
def slabDiagonal (w : ℕ) (B : H→L[ℂ]H) (i : T.Index) : ℝ :=
  (⟪T.basis i,B (T.basis i)⟫_ℂ).re / T.value i^w

/-- Midpoint-centered insertion, subtracting the actual unmarked slab. -/
def midpointInsertion (w : ℕ) (B : H→L[ℂ]H) (c : ℝ) : H→L[ℂ]H :=
  B - (c:ℂ) • T.op^w

theorem slabDiagonal_center (w : ℕ) (B : H→L[ℂ]H) (c : ℝ) (i : T.Index)
    (hi : T.value i ≠ 0) :
    slabDiagonal T w B i-c =
      (⟪T.basis i,midpointInsertion T w B c (T.basis i)⟫_ℂ).re / T.value i^w := by
  unfold slabDiagonal midpointInsertion
  simp only [sub_apply,smul_apply,T.op_pow_basis,
    inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,T.basis.orthonormal.1 i,
    RCLike.ofReal_one,one_pow,mul_one,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  field_simp

/-- The moment inequality (14) follows from the even trace bound, without
assuming that the transfer and the centered insertion commute. Summability
is part of the conclusion, not a totalized infinite-sum shortcut. -/
theorem slabDiagonal_even_moment (w k : ℕ) (hw : 0<w) (hk : 0<k)
    (B : H→L[ℂ]H) (c R : ℝ) (_hR : 0≤R)
    (hJ : IsSelfAdjoint (midpointInsertion T w B c))
    (htr : Summable fun i=>‖((midpointInsertion T w B c)^k) (T.basis i)‖^2)
    (hbound : (∑' i,‖((midpointInsertion T w B c)^k) (T.basis i)‖^2)
      ≤ R^(2*k)*T.Z (w*(2*k))) :
    Summable (fun i=>T.mass (w*(2*k)) i * |slabDiagonal T w B i-c|^(2*k)) ∧
      (∑' i,T.mass (w*(2*k)) i * |slabDiagonal T w B i-c|^(2*k))≤R^(2*k) := by
  let p := w*(2*k)
  let J := midpointInsertion T w B c
  have hp : 0<p := by dsimp [p]; positivity
  have hZ := T.pos p hp
  have hle (i : T.Index) : T.mass p i*|slabDiagonal T w B i-c|^(2*k) ≤
      ‖(J^k) (T.basis i)‖^2/T.Z p := by
    by_cases hi : T.value i=0
    · simp [ThermalTransfer.mass,hi,zero_pow hp.ne',div_nonneg (sq_nonneg _) hZ.le]
    · rw [slabDiagonal_center T w B c i hi,ThermalTransfer.mass,abs_div,
        abs_of_nonneg (pow_nonneg (T.nonneg i) w),div_pow]
      have he : T.value i^p = (T.value i^w)^(2*k) := by rw [← pow_mul]
      rw [he]
      have hc : (T.value i^w)^(2*k) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hi)
      have hs := diagonal_even_moment_le J hJ (T.basis i) (T.basis.orthonormal.1 i) k
      calc
        _ = |(⟪T.basis i,J (T.basis i)⟫_ℂ).re|^(2*k)/T.Z p := by
          change (T.value i^w)^(2*k)/T.Z p *
            (|(⟪T.basis i,J (T.basis i)⟫_ℂ).re|^(2*k)/(T.value i^w)^(2*k))= _
          field_simp
        _ ≤ _ := div_le_div_of_nonneg_right hs hZ.le
  have hs : Summable fun i=>T.mass p i*|slabDiagonal T w B i-c|^(2*k) :=
    Summable.of_nonneg_of_le (fun i=>mul_nonneg (T.mass_nonneg hp i) (pow_nonneg (abs_nonneg _) _))
      hle (htr.div_const _)
  refine ⟨hs, ?_⟩
  calc
    _ ≤ (∑' i, ‖(J^k) (T.basis i)‖^2/T.Z p) :=
      hs.tsum_le_tsum hle (htr.div_const _)
    _ = (∑' i,‖(J^k) (T.basis i)‖^2)/T.Z p := tsum_div_const
    _ ≤ R^(2*k) := (div_le_iff₀ hZ).mpr hbound

end
end TruthMines.Results.YangMills4DMassGap.HighMoment

