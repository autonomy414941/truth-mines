/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TwoShiftHeatOperator
import Mathlib.Tactic

/-! # Orthogonal projection sweeps: loss and color energy

This is the Hilbert space part of the fourteen-color sweep calculation.
The operators are actual bounded orthogonal projections. No assertion
about the existence of the physical lattice color schedule is made.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Finset ContinuousLinearMap
open scoped InnerProductSpace

namespace TruthMines.Results.YangMills4DMassGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem complex_re_inner_self (x:H): (⟪x,x⟫_ℂ).re=‖x‖^2:=
  (norm_sq_eq_re_inner (𝕜:=ℂ) x).symm

theorem projection_inner_defect {p:H→L[ℂ]H}(hp:IsStarProjection p)(x y:H):
    ⟪x,p y⟫_ℂ=⟪p x,p y⟫_ℂ:=by
  have hid:p*p=p:=hp.isIdempotentElem
  have hA:p.adjoint=p:=by rw [←star_eq_adjoint];exact hp.isSelfAdjoint
  have h:=p.adjoint_inner_right x (p y)
  rw [hA,←mul_apply_eq_comp,hid] at h
  exact h

theorem projection_defect_sq {p:H→L[ℂ]H}(hp:IsStarProjection p)(x:H):
    ‖x‖^2=‖p x‖^2+‖x-p x‖^2:=by
  rw [norm_sub_sq (𝕜:=ℂ)]
  change ‖x‖^2=‖p x‖^2+(‖x‖^2-2*(⟪x,p x⟫_ℂ).re+‖p x‖^2)
  have h:=congrArg Complex.re (projection_inner_defect hp x x)
  rw [complex_re_inner_self] at h
  linarith

theorem projection_norm_le {p:H→L[ℂ]H}(hp:IsStarProjection p)(x:H):
    ‖p x‖≤‖x‖:=by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith [projection_defect_sq hp x,sq_nonneg ‖x-p x‖]

theorem projection_complement_norm_le {p:H→L[ℂ]H}(hp:IsStarProjection p)(x:H):
    ‖x-p x‖≤‖x‖:=by
  simpa only [sub_apply,one_apply_eq_self] using projection_norm_le hp.one_sub x

def projectionSweep (P:ℕ→H→L[ℂ]H):ℕ→H→L[ℂ]H
  | 0=>1
  | n+1=>P n*projectionSweep P n

omit [CompleteSpace H] in
@[simp] theorem projectionSweep_zero (P:ℕ→H→L[ℂ]H)(f:H):
    projectionSweep P 0 f=f:=rfl

omit [CompleteSpace H] in
@[simp] theorem projectionSweep_succ (P:ℕ→H→L[ℂ]H)(f:H)(j:ℕ):
    projectionSweep P (j+1) f=P j (projectionSweep P j f):=rfl

def sweepStepLoss (P:ℕ→H→L[ℂ]H)(f:H)(j:ℕ):ℝ:=
  ‖projectionSweep P j f-projectionSweep P (j+1) f‖

def sweepLoss (P:ℕ→H→L[ℂ]H)(N:ℕ)(f:H):ℝ:=
  ‖f‖^2-‖projectionSweep P N f‖^2

theorem sweep_loss_eq_sum (P:ℕ→H→L[ℂ]H)(N:ℕ)
    (hP:∀j<N,IsStarProjection (P j))(f:H):
    sweepLoss P N f=∑j∈range N,(sweepStepLoss P f j)^2:=by
  induction N with
  | zero=>simp [sweepLoss]
  | succ N ih=>
    have H:=ih (fun j hj=>hP j (Nat.lt_succ_of_lt hj))
    rw [sum_range_succ,←H]
    unfold sweepLoss
    rw [projectionSweep_succ]
    have h:=projection_defect_sq (hP N (Nat.lt_succ_self N)) (projectionSweep P N f)
    unfold sweepStepLoss
    rw [projectionSweep_succ]
    linarith

theorem sweep_loss_nonneg (P:ℕ→H→L[ℂ]H)(N:ℕ)
    (hP:∀j<N,IsStarProjection (P j))(f:H):0≤sweepLoss P N f:=by
  rw [sweep_loss_eq_sum P N hP]
  exact sum_nonneg (fun _ _=>sq_nonneg _)

omit [CompleteSpace H] in
private theorem sweep_dist_le_sum (P:ℕ→H→L[ℂ]H)(f:H)(N:ℕ):
    ‖f-projectionSweep P N f‖≤∑j∈range N,sweepStepLoss P f j:=by
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [sum_range_succ]
    calc
      _=‖(f-projectionSweep P N f)+(projectionSweep P N f-
        projectionSweep P (N+1) f)‖:=by congr 1;abel
      _≤‖f-projectionSweep P N f‖+sweepStepLoss P f N:=norm_add_le _ _
      _≤_:=add_le_add ih le_rfl

theorem sweep_dist_sq_le (P:ℕ→H→L[ℂ]H)(N:ℕ)
    (hP:∀j<N,IsStarProjection (P j))(f:H):
    ‖f-projectionSweep P N f‖^2≤(N:ℝ)*sweepLoss P N f:=by
  have H:=sum_mul_sq_le_sq_mul_sq (range N) (fun _=>1:ℕ→ℝ) (sweepStepLoss P f)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at H
  rw [sweep_loss_eq_sum P N hP]
  exact (pow_le_pow_left₀ (norm_nonneg _) (sweep_dist_le_sum P f N) 2).trans H

private theorem projection_kills_defect {p:H→L[ℂ]H}(hp:IsStarProjection p)(x:H):
    p x-p (p x)=0:=by
  have h:p*p=p:=hp.isIdempotentElem
  rw [←mul_apply_eq_comp,h,sub_self]

/-- Summing squared color defects before the sweep is bounded by the
triangular sum of the number of updates, times the actual sweep loss. -/
theorem sweep_color_energy_le (P:ℕ→H→L[ℂ]H)(N:ℕ)
    (hP:∀j<N,IsStarProjection (P j))(f:H):
    (∑j∈range N,‖f-P j f‖^2)≤(∑j∈range N,((j:ℝ)+1))*sweepLoss P N f:=by
  rw [sum_mul]
  refine sum_le_sum (fun j hj=>?_ )
  have hj':j<N:=mem_range.mp hj
  have hPj:=hP j hj'
  have hkill:=projection_kills_defect hPj (projectionSweep P j f)
  have hEq:f-P j f=(f-projectionSweep P (j+1) f)-
      P j (f-projectionSweep P (j+1) f):=by
    rw [map_sub,projectionSweep_succ]
    rw [←sub_eq_zero.mp hkill]
    abel
  have hnorm:‖f-P j f‖≤‖f-projectionSweep P (j+1) f‖:=by
    rw [hEq]
    exact projection_complement_norm_le hPj _
  have hdist:=sweep_dist_sq_le P (j+1) (fun l hl=>hP l (by omega)) f
  have hmono:sweepLoss P (j+1) f≤sweepLoss P N f:=by
    rw [sweep_loss_eq_sum P (j+1) (fun l hl=>hP l (by omega)),sweep_loss_eq_sum P N hP]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_of_lt hj')) (fun _ _ _=>sq_nonneg _)
  calc
    _≤‖f-projectionSweep P (j+1) f‖^2:=pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _≤((j:ℝ)+1)*sweepLoss P (j+1) f:=by exact_mod_cast hdist
    _≤_:=mul_le_mul_of_nonneg_left hmono (by positivity)

omit [CompleteSpace H] in
private theorem sweep_inner_sum (P:ℕ→H→L[ℂ]H)(f:H)(N:ℕ):
    (⟪f,f-projectionSweep P N f⟫_ℂ).re=
      ∑j∈range N,(⟪f,projectionSweep P j f-projectionSweep P (j+1) f⟫_ℂ).re:=by
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [sum_range_succ,←ih]
    simp only [inner_sub_right,Complex.sub_re]
    ring

/-- The complementary upper estimate used for the global Dirichlet
comparison: no factor depending on the number of colors is needed. -/
theorem sweep_loss_le_four_color_energy (P:ℕ→H→L[ℂ]H)(N:ℕ)
    (hP:∀j<N,IsStarProjection (P j))(f:H):
    sweepLoss P N f≤4*(∑j∈range N,‖f-P j f‖^2):=by
  let ell:=sweepLoss P N f
  let A:=∑j∈range N,‖f-P j f‖^2
  let S:=∑j∈range N,‖f-P j f‖*sweepStepLoss P f j
  have hEll:0≤ell:=sweep_loss_nonneg P N hP f
  have hA:0≤A:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hS:0≤S:=sum_nonneg (fun _ _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hInner:(⟪f,f-projectionSweep P N f⟫_ℂ).re≤S:=by
    rw [sweep_inner_sum]
    refine sum_le_sum (fun j hj=>?_ )
    have hPj:=hP j (mem_range.mp hj)
    have h:=projection_inner_defect hPj.one_sub f (projectionSweep P j f)
    simp only [sub_apply,one_apply_eq_self] at h
    rw [projectionSweep_succ,h]
    exact re_inner_le_norm (𝕜:=ℂ) (f-P j f)
      (projectionSweep P j f-P j (projectionSweep P j f))
  have hnorm:=norm_sub_sq (𝕜:=ℂ) f (projectionSweep P N f)
  have hNorm:‖f-projectionSweep P N f‖^2=‖f‖^2-2*(⟪f,projectionSweep P N f⟫_ℂ).re+‖projectionSweep P N f‖^2:=hnorm
  rw [inner_sub_right,Complex.sub_re,complex_re_inner_self] at hInner
  have hLoss:ell≤2*S:=by dsimp [ell,sweepLoss];linarith [sq_nonneg ‖f-projectionSweep P N f‖]
  have hCS:S^2≤A*ell:=by
    rw [show ell=sweepLoss P N f from rfl,sweep_loss_eq_sum P N hP]
    exact sum_mul_sq_le_sq_mul_sq (range N) (fun j=>‖f-P j f‖) (sweepStepLoss P f)
  change ell≤4*A
  by_cases hz:ell=0
  · rw [hz];positivity
  · have hSq:ell^2≤(2*S)^2:=pow_le_pow_left₀ hEll hLoss 2
    have hp:ell*ell≤(4*A)*ell:=by nlinarith only [hSq,hCS]
    exact le_of_mul_le_mul_right hp (lt_of_le_of_ne hEll (Ne.symm hz))

/-- The exact defect operator of the lazy average of two palindromes. -/
def twoSweepDefect (T0 T1:H→L[ℂ]H):H→L[ℂ]H:=
  (1/4:ℝ) • ((1-star T0*T0)+(1-star T1*T1))

theorem twoSweepDefect_form (T0 T1:H→L[ℂ]H)(f:H):
    (⟪f,twoSweepDefect T0 T1 f⟫_ℂ).re=
      (‖f‖^2-‖T0 f‖^2+ (‖f‖^2-‖T1 f‖^2))/4:=by
  simp only [twoSweepDefect,smul_apply,add_apply,sub_apply,one_apply_eq_self,mul_apply_eq_comp,
    star_eq_adjoint]
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_real_right]
  simp only [inner_add_right,inner_sub_right,adjoint_inner_right,Complex.smul_re,
    smul_eq_mul,Complex.add_re,Complex.sub_re,complex_re_inner_self]
  ring

theorem twoSweepDefect_eq_twoShift (T τ:H→L[ℂ]H)(hτ:star τ*τ=1):
    twoSweepDefect T (T*τ) = 1-twoShiftHeatStep ((1/2:ℝ) • (1+star T*T)) τ:=by
  unfold twoSweepDefect twoShiftHeatStep
  simp only [star_mul,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,hτ]
  simp only [mul_assoc]
  module

end TruthMines.Results.YangMills4DMassGap
