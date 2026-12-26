module

public import TruthMines.Results.DiffusionSingularity.Left
public import TruthMines.Results.DiffusionSingularity.Linear
public import TruthMines.Results.DiffusionSingularity.Young

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

open Form
namespace Aux
variable {P : Cone Coord} (B : Box P)

/-- Split the quadratic guard residual into its boundary value, an
error divisible by u, and a multiple of the guard itself. -/
private def intercept : R := C ((65/64)*(65/64)/32)*(C 2 + C (1/64)*v)

private def errorCoeff : R :=
  C 2*drift 1 + C (1/32)*((C 2+C (1/64)*v)*(C (65/64)+z)) +
    C (1/32)*(v*(z*z)) + C 2*((C 2-h)*(z*z))

private lemma guard_identity :
    guard.raw.residual guard.diff = (intercept - u*errorCoeff + C 5000000*cut) -
      guard.raw.val*(C 5000000 - base 1) := by
  simp only [raw,diff,Form.residual,time,lap,Form.slope,der_mul,der_add,
    der_sub,der_K,der_A,der_Z,der_SZ,val_add,val_mul,val_sub,val_K,val_A,val_Z,
    c_zero,c_one,zero_add,zero_mul,sub_zero]
  ext i
  simp only [intercept,errorCoeff,u,cut,base,drift,b,h,gap,Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.one_apply, c_apply, Pi.zero_apply]
  ring

include B

private lemma intercept_bound : P.Bound intercept (1/20) 1 := by
  apply (((P.bound_self _).add (B.hv.scale (show (0:ℝ) ≤ 1/64 by norm_num))).scale
    (show (0:ℝ) ≤ (65/64)*(65/64)/32 by norm_num)).weaken <;> norm_num

private lemma drift_bound : P.Bound (drift 1) (-15) 15 := by
  have he : P.Bound ((1+a)*b) (-2) 4 := by
    apply ((P.bound_self 1).add B.ha).mul B.hb <;> norm_num
  have hf : P.Bound (z*(c-C 2*((1+a)*b))) (-11) 11 := by
    apply B.hz.mul (B.hc.sub (he.scale (show (0:ℝ) ≤ 2 by norm_num))) <;> norm_num
  unfold drift
  rw [c_one,one_mul,mul_assoc (C 2) (1+a)]
  apply (((P.bound_self 0).sub B.hgap).add hf).weaken <;> norm_num

private lemma error_bound : P.Bound errorCoeff (-100) 100 := by
  have h₁ : P.Bound ((C 2+C (1/64)*v)*(C (65/64)+z)) (-10) 10 := by
    apply ((P.bound_self _).add (B.hv.scale (show (0:ℝ) ≤ 1/64 by norm_num))).mul
      ((P.bound_self _).add B.hz) <;> norm_num
  have hz : P.Bound (z*z) (-1) 2 := by apply B.hz.mul B.hz <;> norm_num
  have h₂ : P.Bound (v*(z*z)) (-5) 5 := by apply B.hv.mul hz <;> norm_num
  have h₃ : P.Bound ((C 2-h)*(z*z)) (-5) 5 := by
    apply ((P.bound_self _).sub B.hh).mul hz <;> norm_num
  have hp := show (0:ℝ) ≤ 1/32 by norm_num
  have hq := show (0:ℝ) ≤ 2 by norm_num
  apply (((((drift_bound B).scale hq).add (h₁.scale hp)).add
    (h₂.scale hp)).add (h₃.scale hq)).weaken <;> norm_num

private lemma guard_source :
    P.Bound (intercept - u*errorCoeff + C 5000000*cut) (1/100) 1000000000 := by
  refine ⟨?_,?_,by norm_num⟩
  · have hy := B.hu.linear_quadratic 100000
    have hc := show (0:ℝ) ≤ 1/20-1/100-100*(2/(100000+1))-5000000/1000000000000 by
      norm_num
    apply P.of_ring (P.add (P.add (intercept_bound B).lo
      (P.mul (B.hu.nonneg le_rfl) (error_bound B).hi))
      (P.add (P.scale (show (0:ℝ) ≤ 100 by norm_num) hy) (P.const hc)))
    intro i
    simp only [cut,Pi.add_apply, Pi.sub_apply, Pi.mul_apply, c_apply, Nat.cast_ofNat]
    ring
  · have he : P.Bound (u*errorCoeff) (-200) 200 := by
      apply B.hu.mul (error_bound B) <;> norm_num
    exact P.upper (((intercept_bound B).sub he).add ((raw_bound B guard).scale
      (show (0:ℝ) ≤ 5000000 by norm_num))).hi (by norm_num)

lemma guard_ok : Test P guard := by
  apply test_of_source B guard guard_identity (guard_source B) (by norm_num)
    (r := 1000000000) _ le_rfl
  apply ((P.bound_self _).sub (B.base_bound zero_le_one (by norm_num))).weaken <;> norm_num

lemma tests (i : Aux) : Test P i := by
  cases i
  · exact left_ok B
  · exact right_ok B
  · exact guard_ok B
  · exact inner_ok B
  · exact outer_ok B
  · exact near_ok B
  · exact far_ok B
  · exact joint_ok B

end Aux

end TruthMines.Results.DiffusionSingularity
