/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Discount

/-!
# Accounting for each changed digit
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

variable {k z n i j m r h a b : ℕ} {d t u x y s c g : ℝ}
variable {D : ℕ → ℕ}

def fee (z : ℕ) (y x : ℝ) (i : ℕ) :=
  x*((i:ℝ)-(z+1)) + (disc y i-disc y (z+1))

def charge (D : ℕ → ℕ) (z : ℕ) (u y x : ℝ) (i : ℕ) :=
  fee z y x i * (scaled D u i - scaled (initial z) u i)

/-- The complementary share if we put the discrepancy at z+1. -/
def estimate (z : ℕ) (u y : ℝ) :=
  (1/2:ℝ)^z - disc y (z+1) * (1-∑ i ∈ Icc 1 z, u^i)

private lemma sum_fee (D : ℕ → ℕ) (hu : 2*u=1+y) (hy : 0 ≤ y) (z k : ℕ) (x : ℝ) :
    ∑ i ∈ Icc 1 k, fee z y x i * scaled D u i =
      x * (∑ i ∈ Icc 1 k, ((i:ℝ)-(z+1))*scaled D u i) +
        (1-share D k) - disc y (z+1)*(∑ i ∈ Icc 1 k, scaled D u i) := by
  have hh : 1-share D k = ∑ i ∈ Icc 1 k, scaled D (1/2) i := by
    unfold share rest
    ring
  rw [hh,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold fee scaled
  linarith only [congrArg (fun w => (D i:ℝ)*w) (disc_mul hu hy i)]

lemma charge_identity (f : AtRoot D k u y) (hk : z ≤ k) (x : ℝ) :
    x*mean D k u - share D k = x*balance z u - estimate z u y +
      ∑ i ∈ Icc 1 k, charge D z u y x i := by
  have hh := f.unit
  unfold rest at hh
  have he : ∑ i ∈ Icc 1 k, scaled (initial z) u i = ∑ i ∈ Icc 1 z, u^i := by
    simpa using run_sum hk (fun _ => 1) u
  unfold charge
  simp_rw [mul_sub]
  rw [sum_sub_distrib,sum_fee _ f.eq f.pos.le,sum_fee _ f.eq f.pos.le,
    initial_share hk,he,run_sum hk,mean_center f z]
  unfold estimate balance
  linarith only [congrArg (fun w => disc y (z+1)*w) hh]

lemma estimate_eq (hu : 2*u=1+y) (hy : 0 ≤ y) (z : ℕ) :
    (1-u) * estimate z u y * (1+y)^(z+1) = y*(1-u^(z+1)) := by
  have he : (1+y)^(z+1) * disc y (z+1) = 1 := by
    rw [disc,← mul_pow,mul_one_div_cancel (by positivity : 1+y ≠ 0),one_pow]
  have hs : (1+y)^(z+1) * (1/2:ℝ)^z = 2*u^(z+1) := by
    rw [← hu,mul_pow,pow_succ (2:ℝ),div_pow,one_pow]
    field_simp
  have hg := geom_sum u z
  unfold estimate
  rw [mul_assoc,sub_mul ((1/2:ℝ)^z),mul_comm ((1/2:ℝ)^z),hs,mul_right_comm (disc y _),mul_comm (disc y _),he]
  linarith only [hg,hu,congrArg (fun x => x*u^(z+1)) hu]

namespace Family
variable (p : Family z k d t)
include p

lemma gap_eq (hu : 2*u=1+y) (hy : 0 ≤ y) :
    (price z k d t y*balance z u-estimate z u y) *
      ((1-u)*(1+y)^(z+1)*(1-z*d)) = scaleGap z k d u y := by
  unfold scaleGap
  linarith only [congrArg (fun x => x*height z u y) (p.price_eq y),
    congrArg (fun x => x*price z k d t y*(1+y)^(z+1)*(1-z*d)) (height_eq hu z),
    congrArg (fun x => x*(1-z*d)) (estimate_eq hu hy z)]

end Family

end

end TruthMines.NonOverlappingCodes.ZeroBlock
