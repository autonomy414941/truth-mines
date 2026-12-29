/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.OverlapTransition.Realization

/-!
# Products beyond the cutoff

The parameter a counts the allowed distances above the last
forbidden overlap length k. The weight of the first a layers at
scale 1/q is the code density for a realized profile.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.OverlapTransition

open Finset SecondOrder ShortOverlaps
noncomputable section

variable {q k n m i j h a b l : ℕ} {d t c x y : ℝ}
variable {A B : ℕ → ℝ}
variable {S T : Finset ℕ}

/-- Product mass beyond level m, with arbitrary sets of indices. -/
def crossTail (A B : ℕ → ℝ) (m : ℕ) (S T : Finset ℕ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ T, if m < i+j then A i * B j else 0

/-- Product mass from levels k+1 through k+a. -/
def mass (k a : ℕ) (A B : ℕ → ℝ) : ℝ :=
  crossTail A B k (Icc 1 k) (Icc 1 k) - crossTail A B (k+a) (Icc 1 k) (Icc 1 k)

/-- Density of the profile at length k+a. -/
def density (F : FeasibleProfile q (k+1)) (a : ℕ) :=
  mass k a (scaled F.l (1/q)) (scaled F.r (1/q))

lemma over_nonneg (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i) :
    0 ≤ crossTail A B m S T :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => ite_nonneg (mul_nonneg (ha i) (hb j)) le_rfl

lemma over_comm (A B : ℕ → ℝ) (m : ℕ) (S T : Finset ℕ) :
    crossTail A B m S T = crossTail B A m T S := by
  unfold crossTail
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [add_comm i j,mul_comm]

lemma over_rows (A B : ℕ → ℝ) (m h : ℕ) (S : Finset ℕ) :
    crossTail A B m S (Icc 1 h) = ∑ i ∈ S, A i * (rest B (min h (m-i)) - rest B h) := by
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,rest_diff B (min_le_left _ _),mul_sum]
  have he : {j ∈ Icc 1 h | m < i+j} = Icc (min h (m-i)+1) h := by
    ext j; simp only [mem_filter,mem_Icc]; omega
  rw [he]

lemma over_total (f : Segment k A B d) (hk : 1 ≤ k) :
    crossTail A B k (Icc 1 k) (Icc 1 k) = d + rest A k * rest B k := by
  rw [over_rows]
  simp_rw [min_eq_right (Nat.sub_le k _),mul_sub]
  rw [sum_sub_distrib,f.flip.cumulative hk le_rfl,← sum_mul]
  unfold rest
  ring

lemma mass_eq (k a : ℕ) (A B : ℕ → ℝ) :
    mass k a A B = ∑ i ∈ Icc 1 k, ∑ j ∈ Icc 1 k,
      if k < i+j ∧ i+j ≤ k+a then A i * B j else 0 := by
  rw [mass,crossTail,crossTail,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> first | omega | ring

@[simp] lemma mass_zero (k : ℕ) (A B : ℕ → ℝ) : mass k 0 A B = 0 := by simp [mass]

lemma increment (k a : ℕ) (A B : ℕ → ℝ) :
    mass k (a+1) A B - mass k a A B =
      ∑ i ∈ Icc 1 k, ∑ j ∈ Icc 1 k, if i+j=k+(a+1) then A i*B j else 0 := by
  rw [mass_eq,mass_eq,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> first | omega | ring

lemma mass_mono (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i) (hab : a ≤ b) :
    mass k a A B ≤ mass k b A B := by
  induction b,hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    refine ih.trans (sub_nonneg.mp ?_)
    rw [increment]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      ite_nonneg (mul_nonneg (ha i) (hb j)) le_rfl

lemma density_eq (hq : 2 ≤ q) (F : FeasibleProfile q (k+1)) (a : ℕ) :
    density F a = (crossing q k (k+a) F.l F.r : ℝ) / (q:ℝ)^(k+a) := by
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [density,mass_eq,eq_div_iff (by positivity),crossing,sum_mul,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul,Nat.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  split
  next h =>
    simp only [scaled, Nat.cast_mul,Nat.cast_pow,div_pow,one_pow]
    conv_lhs => rhs; rw [show k+a=i+j+(k+a-i-j) by omega,pow_add,pow_add]
    field_simp
  next => simp

lemma scaled_increment (F : FeasibleProfile q (k+1)) (a : ℕ) (hx : x = q*t) (hq : 2 ≤ q) :
    mass k (a+1) (scaled F.l t) (scaled F.r t) - mass k a (scaled F.l t) (scaled F.r t) =
      x^(k+(a+1)) * (density F (a+1) - density F a) := by
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [increment,density,density,increment,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split
  next h =>
    rw [← h,hx,pow_add]
    unfold scaled
    simp only [mul_pow,div_pow,one_pow]
    field_simp
  next => rw [mul_zero]

end

end TruthMines.NonOverlappingCodes.OverlapTransition
