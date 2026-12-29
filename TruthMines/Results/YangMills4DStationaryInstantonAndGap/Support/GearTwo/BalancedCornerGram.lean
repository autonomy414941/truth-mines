/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Balanced lattice corners and the color-triple Gram SOS

Finite incidence counts and the sharp positive-part Gram bound for three
unit color vectors. These are deterministic algebraic components of the
balanced-corner stationary estimate, not a quantum mass-gap theorem.
-/

@[expose] public noncomputable section
open Finset Matrix Set
open scoped Matrix BigOperators

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo

abbrev Sign4 := Fin 4 → Bool

def balancedCorners : Finset Sign4 :=
  Finset.univ.filter fun s => (Finset.univ.filter fun i : Fin 4 => s i = true).card = 2

theorem balancedCorners_card : balancedCorners.card = 6 := by decide

/-- For a fixed directed axis, exactly three balanced signs have that sign. -/
theorem balancedCorners_axis_count (i : Fin 4) (b : Bool) :
    (balancedCorners.filter fun s => s i = b).card = 3 := by
  revert i b
  decide

/-- At a link endpoint the two equal signs occur once and the unequal
signs twice; the opposite endpoint gives the complementary multiplicity. -/
theorem balancedCorners_pair_count (i j : Fin 4) (hij : i ≠ j) (a b : Bool) :
    (balancedCorners.filter fun s => s i = a ∧ s j = b).card =
      if a = b then 1 else 2 := by
  revert i j a b hij
  decide

/-- Projection onto three distinct axes is a bijection onto the six
mixed-sign octants, fiber by fiber. -/
theorem balancedCorners_triple_count (i j k : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b c : Bool) :
    (balancedCorners.filter fun s => s i = a ∧ s j = b ∧ s k = c).card =
      if a = b ∧ b = c then 0 else 1 := by
  revert i j k a b c hij hik hjk
  decide

/-- The exact Gram complement polynomial. -/
def gramProfile (r : ℝ) : ℝ := (1-r)^2 * (1+2*r)

theorem gramProfile_strictAntiOn : StrictAntiOn gramProfile (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have ha : 0 ≤ 3*x*(1-x) := by
    exact mul_nonneg (mul_nonneg (by norm_num) hx.1) (sub_nonneg.mpr hx.2)
  have hb : 0 ≤ 3*y*(1-y) := by
    exact mul_nonneg (mul_nonneg (by norm_num) hy.1) (sub_nonneg.mpr hy.2)
  have hc : 0 < (x-y)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hxy))
  have hp : 0 < (y-x)*(3*x*(1-x)+3*y*(1-y)+(x-y)^2) :=
    mul_pos (sub_pos.mpr hxy) (by linarith)
  have h : gramProfile x - gramProfile y =
      (y-x)*(3*x*(1-x)+3*y*(1-y)+(x-y)^2) := by
    unfold gramProfile
    ring
  linarith

theorem gramProfile_existsUnique (d : ℝ) (hd : d^2 ≤ 1) :
    ∃! r : ℝ, r ∈ Icc (0 : ℝ) 1 ∧ gramProfile r = d^2 := by
  have hc : Continuous gramProfile := by
    unfold gramProfile
    fun_prop
  have hm : d^2 ∈ Icc (gramProfile 1) (gramProfile 0) := by
    have hzero : gramProfile 1 = 0 := by norm_num [gramProfile]
    have hone : gramProfile 0 = 1 := by norm_num [gramProfile]
    rw [hzero,hone]
    exact ⟨sq_nonneg d,hd⟩
  rcases intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hc.continuousOn hm with
    ⟨r, hr, heq⟩
  refine ⟨r, ⟨hr, heq⟩, ?_⟩
  intro t ht
  exact gramProfile_strictAntiOn.injOn ht.1 hr (ht.2.trans heq.symm)

/-- Exact polynomial identity used in the symmetric Gram estimate; the
left determinant expression is the Gram determinant in complement coordinates. -/
theorem gram_complement_sos_identity (u v w : ℝ) :
    3*((u+v+w)/3)^2-2*((u+v+w)/3)^3 -
      (1+2*(1-u)*(1-v)*(1-w)-((1-u)^2+(1-v)^2+(1-w)^2)) =
      ((18-u-v-7*w)*(u-v)^2 +
       (18-v-w-7*u)*(v-w)^2 +
       (18-w-u-7*v)*(w-u)^2)/27 := by
  ring

theorem gram_complement_sos_nonneg (u v w : ℝ)
    (hu : u ∈ Icc (0 : ℝ) 2) (hv : v ∈ Icc (0 : ℝ) 2)
    (hw : w ∈ Icc (0 : ℝ) 2) :
    1+2*(1-u)*(1-v)*(1-w)-((1-u)^2+(1-v)^2+(1-w)^2) ≤
      3*((u+v+w)/3)^2-2*((u+v+w)/3)^3 := by
  have hn1 : 0 ≤ (18-u-v-7*w)*(u-v)^2 :=
    mul_nonneg (by linarith [hu.2,hv.2,hw.2]) (sq_nonneg _)
  have hn2 : 0 ≤ (18-v-w-7*u)*(v-w)^2 :=
    mul_nonneg (by linarith [hu.2,hv.2,hw.2]) (sq_nonneg _)
  have hn3 : 0 ≤ (18-w-u-7*v)*(w-u)^2 :=
    mul_nonneg (by linarith [hu.2,hv.2,hw.2]) (sq_nonneg _)
  have h := gram_complement_sos_identity u v w
  linarith

private theorem nonnegative_gram_sum_le (a b c d r : ℝ)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hd : d^2 = 1+2*a*b*c-(a^2+b^2+c^2))
    (hroot : gramProfile r = d^2) : a+b+c ≤ 3*r := by
  have hs : (a+b+c)/3 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2]
  have hg := gram_complement_sos_nonneg (1-a) (1-b) (1-c)
    (by constructor <;> linarith [ha.1,ha.2])
    (by constructor <;> linarith [hb.1,hb.2])
    (by constructor <;> linarith [hc.1,hc.2])
  have hk : d^2 ≤ gramProfile ((a+b+c)/3) := by
    rw [hd]
    unfold gramProfile
    convert hg using 1 <;> ring
  by_contra hn
  have hs' : r < (a+b+c)/3 := by linarith
  have ht := gramProfile_strictAntiOn hr hs hs'
  linarith

private theorem profile_sq_bound (d r : ℝ) (hr : 0 ≤ r)
    (hroot : gramProfile r = d^2) :
    2*(1-d^2) ≤ (3*r)^2 := by
  have hi : (3*r)^2 - 2*(1-gramProfile r) = r^2*(3+4*r) := by
    unfold gramProfile
    ring
  rw [hroot] at hi
  have hn : 0 ≤ r^2*(3+4*r) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith

private theorem positive_pair_le (a b d r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hpair : a^2+b^2 ≤ 1-d^2) (hroot : gramProfile r = d^2) :
    a+b ≤ 3*r := by
  have h := profile_sq_bound d r hr hroot
  have hsq : (a+b)^2 ≤ (3*r)^2 := by nlinarith [sq_nonneg (a-b)]
  exact (sq_le_sq₀ (by linarith) (by positivity)).mp hsq

private theorem positive_single_le (a d r : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hpair : a^2 ≤ 1-d^2) (hroot : gramProfile r = d^2) :
    a ≤ 3*r := by
  have h := positive_pair_le a 0 d r ha le_rfl hr (by simpa using hpair) hroot
  simpa using h

/-- Positive-part Gram inequality in scalar form, with the genuine
two-by-two projection bounds of a unit-vector Gram matrix. -/
theorem gram_positive_sum_le (a b c d r : ℝ)
    (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1)
    (hc : c ∈ Icc (-1 : ℝ) 1)
    (hd : d^2 = 1+2*a*b*c-(a^2+b^2+c^2))
    (hpa : a^2+d^2 ≤ 1) (hpb : b^2+d^2 ≤ 1) (hpc : c^2+d^2 ≤ 1)
    (hr : r ∈ Icc (0 : ℝ) 1) (hroot : gramProfile r = d^2) :
    max 0 a + max 0 b + max 0 c ≤ 3*r := by
  rcases le_or_gt 0 a with hA | hA <;> rcases le_or_gt 0 b with hB | hB <;>
    rcases le_or_gt 0 c with hC | hC
  · rw [max_eq_right hA,max_eq_right hB,max_eq_right hC]
    exact nonnegative_gram_sum_le a b c d r ⟨hA,ha.2⟩ ⟨hB,hb.2⟩ ⟨hC,hc.2⟩ hr hd hroot
  · rw [max_eq_right hA,max_eq_right hB,max_eq_left hC.le,add_zero]
    have hh : 2*a*b*c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (by norm_num) hA) hB) hC.le
    exact positive_pair_le a b d r hA hB hr.1 (by nlinarith [sq_nonneg c]) hroot
  · rw [max_eq_right hA,max_eq_left hB.le,max_eq_right hC,add_zero]
    have hh : 2*a*b*c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hA) hB.le) hC
    exact positive_pair_le a c d r hA hC hr.1 (by nlinarith [sq_nonneg b]) hroot
  · rw [max_eq_right hA,max_eq_left hB.le,max_eq_left hC.le,add_zero,add_zero]
    exact positive_single_le a d r hA hr.1 (by linarith) hroot
  · rw [max_eq_left hA.le,max_eq_right hB,max_eq_right hC,zero_add]
    have hh : 2*a*b*c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hA.le) hB) hC
    exact positive_pair_le b c d r hB hC hr.1 (by nlinarith [sq_nonneg a]) hroot
  · rw [max_eq_left hA.le,max_eq_right hB,max_eq_left hC.le,zero_add,add_zero]
    exact positive_single_le b d r hB hr.1 (by linarith) hroot
  · simp only [max_eq_left hA.le,max_eq_left hB.le,max_eq_right hC,zero_add]
    exact positive_single_le c d r hC hr.1 (by linarith) hroot
  · simp only [max_eq_left hA.le,max_eq_left hB.le,max_eq_left hC.le,add_zero]
    exact mul_nonneg (by norm_num) hr.1

abbrev ColorVector := Fin 3 → ℝ

private theorem dot_self_nonneg (v : ColorVector) : 0 ≤ dotProduct v v := by
  unfold dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

private theorem color_dot_sq_le (v w : ColorVector) :
    (dotProduct v w)^2 ≤ dotProduct v v * dotProduct w w := by
  have h := cross_dot_cross v w v w
  rw [dotProduct_comm w v] at h
  nlinarith [dot_self_nonneg (crossProduct v w)]

private theorem unit_dot_bounds (v w : ColorVector)
    (hv : dotProduct v v = 1) (hw : dotProduct w w = 1) :
    dotProduct v w ∈ Icc (-1 : ℝ) 1 := by
  have h := color_dot_sq_le v w
  rw [hv,hw] at h
  constructor <;> nlinarith

/-- Gram determinant via the literal determinant of the matrix of three
row vectors. No proxy for the determinant or the dot products is used. -/
theorem unit_color_gram_det (u v w : ColorVector)
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) (hw : dotProduct w w = 1) :
    (Matrix.det ![u,v,w])^2 =
      1+2*dotProduct v w*dotProduct w u*dotProduct u v -
        ((dotProduct v w)^2+(dotProduct w u)^2+(dotProduct u v)^2) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := ![u,v,w]
  have hdet : (A*A.transpose).det = A.det^2 := by
    rw [Matrix.det_mul,Matrix.det_transpose,pow_two]
  have hg : A*A.transpose =
      !![1,dotProduct u v,dotProduct w u;
         dotProduct u v,1,dotProduct v w;
         dotProduct w u,dotProduct v w,1] := by
    ext i j
    fin_cases i <;> fin_cases j
    · change dotProduct u u = 1
      exact hu
    · rfl
    · change dotProduct u w = dotProduct w u
      exact dotProduct_comm u w
    · change dotProduct v u = dotProduct u v
      exact dotProduct_comm v u
    · change dotProduct v v = 1
      exact hv
    · rfl
    · rfl
    · change dotProduct w v = dotProduct v w
      exact dotProduct_comm w v
    · change dotProduct w w = 1
      exact hw
  rw [hg, Matrix.det_fin_three] at hdet
  simp [Matrix.of_apply] at hdet
  change (A.det)^2 = _
  linear_combination -hdet

private theorem unit_determinant_pair_bound (u v w : ColorVector)
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) (hw : dotProduct w w = 1) :
    (dotProduct v w)^2+(Matrix.det ![u,v,w])^2 ≤ 1 := by
  rw [← triple_product_eq_det]
  have hc := color_dot_sq_le u (crossProduct v w)
  have hh := cross_dot_cross v w v w
  rw [dotProduct_comm w v,hv,hw] at hh
  rw [hu,hh] at hc
  nlinarith

/-- Exact unit-vector form of the sharp positive-part Gram bound. The
unique radius parameter is specified by the scalar cubic, as in the
balanced-corner color estimate. -/
theorem unit_color_positive_gram_sum_le (u v w : ColorVector)
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) (hw : dotProduct w w = 1)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1)
    (hroot : gramProfile r = (Matrix.det ![u,v,w])^2) :
    max 0 (dotProduct v w)+max 0 (dotProduct w u)+max 0 (dotProduct u v) ≤ 3*r := by
  have h1 := unit_determinant_pair_bound u v w hu hv hw
  have h2 := unit_determinant_pair_bound v w u hv hw hu
  have h3 := unit_determinant_pair_bound w u v hw hu hv
  rw [← triple_product_eq_det, ← triple_product_permutation, triple_product_eq_det] at h2
  rw [← triple_product_eq_det, triple_product_permutation, triple_product_eq_det] at h3
  exact gram_positive_sum_le _ _ _ _ r (unit_dot_bounds v w hv hw)
    (unit_dot_bounds w u hw hu) (unit_dot_bounds u v hu hv)
    (unit_color_gram_det u v w hu hv hw) h1 h2 h3 hr hroot

end TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo
