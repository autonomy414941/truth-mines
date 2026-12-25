module

public import TruthMines.Results.KorenblumKernelInequalities.ThreeCircle
public import Mathlib.LinearAlgebra.Lagrange

/-!
# A strict obstruction for the Bergman moments

With U = node 0, the interpolation points are -U times the powers of
the squared radius. The roots below are scaled by 10^23. All signs,
including the sum of the rounded lower bounds, are checked in Lean.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TruthMines.Results.KorenblumKernelInequalities

namespace BergmanWitness

open Polynomial

def radius : ℝ := 6911 / 13100

def node (i : ℕ) : ℤ := 6911^(2*i) * 13100^(2*(30-i))

def roots : List ℤ :=
  [4678863, 94779455, 1354586994,
    18048346574, 236389074990, 3085400278870,
    40297163471839, 527573218360894, 6934294851124275,
    91716805183106467, 1226463017958275995, 16770957492784081277,
    242599291838556932863, 4253942231857851555372]

def numerator (i : ℕ) : ℤ :=
  (roots.map (fun r => 10^23 * node i + r * node 0)).prod ^ 2

def denominator (i : ℕ) : ℤ :=
  ∏ j ∈ Finset.range 31, if i = j then 1 else node j - node i

def lower (n d : ℤ) : ℤ := if 0 < d then n / d else (-n) / (-d)

def checkValue : ℤ :=
  ∑ i ∈ Finset.range 31, lower (numerator i) (denominator i * (i+1 : ℤ))

def data (i : ℕ) : ℝ :=
  if i ∈ Finset.range 31 then -(numerator i : ℝ) / (denominator i : ℝ) else 0

lemma data_zero {i : ℕ} (hi : i ∉ Finset.range 31) : data i = 0 := by simp [data, hi]

lemma data_summable (t : ℝ) : Summable (fun k => data k * t^k) :=
  summable_of_ne_finset_zero (s := Finset.range 31) fun _ hi => by rw [data_zero hi, zero_mul]

lemma radius_pos : 0 < radius := by norm_num [radius]

lemma radius_lt : radius < 1 := by norm_num [radius]

lemma node_pos (i : ℕ) : 0 < (node i : ℝ) := by unfold node; positivity

lemma node_eq {i : ℕ} (hi : i ∈ Finset.range 31) :
    (node i : ℝ) = node 0 * (radius^2)^i := by
  have he : 2 * (30 - i) + 2*i = 2*30 := by
    rw [Finset.mem_range] at hi
    omega
  unfold node radius
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [Nat.sub_zero, mul_zero, pow_zero, one_mul, div_pow, div_pow, ← pow_mul, ← pow_mul]
  field_simp
  rw [← pow_add, he]

private lemma inj : Set.InjOn (fun i => -(node i : ℝ)) ↑(Finset.range 31) := by
  intro i hi j hj
  rw [neg_inj, node_eq hi, node_eq hj, mul_right_inj' (node_pos 0).ne']
  have hr := radius_pos
  have hr1 := radius_lt
  intro he
  exact (pow_right_strictAnti₀ (by positivity : 0 < radius^2) (by nlinarith)).injective he

lemma denom_eq {i : ℕ} (hi : i ∈ Finset.range 31) :
    (denominator i : ℝ) = ∏ j ∈ (Finset.range 31).erase i, (-(node i : ℝ) - -(node j : ℝ)) := by
  unfold denominator
  rw [← Finset.mul_prod_erase _ _ hi, ite_eq_left rfl, one_mul, Int.cast_prod]
  apply Finset.prod_congr rfl
  intro j hj
  rw [ite_eq_right (Finset.mem_erase.mp hj).1.symm, Int.cast_sub]
  ring

lemma denom_ne {i : ℕ} (hi : i ∈ Finset.range 31) : (denominator i : ℝ) ≠ 0 := by
  rw [denom_eq hi]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun e =>
    (Finset.mem_erase.mp hj).1 (inj (Finset.mem_erase.mp hj).2 hi e.symm))

private lemma lower_le (n d : ℤ) (hd : (d : ℝ) ≠ 0) : (lower n d : ℝ) ≤ (n : ℝ) / d := by
  have hn : d ≠ 0 := by exact_mod_cast hd
  unfold lower
  split
  next h =>
    rw [le_div_iff₀ (by exact_mod_cast h : 0 < (d : ℝ))]
    exact_mod_cast Int.ediv_mul_le n hn
  next h =>
    have hneg : 0 < -d := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hn)
    rw [← neg_div_neg_eq, le_div_iff₀ (by exact_mod_cast hneg : 0 < -(d : ℝ))]
    exact_mod_cast Int.ediv_mul_le (-n) hneg.ne'

/-- Rounding down each term is sufficient even with extensive cancellation. -/
lemma check_pos : 0 < checkValue := by decide +kernel

theorem bergman_negative : (∑' k, data k / (k + 1 : ℝ)) < 0 := by
  rw [tsum_eq_sum (s := Finset.range 31) (fun _ hi => by rw [data_zero hi, zero_div])]
  have hp : 0 < (checkValue : ℝ) := by exact_mod_cast check_pos
  apply neg_pos.mp
  apply hp.trans_le
  unfold checkValue
  rw [Int.cast_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hd := denom_ne hi
  have he : (↑(denominator i * (i + 1 : ℤ)) : ℝ) ≠ 0 := by push_cast; positivity
  apply (lower_le _ _ he).trans
  simp only [data, ite_eq_left hi, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one]
  exact le_of_eq (by field_simp)

def factorProduct (rs : List ℤ) : ℝ[X] :=
  (rs.map fun (r : ℤ) => C ((r : ℝ) * node 0) - C (10^23) * X).prod

def certificate : ℝ[X] := X * factorProduct roots ^ 2

lemma factor_degree (rs : List ℤ) : (factorProduct rs).natDegree ≤ rs.length := by
  induction rs with
  | nil => simp [factorProduct]
  | cons r rs ih =>
    simp only [factorProduct, List.map_cons, List.prod_cons, List.length_cons] at ih ⊢
    refine natDegree_mul_le.trans ?_
    rw [add_comm rs.length]
    apply Nat.add_le_add _ ih
    exact (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; decide)
      ((natDegree_C_mul_le _ _).trans (by simp)))

lemma certificate_degree : certificate.degree < ↑(Finset.range 31).card := by
  apply degree_le_natDegree.trans_lt
  have hr : (factorProduct roots).natDegree ≤ 14 := factor_degree roots
  unfold certificate
  rw [Finset.card_range, Nat.cast_lt]
  apply natDegree_mul_le.trans_lt
  rw [natDegree_X, natDegree_pow]
  omega

lemma eval_certificate (i : ℕ) :
    certificate.eval (-(node i : ℝ)) = -(node i : ℝ) * numerator i := by
  simp only [certificate, factorProduct, eval_mul, eval_X, eval_pow, eval_list_prod,
    numerator, Int.cast_pow, Int.cast_list_prod, List.map_map]
  congr 3
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply, eval_sub, eval_C, eval_mul, eval_X, Int.cast_add,
    Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  ring

lemma interpolation (y : ℝ) :
    certificate.eval y = ∑ i ∈ Finset.range 31,
      (data i * node i) * ∏ j ∈ (Finset.range 31).erase i, (y + node j) := by
  have h := Lagrange.eq_interpolate inj certificate_degree
  rw [Lagrange.interpolate_eq_sum] at h
  rw [h, eval_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, sub_neg_eq_add, eval_certificate]
  rw [data, ite_eq_left hi, denom_eq hi]
  simp only [sub_neg_eq_add]
  ring

/-- Partial fractions with numerator equal to the indeterminate times a square. -/
theorem kernel : KernelTests radius data := by
  intro s hs
  have hz := node_pos 0
  let y := s * (node 0 : ℝ)
  have hy : 0 < y := mul_pos hs hz
  have hp : 0 < ∏ j ∈ Finset.range 31, (y + node j) :=
    Finset.prod_pos fun j _ => add_pos hy (node_pos j)
  have he : (∑' k, data k * hardy radius s k) *
      (∏ j ∈ Finset.range 31, (y + node j)) = (1+s) * certificate.eval y := by
    rw [tsum_eq_sum (s := Finset.range 31) (fun _ hi => by rw [data_zero hi, zero_mul]),
        interpolation, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.mul_prod_erase _ _ hi, node_eq hi, hardy]
    have := radius_pos
    unfold y
    field_simp
    ring
  apply nonneg_of_mul_nonneg_left _ hp
  rw [he, certificate, eval_mul, eval_X, eval_pow]
  positivity

end BergmanWitness

end TruthMines.Results.KorenblumKernelInequalities
