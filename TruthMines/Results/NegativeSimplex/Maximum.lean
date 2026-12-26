module

public import TruthMines.Results.NegativeSimplex.Fluctuation

/-!
# Controlling the variance of the Gaussian maximum at its own scale
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

open Quantization Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "G" => stdGaussian V
local notation "q" => (Fintype.card ι : ℝ)
local notation "e" => EuclideanSpace.basisFun ι ℝ

private theorem sq_transfer (x a : ℝ) (ha : 0 ≤ a) :
    2*a*(x - √a)^2 ≤ 3*(posSq x-a)^2 + 6*a*(x^2-posSq x) := by
  let r := √a
  have hr : r^2 = a := sq_sqrt ha
  change 2*a*(x-r)^2 ≤ _
  rw [← hr]
  unfold posSq
  rcases le_total 0 x with hx|hx
  · rw [max_eq_left hx]
    have hn : 2*r^2 ≤ 3*(x+r)^2 := by nlinarith [show 0 ≤ r by unfold r; positivity]
    linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg (x-r))]
  rw [max_eq_right hx]
  linarith only [mul_nonneg (sq_nonneg r) (sq_nonneg (2*x+r))]

omit [DecidableEq ι] in
theorem max_fourth_bound : topSquare ι ^ 2 ≤ 3*q := by
  classical
  have hh (i : ι) : (∫ x : V, (x i)^4 ∂G) ≤ 3 := by
    rw [coord_integral i (fun z => z^4) (by fun_prop)]
    exact normal_fourth
  have hl (x : V) : top x ^ 4 ≤ ∑ i, (x i)^4 := by
    obtain ⟨i,hi⟩ := top_eq x
    rw [hi]
    exact single_le_sum (f := fun i => (x i)^4) (fun _ _ => by positivity) (mem_univ i)
  have hc := integral_mono top_fourth_int (integrable_finsetSum _ (fun i _ => coord_fourth i)) hl
  rw [integral_finsetSum _ (fun i _ => coord_fourth i)] at hc
  have hu := hc.trans (sum_le_sum (s := univ) (fun i _ => hh i))
  rw [sum_const, card_univ, nsmul_eq_mul] at hu
  have hm : MemLp (fun x : V => top x ^ 2) 2 G := by
    apply (memLp_two_iff_integrable_sq (top_cont.pow 2).aestronglyMeasurable).mpr
    simp only [Pi.pow_apply, ← pow_mul]
    exact top_fourth_int
  have hw : 0 ≤ (∫ x : V, (top x ^ 2-topSquare ι)^2 ∂G) := integral_nonneg (fun _ => sq_nonneg _)
  rw [shift_square hm] at hw
  simp only [← pow_mul, topSquare] at hw
  unfold topSquare
  norm_num at hw
  linarith

omit [DecidableEq ι] in
theorem max_nonneg : 0 ≤ topSquare ι := integral_nonneg fun _ => sq_nonneg _

omit [DecidableEq ι] in
theorem price_square_le : price ι ^ 2 ≤ topSquare ι := by
  have hw : 0 ≤ (∫ x : V, (top x - price ι)^2 ∂G) := integral_nonneg (fun _ => sq_nonneg _)
  rw [shift_square (top_lp (by norm_num))] at hw
  change 0 ≤ topSquare ι - 2*price ι * price ι + price ι ^ 2 at hw
  linarith

def positiveMean (ι : Type*) [Fintype ι] [Nonempty ι] :=
  ∫ x : EuclideanSpace ℝ ι, peakSq x ∂stdGaussian (EuclideanSpace ℝ ι)

omit [DecidableEq ι] in
theorem peakSq_int : Integrable (peakSq (ι := ι)) G := peakSq_lp.integrable (by norm_num)

private theorem negative_cost :
    topSquare ι - positiveMean ι ≤ 1/q := by
  have hq : 0 < q := by positivity
  have he (x : V) : top x ^ 2 - peakSq x ≤ (totalScore x)^2/q^2 := by
    unfold peakSq posSq
    rcases le_total 0 (top x) with h|h
    · rw [max_eq_left h, sub_self]
      positivity
    rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0), sub_zero, le_div_iff₀ (by positivity)]
    have hh : totalScore x ≤ q * top x := by
      simpa only [sum_const, card_univ, nsmul_eq_mul, totalScore] using
        sum_le_sum (s := univ) fun i _ => le_top x i
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hq.le h]
  have hw := integral_mono (top_sq_int.sub peakSq_int) (total_sq_int.div_const (q^2))
    (fun x => he x)
  simp only [Pi.sub_apply] at hw
  rw [integral_sub top_sq_int peakSq_int, integral_div, total_sq] at hw
  exact hw.trans_eq (by field_simp)

theorem max_variance [Nontrivial ι] (hq : 3 ≤ q) :
    topSquare ι * (topSquare ι - price ι ^ 2) ≤ 16 := by
  let a := positiveMean ι
  let b := topSquare ι
  let m := price ι
  have ha : 0 ≤ a := integral_nonneg (fun x => sq_nonneg _)
  have hb : 0 ≤ b := max_nonneg
  have hq' : 0 < q := by positivity
  have h₁ := square_int_of_lp (show MemLp (fun x : V => top x - √a) 2 G from
    (top_lp (p := 2) (by norm_num)).sub (memLp_const _))
  have h₂ := square_int_of_lp (show MemLp (fun x : V => peakSq x - a) 2 G from
    peakSq_lp.sub (memLp_const _))
  have h₃ : Integrable (fun x : V => top x ^ 2-peakSq x) G := top_sq_int.sub peakSq_int
  have hw := integral_mono (h₁.const_mul (2*a))
    ((h₂.const_mul 3).fun_add (h₃.const_mul (6*a))) (fun x => sq_transfer (top x) a ha)
  rw [integral_const_mul, integral_add (h₂.const_mul 3) (h₃.const_mul (6*a)),
    integral_const_mul, integral_const_mul, integral_sub top_sq_int peakSq_int,
    shift_square (top_lp (by norm_num))] at hw
  have hf : (∫ x : V, (peakSq x-a)^2 ∂G) ≤ 8 := peakSq_fluctuation
  change 2*a*(b-2*√a*m+(√a)^2) ≤ 3*_ + 6*a*(b-a) at hw
  have hn : b-a ≤ 1/q := negative_cost
  have hl : a ≤ b := integral_mono peakSq_int top_sq_int (fun _ => posSq_le _)
  have hu : b ≤ q := by
    have hu : b^2 ≤ 3*q := max_fourth_bound
    nlinarith
  have hc : b*(b-a) ≤ 1 := (mul_le_mul_of_nonneg_left hn hb).trans
    (by rw [← mul_div_assoc, mul_one, div_le_iff₀ hq', one_mul]; exact hu)
  change b*(b-m^2) ≤ 16
  nlinarith only [hw, hf, hc, sq_nonneg (b-a), mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg m),
    mul_nonneg ha (sq_nonneg (√a-m))]
