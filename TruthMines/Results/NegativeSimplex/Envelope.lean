module

public import TruthMines.Results.NegativeSimplex.MaximumLaw
public import TruthMines.Results.NegativeSimplex.Scale

/-!
# Pointwise estimates for exponential moments of the Gaussian maximum
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

open Quantization

def size (a x : ℝ) := a*|x-a| + (x-a)^2/2

theorem size_nonneg {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : 0 ≤ size a x := by
  unfold size; positivity

variable {a q : ℝ}

private theorem tail_in_scale (h : Scale a q) {x : ℝ} (hx : 0 ≤ x) (hxa : x ≤ a) :
    exp ((a^2-x^2)/2) ≤ 24*q*(1-Phi x) := by
  have ha := h.pos
  have hu : 0 ≤ 1/a := by positivity
  let c := exp (-(x^2/2)) / 24
  have hc (y : ℝ) (hy : y ∈ Ioc x (x+1/a)) : c ≤ bell y := by
    have hh : y^2/2 ≤ x^2/2 + 3/2 := by
      have h1 := mul_le_mul_of_nonneg_right hxa hu
      rw [mul_one_div a, div_self ha.ne'] at h1
      have h2 : 1/a ≤ 1 := (div_le_one ha).mpr h.one
      nlinarith [pow_le_pow_left₀ (hx.trans hy.1.le) hy.2 2]
    have he : exp (3/2) ≤ 8 := by
      rw [show (3:ℝ)/2 = 1+1/2 by norm_num, exp_add]
      have h' := exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
      norm_num at h'
      have h₁ : exp 1 ≤ 4 := by
        rw [show (1:ℝ) = 1/2+1/2 by norm_num, exp_add]
        nlinarith [exp_pos (1/2)]
      nlinarith [exp_pos (1/2)]
    have h' : exp (-(x^2/2)) ≤ exp (-(y^2/2)) * 8 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left he (exp_pos _).le)
      rw [← exp_add, exp_le_exp]
      linarith
    have h₀ : 1/3 ≤ (√(2*π))⁻¹ := by
      rw [← one_div, one_div_le_one_div (by norm_num) (by positivity)]
      exact sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_four]⟩
    rw [bell_eq]
    unfold c
    nlinarith [mul_le_mul_of_nonneg_right h₀ (exp_pos (-(y^2/2))).le]
  have hl := setIntegral_ge_of_const_le measurableSet_Ioc (by rw [Real.volume_Ioc]; finiteness)
    hc bell_int.integrableOn
  rw [measureReal_def, Real.volume_Ioc, add_sub_cancel_left, ENNReal.toReal_ofReal hu,
    smul_eq_mul] at hl
  have hm := setIntegral_mono_set (s := Ioc x (x+1/a)) (t := Ioi x)
    bell_int.integrableOn (ae_of_all _ fun y => (bell_pos y).le)
    (ae_of_all _ fun _ hy => hy.1)
  rw [Phi_tail] at hm
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hl.trans hm)
    (by have := h.qpos; positivity : 0 ≤ 24*q))
  rw [h.eq, show (a^2-x^2)/2 = a^2/2 + -(x^2/2) by ring, exp_add]
  unfold c
  field_simp

private theorem middle (h : Scale a q) {x : ℝ} (hx : 0 ≤ x) (hxa : x ≤ a) :
    exp (size a x/6) ≤ 3 + 2*q*(1-Phi x) := by
  have he : exp (size a x/6)^2 ≤ exp ((a^2-x^2)/2) := by
    rw [sq, ← exp_add, exp_le_exp, size, abs_of_nonpos (sub_nonpos.mpr hxa)]
    nlinarith
  linarith [sq_nonneg (exp (size a x/6)-6), tail_in_scale h hx hxa]

private theorem left_card (n : ℕ) (hn : 3 ≤ n) :
    (n:ℝ)^2 * (1/2 : ℝ)^(n-1) ≤ 9/4 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hh : (3:ℝ) ≤ k := by exact_mod_cast hk
    have he : k+1-1 = k-1+1 := by omega
    rw [he, pow_succ (1/2 : ℝ), Nat.cast_add, Nat.cast_one, ← mul_assoc, mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (show ((k:ℝ)+1)^2 * (1/2) ≤ (k:ℝ)^2 by nlinarith)
      (by positivity)).trans ih

variable {ι : Type*} [Fintype ι]

def dens (ι : Type*) [Fintype ι] (x : ℝ) := (Fintype.card ι : ℝ) * bell x * others ι x

theorem dens_nonneg (x : ℝ) : 0 ≤ dens ι x :=
  mul_nonneg (mul_nonneg (by positivity) (bell_pos _).le) (others_cell.nonneg _)

local notation "N" => (Fintype.card ι : ℝ)

private theorem negative (h : Scale a N) (hn : 3 ≤ N) {x : ℝ} (hx : x ≤ 0) :
    dens ι x * exp (size a x/6) ≤ 9/4 * bell (x/2) := by
  have h₁ : N * others ι x * exp (a^2/2) ≤ 9/4 := by
    have hb : others ι x ≤ (1/2 : ℝ)^(Fintype.card ι - 1) :=
      pow_le_pow_left₀ (Phi_pos x).le ((Phi_mono hx).trans_eq Phi_zero) _
    have hc : exp (a^2/2) ≤ N := h.eq.symm ▸ le_mul_of_one_le_left (exp_pos _).le h.one
    rw [mul_right_comm]
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) hb
      (others_cell.nonneg _) (by positivity)) ?_
    rw [← sq]
    exact left_card _ (by exact_mod_cast hn)
  have he : bell x * exp (size a x / 6) ≤ bell (x/2) * exp (a^2/2) := by
    rw [bell_eq, bell_eq, mul_assoc, mul_assoc, ← exp_add, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp, size, abs_of_nonpos (show x-a ≤ 0 by linarith [h.pos])]
    nlinarith [sq_nonneg (a+x)]
  unfold dens
  calc
    _ = N * others ι x * (bell x * exp (size a x / 6)) := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left he (mul_nonneg (by positivity)
        (others_cell.nonneg _))).trans ?_
      linarith [mul_le_mul_of_nonneg_right h₁ (bell_pos (x/2)).le]

private theorem positive (h : Scale a N) {x : ℝ} (hx : a ≤ x) :
    dens ι x * exp (size a x/6) ≤ a * exp (-(a/2) * |x-a|) := by
  have ha := h.pos
  have hh : dens ι x ≤ N * exp (-(x^2/2)) := by
    apply (mul_le_of_le_one_right (mul_nonneg (by positivity) (bell_pos x).le)
      (others_cell (ι := ι) |>.le x)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [bell_eq]
    apply mul_le_of_le_one_left (exp_pos _).le
    simpa [bell_eq] using bell_le 0
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
  rw [h.eq, mul_assoc, mul_assoc, ← exp_add, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ ha.le
  rw [exp_le_exp, size, abs_of_nonneg (sub_nonneg.mpr hx)]
  nlinarith [sq_nonneg (x-a)]

theorem envelope_dens (h : Scale a N) (hn : 3 ≤ N) (x : ℝ) :
    dens ι x * exp (size a x/6) ≤
      dens ι x * (3+2*N*(1-Phi x)) + 9/4*bell (x/2) + a * exp (-(a/2) * |x-a|) := by
  have ha := h.pos
  have h₁ : 0 ≤ dens ι x * (3+2*N*(1-Phi x)) :=
    mul_nonneg (dens_nonneg _) (by have := sub_nonneg.mpr (Phi_le x); positivity)
  have := bell_pos (x/2)
  rcases le_total x 0 with hx|hx
  · linarith [negative h hn hx, mul_nonneg ha.le (exp_pos (-(a/2)*|x-a|)).le]
  rcases le_total x a with hxa|hxa
  · exact (mul_le_mul_of_nonneg_left (middle h hx hxa) (dens_nonneg _)).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  exact (positive h hxa).trans (le_add_of_nonneg_left (by positivity))
