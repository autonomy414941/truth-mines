module

public import TruthMines.Core.NumberTheory.Analytic.Waring.LocalSolubility
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniformly positive Waring singular series

The local factor is the limit of the normalized counts. The sharp unit
lifting supplies uniform positive lower bounds at every fixed prime,
and the absolutely convergent Weyl majorant makes the product of all
remaining factors uniformly bounded away from zero.
-/

@[expose] public section

open Finset ArithmeticFunction Filter
open scoped ArithmeticFunction.Moebius Topology

namespace TruthMines.Core.NumberTheory.Analytic

noncomputable def waringRealCoefficient (k s n : ℕ) : ArithmeticFunction ℝ :=
  waringLocalDensity k s n * (μ : ArithmeticFunction ℝ)

private theorem realCoeff_multiplicative (k s n : ℕ) : (waringRealCoefficient k s n).IsMultiplicative :=
  (waringLocalDensity_multiplicative k s n).mul isMultiplicative_moebius.intCast

private theorem ofReal_realCoeff (k s n q : ℕ) :
    (waringRealCoefficient k s n q : ℂ) = waringCoefficient k s n q :=
  (waringCoefficient_eq_moebius k s n q).symm

private theorem summable_norm_realCoeff {k s : ℕ} (hk : 2 ≤ k) (hs : 2^k+1 ≤ s) (n : ℕ) :
    Summable (fun q ↦ ‖waringRealCoefficient k s n q‖) := by
  simpa only [← ofReal_realCoeff, Complex.norm_real] using summable_norm_waringCoefficient hk hs n

/-- The real value of the standard singular series; no alternative
regularization or local model is involved. -/
noncomputable def waringRealSingularSeries (k s n : ℕ) : ℝ := ∑' q, waringRealCoefficient k s n q

theorem waringSingularSeries_real (k s n : ℕ) :
    waringSingularSeries k s n = (waringRealSingularSeries k s n : ℂ) := by
  simp only [waringSingularSeries, waringRealSingularSeries, Complex.ofReal_tsum, ofReal_realCoeff]

private noncomputable def realLocalFactor (k s n p : ℕ) : ℝ :=
  ∑' j : ℕ, waringRealCoefficient k s n (p^j)

private theorem realLocalFactor_pos_uniform {k j : ℕ} (hk : 2 ≤ k) (hj : 2^k ≤ j)
    (p : Nat.Primes) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ realLocalFactor k (j+1) n p := by
  obtain ⟨τ,m,hm,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show k≠0 by omega)
    (p : ℕ) p.2.ne_one
  let γ := waringLiftDepth p τ
  let c : ℝ := 1 / ((p : ℝ)^γ)^j
  have hpR : 0<(p:ℝ) := by exact_mod_cast p.2.pos
  refine ⟨c,by dsimp [c]; positivity,?_⟩
  intro n
  have hf : Summable (fun a : ℕ ↦ waringRealCoefficient k (j+1) n ((p:ℕ)^a)) :=
    (summable_norm_realCoeff hk (Nat.succ_le_succ hj) n).of_norm.comp_injective
    (Nat.pow_right_injective p.2.two_le)
  apply ge_of_tendsto hf.hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop (γ+1)] with l hl
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l≠0 by omega)
  have hγ : γ ≤ h := by omega
  have hpart : ∑ a ∈ range (h+1), waringRealCoefficient k (j+1) n ((p:ℕ)^a) =
      waringLocalDensity k (j+1) n ((p:ℕ)^h) := by
    apply Complex.ofReal_injective
    push_cast
    simp only [ofReal_realCoeff]
    exact waring_local_partial_sum k (j+1) n p.2 h
  rw [hpart]
  exact waringLocalDensity_pos_lower p.2 hk he hm hj hγ n

private theorem realLocalFactor_tail {k s : ℕ} (hk : 2 ≤ k) (hs : 2^k+1 ≤ s) :
    ∃ D a : ℝ, 0 < D ∧ a < -1 ∧ ∀ n (p : Nat.Primes),
      |realLocalFactor k s n p - 1| ≤ D*(p : ℝ)^a := by
  obtain ⟨δ,C,hδ,hC,hbound⟩ := waring_coefficient_majorant k s hk hs
  let a : ℝ := -1-δ-δ
  have ha : a < -1 := by dsimp [a]; linarith
  have h2 : (2:ℝ)^a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let D := C/(1-(2:ℝ)^a)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,a,hD,ha,?_⟩
  intro n p
  have hpR : 0 < (p:ℝ) := by exact_mod_cast p.2.pos
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast p.2.two_le
  let t : ℝ := (p:ℝ)^a
  have ht : 0 < t := by dsimp [t]; positivity
  have htt : t ≤ (2:ℝ)^a :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
  have ht1 : t < 1 := htt.trans_lt h2
  have hsum : Summable (fun a : ℕ ↦ waringRealCoefficient k s n ((p:ℕ)^a)) :=
    (summable_norm_realCoeff hk hs n).of_norm.comp_injective
    (Nat.pow_right_injective p.2.two_le)
  have hone : waringRealCoefficient k s n ((p:ℕ)^0)=1 := by rw [pow_zero,(realCoeff_multiplicative k s n).map_one]
  rw [realLocalFactor, ← hsum.sum_add_tsum_nat_add 1, sum_range_one, hone, add_sub_cancel_left,
    ← Real.norm_eq_abs]
  have hgeo := (hasSum_geometric_of_lt_one ht.le ht1).mul_left (C*t)
  have hsum' : HasSum (fun l : ℕ ↦ C*t^(l+1)) (C*t/(1-t)) := by
    simpa only [pow_succ', mul_assoc, div_eq_mul_inv] using hgeo
  have hbound' : ‖∑' l : ℕ, waringRealCoefficient k s n ((p:ℕ)^(l+1))‖ ≤ C*t/(1-t) := by
    apply tsum_of_norm_bounded hsum'
    intro l
    rw [← Complex.norm_real, ofReal_realCoeff]
    refine (hbound n _).trans_eq ?_
    change C * (((p:ℕ)^(l+1) : ℕ):ℝ)^a = C*t^(l+1)
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul hpR.le, mul_comm (((l+1 : ℕ):ℝ)) a, Real.rpow_mul_natCast hpR.le]
  calc
    _ ≤ C*t/(1-t) := hbound'
    _ ≤ C*t/(1-(2:ℝ)^a) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    _ = _ := by dsimp [D,t]; ring

private theorem one_sub_sum_le_prod_one_sub {ι : Type*} (e : ι → ℝ) (he : ∀ i, 0 ≤ e i)
    (t : Finset ι) (ht : ∑ i ∈ t, e i ≤ 1) :
    1 - ∑ i ∈ t, e i ≤ ∏ i ∈ t, (1-e i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [sum_insert ha] at ht ⊢
    rw [prod_insert ha]
    have he0 := he a
    have hnon := sum_nonneg (fun i _ ↦ he i : ∀ i ∈ t, 0 ≤ e i)
    have he1 : e a ≤ 1 := by linarith
    have ht1 : ∑ i ∈ t,e i ≤ 1 := by linarith
    calc
      _ ≤ (1-e a)*(1-∑ i ∈ t,e i) := by nlinarith [mul_nonneg he0 hnon]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih ht1) (by linarith)

/-- Uniform positive lower bound for the complete singular series,
independent of the integer represented. -/
theorem waring_singular_series_uniform_positive {k s : ℕ} (hk : 2 ≤ k) (hs : 2^k+1 ≤ s) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ waringRealSingularSeries k s n := by
  classical
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ((Nat.succ_pos (2^k)).trans_le hs).ne'
  have hj : 2^k ≤ j := by omega
  choose c hc hlow using fun p : Nat.Primes ↦ realLocalFactor_pos_uniform hk hj p
  obtain ⟨D,a,hD,ha,herr⟩ := realLocalFactor_tail hk hs
  let e : Nat.Primes → ℝ := fun p ↦ D*(p:ℝ)^a
  have he : ∀ p, 0 ≤ e p := fun _ ↦ by dsimp [e]; positivity
  have hsum : Summable e :=
    ((Real.summable_nat_rpow.mpr ha).mul_left D).comp_injective Subtype.val_injective
  obtain ⟨F,hF⟩ := ((tendsto_order.1 hsum.hasSum).1 _ (show (∑' p,e p)-1/2 < ∑' p,e p by linarith)).exists
  let C := (∏ p ∈ F, c p)/2
  have hC : 0 < C := div_pos (prod_pos fun p _ ↦ hc p) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro n
  have hProd : HasProd (fun p : Nat.Primes ↦ realLocalFactor k (j+1) n p)
      (waringRealSingularSeries k (j+1) n) := by
    simpa only [realLocalFactor,waringRealSingularSeries] using
      (realCoeff_multiplicative k (j+1) n).eulerProduct_hasProd (summable_norm_realCoeff hk hs n)
  apply ge_of_tendsto hProd
  filter_upwards [eventually_ge_atTop F] with t ht
  have hsumT : ∑ p ∈ t\F,e p ≤ 1/2 := by
    have h := hsum.sum_le_tsum t (fun p _ ↦ he p)
    rw [← sum_sdiff ht] at h
    linarith
  have hpT : 1/2 ≤ ∏ p ∈ t\F, realLocalFactor k (j+1) n p := by
    calc
      _ ≤ 1-∑ p ∈ t\F,e p := by linarith
      _ ≤ ∏ p ∈ t\F,(1-e p) := one_sub_sum_le_prod_one_sub e he _
        (hsumT.trans (by norm_num))
      _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p _ ↦ ?_)
        · have hpE := single_le_sum (fun p _ ↦ he p) hp
          linarith
        · have hh := (abs_le.mp (herr n p)).1
          dsimp [e] at *
          linarith
  rw [← prod_sdiff ht]
  have hpF : (∏ p ∈ F,c p) ≤ ∏ p ∈ F, realLocalFactor k (j+1) n p :=
    Finset.prod_le_prod₀ (fun p _ ↦ (hc p).le) (fun p _ ↦ hlow p n)
  dsimp [C]
  have hprod := mul_le_mul hpT hpF (prod_nonneg (fun p _ ↦ (hc p).le))
    ((by norm_num : (0:ℝ)≤1/2).trans hpT)
  linarith


/-- The complete singular series is uniformly bounded above and away
from zero over every target n. -/
theorem waring_singular_series_uniform_bounds {k s : ℕ} (hk : 2 ≤ k) (hs : 2^k+1 ≤ s) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n,
      c ≤ waringRealSingularSeries k s n ∧ waringRealSingularSeries k s n ≤ C := by
  obtain ⟨c,hc,hlow⟩ := waring_singular_series_uniform_positive hk hs
  obtain ⟨δ,B,hδ,hB,hbound⟩ := waring_singular_series_truncation hk hs
  refine ⟨c,2*B,hc,by positivity,fun n ↦ ⟨hlow n,?_⟩⟩
  obtain ⟨h1,h2⟩ := hbound n 1 (by norm_num)
  have hh : ‖waringSingularSeries k s n‖ ≤ 2*B := by
    let S := ∑ q ∈ Ioc 0 1, waringCoefficient k s n q
    have h := norm_add_le (waringSingularSeries k s n-S) S
    rw [sub_add_cancel] at h
    have hs1 : ‖waringSingularSeries k s n-S‖ ≤ B := by
      simpa [S] using h1
    linarith
  rw [waringSingularSeries_real,Complex.norm_real,Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans hh

end TruthMines.Core.NumberTheory.Analytic
