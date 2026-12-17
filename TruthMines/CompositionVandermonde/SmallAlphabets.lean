module

public import TruthMines.CompositionVandermonde.Rates
public import TruthMines.Sandglass.Log
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Certified small-alphabet Vandermonde rate bounds for compositional B–MAC codes
-/

@[expose] public section

noncomputable section

namespace TruthMines.CompositionVandermonde

open Finset Function Real
open scoped Classical

open TruthMines.Composition TruthMines.Sandglass.Grid

/-- Pure structural `ℕ` range sum for fast kernel evaluation without `Finset`/`Multiset` overhead. -/
def sumRange : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

private theorem sumRange_eq_sum (n : ℕ) (f : ℕ → ℕ) :
    sumRange n f = ∑ t ∈ range n, f t := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange, ih, sum_range_succ]

/-- Recursive dynamic program for `(ties q k).card = ∑_{u₁ + ⋯ + u_q = k} (k! / (u₁! ⋯ u_q!))²`. -/
def tiesCardDP : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | q + 1, k => sumRange (k + 1) (fun t ↦ (k.choose t) ^ 2 * tiesCardDP q (k - t))

private theorem collision_sum_nat (q k : ℕ) :
    (ties q k).card = ∑ u ∈ histograms q k, (fiber k u).card ^ 2 := by
  exact_mod_cast collision_sum q k

theorem ties_card_eq_dp (q k : ℕ) : (ties q k).card = tiesCardDP q k := by
  induction q generalizing k with
  | zero =>
    cases k with
    | zero => exact ties_zero 0
    | succ k =>
      have hempty : IsEmpty (EvenSums.Tuple (k + 1) (Fin 0)) :=
        ⟨fun v ↦ (v (true, 0)).elim0⟩
      simp [ties, tiesCardDP]
  | succ q ih =>
    rw [collision_sum_nat, tiesCardDP, sumRange_eq_sum]
    let S := (range (k + 1)).sigma (fun t ↦ histograms q (k - t))
    have hbij :
        (∑ p ∈ S, (k.choose p.1) ^ 2 * (fiber (k - p.1) p.2).card ^ 2) =
          ∑ u ∈ histograms (q + 1) k, (fiber k u).card ^ 2 := by
      refine sum_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
      · intro ⟨t, v⟩ hp
        simp only [S, mem_sigma, mem_range_succ_iff, mem_histograms] at hp ⊢
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hp.2]
        omega
      · intro ⟨t₁, v₁⟩ _ ⟨t₂, v₂⟩ _ heq
        have ht : t₁ = t₂ := by
          simpa using congrFun heq 0
        subst ht
        congr 1
        funext j
        simpa using congrFun heq j.succ
      · intro u hu
        rw [mem_histograms] at hu
        have hsplit : u 0 + ∑ j : Fin q, Fin.tail u j = k := by
          simpa [Fin.tail, Fin.sum_univ_succ] using hu
        refine ⟨⟨u 0, Fin.tail u⟩, ?_, Fin.cons_self_tail u⟩
        simp only [S, mem_sigma, mem_range_succ_iff, mem_histograms]
        exact ⟨by omega, by omega⟩
      · intro ⟨t, v⟩ hp
        simp only [S, mem_sigma, mem_range_succ_iff, mem_histograms] at hp
        have htot : ∑ j : Fin (q + 1), Fin.cons t v j = k := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, hp.2]
          omega
        have hf1 := fiber_size (Fin.cons t v) htot
        have hf2 := fiber_size v hp.2
        have hprod : (∏ j : Fin (q + 1), (Fin.cons (α := fun _ ↦ ℕ) t v j).factorial) =
            t.factorial * ∏ j : Fin q, (v j).factorial := by
          rw [Fin.prod_univ_succ]
          simp
        have hchoose := (Nat.choose_mul_factorial_mul_factorial hp.1).symm
        have hmul_eq :
            (fiber k (Fin.cons t v)).card *
                (t.factorial * ∏ j : Fin q, (v j).factorial) =
              (k.choose t * (fiber (k - t) v).card) *
                (t.factorial * ∏ j : Fin q, (v j).factorial) := by
          calc
            (fiber k (Fin.cons t v)).card *
                (t.factorial * ∏ j : Fin q, (v j).factorial)
              = k.factorial := by rwa [← hprod]
            _ = k.choose t * t.factorial * (k - t).factorial := hchoose
            _ = k.choose t * t.factorial *
                  ((fiber (k - t) v).card * ∏ j : Fin q, (v j).factorial) := by
                rw [← hf2]
            _ = _ := by ring
        have hpos : 0 < t.factorial * ∏ j : Fin q, (v j).factorial :=
          Nat.mul_pos (Nat.factorial_pos t) (prod_pos (fun _ _ ↦ Nat.factorial_pos _))
        have hcard := (Nat.mul_right_cancel hpos hmul_eq).symm
        dsimp
        rw [← hcard, mul_pow]
    rw [← hbij, sum_sigma]
    apply sum_congr rfl
    intro t _
    dsimp
    rw [← mul_sum, ← collision_sum_nat, ih]

private theorem inverseChance_eq_dp (q k : ℕ) :
    inverseChance q k = (q : ℝ) ^ (2 * k) / (tiesCardDP q k : ℝ) := by
  unfold inverseChance
  rw [ties_card_eq_dp]

private theorem ternary_inverseChance_vals :
    inverseChance 3 1 = 3 ∧
      inverseChance 3 2 = 27 / 5 ∧
      inverseChance 3 3 = 243 / 31 ∧
      inverseChance 3 4 = 729 / 71 ∧
      inverseChance 3 5 = 6561 / 517 ∧
      inverseChance 3 7 = 177147 / 10105 ∧
      inverseChance 3 20 = 1350851717672992089 / 27584004819222121 ∧
      inverseChance 3 23 = 36472996377170786403 / 648667646118663359 := by
  have h1 : tiesCardDP 3 1 = 3 := by decide +kernel
  have h2 : tiesCardDP 3 2 = 15 := by decide +kernel
  have h3 : tiesCardDP 3 3 = 93 := by decide +kernel
  have h4 : tiesCardDP 3 4 = 639 := by decide +kernel
  have h5 : tiesCardDP 3 5 = 4653 := by decide +kernel
  have h7 : tiesCardDP 3 7 = 272835 := by decide +kernel
  have h20 : tiesCardDP 3 20 = 248256043372999089 := by decide +kernel
  have h23 : tiesCardDP 3 23 = 157626238006835196237 := by decide +kernel
  simp only [inverseChance_eq_dp, h1, h2, h3, h4, h5, h7, h20, h23]
  norm_num

private theorem quaternary_inverseChance_vals :
    inverseChance 4 2 = 64 / 7 ∧
      inverseChance 4 4 = 16384 / 679 ∧
      inverseChance 4 6 = 262144 / 6049 := by
  have h2 : tiesCardDP 4 2 = 28 := by decide +kernel
  have h4 : tiesCardDP 4 4 = 2716 := by decide +kernel
  have h6 : tiesCardDP 4 6 = 387136 := by decide +kernel
  simp only [inverseChance_eq_dp, h2, h4, h6]
  norm_num

private theorem even_bound_lt {q s m : ℕ} {Is Im Ism Den Sub r : ℝ}
    {xIs xIm xDen xSub : ℕ}
    (hIs_eq : inverseChance q s = Is) (hIm_eq : inverseChance q m = Im)
    (hIsm_eq : inverseChance q (s + m) = Ism)
    (hIs0 : 1 ≤ Is) (hIm0 : 1 ≤ Im) (hIsm0 : 0 < Ism)
    (hDen_rel : Den = Is * Im ^ 2 / Ism) (hSub_rel : Sub = Ism / Im)
    (huIs : log Is ≤ val xIs) (huIm : log Im ≤ val xIm)
    (hlDen : val xDen ≤ log Den) (huSub : log Sub ≤ val xSub)
    (hxDen_pos : 0 < val xDen) (hs_pos : (0 : ℝ) < s)
    (hnum1 : val xIs * val xIm < (s : ℝ) * val xDen * r)
    (hnum2 : val xSub < (s : ℝ) * r) :
    compEvenBound q s m < r := by
  have hIs_pos : 0 < Is := zero_lt_one.trans_le hIs0
  have hIm_pos : 0 < Im := zero_lt_one.trans_le hIm0
  have hden_eq : log Is + 2 * log Im - log Ism = log Den := by
    rw [hDen_rel, log_div (mul_pos hIs_pos (pow_pos hIm_pos 2)).ne' hIsm0.ne',
      log_mul hIs_pos.ne' (pow_pos hIm_pos 2).ne', log_pow]
    push_cast
    ring
  have hsub_eq : log Ism - log Im = log Sub := by
    rw [hSub_rel, log_div hIsm0.ne' hIm_pos.ne']
  unfold compEvenBound
  rw [hIs_eq, hIm_eq, hIsm_eq, hden_eq, hsub_eq]
  apply max_lt
  · have hlden_pos : 0 < log Den := hxDen_pos.trans_le hlDen
    rw [div_lt_iff₀ (mul_pos hs_pos hlden_pos)]
    have hprod_le : log Is * log Im ≤ val xIs * val xIm :=
      mul_le_mul huIs huIm (log_nonneg hIm0) ((log_nonneg hIs0).trans huIs)
    have hr_pos : 0 < r := by
      have : 0 ≤ val xIs * val xIm :=
        mul_nonneg ((log_nonneg hIs0).trans huIs) ((log_nonneg hIm0).trans huIm)
      exact pos_of_mul_pos_right (this.trans_lt hnum1) (mul_nonneg hs_pos.le hxDen_pos.le)
    calc
      log Is * log Im ≤ val xIs * val xIm := hprod_le
      _ < (s : ℝ) * val xDen * r := hnum1
      _ ≤ (s : ℝ) * log Den * r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlDen hs_pos.le) hr_pos.le
      _ = r * ((s : ℝ) * log Den) := by ring
  · rw [div_lt_iff₀ hs_pos]
    linarith

private theorem odd_bound_lt {q s m : ℕ} {Is Im Ism Rat Sub r : ℝ}
    {xIs xIm yIm xRat xSub : ℕ}
    (hIs_eq : inverseChance q s = Is) (hIm_eq : inverseChance q m = Im)
    (hIsm_eq : inverseChance q (s + m) = Ism)
    (hIs0 : 1 ≤ Is) (hIm0 : 1 ≤ Im) (hIsm0 : 0 < Ism)
    (hRat_rel : Rat = Ism / Is) (hSub_rel : Sub = Ism / Im)
    (huIs : log Is ≤ val xIs) (huIm : log Im ≤ val xIm)
    (hlIm : val yIm ≤ log Im) (huRat : log Rat ≤ val xRat) (huSub : log Sub ≤ val xSub)
    (hs1 : (1 : ℝ) ≤ s)
    (hD_pos : 0 < (2 * (s : ℝ) - 1) * val yIm - ((s : ℝ) - 1) * val xRat)
    (hnum1 : val xIs * val xIm <
      ((2 * (s : ℝ) - 1) * val yIm - ((s : ℝ) - 1) * val xRat) * r)
    (hnum2 : val xSub < (s : ℝ) * r) :
    compOddBound q s m < r := by
  have hIs_pos : 0 < Is := zero_lt_one.trans_le hIs0
  have hIm_pos : 0 < Im := zero_lt_one.trans_le hIm0
  have hs_pos : (0 : ℝ) < s := zero_lt_one.trans_le hs1
  have hrat_eq : log Ism - log Is = log Rat := by
    rw [hRat_rel, log_div hIsm0.ne' hIs_pos.ne']
  have hsub_eq : log Ism - log Im = log Sub := by
    rw [hSub_rel, log_div hIsm0.ne' hIm_pos.ne']
  have hden_eq : ((s : ℝ) - 1) * log Is + (2 * (s : ℝ) - 1) * log Im -
      ((s : ℝ) - 1) * log Ism =
      (2 * (s : ℝ) - 1) * log Im - ((s : ℝ) - 1) * log Rat := by
    rw [← hrat_eq]
    ring
  unfold compOddBound
  rw [hIs_eq, hIm_eq, hIsm_eq, hden_eq, hsub_eq]
  apply max_lt
  · have hD_le : (2 * (s : ℝ) - 1) * val yIm - ((s : ℝ) - 1) * val xRat ≤
        (2 * (s : ℝ) - 1) * log Im - ((s : ℝ) - 1) * log Rat := by
      have h1 : (2 * (s : ℝ) - 1) * val yIm ≤ (2 * (s : ℝ) - 1) * log Im :=
        mul_le_mul_of_nonneg_left hlIm (by linarith)
      have h2 : ((s : ℝ) - 1) * log Rat ≤ ((s : ℝ) - 1) * val xRat :=
        mul_le_mul_of_nonneg_left huRat (by linarith)
      linarith
    rw [div_lt_iff₀ (hD_pos.trans_le hD_le)]
    have hprod_le : log Is * log Im ≤ val xIs * val xIm :=
      mul_le_mul huIs huIm (log_nonneg hIm0) ((log_nonneg hIs0).trans huIs)
    have hr_pos : 0 < r := by
      have : 0 ≤ val xIs * val xIm :=
        mul_nonneg ((log_nonneg hIs0).trans huIs) ((log_nonneg hIm0).trans huIm)
      exact pos_of_mul_pos_right (this.trans_lt hnum1) hD_pos.le
    calc
      log Is * log Im ≤ val xIs * val xIm := hprod_le
      _ < ((2 * (s : ℝ) - 1) * val yIm - ((s : ℝ) - 1) * val xRat) * r := hnum1
      _ ≤ ((2 * (s : ℝ) - 1) * log Im - ((s : ℝ) - 1) * log Rat) * r :=
          mul_le_mul_of_nonneg_right hD_le hr_pos.le
      _ = r * ((2 * (s : ℝ) - 1) * log Im - ((s : ℝ) - 1) * log Rat) := by ring
  · rw [div_lt_iff₀ hs_pos]
    linarith

/-- Ternary 4-separable B–MAC codes have asymptotic rate at most `0.507715` nats
(improving `0.508442` nats from the Gaussian suffix and `0.620281` nats from entropy). -/
theorem ternary_four_rate :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Column 3 n),
      Separates 4 f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * 0.507715) := by
  rcases ternary_inverseChance_vals with ⟨h1, h2, h3, _, _, _, _, _⟩
  have huIs := log_upper (n := 27) (d := 5) (x := 1686398954) (by decide +kernel)
  have huIm := log_upper (n := 3) (d := 1) (x := 1098612289) (by decide +kernel)
  have hlDen := log_lower (n := 31) (d := 5) (x := 1824549291) (by decide +kernel)
  have huSub := log_upper (n := 81) (d := 31) (x := 960461951) (by decide +kernel)
  norm_num at huIm
  refine even_compositional_vandermonde_rate (s := 2) (m := 1) (by decide) (by decide) (by decide)
    (even_bound_lt h2 h1 h3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) huIs huIm hlDen huSub
      (by norm_num [Sandglass.Grid.val, Sandglass.Grid.scale]) (by norm_num)
      (by norm_num [Sandglass.Grid.val, Sandglass.Grid.scale])
      (by norm_num [Sandglass.Grid.val, Sandglass.Grid.scale]))

/-- Ternary 10-separable B–MAC codes have asymptotic rate at most `0.281005` nats
(improving `0.294146` nats from the Gaussian suffix and `0.346675` nats from entropy). -/
theorem ternary_ten_rate :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Column 3 n),
      Separates 10 f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * 0.281005) := by
  rcases ternary_inverseChance_vals with ⟨_, h2, _, _, h5, h7, _, _⟩
  have huIs := log_upper (n := 6561) (d := 517) (x := 2540855435) (by decide +kernel)
  have huIm := log_upper (n := 27) (d := 5) (x := 1686398954) (by decide +kernel)
  have hlDen := log_lower (n := 1161) (d := 55) (x := 3049703796) (by decide +kernel)
  have huSub := log_upper (n := 6561) (d := 2021) (x := 1177550592) (by decide +kernel)
  refine even_compositional_vandermonde_rate (s := 5) (m := 2) (by decide) (by decide) (by decide)
    (even_bound_lt h5 h2 h7 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) huIs huIm hlDen huSub
      (by norm_num [Sandglass.Grid.val, Sandglass.Grid.scale]) (by norm_num)
      (by norm_num [Sandglass.Grid.val, Sandglass.Grid.scale])
      (by norm_num [Sandglass.Grid.val, Sandglass.Grid.scale]))

/-- Ternary 40-separable B–MAC codes have asymptotic rate at most `0.100659` nats
(improving `0.108236` nats from the Gaussian suffix and `0.121858` nats from entropy). -/
theorem ternary_forty_rate :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Column 3 n),
      Separates 40 f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * 0.100659) := by
  rcases ternary_inverseChance_vals with ⟨_, _, h3, _, _, _, h20, h23⟩
  have huIs := log_upper (n := 1350851717672992089) (d := 27584004819222121)
    (x := 3891254506) (by decide +kernel)
  have huIm := log_upper (n := 243) (d := 31) (x := 2059074239) (by decide +kernel)
  have hlDen := log_lower (n := 1418636142061516766133) (d := 26508228631272458281)
    (x := 3979996026) (by decide +kernel)
  have huSub := log_upper (n := 4652933694206972751) (d := 648667646118663359)
    (x := 1970332718) (by decide +kernel)
  refine even_compositional_vandermonde_rate (s := 20) (m := 3) (by decide) (by decide) (by decide)
    (even_bound_lt h20 h3 h23 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) huIs huIm hlDen huSub
      (by norm_num [Sandglass.Grid.val, Sandglass.Grid.scale]) (by norm_num)
      (by norm_num [Sandglass.Grid.val, Sandglass.Grid.scale])
      (by norm_num [Sandglass.Grid.val, Sandglass.Grid.scale]))

/-- Quaternary 8-separable B–MAC codes have asymptotic rate at most `0.458605` nats
(improving `0.470467` nats from the Gaussian suffix and `0.561682` nats from entropy). -/
theorem quaternary_eight_rate :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Column 4 n),
      Separates 8 f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * 0.458605) := by
  rcases quaternary_inverseChance_vals with ⟨h2, h4, h6⟩
  have huIs := log_upper (n := 16384) (d := 679) (x := 3183439401) (by decide +kernel)
  have huIm := log_upper (n := 64) (d := 7) (x := 2212972935) (by decide +kernel)
  have hlDen := log_lower (n := 1548544) (d := 33271) (x := 3840384266) (by decide +kernel)
  have huSub := log_upper (n := 28672) (d := 6049) (x := 1556028068) (by decide +kernel)
  refine even_compositional_vandermonde_rate (s := 4) (m := 2) (by decide) (by decide) (by decide)
    (even_bound_lt h4 h2 h6 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) huIs huIm hlDen huSub
      (by norm_num [Sandglass.Grid.val, Sandglass.Grid.scale]) (by norm_num)
      (by norm_num [Sandglass.Grid.val, Sandglass.Grid.scale])
      (by norm_num [Sandglass.Grid.val, Sandglass.Grid.scale]))

/-- Odd-order ternary 3-separable B–MAC codes have asymptotic rate at most `0.633801` nats
(versus `0.721883` nats from the multinomial entropy benchmark). -/
theorem ternary_three_rate :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Column 3 n),
      Separates 3 f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * 0.633801) := by
  rcases ternary_inverseChance_vals with ⟨h1, h2, h3, _, _, _, _, _⟩
  have huIs := log_upper (n := 27) (d := 5) (x := 1686398954) (by decide +kernel)
  have huIm := log_upper (n := 3) (d := 1) (x := 1098612289) (by decide +kernel)
  have hlIm := log_lower (n := 3) (d := 1) (x := 1098612288) (by decide +kernel)
  have huRat := log_upper (n := 45) (d := 31) (x := 372675286) (by decide +kernel)
  have huSub := log_upper (n := 81) (d := 31) (x := 960461951) (by decide +kernel)
  norm_num at huIm hlIm
  refine odd_compositional_vandermonde_rate (s := 2) (m := 1) (by decide) (by decide) (by decide)
    (odd_bound_lt h2 h1 h3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) huIs huIm hlIm huRat huSub
      (by norm_num) (by norm_num [Sandglass.Grid.val, Sandglass.Grid.scale])
      (by norm_num [Sandglass.Grid.val, Sandglass.Grid.scale])
      (by norm_num [Sandglass.Grid.val, Sandglass.Grid.scale]))

/-- Odd-order ternary 5-separable B–MAC codes have asymptotic rate at most `0.456699` nats
(versus `0.531841` nats from the multinomial entropy benchmark). -/
theorem ternary_five_rate :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Column 3 n),
      Separates 5 f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * 0.456699) := by
  rcases ternary_inverseChance_vals with ⟨h1, _, h3, h4, _, _, _, _⟩
  have huIs := log_upper (n := 243) (d := 31) (x := 2059074239) (by decide +kernel)
  have huIm := log_upper (n := 3) (d := 1) (x := 1098612289) (by decide +kernel)
  have hlIm := log_lower (n := 3) (d := 1) (x := 1098612288) (by decide +kernel)
  have huRat := log_upper (n := 93) (d := 71) (x := 269919617) (by decide +kernel)
  have huSub := log_upper (n := 243) (d := 71) (x := 1230381567) (by decide +kernel)
  norm_num at huIm hlIm
  refine odd_compositional_vandermonde_rate (s := 3) (m := 1) (by decide) (by decide) (by decide)
    (odd_bound_lt h3 h1 h4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) huIs huIm hlIm huRat huSub
      (by norm_num) (by norm_num [Sandglass.Grid.val, Sandglass.Grid.scale])
      (by norm_num [Sandglass.Grid.val, Sandglass.Grid.scale])
      (by norm_num [Sandglass.Grid.val, Sandglass.Grid.scale]))

private def tiesRow : ℕ → ℕ → List ℕ
  | 0, K => (List.range (K + 1)).map (tiesCardDP 0)
  | q + 1, K =>
      let prev := tiesRow q K
      (List.range (K + 1)).map fun k ↦
        sumRange (k + 1) fun t ↦ (k.choose t) ^ 2 * (prev[k - t]?.getD 0)

private theorem sumRange_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ t < n, f t = g t) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange, sumRange, ih (fun t ht ↦ h t (Nat.lt_succ_of_lt ht)), h n (Nat.lt_succ_self n)]

private theorem tiesRow_eq (q K : ℕ) : tiesRow q K = (List.range (K + 1)).map (tiesCardDP q) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [tiesRow, ih, List.map_inj_left, List.mem_range]
    intro k hk
    rw [tiesCardDP]
    apply sumRange_congr
    intro t ht
    have hkt : k - t < K + 1 := by omega
    simp [List.getElem?_range hkt]

private theorem tiesCardDP_eq_tiesRow (q K k : ℕ) (hk : k ≤ K) :
    tiesCardDP q k = (tiesRow q K)[k]?.getD 0 := by
  have hk' : k < K + 1 := by omega
  simp [tiesRow_eq, List.getElem?_range hk']

private theorem octal_inverseChance_vals :
    inverseChance 8 3 = 8192 / 79 ∧
      inverseChance 8 8 = 35184372088832 / 13298986863 ∧
      inverseChance 8 11 = 72057594037927936 / 8989690577865 := by
  have h3' : (tiesRow 8 11)[3]?.getD 0 = 2528 := by decide +kernel
  have h8' : (tiesRow 8 11)[8]?.getD 0 = 106391894904 := by decide +kernel
  have h11' : (tiesRow 8 11)[11]?.getD 0 = 9205443151733760 := by decide +kernel
  have h3 : tiesCardDP 8 3 = 2528 := (tiesCardDP_eq_tiesRow 8 11 3 (by decide)).trans h3'
  have h8 : tiesCardDP 8 8 = 106391894904 :=
    (tiesCardDP_eq_tiesRow 8 11 8 (by decide)).trans h8'
  have h11 : tiesCardDP 8 11 = 9205443151733760 :=
    (tiesCardDP_eq_tiesRow 8 11 11 (by decide)).trans h11'
  simp only [inverseChance_eq_dp, h3, h8, h11]
  norm_num

/-- Octal 16-separable B–MAC codes have asymptotic rate at most `0.559333` nats
(improving `0.580745` nats from the Gaussian suffix and `0.686084` nats from entropy). -/
theorem octal_sixteen_rate :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Column 8 n),
      Separates 16 f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * 0.559333) := by
  rcases octal_inverseChance_vals with ⟨h3, h8, h11⟩
  have huIs := log_upper (n := 35184372088832) (d := 13298986863)
    (x := 7880669432) (by decide +kernel)
  have huIm := log_upper (n := 8192) (d := 79) (x := 4641465495) (by decide +kernel)
  have hlDen := log_lower (n := 98191393618493440) (d := 27666325670661)
    (x := 8174457854) (by decide +kernel)
  have huSub := log_upper (n := 694891348754432) (d := 8989690577865)
    (x := 4347677072) (by decide +kernel)
  refine even_compositional_vandermonde_rate (s := 8) (m := 3) (by decide) (by decide) (by decide)
    (even_bound_lt h8 h3 h11 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) huIs huIm hlDen huSub
      (by norm_num [Sandglass.Grid.val, Sandglass.Grid.scale]) (by norm_num)
      (by norm_num [Sandglass.Grid.val, Sandglass.Grid.scale])
      (by norm_num [Sandglass.Grid.val, Sandglass.Grid.scale]))

private theorem hex_inverseChance_vals :
    inverseChance 16 6 = 4398046511104 / 116542279 ∧
      inverseChance 16 16 =
        21267647932558653966460912964485513216 / 484562871655051145243496307711 ∧
      inverseChance 16 22 =
        187072209578355573530071658587684226515959365500928 /
          382187589685141366539315414856989722624153 := by
  have h6' : (tiesRow 16 22)[6]?.getD 0 = 7458705856 := by decide +kernel
  have h16' : (tiesRow 16 22)[16]?.getD 0 = 7753005946480818323895940923376 := by decide +kernel
  have h22' : (tiesRow 16 22)[22]?.getD 0 =
      195680045918792379668129492406778737983566336 := by decide +kernel
  have h6 : tiesCardDP 16 6 = 7458705856 := (tiesCardDP_eq_tiesRow 16 22 6 (by decide)).trans h6'
  have h16 : tiesCardDP 16 16 = 7753005946480818323895940923376 :=
    (tiesCardDP_eq_tiesRow 16 22 16 (by decide)).trans h16'
  have h22 : tiesCardDP 16 22 = 195680045918792379668129492406778737983566336 :=
    (tiesCardDP_eq_tiesRow 16 22 22 (by decide)).trans h22'
  simp only [inverseChance_eq_dp, h6, h16, h22]
  norm_num

/-- Hexadecimal 32-separable B–MAC codes have asymptotic rate at most `0.620965` nats
(improving `0.646505` nats from the Gaussian suffix and `0.758600` nats from entropy). -/
theorem hex_thirtytwo_rate :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Column 16 n),
      Separates 32 f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * 0.620965) := by
  rcases hex_inverseChance_vals with ⟨h6, h16, h22⟩
  have huIs := log_upper (n := 21267647932558653966460912964485513216)
    (d := 484562871655051145243496307711) (x := 17597205691) (by decide +kernel)
  have huIm := log_upper (n := 4398046511104) (d := 116542279)
    (x := 10538416909) (by decide +kernel)
  have hlDen := log_lower (n := 840439397700991542488631503380195008347570398566547456)
    (d := 6581382733223721834558694146813320230784527951)
    (x := 18665190540) (by decide +kernel)
  have huSub := log_upper (n := 4957160318060047668847488722603575545354518528)
    (d := 382187589685141366539315414856989722624153)
    (x := 9470432058) (by decide +kernel)
  refine even_compositional_vandermonde_rate (s := 16) (m := 6) (by decide) (by decide) (by decide)
    (even_bound_lt h16 h6 h22 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) huIs huIm hlDen huSub
      (by norm_num [Sandglass.Grid.val, Sandglass.Grid.scale]) (by norm_num)
      (by norm_num [Sandglass.Grid.val, Sandglass.Grid.scale])
      (by norm_num [Sandglass.Grid.val, Sandglass.Grid.scale]))

end TruthMines.CompositionVandermonde
