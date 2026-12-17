module

public import TruthMines.VandermondeSums.Moments
public import TruthMines.EvenSums.Finite
public import TruthMines.OddSums.Packing
public import TruthMines.BinarySidon.Typical

/-!
# Closed-form multi-band Vandermonde rate bounds for even and odd subset-sum designs
-/

@[expose] public section

noncomputable section

namespace TruthMines.VandermondeSums

open Finset Function Real Filter
open scoped Classical

open EvenSums OddSums

theorem base_zero : base 0 = 1 := by
  simp [base]

/-- Exact multiplicative step for `base k = 2^(2k) / choose(2k, k)`. -/
theorem base_succ (k : ℕ) :
    base (k + 1) = base k * ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1)) := by
  have hpas : (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1).choose (k + 1) := by
    have hsymm : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
      have hs0 := Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 1)
      rw [show 2 * k + 1 - (k + 1) = k by omega] at hs0
      exact hs0
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ', hsymm]
    omega
  have hmul : (2 * (k + 1)).choose (k + 1) * (k + 1) =
      2 * (2 * k + 1) * (2 * k).choose k := by
    have hs := Nat.add_one_mul_choose_eq (2 * k) k
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, hpas]
    linarith
  have hmulR : (((2 * (k + 1)).choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) =
      2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
    exact_mod_cast hmul
  have hc1 : (((2 * k).choose k : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hc2 : (((2 * (k + 1)).choose (k + 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  unfold base
  have heq : 2 * (k + 1) = 2 * k + 2 := by omega
  have hpow : (2 : ℝ) ^ (2 * (k + 1)) = (2 : ℝ) ^ (2 * k) * 2 ^ 2 := by
    rw [heq, pow_add]
  rw [hpow, div_mul_div_comm, div_eq_div_iff hc2 (mul_ne_zero hc1 h2k1)]
  apply mul_right_cancel₀ hk1
  calc
    (2 : ℝ) ^ (2 * k) * 2 ^ 2 * (((2 * k).choose k : ℝ) * (2 * (k : ℝ) + 1)) * ((k : ℝ) + 1)
      = (2 : ℝ) ^ (2 * k) * (2 * (k : ℝ) + 2) *
          (2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ)) := by ring
    _ = (2 : ℝ) ^ (2 * k) * (2 * (k : ℝ) + 2) *
          (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k : ℝ) + 1)) := by rw [← hmulR]
    _ = (2 : ℝ) ^ (2 * k) * (2 * (k : ℝ) + 2) *
          ((2 * (k + 1)).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by ring

theorem base_one : base 1 = 2 := by
  have h := base_succ 0
  rw [base_zero] at h
  norm_num at h
  exact h

theorem base_lt_succ (k : ℕ) : base k < base (k + 1) := by
  rw [base_succ]
  have hbp := base_pos k
  have hgt : (1 : ℝ) < (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1) := by
    rw [one_lt_div (by positivity)]
    linarith
  exact lt_mul_of_one_lt_right hbp hgt

theorem base_strictMono : StrictMono base :=
  strictMono_nat_of_lt_succ base_lt_succ

theorem one_lt_base {k : ℕ} (hk : 1 ≤ k) : 1 < base k := by
  calc
    (1 : ℝ) < 2 := by norm_num
    _ = base 1 := base_one.symm
    _ ≤ base k := base_strictMono.monotone hk

/-- Strict submultiplicativity of `base` for positive orders. -/
theorem base_add_lt_mul {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) :
    base (s + m) < base s * base m := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [base_succ, base_one]
    apply mul_lt_mul_of_pos_left _ (base_pos s)
    rw [div_lt_iff₀ (by positivity)]
    have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  | succ m hm ih =>
    rw [← Nat.add_assoc, base_succ (s + m), base_succ m]
    have hstep : (2 * ((s + m : ℕ) : ℝ) + 2) / (2 * ((s + m : ℕ) : ℝ) + 1) <
        (2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 1) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      push_cast
      have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
      nlinarith
    calc
      base (s + m) * ((2 * ((s + m : ℕ) : ℝ) + 2) / (2 * ((s + m : ℕ) : ℝ) + 1))
        < (base s * base m) * ((2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 1)) :=
          mul_lt_mul ih hstep.le (by positivity) (mul_pos (base_pos s) (base_pos m)).le
      _ = base s * (base m * ((2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 1))) := by ring

theorem VQ_even_upper {s m a b : ℕ} (hs : 1 ≤ s) {A : Type} [Fintype A]
    {f : A → Word a} {g : A → Word b} (hc : Blocks s f g) :
    VQ s m f g ≤ 2 * labels s * base m ^ b +
      (2 * ((2 * s : ℕ) : ℝ) ^ 2 * Fintype.card A) ^ s := by
  have hsimple : ∑ u ∈ simple s f, vValue s m g u ≤ labels s * base m ^ b := by
    have hm := multiplicity hs hc (fun z : Fin b → Grid s ↦ ∏ k, binomKernel s m (z k).val)
      (fun _ ↦ prod_nonneg (fun _ _ ↦ binomKernel_nonneg s m _))
    rw [← Fintype.prod_sum (fun (_ : Fin b) (j : Grid s) ↦ binomKernel s m j.val),
      prod_const, card_univ, Fintype.card_fin] at hm
    have h1 := sum_binomKernel_le s m (fun j : Grid s ↦ j.val) Fin.val_injective
    exact hm.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg (fun _ _ ↦ binomKernel_nonneg s m _)) h1 b)
      (labels_nonneg s))
  have hbad := VQ_bad (m := m) hs f g (d := 2) (by norm_num)
  have hsplit : ∑ u ∈ simple s f, vValue s m g u + ∑ u ∈ bad s f, vValue s m g u =
      VQ s m f g := by
    unfold simple bad VQ
    exact sum_filter_add_sum_filter_not (hits s f) Injective (vValue s m g)
  linarith

private theorem digit_add_bit_eq_delta {s b : ℕ} {A : Type} (j : Slots s)
    (g : A → Word b) (u : Tuple s A) (k : Fin b) :
    (digit j g u k).val + bit j.1 (g (u j) k) = (delta g u k).val := by
  have hadd : (digit j g u k).val + bit j.1 (g (u j) k) =
      ∑ i : Slots s, bit i.1 (g (u i) k) := by
    unfold digit
    exact sum_erase_add univ (fun i ↦ bit i.1 (g (u i) k)) (mem_univ j)
  have htrue : (∑ l : Fin s, bit true (g (u (true, l)) k)) = row g u true k := by
    unfold row bit
    apply sum_congr rfl
    intro l _
    cases g (u (true, l)) k <;> rfl
  have hfalse : (∑ l : Fin s, bit false (g (u (false, l)) k)) + row g u false k = s := by
    unfold row
    rw [← sum_add_distrib]
    refine (sum_congr rfl (g := fun _ ↦ 1) ?_).trans (by simp)
    intro l _
    unfold bit
    cases g (u (false, l)) k <;> decide
  have hsum : (∑ i : Slots s, bit i.1 (g (u i) k)) + row g u false k =
      row g u true k + s := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp
    omega
  have hr := row_le g u false k
  simp only [delta]
  omega

private theorem prod_fin_le_pow {b : ℕ} {M : ℝ} (hM0 : 0 ≤ M) (w : Fin b → ℝ)
    (hw0 : ∀ k, 0 ≤ w k) (hw : ∀ k, w k ≤ M) :
    (∏ k : Fin b, w k) ≤ M ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact mul_le_mul (hw 0) (ih (fun k ↦ w k.succ) (fun k ↦ hw0 k.succ) (fun k ↦ hw k.succ))
      (prod_nonneg (fun k _ ↦ hw0 k.succ)) hM0

theorem VQ_odd_upper {s m a b : ℕ} (hs : 1 ≤ s) {A : Type} [Fintype A]
    {f : A → Word a} {g : A → Word b} (hc : Shared s f g) :
    VQ s m f g ≤ 2 * labels s * Fintype.card A * base m ^ b +
      (2 * ((2 * s : ℕ) : ℝ) ^ 2 * Fintype.card A) ^ s := by
  let j₀ : Slots s := (true, ⟨0, hs⟩)
  have hval (u : Tuple s A) :
      vValue s m g u =
        ∏ k : Fin b, binomKernel s m ((digit j₀ g u k).val + bit j₀.1 (g (u j₀) k)) := by
    unfold vValue
    apply prod_congr rfl
    intro k _
    rw [digit_add_bit_eq_delta]
  have hsimple : ∑ u ∈ simple s f, vValue s m g u ≤
      labels s * Fintype.card A * base m ^ b := by
    simp_rw [hval]
    have hp := packing_for_item j₀ hc
      (fun (x : A) (z : Fin b → Count s) ↦
        ∏ k : Fin b, binomKernel s m ((z k).val + bit j₀.1 (g x k)))
      (fun _ _ ↦ prod_nonneg (fun _ _ ↦ binomKernel_nonneg s m _))
    have hx (x : A) :
        (∑ z : Fin b → Count s,
            ∏ k : Fin b, binomKernel s m ((z k).val + bit j₀.1 (g x k))) ≤
          base m ^ b := by
      rw [← Fintype.prod_sum (fun (k : Fin b) (c : Count s) ↦
        binomKernel s m (c.val + bit j₀.1 (g x k)))]
      have h1 (k : Fin b) :
          (∑ c : Count s, binomKernel s m (c.val + bit j₀.1 (g x k))) ≤ base m :=
        sum_binomKernel_le s m (fun c : Count s ↦ c.val + bit j₀.1 (g x k))
          (fun c₁ c₂ heq ↦ Fin.ext (Nat.add_right_cancel heq))
      exact prod_fin_le_pow (base_pos m).le _
        (fun _ ↦ sum_nonneg (fun _ _ ↦ binomKernel_nonneg s m _)) h1
    refine hp.trans ?_
    have hsumx : (∑ x : A, ∑ z : Fin b → Count s,
        ∏ k : Fin b, binomKernel s m ((z k).val + bit j₀.1 (g x k))) ≤
        (Fintype.card A : ℝ) * base m ^ b :=
      (sum_le_sum (fun x _ ↦ hx x)).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])
    exact (mul_le_mul_of_nonneg_left hsumx (labels_nonneg s)).trans_eq (by ring)
  have hbad := VQ_bad (m := m) hs f g (d := 2) (by norm_num)
  have hsplit : ∑ u ∈ simple s f, vValue s m g u + ∑ u ∈ bad s f, vValue s m g u =
      VQ s m f g := by
    unfold simple bad VQ
    exact sum_filter_add_sum_filter_not (hits s f) Injective (vValue s m g)
  linarith

/-- Unified prefix-suffix length split for order parameter `t > s`. -/
private theorem vandermonde_split {s m t : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) (hst : s < t) (n : ℕ) :
    let P := log (base s)
    let Pb := log (base (s + m)) - log (base m)
    let Sb := log (base m)
    let D := ((t : ℝ) - s) * (P - Pb) + (s : ℝ) * Sb
    let R := max (P * Sb / D) (Pb / (s : ℝ))
    ∃ a b : ℕ, n = a + b ∧
      base s ^ a * base (s + m) ^ b ≤ base (s + m) * exp ((t : ℝ) * ((n : ℝ) * R)) ∧
      base s ^ a * (base (s + m) / base m) ^ b ≤
        (base (s + m) / base m) * exp ((s : ℝ) * ((n : ℝ) * R)) := by
  intro P Pb Sb D R
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hts : (0 : ℝ) < (t : ℝ) - s := by
    have : (s : ℝ) < t := by exact_mod_cast hst
    linarith
  have hP : 0 < P := log_pos (one_lt_base hs)
  have hSb : 0 < Sb := log_pos (one_lt_base hm)
  have hbm_lt : base m < base (s + m) := base_strictMono (by omega)
  have hPb : 0 < Pb := by
    dsimp [Pb]
    linarith [log_lt_log (base_pos m) hbm_lt]
  have hP_gt_Pb : Pb < P := by
    dsimp [P, Pb]
    have hlt := log_lt_log (base_pos (s + m)) (base_add_lt_mul hs hm)
    rw [log_mul (base_pos s).ne' (base_pos m).ne'] at hlt
    linarith
  have hD : 0 < D := by
    dsimp [D]
    have : 0 < P - Pb := sub_pos.mpr hP_gt_Pb
    positivity
  have hR1 : P * Sb / D ≤ R := le_max_left _ _
  have hR2 : Pb / (s : ℝ) ≤ R := le_max_right _ _
  suffices hEx : ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      p * P + (1 - p) * (Pb + Sb) ≤ (t : ℝ) * R ∧
      p * P + (1 - p) * Pb ≤ (s : ℝ) * R by
    rcases hEx with ⟨p, hp0, hp1, hc1, hc2⟩
    let a : ℕ := ⌊(n : ℝ) * p⌋₊
    have ha_le : (a : ℝ) ≤ (n : ℝ) * p := Nat.floor_le (by positivity)
    have han : a ≤ n := by
      exact_mod_cast ha_le.trans (mul_le_of_le_one_right (Nat.cast_nonneg n) hp1)
    let b : ℕ := n - a
    have hnab : n = a + b := (Nat.add_sub_of_le han).symm
    have hb_le : (b : ℝ) ≤ (n : ℝ) * (1 - p) + 1 := by
      have hnR : (n : ℝ) = a + b := by exact_mod_cast hnab
      linarith [show (n : ℝ) * p < (a : ℝ) + 1 from Nat.lt_floor_add_one _]
    refine ⟨a, b, hnab, ?_, ?_⟩
    · apply (log_le_log_iff (mul_pos (pow_pos (base_pos s) a) (pow_pos (base_pos (s + m)) b))
        (mul_pos (base_pos (s + m)) (exp_pos _))).mp
      rw [log_mul (pow_pos (base_pos s) a).ne' (pow_pos (base_pos (s + m)) b).ne',
        log_mul (base_pos (s + m)).ne' (exp_pos _).ne', log_pow, log_pow, log_exp]
      have hlog_sm : log (base (s + m)) = Pb + Sb := by dsimp [Pb, Sb]; ring
      rw [hlog_sm]
      have h1 : (a : ℝ) * P ≤ (n : ℝ) * p * P := mul_le_mul_of_nonneg_right ha_le hP.le
      have h2 : (b : ℝ) * (Pb + Sb) ≤ ((n : ℝ) * (1 - p) + 1) * (Pb + Sb) :=
        mul_le_mul_of_nonneg_right hb_le (by positivity)
      have h3 := mul_le_mul_of_nonneg_left hc1 (Nat.cast_nonneg (α := ℝ) n)
      dsimp [P] at h1
      linarith
    · have hrat_pos : 0 < base (s + m) / base m := div_pos (base_pos (s + m)) (base_pos m)
      apply (log_le_log_iff (mul_pos (pow_pos (base_pos s) a) (pow_pos hrat_pos b))
        (mul_pos hrat_pos (exp_pos _))).mp
      rw [log_mul (pow_pos (base_pos s) a).ne' (pow_pos hrat_pos b).ne',
        log_mul hrat_pos.ne' (exp_pos _).ne', log_pow, log_pow, log_exp,
        log_div (base_pos (s + m)).ne' (base_pos m).ne']
      have h1 : (a : ℝ) * P ≤ (n : ℝ) * p * P := mul_le_mul_of_nonneg_right ha_le hP.le
      have h2 : (b : ℝ) * Pb ≤ ((n : ℝ) * (1 - p) + 1) * Pb :=
        mul_le_mul_of_nonneg_right hb_le hPb.le
      have h3 := mul_le_mul_of_nonneg_left hc2 (Nat.cast_nonneg (α := ℝ) n)
      dsimp [P, Pb] at h1 h2 ⊢
      linarith
  by_cases hfeas : ((t : ℝ) - s) * Pb ≤ (s : ℝ) * Sb
  · let p : ℝ := ((s : ℝ) * Sb - ((t : ℝ) - s) * Pb) / D
    have hp0 : 0 ≤ p := div_nonneg (sub_nonneg.mpr hfeas) hD.le
    have hp1 : p ≤ 1 := by
      rw [div_le_one hD]
      dsimp [D]
      linarith [mul_pos hts hP]
    refine ⟨p, hp0, hp1, ?_, ?_⟩
    · have hid : p * P + (1 - p) * (Pb + Sb) = (t : ℝ) * (P * Sb / D) := by
        dsimp [p, D]
        field_simp [hD.ne']
        ring
      rw [hid]
      exact mul_le_mul_of_nonneg_left hR1 (by positivity)
    · have hid : p * P + (1 - p) * Pb = (s : ℝ) * (P * Sb / D) := by
        dsimp [p, D]
        field_simp [hD.ne']
        ring
      rw [hid]
      exact mul_le_mul_of_nonneg_left hR1 hs0.le
  · push Not at hfeas
    refine ⟨0, le_refl 0, zero_le_one, ?_, ?_⟩
    · simp only [zero_mul, sub_zero, one_mul, zero_add]
      have hlt : Pb + Sb ≤ (t : ℝ) * (Pb / (s : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hs0]
        linarith
      exact hlt.trans (mul_le_mul_of_nonneg_left hR2 (by positivity))
    · simp only [zero_mul, sub_zero, one_mul, zero_add]
      have hid : Pb = (s : ℝ) * (Pb / (s : ℝ)) := by field_simp [hs0.ne']
      rw [hid]
      exact mul_le_mul_of_nonneg_left hR2 hs0.le

/-- Closed-form multi-band Vandermonde upper rate in nats for even subset sizes `2s`. -/
def vandermondeEvenBound (s m : ℕ) : ℝ :=
  max (log (base s) * log (base m) /
        ((s : ℝ) * (log (base s) + 2 * log (base m) - log (base (s + m)))))
    ((log (base (s + m)) - log (base m)) / (s : ℝ))

/-- Closed-form multi-band Vandermonde upper rate in nats for odd subset sizes `2s - 1`. -/
def vandermondeOddBound (s m : ℕ) : ℝ :=
  max (log (base s) * log (base m) /
        (((s : ℝ) - 1) * log (base s) + (2 * (s : ℝ) - 1) * log (base m) -
          ((s : ℝ) - 1) * log (base (s + m))))
    ((log (base (s + m)) - log (base m)) / (s : ℝ))

/-- Multi-band Vandermonde rate upper bound for even-order subset-sum designs (`2s ≥ 4`). -/
theorem even_vandermonde_rate {s m : ℕ} {r : ℝ} (hs : 2 ≤ s) (hm : 1 ≤ m)
    (hr : vandermondeEvenBound s m < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Design s f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * r) := by
  let R := vandermondeEvenBound s m
  let K : ℝ := 2 * labels s * base (s + m) +
    (base (s + m) / base m) * ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hK : 0 < K := by
    have := labels_nonneg s
    have := base_pos (s + m)
    have := base_pos m
    dsimp [K]
    positivity
  apply eventually_atTop.1
  filter_upwards [BinarySidon.exponential_decay 0 (mul_pos hs0 (sub_pos.mpr hr))
    (inv_pos.mpr hK)] with n hn
  intro A _ f hf
  by_cases hsmall : (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * R)
  · exact hsmall.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.le (Nat.cast_nonneg n)))
  have hMgt : exp ((n : ℝ) * R) < Fintype.card A := lt_of_not_ge hsmall
  have hMpos : (0 : ℝ) < Fintype.card A := (exp_pos _).trans hMgt
  simp only [pow_zero, one_mul] at hn
  rw [neg_mul, exp_neg] at hn
  have hK_le0 : K ≤ exp ((n : ℝ) * ((s : ℝ) * (r - R))) :=
    (inv_le_inv₀ (exp_pos _) hK).mp hn
  obtain ⟨a, b, hnab, hsplit1, hsplit2⟩ :=
    vandermonde_split (s := s) (m := m) (t := 2 * s) (by omega) hm (by omega) n
  have hR_eq : max (log (base s) * log (base m) /
        ((((2 * s : ℕ) : ℝ) - s) * (log (base s) - (log (base (s + m)) - log (base m))) +
          (s : ℝ) * log (base m)))
      ((log (base (s + m)) - log (base m)) / (s : ℝ)) = R := by
    dsimp [R, vandermondeEvenBound]
    congr 2
    push_cast
    ring
  rw [hR_eq] at hsplit1 hsplit2
  subst n
  let fp (x : A) (i : Fin a) : Bool := f x (Fin.castAdd b i)
  let gp (x : A) (k : Fin b) : Bool := f x (Fin.natAdd a k)
  have hblk : Blocks s fp gp := Design.blocks hf
  have hlow := VQ_lower s m fp gp
  have hup := VQ_even_upper (m := m) (by omega : 1 ≤ s) hblk
  have hcomb := hlow.trans (mul_le_mul_of_nonneg_left hup
    (mul_nonneg (pow_nonneg (base_pos s).le a) (pow_nonneg (base_pos (s + m)).le b)))
  have hdiv : (Fintype.card A : ℝ) ^ (2 * s) ≤
      2 * labels s * (base s ^ a * base (s + m) ^ b) +
        (base s ^ a * (base (s + m) / base m) ^ b) *
          ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s) * (Fintype.card A : ℝ) ^ s := by
    have hbm_pos : 0 < base m ^ b := pow_pos (base_pos m) b
    apply le_of_mul_le_mul_right _ hbm_pos
    refine hcomb.trans_eq ?_
    rw [div_pow, mul_pow (2 * ((2 * s : ℕ) : ℝ) ^ 2) (Fintype.card A : ℝ) s]
    have hne : base m ^ b ≠ 0 := hbm_pos.ne'
    field_simp [hne]
  have hexp2s : exp (((2 * s : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) ≤
      exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
    have hMs : exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) ≤ (Fintype.card A : ℝ) ^ s := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le hMgt.le s
    have h2 : exp (((2 * s : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) =
        exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) *
          exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) := by
      rw [← exp_add]
      push_cast
      ring_nf
    rw [h2]
    exact mul_le_mul_of_nonneg_left hMs (exp_pos _).le
  have hMs_bound : (Fintype.card A : ℝ) ^ s ≤
      K * exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) := by
    apply le_of_mul_le_mul_right _ (pow_pos hMpos s)
    rw [← pow_add, ← two_mul]
    refine hdiv.trans ?_
    have ht1 : 2 * labels s * (base s ^ a * base (s + m) ^ b) ≤
        2 * labels s * base (s + m) *
          exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
      have := labels_nonneg s
      have := base_pos (s + m)
      calc
        2 * labels s * (base s ^ a * base (s + m) ^ b)
          ≤ 2 * labels s * (base (s + m) *
              exp (((2 * s : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R))) :=
            mul_le_mul_of_nonneg_left hsplit1 (by positivity)
        _ = 2 * labels s * base (s + m) *
              exp (((2 * s : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) := by ring
        _ ≤ 2 * labels s * base (s + m) *
              (exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_left hexp2s (by positivity)
        _ = _ := by ring
    have ht2 : (base s ^ a * (base (s + m) / base m) ^ b) *
          ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s) * (Fintype.card A : ℝ) ^ s ≤
        (base (s + m) / base m) * ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s) *
          exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsplit2 (by positivity))
        (pow_nonneg hMpos.le s)).trans_eq ?_
      ring
    refine (add_le_add ht1 ht2).trans_eq ?_
    dsimp [K]
    ring
  apply le_of_pow_le_pow_left₀ (show s ≠ 0 by omega) (by positivity)
  refine (hMs_bound.trans (mul_le_mul_of_nonneg_right hK_le0 (exp_pos _).le)).trans_eq ?_
  rw [← exp_add, ← exp_nat_mul]
  congr 1
  ring

/-- Every `Tests (2s) f` design satisfies `EvenSums.Design s f`. -/
theorem tests_to_design {s n : ℕ} {A : Type} {f : A → Word n}
    (hc : Tests (2 * s) f) : Design s f := by
  intro u v hu hv hsum
  have himg : univ.image u = univ.image v := by
    refine hc _ _
      ((card_image_of_injective univ hu).trans (by rw [card_univ, card_slots]))
      ((card_image_of_injective univ hv).trans (by rw [card_univ, card_slots])) ?_
    intro i
    rw [sum_image hu.injOn, sum_image hv.injOn]
    exact hsum i
  have hrange (w : Tuple s A) : Set.range w = (↑(univ.image w) : Set A) := by
    rw [coe_image, coe_univ, Set.image_univ]
  rw [hrange u, hrange v, himg]

theorem even_tests_vandermonde_rate {s m : ℕ} {r : ℝ} (hs : 2 ≤ s) (hm : 1 ≤ m)
    (hr : vandermondeEvenBound s m < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Tests (2 * s) f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * r) := by
  obtain ⟨N, hN⟩ := even_vandermonde_rate hs hm hr
  exact ⟨N, fun n hn A _ f hf ↦ hN n hn A f (tests_to_design hf)⟩

/-- Multi-band Vandermonde rate upper bound for odd-order subset-sum designs (`2s - 1 ≥ 3`). -/
theorem odd_vandermonde_rate {s m : ℕ} {r : ℝ} (hs : 2 ≤ s) (hm : 1 ≤ m)
    (hr : vandermondeOddBound s m < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Tests (2 * s - 1) f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * r) := by
  let R := vandermondeOddBound s m
  let K : ℝ := 2 * labels s * base (s + m) +
    (base (s + m) / base m) * ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hK : 0 < K := by
    have := labels_nonneg s
    have := base_pos (s + m)
    have := base_pos m
    dsimp [K]
    positivity
  apply eventually_atTop.1
  filter_upwards [BinarySidon.exponential_decay 0 (mul_pos hs0 (sub_pos.mpr hr))
    (inv_pos.mpr hK)] with n hn
  intro A _ f hf
  by_cases hsmall : (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * R)
  · exact hsmall.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.le (Nat.cast_nonneg n)))
  have hMgt : exp ((n : ℝ) * R) < Fintype.card A := lt_of_not_ge hsmall
  have hMpos : (0 : ℝ) < Fintype.card A := (exp_pos _).trans hMgt
  simp only [pow_zero, one_mul] at hn
  rw [neg_mul, exp_neg] at hn
  have hK_le0 : K ≤ exp ((n : ℝ) * ((s : ℝ) * (r - R))) :=
    (inv_le_inv₀ (exp_pos _) hK).mp hn
  obtain ⟨a, b, hnab, hsplit1, hsplit2⟩ :=
    vandermonde_split (s := s) (m := m) (t := 2 * s - 1) (by omega) hm (by omega) n
  have hR_eq : max (log (base s) * log (base m) /
        ((((2 * s - 1 : ℕ) : ℝ) - s) * (log (base s) - (log (base (s + m)) - log (base m))) +
          (s : ℝ) * log (base m)))
      ((log (base (s + m)) - log (base m)) / (s : ℝ)) = R := by
    dsimp [R, vandermondeOddBound]
    congr 2
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * s)]
    push_cast
    ring
  rw [hR_eq] at hsplit1 hsplit2
  subst n
  let fp (x : A) (i : Fin a) : Bool := f x (Fin.castAdd b i)
  let gp (x : A) (k : Fin b) : Bool := f x (Fin.natAdd a k)
  have hsh : Shared s fp gp := Tests.shared (s := s) hf
  have hlow := VQ_lower s m fp gp
  have hup := VQ_odd_upper (m := m) (by omega : 1 ≤ s) hsh
  have hcomb := hlow.trans (mul_le_mul_of_nonneg_left hup
    (mul_nonneg (pow_nonneg (base_pos s).le a) (pow_nonneg (base_pos (s + m)).le b)))
  have hdiv : (Fintype.card A : ℝ) ^ (2 * s) ≤
      2 * labels s * (Fintype.card A : ℝ) * (base s ^ a * base (s + m) ^ b) +
        (base s ^ a * (base (s + m) / base m) ^ b) *
          ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s) * (Fintype.card A : ℝ) ^ s := by
    have hbm_pos : 0 < base m ^ b := pow_pos (base_pos m) b
    apply le_of_mul_le_mul_right _ hbm_pos
    refine hcomb.trans_eq ?_
    rw [div_pow, mul_pow (2 * ((2 * s : ℕ) : ℝ) ^ 2) (Fintype.card A : ℝ) s]
    have hne : base m ^ b ≠ 0 := hbm_pos.ne'
    field_simp [hne]
  have hexp_odd : (Fintype.card A : ℝ) *
      exp (((2 * s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) ≤
      exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
    have hMs1 : exp (((s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) ≤
        (Fintype.card A : ℝ) ^ (s - 1) := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le hMgt.le (s - 1)
    have h2 : exp (((2 * s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) =
        exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) *
          exp (((s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)) := by
      rw [← exp_add, Nat.cast_sub (by omega : 1 ≤ 2 * s), Nat.cast_sub (by omega : 1 ≤ s)]
      push_cast
      ring_nf
    rw [h2]
    calc
      (Fintype.card A : ℝ) * (exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) *
          exp (((s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R)))
        ≤ (Fintype.card A : ℝ) * (exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) *
            (Fintype.card A : ℝ) ^ (s - 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hMs1 (exp_pos _).le) hMpos.le
      _ = exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) *
            ((Fintype.card A : ℝ) * (Fintype.card A : ℝ) ^ (s - 1)) := by ring
      _ = exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ s)]
  have hMs_bound : (Fintype.card A : ℝ) ^ s ≤
      K * exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) := by
    apply le_of_mul_le_mul_right _ (pow_pos hMpos s)
    rw [← pow_add, ← two_mul]
    refine hdiv.trans ?_
    have ht1 : 2 * labels s * (Fintype.card A : ℝ) * (base s ^ a * base (s + m) ^ b) ≤
        2 * labels s * base (s + m) *
          exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
      have := labels_nonneg s
      have := base_pos (s + m)
      calc
        2 * labels s * (Fintype.card A : ℝ) * (base s ^ a * base (s + m) ^ b)
          ≤ 2 * labels s * (Fintype.card A : ℝ) *
              (base (s + m) * exp (((2 * s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R))) :=
            mul_le_mul_of_nonneg_left hsplit1 (by positivity)
        _ = 2 * labels s * base (s + m) *
              ((Fintype.card A : ℝ) *
                exp (((2 * s - 1 : ℕ) : ℝ) * (((a + b : ℕ) : ℝ) * R))) := by ring
        _ ≤ 2 * labels s * base (s + m) *
              (exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_left hexp_odd (by positivity)
        _ = _ := by ring
    have ht2 : (base s ^ a * (base (s + m) / base m) ^ b) *
          ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s) * (Fintype.card A : ℝ) ^ s ≤
        (base (s + m) / base m) * ((2 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s) *
          exp ((s : ℝ) * (((a + b : ℕ) : ℝ) * R)) * (Fintype.card A : ℝ) ^ s := by
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsplit2 (by positivity))
        (pow_nonneg hMpos.le s)).trans_eq ?_
      ring
    refine (add_le_add ht1 ht2).trans_eq ?_
    dsimp [K]
    ring
  apply le_of_pow_le_pow_left₀ (show s ≠ 0 by omega) (by positivity)
  refine (hMs_bound.trans (mul_le_mul_of_nonneg_right hK_le0 (exp_pos _).le)).trans_eq ?_
  rw [← exp_add, ← exp_nat_mul]
  congr 1
  ring

end TruthMines.VandermondeSums
