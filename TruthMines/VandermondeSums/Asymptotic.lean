module

public import TruthMines.VandermondeSums.Rates
public import Mathlib.Analysis.Real.Pi.Wallis

/-!
# All-order asymptotic rate upper bound eliminating the Shannon-entropy constant

Combining the multi-band Vandermonde rate bounds `even_vandermonde_rate` and
`odd_vandermonde_rate` at half-width `m = ⌊√s⌋ + 1` with Wallis bounds on
`base k ^ 2` proves that for every subset size `h ≥ 3`, the asymptotic rate of
binary `h`-subset-sum designs is at most `(log (π * h / 2) + 3 / √h) / (2 * h)`
in nats, eliminating the `+1` additive constant in the classical binomial
entropy bound `(log (π * h / 2) + 1) / (2 * h) + O(h⁻³)`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.VandermondeSums

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory.SubsetSum

/-- Telescoping logarithmic increment bound for `base`. -/
theorem log_base_add_sub_le (s m : ℕ) :
    log (base (s + m)) - log (base s) ≤ (m : ℝ) / (2 * (s : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : log (base (s + m + 1)) - log (base (s + m)) ≤
        1 / (2 * (s : ℝ) + 1) := by
      rw [base_succ (s + m), log_mul (base_pos (s + m)).ne' (by positivity),
        add_sub_cancel_left]
      have h1 := log_le_sub_one_of_pos
        (show (0 : ℝ) < (2 * ((s + m : ℕ) : ℝ) + 2) / (2 * ((s + m : ℕ) : ℝ) + 1) by positivity)
      have hdiff : (2 * ((s + m : ℕ) : ℝ) + 2) / (2 * ((s + m : ℕ) : ℝ) + 1) - 1 =
          1 / (2 * ((s + m : ℕ) : ℝ) + 1) := by
        field_simp
        ring
      have hden : 1 / (2 * ((s + m : ℕ) : ℝ) + 1) ≤ 1 / (2 * (s : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast
        linarith
      exact h1.trans (hdiff.le.trans hden)
    rw [← Nat.add_assoc]
    push_cast
    rw [add_div]
    linarith

/-- Exact algebraic relation between `base k ^ 2` and the Wallis partial product `W k`. -/
theorem base_sq_eq_wallis (k : ℕ) :
    base k ^ 2 = (2 * (k : ℝ) + 1) * Real.Wallis.W k := by
  induction k with
  | zero => simp [base_zero, Real.Wallis.W]
  | succ k ih =>
    rw [base_succ, mul_pow, ih, Real.Wallis.W_succ]
    have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
    push_cast
    field_simp [h1, h3]
    ring

theorem base_sq_le (k : ℕ) : base k ^ 2 ≤ π * ((k : ℝ) + 1 / 2) := by
  rw [base_sq_eq_wallis]
  have h := Real.Wallis.W_le k
  have hk : 0 ≤ (2 * (k : ℝ) + 1) := by positivity
  nlinarith

theorem pi_mul_lt_base_sq (k : ℕ) : π * (k : ℝ) < base k ^ 2 := by
  rw [base_sq_eq_wallis]
  have h := mul_le_mul_of_nonneg_left (Real.Wallis.le_W k)
    (show 0 ≤ 2 * (k : ℝ) + 1 by positivity)
  refine lt_of_lt_of_le ?_ h
  have hden : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
  have hpi : 0 < π / 2 := by linarith [pi_pos]
  rw [show (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) * (π / 2)) =
    ((2 * (k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) + 2)) * (π / 2) by ring]
  rw [show π * (k : ℝ) = (2 * (k : ℝ)) * (π / 2) by ring]
  apply mul_lt_mul_of_pos_right _ hpi
  rw [lt_div_iff₀ hden]
  nlinarith

private theorem three_lt_pi : (3 : ℝ) < π := by
  have hb6 : base 6 = 1024 / 231 := by
    have h1 := base_one
    have h2 := base_succ 1; rw [h1] at h2
    have h3 := base_succ 2; rw [h2] at h3
    have h4 := base_succ 3; rw [h3] at h4
    have h5 := base_succ 4; rw [h4] at h5
    have h6 := base_succ 5; rw [h5] at h6
    norm_num at h6
    exact h6
  have hle := base_sq_le 6
  rw [hb6] at hle
  norm_num at hle
  linarith

private theorem sqrt_window_gt {s : ℕ} (hs : 2 ≤ s) :
    log (base (s + (Nat.sqrt s + 1))) < 2 * log (base (Nat.sqrt s + 1)) := by
  let m : ℕ := Nat.sqrt s + 1
  have hsm : s < m * m := Nat.lt_succ_sqrt s
  have hm2 : 2 ≤ m := by
    have hq : 1 ≤ Nat.sqrt s := by
      by_contra h0
      have hq0 : Nat.sqrt s = 0 := by omega
      have hlt := Nat.lt_succ_sqrt s
      rw [hq0] at hlt
      omega
    dsimp [m]
    omega
  have hs_le : (s : ℝ) + 1 ≤ (m : ℝ) ^ 2 := by
    have : s + 1 ≤ m * m := by omega
    have hcast : ((s + 1 : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast
    linarith
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hpoly : ((s + m : ℕ) : ℝ) + 1 / 2 < π * (m : ℝ) ^ 2 := by
    have h3 : ((s + m : ℕ) : ℝ) + 1 / 2 < 3 * (m : ℝ) ^ 2 := by
      push_cast
      nlinarith
    have hpi3 : 3 * (m : ℝ) ^ 2 < π * (m : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right three_lt_pi (by positivity)
    exact h3.trans hpi3
  have hsq4 : base (s + m) ^ 2 < (base m ^ 2) ^ 2 := by
    calc
      base (s + m) ^ 2 ≤ π * (((s + m : ℕ) : ℝ) + 1 / 2) := base_sq_le (s + m)
      _ < π * (π * (m : ℝ) ^ 2) := mul_lt_mul_of_pos_left hpoly pi_pos
      _ = (π * (m : ℝ)) ^ 2 := by ring
      _ < (base m ^ 2) ^ 2 :=
        pow_lt_pow_left₀ (pi_mul_lt_base_sq m) (by positivity) (by decide)
  have hbm2 : base (s + m) < base m ^ 2 := by
    nlinarith [base_pos (s + m), sq_nonneg (base m)]
  have hlog := log_lt_log (base_pos (s + m)) hbm2
  rw [log_pow] at hlog
  simpa [m] using hlog

private theorem even_sqrt_excess {s : ℕ} (hs : 2 ≤ s) :
    1 / (2 * (s : ℝ)) + 2 * ((Nat.sqrt s + 1 : ℕ) : ℝ) / (2 * (s : ℝ) + 1) ≤
      3 / √(2 * (s : ℝ)) := by
  let q : ℕ := Nat.sqrt s
  have hq_sq : q * q ≤ s := Nat.sqrt_le s
  have hq1 : 1 ≤ q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    have hlt := Nat.lt_succ_sqrt s
    change s < (q + 1) * (q + 1) at hlt
    rw [hq0] at hlt
    omega
  have hstep0 : 1 / (2 * (s : ℝ)) + 2 * ((q + 1 : ℕ) : ℝ) / (2 * (s : ℝ) + 1) ≤
      (2 * (q : ℝ) + 3) / (2 * (s : ℝ)) := by
    have h2s : (0 : ℝ) < 2 * (s : ℝ) := by positivity
    have hle : 2 * ((q + 1 : ℕ) : ℝ) / (2 * (s : ℝ) + 1) ≤
        2 * ((q + 1 : ℕ) : ℝ) / (2 * (s : ℝ)) := by
      apply div_le_div_of_nonneg_left (by positivity) h2s (by linarith)
    refine (add_le_add (le_refl _) hle).trans_eq ?_
    rw [← add_div]
    congr 1
    push_cast
    ring
  refine hstep0.trans ?_
  have hpolyN : (2 * q + 3) * (2 * q + 3) ≤ 18 * s := by
    by_cases hq2 : q = 1
    · rw [hq2]
      omega
    · obtain ⟨k, hk⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
      rw [hk] at hq_sq ⊢
      obtain ⟨u, rfl⟩ : ∃ u, s = (k + 2) * (k + 2) + u := ⟨s - (k + 2) * (k + 2), by omega⟩
      nlinarith
  have hpoly : (2 * (q : ℝ) + 3) ^ 2 ≤ 18 * (s : ℝ) := by
    have hc : (((2 * q + 3) * (2 * q + 3) : ℕ) : ℝ) ≤ ((18 * s : ℕ) : ℝ) := by
      exact_mod_cast hpolyN
    push_cast at hc
    linarith
  have hs_pos : (0 : ℝ) < 2 * (s : ℝ) := by positivity
  have hsqrt_pos : (0 : ℝ) < √(2 * (s : ℝ)) := Real.sqrt_pos.mpr hs_pos
  rw [div_le_div_iff₀ hs_pos hsqrt_pos]
  have hsq : ((2 * (q : ℝ) + 3) * √(2 * (s : ℝ))) ^ 2 ≤ (3 * (2 * (s : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hs_pos.le]
    nlinarith
  nlinarith [hsqrt_pos]

private theorem odd_sqrt_excess {s : ℕ} (hs : 2 ≤ s) :
    2 / (2 * (s : ℝ) - 1) + 2 * ((Nat.sqrt s + 1 : ℕ) : ℝ) / (2 * (s : ℝ) + 1) ≤
      3 / √(2 * (s : ℝ) - 1) := by
  let q : ℕ := Nat.sqrt s
  have hq_sq : q * q ≤ s := Nat.sqrt_le s
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hm1_pos : (0 : ℝ) < 2 * (s : ℝ) - 1 := by linarith
  have hp1_pos : (0 : ℝ) < 2 * (s : ℝ) + 1 := by linarith
  have hsqrt_pos : (0 : ℝ) < √(2 * (s : ℝ) - 1) := Real.sqrt_pos.mpr hm1_pos
  by_cases hs2 : s = 2
  · subst hs2
    have hq_lt : 2 < (q + 1) * (q + 1) := Nat.lt_succ_sqrt 2
    have hq2 : q = 1 := by nlinarith
    change 2 / (2 * (2 : ℝ) - 1) + 2 * ((q + 1 : ℕ) : ℝ) / (2 * (2 : ℝ) + 1) ≤
      3 / √(2 * (2 : ℝ) - 1)
    rw [hq2]
    have hsq : (2 / (2 * (2 : ℝ) - 1) + 2 * ((1 + 1 : ℕ) : ℝ) / (2 * (2 : ℝ) + 1)) ^ 2 ≤
        (3 / √(2 * (2 : ℝ) - 1)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hrhs_pos : (0 : ℝ) < 3 / √(2 * (2 : ℝ) - 1) :=
      div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    nlinarith
  · have hs3 : 3 ≤ s := by omega
    have hs3R : (3 : ℝ) ≤ s := by exact_mod_cast hs3
    have hq1 : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      have hlt := Nat.lt_succ_sqrt s
      change s < (q + 1) * (q + 1) at hlt
      rw [hq0] at hlt
      omega
    have hstep0 : 2 / (2 * (s : ℝ) - 1) + 2 * ((q + 1 : ℕ) : ℝ) / (2 * (s : ℝ) + 1) ≤
        (2 * (q : ℝ) + 5) / (2 * (s : ℝ) + 1) := by
      have hfrac : 2 / (2 * (s : ℝ) - 1) ≤ 3 / (2 * (s : ℝ) + 1) := by
        rw [div_le_div_iff₀ hm1_pos hp1_pos]
        linarith
      refine (add_le_add hfrac (le_refl _)).trans_eq ?_
      rw [← add_div]
      congr 1
      push_cast
      ring
    refine hstep0.trans ?_
    rw [div_le_div_iff₀ hp1_pos hsqrt_pos]
    have hpolyN : (2 * q + 5) * (2 * q + 5) * (2 * s - 1) ≤
        9 * (2 * s + 1) * (2 * s + 1) := by
      by_cases hq_one : q = 1
      · rw [hq_one]
        obtain ⟨u, rfl⟩ : ∃ u, s = u + 3 := ⟨s - 3, by omega⟩
        have hsub : 2 * (u + 3) - 1 = 2 * u + 5 := by omega
        rw [hsub]
        nlinarith
      · obtain ⟨k, hk⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
        rw [hk] at hq_sq ⊢
        obtain ⟨u, rfl⟩ : ∃ u, s = (k + 2) * (k + 2) + u := ⟨s - (k + 2) * (k + 2), by omega⟩
        have hsub : 2 * ((k + 2) * (k + 2) + u) - 1 = 2 * k * k + 8 * k + 7 + 2 * u := by
          have he : 2 * ((k + 2) * (k + 2) + u) = (2 * k * k + 8 * k + 7 + 2 * u) + 1 := by ring
          rw [he, Nat.add_sub_cancel]
        rw [hsub]
        have hid : (2 * (k + 2) + 5) * (2 * (k + 2) + 5) * (2 * k * k + 8 * k + 7 + 2 * u) +
            (28 * k ^ 4 + 184 * k ^ 3 + 64 * k ^ 2 * u + 422 * k ^ 2 +
              216 * k * u + 396 * k + 36 * u ^ 2 + 162 * u + 162) =
            9 * (2 * ((k + 2) * (k + 2) + u) + 1) * (2 * ((k + 2) * (k + 2) + u) + 1) := by
          ring
        omega
    have hpolyR : (2 * (q : ℝ) + 5) ^ 2 * (2 * (s : ℝ) - 1) ≤
        9 * (2 * (s : ℝ) + 1) ^ 2 := by
      have hc : ((((2 * q + 5) * (2 * q + 5) * (2 * s - 1)) : ℕ) : ℝ) ≤
          (((9 * (2 * s + 1) * (2 * s + 1)) : ℕ) : ℝ) := by
        exact_mod_cast hpolyN
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * s)] at hc
      push_cast at hc
      linarith
    have hsq : ((2 * (q : ℝ) + 5) * √(2 * (s : ℝ) - 1)) ^ 2 ≤
        (3 * (2 * (s : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm1_pos.le]
      nlinarith
    nlinarith [hsqrt_pos, hp1_pos]

/-- Explicit evaluation of `vandermondeEvenBound s (⌊√s⌋ + 1)` for every `s ≥ 2`. -/
theorem even_bound_asymptotic_le {s : ℕ} (hs : 2 ≤ s) :
    vandermondeEvenBound s (Nat.sqrt s + 1) ≤
      (log (π * (2 * (s : ℝ)) / 2) + 3 / √(2 * (s : ℝ))) / (2 * (2 * (s : ℝ))) := by
  let m : ℕ := Nat.sqrt s + 1
  let P : ℝ := log (base s)
  let Sb : ℝ := log (base m)
  let L : ℝ := log (base (s + m))
  let Pb : ℝ := L - Sb
  let δ : ℝ := L - P
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hP : 0 < P := log_pos (one_lt_base (by omega))
  have hδ0 : 0 < δ :=
    sub_pos.mpr (log_lt_log (base_pos s) (base_strictMono (by dsimp [m]; omega)))
  have hwin : L < 2 * Sb := sqrt_window_gt hs
  have hSb_gt_Pb : Pb < Sb := by dsimp [Pb]; linarith
  have hP_gt_Pb : Pb < P := by
    dsimp [P, Pb, L, Sb]
    have hlt := log_lt_log (base_pos (s + m)) (base_add_lt_mul (by omega) (by dsimp [m]; omega))
    rw [log_mul (base_pos s).ne' (base_pos m).ne'] at hlt
    linarith
  have hden_pos : 0 < P + 2 * Sb - L := by linarith
  have hmax : vandermondeEvenBound s m = P * Sb / ((s : ℝ) * (P + 2 * Sb - L)) := by
    unfold vandermondeEvenBound
    apply max_eq_left
    change Pb / (s : ℝ) ≤ P * Sb / ((s : ℝ) * (P + 2 * Sb - L))
    rw [div_le_div_iff₀ hs0 (mul_pos hs0 hden_pos)]
    have hid : P * Sb * (s : ℝ) - Pb * ((s : ℝ) * (P + 2 * Sb - L)) =
        (s : ℝ) * (P - Pb) * (Sb - Pb) := by
      dsimp [Pb]
      ring
    have hpos : 0 < (s : ℝ) * (P - Pb) * (Sb - Pb) :=
      mul_pos (mul_pos hs0 (sub_pos.mpr hP_gt_Pb)) (sub_pos.mpr hSb_gt_Pb)
    linarith
  have h4s_pos : (0 : ℝ) < 2 * (2 * (s : ℝ)) := by positivity
  rw [le_div_iff₀ h4s_pos, mul_comm _ (2 * (2 * (s : ℝ)))]
  have hstep1 : 2 * (2 * (s : ℝ)) * vandermondeEvenBound s m ≤ 2 * P + 2 * δ := by
    rw [hmax, mul_div_assoc', div_le_iff₀ (mul_pos hs0 hden_pos)]
    have hid : (2 * P + 2 * δ) * ((s : ℝ) * (P + 2 * Sb - L)) -
        2 * (2 * (s : ℝ)) * (P * Sb) =
        2 * (s : ℝ) * (L - P) * (2 * Sb - L) := by
      dsimp [δ]
      ring
    have hLP : 0 < L - P := hδ0
    have hpos : 0 < 2 * (s : ℝ) * (L - P) * (2 * Sb - L) :=
      mul_pos (mul_pos (by positivity) hLP) (sub_pos.mpr hwin)
    linarith
  have h2P : 2 * P ≤ log (π * (2 * (s : ℝ)) / 2) + 1 / (2 * (s : ℝ)) := by
    have hsq := log_le_log (pow_pos (base_pos s) 2) (base_sq_le s)
    rw [log_pow] at hsq
    have hrew : π * ((s : ℝ) + 1 / 2) =
        (π * (2 * (s : ℝ)) / 2) * (1 + 1 / (2 * (s : ℝ))) := by
      field_simp [hs0.ne']
    rw [hrew, log_mul (by positivity) (by positivity)] at hsq
    have hlog1 := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (2 * (s : ℝ)) by positivity)
    dsimp [P]
    linarith
  have h2δ : 2 * δ ≤ 2 * (m : ℝ) / (2 * (s : ℝ) + 1) := by
    have hle := log_base_add_sub_le s m
    rw [mul_div_assoc]
    dsimp [δ, L, P]
    linarith
  have hex := even_sqrt_excess hs
  dsimp [m] at h2δ
  linarith

/-- Explicit evaluation of `vandermondeOddBound s (⌊√s⌋ + 1)` for every `s ≥ 2`. -/
theorem odd_bound_asymptotic_le {s : ℕ} (hs : 2 ≤ s) :
    vandermondeOddBound s (Nat.sqrt s + 1) ≤
      (log (π * (2 * (s : ℝ) - 1) / 2) + 3 / √(2 * (s : ℝ) - 1)) /
        (2 * (2 * (s : ℝ) - 1)) := by
  let m : ℕ := Nat.sqrt s + 1
  let P : ℝ := log (base s)
  let Sb : ℝ := log (base m)
  let L : ℝ := log (base (s + m))
  let Pb : ℝ := L - Sb
  let δ : ℝ := L - P
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hP : 0 < P := log_pos (one_lt_base (by omega))
  have hSb : 0 < Sb := log_pos (one_lt_base (by dsimp [m]; omega))
  have hPb0 : 0 < Pb :=
    sub_pos.mpr (log_lt_log (base_pos m) (base_strictMono (by omega)))
  have hδ0 : 0 < δ :=
    sub_pos.mpr (log_lt_log (base_pos s) (base_strictMono (by dsimp [m]; omega)))
  have hwin : L < 2 * Sb := sqrt_window_gt hs
  have hSb_gt_Pb : Pb < Sb := by dsimp [Pb]; linarith
  have hP_gt_Pb : Pb < P := by
    dsimp [P, Pb, L, Sb]
    have hlt := log_lt_log (base_pos (s + m)) (base_add_lt_mul (by omega) (by dsimp [m]; omega))
    rw [log_mul (base_pos s).ne' (base_pos m).ne'] at hlt
    linarith
  let D : ℝ := ((s : ℝ) - 1) * P + (2 * (s : ℝ) - 1) * Sb - ((s : ℝ) - 1) * L
  have hD_pos : 0 < D := by
    have : D = ((s : ℝ) - 1) * (P - Pb) + (s : ℝ) * Sb := by dsimp [D, Pb]; ring
    rw [this]
    have : 0 < P - Pb := sub_pos.mpr hP_gt_Pb
    have : 0 < (s : ℝ) - 1 := by linarith
    positivity
  have hmax : vandermondeOddBound s m = P * Sb / D := by
    unfold vandermondeOddBound
    apply max_eq_left
    change Pb / (s : ℝ) ≤ P * Sb / D
    rw [div_le_div_iff₀ hs0 hD_pos]
    have hid : P * Sb * (s : ℝ) - Pb * D =
        (P - Pb) * ((s : ℝ) * Sb - ((s : ℝ) - 1) * Pb) := by
      dsimp [D, Pb]
      ring
    have hsSb : ((s : ℝ) - 1) * Pb < (s : ℝ) * Sb := by
      nlinarith
    nlinarith [sub_pos.mpr hP_gt_Pb]
  have h2h_pos : (0 : ℝ) < 2 * (2 * (s : ℝ) - 1) := by linarith
  rw [le_div_iff₀ h2h_pos, mul_comm _ (2 * (2 * (s : ℝ) - 1))]
  have hstep1 : 2 * (2 * (s : ℝ) - 1) * vandermondeOddBound s m ≤ 2 * P + 2 * δ := by
    rw [hmax, mul_div_assoc', div_le_iff₀ hD_pos]
    have hid : (2 * P + 2 * δ) * D - 2 * (2 * (s : ℝ) - 1) * (P * Sb) =
        2 * (L - P) * (((s : ℝ) - 1) * (2 * Sb - L) + Sb) := by
      dsimp [D, δ]
      ring
    have hfac : 0 < ((s : ℝ) - 1) * (2 * Sb - L) + Sb := by nlinarith
    nlinarith
  have h2P : 2 * P ≤ log (π * (2 * (s : ℝ) - 1) / 2) + 2 / (2 * (s : ℝ) - 1) := by
    have hsq := log_le_log (pow_pos (base_pos s) 2) (base_sq_le s)
    rw [log_pow] at hsq
    have hm1_pos : (0 : ℝ) < 2 * (s : ℝ) - 1 := by linarith
    have hrew : π * ((s : ℝ) + 1 / 2) =
        (π * (2 * (s : ℝ) - 1) / 2) * (1 + 2 / (2 * (s : ℝ) - 1)) := by
      have hm1 : (2 * (s : ℝ) - 1) ≠ 0 := hm1_pos.ne'
      apply mul_right_cancel₀ hm1
      calc
        π * ((s : ℝ) + 1 / 2) * (2 * (s : ℝ) - 1)
          = (π * (2 * (s : ℝ) - 1) / 2) * ((2 * (s : ℝ) - 1) + 2) := by ring
        _ = (π * (2 * (s : ℝ) - 1) / 2) *
            ((1 + 2 / (2 * (s : ℝ) - 1)) * (2 * (s : ℝ) - 1)) := by
              congr 1
              field_simp [hm1]
        _ = (π * (2 * (s : ℝ) - 1) / 2) * (1 + 2 / (2 * (s : ℝ) - 1)) *
            (2 * (s : ℝ) - 1) := by ring
    have hf1 : (0 : ℝ) < π * (2 * (s : ℝ) - 1) / 2 := by positivity
    have hf2 : (0 : ℝ) < 1 + 2 / (2 * (s : ℝ) - 1) := by positivity
    rw [hrew, log_mul hf1.ne' hf2.ne'] at hsq
    have hlog1 := log_le_sub_one_of_pos hf2
    dsimp [P]
    linarith
  have h2δ : 2 * δ ≤ 2 * (m : ℝ) / (2 * (s : ℝ) + 1) := by
    have hle := log_base_add_sub_le s m
    rw [mul_div_assoc]
    dsimp [δ, L, P]
    linarith
  have hex := odd_sqrt_excess hs
  dsimp [m] at h2δ
  linarith

/-- Unified all-order asymptotic rate upper bound for binary `h`-subset-sum designs (`h ≥ 3`),
eliminating the `+1` constant of the classical binomial Shannon-entropy bound. -/
theorem tests_asymptotic_rate {h : ℕ} {r : ℝ} (hh : 3 ≤ h)
    (hr : (log (π * (h : ℝ) / 2) + 3 / √(h : ℝ)) / (2 * (h : ℝ)) < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Tests h f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * r) := by
  rcases Nat.even_or_odd' h with ⟨k, rfl | rfl⟩
  · have hk2 : 2 ≤ k := by omega
    have hle := even_bound_asymptotic_le hk2
    have hcast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
    rw [hcast] at hr
    exact even_tests_vandermonde_rate hk2 (by omega : 1 ≤ Nat.sqrt k + 1) (hle.trans_lt hr)
  · let s : ℕ := k + 1
    have hs2 : 2 ≤ s := by dsimp [s]; omega
    have hh_eq : 2 * k + 1 = 2 * s - 1 := by dsimp [s]; omega
    have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (s : ℝ) - 1 := by
      dsimp [s]
      push_cast
      ring
    rw [hcast] at hr
    obtain ⟨N, hN⟩ := odd_vandermonde_rate hs2 (by omega : 1 ≤ Nat.sqrt s + 1)
      ((odd_bound_asymptotic_le hs2).trans_lt hr)
    exact ⟨N, fun n hn A _ f hf ↦ hN n hn A f (hh_eq ▸ hf)⟩

end TruthMines.VandermondeSums
