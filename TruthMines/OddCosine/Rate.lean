module

public import TruthMines.OddCosine.Budget
public import TruthMines.BinarySidon.Typical

/-!
# Closed-form cosine-kernel rate upper bound for all odd-order binary subset-sum designs
-/

@[expose] public section

noncomputable section

namespace TruthMines.OddCosine

open Finset Function Real Filter
open scoped Classical

open TruthMines.Core.InformationTheory.SubsetSum

def factorCost (s b : ℕ) : ℝ :=
  2 * labels s + (2 * penalty s b * ((2 * s : ℕ) : ℝ) ^ 2) ^ s

theorem cost_pos {s : ℕ} (hs : 2 ≤ s) (b : ℕ) : 0 < factorCost s b := by
  have hl := labels_nonneg s
  have hp := penalty_pos hs b
  have hs0 : (0 : ℝ) < (2 * s : ℕ) := by exact_mod_cast (show 0 < 2 * s by omega)
  unfold factorCost
  positivity

theorem cost_bound {s b n : ℕ} (hs : 2 ≤ s) (h : b ≤ n) :
    factorCost s b ≤ factorCost s 1 * ((n : ℝ) + 1) ^ s := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hs_tilt : 0 ≤ tilt s * betaCos s :=
    mul_nonneg (tilt_pos hs).le (betaCos_pos hs).le
  have hp : penalty s b ≤ penalty s 1 * ((n : ℝ) + 1) := by
    have hb : (b : ℝ) ≤ n := by exact_mod_cast h
    unfold penalty
    push_cast
    nlinarith
  have h1 : 2 * labels s ≤ 2 * labels s * ((n : ℝ) + 1) ^ s :=
    le_mul_of_one_le_right (by linarith [labels_nonneg s])
      (one_le_pow₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1))
  have hbase_nonneg : 0 ≤ 2 * penalty s b * ((2 * s : ℕ) : ℝ) ^ 2 := by
    have := (penalty_pos hs b).le
    positivity
  have h2 : (2 * penalty s b * ((2 * s : ℕ) : ℝ) ^ 2) ^ s ≤
      (2 * penalty s 1 * ((2 * s : ℕ) : ℝ) ^ 2) ^ s * ((n : ℝ) + 1) ^ s := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ hbase_nonneg
    have hsq : 0 ≤ ((2 * s : ℕ) : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  unfold factorCost
  linarith

theorem count_bound {s a b : ℕ} {A : Type} [Fintype A] (hs : 2 ≤ s)
    {f : A → Word (a + b)} (hc : Tests (2 * s - 1) f)
    (hm : exp ((b : ℝ) * SCos s) ≤ (Fintype.card A : ℝ) ^ (s - 1)) :
    (Fintype.card A : ℝ) ^ s ≤ base s ^ (a + b) / LCos s ^ b * factorCost s b := by
  let M : ℝ := Fintype.card A
  have hMs1 : 0 < M ^ (s - 1) := (exp_pos _).trans_le hm
  have hMne : M ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by omega : s - 1 ≠ 0)] at hMs1
    exact lt_irrefl 0 hMs1
  have hMpos : 0 < M := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hMne)
  let x (v : A) (i : Fin a) : Bool := f v (Fin.castAdd b i)
  let y (v : A) (i : Fin b) : Bool := f v (Fin.natAdd a i)
  have hsh : Shared s x y := Tests.shared (s := s) hc
  have hQ : Q s x y ≤ factorCost s b * M ^ s := by
    refine (upper_Q hs hsh).trans ?_
    have hl := labels_nonneg s
    have hterm1 : 2 * labels s * M * exp ((b : ℝ) * SCos s) ≤ 2 * labels s * M ^ s := by
      have hmul := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * labels s * M by positivity)
      have hpow : M * M ^ (s - 1) = M ^ s := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ s)]
      nlinarith
    have hterm2 : (2 * penalty s b * ((2 * s : ℕ) : ℝ) ^ 2 * M) ^ s =
        (2 * penalty s b * ((2 * s : ℕ) : ℝ) ^ 2) ^ s * M ^ s := mul_pow _ _ s
    unfold factorCost
    change 2 * labels s * M * exp ((b : ℝ) * SCos s) +
      (2 * penalty s b * ((2 * s : ℕ) : ℝ) ^ 2 * M) ^ s ≤ _
    linarith
  have hlow := (lower_card (by omega : 1 ≤ s) x y).trans
    (mul_le_mul_of_nonneg_left hQ (pow_nonneg (base_pos s).le a))
  change gammaCos s ^ b * M ^ (2 * s) ≤ base s ^ a * (factorCost s b * M ^ s) at hlow
  have hLpos : 0 < LCos s ^ b := pow_pos (LCos_pos (by omega)) b
  have hMs_pos : 0 < M ^ s := pow_pos hMpos s
  apply le_of_mul_le_mul_left _ hMs_pos
  apply le_of_mul_le_mul_left _ hLpos
  have hbg : LCos s ^ b = base s ^ b * gammaCos s ^ b := by
    rw [← mul_pow, base_mul_gammaCos]
  have h2s : M ^ s * M ^ s = M ^ (2 * s) := by
    rw [← pow_add, ← two_mul]
  have hmulb := mul_le_mul_of_nonneg_left hlow (pow_nonneg (base_pos s).le b)
  calc
    LCos s ^ b * (M ^ s * M ^ s)
      = base s ^ b * (gammaCos s ^ b * M ^ (2 * s)) := by rw [hbg, h2s]; ring
    _ ≤ base s ^ b * (base s ^ a * (factorCost s b * M ^ s)) := hmulb
    _ = LCos s ^ b * (M ^ s * (base s ^ (a + b) / LCos s ^ b * factorCost s b)) := by
        rw [pow_add]
        field_simp [hLpos.ne']

/-- Closed-form upper rate in nats for odd-order `(2s - 1)`-subset-sum designs obtained
from the `(s + 2)`-point discrete cosine phase distribution, taking the maximum of the
interior prefix-suffix balance rate and the pure cosine-suffix corner (`a = 0`, `b = n`). -/
def oddCosineBound (s : ℕ) : ℝ :=
  max (log (base s) * SCos s / ((s : ℝ) * SCos s + ((s : ℝ) - 1) * log (LCos s)))
    ((log (base s) - log (LCos s)) / (s : ℝ))

private theorem lengths {s : ℕ} (hs : 2 ≤ s) (n : ℕ) :
    ∃ a b : ℕ, n = a + b ∧
      (b : ℝ) * SCos s ≤ (n : ℝ) * (((s : ℝ) - 1) * oddCosineBound s) ∧
      base s ^ n / LCos s ^ b ≤ LCos s * exp ((n : ℝ) * oddCosineBound s) ^ s := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hs1 : 0 < (s : ℝ) - 1 := by linarith
  have hS : 0 < SCos s := SCos_pos hs
  have hL : 0 < LCos s := LCos_pos (by omega)
  have hlogL : 0 < log (LCos s) := log_pos (one_lt_LCos (by omega))
  have hlogB : 0 < log (base s) := log_pos (base_gt hs)
  let D : ℝ := (s : ℝ) * SCos s + ((s : ℝ) - 1) * log (LCos s)
  have hD : 0 < D := by dsimp [D]; positivity
  let R1 : ℝ := log (base s) * SCos s / D
  let R2 : ℝ := (log (base s) - log (LCos s)) / (s : ℝ)
  have hR1 : R1 ≤ oddCosineBound s := le_max_left R1 R2
  have hR2 : R2 ≤ oddCosineBound s := le_max_right R1 R2
  by_cases hfeas : ((s : ℝ) - 1) * log (base s) ≤ D
  · let frac : ℝ := ((s : ℝ) - 1) * log (base s) / D
    have hfrac0 : 0 ≤ frac := by dsimp [frac]; positivity
    have hfrac1 : frac ≤ 1 := (div_le_one hD).mpr hfeas
    let b : ℕ := ⌊(n : ℝ) * frac⌋₊
    have hb_le : (b : ℝ) ≤ (n : ℝ) * frac := Nat.floor_le (by positivity)
    have hbn : b ≤ n := by
      exact_mod_cast hb_le.trans (mul_le_of_le_one_right (Nat.cast_nonneg n) hfrac1)
    have hb_gt : (n : ℝ) * frac < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    refine ⟨n - b, b, (Nat.sub_add_cancel hbn).symm, ?_, ?_⟩
    · have hid1 : frac * SCos s = ((s : ℝ) - 1) * R1 := by
        dsimp [frac, R1]
        field_simp [hD.ne']
      calc
        (b : ℝ) * SCos s ≤ ((n : ℝ) * frac) * SCos s :=
          mul_le_mul_of_nonneg_right hb_le hS.le
        _ = (n : ℝ) * (frac * SCos s) := by ring
        _ = (n : ℝ) * (((s : ℝ) - 1) * R1) := by rw [hid1]
        _ ≤ (n : ℝ) * (((s : ℝ) - 1) * oddCosineBound s) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR1 hs1.le) (Nat.cast_nonneg n)
    · have hid2 : log (base s) - frac * log (LCos s) = (s : ℝ) * R1 := by
        dsimp [frac, R1, D]
        field_simp [hD.ne']
        ring
      apply (log_le_log_iff (div_pos (pow_pos (base_pos s) n) (pow_pos hL b))
        (mul_pos hL (pow_pos (exp_pos _) s))).mp
      rw [log_div (pow_pos (base_pos s) n).ne' (pow_pos hL b).ne', log_pow, log_pow,
        log_mul hL.ne' (pow_pos (exp_pos _) s).ne', log_pow, log_exp]
      have hmulL : ((n : ℝ) * frac - 1) * log (LCos s) ≤ (b : ℝ) * log (LCos s) :=
        mul_le_mul_of_nonneg_right (by linarith) hlogL.le
      have hR1_mul : (n : ℝ) * ((s : ℝ) * R1) ≤ (s : ℝ) * ((n : ℝ) * oddCosineBound s) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR1 hs0.le) (Nat.cast_nonneg n)
        linarith
      calc
        (n : ℝ) * log (base s) - (b : ℝ) * log (LCos s)
          ≤ (n : ℝ) * log (base s) - ((n : ℝ) * frac - 1) * log (LCos s) := by linarith
        _ = log (LCos s) + (n : ℝ) * (log (base s) - frac * log (LCos s)) := by ring
        _ = log (LCos s) + (n : ℝ) * ((s : ℝ) * R1) := by rw [hid2]
        _ ≤ log (LCos s) + (s : ℝ) * ((n : ℝ) * oddCosineBound s) := by linarith
  · refine ⟨0, n, (Nat.zero_add n).symm, ?_, ?_⟩
    · have hS_le : SCos s ≤ ((s : ℝ) - 1) * R2 := by
        dsimp [R2]
        rw [mul_div_assoc', le_div_iff₀ hs0]
        dsimp [D] at hfeas
        linarith
      calc
        (n : ℝ) * SCos s ≤ (n : ℝ) * (((s : ℝ) - 1) * R2) :=
          mul_le_mul_of_nonneg_left hS_le (Nat.cast_nonneg n)
        _ ≤ (n : ℝ) * (((s : ℝ) - 1) * oddCosineBound s) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR2 hs1.le) (Nat.cast_nonneg n)
    · apply (log_le_log_iff (div_pos (pow_pos (base_pos s) n) (pow_pos hL n))
        (mul_pos hL (pow_pos (exp_pos _) s))).mp
      rw [log_div (pow_pos (base_pos s) n).ne' (pow_pos hL n).ne', log_pow, log_pow,
        log_mul hL.ne' (pow_pos (exp_pos _) s).ne', log_pow, log_exp]
      have hid2 : log (base s) - log (LCos s) = (s : ℝ) * R2 := by
        dsimp [R2]
        field_simp [hs0.ne']
      have hR2_mul : (n : ℝ) * ((s : ℝ) * R2) ≤ (s : ℝ) * ((n : ℝ) * oddCosineBound s) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR2 hs0.le) (Nat.cast_nonneg n)
        linarith
      calc
        (n : ℝ) * log (base s) - (n : ℝ) * log (LCos s)
          = (n : ℝ) * (log (base s) - log (LCos s)) := by ring
        _ = (n : ℝ) * ((s : ℝ) * R2) := by rw [hid2]
        _ ≤ log (LCos s) + (s : ℝ) * ((n : ℝ) * oddCosineBound s) := by linarith

/-- Every family of binary `(2s - 1)`-subset-sum designs (`s ≥ 2`) has asymptotic
cardinality at most `exp (n * r)` for every `r > oddCosineBound s`. -/
theorem odd_cosine_rate {s : ℕ} {r : ℝ} (hs : 2 ≤ s) (hr : oddCosineBound s < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Tests (2 * s - 1) f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * r) := by
  let K0 : ℝ := LCos s * factorCost s 1
  have hL : 0 < LCos s := LCos_pos (by omega)
  have hK0 : 0 < K0 := mul_pos hL (cost_pos hs 1)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  apply eventually_atTop.1
  filter_upwards [BinarySidon.exponential_decay s (mul_pos hs0 (sub_pos.mpr hr))
    (inv_pos.mpr hK0)] with n hn
  intro A _ f hf
  by_cases hm : (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * oddCosineBound s)
  · exact hm.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.le (Nat.cast_nonneg n)))
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _),
    inv_mul_eq_div, le_div_iff₀ hK0, mul_comm] at hn
  obtain ⟨a, b, hnab, hbS, hhead⟩ := lengths hs n
  have hMs1 : exp ((b : ℝ) * SCos s) ≤ (Fintype.card A : ℝ) ^ (s - 1) := by
    have hgt : exp ((n : ℝ) * oddCosineBound s) ≤ Fintype.card A := (lt_of_not_ge hm).le
    calc
      exp ((b : ℝ) * SCos s)
        ≤ exp ((n : ℝ) * (((s : ℝ) - 1) * oddCosineBound s)) := exp_le_exp.mpr hbS
      _ = exp (((s - 1 : ℕ) : ℝ) * ((n : ℝ) * oddCosineBound s)) := by
          rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
          ring_nf
      _ = exp ((n : ℝ) * oddCosineBound s) ^ (s - 1) := exp_nat_mul _ (s - 1)
      _ ≤ (Fintype.card A : ℝ) ^ (s - 1) := pow_le_pow_left₀ (exp_pos _).le hgt (s - 1)
  have hcnt : (Fintype.card A : ℝ) ^ s ≤ base s ^ n / LCos s ^ b * factorCost s b := by
    subst n
    exact count_bound hs hf hMs1
  have hcost : LCos s * factorCost s b ≤ K0 * ((n : ℝ) + 1) ^ s := by
    dsimp [K0]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (cost_bound hs (show b ≤ n by omega)) hL.le
  apply le_of_pow_le_pow_left₀ (show s ≠ 0 by omega) (by positivity)
  refine hcnt.trans ((mul_le_mul_of_nonneg_right hhead (cost_pos hs b).le).trans ?_)
  rw [mul_right_comm (LCos s)]
  refine (mul_le_mul_of_nonneg_right (hcost.trans hn) (by positivity)).trans_eq ?_
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  congr 1
  ring

end TruthMines.OddCosine
