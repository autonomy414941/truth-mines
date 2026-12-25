module

public import TruthMines.Results.RandomTranslateCoverage.Scales
public import TruthMines.Results.RandomTranslateCoverage.RareRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exceptional rows dominate the candidate count
-/

@[expose] public section

namespace TruthMines.Results.RandomTranslateCoverage

open Finset Real
open scoped BigOperators Pointwise

noncomputable section


/-- Simultaneous test on a hidden block Q. All candidates use the same
earlier rows P and later residual weight W. -/
def Replaces {N : ℕ} [NeZero N] (rep : Finset (ZMod N) → Finset (ZMod N))
    (W : ZMod N → ℝ) (P Q : Finset (ZMod N)) (T g ξ : ℝ) : Prop :=
  ∀ B : Finset (ZMod N), B.card ≤ T → PrivateSurplus W P B g →
    hitMean (residual W P B) Q B ≤ hitMean (residual W P B) Q (rep B) + ξ

namespace Window
variable {N : ℕ} [NeZero N] {k L h C T u : ℝ}
variable (w : Window N k L h C T u)
include w

omit [NeZero N] in
lemma inv_power : k ^ (-1 / 8 : ℝ) = 1 / u := by
  rw [rpow_def_of_pos w.kp, ← w.eu, one_div, ← exp_neg, ← w.ek, log_exp]
  congr 1
  ring

omit [NeZero N] in
lemma energy_margin : 32 * C ^ 2 ≤ u * tolerance C h ^ 2 := by
  obtain ⟨_,hhl,hl,h16,_,_,_,_,_,_,_⟩ := w.sizes
  have hc := w.cp
  have hL := w.lp
  have hu := w.up
  have hx := w.tol.2.2
  calc
    _ ≤ 32 * L ^ 2 := by have := w.c_le.trans hhl; gcongr
    _ ≤ u * (1/L)^2 := by
      have hh : 32 * L ^ 4 ≤ u := calc
        _ ≤ L * L ^ 4 := by gcongr; linarith
        _ = L ^ 5 := by ring
        _ ≤ _ := (pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide : 5 ≤ (16 : ℕ))).trans h16
      field_simp
      linarith only [hh]
    _ ≤ _ := by gcongr

private lemma exceptional_size :
    (2 * T * k ^ (-1 / 8 : ℝ)) ^ 2 * N ≤
      (⌊(N : ℝ) / u⌋₊ : ℝ) * (tolerance C h * N / (2 * k)) ^ 2 := by
  have hk := w.kp
  have hu := w.up
  have hn := NeZero.pos N
  have hu' : 2 * u ≤ (N : ℝ) := by
    obtain ⟨_,_,_,_,_,_,hl,_,hku,_,_⟩ := w.sizes
    nlinarith [w.hN]
  have he : N / (2 * u) ≤ (⌊(N : ℝ) / u⌋₊ : ℝ) := by
    rw [show (N : ℝ) / (2 * u) = (N / u) / 2 by ring]
    linarith [(le_div_iff₀ hu).mpr hu', Nat.lt_floor_add_one ((N : ℝ)/u)]
  apply le_trans _ (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  rw [w.inv_power, w.ht]
  field_simp
  linarith only [w.energy_margin]

omit [NeZero N] in
private lemma many_rows {q : ℕ} (hq : k * tolerance C h / (2 * C) ≤ q) :
    T * h ^ 4 + k + k ≤ q * (L / 8) := by
  have hk := w.kp
  have hc := w.cp
  have hh := w.hh
  have hp := w.hp
  have ht := w.tp
  have hl := w.lp
  have hkT := w.budget.1
  have h₁ : T * h ^ 4 + k + k ≤ 3 * T * h ^ 4 := by
    linarith [le_mul_of_one_le_right ht.le (one_le_pow₀ (n := 4) w.sizes.1)]
  have h₂ : 48 * C ^ 2 ≤ h ^ 6 := by
    calc
      _ ≤ h * h ^ 2 := by have := w.c_le; gcongr; linarith
      _ = h ^ 3 := by ring
      _ ≤ _ := pow_le_pow_right₀ w.sizes.1 (by decide)
  apply h₁.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ L / 8))
  rw [w.ht, tolerance]
  have hr := w.range
  rw [two_mul,exp_add,← sq] at hr
  have hg := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ N * exp C ^ 2 * h ^ 14 by positivity)
  field_simp
  linarith only [hr,hg]

omit [NeZero N] in
private lemma masks {s e q : ℕ} (hs : (s : ℝ) ≤ k) (he : e ≤ N / u)
    (hq : k * tolerance C h / (2 * C) ≤ q) :
    exp (T * h ^ 4) * ((s.choose q : ℝ) * ((e : ℝ) ^ q * N ^ (s-q))) ≤
      (N : ℝ) ^ s * exp (-k) := by
  by_cases hh : q ≤ s
  · have hc : (s.choose q : ℝ) ≤ exp k := by
      apply (Nat.cast_le.mpr (Nat.choose_le_two_pow s q)).trans
      push_cast
      apply le_trans _ (exp_le_exp.mpr hs)
      rw [← mul_one (s : ℝ), exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp 1]) _
    have hm : (e : ℝ) ^ q * N ^ (s-q) ≤ (N : ℝ) ^ s * exp (-(q * (L/8))) := by
      rw [exp_neg, exp_nat_mul, w.eu, ← div_eq_mul_inv]
      apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he q)
        (by positivity : 0 ≤ (N : ℝ) ^ (s-q))).trans_eq
      rw [div_pow, div_mul_eq_mul_div, ← pow_add, Nat.add_sub_of_le hh]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul hc hm (by positivity) (exp_pos k).le)
      (exp_pos _).le).trans
    rw [show exp (T * h ^ 4) * (exp k * ((N : ℝ)^s * exp (-(q * (L / 8))))) =
      (N : ℝ)^s * (exp (T * h ^ 4) * exp k * exp (-(q * (L / 8)))) by ring,
      ← exp_add, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact exp_le_exp.mpr (by linarith [w.many_rows hq])
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hh), Nat.cast_zero, zero_mul, mul_zero]
    positivity


/-- Conditional only on the outside data. No independence of the winning
candidate and the hidden block is assumed. -/
theorem hidden_test {s : ℕ} (hs : (s : ℝ) ≤ k)
    (rep : Finset (ZMod N) → Finset (ZMod N))
    (hf : ∀ B j, ‖phaseSum B j - phaseSum (rep B) j‖ ≤ 2 * B.card * k ^ (-1 / 8 : ℝ))
    (W : ZMod N → ℝ) (P : Finset (ZMod N)) (hP : P.card ≤ k)
    (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1) (hp : Regular P k L) :
    Typically (fun y : Word N s => Function.Injective y →
      Replaces rep W P (univ.image y) T (k / L) (tolerance C h)) (exp (-k)) := by
  classical
  intro bad hb
  let ξ := tolerance C h
  let I := univ.filter fun B : Finset (ZMod N) =>
    B.card ≤ T ∧ PrivateSurplus W P B (k / L)
  let r := ξ * N / (2 * k)
  let q := ⌈k * ξ / (2 * C)⌉₊
  let e := ⌊(N : ℝ) / u⌋₊
  have hI (B) (hB : B ∈ I) := (mem_filter.mp hB).2
  have hk := w.kp
  have hu := w.up
  have hc := w.cp
  have hn := NeZero.pos N
  have ht := w.tp
  have hξ : 0 < ξ := w.tol.1
  have hr : 0 < r := by unfold r; positivity
  have hq (B) (hB : B ∈ I) (j : ℕ) (hj : j < q) :
      s * r + j * (B.card : ℝ) ≤ ξ * N := by
    have hu' := (Nat.lt_ceil.mp hj).le
    apply (add_le_add (mul_le_mul_of_nonneg_right hs hr.le)
      (mul_le_mul hu' (hI B hB).1 (by positivity) (by positivity))).trans_eq
    rw [w.ht]
    unfold r
    field_simp
    ring
  have hbad (y) (hy : y ∈ bad) : Function.Injective y ∧ ∃ B ∈ I,
      hitMean (residual W P B) (univ.image y) (rep B) + ξ <
        hitMean (residual W P B) (univ.image y) B := by
    obtain ⟨hi,h⟩ := not_forall.mp (hb y hy)
    unfold Replaces at h
    push Not at h
    obtain ⟨B,h₁,h₂,h₃⟩ := h
    exact ⟨hi,B,mem_filter.mpr ⟨mem_univ _,h₁,h₂⟩,h₃⟩
  have hb' := replacement_failure_count I (residual W P) (fun B => B) rep hr w.exceptional_size
    (fun B _ => residual_bound W P B hW) (fun B hB j => (hf B j).trans (by
      have := (hI B hB).1
      gcongr)) hq bad hbad
  rw [word_size]
  apply (Nat.cast_le.mpr hb').trans
  push_cast
  apply le_trans _ (w.masks hs (e := e) (q := q) (Nat.floor_le (by positivity)) (Nat.le_ceil _))
  exact mul_le_mul_of_nonneg_right (w.private_bound W P hP hW hp I hI) (by positivity)

end Window

end

end TruthMines.Results.RandomTranslateCoverage
