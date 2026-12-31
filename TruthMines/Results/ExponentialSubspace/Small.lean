module

public import TruthMines.Results.ExponentialSubspace.Tail
import Mathlib.Tactic.GCongr

/-! # Integrality forces exact vanishing -/

@[expose] public section
noncomputable section

namespace TruthMines.ExponentialSubspace

open TruthMines.Core.NumberTheory.Transcendence.Shared.RationalIntegers

open Module Finset Filter
open scoped Nat

variable {N K R B : ℕ} {F L H : ℝ}

private lemma eventually_small (hr : N+K+1 ≤ R*B) (d : ℕ) (hF : 0 ≤ F)
    (hL : 1 ≤ L) (hH : 1 ≤ H) :
    ∀ᶠ t : ℕ in atTop, ∀ k, k < K*t →
      ‖(((N*t)! : ℚ) * (d : ℚ)^k)‖ *
        ((F * L^t * H^(k+1) * (t : ℝ)^k) * Real.exp (t * H)) < (t : ℝ)^(R*t*B) := by
  let D := ‖(d : ℚ)‖ + 1
  let C := (N : ℝ)^N * D^K * (F+1) * L * H^K * Real.exp H
  have hd : 1 ≤ D := by unfold D; simp
  have hc : 0 ≤ C := by unfold C; positivity
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop C)]
    with t ht ht'
  intro k hk
  have ht1 : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have hfac : ‖((N*t)! : ℚ)‖ ≤ ((N : ℝ)*t)^(N*t) := by
    rw [← Rat.norm_cast_real, Rat.cast_natCast, Real.norm_of_nonneg (by positivity)]
    exact_mod_cast Nat.factorial_le_pow (N*t)
  have he : ‖(d : ℚ)‖^k ≤ D^(K*t) :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right zero_le_one) _).trans
      (pow_le_pow_right₀ hd hk.le)
  have hf : F ≤ (F+1)^t := (le_add_of_nonneg_right zero_le_one).trans
    (le_self_pow₀ (by linarith) ht.ne')
  rw [norm_mul, norm_pow, Real.exp_nat_mul]
  calc
    _ ≤ (((N : ℝ)*t)^(N*t) * D^(K*t)) *
        (((F+1)^t * L^t * H^(K*t) * (t : ℝ)^(K*t)) * (Real.exp H)^t) := by
          gcongr
          omega
    _ = C^t * (t : ℝ)^((N+K)*t) := by
      simp only [C, mul_pow, ← pow_mul, add_mul, pow_add]
      ring
    _ < (t : ℝ)^t * (t : ℝ)^((N+K)*t) := by
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ ht' hc ht.ne') (by positivity)
    _ ≤ _ := by
      rw [← pow_add]
      apply pow_le_pow_right₀ ht1
      calc
        _ = (N+K+1)*t := by ring
        _ ≤ R*B*t := Nat.mul_le_mul_right _ hr
        _ = _ := by ring

variable {V I J : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [Fintype I] [Fintype J] {A : End ℚ V} {f : J → Dual ℚ V} {e : Basis I ℚ V}
  {b : J → ℕ} {M : ℝ}

/-- The uniform conclusion is for every rational functional integral on a
fixed lattice. Both the functional and its representation may vary with t. -/
lemma Minimal.vanish (hm : Minimal A (tests f b) B)
    (hA : Split A) (hs : (tests f b).Spans)
    (hb : Budget (finrank ℚ V) (cost (tests f b)) B R N K)
    (e : Basis I ℚ V) (hM : 0 ≤ M) :
    ∀ᶠ t : ℕ in atTop, ∀ (y : Dual ℚ V) (z : J → ℂ),
      (∀ i, y (e i) ∈ integers) → Represents A (combine f z) y →
      (∀ j, (t : ℝ)^(R*t*B) * ‖z j‖ ≤ M * (t : ℝ)^(R*t*b j)) → y = 0 := by
  obtain ⟨d, H, hc⟩ := control e A f
  obtain ⟨L, hL, ha⟩ := auxiliary hc hs hb
  filter_upwards [eventually_gt_atTop 0,
    eventually_small hb.room d (mul_nonneg (Nat.cast_nonneg (Fintype.card J)) hM) hL hc.one]
    with t ht ht'
  intro y z hi hy hz
  obtain ⟨p, hp, hn, hpi, hpo, hv⟩ := ha t ht
  apply zero_estimate hA hs hm hb ht hp hn hv
  intro k hk
  have he := weighted_value hc ht (by positivity) hM (by positivity) hp hpo hv hz hy k
  let a := ((N*t)! : ℚ) * (d : ℚ)^k
  let v := value (N*t) 1 ((D A ^ k) p)
  have hd := hc.pos
  have hz' : a ≠ 0 := by unfold a; positivity
  have hu : ‖a * y v‖ < 1 := by
    apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ (t : ℝ)^(R*t*B) by positivity)
    rw [mul_one, norm_mul, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left he (norm_nonneg a)).trans_lt (ht' k hk)
  have hw : a * y v ∈ integers := by
    rw [← smul_eq_mul, ← map_smul]
    exact (hc.value_lattice hpi (N*t) k).map hi
  exact (mul_eq_zero.mp (integer_small hw hu)).resolve_left hz'

end TruthMines.ExponentialSubspace
