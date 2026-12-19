module

public import Mathlib.Analysis.ODE.ExistUnique
public import TruthMines.VacuumTrappedSurfaces.VacuumSeed
public import TruthMines.WeakCosmicCensorship.TrapFreeSeedCert

/-!
# Globally Non-Trapped Asymptotically Flat `C^∞` Einstein Vacuum Radial Seed (`alpha0 = 12/25`)

This module bridges the pure-integer 221-segment Chebyshev–Sylvester ODE certificate on `[0, 10]`
(`TrapFreeSeedCert.lean`, `checkAllTfSegs_eq_true` and `finalTfState_eq`) to the global `C^∞`
radial Einstein vacuum trajectory `(tfSigma, tfIsig, tfS1, tfQS1Sq, tfW, tfPi, tfT, tfRho)` with
core Kasner amplitude `alpha0 = 12 / 25` (`S₁(0) = -36 / 25`), proves positive invariance of the
6-face asymptotic box `B_{≥ 10} = [99/100, 101/100] × [-5, 3/2] × [-18/1000, -33/2000]` on `[10, ∞)`
with strictly positive ADM mass (`tfMassRaw > 0`), and instantiates the asymptotically flat 3D
Einstein vacuum seed `trapFreeAfSeed : SeedDecay4`.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Metric Set
open TruthMines.VacuumTrappedSurfaces
open scoped ContDiff NNReal Real Topology

namespace TruthMines.WeakCosmicCensorship

/-! ### 1. Directed Taylor `exp` enclosures and `floorScale4Div25` Chebyshev truncation soundness -/

private lemma cast_factInt_tf (m : Nat) : (factInt m : ℝ) = (m.factorial : ℝ) := by
  induction m with
  | zero => simp [factInt]
  | succ m ih =>
    simp only [factInt, Nat.factorial_succ]
    push_cast [ih]
    ring

private lemma factInt_pos_tf (m : Nat) : (0 : Int) < factInt m := by
  have h : (0 : ℝ) < (factInt m : ℝ) := by
    rw [cast_factInt_tf]; exact_mod_cast Nat.factorial_pos m
  exact_mod_cast h

private lemma cast_sumRangeInt_tf (n : Nat) (f : Nat → Int) :
    ((sumRangeInt n f : Int) : ℝ) = ∑ m ∈ Finset.range n, ((f m : Int) : ℝ) := by
  induction n with
  | zero => simp [sumRangeInt]
  | succ n ih =>
    simp only [sumRangeInt, Finset.sum_range_succ, ← ih]
    push_cast; ring

private lemma expTaylor13_div_two_bounds {Dz : Int} (hDz : 0 < Dz) (num : Int)
    (hnum : 2 * |num| ≤ Dz) :
    (((sumRangeInt 13 (fun m => edivLo (seedS * (num ^ m)) (factInt m * (Dz ^ m))) - 1 : Int)) : ℝ) /
        (seedS : ℝ) ≤ Real.exp ((num : ℝ) / (Dz : ℝ)) ∧
    Real.exp ((num : ℝ) / (Dz : ℝ)) ≤
      (((sumRangeInt 13 (fun m => edivHi (seedS * (num ^ m)) (factInt m * (Dz ^ m))) + 1 : Int)) : ℝ) /
        (seedS : ℝ) := by
  set x : ℝ := (num : ℝ) / (Dz : ℝ)
  have hDzR : (0 : ℝ) < (Dz : ℝ) := by exact_mod_cast hDz
  have hSR : (0 : ℝ) < (seedS : ℝ) := seedS_pos
  have hx_half : |x| ≤ (1 / 2 : ℝ) := by
    dsimp only [x]
    rw [abs_div, abs_of_pos hDzR, div_le_iff₀ hDzR]
    have hnumR : 2 * |(num : ℝ)| ≤ (Dz : ℝ) := by
      have : ((2 * |num| : Int) : ℝ) ≤ (Dz : ℝ) := by exact_mod_cast hnum
      push_cast at this; exact this
    linarith
  have hx1 : |x| ≤ 1 := hx_half.trans (by norm_num)
  have hrem : |Real.exp x - ∑ m ∈ Finset.range 13, x ^ m / (m.factorial : ℝ)| ≤
      1 / (seedS : ℝ) := by
    have hb := Real.exp_bound hx1 (n := 13) (by decide)
    have hpow : |x| ^ 13 ≤ (1 / 2 : ℝ) ^ 13 :=
      pow_le_pow_left₀ (abs_nonneg x) hx_half 13
    calc |Real.exp x - ∑ m ∈ Finset.range 13, x ^ m / (m.factorial : ℝ)|
        ≤ |x| ^ 13 * ((Nat.succ 13 : ℝ) / ((Nat.factorial 13 : ℝ) * (13 : ℝ))) := hb
      _ ≤ (1 / 2 : ℝ) ^ 13 * ((Nat.succ 13 : ℝ) / ((Nat.factorial 13 : ℝ) * (13 : ℝ))) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ 1 / (seedS : ℝ) := by norm_num [Nat.factorial, seedS]
  have hterm_eq : ∀ m : Nat,
      (((seedS * (num ^ m) : Int) : ℝ) / ((factInt m * (Dz ^ m) : Int) : ℝ)) / (seedS : ℝ) =
        x ^ m / (m.factorial : ℝ) := by
    intro m
    dsimp only [x]
    have hfm : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
    push_cast
    rw [cast_factInt_tf, div_pow]
    field_simp [ne_of_gt hSR, ne_of_gt hDzR, hfm]
  have hsum_lo :
      (((sumRangeInt 13 (fun m => edivLo (seedS * (num ^ m)) (factInt m * (Dz ^ m))) : Int)) : ℝ) /
        (seedS : ℝ) ≤ ∑ m ∈ Finset.range 13, x ^ m / (m.factorial : ℝ) := by
    rw [cast_sumRangeInt_tf, Finset.sum_div]
    refine Finset.sum_le_sum fun m _ => ?_
    have hd_pos : (0 : Int) < factInt m * (Dz ^ m) := mul_pos (factInt_pos_tf m) (pow_pos hDz m)
    have hlo := div_le_div_of_nonneg_right
      (edivLo_le_div (seedS * (num ^ m)) (factInt m * (Dz ^ m)) hd_pos) (le_of_lt hSR)
    rwa [hterm_eq m] at hlo
  have hsum_hi :
      ∑ m ∈ Finset.range 13, x ^ m / (m.factorial : ℝ) ≤
        (((sumRangeInt 13 (fun m => edivHi (seedS * (num ^ m)) (factInt m * (Dz ^ m))) : Int)) : ℝ) /
          (seedS : ℝ) := by
    rw [cast_sumRangeInt_tf, Finset.sum_div]
    refine Finset.sum_le_sum fun m _ => ?_
    have hd_pos : (0 : Int) < factInt m * (Dz ^ m) := mul_pos (factInt_pos_tf m) (pow_pos hDz m)
    have hhi := div_le_div_of_nonneg_right
      (div_le_edivHi (seedS * (num ^ m)) (factInt m * (Dz ^ m)) hd_pos) (le_of_lt hSR)
    rwa [hterm_eq m] at hhi
  have habs := abs_le.mp hrem
  constructor
  · rw [Int.cast_sub, Int.cast_one, sub_div]; linarith [habs.1]
  · rw [Int.cast_add, Int.cast_one, add_div]; linarith [habs.2]

private lemma edivLo_sq_seedS_step {a : Int} {r : ℝ} (ha : 0 ≤ a)
    (h : (a : ℝ) / (seedS : ℝ) ≤ r) :
    0 ≤ edivLo (a * a) seedS ∧ ((edivLo (a * a) seedS : Int) : ℝ) / (seedS : ℝ) ≤ r ^ 2 := by
  have hS : (0 : Int) < seedS := by decide
  have hSR : (0 : ℝ) < (seedS : ℝ) := seedS_pos
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) / (seedS : ℝ) := div_nonneg (by exact_mod_cast ha) (le_of_lt hSR)
  refine ⟨Int.ediv_nonneg (mul_nonneg ha ha) (le_of_lt hS), ?_⟩
  have h1 := div_le_div_of_nonneg_right (edivLo_le_div (a * a) seedS hS) (le_of_lt hSR)
  have h2 : (((a * a : Int) : ℝ) / (seedS : ℝ)) / (seedS : ℝ) = ((a : ℝ) / (seedS : ℝ)) ^ 2 := by
    push_cast; ring
  rw [h2] at h1
  exact h1.trans (pow_le_pow_left₀ ha_nn h 2)

private lemma edivHi_sq_seedS_step {a : Int} {r : ℝ} (hr : 0 ≤ r)
    (h : r ≤ (a : ℝ) / (seedS : ℝ)) :
    r ^ 2 ≤ ((edivHi (a * a) seedS : Int) : ℝ) / (seedS : ℝ) := by
  have hS : (0 : Int) < seedS := by decide
  have hSR : (0 : ℝ) < (seedS : ℝ) := seedS_pos
  have hsq := pow_le_pow_left₀ hr h 2
  have h1 := div_le_div_of_nonneg_right (div_le_edivHi (a * a) seedS hS) (le_of_lt hSR)
  have h2 : (((a * a : Int) : ℝ) / (seedS : ℝ)) / (seedS : ℝ) = ((a : ℝ) / (seedS : ℝ)) ^ 2 := by
    push_cast; ring
  rw [h2] at h1
  exact hsq.trans h1

lemma tfExp16SBounds_spec {z100Lo z100Hi : Int} {z : ℝ}
    (hLo_abs : |z100Lo| ≤ 800 * tfTDen)
    (hHi_abs : |z100Hi| ≤ 800 * tfTDen)
    (hzLo : (z100Lo : ℝ) / (100 * (tfTDen : ℝ)) ≤ z)
    (hzHi : z ≤ (z100Hi : ℝ) / (100 * (tfTDen : ℝ)))
    (hqPos : 0 < (tfExp16SBounds z100Lo z100Hi).1) :
    (((tfExp16SBounds z100Lo z100Hi).1 : Int) : ℝ) / (seedS : ℝ) ≤
        (142884 / 15625 : ℝ) * Real.exp z ∧
      (142884 / 15625 : ℝ) * Real.exp z ≤
        (((tfExp16SBounds z100Lo z100Hi).2 : Int) : ℝ) / (seedS : ℝ) := by
  unfold tfExp16SBounds at hqPos ⊢
  dsimp only at hqPos ⊢
  set elo : Int :=
    sumRangeInt 13 (fun m => edivLo (seedS * (z100Lo ^ m)) (factInt m * (tfDz ^ m))) - 1
  set ehi : Int :=
    sumRangeInt 13 (fun m => edivHi (seedS * (z100Hi ^ m)) (factInt m * (tfDz ^ m))) + 1
  have hnot_le : ¬ elo ≤ 0 := fun hle => by simp only [hle, ↓reduceIte] at hqPos; exact lt_irrefl 0 hqPos
  simp only [hnot_le, ↓reduceIte]
  have helo_nn : 0 ≤ elo := le_of_lt (lt_of_not_ge hnot_le)
  have hSR : (0 : ℝ) < (seedS : ℝ) := seedS_pos
  have hDz : (0 : Int) < tfDz := by decide
  have hlo1 := (expTaylor13_div_two_bounds hDz z100Lo (by unfold tfDz; omega)).1
  have hhi1 := (expTaylor13_div_two_bounds hDz z100Hi (by unfold tfDz; omega)).2
  have hexp_lo : (elo : ℝ) / (seedS : ℝ) ≤ Real.exp (z / 16) := by
    have hz16 : (z100Lo : ℝ) / (tfDz : ℝ) ≤ z / 16 := by
      have hEq : (z100Lo : ℝ) / (tfDz : ℝ) = ((z100Lo : ℝ) / (100 * (tfTDen : ℝ))) / 16 := by
        norm_num [tfDz, tfTDen]; ring
      rw [hEq]; exact div_le_div_of_nonneg_right hzLo (by norm_num)
    exact hlo1.trans (Real.exp_le_exp.mpr hz16)
  have hexp_hi : Real.exp (z / 16) ≤ (ehi : ℝ) / (seedS : ℝ) := by
    have hz16 : z / 16 ≤ (z100Hi : ℝ) / (tfDz : ℝ) := by
      have hEq : (z100Hi : ℝ) / (tfDz : ℝ) = ((z100Hi : ℝ) / (100 * (tfTDen : ℝ))) / 16 := by
        norm_num [tfDz, tfTDen]; ring
      rw [hEq]; exact div_le_div_of_nonneg_right hzHi (by norm_num)
    exact (Real.exp_le_exp.mpr hz16).trans hhi1
  obtain ⟨h2nn, h2lo⟩ := edivLo_sq_seedS_step helo_nn hexp_lo
  obtain ⟨h4nn, h4lo⟩ := edivLo_sq_seedS_step h2nn h2lo
  obtain ⟨h8nn, h8lo⟩ := edivLo_sq_seedS_step h4nn h4lo
  obtain ⟨_, h16lo⟩ := edivLo_sq_seedS_step h8nn h8lo
  have h2hi := edivHi_sq_seedS_step (le_of_lt (Real.exp_pos _)) hexp_hi
  have h4hi := edivHi_sq_seedS_step (sq_nonneg _) h2hi
  have h8hi := edivHi_sq_seedS_step (sq_nonneg _) h4hi
  have h16hi := edivHi_sq_seedS_step (sq_nonneg _) h8hi
  have hexp16 : Real.exp z = ((((Real.exp (z / 16)) ^ 2) ^ 2) ^ 2) ^ 2 := by
    have h16 : z = (2 : ℕ) * ((2 : ℕ) * ((2 : ℕ) * ((2 : ℕ) * (z / 16)))) := by push_cast; ring
    conv_lhs => rw [h16, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul]
  rw [← hexp16] at h16lo h16hi
  set e16Lo := edivLo (edivLo (edivLo (edivLo (elo * elo) seedS * edivLo (elo * elo) seedS) seedS *
    edivLo (edivLo (elo * elo) seedS * edivLo (elo * elo) seedS) seedS) seedS *
    edivLo (edivLo (edivLo (elo * elo) seedS * edivLo (elo * elo) seedS) seedS *
    edivLo (edivLo (elo * elo) seedS * edivLo (elo * elo) seedS) seedS) seedS) seedS
  set e16Hi := edivHi (edivHi (edivHi (edivHi (ehi * ehi) seedS * edivHi (ehi * ehi) seedS) seedS *
    edivHi (edivHi (ehi * ehi) seedS * edivHi (ehi * ehi) seedS) seedS) seedS *
    edivHi (edivHi (edivHi (ehi * ehi) seedS * edivHi (ehi * ehi) seedS) seedS *
    edivHi (edivHi (ehi * ehi) seedS * edivHi (ehi * ehi) seedS) seedS) seedS) seedS
  constructor
  · have h1 := div_le_div_of_nonneg_right
      (edivLo_le_div (142884 * e16Lo) 15625 (by decide)) (le_of_lt hSR)
    have h2 : (((142884 * e16Lo : Int) : ℝ) / ((15625 : Int) : ℝ)) / (seedS : ℝ) =
        (142884 / 15625 : ℝ) * ((e16Lo : ℝ) / (seedS : ℝ)) := by push_cast; ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h16lo (by norm_num))
  · have h1 := div_le_div_of_nonneg_right
      (div_le_edivHi (142884 * e16Hi) 15625 (by decide)) (le_of_lt hSR)
    have h2 : (((142884 * e16Hi : Int) : ℝ) / ((15625 : Int) : ℝ)) / (seedS : ℝ) =
        (142884 / 15625 : ℝ) * ((e16Hi : ℝ) / (seedS : ℝ)) := by push_cast; ring
    rw [h2] at h1
    exact (mul_le_mul_of_nonneg_left h16hi (by norm_num)).trans h1

lemma tfExp64SBounds_spec {t0Ns : Int}
    (ht0_nn : 0 ≤ t0Ns) (ht0_le : t0Ns ≤ 10 * tfTDen)
    (hePos : 0 < (tfExp64SBounds t0Ns).1) :
    (((tfExp64SBounds t0Ns).1 : Int) : ℝ) / (seedS : ℝ) ≤
        Real.exp (2 * (t0Ns : ℝ) / (tfTDen : ℝ)) ∧
      Real.exp (2 * (t0Ns : ℝ) / (tfTDen : ℝ)) ≤
        (((tfExp64SBounds t0Ns).2 : Int) : ℝ) / (seedS : ℝ) := by
  unfold tfExp64SBounds at hePos ⊢
  dsimp only at hePos ⊢
  set elo : Int :=
    sumRangeInt 13 (fun m => edivLo (seedS * (t0Ns ^ m)) (factInt m * (tfQDz ^ m))) - 1
  set ehi : Int :=
    sumRangeInt 13 (fun m => edivHi (seedS * (t0Ns ^ m)) (factInt m * (tfQDz ^ m))) + 1
  have hnot_le : ¬ elo ≤ 0 := fun hle => by simp only [hle, ↓reduceIte] at hePos; exact lt_irrefl 0 hePos
  simp only [hnot_le, ↓reduceIte]
  have helo_nn : 0 ≤ elo := le_of_lt (lt_of_not_ge hnot_le)
  have hQDz : (0 : Int) < tfQDz := by decide
  have habs : 2 * |t0Ns| ≤ tfQDz := by
    rw [abs_of_nonneg ht0_nn]; unfold tfQDz; omega
  obtain ⟨hlo1, hhi1⟩ := expTaylor13_div_two_bounds hQDz t0Ns habs
  obtain ⟨h2nn, h2lo⟩ := edivLo_sq_seedS_step helo_nn hlo1
  obtain ⟨h4nn, h4lo⟩ := edivLo_sq_seedS_step h2nn h2lo
  obtain ⟨h8nn, h8lo⟩ := edivLo_sq_seedS_step h4nn h4lo
  obtain ⟨h16nn, h16lo⟩ := edivLo_sq_seedS_step h8nn h8lo
  obtain ⟨h32nn, h32lo⟩ := edivLo_sq_seedS_step h16nn h16lo
  obtain ⟨_, h64lo⟩ := edivLo_sq_seedS_step h32nn h32lo
  have h2hi := edivHi_sq_seedS_step (le_of_lt (Real.exp_pos _)) hhi1
  have h4hi := edivHi_sq_seedS_step (sq_nonneg _) h2hi
  have h8hi := edivHi_sq_seedS_step (sq_nonneg _) h4hi
  have h16hi := edivHi_sq_seedS_step (sq_nonneg _) h8hi
  have h32hi := edivHi_sq_seedS_step (sq_nonneg _) h16hi
  have h64hi := edivHi_sq_seedS_step (sq_nonneg _) h32hi
  have hexp64 : Real.exp (2 * (t0Ns : ℝ) / (tfTDen : ℝ)) =
      ((((((Real.exp ((t0Ns : ℝ) / (tfQDz : ℝ))) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
    have h64 : 2 * (t0Ns : ℝ) / (tfTDen : ℝ) =
        (2 : ℕ) * ((2 : ℕ) * ((2 : ℕ) * ((2 : ℕ) * ((2 : ℕ) * ((2 : ℕ) *
          ((t0Ns : ℝ) / (tfQDz : ℝ))))))) := by
      norm_num [tfQDz, tfTDen]; ring
    conv_lhs => rw [h64, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul]
  rw [← hexp64] at h64lo h64hi
  exact ⟨h64lo, h64hi⟩

lemma frac_alpha_mono {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 < c) :
    a / (a + c) ≤ b / (b + c) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma tfExp2tAlphaBounds_spec {tLoNs tHiNs : Int} {t : ℝ}
    (htLo_nn : 0 ≤ tLoNs) (htHi_le : tHiNs ≤ 10 * tfTDen)
    (htLo : (tLoNs : ℝ) / (tfTDen : ℝ) ≤ t)
    (htHi : t ≤ (tHiNs : ℝ) / (tfTDen : ℝ))
    (hpos : 0 < (tfExp2tAlphaBounds tLoNs tHiNs).1) :
    let Q : ℝ := (441 / 100 : ℝ) * Real.exp (2 * t)
    let (al1Lo, al1Hi, al2Lo, al2Hi) := tfExp2tAlphaBounds tLoNs tHiNs
    (al1Lo : ℝ) / (seedB : ℝ) ≤ Q / (Q + 9 / 2) ∧
    Q / (Q + 9 / 2) ≤ (al1Hi : ℝ) / (seedB : ℝ) ∧
    (al2Lo : ℝ) / (seedB : ℝ) ≤ Q / (Q + 900) ∧
    Q / (Q + 900) ≤ (al2Hi : ℝ) / (seedB : ℝ) := by
  dsimp only
  unfold tfExp2tAlphaBounds at hpos ⊢
  dsimp only at hpos ⊢
  set elo : Int :=
    sumRangeInt 13 (fun m => edivLo (seedS * (tLoNs ^ m)) (factInt m * (tfQDz ^ m))) - 1
  set ehi : Int :=
    sumRangeInt 13 (fun m => edivHi (seedS * (tHiNs ^ m)) (factInt m * (tfQDz ^ m))) + 1
  have hnot_le : ¬ elo ≤ 0 := fun hle => by simp only [hle, ↓reduceIte] at hpos; exact lt_irrefl 0 hpos
  simp only [hnot_le, ↓reduceIte]
  have helo_nn : 0 ≤ elo := le_of_lt (lt_of_not_ge hnot_le)
  have htLo_le : tLoNs ≤ 10 * tfTDen := by
    have hR : (tLoNs : ℝ) ≤ (tHiNs : ℝ) := by
      have hTD : (0 : ℝ) < (tfTDen : ℝ) := tfTDen_pos
      have := htLo.trans htHi
      rwa [div_le_div_iff_of_pos_right hTD] at this
    exact le_trans (by exact_mod_cast hR) htHi_le
  have hQDz : (0 : Int) < tfQDz := by decide
  have hSR : (0 : ℝ) < (seedS : ℝ) := seedS_pos
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have hlo1 := (expTaylor13_div_two_bounds hQDz tLoNs (by rw [abs_of_nonneg htLo_nn]; unfold tfQDz; omega)).1
  have hhi1 := (expTaylor13_div_two_bounds hQDz tHiNs (by
    have hHi_nn : 0 ≤ tHiNs := le_trans htLo_nn (by
      have hTD : (0 : ℝ) < (tfTDen : ℝ) := tfTDen_pos
      have := htLo.trans htHi; rw [div_le_div_iff_of_pos_right hTD] at this; exact_mod_cast this)
    rw [abs_of_nonneg hHi_nn]; unfold tfQDz; omega)).2
  have hexp_lo : (elo : ℝ) / (seedS : ℝ) ≤ Real.exp (t / 32) := by
    have h32 : (tLoNs : ℝ) / (tfQDz : ℝ) ≤ t / 32 := by
      have hEq : (tLoNs : ℝ) / (tfQDz : ℝ) = ((tLoNs : ℝ) / (tfTDen : ℝ)) / 32 := by
        norm_num [tfQDz, tfTDen]; ring
      rw [hEq]; exact div_le_div_of_nonneg_right htLo (by norm_num)
    exact hlo1.trans (Real.exp_le_exp.mpr h32)
  have hexp_hi : Real.exp (t / 32) ≤ (ehi : ℝ) / (seedS : ℝ) := by
    have h32 : t / 32 ≤ (tHiNs : ℝ) / (tfQDz : ℝ) := by
      have hEq : (tHiNs : ℝ) / (tfQDz : ℝ) = ((tHiNs : ℝ) / (tfTDen : ℝ)) / 32 := by
        norm_num [tfQDz, tfTDen]; ring
      rw [hEq]; exact div_le_div_of_nonneg_right htHi (by norm_num)
    exact (Real.exp_le_exp.mpr h32).trans hhi1
  obtain ⟨h2nn, h2lo⟩ := edivLo_sq_seedS_step helo_nn hexp_lo
  obtain ⟨h4nn, h4lo⟩ := edivLo_sq_seedS_step h2nn h2lo
  obtain ⟨h8nn, h8lo⟩ := edivLo_sq_seedS_step h4nn h4lo
  obtain ⟨h16nn, h16lo⟩ := edivLo_sq_seedS_step h8nn h8lo
  obtain ⟨h32nn, h32lo⟩ := edivLo_sq_seedS_step h16nn h16lo
  obtain ⟨h64nn, h64lo⟩ := edivLo_sq_seedS_step h32nn h32lo
  have h2hi := edivHi_sq_seedS_step (le_of_lt (Real.exp_pos _)) hexp_hi
  have h4hi := edivHi_sq_seedS_step (sq_nonneg _) h2hi
  have h8hi := edivHi_sq_seedS_step (sq_nonneg _) h4hi
  have h16hi := edivHi_sq_seedS_step (sq_nonneg _) h8hi
  have h32hi := edivHi_sq_seedS_step (sq_nonneg _) h16hi
  have h64hi := edivHi_sq_seedS_step (sq_nonneg _) h32hi
  have hexp64 : Real.exp (2 * t) = ((((((Real.exp (t / 32)) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
    have h64 : 2 * t = (2 : ℕ) * ((2 : ℕ) * ((2 : ℕ) * ((2 : ℕ) * ((2 : ℕ) * ((2 : ℕ) * (t / 32)))))) := by
      push_cast; ring
    conv_lhs => rw [h64, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul]
  rw [← hexp64] at h64lo h64hi
  set e64Lo := edivLo (edivLo (edivLo (edivLo (edivLo (edivLo (elo * elo) seedS *
    edivLo (elo * elo) seedS) seedS * edivLo (edivLo (elo * elo) seedS * edivLo (elo * elo) seedS) seedS) seedS *
    edivLo (edivLo (edivLo (elo * elo) seedS * edivLo (elo * elo) seedS) seedS *
    edivLo (edivLo (elo * elo) seedS * edivLo (elo * elo) seedS) seedS) seedS) seedS *
    edivLo (edivLo (edivLo (edivLo (elo * elo) seedS * edivLo (elo * elo) seedS) seedS *
    edivLo (edivLo (elo * elo) seedS * edivLo (elo * elo) seedS) seedS) seedS *
    edivLo (edivLo (edivLo (elo * elo) seedS * edivLo (elo * elo) seedS) seedS *
    edivLo (edivLo (elo * elo) seedS * edivLo (elo * elo) seedS) seedS) seedS) seedS) seedS *
    edivLo (edivLo (edivLo (edivLo (edivLo (elo * elo) seedS * edivLo (elo * elo) seedS) seedS *
    edivLo (edivLo (elo * elo) seedS * edivLo (elo * elo) seedS) seedS) seedS *
    edivLo (edivLo (edivLo (elo * elo) seedS * edivLo (elo * elo) seedS) seedS *
    edivLo (edivLo (elo * elo) seedS * edivLo (elo * elo) seedS) seedS) seedS) seedS *
    edivLo (edivLo (edivLo (edivLo (elo * elo) seedS * edivLo (elo * elo) seedS) seedS *
    edivLo (edivLo (elo * elo) seedS * edivLo (elo * elo) seedS) seedS) seedS *
    edivLo (edivLo (edivLo (elo * elo) seedS * edivLo (elo * elo) seedS) seedS *
    edivLo (edivLo (elo * elo) seedS * edivLo (elo * elo) seedS) seedS) seedS) seedS) seedS) seedS
  set e64Hi := edivHi (edivHi (edivHi (edivHi (edivHi (edivHi (ehi * ehi) seedS *
    edivHi (ehi * ehi) seedS) seedS * edivHi (edivHi (ehi * ehi) seedS * edivHi (ehi * ehi) seedS) seedS) seedS *
    edivHi (edivHi (edivHi (ehi * ehi) seedS * edivHi (ehi * ehi) seedS) seedS *
    edivHi (edivHi (ehi * ehi) seedS * edivHi (ehi * ehi) seedS) seedS) seedS) seedS *
    edivHi (edivHi (edivHi (edivHi (ehi * ehi) seedS * edivHi (ehi * ehi) seedS) seedS *
    edivHi (edivHi (ehi * ehi) seedS * edivHi (ehi * ehi) seedS) seedS) seedS *
    edivHi (edivHi (edivHi (ehi * ehi) seedS * edivHi (ehi * ehi) seedS) seedS *
    edivHi (edivHi (ehi * ehi) seedS * edivHi (ehi * ehi) seedS) seedS) seedS) seedS) seedS *
    edivHi (edivHi (edivHi (edivHi (edivHi (ehi * ehi) seedS * edivHi (ehi * ehi) seedS) seedS *
    edivHi (edivHi (ehi * ehi) seedS * edivHi (ehi * ehi) seedS) seedS) seedS *
    edivHi (edivHi (edivHi (ehi * ehi) seedS * edivHi (ehi * ehi) seedS) seedS *
    edivHi (edivHi (ehi * ehi) seedS * edivHi (ehi * ehi) seedS) seedS) seedS) seedS *
    edivHi (edivHi (edivHi (edivHi (ehi * ehi) seedS * edivHi (ehi * ehi) seedS) seedS *
    edivHi (edivHi (ehi * ehi) seedS * edivHi (ehi * ehi) seedS) seedS) seedS *
    edivHi (edivHi (edivHi (ehi * ehi) seedS * edivHi (ehi * ehi) seedS) seedS *
    edivHi (edivHi (ehi * ehi) seedS * edivHi (ehi * ehi) seedS) seedS) seedS) seedS) seedS) seedS
  have he64Hi_pos : 0 < e64Hi := by
    have : (0 : ℝ) < (e64Hi : ℝ) / (seedS : ℝ) := lt_of_lt_of_le (Real.exp_pos _) h64hi
    have : (0 : ℝ) < (e64Hi : ℝ) := (div_pos_iff_of_pos_right hSR).mp this
    exact_mod_cast this
  set QLo : ℝ := (441 / 100 : ℝ) * ((e64Lo : ℝ) / (seedS : ℝ))
  set QHi : ℝ := (441 / 100 : ℝ) * ((e64Hi : ℝ) / (seedS : ℝ))
  set Q : ℝ := (441 / 100 : ℝ) * Real.exp (2 * t)
  have hQLo_nn : 0 ≤ QLo := by
    dsimp only [QLo]; exact mul_nonneg (by norm_num) (div_nonneg (by exact_mod_cast h64nn) (le_of_lt hSR))
  have hQ_nn : 0 ≤ Q := by dsimp only [Q]; positivity
  have hQLo_le : QLo ≤ Q := mul_le_mul_of_nonneg_left h64lo (by norm_num)
  have hQ_le : Q ≤ QHi := mul_le_mul_of_nonneg_left h64hi (by norm_num)
  have hden1Lo : 0 < 882 * e64Lo + 900 * seedS :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by decide) h64nn) (by decide)
  have hden1Hi : 0 < 882 * e64Hi + 900 * seedS :=
    add_pos (mul_pos (by decide) he64Hi_pos) (by decide)
  have hden2Lo : 0 < 441 * e64Lo + 90000 * seedS :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by decide) h64nn) (by decide)
  have hden2Hi : 0 < 441 * e64Hi + 90000 * seedS :=
    add_pos (mul_pos (by decide) he64Hi_pos) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := div_le_div_of_nonneg_right
      (edivLo_le_div (882 * e64Lo * seedB) (882 * e64Lo + 900 * seedS) hden1Lo) (le_of_lt hBR)
    have h2 : (((882 * e64Lo * seedB : Int) : ℝ) / ((882 * e64Lo + 900 * seedS : Int) : ℝ)) / (seedB : ℝ) =
        QLo / (QLo + 9 / 2) := by
      dsimp only [QLo]; push_cast
      have hdR : (0 : ℝ) < 882 * (e64Lo : ℝ) + 900 * (seedS : ℝ) := by exact_mod_cast hden1Lo
      field_simp [ne_of_gt hBR, ne_of_gt hSR, ne_of_gt hdR]; ring
    rw [h2] at h1; exact h1.trans (frac_alpha_mono hQLo_nn hQLo_le (by norm_num))
  · have h1 := div_le_div_of_nonneg_right
      (div_le_edivHi (882 * e64Hi * seedB) (882 * e64Hi + 900 * seedS) hden1Hi) (le_of_lt hBR)
    have h2 : (((882 * e64Hi * seedB : Int) : ℝ) / ((882 * e64Hi + 900 * seedS : Int) : ℝ)) / (seedB : ℝ) =
        QHi / (QHi + 9 / 2) := by
      dsimp only [QHi]; push_cast
      have hdR : (0 : ℝ) < 882 * (e64Hi : ℝ) + 900 * (seedS : ℝ) := by exact_mod_cast hden1Hi
      field_simp [ne_of_gt hBR, ne_of_gt hSR, ne_of_gt hdR]; ring
    rw [h2] at h1; exact (frac_alpha_mono hQ_nn hQ_le (by norm_num)).trans h1
  · have h1 := div_le_div_of_nonneg_right
      (edivLo_le_div (441 * e64Lo * seedB) (441 * e64Lo + 90000 * seedS) hden2Lo) (le_of_lt hBR)
    have h2 : (((441 * e64Lo * seedB : Int) : ℝ) / ((441 * e64Lo + 90000 * seedS : Int) : ℝ)) / (seedB : ℝ) =
        QLo / (QLo + 900) := by
      dsimp only [QLo]; push_cast
      have hdR : (0 : ℝ) < 441 * (e64Lo : ℝ) + 90000 * (seedS : ℝ) := by exact_mod_cast hden2Lo
      field_simp [ne_of_gt hBR, ne_of_gt hSR, ne_of_gt hdR]; ring
    rw [h2] at h1; exact h1.trans (frac_alpha_mono hQLo_nn hQLo_le (by norm_num))
  · have h1 := div_le_div_of_nonneg_right
      (div_le_edivHi (441 * e64Hi * seedB) (441 * e64Hi + 90000 * seedS) hden2Hi) (le_of_lt hBR)
    have h2 : (((441 * e64Hi * seedB : Int) : ℝ) / ((441 * e64Hi + 90000 * seedS : Int) : ℝ)) / (seedB : ℝ) =
        QHi / (QHi + 900) := by
      dsimp only [QHi]; push_cast
      have hdR : (0 : ℝ) < 441 * (e64Hi : ℝ) + 90000 * (seedS : ℝ) := by exact_mod_cast hden2Hi
      field_simp [ne_of_gt hBR, ne_of_gt hSR, ne_of_gt hdR]; ring
    rw [h2] at h1; exact (frac_alpha_mono hQ_nn hQ_le (by norm_num)).trans h1

private lemma evalIntPoly_floorScale4Div25_err {u : ℝ} (hu : |u| ≤ 1) (p : List Int) :
    |(4 / 25 : ℝ) * evalIntPoly p u - evalIntPoly (floorScale4Div25 p) u| ≤ (p.length : ℝ) := by
  induction p with
  | nil => simp [floorScale4Div25, evalIntPoly]
  | cons c cs ih =>
    have hmap : floorScale4Div25 (c :: cs) = edivLo (4 * c) 25 :: floorScale4Div25 cs := rfl
    rw [hmap]
    simp only [evalIntPoly, List.length_cons]
    have hc_lo := edivLo_le_div (4 * c) 25 (by decide)
    have hc_hi : ((4 * c : Int) : ℝ) / ((25 : Int) : ℝ) ≤ ((edivLo (4 * c) 25 : Int) : ℝ) + 1 := by
      unfold edivLo
      have hm := Int.emod_lt_of_pos (4 * c) (by decide : (0 : Int) < 25)
      have hd := Int.mul_ediv_add_emod (4 * c) 25
      have hle : 4 * c ≤ ((4 * c) / 25 + 1) * 25 := by omega
      have hleR : ((4 * c : Int) : ℝ) ≤ ((((4 * c) / 25 + 1) * 25 : Int) : ℝ) := Int.cast_le.mpr hle
      push_cast at hleR ⊢
      linarith
    have hc_abs : |(4 / 25 : ℝ) * (c : ℝ) - ((edivLo (4 * c) 25 : Int) : ℝ)| ≤ 1 := by
      have heq : (4 / 25 : ℝ) * (c : ℝ) = ((4 * c : Int) : ℝ) / ((25 : Int) : ℝ) := by push_cast; ring
      rw [heq, abs_le]; exact ⟨by linarith, by linarith⟩
    have hsplit : (4 / 25 : ℝ) * ((c : ℝ) + u * evalIntPoly cs u) -
        (((edivLo (4 * c) 25 : Int) : ℝ) + u * evalIntPoly (floorScale4Div25 cs) u) =
        ((4 / 25 : ℝ) * (c : ℝ) - ((edivLo (4 * c) 25 : Int) : ℝ)) +
          u * ((4 / 25 : ℝ) * evalIntPoly cs u - evalIntPoly (floorScale4Div25 cs) u) := by ring
    rw [hsplit]
    have hmul : |u * ((4 / 25 : ℝ) * evalIntPoly cs u - evalIntPoly (floorScale4Div25 cs) u)| ≤
        (cs.length : ℝ) := by
      rw [abs_mul]
      calc |u| * |(4 / 25 : ℝ) * evalIntPoly cs u - evalIntPoly (floorScale4Div25 cs) u|
          ≤ 1 * (cs.length : ℝ) := mul_le_mul hu ih (abs_nonneg _) zero_le_one
        _ = (cs.length : ℝ) := one_mul _
    have htri := abs_add_le ((4 / 25 : ℝ) * (c : ℝ) - ((edivLo (4 * c) 25 : Int) : ℝ))
      (u * ((4 / 25 : ℝ) * evalIntPoly cs u - evalIntPoly (floorScale4Div25 cs) u))
    push_cast; linarith

lemma quadTruncSB_floorScale4Div25_spec {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    {p : List Int} (hlen : p.length ≤ 64) :
    |evalIntPoly p u / (1600 * ((seedS : ℝ) ^ 5)) -
      evalIntPoly (quadTruncSB (floorScale4Div25 p)).1 u / (seedB : ℝ)| ≤
      ((((quadTruncSB (floorScale4Div25 p)).2 + 1 : Int)) : ℝ) / (seedB : ℝ) := by
  have h1 := evalIntPoly_floorScale4Div25_err (abs_le.mpr hu) p
  have hlenR : (p.length : ℝ) ≤ 64 := by exact_mod_cast hlen
  have hSR : (0 : ℝ) < (seedS : ℝ) := seedS_pos
  have hden_pos : (0 : ℝ) < 256 * ((seedS : ℝ) ^ 5) := by positivity
  have hdiv : |evalIntPoly p u / (1600 * ((seedS : ℝ) ^ 5)) -
      evalIntPoly (floorScale4Div25 p) u / (256 * ((seedS : ℝ) ^ 5))| ≤ 1 / (seedB : ℝ) := by
    have hid : evalIntPoly p u / (1600 * ((seedS : ℝ) ^ 5)) -
        evalIntPoly (floorScale4Div25 p) u / (256 * ((seedS : ℝ) ^ 5)) =
        ((4 / 25 : ℝ) * evalIntPoly p u - evalIntPoly (floorScale4Div25 p) u) /
          (256 * ((seedS : ℝ) ^ 5)) := by ring
    rw [hid, abs_div, abs_of_pos hden_pos]
    calc |(4 / 25 : ℝ) * evalIntPoly p u - evalIntPoly (floorScale4Div25 p) u| / (256 * ((seedS : ℝ) ^ 5))
        ≤ 64 / (256 * ((seedS : ℝ) ^ 5)) :=
          div_le_div_of_nonneg_right (h1.trans hlenR) (le_of_lt hden_pos)
      _ ≤ 1 / (seedB : ℝ) := by norm_num [seedS, seedB]
  have h2 := quadTruncSB_spec hu (floorScale4Div25 p)
  have htri : |evalIntPoly p u / (1600 * ((seedS : ℝ) ^ 5)) -
      evalIntPoly (quadTruncSB (floorScale4Div25 p)).1 u / (seedB : ℝ)| ≤
      |evalIntPoly p u / (1600 * ((seedS : ℝ) ^ 5)) -
        evalIntPoly (floorScale4Div25 p) u / (256 * ((seedS : ℝ) ^ 5))| +
      |evalIntPoly (floorScale4Div25 p) u / (256 * ((seedS : ℝ) ^ 5)) -
        evalIntPoly (quadTruncSB (floorScale4Div25 p)).1 u / (seedB : ℝ)| := by
    calc _ = |(evalIntPoly p u / (1600 * ((seedS : ℝ) ^ 5)) -
          evalIntPoly (floorScale4Div25 p) u / (256 * ((seedS : ℝ) ^ 5))) +
        (evalIntPoly (floorScale4Div25 p) u / (256 * ((seedS : ℝ) ^ 5)) -
          evalIntPoly (quadTruncSB (floorScale4Div25 p)).1 u / (seedB : ℝ))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  push_cast; rw [add_div]; linarith
def vec3Mk (x0 x1 x2 : ℝ) : Vec3 :=
  x0 • basisVec3 0 + x1 • basisVec3 1 + x2 • basisVec3 2

@[simp] lemma vec3Mk_apply_zero (x0 x1 x2 : ℝ) : vec3Mk x0 x1 x2 0 = x0 := by
  simp [vec3Mk, basisVec3_apply]

@[simp] lemma vec3Mk_apply_one (x0 x1 x2 : ℝ) : vec3Mk x0 x1 x2 1 = x1 := by
  simp [vec3Mk, basisVec3_apply]

@[simp] lemma vec3Mk_apply_two (x0 x1 x2 : ℝ) : vec3Mk x0 x1 x2 2 = x2 := by
  simp [vec3Mk, basisVec3_apply]

private lemma contDiff_vec3_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} {f : E → Vec3} (hf : ContDiff ℝ n f) (i : Fin 3) :
    ContDiff ℝ n (fun x => f x i) :=
  (coordCLM3 i).contDiff.comp hf

private lemma contDiff_vec3Mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} {f0 f1 f2 : E → ℝ}
    (h0 : ContDiff ℝ n f0) (h1 : ContDiff ℝ n f1) (h2 : ContDiff ℝ n f2) :
    ContDiff ℝ n (fun x => vec3Mk (f0 x) (f1 x) (f2 x)) := by
  unfold vec3Mk
  exact ((h0.smul contDiff_const).add (h1.smul contDiff_const)).add (h2.smul contDiff_const)

private lemma hasDerivAt_vec3_apply {f : ℝ → Vec3} {f' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) (i : Fin 3) :
    HasDerivAt (fun s => f s i) (f' i) t :=
  (coordCLM3 i).hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_vec3Mk {f0 f1 f2 : ℝ → ℝ} {d0 d1 d2 t : ℝ}
    (h0 : HasDerivAt f0 d0 t) (h1 : HasDerivAt f1 d1 t) (h2 : HasDerivAt f2 d2 t) :
    HasDerivAt (fun s => vec3Mk (f0 s) (f1 s) (f2 s)) (vec3Mk d0 d1 d2) t := by
  unfold vec3Mk
  exact ((h0.smul_const (basisVec3 0)).add (h1.smul_const (basisVec3 1))).add
    (h2.smul_const (basisVec3 2))

/-- Weighted `L²` diagonal scaling `D = diag(1/8, 1, 2)` on `Vec3`. -/
def seedDVec (v : Vec3) : Vec3 :=
  vec3Mk (v 0 / 8) (v 1) (2 * v 2)

private lemma norm_seedDVec_le_l1 (v : Vec3) :
    ‖seedDVec v‖ ≤ |v 0| / 8 + |v 1| + 2 * |v 2| := by
  have hnn : 0 ≤ |v 0| / 8 + |v 1| + 2 * |v 2| := by positivity
  rw [← Real.sqrt_sq (norm_nonneg (seedDVec v)), ← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  rw [norm_sq_eq_sum_fin3]
  simp only [seedDVec, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
  have h0 : 0 ≤ |v 0| * |v 1| := by positivity
  have h1 : 0 ≤ |v 0| * |v 2| := by positivity
  have h2 : 0 ≤ |v 1| * |v 2| := by positivity
  have hs0 : (v 0) ^ 2 = |v 0| ^ 2 := (sq_abs (v 0)).symm
  have hs1 : (v 1) ^ 2 = |v 1| ^ 2 := (sq_abs (v 1)).symm
  have hs2 : (v 2) ^ 2 = |v 2| ^ 2 := (sq_abs (v 2)).symm
  nlinarith

lemma abs_comp_le_of_norm_seedDVec_le {v : Vec3} {r : ℝ} (hr : ‖seedDVec v‖ ≤ r) :
    |v 0| ≤ 8 * r ∧ |v 1| ≤ r ∧ |v 2| ≤ r / 2 := by
  have hr_nn : 0 ≤ r := le_trans (norm_nonneg _) hr
  have hsq : ‖seedDVec v‖ ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [norm_nonneg (seedDVec v)]) hr
  rw [norm_sq_eq_sum_fin3] at hsq
  simp only [seedDVec, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two] at hsq
  have h0 : (v 0 / 8) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (v 1), sq_nonneg (2 * v 2)]
  have h1 : (v 1) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (v 0 / 8), sq_nonneg (2 * v 2)]
  have h2 : (2 * v 2) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (v 0 / 8), sq_nonneg (v 1)]
  have ha0 : |v 0 / 8| ≤ r := by
    have := sq_le_sq.mp h0; rwa [abs_of_nonneg hr_nn] at this
  have ha1 : |v 1| ≤ r := by
    have := sq_le_sq.mp h1; rwa [abs_of_nonneg hr_nn] at this
  have ha2 : |2 * v 2| ≤ r := by
    have := sq_le_sq.mp h2; rwa [abs_of_nonneg hr_nn] at this
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at ha0
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha2
  exact ⟨by linarith, ha1, by linarith⟩


private def smoothBox1D (a0 a1 b1 b0 x : ℝ) : ℝ :=
  Real.smoothTransition ((x - a0) / (a1 - a0)) *
    Real.smoothTransition ((b0 - x) / (b0 - b1))

private lemma contDiff_smoothBox1D (a0 a1 b1 b0 : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothBox1D a0 a1 b1 b0) := by
  unfold smoothBox1D
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x - a0) / (a1 - a0)) :=
    (contDiff_id.sub contDiff_const).div_const _
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (b0 - x) / (b0 - b1)) :=
    (contDiff_const.sub contDiff_id).div_const _
  exact ((Real.smoothTransition.contDiff (n := ⊤)).comp h1).mul
    ((Real.smoothTransition.contDiff (n := ⊤)).comp h2)

private lemma smoothBox1D_nonneg (a0 a1 b1 b0 x : ℝ) : 0 ≤ smoothBox1D a0 a1 b1 b0 x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma smoothBox1D_le_one (a0 a1 b1 b0 x : ℝ) : smoothBox1D a0 a1 b1 b0 x ≤ 1 := by
  unfold smoothBox1D
  calc Real.smoothTransition ((x - a0) / (a1 - a0)) * Real.smoothTransition ((b0 - x) / (b0 - b1))
      ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := mul_one 1

private lemma smoothBox1D_eq_one {a0 a1 b1 b0 x : ℝ}
    (ha : a0 < a1) (hb : b1 < b0) (hx1 : a1 ≤ x) (hx2 : x ≤ b1) :
    smoothBox1D a0 a1 b1 b0 x = 1 := by
  unfold smoothBox1D
  have h1 : 1 ≤ (x - a0) / (a1 - a0) := by rw [le_div_iff₀ (by linarith)]; linarith
  have h2 : 1 ≤ (b0 - x) / (b0 - b1) := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

private lemma smoothBox1D_eq_zero_of_le {a0 a1 b1 b0 x : ℝ}
    (ha : a0 < a1) (hx : x ≤ a0) : smoothBox1D a0 a1 b1 b0 x = 0 := by
  unfold smoothBox1D
  have h1 : (x - a0) / (a1 - a0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]

private lemma smoothBox1D_eq_zero_of_ge {a0 a1 b1 b0 x : ℝ}
    (hb : b1 < b0) (hx : b0 ≤ x) : smoothBox1D a0 a1 b1 b0 x = 0 := by
  unfold smoothBox1D
  have h2 : (b0 - x) / (b0 - b1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos h2, mul_zero]

/-- Smooth global box cutoff `1` on `[1/2, 8] × [-5, 4] × [-1/5, 11/10]` and `0` outside
`(1/4, 9) × (-6, 5) × (-1/2, 3/2)`. -/
private def tfBoxChi (Y : Vec3) : ℝ :=
  smoothBox1D (1 / 4) (1 / 2) 8 9 (Y 0) *
    smoothBox1D (-6) (-5) 4 5 (Y 1) *
    smoothBox1D (-1 / 2) (-1 / 5) (11 / 10) (3 / 2) (Y 2)

private lemma contDiff_tfBoxChi : ContDiff ℝ (⊤ : ℕ∞) tfBoxChi := by
  unfold tfBoxChi
  have h0 := (contDiff_smoothBox1D (1 / 4) (1 / 2) 8 9).comp (contDiff_vec3_apply contDiff_id 0)
  have h1 := (contDiff_smoothBox1D (-6) (-5) 4 5).comp (contDiff_vec3_apply contDiff_id 1)
  have h2 := (contDiff_smoothBox1D (-1 / 2) (-1 / 5) (11 / 10) (3 / 2)).comp
    (contDiff_vec3_apply contDiff_id 2)
  exact (h0.mul h1).mul h2

private lemma tfBoxChi_nonneg (Y : Vec3) : 0 ≤ tfBoxChi Y :=
  mul_nonneg (mul_nonneg (smoothBox1D_nonneg _ _ _ _ _) (smoothBox1D_nonneg _ _ _ _ _))
    (smoothBox1D_nonneg _ _ _ _ _)

private lemma tfBoxChi_le_one (Y : Vec3) : tfBoxChi Y ≤ 1 := by
  unfold tfBoxChi
  have h0 := smoothBox1D_le_one (1 / 4) (1 / 2) 8 9 (Y 0)
  have h1 := smoothBox1D_le_one (-6) (-5) 4 5 (Y 1)
  have h2 := smoothBox1D_le_one (-1 / 2) (-1 / 5) (11 / 10) (3 / 2) (Y 2)
  have h01 : smoothBox1D (1 / 4) (1 / 2) 8 9 (Y 0) * smoothBox1D (-6) (-5) 4 5 (Y 1) ≤ 1 := by
    calc _ ≤ 1 * 1 := mul_le_mul h0 h1 (smoothBox1D_nonneg _ _ _ _ _) zero_le_one
      _ = 1 := mul_one 1
  calc _ ≤ 1 * 1 := mul_le_mul h01 h2 (smoothBox1D_nonneg _ _ _ _ _) zero_le_one
    _ = 1 := mul_one 1

private lemma tfBoxChi_eq_one {Y : Vec3}
    (h0 : (1 / 2 : ℝ) ≤ Y 0 ∧ Y 0 ≤ 8)
    (h1 : (-5 : ℝ) ≤ Y 1 ∧ Y 1 ≤ 4)
    (h2 : (-1 / 5 : ℝ) ≤ Y 2 ∧ Y 2 ≤ 11 / 10) :
    tfBoxChi Y = 1 := by
  unfold tfBoxChi
  rw [smoothBox1D_eq_one (by norm_num) (by norm_num) h0.1 h0.2,
    smoothBox1D_eq_one (by norm_num) (by norm_num) h1.1 h1.2,
    smoothBox1D_eq_one (by norm_num) (by norm_num) h2.1 h2.2]
  ring

private lemma tfBoxChi_support_bounds {Y : Vec3} (hne : tfBoxChi Y ≠ 0) :
    (1 / 4 : ℝ) ≤ Y 0 ∧ Y 0 ≤ 9 ∧
    (-6 : ℝ) ≤ Y 1 ∧ Y 1 ≤ 5 ∧
    (-1 / 2 : ℝ) ≤ Y 2 ∧ Y 2 ≤ 3 / 2 := by
  unfold tfBoxChi at hne
  have h01 : smoothBox1D (1 / 4) (1 / 2) 8 9 (Y 0) * smoothBox1D (-6) (-5) 4 5 (Y 1) ≠ 0 :=
    left_ne_zero_of_mul hne
  have h0 := left_ne_zero_of_mul h01
  have h1 := right_ne_zero_of_mul h01
  have h2 := right_ne_zero_of_mul hne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra h; exact h0 (smoothBox1D_eq_zero_of_le (by norm_num) (le_of_not_ge h))
  · by_contra h; exact h0 (smoothBox1D_eq_zero_of_ge (by norm_num) (le_of_not_ge h))
  · by_contra h; exact h1 (smoothBox1D_eq_zero_of_le (by norm_num) (le_of_not_ge h))
  · by_contra h; exact h1 (smoothBox1D_eq_zero_of_ge (by norm_num) (le_of_not_ge h))
  · by_contra h; exact h2 (smoothBox1D_eq_zero_of_le (by norm_num) (le_of_not_ge h))
  · by_contra h; exact h2 (smoothBox1D_eq_zero_of_ge (by norm_num) (le_of_not_ge h))

/-! ### 2. 47-plateau `C^∞` decay staircase `tfSigma` and `tfS1 = -(36/25) exp(-tfIsig)` -/

def tfJumpList : List (Int × Int) := [
  ((Int.ofNat 0), (Int.ofNat 5)),
  ((Int.ofNat 6000000000), (Int.ofNat 13)),
  ((Int.ofNat 13000000000), (Int.ofNat 13)),
  ((Int.ofNat 22000000000), (Int.ofNat 11)),
  ((Int.ofNat 40000000000), (Int.ofNat 8)),
  ((Int.ofNat 65000000000), (Int.ofNat 12)),
  ((Int.ofNat 95000000000), (Int.ofNat 14)),
  ((Int.ofNat 130000000000), (Int.ofNat 14)),
  ((Int.ofNat 170000000000), (Int.ofNat 15)),
  ((Int.ofNat 215000000000), (Int.ofNat 15)),
  ((Int.ofNat 265000000000), (Int.ofNat 12)),
  ((Int.ofNat 320000000000), (Int.ofNat 7)),
  ((Int.ofNat 380000000000), (Int.ofNat 3)),
  ((Int.ofNat 720000000000), (Int.negSucc 7)),
  ((Int.ofNat 960000000000), (Int.negSucc 7)),
  ((Int.ofNat 1250000000000), (Int.negSucc 4)),
  ((Int.ofNat 3100000000000), (Int.ofNat 1)),
  ((Int.ofNat 3280000000000), (Int.ofNat 1)),
  ((Int.ofNat 3460000000000), (Int.ofNat 1)),
  ((Int.ofNat 3640000000000), (Int.ofNat 1)),
  ((Int.ofNat 3820000000000), (Int.ofNat 1)),
  ((Int.ofNat 4000000000000), (Int.ofNat 1)),
  ((Int.ofNat 4180000000000), (Int.ofNat 1)),
  ((Int.ofNat 4360000000000), (Int.ofNat 1)),
  ((Int.ofNat 4540000000000), (Int.ofNat 1)),
  ((Int.ofNat 4720000000000), (Int.ofNat 1)),
  ((Int.ofNat 4900000000000), (Int.ofNat 1)),
  ((Int.ofNat 5080000000000), (Int.ofNat 1)),
  ((Int.ofNat 5260000000000), (Int.ofNat 1)),
  ((Int.ofNat 5440000000000), (Int.ofNat 1)),
  ((Int.ofNat 5620000000000), (Int.ofNat 1)),
  ((Int.ofNat 5800000000000), (Int.ofNat 1)),
  ((Int.ofNat 5980000000000), (Int.ofNat 1)),
  ((Int.ofNat 6160000000000), (Int.ofNat 1)),
  ((Int.ofNat 6340000000000), (Int.ofNat 1)),
  ((Int.ofNat 6520000000000), (Int.ofNat 1)),
  ((Int.ofNat 6700000000000), (Int.ofNat 1)),
  ((Int.ofNat 6880000000000), (Int.ofNat 1)),
  ((Int.ofNat 7060000000000), (Int.ofNat 1)),
  ((Int.ofNat 7240000000000), (Int.ofNat 1)),
  ((Int.ofNat 7420000000000), (Int.ofNat 1)),
  ((Int.ofNat 7600000000000), (Int.ofNat 1)),
  ((Int.ofNat 7780000000000), (Int.ofNat 1)),
  ((Int.ofNat 7960000000000), (Int.ofNat 1)),
  ((Int.ofNat 8140000000000), (Int.ofNat 1)),
  ((Int.ofNat 8320000000000), (Int.ofNat 1)),
  ((Int.ofNat 8500000000000), (Int.ofNat 1))
]

def evalJumpSum (x : ℝ) : List (Int × Int) → ℝ
  | [] => 0
  | (tj, dsig) :: rest =>
    (dsig : ℝ) * Real.smoothTransition (x - (tj : ℝ)) + evalJumpSum x rest

@[expose] def tfSigma (t : ℝ) : ℝ :=
  evalJumpSum ((tfTDen : ℝ) * t) tfJumpList / 100

private lemma contDiff_evalJumpSum (L : List (Int × Int)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => evalJumpSum x L) := by
  induction L with
  | nil => exact contDiff_const
  | cons p rest ih =>
    rcases p with ⟨tj, dsig⟩
    change ContDiff ℝ (⊤ : ℕ∞)
      (fun x : ℝ => (dsig : ℝ) * Real.smoothTransition (x - (tj : ℝ)) + evalJumpSum x rest)
    exact (contDiff_const.mul
      ((Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const))).add ih

lemma contDiff_tfSigma : ContDiff ℝ (⊤ : ℕ∞) tfSigma := by
  unfold tfSigma
  exact ((contDiff_evalJumpSum tfJumpList).comp (contDiff_const.mul contDiff_id)).div_const 100

private lemma evalJumpSum_eq_zero_of_all_ge {x : ℝ} {tMin : Int} {L : List (Int × Int)}
    (hall : L.all (fun p => decide (tMin ≤ p.1)) = true)
    (hx : x ≤ (tMin : ℝ)) : evalJumpSum x L = 0 := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨tj, dsig⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    have htj : (tMin : ℝ) ≤ (tj : ℝ) := by exact_mod_cast hall.1
    have hz : Real.smoothTransition (x - (tj : ℝ)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [evalJumpSum, hz, mul_zero, zero_add]
    exact ih hall.2

private def checkSeparatedJumps (loBound hiBound : Int) : Int → Int → List (Int × Int) → Bool
  | curSum, _, [] => decide (loBound ≤ curSum ∧ curSum ≤ hiBound)
  | curSum, prevEnd, (tj, dsig) :: rest =>
    decide (loBound ≤ curSum ∧ curSum ≤ hiBound ∧ prevEnd ≤ tj ∧
      loBound ≤ curSum + dsig ∧ curSum + dsig ≤ hiBound) &&
    rest.all (fun p => decide (tj + 1 ≤ p.1)) &&
    checkSeparatedJumps loBound hiBound (curSum + dsig) (tj + 1) rest

private lemma evalJumpSum_bounds_of_separated {loBound hiBound curSum prevEnd : Int}
    {L : List (Int × Int)} {x : ℝ}
    (hsep : checkSeparatedJumps loBound hiBound curSum prevEnd L = true)
    (hx : (prevEnd : ℝ) ≤ x) :
    (loBound : ℝ) ≤ (curSum : ℝ) + evalJumpSum x L ∧
    (curSum : ℝ) + evalJumpSum x L ≤ (hiBound : ℝ) := by
  induction L generalizing curSum prevEnd with
  | nil =>
    simp only [checkSeparatedJumps, decide_eq_true_eq] at hsep
    simp only [evalJumpSum, add_zero]
    exact ⟨by exact_mod_cast hsep.1, by exact_mod_cast hsep.2⟩
  | cons p rest ih =>
    rcases p with ⟨tj, dsig⟩
    simp only [checkSeparatedJumps, Bool.and_eq_true, decide_eq_true_eq] at hsep
    rcases hsep with ⟨⟨⟨hlo0, hhi0, _, hlo1, hhi1⟩, hall⟩, hrest⟩
    simp only [evalJumpSum]
    rcases le_or_gt x ((tj + 1 : Int) : ℝ) with hle | hgt
    · rw [evalJumpSum_eq_zero_of_all_ge hall hle, add_zero]
      set θ : ℝ := Real.smoothTransition (x - (tj : ℝ))
      have hθ0 : 0 ≤ θ := Real.smoothTransition.nonneg _
      have hθ1 : θ ≤ 1 := Real.smoothTransition.le_one _
      have hconv : (curSum : ℝ) + (dsig : ℝ) * θ =
          (1 - θ) * (curSum : ℝ) + θ * ((curSum + dsig : Int) : ℝ) := by push_cast; ring
      have hc0 : (loBound : ℝ) ≤ (curSum : ℝ) := by exact_mod_cast hlo0
      have hc1 : (curSum : ℝ) ≤ (hiBound : ℝ) := by exact_mod_cast hhi0
      have hd0 : (loBound : ℝ) ≤ ((curSum + dsig : Int) : ℝ) := by exact_mod_cast hlo1
      have hd1 : ((curSum + dsig : Int) : ℝ) ≤ (hiBound : ℝ) := by exact_mod_cast hhi1
      rw [hconv]
      exact ⟨by nlinarith, by nlinarith⟩
    · have h1 : 1 ≤ x - (tj : ℝ) := by push_cast at hgt; linarith
      rw [Real.smoothTransition.one_of_one_le h1, mul_one, ← add_assoc]
      have hcast : (curSum : ℝ) + (dsig : ℝ) = ((curSum + dsig : Int) : ℝ) := by push_cast; ring
      rw [hcast]
      exact ih hrest (le_of_lt hgt)

private lemma tfJumpList_all_nonneg : tfJumpList.all (fun p => decide (0 ≤ p.1)) = true := by decide
private lemma tfJumpList_sep_0_152 : checkSeparatedJumps 0 152 0 0 tfJumpList = true := by decide

lemma tfSigma_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : tfSigma t = 0 := by
  unfold tfSigma
  have hx : (tfTDen : ℝ) * t ≤ ((0 : Int) : ℝ) := by
    have hTD := tfTDen_pos; simp only [Int.cast_zero]; nlinarith
  rw [evalJumpSum_eq_zero_of_all_ge tfJumpList_all_nonneg hx, zero_div]

lemma tfSigma_bounds (t : ℝ) : 0 ≤ tfSigma t ∧ tfSigma t ≤ (38 / 25 : ℝ) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [tfSigma_eq_zero_of_nonpos ht]; norm_num
  · unfold tfSigma
    have hx : ((0 : Int) : ℝ) ≤ (tfTDen : ℝ) * t := by
      simp only [Int.cast_zero]; exact mul_nonneg (le_of_lt tfTDen_pos) (le_of_lt ht)
    obtain ⟨h0, h1⟩ := evalJumpSum_bounds_of_separated tfJumpList_sep_0_152 hx
    simp only [Int.cast_zero, zero_add] at h0 h1
    have h152 : ((152 : Int) : ℝ) / 100 = (38 / 25 : ℝ) := by norm_num
    exact ⟨div_nonneg h0 (by norm_num), (div_le_div_of_nonneg_right h1 (by norm_num)).trans_eq h152⟩

private def checkPrefixDoneAt (xMin : Int) : Int → List (Int × Int) → Option (Int × List (Int × Int))
  | curSum, [] => some (curSum, [])
  | curSum, (tj, dsig) :: rest =>
    if tj + 1 ≤ xMin then checkPrefixDoneAt xMin (curSum + dsig) rest
    else some (curSum, (tj, dsig) :: rest)

private lemma evalJumpSum_split_at {xMin curSum : Int} {L rem : List (Int × Int)} {outSum : Int}
    {x : ℝ} (hsp : checkPrefixDoneAt xMin curSum L = some (outSum, rem))
    (hx : (xMin : ℝ) ≤ x) :
    (curSum : ℝ) + evalJumpSum x L = (outSum : ℝ) + evalJumpSum x rem := by
  induction L generalizing curSum with
  | nil =>
    simp only [checkPrefixDoneAt, Option.some.injEq, Prod.mk.injEq] at hsp
    rcases hsp with ⟨rfl, rfl⟩; rfl
  | cons p rest ih =>
    rcases p with ⟨tj, dsig⟩
    simp only [checkPrefixDoneAt] at hsp
    split_ifs at hsp with hle
    · have h1 : 1 ≤ x - (tj : ℝ) := by
        have hleR : ((tj + 1 : Int) : ℝ) ≤ (xMin : ℝ) := by exact_mod_cast hle
        push_cast at hleR; linarith
      simp only [evalJumpSum, Real.smoothTransition.one_of_one_le h1, mul_one, ← add_assoc]
      have hc : (curSum : ℝ) + (dsig : ℝ) = ((curSum + dsig : Int) : ℝ) := by push_cast; ring
      rw [hc]; exact ih hsp
    · simp only [Option.some.injEq, Prod.mk.injEq] at hsp
      rcases hsp with ⟨rfl, rfl⟩; rfl

private lemma tfJumpList_ge_half_check :
    (match checkPrefixDoneAt 500000000000 0 tfJumpList with
    | some (s, rem) => checkSeparatedJumps 100 152 s 500000000000 rem
    | none => false) = true := by decide +kernel

lemma tfSigma_ge_one_of_half_le {t : ℝ} (ht : (1 / 2 : ℝ) ≤ t) : 1 ≤ tfSigma t := by
  have hchk := tfJumpList_ge_half_check
  cases hsp : checkPrefixDoneAt 500000000000 0 tfJumpList with
  | none => rw [hsp] at hchk; exact Bool.false_ne_true hchk |>.elim
  | some pair =>
    rcases pair with ⟨s, rem⟩
    rw [hsp] at hchk
    have hx : ((500000000000 : Int) : ℝ) ≤ (tfTDen : ℝ) * t := by norm_num [tfTDen]; linarith
    have heq := evalJumpSum_split_at hsp hx
    simp only [Int.cast_zero, zero_add] at heq
    have hb := (evalJumpSum_bounds_of_separated hchk hx).1
    unfold tfSigma; rw [heq]
    have : ((100 : Int) : ℝ) ≤ (s : ℝ) + evalJumpSum ((tfTDen : ℝ) * t) rem := hb
    push_cast at this; linarith

private lemma tfJumpList_ge_nine_check :
    checkPrefixDoneAt 9000000000000 0 tfJumpList = some (152, []) := by decide

lemma tfSigma_eq_top_of_ge_nine {t : ℝ} (ht : (9 : ℝ) ≤ t) : tfSigma t = (38 / 25 : ℝ) := by
  have hx : ((9000000000000 : Int) : ℝ) ≤ (tfTDen : ℝ) * t := by norm_num [tfTDen]; linarith
  have heq := evalJumpSum_split_at tfJumpList_ge_nine_check hx
  simp only [Int.cast_zero, zero_add, evalJumpSum, add_zero] at heq
  unfold tfSigma; rw [heq]; norm_num

lemma deriv_tfSigma_eq_zero_of_ge_ten {t : ℝ} (ht : (10 : ℝ) ≤ t) : deriv tfSigma t = 0 := by
  have hev : tfSigma =ᶠ[𝓝 t] (fun _ => (38 / 25 : ℝ)) :=
    Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : (9 : ℝ) < t)) fun s hs =>
      tfSigma_eq_top_of_ge_nine (le_of_lt hs)
  exact ((hasDerivAt_const t (38 / 25 : ℝ)).congr_of_eventuallyEq hev).deriv

/-- Schedule alignment checker verifying that every segment in `allTfSegs` aligns with `tfJumpList`
and satisfies the downward-jump discriminant safety margin. -/
private def checkTfSchedule : Int → Int → List (Int × Int) → List TfSeg → Bool
  | curSig, lastEnd, [], [] => decide (curSig = 152 ∧ lastEnd ≤ 10 * tfTDen)
  | _, _, _ :: _, [] => false
  | curSig, lastEnd, remJumps, seg :: srest =>
    if seg.hasJump then
      match remJumps with
      | [] => false
      | (tj, dsig) :: jrest =>
        let nextOk : Bool :=
          match jrest with
          | [] => true
          | (tnext, _) :: _ =>
            jrest.all (fun p => decide (tnext ≤ p.1)) && decide (seg.t1Ns ≤ tnext)
        decide (lastEnd ≤ tj ∧ seg.tPrevNs = tj ∧ seg.t0Ns = tj + 1 ∧
          seg.sig100 = curSig + dsig ∧ 0 ≤ min curSig seg.sig100 ∧
          max curSig seg.sig100 ≤ 152 ∧
          2 * seedB + max 0 (curSig - seg.sig100) * seedB ≤
            200 * edivLo (seg.rhoTubeB * seg.rhoTubeB) seedB) &&
        nextOk &&
        checkTfSchedule seg.sig100 seg.t0Ns jrest srest
    else
      let nextOk : Bool :=
        match remJumps with
        | [] => true
        | (tnext, _) :: _ =>
          remJumps.all (fun p => decide (tnext ≤ p.1)) && decide (seg.t1Ns ≤ tnext)
      decide (lastEnd ≤ seg.t0Ns ∧ seg.t0Ns = seg.tPrevNs ∧ seg.sig100 = curSig) &&
      nextOk &&
      checkTfSchedule curSig lastEnd remJumps srest

set_option maxRecDepth 65536 in
private lemma checkTfSchedule_ok : checkTfSchedule 0 0 tfJumpList allTfSegs = true := by decide +kernel

@[expose] def tfIsig (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, tfSigma s

lemma hasDerivAt_tfIsig (t : ℝ) : HasDerivAt tfIsig (tfSigma t) t := by
  have hcont : Continuous tfSigma := contDiff_tfSigma.continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
    hcont.continuousAt

lemma contDiff_tfIsig : ContDiff ℝ (⊤ : ℕ∞) tfIsig := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    exact contDiff_zero.mpr
      (show Differentiable ℝ tfIsig from fun t => (hasDerivAt_tfIsig t).differentiableAt).continuous
  | succ n _ =>
    have hdiff : Differentiable ℝ tfIsig := fun t => (hasDerivAt_tfIsig t).differentiableAt
    have hdeq : deriv tfIsig = tfSigma := funext fun t => (hasDerivAt_tfIsig t).deriv
    have hcd : ContDiff ℝ ((n : ℕ) + 1 : ℕ∞ω) tfIsig := by
      rw [contDiff_succ_iff_deriv]
      exact ⟨hdiff, fun h => by simp at h, hdeq ▸ contDiff_tfSigma.of_le (by simp)⟩
    exact_mod_cast hcd

lemma tfIsig_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : tfIsig t = 0 := by
  unfold tfIsig
  have h0 : ∀ s ∈ Set.uIcc (0 : ℝ) t, tfSigma s = 0 := by
    intro s hs; rw [Set.uIcc_of_ge ht] at hs; exact tfSigma_eq_zero_of_nonpos hs.2
  rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]

lemma tfIsig_sub_bounds {a b : ℝ} (hab : a ≤ b) :
    0 ≤ tfIsig b - tfIsig a ∧ tfIsig b - tfIsig a ≤ (2 : ℝ) * (b - a) := by
  constructor
  · have hmono : Monotone tfIsig := monotone_of_deriv_nonneg
      (fun t => (hasDerivAt_tfIsig t).differentiableAt)
      (fun t => by rw [(hasDerivAt_tfIsig t).deriv]; exact (tfSigma_bounds t).1)
    linarith [hmono hab]
  · set g : ℝ → ℝ := fun t => (2 : ℝ) * t - tfIsig t
    have hgd : ∀ t : ℝ, HasDerivAt g ((2 : ℝ) - tfSigma t) t := fun t =>
      (((hasDerivAt_id t).const_mul (2 : ℝ)).congr_deriv (by ring)).sub (hasDerivAt_tfIsig t)
    have hmono : Monotone g := monotone_of_deriv_nonneg
      (fun t => (hgd t).differentiableAt)
      (fun t => by rw [(hgd t).deriv]; linarith [(tfSigma_bounds t).2])
    have hle := hmono hab
    dsimp only [g] at hle; linarith

lemma tfIsig_linear_on_plateau {a b c : ℝ}
    (hplat : ∀ s ∈ Icc a b, tfSigma s = c) :
    ∀ t ∈ Icc a b, tfIsig t = tfIsig a + c * (t - a) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · ring
  · set g : ℝ → ℝ := fun s => tfIsig s - (tfIsig a + c * (s - a))
    have hgd : ∀ s : ℝ, HasDerivAt g (tfSigma s - c) s := fun s =>
      (hasDerivAt_tfIsig s).sub
        ((((hasDerivAt_id s).sub_const a).const_mul c).const_add (tfIsig a) |>.congr_deriv (by ring))
    have hdiff : Differentiable ℝ g := fun s => (hgd s).differentiableAt
    have hzero : ∀ s ∈ interior (Icc a t), deriv g s = 0 := by
      intro s hs
      have hmem : s ∈ Icc a b := ⟨(interior_subset hs).1, (interior_subset hs).2.trans ht.2⟩
      rw [(hgd s).deriv, hplat s hmem, sub_self]
    have hmono : MonotoneOn g (Icc a t) := monotoneOn_of_deriv_nonneg (convex_Icc a t)
      hdiff.continuous.continuousOn hdiff.differentiableOn (fun s hs => by rw [hzero s hs])
    have hanti : AntitoneOn g (Icc a t) := antitoneOn_of_deriv_nonpos (convex_Icc a t)
      hdiff.continuous.continuousOn hdiff.differentiableOn (fun s hs => by rw [hzero s hs])
    have ha0 : g a = 0 := by dsimp only [g]; ring
    have h1 := hmono (left_mem_Icc.mpr (le_of_lt hlt)) (right_mem_Icc.mpr (le_of_lt hlt)) (le_of_lt hlt)
    have h2 := hanti (left_mem_Icc.mpr (le_of_lt hlt)) (right_mem_Icc.mpr (le_of_lt hlt)) (le_of_lt hlt)
    have hgt : g t = 0 := by linarith
    dsimp only [g] at hgt; linarith

@[expose] def tfS1 (t : ℝ) : ℝ :=
  -(36 / 25 : ℝ) * Real.exp (-tfIsig t)

@[expose] def tfQS1Sq (t : ℝ) : ℝ :=
  (142884 / 15625 : ℝ) * Real.exp (2 * t - 2 * tfIsig t)

lemma contDiff_tfS1 : ContDiff ℝ (⊤ : ℕ∞) tfS1 :=
  contDiff_const.mul (Real.contDiff_exp.comp contDiff_tfIsig.neg)

private lemma contDiff_tfQS1Sq : ContDiff ℝ (⊤ : ℕ∞) tfQS1Sq :=
  contDiff_const.mul (Real.contDiff_exp.comp
    ((contDiff_const.mul contDiff_id).sub (contDiff_const.mul contDiff_tfIsig)))

lemma hasDerivAt_tfS1 (t : ℝ) : HasDerivAt tfS1 (-tfSigma t * tfS1 t) t := by
  have hneg : HasDerivAt (fun s : ℝ => -tfIsig s) (-tfSigma t) t := (hasDerivAt_tfIsig t).neg
  have hexp : HasDerivAt (fun s : ℝ => -(36 / 25 : ℝ) * Real.exp (-tfIsig s))
      (-(36 / 25 : ℝ) * (Real.exp (-tfIsig t) * (-tfSigma t))) t :=
    (hneg.exp).const_mul (-(36 / 25 : ℝ))
  change HasDerivAt (fun s : ℝ => -(36 / 25 : ℝ) * Real.exp (-tfIsig s)) (-tfSigma t * tfS1 t) t
  convert hexp using 1
  unfold tfS1
  ring

lemma tfS1_eq_of_nonpos {t : ℝ} (ht : t ≤ 0) : tfS1 t = -(36 / 25 : ℝ) := by
  unfold tfS1; rw [tfIsig_eq_zero_of_nonpos ht, neg_zero, Real.exp_zero, mul_one]

lemma tfQS1Sq_eq_mul_tfS1_sq (t : ℝ) :
    (21 / 10 : ℝ) ^ 2 * Real.exp (2 * t) * (tfS1 t) ^ 2 = tfQS1Sq t := by
  unfold tfS1 tfQS1Sq
  have hsq : (Real.exp (-tfIsig t)) ^ 2 = Real.exp (-2 * tfIsig t) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc (21 / 10 : ℝ) ^ 2 * Real.exp (2 * t) * (-(36 / 25 : ℝ) * Real.exp (-tfIsig t)) ^ 2
      = (142884 / 15625 : ℝ) * (Real.exp (2 * t) * (Real.exp (-tfIsig t)) ^ 2) := by ring
    _ = (142884 / 15625 : ℝ) * Real.exp (2 * t - 2 * tfIsig t) := by
        rw [hsq, ← Real.exp_add]; congr 2; ring

private lemma two_t_sub_two_tfIsig_le_one (t : ℝ) : 2 * t - 2 * tfIsig t ≤ 1 := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [tfIsig_eq_zero_of_nonpos ht0]; linarith
  · rcases le_or_gt t (1 / 2 : ℝ) with hth | hth
    · have his_nn : 0 ≤ tfIsig t := by
        have h0 := tfIsig_eq_zero_of_nonpos (le_rfl : (0 : ℝ) ≤ 0)
        have hb := (tfIsig_sub_bounds (le_of_lt ht0)).1
        linarith
      linarith
    · set g : ℝ → ℝ := fun s => 2 * s - 2 * tfIsig s
      have hgd : ∀ s : ℝ, HasDerivAt g (2 - 2 * tfSigma s) s := fun s =>
        (((hasDerivAt_id s).const_mul (2 : ℝ)).congr_deriv (by ring)).sub
          ((hasDerivAt_tfIsig s).const_mul (2 : ℝ))
      have hanti : AntitoneOn g (Ici (1 / 2 : ℝ)) := antitoneOn_of_deriv_nonpos
        (convex_Ici (1 / 2 : ℝ))
        (show Differentiable ℝ g from fun s => (hgd s).differentiableAt).continuous.continuousOn
        (show Differentiable ℝ g from fun s => (hgd s).differentiableAt).differentiableOn
        (fun s hs => by
          rw [(hgd s).deriv]
          have h1 := tfSigma_ge_one_of_half_le (interior_subset hs)
          linarith)
      have hle := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hth)) (le_of_lt hth)
      have his_half_nn : 0 ≤ tfIsig (1 / 2 : ℝ) := by
        have h0 := tfIsig_eq_zero_of_nonpos (le_rfl : (0 : ℝ) ≤ 0)
        have hb := (tfIsig_sub_bounds (by norm_num : (0 : ℝ) ≤ 1 / 2)).1
        linarith
      dsimp only [g] at hle; linarith

/-! ### 3. Smoothly clamped ODE vector field `tfVecField` and global `C^∞` solution `tfY` -/

/-- Clamped inverse square root `(clampPos (1/4) W)^{-1/2}`. -/
private def tfClampedS (W : ℝ) : ℝ :=
  (Real.sqrt (clampPos (1 / 4 : ℝ) W))⁻¹

/-- Clamped square-root discriminant `sqrt(clampPos (1/200) R)`. -/
private def tfClampedRho (sig W T : ℝ) : ℝ :=
  Real.sqrt (clampPos (1 / 200 : ℝ) (seedDiscRRaw sig (tfClampedS W) T))

/-- Exact uncutoff vector field evaluated with `(s, ρ)` at `(qS1, σ, W, Π, T)`. -/
private def tfRawFWith (qS1 sig W Pi T s rho : ℝ) : Vec3 :=
  vec3Mk
    ((1 - W) + (1 / 4 : ℝ) * qS1 * Pi * ((2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2))
    ((2 * sig - 3 + 3 * s * T) * Pi + 2 * s * T - 2 * T ^ 2)
    ((sig - 3) * T + s * (3 * s * T + sig - 2 + 4 * rho))

/-- Globally `C^∞`, compactly-supported-in-`Y` regularized vector field `F_ψ : ℝ → Vec3 → Vec3`. -/
private def tfVecField (t : ℝ) (Y : Vec3) : Vec3 :=
  let sig := tfSigma t
  let s := tfClampedS (Y 0)
  let rho := tfClampedRho sig (Y 0) (Y 2)
  tfBoxChi Y • tfRawFWith (tfQS1Sq t) sig (Y 0) (Y 1) (Y 2) s rho

/-- Constant flat-Kasner equilibrium state `Y₀ = (1, 4/3, 1)` for `t ≤ 0`. -/
private def tfY0 : Vec3 :=
  vec3Mk 1 (4 / 3) 1

private lemma contDiff_tfClampedS : ContDiff ℝ (⊤ : ℕ∞) tfClampedS := by
  unfold tfClampedS
  have hpos : ∀ W : ℝ, clampPos (1 / 4 : ℝ) W ≠ 0 :=
    fun W => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_clampPos (by norm_num) W))
  have hsqrt : ContDiff ℝ (⊤ : ℕ∞) (fun W : ℝ => Real.sqrt (clampPos (1 / 4 : ℝ) W)) := by
    rw [contDiff_iff_contDiffAt]
    intro W
    exact (contDiff_clampPos (1 / 4 : ℝ) |>.contDiffAt).sqrt (hpos W)
  rw [contDiff_iff_contDiffAt]
  intro W
  exact hsqrt.contDiffAt.inv (ne_of_gt (Real.sqrt_pos.mpr
    (lt_of_lt_of_le (by norm_num) (le_clampPos (by norm_num) W))))

private lemma contDiff_tfVecField_uncurry :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry tfVecField) := by
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.1) := contDiff_fst
  have hY : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.2) := contDiff_snd
  have hW : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.2 0) := contDiff_vec3_apply hY 0
  have hPi : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.2 1) := contDiff_vec3_apply hY 1
  have hT : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.2 2) := contDiff_vec3_apply hY 2
  have hsig : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => tfSigma p.1) :=
    contDiff_tfSigma.comp ht
  have hq : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => tfQS1Sq p.1) :=
    contDiff_tfQS1Sq.comp ht
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => tfClampedS (p.2 0)) :=
    contDiff_tfClampedS.comp hW
  have hRraw : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => seedDiscRRaw (tfSigma p.1) (tfClampedS (p.2 0)) (p.2 2)) := by
    unfold seedDiscRRaw
    exact (hT.pow 2).add (contDiff_const.mul
      ((contDiff_const.sub hsig).sub ((contDiff_const.mul hs).mul hT)))
  have hRcl : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 =>
        clampPos (1 / 200 : ℝ) (seedDiscRRaw (tfSigma p.1) (tfClampedS (p.2 0)) (p.2 2))) :=
    (contDiff_clampPos (1 / 200 : ℝ)).comp hRraw
  have hrho : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => tfClampedRho (tfSigma p.1) (p.2 0) (p.2 2)) := by
    unfold tfClampedRho
    rw [contDiff_iff_contDiffAt]
    intro p
    exact hRcl.contDiffAt.sqrt (ne_of_gt
      (lt_of_lt_of_le (by norm_num) (le_clampPos (by norm_num) _)))
  have hchi : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => tfBoxChi p.2) :=
    contDiff_tfBoxChi.comp hY
  have hF0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 =>
      (1 - p.2 0) + (1 / 4 : ℝ) * tfQS1Sq p.1 * p.2 1 *
        ((2 * tfSigma p.1 - 3 + 6 * tfClampedS (p.2 0) * p.2 2) * p.2 1 - 4 * p.2 2 ^ 2)) :=
    (contDiff_const.sub hW).add
      (((contDiff_const.mul hq).mul hPi).mul
        (((((contDiff_const.mul hsig).sub contDiff_const).add
          ((contDiff_const.mul hs).mul hT)).mul hPi).sub (contDiff_const.mul (hT.pow 2))))
  have hF1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 =>
      (2 * tfSigma p.1 - 3 + 3 * tfClampedS (p.2 0) * p.2 2) * p.2 1 +
        2 * tfClampedS (p.2 0) * p.2 2 - 2 * p.2 2 ^ 2) :=
    ((((((contDiff_const.mul hsig).sub contDiff_const).add
      ((contDiff_const.mul hs).mul hT)).mul hPi).add
        ((contDiff_const.mul hs).mul hT)).sub (contDiff_const.mul (hT.pow 2)))
  have hF2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 =>
      (tfSigma p.1 - 3) * p.2 2 + tfClampedS (p.2 0) *
        (3 * tfClampedS (p.2 0) * p.2 2 + tfSigma p.1 - 2 +
          4 * tfClampedRho (tfSigma p.1) (p.2 0) (p.2 2))) :=
    ((hsig.sub contDiff_const).mul hT).add
      (hs.mul (((((contDiff_const.mul hs).mul hT).add hsig).sub contDiff_const).add
        (contDiff_const.mul hrho)))
  change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 =>
    tfBoxChi p.2 • vec3Mk _ _ _)
  exact hchi.smul (contDiff_vec3Mk hF0 hF1 hF2)

private lemma tfVecField_eq_zero_of_norm_ge {t : ℝ} {Y : Vec3} (hY : (15 : ℝ) ≤ ‖Y‖) :
    tfVecField t Y = 0 := by
  by_cases hchi : tfBoxChi Y = 0
  · simp [tfVecField, hchi]
  · exfalso
    obtain ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩ := tfBoxChi_support_bounds hchi
    have hsq : (15 : ℝ) ^ 2 ≤ ‖Y‖ ^ 2 := sq_le_sq' (by linarith) hY
    rw [norm_sq_eq_sum_fin3] at hsq
    nlinarith

private lemma tfVecField_kasner_nonpos {t : ℝ} (ht : t ≤ 0) :
    tfVecField t tfY0 = 0 := by
  unfold tfVecField tfY0
  simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
  rw [tfSigma_eq_zero_of_nonpos ht]
  have hs : tfClampedS 1 = 1 := by
    unfold tfClampedS
    rw [clampPos_eq_self (by norm_num) (by norm_num), Real.sqrt_one, inv_one]
  have hrho : tfClampedRho 0 1 1 = (1 / 2 : ℝ) := by
    unfold tfClampedRho seedDiscRRaw
    rw [hs]
    have hr : (1 : ℝ) ^ 2 + 1 / 2 * (3 / 2 - 0 - 3 * 1 * 1) = (1 / 4 : ℝ) := by norm_num
    rw [hr, clampPos_eq_self (by norm_num) (by norm_num)]
    have hsq : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  rw [hs, hrho]
  unfold tfRawFWith
  have h0 : (1 : ℝ) - 1 + 1 / 4 * tfQS1Sq t * (4 / 3) *
      ((2 * 0 - 3 + 6 * 1 * 1) * (4 / 3) - 4 * 1 ^ 2) = 0 := by ring
  have h1 : ((2 : ℝ) * 0 - 3 + 3 * 1 * 1) * (4 / 3) + 2 * 1 * 1 - 2 * 1 ^ 2 = 0 := by ring
  have h2 : ((0 : ℝ) - 3) * 1 + 1 * (3 * 1 * 1 + 0 - 2 + 4 * (1 / 2)) = 0 := by ring
  rw [h0, h1, h2]
  simp [vec3Mk]

private lemma exists_global_bounds_on_slab (N : ℕ) :
    ∃ L K : ℝ≥0,
      (∀ t ∈ Icc (-(N : ℝ)) (N : ℝ), ∀ Y : Vec3, ‖tfVecField t Y‖ ≤ (L : ℝ)) ∧
      (∀ t ∈ Icc (-(N : ℝ)) (N : ℝ), LipschitzWith K (tfVecField t)) := by
  let S_N : Set (ℝ × Vec3) := Icc (-(N : ℝ)) (N : ℝ) ×ˢ closedBall (0 : Vec3) 16
  have hcomp : IsCompact S_N := isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) 16)
  have hcd1 : ContDiff ℝ 1 (Function.uncurry tfVecField) :=
    contDiff_tfVecField_uncurry.of_le (by simp)
  have hcontF : Continuous (Function.uncurry tfVecField) := hcd1.continuous
  obtain ⟨L0, hL0⟩ := hcomp.exists_bound_of_continuousOn hcontF.continuousOn
  let L : ℝ≥0 := ⟨max L0 0, le_max_right L0 0⟩
  have hnorm_le : ∀ t ∈ Icc (-(N : ℝ)) (N : ℝ), ∀ Y : Vec3, ‖tfVecField t Y‖ ≤ (L : ℝ) := by
    intro t ht Y
    by_cases hY : ‖Y‖ ≤ 16
    · have hmem : (t, Y) ∈ S_N := ⟨ht, by simpa [mem_closedBall, dist_zero_right] using hY⟩
      exact (hL0 (t, Y) hmem).trans (le_max_left L0 0)
    · rw [tfVecField_eq_zero_of_norm_ge (by linarith : (15 : ℝ) ≤ ‖Y‖), norm_zero]
      exact le_max_right L0 0
  have hcontDF : Continuous (fun p : ℝ × Vec3 => fderiv ℝ (Function.uncurry tfVecField) p) :=
    hcd1.continuous_fderiv one_ne_zero
  obtain ⟨K0, hK0⟩ := hcomp.exists_bound_of_continuousOn hcontDF.continuousOn
  let K : ℝ≥0 := ⟨max K0 0, le_max_right K0 0⟩
  have hlip : ∀ t ∈ Icc (-(N : ℝ)) (N : ℝ), LipschitzWith K (tfVecField t) := by
    intro t ht
    rw [← lipschitzOnWith_univ]
    apply convex_univ.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · intro Y _
      have hd : DifferentiableAt ℝ (Function.uncurry tfVecField) (t, Y) :=
        hcd1.differentiable one_ne_zero (t, Y)
      exact hd.comp Y ((differentiableAt_const t).prodMk differentiableAt_id)
    · intro Y _
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      by_cases hY : ‖Y‖ ≤ 16
      · have hmem : (t, Y) ∈ S_N := ⟨ht, by simpa [mem_closedBall, dist_zero_right] using hY⟩
        have hinr : HasFDerivAt (fun Z : Vec3 => (t, Z))
            (ContinuousLinearMap.inr ℝ ℝ Vec3) Y :=
          ((hasFDerivAt_const t Y).prodMk (hasFDerivAt_id Y))
        have hd : DifferentiableAt ℝ (Function.uncurry tfVecField) (t, Y) :=
          hcd1.differentiable one_ne_zero (t, Y)
        have hfeq : fderiv ℝ (tfVecField t) Y =
            (fderiv ℝ (Function.uncurry tfVecField) (t, Y)).comp
              (ContinuousLinearMap.inr ℝ ℝ Vec3) :=
          (hd.hasFDerivAt.comp Y hinr).fderiv
        rw [hfeq]
        calc ‖(fderiv ℝ (Function.uncurry tfVecField) (t, Y)).comp
              (ContinuousLinearMap.inr ℝ ℝ Vec3)‖
            ≤ ‖fderiv ℝ (Function.uncurry tfVecField) (t, Y)‖ *
                ‖(ContinuousLinearMap.inr ℝ ℝ Vec3)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖fderiv ℝ (Function.uncurry tfVecField) (t, Y)‖ * 1 := by
              gcongr
              exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
                simp [Prod.norm_def]
          _ = ‖fderiv ℝ (Function.uncurry tfVecField) (t, Y)‖ := mul_one _
          _ ≤ K0 := hK0 (t, Y) hmem
          _ ≤ (K : ℝ) := le_max_left K0 0
      · have hopen : IsOpen {Z : Vec3 | (15 : ℝ) < ‖Z‖} :=
          isOpen_lt continuous_const continuous_norm
        have hmem15 : Y ∈ {Z : Vec3 | (15 : ℝ) < ‖Z‖} := by
          change (15 : ℝ) < ‖Y‖; linarith
        have hev : tfVecField t =ᶠ[𝓝 Y] (fun _ => (0 : Vec3)) :=
          Filter.eventually_of_mem (hopen.mem_nhds hmem15) fun Z hZ =>
            tfVecField_eq_zero_of_norm_ge (le_of_lt hZ)
        have h0fd : HasFDerivAt (tfVecField t) (0 : Vec3 →L[ℝ] Vec3) Y :=
          (hasFDerivAt_const (0 : Vec3) Y).congr_of_eventuallyEq hev
        rw [h0fd.fderiv, norm_zero]
        exact le_max_right K0 0
  exact ⟨L, K, hnorm_le, hlip⟩

private lemma exists_slab_solution (N : ℕ) :
    ∃ α : ℝ → Vec3, α 0 = tfY0 ∧
      ∀ t ∈ Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ),
        HasDerivWithinAt α (tfVecField t (α t))
          (Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)) t := by
  set M : ℕ := N + 1
  obtain ⟨L, K, hL, hK⟩ := exists_global_bounds_on_slab M
  have h0mem : (0 : ℝ) ∈ Icc (-(M : ℝ)) (M : ℝ) := by
    constructor <;> [linarith [Nat.cast_nonneg (α := ℝ) M]; exact Nat.cast_nonneg M]
  let a : ℝ≥0 := L * (M : ℝ≥0) + 1
  have hpl : IsPicardLindelof tfVecField ⟨0, h0mem⟩ tfY0 a 0 L K :=
    { lipschitzOnWith := fun t ht => (hK t ht).lipschitzOnWith
      continuousOn := fun x _ =>
        (contDiff_tfVecField_uncurry.continuous.comp
          (continuous_id.prodMk (continuous_const (y := x)))).continuousOn
      norm_le := fun t ht x _ => hL t ht x
      mul_max_le := by
        rw [tsub_zero]
        dsimp only [a]
        push_cast
        simp only [sub_zero, zero_sub, neg_neg, max_self]
        linarith }
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private def tfSolSlab (N : ℕ) : ℝ → Vec3 :=
  (exists_slab_solution N).choose

private lemma tfSolSlab_zero (N : ℕ) : tfSolSlab N 0 = tfY0 :=
  (exists_slab_solution N).choose_spec.1

private lemma tfSolSlab_derivWithin (N : ℕ) :
    ∀ t ∈ Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ),
      HasDerivWithinAt (tfSolSlab N) (tfVecField t (tfSolSlab N t))
        (Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)) t :=
  (exists_slab_solution N).choose_spec.2

private lemma tfSolSlab_hasDerivAt (N : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)) :
    HasDerivAt (tfSolSlab N) (tfVecField t (tfSolSlab N t)) t :=
  (tfSolSlab_derivWithin N t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

private lemma tfSolSlab_eqOn {M N : ℕ} (hMN : M ≤ N) :
    EqOn (tfSolSlab M) (tfSolSlab N)
      (Icc (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ)) := by
  obtain ⟨_, K, _, hK⟩ := exists_global_bounds_on_slab (N + 1)
  have hMN1 : ((M + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hMN 1
  have hsub : Icc (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ) ⊆
      Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h0 : (0 : ℝ) ∈ Ioo (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    exact ⟨by linarith, hpos⟩
  apply ODE_solution_unique_of_mem_Icc
    (v := tfVecField) (s := fun _ => Set.univ) (K := K) (t₀ := 0)
  · intro t ht; exact (hK t (hsub ⟨le_of_lt ht.1, le_of_lt ht.2⟩)).lipschitzOnWith
  · exact h0
  · exact (show ContinuousOn (tfSolSlab M) _ from fun t ht => (tfSolSlab_derivWithin M t ht).continuousWithinAt)
  · intro t ht; exact tfSolSlab_hasDerivAt M ht
  · intro _ _; trivial
  · exact (show ContinuousOn (tfSolSlab N) _ from fun t ht => (tfSolSlab_derivWithin N t ht).continuousWithinAt).mono hsub
  · intro t ht
    exact tfSolSlab_hasDerivAt N ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro _ _; trivial
  · rw [tfSolSlab_zero M, tfSolSlab_zero N]

/-- Global `C^∞` trajectory `Y(t) = (W(t), Π(t), T(t))` of `tfVecField` on `ℝ`. -/
def tfY (t : ℝ) : Vec3 :=
  tfSolSlab (Nat.ceil |t| + 1) t

private lemma tfY_eq_slab_on {N : ℕ} {t : ℝ}
    (ht : t ∈ Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)) :
    tfY t = tfSolSlab N t := by
  unfold tfY
  set M : ℕ := Nat.ceil |t| + 1
  rcases le_total M N with hMN | hNM
  · have habs : |t| ≤ ((M + 1 : ℕ) : ℝ) := by
      have hc : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
      have hm : (Nat.ceil |t| : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
        dsimp only [M]; push_cast; linarith
      exact hc.trans hm
    exact tfSolSlab_eqOn hMN ⟨(abs_le.mp habs).1, (abs_le.mp habs).2⟩
  · exact (tfSolSlab_eqOn hNM ht).symm

private lemma hasDerivAt_tfY (t : ℝ) :
    HasDerivAt tfY (tfVecField t (tfY t)) t := by
  let N : ℕ := Nat.ceil |t| + 1
  have hN : |t| < ((N + 1 : ℕ) : ℝ) := by
    have hc : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
    dsimp only [N]; push_cast; linarith
  have ht_mem : t ∈ Ioo (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ) := abs_lt.mp hN
  have hev : tfY =ᶠ[𝓝 t] tfSolSlab N :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht_mem.1 ht_mem.2) fun s hs =>
      tfY_eq_slab_on ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  have hyt : tfY t = tfSolSlab N t := hev.self_of_nhds
  rw [hyt]
  exact (tfSolSlab_hasDerivAt N ht_mem).congr_of_eventuallyEq hev

private lemma contDiff_tfY : ContDiff ℝ (⊤ : ℕ∞) tfY := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    have hd : Differentiable ℝ tfY := fun t => (hasDerivAt_tfY t).differentiableAt
    exact contDiff_zero.mpr hd.continuous
  | succ n ih =>
    have hdiff : Differentiable ℝ tfY := fun t => (hasDerivAt_tfY t).differentiableAt
    have hdeq : deriv tfY = fun t => Function.uncurry tfVecField (t, tfY t) :=
      funext fun t => (hasDerivAt_tfY t).deriv
    have hcd : ContDiff ℝ ((n : ℕ) + 1 : ℕ∞ω) tfY := by
      rw [contDiff_succ_iff_deriv]
      refine ⟨hdiff, fun h => by simp at h, ?_⟩
      rw [hdeq]
      exact (contDiff_tfVecField_uncurry.of_le (by simp)).comp (contDiff_id.prodMk ih)
    exact_mod_cast hcd

private lemma tfY_eq_kasner_of_nonpos {t : ℝ} (ht : t ≤ 0) : tfY t = tfY0 := by
  let N : ℕ := Nat.ceil |t| + 1
  obtain ⟨_, K, _, hK⟩ := exists_global_bounds_on_slab (N + 1)
  have hN : -((N + 1 : ℕ) : ℝ) < t := by
    have hc : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
    have habs := (abs_le.mp hc).1
    dsimp only [N]; push_cast; linarith
  have hsub : Icc (-((N + 1 : ℕ) : ℝ)) 0 ⊆ Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ) :=
    fun x hx => ⟨hx.1, hx.2.trans (by positivity)⟩
  have heqOn : EqOn tfY (fun _ => tfY0) (Icc (-((N + 1 : ℕ) : ℝ)) 0) := by
    apply ODE_solution_unique_of_mem_Icc_left
      (v := tfVecField) (s := fun _ => Set.univ) (K := K)
    · intro s hs; exact (hK s (hsub ⟨le_of_lt hs.1, hs.2⟩)).lipschitzOnWith
    · exact contDiff_tfY.continuous.continuousOn
    · intro s hs; exact (hasDerivAt_tfY s).hasDerivWithinAt
    · intro _ _; trivial
    · exact continuousOn_const
    · intro s hs
      rw [tfVecField_kasner_nonpos hs.2]
      exact (hasDerivAt_const s tfY0).hasDerivWithinAt
    · intro _ _; trivial
    · rw [tfY_eq_slab_on (N := 0) (by norm_num), tfSolSlab_zero 0]
  exact heqOn ⟨le_of_lt hN, ht⟩

/-- Radial metric factor `W(t) = tfY t 0`. -/
@[expose] def tfW (t : ℝ) : ℝ := tfY t 0

/-- Normalized radial trace component `Π(t) = tfY t 1`. -/
@[expose] def tfPi (t : ℝ) : ℝ := tfY t 1

/-- Scaled tangential component `T(t) = tfY t 2`. -/
@[expose] def tfT (t : ℝ) : ℝ := tfY t 2


private lemma norm_seedDVec_tfVecField_le_4000 (t : ℝ) (Y : Vec3) :
    ‖seedDVec (tfVecField t Y)‖ ≤ 4000 := by
  by_cases hchi : tfBoxChi Y = 0
  · simp [tfVecField, seedDVec, hchi, vec3Mk]
  · obtain ⟨hW0, hW1, hPi0, hPi1, hT0, hT1⟩ := tfBoxChi_support_bounds hchi
    have hchi_nn : 0 ≤ tfBoxChi Y := tfBoxChi_nonneg Y
    have hchi_le : tfBoxChi Y ≤ 1 := tfBoxChi_le_one Y
    have hexp_le : Real.exp (2 * t - 2 * tfIsig t) ≤ (4 : ℝ) := by
      have hle1 := two_t_sub_two_tfIsig_le_one t
      have he_half : Real.exp (1 / 2 : ℝ) ≤ (2 : ℝ) := by
        have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
        have hp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
        have hm : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
          calc (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)
              = (-(1 / 2 : ℝ) + 1) * Real.exp (1 / 2 : ℝ) := by ring
            _ ≤ Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right h1 (le_of_lt hp)
            _ = 1 := by rw [← Real.exp_add]; norm_num
        linarith
      have h2 : Real.exp (1 : ℝ) = (Real.exp (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      calc Real.exp (2 * t - 2 * tfIsig t)
          ≤ Real.exp (1 : ℝ) := Real.exp_le_exp.mpr hle1
        _ = (Real.exp (1 / 2 : ℝ)) ^ 2 := h2
        _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) he_half 2
        _ = 4 := by norm_num
    have hq_nn : 0 ≤ tfQS1Sq t := by unfold tfQS1Sq; positivity
    have hq_le : tfQS1Sq t ≤ 40 := by unfold tfQS1Sq; linarith
    have hs_nn : 0 ≤ tfClampedS (Y 0) := by unfold tfClampedS; positivity
    have hs_le : tfClampedS (Y 0) ≤ 2 := by
      unfold tfClampedS
      have hcl : (1 / 4 : ℝ) ≤ clampPos (1 / 4 : ℝ) (Y 0) := le_clampPos (by norm_num) (Y 0)
      have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (clampPos (1 / 4 : ℝ) (Y 0)) := by
        have : (1 / 2 : ℝ) = Real.sqrt (1 / 4 : ℝ) := by
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]; exact Real.sqrt_le_sqrt hcl
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num at hsq ⊢; linarith
    have hsig_b := tfSigma_bounds t
    have hrho_nn : 0 ≤ tfClampedRho (tfSigma t) (Y 0) (Y 2) := by unfold tfClampedRho; positivity
    have hrho_le : tfClampedRho (tfSigma t) (Y 0) (Y 2) ≤ 3 := by
      unfold tfClampedRho
      have hR_le : seedDiscRRaw (tfSigma t) (tfClampedS (Y 0)) (Y 2) ≤ 9 := by
        unfold seedDiscRRaw
        have hsT_lo : (-1 : ℝ) ≤ tfClampedS (Y 0) * Y 2 := by nlinarith
        nlinarith [hsig_b.1]
      have hcl_le : clampPos (1 / 200 : ℝ)
          (seedDiscRRaw (tfSigma t) (tfClampedS (Y 0)) (Y 2)) ≤ 9 :=
        clampPos_le_of_le (by norm_num) (by norm_num) hR_le
      calc Real.sqrt (clampPos (1 / 200 : ℝ) _)
          ≤ Real.sqrt 9 := Real.sqrt_le_sqrt hcl_le
        _ = 3 := by rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    apply (norm_seedDVec_le_l1 (tfVecField t Y)).trans
    simp only [tfVecField, tfRawFWith, PiLp.smul_apply, smul_eq_mul,
      vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two, abs_mul, abs_of_nonneg hchi_nn]
    set s := tfClampedS (Y 0)
    set rho := tfClampedRho (tfSigma t) (Y 0) (Y 2)
    have hsT0 : (-1 : ℝ) ≤ s * Y 2 := by nlinarith
    have hsT1 : s * Y 2 ≤ 3 := by nlinarith
    have hT2 : (Y 2) ^ 2 ≤ (9 / 4 : ℝ) := by nlinarith
    have hT2_nn : 0 ≤ (Y 2) ^ 2 := sq_nonneg (Y 2)
    have hF0 : |(1 - Y 0) + (1 / 4 : ℝ) * tfQS1Sq t * Y 1 *
        ((2 * tfSigma t - 3 + 6 * s * Y 2) * Y 1 - 4 * (Y 2) ^ 2)| ≤ 20000 := by
      have hbrk0 : (-130 : ℝ) ≤ (2 * tfSigma t - 3 + 6 * s * Y 2) * Y 1 - 4 * (Y 2) ^ 2 := by
        nlinarith [hsig_b.1, hsig_b.2]
      have hbrk1 : (2 * tfSigma t - 3 + 6 * s * Y 2) * Y 1 - 4 * (Y 2) ^ 2 ≤ 120 := by
        nlinarith [hsig_b.1, hsig_b.2]
      have hqPi0 : (-60 : ℝ) ≤ (1 / 4 : ℝ) * tfQS1Sq t * Y 1 := by nlinarith
      have hqPi1 : (1 / 4 : ℝ) * tfQS1Sq t * Y 1 ≤ 50 := by nlinarith
      rw [abs_le]; constructor <;> nlinarith
    have hF1 : |(2 * tfSigma t - 3 + 3 * s * Y 2) * Y 1 + 2 * s * Y 2 - 2 * (Y 2) ^ 2| ≤ 100 := by
      rw [abs_le]; constructor <;> nlinarith [hsig_b.1, hsig_b.2]
    have hF2 : |(tfSigma t - 3) * Y 2 + s * (3 * s * Y 2 + tfSigma t - 2 + 4 * rho)| ≤ 100 := by
      rw [abs_le]; constructor <;> nlinarith [hsig_b.1, hsig_b.2]
    nlinarith [abs_nonneg ((1 - Y 0) + (1 / 4 : ℝ) * tfQS1Sq t * Y 1 *
        ((2 * tfSigma t - 3 + 6 * s * Y 2) * Y 1 - 4 * (Y 2) ^ 2)),
      abs_nonneg ((2 * tfSigma t - 3 + 3 * s * Y 2) * Y 1 + 2 * s * Y 2 - 2 * (Y 2) ^ 2),
      abs_nonneg ((tfSigma t - 3) * Y 2 + s * (3 * s * Y 2 + tfSigma t - 2 + 4 * rho))]

/-! ### 4. Soundness of the 221-segment Chebyshev–Sylvester certificate on `[0, 10]` -/

/-- Exact uncutoff region `TfK1` where all clamps and `tfBoxChi` equal `1`. -/
def TfK1 (t : ℝ) (Y : Vec3) : Prop :=
  (1 / 2 : ℝ) ≤ Y 0 ∧ Y 0 ≤ 8 ∧
  (-5 : ℝ) ≤ Y 1 ∧ Y 1 ≤ 4 ∧
  (-1 / 5 : ℝ) ≤ Y 2 ∧ Y 2 ≤ 11 / 10 ∧
  (1 / 100 : ℝ) ≤ seedDiscRRaw (tfSigma t) ((Real.sqrt (Y 0))⁻¹) (Y 2)

private lemma tfVecField_eq_raw_of_TfK1 {t : ℝ} {Y : Vec3} (hK : TfK1 t Y) :
    tfVecField t Y =
      tfRawFWith (tfQS1Sq t) (tfSigma t) (Y 0) (Y 1) (Y 2)
        ((Real.sqrt (Y 0))⁻¹)
        (Real.sqrt (seedDiscRRaw (tfSigma t) ((Real.sqrt (Y 0))⁻¹) (Y 2))) := by
  rcases hK with ⟨hW0, hW1, hPi0, hPi1, hT0, hT1, hR⟩
  unfold tfVecField
  dsimp only
  have hs : tfClampedS (Y 0) = (Real.sqrt (Y 0))⁻¹ := by
    unfold tfClampedS; rw [clampPos_eq_self (by norm_num) (by linarith)]
  have hrho : tfClampedRho (tfSigma t) (Y 0) (Y 2) =
      Real.sqrt (seedDiscRRaw (tfSigma t) ((Real.sqrt (Y 0))⁻¹) (Y 2)) := by
    unfold tfClampedRho; rw [hs, clampPos_eq_self (by norm_num) (by linarith)]
  have hchi : tfBoxChi Y = 1 := tfBoxChi_eq_one ⟨hW0, hW1⟩ ⟨hPi0, hPi1⟩ ⟨hT0, hT1⟩
  rw [hs, hrho, hchi, one_smul]

namespace TfSeg
def pPiHiBCert (seg : TfSeg) : Int := polyHiB 1 1 seg.pPi
def qHatBCert (seg : TfSeg) : Int := polyHiB 1 1 seg.pq
def rhoMaxBCert (seg : TfSeg) : Int := polyHiB 1 1 seg.prho
def riMaxBCert (seg : TfSeg) : Int := polyHiB 1 1 seg.prhoInv
def s3MaxBCert (seg : TfSeg) : Int := polyHiB 1 1 seg.ps3
def ps2Cert (seg : TfSeg) : List Int := polyMul seg.ps seg.ps
def pspTCert (seg : TfSeg) : List Int := polyMul seg.ps seg.pT
def pT2Cert (seg : TfSeg) : List Int := polyMul seg.pT seg.pT
def pPi2Cert (seg : TfSeg) : List Int := polyMul seg.pPi seg.pPi
def pspPiCert (seg : TfSeg) : List Int := polyMul seg.ps seg.pPi
def ps3pTCert (seg : TfSeg) : List Int := polyMul seg.ps3 seg.pT
def pqpPiCert (seg : TfSeg) : List Int := polyMul seg.pq seg.pPi
def pPi2ps3pTCert (seg : TfSeg) : List Int := polyMul seg.pPi2Cert seg.ps3pTCert
def psps3pTCert (seg : TfSeg) : List Int := polyMul seg.ps seg.ps3pTCert
def errS3BCert (seg : TfSeg) : Int :=
  polyHiB 3 1 (polySub (polyScale (seedS ^ 2) seg.ps3) (polyMul seg.ps seg.ps2Cert)) +
    3 * mulHi (mulHi (seg.sHatBCert + seg.errSBCert) (seg.sHatBCert + seg.errSBCert)) seg.errSBCert
def brkWS3Cert (seg : TfSeg) : List Int :=
  polySub (polyMul seg.pPi (polyAdd [(2 * seg.sig100 - 300) * (seedS ^ 2)]
    (polyScale 600 seg.pspTCert))) (polyScale (400 * seedS) seg.pT2Cert)
def resWPolyCert (seg : TfSeg) : List Int :=
  polySub (polyScale (800 * tfTDen * (seedS ^ 4)) (polyDeriv seg.pW))
    (polyScale (seg.t1Ns - seg.t0Ns)
      (polyAdd (polyScale (400 * (seedS ^ 4)) (polySub [seedS] seg.pW))
        (polyMul seg.pqpPiCert seg.brkWS3Cert)))
def s00K_1600 (seg : TfSeg) : List Int :=
  polySub [-(1600 * (seedS ^ 5))] (polyScale 1200 (polyMul seg.pq seg.pPi2ps3pTCert))
def s01K_1600 (seg : TfSeg) : List Int :=
  polyAdd
    (polyScale (seedS / 2) (polyMul seg.pq (polyAdd seg.brkWS3Cert (polyScale (200 * seedS) seg.pT2Cert))))
    (polyScale (-(3200 * (seedS ^ 2)))
      (polyMul seg.ps3pTCert (polyAdd (polyScale 3 seg.pPi) [2 * seedS])))
def s02K_1600 (seg : TfSeg) : List Int :=
  polyAdd
    (polyScale (25 * seedS)
      (polyMul seg.pqpPiCert (polySub (polyScale 3 seg.pspPiCert) (polyScale (4 * seedS) seg.pT))))
    (polyAdd
      (polyScale (-(64 * (seedS ^ 2)))
        (polyMul seg.ps3 (polyAdd [(seg.sig100 - 200) * (seedS ^ 2)]
          (polyAdd (polyScale 300 seg.pspTCert) (polyScale (400 * seedS) seg.prho)))))
      (polyScale (19200 * seedS) (polyMul seg.psps3pTCert (polySub seg.prhoInv [seedS]))))
def s11K_1600 (seg : TfSeg) : List Int :=
  polyAdd [(32 * seg.sig100 - 4800) * (seedS ^ 5)] (polyScale (4800 * (seedS ^ 3)) seg.pspTCert)
def s12K_1600 (seg : TfSeg) : List Int :=
  polyScale (400 * (seedS ^ 3))
    (polySub (polyAdd (polyScale 3 seg.pspPiCert) (polyScale (2 * seedS) seg.ps))
      (polyScale (4 * seedS) seg.pT))
def s22K_1600 (seg : TfSeg) : List Int :=
  polyAdd [(16 * seg.sig100 - 4800) * (seedS ^ 5)]
    (polyScale (1600 * (seedS ^ 2))
      (polyAdd (polyScale (3 * seedS) seg.ps2Cert)
        (polyMul seg.ps
          (polyMul seg.prhoInv (polySub (polyScale 4 seg.pT) (polyScale 3 seg.ps))))))
def qS00Cert (seg : TfSeg) : List Int := (quadTruncSB (floorScale4Div25 seg.s00K_1600)).1
def dS00Cert (seg : TfSeg) : Int := (quadTruncSB (floorScale4Div25 seg.s00K_1600)).2 + 1
def qS01Cert (seg : TfSeg) : List Int := (quadTruncSB (floorScale4Div25 seg.s01K_1600)).1
def dS01Cert (seg : TfSeg) : Int := (quadTruncSB (floorScale4Div25 seg.s01K_1600)).2 + 1
def qS02Cert (seg : TfSeg) : List Int := (quadTruncSB (floorScale4Div25 seg.s02K_1600)).1
def dS02Cert (seg : TfSeg) : Int := (quadTruncSB (floorScale4Div25 seg.s02K_1600)).2 + 1
def qS11Cert (seg : TfSeg) : List Int := (quadTruncSB (floorScale4Div25 seg.s11K_1600)).1
def dS11Cert (seg : TfSeg) : Int := (quadTruncSB (floorScale4Div25 seg.s11K_1600)).2 + 1
def qS12Cert (seg : TfSeg) : List Int := (quadTruncSB (floorScale4Div25 seg.s12K_1600)).1
def dS12Cert (seg : TfSeg) : Int := (quadTruncSB (floorScale4Div25 seg.s12K_1600)).2 + 1
def qS22Cert (seg : TfSeg) : List Int := (quadTruncSB (floorScale4Div25 seg.s22K_1600)).1
def dS22Cert (seg : TfSeg) : Int := (quadTruncSB (floorScale4Div25 seg.s22K_1600)).2 + 1
end TfSeg

private def checkTfQmRad (seg : TfSeg) : Bool :=
  let dtNs := seg.t1Ns - seg.t0Ns
  let is100Hi := if seg.hasJump then seg.is100HiIn + 200 else seg.is100HiIn
  let zmLo := 100 * (seg.t0Ns + seg.t1Ns) - (2 * is100Hi + seg.sig100 * dtNs)
  let zmHi := 100 * (seg.t0Ns + seg.t1Ns) - (2 * seg.is100LoIn + seg.sig100 * dtNs)
  let qBounds := tfExp16SBounds zmLo zmHi
  let qLo := qBounds.1
  let qHi := qBounds.2
  let qmMid : Int := (qLo + qHi) / 2
  let qmRad : Int := qHi - qLo
  let anum : Int := (100 - seg.sig100) * dtNs
  let aden : Int := 100 * tfTDen
  let aS : Int := edivLo (anum * seedS) aden
  let a2S : Int := edivLo (aS * aS) (2 * seedS)
  let a3S : Int := edivLo (a2S * aS) (3 * seedS)
  let a4S : Int := edivLo (a3S * aS) (4 * seedS)
  let pqRefS2 : List Int := polyScale qmMid [seedS, aS, a2S, a3S, a4S]
  let pqDiffB : Int := polyHiB 2 1 (polySub (polyScale seedS seg.pq) pqRefS2)
  let aAbs : Int := |aS| + 1
  let a5ErrS : Int := edivHi (aAbs ^ 5) (100 * (seedS ^ 4)) + 7
  let dqB : Int :=
    pqDiffB + edivHi (qmRad * 17 * seedB) (16 * seedS) +
      edivHi (qHi * a5ErrS * seedB) (seedS * seedS)
  let ps2 : List Int := polyMul seg.ps seg.ps
  let pspT : List Int := polyMul seg.ps seg.pT
  let pT2 : List Int := polyMul seg.pT seg.pT
  let wsErrB : Int := polyHiB 3 1 (polySub (polyMul seg.pW ps2) [seedS ^ 3])
  let errSB : Int := edivHi (4 * wsErrB) 3
  let sHatB : Int := polyHiB 1 1 seg.ps
  let pTHiB : Int := polyHiB 1 1 seg.pT
  let rh2Poly : List Int :=
    polySub (polyScale 200 (polyMul seg.prho seg.prho))
      (polyAdd (polyScale 200 pT2)
        (polySub [(150 - seg.sig100) * (seedS ^ 2)] (polyScale 300 pspT)))
  let errRh2B : Int := polyHiB 2 200 rh2Poly
  decide (2 ≤ qHi - qLo ∧ dqB = seg.dqBCert ∧ errSB = seg.errSBCert ∧
    sHatB = seg.sHatBCert ∧ pTHiB = seg.pTHiBCert ∧ errRh2B = seg.errRh2BCert)

set_option maxRecDepth 65536 in
private lemma allTfSegs_qmRad_append {l1 l2 : List TfSeg}
    (h1 : l1.all checkTfQmRad = true) (h2 : l2.all checkTfQmRad = true) :
    (l1 ++ l2).all checkTfQmRad = true := by
  rw [List.all_append, h1, h2]; rfl
private lemma qmRadChunk0_ok : tfSegChunk0.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk1_ok : tfSegChunk1.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk2_ok : tfSegChunk2.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk3_ok : tfSegChunk3.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk4_ok : tfSegChunk4.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk5_ok : tfSegChunk5.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk6_ok : tfSegChunk6.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk7_ok : tfSegChunk7.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk8_ok : tfSegChunk8.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk9_ok : tfSegChunk9.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk10_ok : tfSegChunk10.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk11_ok : tfSegChunk11.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk12_ok : tfSegChunk12.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk13_ok : tfSegChunk13.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk14_ok : tfSegChunk14.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk15_ok : tfSegChunk15.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk16_ok : tfSegChunk16.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk17_ok : tfSegChunk17.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk18_ok : tfSegChunk18.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk19_ok : tfSegChunk19.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk20_ok : tfSegChunk20.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk21_ok : tfSegChunk21.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk22_ok : tfSegChunk22.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk23_ok : tfSegChunk23.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk24_ok : tfSegChunk24.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk25_ok : tfSegChunk25.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk26_ok : tfSegChunk26.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk27_ok : tfSegChunk27.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk28_ok : tfSegChunk28.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk29_ok : tfSegChunk29.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk30_ok : tfSegChunk30.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk31_ok : tfSegChunk31.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk32_ok : tfSegChunk32.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk33_ok : tfSegChunk33.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk34_ok : tfSegChunk34.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk35_ok : tfSegChunk35.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk36_ok : tfSegChunk36.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk37_ok : tfSegChunk37.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk38_ok : tfSegChunk38.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk39_ok : tfSegChunk39.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk40_ok : tfSegChunk40.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk41_ok : tfSegChunk41.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk42_ok : tfSegChunk42.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk43_ok : tfSegChunk43.all checkTfQmRad = true := by decide +kernel
private lemma qmRadChunk44_ok : tfSegChunk44.all checkTfQmRad = true := by decide +kernel

private lemma allTfSegs_qmRad_ok : allTfSegs.all checkTfQmRad = true :=
  (allTfSegs_qmRad_append qmRadChunk0_ok (allTfSegs_qmRad_append qmRadChunk1_ok (allTfSegs_qmRad_append qmRadChunk2_ok (allTfSegs_qmRad_append qmRadChunk3_ok (allTfSegs_qmRad_append qmRadChunk4_ok (allTfSegs_qmRad_append qmRadChunk5_ok (allTfSegs_qmRad_append qmRadChunk6_ok (allTfSegs_qmRad_append qmRadChunk7_ok (allTfSegs_qmRad_append qmRadChunk8_ok (allTfSegs_qmRad_append qmRadChunk9_ok (allTfSegs_qmRad_append qmRadChunk10_ok (allTfSegs_qmRad_append qmRadChunk11_ok (allTfSegs_qmRad_append qmRadChunk12_ok (allTfSegs_qmRad_append qmRadChunk13_ok (allTfSegs_qmRad_append qmRadChunk14_ok (allTfSegs_qmRad_append qmRadChunk15_ok (allTfSegs_qmRad_append qmRadChunk16_ok (allTfSegs_qmRad_append qmRadChunk17_ok (allTfSegs_qmRad_append qmRadChunk18_ok (allTfSegs_qmRad_append qmRadChunk19_ok (allTfSegs_qmRad_append qmRadChunk20_ok (allTfSegs_qmRad_append qmRadChunk21_ok (allTfSegs_qmRad_append qmRadChunk22_ok (allTfSegs_qmRad_append qmRadChunk23_ok (allTfSegs_qmRad_append qmRadChunk24_ok (allTfSegs_qmRad_append qmRadChunk25_ok (allTfSegs_qmRad_append qmRadChunk26_ok (allTfSegs_qmRad_append qmRadChunk27_ok (allTfSegs_qmRad_append qmRadChunk28_ok (allTfSegs_qmRad_append qmRadChunk29_ok (allTfSegs_qmRad_append qmRadChunk30_ok (allTfSegs_qmRad_append qmRadChunk31_ok (allTfSegs_qmRad_append qmRadChunk32_ok (allTfSegs_qmRad_append qmRadChunk33_ok (allTfSegs_qmRad_append qmRadChunk34_ok (allTfSegs_qmRad_append qmRadChunk35_ok (allTfSegs_qmRad_append qmRadChunk36_ok (allTfSegs_qmRad_append qmRadChunk37_ok (allTfSegs_qmRad_append qmRadChunk38_ok (allTfSegs_qmRad_append qmRadChunk39_ok (allTfSegs_qmRad_append qmRadChunk40_ok (allTfSegs_qmRad_append qmRadChunk41_ok (allTfSegs_qmRad_append qmRadChunk42_ok (allTfSegs_qmRad_append qmRadChunk43_ok qmRadChunk44_ok))))))))))))))))))))))))))))))))))))))))))))
private lemma eval3SEndpoint_spec (p : List Int) (uSign : Int) :
    ((eval3SEndpoint p uSign : Int) : ℝ) = 3 * evalIntPoly p (uSign : ℝ) := by
  induction p with
  | nil => simp [eval3SEndpoint, evalIntPoly]
  | cons c cs ih =>
    simp only [eval3SEndpoint, evalIntPoly]
    push_cast
    rw [ih]
    ring


private lemma norm_seedDVec_tfY_sub_le {a b : ℝ} (hab : a ≤ b) :
    ‖seedDVec (tfY b - tfY a)‖ ≤ 4000 * (b - a) := by
  set v : Vec3 := seedDVec (tfY b - tfY a)
  by_cases hv : ‖v‖ = 0
  · rw [hv]; positivity
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    set φ : ℝ → ℝ := fun t => inner ℝ (seedDVec (tfY t) - seedDVec (tfY a)) v -
      4000 * ‖v‖ * (t - a)
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
        (inner ℝ (seedDVec (tfVecField t (tfY t))) v - 4000 * ‖v‖) t := by
      intro t
      have h0 := (hasDerivAt_vec3_apply (hasDerivAt_tfY t) 0).div_const (8 : ℝ)
      have h1 := hasDerivAt_vec3_apply (hasDerivAt_tfY t) 1
      have h2 := (hasDerivAt_vec3_apply (hasDerivAt_tfY t) 2).const_mul (2 : ℝ)
      have hdD : HasDerivAt (fun s => seedDVec (tfY s)) (seedDVec (tfVecField t (tfY t))) t :=
        hasDerivAt_vec3Mk h0 h1 h2
      have hsub := hdD.sub_const (seedDVec (tfY a))
      have hin := hsub.inner ℝ (hasDerivAt_const t v)
      simp only [inner_zero_right, zero_add] at hin
      have hlin : HasDerivAt (fun s : ℝ => 4000 * ‖v‖ * (s - a)) (4000 * ‖v‖) t := by
        simpa using ((hasDerivAt_id t).sub_const a).const_mul (4000 * ‖v‖)
      exact hin.sub hlin
    have hanti : AntitoneOn φ (Icc a b) := antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (show Differentiable ℝ φ from fun t => (hφ_deriv t).differentiableAt).continuous.continuousOn
      (show Differentiable ℝ φ from fun t => (hφ_deriv t).differentiableAt).differentiableOn
      (fun t _ => by
        rw [(hφ_deriv t).deriv]
        have hcs : inner ℝ (seedDVec (tfVecField t (tfY t))) v ≤
            ‖seedDVec (tfVecField t (tfY t))‖ * ‖v‖ := real_inner_le_norm _ _
        have h4000 := norm_seedDVec_tfVecField_le_4000 t (tfY t)
        nlinarith)
    have hle := hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    have hφa : φ a = 0 := by simp [φ]
    rw [hφa] at hle
    dsimp only [φ] at hle
    have hsub_eq : seedDVec (tfY b) - seedDVec (tfY a) = v := by
      ext i; fin_cases i <;> simp [v, seedDVec] <;> ring
    rw [hsub_eq, real_inner_self_eq_norm_sq] at hle
    nlinarith
private lemma pq_approx_bound
    {qmSLo qmSHi aS pqDiffB dqBCert : Int} {zm α u pqVal : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1)
    (hqPos : 0 < qmSLo)
    (hqRad2 : 2 ≤ qmSHi - qmSLo)
    (hqLo : (qmSLo : ℝ) / (seedS : ℝ) ≤ (142884 / 15625 : ℝ) * Real.exp zm)
    (hqHi : (142884 / 15625 : ℝ) * Real.exp zm ≤ (qmSHi : ℝ) / (seedS : ℝ))
    (ha_abs : |α| ≤ (1 / 16 : ℝ))
    (haS_lo : (aS : ℝ) / (seedS : ℝ) ≤ α)
    (haS_hi : α ≤ ((aS : ℝ) + 1) / (seedS : ℝ))
    (hpqDiff :
      |pqVal - (((qmSLo + qmSHi) / 2 : Int) : ℝ) / (seedS : ℝ) *
        (1 + ((aS : ℝ) / (seedS : ℝ)) * u +
          (((edivLo (aS * aS) (2 * seedS) : Int) : ℝ) / (seedS : ℝ)) * u ^ 2 +
          (((edivLo (edivLo (aS * aS) (2 * seedS) * aS) (3 * seedS) : Int) : ℝ) / (seedS : ℝ)) * u ^ 3 +
          (((edivLo (edivLo (edivLo (aS * aS) (2 * seedS) * aS) (3 * seedS) * aS) (4 * seedS) : Int) : ℝ) / (seedS : ℝ)) * u ^ 4)| ≤
        (pqDiffB : ℝ) / (seedB : ℝ))
    (hdqCert :
      pqDiffB + edivHi ((qmSHi - qmSLo) * 17 * seedB) (16 * seedS) +
        edivHi (qmSHi * (edivHi ((|aS| + 1) ^ 5) (100 * (seedS ^ 4)) + 7) * seedB)
          (seedS * seedS) ≤ dqBCert) :
    |(142884 / 15625 : ℝ) * Real.exp (zm + α * u) - pqVal| ≤
      (dqBCert : ℝ) / (seedB : ℝ) := by
  have hSR : (0 : ℝ) < (seedS : ℝ) := seedS_pos
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have hS : (0 : Int) < seedS := by decide
  have hu1 : |u| ≤ 1 := abs_le.mpr hu
  set Q : ℝ := (142884 / 15625 : ℝ) * Real.exp zm
  set qmMid : Int := (qmSLo + qmSHi) / 2
  set qmRad : Int := qmSHi - qmSLo
  have hQ_nn : 0 ≤ Q := by dsimp only [Q]; positivity
  -- 1) Midpoint error `|Q - qmMid / S| * exp(α u) ≤ edivHi(qmRad * 17 * B, 16 * S) / B`
  have hmid_dist : |Q - (qmMid : ℝ) / (seedS : ℝ)| ≤ ((qmRad : ℝ) + 1) / (2 * (seedS : ℝ)) := by
    have hdiv2 := Int.mul_ediv_add_emod (qmSLo + qmSHi) 2
    have hmod2 : (qmSLo + qmSHi) % 2 < 2 := Int.emod_lt_of_pos _ (by decide)
    have hmod0 : 0 ≤ (qmSLo + qmSHi) % 2 := Int.emod_nonneg _ (by decide)
    have hm1 : 2 * qmMid ≤ qmSLo + qmSHi := by dsimp only [qmMid]; linarith
    have hm2 : qmSLo + qmSHi ≤ 2 * qmMid + 1 := by dsimp only [qmMid]; linarith
    have hm1R : 2 * (qmMid : ℝ) ≤ (qmSLo : ℝ) + (qmSHi : ℝ) := by exact_mod_cast hm1
    have hm2R : (qmSLo : ℝ) + (qmSHi : ℝ) ≤ 2 * (qmMid : ℝ) + 1 := by exact_mod_cast hm2
    have hradR : (qmRad : ℝ) = (qmSHi : ℝ) - (qmSLo : ℝ) := by dsimp only [qmRad]; push_cast; ring
    rw [abs_le]
    have hqLo' : (qmSLo : ℝ) ≤ Q * (seedS : ℝ) := (div_le_iff₀ hSR).mp hqLo
    have hqHi' : Q * (seedS : ℝ) ≤ (qmSHi : ℝ) := (le_div_iff₀ hSR).mp hqHi
    constructor
    · have : -(((qmRad : ℝ) + 1) / (2 * (seedS : ℝ))) * (seedS : ℝ) ≤
          (Q - (qmMid : ℝ) / (seedS : ℝ)) * (seedS : ℝ) := by
        have hlhs : -(((qmRad : ℝ) + 1) / (2 * (seedS : ℝ))) * (seedS : ℝ) =
            -((qmRad : ℝ) + 1) / 2 := by field_simp [ne_of_gt hSR]
        have hrhs : (Q - (qmMid : ℝ) / (seedS : ℝ)) * (seedS : ℝ) =
            Q * (seedS : ℝ) - (qmMid : ℝ) := by field_simp [ne_of_gt hSR]
        rw [hlhs, hrhs]; linarith
      exact le_of_mul_le_mul_right this hSR
    · have : (Q - (qmMid : ℝ) / (seedS : ℝ)) * (seedS : ℝ) ≤
          (((qmRad : ℝ) + 1) / (2 * (seedS : ℝ))) * (seedS : ℝ) := by
        have hrhs : (((qmRad : ℝ) + 1) / (2 * (seedS : ℝ))) * (seedS : ℝ) =
            ((qmRad : ℝ) + 1) / 2 := by field_simp [ne_of_gt hSR]
        have hlhs : (Q - (qmMid : ℝ) / (seedS : ℝ)) * (seedS : ℝ) =
            Q * (seedS : ℝ) - (qmMid : ℝ) := by field_simp [ne_of_gt hSR]
        rw [hlhs, hrhs]; linarith
      exact le_of_mul_le_mul_right this hSR
  have hau_abs : |α * u| ≤ (1 / 16 : ℝ) := by
    rw [abs_mul]
    calc |α| * |u|
        ≤ (1 / 16) * 1 := mul_le_mul ha_abs hu1 (abs_nonneg _) (by norm_num)
      _ = 1 / 16 := mul_one _
  have hexp_au : Real.exp (α * u) ≤ (16 / 15 : ℝ) := by
    have hle : α * u ≤ (1 / 16 : ℝ) := (le_abs_self _).trans hau_abs
    have he16 : Real.exp (1 / 16 : ℝ) ≤ (16 / 15 : ℝ) := by
      have h1 := Real.add_one_le_exp (-(1 / 16 : ℝ))
      have hp : 0 < Real.exp (1 / 16 : ℝ) := Real.exp_pos _
      have hm : (15 / 16 : ℝ) * Real.exp (1 / 16 : ℝ) ≤ 1 := by
        calc (15 / 16 : ℝ) * Real.exp (1 / 16 : ℝ)
            = (-(1 / 16 : ℝ) + 1) * Real.exp (1 / 16 : ℝ) := by ring
          _ ≤ Real.exp (-(1 / 16 : ℝ)) * Real.exp (1 / 16 : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt hp)
          _ = 1 := by rw [← Real.exp_add]; norm_num
      linarith
    exact (Real.exp_le_exp.mpr hle).trans he16
  have hrad_term :
      |(Q - (qmMid : ℝ) / (seedS : ℝ)) * Real.exp (α * u)| ≤
        ((edivHi (qmRad * 17 * seedB) (16 * seedS) : Int) : ℝ) / (seedB : ℝ) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hrad2R : (2 : ℝ) ≤ (qmRad : ℝ) := by exact_mod_cast hqRad2
    have h17 : (((qmRad : ℝ) + 1) / (2 * (seedS : ℝ))) * (16 / 15 : ℝ) ≤
        ((qmRad : ℝ) * 17) / (16 * (seedS : ℝ)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hSR, hrad2R]
    have hhi := div_le_edivHi (qmRad * 17 * seedB) (16 * seedS) (by positivity)
    calc |Q - (qmMid : ℝ) / (seedS : ℝ)| * Real.exp (α * u)
        ≤ (((qmRad : ℝ) + 1) / (2 * (seedS : ℝ))) * (16 / 15 : ℝ) :=
          mul_le_mul hmid_dist hexp_au (le_of_lt (Real.exp_pos _)) (by positivity)
      _ ≤ ((qmRad : ℝ) * 17) / (16 * (seedS : ℝ)) := h17
      _ = (((qmRad * 17 * seedB : Int) : ℝ) / ((16 * seedS : Int) : ℝ)) / (seedB : ℝ) := by
          push_cast; field_simp [ne_of_gt hSR, ne_of_gt hBR]
      _ ≤ ((edivHi (qmRad * 17 * seedB) (16 * seedS) : Int) : ℝ) / (seedB : ℝ) :=
          div_le_div_of_nonneg_right hhi (le_of_lt hBR)
  -- 2) 5-term Taylor + rounding error on `exp(α * u)`
  set a2S : Int := edivLo (aS * aS) (2 * seedS)
  set a3S : Int := edivLo (a2S * aS) (3 * seedS)
  set a4S : Int := edivLo (a3S * aS) (4 * seedS)
  set P4 : ℝ := 1 + ((aS : ℝ) / (seedS : ℝ)) * u + ((a2S : ℝ) / (seedS : ℝ)) * u ^ 2 +
    ((a3S : ℝ) / (seedS : ℝ)) * u ^ 3 + ((a4S : ℝ) / (seedS : ℝ)) * u ^ 4
  have haS_diff : |α - (aS : ℝ) / (seedS : ℝ)| ≤ 1 / (seedS : ℝ) := by
    rw [abs_le]
    constructor
    · have h1S : 0 ≤ 1 / (seedS : ℝ) := by positivity
      linarith [haS_lo]
    · rw [add_div] at haS_hi; linarith
  have haS_bound : |(aS : ℝ) / (seedS : ℝ)| ≤ (1 / 8 : ℝ) := by
    have h1 : |(aS : ℝ) / (seedS : ℝ)| ≤ |α| + |α - (aS : ℝ) / (seedS : ℝ)| := by
      calc |(aS : ℝ) / (seedS : ℝ)| = |α - (α - (aS : ℝ) / (seedS : ℝ))| := by ring_nf
        _ ≤ |α| + |α - (aS : ℝ) / (seedS : ℝ)| := abs_sub _ _
    have h1S : 1 / (seedS : ℝ) ≤ (1 / 16 : ℝ) := by norm_num [seedS]
    linarith
  have hd2 : |α ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ)| ≤ 2 / (seedS : ℝ) := by
    have hlo := edivLo_le_div (aS * aS) (2 * seedS) (by positivity)
    have hhi : ((aS * aS : Int) : ℝ) / ((2 * seedS : Int) : ℝ) ≤ (a2S : ℝ) + 1 := by
      dsimp only [a2S]
      unfold edivLo
      have hd : (0 : Int) < 2 * seedS := by decide
      have hm := Int.emod_lt_of_pos (aS * aS) hd
      have hdiv := Int.mul_ediv_add_emod (aS * aS) (2 * seedS)
      rw [div_le_iff₀ (by exact_mod_cast hd)]
      have hle : aS * aS ≤ ((aS * aS) / (2 * seedS) + 1) * (2 * seedS) := by linarith
      have hc : ((((aS * aS) / (2 * seedS) + 1) * (2 * seedS) : Int) : ℝ) =
          ((((aS * aS) / (2 * seedS) : Int) : ℝ) + 1) * ((2 * seedS : Int) : ℝ) := by
        push_cast; ring
      rw [← hc]; exact_mod_cast hle
    have hround : |((aS : ℝ) / (seedS : ℝ)) ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ)| ≤ 1 / (seedS : ℝ) := by
      have heq : (((aS * aS : Int) : ℝ) / ((2 * seedS : Int) : ℝ)) / (seedS : ℝ) =
          ((aS : ℝ) / (seedS : ℝ)) ^ 2 / 2 := by push_cast; field_simp [ne_of_gt hSR]
      have h1 := div_le_div_of_nonneg_right hlo (le_of_lt hSR)
      have h2 := div_le_div_of_nonneg_right hhi (le_of_lt hSR)
      rw [heq] at h1 h2; rw [add_div] at h2
      rw [abs_le]; constructor <;> linarith
    have halg : |α ^ 2 / 2 - ((aS : ℝ) / (seedS : ℝ)) ^ 2 / 2| ≤ 1 / (seedS : ℝ) := by
      have hfac : α ^ 2 / 2 - ((aS : ℝ) / (seedS : ℝ)) ^ 2 / 2 =
          ((α + (aS : ℝ) / (seedS : ℝ)) / 2) * (α - (aS : ℝ) / (seedS : ℝ)) := by ring
      rw [hfac, abs_mul]
      have hsum : |(α + (aS : ℝ) / (seedS : ℝ)) / 2| ≤ 1 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := abs_add_le α ((aS : ℝ) / (seedS : ℝ)); linarith
      calc _ ≤ 1 * (1 / (seedS : ℝ)) :=
            mul_le_mul hsum haS_diff (abs_nonneg _) zero_le_one
        _ = 1 / (seedS : ℝ) := one_mul _
    calc |α ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ)|
        = |(α ^ 2 / 2 - ((aS : ℝ) / (seedS : ℝ)) ^ 2 / 2) +
            (((aS : ℝ) / (seedS : ℝ)) ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 1 / (seedS : ℝ) + 1 / (seedS : ℝ) := add_le_add halg hround
      _ = 2 / (seedS : ℝ) := by ring
  have ha2_bound : |(a2S : ℝ) / (seedS : ℝ)| ≤ 1 := by
    have h1 : |(a2S : ℝ) / (seedS : ℝ)| ≤ |α ^ 2 / 2| + |α ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ)| := by
      calc |(a2S : ℝ) / (seedS : ℝ)| = |α ^ 2 / 2 - (α ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ))| := by ring_nf
        _ ≤ _ := abs_sub _ _
    have h2 : |α ^ 2 / 2| ≤ (1 / 512 : ℝ) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
      have := pow_le_pow_left₀ (abs_nonneg α) ha_abs 2; linarith
    have h2S : 2 / (seedS : ℝ) ≤ (1 / 2 : ℝ) := by norm_num [seedS]
    linarith
  have helper_edivLo_round : ∀ (num : Int) (k : Int), 0 < k →
      |((num : ℝ) / ((k * seedS : Int) : ℝ)) / (seedS : ℝ) -
        ((edivLo num (k * seedS) : Int) : ℝ) / (seedS : ℝ)| ≤ 1 / (seedS : ℝ) := by
    intro num k hk
    have hks : (0 : Int) < k * seedS := mul_pos hk hS
    have hlo := div_le_div_of_nonneg_right (edivLo_le_div num (k * seedS) hks) (le_of_lt hSR)
    have hhi : (((num : ℝ) / ((k * seedS : Int) : ℝ)) / (seedS : ℝ)) ≤
        (((edivLo num (k * seedS) : Int) : ℝ) + 1) / (seedS : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hSR)
      unfold edivLo
      rw [div_le_iff₀ (by exact_mod_cast hks)]
      have hm := Int.emod_lt_of_pos num hks
      have hdiv := Int.mul_ediv_add_emod num (k * seedS)
      have hle : num ≤ (num / (k * seedS) + 1) * (k * seedS) := by linarith
      have hc : (((num / (k * seedS) + 1) * (k * seedS) : Int) : ℝ) =
          (((num / (k * seedS) : Int) : ℝ) + 1) * ((k * seedS : Int) : ℝ) := by push_cast; ring
      rw [← hc]; exact_mod_cast hle
    rw [add_div] at hhi
    rw [abs_le]; constructor <;> linarith
  have hd3 : |α ^ 3 / 6 - (a3S : ℝ) / (seedS : ℝ)| ≤ 2 / (seedS : ℝ) := by
    have hr3 := helper_edivLo_round (a2S * aS) 3 (by decide)
    have heq3 : (((a2S * aS : Int) : ℝ) / ((3 * seedS : Int) : ℝ)) / (seedS : ℝ) =
        ((a2S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 3 := by
      push_cast; field_simp [ne_of_gt hSR]
    rw [heq3] at hr3
    have hdiff3 : |α ^ 3 / 6 - ((a2S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 3| ≤
        1 / (seedS : ℝ) := by
      have hid : α ^ 3 / 6 - ((a2S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 3 =
          (α / 3) * (α ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ)) +
          (((a2S : ℝ) / (seedS : ℝ)) / 3) * (α - (aS : ℝ) / (seedS : ℝ)) := by ring
      rw [hid]
      have ha_t1 : |(α / 3) * (α ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ))| ≤
          (1 / 24 : ℝ) * (2 / (seedS : ℝ)) := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact mul_le_mul (by linarith) hd2 (abs_nonneg _) (by norm_num)
      have ha_t2 : |(((a2S : ℝ) / (seedS : ℝ)) / 3) * (α - (aS : ℝ) / (seedS : ℝ))| ≤
          (1 / 3 : ℝ) * (1 / (seedS : ℝ)) := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact mul_le_mul (by linarith) haS_diff (abs_nonneg _) (by norm_num)
      have htri := abs_add_le ((α / 3) * (α ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ)))
        ((((a2S : ℝ) / (seedS : ℝ)) / 3) * (α - (aS : ℝ) / (seedS : ℝ)))
      have hcomb : (1 / 24 : ℝ) * (2 / (seedS : ℝ)) + (1 / 3 : ℝ) * (1 / (seedS : ℝ)) ≤
          1 / (seedS : ℝ) := by
        have h1S : 0 ≤ 1 / (seedS : ℝ) := by positivity
        have heq_c : (1 / 24 : ℝ) * (2 / (seedS : ℝ)) + (1 / 3 : ℝ) * (1 / (seedS : ℝ)) =
            (5 / 12 : ℝ) * (1 / (seedS : ℝ)) := by ring
        linarith
      linarith
    have htri := abs_add_le
      (α ^ 3 / 6 - ((a2S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 3)
      (((a2S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 3 - (a3S : ℝ) / (seedS : ℝ))
    have hr3' : |((a2S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 3 -
        (a3S : ℝ) / (seedS : ℝ)| ≤ 1 / (seedS : ℝ) := hr3
    have h2eq : 1 / (seedS : ℝ) + 1 / (seedS : ℝ) = 2 / (seedS : ℝ) := by ring
    have hrew : α ^ 3 / 6 - (a3S : ℝ) / (seedS : ℝ) =
        (α ^ 3 / 6 - ((a2S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 3) +
        (((a2S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 3 - (a3S : ℝ) / (seedS : ℝ)) := by
      ring
    rw [hrew]; linarith
  have ha3_bound : |(a3S : ℝ) / (seedS : ℝ)| ≤ 1 := by
    have h1 : |(a3S : ℝ) / (seedS : ℝ)| ≤ |α ^ 3 / 6| + |α ^ 3 / 6 - (a3S : ℝ) / (seedS : ℝ)| := by
      calc |(a3S : ℝ) / (seedS : ℝ)| = |α ^ 3 / 6 - (α ^ 3 / 6 - (a3S : ℝ) / (seedS : ℝ))| := by ring_nf
        _ ≤ _ := abs_sub _ _
    have h2 : |α ^ 3 / 6| ≤ (1 / 6 : ℝ) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow]
      have := pow_le_pow_left₀ (abs_nonneg α) (ha_abs.trans (by norm_num : (1 / 16 : ℝ) ≤ 1)) 3
      linarith
    have h2S : 2 / (seedS : ℝ) ≤ (1 / 2 : ℝ) := by norm_num [seedS]
    linarith
  have hd4 : |α ^ 4 / 24 - (a4S : ℝ) / (seedS : ℝ)| ≤ 2 / (seedS : ℝ) := by
    have hr4 := helper_edivLo_round (a3S * aS) 4 (by decide)
    have heq4 : (((a3S * aS : Int) : ℝ) / ((4 * seedS : Int) : ℝ)) / (seedS : ℝ) =
        ((a3S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 4 := by
      push_cast; field_simp [ne_of_gt hSR]
    rw [heq4] at hr4
    have hdiff4 : |α ^ 4 / 24 - ((a3S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 4| ≤
        1 / (seedS : ℝ) := by
      have hid : α ^ 4 / 24 - ((a3S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 4 =
          (α / 4) * (α ^ 3 / 6 - (a3S : ℝ) / (seedS : ℝ)) +
          (((a3S : ℝ) / (seedS : ℝ)) / 4) * (α - (aS : ℝ) / (seedS : ℝ)) := by ring
      rw [hid]
      have ha_t1 : |(α / 4) * (α ^ 3 / 6 - (a3S : ℝ) / (seedS : ℝ))| ≤
          (1 / 32 : ℝ) * (2 / (seedS : ℝ)) := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact mul_le_mul (by linarith) hd3 (abs_nonneg _) (by norm_num)
      have ha_t2 : |(((a3S : ℝ) / (seedS : ℝ)) / 4) * (α - (aS : ℝ) / (seedS : ℝ))| ≤
          (1 / 4 : ℝ) * (1 / (seedS : ℝ)) := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact mul_le_mul (by linarith) haS_diff (abs_nonneg _) (by norm_num)
      have htri := abs_add_le ((α / 4) * (α ^ 3 / 6 - (a3S : ℝ) / (seedS : ℝ)))
        ((((a3S : ℝ) / (seedS : ℝ)) / 4) * (α - (aS : ℝ) / (seedS : ℝ)))
      have hcomb : (1 / 32 : ℝ) * (2 / (seedS : ℝ)) + (1 / 4 : ℝ) * (1 / (seedS : ℝ)) ≤
          1 / (seedS : ℝ) := by
        have h1S : 0 ≤ 1 / (seedS : ℝ) := by positivity
        have heq_c : (1 / 32 : ℝ) * (2 / (seedS : ℝ)) + (1 / 4 : ℝ) * (1 / (seedS : ℝ)) =
            (5 / 16 : ℝ) * (1 / (seedS : ℝ)) := by ring
        linarith
      linarith
    have htri := abs_add_le
      (α ^ 4 / 24 - ((a3S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 4)
      (((a3S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 4 - (a4S : ℝ) / (seedS : ℝ))
    have hr4' : |((a3S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 4 -
        (a4S : ℝ) / (seedS : ℝ)| ≤ 1 / (seedS : ℝ) := hr4
    have h2eq : 1 / (seedS : ℝ) + 1 / (seedS : ℝ) = 2 / (seedS : ℝ) := by ring
    have hrew : α ^ 4 / 24 - (a4S : ℝ) / (seedS : ℝ) =
        (α ^ 4 / 24 - ((a3S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 4) +
        (((a3S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 4 - (a4S : ℝ) / (seedS : ℝ)) := by
      ring
    rw [hrew]; linarith
  have hexp5 : |Real.exp (α * u) - P4| ≤
      (((edivHi ((|aS| + 1) ^ 5) (100 * (seedS ^ 4)) + 7 : Int)) : ℝ) / (seedS : ℝ) := by
    have hb5 := Real.exp_bound (hau_abs.trans (by norm_num : (1 / 16 : ℝ) ≤ 1)) (n := 5) (by decide)
    have hsum5 : ∑ m ∈ Finset.range 5, (α * u) ^ m / (m.factorial : ℝ) =
        1 + α * u + (α ^ 2 / 2) * u ^ 2 + (α ^ 3 / 6) * u ^ 3 + (α ^ 4 / 24) * u ^ 4 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      ring
    rw [hsum5] at hb5
    have hfac5 : ((Nat.succ 5 : ℝ) / ((Nat.factorial 5 : ℝ) * ((5 : ℕ) : ℝ))) = (1 / 100 : ℝ) := by
      norm_num [Nat.factorial]
    rw [hfac5] at hb5
    have ha_aAbs : |α| ≤ (((|aS| + 1 : Int) : ℝ) / (seedS : ℝ)) := by
      have h1 : |α| ≤ |α - (aS : ℝ) / (seedS : ℝ)| + |(aS : ℝ) / (seedS : ℝ)| := by
        calc |α| = |(α - (aS : ℝ) / (seedS : ℝ)) + (aS : ℝ) / (seedS : ℝ)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have h2 : |(aS : ℝ) / (seedS : ℝ)| = |(aS : ℝ)| / (seedS : ℝ) := by
        rw [abs_div, abs_of_pos hSR]
      push_cast; rw [add_div]; linarith
    have hau5 : |α * u| ^ 5 * (1 / 100 : ℝ) ≤
        ((edivHi ((|aS| + 1) ^ 5) (100 * (seedS ^ 4)) : Int) : ℝ) / (seedS : ℝ) := by
      have hp1 : |α * u| ≤ (((|aS| + 1 : Int) : ℝ) / (seedS : ℝ)) := by
        rw [abs_mul]
        calc |α| * |u| ≤ (((|aS| + 1 : Int) : ℝ) / (seedS : ℝ)) * 1 :=
              mul_le_mul ha_aAbs hu1 (abs_nonneg _) (by positivity)
          _ = _ := mul_one _
      have hp5 := pow_le_pow_left₀ (abs_nonneg _) hp1 5
      have hhi := div_le_edivHi ((|aS| + 1) ^ 5) (100 * (seedS ^ 4)) (by positivity)
      calc |α * u| ^ 5 * (1 / 100 : ℝ)
          ≤ ((((|aS| + 1 : Int) : ℝ) / (seedS : ℝ)) ^ 5) * (1 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_right hp5 (by norm_num)
        _ = ((((|aS| + 1) ^ 5 : Int) : ℝ) / ((100 * (seedS ^ 4) : Int) : ℝ)) / (seedS : ℝ) := by
            push_cast; rw [div_pow]; field_simp [ne_of_gt hSR]
        _ ≤ ((edivHi ((|aS| + 1) ^ 5) (100 * (seedS ^ 4)) : Int) : ℝ) / (seedS : ℝ) :=
            div_le_div_of_nonneg_right hhi (le_of_lt hSR)
    have hpoly_round : |(1 + α * u + (α ^ 2 / 2) * u ^ 2 + (α ^ 3 / 6) * u ^ 3 + (α ^ 4 / 24) * u ^ 4) - P4| ≤
        7 / (seedS : ℝ) := by
      dsimp only [P4]
      have hrew : (1 + α * u + (α ^ 2 / 2) * u ^ 2 + (α ^ 3 / 6) * u ^ 3 + (α ^ 4 / 24) * u ^ 4) -
          (1 + ((aS : ℝ) / (seedS : ℝ)) * u + ((a2S : ℝ) / (seedS : ℝ)) * u ^ 2 +
            ((a3S : ℝ) / (seedS : ℝ)) * u ^ 3 + ((a4S : ℝ) / (seedS : ℝ)) * u ^ 4) =
          (α - (aS : ℝ) / (seedS : ℝ)) * u +
          ((α ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ)) * u ^ 2 +
            ((α ^ 3 / 6 - (a3S : ℝ) / (seedS : ℝ)) * u ^ 3 +
              (α ^ 4 / 24 - (a4S : ℝ) / (seedS : ℝ)) * u ^ 4)) := by ring
      rw [hrew]
      have hu_pow : ∀ k : ℕ, |u ^ k| ≤ 1 := fun k => by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) hu1
      have t1 : |(α - (aS : ℝ) / (seedS : ℝ)) * u| ≤ 1 / (seedS : ℝ) := by
        rw [abs_mul]
        exact (mul_le_mul haS_diff hu1 (abs_nonneg _) (by positivity)).trans (mul_one _).le
      have t2 : |(α ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ)) * u ^ 2| ≤ 2 / (seedS : ℝ) := by
        rw [abs_mul]
        exact (mul_le_mul hd2 (hu_pow 2) (abs_nonneg _) (by positivity)).trans (mul_one _).le
      have t3 : |(α ^ 3 / 6 - (a3S : ℝ) / (seedS : ℝ)) * u ^ 3| ≤ 2 / (seedS : ℝ) := by
        rw [abs_mul]
        exact (mul_le_mul hd3 (hu_pow 3) (abs_nonneg _) (by positivity)).trans (mul_one _).le
      have t4 : |(α ^ 4 / 24 - (a4S : ℝ) / (seedS : ℝ)) * u ^ 4| ≤ 2 / (seedS : ℝ) := by
        rw [abs_mul]
        exact (mul_le_mul hd4 (hu_pow 4) (abs_nonneg _) (by positivity)).trans (mul_one _).le
      have a1 := abs_add_le ((α - (aS : ℝ) / (seedS : ℝ)) * u)
        ((α ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ)) * u ^ 2 +
          ((α ^ 3 / 6 - (a3S : ℝ) / (seedS : ℝ)) * u ^ 3 +
            (α ^ 4 / 24 - (a4S : ℝ) / (seedS : ℝ)) * u ^ 4))
      have a2 := abs_add_le ((α ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ)) * u ^ 2)
        ((α ^ 3 / 6 - (a3S : ℝ) / (seedS : ℝ)) * u ^ 3 +
          (α ^ 4 / 24 - (a4S : ℝ) / (seedS : ℝ)) * u ^ 4)
      have a3 := abs_add_le ((α ^ 3 / 6 - (a3S : ℝ) / (seedS : ℝ)) * u ^ 3)
        ((α ^ 4 / 24 - (a4S : ℝ) / (seedS : ℝ)) * u ^ 4)
      have h7 : 1 / (seedS : ℝ) + (2 / (seedS : ℝ) + (2 / (seedS : ℝ) + 2 / (seedS : ℝ))) =
          7 / (seedS : ℝ) := by ring
      linarith
    have htri := abs_add_le
      (Real.exp (α * u) - (1 + α * u + (α ^ 2 / 2) * u ^ 2 + (α ^ 3 / 6) * u ^ 3 + (α ^ 4 / 24) * u ^ 4))
      ((1 + α * u + (α ^ 2 / 2) * u ^ 2 + (α ^ 3 / 6) * u ^ 3 + (α ^ 4 / 24) * u ^ 4) - P4)
    have hrew : Real.exp (α * u) - P4 =
        (Real.exp (α * u) - (1 + α * u + (α ^ 2 / 2) * u ^ 2 + (α ^ 3 / 6) * u ^ 3 + (α ^ 4 / 24) * u ^ 4)) +
        ((1 + α * u + (α ^ 2 / 2) * u ^ 2 + (α ^ 3 / 6) * u ^ 3 + (α ^ 4 / 24) * u ^ 4) - P4) := by ring
    rw [hrew]
    calc _ ≤ ((edivHi ((|aS| + 1) ^ 5) (100 * (seedS ^ 4)) : Int) : ℝ) / (seedS : ℝ) +
            7 / (seedS : ℝ) := htri.trans (add_le_add (hb5.trans hau5) hpoly_round)
      _ = (((edivHi ((|aS| + 1) ^ 5) (100 * (seedS ^ 4)) + 7 : Int)) : ℝ) / (seedS : ℝ) := by
          push_cast; ring
  have hmid_nn : 0 ≤ (qmMid : ℝ) / (seedS : ℝ) := by
    have hlo_pos : 0 < qmSLo := hqPos
    have hhi_ge : qmSLo ≤ qmSHi := by linarith
    have hm_nn : 0 ≤ qmMid := Int.ediv_nonneg (by linarith) (by decide)
    exact div_nonneg (by exact_mod_cast hm_nn) (le_of_lt hSR)
  have hmid_le_hi : (qmMid : ℝ) / (seedS : ℝ) ≤ (qmSHi : ℝ) / (seedS : ℝ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hSR)
    have hhi_ge : qmSLo ≤ qmSHi := by linarith
    have hdiv2 := Int.mul_ediv_add_emod (qmSLo + qmSHi) 2
    have hmod0 : 0 ≤ (qmSLo + qmSHi) % 2 := Int.emod_nonneg _ (by decide)
    have hm_le : qmMid ≤ qmSHi := by dsimp only [qmMid]; linarith
    exact_mod_cast hm_le
  set a5ErrS : Int := edivHi ((|aS| + 1) ^ 5) (100 * (seedS ^ 4)) + 7
  have htail_term : |((qmMid : ℝ) / (seedS : ℝ)) * (Real.exp (α * u) - P4)| ≤
      ((edivHi (qmSHi * a5ErrS * seedB) (seedS * seedS) : Int) : ℝ) / (seedB : ℝ) := by
    rw [abs_mul, abs_of_nonneg hmid_nn]
    have hhi := div_le_edivHi (qmSHi * a5ErrS * seedB) (seedS * seedS) (by positivity)
    calc ((qmMid : ℝ) / (seedS : ℝ)) * |Real.exp (α * u) - P4|
        ≤ ((qmSHi : ℝ) / (seedS : ℝ)) * ((a5ErrS : ℝ) / (seedS : ℝ)) :=
          mul_le_mul hmid_le_hi hexp5 (abs_nonneg _) (hmid_nn.trans hmid_le_hi)
      _ = (((qmSHi * a5ErrS * seedB : Int) : ℝ) / ((seedS * seedS : Int) : ℝ)) / (seedB : ℝ) := by
          push_cast; field_simp [ne_of_gt hSR, ne_of_gt hBR]
      _ ≤ ((edivHi (qmSHi * a5ErrS * seedB) (seedS * seedS) : Int) : ℝ) / (seedB : ℝ) :=
          div_le_div_of_nonneg_right hhi (le_of_lt hBR)
  -- Combine all 3 pieces!
  have hexp_split : (142884 / 15625 : ℝ) * Real.exp (zm + α * u) - pqVal =
      (Q - (qmMid : ℝ) / (seedS : ℝ)) * Real.exp (α * u) +
      (((qmMid : ℝ) / (seedS : ℝ)) * (Real.exp (α * u) - P4) +
        (((qmMid : ℝ) / (seedS : ℝ)) * P4 - pqVal)) := by
    dsimp only [Q]; rw [Real.exp_add]; ring
  rw [hexp_split]
  have hpqDiff' : |((qmMid : ℝ) / (seedS : ℝ)) * P4 - pqVal| ≤ (pqDiffB : ℝ) / (seedB : ℝ) := by
    rw [abs_sub_comm]; exact hpqDiff
  have h1 := abs_add_le ((Q - (qmMid : ℝ) / (seedS : ℝ)) * Real.exp (α * u))
    (((qmMid : ℝ) / (seedS : ℝ)) * (Real.exp (α * u) - P4) +
      (((qmMid : ℝ) / (seedS : ℝ)) * P4 - pqVal))
  have h2 := abs_add_le (((qmMid : ℝ) / (seedS : ℝ)) * (Real.exp (α * u) - P4))
    (((qmMid : ℝ) / (seedS : ℝ)) * P4 - pqVal)
  have hdqR : ((pqDiffB + edivHi (qmRad * 17 * seedB) (16 * seedS) +
      edivHi (qmSHi * a5ErrS * seedB) (seedS * seedS) : Int) : ℝ) ≤ (dqBCert : ℝ) := by
    exact_mod_cast hdqCert
  have hdq_div := div_le_div_of_nonneg_right hdqR (le_of_lt hBR)
  push_cast at hdq_div
  rw [add_div, add_div] at hdq_div
  linarith

private lemma seedDVec_add (u v : Vec3) : seedDVec (u + v) = seedDVec u + seedDVec v := by
  ext i; fin_cases i <;> simp [seedDVec] <;> ring

private lemma seedDVec_sub (u v : Vec3) : seedDVec (u - v) = seedDVec u - seedDVec v := by
  ext i; fin_cases i <;> simp [seedDVec] <;> ring

private lemma hasDerivAt_seedDVec {f : ℝ → Vec3} {f' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => seedDVec (f s)) (seedDVec f') t := by
  have h0 := (hasDerivAt_vec3_apply hf 0).div_const (8 : ℝ)
  have h1 := hasDerivAt_vec3_apply hf 1
  have h2 := (hasDerivAt_vec3_apply hf 2).const_mul (2 : ℝ)
  exact hasDerivAt_vec3Mk h0 h1 h2

private lemma gronwall_seedDVec_tube
    {E E' : ℝ → Vec3} {t0 t1 rStart epsD mu rNext rCap : ℝ}
    (ht : t0 < t1)
    (hrStart_nn : 0 ≤ rStart) (heps_nn : 0 ≤ epsD) (hmu_nn : 0 ≤ mu)
    (hrNext_lt : rNext < rCap)
    (hE0 : ‖E t0‖ ≤ rStart)
    (hOut : (rStart + epsD * (t1 - t0)) * Real.exp (mu * (t1 - t0)) ≤ rNext)
    (hderiv : ∀ t ∈ Icc t0 t1, HasDerivAt E (E' t) t)
    (hdiff : ∀ t ∈ Icc t0 t1, ‖E t‖ ≤ rCap →
      inner ℝ (E t) (E' t) ≤ mu * ‖E t‖ ^ 2 + epsD * ‖E t‖) :
    (∀ t ∈ Icc t0 t1, ‖E t‖ ≤ rCap) ∧ ‖E t1‖ ≤ rNext := by
  have hE_cont : ContinuousOn E (Icc t0 t1) := fun t ht_mem =>
    (hderiv t ht_mem).continuousAt.continuousWithinAt
  -- Core step for any `δ > 0` small enough that `(rStart + δ + epsD * dt) * exp(mu * dt) < rCap`
  have hdelta : ∀ δ : ℝ, 0 < δ →
      (rStart + δ + epsD * (t1 - t0)) * Real.exp (mu * (t1 - t0)) < rCap →
      ∀ t ∈ Icc t0 t1,
        Real.sqrt (‖E t‖ ^ 2 + δ ^ 2) ≤
          (rStart + δ + epsD * (t - t0)) * Real.exp (mu * (t - t0)) ∧
        Real.sqrt (‖E t‖ ^ 2 + δ ^ 2) < rCap := by
    intro δ hδ hδ_cap
    set N : ℝ → ℝ := fun t => Real.sqrt (‖E t‖ ^ 2 + δ ^ 2)
    have hN_pos : ∀ t : ℝ, 0 < N t := fun t => by
      dsimp only [N]; exact Real.sqrt_pos.mpr (by positivity)
    have hE_le_N : ∀ t : ℝ, ‖E t‖ ≤ N t := fun t => by
      dsimp only [N]
      conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (E t))]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
    have hN0 : N t0 ≤ rStart + δ := by
      dsimp only [N]
      have hnn : 0 ≤ rStart + δ := by linarith
      rw [← Real.sqrt_sq hnn]
      apply Real.sqrt_le_sqrt
      have := sq_le_sq' (by linarith [norm_nonneg (E t0)]) hE0
      nlinarith [norm_nonneg (E t0)]
    have hN_cont : ContinuousOn N (Icc t0 t1) :=
      Continuous.comp_continuousOn Real.continuous_sqrt
        ((continuous_norm.comp_continuousOn hE_cont).pow 2 |>.add continuousOn_const)
    have hN_deriv : ∀ t ∈ Icc t0 t1, HasDerivAt N (inner ℝ (E t) (E' t) / N t) t := by
      intro t htm
      have hsq : HasDerivAt (fun s => ‖E s‖ ^ 2 + δ ^ 2) (2 * inner ℝ (E t) (E' t)) t := by
        have h1 : HasDerivAt (fun s => inner ℝ (E s) (E s))
            (inner ℝ (E t) (E' t) + inner ℝ (E' t) (E t)) t :=
          (hderiv t htm).inner ℝ (hderiv t htm)
        have h2 : (fun s => ‖E s‖ ^ 2 + δ ^ 2) = (fun s => inner ℝ (E s) (E s) + δ ^ 2) :=
          funext fun s => by rw [real_inner_self_eq_norm_sq]
        rw [h2]
        convert h1.add_const (δ ^ 2) using 1
        rw [real_inner_comm (E' t) (E t)]; ring
      have hrt := hsq.sqrt (by positivity : ‖E t‖ ^ 2 + δ ^ 2 ≠ 0)
      change HasDerivAt (fun s => Real.sqrt (‖E s‖ ^ 2 + δ ^ 2)) (inner ℝ (E t) (E' t) / N t) t
      convert hrt using 1
      dsimp only [N]; field_simp [ne_of_gt (hN_pos t)]
    set ψ : ℝ → ℝ := fun t => Real.exp (-mu * (t - t0)) * N t - (N t0 + epsD * (t - t0))
    have hψ_cont : ContinuousOn ψ (Icc t0 t1) := by
      have hexp_c : Continuous (fun t : ℝ => Real.exp (-mu * (t - t0))) := by continuity
      have hlin_c : Continuous (fun t : ℝ => N t0 + epsD * (t - t0)) := by continuity
      exact (hexp_c.continuousOn.mul hN_cont).sub hlin_c.continuousOn
    have hψ_bound_on : ∀ τ ∈ Icc t0 t1, (∀ s ∈ Icc t0 τ, ‖E s‖ ≤ rCap) →
        N τ ≤ (rStart + δ + epsD * (τ - t0)) * Real.exp (mu * (τ - t0)) := by
      intro τ hτ htube
      have hsub : Icc t0 τ ⊆ Icc t0 t1 := fun s hs => ⟨hs.1, hs.2.trans hτ.2⟩
      have hψ_deriv : ∀ s ∈ Icc t0 τ, HasDerivAt ψ
          (Real.exp (-mu * (s - t0)) * (inner ℝ (E s) (E' s) / N s - mu * N s) - epsD) s := by
        intro s hs
        have h1 : HasDerivAt (fun x : ℝ => Real.exp (-mu * (x - t0)))
            (Real.exp (-mu * (s - t0)) * (-mu)) s := by
          have hl : HasDerivAt (fun x : ℝ => -mu * (x - t0)) (-mu) s := by
            simpa using ((hasDerivAt_id s).sub_const t0).const_mul (-mu)
          exact hl.exp
        have h2 := h1.mul (hN_deriv s (hsub hs))
        have h3 : HasDerivAt (fun x : ℝ => N t0 + epsD * (x - t0)) epsD s := by
          simpa using (((hasDerivAt_id s).sub_const t0).const_mul epsD).const_add (N t0)
        convert h2.sub h3 using 1; ring
      have hanti : AntitoneOn ψ (Icc t0 τ) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc t0 τ)
        · exact hψ_cont.mono hsub
        · intro s hs; exact (hψ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hsm : s ∈ Icc t0 τ := interior_subset hs
          rw [(hψ_deriv s hsm).deriv]
          have hd_in := hdiff s (hsub hsm) (htube s hsm)
          have hN_sq : (N s) ^ 2 = ‖E s‖ ^ 2 + δ ^ 2 :=
            Real.sq_sqrt (by positivity)
          have hnum : inner ℝ (E s) (E' s) ≤ mu * (N s) ^ 2 + epsD * N s := by
            have h1 : ‖E s‖ ^ 2 ≤ (N s) ^ 2 := by rw [hN_sq]; linarith [sq_nonneg δ]
            have h2 : ‖E s‖ ≤ N s := hE_le_N s
            nlinarith
          have hdiv_le : inner ℝ (E s) (E' s) / N s - mu * N s ≤ epsD := by
            have hNp := hN_pos s
            rw [sub_le_iff_le_add, div_le_iff₀ hNp]
            nlinarith
          have hexp_le1 : Real.exp (-mu * (s - t0)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have : 0 ≤ s - t0 := sub_nonneg.mpr hsm.1
            nlinarith
          have hexp_pos : 0 < Real.exp (-mu * (s - t0)) := Real.exp_pos _
          calc Real.exp (-mu * (s - t0)) * (inner ℝ (E s) (E' s) / N s - mu * N s) - epsD
              ≤ Real.exp (-mu * (s - t0)) * epsD - epsD := by nlinarith
            _ ≤ 1 * epsD - epsD := by nlinarith
            _ = 0 := by ring
      have hle := hanti (left_mem_Icc.mpr hτ.1) (right_mem_Icc.mpr hτ.1) hτ.1
      have hψ0 : ψ t0 = 0 := by simp [ψ]
      rw [hψ0] at hle
      dsimp only [ψ] at hle
      have h1 : Real.exp (-mu * (τ - t0)) * N τ ≤ rStart + δ + epsD * (τ - t0) := by linarith
      calc N τ = Real.exp (mu * (τ - t0)) * (Real.exp (-mu * (τ - t0)) * N τ) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ Real.exp (mu * (τ - t0)) * (rStart + δ + epsD * (τ - t0)) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
        _ = (rStart + δ + epsD * (τ - t0)) * Real.exp (mu * (τ - t0)) := mul_comm _ _
    have hall_lt : ∀ s ∈ Icc t0 t1, N s < rCap := by
      by_contra hbad_ex
      push Not at hbad_ex
      rcases hbad_ex with ⟨s_bad, hs_bad_mem, hs_bad_ge⟩
      set S_bad : Set ℝ := {s ∈ Icc t0 t1 | rCap ≤ N s}
      have hS_ne : S_bad.Nonempty := ⟨s_bad, hs_bad_mem, hs_bad_ge⟩
      have hS_bdd : BddBelow S_bad := ⟨t0, fun s hs => hs.1.1⟩
      have hS_closed : IsClosed S_bad :=
        hN_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have htStar_mem : sInf S_bad ∈ S_bad := hS_closed.csInf_mem hS_ne hS_bdd
      set tStar : ℝ := sInf S_bad
      have htStar_Icc : tStar ∈ Icc t0 t1 := htStar_mem.1
      have htStar_ge : rCap ≤ N tStar := htStar_mem.2
      have htube_star : ∀ s ∈ Icc t0 tStar, ‖E s‖ ≤ rCap := by
        intro s hs
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        ·-- At `s = tStar`, check `t0 < tStar` and take limit from `< tStar`!
          have ht0_lt : t0 < tStar := by
            rcases eq_or_lt_of_le htStar_Icc.1 with heq0 | hgt0
            · exfalso
              rw [← heq0] at htStar_ge
              have hle_cap : rStart + δ < rCap := by
                have h1 : (rStart + δ) * 1 ≤
                    (rStart + δ + epsD * (t1 - t0)) * Real.exp (mu * (t1 - t0)) := by
                  apply mul_le_mul
                  · have : 0 ≤ epsD * (t1 - t0) := mul_nonneg heps_nn (by linarith)
                    linarith
                  · rw [Real.one_le_exp_iff]
                    exact mul_nonneg hmu_nn (by linarith)
                  · norm_num
                  · have : 0 ≤ epsD * (t1 - t0) := mul_nonneg heps_nn (by linarith)
                    linarith
                linarith
              linarith
            · exact hgt0
          -- By continuity of `‖E ·‖` on `Icc t0 t1`, since `‖E u‖ < rCap` for all `u ∈ Ico t0 tStar`:
          have hlt_left : ∀ u ∈ Ico t0 tStar, ‖E u‖ ≤ rCap := by
            intro u hu
            have hu_not : u ∉ S_bad := notMem_of_lt_csInf hu.2 hS_bdd
            have hu_Icc : u ∈ Icc t0 t1 := ⟨hu.1, (le_of_lt hu.2).trans htStar_Icc.2⟩
            have hNu : N u < rCap := by
              by_contra hge; exact hu_not ⟨hu_Icc, le_of_not_gt hge⟩
            exact (hE_le_N u).trans (le_of_lt hNu)
          by_contra hgt_cap
          rw [not_le] at hgt_cap
          have hcont_at : ContinuousWithinAt (fun u => ‖E u‖) (Icc t0 t1) tStar :=
            continuous_norm.continuousAt.comp_continuousWithinAt (hE_cont tStar htStar_Icc)
          rw [Metric.continuousWithinAt_iff] at hcont_at
          obtain ⟨η, hη_pos, hη⟩ := hcont_at (‖E tStar‖ - rCap) (by linarith)
          set u : ℝ := max t0 (tStar - η / 2)
          have hu_Ico : u ∈ Ico t0 tStar := ⟨le_max_left _ _, max_lt ht0_lt (by linarith)⟩
          have hu_Icc : u ∈ Icc t0 t1 := ⟨hu_Ico.1, (le_of_lt hu_Ico.2).trans htStar_Icc.2⟩
          have hdist : dist u tStar < η := by
            rw [Real.dist_eq, abs_of_neg (by linarith [hu_Ico.2])]
            have : tStar - η / 2 ≤ u := le_max_right _ _
            linarith
          have hd_val := hη hu_Icc hdist
          rw [Real.dist_eq] at hd_val
          have hle_u := hlt_left u hu_Ico
          linarith [(abs_lt.mp hd_val).1]
        · have hs_not : s ∉ S_bad := notMem_of_lt_csInf hlt hS_bdd
          have hs_Icc : s ∈ Icc t0 t1 := ⟨hs.1, (le_of_lt hlt).trans htStar_Icc.2⟩
          have hNs : N s < rCap := by
            by_contra hge; exact hs_not ⟨hs_Icc, le_of_not_gt hge⟩
          exact (hE_le_N s).trans (le_of_lt hNs)
      have hb_star := hψ_bound_on tStar htStar_Icc htube_star
      have hmono_rhs :
          (rStart + δ + epsD * (tStar - t0)) * Real.exp (mu * (tStar - t0)) ≤
          (rStart + δ + epsD * (t1 - t0)) * Real.exp (mu * (t1 - t0)) := by
        apply mul_le_mul
        · nlinarith [htStar_Icc.2]
        · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [htStar_Icc.2]) hmu_nn)
        · exact le_of_lt (Real.exp_pos _)
        · have : 0 ≤ epsD * (t1 - t0) := mul_nonneg heps_nn (by linarith)
          linarith
      linarith
    intro t htm
    exact ⟨hψ_bound_on t htm (fun s hs =>
        (hE_le_N s).trans (le_of_lt (hall_lt s ⟨hs.1, hs.2.trans htm.2⟩))),
      hall_lt t htm⟩
  set δ0 : ℝ := (rCap - rNext) / (2 * Real.exp (mu * (t1 - t0)))
  have hδ0_pos : 0 < δ0 := div_pos (by linarith) (by positivity)
  have hδ_ok : ∀ δ : ℝ, 0 < δ → δ ≤ δ0 →
      (rStart + δ + epsD * (t1 - t0)) * Real.exp (mu * (t1 - t0)) < rCap := by
    intro δ _ hle
    have hmul : δ * Real.exp (mu * (t1 - t0)) ≤ (rCap - rNext) / 2 := by
      calc δ * Real.exp (mu * (t1 - t0))
          ≤ δ0 * Real.exp (mu * (t1 - t0)) :=
            mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos _))
        _ = (rCap - rNext) / 2 := by
            dsimp only [δ0]; field_simp [ne_of_gt (Real.exp_pos (mu * (t1 - t0)))]
    have hsplit : (rStart + δ + epsD * (t1 - t0)) * Real.exp (mu * (t1 - t0)) =
        (rStart + epsD * (t1 - t0)) * Real.exp (mu * (t1 - t0)) +
          δ * Real.exp (mu * (t1 - t0)) := by ring
    linarith
  constructor
  · intro t htm
    have h1 := (hdelta δ0 hδ0_pos (hδ_ok δ0 hδ0_pos le_rfl) t htm).2
    have h2 : ‖E t‖ ≤ Real.sqrt (‖E t‖ ^ 2 + δ0 ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (E t))]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ0])
    exact h2.trans (le_of_lt h1)
  · by_contra hgt
    rw [not_le] at hgt
    set ε : ℝ := ‖E t1‖ - rNext
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    set δ : ℝ := min δ0 (ε / (2 * Real.exp (mu * (t1 - t0))))
    have hδ_pos : 0 < δ := lt_min hδ0_pos (div_pos hε_pos (by positivity))
    have h1 := (hdelta δ hδ_pos (hδ_ok δ hδ_pos (min_le_left _ _)) t1 ⟨le_of_lt ht, le_rfl⟩).1
    have h2 : ‖E t1‖ ≤ Real.sqrt (‖E t1‖ ^ 2 + δ ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (E t1))]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
    have h3 : δ * Real.exp (mu * (t1 - t0)) ≤ ε / 2 := by
      calc δ * Real.exp (mu * (t1 - t0))
          ≤ (ε / (2 * Real.exp (mu * (t1 - t0)))) * Real.exp (mu * (t1 - t0)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt (Real.exp_pos _))
        _ = ε / 2 := by field_simp [ne_of_gt (Real.exp_pos (mu * (t1 - t0)))]
    have hsplit : (rStart + δ + epsD * (t1 - t0)) * Real.exp (mu * (t1 - t0)) =
        (rStart + epsD * (t1 - t0)) * Real.exp (mu * (t1 - t0)) +
          δ * Real.exp (mu * (t1 - t0)) := by ring
    dsimp only [ε] at h3
    linarith

private lemma inv_sqrt_approx_bound {W psVal wsErr : ℝ}
    (hW : (9 / 16 : ℝ) ≤ W) (hps : 0 < psVal) (herr : |W * psVal ^ 2 - 1| ≤ wsErr) :
    |(Real.sqrt W)⁻¹ - psVal| ≤ (4 / 3 : ℝ) * wsErr := by
  have hsqrt : (3 / 4 : ℝ) ≤ Real.sqrt W := by
    have : (3 / 4 : ℝ) = Real.sqrt (9 / 16 : ℝ) := by
      rw [show (9 / 16 : ℝ) = (3 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]; exact Real.sqrt_le_sqrt hW
  have hsqrt_pos : 0 < Real.sqrt W := by linarith
  have hWs2 : W * ((Real.sqrt W)⁻¹) ^ 2 = 1 := by
    have hsq : (Real.sqrt W) ^ 2 = W := Real.sq_sqrt (by linarith)
    field_simp [ne_of_gt hsqrt_pos]; linarith
  have hfac : W * psVal ^ 2 - 1 =
      (W * (psVal + (Real.sqrt W)⁻¹)) * (psVal - (Real.sqrt W)⁻¹) := by
    calc W * psVal ^ 2 - 1 = W * psVal ^ 2 - W * ((Real.sqrt W)⁻¹) ^ 2 := by rw [hWs2]
      _ = (W * (psVal + (Real.sqrt W)⁻¹)) * (psVal - (Real.sqrt W)⁻¹) := by ring
  have hden_ge : (3 / 4 : ℝ) ≤ W * (psVal + (Real.sqrt W)⁻¹) := by
    have hWs : W * (Real.sqrt W)⁻¹ = Real.sqrt W := by
      have hsq : (Real.sqrt W) ^ 2 = W := Real.sq_sqrt (by linarith)
      field_simp [ne_of_gt hsqrt_pos]; linarith
    have hW_nn : 0 ≤ W := by linarith
    nlinarith
  have habs_fac : |W * psVal ^ 2 - 1| =
      (W * (psVal + (Real.sqrt W)⁻¹)) * |(Real.sqrt W)⁻¹ - psVal| := by
    rw [hfac, abs_mul, abs_of_pos (by linarith), abs_sub_comm]
  nlinarith [abs_nonneg ((Real.sqrt W)⁻¹ - psVal)]


private lemma disc_sqrt_approx_bound_tf {prhoLo prhoVal R drhNum : ℝ}
    (hdrh : 0 ≤ drhNum)
    (hlb : (1 / 10 : ℝ) ≤ prhoLo - 5 * drhNum)
    (hprho : prhoLo ≤ prhoVal)
    (herr : |prhoVal ^ 2 - R| ≤ drhNum) :
    (prhoLo - 5 * drhNum) ^ 2 ≤ R ∧
    prhoLo - 5 * drhNum ≤ Real.sqrt R ∧
    |Real.sqrt R - prhoVal| ≤ drhNum / (prhoLo - 5 * drhNum) := by
  set rhoLb : ℝ := prhoLo - 5 * drhNum
  have hlb_pos : 0 < rhoLb := by dsimp only [rhoLb] at hlb ⊢; linarith
  have hprhoLo_nn : 0 ≤ prhoLo := by dsimp only [rhoLb] at hlb; linarith
  have hsq_ge : prhoLo ^ 2 ≤ prhoVal ^ 2 := sq_le_sq' (by linarith) hprho
  have hR_ge1 : prhoVal ^ 2 - drhNum ≤ R := by linarith [(abs_le.mp herr).2]
  have halg : rhoLb ^ 2 ≤ prhoLo ^ 2 - drhNum := by
    have : (prhoLo ^ 2 - drhNum) - rhoLb ^ 2 = drhNum * (10 * rhoLb - 1 + 25 * drhNum) := by
      dsimp only [rhoLb]; ring
    nlinarith
  have hR_ge : rhoLb ^ 2 ≤ R := by linarith
  have hsqrt_ge : rhoLb ≤ Real.sqrt R := by
    rw [← Real.sqrt_sq (le_of_lt hlb_pos)]; exact Real.sqrt_le_sqrt hR_ge
  refine ⟨hR_ge, hsqrt_ge, ?_⟩
  rw [le_div_iff₀ hlb_pos]
  have hR_nn : 0 ≤ R := le_trans (sq_nonneg _) hR_ge
  have hfac : R - prhoVal ^ 2 = (Real.sqrt R + prhoVal) * (Real.sqrt R - prhoVal) := by
    have hsq : (Real.sqrt R) ^ 2 = R := Real.sq_sqrt hR_nn
    nlinarith
  have habs : (Real.sqrt R + prhoVal) * |Real.sqrt R - prhoVal| ≤ drhNum := by
    have hsum_pos : 0 < Real.sqrt R + prhoVal := by dsimp only [rhoLb] at hsqrt_ge hlb; linarith
    calc (Real.sqrt R + prhoVal) * |Real.sqrt R - prhoVal|
        = |(Real.sqrt R + prhoVal) * (Real.sqrt R - prhoVal)| := by rw [abs_mul, abs_of_pos hsum_pos]
      _ = |prhoVal ^ 2 - R| := by rw [← hfac, abs_sub_comm]
      _ ≤ drhNum := herr
  have hsum_ge : rhoLb ≤ Real.sqrt R + prhoVal := by dsimp only [rhoLb] at hlb; linarith
  nlinarith [abs_nonneg (Real.sqrt R - prhoVal)]
private lemma tube_inv_sqrt_move_bound {wSqrt W1 W2 sTube dW : ℝ}
    (hw_pos : 0 < wSqrt)
    (hW1 : wSqrt ^ 2 ≤ W1) (hW2 : wSqrt ^ 2 ≤ W2)
    (hsTube : wSqrt⁻¹ ≤ sTube) (hdW : |W1 - W2| ≤ dW) :
    (Real.sqrt W1)⁻¹ ≤ sTube ∧ (Real.sqrt W2)⁻¹ ≤ sTube ∧
    |(Real.sqrt W1)⁻¹ - (Real.sqrt W2)⁻¹| ≤ (1 / 2 : ℝ) * sTube ^ 3 * dW := by
  set a : ℝ := Real.sqrt W1
  set b : ℝ := Real.sqrt W2
  have ha_ge : wSqrt ≤ a := by
    dsimp only [a]; rw [← Real.sqrt_sq (le_of_lt hw_pos)]; exact Real.sqrt_le_sqrt hW1
  have hb_ge : wSqrt ≤ b := by
    dsimp only [b]; rw [← Real.sqrt_sq (le_of_lt hw_pos)]; exact Real.sqrt_le_sqrt hW2
  have ha_pos : 0 < a := lt_of_lt_of_le hw_pos ha_ge
  have hb_pos : 0 < b := lt_of_lt_of_le hw_pos hb_ge
  have ha_inv : a⁻¹ ≤ sTube := (inv_anti₀ hw_pos ha_ge).trans hsTube
  have hb_inv : b⁻¹ ≤ sTube := (inv_anti₀ hw_pos hb_ge).trans hsTube
  have hsTube_nn : 0 ≤ sTube := le_trans (inv_nonneg.mpr (le_of_lt hw_pos)) hsTube
  refine ⟨ha_inv, hb_inv, ?_⟩
  have hws1 : 1 ≤ wSqrt * sTube := by
    have := mul_le_mul_of_nonneg_left hsTube (le_of_lt hw_pos)
    rwa [mul_inv_cancel₀ (ne_of_gt hw_pos)] at this
  have hprod_ge : 2 ≤ (a * b * (a + b)) * sTube ^ 3 := by
    have hab_ge : 2 * wSqrt ^ 3 ≤ a * b * (a + b) := by
      have h1 : wSqrt * wSqrt ≤ a * b := mul_le_mul ha_ge hb_ge (le_of_lt hw_pos) (le_of_lt ha_pos)
      have h2 : 2 * wSqrt ≤ a + b := by linarith
      nlinarith [sq_nonneg wSqrt]
    have hws3 : 1 ≤ (wSqrt * sTube) ^ 3 := by
      have := pow_le_pow_left₀ zero_le_one hws1 3; simpa using this
    calc (2 : ℝ) ≤ 2 * (wSqrt * sTube) ^ 3 := by linarith
      _ = (2 * wSqrt ^ 3) * sTube ^ 3 := by ring
      _ ≤ (a * b * (a + b)) * sTube ^ 3 :=
          mul_le_mul_of_nonneg_right hab_ge (pow_nonneg hsTube_nn 3)
  have hfac : (a⁻¹ - b⁻¹) * (a * b * (a + b)) = W2 - W1 := by
    have ha2 : a ^ 2 = W1 := Real.sq_sqrt (le_trans (sq_nonneg _) hW1)
    have hb2 : b ^ 2 = W2 := Real.sq_sqrt (le_trans (sq_nonneg _) hW2)
    field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]
    linarith
  have habs : |a⁻¹ - b⁻¹| * (a * b * (a + b)) ≤ dW := by
    have hpos : 0 < a * b * (a + b) := by positivity
    calc |a⁻¹ - b⁻¹| * (a * b * (a + b))
        = |(a⁻¹ - b⁻¹) * (a * b * (a + b))| := by rw [abs_mul, abs_of_pos hpos]
      _ = |W1 - W2| := by rw [hfac, abs_sub_comm]
      _ ≤ dW := hdW
  have hmul_s3 := mul_le_mul_of_nonneg_right habs (pow_nonneg hsTube_nn 3)
  have h2le : 2 * |a⁻¹ - b⁻¹| ≤ |a⁻¹ - b⁻¹| * ((a * b * (a + b)) * sTube ^ 3) :=
    mul_le_mul_of_nonneg_right hprod_ge (abs_nonneg _) |>.trans_eq (mul_comm _ _)
  linarith

private lemma mulHi_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ mulHi a b := by
  unfold mulHi edivHi
  have hB : (0 : Int) < seedB := by decide
  have hnum : 0 ≤ a * b + seedB - 1 := by
    have : 0 ≤ a * b := mul_nonneg ha hb
    linarith
  exact Int.ediv_nonneg hnum (le_of_lt hB)

private lemma nonneg_of_div_seedB_nonneg {a : Int} (h : 0 ≤ (a : ℝ) / (seedB : ℝ)) : 0 ≤ a := by
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have haR : (0 : ℝ) ≤ (a : ℝ) := by
    have := mul_nonneg h (le_of_lt hBR)
    rwa [div_mul_cancel₀ _ (ne_of_gt hBR)] at this
  exact_mod_cast haR

private lemma exp_eight_bound {x : ℝ} {xB : Int}
    (hx_le : x ≤ (xB : ℝ) / (seedB : ℝ))
    (hden : 0 < seedB - edivHi xB 8) :
    Real.exp x ≤
      ((mulHi (mulHi (mulHi (divHi seedB (seedB - edivHi xB 8))
                            (divHi seedB (seedB - edivHi xB 8)))
                     (mulHi (divHi seedB (seedB - edivHi xB 8))
                            (divHi seedB (seedB - edivHi xB 8))))
              (mulHi (mulHi (divHi seedB (seedB - edivHi xB 8))
                            (divHi seedB (seedB - edivHi xB 8)))
                     (mulHi (divHi seedB (seedB - edivHi xB 8))
                            (divHi seedB (seedB - edivHi xB 8)))) : Int) : ℝ) /
        (seedB : ℝ) := by
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  set den8B : Int := seedB - edivHi xB 8
  set e1 : Int := divHi seedB den8B
  set e2 : Int := mulHi e1 e1
  set e4 : Int := mulHi e2 e2
  have hdenR : (0 : ℝ) < (den8B : ℝ) / (seedB : ℝ) :=
    div_pos (by exact_mod_cast hden) hBR
  have hx8_le : x / 8 ≤ ((edivHi xB 8 : Int) : ℝ) / (seedB : ℝ) := by
    have h1 : x / 8 ≤ ((xB : ℝ) / 8) / (seedB : ℝ) :=
      (div_le_div_of_nonneg_right hx_le (by norm_num : (0 : ℝ) ≤ 8)).trans_eq (by ring)
    have h2 := div_le_div_of_nonneg_right (div_le_edivHi xB 8 (by decide)) (le_of_lt hBR)
    exact h1.trans (by simpa using h2)
  have h1mx : (den8B : ℝ) / (seedB : ℝ) ≤ 1 - x / 8 := by
    have : (den8B : ℝ) / (seedB : ℝ) = 1 - ((edivHi xB 8 : Int) : ℝ) / (seedB : ℝ) := by
      dsimp only [den8B]; push_cast; field_simp [ne_of_gt hBR]
    linarith
  have he1 : Real.exp (x / 8) ≤ (e1 : ℝ) / (seedB : ℝ) := by
    have hexp_pos : 0 < Real.exp (x / 8) := Real.exp_pos _
    have hprod : (1 - x / 8) * Real.exp (x / 8) ≤ 1 := by
      calc (1 - x / 8) * Real.exp (x / 8)
          = (-(x / 8) + 1) * Real.exp (x / 8) := by ring
        _ ≤ Real.exp (-(x / 8)) * Real.exp (x / 8) :=
            mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (le_of_lt hexp_pos)
        _ = 1 := by rw [← Real.exp_add]; simp
    have hprod2 : ((den8B : ℝ) / (seedB : ℝ)) * Real.exp (x / 8) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right h1mx (le_of_lt hexp_pos)) hprod
    have hdiv1 : Real.exp (x / 8) ≤
        ((seedB : ℝ) / (seedB : ℝ)) / ((den8B : ℝ) / (seedB : ℝ)) := by
      rw [div_self (ne_of_gt hBR), le_div_iff₀ hdenR, mul_comm]
      exact hprod2
    exact hdiv1.trans (divHi_ge seedB den8B hden)
  have he2 : (Real.exp (x / 8)) ^ 2 ≤ (e2 : ℝ) / (seedB : ℝ) :=
    (pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) he1 2).trans (by
      simpa [sq] using mulHi_ge e1 e1)
  have he4 : ((Real.exp (x / 8)) ^ 2) ^ 2 ≤ (e4 : ℝ) / (seedB : ℝ) :=
    (pow_le_pow_left₀ (sq_nonneg _) he2 2).trans (by
      simpa [sq] using mulHi_ge e2 e2)
  have he8 : (((Real.exp (x / 8)) ^ 2) ^ 2) ^ 2 ≤ ((mulHi e4 e4 : Int) : ℝ) / (seedB : ℝ) :=
    (pow_le_pow_left₀ (sq_nonneg _) he4 2).trans (by
      simpa [sq] using mulHi_ge e4 e4)
  have hexp8 : Real.exp x = (((Real.exp (x / 8)) ^ 2) ^ 2) ^ 2 := by
    have : x = (2 : ℕ) * ((2 : ℕ) * ((2 : ℕ) * (x / 8))) := by push_cast; ring
    conv_lhs => rw [this, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul]
  rw [hexp8]; exact he8

private lemma raw_defect_at_yhat_bound
    {seg : TfSeg} {u qVal : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1)
    (hdt_pos : (0 : Int) < seg.t1Ns - seg.t0Ns)
    (hpspT : seg.pspTCert = polyMul seg.ps seg.pT)
    (hpT2 : seg.pT2Cert = polyMul seg.pT seg.pT)
    (hpqpPi : seg.pqpPiCert = polyMul seg.pq seg.pPi)
    (hbrkW : seg.brkWS3Cert =
      polySub (polyMul seg.pPi (polyAdd [(2 * seg.sig100 - 300) * (seedS ^ 2)]
        (polyScale 600 seg.pspTCert))) (polyScale (400 * seedS) seg.pT2Cert))
    (hresW : seg.resWPolyCert =
      polySub (polyScale (800 * tfTDen * (seedS ^ 4)) (polyDeriv seg.pW))
        (polyScale (seg.t1Ns - seg.t0Ns)
          (polyAdd (polyScale (400 * (seedS ^ 4)) (polySub [seedS] seg.pW))
            (polyMul seg.pqpPiCert seg.brkWS3Cert))))
    (hPiMax : |evalIntPoly seg.pPi u / (seedS : ℝ)| ≤ (seg.pPiHiBCert : ℝ) / (seedB : ℝ))
    (hTMax : |evalIntPoly seg.pT u / (seedS : ℝ)| ≤ (seg.pTHiBCert : ℝ) / (seedB : ℝ))
    (hsHat : |evalIntPoly seg.ps u / (seedS : ℝ)| ≤ (seg.sHatBCert : ℝ) / (seedB : ℝ))
    (herrS : |((Real.sqrt (evalIntPoly seg.pW u / (seedS : ℝ)))⁻¹) -
        evalIntPoly seg.ps u / (seedS : ℝ)| ≤ (seg.errSBCert : ℝ) / (seedB : ℝ))
    (hqMax : |qVal| ≤ ((seg.qHatBCert + seg.dqBCert : Int) : ℝ) / (seedB : ℝ))
    (hdq : |qVal - evalIntPoly seg.pq u / (seedS : ℝ)| ≤ (seg.dqBCert : ℝ) / (seedB : ℝ))
    (hrhoMax : |evalIntPoly seg.prho u / (seedS : ℝ)| ≤ (seg.rhoMaxBCert : ℝ) / (seedB : ℝ))
    (herrRho : ∀ sHat : ℝ, sHat = (Real.sqrt (evalIntPoly seg.pW u / (seedS : ℝ)))⁻¹ →
      |Real.sqrt (seedDiscRRaw ((seg.sig100 : ℝ) / 100) sHat (evalIntPoly seg.pT u / (seedS : ℝ))) -
        evalIntPoly seg.prho u / (seedS : ℝ)| ≤
        ((divHi (seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2)
          (polyLoB 1 1 seg.prho -
            5 * (seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2)) : Int) : ℝ) /
          (seedB : ℝ)) :
    let dtNs : Int := seg.t1Ns - seg.t0Ns
    let dt : ℝ := (dtNs : ℝ) / (tfTDen : ℝ)
    let sig : ℝ := (seg.sig100 : ℝ) / 100
    let What : ℝ := evalIntPoly seg.pW u / (seedS : ℝ)
    let Pihat : ℝ := evalIntPoly seg.pPi u / (seedS : ℝ)
    let That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
    let sHat : ℝ := (Real.sqrt What)⁻¹
    let rhoHat : ℝ := Real.sqrt (seedDiscRRaw sig sHat That)
    let YhatDeriv : Vec3 :=
      vec3Mk ((2 / dt) * (evalIntPoly (polyDeriv seg.pW) u / (seedS : ℝ)))
             ((2 / dt) * (evalIntPoly (polyDeriv seg.pPi) u / (seedS : ℝ)))
             ((2 / dt) * (evalIntPoly (polyDeriv seg.pT) u / (seedS : ℝ)))
    let eWPolyB : Int := polyHiB 5 (400 * dtNs) seg.resWPolyCert
    let brMaxB : Int :=
      polyHiB 4 100 (polyMul seg.pPi seg.brkWS3Cert) +
        6 * mulHi (mulHi seg.pPiHiBCert seg.pPiHiBCert) (mulHi seg.pTHiBCert seg.errSBCert)
    let qMaxB : Int := seg.qHatBCert + seg.dqBCert
    let eWB : Int :=
      eWPolyB +
        edivHi (3 * mulHi qMaxB
          (mulHi (mulHi seg.pPiHiBCert seg.pPiHiBCert) (mulHi seg.pTHiBCert seg.errSBCert))) 2 +
        edivHi (mulHi seg.dqBCert brMaxB) 4
    let innerPiS2 : List Int :=
      polyAdd [(2 * seg.sig100 - 300) * (seedS ^ 2)] (polyScale 300 seg.pspTCert)
    let fPi8S3 : List Int :=
      polyAdd (polyMul seg.pPi innerPiS2)
        (polyScale (200 * seedS) (polySub seg.pspTCert seg.pT2Cert))
    let resPiPoly : List Int :=
      polySub (polyScale (200 * tfTDen * (seedS ^ 2)) (polyDeriv seg.pPi))
        (polyScale dtNs fPi8S3)
    let ePiB : Int :=
      polyHiB 3 (100 * dtNs) resPiPoly +
        mulHi (3 * seg.pPiHiBCert + 2 * seedB) (mulHi seg.pTHiBCert seg.errSBCert)
    let innerTS2 : List Int :=
      polyAdd [(seg.sig100 - 200) * (seedS ^ 2)]
        (polyAdd (polyScale 300 seg.pspTCert) (polyScale (400 * seedS) seg.prho))
    let fT16S3 : List Int :=
      polyAdd (polyScale ((seg.sig100 - 300) * (seedS ^ 2)) seg.pT) (polyMul seg.ps innerTS2)
    let resTPoly : List Int :=
      polySub (polyScale (200 * tfTDen * (seedS ^ 2)) (polyDeriv seg.pT))
        (polyScale dtNs fT16S3)
    let sMaxB : Int := seg.sHatBCert + seg.errSBCert
    let absSigM2B : Int := edivHi (|seg.sig100 - 200| * seedB) 100
    let errRhoB : Int :=
      divHi (seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2)
        (polyLoB 1 1 seg.prho -
          5 * (seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2))
    let eTB : Int :=
      polyHiB 3 (100 * dtNs) resTPoly +
        mulHi (6 * mulHi sMaxB seg.pTHiBCert + absSigM2B + 4 * seg.rhoMaxBCert) seg.errSBCert +
        4 * mulHi sMaxB errRhoB
    let epsDB : Int := edivHi eWB 8 + ePiB + 2 * eTB
    ‖seedDVec (YhatDeriv - tfRawFWith qVal sig What Pihat That sHat rhoHat)‖ ≤
      (epsDB : ℝ) / (seedB : ℝ) := by
  dsimp only
  have hSR : (0 : ℝ) < (seedS : ℝ) := seedS_pos
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have hTDR : (0 : ℝ) < (tfTDen : ℝ) := tfTDen_pos
  set dtNs : Int := seg.t1Ns - seg.t0Ns
  have hdtR : (0 : ℝ) < (dtNs : ℝ) := by exact_mod_cast hdt_pos
  set dt : ℝ := (dtNs : ℝ) / (tfTDen : ℝ)
  have hdt_posR : 0 < dt := div_pos hdtR hTDR
  set sig : ℝ := (seg.sig100 : ℝ) / 100
  set What : ℝ := evalIntPoly seg.pW u / (seedS : ℝ)
  set Pihat : ℝ := evalIntPoly seg.pPi u / (seedS : ℝ)
  set That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
  set psVal : ℝ := evalIntPoly seg.ps u / (seedS : ℝ)
  set prhoVal : ℝ := evalIntPoly seg.prho u / (seedS : ℝ)
  set pqVal : ℝ := evalIntPoly seg.pq u / (seedS : ℝ)
  set sHat : ℝ := (Real.sqrt What)⁻¹
  set rhoHat : ℝ := Real.sqrt (seedDiscRRaw sig sHat That)
  have hsMax : |sHat| ≤ (((seg.sHatBCert + seg.errSBCert : Int) : ℝ) / (seedB : ℝ)) := by
    have h1 : |sHat| ≤ |psVal| + |sHat - psVal| := by
      calc |sHat| = |psVal + (sHat - psVal)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    push_cast; rw [add_div]; linarith
  -- 1) Component 0 (`W`) defect bound `eWB / B`
  set eWPolyB : Int := polyHiB 5 (400 * dtNs) seg.resWPolyCert
  set brMaxB : Int :=
    polyHiB 4 100 (polyMul seg.pPi seg.brkWS3Cert) +
      6 * mulHi (mulHi seg.pPiHiBCert seg.pPiHiBCert) (mulHi seg.pTHiBCert seg.errSBCert)
  set qMaxB : Int := seg.qHatBCert + seg.dqBCert
  set eWB : Int :=
    eWPolyB +
      edivHi (3 * mulHi qMaxB
        (mulHi (mulHi seg.pPiHiBCert seg.pPiHiBCert) (mulHi seg.pTHiBCert seg.errSBCert))) 2 +
      edivHi (mulHi seg.dqBCert brMaxB) 4
  have hcomp0 :
      |(2 / dt) * (evalIntPoly (polyDeriv seg.pW) u / (seedS : ℝ)) -
        ((1 - What) + (1 / 4 : ℝ) * qVal * Pihat *
          ((2 * sig - 3 + 6 * sHat * That) * Pihat - 4 * That ^ 2))| ≤
      (eWB : ℝ) / (seedB : ℝ) := by
    set FW_poly : ℝ := (1 - What) + (1 / 4 : ℝ) * pqVal * Pihat *
      ((2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)
    have hpoly0 : |(2 / dt) * (evalIntPoly (polyDeriv seg.pW) u / (seedS : ℝ)) - FW_poly| ≤
        (eWPolyB : ℝ) / (seedB : ℝ) := by
      have hid : (2 / dt) * (evalIntPoly (polyDeriv seg.pW) u / (seedS : ℝ)) - FW_poly =
          evalIntPoly seg.resWPolyCert u / (((seedS : ℝ) ^ 5) * ((400 * dtNs : Int) : ℝ)) := by
        rw [hresW, hbrkW, hpqpPi, hpspT, hpT2]
        simp only [evalIntPoly_polySub, evalIntPoly_polyAdd, evalIntPoly_polyMul,
          evalIntPoly_polyScale, evalIntPoly, mul_zero, add_zero]
        dsimp only [FW_poly, dt, sig, What, Pihat, That, psVal, pqVal]
        push_cast
        field_simp [ne_of_gt hSR, ne_of_gt hdtR, ne_of_gt hTDR]
        ring
      rw [hid, abs_div, abs_of_pos (mul_pos (pow_pos hSR 5) (by exact_mod_cast mul_pos (by decide : (0 : Int) < 400) hdt_pos))]
      exact abs_evalIntPoly_le_polyHiB hu 5 (400 * dtNs) (mul_pos (by decide) hdt_pos) seg.resWPolyCert
    have hbr_poly : |Pihat * ((2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)| ≤
        (brMaxB : ℝ) / (seedB : ℝ) := by
      have hid : Pihat * ((2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2) =
          evalIntPoly (polyMul seg.pPi seg.brkWS3Cert) u / (((seedS : ℝ) ^ 4) * ((100 : Int) : ℝ)) := by
        rw [hbrkW, hpspT, hpT2]
        simp only [evalIntPoly_polySub, evalIntPoly_polyAdd, evalIntPoly_polyMul,
          evalIntPoly_polyScale, evalIntPoly, mul_zero, add_zero]
        dsimp only [sig, Pihat, That, psVal]
        push_cast
        field_simp [ne_of_gt hSR]
        ring
      rw [hid, abs_div, abs_of_pos (mul_pos (pow_pos hSR 4) (by norm_num))]
      have h1 := abs_evalIntPoly_le_polyHiB hu 4 100 (by decide) (polyMul seg.pPi seg.brkWS3Cert)
      have hextra_nn : (0 : Int) ≤
          6 * mulHi (mulHi seg.pPiHiBCert seg.pPiHiBCert) (mulHi seg.pTHiBCert seg.errSBCert) := by
        have hpPi_nn := nonneg_of_div_seedB_nonneg (le_trans (abs_nonneg _) hPiMax)
        have hpT_nn := nonneg_of_div_seedB_nonneg (le_trans (abs_nonneg _) hTMax)
        have herrS_nn := nonneg_of_div_seedB_nonneg (le_trans (abs_nonneg _) herrS)
        have hm := mulHi_nonneg (mulHi_nonneg hpPi_nn hpPi_nn) (mulHi_nonneg hpT_nn herrS_nn)
        linarith
      have hextraR : (0 : ℝ) ≤
          ((6 * mulHi (mulHi seg.pPiHiBCert seg.pPiHiBCert) (mulHi seg.pTHiBCert seg.errSBCert) : Int) : ℝ) /
            (seedB : ℝ) := div_nonneg (by exact_mod_cast hextra_nn) (le_of_lt hBR)
      dsimp only [brMaxB]; push_cast at hextraR ⊢; rw [add_div]; linarith
    have hdiff_s :
        |(3 / 2 : ℝ) * qVal * Pihat ^ 2 * That * (sHat - psVal)| ≤
        ((edivHi (3 * mulHi qMaxB
          (mulHi (mulHi seg.pPiHiBCert seg.pPiHiBCert) (mulHi seg.pTHiBCert seg.errSBCert))) 2 : Int) : ℝ) /
          (seedB : ℝ) := by
      have hPi2 : |Pihat ^ 2| ≤ ((mulHi seg.pPiHiBCert seg.pPiHiBCert : Int) : ℝ) / (seedB : ℝ) := by
        rw [abs_pow, sq]
        exact (mul_le_mul hPiMax hPiMax (abs_nonneg _) (le_trans (abs_nonneg _) hPiMax)).trans
          (mulHi_ge _ _)
      have hTs : |That * (sHat - psVal)| ≤ ((mulHi seg.pTHiBCert seg.errSBCert : Int) : ℝ) / (seedB : ℝ) := by
        rw [abs_mul]
        exact (mul_le_mul hTMax herrS (abs_nonneg _) (le_trans (abs_nonneg _) hTMax)).trans
          (mulHi_ge _ _)
      have hPi2Ts : |Pihat ^ 2 * (That * (sHat - psVal))| ≤
          ((mulHi (mulHi seg.pPiHiBCert seg.pPiHiBCert) (mulHi seg.pTHiBCert seg.errSBCert) : Int) : ℝ) /
            (seedB : ℝ) := by
        rw [abs_mul]
        exact (mul_le_mul hPi2 hTs (abs_nonneg _) (le_trans (abs_nonneg _) hPi2)).trans (mulHi_ge _ _)
      have hqall : |qVal * (Pihat ^ 2 * (That * (sHat - psVal)))| ≤
          ((mulHi qMaxB (mulHi (mulHi seg.pPiHiBCert seg.pPiHiBCert)
            (mulHi seg.pTHiBCert seg.errSBCert)) : Int) : ℝ) / (seedB : ℝ) := by
        rw [abs_mul]
        exact (mul_le_mul hqMax hPi2Ts (abs_nonneg _) (le_trans (abs_nonneg _) hqMax)).trans
          (mulHi_ge _ _)
      have hrew : |(3 / 2 : ℝ) * qVal * Pihat ^ 2 * That * (sHat - psVal)| =
          (3 / 2 : ℝ) * |qVal * (Pihat ^ 2 * (That * (sHat - psVal)))| := by
        have : (3 / 2 : ℝ) * qVal * Pihat ^ 2 * That * (sHat - psVal) =
            (3 / 2 : ℝ) * (qVal * (Pihat ^ 2 * (That * (sHat - psVal)))) := by ring
        rw [this, abs_mul, abs_of_pos (by norm_num)]
      rw [hrew]
      set M : Int := mulHi qMaxB (mulHi (mulHi seg.pPiHiBCert seg.pPiHiBCert)
        (mulHi seg.pTHiBCert seg.errSBCert))
      have hhi := div_le_div_of_nonneg_right (div_le_edivHi (3 * M) 2 (by decide)) (le_of_lt hBR)
      calc (3 / 2 : ℝ) * |qVal * (Pihat ^ 2 * (That * (sHat - psVal)))|
          ≤ (3 / 2 : ℝ) * ((M : ℝ) / (seedB : ℝ)) :=
            mul_le_mul_of_nonneg_left hqall (by norm_num)
        _ = (((3 * M : Int) : ℝ) / ((2 : Int) : ℝ)) / (seedB : ℝ) := by push_cast; ring
        _ ≤ ((edivHi (3 * M) 2 : Int) : ℝ) / (seedB : ℝ) := hhi
    have hdiff_q :
        |(1 / 4 : ℝ) * (qVal - pqVal) *
          (Pihat * ((2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2))| ≤
        ((edivHi (mulHi seg.dqBCert brMaxB) 4 : Int) : ℝ) / (seedB : ℝ) := by
      have h1 : |(qVal - pqVal) *
          (Pihat * ((2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2))| ≤
          ((mulHi seg.dqBCert brMaxB : Int) : ℝ) / (seedB : ℝ) := by
        rw [abs_mul]
        exact (mul_le_mul hdq hbr_poly (abs_nonneg _) (le_trans (abs_nonneg _) hdq)).trans
          (mulHi_ge _ _)
      have hrew : |(1 / 4 : ℝ) * (qVal - pqVal) *
          (Pihat * ((2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2))| =
          (1 / 4 : ℝ) * |(qVal - pqVal) *
            (Pihat * ((2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2))| := by
        have : (1 / 4 : ℝ) * (qVal - pqVal) *
            (Pihat * ((2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)) =
            (1 / 4 : ℝ) * ((qVal - pqVal) *
              (Pihat * ((2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2))) := by ring
        rw [this, abs_mul, abs_of_pos (by norm_num)]
      rw [hrew]
      have hhi := div_le_div_of_nonneg_right
        (div_le_edivHi (mulHi seg.dqBCert brMaxB) 4 (by decide)) (le_of_lt hBR)
      calc (1 / 4 : ℝ) * _ ≤ (1 / 4 : ℝ) * (((mulHi seg.dqBCert brMaxB : Int) : ℝ) / (seedB : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = (((mulHi seg.dqBCert brMaxB : Int) : ℝ) / ((4 : Int) : ℝ)) / (seedB : ℝ) := by
            push_cast; ring
        _ ≤ _ := hhi
    have hsplit0 :
        (2 / dt) * (evalIntPoly (polyDeriv seg.pW) u / (seedS : ℝ)) -
          ((1 - What) + (1 / 4 : ℝ) * qVal * Pihat *
            ((2 * sig - 3 + 6 * sHat * That) * Pihat - 4 * That ^ 2)) =
        ((2 / dt) * (evalIntPoly (polyDeriv seg.pW) u / (seedS : ℝ)) - FW_poly) -
          ((3 / 2 : ℝ) * qVal * Pihat ^ 2 * That * (sHat - psVal) +
            (1 / 4 : ℝ) * (qVal - pqVal) *
              (Pihat * ((2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2))) := by
      dsimp only [FW_poly]; ring
    rw [hsplit0]
    have ha := abs_sub ((2 / dt) * (evalIntPoly (polyDeriv seg.pW) u / (seedS : ℝ)) - FW_poly)
      ((3 / 2 : ℝ) * qVal * Pihat ^ 2 * That * (sHat - psVal) +
        (1 / 4 : ℝ) * (qVal - pqVal) *
          (Pihat * ((2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)))
    have hb := abs_add_le ((3 / 2 : ℝ) * qVal * Pihat ^ 2 * That * (sHat - psVal))
      ((1 / 4 : ℝ) * (qVal - pqVal) *
        (Pihat * ((2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)))
    dsimp only [eWB]; push_cast; rw [add_div, add_div]; linarith
  -- 2) Component 1 (`Π`) defect bound `ePiB / B`
  set innerPiS2 : List Int :=
    polyAdd [(2 * seg.sig100 - 300) * (seedS ^ 2)] (polyScale 300 seg.pspTCert)
  set fPi8S3 : List Int :=
    polyAdd (polyMul seg.pPi innerPiS2)
      (polyScale (200 * seedS) (polySub seg.pspTCert seg.pT2Cert))
  set resPiPoly : List Int :=
    polySub (polyScale (200 * tfTDen * (seedS ^ 2)) (polyDeriv seg.pPi))
      (polyScale dtNs fPi8S3)
  set ePiB : Int :=
    polyHiB 3 (100 * dtNs) resPiPoly +
      mulHi (3 * seg.pPiHiBCert + 2 * seedB) (mulHi seg.pTHiBCert seg.errSBCert)
  have hcomp1 :
      |(2 / dt) * (evalIntPoly (polyDeriv seg.pPi) u / (seedS : ℝ)) -
        ((2 * sig - 3 + 3 * sHat * That) * Pihat + 2 * sHat * That - 2 * That ^ 2)| ≤
      (ePiB : ℝ) / (seedB : ℝ) := by
    set FPi_poly : ℝ := (2 * sig - 3 + 3 * psVal * That) * Pihat + 2 * psVal * That - 2 * That ^ 2
    have hpoly1 : |(2 / dt) * (evalIntPoly (polyDeriv seg.pPi) u / (seedS : ℝ)) - FPi_poly| ≤
        ((polyHiB 3 (100 * dtNs) resPiPoly : Int) : ℝ) / (seedB : ℝ) := by
      have hid : (2 / dt) * (evalIntPoly (polyDeriv seg.pPi) u / (seedS : ℝ)) - FPi_poly =
          evalIntPoly resPiPoly u / (((seedS : ℝ) ^ 3) * ((100 * dtNs : Int) : ℝ)) := by
        dsimp only [resPiPoly, fPi8S3, innerPiS2, FPi_poly, dt, sig, Pihat, That, psVal]
        rw [hpspT, hpT2]
        simp only [evalIntPoly_polySub, evalIntPoly_polyAdd, evalIntPoly_polyMul,
          evalIntPoly_polyScale, evalIntPoly, mul_zero, add_zero]
        push_cast
        field_simp [ne_of_gt hSR, ne_of_gt hdtR, ne_of_gt hTDR]
        ring
      rw [hid, abs_div, abs_of_pos (mul_pos (pow_pos hSR 3) (by exact_mod_cast mul_pos (by decide : (0 : Int) < 100) hdt_pos))]
      exact abs_evalIntPoly_le_polyHiB hu 3 (100 * dtNs) (mul_pos (by decide) hdt_pos) resPiPoly
    have hdiff1 : |(3 * Pihat + 2) * (That * (sHat - psVal))| ≤
        ((mulHi (3 * seg.pPiHiBCert + 2 * seedB) (mulHi seg.pTHiBCert seg.errSBCert) : Int) : ℝ) /
          (seedB : ℝ) := by
      have h3Pi2 : |3 * Pihat + 2| ≤ (((3 * seg.pPiHiBCert + 2 * seedB : Int) : ℝ) / (seedB : ℝ)) := by
        have htri := abs_add_le (3 * Pihat) 2
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
        have heq_rhs : (((3 * seg.pPiHiBCert + 2 * seedB : Int) : ℝ) / (seedB : ℝ)) =
            3 * ((seg.pPiHiBCert : ℝ) / (seedB : ℝ)) + 2 := by
          push_cast; field_simp [ne_of_gt hBR]
        rw [heq_rhs]; linarith
      have hTs : |That * (sHat - psVal)| ≤ ((mulHi seg.pTHiBCert seg.errSBCert : Int) : ℝ) / (seedB : ℝ) := by
        rw [abs_mul]
        exact (mul_le_mul hTMax herrS (abs_nonneg _) (le_trans (abs_nonneg _) hTMax)).trans
          (mulHi_ge _ _)
      rw [abs_mul]
      exact (mul_le_mul h3Pi2 hTs (abs_nonneg _) (le_trans (abs_nonneg _) h3Pi2)).trans (mulHi_ge _ _)
    have hsplit1 :
        (2 / dt) * (evalIntPoly (polyDeriv seg.pPi) u / (seedS : ℝ)) -
          ((2 * sig - 3 + 3 * sHat * That) * Pihat + 2 * sHat * That - 2 * That ^ 2) =
        ((2 / dt) * (evalIntPoly (polyDeriv seg.pPi) u / (seedS : ℝ)) - FPi_poly) -
          (3 * Pihat + 2) * (That * (sHat - psVal)) := by
      dsimp only [FPi_poly]; ring
    rw [hsplit1]
    have ha := abs_sub ((2 / dt) * (evalIntPoly (polyDeriv seg.pPi) u / (seedS : ℝ)) - FPi_poly)
      ((3 * Pihat + 2) * (That * (sHat - psVal)))
    dsimp only [ePiB]; push_cast; rw [add_div]; linarith
  -- 3) Component 2 (`T`) defect bound `eTB / B`
  set innerTS2 : List Int :=
    polyAdd [(seg.sig100 - 200) * (seedS ^ 2)]
      (polyAdd (polyScale 300 seg.pspTCert) (polyScale (400 * seedS) seg.prho))
  set fT16S3 : List Int :=
    polyAdd (polyScale ((seg.sig100 - 300) * (seedS ^ 2)) seg.pT) (polyMul seg.ps innerTS2)
  set resTPoly : List Int :=
    polySub (polyScale (200 * tfTDen * (seedS ^ 2)) (polyDeriv seg.pT))
      (polyScale dtNs fT16S3)
  set sMaxB : Int := seg.sHatBCert + seg.errSBCert
  set absSigM2B : Int := edivHi (|seg.sig100 - 200| * seedB) 100
  set errRhoB : Int :=
    divHi (seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2)
      (polyLoB 1 1 seg.prho -
        5 * (seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2))
  set eTB : Int :=
    polyHiB 3 (100 * dtNs) resTPoly +
      mulHi (6 * mulHi sMaxB seg.pTHiBCert + absSigM2B + 4 * seg.rhoMaxBCert) seg.errSBCert +
      4 * mulHi sMaxB errRhoB
  have hcomp2 :
      |(2 / dt) * (evalIntPoly (polyDeriv seg.pT) u / (seedS : ℝ)) -
        ((sig - 3) * That + sHat * (3 * sHat * That + sig - 2 + 4 * rhoHat))| ≤
      (eTB : ℝ) / (seedB : ℝ) := by
    set FT_poly : ℝ := (sig - 3) * That + psVal * (3 * psVal * That + sig - 2 + 4 * prhoVal)
    have hpoly2 : |(2 / dt) * (evalIntPoly (polyDeriv seg.pT) u / (seedS : ℝ)) - FT_poly| ≤
        ((polyHiB 3 (100 * dtNs) resTPoly : Int) : ℝ) / (seedB : ℝ) := by
      have hid : (2 / dt) * (evalIntPoly (polyDeriv seg.pT) u / (seedS : ℝ)) - FT_poly =
          evalIntPoly resTPoly u / (((seedS : ℝ) ^ 3) * ((100 * dtNs : Int) : ℝ)) := by
        dsimp only [resTPoly, fT16S3, innerTS2, FT_poly, dt, sig, That, psVal, prhoVal]
        rw [hpspT]
        simp only [evalIntPoly_polySub, evalIntPoly_polyAdd, evalIntPoly_polyMul,
          evalIntPoly_polyScale, evalIntPoly, mul_zero, add_zero]
        push_cast
        field_simp [ne_of_gt hSR, ne_of_gt hdtR, ne_of_gt hTDR]
        ring
      rw [hid, abs_div, abs_of_pos (mul_pos (pow_pos hSR 3) (by exact_mod_cast mul_pos (by decide : (0 : Int) < 100) hdt_pos))]
      exact abs_evalIntPoly_le_polyHiB hu 3 (100 * dtNs) (mul_pos (by decide) hdt_pos) resTPoly
    have hsig2 : |sig - 2| ≤ (absSigM2B : ℝ) / (seedB : ℝ) := by
      have heq : |sig - 2| = ((((|seg.sig100 - 200| * seedB : Int) : ℝ) / ((100 : Int) : ℝ)) / (seedB : ℝ)) := by
        dsimp only [sig]
        have : (seg.sig100 : ℝ) / 100 - 2 = ((seg.sig100 - 200 : Int) : ℝ) / 100 := by push_cast; ring
        rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
        push_cast; field_simp [ne_of_gt hBR]
      rw [heq]
      exact div_le_div_of_nonneg_right
        (div_le_edivHi (|seg.sig100 - 200| * seedB) 100 (by decide)) (le_of_lt hBR)
    have hcoef_s : |3 * (sHat + psVal) * That + (sig - 2) + 4 * prhoVal| ≤
        (((6 * mulHi sMaxB seg.pTHiBCert + absSigM2B + 4 * seg.rhoMaxBCert : Int)) : ℝ) / (seedB : ℝ) := by
      have hsp : |sHat + psVal| ≤ 2 * ((sMaxB : ℝ) / (seedB : ℝ)) := by
        have htri := abs_add_le sHat psVal
        have hps_le : |psVal| ≤ (sMaxB : ℝ) / (seedB : ℝ) := by
          have herr_nn : 0 ≤ (seg.errSBCert : ℝ) / (seedB : ℝ) := le_trans (abs_nonneg _) herrS
          dsimp only [sMaxB]; push_cast; rw [add_div]; linarith
        linarith
      have h3spT : |3 * (sHat + psVal) * That| ≤
          6 * (((mulHi sMaxB seg.pTHiBCert : Int) : ℝ) / (seedB : ℝ)) := by
        have : 3 * (sHat + psVal) * That = 3 * ((sHat + psVal) * That) := by ring
        rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_mul]
        have hm : |(sHat + psVal)| * |That| ≤
            (2 * ((sMaxB : ℝ) / (seedB : ℝ))) * ((seg.pTHiBCert : ℝ) / (seedB : ℝ)) :=
          mul_le_mul hsp hTMax (abs_nonneg _) (le_trans (abs_nonneg _) hsp)
        have hhi := mulHi_ge sMaxB seg.pTHiBCert
        linarith
      have h1 := abs_add_le (3 * (sHat + psVal) * That + (sig - 2)) (4 * prhoVal)
      have h2 := abs_add_le (3 * (sHat + psVal) * That) (sig - 2)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
      have heq_rhs : (((6 * mulHi sMaxB seg.pTHiBCert + absSigM2B + 4 * seg.rhoMaxBCert : Int)) : ℝ) /
          (seedB : ℝ) =
          6 * (((mulHi sMaxB seg.pTHiBCert : Int) : ℝ) / (seedB : ℝ)) +
          (absSigM2B : ℝ) / (seedB : ℝ) +
          4 * ((seg.rhoMaxBCert : ℝ) / (seedB : ℝ)) := by
        push_cast; ring
      rw [heq_rhs]; linarith
    have hdiff2_a : |(3 * (sHat + psVal) * That + (sig - 2) + 4 * prhoVal) * (sHat - psVal)| ≤
        ((mulHi (6 * mulHi sMaxB seg.pTHiBCert + absSigM2B + 4 * seg.rhoMaxBCert) seg.errSBCert : Int) : ℝ) /
          (seedB : ℝ) := by
      rw [abs_mul]
      exact (mul_le_mul hcoef_s herrS (abs_nonneg _) (le_trans (abs_nonneg _) hcoef_s)).trans
        (mulHi_ge _ _)
    have hdiff2_b : |4 * sHat * (rhoHat - prhoVal)| ≤
        (4 * ((mulHi sMaxB errRhoB : Int) : ℝ)) / (seedB : ℝ) := by
      have : 4 * sHat * (rhoHat - prhoVal) = 4 * (sHat * (rhoHat - prhoVal)) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul]
      have hm : |sHat| * |rhoHat - prhoVal| ≤ ((mulHi sMaxB errRhoB : Int) : ℝ) / (seedB : ℝ) :=
        (mul_le_mul hsMax (herrRho sHat rfl) (abs_nonneg _)
          (le_trans (abs_nonneg _) hsMax)).trans (mulHi_ge sMaxB errRhoB)
      rw [mul_div_assoc]; linarith
    have hsplit2 :
        (2 / dt) * (evalIntPoly (polyDeriv seg.pT) u / (seedS : ℝ)) -
          ((sig - 3) * That + sHat * (3 * sHat * That + sig - 2 + 4 * rhoHat)) =
        ((2 / dt) * (evalIntPoly (polyDeriv seg.pT) u / (seedS : ℝ)) - FT_poly) -
          ((3 * (sHat + psVal) * That + (sig - 2) + 4 * prhoVal) * (sHat - psVal) +
            4 * sHat * (rhoHat - prhoVal)) := by
      dsimp only [FT_poly]; ring
    rw [hsplit2]
    have ha := abs_sub ((2 / dt) * (evalIntPoly (polyDeriv seg.pT) u / (seedS : ℝ)) - FT_poly)
      ((3 * (sHat + psVal) * That + (sig - 2) + 4 * prhoVal) * (sHat - psVal) +
        4 * sHat * (rhoHat - prhoVal))
    have hb := abs_add_le ((3 * (sHat + psVal) * That + (sig - 2) + 4 * prhoVal) * (sHat - psVal))
      (4 * sHat * (rhoHat - prhoVal))
    have heq_eTB : (eTB : ℝ) / (seedB : ℝ) =
        ((polyHiB 3 (100 * dtNs) resTPoly : Int) : ℝ) / (seedB : ℝ) +
        ((mulHi (6 * mulHi sMaxB seg.pTHiBCert + absSigM2B + 4 * seg.rhoMaxBCert) seg.errSBCert : Int) : ℝ) /
          (seedB : ℝ) +
        (4 * ((mulHi sMaxB errRhoB : Int) : ℝ)) / (seedB : ℝ) := by
      dsimp only [eTB]; push_cast; ring
    rw [heq_eTB]; linarith
  -- Combine via `norm_seedDVec_le_l1`
  apply (norm_seedDVec_le_l1 _).trans
  simp only [tfRawFWith, PiLp.sub_apply, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
  have heW8 : |(2 / dt) * (evalIntPoly (polyDeriv seg.pW) u / (seedS : ℝ)) -
      ((1 - What) + (1 / 4 : ℝ) * qVal * Pihat *
        ((2 * sig - 3 + 6 * sHat * That) * Pihat - 4 * That ^ 2))| / 8 ≤
      ((edivHi eWB 8 : Int) : ℝ) / (seedB : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hcomp0 (by norm_num : (0 : ℝ) ≤ 8)
    have h2 := div_le_div_of_nonneg_right (div_le_edivHi eWB 8 (by decide)) (le_of_lt hBR)
    calc _ ≤ ((eWB : ℝ) / (seedB : ℝ)) / 8 := h1
      _ = ((eWB : ℝ) / ((8 : Int) : ℝ)) / (seedB : ℝ) := by push_cast; ring
      _ ≤ _ := h2
  have heq_eps : (((edivHi eWB 8 + ePiB + 2 * eTB : Int)) : ℝ) / (seedB : ℝ) =
      ((edivHi eWB 8 : Int) : ℝ) / (seedB : ℝ) + (ePiB : ℝ) / (seedB : ℝ) +
      2 * ((eTB : ℝ) / (seedB : ℝ)) := by
    push_cast; ring
  rw [heq_eps]; linarith

private lemma inner_vec3_eq (u v : Vec3) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

private lemma norm_sq_vec3_eq (u : Vec3) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec3_eq]
  ring

private lemma hasDerivAt_rawF_along_line
    {qVal sig What Pihat That e0 e1 e2 θ : ℝ}
    (hW_pos : 0 < What + θ * (8 * e0))
    (hR_pos : 0 < seedDiscRRaw sig
      ((Real.sqrt (What + θ * (8 * e0)))⁻¹) (That + θ * (e2 / 2))) :
    let W := What + θ * (8 * e0)
    let Pi := Pihat + θ * e1
    let T := That + θ * (e2 / 2)
    let s := (Real.sqrt W)⁻¹
    let rho := Real.sqrt (seedDiscRRaw sig s T)
    HasDerivAt
      (fun x : ℝ =>
        let Wx := What + x * (8 * e0)
        let Pix := Pihat + x * e1
        let Tx := That + x * (e2 / 2)
        let sx := (Real.sqrt Wx)⁻¹
        let rhox := Real.sqrt (seedDiscRRaw sig sx Tx)
        let Fx := tfRawFWith qVal sig Wx Pix Tx sx rhox
        e0 * (Fx 0 / 8) + e1 * (Fx 1) + e2 * (2 * Fx 2))
      ((-1 - (3 / 4 : ℝ) * qVal * Pi ^ 2 * T * s ^ 3) * e0 ^ 2 +
       (2 * sig - 3 + 3 * s * T) * e1 ^ 2 +
       ((sig - 3) + 3 * s ^ 2 + s * (rho⁻¹) * (4 * T - 3 * s)) * e2 ^ 2 +
       ((1 / 8 : ℝ) * ((1 / 4 : ℝ) * qVal * (2 * (2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2)) +
         8 * (-(1 / 2 : ℝ) * s ^ 3 * T * (3 * Pi + 2))) * e0 * e1 +
       ((1 / 16 : ℝ) * ((1 / 4 : ℝ) * qVal * Pi * (6 * s * Pi - 8 * T)) +
         16 * (-(1 / 2 : ℝ) * s ^ 3 * (3 * s * T + sig - 2 + 4 * rho) +
           s * (-(3 / 2 : ℝ) * s ^ 3 * T + (3 / 2 : ℝ) * s ^ 3 * T * (rho⁻¹)))) * e0 * e2 +
       ((1 / 2 : ℝ) * (3 * s * Pi + 2 * s - 4 * T)) * e1 * e2) θ := by
  dsimp only
  set W : ℝ := What + θ * (8 * e0)
  set PiZ : ℝ := Pihat + θ * e1
  set T : ℝ := That + θ * (e2 / 2)
  set s : ℝ := (Real.sqrt W)⁻¹
  set rho : ℝ := Real.sqrt (seedDiscRRaw sig s T)
  have hsqrtW_pos : 0 < Real.sqrt W := Real.sqrt_pos.mpr hW_pos
  have hrho_pos : 0 < rho := Real.sqrt_pos.mpr hR_pos
  have hw : HasDerivAt (fun x : ℝ => What + x * (8 * e0)) (8 * e0) θ := by
    simpa using ((hasDerivAt_id θ).mul_const (8 * e0)).const_add What
  have hpi : HasDerivAt (fun x : ℝ => Pihat + x * e1) e1 θ := by
    simpa using ((hasDerivAt_id θ).mul_const e1).const_add Pihat
  have ht : HasDerivAt (fun x : ℝ => That + x * (e2 / 2)) (e2 / 2) θ := by
    simpa using ((hasDerivAt_id θ).mul_const (e2 / 2)).const_add That
  have hs : HasDerivAt (fun x : ℝ => (Real.sqrt (What + x * (8 * e0)))⁻¹)
      (-(1 / 2 : ℝ) * s ^ 3 * (8 * e0)) θ := by
    have hrt := (hw.sqrt (ne_of_gt hW_pos)).inv (ne_of_gt hsqrtW_pos)
    convert hrt using 1
    have hsq : (Real.sqrt W) ^ 2 = W := Real.sq_sqrt (le_of_lt hW_pos)
    have hpos' : 0 < Real.sqrt (What + θ * (8 * e0)) := hsqrtW_pos
    dsimp only [s, W] at hsq ⊢
    field_simp [ne_of_gt hpos']
  have hst : HasDerivAt
      (fun x : ℝ => (Real.sqrt (What + x * (8 * e0)))⁻¹ * (That + x * (e2 / 2)))
      ((-(1 / 2 : ℝ) * s ^ 3 * (8 * e0)) * T + s * (e2 / 2)) θ := by
    convert hs.mul ht using 1
  have ht2 : HasDerivAt (fun x : ℝ => (That + x * (e2 / 2)) ^ 2)
      (2 * T * (e2 / 2)) θ := by
    convert ht.pow 2 using 1
    dsimp only [T]; push_cast; ring
  have hR : HasDerivAt
      (fun x : ℝ => seedDiscRRaw sig ((Real.sqrt (What + x * (8 * e0)))⁻¹) (That + x * (e2 / 2)))
      (2 * T * (e2 / 2) + (1 / 2 : ℝ) * (-3 * (((-(1 / 2 : ℝ) * s ^ 3 * (8 * e0)) * T + s * (e2 / 2))))) θ := by
    unfold seedDiscRRaw
    have h1 := ((hasDerivAt_const θ ((3 / 2 : ℝ) - sig)).sub (hst.const_mul (3 : ℝ))).const_mul (1 / 2 : ℝ)
    convert ht2.add h1 using 1
    · funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
    · ring
  have hrho : HasDerivAt
      (fun x : ℝ => Real.sqrt (seedDiscRRaw sig ((Real.sqrt (What + x * (8 * e0)))⁻¹) (That + x * (e2 / 2))))
      ((2 * T * (e2 / 2) + (1 / 2 : ℝ) * (-3 * (((-(1 / 2 : ℝ) * s ^ 3 * (8 * e0)) * T + s * (e2 / 2))))) /
        (2 * rho)) θ := hR.sqrt (ne_of_gt hR_pos)
  have hFW : HasDerivAt
      (fun x : ℝ =>
        (1 - (What + x * (8 * e0))) + (1 / 4 : ℝ) * qVal * (Pihat + x * e1) *
          ((2 * sig - 3 + 6 * (Real.sqrt (What + x * (8 * e0)))⁻¹ * (That + x * (e2 / 2))) *
            (Pihat + x * e1) - 4 * (That + x * (e2 / 2)) ^ 2))
      (-(8 * e0) + (1 / 4 : ℝ) * qVal *
        (e1 * ((2 * sig - 3 + 6 * s * T) * PiZ - 4 * T ^ 2) +
          PiZ * (((6 * (((-(1 / 2 : ℝ) * s ^ 3 * (8 * e0)) * T + s * (e2 / 2)))) * PiZ +
            (2 * sig - 3 + 6 * s * T) * e1) - 4 * (2 * T * (e2 / 2))))) θ := by
    have h1mW := (hasDerivAt_const θ (1 : ℝ)).sub hw
    have hin := (hst.const_mul (6 : ℝ)).const_add (2 * sig - 3)
    have hbrk := (hin.mul hpi).sub (ht2.const_mul (4 : ℝ))
    have hprod := (hpi.mul hbrk).const_mul ((1 / 4 : ℝ) * qVal)
    convert h1mW.add hprod using 1
    · funext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring
    · simp only [Pi.sub_apply, Pi.mul_apply]; dsimp only [W, PiZ, T, s]; ring
  have hFPi : HasDerivAt
      (fun x : ℝ =>
        (2 * sig - 3 + 3 * (Real.sqrt (What + x * (8 * e0)))⁻¹ * (That + x * (e2 / 2))) *
          (Pihat + x * e1) + 2 * (Real.sqrt (What + x * (8 * e0)))⁻¹ * (That + x * (e2 / 2)) -
          2 * (That + x * (e2 / 2)) ^ 2)
      (((3 * (((-(1 / 2 : ℝ) * s ^ 3 * (8 * e0)) * T + s * (e2 / 2)))) * PiZ +
        (2 * sig - 3 + 3 * s * T) * e1) +
        2 * (((-(1 / 2 : ℝ) * s ^ 3 * (8 * e0)) * T + s * (e2 / 2))) -
        2 * (2 * T * (e2 / 2))) θ := by
    have hin := (hst.const_mul (3 : ℝ)).const_add (2 * sig - 3)
    have hp1 := hin.mul hpi
    have hp2 := hst.const_mul (2 : ℝ)
    have hp3 := ht2.const_mul (2 : ℝ)
    convert (hp1.add hp2).sub hp3 using 1
    · funext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring
    · dsimp only [W, PiZ, T, s]; ring
  have hFT : HasDerivAt
      (fun x : ℝ =>
        (sig - 3) * (That + x * (e2 / 2)) +
          (Real.sqrt (What + x * (8 * e0)))⁻¹ *
            (3 * (Real.sqrt (What + x * (8 * e0)))⁻¹ * (That + x * (e2 / 2)) + sig - 2 +
              4 * Real.sqrt (seedDiscRRaw sig ((Real.sqrt (What + x * (8 * e0)))⁻¹) (That + x * (e2 / 2)))))
      ((sig - 3) * (e2 / 2) +
        ((-(1 / 2 : ℝ) * s ^ 3 * (8 * e0)) * (3 * s * T + sig - 2 + 4 * rho) +
          s * (3 * (((-(1 / 2 : ℝ) * s ^ 3 * (8 * e0)) * T + s * (e2 / 2))) +
            4 * ((2 * T * (e2 / 2) +
              (1 / 2 : ℝ) * (-3 * (((-(1 / 2 : ℝ) * s ^ 3 * (8 * e0)) * T + s * (e2 / 2))))) /
              (2 * rho))))) θ := by
    have hp1 := ht.const_mul (sig - 3)
    have hin := ((hst.const_mul (3 : ℝ)).add_const (sig - 2)).add (hrho.const_mul (4 : ℝ))
    have hp2 := hs.mul hin
    convert hp1.add hp2 using 1
    · funext x; simp only [Pi.add_apply, Pi.mul_apply]; ring
    · simp only [Pi.add_apply]; dsimp only [W, PiZ, T, s, rho]; ring
  have htot := ((hFW.div_const (8 : ℝ)).const_mul e0).add
    ((hFPi.const_mul e1).add ((hFT.const_mul (2 : ℝ)).const_mul e2))
  convert htot using 1
  · funext x; simp only [tfRawFWith, Pi.add_apply, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]; ring
  · dsimp only [PiZ]; field_simp [ne_of_gt hrho_pos]; ring

private lemma quad_pert_asymm_bound
    {d00 d11 d22 d01 d02 d12 a00 a11 a22 a01 a02 a12 : ℝ}
    (h00 : |d00| ≤ a00) (h11 : |d11| ≤ a11) (h22 : |d22| ≤ a22)
    (h01 : |d01| ≤ a01) (h02 : |d02| ≤ a02) (h12 : |d12| ≤ a12)
    (e0 e1 e2 : ℝ) :
    d00 * e0 ^ 2 + d11 * e1 ^ 2 + d22 * e2 ^ 2 +
      d01 * e0 * e1 + d02 * e0 * e2 + d12 * e1 * e2 ≤
      (a00 + a11 + a22 + a01 + a02 + a12) * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) := by
  set S : ℝ := e0 ^ 2 + e1 ^ 2 + e2 ^ 2
  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
  have hp00 : d00 * e0 ^ 2 ≤ a00 * S := by
    calc d00 * e0 ^ 2 ≤ |d00| * e0 ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ a00 * S := mul_le_mul h00 (by dsimp only [S]; nlinarith [sq_nonneg e1, sq_nonneg e2])
          (sq_nonneg _) (le_trans (abs_nonneg _) h00)
  have hp11 : d11 * e1 ^ 2 ≤ a11 * S := by
    calc d11 * e1 ^ 2 ≤ |d11| * e1 ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ a11 * S := mul_le_mul h11 (by dsimp only [S]; nlinarith [sq_nonneg e0, sq_nonneg e2])
          (sq_nonneg _) (le_trans (abs_nonneg _) h11)
  have hp22 : d22 * e2 ^ 2 ≤ a22 * S := by
    calc d22 * e2 ^ 2 ≤ |d22| * e2 ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ a22 * S := mul_le_mul h22 (by dsimp only [S]; nlinarith [sq_nonneg e0, sq_nonneg e1])
          (sq_nonneg _) (le_trans (abs_nonneg _) h22)
  have he01 : |e0 * e1| ≤ S := by
    rw [abs_mul]; dsimp only [S]
    nlinarith [sq_nonneg (|e0| - |e1|), sq_abs e0, sq_abs e1, sq_nonneg e2, abs_nonneg e0, abs_nonneg e1]
  have he02 : |e0 * e2| ≤ S := by
    rw [abs_mul]; dsimp only [S]
    nlinarith [sq_nonneg (|e0| - |e2|), sq_abs e0, sq_abs e2, sq_nonneg e1, abs_nonneg e0, abs_nonneg e2]
  have he12 : |e1 * e2| ≤ S := by
    rw [abs_mul]; dsimp only [S]
    nlinarith [sq_nonneg (|e1| - |e2|), sq_abs e1, sq_abs e2, sq_nonneg e0, abs_nonneg e1, abs_nonneg e2]
  have hp01 : d01 * e0 * e1 ≤ a01 * S := by
    calc d01 * e0 * e1 ≤ |d01 * (e0 * e1)| := by
          have : d01 * e0 * e1 = d01 * (e0 * e1) := by ring
          rw [this]; exact le_abs_self _
      _ = |d01| * |e0 * e1| := abs_mul _ _
      _ ≤ a01 * S := mul_le_mul h01 he01 (abs_nonneg _) (le_trans (abs_nonneg _) h01)
  have hp02 : d02 * e0 * e2 ≤ a02 * S := by
    calc d02 * e0 * e2 ≤ |d02 * (e0 * e2)| := by
          have : d02 * e0 * e2 = d02 * (e0 * e2) := by ring
          rw [this]; exact le_abs_self _
      _ = |d02| * |e0 * e2| := abs_mul _ _
      _ ≤ a02 * S := mul_le_mul h02 he02 (abs_nonneg _) (le_trans (abs_nonneg _) h02)
  have hp12 : d12 * e1 * e2 ≤ a12 * S := by
    calc d12 * e1 * e2 ≤ |d12 * (e1 * e2)| := by
          have : d12 * e1 * e2 = d12 * (e1 * e2) := by ring
          rw [this]; exact le_abs_self _
      _ = |d12| * |e1 * e2| := abs_mul _ _
      _ ≤ a12 * S := mul_le_mul h12 he12 (abs_nonneg _) (le_trans (abs_nonneg _) h12)
  linarith

private lemma quad_pert_gershgorin_bound
    {d00 d11 d22 d01 d02 d12 a00 a11 a22 a01 a02 a12 M : ℝ}
    (h00 : |d00| ≤ a00) (h11 : |d11| ≤ a11) (h22 : |d22| ≤ a22)
    (h01 : |d01| ≤ a01) (h02 : |d02| ≤ a02) (h12 : |d12| ≤ a12)
    (hM0 : a00 + a01 + a02 ≤ M) (hM1 : a11 + a01 + a12 ≤ M) (hM2 : a22 + a02 + a12 ≤ M)
    (e0 e1 e2 : ℝ) :
    d00 * e0 ^ 2 + d11 * e1 ^ 2 + d22 * e2 ^ 2 +
      2 * d01 * e0 * e1 + 2 * d02 * e0 * e2 + 2 * d12 * e1 * e2 ≤
      M * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) := by
  have hp00 : d00 * e0 ^ 2 ≤ a00 * e0 ^ 2 :=
    (le_abs_self d00 |>.trans h00 |> fun h => mul_le_mul_of_nonneg_right h (sq_nonneg e0))
  have hp11 : d11 * e1 ^ 2 ≤ a11 * e1 ^ 2 :=
    (le_abs_self d11 |>.trans h11 |> fun h => mul_le_mul_of_nonneg_right h (sq_nonneg e1))
  have hp22 : d22 * e2 ^ 2 ≤ a22 * e2 ^ 2 :=
    (le_abs_self d22 |>.trans h22 |> fun h => mul_le_mul_of_nonneg_right h (sq_nonneg e2))
  have he01 : 2 * |e0 * e1| ≤ e0 ^ 2 + e1 ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|e0| - |e1|), sq_abs e0, sq_abs e1]
  have he02 : 2 * |e0 * e2| ≤ e0 ^ 2 + e2 ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|e0| - |e2|), sq_abs e0, sq_abs e2]
  have he12 : 2 * |e1 * e2| ≤ e1 ^ 2 + e2 ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|e1| - |e2|), sq_abs e1, sq_abs e2]
  have hp01 : 2 * d01 * e0 * e1 ≤ a01 * (e0 ^ 2 + e1 ^ 2) := by
    have h1 : 2 * d01 * e0 * e1 ≤ |d01| * (2 * |e0 * e1|) := by
      have : 2 * d01 * e0 * e1 = d01 * (2 * (e0 * e1)) := by ring
      rw [this]
      calc d01 * (2 * (e0 * e1)) ≤ |d01 * (2 * (e0 * e1))| := le_abs_self _
        _ = |d01| * (2 * |e0 * e1|) := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact h1.trans (mul_le_mul h01 he01 (by positivity) (le_trans (abs_nonneg _) h01))
  have hp02 : 2 * d02 * e0 * e2 ≤ a02 * (e0 ^ 2 + e2 ^ 2) := by
    have h1 : 2 * d02 * e0 * e2 ≤ |d02| * (2 * |e0 * e2|) := by
      have : 2 * d02 * e0 * e2 = d02 * (2 * (e0 * e2)) := by ring
      rw [this]
      calc d02 * (2 * (e0 * e2)) ≤ |d02 * (2 * (e0 * e2))| := le_abs_self _
        _ = |d02| * (2 * |e0 * e2|) := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact h1.trans (mul_le_mul h02 he02 (by positivity) (le_trans (abs_nonneg _) h02))
  have hp12 : 2 * d12 * e1 * e2 ≤ a12 * (e1 ^ 2 + e2 ^ 2) := by
    have h1 : 2 * d12 * e1 * e2 ≤ |d12| * (2 * |e1 * e2|) := by
      have : 2 * d12 * e1 * e2 = d12 * (2 * (e1 * e2)) := by ring
      rw [this]
      calc d12 * (2 * (e1 * e2)) ≤ |d12 * (2 * (e1 * e2))| := le_abs_self _
        _ = |d12| * (2 * |e1 * e2|) := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact h1.trans (mul_le_mul h12 he12 (by positivity) (le_trans (abs_nonneg _) h12))
  nlinarith [sq_nonneg e0, sq_nonneg e1, sq_nonneg e2]

/-- Componentwise integer MVT Jacobian perturbation helpers (each depth ≤ 3 so `whnf` is `O(1)`). -/
private def calcDJ00B (seg : TfSeg) (ds3B : Int) : Int :=
  let dPiB : Int := seg.rCapB
  let dTB : Int := edivHi seg.rCapB 2
  let (mPi2, dPi2) := pmulInt seg.pPiHiBCert dPiB seg.pPiHiBCert dPiB
  let (mPi2T, dPi2T) := pmulInt mPi2 dPi2 seg.pTHiBCert dTB
  let (mPi2Ts3, dPi2Ts3) := pmulInt mPi2T dPi2T seg.s3MaxBCert ds3B
  (pmulInt seg.qHatBCert seg.dqBCert (edivHi (3 * mPi2Ts3) 4) (edivHi (3 * dPi2Ts3) 4)).2

private def calcDJ01_10B (seg : TfSeg) (dsB ds3B : Int) : Int :=
  let dPiB : Int := seg.rCapB
  let dTB : Int := edivHi seg.rCapB 2
  let dsTB : Int := (pmulInt seg.sHatBCert dsB seg.pTHiBCert dTB).2
  let dT2B : Int := (pmulInt seg.pTHiBCert dTB seg.pTHiBCert dTB).2
  let abs2SigM3B : Int := edivHi (|2 * seg.sig100 - 300| * seedB) 100
  let mIn01 : Int := abs2SigM3B + 6 * mulHi seg.sHatBCert seg.pTHiBCert
  let (mT01, dT01) := pmulInt (2 * mIn01) (12 * dsTB) seg.pPiHiBCert dPiB
  let dJ01B : Int :=
    (pmulInt (edivHi seg.qHatBCert 4) (edivHi seg.dqBCert 4)
      (mT01 + 4 * mulHi seg.pTHiBCert seg.pTHiBCert) (dT01 + 4 * dT2B)).2
  let (ms3T, ds3T) := pmulInt seg.s3MaxBCert ds3B seg.pTHiBCert dTB
  let dJ10B : Int :=
    (pmulInt (edivHi ms3T 2) (edivHi ds3T 2) (3 * seg.pPiHiBCert + 2 * seedB) (3 * dPiB)).2
  edivHi dJ01B 8 + 8 * dJ10B

private def calcDJ02_20B (seg : TfSeg) (dsB ds3B drhoB driB : Int) : Int :=
  let dPiB : Int := seg.rCapB
  let dTB : Int := edivHi seg.rCapB 2
  let dsTB : Int := (pmulInt seg.sHatBCert dsB seg.pTHiBCert dTB).2
  let (msPi, dsPi) := pmulInt seg.sHatBCert dsB seg.pPiHiBCert dPiB
  let (mT02, dT02) := pmulInt seg.pPiHiBCert dPiB (6 * msPi + 8 * seg.pTHiBCert) (6 * dsPi + 8 * dTB)
  let dJ02B : Int := (pmulInt (edivHi seg.qHatBCert 4) (edivHi seg.dqBCert 4) mT02 dT02).2
  let (ms3T, ds3T) := pmulInt seg.s3MaxBCert ds3B seg.pTHiBCert dTB
  let absSigM2B : Int := edivHi (|seg.sig100 - 200| * seedB) 100
  let mBrk20 : Int := 3 * mulHi seg.sHatBCert seg.pTHiBCert + absSigM2B + 4 * seg.rhoMaxBCert
  let dJ20A : Int := (pmulInt (edivHi seg.s3MaxBCert 2) (edivHi ds3B 2) mBrk20 (3 * dsTB + 4 * drhoB)).2
  let (ms3Tri, ds3Tri) := pmulInt (edivHi (3 * ms3T) 2) (edivHi (3 * ds3T) 2) seg.riMaxBCert driB
  let dJ20B_part : Int :=
    (pmulInt seg.sHatBCert dsB (edivHi (3 * ms3T) 2 + ms3Tri) (edivHi (3 * ds3T) 2 + ds3Tri)).2
  edivHi dJ02B 16 + 16 * (dJ20A + dJ20B_part)

private def calcDJ11B (seg : TfSeg) (dsB : Int) : Int :=
  3 * (pmulInt seg.sHatBCert dsB seg.pTHiBCert (edivHi seg.rCapB 2)).2

private def calcDJ12B (seg : TfSeg) (dsB : Int) : Int :=
  edivHi (3 * (pmulInt seg.sHatBCert dsB seg.pPiHiBCert seg.rCapB).2 + 2 * dsB + 4 * edivHi seg.rCapB 2) 2

private def calcDJ22B (seg : TfSeg) (dsB driB : Int) : Int :=
  let dTB : Int := edivHi seg.rCapB 2
  let mdRdT : Int := 2 * seg.pTHiBCert + edivHi (3 * seg.sHatBCert) 2
  let ddRdT : Int := 2 * dTB + edivHi (3 * dsB) 2
  let (m22In, d22In) := pmulInt (2 * mdRdT) (2 * ddRdT) seg.riMaxBCert driB
  let ds2 : Int := (pmulInt seg.sHatBCert dsB seg.sHatBCert dsB).2
  let dJ22B_part : Int := (pmulInt seg.sHatBCert dsB m22In d22In).2
  3 * ds2 + dJ22B_part

private def calcEtaMvtB (seg : TfSeg) (dsB ds3B drhoB driB : Int) : Int :=
  calcDJ00B seg ds3B + calcDJ11B seg dsB + calcDJ22B seg dsB driB +
    calcDJ01_10B seg dsB ds3B + calcDJ02_20B seg dsB ds3B drhoB driB + calcDJ12B seg dsB

private lemma scale_seedB_edivHi {a : ℝ} {M c d : Int}
    (hc : 0 ≤ c) (hd : 0 < d) (ha : |a| ≤ (M : ℝ) / (seedB : ℝ)) :
    |((c : ℝ) / (d : ℝ)) * a| ≤ ((edivHi (c * M) d : Int) : ℝ) / (seedB : ℝ) := by
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have hcd : (0 : ℝ) ≤ (c : ℝ) / (d : ℝ) :=
    div_nonneg (by exact_mod_cast hc) (le_of_lt (by exact_mod_cast hd))
  rw [abs_mul, abs_of_nonneg hcd]
  have hhi := div_le_div_of_nonneg_right (div_le_edivHi (c * M) d hd) (le_of_lt hBR)
  calc ((c : ℝ) / (d : ℝ)) * |a|
      ≤ ((c : ℝ) / (d : ℝ)) * ((M : ℝ) / (seedB : ℝ)) := mul_le_mul_of_nonneg_left ha hcd
    _ = (((c * M : Int) : ℝ) / (d : ℝ)) / (seedB : ℝ) := by push_cast; ring
    _ ≤ ((edivHi (c * M) d : Int) : ℝ) / (seedB : ℝ) := hhi

/-- Exact polynomial symmetrized Jacobian identities at scale `256 * S^5`. -/
private lemma symm_jacobian_poly_identities
    {seg : TfSeg} (u : ℝ)
    (hcerts :
      seg.ps2Cert = polyMul seg.ps seg.ps ∧
      seg.pspTCert = polyMul seg.ps seg.pT ∧
      seg.pT2Cert = polyMul seg.pT seg.pT ∧
      seg.pPi2Cert = polyMul seg.pPi seg.pPi ∧
      seg.pspPiCert = polyMul seg.ps seg.pPi ∧
      seg.ps3pTCert = polyMul seg.ps3 seg.pT ∧
      seg.pqpPiCert = polyMul seg.pq seg.pPi ∧
      seg.pPi2ps3pTCert = polyMul seg.pPi2Cert seg.ps3pTCert ∧
      seg.psps3pTCert = polyMul seg.ps seg.ps3pTCert ∧
      seg.brkWS3Cert =
        polySub (polyMul seg.pPi (polyAdd [(2 * seg.sig100 - 300) * (seedS ^ 2)]
          (polyScale 600 seg.pspTCert))) (polyScale (400 * seedS) seg.pT2Cert))
    (hsK :
      seg.s00K_1600 =
        polySub [-(1600 * (seedS ^ 5))] (polyScale 1200 (polyMul seg.pq seg.pPi2ps3pTCert)) ∧
      seg.s01K_1600 =
        polyAdd
          (polyScale (seedS / 2) (polyMul seg.pq (polyAdd seg.brkWS3Cert (polyScale (200 * seedS) seg.pT2Cert))))
          (polyScale (-(3200 * (seedS ^ 2)))
            (polyMul seg.ps3pTCert (polyAdd (polyScale 3 seg.pPi) [2 * seedS]))) ∧
      seg.s02K_1600 =
        polyAdd
          (polyScale (25 * seedS)
            (polyMul seg.pqpPiCert (polySub (polyScale 3 seg.pspPiCert) (polyScale (4 * seedS) seg.pT))))
          (polyAdd
            (polyScale (-(64 * (seedS ^ 2)))
              (polyMul seg.ps3 (polyAdd [(seg.sig100 - 200) * (seedS ^ 2)]
                (polyAdd (polyScale 300 seg.pspTCert) (polyScale (400 * seedS) seg.prho)))))
            (polyScale (19200 * seedS) (polyMul seg.psps3pTCert (polySub seg.prhoInv [seedS])))) ∧
      seg.s22K_1600 =
        polyAdd [(16 * seg.sig100 - 4800) * (seedS ^ 5)]
          (polyScale (1600 * (seedS ^ 2))
            (polyAdd (polyScale (3 * seedS) seg.ps2Cert)
              (polyMul seg.ps
                (polyMul seg.prhoInv (polySub (polyScale 4 seg.pT) (polyScale 3 seg.ps)))))))
    (e0 e1 e2 : ℝ) :
    let sig : ℝ := (seg.sig100 : ℝ) / 100
    let Pihat : ℝ := evalIntPoly seg.pPi u / (seedS : ℝ)
    let That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
    let psVal : ℝ := evalIntPoly seg.ps u / (seedS : ℝ)
    let ps3Val : ℝ := evalIntPoly seg.ps3 u / (seedS : ℝ)
    let prhoVal : ℝ := evalIntPoly seg.prho u / (seedS : ℝ)
    let prhoInvVal : ℝ := evalIntPoly seg.prhoInv u / (seedS : ℝ)
    let pqVal : ℝ := evalIntPoly seg.pq u / (seedS : ℝ)
    let s11K : List Int :=
      polyAdd [(32 * seg.sig100 - 4800) * (seedS ^ 5)] (polyScale (4800 * (seedS ^ 3)) seg.pspTCert)
    let s12K : List Int :=
      polyScale (400 * (seedS ^ 3))
        (polySub (polyAdd (polyScale 3 seg.pspPiCert) (polyScale (2 * seedS) seg.ps))
          (polyScale (4 * seedS) seg.pT))
    (-1 - (3 / 4 : ℝ) * pqVal * Pihat ^ 2 * That * ps3Val) * e0 ^ 2 +
    (2 * sig - 3 + 3 * psVal * That) * e1 ^ 2 +
    ((sig - 3) + 3 * psVal ^ 2 + psVal * prhoInvVal * (4 * That - 3 * psVal)) * e2 ^ 2 +
    ((1 / 8 : ℝ) * ((1 / 4 : ℝ) * pqVal * (2 * (2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)) +
      8 * (-(1 / 2 : ℝ) * ps3Val * That * (3 * Pihat + 2))) * e0 * e1 +
    ((1 / 16 : ℝ) * ((1 / 4 : ℝ) * pqVal * Pihat * (6 * psVal * Pihat - 8 * That)) +
      16 * (-(1 / 2 : ℝ) * ps3Val * (3 * psVal * That + sig - 2 + 4 * prhoVal) +
        psVal * (-(3 / 2 : ℝ) * ps3Val * That + (3 / 2 : ℝ) * ps3Val * That * prhoInvVal))) * e0 * e2 +
    ((1 / 2 : ℝ) * (3 * psVal * Pihat + 2 * psVal - 4 * That)) * e1 * e2 =
    (evalIntPoly seg.s00K_1600 u / (1600 * ((seedS : ℝ) ^ 5))) * e0 ^ 2 +
    (evalIntPoly s11K u / (1600 * ((seedS : ℝ) ^ 5))) * e1 ^ 2 +
    (evalIntPoly seg.s22K_1600 u / (1600 * ((seedS : ℝ) ^ 5))) * e2 ^ 2 +
    2 * (evalIntPoly seg.s01K_1600 u / (1600 * ((seedS : ℝ) ^ 5))) * e0 * e1 +
    2 * (evalIntPoly seg.s02K_1600 u / (1600 * ((seedS : ℝ) ^ 5))) * e0 * e2 +
    2 * (evalIntPoly s12K u / (1600 * ((seedS : ℝ) ^ 5))) * e1 * e2 := by
  dsimp only
  have hSR : (seedS : ℝ) ≠ 0 := ne_of_gt seedS_pos
  rcases hcerts with ⟨hps2, hpspT, hpT2, hpPi2, hpspPi, hps3pT, hpqpPi, hpPi2ps3pT, hpsps3pT, hbrkW⟩
  rcases hsK with ⟨hs00K, hs01K, hs02K, hs22K⟩
  have hS00_eq :
      -1 - (3 / 4 : ℝ) * (evalIntPoly seg.pq u / (seedS : ℝ)) *
        (evalIntPoly seg.pPi u / (seedS : ℝ)) ^ 2 *
        (evalIntPoly seg.pT u / (seedS : ℝ)) *
        (evalIntPoly seg.ps3 u / (seedS : ℝ)) =
      evalIntPoly seg.s00K_1600 u / (1600 * ((seedS : ℝ) ^ 5)) := by
    rw [hs00K, hpPi2ps3pT, hpPi2, hps3pT]
    simp only [evalIntPoly_polySub, evalIntPoly_polyScale, evalIntPoly_polyMul, evalIntPoly, mul_zero, add_zero]
    push_cast; field_simp [hSR]; ring
  have hS11_eq :
      2 * ((seg.sig100 : ℝ) / 100) - 3 + 3 * (evalIntPoly seg.ps u / (seedS : ℝ)) *
        (evalIntPoly seg.pT u / (seedS : ℝ)) =
      evalIntPoly (polyAdd [(32 * seg.sig100 - 4800) * (seedS ^ 5)]
        (polyScale (4800 * (seedS ^ 3)) seg.pspTCert)) u / (1600 * ((seedS : ℝ) ^ 5)) := by
    rw [hpspT]
    simp only [evalIntPoly_polyAdd, evalIntPoly_polyScale, evalIntPoly_polyMul, evalIntPoly, mul_zero, add_zero]
    push_cast; field_simp [hSR]; ring
  have hS22_eq :
      ((seg.sig100 : ℝ) / 100 - 3) + 3 * (evalIntPoly seg.ps u / (seedS : ℝ)) ^ 2 +
        (evalIntPoly seg.ps u / (seedS : ℝ)) * (evalIntPoly seg.prhoInv u / (seedS : ℝ)) *
          (4 * (evalIntPoly seg.pT u / (seedS : ℝ)) - 3 * (evalIntPoly seg.ps u / (seedS : ℝ))) =
      evalIntPoly seg.s22K_1600 u / (1600 * ((seedS : ℝ) ^ 5)) := by
    rw [hs22K, hps2]
    simp only [evalIntPoly_polyAdd, evalIntPoly_polySub, evalIntPoly_polyScale, evalIntPoly_polyMul,
      evalIntPoly, mul_zero, add_zero]
    push_cast; field_simp [hSR]; ring
  have hS01_eq :
      (1 / 8 : ℝ) * ((1 / 4 : ℝ) * (evalIntPoly seg.pq u / (seedS : ℝ)) *
        (2 * (2 * ((seg.sig100 : ℝ) / 100) - 3 + 6 * (evalIntPoly seg.ps u / (seedS : ℝ)) *
          (evalIntPoly seg.pT u / (seedS : ℝ))) * (evalIntPoly seg.pPi u / (seedS : ℝ)) -
          4 * (evalIntPoly seg.pT u / (seedS : ℝ)) ^ 2)) +
        8 * (-(1 / 2 : ℝ) * (evalIntPoly seg.ps3 u / (seedS : ℝ)) *
          (evalIntPoly seg.pT u / (seedS : ℝ)) * (3 * (evalIntPoly seg.pPi u / (seedS : ℝ)) + 2)) =
      2 * (evalIntPoly seg.s01K_1600 u / (1600 * ((seedS : ℝ) ^ 5))) := by
    rw [hs01K, hbrkW, hpspT, hpT2, hps3pT]
    simp only [evalIntPoly_polyAdd, evalIntPoly_polySub, evalIntPoly_polyScale, evalIntPoly_polyMul,
      evalIntPoly, mul_zero, add_zero]
    have hS2 : (((seedS / 2 : Int)) : ℝ) = (seedS : ℝ) / 2 := by norm_num [seedS]
    push_cast; rw [hS2]; field_simp [hSR]; ring
  have hS02_eq :
      (1 / 16 : ℝ) * ((1 / 4 : ℝ) * (evalIntPoly seg.pq u / (seedS : ℝ)) *
        (evalIntPoly seg.pPi u / (seedS : ℝ)) *
        (6 * (evalIntPoly seg.ps u / (seedS : ℝ)) * (evalIntPoly seg.pPi u / (seedS : ℝ)) -
          8 * (evalIntPoly seg.pT u / (seedS : ℝ)))) +
        16 * (-(1 / 2 : ℝ) * (evalIntPoly seg.ps3 u / (seedS : ℝ)) *
          (3 * (evalIntPoly seg.ps u / (seedS : ℝ)) * (evalIntPoly seg.pT u / (seedS : ℝ)) +
            (seg.sig100 : ℝ) / 100 - 2 + 4 * (evalIntPoly seg.prho u / (seedS : ℝ))) +
          (evalIntPoly seg.ps u / (seedS : ℝ)) *
            (-(3 / 2 : ℝ) * (evalIntPoly seg.ps3 u / (seedS : ℝ)) * (evalIntPoly seg.pT u / (seedS : ℝ)) +
              (3 / 2 : ℝ) * (evalIntPoly seg.ps3 u / (seedS : ℝ)) * (evalIntPoly seg.pT u / (seedS : ℝ)) *
                (evalIntPoly seg.prhoInv u / (seedS : ℝ)))) =
      2 * (evalIntPoly seg.s02K_1600 u / (1600 * ((seedS : ℝ) ^ 5))) := by
    rw [hs02K, hpqpPi, hpspPi, hpspT, hpsps3pT, hps3pT]
    simp only [evalIntPoly_polyAdd, evalIntPoly_polySub, evalIntPoly_polyScale, evalIntPoly_polyMul,
      evalIntPoly, mul_zero, add_zero]
    push_cast; field_simp [hSR]; ring
  have hS12_eq :
      (1 / 2 : ℝ) * (3 * (evalIntPoly seg.ps u / (seedS : ℝ)) * (evalIntPoly seg.pPi u / (seedS : ℝ)) +
        2 * (evalIntPoly seg.ps u / (seedS : ℝ)) - 4 * (evalIntPoly seg.pT u / (seedS : ℝ))) =
      2 * (evalIntPoly (polyScale (400 * (seedS ^ 3))
        (polySub (polyAdd (polyScale 3 seg.pspPiCert) (polyScale (2 * seedS) seg.ps))
          (polyScale (4 * seedS) seg.pT))) u / (1600 * ((seedS : ℝ) ^ 5))) := by
    rw [hpspPi]
    simp only [evalIntPoly_polyAdd, evalIntPoly_polySub, evalIntPoly_polyScale, evalIntPoly_polyMul]
    push_cast; field_simp [hSR]; ring
  rw [hS00_eq, hS11_eq, hS22_eq, hS01_eq, hS02_eq, hS12_eq]

private lemma inv_scale_seedB_edivHi {a : ℝ} {M d : Int}
    (hd : 0 < d) (ha : |a| ≤ (M : ℝ) / (seedB : ℝ)) :
    |(1 / (d : ℝ)) * a| ≤ ((edivHi M d : Int) : ℝ) / (seedB : ℝ) := by
  simpa [one_mul] using scale_seedB_edivHi (c := 1) (d := d) (by decide) hd ha

private lemma three_halves_seedB_edivHi {a : ℝ} {M : Int}
    (ha : |a| ≤ (M : ℝ) / (seedB : ℝ)) :
    |(3 / 2 : ℝ) * a| ≤ ((edivHi (3 * M) 2 : Int) : ℝ) / (seedB : ℝ) := by
  simpa using scale_seedB_edivHi (c := 3) (d := 2) (by decide) (by decide) ha

private lemma pert_hd00
    {seg : TfSeg} {qVal pqVal Pi Pihat T That s ps3Val : ℝ} {ds3B : Int}
    (hdPi : |Pi - Pihat| ≤ (seg.rCapB : ℝ) / (seedB : ℝ))
    (hdT : |T - That| ≤ ((edivHi seg.rCapB 2 : Int) : ℝ) / (seedB : ℝ))
    (hPiMax : |Pihat| ≤ (seg.pPiHiBCert : ℝ) / (seedB : ℝ))
    (hTMax : |That| ≤ (seg.pTHiBCert : ℝ) / (seedB : ℝ))
    (hs3Max : |ps3Val| ≤ (seg.s3MaxBCert : ℝ) / (seedB : ℝ))
    (hds3 : |s ^ 3 - ps3Val| ≤ (ds3B : ℝ) / (seedB : ℝ))
    (hqHat : |pqVal| ≤ (seg.qHatBCert : ℝ) / (seedB : ℝ))
    (hdq : |qVal - pqVal| ≤ (seg.dqBCert : ℝ) / (seedB : ℝ)) :
    |(-1 - (3 / 4 : ℝ) * qVal * Pi ^ 2 * T * s ^ 3) -
      (-1 - (3 / 4 : ℝ) * pqVal * Pihat ^ 2 * That * ps3Val)| ≤
    ((calcDJ00B seg ds3B : Int) : ℝ) / (seedB : ℝ) := by
  unfold calcDJ00B
  dsimp only
  have hPi2 := pmulInt_spec hPiMax hdPi hPiMax hdPi
  have hPi2_1 : |Pihat ^ 2| ≤ ((pmulInt seg.pPiHiBCert seg.rCapB seg.pPiHiBCert seg.rCapB).1 : ℝ) / (seedB : ℝ) := by
    rw [sq]; exact hPi2.1
  have hPi2_2 : |Pi ^ 2 - Pihat ^ 2| ≤ ((pmulInt seg.pPiHiBCert seg.rCapB seg.pPiHiBCert seg.rCapB).2 : ℝ) / (seedB : ℝ) := by
    rw [sq, sq]; exact hPi2.2
  have hPi2T := pmulInt_spec hPi2_1 hPi2_2 hTMax hdT
  have hPi2Ts3 := pmulInt_spec hPi2T.1 hPi2T.2 hs3Max hds3
  have h34_1 : |(3 / 4 : ℝ) * ((Pihat ^ 2 * That) * ps3Val)| ≤
      ((edivHi (3 * (pmulInt (pmulInt (pmulInt seg.pPiHiBCert seg.rCapB seg.pPiHiBCert seg.rCapB).1
        (pmulInt seg.pPiHiBCert seg.rCapB seg.pPiHiBCert seg.rCapB).2 seg.pTHiBCert (edivHi seg.rCapB 2)).1
        (pmulInt (pmulInt seg.pPiHiBCert seg.rCapB seg.pPiHiBCert seg.rCapB).1
          (pmulInt seg.pPiHiBCert seg.rCapB seg.pPiHiBCert seg.rCapB).2 seg.pTHiBCert (edivHi seg.rCapB 2)).2
        seg.s3MaxBCert ds3B).1) 4 : Int) : ℝ) / (seedB : ℝ) := by
    simpa using scale_seedB_edivHi (c := 3) (d := 4) (by decide) (by decide) hPi2Ts3.1
  have h34_2 : |(3 / 4 : ℝ) * ((Pi ^ 2 * T) * s ^ 3) - (3 / 4 : ℝ) * ((Pihat ^ 2 * That) * ps3Val)| ≤
      ((edivHi (3 * (pmulInt (pmulInt (pmulInt seg.pPiHiBCert seg.rCapB seg.pPiHiBCert seg.rCapB).1
        (pmulInt seg.pPiHiBCert seg.rCapB seg.pPiHiBCert seg.rCapB).2 seg.pTHiBCert (edivHi seg.rCapB 2)).1
        (pmulInt (pmulInt seg.pPiHiBCert seg.rCapB seg.pPiHiBCert seg.rCapB).1
          (pmulInt seg.pPiHiBCert seg.rCapB seg.pPiHiBCert seg.rCapB).2 seg.pTHiBCert (edivHi seg.rCapB 2)).2
        seg.s3MaxBCert ds3B).2) 4 : Int) : ℝ) / (seedB : ℝ) := by
    have hsub : (3 / 4 : ℝ) * ((Pi ^ 2 * T) * s ^ 3) - (3 / 4 : ℝ) * ((Pihat ^ 2 * That) * ps3Val) =
        ((3 : ℝ) / (4 : ℝ)) * ((Pi ^ 2 * T) * s ^ 3 - (Pihat ^ 2 * That) * ps3Val) := by norm_num; ring
    rw [hsub]
    exact scale_seedB_edivHi (c := 3) (d := 4) (by decide) (by decide) hPi2Ts3.2
  have hJ00_pm := pmulInt_spec hqHat hdq h34_1 h34_2
  have hrew : (-1 - (3 / 4 : ℝ) * qVal * Pi ^ 2 * T * s ^ 3) -
      (-1 - (3 / 4 : ℝ) * pqVal * Pihat ^ 2 * That * ps3Val) =
      -(qVal * ((3 / 4 : ℝ) * ((Pi ^ 2 * T) * s ^ 3)) -
        pqVal * ((3 / 4 : ℝ) * ((Pihat ^ 2 * That) * ps3Val))) := by ring
  rw [hrew, abs_neg]
  exact hJ00_pm.2

private lemma pert_hd01
    {seg : TfSeg} {qVal pqVal Pi Pihat T That s psVal ps3Val : ℝ} {dsB ds3B : Int}
    (hdPi : |Pi - Pihat| ≤ (seg.rCapB : ℝ) / (seedB : ℝ))
    (hdT : |T - That| ≤ ((edivHi seg.rCapB 2 : Int) : ℝ) / (seedB : ℝ))
    (hPiMax : |Pihat| ≤ (seg.pPiHiBCert : ℝ) / (seedB : ℝ))
    (hTMax : |That| ≤ (seg.pTHiBCert : ℝ) / (seedB : ℝ))
    (hsHat : |psVal| ≤ (seg.sHatBCert : ℝ) / (seedB : ℝ))
    (hds : |s - psVal| ≤ (dsB : ℝ) / (seedB : ℝ))
    (hs3Max : |ps3Val| ≤ (seg.s3MaxBCert : ℝ) / (seedB : ℝ))
    (hds3 : |s ^ 3 - ps3Val| ≤ (ds3B : ℝ) / (seedB : ℝ))
    (hqHat : |pqVal| ≤ (seg.qHatBCert : ℝ) / (seedB : ℝ))
    (hdq : |qVal - pqVal| ≤ (seg.dqBCert : ℝ) / (seedB : ℝ)) :
    |((1 / 8 : ℝ) * ((1 / 4 : ℝ) * qVal * (2 * (2 * ((seg.sig100 : ℝ) / 100) - 3 + 6 * s * T) * Pi - 4 * T ^ 2)) +
       8 * (-(1 / 2 : ℝ) * s ^ 3 * T * (3 * Pi + 2))) -
     ((1 / 8 : ℝ) * ((1 / 4 : ℝ) * pqVal * (2 * (2 * ((seg.sig100 : ℝ) / 100) - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)) +
       8 * (-(1 / 2 : ℝ) * ps3Val * That * (3 * Pihat + 2)))| ≤
    ((calcDJ01_10B seg dsB ds3B : Int) : ℝ) / (seedB : ℝ) := by
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  set sig : ℝ := (seg.sig100 : ℝ) / 100
  set dTB : Int := edivHi seg.rCapB 2
  have hsT := pmulInt_spec hsHat hds hTMax hdT
  have hT2 := pmulInt_spec hTMax hdT hTMax hdT
  set dsTB : Int := (pmulInt seg.sHatBCert dsB seg.pTHiBCert dTB).2
  set dT2B : Int := (pmulInt seg.pTHiBCert dTB seg.pTHiBCert dTB).2
  have hT2_1 : |That ^ 2| ≤ ((mulHi seg.pTHiBCert seg.pTHiBCert : Int) : ℝ) / (seedB : ℝ) := by
    rw [sq]; exact hT2.1
  have hT2_2 : |T ^ 2 - That ^ 2| ≤ (dT2B : ℝ) / (seedB : ℝ) := by rw [sq, sq]; exact hT2.2
  set abs2SigM3B : Int := edivHi (|2 * seg.sig100 - 300| * seedB) 100
  set mIn01 : Int := abs2SigM3B + 6 * mulHi seg.sHatBCert seg.pTHiBCert
  have hmIn01_b : |2 * (2 * sig - 3 + 6 * psVal * That)| ≤ ((2 * mIn01 : Int) : ℝ) / (seedB : ℝ) := by
    have h2s3 : |2 * sig - 3| ≤ (abs2SigM3B : ℝ) / (seedB : ℝ) := by
      have h1 : |2 * sig - 3| = ((((|2 * seg.sig100 - 300| * seedB : Int) : ℝ) / ((100 : Int) : ℝ)) / (seedB : ℝ)) := by
        dsimp only [sig]
        have hsub : 2 * ((seg.sig100 : ℝ) / 100) - 3 = ((2 * seg.sig100 - 300 : Int) : ℝ) / 100 := by push_cast; ring
        rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
        push_cast; field_simp [ne_of_gt hBR]
      rw [h1]
      exact div_le_div_of_nonneg_right
        (div_le_edivHi (|2 * seg.sig100 - 300| * seedB) 100 (by decide)) (le_of_lt hBR)
    have h6sT : |6 * psVal * That| ≤ 6 * (((mulHi seg.sHatBCert seg.pTHiBCert : Int) : ℝ) / (seedB : ℝ)) := by
      have : 6 * psVal * That = 6 * (psVal * That) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      exact mul_le_mul_of_nonneg_left hsT.1 (by norm_num)
    have htri := abs_add_le (2 * sig - 3) (6 * psVal * That)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have heq_rhs : ((2 * mIn01 : Int) : ℝ) / (seedB : ℝ) =
        2 * ((abs2SigM3B : ℝ) / (seedB : ℝ) +
          6 * (((mulHi seg.sHatBCert seg.pTHiBCert : Int) : ℝ) / (seedB : ℝ))) := by
      dsimp only [mIn01]; push_cast; ring
    rw [heq_rhs]; linarith
  have hdIn01_b : |2 * (2 * sig - 3 + 6 * s * T) - 2 * (2 * sig - 3 + 6 * psVal * That)| ≤
      ((12 * dsTB : Int) : ℝ) / (seedB : ℝ) := by
    have : 2 * (2 * sig - 3 + 6 * s * T) - 2 * (2 * sig - 3 + 6 * psVal * That) =
        12 * (s * T - psVal * That) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12), Int.cast_mul, Int.cast_ofNat, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hsT.2 (by norm_num)
  have hT01_pm := pmulInt_spec hmIn01_b hdIn01_b hPiMax hdPi
  set mT01 : Int := (pmulInt (2 * mIn01) (12 * dsTB) seg.pPiHiBCert seg.rCapB).1
  set dT01 : Int := (pmulInt (2 * mIn01) (12 * dsTB) seg.pPiHiBCert seg.rCapB).2
  have hq4_1 : |(1 / 4 : ℝ) * pqVal| ≤ ((edivHi seg.qHatBCert 4 : Int) : ℝ) / (seedB : ℝ) := by
    simpa using inv_scale_seedB_edivHi (d := 4) (by decide) hqHat
  have hq4_2 : |(1 / 4 : ℝ) * qVal - (1 / 4 : ℝ) * pqVal| ≤ ((edivHi seg.dqBCert 4 : Int) : ℝ) / (seedB : ℝ) := by
    have : (1 / 4 : ℝ) * qVal - (1 / 4 : ℝ) * pqVal = (1 / (4 : ℝ)) * (qVal - pqVal) := by ring
    rw [this]; exact inv_scale_seedB_edivHi (d := 4) (by decide) hdq
  have hb01_1 : |2 * (2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2| ≤
      (((mT01 + 4 * mulHi seg.pTHiBCert seg.pTHiBCert : Int)) : ℝ) / (seedB : ℝ) := by
    have htri := abs_sub (2 * (2 * sig - 3 + 6 * psVal * That) * Pihat) (4 * That ^ 2)
    have h4 : |4 * That ^ 2| ≤ 4 * (((mulHi seg.pTHiBCert seg.pTHiBCert : Int) : ℝ) / (seedB : ℝ)) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact mul_le_mul_of_nonneg_left hT2_1 (by norm_num)
    have heq_rhs : (((mT01 + 4 * mulHi seg.pTHiBCert seg.pTHiBCert : Int)) : ℝ) / (seedB : ℝ) =
        (mT01 : ℝ) / (seedB : ℝ) + 4 * (((mulHi seg.pTHiBCert seg.pTHiBCert : Int) : ℝ) / (seedB : ℝ)) := by
      push_cast; ring
    rw [heq_rhs]; linarith [hT01_pm.1]
  have hb01_2 : |(2 * (2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2) -
      (2 * (2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)| ≤
      (((dT01 + 4 * dT2B : Int)) : ℝ) / (seedB : ℝ) := by
    have hrew : (2 * (2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2) -
        (2 * (2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2) =
        (2 * (2 * sig - 3 + 6 * s * T) * Pi - 2 * (2 * sig - 3 + 6 * psVal * That) * Pihat) -
          4 * (T ^ 2 - That ^ 2) := by ring
    rw [hrew]
    have htri := abs_sub (2 * (2 * sig - 3 + 6 * s * T) * Pi - 2 * (2 * sig - 3 + 6 * psVal * That) * Pihat)
      (4 * (T ^ 2 - That ^ 2))
    have h4 : |4 * (T ^ 2 - That ^ 2)| ≤ 4 * ((dT2B : ℝ) / (seedB : ℝ)) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact mul_le_mul_of_nonneg_left hT2_2 (by norm_num)
    have heq_rhs : (((dT01 + 4 * dT2B : Int)) : ℝ) / (seedB : ℝ) =
        (dT01 : ℝ) / (seedB : ℝ) + 4 * ((dT2B : ℝ) / (seedB : ℝ)) := by push_cast; ring
    rw [heq_rhs]; linarith [hT01_pm.2]
  have hJ01_pm := pmulInt_spec hq4_1 hq4_2 hb01_1 hb01_2
  set dJ01B : Int :=
    (pmulInt (edivHi seg.qHatBCert 4) (edivHi seg.dqBCert 4)
      (mT01 + 4 * mulHi seg.pTHiBCert seg.pTHiBCert) (dT01 + 4 * dT2B)).2
  have hs3T := pmulInt_spec hs3Max hds3 hTMax hdT
  set ms3T : Int := (pmulInt seg.s3MaxBCert ds3B seg.pTHiBCert dTB).1
  set ds3T : Int := (pmulInt seg.s3MaxBCert ds3B seg.pTHiBCert dTB).2
  have ha10_1 : |-(1 / 2 : ℝ) * (ps3Val * That)| ≤ ((edivHi ms3T 2 : Int) : ℝ) / (seedB : ℝ) := by
    have : -(1 / 2 : ℝ) * (ps3Val * That) = -((1 / (2 : ℝ)) * (ps3Val * That)) := by ring
    rw [this, abs_neg]; exact inv_scale_seedB_edivHi (d := 2) (by decide) hs3T.1
  have ha10_2 : |(-(1 / 2 : ℝ) * (s ^ 3 * T)) - (-(1 / 2 : ℝ) * (ps3Val * That))| ≤
      ((edivHi ds3T 2 : Int) : ℝ) / (seedB : ℝ) := by
    have : (-(1 / 2 : ℝ) * (s ^ 3 * T)) - (-(1 / 2 : ℝ) * (ps3Val * That)) =
        -((1 / (2 : ℝ)) * (s ^ 3 * T - ps3Val * That)) := by ring
    rw [this, abs_neg]; exact inv_scale_seedB_edivHi (d := 2) (by decide) hs3T.2
  have hb10_1 : |3 * Pihat + 2| ≤ (((3 * seg.pPiHiBCert + 2 * seedB : Int)) : ℝ) / (seedB : ℝ) := by
    have htri := abs_add_le (3 * Pihat) 2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    have heq_rhs : (((3 * seg.pPiHiBCert + 2 * seedB : Int)) : ℝ) / (seedB : ℝ) =
        3 * ((seg.pPiHiBCert : ℝ) / (seedB : ℝ)) + 2 := by
      push_cast; field_simp [ne_of_gt hBR]
    rw [heq_rhs]; linarith
  have hb10_2 : |(3 * Pi + 2) - (3 * Pihat + 2)| ≤ (((3 * seg.rCapB : Int)) : ℝ) / (seedB : ℝ) := by
    have : (3 * Pi + 2) - (3 * Pihat + 2) = 3 * (Pi - Pihat) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), Int.cast_mul, Int.cast_ofNat, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hdPi (by norm_num)
  have hJ10_pm := pmulInt_spec ha10_1 ha10_2 hb10_1 hb10_2
  set dJ10B : Int :=
    (pmulInt (edivHi ms3T 2) (edivHi ds3T 2) (3 * seg.pPiHiBCert + 2 * seedB) (3 * seg.rCapB)).2
  have hrew :
    ((1 / 8 : ℝ) * ((1 / 4 : ℝ) * qVal * (2 * (2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2)) +
       8 * (-(1 / 2 : ℝ) * s ^ 3 * T * (3 * Pi + 2))) -
     ((1 / 8 : ℝ) * ((1 / 4 : ℝ) * pqVal * (2 * (2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)) +
       8 * (-(1 / 2 : ℝ) * ps3Val * That * (3 * Pihat + 2))) =
    (1 / (8 : ℝ)) * (((1 / 4 : ℝ) * qVal) * (2 * (2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2) -
      ((1 / 4 : ℝ) * pqVal) * (2 * (2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)) +
    8 * ((-(1 / 2 : ℝ) * (s ^ 3 * T)) * (3 * Pi + 2) -
      (-(1 / 2 : ℝ) * (ps3Val * That)) * (3 * Pihat + 2)) := by ring
  change |((1 / 8 : ℝ) * ((1 / 4 : ℝ) * qVal * (2 * (2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2)) +
       8 * (-(1 / 2 : ℝ) * s ^ 3 * T * (3 * Pi + 2))) -
     ((1 / 8 : ℝ) * ((1 / 4 : ℝ) * pqVal * (2 * (2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)) +
       8 * (-(1 / 2 : ℝ) * ps3Val * That * (3 * Pihat + 2)))| ≤
    (((edivHi dJ01B 8 + 8 * dJ10B : Int)) : ℝ) / (seedB : ℝ)
  rw [hrew]
  have h1 := abs_add_le
    ((1 / (8 : ℝ)) * (((1 / 4 : ℝ) * qVal) * (2 * (2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2) -
      ((1 / 4 : ℝ) * pqVal) * (2 * (2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)))
    (8 * ((-(1 / 2 : ℝ) * (s ^ 3 * T)) * (3 * Pi + 2) -
      (-(1 / 2 : ℝ) * (ps3Val * That)) * (3 * Pihat + 2)))
  have hpart1 := inv_scale_seedB_edivHi (d := 8) (by decide) hJ01_pm.2
  rw [abs_mul 8 _, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h1
  have heq_rhs : (((edivHi dJ01B 8 + 8 * dJ10B : Int)) : ℝ) / (seedB : ℝ) =
      ((edivHi dJ01B 8 : Int) : ℝ) / (seedB : ℝ) + 8 * ((dJ10B : ℝ) / (seedB : ℝ)) := by
    push_cast; ring
  rw [heq_rhs]; linarith [hJ10_pm.2]

private lemma pert_hd02
    {seg : TfSeg} {qVal pqVal Pi Pihat T That s psVal ps3Val rho prhoVal prhoInvVal : ℝ}
    {dsB ds3B drhoB driB : Int}
    (hdPi : |Pi - Pihat| ≤ (seg.rCapB : ℝ) / (seedB : ℝ))
    (hdT : |T - That| ≤ ((edivHi seg.rCapB 2 : Int) : ℝ) / (seedB : ℝ))
    (hPiMax : |Pihat| ≤ (seg.pPiHiBCert : ℝ) / (seedB : ℝ))
    (hTMax : |That| ≤ (seg.pTHiBCert : ℝ) / (seedB : ℝ))
    (hsHat : |psVal| ≤ (seg.sHatBCert : ℝ) / (seedB : ℝ))
    (hds : |s - psVal| ≤ (dsB : ℝ) / (seedB : ℝ))
    (hs3Max : |ps3Val| ≤ (seg.s3MaxBCert : ℝ) / (seedB : ℝ))
    (hds3 : |s ^ 3 - ps3Val| ≤ (ds3B : ℝ) / (seedB : ℝ))
    (hqHat : |pqVal| ≤ (seg.qHatBCert : ℝ) / (seedB : ℝ))
    (hdq : |qVal - pqVal| ≤ (seg.dqBCert : ℝ) / (seedB : ℝ))
    (hrhoMax : |prhoVal| ≤ (seg.rhoMaxBCert : ℝ) / (seedB : ℝ))
    (hdrho : |rho - prhoVal| ≤ (drhoB : ℝ) / (seedB : ℝ))
    (hriMax : |prhoInvVal| ≤ (seg.riMaxBCert : ℝ) / (seedB : ℝ))
    (hdri : |rho⁻¹ - prhoInvVal| ≤ (driB : ℝ) / (seedB : ℝ)) :
    |((1 / 16 : ℝ) * ((1 / 4 : ℝ) * qVal * Pi * (6 * s * Pi - 8 * T)) +
       16 * (-(1 / 2 : ℝ) * s ^ 3 * (3 * s * T + (seg.sig100 : ℝ) / 100 - 2 + 4 * rho) +
         s * (-(3 / 2 : ℝ) * s ^ 3 * T + (3 / 2 : ℝ) * s ^ 3 * T * (rho⁻¹)))) -
     ((1 / 16 : ℝ) * ((1 / 4 : ℝ) * pqVal * Pihat * (6 * psVal * Pihat - 8 * That)) +
       16 * (-(1 / 2 : ℝ) * ps3Val * (3 * psVal * That + (seg.sig100 : ℝ) / 100 - 2 + 4 * prhoVal) +
         psVal * (-(3 / 2 : ℝ) * ps3Val * That + (3 / 2 : ℝ) * ps3Val * That * prhoInvVal)))| ≤
    ((calcDJ02_20B seg dsB ds3B drhoB driB : Int) : ℝ) / (seedB : ℝ) := by
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  set sig : ℝ := (seg.sig100 : ℝ) / 100
  set dTB : Int := edivHi seg.rCapB 2
  have hsT := pmulInt_spec hsHat hds hTMax hdT
  set dsTB : Int := (pmulInt seg.sHatBCert dsB seg.pTHiBCert dTB).2
  have hsPi := pmulInt_spec hsHat hds hPiMax hdPi
  set msPi : Int := (pmulInt seg.sHatBCert dsB seg.pPiHiBCert seg.rCapB).1
  set dsPi : Int := (pmulInt seg.sHatBCert dsB seg.pPiHiBCert seg.rCapB).2
  have hb02_1 : |6 * (psVal * Pihat) - 8 * That| ≤ (((6 * msPi + 8 * seg.pTHiBCert : Int)) : ℝ) / (seedB : ℝ) := by
    have htri := abs_sub (6 * (psVal * Pihat)) (8 * That)
    rw [abs_mul 6 _, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_mul 8 _, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at htri
    have heq_rhs : (((6 * msPi + 8 * seg.pTHiBCert : Int)) : ℝ) / (seedB : ℝ) =
        6 * ((msPi : ℝ) / (seedB : ℝ)) + 8 * ((seg.pTHiBCert : ℝ) / (seedB : ℝ)) := by push_cast; ring
    rw [heq_rhs]; linarith [hsPi.1]
  have hb02_2 : |(6 * (s * Pi) - 8 * T) - (6 * (psVal * Pihat) - 8 * That)| ≤
      (((6 * dsPi + 8 * dTB : Int)) : ℝ) / (seedB : ℝ) := by
    have hrew : (6 * (s * Pi) - 8 * T) - (6 * (psVal * Pihat) - 8 * That) =
        6 * (s * Pi - psVal * Pihat) - 8 * (T - That) := by ring
    rw [hrew]
    have htri := abs_sub (6 * (s * Pi - psVal * Pihat)) (8 * (T - That))
    rw [abs_mul 6 _, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_mul 8 _, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at htri
    have heq_rhs : (((6 * dsPi + 8 * dTB : Int)) : ℝ) / (seedB : ℝ) =
        6 * ((dsPi : ℝ) / (seedB : ℝ)) + 8 * ((dTB : ℝ) / (seedB : ℝ)) := by push_cast; ring
    rw [heq_rhs]; linarith [hsPi.2]
  have hT02_pm := pmulInt_spec hPiMax hdPi hb02_1 hb02_2
  set mT02 : Int := (pmulInt seg.pPiHiBCert seg.rCapB (6 * msPi + 8 * seg.pTHiBCert) (6 * dsPi + 8 * dTB)).1
  set dT02 : Int := (pmulInt seg.pPiHiBCert seg.rCapB (6 * msPi + 8 * seg.pTHiBCert) (6 * dsPi + 8 * dTB)).2
  have hq4_1 : |(1 / 4 : ℝ) * pqVal| ≤ ((edivHi seg.qHatBCert 4 : Int) : ℝ) / (seedB : ℝ) := by
    simpa using inv_scale_seedB_edivHi (d := 4) (by decide) hqHat
  have hq4_2 : |(1 / 4 : ℝ) * qVal - (1 / 4 : ℝ) * pqVal| ≤ ((edivHi seg.dqBCert 4 : Int) : ℝ) / (seedB : ℝ) := by
    have : (1 / 4 : ℝ) * qVal - (1 / 4 : ℝ) * pqVal = (1 / (4 : ℝ)) * (qVal - pqVal) := by ring
    rw [this]; exact inv_scale_seedB_edivHi (d := 4) (by decide) hdq
  have hJ02_pm := pmulInt_spec hq4_1 hq4_2 hT02_pm.1 hT02_pm.2
  set dJ02B : Int := (pmulInt (edivHi seg.qHatBCert 4) (edivHi seg.dqBCert 4) mT02 dT02).2
  have hs3T := pmulInt_spec hs3Max hds3 hTMax hdT
  set ms3T : Int := (pmulInt seg.s3MaxBCert ds3B seg.pTHiBCert dTB).1
  set ds3T : Int := (pmulInt seg.s3MaxBCert ds3B seg.pTHiBCert dTB).2
  set absSigM2B : Int := edivHi (|seg.sig100 - 200| * seedB) 100
  set mBrk20 : Int := 3 * mulHi seg.sHatBCert seg.pTHiBCert + absSigM2B + 4 * seg.rhoMaxBCert
  have ha20A_1 : |-(1 / 2 : ℝ) * ps3Val| ≤ ((edivHi seg.s3MaxBCert 2 : Int) : ℝ) / (seedB : ℝ) := by
    have : -(1 / 2 : ℝ) * ps3Val = -((1 / (2 : ℝ)) * ps3Val) := by ring
    rw [this, abs_neg]; exact inv_scale_seedB_edivHi (d := 2) (by decide) hs3Max
  have ha20A_2 : |-(1 / 2 : ℝ) * s ^ 3 - (-(1 / 2 : ℝ) * ps3Val)| ≤ ((edivHi ds3B 2 : Int) : ℝ) / (seedB : ℝ) := by
    have : -(1 / 2 : ℝ) * s ^ 3 - (-(1 / 2 : ℝ) * ps3Val) = -((1 / (2 : ℝ)) * (s ^ 3 - ps3Val)) := by ring
    rw [this, abs_neg]; exact inv_scale_seedB_edivHi (d := 2) (by decide) hds3
  have hb20A_1 : |3 * psVal * That + (sig - 2) + 4 * prhoVal| ≤ (mBrk20 : ℝ) / (seedB : ℝ) := by
    have hsig2 : |sig - 2| ≤ (absSigM2B : ℝ) / (seedB : ℝ) := by
      have h1 : |sig - 2| = ((((|seg.sig100 - 200| * seedB : Int) : ℝ) / ((100 : Int) : ℝ)) / (seedB : ℝ)) := by
        dsimp only [sig]
        have hsub : (seg.sig100 : ℝ) / 100 - 2 = ((seg.sig100 - 200 : Int) : ℝ) / 100 := by push_cast; ring
        rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
        push_cast; field_simp [ne_of_gt hBR]
      rw [h1]
      exact div_le_div_of_nonneg_right
        (div_le_edivHi (|seg.sig100 - 200| * seedB) 100 (by decide)) (le_of_lt hBR)
    have h1 := abs_add_le (3 * psVal * That + (sig - 2)) (4 * prhoVal)
    have h2 := abs_add_le (3 * psVal * That) (sig - 2)
    have h3 : |3 * psVal * That| ≤ 3 * (((mulHi seg.sHatBCert seg.pTHiBCert : Int) : ℝ) / (seedB : ℝ)) := by
      have : 3 * psVal * That = 3 * (psVal * That) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      exact mul_le_mul_of_nonneg_left hsT.1 (by norm_num)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
    have heq_rhs : (mBrk20 : ℝ) / (seedB : ℝ) =
        3 * (((mulHi seg.sHatBCert seg.pTHiBCert : Int) : ℝ) / (seedB : ℝ)) +
        (absSigM2B : ℝ) / (seedB : ℝ) +
        4 * ((seg.rhoMaxBCert : ℝ) / (seedB : ℝ)) := by dsimp only [mBrk20]; push_cast; ring
    rw [heq_rhs]; linarith
  have hb20A_2 : |(3 * s * T + (sig - 2) + 4 * rho) - (3 * psVal * That + (sig - 2) + 4 * prhoVal)| ≤
      (((3 * dsTB + 4 * drhoB : Int)) : ℝ) / (seedB : ℝ) := by
    have hrew : (3 * s * T + (sig - 2) + 4 * rho) - (3 * psVal * That + (sig - 2) + 4 * prhoVal) =
        3 * (s * T - psVal * That) + 4 * (rho - prhoVal) := by ring
    rw [hrew]
    have h1 := abs_add_le (3 * (s * T - psVal * That)) (4 * (rho - prhoVal))
    rw [abs_mul 3 _, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_mul 4 _, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
    have heq_rhs : (((3 * dsTB + 4 * drhoB : Int)) : ℝ) / (seedB : ℝ) =
        3 * ((dsTB : ℝ) / (seedB : ℝ)) + 4 * ((drhoB : ℝ) / (seedB : ℝ)) := by push_cast; ring
    rw [heq_rhs]; linarith [hsT.2]
  have hJ20A_pm := pmulInt_spec ha20A_1 ha20A_2 hb20A_1 hb20A_2
  set dJ20A : Int := (pmulInt (edivHi seg.s3MaxBCert 2) (edivHi ds3B 2) mBrk20 (3 * dsTB + 4 * drhoB)).2
  have h32_s3T1 : |(3 / 2 : ℝ) * (ps3Val * That)| ≤ ((edivHi (3 * ms3T) 2 : Int) : ℝ) / (seedB : ℝ) := by
    exact three_halves_seedB_edivHi hs3T.1
  have h32_s3T2 : |(3 / 2 : ℝ) * (s ^ 3 * T) - (3 / 2 : ℝ) * (ps3Val * That)| ≤
      ((edivHi (3 * ds3T) 2 : Int) : ℝ) / (seedB : ℝ) := by
    have : (3 / 2 : ℝ) * (s ^ 3 * T) - (3 / 2 : ℝ) * (ps3Val * That) =
        (3 / 2 : ℝ) * (s ^ 3 * T - ps3Val * That) := by ring
    rw [this]; exact three_halves_seedB_edivHi hs3T.2
  have hs3Tri_pm := pmulInt_spec h32_s3T1 h32_s3T2 hriMax hdri
  set ms3Tri : Int := (pmulInt (edivHi (3 * ms3T) 2) (edivHi (3 * ds3T) 2) seg.riMaxBCert driB).1
  set ds3Tri : Int := (pmulInt (edivHi (3 * ms3T) 2) (edivHi (3 * ds3T) 2) seg.riMaxBCert driB).2
  have hb20B_1 : |-(3 / 2 : ℝ) * (ps3Val * That) + ((3 / 2 : ℝ) * (ps3Val * That)) * prhoInvVal| ≤
      (((edivHi (3 * ms3T) 2 + ms3Tri : Int)) : ℝ) / (seedB : ℝ) := by
    have h1 := abs_add_le (-(3 / 2 : ℝ) * (ps3Val * That)) (((3 / 2 : ℝ) * (ps3Val * That)) * prhoInvVal)
    have hneg : |-(3 / 2 : ℝ) * (ps3Val * That)| ≤ ((edivHi (3 * ms3T) 2 : Int) : ℝ) / (seedB : ℝ) := by
      have : -(3 / 2 : ℝ) * (ps3Val * That) = -((3 / 2 : ℝ) * (ps3Val * That)) := by ring
      rw [this, abs_neg]; exact h32_s3T1
    push_cast; rw [add_div]; linarith [hs3Tri_pm.1]
  have hb20B_2 : |(-(3 / 2 : ℝ) * (s ^ 3 * T) + ((3 / 2 : ℝ) * (s ^ 3 * T)) * (rho⁻¹)) -
      (-(3 / 2 : ℝ) * (ps3Val * That) + ((3 / 2 : ℝ) * (ps3Val * That)) * prhoInvVal)| ≤
      (((edivHi (3 * ds3T) 2 + ds3Tri : Int)) : ℝ) / (seedB : ℝ) := by
    have hrew : (-(3 / 2 : ℝ) * (s ^ 3 * T) + ((3 / 2 : ℝ) * (s ^ 3 * T)) * (rho⁻¹)) -
        (-(3 / 2 : ℝ) * (ps3Val * That) + ((3 / 2 : ℝ) * (ps3Val * That)) * prhoInvVal) =
        -(((3 / 2 : ℝ) * (s ^ 3 * T) - (3 / 2 : ℝ) * (ps3Val * That))) +
          (((3 / 2 : ℝ) * (s ^ 3 * T)) * (rho⁻¹) - ((3 / 2 : ℝ) * (ps3Val * That)) * prhoInvVal) := by ring
    rw [hrew]
    have h1 := abs_add_le (-(((3 / 2 : ℝ) * (s ^ 3 * T) - (3 / 2 : ℝ) * (ps3Val * That))))
      ((((3 / 2 : ℝ) * (s ^ 3 * T)) * (rho⁻¹) - ((3 / 2 : ℝ) * (ps3Val * That)) * prhoInvVal))
    rw [abs_neg] at h1
    push_cast; rw [add_div]; linarith [h32_s3T2, hs3Tri_pm.2]
  have hJ20B_pm := pmulInt_spec hsHat hds hb20B_1 hb20B_2
  set dJ20B_part : Int :=
    (pmulInt seg.sHatBCert dsB (edivHi (3 * ms3T) 2 + ms3Tri) (edivHi (3 * ds3T) 2 + ds3Tri)).2
  have hrew :
    ((1 / 16 : ℝ) * ((1 / 4 : ℝ) * qVal * Pi * (6 * s * Pi - 8 * T)) +
       16 * (-(1 / 2 : ℝ) * s ^ 3 * (3 * s * T + sig - 2 + 4 * rho) +
         s * (-(3 / 2 : ℝ) * s ^ 3 * T + (3 / 2 : ℝ) * s ^ 3 * T * (rho⁻¹)))) -
     ((1 / 16 : ℝ) * ((1 / 4 : ℝ) * pqVal * Pihat * (6 * psVal * Pihat - 8 * That)) +
       16 * (-(1 / 2 : ℝ) * ps3Val * (3 * psVal * That + sig - 2 + 4 * prhoVal) +
         psVal * (-(3 / 2 : ℝ) * ps3Val * That + (3 / 2 : ℝ) * ps3Val * That * prhoInvVal))) =
    (1 / (16 : ℝ)) * (((1 / 4 : ℝ) * qVal) * (Pi * (6 * (s * Pi) - 8 * T)) -
      ((1 / 4 : ℝ) * pqVal) * (Pihat * (6 * (psVal * Pihat) - 8 * That))) +
    16 * (((-(1 / 2 : ℝ) * s ^ 3) * (3 * s * T + (sig - 2) + 4 * rho) -
            (-(1 / 2 : ℝ) * ps3Val) * (3 * psVal * That + (sig - 2) + 4 * prhoVal)) +
          (s * (-(3 / 2 : ℝ) * (s ^ 3 * T) + ((3 / 2 : ℝ) * (s ^ 3 * T)) * (rho⁻¹)) -
            psVal * (-(3 / 2 : ℝ) * (ps3Val * That) + ((3 / 2 : ℝ) * (ps3Val * That)) * prhoInvVal))) := by ring
  change |((1 / 16 : ℝ) * ((1 / 4 : ℝ) * qVal * Pi * (6 * s * Pi - 8 * T)) +
       16 * (-(1 / 2 : ℝ) * s ^ 3 * (3 * s * T + sig - 2 + 4 * rho) +
         s * (-(3 / 2 : ℝ) * s ^ 3 * T + (3 / 2 : ℝ) * s ^ 3 * T * (rho⁻¹)))) -
     ((1 / 16 : ℝ) * ((1 / 4 : ℝ) * pqVal * Pihat * (6 * psVal * Pihat - 8 * That)) +
       16 * (-(1 / 2 : ℝ) * ps3Val * (3 * psVal * That + sig - 2 + 4 * prhoVal) +
         psVal * (-(3 / 2 : ℝ) * ps3Val * That + (3 / 2 : ℝ) * ps3Val * That * prhoInvVal)))| ≤
    (((edivHi dJ02B 16 + 16 * (dJ20A + dJ20B_part) : Int)) : ℝ) / (seedB : ℝ)
  rw [hrew]
  have h1 := abs_add_le
    ((1 / (16 : ℝ)) * (((1 / 4 : ℝ) * qVal) * (Pi * (6 * (s * Pi) - 8 * T)) -
      ((1 / 4 : ℝ) * pqVal) * (Pihat * (6 * (psVal * Pihat) - 8 * That))))
    (16 * (((-(1 / 2 : ℝ) * s ^ 3) * (3 * s * T + (sig - 2) + 4 * rho) -
            (-(1 / 2 : ℝ) * ps3Val) * (3 * psVal * That + (sig - 2) + 4 * prhoVal)) +
          (s * (-(3 / 2 : ℝ) * (s ^ 3 * T) + ((3 / 2 : ℝ) * (s ^ 3 * T)) * (rho⁻¹)) -
            psVal * (-(3 / 2 : ℝ) * (ps3Val * That) + ((3 / 2 : ℝ) * (ps3Val * That)) * prhoInvVal))))
  have h2 := abs_add_le
    ((-(1 / 2 : ℝ) * s ^ 3) * (3 * s * T + (sig - 2) + 4 * rho) -
      (-(1 / 2 : ℝ) * ps3Val) * (3 * psVal * That + (sig - 2) + 4 * prhoVal))
    (s * (-(3 / 2 : ℝ) * (s ^ 3 * T) + ((3 / 2 : ℝ) * (s ^ 3 * T)) * (rho⁻¹)) -
      psVal * (-(3 / 2 : ℝ) * (ps3Val * That) + ((3 / 2 : ℝ) * (ps3Val * That)) * prhoInvVal))
  have hpart1 := inv_scale_seedB_edivHi (d := 16) (by decide) hJ02_pm.2
  rw [abs_mul 16 _, abs_of_pos (by norm_num : (0 : ℝ) < 16)] at h1
  have heq_rhs : (((edivHi dJ02B 16 + 16 * (dJ20A + dJ20B_part) : Int)) : ℝ) / (seedB : ℝ) =
      ((edivHi dJ02B 16 : Int) : ℝ) / (seedB : ℝ) +
      16 * ((dJ20A : ℝ) / (seedB : ℝ) + (dJ20B_part : ℝ) / (seedB : ℝ)) := by
    push_cast; ring
  rw [heq_rhs]; linarith [hJ20A_pm.2, hJ20B_pm.2]

private lemma pert_hd11_12_22
    {seg : TfSeg} {Pi Pihat T That s psVal rho prhoInvVal : ℝ} {dsB driB : Int}
    (hdPi : |Pi - Pihat| ≤ (seg.rCapB : ℝ) / (seedB : ℝ))
    (hdT : |T - That| ≤ ((edivHi seg.rCapB 2 : Int) : ℝ) / (seedB : ℝ))
    (hPiMax : |Pihat| ≤ (seg.pPiHiBCert : ℝ) / (seedB : ℝ))
    (hTMax : |That| ≤ (seg.pTHiBCert : ℝ) / (seedB : ℝ))
    (hsHat : |psVal| ≤ (seg.sHatBCert : ℝ) / (seedB : ℝ))
    (hds : |s - psVal| ≤ (dsB : ℝ) / (seedB : ℝ))
    (hriMax : |prhoInvVal| ≤ (seg.riMaxBCert : ℝ) / (seedB : ℝ))
    (hdri : |rho⁻¹ - prhoInvVal| ≤ (driB : ℝ) / (seedB : ℝ)) :
    |(2 * ((seg.sig100 : ℝ) / 100) - 3 + 3 * s * T) -
      (2 * ((seg.sig100 : ℝ) / 100) - 3 + 3 * psVal * That)| ≤
      ((calcDJ11B seg dsB : Int) : ℝ) / (seedB : ℝ) ∧
    |((1 / 2 : ℝ) * (3 * s * Pi + 2 * s - 4 * T)) -
      ((1 / 2 : ℝ) * (3 * psVal * Pihat + 2 * psVal - 4 * That))| ≤
      ((calcDJ12B seg dsB : Int) : ℝ) / (seedB : ℝ) ∧
    |(((seg.sig100 : ℝ) / 100 - 3) + 3 * s ^ 2 + s * (rho⁻¹) * (4 * T - 3 * s)) -
      (((seg.sig100 : ℝ) / 100 - 3) + 3 * psVal ^ 2 + psVal * prhoInvVal * (4 * That - 3 * psVal))| ≤
      ((calcDJ22B seg dsB driB : Int) : ℝ) / (seedB : ℝ) := by
  set dTB : Int := edivHi seg.rCapB 2
  have hsT := pmulInt_spec hsHat hds hTMax hdT
  have hsPi := pmulInt_spec hsHat hds hPiMax hdPi
  refine ⟨?_, ?_, ?_⟩
  · unfold calcDJ11B
    have : (2 * ((seg.sig100 : ℝ) / 100) - 3 + 3 * s * T) -
        (2 * ((seg.sig100 : ℝ) / 100) - 3 + 3 * psVal * That) =
        3 * (s * T - psVal * That) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), Int.cast_mul, Int.cast_ofNat, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hsT.2 (by norm_num)
  · unfold calcDJ12B
    have hraw : |(3 * s * Pi + 2 * s - 4 * T) - (3 * psVal * Pihat + 2 * psVal - 4 * That)| ≤
        (((3 * (pmulInt seg.sHatBCert dsB seg.pPiHiBCert seg.rCapB).2 + 2 * dsB + 4 * dTB : Int)) : ℝ) /
          (seedB : ℝ) := by
      have hrew : (3 * s * Pi + 2 * s - 4 * T) - (3 * psVal * Pihat + 2 * psVal - 4 * That) =
          (3 * (s * Pi - psVal * Pihat) + 2 * (s - psVal)) - 4 * (T - That) := by ring
      rw [hrew]
      have h1 := abs_sub (3 * (s * Pi - psVal * Pihat) + 2 * (s - psVal)) (4 * (T - That))
      have h2 := abs_add_le (3 * (s * Pi - psVal * Pihat)) (2 * (s - psVal))
      rw [abs_mul 4 _, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
      rw [abs_mul 3 _, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_mul 2 _, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
      push_cast; simp only [add_div, mul_div_assoc]; linarith [hsPi.2]
    have hsub : ((1 / 2 : ℝ) * (3 * s * Pi + 2 * s - 4 * T)) -
        ((1 / 2 : ℝ) * (3 * psVal * Pihat + 2 * psVal - 4 * That)) =
        (1 / (2 : ℝ)) * ((3 * s * Pi + 2 * s - 4 * T) - (3 * psVal * Pihat + 2 * psVal - 4 * That)) := by ring
    rw [hsub]
    exact inv_scale_seedB_edivHi (d := 2) (by decide) hraw
  · unfold calcDJ22B
    dsimp only
    set mdRdT : Int := 2 * seg.pTHiBCert + edivHi (3 * seg.sHatBCert) 2
    set ddRdT : Int := 2 * dTB + edivHi (3 * dsB) 2
    have h32p := three_halves_seedB_edivHi hsHat
    have h32d := three_halves_seedB_edivHi hds
    have ha22_1 : |4 * That - 3 * psVal| ≤ ((2 * mdRdT : Int) : ℝ) / (seedB : ℝ) := by
      have : 4 * That - 3 * psVal = 2 * (2 * That - (3 / 2 : ℝ) * psVal) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 := abs_sub (2 * That) ((3 / 2 : ℝ) * psVal)
      rw [abs_mul 2 _, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      have heq_rhs : ((2 * mdRdT : Int) : ℝ) / (seedB : ℝ) =
          2 * (2 * ((seg.pTHiBCert : ℝ) / (seedB : ℝ)) + ((edivHi (3 * seg.sHatBCert) 2 : Int) : ℝ) / (seedB : ℝ)) := by
        dsimp only [mdRdT]; push_cast; ring
      rw [heq_rhs]; linarith
    have ha22_2 : |(4 * T - 3 * s) - (4 * That - 3 * psVal)| ≤ ((2 * ddRdT : Int) : ℝ) / (seedB : ℝ) := by
      have : (4 * T - 3 * s) - (4 * That - 3 * psVal) =
          2 * (2 * (T - That) - (3 / 2 : ℝ) * (s - psVal)) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 := abs_sub (2 * (T - That)) ((3 / 2 : ℝ) * (s - psVal))
      rw [abs_mul 2 _, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      have heq_rhs : ((2 * ddRdT : Int) : ℝ) / (seedB : ℝ) =
          2 * (2 * ((dTB : ℝ) / (seedB : ℝ)) + ((edivHi (3 * dsB) 2 : Int) : ℝ) / (seedB : ℝ)) := by
        dsimp only [ddRdT]; push_cast; ring
      rw [heq_rhs]; linarith
    have h22In_pm := pmulInt_spec ha22_1 ha22_2 hriMax hdri
    have hs2_pm := pmulInt_spec hsHat hds hsHat hds
    have hJ22_pm := pmulInt_spec hsHat hds h22In_pm.1 h22In_pm.2
    have hrew : (((seg.sig100 : ℝ) / 100 - 3) + 3 * s ^ 2 + s * (rho⁻¹) * (4 * T - 3 * s)) -
        (((seg.sig100 : ℝ) / 100 - 3) + 3 * psVal ^ 2 + psVal * prhoInvVal * (4 * That - 3 * psVal)) =
        3 * (s * s - psVal * psVal) +
          (s * ((4 * T - 3 * s) * (rho⁻¹)) - psVal * ((4 * That - 3 * psVal) * prhoInvVal)) := by ring
    rw [hrew]
    have h1 := abs_add_le (3 * (s * s - psVal * psVal))
      (s * ((4 * T - 3 * s) * (rho⁻¹)) - psVal * ((4 * That - 3 * psVal) * prhoInvVal))
    rw [abs_mul 3 _, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h1
    push_cast; simp only [add_div, mul_div_assoc]
    linarith [hs2_pm.2, hJ22_pm.2]

/-- Tube perturbation bound `etaMvtB` between the 1D MVT Jacobian at `(W, Pi, T)` and the
polynomial center Jacobian at `(What, Pihat, That)`. -/
private lemma jacobian_mvt_pert_bound
    {seg : TfSeg} {qVal pqVal Pi Pihat T That s psVal ps3Val rho prhoVal prhoInvVal : ℝ}
    {dsB ds3B drhoB driB : Int}
    (hdPi : |Pi - Pihat| ≤ (seg.rCapB : ℝ) / (seedB : ℝ))
    (hdT : |T - That| ≤ ((edivHi seg.rCapB 2 : Int) : ℝ) / (seedB : ℝ))
    (hPiMax : |Pihat| ≤ (seg.pPiHiBCert : ℝ) / (seedB : ℝ))
    (hTMax : |That| ≤ (seg.pTHiBCert : ℝ) / (seedB : ℝ))
    (hsHat : |psVal| ≤ (seg.sHatBCert : ℝ) / (seedB : ℝ))
    (hds : |s - psVal| ≤ (dsB : ℝ) / (seedB : ℝ))
    (hs3Max : |ps3Val| ≤ (seg.s3MaxBCert : ℝ) / (seedB : ℝ))
    (hds3 : |s ^ 3 - ps3Val| ≤ (ds3B : ℝ) / (seedB : ℝ))
    (hqHat : |pqVal| ≤ (seg.qHatBCert : ℝ) / (seedB : ℝ))
    (hdq : |qVal - pqVal| ≤ (seg.dqBCert : ℝ) / (seedB : ℝ))
    (hrhoMax : |prhoVal| ≤ (seg.rhoMaxBCert : ℝ) / (seedB : ℝ))
    (hdrho : |rho - prhoVal| ≤ (drhoB : ℝ) / (seedB : ℝ))
    (hriMax : |prhoInvVal| ≤ (seg.riMaxBCert : ℝ) / (seedB : ℝ))
    (hdri : |rho⁻¹ - prhoInvVal| ≤ (driB : ℝ) / (seedB : ℝ))
    (e0 e1 e2 : ℝ) :
    ((-1 - (3 / 4 : ℝ) * qVal * Pi ^ 2 * T * s ^ 3) -
      (-1 - (3 / 4 : ℝ) * pqVal * Pihat ^ 2 * That * ps3Val)) * e0 ^ 2 +
    ((2 * ((seg.sig100 : ℝ) / 100) - 3 + 3 * s * T) -
      (2 * ((seg.sig100 : ℝ) / 100) - 3 + 3 * psVal * That)) * e1 ^ 2 +
    ((((seg.sig100 : ℝ) / 100 - 3) + 3 * s ^ 2 + s * (rho⁻¹) * (4 * T - 3 * s)) -
      (((seg.sig100 : ℝ) / 100 - 3) + 3 * psVal ^ 2 + psVal * prhoInvVal * (4 * That - 3 * psVal))) * e2 ^ 2 +
    (((1 / 8 : ℝ) * ((1 / 4 : ℝ) * qVal * (2 * (2 * ((seg.sig100 : ℝ) / 100) - 3 + 6 * s * T) * Pi - 4 * T ^ 2)) +
       8 * (-(1 / 2 : ℝ) * s ^ 3 * T * (3 * Pi + 2))) -
     ((1 / 8 : ℝ) * ((1 / 4 : ℝ) * pqVal * (2 * (2 * ((seg.sig100 : ℝ) / 100) - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)) +
       8 * (-(1 / 2 : ℝ) * ps3Val * That * (3 * Pihat + 2)))) * e0 * e1 +
    (((1 / 16 : ℝ) * ((1 / 4 : ℝ) * qVal * Pi * (6 * s * Pi - 8 * T)) +
       16 * (-(1 / 2 : ℝ) * s ^ 3 * (3 * s * T + (seg.sig100 : ℝ) / 100 - 2 + 4 * rho) +
         s * (-(3 / 2 : ℝ) * s ^ 3 * T + (3 / 2 : ℝ) * s ^ 3 * T * (rho⁻¹)))) -
     ((1 / 16 : ℝ) * ((1 / 4 : ℝ) * pqVal * Pihat * (6 * psVal * Pihat - 8 * That)) +
       16 * (-(1 / 2 : ℝ) * ps3Val * (3 * psVal * That + (seg.sig100 : ℝ) / 100 - 2 + 4 * prhoVal) +
         psVal * (-(3 / 2 : ℝ) * ps3Val * That + (3 / 2 : ℝ) * ps3Val * That * prhoInvVal)))) * e0 * e2 +
    (((1 / 2 : ℝ) * (3 * s * Pi + 2 * s - 4 * T)) -
      ((1 / 2 : ℝ) * (3 * psVal * Pihat + 2 * psVal - 4 * That))) * e1 * e2 ≤
    (((calcEtaMvtB seg dsB ds3B drhoB driB : Int) : ℝ) / (seedB : ℝ)) * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) := by
  have hd00 := pert_hd00 hdPi hdT hPiMax hTMax hs3Max hds3 hqHat hdq
  have hd01 := pert_hd01 hdPi hdT hPiMax hTMax hsHat hds hs3Max hds3 hqHat hdq
  have hd02 := pert_hd02 hdPi hdT hPiMax hTMax hsHat hds hs3Max hds3 hqHat hdq hrhoMax hdrho hriMax hdri
  obtain ⟨hd11, hd12, hd22⟩ := pert_hd11_12_22 hdPi hdT hPiMax hTMax hsHat hds hriMax hdri
  have hq := quad_pert_asymm_bound hd00 hd11 hd22 hd01 hd02 hd12 e0 e1 e2
  have heq :
      ((calcDJ00B seg ds3B : Int) : ℝ) / (seedB : ℝ) +
      ((calcDJ11B seg dsB : Int) : ℝ) / (seedB : ℝ) +
      ((calcDJ22B seg dsB driB : Int) : ℝ) / (seedB : ℝ) +
      ((calcDJ01_10B seg dsB ds3B : Int) : ℝ) / (seedB : ℝ) +
      ((calcDJ02_20B seg dsB ds3B drhoB driB : Int) : ℝ) / (seedB : ℝ) +
      ((calcDJ12B seg dsB : Int) : ℝ) / (seedB : ℝ) =
      ((calcEtaMvtB seg dsB ds3B drhoB driB : Int) : ℝ) / (seedB : ℝ) := by
    unfold calcEtaMvtB; push_cast; ring
  rwa [heq] at hq

/-- One-sided `seedDVec`-inner-product Lipschitz/monotonicity bound on a tube point `Y`:
`⟪D(Y - Yhat), D(F_raw(Y) - F_raw(Yhat))⟫ ≤ ((muB + etaMvtB + etaTruncB) / B) ‖D(Y - Yhat)‖²`. -/
private lemma raw_jacobian_one_sided_bound
    {seg : TfSeg} {u qVal : ℝ} {Y : Vec3}
    {dsB ds3B drhoB driB : Int}
    (hu : u ∈ Icc (-1 : ℝ) 1)
    (hcerts :
      seg.ps2Cert = polyMul seg.ps seg.ps ∧
      seg.pspTCert = polyMul seg.ps seg.pT ∧
      seg.pT2Cert = polyMul seg.pT seg.pT ∧
      seg.pPi2Cert = polyMul seg.pPi seg.pPi ∧
      seg.pspPiCert = polyMul seg.ps seg.pPi ∧
      seg.ps3pTCert = polyMul seg.ps3 seg.pT ∧
      seg.pqpPiCert = polyMul seg.pq seg.pPi ∧
      seg.pPi2ps3pTCert = polyMul seg.pPi2Cert seg.ps3pTCert ∧
      seg.psps3pTCert = polyMul seg.ps seg.ps3pTCert ∧
      seg.brkWS3Cert =
        polySub (polyMul seg.pPi (polyAdd [(2 * seg.sig100 - 300) * (seedS ^ 2)]
          (polyScale 600 seg.pspTCert))) (polyScale (400 * seedS) seg.pT2Cert))
    (hsK :
      seg.s00K_1600 =
        polySub [-(1600 * (seedS ^ 5))] (polyScale 1200 (polyMul seg.pq seg.pPi2ps3pTCert)) ∧
      seg.s01K_1600 =
        polyAdd
          (polyScale (seedS / 2) (polyMul seg.pq (polyAdd seg.brkWS3Cert (polyScale (200 * seedS) seg.pT2Cert))))
          (polyScale (-(3200 * (seedS ^ 2)))
            (polyMul seg.ps3pTCert (polyAdd (polyScale 3 seg.pPi) [2 * seedS]))) ∧
      seg.s02K_1600 =
        polyAdd
          (polyScale (25 * seedS)
            (polyMul seg.pqpPiCert (polySub (polyScale 3 seg.pspPiCert) (polyScale (4 * seedS) seg.pT))))
          (polyAdd
            (polyScale (-(64 * (seedS ^ 2)))
              (polyMul seg.ps3 (polyAdd [(seg.sig100 - 200) * (seedS ^ 2)]
                (polyAdd (polyScale 300 seg.pspTCert) (polyScale (400 * seedS) seg.prho)))))
            (polyScale (19200 * seedS) (polyMul seg.psps3pTCert (polySub seg.prhoInv [seedS])))) ∧
      seg.s22K_1600 =
        polyAdd [(16 * seg.sig100 - 4800) * (seedS ^ 5)]
          (polyScale (1600 * (seedS ^ 2))
            (polyAdd (polyScale (3 * seedS) seg.ps2Cert)
              (polyMul seg.ps
                (polyMul seg.prhoInv (polySub (polyScale 4 seg.pT) (polyScale 3 seg.ps)))))))
    (hlen64 :
      seg.s00K_1600.length ≤ 64 ∧
      seg.s01K_1600.length ≤ 64 ∧
      seg.s02K_1600.length ≤ 64 ∧
      seg.s11K_1600.length ≤ 64 ∧
      seg.s12K_1600.length ≤ 64 ∧
      seg.s22K_1600.length ≤ 64)
    (hsylv1 : polyPos (polySub [seg.muB] seg.qS00Cert) = true)
    (hsylv2 : polyPos (polySub (polyMul (polySub [seg.muB] seg.qS00Cert) (polySub [seg.muB] seg.qS11Cert))
        (polyMul seg.qS01Cert seg.qS01Cert)) = true)
    (hsylv3 : polyPos
        (polySub
          (polyMul (polySub [seg.muB] seg.qS00Cert)
            (polySub (polyMul (polySub [seg.muB] seg.qS11Cert) (polySub [seg.muB] seg.qS22Cert))
              (polyMul seg.qS12Cert seg.qS12Cert)))
          (polyAdd (polyMul (polyMul seg.qS01Cert seg.qS01Cert) (polySub [seg.muB] seg.qS22Cert))
            (polyAdd (polyMul (polyMul seg.qS02Cert seg.qS02Cert) (polySub [seg.muB] seg.qS11Cert))
              (polyScale 2 (polyMul seg.qS01Cert (polyMul seg.qS02Cert seg.qS12Cert)))))) = true)
    (hPiMax : |evalIntPoly seg.pPi u / (seedS : ℝ)| ≤ (seg.pPiHiBCert : ℝ) / (seedB : ℝ))
    (hTMax : |evalIntPoly seg.pT u / (seedS : ℝ)| ≤ (seg.pTHiBCert : ℝ) / (seedB : ℝ))
    (hsHat : |evalIntPoly seg.ps u / (seedS : ℝ)| ≤ (seg.sHatBCert : ℝ) / (seedB : ℝ))
    (hs3Max : |evalIntPoly seg.ps3 u / (seedS : ℝ)| ≤ (seg.s3MaxBCert : ℝ) / (seedB : ℝ))
    (hqHat : |evalIntPoly seg.pq u / (seedS : ℝ)| ≤ (seg.qHatBCert : ℝ) / (seedB : ℝ))
    (hdq : |qVal - evalIntPoly seg.pq u / (seedS : ℝ)| ≤ (seg.dqBCert : ℝ) / (seedB : ℝ))
    (hrhoMax : |evalIntPoly seg.prho u / (seedS : ℝ)| ≤ (seg.rhoMaxBCert : ℝ) / (seedB : ℝ))
    (hriMax : |evalIntPoly seg.prhoInv u / (seedS : ℝ)| ≤ (seg.riMaxBCert : ℝ) / (seedB : ℝ))
    (hY_tube :
      ‖seedDVec (Y - vec3Mk (evalIntPoly seg.pW u / (seedS : ℝ))
                            (evalIntPoly seg.pPi u / (seedS : ℝ))
                            (evalIntPoly seg.pT u / (seedS : ℝ)))‖ ≤
        (seg.rCapB : ℝ) / (seedB : ℝ))
    (htube_point :
      ∀ Z : Vec3,
        |Z 0 - evalIntPoly seg.pW u / (seedS : ℝ)| ≤ ((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ) →
        |Z 1 - evalIntPoly seg.pPi u / (seedS : ℝ)| ≤ (seg.rCapB : ℝ) / (seedB : ℝ) →
        |Z 2 - evalIntPoly seg.pT u / (seedS : ℝ)| ≤ ((edivHi seg.rCapB 2 : Int) : ℝ) / (seedB : ℝ) →
        0 < Z 0 ∧
        0 < seedDiscRRaw ((seg.sig100 : ℝ) / 100) ((Real.sqrt (Z 0))⁻¹) (Z 2) ∧
        |(Real.sqrt (Z 0))⁻¹ - evalIntPoly seg.ps u / (seedS : ℝ)| ≤ (dsB : ℝ) / (seedB : ℝ) ∧
        |((Real.sqrt (Z 0))⁻¹) ^ 3 - evalIntPoly seg.ps3 u / (seedS : ℝ)| ≤ (ds3B : ℝ) / (seedB : ℝ) ∧
        |Real.sqrt (seedDiscRRaw ((seg.sig100 : ℝ) / 100) ((Real.sqrt (Z 0))⁻¹) (Z 2)) -
          evalIntPoly seg.prho u / (seedS : ℝ)| ≤ (drhoB : ℝ) / (seedB : ℝ) ∧
        |(Real.sqrt (seedDiscRRaw ((seg.sig100 : ℝ) / 100) ((Real.sqrt (Z 0))⁻¹) (Z 2)))⁻¹ -
          evalIntPoly seg.prhoInv u / (seedS : ℝ)| ≤ (driB : ℝ) / (seedB : ℝ)) :
    let sig : ℝ := (seg.sig100 : ℝ) / 100
    let What : ℝ := evalIntPoly seg.pW u / (seedS : ℝ)
    let Pihat : ℝ := evalIntPoly seg.pPi u / (seedS : ℝ)
    let That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
    let Yhat : Vec3 := vec3Mk What Pihat That
    let etaMvtB : Int := calcEtaMvtB seg dsB ds3B drhoB driB
    let etaTruncB : Int :=
      max (seg.dS00Cert + seg.dS01Cert + seg.dS02Cert)
        (max (seg.dS11Cert + seg.dS01Cert + seg.dS12Cert)
          (seg.dS22Cert + seg.dS02Cert + seg.dS12Cert))
    let muTotB : Int := max 0 (seg.muB + etaMvtB + etaTruncB)
    inner ℝ (seedDVec (Y - Yhat))
      (seedDVec (tfRawFWith qVal sig (Y 0) (Y 1) (Y 2) ((Real.sqrt (Y 0))⁻¹)
        (Real.sqrt (seedDiscRRaw sig ((Real.sqrt (Y 0))⁻¹) (Y 2))) -
       tfRawFWith qVal sig What Pihat That ((Real.sqrt What)⁻¹)
        (Real.sqrt (seedDiscRRaw sig ((Real.sqrt What)⁻¹) That)))) ≤
      ((muTotB : ℝ) / (seedB : ℝ)) * ‖seedDVec (Y - Yhat)‖ ^ 2 := by
  dsimp only
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  set sig : ℝ := (seg.sig100 : ℝ) / 100
  set What : ℝ := evalIntPoly seg.pW u / (seedS : ℝ)
  set Pihat : ℝ := evalIntPoly seg.pPi u / (seedS : ℝ)
  set That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
  set psVal : ℝ := evalIntPoly seg.ps u / (seedS : ℝ)
  set ps3Val : ℝ := evalIntPoly seg.ps3 u / (seedS : ℝ)
  set prhoVal : ℝ := evalIntPoly seg.prho u / (seedS : ℝ)
  set prhoInvVal : ℝ := evalIntPoly seg.prhoInv u / (seedS : ℝ)
  set pqVal : ℝ := evalIntPoly seg.pq u / (seedS : ℝ)
  set Yhat : Vec3 := vec3Mk What Pihat That
  set e : Vec3 := seedDVec (Y - Yhat)
  set e0 : ℝ := e 0
  set e1 : ℝ := e 1
  set e2 : ℝ := e 2
  have he_comp : Y 0 = What + 1 * (8 * e0) ∧ Y 1 = Pihat + 1 * e1 ∧ Y 2 = That + 1 * (e2 / 2) := by
    dsimp only [e0, e1, e2, e, seedDVec, Yhat]
    simp only [PiLp.sub_apply, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
    exact ⟨by ring, by ring, by ring⟩
  have hnorm_e : ‖e‖ ^ 2 = e0 ^ 2 + e1 ^ 2 + e2 ^ 2 := norm_sq_vec3_eq e
  -- Every point `γ θ` (`θ ∈ [0, 1]`) lies in the componentwise tube around `Yhat`
  have hγ_tube : ∀ θ ∈ Icc (0 : ℝ) 1,
      let Z := vec3Mk (What + θ * (8 * e0)) (Pihat + θ * e1) (That + θ * (e2 / 2))
      |Z 0 - What| ≤ ((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ) ∧
      |Z 1 - Pihat| ≤ (seg.rCapB : ℝ) / (seedB : ℝ) ∧
      |Z 2 - That| ≤ ((edivHi seg.rCapB 2 : Int) : ℝ) / (seedB : ℝ) := by
    intro θ hθ
    dsimp only
    have he_comp_le := abs_comp_le_of_norm_seedDVec_le hY_tube
    simp only [PiLp.sub_apply, Yhat, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two] at he_comp_le
    have hθ_abs : |θ| ≤ 1 := by rw [abs_of_nonneg hθ.1]; exact hθ.2
    have h8e0 : |8 * e0| = |Y 0 - What| := by
      have : 8 * e0 = Y 0 - What := by linarith [he_comp.1]
      rw [this]
    have he1_eq : |e1| = |Y 1 - Pihat| := by
      have : e1 = Y 1 - Pihat := by linarith [he_comp.2.1]
      rw [this]
    have he2_eq : |e2 / 2| = |Y 2 - That| := by
      have : e2 / 2 = Y 2 - That := by linarith [he_comp.2.2]
      rw [this]
    refine ⟨?_, ?_, ?_⟩
    · simp only [vec3Mk_apply_zero, add_sub_cancel_left, abs_mul, h8e0]
      calc |θ| * |Y 0 - What| ≤ 1 * (8 * ((seg.rCapB : ℝ) / (seedB : ℝ))) :=
            mul_le_mul hθ_abs he_comp_le.1 (abs_nonneg _) zero_le_one
        _ = ((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ) := by push_cast; ring
    · simp only [vec3Mk_apply_one, add_sub_cancel_left, abs_mul, he1_eq]
      calc |θ| * |Y 1 - Pihat| ≤ 1 * ((seg.rCapB : ℝ) / (seedB : ℝ)) :=
            mul_le_mul hθ_abs he_comp_le.2.1 (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    · simp only [vec3Mk_apply_two, add_sub_cancel_left, abs_mul, he2_eq]
      have hhi2 := div_le_div_of_nonneg_right
        (div_le_edivHi seg.rCapB 2 (by decide)) (le_of_lt hBR)
      calc |θ| * |Y 2 - That| ≤ 1 * (((seg.rCapB : ℝ) / (seedB : ℝ)) / 2) :=
            mul_le_mul hθ_abs he_comp_le.2.2 (abs_nonneg _) zero_le_one
        _ = ((seg.rCapB : ℝ) / ((2 : Int) : ℝ)) / (seedB : ℝ) := by push_cast; ring
        _ ≤ ((edivHi seg.rCapB 2 : Int) : ℝ) / (seedB : ℝ) := hhi2
  -- Define the 1D segment function `φ` and apply `exists_hasDerivAt_eq_slope` on `[0, 1]`
  set φ : ℝ → ℝ := fun x =>
    let Wx := What + x * (8 * e0)
    let Pix := Pihat + x * e1
    let Tx := That + x * (e2 / 2)
    let sx := (Real.sqrt Wx)⁻¹
    let rhox := Real.sqrt (seedDiscRRaw sig sx Tx)
    let Fx := tfRawFWith qVal sig Wx Pix Tx sx rhox
    e0 * (Fx 0 / 8) + e1 * (Fx 1) + e2 * (2 * Fx 2)
  have hφ_deriv : ∀ θ ∈ Icc (0 : ℝ) 1,
      let W := What + θ * (8 * e0)
      let Pi := Pihat + θ * e1
      let T := That + θ * (e2 / 2)
      let s := (Real.sqrt W)⁻¹
      let rho := Real.sqrt (seedDiscRRaw sig s T)
      HasDerivAt φ
        ((-1 - (3 / 4 : ℝ) * qVal * Pi ^ 2 * T * s ^ 3) * e0 ^ 2 +
         (2 * sig - 3 + 3 * s * T) * e1 ^ 2 +
         ((sig - 3) + 3 * s ^ 2 + s * (rho⁻¹) * (4 * T - 3 * s)) * e2 ^ 2 +
         ((1 / 8 : ℝ) * ((1 / 4 : ℝ) * qVal * (2 * (2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2)) +
           8 * (-(1 / 2 : ℝ) * s ^ 3 * T * (3 * Pi + 2))) * e0 * e1 +
         ((1 / 16 : ℝ) * ((1 / 4 : ℝ) * qVal * Pi * (6 * s * Pi - 8 * T)) +
           16 * (-(1 / 2 : ℝ) * s ^ 3 * (3 * s * T + sig - 2 + 4 * rho) +
             s * (-(3 / 2 : ℝ) * s ^ 3 * T + (3 / 2 : ℝ) * s ^ 3 * T * (rho⁻¹)))) * e0 * e2 +
         ((1 / 2 : ℝ) * (3 * s * Pi + 2 * s - 4 * T)) * e1 * e2) θ := by
    intro θ hθ
    obtain ⟨ht0, ht1, ht2⟩ := hγ_tube θ hθ
    obtain ⟨hW_pos, hR_pos, _⟩ := htube_point _ ht0 ht1 ht2
    simp only [vec3Mk_apply_zero, vec3Mk_apply_two] at hW_pos hR_pos
    exact hasDerivAt_rawF_along_line hW_pos hR_pos
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) :=
    fun θ hθ => (hφ_deriv θ hθ).continuousAt.continuousWithinAt
  obtain ⟨θ, hθ_Ioo, hθ_mvt⟩ := exists_hasDerivAt_eq_slope φ _ zero_lt_one hφ_cont
    (fun x hx => hφ_deriv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  have hθ_Icc : θ ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hθ_Ioo.1, le_of_lt hθ_Ioo.2⟩
  rw [sub_zero, div_one] at hθ_mvt
  have hφ10 :
      inner ℝ e
        (seedDVec (tfRawFWith qVal sig (Y 0) (Y 1) (Y 2) ((Real.sqrt (Y 0))⁻¹)
          (Real.sqrt (seedDiscRRaw sig ((Real.sqrt (Y 0))⁻¹) (Y 2))) -
         tfRawFWith qVal sig What Pihat That ((Real.sqrt What)⁻¹)
          (Real.sqrt (seedDiscRRaw sig ((Real.sqrt What)⁻¹) That)))) =
      φ 1 - φ 0 := by
    rw [seedDVec_sub, inner_sub_right, inner_vec3_eq, inner_vec3_eq]
    dsimp only [φ]
    rw [← he_comp.1, ← he_comp.2.1, ← he_comp.2.2]
    simp only [zero_mul, add_zero, seedDVec, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
    ring
  rw [hφ10, ← hθ_mvt]
  -- Now bound `φ'(θ)` at `Z = γ θ`!
  set W : ℝ := What + θ * (8 * e0)
  set Pi : ℝ := Pihat + θ * e1
  set T : ℝ := That + θ * (e2 / 2)
  set s : ℝ := (Real.sqrt W)⁻¹
  set rho : ℝ := Real.sqrt (seedDiscRRaw sig s T)
  obtain ⟨hdW, hdPi, hdT⟩ := hγ_tube θ hθ_Icc
  obtain ⟨_, _, hds, hds3, hdrho, hdri⟩ := htube_point _ hdW hdPi hdT
  simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two] at hdW hdPi hdT hds hds3 hdrho hdri
  change |(W - What)| ≤ _ at hdW
  change |(Pi - Pihat)| ≤ _ at hdPi
  change |(T - That)| ≤ _ at hdT
  change |s - psVal| ≤ _ at hds
  change |s ^ 3 - ps3Val| ≤ _ at hds3
  change |rho - prhoVal| ≤ _ at hdrho
  change |rho⁻¹ - prhoInvVal| ≤ _ at hdri
  -- Match the exact polynomial entries `(s00K_1600, s01K_1600, s02K_1600, s11K_1600, s12K_1600, s22K_1600) / (1600 * S^5)`
  set s11K : List Int :=
    polyAdd [(32 * seg.sig100 - 4800) * (seedS ^ 5)] (polyScale (4800 * (seedS ^ 3)) seg.pspTCert)
  set s12K : List Int :=
    polyScale (400 * (seedS ^ 3))
      (polySub (polyAdd (polyScale 3 seg.pspPiCert) (polyScale (2 * seedS) seg.ps))
        (polyScale (4 * seedS) seg.pT))
  have hpoly_sum := symm_jacobian_poly_identities u hcerts hsK e0 e1 e2
  set etaMvtB : Int := calcEtaMvtB seg dsB ds3B drhoB driB
  have hmvt_quad := jacobian_mvt_pert_bound hdPi hdT hPiMax hTMax hsHat hds hs3Max hds3 hqHat hdq hrhoMax hdrho hriMax hdri e0 e1 e2
  have hqt00 : |evalIntPoly seg.s00K_1600 u / (1600 * ((seedS : ℝ) ^ 5)) -
      evalIntPoly seg.qS00Cert u / (seedB : ℝ)| ≤ (seg.dS00Cert : ℝ) / (seedB : ℝ) :=
    quadTruncSB_floorScale4Div25_spec hu hlen64.1
  have hqt01 : |evalIntPoly seg.s01K_1600 u / (1600 * ((seedS : ℝ) ^ 5)) -
      evalIntPoly seg.qS01Cert u / (seedB : ℝ)| ≤ (seg.dS01Cert : ℝ) / (seedB : ℝ) :=
    quadTruncSB_floorScale4Div25_spec hu hlen64.2.1
  have hqt02 : |evalIntPoly seg.s02K_1600 u / (1600 * ((seedS : ℝ) ^ 5)) -
      evalIntPoly seg.qS02Cert u / (seedB : ℝ)| ≤ (seg.dS02Cert : ℝ) / (seedB : ℝ) :=
    quadTruncSB_floorScale4Div25_spec hu hlen64.2.2.1
  have hqt11 : |evalIntPoly s11K u / (1600 * ((seedS : ℝ) ^ 5)) -
      evalIntPoly seg.qS11Cert u / (seedB : ℝ)| ≤ (seg.dS11Cert : ℝ) / (seedB : ℝ) :=
    quadTruncSB_floorScale4Div25_spec hu hlen64.2.2.2.1
  have hqt12 : |evalIntPoly s12K u / (1600 * ((seedS : ℝ) ^ 5)) -
      evalIntPoly seg.qS12Cert u / (seedB : ℝ)| ≤ (seg.dS12Cert : ℝ) / (seedB : ℝ) :=
    quadTruncSB_floorScale4Div25_spec hu hlen64.2.2.2.2.1
  have hqt22 : |evalIntPoly seg.s22K_1600 u / (1600 * ((seedS : ℝ) ^ 5)) -
      evalIntPoly seg.qS22Cert u / (seedB : ℝ)| ≤ (seg.dS22Cert : ℝ) / (seedB : ℝ) :=
    quadTruncSB_floorScale4Div25_spec hu hlen64.2.2.2.2.2
  set etaTruncB : Int :=
    max (seg.dS00Cert + seg.dS01Cert + seg.dS02Cert)
      (max (seg.dS11Cert + seg.dS01Cert + seg.dS12Cert)
        (seg.dS22Cert + seg.dS02Cert + seg.dS12Cert))
  have htrunc_quad :
      (evalIntPoly seg.s00K_1600 u / (1600 * ((seedS : ℝ) ^ 5)) - evalIntPoly seg.qS00Cert u / (seedB : ℝ)) * e0 ^ 2 +
      (evalIntPoly s11K u / (1600 * ((seedS : ℝ) ^ 5)) - evalIntPoly seg.qS11Cert u / (seedB : ℝ)) * e1 ^ 2 +
      (evalIntPoly seg.s22K_1600 u / (1600 * ((seedS : ℝ) ^ 5)) - evalIntPoly seg.qS22Cert u / (seedB : ℝ)) * e2 ^ 2 +
      2 * (evalIntPoly seg.s01K_1600 u / (1600 * ((seedS : ℝ) ^ 5)) - evalIntPoly seg.qS01Cert u / (seedB : ℝ)) * e0 * e1 +
      2 * (evalIntPoly seg.s02K_1600 u / (1600 * ((seedS : ℝ) ^ 5)) - evalIntPoly seg.qS02Cert u / (seedB : ℝ)) * e0 * e2 +
      2 * (evalIntPoly s12K u / (1600 * ((seedS : ℝ) ^ 5)) - evalIntPoly seg.qS12Cert u / (seedB : ℝ)) * e1 * e2 ≤
      ((etaTruncB : ℝ) / (seedB : ℝ)) * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) := by
    apply quad_pert_gershgorin_bound hqt00 hqt11 hqt22 hqt01 hqt02 hqt12
    · have hm : seg.dS00Cert + seg.dS01Cert + seg.dS02Cert ≤ etaTruncB := le_max_left _ _
      have hmR : ((seg.dS00Cert + seg.dS01Cert + seg.dS02Cert : Int) : ℝ) ≤ (etaTruncB : ℝ) := by exact_mod_cast hm
      have hd := div_le_div_of_nonneg_right hmR (le_of_lt hBR)
      push_cast at hd; rw [add_div, add_div] at hd; exact hd
    · have hm : seg.dS11Cert + seg.dS01Cert + seg.dS12Cert ≤ etaTruncB :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hmR : ((seg.dS11Cert + seg.dS01Cert + seg.dS12Cert : Int) : ℝ) ≤ (etaTruncB : ℝ) := by exact_mod_cast hm
      have hd := div_le_div_of_nonneg_right hmR (le_of_lt hBR)
      push_cast at hd; rw [add_div, add_div] at hd; exact hd
    · have hm : seg.dS22Cert + seg.dS02Cert + seg.dS12Cert ≤ etaTruncB :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hmR : ((seg.dS22Cert + seg.dS02Cert + seg.dS12Cert : Int) : ℝ) ≤ (etaTruncB : ℝ) := by exact_mod_cast hm
      have hd := div_le_div_of_nonneg_right hmR (le_of_lt hBR)
      push_cast at hd; rw [add_div, add_div] at hd; exact hd
  have hsylv_quad := sylvester3_quad_bound hu hsylv1 hsylv2 hsylv3 e0 e1 e2
  have hmu_le :
      (((seg.muB + etaMvtB + etaTruncB : Int)) : ℝ) / (seedB : ℝ) ≤
        (((max (0 : Int) (seg.muB + etaMvtB + etaTruncB) : Int)) : ℝ) / (seedB : ℝ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hBR)
    exact_mod_cast le_max_right (0 : Int) (seg.muB + etaMvtB + etaTruncB)
  have hmu_mul := mul_le_mul_of_nonneg_right hmu_le (by positivity : 0 ≤ e0 ^ 2 + e1 ^ 2 + e2 ^ 2)
  have hmu_split :
      (((seg.muB + etaMvtB + etaTruncB : Int)) : ℝ) / (seedB : ℝ) * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) =
      ((seg.muB : ℝ) / (seedB : ℝ)) * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) +
      ((etaMvtB : ℝ) / (seedB : ℝ)) * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) +
      ((etaTruncB : ℝ) / (seedB : ℝ)) * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) := by
    push_cast; ring
  dsimp only at hpoly_sum
  change ((-1 - (3 / 4 : ℝ) * pqVal * Pihat ^ 2 * That * ps3Val) * e0 ^ 2 +
    (2 * sig - 3 + 3 * psVal * That) * e1 ^ 2 +
    ((sig - 3) + 3 * psVal ^ 2 + psVal * prhoInvVal * (4 * That - 3 * psVal)) * e2 ^ 2 +
    ((1 / 8 : ℝ) * ((1 / 4 : ℝ) * pqVal * (2 * (2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)) +
      8 * (-(1 / 2 : ℝ) * ps3Val * That * (3 * Pihat + 2))) * e0 * e1 +
    ((1 / 16 : ℝ) * ((1 / 4 : ℝ) * pqVal * Pihat * (6 * psVal * Pihat - 8 * That)) +
      16 * (-(1 / 2 : ℝ) * ps3Val * (3 * psVal * That + sig - 2 + 4 * prhoVal) +
        psVal * (-(3 / 2 : ℝ) * ps3Val * That + (3 / 2 : ℝ) * ps3Val * That * prhoInvVal))) * e0 * e2 +
    ((1 / 2 : ℝ) * (3 * psVal * Pihat + 2 * psVal - 4 * That)) * e1 * e2) =
    (evalIntPoly seg.s00K_1600 u / (1600 * ((seedS : ℝ) ^ 5))) * e0 ^ 2 +
    (evalIntPoly s11K u / (1600 * ((seedS : ℝ) ^ 5))) * e1 ^ 2 +
    (evalIntPoly seg.s22K_1600 u / (1600 * ((seedS : ℝ) ^ 5))) * e2 ^ 2 +
    2 * (evalIntPoly seg.s01K_1600 u / (1600 * ((seedS : ℝ) ^ 5))) * e0 * e1 +
    2 * (evalIntPoly seg.s02K_1600 u / (1600 * ((seedS : ℝ) ^ 5))) * e0 * e2 +
    2 * (evalIntPoly s12K u / (1600 * ((seedS : ℝ) ^ 5))) * e1 * e2 at hpoly_sum
  change (((-1 - (3 / 4 : ℝ) * qVal * Pi ^ 2 * T * s ^ 3) -
      (-1 - (3 / 4 : ℝ) * pqVal * Pihat ^ 2 * That * ps3Val)) * e0 ^ 2 +
    ((2 * sig - 3 + 3 * s * T) -
      (2 * sig - 3 + 3 * psVal * That)) * e1 ^ 2 +
    (((sig - 3) + 3 * s ^ 2 + s * (rho⁻¹) * (4 * T - 3 * s)) -
      ((sig - 3) + 3 * psVal ^ 2 + psVal * prhoInvVal * (4 * That - 3 * psVal))) * e2 ^ 2 +
    (((1 / 8 : ℝ) * ((1 / 4 : ℝ) * qVal * (2 * (2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2)) +
       8 * (-(1 / 2 : ℝ) * s ^ 3 * T * (3 * Pi + 2))) -
     ((1 / 8 : ℝ) * ((1 / 4 : ℝ) * pqVal * (2 * (2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)) +
       8 * (-(1 / 2 : ℝ) * ps3Val * That * (3 * Pihat + 2)))) * e0 * e1 +
    (((1 / 16 : ℝ) * ((1 / 4 : ℝ) * qVal * Pi * (6 * s * Pi - 8 * T)) +
       16 * (-(1 / 2 : ℝ) * s ^ 3 * (3 * s * T + sig - 2 + 4 * rho) +
         s * (-(3 / 2 : ℝ) * s ^ 3 * T + (3 / 2 : ℝ) * s ^ 3 * T * (rho⁻¹)))) -
     ((1 / 16 : ℝ) * ((1 / 4 : ℝ) * pqVal * Pihat * (6 * psVal * Pihat - 8 * That)) +
       16 * (-(1 / 2 : ℝ) * ps3Val * (3 * psVal * That + sig - 2 + 4 * prhoVal) +
         psVal * (-(3 / 2 : ℝ) * ps3Val * That + (3 / 2 : ℝ) * ps3Val * That * prhoInvVal)))) * e0 * e2 +
    (((1 / 2 : ℝ) * (3 * s * Pi + 2 * s - 4 * T)) -
      ((1 / 2 : ℝ) * (3 * psVal * Pihat + 2 * psVal - 4 * That))) * e1 * e2) ≤
    ((etaMvtB : ℝ) / (seedB : ℝ)) * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) at hmvt_quad
  rw [hnorm_e]
  linarith


private lemma ite_not_false_true {c r : Bool} (h : (if !c then false else r) = true) :
    c = true ∧ r = true := by
  cases c <;> simp_all



private lemma int_div_seedB_le {a b : Int} (h : a ≤ b) :
    (a : ℝ) / (seedB : ℝ) ≤ (b : ℝ) / (seedB : ℝ) :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) (le_of_lt seedB_pos)

private lemma edivHi_nonneg {a d : Int} (ha : 0 ≤ a) (hd : 0 < d) : 0 ≤ edivHi a d := by
  unfold edivHi
  exact Int.ediv_nonneg (by linarith) (le_of_lt hd)

private lemma abs_evalIntPoly_div_seedS_le {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    {p : List Int} {M : Int} (hM : polyHiB 1 1 p ≤ M) :
    |evalIntPoly p u / (seedS : ℝ)| ≤ (M : ℝ) / (seedB : ℝ) := by
  have hSR : (0 : ℝ) < (seedS : ℝ) := seedS_pos
  have h1 := abs_evalIntPoly_le_polyHiB hu 1 1 (by decide) p
  simp only [pow_one, Int.cast_one, mul_one] at h1
  rw [abs_div, abs_of_pos hSR]
  exact h1.trans (int_div_seedB_le hM)

private lemma polyLoB_div_seedB_le_eval {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (p : List Int) :
    ((polyLoB 1 1 p : Int) : ℝ) / (seedB : ℝ) ≤ evalIntPoly p u / (seedS : ℝ) := by
  have h1 := polyLoB_le_evalIntPoly hu 1 1 (by decide) p
  simpa only [pow_one, Int.cast_one, mul_one] using h1

private lemma cube_diff_seedB_bound {a b : ℝ} {mB dB : Int}
    (ha : |a| ≤ (mB : ℝ) / (seedB : ℝ))
    (hb : |b| ≤ (mB : ℝ) / (seedB : ℝ))
    (hd : |a - b| ≤ (dB : ℝ) / (seedB : ℝ)) :
    |a ^ 3 - b ^ 3| ≤ ((3 * mulHi (mulHi mB mB) dB : Int) : ℝ) / (seedB : ℝ) := by
  have hfac : a ^ 3 - b ^ 3 = (a ^ 2 + a * b + b ^ 2) * (a - b) := by ring
  rw [hfac, abs_mul]
  have hm_nn : (0 : ℝ) ≤ (mB : ℝ) / (seedB : ℝ) := le_trans (abs_nonneg _) ha
  have hm2 : ((mB : ℝ) / (seedB : ℝ)) * ((mB : ℝ) / (seedB : ℝ)) ≤
      ((mulHi mB mB : Int) : ℝ) / (seedB : ℝ) := mulHi_ge mB mB
  have ha2 : |a ^ 2| ≤ ((mulHi mB mB : Int) : ℝ) / (seedB : ℝ) := by
    rw [abs_pow, sq]; exact (mul_le_mul ha ha (abs_nonneg _) hm_nn).trans hm2
  have hb2 : |b ^ 2| ≤ ((mulHi mB mB : Int) : ℝ) / (seedB : ℝ) := by
    rw [abs_pow, sq]; exact (mul_le_mul hb hb (abs_nonneg _) hm_nn).trans hm2
  have hab : |a * b| ≤ ((mulHi mB mB : Int) : ℝ) / (seedB : ℝ) := by
    rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) hm_nn).trans hm2
  have hsum : |a ^ 2 + a * b + b ^ 2| ≤ 3 * (((mulHi mB mB : Int) : ℝ) / (seedB : ℝ)) := by
    have t1 := abs_add_le (a ^ 2 + a * b) (b ^ 2)
    have t2 := abs_add_le (a ^ 2) (a * b)
    linarith
  have hprod : (((mulHi mB mB : Int) : ℝ) / (seedB : ℝ)) * |a - b| ≤
      ((mulHi (mulHi mB mB) dB : Int) : ℝ) / (seedB : ℝ) :=
    (mul_le_mul_of_nonneg_left hd (le_trans (abs_nonneg _) ha2)).trans (mulHi_ge _ _)
  have hrhs : ((3 * mulHi (mulHi mB mB) dB : Int) : ℝ) / (seedB : ℝ) =
      3 * (((mulHi (mulHi mB mB) dB : Int) : ℝ) / (seedB : ℝ)) := by push_cast; ring
  rw [hrhs]
  nlinarith [abs_nonneg (a - b)]

/-- Center polynomial approximation bounds for a certified segment `seg` at `u ∈ [-1, 1]`. -/
private lemma center_bounds_of_seg
    {seg : TfSeg} {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (hrCap_pos : 0 < seg.rCapB)
    (hpPiHi : polyHiB 1 1 seg.pPi ≤ seg.pPiHiBCert)
    (hpTHi : polyHiB 1 1 seg.pT ≤ seg.pTHiBCert)
    (hwTubeLo : edivHi (9 * seedB) 16 ≤ polyLoB 1 1 seg.pW - 8 * seg.rCapB)
    (hpsPos : polyPos seg.ps = true)
    (hps2 : seg.ps2Cert = polyMul seg.ps seg.ps)
    (hpspT : seg.pspTCert = polyMul seg.ps seg.pT)
    (hpT2 : seg.pT2Cert = polyMul seg.pT seg.pT)
    (herrS_cert :
      edivHi (4 * polyHiB 3 1 (polySub (polyMul seg.pW seg.ps2Cert) [seedS ^ 3])) 3 ≤ seg.errSBCert ∧
      polyHiB 1 1 seg.ps ≤ seg.sHatBCert)
    (herrS3_cert :
      polyHiB 3 1 (polySub (polyScale (seedS ^ 2) seg.ps3) (polyMul seg.ps seg.ps2Cert)) +
        3 * mulHi (mulHi (seg.sHatBCert + seg.errSBCert) (seg.sHatBCert + seg.errSBCert))
          seg.errSBCert ≤ seg.errS3BCert)
    (hmax_certs :
      polyHiB 1 1 seg.pq ≤ seg.qHatBCert ∧
      polyHiB 1 1 seg.prho ≤ seg.rhoMaxBCert ∧
      polyHiB 1 1 seg.prhoInv ≤ seg.riMaxBCert ∧
      polyHiB 1 1 seg.ps3 ≤ seg.s3MaxBCert)
    (herrRh2_cert :
      polyHiB 2 200
        (polySub (polyScale 200 (polyMul seg.prho seg.prho))
          (polyAdd (polyScale 200 seg.pT2Cert)
            (polySub [(150 - seg.sig100) * (seedS ^ 2)] (polyScale 300 seg.pspTCert)))) ≤
        seg.errRh2BCert)
    (hrhoLb_cert :
      seedB / 10 < polyLoB 1 1 seg.prho -
        5 * (seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2)) :
    let sig : ℝ := (seg.sig100 : ℝ) / 100
    let What : ℝ := evalIntPoly seg.pW u / (seedS : ℝ)
    let Pihat : ℝ := evalIntPoly seg.pPi u / (seedS : ℝ)
    let That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
    let psVal : ℝ := evalIntPoly seg.ps u / (seedS : ℝ)
    let ps3Val : ℝ := evalIntPoly seg.ps3 u / (seedS : ℝ)
    let prhoVal : ℝ := evalIntPoly seg.prho u / (seedS : ℝ)
    let prhoInvVal : ℝ := evalIntPoly seg.prhoInv u / (seedS : ℝ)
    let pqVal : ℝ := evalIntPoly seg.pq u / (seedS : ℝ)
    let drhNumB : Int := seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2
    let rhoHatLbB : Int := polyLoB 1 1 seg.prho - 5 * drhNumB
    |Pihat| ≤ (seg.pPiHiBCert : ℝ) / (seedB : ℝ) ∧
    |That| ≤ (seg.pTHiBCert : ℝ) / (seedB : ℝ) ∧
    |psVal| ≤ (seg.sHatBCert : ℝ) / (seedB : ℝ) ∧
    |ps3Val| ≤ (seg.s3MaxBCert : ℝ) / (seedB : ℝ) ∧
    |pqVal| ≤ (seg.qHatBCert : ℝ) / (seedB : ℝ) ∧
    |prhoVal| ≤ (seg.rhoMaxBCert : ℝ) / (seedB : ℝ) ∧
    |prhoInvVal| ≤ (seg.riMaxBCert : ℝ) / (seedB : ℝ) ∧
    |(Real.sqrt What)⁻¹ - psVal| ≤ (seg.errSBCert : ℝ) / (seedB : ℝ) ∧
    |Real.sqrt (seedDiscRRaw sig ((Real.sqrt What)⁻¹) That) - prhoVal| ≤
      ((divHi drhNumB rhoHatLbB : Int) : ℝ) / (seedB : ℝ) ∧
    |((Real.sqrt What)⁻¹) ^ 3 - ps3Val| ≤ (seg.errS3BCert : ℝ) / (seedB : ℝ) ∧
    |prhoVal ^ 2 - seedDiscRRaw sig psVal That| ≤ (seg.errRh2BCert : ℝ) / (seedB : ℝ) ∧
    0 ≤ (drhNumB : ℝ) / (seedB : ℝ) ∧
    ((rhoHatLbB : ℝ) / (seedB : ℝ)) ^ 2 ≤ seedDiscRRaw sig ((Real.sqrt What)⁻¹) That := by
  dsimp only
  have hSR : (0 : ℝ) < (seedS : ℝ) := seedS_pos
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  set sig : ℝ := (seg.sig100 : ℝ) / 100
  set What : ℝ := evalIntPoly seg.pW u / (seedS : ℝ)
  set Pihat : ℝ := evalIntPoly seg.pPi u / (seedS : ℝ)
  set That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
  set psVal : ℝ := evalIntPoly seg.ps u / (seedS : ℝ)
  set ps3Val : ℝ := evalIntPoly seg.ps3 u / (seedS : ℝ)
  set prhoVal : ℝ := evalIntPoly seg.prho u / (seedS : ℝ)
  set prhoInvVal : ℝ := evalIntPoly seg.prhoInv u / (seedS : ℝ)
  set pqVal : ℝ := evalIntPoly seg.pq u / (seedS : ℝ)
  have hPiMax : |Pihat| ≤ (seg.pPiHiBCert : ℝ) / (seedB : ℝ) := abs_evalIntPoly_div_seedS_le hu hpPiHi
  have hTMax : |That| ≤ (seg.pTHiBCert : ℝ) / (seedB : ℝ) := abs_evalIntPoly_div_seedS_le hu hpTHi
  have hsHat : |psVal| ≤ (seg.sHatBCert : ℝ) / (seedB : ℝ) := abs_evalIntPoly_div_seedS_le hu herrS_cert.2
  have hs3Max : |ps3Val| ≤ (seg.s3MaxBCert : ℝ) / (seedB : ℝ) := abs_evalIntPoly_div_seedS_le hu hmax_certs.2.2.2
  have hqHat : |pqVal| ≤ (seg.qHatBCert : ℝ) / (seedB : ℝ) := abs_evalIntPoly_div_seedS_le hu hmax_certs.1
  have hrhoMax : |prhoVal| ≤ (seg.rhoMaxBCert : ℝ) / (seedB : ℝ) := abs_evalIntPoly_div_seedS_le hu hmax_certs.2.1
  have hriMax : |prhoInvVal| ≤ (seg.riMaxBCert : ℝ) / (seedB : ℝ) := abs_evalIntPoly_div_seedS_le hu hmax_certs.2.2.1
  have hpW_lo := polyLoB_div_seedB_le_eval hu seg.pW
  have hwTubeLo_ge : (9 / 16 : ℝ) ≤ (((polyLoB 1 1 seg.pW - 8 * seg.rCapB : Int)) : ℝ) / (seedB : ℝ) := by
    have h1 : (9 / 16 : ℝ) ≤ ((edivHi (9 * seedB) 16 : Int) : ℝ) / (seedB : ℝ) := by
      norm_num [edivHi, seedB]
    exact h1.trans (int_div_seedB_le hwTubeLo)
  have hrCapR_pos : (0 : ℝ) < (seg.rCapB : ℝ) / (seedB : ℝ) :=
    div_pos (Int.cast_pos.mpr hrCap_pos) hBR
  have hWhat_ge : (9 / 16 : ℝ) ≤ What := by
    have : (((polyLoB 1 1 seg.pW - 8 * seg.rCapB : Int)) : ℝ) / (seedB : ℝ) =
        ((polyLoB 1 1 seg.pW : Int) : ℝ) / (seedB : ℝ) - 8 * ((seg.rCapB : ℝ) / (seedB : ℝ)) := by
      push_cast; ring
    linarith
  have hps_pos : 0 < psVal := div_pos (evalIntPoly_pos_of_polyPos hu hpsPos) hSR
  have herrS : |(Real.sqrt What)⁻¹ - psVal| ≤ (seg.errSBCert : ℝ) / (seedB : ℝ) := by
    set wsErrB : Int := polyHiB 3 1 (polySub (polyMul seg.pW seg.ps2Cert) [seedS ^ 3])
    have hws : |What * psVal ^ 2 - 1| ≤ (wsErrB : ℝ) / (seedB : ℝ) := by
      have hid : What * psVal ^ 2 - 1 =
          evalIntPoly (polySub (polyMul seg.pW seg.ps2Cert) [seedS ^ 3]) u /
            (((seedS : ℝ) ^ 3) * ((1 : Int) : ℝ)) := by
        rw [hps2]
        simp only [evalIntPoly_polySub, evalIntPoly_polyMul, evalIntPoly, mul_zero, add_zero]
        dsimp only [What, psVal]; push_cast; field_simp [ne_of_gt hSR]
      rw [hid, abs_div, abs_of_pos (mul_pos (pow_pos hSR 3) (by norm_num))]
      exact abs_evalIntPoly_le_polyHiB hu 3 1 (by decide) _
    have h1 := inv_sqrt_approx_bound hWhat_ge hps_pos hws
    have hhi := div_le_div_of_nonneg_right (div_le_edivHi (4 * wsErrB) 3 (by decide)) (le_of_lt hBR)
    have h1' : |(Real.sqrt What)⁻¹ - psVal| ≤ ((edivHi (4 * wsErrB) 3 : Int) : ℝ) / (seedB : ℝ) := by
      calc |(Real.sqrt What)⁻¹ - psVal| ≤ (4 / 3 : ℝ) * ((wsErrB : ℝ) / (seedB : ℝ)) := h1
        _ = (((4 * wsErrB : Int) : ℝ) / ((3 : Int) : ℝ)) / (seedB : ℝ) := by push_cast; ring
        _ ≤ _ := hhi
    exact h1'.trans (int_div_seedB_le herrS_cert.1)
  set sHat : ℝ := (Real.sqrt What)⁻¹
  have hsHat_max : |sHat| ≤ (((seg.sHatBCert + seg.errSBCert : Int)) : ℝ) / (seedB : ℝ) := by
    have : |sHat| ≤ |psVal| + |sHat - psVal| := by
      calc |sHat| = |psVal + (sHat - psVal)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    push_cast; rw [add_div]; linarith
  have hps_max : |psVal| ≤ (((seg.sHatBCert + seg.errSBCert : Int)) : ℝ) / (seedB : ℝ) := by
    have herr_nn : 0 ≤ (seg.errSBCert : ℝ) / (seedB : ℝ) := le_trans (abs_nonneg _) herrS
    push_cast; rw [add_div]; linarith
  have herrS3 : |sHat ^ 3 - ps3Val| ≤ (seg.errS3BCert : ℝ) / (seedB : ℝ) := by
    set s3DiffB : Int := polyHiB 3 1 (polySub (polyScale (seedS ^ 2) seg.ps3) (polyMul seg.ps seg.ps2Cert))
    have hps3_diff : |ps3Val - psVal ^ 3| ≤ (s3DiffB : ℝ) / (seedB : ℝ) := by
      have hid : ps3Val - psVal ^ 3 =
          evalIntPoly (polySub (polyScale (seedS ^ 2) seg.ps3) (polyMul seg.ps seg.ps2Cert)) u /
            (((seedS : ℝ) ^ 3) * ((1 : Int) : ℝ)) := by
        rw [hps2]
        simp only [evalIntPoly_polySub, evalIntPoly_polyScale, evalIntPoly_polyMul]
        dsimp only [ps3Val, psVal]; push_cast; field_simp [ne_of_gt hSR]
      rw [hid, abs_div, abs_of_pos (mul_pos (pow_pos hSR 3) (by norm_num))]
      exact abs_evalIntPoly_le_polyHiB hu 3 1 (by decide) _
    have hcube := cube_diff_seedB_bound hsHat_max hps_max herrS
    have htri : |sHat ^ 3 - ps3Val| ≤ |sHat ^ 3 - psVal ^ 3| + |ps3Val - psVal ^ 3| := by
      calc |sHat ^ 3 - ps3Val| = |(sHat ^ 3 - psVal ^ 3) - (ps3Val - psVal ^ 3)| := by ring_nf
        _ ≤ _ := abs_sub _ _
    have hle := int_div_seedB_le herrS3_cert
    change ((s3DiffB + 3 * mulHi (mulHi (seg.sHatBCert + seg.errSBCert) (seg.sHatBCert + seg.errSBCert))
      seg.errSBCert : Int) : ℝ) / (seedB : ℝ) ≤ (seg.errS3BCert : ℝ) / (seedB : ℝ) at hle
    push_cast at hcube hle; simp only [add_div, mul_div_assoc] at hcube hle
    linarith
  set drhNumB : Int := seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2
  set rhoHatLbB : Int := polyLoB 1 1 seg.prho - 5 * drhNumB
  have hrh2_poly : |prhoVal ^ 2 - seedDiscRRaw sig psVal That| ≤ (seg.errRh2BCert : ℝ) / (seedB : ℝ) := by
    set rh2P : List Int :=
      polySub (polyScale 200 (polyMul seg.prho seg.prho))
        (polyAdd (polyScale 200 seg.pT2Cert)
          (polySub [(150 - seg.sig100) * (seedS ^ 2)] (polyScale 300 seg.pspTCert)))
    have hid : prhoVal ^ 2 - seedDiscRRaw sig psVal That =
        evalIntPoly rh2P u / (((seedS : ℝ) ^ 2) * ((200 : Int) : ℝ)) := by
      dsimp only [rh2P, seedDiscRRaw, sig, prhoVal, psVal, That]
      rw [hpT2, hpspT]
      simp only [evalIntPoly_polySub, evalIntPoly_polyAdd, evalIntPoly_polyScale,
        evalIntPoly_polyMul, evalIntPoly, mul_zero, add_zero]
      push_cast; field_simp [ne_of_gt hSR]; ring
    rw [hid, abs_div, abs_of_pos (mul_pos (pow_pos hSR 2) (by norm_num))]
    exact (abs_evalIntPoly_le_polyHiB hu 2 200 (by decide) rh2P).trans (int_div_seedB_le herrRh2_cert)
  have hdrh_center : |prhoVal ^ 2 - seedDiscRRaw sig sHat That| ≤ (drhNumB : ℝ) / (seedB : ℝ) := by
    have hdiff : seedDiscRRaw sig psVal That - seedDiscRRaw sig sHat That =
        (3 / 2 : ℝ) * (That * (sHat - psVal)) := by unfold seedDiscRRaw; ring
    have hTs : |That * (sHat - psVal)| ≤ ((mulHi seg.pTHiBCert seg.errSBCert : Int) : ℝ) / (seedB : ℝ) := by
      rw [abs_mul]
      exact (mul_le_mul hTMax herrS (abs_nonneg _) (le_trans (abs_nonneg _) hTMax)).trans (mulHi_ge _ _)
    have h32Ts := three_halves_seedB_edivHi hTs
    have htri : |prhoVal ^ 2 - seedDiscRRaw sig sHat That| ≤
        |prhoVal ^ 2 - seedDiscRRaw sig psVal That| +
          |(3 / 2 : ℝ) * (That * (sHat - psVal))| := by
      calc |prhoVal ^ 2 - seedDiscRRaw sig sHat That|
          = |(prhoVal ^ 2 - seedDiscRRaw sig psVal That) +
              (seedDiscRRaw sig psVal That - seedDiscRRaw sig sHat That)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ = _ := by rw [hdiff]
    dsimp only [drhNumB]; push_cast; rw [add_div]; linarith
  have hprho_lo := polyLoB_div_seedB_le_eval hu seg.prho
  have heq_lb : ((polyLoB 1 1 seg.prho : Int) : ℝ) / (seedB : ℝ) - 5 * ((drhNumB : ℝ) / (seedB : ℝ)) =
      (rhoHatLbB : ℝ) / (seedB : ℝ) := by dsimp only [rhoHatLbB]; push_cast; ring
  have hrhoLb_ge : (1 / 10 : ℝ) ≤ ((polyLoB 1 1 seg.prho : Int) : ℝ) / (seedB : ℝ) -
      5 * ((drhNumB : ℝ) / (seedB : ℝ)) := by
    have h1 : (1 / 10 : ℝ) ≤ (rhoHatLbB : ℝ) / (seedB : ℝ) := by
      have hge : seedB / 10 + 1 ≤ rhoHatLbB := hrhoLb_cert
      have hb10 : (1 / 10 : ℝ) ≤ (((seedB / 10 + 1 : Int)) : ℝ) / (seedB : ℝ) := by norm_num [seedB]
      exact hb10.trans (int_div_seedB_le hge)
    linarith
  have hdrh_nn : 0 ≤ (drhNumB : ℝ) / (seedB : ℝ) := le_trans (abs_nonneg _) hdrh_center
  have hdisc_center := disc_sqrt_approx_bound_tf hdrh_nn hrhoLb_ge hprho_lo hdrh_center
  rw [heq_lb] at hdisc_center
  have hlb_pos : 0 < rhoHatLbB := lt_trans (by decide : (0 : Int) < seedB / 10) hrhoLb_cert
  have hrhoHat_err : |Real.sqrt (seedDiscRRaw sig sHat That) - prhoVal| ≤
      ((divHi drhNumB rhoHatLbB : Int) : ℝ) / (seedB : ℝ) :=
    hdisc_center.2.2.trans (divHi_ge drhNumB rhoHatLbB hlb_pos)
  exact ⟨hPiMax, hTMax, hsHat, hs3Max, hqHat, hrhoMax, hriMax, herrS, hrhoHat_err,
    herrS3, hrh2_poly, hdrh_nn, hdisc_center.1⟩

/-- Helper bounding `|ρ(Z) - prho(u)|` and `|ρ(Z)⁻¹ - prhoInv(u)|` on a certified tube. -/
private lemma tube_rho_inv_bounds_of_seg
    {seg : TfSeg} {u sZ Z2 : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    {dsB dTB dT2B drhNumB : Int}
    (hrhoLb_cert : seedB / 10 < polyLoB 1 1 seg.prho - 5 * drhNumB)
    (hrhoTube_posI : 0 < seg.rhoTubeB)
    (hrhoTube_ge_18 : (1 / 10 : ℝ) ≤ (seg.rhoTubeB : ℝ) / (seedB : ℝ))
    (hRZ_pos : 0 < seedDiscRRaw ((seg.sig100 : ℝ) / 100) sZ Z2)
    (hrhoZ_ge : (seg.rhoTubeB : ℝ) / (seedB : ℝ) ≤
      Real.sqrt (seedDiscRRaw ((seg.sig100 : ℝ) / 100) sZ Z2))
    (hrt_sq : ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2 ≤
      (((polyLoB 1 1 seg.prho - 5 * drhNumB : Int)) : ℝ) / (seedB : ℝ) *
        ((((polyLoB 1 1 seg.prho - 5 * drhNumB : Int)) : ℝ) / (seedB : ℝ)))
    (hdrh_nn : 0 ≤ (drhNumB : ℝ) / (seedB : ℝ))
    (hrh2_poly : |(evalIntPoly seg.prho u / (seedS : ℝ)) ^ 2 -
      seedDiscRRaw ((seg.sig100 : ℝ) / 100) (evalIntPoly seg.ps u / (seedS : ℝ))
        (evalIntPoly seg.pT u / (seedS : ℝ))| ≤ (seg.errRh2BCert : ℝ) / (seedB : ℝ))
    (hsHat : |evalIntPoly seg.ps u / (seedS : ℝ)| ≤ (seg.sHatBCert : ℝ) / (seedB : ℝ))
    (hds : |sZ - evalIntPoly seg.ps u / (seedS : ℝ)| ≤ (dsB : ℝ) / (seedB : ℝ))
    (hTMax : |evalIntPoly seg.pT u / (seedS : ℝ)| ≤ (seg.pTHiBCert : ℝ) / (seedB : ℝ))
    (hdT : |Z2 - evalIntPoly seg.pT u / (seedS : ℝ)| ≤ (dTB : ℝ) / (seedB : ℝ))
    (hZ2_sq_diff : |Z2 ^ 2 - (evalIntPoly seg.pT u / (seedS : ℝ)) ^ 2| ≤
      (dT2B : ℝ) / (seedB : ℝ))
    (hriMax : |evalIntPoly seg.prhoInv u / (seedS : ℝ)| ≤ (seg.riMaxBCert : ℝ) / (seedB : ℝ)) :
    |Real.sqrt (seedDiscRRaw ((seg.sig100 : ℝ) / 100) sZ Z2) -
      evalIntPoly seg.prho u / (seedS : ℝ)| ≤
      ((divHi (seg.errRh2BCert + dT2B +
          edivHi (3 * (pmulInt seg.sHatBCert dsB seg.pTHiBCert dTB).2) 2)
        (2 * seg.rhoTubeB) : Int) : ℝ) / (seedB : ℝ) ∧
    |(Real.sqrt (seedDiscRRaw ((seg.sig100 : ℝ) / 100) sZ Z2))⁻¹ -
      evalIntPoly seg.prhoInv u / (seedS : ℝ)| ≤
      ((divHi (polyHiB 2 1 (polySub (polyMul seg.prho seg.prhoInv) [seedS ^ 2]) +
          mulHi seg.riMaxBCert
            (divHi (seg.errRh2BCert + dT2B +
                edivHi (3 * (pmulInt seg.sHatBCert dsB seg.pTHiBCert dTB).2) 2)
              (2 * seg.rhoTubeB)))
        seg.rhoTubeB : Int) : ℝ) / (seedB : ℝ) := by
  have hSR : (0 : ℝ) < (seedS : ℝ) := seedS_pos
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  set sig : ℝ := (seg.sig100 : ℝ) / 100
  set That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
  set psVal : ℝ := evalIntPoly seg.ps u / (seedS : ℝ)
  set prhoVal : ℝ := evalIntPoly seg.prho u / (seedS : ℝ)
  set prhoInvVal : ℝ := evalIntPoly seg.prhoInv u / (seedS : ℝ)
  set rhoHatLbB : Int := polyLoB 1 1 seg.prho - 5 * drhNumB
  set RZ : ℝ := seedDiscRRaw sig sZ Z2
  set rhoZ : ℝ := Real.sqrt RZ
  set dsTB : Int := (pmulInt seg.sHatBCert dsB seg.pTHiBCert dTB).2
  set dRPrho2B : Int := seg.errRh2BCert + dT2B + edivHi (3 * dsTB) 2
  set drhoB : Int := divHi dRPrho2B (2 * seg.rhoTubeB)
  have hdrho : |rhoZ - prhoVal| ≤ (drhoB : ℝ) / (seedB : ℝ) := by
    have hsT_pm := pmulInt_spec hsHat hds hTMax hdT
    have h32sT := three_halves_seedB_edivHi hsT_pm.2
    have hRZ_prho2 : |RZ - prhoVal ^ 2| ≤ (dRPrho2B : ℝ) / (seedB : ℝ) := by
      have hid : RZ - prhoVal ^ 2 =
          -(prhoVal ^ 2 - seedDiscRRaw sig psVal That) +
          (Z2 ^ 2 - That ^ 2) -
          (3 / 2 : ℝ) * (sZ * Z2 - psVal * That) := by
        dsimp only [RZ, seedDiscRRaw]; ring
      rw [hid]
      have t1 := abs_sub (-(prhoVal ^ 2 - seedDiscRRaw sig psVal That) + (Z2 ^ 2 - That ^ 2))
        ((3 / 2 : ℝ) * (sZ * Z2 - psVal * That))
      have t2 := abs_add_le (-(prhoVal ^ 2 - seedDiscRRaw sig psVal That)) (Z2 ^ 2 - That ^ 2)
      rw [abs_neg] at t2
      dsimp only [dRPrho2B]; push_cast; rw [add_div, add_div]; linarith
    have hprho_lo := polyLoB_div_seedB_le_eval hu seg.prho
    have hprho_ge_tube : (seg.rhoTubeB : ℝ) / (seedB : ℝ) ≤ prhoVal := by
      have hrt_sq' : ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2 ≤ ((rhoHatLbB : ℝ) / (seedB : ℝ)) ^ 2 := by
        rwa [sq ((rhoHatLbB : ℝ) / (seedB : ℝ))]
      have hlb_nn : 0 ≤ (rhoHatLbB : ℝ) / (seedB : ℝ) := by
        have h1 : 0 < rhoHatLbB := lt_trans (by decide : (0 : Int) < seedB / 10) hrhoLb_cert
        exact div_nonneg (Int.cast_nonneg (le_of_lt h1)) (le_of_lt hBR)
      have hle_lb : (seg.rhoTubeB : ℝ) / (seedB : ℝ) ≤ (rhoHatLbB : ℝ) / (seedB : ℝ) := by
        have := sq_le_sq.mp hrt_sq'
        rwa [abs_of_nonneg (by linarith), abs_of_nonneg hlb_nn] at this
      have hlb_eq : (rhoHatLbB : ℝ) / (seedB : ℝ) =
          ((polyLoB 1 1 seg.prho : Int) : ℝ) / (seedB : ℝ) - 5 * ((drhNumB : ℝ) / (seedB : ℝ)) := by
        dsimp only [rhoHatLbB]; push_cast; ring
      linarith
    have hsum_ge : ((2 * seg.rhoTubeB : Int) : ℝ) / (seedB : ℝ) ≤ rhoZ + prhoVal := by
      push_cast; rw [mul_div_assoc]; linarith
    have hsum_pos : (0 : ℝ) < ((2 * seg.rhoTubeB : Int) : ℝ) / (seedB : ℝ) :=
      div_pos (Int.cast_pos.mpr (mul_pos (by decide) hrhoTube_posI)) hBR
    have hsum_r_pos : 0 < rhoZ + prhoVal := lt_of_lt_of_le hsum_pos hsum_ge
    have hfac : (rhoZ + prhoVal) * (rhoZ - prhoVal) = RZ - prhoVal ^ 2 := by
      have : rhoZ ^ 2 = RZ := Real.sq_sqrt (le_of_lt hRZ_pos)
      nlinarith
    have habs : (rhoZ + prhoVal) * |rhoZ - prhoVal| ≤ (dRPrho2B : ℝ) / (seedB : ℝ) := by
      calc (rhoZ + prhoVal) * |rhoZ - prhoVal|
          = |rhoZ + prhoVal| * |rhoZ - prhoVal| := by rw [abs_of_pos hsum_r_pos]
        _ = |(rhoZ + prhoVal) * (rhoZ - prhoVal)| := (abs_mul _ _).symm
        _ = |RZ - prhoVal ^ 2| := by rw [hfac]
        _ ≤ _ := hRZ_prho2
    have hdiv : |rhoZ - prhoVal| ≤
        ((dRPrho2B : ℝ) / (seedB : ℝ)) / (((2 * seg.rhoTubeB : Int) : ℝ) / (seedB : ℝ)) := by
      rw [le_div_iff₀ hsum_pos]
      have := mul_le_mul_of_nonneg_right hsum_ge (abs_nonneg (rhoZ - prhoVal))
      linarith
    exact hdiv.trans (divHi_ge dRPrho2B (2 * seg.rhoTubeB) (mul_pos (by decide) hrhoTube_posI))
  set riDiffB : Int := polyHiB 2 1 (polySub (polyMul seg.prho seg.prhoInv) [seedS ^ 2])
  set driB : Int := divHi (riDiffB + mulHi seg.riMaxBCert drhoB) seg.rhoTubeB
  have hdri : |rhoZ⁻¹ - prhoInvVal| ≤ (driB : ℝ) / (seedB : ℝ) := by
    have hri_poly : |prhoVal * prhoInvVal - 1| ≤ (riDiffB : ℝ) / (seedB : ℝ) := by
      have hid : prhoVal * prhoInvVal - 1 =
          evalIntPoly (polySub (polyMul seg.prho seg.prhoInv) [seedS ^ 2]) u /
            (((seedS : ℝ) ^ 2) * ((1 : Int) : ℝ)) := by
        simp only [evalIntPoly_polySub, evalIntPoly_polyMul, evalIntPoly, mul_zero, add_zero]
        dsimp only [prhoVal, prhoInvVal]; push_cast; field_simp [ne_of_gt hSR]
      rw [hid, abs_div, abs_of_pos (mul_pos (pow_pos hSR 2) (by norm_num))]
      exact abs_evalIntPoly_le_polyHiB hu 2 1 (by decide) _
    have hprod_err : |prhoInvVal * (rhoZ - prhoVal)| ≤
        ((mulHi seg.riMaxBCert drhoB : Int) : ℝ) / (seedB : ℝ) := by
      rw [abs_mul]
      exact (mul_le_mul hriMax hdrho (abs_nonneg _) (le_trans (abs_nonneg _) hriMax)).trans (mulHi_ge _ _)
    have hnum_err : |1 - rhoZ * prhoInvVal| ≤
        (((riDiffB + mulHi seg.riMaxBCert drhoB : Int)) : ℝ) / (seedB : ℝ) := by
      have hrew : 1 - rhoZ * prhoInvVal = -(prhoVal * prhoInvVal - 1) - prhoInvVal * (rhoZ - prhoVal) := by ring
      rw [hrew]
      have t1 := abs_sub (-(prhoVal * prhoInvVal - 1)) (prhoInvVal * (rhoZ - prhoVal))
      rw [abs_neg] at t1
      push_cast; rw [add_div]; linarith
    have hrhoZ_pos : 0 < rhoZ := lt_of_lt_of_le (by linarith) hrhoZ_ge
    have hfac : rhoZ * (rhoZ⁻¹ - prhoInvVal) = 1 - rhoZ * prhoInvVal := by
      field_simp [ne_of_gt hrhoZ_pos]
    have habs : rhoZ * |rhoZ⁻¹ - prhoInvVal| ≤
        (((riDiffB + mulHi seg.riMaxBCert drhoB : Int)) : ℝ) / (seedB : ℝ) := by
      calc rhoZ * |rhoZ⁻¹ - prhoInvVal|
          = |rhoZ * (rhoZ⁻¹ - prhoInvVal)| := by rw [abs_mul, abs_of_pos hrhoZ_pos]
        _ = |1 - rhoZ * prhoInvVal| := by rw [hfac]
        _ ≤ _ := hnum_err
    have hrt_pos : (0 : ℝ) < (seg.rhoTubeB : ℝ) / (seedB : ℝ) := by linarith
    have hdiv : |rhoZ⁻¹ - prhoInvVal| ≤
        ((((riDiffB + mulHi seg.riMaxBCert drhoB : Int)) : ℝ) / (seedB : ℝ)) /
          ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) := by
      rw [le_div_iff₀ hrt_pos]
      have := mul_le_mul_of_nonneg_right hrhoZ_ge (abs_nonneg (rhoZ⁻¹ - prhoInvVal))
      linarith
    exact hdiv.trans (divHi_ge (riDiffB + mulHi seg.riMaxBCert drhoB) seg.rhoTubeB hrhoTube_posI)
  exact ⟨hdrho, hdri⟩

/-- Helper bounding box membership, `s(Z) - ps(u)`, `s(Z)^3 - ps3(u)`, and `R(Z)` on the tube. -/
private lemma tube_box_and_s_bounds_of_seg
    {seg : TfSeg} {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (hrCap_pos : 0 < seg.rCapB)
    (hwTube : edivHi (9 * seedB) 16 ≤ polyLoB 1 1 seg.pW - 8 * seg.rCapB ∧
      polyHiB 1 1 seg.pW + 8 * seg.rCapB ≤ 8 * seedB)
    (hpiTube : edivHi seedB 5 ≤ polyLoB 1 1 seg.pPi - seg.rCapB ∧
      seg.pPiHiBCert + seg.rCapB ≤ 4 * seedB)
    (htTube : -(edivLo seedB 5) ≤ polyLoB 1 1 seg.pT - edivHi seg.rCapB 2 ∧
      seg.pTHiBCert + edivHi seg.rCapB 2 ≤ edivLo (11 * seedB) 10)
    (hwSqrt : (3 * seedB) / 4 ≤ seg.wSqrtB ∧
      mulHi seg.wSqrtB seg.wSqrtB ≤ polyLoB 1 1 seg.pW - 8 * seg.rCapB)
    (hPiMax : |evalIntPoly seg.pPi u / (seedS : ℝ)| ≤ (seg.pPiHiBCert : ℝ) / (seedB : ℝ))
    (hTMax : |evalIntPoly seg.pT u / (seedS : ℝ)| ≤ (seg.pTHiBCert : ℝ) / (seedB : ℝ))
    (herrS : |(Real.sqrt (evalIntPoly seg.pW u / (seedS : ℝ)))⁻¹ -
      evalIntPoly seg.ps u / (seedS : ℝ)| ≤ (seg.errSBCert : ℝ) / (seedB : ℝ))
    (herrS3 : |((Real.sqrt (evalIntPoly seg.pW u / (seedS : ℝ)))⁻¹) ^ 3 -
      evalIntPoly seg.ps3 u / (seedS : ℝ)| ≤ (seg.errS3BCert : ℝ) / (seedB : ℝ))
    {rhoHatLbB : Int}
    (hRhat_ge : ((rhoHatLbB : ℝ) / (seedB : ℝ)) ^ 2 ≤
      seedDiscRRaw ((seg.sig100 : ℝ) / 100)
        ((Real.sqrt (evalIntPoly seg.pW u / (seedS : ℝ)))⁻¹)
        (evalIntPoly seg.pT u / (seedS : ℝ)))
    (hrhoTube_cert :
      let sTubeB : Int := divHi seedB seg.wSqrtB
      let sTube3B : Int := mulHi sTubeB (mulHi sTubeB sTubeB)
      let dsMoveB : Int := edivHi (mulHi sTube3B (8 * seg.rCapB)) 2
      let dTB : Int := edivHi seg.rCapB 2
      let dT2B : Int := (pmulInt seg.pTHiBCert dTB seg.pTHiBCert dTB).2
      let rMoveB : Int :=
        dT2B + edivHi (3 * (mulHi seg.pTHiBCert dsMoveB + mulHi sTubeB dTB)) 2
      edivHi seedB 10 ≤ seg.rhoTubeB ∧
      mulHi seg.rhoTubeB seg.rhoTubeB ≤ edivLo (rhoHatLbB * rhoHatLbB) seedB - rMoveB)
    (Z : Vec3)
    (hdW : |Z 0 - evalIntPoly seg.pW u / (seedS : ℝ)| ≤ ((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ))
    (hdPi : |Z 1 - evalIntPoly seg.pPi u / (seedS : ℝ)| ≤ (seg.rCapB : ℝ) / (seedB : ℝ))
    (hdT : |Z 2 - evalIntPoly seg.pT u / (seedS : ℝ)| ≤ ((edivHi seg.rCapB 2 : Int) : ℝ) / (seedB : ℝ)) :
    let sig : ℝ := (seg.sig100 : ℝ) / 100
    let sTubeB : Int := divHi seedB seg.wSqrtB
    let sTube3B : Int := mulHi sTubeB (mulHi sTubeB sTubeB)
    let dsMoveB : Int := edivHi (mulHi sTube3B (8 * seg.rCapB)) 2
    let dsB : Int := seg.errSBCert + dsMoveB
    let ds3B : Int := seg.errS3BCert + 3 * mulHi (mulHi sTubeB sTubeB) dsMoveB
    let dTB : Int := edivHi seg.rCapB 2
    let dT2B : Int := (pmulInt seg.pTHiBCert dTB seg.pTHiBCert dTB).2
    (1 / 2 : ℝ) ≤ Z 0 ∧ Z 0 ≤ 8 ∧
    (1 / 5 : ℝ) ≤ Z 1 ∧ Z 1 ≤ 4 ∧
    (-1 / 5 : ℝ) ≤ Z 2 ∧ Z 2 ≤ 11 / 10 ∧
    0 < Z 0 ∧
    (1 / 100 : ℝ) ≤ seedDiscRRaw sig ((Real.sqrt (Z 0))⁻¹) (Z 2) ∧
    0 < seedDiscRRaw sig ((Real.sqrt (Z 0))⁻¹) (Z 2) ∧
    |(Real.sqrt (Z 0))⁻¹ - evalIntPoly seg.ps u / (seedS : ℝ)| ≤ (dsB : ℝ) / (seedB : ℝ) ∧
    |((Real.sqrt (Z 0))⁻¹) ^ 3 - evalIntPoly seg.ps3 u / (seedS : ℝ)| ≤ (ds3B : ℝ) / (seedB : ℝ) ∧
    0 < seg.rhoTubeB ∧
    (1 / 10 : ℝ) ≤ (seg.rhoTubeB : ℝ) / (seedB : ℝ) ∧
    (seg.rhoTubeB : ℝ) / (seedB : ℝ) ≤
      Real.sqrt (seedDiscRRaw sig ((Real.sqrt (Z 0))⁻¹) (Z 2)) ∧
    ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2 ≤
      ((rhoHatLbB : ℝ) / (seedB : ℝ)) * ((rhoHatLbB : ℝ) / (seedB : ℝ)) ∧
    |(Z 2) ^ 2 - (evalIntPoly seg.pT u / (seedS : ℝ)) ^ 2| ≤ (dT2B : ℝ) / (seedB : ℝ) := by
  dsimp only at hrhoTube_cert ⊢
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have hB : (0 : Int) < seedB := by decide
  set sig : ℝ := (seg.sig100 : ℝ) / 100
  set What : ℝ := evalIntPoly seg.pW u / (seedS : ℝ)
  set Pihat : ℝ := evalIntPoly seg.pPi u / (seedS : ℝ)
  set That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
  set psVal : ℝ := evalIntPoly seg.ps u / (seedS : ℝ)
  set ps3Val : ℝ := evalIntPoly seg.ps3 u / (seedS : ℝ)
  set sHat : ℝ := (Real.sqrt What)⁻¹
  set dTB : Int := edivHi seg.rCapB 2
  set sTubeB : Int := divHi seedB seg.wSqrtB
  set sTube3B : Int := mulHi sTubeB (mulHi sTubeB sTubeB)
  set dsMoveB : Int := edivHi (mulHi sTube3B (8 * seg.rCapB)) 2
  set dsB : Int := seg.errSBCert + dsMoveB
  set ds3B : Int := seg.errS3BCert + 3 * mulHi (mulHi sTubeB sTubeB) dsMoveB
  have hpW_lo := polyLoB_div_seedB_le_eval hu seg.pW
  have hpW_hi := (le_abs_self What).trans (abs_evalIntPoly_div_seedS_le hu (le_refl (polyHiB 1 1 seg.pW)))
  have hpPi_lo := polyLoB_div_seedB_le_eval hu seg.pPi
  have hpT_lo := polyLoB_div_seedB_le_eval hu seg.pT
  have hwTubeLo_ge : (9 / 16 : ℝ) ≤ (((polyLoB 1 1 seg.pW - 8 * seg.rCapB : Int)) : ℝ) / (seedB : ℝ) := by
    have h1 : (9 / 16 : ℝ) ≤ ((edivHi (9 * seedB) 16 : Int) : ℝ) / (seedB : ℝ) := by
      norm_num [edivHi, seedB]
    exact h1.trans (int_div_seedB_le hwTube.1)
  have hWhat_ge_tube : (((polyLoB 1 1 seg.pW - 8 * seg.rCapB : Int)) : ℝ) / (seedB : ℝ) ≤ What := by
    have hrCapR_pos : (0 : ℝ) < (seg.rCapB : ℝ) / (seedB : ℝ) :=
      div_pos (Int.cast_pos.mpr hrCap_pos) hBR
    have : (((polyLoB 1 1 seg.pW - 8 * seg.rCapB : Int)) : ℝ) / (seedB : ℝ) =
        ((polyLoB 1 1 seg.pW : Int) : ℝ) / (seedB : ℝ) - 8 * ((seg.rCapB : ℝ) / (seedB : ℝ)) := by
      push_cast; ring
    linarith
  have hZ0_lo_tube : (((polyLoB 1 1 seg.pW - 8 * seg.rCapB : Int)) : ℝ) / (seedB : ℝ) ≤ Z 0 := by
    have h1 := (abs_le.mp hdW).1
    have h2 : (((polyLoB 1 1 seg.pW - 8 * seg.rCapB : Int)) : ℝ) / (seedB : ℝ) =
        ((polyLoB 1 1 seg.pW : Int) : ℝ) / (seedB : ℝ) - ((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ) := by
      push_cast; ring
    linarith
  have hZ0_916 : (9 / 16 : ℝ) ≤ Z 0 := hwTubeLo_ge.trans hZ0_lo_tube
  have hZ0_half : (1 / 2 : ℝ) ≤ Z 0 := by linarith
  have hZ0_pos : 0 < Z 0 := by linarith
  have hZ0_hi : Z 0 ≤ 8 := by
    have h1 := (abs_le.mp hdW).2
    have h2 := int_div_seedB_le hwTube.2
    have h3 : (((polyHiB 1 1 seg.pW + 8 * seg.rCapB : Int)) : ℝ) / (seedB : ℝ) =
        ((polyHiB 1 1 seg.pW : Int) : ℝ) / (seedB : ℝ) + ((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ) := by
      push_cast; ring
    have h4 : ((8 * seedB : Int) : ℝ) / (seedB : ℝ) = 8 := by norm_num [seedB]
    rw [h3, h4] at h2; linarith
  have hZ1_lo : (1 / 5 : ℝ) ≤ Z 1 := by
    have h1 := (abs_le.mp hdPi).1
    have h2 := int_div_seedB_le hpiTube.1
    have h3 : (1 / 5 : ℝ) ≤ ((edivHi seedB 5 : Int) : ℝ) / (seedB : ℝ) := by
      norm_num [edivHi, seedB]
    push_cast at h2; rw [sub_div] at h2; linarith
  have hZ1_hi : Z 1 ≤ 4 := by
    have h1 := (abs_le.mp hdPi).2
    have h2 := int_div_seedB_le hpiTube.2
    have h3 : ((4 * seedB : Int) : ℝ) / (seedB : ℝ) = 4 := by norm_num [seedB]
    rw [h3] at h2; push_cast at h2; rw [add_div] at h2
    have hPi_le := (le_abs_self Pihat).trans hPiMax
    linarith
  have hZ2_lo : (-1 / 5 : ℝ) ≤ Z 2 := by
    have h1 := (abs_le.mp hdT).1
    dsimp only [That] at h1
    have h2 : (-1 / 5 : ℝ) ≤ ((polyLoB 1 1 seg.pT - dTB : Int) : ℝ) / (seedB : ℝ) :=
      le_trans (by norm_num [edivLo, seedB]) (int_div_seedB_le htTube.1)
    push_cast at h2; rw [sub_div] at h2; linarith
  have hZ2_hi : Z 2 ≤ (11 / 10 : ℝ) := by
    have h1 := (abs_le.mp hdT).2
    have h2 := int_div_seedB_le htTube.2
    have h3 : ((edivLo (11 * seedB) 10 : Int) : ℝ) / (seedB : ℝ) ≤ (11 / 10 : ℝ) := by
      norm_num [edivLo, seedB]
    change ((seg.pTHiBCert + dTB : Int) : ℝ) / (seedB : ℝ) ≤
      ((edivLo (11 * seedB) 10 : Int) : ℝ) / (seedB : ℝ) at h2
    push_cast at h2; rw [add_div] at h2
    have hT_le := (le_abs_self That).trans hTMax
    linarith
  have hwSqrt_posI : 0 < seg.wSqrtB := lt_of_lt_of_le (by decide : (0 : Int) < (3 * seedB) / 4) hwSqrt.1
  have hwSqrt_pos : (0 : ℝ) < (seg.wSqrtB : ℝ) / (seedB : ℝ) := div_pos (Int.cast_pos.mpr hwSqrt_posI) hBR
  have hwSqrt_sq_le : ((seg.wSqrtB : ℝ) / (seedB : ℝ)) ^ 2 ≤
      (((polyLoB 1 1 seg.pW - 8 * seg.rCapB : Int)) : ℝ) / (seedB : ℝ) := by
    rw [sq]; exact (mulHi_ge seg.wSqrtB seg.wSqrtB).trans (int_div_seedB_le hwSqrt.2)
  have hsTube_ge : ((seg.wSqrtB : ℝ) / (seedB : ℝ))⁻¹ ≤ (sTubeB : ℝ) / (seedB : ℝ) := by
    have heq : ((seg.wSqrtB : ℝ) / (seedB : ℝ))⁻¹ =
        ((seedB : ℝ) / (seedB : ℝ)) / ((seg.wSqrtB : ℝ) / (seedB : ℝ)) := by
      rw [div_self (ne_of_gt hBR), one_div]
    rw [heq]; exact divHi_ge seedB seg.wSqrtB hwSqrt_posI
  obtain ⟨hsZ_tube, hsHat_tube, hds_move_raw⟩ := tube_inv_sqrt_move_bound hwSqrt_pos
    (hwSqrt_sq_le.trans hZ0_lo_tube) (hwSqrt_sq_le.trans hWhat_ge_tube) hsTube_ge hdW
  set sZ : ℝ := (Real.sqrt (Z 0))⁻¹
  have hsZ_pos : 0 < sZ := inv_pos.mpr (Real.sqrt_pos.mpr hZ0_pos)
  have hsHat_pos : 0 < sHat := inv_pos.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (hwTubeLo_ge.trans hWhat_ge_tube)))
  have hds_move : |sZ - sHat| ≤ (dsMoveB : ℝ) / (seedB : ℝ) := by
    have hsTube_nn : (0 : ℝ) ≤ (sTubeB : ℝ) / (seedB : ℝ) := le_trans (le_of_lt hsZ_pos) hsZ_tube
    have hs3 : ((sTubeB : ℝ) / (seedB : ℝ)) ^ 3 ≤ (sTube3B : ℝ) / (seedB : ℝ) := by
      have h2 : ((sTubeB : ℝ) / (seedB : ℝ)) ^ 2 ≤ ((mulHi sTubeB sTubeB : Int) : ℝ) / (seedB : ℝ) := by
        rw [sq]; exact mulHi_ge _ _
      calc ((sTubeB : ℝ) / (seedB : ℝ)) ^ 3
          = ((sTubeB : ℝ) / (seedB : ℝ)) * ((sTubeB : ℝ) / (seedB : ℝ)) ^ 2 := by ring
        _ ≤ ((sTubeB : ℝ) / (seedB : ℝ)) * (((mulHi sTubeB sTubeB : Int) : ℝ) / (seedB : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 hsTube_nn
        _ ≤ (sTube3B : ℝ) / (seedB : ℝ) := mulHi_ge _ _
    have hm : ((sTubeB : ℝ) / (seedB : ℝ)) ^ 3 * (((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ)) ≤
        ((mulHi sTube3B (8 * seg.rCapB) : Int) : ℝ) / (seedB : ℝ) :=
      (mul_le_mul_of_nonneg_right hs3 (le_of_lt (div_pos (Int.cast_pos.mpr (mul_pos (by decide) hrCap_pos)) hBR))).trans
        (mulHi_ge _ _)
    have hnn_prod : 0 ≤ ((sTubeB : ℝ) / (seedB : ℝ)) ^ 3 * (((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ)) :=
      mul_nonneg (pow_nonneg hsTube_nn 3) (le_of_lt (div_pos (Int.cast_pos.mpr (mul_pos (by decide) hrCap_pos)) hBR))
    have hhalf := inv_scale_seedB_edivHi (d := 2) (by decide)
      (a := ((sTubeB : ℝ) / (seedB : ℝ)) ^ 3 * (((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ)))
      (by rw [abs_of_nonneg hnn_prod]; exact hm)
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hnn_prod)] at hhalf
    calc |sZ - sHat| ≤ (1 / 2 : ℝ) * (((sTubeB : ℝ) / (seedB : ℝ)) ^ 3 *
            (((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ))) := by linarith
      _ ≤ (dsMoveB : ℝ) / (seedB : ℝ) := hhalf
  have hds : |sZ - psVal| ≤ (dsB : ℝ) / (seedB : ℝ) := by
    have htri : |sZ - psVal| ≤ |sHat - psVal| + |sZ - sHat| := by
      calc |sZ - psVal| = |(sHat - psVal) + (sZ - sHat)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    dsimp only [dsB]; push_cast; rw [add_div]; linarith
  have hds3 : |sZ ^ 3 - ps3Val| ≤ (ds3B : ℝ) / (seedB : ℝ) := by
    have hsZ_abs : |sZ| ≤ (sTubeB : ℝ) / (seedB : ℝ) := by rw [abs_of_pos hsZ_pos]; exact hsZ_tube
    have hsHat_abs : |sHat| ≤ (sTubeB : ℝ) / (seedB : ℝ) := by rw [abs_of_pos hsHat_pos]; exact hsHat_tube
    have hcube := cube_diff_seedB_bound hsZ_abs hsHat_abs hds_move
    have htri : |sZ ^ 3 - ps3Val| ≤ |sHat ^ 3 - ps3Val| + |sZ ^ 3 - sHat ^ 3| := by
      calc |sZ ^ 3 - ps3Val| = |(sHat ^ 3 - ps3Val) + (sZ ^ 3 - sHat ^ 3)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    dsimp only [ds3B]; push_cast at hcube ⊢; simp only [add_div, mul_div_assoc] at hcube ⊢; linarith
  set RZ : ℝ := seedDiscRRaw sig sZ (Z 2)
  set dT2B : Int := (pmulInt seg.pTHiBCert dTB seg.pTHiBCert dTB).2
  set rMoveB : Int := dT2B + edivHi (3 * (mulHi seg.pTHiBCert dsMoveB + mulHi sTubeB dTB)) 2
  have hT2_pm := pmulInt_spec hTMax hdT hTMax hdT
  have hZ2_sq_diff : |(Z 2) ^ 2 - That ^ 2| ≤ (dT2B : ℝ) / (seedB : ℝ) := by rw [sq, sq]; exact hT2_pm.2
  have hR_move : |RZ - seedDiscRRaw sig sHat That| ≤ (rMoveB : ℝ) / (seedB : ℝ) := by
    have hid : RZ - seedDiscRRaw sig sHat That =
        ((Z 2) ^ 2 - That ^ 2) - (3 / 2 : ℝ) * (That * (sZ - sHat) + sZ * (Z 2 - That)) := by
      dsimp only [RZ, seedDiscRRaw]; ring
    rw [hid]
    have hp1 : |That * (sZ - sHat)| ≤ ((mulHi seg.pTHiBCert dsMoveB : Int) : ℝ) / (seedB : ℝ) := by
      rw [abs_mul]
      exact (mul_le_mul hTMax hds_move (abs_nonneg _) (le_trans (abs_nonneg _) hTMax)).trans (mulHi_ge _ _)
    have hp2 : |sZ * (Z 2 - That)| ≤ ((mulHi sTubeB dTB : Int) : ℝ) / (seedB : ℝ) := by
      rw [abs_mul, abs_of_pos hsZ_pos]
      exact (mul_le_mul hsZ_tube hdT (abs_nonneg _) (le_trans (le_of_lt hsZ_pos) hsZ_tube)).trans (mulHi_ge _ _)
    have hsum12 : |That * (sZ - sHat) + sZ * (Z 2 - That)| ≤
        (((mulHi seg.pTHiBCert dsMoveB + mulHi sTubeB dTB : Int)) : ℝ) / (seedB : ℝ) := by
      have := abs_add_le (That * (sZ - sHat)) (sZ * (Z 2 - That))
      push_cast; rw [add_div]; linarith
    have h32 := three_halves_seedB_edivHi hsum12
    have htri := abs_sub ((Z 2) ^ 2 - That ^ 2) ((3 / 2 : ℝ) * (That * (sZ - sHat) + sZ * (Z 2 - That)))
    dsimp only [rMoveB]; push_cast; rw [add_div]; linarith
  have hlo_sq : ((edivLo (rhoHatLbB * rhoHatLbB) seedB : Int) : ℝ) / (seedB : ℝ) ≤
      ((rhoHatLbB : ℝ) / (seedB : ℝ)) ^ 2 := by
    have h1 := div_le_div_of_nonneg_right (edivLo_le_div (rhoHatLbB * rhoHatLbB) seedB hB) (le_of_lt hBR)
    have h2 : (((rhoHatLbB * rhoHatLbB : Int) : ℝ) / (seedB : ℝ)) / (seedB : ℝ) =
        ((rhoHatLbB : ℝ) / (seedB : ℝ)) ^ 2 := by push_cast; ring
    rwa [h2] at h1
  have hcert_le := int_div_seedB_le hrhoTube_cert.2
  change ((mulHi seg.rhoTubeB seg.rhoTubeB : Int) : ℝ) / (seedB : ℝ) ≤
    (((edivLo (rhoHatLbB * rhoHatLbB) seedB - rMoveB : Int)) : ℝ) / (seedB : ℝ) at hcert_le
  push_cast at hcert_le; rw [sub_div] at hcert_le
  have hrt_mul : ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2 ≤
      ((mulHi seg.rhoTubeB seg.rhoTubeB : Int) : ℝ) / (seedB : ℝ) := by
    rw [sq]; exact mulHi_ge _ _
  have hRZ_ge_rhoTubeSq : ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2 ≤ RZ := by
    have hm_abs := (abs_le.mp hR_move).1
    linarith
  have hrhoTube_ge_18 : (1 / 10 : ℝ) ≤ (seg.rhoTubeB : ℝ) / (seedB : ℝ) := by
    have hb10 : (1 / 10 : ℝ) ≤ ((edivHi seedB 10 : Int) : ℝ) / (seedB : ℝ) := by norm_num [edivHi, seedB]
    exact hb10.trans (int_div_seedB_le hrhoTube_cert.1)
  have hrhoTube_posI : 0 < seg.rhoTubeB :=
    lt_of_lt_of_le (by decide : (0 : Int) < edivHi seedB 10) hrhoTube_cert.1
  have hRZ_164 : (1 / 100 : ℝ) ≤ RZ := by
    have hsq18 : (1 / 100 : ℝ) ≤ ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2 := by
      calc (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 := by norm_num
        _ ≤ ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) hrhoTube_ge_18 2
    exact hsq18.trans hRZ_ge_rhoTubeSq
  have hRZ_pos : 0 < RZ := lt_of_lt_of_le (by norm_num) hRZ_164
  have hrhoZ_ge : (seg.rhoTubeB : ℝ) / (seedB : ℝ) ≤ Real.sqrt RZ := by
    rw [← Real.sqrt_sq (le_trans (by norm_num) hrhoTube_ge_18)]
    exact Real.sqrt_le_sqrt hRZ_ge_rhoTubeSq
  have hrt_sq_mul : ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2 ≤
      ((rhoHatLbB : ℝ) / (seedB : ℝ)) * ((rhoHatLbB : ℝ) / (seedB : ℝ)) := by
    have hrMove_nn : (0 : ℝ) ≤ (rMoveB : ℝ) / (seedB : ℝ) := le_trans (abs_nonneg _) hR_move
    rw [← sq ((rhoHatLbB : ℝ) / (seedB : ℝ))]
    calc ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2
        ≤ ((mulHi seg.rhoTubeB seg.rhoTubeB : Int) : ℝ) / (seedB : ℝ) := hrt_mul
      _ ≤ ((edivLo (rhoHatLbB * rhoHatLbB) seedB : Int) : ℝ) / (seedB : ℝ) -
            (rMoveB : ℝ) / (seedB : ℝ) := hcert_le
      _ ≤ ((edivLo (rhoHatLbB * rhoHatLbB) seedB : Int) : ℝ) / (seedB : ℝ) := sub_le_self _ hrMove_nn
      _ ≤ ((rhoHatLbB : ℝ) / (seedB : ℝ)) ^ 2 := hlo_sq
  exact ⟨hZ0_half, hZ0_hi, hZ1_lo, hZ1_hi, hZ2_lo, hZ2_hi, hZ0_pos, hRZ_164, hRZ_pos,
    hds, hds3, hrhoTube_posI, hrhoTube_ge_18, hrhoZ_ge, hrt_sq_mul, hZ2_sq_diff⟩

/-- Tube-point bounds around `Yhat(u)` for a certified segment `seg` at any `u ∈ [-1, 1]`. -/
private lemma tube_point_bounds_of_seg
    {seg : TfSeg} {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (hrCap_pos : 0 < seg.rCapB)
    (hpPiHi : polyHiB 1 1 seg.pPi ≤ seg.pPiHiBCert)
    (hpTHi : polyHiB 1 1 seg.pT ≤ seg.pTHiBCert)
    (hwTube : edivHi (9 * seedB) 16 ≤ polyLoB 1 1 seg.pW - 8 * seg.rCapB ∧
      polyHiB 1 1 seg.pW + 8 * seg.rCapB ≤ 8 * seedB)
    (hpiTube : edivHi seedB 5 ≤ polyLoB 1 1 seg.pPi - seg.rCapB ∧
      seg.pPiHiBCert + seg.rCapB ≤ 4 * seedB)
    (htTube : -(edivLo seedB 5) ≤ polyLoB 1 1 seg.pT - edivHi seg.rCapB 2 ∧
      seg.pTHiBCert + edivHi seg.rCapB 2 ≤ edivLo (11 * seedB) 10)
    (hwSqrt : (3 * seedB) / 4 ≤ seg.wSqrtB ∧
      mulHi seg.wSqrtB seg.wSqrtB ≤ polyLoB 1 1 seg.pW - 8 * seg.rCapB)
    (hpsPos : polyPos seg.ps = true)
    (hps2 : seg.ps2Cert = polyMul seg.ps seg.ps)
    (hpspT : seg.pspTCert = polyMul seg.ps seg.pT)
    (hpT2 : seg.pT2Cert = polyMul seg.pT seg.pT)
    (herrS_cert :
      edivHi (4 * polyHiB 3 1 (polySub (polyMul seg.pW seg.ps2Cert) [seedS ^ 3])) 3 ≤ seg.errSBCert ∧
      polyHiB 1 1 seg.ps ≤ seg.sHatBCert)
    (herrS3_cert :
      polyHiB 3 1 (polySub (polyScale (seedS ^ 2) seg.ps3) (polyMul seg.ps seg.ps2Cert)) +
        3 * mulHi (mulHi (seg.sHatBCert + seg.errSBCert) (seg.sHatBCert + seg.errSBCert))
          seg.errSBCert ≤ seg.errS3BCert)
    (hmax_certs :
      polyHiB 1 1 seg.pq ≤ seg.qHatBCert ∧
      polyHiB 1 1 seg.prho ≤ seg.rhoMaxBCert ∧
      polyHiB 1 1 seg.prhoInv ≤ seg.riMaxBCert ∧
      polyHiB 1 1 seg.ps3 ≤ seg.s3MaxBCert)
    (herrRh2_cert :
      polyHiB 2 200
        (polySub (polyScale 200 (polyMul seg.prho seg.prho))
          (polyAdd (polyScale 200 seg.pT2Cert)
            (polySub [(150 - seg.sig100) * (seedS ^ 2)] (polyScale 300 seg.pspTCert)))) ≤
        seg.errRh2BCert)
    (hrhoLb_cert :
      seedB / 10 < polyLoB 1 1 seg.prho -
        5 * (seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2))
    (hrhoTube_cert :
      let sTubeB : Int := divHi seedB seg.wSqrtB
      let sTube3B : Int := mulHi sTubeB (mulHi sTubeB sTubeB)
      let dsMoveB : Int := edivHi (mulHi sTube3B (8 * seg.rCapB)) 2
      let dTB : Int := edivHi seg.rCapB 2
      let dT2B : Int := (pmulInt seg.pTHiBCert dTB seg.pTHiBCert dTB).2
      let rMoveB : Int :=
        dT2B + edivHi (3 * (mulHi seg.pTHiBCert dsMoveB + mulHi sTubeB dTB)) 2
      let rhoHatLbB : Int :=
        polyLoB 1 1 seg.prho -
          5 * (seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2)
      edivHi seedB 10 ≤ seg.rhoTubeB ∧
      mulHi seg.rhoTubeB seg.rhoTubeB ≤ edivLo (rhoHatLbB * rhoHatLbB) seedB - rMoveB) :
    let sig : ℝ := (seg.sig100 : ℝ) / 100
    let What : ℝ := evalIntPoly seg.pW u / (seedS : ℝ)
    let Pihat : ℝ := evalIntPoly seg.pPi u / (seedS : ℝ)
    let That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
    let psVal : ℝ := evalIntPoly seg.ps u / (seedS : ℝ)
    let ps3Val : ℝ := evalIntPoly seg.ps3 u / (seedS : ℝ)
    let prhoVal : ℝ := evalIntPoly seg.prho u / (seedS : ℝ)
    let prhoInvVal : ℝ := evalIntPoly seg.prhoInv u / (seedS : ℝ)
    let pqVal : ℝ := evalIntPoly seg.pq u / (seedS : ℝ)
    let drhNumB : Int := seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2
    let rhoHatLbB : Int := polyLoB 1 1 seg.prho - 5 * drhNumB
    let sTubeB : Int := divHi seedB seg.wSqrtB
    let sTube3B : Int := mulHi sTubeB (mulHi sTubeB sTubeB)
    let dsMoveB : Int := edivHi (mulHi sTube3B (8 * seg.rCapB)) 2
    let dsB : Int := seg.errSBCert + dsMoveB
    let ds3B : Int := seg.errS3BCert + 3 * mulHi (mulHi sTubeB sTubeB) dsMoveB
    let dTB : Int := edivHi seg.rCapB 2
    let dsTB : Int := (pmulInt seg.sHatBCert dsB seg.pTHiBCert dTB).2
    let dT2B : Int := (pmulInt seg.pTHiBCert dTB seg.pTHiBCert dTB).2
    let dRPrho2B : Int := seg.errRh2BCert + dT2B + edivHi (3 * dsTB) 2
    let drhoB : Int := divHi dRPrho2B (2 * seg.rhoTubeB)
    let riDiffB : Int := polyHiB 2 1 (polySub (polyMul seg.prho seg.prhoInv) [seedS ^ 2])
    let driB : Int := divHi (riDiffB + mulHi seg.riMaxBCert drhoB) seg.rhoTubeB
    (|Pihat| ≤ (seg.pPiHiBCert : ℝ) / (seedB : ℝ) ∧
     |That| ≤ (seg.pTHiBCert : ℝ) / (seedB : ℝ) ∧
     |psVal| ≤ (seg.sHatBCert : ℝ) / (seedB : ℝ) ∧
     |ps3Val| ≤ (seg.s3MaxBCert : ℝ) / (seedB : ℝ) ∧
     |pqVal| ≤ (seg.qHatBCert : ℝ) / (seedB : ℝ) ∧
     |prhoVal| ≤ (seg.rhoMaxBCert : ℝ) / (seedB : ℝ) ∧
     |prhoInvVal| ≤ (seg.riMaxBCert : ℝ) / (seedB : ℝ) ∧
     |(Real.sqrt What)⁻¹ - psVal| ≤ (seg.errSBCert : ℝ) / (seedB : ℝ) ∧
     |Real.sqrt (seedDiscRRaw sig ((Real.sqrt What)⁻¹) That) - prhoVal| ≤
       ((divHi drhNumB rhoHatLbB : Int) : ℝ) / (seedB : ℝ)) ∧
    (∀ Z : Vec3,
      |Z 0 - What| ≤ ((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ) →
      |Z 1 - Pihat| ≤ (seg.rCapB : ℝ) / (seedB : ℝ) →
      |Z 2 - That| ≤ (dTB : ℝ) / (seedB : ℝ) →
      (1 / 2 : ℝ) ≤ Z 0 ∧ Z 0 ≤ 8 ∧
      (1 / 5 : ℝ) ≤ Z 1 ∧ Z 1 ≤ 4 ∧
      (-1 / 5 : ℝ) ≤ Z 2 ∧ Z 2 ≤ 11 / 10 ∧
      0 < Z 0 ∧
      ((1 / 100 : ℝ) ≤ seedDiscRRaw sig ((Real.sqrt (Z 0))⁻¹) (Z 2) ∧
       ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2 ≤ seedDiscRRaw sig ((Real.sqrt (Z 0))⁻¹) (Z 2)) ∧
      0 < seedDiscRRaw sig ((Real.sqrt (Z 0))⁻¹) (Z 2) ∧
      |(Real.sqrt (Z 0))⁻¹ - psVal| ≤ (dsB : ℝ) / (seedB : ℝ) ∧
      |((Real.sqrt (Z 0))⁻¹) ^ 3 - ps3Val| ≤ (ds3B : ℝ) / (seedB : ℝ) ∧
      |Real.sqrt (seedDiscRRaw sig ((Real.sqrt (Z 0))⁻¹) (Z 2)) - prhoVal| ≤
        (drhoB : ℝ) / (seedB : ℝ) ∧
      |(Real.sqrt (seedDiscRRaw sig ((Real.sqrt (Z 0))⁻¹) (Z 2)))⁻¹ - prhoInvVal| ≤
        (driB : ℝ) / (seedB : ℝ)) := by
  obtain ⟨hPiMax, hTMax, hsHat, hs3Max, hqHat, hrhoMax, hriMax, herrS, hrhoHat_err,
    herrS3, hrh2_poly, hdrh_nn, hRhat_ge⟩ :=
    center_bounds_of_seg hu hrCap_pos hpPiHi hpTHi hwTube.1 hpsPos hps2 hpspT hpT2
      herrS_cert herrS3_cert hmax_certs herrRh2_cert hrhoLb_cert
  refine ⟨⟨hPiMax, hTMax, hsHat, hs3Max, hqHat, hrhoMax, hriMax, herrS, hrhoHat_err⟩, ?_⟩
  intro Z hdW hdPi hdT
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, hds, hds3,
    hrhoTube_posI, hrhoTube_ge_18, hrhoZ_ge, hrt_sq_mul, hZ2_sq_diff⟩ :=
    tube_box_and_s_bounds_of_seg hu hrCap_pos hwTube hpiTube htTube hwSqrt
      hPiMax hTMax herrS herrS3 hRhat_ge hrhoTube_cert Z hdW hdPi hdT
  obtain ⟨hdrho, hdri⟩ :=
    tube_rho_inv_bounds_of_seg hu hrhoLb_cert hrhoTube_posI hrhoTube_ge_18
      b8 hrhoZ_ge hrt_sq_mul hdrh_nn hrh2_poly hsHat hds hTMax hdT hZ2_sq_diff hriMax
  have hrhoTube_sq :
      ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2 ≤ seedDiscRRaw ((seg.sig100 : ℝ) / 100) ((Real.sqrt (Z 0))⁻¹) (Z 2) :=
    (pow_le_pow_left₀ (by linarith) hrhoZ_ge 2).trans_eq (Real.sq_sqrt (le_of_lt b8))
  exact ⟨b0, b1, b2, b3, b4, b5, b6, ⟨b7, hrhoTube_sq⟩, b8, hds, hds3, hdrho, hdri⟩


/-- Running continuous invariant represented by `st : TfState`. -/
private def TfStateInv (st : TfState) : Prop :=
  0 ≤ st.tPrevNs ∧
  0 ≤ st.rB ∧
  (∀ τ ∈ Icc (0 : ℝ) ((st.tPrevNs : ℝ) / (tfTDen : ℝ)), TfK1 τ (tfY τ)) ∧
  (st.is100Lo : ℝ) / (100 * (tfTDen : ℝ)) ≤ tfIsig ((st.tPrevNs : ℝ) / (tfTDen : ℝ)) ∧
  tfIsig ((st.tPrevNs : ℝ) / (tfTDen : ℝ)) ≤ (st.is100Hi : ℝ) / (100 * (tfTDen : ℝ)) ∧
  ‖seedDVec (tfY ((st.tPrevNs : ℝ) / (tfTDen : ℝ)) -
    vec3Mk ((st.w3S : ℝ) / (3 * (seedS : ℝ)))
           ((st.pi3S : ℝ) / (3 * (seedS : ℝ)))
           ((st.t3S : ℝ) / (3 * (seedS : ℝ))))‖ ≤
    (st.rB : ℝ) / (seedB : ℝ)

private lemma initTfState_inv : TfStateInv initTfState := by
  unfold TfStateInv initTfState
  dsimp only
  have h0 : ((0 : Int) : ℝ) / (tfTDen : ℝ) = 0 := by simp
  rw [h0, tfY_eq_kasner_of_nonpos le_rfl, tfIsig_eq_zero_of_nonpos le_rfl]
  refine ⟨le_rfl, le_rfl, ?_, by simp, by simp, ?_⟩
  · intro τ hτ
    have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
    rw [hτ0, tfY_eq_kasner_of_nonpos le_rfl]
    unfold TfK1 tfY0 seedDiscRRaw
    rw [tfSigma_eq_zero_of_nonpos le_rfl]
    simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two, Real.sqrt_one, inv_one]
    norm_num
  · have hSR : (seedS : ℝ) ≠ 0 := ne_of_gt seedS_pos
    have hvec : tfY0 = vec3Mk (((3 * seedS : Int) : ℝ) / (3 * (seedS : ℝ)))
                              (((4 * seedS : Int) : ℝ) / (3 * (seedS : ℝ)))
                              (((3 * seedS : Int) : ℝ) / (3 * (seedS : ℝ))) := by
      unfold tfY0; congr 1 <;> (push_cast; field_simp [hSR])
    rw [← hvec, sub_self]
    simp [seedDVec, vec3Mk]

/-- Continuous trajectory enclosure across a `1`-picosecond smooth plateau transition. -/
@[expose] def TfJumpEncloses (prevSig100 : Int) (seg : TfSeg) (t : ℝ) : Prop :=
  seg.hasJump = true ∧
  checkOneTfSeg seg = true ∧
  (seg.tPrevNs : ℝ) / (tfTDen : ℝ) ≤ t ∧ t ≤ (seg.t0Ns : ℝ) / (tfTDen : ℝ) ∧
  ((min prevSig100 seg.sig100 : Int) : ℝ) / 100 ≤ tfSigma t ∧
  tfSigma t ≤ ((max prevSig100 seg.sig100 : Int) : ℝ) / 100 ∧
  (seg.is100LoIn : ℝ) / (100 * (tfTDen : ℝ)) ≤ tfIsig t ∧
  tfIsig t ≤ ((seg.is100HiIn + 200 : Int) : ℝ) / (100 * (tfTDen : ℝ)) ∧
  ‖seedDVec (tfY t -
    vec3Mk ((seg.prevW3S : ℝ) / (3 * (seedS : ℝ)))
           ((seg.prevPi3S : ℝ) / (3 * (seedS : ℝ)))
           ((seg.prevT3S : ℝ) / (3 * (seedS : ℝ))))‖ ≤
    (((seg.rPrevB + edivHi (4000 * seedB) tfTDen : Int)) : ℝ) / (seedB : ℝ)

/-- Continuous trajectory enclosure across a certified Chebyshev ODE segment `[t0, t1]`. -/
@[expose] def TfSegEncloses (seg : TfSeg) (t : ℝ) : Prop :=
  checkOneTfSeg seg = true ∧
  let t0 : ℝ := (seg.t0Ns : ℝ) / (tfTDen : ℝ)
  let t1 : ℝ := (seg.t1Ns : ℝ) / (tfTDen : ℝ)
  let dt : ℝ := ((seg.t1Ns - seg.t0Ns : Int) : ℝ) / (tfTDen : ℝ)
  let u : ℝ := (2 * t - (t0 + t1)) / dt
  let sTubeB : Int := divHi seedB seg.wSqrtB
  let sTube3B : Int := mulHi sTubeB (mulHi sTubeB sTubeB)
  let dTB : Int := edivHi seg.rCapB 2
  let dsMoveB : Int := edivHi (mulHi sTube3B (8 * seg.rCapB)) 2
  let dsB : Int := seg.errSBCert + dsMoveB
  let dsTB : Int := (pmulInt seg.sHatBCert dsB seg.pTHiBCert dTB).2
  let dT2B : Int := (pmulInt seg.pTHiBCert dTB seg.pTHiBCert dTB).2
  let drhoB : Int := divHi (seg.errRh2BCert + dT2B + edivHi (3 * dsTB) 2) (2 * seg.rhoTubeB)
  t0 ≤ t ∧ t ≤ t1 ∧ u ∈ Set.Icc (-1 : ℝ) 1 ∧
  tfSigma t = (seg.sig100 : ℝ) / 100 ∧
  0 < tfW t ∧ 0 < seedDiscRRaw (tfSigma t) ((Real.sqrt (tfW t))⁻¹) (tfT t) ∧
  |tfW t - evalIntPoly seg.pW u / (seedS : ℝ)| ≤ ((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ) ∧
  |tfPi t - evalIntPoly seg.pPi u / (seedS : ℝ)| ≤ (seg.rCapB : ℝ) / (seedB : ℝ) ∧
  |tfT t - evalIntPoly seg.pT u / (seedS : ℝ)| ≤ (dTB : ℝ) / (seedB : ℝ) ∧
  |(Real.sqrt (tfW t))⁻¹ - evalIntPoly seg.ps u / (seedS : ℝ)| ≤ (dsB : ℝ) / (seedB : ℝ) ∧
  |Real.sqrt (seedDiscRRaw (tfSigma t) ((Real.sqrt (tfW t))⁻¹) (tfT t)) -
    evalIntPoly seg.prho u / (seedS : ℝ)| ≤ (drhoB : ℝ) / (seedB : ℝ) ∧
  0 ≤ tfQS1Sq t ∧
  |tfQS1Sq t - evalIntPoly seg.pq u / (seedS : ℝ)| ≤ (seg.dqBCert : ℝ) / (seedB : ℝ)

/-- Inductive coverage of `[tStartNs / tfTDen, tEndNs / tfTDen]` by a list of certified ODE segments. -/
@[expose] def TfListCovers : Int → Int → Int → List TfSeg → Prop
  | _, tStartNs, tEndNs, [] => tStartNs = tEndNs
  | prevSig, tStartNs, tEndNs, seg :: srest =>
    tStartNs = seg.tPrevNs ∧ seg.tPrevNs ≤ seg.t0Ns ∧ seg.t0Ns ≤ seg.t1Ns ∧
    ((seg.hasJump = true ∧
      ∀ t ∈ Set.Icc ((seg.tPrevNs : ℝ) / (tfTDen : ℝ)) ((seg.t0Ns : ℝ) / (tfTDen : ℝ)),
        TfJumpEncloses prevSig seg t) ∨
     (seg.hasJump = false ∧ seg.t0Ns = seg.tPrevNs)) ∧
    (∀ t ∈ Set.Icc ((seg.t0Ns : ℝ) / (tfTDen : ℝ)) ((seg.t1Ns : ℝ) / (tfTDen : ℝ)),
      TfSegEncloses seg t) ∧
    TfListCovers seg.sig100 seg.t1Ns tEndNs srest

private lemma unpack_linkTfSeg {st : TfState} {seg : TfSeg}
    (hok : (linkTfSeg st seg).ok = true) :
    st.ok = true ∧
    seg.tPrevNs = st.tPrevNs ∧ seg.is100LoIn = st.is100Lo ∧ seg.is100HiIn = st.is100Hi ∧
    seg.prevW3S = st.w3S ∧ seg.prevPi3S = st.pi3S ∧ seg.prevT3S = st.t3S ∧
    seg.rPrevB = st.rB ∧
    linkTfSeg st seg =
      { ok := true
        tPrevNs := seg.t1Ns
        is100Lo := seg.is100LoOut
        is100Hi := seg.is100HiOut
        w3S := seg.nextW3S
        pi3S := seg.nextPi3S
        t3S := seg.nextT3S
        rB := seg.rNextB } := by
  rcases st with ⟨ok, tp, il, ih, w, p, t, r⟩
  unfold linkTfSeg at hok ⊢
  dsimp only at hok ⊢
  cases ok
  · simp [failedTfState] at hok
  · by_cases hc : seg.tPrevNs = tp ∧ seg.is100LoIn = il ∧ seg.is100HiIn = ih ∧
        seg.prevW3S = w ∧ seg.prevPi3S = p ∧ seg.prevT3S = t ∧ seg.rPrevB = r
    · simp [hc]
    · simp [decide_eq_false hc, failedTfState] at hok

private lemma linkTfSeg_ok_false (st : TfState) (seg : TfSeg) (h : st.ok = false) :
    (linkTfSeg st seg).ok = false := by
  rcases st with ⟨ok, _⟩
  dsimp only at h; subst h
  simp [linkTfSeg, failedTfState]

private lemma foldl_linkTfSeg_ok_false (l : List TfSeg) :
    ∀ st : TfState, st.ok = false → (l.foldl linkTfSeg st).ok = false := by
  induction l with
  | nil => intro st h; exact h
  | cons seg rest ih => intro st h; exact ih _ (linkTfSeg_ok_false st seg h)

private lemma or_not_true_iff {a b r : Bool} (h : (if (!a || !b) then false else r) = true) :
    a = true ∧ b = true ∧ r = true := by
  cases a <;> cases b <;> simp_all


private lemma nextOk_all_ge {t1Ns : Int} {rem : List (Int × Int)}
    (h : (match rem with
          | [] => true
          | (tnext, _) :: _ =>
            rem.all (fun p => decide (tnext ≤ p.1)) && decide (t1Ns ≤ tnext)) = true) :
    rem.all (fun p => decide (t1Ns ≤ p.1)) = true := by
  cases rem with
  | nil => rfl
  | cons hd tl =>
    rcases hd with ⟨tnext, dnext⟩
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
    intro p hp
    exact le_trans h.2 (h.1 p hp)

private def checkOneTfSched (curSig lastEnd : Int) (remJumps : List (Int × Int))
    (seg : TfSeg) : Bool :=
  if seg.hasJump then
    match remJumps with
    | [] => false
    | (tj, dsig) :: jrest =>
      let nextOk : Bool :=
        match jrest with
        | [] => true
        | (tnext, _) :: _ =>
          jrest.all (fun p => decide (tnext ≤ p.1)) && decide (seg.t1Ns ≤ tnext)
      decide (lastEnd ≤ tj ∧ seg.tPrevNs = tj ∧ seg.t0Ns = tj + 1 ∧
        seg.sig100 = curSig + dsig ∧ 0 ≤ min curSig seg.sig100 ∧
        max curSig seg.sig100 ≤ 152 ∧
        2 * seedB + max 0 (curSig - seg.sig100) * seedB ≤
          200 * edivLo (seg.rhoTubeB * seg.rhoTubeB) seedB) && nextOk
  else
    let nextOk : Bool :=
      match remJumps with
      | [] => true
      | (tnext, _) :: _ =>
        remJumps.all (fun p => decide (tnext ≤ p.1)) && decide (seg.t1Ns ≤ tnext)
    decide (lastEnd ≤ seg.t0Ns ∧ seg.t0Ns = seg.tPrevNs ∧ seg.sig100 = curSig) && nextOk

set_option maxHeartbeats 1600000 in
private lemma stepTfSeg_gronwall_core
    {curSig lastEnd : Int} {remJumps : List (Int × Int)} {st : TfState} {seg : TfSeg}
    {qPair : Int × Int}
    {pqDiffB jumpNum rStartB epsDB muTotB xB eHiB epsDtB rOutB : Int}
    (hchk_orig : checkOneTfSeg seg = true)
    (hinv : TfStateInv st)
    (hzip : ∀ x : ℝ, (lastEnd : ℝ) ≤ x →
      evalJumpSum x tfJumpList = (curSig : ℝ) + evalJumpSum x remJumps)
    (hsched : checkOneTfSched curSig lastEnd remJumps seg = true)
    (hok : (linkTfSeg st seg).ok = true)
    (hdt_pos : 0 < seg.t1Ns - seg.t0Ns)
    (hisLoOut_eq : seg.is100LoOut = seg.is100LoIn + seg.sig100 * (seg.t1Ns - seg.t0Ns))
    (hisHiOut_eq : seg.is100HiOut =
      (if seg.hasJump then seg.is100HiIn + 200 else seg.is100HiIn) +
        seg.sig100 * (seg.t1Ns - seg.t0Ns))
    (hrStart_le_cap : rStartB ≤ seg.rCapB)
    (hnextW_eq : seg.nextW3S = eval3SEndpoint seg.pW 1)
    (hnextPi_eq : seg.nextPi3S = eval3SEndpoint seg.pPi 1)
    (hnextT_eq : seg.nextT3S = eval3SEndpoint seg.pT 1)
    (hd_anum : |(100 - seg.sig100) * (seg.t1Ns - seg.t0Ns)| ≤ (100 * tfTDen) / 16)
    (hd_out : rOutB ≤ seg.rNextB ∧ seg.rNextB < seg.rCapB)
    (hmu_nn : (0 : ℝ) ≤ (muTotB : ℝ) / (seedB : ℝ))
    (hepsDtB_def : epsDtB = edivHi (epsDB * (seg.t1Ns - seg.t0Ns)) tfTDen)
    (hxB_def : xB = edivHi (muTotB * (seg.t1Ns - seg.t0Ns)) tfTDen)
    (hexp_eight : ∀ v : ℝ, v ≤ (xB : ℝ) / (seedB : ℝ) → Real.exp v ≤ (eHiB : ℝ) / (seedB : ℝ))
    (hrOutB_def : rOutB = mulHi (rStartB + epsDtB) eHiB)
    (hqBounds_for_z :
      let is100Lo : Int := seg.is100LoIn
      let is100Hi : Int := if seg.hasJump then seg.is100HiIn + 200 else seg.is100HiIn
      let dtNs : Int := seg.t1Ns - seg.t0Ns
      let zm100Lo : Int := 100 * (seg.t0Ns + seg.t1Ns) - (2 * is100Hi + seg.sig100 * dtNs)
      let zm100Hi : Int := 100 * (seg.t0Ns + seg.t1Ns) - (2 * is100Lo + seg.sig100 * dtNs)
      ∀ z : ℝ,
        (zm100Lo : ℝ) / (100 * (tfTDen : ℝ)) ≤ z →
        z ≤ (zm100Hi : ℝ) / (100 * (tfTDen : ℝ)) →
        (qPair.1 : ℝ) / (seedS : ℝ) ≤ (142884 / 15625 : ℝ) * Real.exp z ∧
        (142884 / 15625 : ℝ) * Real.exp z ≤ (qPair.2 : ℝ) / (seedS : ℝ))
    (hd_qmPos' : 0 < qPair.1)
    (hqmRad_ge2' : 2 ≤ qPair.2 - qPair.1)
    (hdq_bound' :
      let anum : Int := (100 - seg.sig100) * (seg.t1Ns - seg.t0Ns)
      let aden : Int := 100 * tfTDen
      let aS : Int := edivLo (anum * seedS) aden
      let aAbs : Int := |aS| + 1
      let a5ErrS : Int := edivHi (aAbs ^ 5) (100 * (seedS ^ 4)) + 7
      pqDiffB + edivHi ((qPair.2 - qPair.1) * 17 * seedB) (16 * seedS) +
        edivHi (qPair.2 * a5ErrS * seedB) (seedS * seedS) ≤ seg.dqBCert)
    (hpqDiff_bound :
      let qmMid : Int := (qPair.1 + qPair.2) / 2
      let anum : Int := (100 - seg.sig100) * (seg.t1Ns - seg.t0Ns)
      let aden : Int := 100 * tfTDen
      let aS : Int := edivLo (anum * seedS) aden
      let a2S : Int := edivLo (aS * aS) (2 * seedS)
      let a3S : Int := edivLo (a2S * aS) (3 * seedS)
      let a4S : Int := edivLo (a3S * aS) (4 * seedS)
      ∀ u : ℝ, u ∈ Set.Icc (-1 : ℝ) 1 →
        |evalIntPoly seg.pq u / (seedS : ℝ) -
          ((qmMid : ℝ) / (seedS : ℝ)) *
            (1 + ((aS : ℝ) / (seedS : ℝ)) * u + ((a2S : ℝ) / (seedS : ℝ)) * u ^ 2 +
              ((a3S : ℝ) / (seedS : ℝ)) * u ^ 3 + ((a4S : ℝ) / (seedS : ℝ)) * u ^ 4)| ≤
        (pqDiffB : ℝ) / (seedB : ℝ))
    (hjump_nn : 0 ≤ jumpNum)
    (hcenter_jump :
      ‖seedDVec (vec3Mk ((seg.prevW3S : ℝ) / (3 * (seedS : ℝ)))
                        ((seg.prevPi3S : ℝ) / (3 * (seedS : ℝ)))
                        ((seg.prevT3S : ℝ) / (3 * (seedS : ℝ))) -
                 vec3Mk (evalIntPoly seg.pW (-1) / (seedS : ℝ))
                        (evalIntPoly seg.pPi (-1) / (seedS : ℝ))
                        (evalIntPoly seg.pT (-1) / (seedS : ℝ)))‖ ≤
        ((edivHi (jumpNum * seedB) (24 * seedS) : Int) : ℝ) / (seedB : ℝ))
    (hrStart_nojump : seg.hasJump = false →
      rStartB = seg.rPrevB + edivHi (jumpNum * seedB) (24 * seedS))
    (hrStart_jump : seg.hasJump = true →
      rStartB = seg.rPrevB + edivHi (4000 * seedB) tfTDen + edivHi (jumpNum * seedB) (24 * seedS))
    (htube_pt_bounds :
      let sTubeB : Int := divHi seedB seg.wSqrtB
      let sTube3B : Int := mulHi sTubeB (mulHi sTubeB sTubeB)
      let dTB : Int := edivHi seg.rCapB 2
      let dsMoveB : Int := edivHi (mulHi sTube3B (8 * seg.rCapB)) 2
      let dsB : Int := seg.errSBCert + dsMoveB
      let dsTB : Int := (pmulInt seg.sHatBCert dsB seg.pTHiBCert dTB).2
      let dT2B : Int := (pmulInt seg.pTHiBCert dTB seg.pTHiBCert dTB).2
      let drhoB : Int := divHi (seg.errRh2BCert + dT2B + edivHi (3 * dsTB) 2) (2 * seg.rhoTubeB)
      ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ Z : Vec3,
        |Z 0 - evalIntPoly seg.pW u / (seedS : ℝ)| ≤ ((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ) →
        |Z 1 - evalIntPoly seg.pPi u / (seedS : ℝ)| ≤ (seg.rCapB : ℝ) / (seedB : ℝ) →
        |Z 2 - evalIntPoly seg.pT u / (seedS : ℝ)| ≤ (dTB : ℝ) / (seedB : ℝ) →
        (1 / 2 : ℝ) ≤ Z 0 ∧ Z 0 ≤ 8 ∧
        (1 / 5 : ℝ) ≤ Z 1 ∧ Z 1 ≤ 4 ∧
        (-1 / 5 : ℝ) ≤ Z 2 ∧ Z 2 ≤ 11 / 10 ∧
        0 < Z 0 ∧
        ((1 / 100 : ℝ) ≤ seedDiscRRaw ((seg.sig100 : ℝ) / 100) ((Real.sqrt (Z 0))⁻¹) (Z 2) ∧
          ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2 ≤
            seedDiscRRaw ((seg.sig100 : ℝ) / 100) ((Real.sqrt (Z 0))⁻¹) (Z 2)) ∧
        0 < seedDiscRRaw ((seg.sig100 : ℝ) / 100) ((Real.sqrt (Z 0))⁻¹) (Z 2) ∧
        |(Real.sqrt (Z 0))⁻¹ - evalIntPoly seg.ps u / (seedS : ℝ)| ≤ (dsB : ℝ) / (seedB : ℝ) ∧
        |Real.sqrt (seedDiscRRaw ((seg.sig100 : ℝ) / 100) ((Real.sqrt (Z 0))⁻¹) (Z 2)) -
          evalIntPoly seg.prho u / (seedS : ℝ)| ≤ (drhoB : ℝ) / (seedB : ℝ))
    (hdefect_of_q :
      let dt : ℝ := ((seg.t1Ns - seg.t0Ns : Int) : ℝ) / (tfTDen : ℝ)
      let sig : ℝ := (seg.sig100 : ℝ) / 100
      ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ qVal : ℝ,
        |qVal - evalIntPoly seg.pq u / (seedS : ℝ)| ≤ (seg.dqBCert : ℝ) / (seedB : ℝ) →
        let What : ℝ := evalIntPoly seg.pW u / (seedS : ℝ)
        let Pihat : ℝ := evalIntPoly seg.pPi u / (seedS : ℝ)
        let That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
        ‖seedDVec (vec3Mk ((2 / dt) * (evalIntPoly (polyDeriv seg.pW) u / (seedS : ℝ)))
                          ((2 / dt) * (evalIntPoly (polyDeriv seg.pPi) u / (seedS : ℝ)))
                          ((2 / dt) * (evalIntPoly (polyDeriv seg.pT) u / (seedS : ℝ))) -
          tfRawFWith qVal sig What Pihat That
            ((Real.sqrt What)⁻¹) (Real.sqrt (seedDiscRRaw sig ((Real.sqrt What)⁻¹) That)))‖ ≤
          (epsDB : ℝ) / (seedB : ℝ))
    (hjac_of_q :
      let sig : ℝ := (seg.sig100 : ℝ) / 100
      ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ qVal : ℝ,
        |qVal - evalIntPoly seg.pq u / (seedS : ℝ)| ≤ (seg.dqBCert : ℝ) / (seedB : ℝ) →
        ∀ Z : Vec3,
          ‖seedDVec (Z - vec3Mk (evalIntPoly seg.pW u / (seedS : ℝ))
                                (evalIntPoly seg.pPi u / (seedS : ℝ))
                                (evalIntPoly seg.pT u / (seedS : ℝ)))‖ ≤
            (seg.rCapB : ℝ) / (seedB : ℝ) →
          let What : ℝ := evalIntPoly seg.pW u / (seedS : ℝ)
          let Pihat : ℝ := evalIntPoly seg.pPi u / (seedS : ℝ)
          let That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
          inner ℝ (seedDVec (Z - vec3Mk What Pihat That))
            (seedDVec (tfRawFWith qVal sig (Z 0) (Z 1) (Z 2)
              ((Real.sqrt (Z 0))⁻¹) (Real.sqrt (seedDiscRRaw sig ((Real.sqrt (Z 0))⁻¹) (Z 2))) -
              tfRawFWith qVal sig What Pihat That
                ((Real.sqrt What)⁻¹) (Real.sqrt (seedDiscRRaw sig ((Real.sqrt What)⁻¹) That)))) ≤
            ((muTotB : ℝ) / (seedB : ℝ)) * ‖seedDVec (Z - vec3Mk What Pihat That)‖ ^ 2) :
    TfStateInv (linkTfSeg st seg) ∧
    seg.tPrevNs ≤ seg.t0Ns ∧ seg.t0Ns ≤ seg.t1Ns ∧
    ((seg.hasJump = true ∧
      ∀ t ∈ Set.Icc ((seg.tPrevNs : ℝ) / (tfTDen : ℝ)) ((seg.t0Ns : ℝ) / (tfTDen : ℝ)),
        TfJumpEncloses curSig seg t) ∨
     (seg.hasJump = false ∧ seg.t0Ns = seg.tPrevNs)) ∧
    (∀ t ∈ Set.Icc ((seg.t0Ns : ℝ) / (tfTDen : ℝ)) ((seg.t1Ns : ℝ) / (tfTDen : ℝ)),
      TfSegEncloses seg t) := by
  have hSR : (0 : ℝ) < (seedS : ℝ) := seedS_pos
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have hTDR : (0 : ℝ) < (tfTDen : ℝ) := tfTDen_pos
  obtain ⟨_, htP, hiL, hiH, hw3, hp3, ht3, hrP, hlink_eq⟩ := unpack_linkTfSeg hok
  set is100Lo : Int := seg.is100LoIn
  set is100Hi : Int := if seg.hasJump then seg.is100HiIn + 200 else seg.is100HiIn
  set dtNs : Int := seg.t1Ns - seg.t0Ns
  set zm100Lo : Int := 100 * (seg.t0Ns + seg.t1Ns) - (2 * is100Hi + seg.sig100 * dtNs)
  set zm100Hi : Int := 100 * (seg.t0Ns + seg.t1Ns) - (2 * is100Lo + seg.sig100 * dtNs)
  set qmMid : Int := (qPair.1 + qPair.2) / 2
  set anum : Int := (100 - seg.sig100) * dtNs
  set aden : Int := 100 * tfTDen
  set aS : Int := edivLo (anum * seedS) aden
  set a2S : Int := edivLo (aS * aS) (2 * seedS)
  set a3S : Int := edivLo (a2S * aS) (3 * seedS)
  set a4S : Int := edivLo (a3S * aS) (4 * seedS)
  set dTB : Int := edivHi seg.rCapB 2
  have htube_neg1 :
      ∀ Z : Vec3,
        ‖seedDVec (Z - vec3Mk (evalIntPoly seg.pW (-1) / (seedS : ℝ))
                              (evalIntPoly seg.pPi (-1) / (seedS : ℝ))
                              (evalIntPoly seg.pT (-1) / (seedS : ℝ)))‖ ≤
          (seg.rCapB : ℝ) / (seedB : ℝ) →
        (1 / 2 : ℝ) ≤ Z 0 ∧ Z 0 ≤ 8 ∧
        (1 / 5 : ℝ) ≤ Z 1 ∧ Z 1 ≤ 4 ∧
        (-1 / 5 : ℝ) ≤ Z 2 ∧ Z 2 ≤ 11 / 10 ∧
        ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2 ≤
          seedDiscRRaw ((seg.sig100 : ℝ) / 100) ((Real.sqrt (Z 0))⁻¹) (Z 2) := by
    intro Z hZ
    have hc := abs_comp_le_of_norm_seedDVec_le hZ
    simp only [PiLp.sub_apply, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two] at hc
    have hc0 : |Z 0 - evalIntPoly seg.pW (-1) / (seedS : ℝ)| ≤ ((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ) := by
      calc _ ≤ 8 * ((seg.rCapB : ℝ) / (seedB : ℝ)) := hc.1
        _ = _ := by push_cast; ring
    have hc2 : |Z 2 - evalIntPoly seg.pT (-1) / (seedS : ℝ)| ≤ (dTB : ℝ) / (seedB : ℝ) := by
      have hhi2 := div_le_div_of_nonneg_right (div_le_edivHi seg.rCapB 2 (by decide)) (le_of_lt hBR)
      calc _ ≤ ((seg.rCapB : ℝ) / (seedB : ℝ)) / 2 := hc.2.2
        _ = ((seg.rCapB : ℝ) / ((2 : Int) : ℝ)) / (seedB : ℝ) := by push_cast; ring
        _ ≤ _ := hhi2
    have htb := htube_pt_bounds (-1) (by norm_num) Z hc0 hc.2.1 hc2
    exact ⟨htb.1, htb.2.1, htb.2.2.1, htb.2.2.2.1, htb.2.2.2.2.1, htb.2.2.2.2.2.1,
      htb.2.2.2.2.2.2.2.1.2⟩
  -- Unpack state invariant and endpoint jump:
  rcases hinv with ⟨htPrev_nn, hrB_nn, hK1_prev, hisLo_prev, hisHi_prev, hnorm_prev⟩
  rw [← htP] at htPrev_nn hK1_prev hisLo_prev hisHi_prev hnorm_prev
  rw [← hiL] at hisLo_prev
  rw [← hiH] at hisHi_prev
  rw [← hw3, ← hp3, ← ht3, ← hrP] at hnorm_prev
  rw [← hrP] at hrB_nn
  set tPrev : ℝ := (seg.tPrevNs : ℝ) / (tfTDen : ℝ)
  set t0 : ℝ := (seg.t0Ns : ℝ) / (tfTDen : ℝ)
  set t1 : ℝ := (seg.t1Ns : ℝ) / (tfTDen : ℝ)
  set dt : ℝ := (dtNs : ℝ) / (tfTDen : ℝ)
  set sig : ℝ := (seg.sig100 : ℝ) / 100
  set Yprev : Vec3 :=
    vec3Mk ((seg.prevW3S : ℝ) / (3 * (seedS : ℝ)))
           ((seg.prevPi3S : ℝ) / (3 * (seedS : ℝ)))
           ((seg.prevT3S : ℝ) / (3 * (seedS : ℝ)))
  set YhatM1 : Vec3 :=
    vec3Mk (evalIntPoly seg.pW (-1) / (seedS : ℝ))
           (evalIntPoly seg.pPi (-1) / (seedS : ℝ))
           (evalIntPoly seg.pT (-1) / (seedS : ℝ))
  -- Analyse jump / plateau alignment from `hsched`:
  have ht0_and_plat :
      seg.tPrevNs ≤ seg.t0Ns ∧
      0 ≤ seg.t0Ns ∧
      0 ≤ rStartB ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) t0, TfK1 τ (tfY τ)) ∧
      (is100Lo : ℝ) / (100 * (tfTDen : ℝ)) ≤ tfIsig t0 ∧
      tfIsig t0 ≤ (is100Hi : ℝ) / (100 * (tfTDen : ℝ)) ∧
      ‖seedDVec (tfY t0 - YhatM1)‖ ≤ (rStartB : ℝ) / (seedB : ℝ) ∧
      ((seg.hasJump = true ∧
        ∀ t ∈ Set.Icc tPrev t0, TfJumpEncloses curSig seg t) ∨
       (seg.hasJump = false ∧ seg.t0Ns = seg.tPrevNs)) ∧
      (∀ t ∈ Set.Icc t0 t1, tfSigma t = sig) := by
    have hj_nn : 0 ≤ edivHi (jumpNum * seedB) (24 * seedS) :=
      edivHi_nonneg (mul_nonneg hjump_nn (by decide)) (by decide)
    unfold checkOneTfSched at hsched
    cases hhj : seg.hasJump
    · simp only [hhj, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hsched
      rcases hsched with ⟨⟨hlast_le, ht0_eq_tp, hsig_eq_cur⟩, hnextOk⟩
      have hall_t1 := nextOk_all_ge hnextOk
      have ht0_eq : t0 = tPrev := by dsimp only [t0, tPrev]; rw [ht0_eq_tp]
      have hisHi_eq : is100Hi = seg.is100HiIn := by dsimp only [is100Hi]; simp [hhj]
      have hrStart_eq : rStartB = seg.rPrevB + edivHi (jumpNum * seedB) (24 * seedS) :=
        hrStart_nojump hhj
      have hplat : ∀ t ∈ Set.Icc t0 t1, tfSigma t = sig := by
        intro t ht
        unfold tfSigma
        have hx_lo : (lastEnd : ℝ) ≤ (tfTDen : ℝ) * t := by
          have h1 : (lastEnd : ℝ) ≤ (seg.t0Ns : ℝ) := by exact_mod_cast hlast_le
          have h2 : (seg.t0Ns : ℝ) ≤ (tfTDen : ℝ) * t := by
            have := (div_le_iff₀ hTDR).mp (show (seg.t0Ns : ℝ) / (tfTDen : ℝ) ≤ t from ht.1); linarith
          linarith
        have hx_hi : (tfTDen : ℝ) * t ≤ (seg.t1Ns : ℝ) := by
          have := (le_div_iff₀ hTDR).mp (show t ≤ (seg.t1Ns : ℝ) / (tfTDen : ℝ) from ht.2); linarith
        rw [hzip _ hx_lo, evalJumpSum_eq_zero_of_all_ge hall_t1 hx_hi, add_zero, ← hsig_eq_cur]
      refine ⟨by omega, by omega, by rw [hrStart_eq]; linarith,
        by rw [ht0_eq]; exact hK1_prev, by rw [ht0_eq]; exact hisLo_prev,
        by rw [ht0_eq, hisHi_eq]; exact hisHi_prev, ?_, Or.inr ⟨rfl, ht0_eq_tp⟩, hplat⟩
      rw [ht0_eq, hrStart_eq]
      have hsplit : seedDVec (tfY tPrev - YhatM1) =
          seedDVec (tfY tPrev - Yprev) + seedDVec (Yprev - YhatM1) := by
        rw [← seedDVec_add]; congr 1; ext i; simp only [PiLp.add_apply, PiLp.sub_apply]; ring
      rw [hsplit]
      have htri := norm_add_le (seedDVec (tfY tPrev - Yprev)) (seedDVec (Yprev - YhatM1))
      push_cast; rw [add_div]; linarith
    · simp only [hhj, ↓reduceIte] at hsched
      cases hrem : remJumps with
      | nil => rw [hrem] at hsched; exact Bool.false_ne_true hsched |>.elim
      | cons jhd jrest =>
        rcases jhd with ⟨tj, dsig⟩
        rw [hrem] at hsched
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsched
        rcases hsched with ⟨⟨hlast_le, htp_eq, ht0_eq_tj1, hsig_eq, hmin_nn, hmax_le, hdisc_safe⟩, hnextOk⟩
        have hall_t1 := nextOk_all_ge hnextOk
        have htPrev_le_t0 : tPrev ≤ t0 :=
          div_le_div_of_nonneg_right (Int.cast_le.mpr (by omega : seg.tPrevNs ≤ seg.t0Ns)) (le_of_lt hTDR)
        have ht0_sub : t0 - tPrev = 1 / (tfTDen : ℝ) := by
          dsimp only [t0, tPrev]; rw [htp_eq, ht0_eq_tj1]; push_cast; field_simp [ne_of_gt hTDR]; ring
        have hisHi_eq : is100Hi = seg.is100HiIn + 200 := by dsimp only [is100Hi]; simp [hhj]
        have hrStart_eq : rStartB = seg.rPrevB + edivHi (4000 * seedB) tfTDen +
            edivHi (jumpNum * seedB) (24 * seedS) :=
          hrStart_jump hhj
        have h4000_nn : 0 ≤ edivHi (4000 * seedB) tfTDen := edivHi_nonneg (by decide) (by decide)
        have hrStart_nn : 0 ≤ rStartB := by rw [hrStart_eq]; linarith
        have his_on_jump : ∀ τ ∈ Set.Icc tPrev t0,
            (seg.is100LoIn : ℝ) / (100 * (tfTDen : ℝ)) ≤ tfIsig τ ∧
            tfIsig τ ≤ ((seg.is100HiIn + 200 : Int) : ℝ) / (100 * (tfTDen : ℝ)) := by
          intro τ hτ
          have hsub := tfIsig_sub_bounds hτ.1
          have hdtau : τ - tPrev ≤ 1 / (tfTDen : ℝ) := by linarith [hτ.2]
          have hhi_rw : ((seg.is100HiIn + 200 : Int) : ℝ) / (100 * (tfTDen : ℝ)) =
              (seg.is100HiIn : ℝ) / (100 * (tfTDen : ℝ)) + 2 * (1 / (tfTDen : ℝ)) := by
            push_cast; field_simp [ne_of_gt hTDR]; ring
          exact ⟨by linarith [hsub.1], by rw [hhi_rw]; linarith [hsub.2]⟩
        have hsig_on_jump : ∀ τ ∈ Set.Icc tPrev t0,
            ((min curSig seg.sig100 : Int) : ℝ) / 100 ≤ tfSigma τ ∧
            tfSigma τ ≤ ((max curSig seg.sig100 : Int) : ℝ) / 100 := by
          intro τ hτ
          unfold tfSigma
          have hx_lo : (lastEnd : ℝ) ≤ (tfTDen : ℝ) * τ := by
            have h1 : (lastEnd : ℝ) ≤ (seg.tPrevNs : ℝ) := by rw [htp_eq]; exact_mod_cast hlast_le
            have h2 : (seg.tPrevNs : ℝ) ≤ (tfTDen : ℝ) * τ := by
              have := (div_le_iff₀ hTDR).mp (show (seg.tPrevNs : ℝ) / (tfTDen : ℝ) ≤ τ from hτ.1); linarith
            linarith
          have hx_hi : (tfTDen : ℝ) * τ ≤ (seg.t1Ns : ℝ) := by
            have h1 : (tfTDen : ℝ) * τ ≤ (seg.t0Ns : ℝ) := by
              have := (le_div_iff₀ hTDR).mp (show τ ≤ (seg.t0Ns : ℝ) / (tfTDen : ℝ) from hτ.2); linarith
            have h2 : (seg.t0Ns : ℝ) ≤ (seg.t1Ns : ℝ) := by exact_mod_cast (by omega : seg.t0Ns ≤ seg.t1Ns)
            linarith
          rw [hzip _ hx_lo, hrem]
          simp only [evalJumpSum, evalJumpSum_eq_zero_of_all_ge hall_t1 hx_hi, add_zero]
          set θ : ℝ := Real.smoothTransition ((tfTDen : ℝ) * τ - (tj : ℝ))
          have hθ0 : 0 ≤ θ := Real.smoothTransition.nonneg _
          have hθ1 : θ ≤ 1 := Real.smoothTransition.le_one _
          have hconv : (curSig : ℝ) + (dsig : ℝ) * θ =
              (1 - θ) * (curSig : ℝ) + θ * (seg.sig100 : ℝ) := by
            rw [hsig_eq]; push_cast; ring
          rw [hconv]
          have hmin1 : ((min curSig seg.sig100 : Int) : ℝ) ≤ (curSig : ℝ) := by exact_mod_cast min_le_left _ _
          have hmin2 : ((min curSig seg.sig100 : Int) : ℝ) ≤ (seg.sig100 : ℝ) := by exact_mod_cast min_le_right _ _
          have hmax1 : (curSig : ℝ) ≤ ((max curSig seg.sig100 : Int) : ℝ) := by exact_mod_cast le_max_left _ _
          have hmax2 : (seg.sig100 : ℝ) ≤ ((max curSig seg.sig100 : Int) : ℝ) := by exact_mod_cast le_max_right _ _
          exact ⟨div_le_div_of_nonneg_right (by nlinarith) (by norm_num),
            div_le_div_of_nonneg_right (by nlinarith) (by norm_num)⟩
        have hdist_prev_on_jump : ∀ τ ∈ Set.Icc tPrev t0,
            ‖seedDVec (tfY τ - Yprev)‖ ≤
              (((seg.rPrevB + edivHi (4000 * seedB) tfTDen : Int)) : ℝ) / (seedB : ℝ) := by
          intro τ hτ
          have hmvt := norm_seedDVec_tfY_sub_le hτ.1
          have hdtau : τ - tPrev ≤ 1 / (tfTDen : ℝ) := by linarith [hτ.2]
          have h4000 : 4000 * (τ - tPrev) ≤ ((edivHi (4000 * seedB) tfTDen : Int) : ℝ) / (seedB : ℝ) := by
            have hhi := div_le_div_of_nonneg_right
              (div_le_edivHi (4000 * seedB) tfTDen (by decide)) (le_of_lt hBR)
            calc 4000 * (τ - tPrev) ≤ 4000 * (1 / (tfTDen : ℝ)) :=
                  mul_le_mul_of_nonneg_left hdtau (by norm_num)
              _ = (((4000 * seedB : Int) : ℝ) / (tfTDen : ℝ)) / (seedB : ℝ) := by
                  push_cast; field_simp [ne_of_gt hBR, ne_of_gt hTDR]
              _ ≤ _ := hhi
          have hsp : seedDVec (tfY τ - Yprev) =
              seedDVec (tfY τ - tfY tPrev) + seedDVec (tfY tPrev - Yprev) := by
            rw [← seedDVec_add]; congr 1; ext i; simp only [PiLp.add_apply, PiLp.sub_apply]; ring
          rw [hsp]
          have htr := norm_add_le (seedDVec (tfY τ - tfY tPrev)) (seedDVec (tfY tPrev - Yprev))
          push_cast; rw [add_div]; linarith
        have htau_dist : ∀ τ ∈ Set.Icc tPrev t0,
            ‖seedDVec (tfY τ - YhatM1)‖ ≤ (rStartB : ℝ) / (seedB : ℝ) := by
          intro τ hτ
          have hdprev := hdist_prev_on_jump τ hτ
          push_cast at hdprev; rw [add_div] at hdprev
          have hsp : seedDVec (tfY τ - YhatM1) =
              seedDVec (tfY τ - Yprev) + seedDVec (Yprev - YhatM1) := by
            rw [← seedDVec_add]; congr 1; ext i; simp only [PiLp.add_apply, PiLp.sub_apply]; ring
          rw [hsp, hrStart_eq]
          have htr := norm_add_le (seedDVec (tfY τ - Yprev)) (seedDVec (Yprev - YhatM1))
          push_cast; rw [add_div, add_div]; linarith
        have hK1_t0 : ∀ τ ∈ Set.Icc (0 : ℝ) t0, TfK1 τ (tfY τ) := by
          intro τ hτ
          rcases le_total τ tPrev with hleP | hgeP
          · exact hK1_prev τ ⟨hτ.1, hleP⟩
          · have hdist_cap : ‖seedDVec (tfY τ - YhatM1)‖ ≤ (seg.rCapB : ℝ) / (seedB : ℝ) :=
              (htau_dist τ ⟨hgeP, hτ.2⟩).trans (int_div_seedB_le hrStart_le_cap)
            obtain ⟨hW0, hW1, hPi0, hPi1, hT0, hT1, hR_sig⟩ := htube_neg1 (tfY τ) hdist_cap
            have hsig_hi := (hsig_on_jump τ ⟨hgeP, hτ.2⟩).2
            have hmax_eq : max curSig seg.sig100 = seg.sig100 + max 0 (curSig - seg.sig100) := by omega
            have hsig_diff : tfSigma τ - sig ≤ ((max 0 (curSig - seg.sig100) : Int) : ℝ) / 100 := by
              rw [hmax_eq] at hsig_hi
              dsimp only [sig]
              rw [Int.cast_add, add_div] at hsig_hi; linarith
            have hdiscR : (1 / 100 : ℝ) + ((max 0 (curSig - seg.sig100) : Int) : ℝ) / 200 ≤
                ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2 := by
              have h1 : (((2 * seedB + max 0 (curSig - seg.sig100) * seedB : Int)) : ℝ) ≤
                  (((200 * edivLo (seg.rhoTubeB * seg.rhoTubeB) seedB : Int)) : ℝ) :=
                Int.cast_le.mpr hdisc_safe
              have h2 := edivLo_le_div (seg.rhoTubeB * seg.rhoTubeB) seedB (by decide)
              have h3 : (((2 * seedB + max 0 (curSig - seg.sig100) * seedB : Int)) : ℝ) / (200 * (seedB : ℝ)) =
                  (1 / 100 : ℝ) + ((max 0 (curSig - seg.sig100) : Int) : ℝ) / 200 := by
                push_cast; field_simp [ne_of_gt hBR]; ring
              have h4 : (((seg.rhoTubeB * seg.rhoTubeB : Int) : ℝ) / (seedB : ℝ)) / (seedB : ℝ) =
                  ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2 := by
                push_cast; field_simp [ne_of_gt hBR]
              rw [← h3, ← h4, div_le_iff₀ (by positivity)]
              push_cast at h1 ⊢
              have hm := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 200)
              have hrw : 200 * (((seg.rhoTubeB * seg.rhoTubeB : Int) : ℝ) / (seedB : ℝ)) =
                  ((seg.rhoTubeB : ℝ) * (seg.rhoTubeB : ℝ) / (seedB : ℝ) / (seedB : ℝ)) *
                    (200 * (seedB : ℝ)) := by
                push_cast; field_simp [ne_of_gt hBR]
              linarith
            have hR_tau : (1 / 100 : ℝ) ≤
                seedDiscRRaw (tfSigma τ) ((Real.sqrt (tfY τ 0))⁻¹) (tfY τ 2) := by
              unfold seedDiscRRaw at hR_sig ⊢
              linarith
            exact ⟨hW0, hW1, by linarith, hPi1, hT0, hT1, hR_tau⟩
        have hplat : ∀ t ∈ Set.Icc t0 t1, tfSigma t = sig := by
          intro t ht
          unfold tfSigma
          have hx_t0 : (seg.t0Ns : ℝ) ≤ (tfTDen : ℝ) * t := by
            have := (div_le_iff₀ hTDR).mp (show (seg.t0Ns : ℝ) / (tfTDen : ℝ) ≤ t from ht.1); linarith
          have hx_lo : (lastEnd : ℝ) ≤ (tfTDen : ℝ) * t := by
            have h1 : (lastEnd : ℝ) ≤ (seg.t0Ns : ℝ) := by exact_mod_cast (by omega : lastEnd ≤ seg.t0Ns)
            linarith
          have hx_hi : (tfTDen : ℝ) * t ≤ (seg.t1Ns : ℝ) := by
            have := (le_div_iff₀ hTDR).mp (show t ≤ (seg.t1Ns : ℝ) / (tfTDen : ℝ) from ht.2); linarith
          have h1_ge : 1 ≤ (tfTDen : ℝ) * t - (tj : ℝ) := by
            rw [ht0_eq_tj1] at hx_t0; push_cast at hx_t0; linarith
          rw [hzip _ hx_lo, hrem]
          simp only [evalJumpSum, Real.smoothTransition.one_of_one_le h1_ge, mul_one,
            evalJumpSum_eq_zero_of_all_ge hall_t1 hx_hi, add_zero]
          dsimp only [sig]; rw [hsig_eq]; push_cast; ring
        have hjencl : ∀ t ∈ Set.Icc tPrev t0, TfJumpEncloses curSig seg t := by
          intro t ht
          exact ⟨hhj, hchk_orig, ht.1, ht.2, (hsig_on_jump t ht).1, (hsig_on_jump t ht).2,
            (his_on_jump t ht).1, (his_on_jump t ht).2, hdist_prev_on_jump t ht⟩
        exact ⟨by omega, by omega, hrStart_nn, hK1_t0,
          (his_on_jump t0 ⟨htPrev_le_t0, le_rfl⟩).1,
          by rw [hisHi_eq]; exact (his_on_jump t0 ⟨htPrev_le_t0, le_rfl⟩).2,
          htau_dist t0 ⟨htPrev_le_t0, le_rfl⟩,
          Or.inl ⟨rfl, hjencl⟩, hplat⟩
  rcases ht0_and_plat with ⟨htp_le_t0, ht0_nn, hrStart_nn, hK1_0, his_lo0, his_hi0, hE_t0, hjump_or, hplat⟩
  have ht0_le_t1_int : seg.t0Ns ≤ seg.t1Ns := by omega
  have ht0_lt_t1 : t0 < t1 := div_lt_div_of_pos_right (Int.cast_lt.mpr (by omega : seg.t0Ns < seg.t1Ns)) hTDR
  have hdt_posR : 0 < dt := div_pos (Int.cast_pos.mpr hdt_pos) hTDR
  have hdt_eq : t1 - t0 = dt := by dsimp only [t1, t0, dt, dtNs]; push_cast; ring
  have his_lin := tfIsig_linear_on_plateau hplat
  have his_t1 : tfIsig t1 = tfIsig t0 + sig * dt := by
    have h := his_lin t1 ⟨le_of_lt ht0_lt_t1, le_rfl⟩
    change tfIsig t1 = tfIsig t0 + sig * (t1 - t0) at h
    rwa [hdt_eq] at h
  have hisOut_lo : (seg.is100LoOut : ℝ) / (100 * (tfTDen : ℝ)) ≤ tfIsig t1 := by
    rw [his_t1, hisLoOut_eq]
    have : (((is100Lo + seg.sig100 * dtNs : Int)) : ℝ) / (100 * (tfTDen : ℝ)) =
        (is100Lo : ℝ) / (100 * (tfTDen : ℝ)) + sig * dt := by
      dsimp only [is100Lo, sig, dt, dtNs]; push_cast; field_simp [ne_of_gt hTDR]
    rw [this]; linarith
  have hisOut_hi : tfIsig t1 ≤ (seg.is100HiOut : ℝ) / (100 * (tfTDen : ℝ)) := by
    rw [his_t1, hisHiOut_eq]
    have : (((is100Hi + seg.sig100 * dtNs : Int)) : ℝ) / (100 * (tfTDen : ℝ)) =
        (is100Hi : ℝ) / (100 * (tfTDen : ℝ)) + sig * dt := by
      dsimp only [is100Hi, sig, dt, dtNs]; push_cast; field_simp [ne_of_gt hTDR]
    rw [this]; linarith
  -- `tfQS1Sq` polynomial approximation on `[t0, t1]`:
  set zm : ℝ := (t0 + t1) - 2 * tfIsig t0 - sig * dt
  set α : ℝ := (1 - sig) * dt
  have hzm_lo : (zm100Lo : ℝ) / (100 * (tfTDen : ℝ)) ≤ zm := by
    have : (zm100Lo : ℝ) / (100 * (tfTDen : ℝ)) =
        (t0 + t1) - 2 * ((is100Hi : ℝ) / (100 * (tfTDen : ℝ))) - sig * dt := by
      dsimp only [zm100Lo, t0, t1, sig, dt]; push_cast; field_simp [ne_of_gt hTDR]; ring
    rw [this]; linarith
  have hzm_hi : zm ≤ (zm100Hi : ℝ) / (100 * (tfTDen : ℝ)) := by
    have : (zm100Hi : ℝ) / (100 * (tfTDen : ℝ)) =
        (t0 + t1) - 2 * ((is100Lo : ℝ) / (100 * (tfTDen : ℝ))) - sig * dt := by
      dsimp only [zm100Hi, t0, t1, sig, dt]; push_cast; field_simp [ne_of_gt hTDR]; ring
    rw [this]; linarith
  have hqBounds := hqBounds_for_z zm hzm_lo hzm_hi
  have hα_eq : α = (anum : ℝ) / (aden : ℝ) := by
    dsimp only [α, sig, dt, anum, aden]; push_cast; field_simp [ne_of_gt hTDR]
  have hα_abs : |α| ≤ (1 / 16 : ℝ) := by
    have haden_pos : (0 : ℝ) < (aden : ℝ) := by dsimp only [aden]; norm_num [tfTDen]
    rw [hα_eq, abs_div, abs_of_pos haden_pos, div_le_iff₀ haden_pos]
    have h1 : ((|anum| : Int) : ℝ) ≤ ((aden / 16 : Int) : ℝ) := Int.cast_le.mpr hd_anum
    rw [Int.cast_abs] at h1
    dsimp only [anum, dtNs, aden] at h1 ⊢
    norm_num [tfTDen] at h1 ⊢; linarith
  have haS_lo : (aS : ℝ) / (seedS : ℝ) ≤ α := by
    rw [hα_eq]
    have h1 := div_le_div_of_nonneg_right
      (edivLo_le_div (anum * seedS) aden (by decide)) (le_of_lt hSR)
    have h2 : (((anum * seedS : Int) : ℝ) / (aden : ℝ)) / (seedS : ℝ) = (anum : ℝ) / (aden : ℝ) := by
      push_cast; field_simp [ne_of_gt hSR, show (aden : ℝ) ≠ 0 by norm_num [aden, tfTDen]]
    rwa [h2] at h1
  have haS_hi : α ≤ ((aS : ℝ) + 1) / (seedS : ℝ) := by
    rw [hα_eq]
    have haden : (0 : Int) < aden := by decide
    have hm := Int.emod_lt_of_pos (anum * seedS) haden
    have hdiv := Int.mul_ediv_add_emod (anum * seedS) aden
    have hle : anum * seedS ≤ (aS + 1) * aden := by dsimp only [aS, edivLo]; linarith
    have hleR : ((anum * seedS : Int) : ℝ) ≤ (((aS + 1) * aden : Int) : ℝ) := Int.cast_le.mpr hle
    have hadenR : (0 : ℝ) < (aden : ℝ) := Int.cast_pos.mpr haden
    rw [div_le_div_iff₀ hadenR hSR]
    push_cast at hleR; linarith
  set uOf : ℝ → ℝ := fun t => (2 * t - (t0 + t1)) / dt
  have hu_mem_of : ∀ t ∈ Set.Icc t0 t1, uOf t ∈ Set.Icc (-1 : ℝ) 1 := by
    intro t ht
    dsimp only [uOf]
    rw [Set.mem_Icc, le_div_iff₀ hdt_posR, div_le_iff₀ hdt_posR]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hq_approx : ∀ t ∈ Set.Icc t0 t1,
      |tfQS1Sq t - evalIntPoly seg.pq (uOf t) / (seedS : ℝ)| ≤ (seg.dqBCert : ℝ) / (seedB : ℝ) := by
    intro t ht
    have hu_mem := hu_mem_of t ht
    have hz_eq : 2 * t - 2 * tfIsig t = zm + α * uOf t := by
      have hlin_t : tfIsig t = tfIsig t0 + sig * (t - t0) := his_lin t ht
      rw [hlin_t]
      dsimp only [zm, α, uOf]
      rw [← hdt_eq]
      have hne : t1 - t0 ≠ 0 := ne_of_gt (sub_pos.mpr ht0_lt_t1)
      field_simp [hne]; ring
    have hpqDiff := hpqDiff_bound (uOf t) hu_mem
    have hpq_app := pq_approx_bound hu_mem hd_qmPos' hqmRad_ge2' hqBounds.1 hqBounds.2
      hα_abs haS_lo haS_hi hpqDiff hdq_bound'
    unfold tfQS1Sq
    rwa [hz_eq]
  -- Gronwall enclosure across `[t0, t1]`:
  set YhatOf : ℝ → Vec3 := fun t =>
    vec3Mk (evalIntPoly seg.pW (uOf t) / (seedS : ℝ))
           (evalIntPoly seg.pPi (uOf t) / (seedS : ℝ))
           (evalIntPoly seg.pT (uOf t) / (seedS : ℝ))
  set YhatDerivOf : ℝ → Vec3 := fun t =>
    vec3Mk ((2 / dt) * (evalIntPoly (polyDeriv seg.pW) (uOf t) / (seedS : ℝ)))
           ((2 / dt) * (evalIntPoly (polyDeriv seg.pPi) (uOf t) / (seedS : ℝ)))
           ((2 / dt) * (evalIntPoly (polyDeriv seg.pT) (uOf t) / (seedS : ℝ)))
  set E : ℝ → Vec3 := fun t => seedDVec (tfY t - YhatOf t)
  set E' : ℝ → Vec3 := fun t => seedDVec (tfVecField t (tfY t) - YhatDerivOf t)
  have hE_deriv : ∀ t ∈ Set.Icc t0 t1, HasDerivAt E (E' t) t := by
    intro t _
    have hu_d : HasDerivAt uOf (2 / dt) t := by
      dsimp only [uOf]
      exact ((((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (t0 + t1)).div_const dt).congr_deriv
        (by ring)
    have hp_d : ∀ p : List Int,
        HasDerivAt (fun s => evalIntPoly p (uOf s) / (seedS : ℝ))
          ((2 / dt) * (evalIntPoly (polyDeriv p) (uOf t) / (seedS : ℝ))) t := by
      intro p
      exact (((hasDerivAt_evalIntPoly p (uOf t)).comp t hu_d).div_const (seedS : ℝ)).congr_deriv
        (by ring)
    have hYh_d : HasDerivAt YhatOf (YhatDerivOf t) t :=
      hasDerivAt_vec3Mk (hp_d seg.pW) (hp_d seg.pPi) (hp_d seg.pT)
    exact hasDerivAt_seedDVec ((hasDerivAt_tfY t).sub hYh_d)
  have hdefect_at : ∀ t ∈ Set.Icc t0 t1,
      let u := uOf t
      let What := evalIntPoly seg.pW u / (seedS : ℝ)
      let Pihat := evalIntPoly seg.pPi u / (seedS : ℝ)
      let That := evalIntPoly seg.pT u / (seedS : ℝ)
      ‖seedDVec (YhatDerivOf t - tfRawFWith (tfQS1Sq t) sig What Pihat That
        ((Real.sqrt What)⁻¹) (Real.sqrt (seedDiscRRaw sig ((Real.sqrt What)⁻¹) That)))‖ ≤
        (epsDB : ℝ) / (seedB : ℝ) :=
    fun t ht => hdefect_of_q (uOf t) (hu_mem_of t ht) (tfQS1Sq t) (hq_approx t ht)
  have heps_nn : (0 : ℝ) ≤ (epsDB : ℝ) / (seedB : ℝ) :=
    le_trans (norm_nonneg _) (hdefect_at t0 ⟨le_rfl, le_of_lt ht0_lt_t1⟩)
  have hrNext_lt : (seg.rNextB : ℝ) / (seedB : ℝ) < (seg.rCapB : ℝ) / (seedB : ℝ) :=
    div_lt_div_of_pos_right (Int.cast_lt.mpr hd_out.2) hBR
  have hu_t0 : uOf t0 = -1 := by
    dsimp only [uOf]; rw [← hdt_eq]; field_simp [ne_of_gt (sub_pos.mpr ht0_lt_t1)]; ring
  have hu_t1 : uOf t1 = 1 := by
    dsimp only [uOf]; rw [← hdt_eq]; field_simp [ne_of_gt (sub_pos.mpr ht0_lt_t1)]; ring
  have hE0_bound : ‖E t0‖ ≤ (rStartB : ℝ) / (seedB : ℝ) := by
    dsimp only [E, YhatOf]; rw [hu_t0]; exact hE_t0
  have hOut_bound :
      ((rStartB : ℝ) / (seedB : ℝ) + ((epsDB : ℝ) / (seedB : ℝ)) * (t1 - t0)) *
        Real.exp (((muTotB : ℝ) / (seedB : ℝ)) * (t1 - t0)) ≤
      (seg.rNextB : ℝ) / (seedB : ℝ) := by
    rw [hdt_eq]
    have heps_dt : ((epsDB : ℝ) / (seedB : ℝ)) * dt ≤ (epsDtB : ℝ) / (seedB : ℝ) := by
      rw [hepsDtB_def]
      have hhi := div_le_div_of_nonneg_right
        (div_le_edivHi (epsDB * dtNs) tfTDen (by decide)) (le_of_lt hBR)
      calc ((epsDB : ℝ) / (seedB : ℝ)) * dt
          = (((epsDB * dtNs : Int) : ℝ) / (tfTDen : ℝ)) / (seedB : ℝ) := by
            dsimp only [dt]; push_cast; ring
        _ ≤ _ := hhi
    have hmu_dt : ((muTotB : ℝ) / (seedB : ℝ)) * dt ≤ (xB : ℝ) / (seedB : ℝ) := by
      rw [hxB_def]
      have hhi := div_le_div_of_nonneg_right
        (div_le_edivHi (muTotB * dtNs) tfTDen (by decide)) (le_of_lt hBR)
      calc ((muTotB : ℝ) / (seedB : ℝ)) * dt
          = (((muTotB * dtNs : Int) : ℝ) / (tfTDen : ℝ)) / (seedB : ℝ) := by
            dsimp only [dt]; push_cast; ring
        _ ≤ _ := hhi
    have hexp_le : Real.exp (((muTotB : ℝ) / (seedB : ℝ)) * dt) ≤ (eHiB : ℝ) / (seedB : ℝ) :=
      hexp_eight _ hmu_dt
    have hsum_le : (rStartB : ℝ) / (seedB : ℝ) + ((epsDB : ℝ) / (seedB : ℝ)) * dt ≤
        ((rStartB + epsDtB : Int) : ℝ) / (seedB : ℝ) := by
      push_cast; rw [add_div]; linarith
    have hsum_nn : 0 ≤ (rStartB : ℝ) / (seedB : ℝ) + ((epsDB : ℝ) / (seedB : ℝ)) * dt :=
      add_nonneg (div_nonneg (Int.cast_nonneg hrStart_nn) (le_of_lt hBR))
        (mul_nonneg heps_nn (le_of_lt hdt_posR))
    calc ((rStartB : ℝ) / (seedB : ℝ) + ((epsDB : ℝ) / (seedB : ℝ)) * dt) *
          Real.exp (((muTotB : ℝ) / (seedB : ℝ)) * dt)
        ≤ (((rStartB + epsDtB : Int) : ℝ) / (seedB : ℝ)) * ((eHiB : ℝ) / (seedB : ℝ)) :=
          mul_le_mul hsum_le hexp_le (le_of_lt (Real.exp_pos _)) (hsum_nn.trans hsum_le)
      _ ≤ (rOutB : ℝ) / (seedB : ℝ) := by rw [hrOutB_def]; exact mulHi_ge (rStartB + epsDtB) eHiB
      _ ≤ (seg.rNextB : ℝ) / (seedB : ℝ) := int_div_seedB_le hd_out.1
  have hK1_of_tube : ∀ t ∈ Set.Icc t0 t1, ‖E t‖ ≤ (seg.rCapB : ℝ) / (seedB : ℝ) → TfK1 t (tfY t) := by
    intro t ht hEt
    have hu := hu_mem_of t ht
    have hc := abs_comp_le_of_norm_seedDVec_le hEt
    simp only [YhatOf, PiLp.sub_apply, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two] at hc
    have hc0 : |tfY t 0 - evalIntPoly seg.pW (uOf t) / (seedS : ℝ)| ≤
        ((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ) := by
      calc _ ≤ 8 * ((seg.rCapB : ℝ) / (seedB : ℝ)) := hc.1
        _ = _ := by push_cast; ring
    have hc2 : |tfY t 2 - evalIntPoly seg.pT (uOf t) / (seedS : ℝ)| ≤ (dTB : ℝ) / (seedB : ℝ) := by
      have hhi2 := div_le_div_of_nonneg_right (div_le_edivHi seg.rCapB 2 (by decide)) (le_of_lt hBR)
      calc _ ≤ ((seg.rCapB : ℝ) / (seedB : ℝ)) / 2 := hc.2.2
        _ = ((seg.rCapB : ℝ) / ((2 : Int) : ℝ)) / (seedB : ℝ) := by push_cast; ring
        _ ≤ _ := hhi2
    have htb := htube_pt_bounds (uOf t) hu (tfY t) hc0 hc.2.1 hc2
    have hR100 : (1 / 100 : ℝ) ≤
        seedDiscRRaw (tfSigma t) ((Real.sqrt (tfY t 0))⁻¹) (tfY t 2) := by
      rw [hplat t ht]; exact htb.2.2.2.2.2.2.2.1.1
    exact ⟨htb.1, htb.2.1, by linarith [htb.2.2.1], htb.2.2.2.1, htb.2.2.2.2.1, htb.2.2.2.2.2.1, hR100⟩
  have hdiff_gronwall : ∀ t ∈ Set.Icc t0 t1, ‖E t‖ ≤ (seg.rCapB : ℝ) / (seedB : ℝ) →
      inner ℝ (E t) (E' t) ≤
        ((muTotB : ℝ) / (seedB : ℝ)) * ‖E t‖ ^ 2 +
          ((epsDB : ℝ) / (seedB : ℝ)) * ‖E t‖ := by
    intro t ht hEt
    have hu := hu_mem_of t ht
    have hK1_t := hK1_of_tube t ht hEt
    have hraw_eq := tfVecField_eq_raw_of_TfK1 hK1_t
    rw [hplat t ht] at hraw_eq
    set u := uOf t
    set What : ℝ := evalIntPoly seg.pW u / (seedS : ℝ)
    set Pihat : ℝ := evalIntPoly seg.pPi u / (seedS : ℝ)
    set That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
    set FrawY := tfRawFWith (tfQS1Sq t) sig (tfY t 0) (tfY t 1) (tfY t 2)
      ((Real.sqrt (tfY t 0))⁻¹) (Real.sqrt (seedDiscRRaw sig ((Real.sqrt (tfY t 0))⁻¹) (tfY t 2)))
    set FrawHat := tfRawFWith (tfQS1Sq t) sig What Pihat That
      ((Real.sqrt What)⁻¹) (Real.sqrt (seedDiscRRaw sig ((Real.sqrt What)⁻¹) That))
    have hE'_split : E' t = seedDVec (FrawY - FrawHat) - seedDVec (YhatDerivOf t - FrawHat) := by
      dsimp only [E']
      rw [hraw_eq, ← seedDVec_sub]
      congr 1; ext i; simp only [PiLp.sub_apply]; ring
    rw [hE'_split, inner_sub_right]
    have hjac := hjac_of_q u hu (tfQS1Sq t) (hq_approx t ht) (tfY t) hEt
    have hdef_cs : -inner ℝ (E t) (seedDVec (YhatDerivOf t - FrawHat)) ≤
        ((epsDB : ℝ) / (seedB : ℝ)) * ‖E t‖ := by
      have h1 : -inner ℝ (E t) (seedDVec (YhatDerivOf t - FrawHat)) =
          inner ℝ (E t) (-seedDVec (YhatDerivOf t - FrawHat)) := (inner_neg_right _ _).symm
      rw [h1]
      calc inner ℝ (E t) (-seedDVec (YhatDerivOf t - FrawHat))
          ≤ ‖E t‖ * ‖-seedDVec (YhatDerivOf t - FrawHat)‖ := real_inner_le_norm _ _
        _ = ‖seedDVec (YhatDerivOf t - FrawHat)‖ * ‖E t‖ := by rw [norm_neg, mul_comm]
        _ ≤ ((epsDB : ℝ) / (seedB : ℝ)) * ‖E t‖ :=
            mul_le_mul_of_nonneg_right (hdefect_at t ht) (norm_nonneg _)
    linarith
  obtain ⟨htube_on_seg, hEt1⟩ := gronwall_seedDVec_tube ht0_lt_t1
    (div_nonneg (Int.cast_nonneg hrStart_nn) (le_of_lt hBR))
    heps_nn hmu_nn hrNext_lt hE0_bound hOut_bound hE_deriv hdiff_gronwall
  -- Prove `TfSegEncloses seg t` across `[t0, t1]`:
  have hseg_encl : ∀ t ∈ Set.Icc t0 t1, TfSegEncloses seg t := by
    intro t ht
    have hu := hu_mem_of t ht
    have hEt := htube_on_seg t ht
    have hc := abs_comp_le_of_norm_seedDVec_le hEt
    simp only [YhatOf, PiLp.sub_apply, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two] at hc
    have hc0 : |tfY t 0 - evalIntPoly seg.pW (uOf t) / (seedS : ℝ)| ≤
        ((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ) := by
      calc _ ≤ 8 * ((seg.rCapB : ℝ) / (seedB : ℝ)) := hc.1
        _ = _ := by push_cast; ring
    have hc2 : |tfY t 2 - evalIntPoly seg.pT (uOf t) / (seedS : ℝ)| ≤ (dTB : ℝ) / (seedB : ℝ) := by
      have hhi2 := div_le_div_of_nonneg_right (div_le_edivHi seg.rCapB 2 (by decide)) (le_of_lt hBR)
      calc _ ≤ ((seg.rCapB : ℝ) / (seedB : ℝ)) / 2 := hc.2.2
        _ = ((seg.rCapB : ℝ) / ((2 : Int) : ℝ)) / (seedB : ℝ) := by push_cast; ring
        _ ≤ _ := hhi2
    have htb := htube_pt_bounds (uOf t) hu (tfY t) hc0 hc.2.1 hc2
    have hsig_t := hplat t ht
    have hW_pos : 0 < tfW t := htb.2.2.2.2.2.2.1
    have hR_pos : 0 < seedDiscRRaw (tfSigma t) ((Real.sqrt (tfW t))⁻¹) (tfT t) := by
      rw [hsig_t]; exact htb.2.2.2.2.2.2.2.2.1
    have hq_nn : 0 ≤ tfQS1Sq t := by unfold tfQS1Sq; positivity
    refine ⟨hchk_orig, ht.1, ht.2, hu, hsig_t, hW_pos, hR_pos,
      hc0, hc.2.1, hc2, htb.2.2.2.2.2.2.2.2.2.1, ?_, hq_nn, hq_approx t ht⟩
    rw [hsig_t]; exact htb.2.2.2.2.2.2.2.2.2.2
  -- Assemble `TfStateInv (linkTfSeg st seg)`:
  have hst_inv : TfStateInv (linkTfSeg st seg) := by
    rw [hlink_eq]
    have hYhat_t1 : YhatOf t1 =
        vec3Mk ((seg.nextW3S : ℝ) / (3 * (seedS : ℝ)))
               ((seg.nextPi3S : ℝ) / (3 * (seedS : ℝ)))
               ((seg.nextT3S : ℝ) / (3 * (seedS : ℝ))) := by
      dsimp only [YhatOf]
      rw [hu_t1, hnextW_eq, hnextPi_eq, hnextT_eq,
        eval3SEndpoint_spec seg.pW 1, eval3SEndpoint_spec seg.pPi 1, eval3SEndpoint_spec seg.pT 1]
      simp only [Int.cast_one]
      congr 1 <;> (field_simp [ne_of_gt hSR])
    unfold TfStateInv
    dsimp only
    dsimp only [E] at hEt1
    rw [hYhat_t1] at hEt1
    have hrNext_nn : 0 ≤ seg.rNextB :=
      nonneg_of_div_seedB_nonneg (le_trans (norm_nonneg _) hEt1)
    refine ⟨by omega, hrNext_nn, ?_, hisOut_lo, hisOut_hi, hEt1⟩
    intro τ hτ
    rcases le_total τ t0 with hle0 | hge0
    · exact hK1_0 τ ⟨hτ.1, hle0⟩
    · exact hK1_of_tube τ ⟨hge0, hτ.2⟩ (htube_on_seg τ ⟨hge0, hτ.2⟩)
  exact ⟨hst_inv, htp_le_t0, ht0_le_t1_int, hjump_or, hseg_encl⟩

set_option maxHeartbeats 1600000 in
private lemma stepTfSeg_sound
    {curSig lastEnd : Int} {remJumps : List (Int × Int)} {st : TfState} {seg : TfSeg}
    (hinv : TfStateInv st)
    (hzip : ∀ x : ℝ, (lastEnd : ℝ) ≤ x →
      evalJumpSum x tfJumpList = (curSig : ℝ) + evalJumpSum x remJumps)
    (hchk : checkOneTfSeg seg = true)
    (hqmR : checkTfQmRad seg = true)
    (hsched : checkOneTfSched curSig lastEnd remJumps seg = true)
    (hok : (linkTfSeg st seg).ok = true) :
    TfStateInv (linkTfSeg st seg) ∧
    seg.tPrevNs ≤ seg.t0Ns ∧ seg.t0Ns ≤ seg.t1Ns ∧
    ((seg.hasJump = true ∧
      ∀ t ∈ Set.Icc ((seg.tPrevNs : ℝ) / (tfTDen : ℝ)) ((seg.t0Ns : ℝ) / (tfTDen : ℝ)),
        TfJumpEncloses curSig seg t) ∨
     (seg.hasJump = false ∧ seg.t0Ns = seg.tPrevNs)) ∧
    (∀ t ∈ Set.Icc ((seg.t0Ns : ℝ) / (tfTDen : ℝ)) ((seg.t1Ns : ℝ) / (tfTDen : ℝ)),
      TfSegEncloses seg t) := by
  have hchk_orig : checkOneTfSeg seg = true := hchk
  have hSR : (0 : ℝ) < (seedS : ℝ) := seedS_pos
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have hTDR : (0 : ℝ) < (tfTDen : ℝ) := tfTDen_pos
  obtain ⟨_, htP, hiL, hiH, hw3, hp3, ht3, hrP, hlink_eq⟩ := unpack_linkTfSeg hok
  unfold checkTfQmRad at hqmR
  dsimp only at hqmR
  rw [decide_eq_true_eq] at hqmR
  rcases hqmR with ⟨hqmRad_ge2, hdq_eq, herrS_eq, hsHat_eq, hpTHi_eq, herrRh2_eq⟩
  unfold checkOneTfSeg at hchk
  simp (config := { zeta := false, zetaDelta := false }) only at hchk
  extract_lets tOk is100Lo is100Hi rInB dtNs
    zm100Lo zm100Hi qmMid qmRad anum aden
    aS a2S a3S a4S pqRefS2 pqDiffB aAbs a5ErrS dqB
    stW3S stPi3S stT3S jumpNum rStartB
    pWLoB pWHiB pPiLoB pPiHiB pTLoB pTHiB wTubeLoB
    ps2 pspT pT2 pPi2 pspPi ps3pT pqpPi pPi2ps3pT psps3pT innerWS2 brkWS3 fW400S5 resWPoly wsErrB errSB sHatB rh2Poly errRh2B
    sMaxB s3DiffB errS3B qHatB qMaxB rhoMaxB riMaxB s3MaxB tMaxB piMaxB prhoLoB drhNumB rhoHatLbB
    errRhoB eWPolyB brMaxB eWB innerPiS2 fPi100S3 resPiPoly ePiB innerTS2 fT100S3 resTPoly absSigM2B eTB epsDB sTubeB sTube3B dWB dPiB dTB dsMoveB dsB ds3B rMoveB rTubeLbB
    dRPrho2B drhoB riDiffB driB abs2SigM3B mIn01 dJ11B dJ12B mBrk20 dJ20B mdRdT ddRdT dJ22B etaMvtB s00K_1600 j01Part j10Part s01K_1600 j02Part j20A j20B s02K_1600 s11K_1600 s12K_1600 s22K_1600
    dS00 dS01 dS02 dS11 dS12 dS22 etaTruncB a00 a11 a22
    m2 m3 muTotB xB den8B e1 e2 e4 eHiB epsDtB rOutB at hchk
  rcases or_not_true_iff hchk with ⟨hc_tOk, hc_dt1, hchk01⟩
  rcases ite_not_false_true hchk01 with ⟨hc_zm_is, hchk02⟩
  rcases ite_not_false_true hchk02 with ⟨hc_qmPos, hchk03⟩
  rcases ite_not_false_true hchk03 with ⟨hc_anum, hchk04⟩
  rcases ite_not_false_true hchk04 with ⟨hc_dq, hchk05⟩
  rcases ite_not_false_true hchk05 with ⟨hc_start_next, hchk06⟩
  rcases ite_not_false_true hchk06 with ⟨hc_tubes, hchk07⟩
  rcases ite_not_false_true hchk07 with ⟨hc_psPos, hchk08⟩
  rcases ite_not_false_true hchk08 with ⟨hc_certs, hchk09⟩
  rcases ite_not_false_true hchk09 with ⟨hc_rhoLb, hchk10⟩
  rcases ite_not_false_true hchk10 with ⟨hc_rhoTube, hchk11⟩
  rcases ite_not_false_true hchk11 with ⟨hc_len64, hchk12⟩
  rcases ite_not_false_true hchk12 with ⟨hc_sylv1, hchk13⟩
  rcases ite_not_false_true hchk13 with ⟨hc_sylv2, hchk14⟩
  rcases ite_not_false_true hchk14 with ⟨hc_sylv3, hchk15⟩
  rcases ite_not_false_true hchk15 with ⟨hc_xB, hchk16⟩
  rcases ite_not_false_true hchk16 with ⟨hc_den8, hchk17⟩
  have hd_dt1 := of_decide_eq_true hc_dt1
  have hd_zm_is := of_decide_eq_true hc_zm_is
  have hd_qmPos := of_decide_eq_true hc_qmPos
  have hd_anum := of_decide_eq_true hc_anum
  have hd_dq := of_decide_eq_true hc_dq
  have hd_sn := of_decide_eq_true hc_start_next
  have hd_tubes := of_decide_eq_true hc_tubes
  have hd_certs := of_decide_eq_true hc_certs
  have hd_rhoLb := of_decide_eq_true hc_rhoLb
  have hd_rhoTube := of_decide_eq_true hc_rhoTube
  have hd_len64 := of_decide_eq_true hc_len64
  have hd_den8 := of_decide_eq_true hc_den8
  have hd_out := of_decide_eq_true hchk17
  rcases hd_dt1 with ⟨htPrev_nn0, hdt_pos, ht1_le10, his_le_in, hrPrev_nn0, hrCap_pos, hrCap_le⟩
  rcases hd_zm_is with ⟨hzmLo_abs, hzmHi_abs, hisLoOut_eq, hisHiOut_eq⟩
  rcases hd_sn with ⟨hrStart_le_cap, hnextW_eq, hnextPi_eq, hnextT_eq⟩
  rcases hd_tubes with ⟨hwTube_lo, hwTube_hi, hpiTube_lo, hpiTube_hi, htTube_lo, htTube_hi, hwSqrt_lo, hwSqrt_hi⟩
  -- Unify local checkOneTfSeg bindings with seg.*Cert projections using the 5 exactness checks:
  have h_errSB : errSB = seg.errSBCert := herrS_eq
  have h_sHatB : sHatB = seg.sHatBCert := hsHat_eq
  have h_pTHiB : pTHiB = seg.pTHiBCert := hpTHi_eq
  have h_errRh2B : errRh2B = seg.errRh2BCert := herrRh2_eq
  have h_dqB : dqB = seg.dqBCert := hdq_eq
  have h_tMaxB : tMaxB = seg.pTHiBCert := hpTHi_eq
  have h_sMaxB : sMaxB = seg.sHatBCert + seg.errSBCert := by
    dsimp only [sMaxB]; rw [h_sHatB, h_errSB]
  have h_errS3B : errS3B = seg.errS3BCert := by
    dsimp only [errS3B, s3DiffB, ps2, TfSeg.errS3BCert, TfSeg.ps2Cert]
    rw [h_sMaxB, h_errSB]
  have h_drhNumB : drhNumB = seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2 := by
    dsimp only [drhNumB]; rw [h_errRh2B, h_tMaxB, h_errSB]
  have h_rhoHatLbB : rhoHatLbB =
      polyLoB 1 1 seg.prho - 5 * (seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2) := by
    dsimp only [rhoHatLbB, prhoLoB]; rw [h_drhNumB]
  have hrhoLb_cert' :
      seedB / 10 < polyLoB 1 1 seg.prho -
        5 * (seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2) := by
    rwa [← h_rhoHatLbB]
  have hrhoTube_cert' :
      edivHi seedB 10 ≤ seg.rhoTubeB ∧
      mulHi seg.rhoTubeB seg.rhoTubeB ≤
        edivLo ((polyLoB 1 1 seg.prho -
          5 * (seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2)) *
          (polyLoB 1 1 seg.prho -
          5 * (seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2))) seedB -
          ((pmulInt seg.pTHiBCert dTB seg.pTHiBCert dTB).2 +
            edivHi (3 * (mulHi seg.pTHiBCert dsMoveB + mulHi sTubeB dTB)) 2) := by
    rw [← h_rhoHatLbB]; exact hd_rhoTube
  have htube_all := fun (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) =>
    tube_point_bounds_of_seg (seg := seg) hu hrCap_pos (le_refl _) (le_of_eq h_pTHiB)
      ⟨hwTube_lo, hwTube_hi⟩ ⟨hpiTube_lo, hpiTube_hi⟩
      ⟨htTube_lo, by rw [← h_pTHiB]; exact htTube_hi⟩
      ⟨hwSqrt_lo, hwSqrt_hi⟩ hc_psPos rfl rfl rfl
      ⟨le_of_eq h_errSB, le_of_eq h_sHatB⟩ (le_refl _)
      ⟨le_refl _, le_refl _, le_refl _, le_refl _⟩
      (le_of_eq h_errRh2B) hrhoLb_cert' hrhoTube_cert'
  have hd_len64' :
      seg.s00K_1600.length ≤ 64 ∧ seg.s01K_1600.length ≤ 64 ∧ seg.s02K_1600.length ≤ 64 ∧
      seg.s11K_1600.length ≤ 64 ∧ seg.s12K_1600.length ≤ 64 ∧ seg.s22K_1600.length ≤ 64 := hd_len64
  have hc_sylv1' : polyPos (polySub [seg.muB] seg.qS00Cert) = true := hc_sylv1
  have hc_sylv2' :
      polyPos (polySub (polyMul (polySub [seg.muB] seg.qS00Cert) (polySub [seg.muB] seg.qS11Cert))
        (polyMul seg.qS01Cert seg.qS01Cert)) = true := hc_sylv2
  have hc_sylv3' :
      polyPos
        (polySub
          (polyMul (polySub [seg.muB] seg.qS00Cert)
            (polySub (polyMul (polySub [seg.muB] seg.qS11Cert) (polySub [seg.muB] seg.qS22Cert))
              (polyMul seg.qS12Cert seg.qS12Cert)))
          (polyAdd (polyMul (polyMul seg.qS01Cert seg.qS01Cert) (polySub [seg.muB] seg.qS22Cert))
            (polyAdd (polyMul (polyMul seg.qS02Cert seg.qS02Cert) (polySub [seg.muB] seg.qS11Cert))
              (polyScale 2 (polyMul seg.qS01Cert (polyMul seg.qS02Cert seg.qS12Cert)))))) = true := hc_sylv3
  have h_ds3B_eq : ds3B = seg.errS3BCert + 3 * mulHi (mulHi sTubeB sTubeB) dsMoveB := by
    dsimp only [ds3B]; rw [h_errS3B]
  have h_drhoB_eq :
      drhoB =
        divHi (seg.errRh2BCert + (pmulInt seg.pTHiBCert dTB seg.pTHiBCert dTB).2 +
          edivHi (3 * (pmulInt seg.sHatBCert dsB seg.pTHiBCert dTB).2) 2) (2 * seg.rhoTubeB) := rfl
  have h_driB_eq :
      driB =
        divHi (polyHiB 2 1 (polySub (polyMul seg.prho seg.prhoInv) [seedS ^ 2]) +
          mulHi seg.riMaxBCert drhoB) seg.rhoTubeB := rfl
  have h_epsDB_eq :
      epsDB =
        let eWPolyB' : Int := polyHiB 5 (400 * dtNs) seg.resWPolyCert
        let brMaxB' : Int :=
          polyHiB 4 100 (polyMul seg.pPi seg.brkWS3Cert) +
            6 * mulHi (mulHi seg.pPiHiBCert seg.pPiHiBCert) (mulHi seg.pTHiBCert seg.errSBCert)
        let qMaxB' : Int := seg.qHatBCert + seg.dqBCert
        let eWB' : Int :=
          eWPolyB' +
            edivHi (3 * mulHi qMaxB'
              (mulHi (mulHi seg.pPiHiBCert seg.pPiHiBCert) (mulHi seg.pTHiBCert seg.errSBCert))) 2 +
            edivHi (mulHi seg.dqBCert brMaxB') 4
        let innerPiS2' : List Int :=
          polyAdd [(2 * seg.sig100 - 300) * (seedS ^ 2)] (polyScale 300 seg.pspTCert)
        let fPi8S3' : List Int :=
          polyAdd (polyMul seg.pPi innerPiS2')
            (polyScale (200 * seedS) (polySub seg.pspTCert seg.pT2Cert))
        let resPiPoly' : List Int :=
          polySub (polyScale (200 * tfTDen * (seedS ^ 2)) (polyDeriv seg.pPi))
            (polyScale dtNs fPi8S3')
        let ePiB' : Int :=
          polyHiB 3 (100 * dtNs) resPiPoly' +
            mulHi (3 * seg.pPiHiBCert + 2 * seedB) (mulHi seg.pTHiBCert seg.errSBCert)
        let innerTS2' : List Int :=
          polyAdd [(seg.sig100 - 200) * (seedS ^ 2)]
            (polyAdd (polyScale 300 seg.pspTCert) (polyScale (400 * seedS) seg.prho))
        let fT16S3' : List Int :=
          polyAdd (polyScale ((seg.sig100 - 300) * (seedS ^ 2)) seg.pT) (polyMul seg.ps innerTS2')
        let resTPoly' : List Int :=
          polySub (polyScale (200 * tfTDen * (seedS ^ 2)) (polyDeriv seg.pT))
            (polyScale dtNs fT16S3')
        let sMaxB' : Int := seg.sHatBCert + seg.errSBCert
        let absSigM2B' : Int := edivHi (|seg.sig100 - 200| * seedB) 100
        let errRhoB' : Int :=
          divHi (seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2)
            (polyLoB 1 1 seg.prho -
              5 * (seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2))
        let eTB' : Int :=
          polyHiB 3 (100 * dtNs) resTPoly' +
            mulHi (6 * mulHi sMaxB' seg.pTHiBCert + absSigM2B' + 4 * seg.rhoMaxBCert) seg.errSBCert +
            4 * mulHi sMaxB' errRhoB'
        edivHi eWB' 8 + ePiB' + 2 * eTB' := by
    dsimp only [epsDB, eWB, eWPolyB, brMaxB, qMaxB, qHatB, piMaxB, pPiHiB, ePiB, resPiPoly,
      fPi100S3, innerPiS2, eTB, resTPoly, fT100S3, innerTS2, absSigM2B, errRhoB, rhoMaxB,
      resWPoly, fW400S5, brkWS3, innerWS2, pqpPi, pspT, pT2, dtNs,
      TfSeg.resWPolyCert, TfSeg.brkWS3Cert, TfSeg.pqpPiCert, TfSeg.pspTCert, TfSeg.pT2Cert,
      TfSeg.pPiHiBCert, TfSeg.qHatBCert, TfSeg.rhoMaxBCert]
    rw [h_dqB, h_tMaxB, h_errSB, h_sMaxB, h_drhNumB, h_rhoHatLbB]
  have hmu_nn : (0 : ℝ) ≤ (muTotB : ℝ) / (seedB : ℝ) :=
    div_nonneg (Int.cast_nonneg (le_max_left (0 : Int) _)) (le_of_lt hBR)
  have hetaMvt_eq : etaMvtB = calcEtaMvtB seg dsB ds3B drhoB driB := by
    dsimp only [calcEtaMvtB, calcDJ00B, calcDJ01_10B, calcDJ02_20B, calcDJ11B, calcDJ12B, calcDJ22B,
      etaMvtB, dJ11B, dJ12B, dJ20B, dJ22B, piMaxB, pPiHiB, dPiB, dTB,
      qHatB, s3MaxB, riMaxB, mIn01, abs2SigM3B, mBrk20, absSigM2B, rhoMaxB, mdRdT, ddRdT,
      TfSeg.pPiHiBCert, TfSeg.qHatBCert, TfSeg.s3MaxBCert, TfSeg.riMaxBCert, TfSeg.rhoMaxBCert]
    ring
  have hetaTrunc_eq :
      max (seg.dS00Cert + seg.dS01Cert + seg.dS02Cert)
        (max (seg.dS11Cert + seg.dS01Cert + seg.dS12Cert)
          (seg.dS22Cert + seg.dS02Cert + seg.dS12Cert)) = etaTruncB := rfl
  have hmuTot_eq :
      max 0 (seg.muB + calcEtaMvtB seg dsB ds3B drhoB driB +
        max (seg.dS00Cert + seg.dS01Cert + seg.dS02Cert)
          (max (seg.dS11Cert + seg.dS01Cert + seg.dS12Cert)
            (seg.dS22Cert + seg.dS02Cert + seg.dS12Cert))) = muTotB := by
    rw [hetaTrunc_eq, ← hetaMvt_eq]
  have hepsDtB_def : epsDtB = edivHi (epsDB * dtNs) tfTDen := rfl
  have hxB_def : xB = edivHi (muTotB * dtNs) tfTDen := rfl
  have hexp_eight : ∀ v : ℝ, v ≤ (xB : ℝ) / (seedB : ℝ) → Real.exp v ≤ (eHiB : ℝ) / (seedB : ℝ) :=
    fun _ hv => exp_eight_bound hv hd_den8
  have hrOutB_def : rOutB = mulHi (rStartB + epsDtB) eHiB := rfl
  set qPair : Int × Int := tfExp16SBounds zm100Lo zm100Hi with hqPair_def
  have hqBounds_for_z :
      ∀ z : ℝ,
        (zm100Lo : ℝ) / (100 * (tfTDen : ℝ)) ≤ z →
        z ≤ (zm100Hi : ℝ) / (100 * (tfTDen : ℝ)) →
        (qPair.1 : ℝ) / (seedS : ℝ) ≤ (142884 / 15625 : ℝ) * Real.exp z ∧
        (142884 / 15625 : ℝ) * Real.exp z ≤ (qPair.2 : ℝ) / (seedS : ℝ) :=
    fun _ hzLo hzHi => tfExp16SBounds_spec hzmLo_abs hzmHi_abs hzLo hzHi hd_qmPos
  have hd_qmPos' : 0 < qPair.1 := hd_qmPos
  have hqmRad_ge2' : 2 ≤ qPair.2 - qPair.1 := hqmRad_ge2
  have hqmMid_eq : qmMid = (qPair.1 + qPair.2) / 2 := rfl
  have hdq_bound' :
      pqDiffB + edivHi ((qPair.2 - qPair.1) * 17 * seedB) (16 * seedS) +
        edivHi (qPair.2 * a5ErrS * seedB) (seedS * seedS) ≤ seg.dqBCert := hd_dq
  have hpqDiff_bound :
      ∀ u : ℝ, u ∈ Set.Icc (-1 : ℝ) 1 →
        |evalIntPoly seg.pq u / (seedS : ℝ) -
          ((qmMid : ℝ) / (seedS : ℝ)) *
            (1 + ((aS : ℝ) / (seedS : ℝ)) * u + ((a2S : ℝ) / (seedS : ℝ)) * u ^ 2 +
              ((a3S : ℝ) / (seedS : ℝ)) * u ^ 3 + ((a4S : ℝ) / (seedS : ℝ)) * u ^ 4)| ≤
        (pqDiffB : ℝ) / (seedB : ℝ) := by
    intro u hu_mem
    have hid : evalIntPoly seg.pq u / (seedS : ℝ) -
        ((qmMid : ℝ) / (seedS : ℝ)) *
          (1 + ((aS : ℝ) / (seedS : ℝ)) * u + ((a2S : ℝ) / (seedS : ℝ)) * u ^ 2 +
            ((a3S : ℝ) / (seedS : ℝ)) * u ^ 3 + ((a4S : ℝ) / (seedS : ℝ)) * u ^ 4) =
        evalIntPoly (polySub (polyScale seedS seg.pq) pqRefS2) u /
          (((seedS : ℝ) ^ 2) * ((1 : Int) : ℝ)) := by
      dsimp only [pqRefS2]
      simp only [evalIntPoly_polySub, evalIntPoly_polyScale, evalIntPoly, mul_zero, add_zero]
      push_cast; field_simp [ne_of_gt hSR]; ring
    rw [hid, abs_div, abs_of_pos (mul_pos (pow_pos hSR 2) (by norm_num))]
    exact abs_evalIntPoly_le_polyHiB hu_mem 2 1 (by decide) _
  have hjump_nn : 0 ≤ jumpNum :=
    add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (by decide) (abs_nonneg _)))
      (mul_nonneg (by decide) (abs_nonneg _))
  have hcenter_jump :
      ‖seedDVec (vec3Mk ((seg.prevW3S : ℝ) / (3 * (seedS : ℝ)))
                        ((seg.prevPi3S : ℝ) / (3 * (seedS : ℝ)))
                        ((seg.prevT3S : ℝ) / (3 * (seedS : ℝ))) -
                 vec3Mk (evalIntPoly seg.pW (-1) / (seedS : ℝ))
                        (evalIntPoly seg.pPi (-1) / (seedS : ℝ))
                        (evalIntPoly seg.pT (-1) / (seedS : ℝ)))‖ ≤
        ((edivHi (jumpNum * seedB) (24 * seedS) : Int) : ℝ) / (seedB : ℝ) := by
    have hl1 := norm_seedDVec_le_l1
      (vec3Mk ((seg.prevW3S : ℝ) / (3 * (seedS : ℝ)))
              ((seg.prevPi3S : ℝ) / (3 * (seedS : ℝ)))
              ((seg.prevT3S : ℝ) / (3 * (seedS : ℝ))) -
       vec3Mk (evalIntPoly seg.pW (-1) / (seedS : ℝ))
              (evalIntPoly seg.pPi (-1) / (seedS : ℝ))
              (evalIntPoly seg.pT (-1) / (seedS : ℝ)))
    simp only [PiLp.sub_apply, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two] at hl1
    have hw_ep := eval3SEndpoint_spec seg.pW (-1)
    have hpi_ep := eval3SEndpoint_spec seg.pPi (-1)
    have ht_ep := eval3SEndpoint_spec seg.pT (-1)
    simp only [Int.cast_neg, Int.cast_one] at hw_ep hpi_ep ht_ep
    have hw_d : |(seg.prevW3S : ℝ) / (3 * (seedS : ℝ)) - evalIntPoly seg.pW (-1) / (seedS : ℝ)| / 8 =
        (|(stW3S - seg.prevW3S : Int)| : ℝ) / (24 * (seedS : ℝ)) := by
      have : (seg.prevW3S : ℝ) / (3 * (seedS : ℝ)) - evalIntPoly seg.pW (-1) / (seedS : ℝ) =
          -(((((stW3S : Int) : ℝ) - (seg.prevW3S : ℝ)) / (3 * (seedS : ℝ)))) := by
        dsimp only [stW3S]; rw [hw_ep]; field_simp [ne_of_gt hSR]; ring
      rw [this, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * (seedS : ℝ))]
      push_cast; ring
    have hpi_d : |(seg.prevPi3S : ℝ) / (3 * (seedS : ℝ)) - evalIntPoly seg.pPi (-1) / (seedS : ℝ)| =
        8 * (|(stPi3S - seg.prevPi3S : Int)| : ℝ) / (24 * (seedS : ℝ)) := by
      have : (seg.prevPi3S : ℝ) / (3 * (seedS : ℝ)) - evalIntPoly seg.pPi (-1) / (seedS : ℝ) =
          -(((((stPi3S : Int) : ℝ) - (seg.prevPi3S : ℝ)) / (3 * (seedS : ℝ)))) := by
        dsimp only [stPi3S]; rw [hpi_ep]; field_simp [ne_of_gt hSR]; ring
      rw [this, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * (seedS : ℝ))]
      push_cast; ring
    have ht_d : 2 * |(seg.prevT3S : ℝ) / (3 * (seedS : ℝ)) - evalIntPoly seg.pT (-1) / (seedS : ℝ)| =
        16 * (|(stT3S - seg.prevT3S : Int)| : ℝ) / (24 * (seedS : ℝ)) := by
      have : (seg.prevT3S : ℝ) / (3 * (seedS : ℝ)) - evalIntPoly seg.pT (-1) / (seedS : ℝ) =
          -(((((stT3S : Int) : ℝ) - (seg.prevT3S : ℝ)) / (3 * (seedS : ℝ)))) := by
        dsimp only [stT3S]; rw [ht_ep]; field_simp [ne_of_gt hSR]; ring
      rw [this, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * (seedS : ℝ))]
      push_cast; ring
    have hsum_eq : (|(stW3S - seg.prevW3S : Int)| : ℝ) / (24 * (seedS : ℝ)) +
        8 * (|(stPi3S - seg.prevPi3S : Int)| : ℝ) / (24 * (seedS : ℝ)) +
        16 * (|(stT3S - seg.prevT3S : Int)| : ℝ) / (24 * (seedS : ℝ)) =
        (((jumpNum * seedB : Int) : ℝ) / ((24 * seedS : Int) : ℝ)) / (seedB : ℝ) := by
      dsimp only [jumpNum]; push_cast; field_simp [ne_of_gt hSR, ne_of_gt hBR]
    have hhi := div_le_div_of_nonneg_right
      (div_le_edivHi (jumpNum * seedB) (24 * seedS) (by decide)) (le_of_lt hBR)
    exact hl1.trans (by rw [hw_d, hpi_d, ht_d, hsum_eq]; exact hhi)
  have hrStart_nojump : seg.hasJump = false →
      rStartB = seg.rPrevB + edivHi (jumpNum * seedB) (24 * seedS) := by
    intro hhj; dsimp only [rStartB, rInB]; simp [hhj]
  have hrStart_jump : seg.hasJump = true →
      rStartB = seg.rPrevB + edivHi (4000 * seedB) tfTDen + edivHi (jumpNum * seedB) (24 * seedS) := by
    intro hhj; dsimp only [rStartB, rInB]; simp [hhj]
  have htube_pt_bounds :
      ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ Z : Vec3,
        |Z 0 - evalIntPoly seg.pW u / (seedS : ℝ)| ≤ ((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ) →
        |Z 1 - evalIntPoly seg.pPi u / (seedS : ℝ)| ≤ (seg.rCapB : ℝ) / (seedB : ℝ) →
        |Z 2 - evalIntPoly seg.pT u / (seedS : ℝ)| ≤ (dTB : ℝ) / (seedB : ℝ) →
        (1 / 2 : ℝ) ≤ Z 0 ∧ Z 0 ≤ 8 ∧
        (1 / 5 : ℝ) ≤ Z 1 ∧ Z 1 ≤ 4 ∧
        (-1 / 5 : ℝ) ≤ Z 2 ∧ Z 2 ≤ 11 / 10 ∧
        0 < Z 0 ∧
        ((1 / 100 : ℝ) ≤ seedDiscRRaw ((seg.sig100 : ℝ) / 100) ((Real.sqrt (Z 0))⁻¹) (Z 2) ∧
          ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2 ≤
            seedDiscRRaw ((seg.sig100 : ℝ) / 100) ((Real.sqrt (Z 0))⁻¹) (Z 2)) ∧
        0 < seedDiscRRaw ((seg.sig100 : ℝ) / 100) ((Real.sqrt (Z 0))⁻¹) (Z 2) ∧
        |(Real.sqrt (Z 0))⁻¹ - evalIntPoly seg.ps u / (seedS : ℝ)| ≤ (dsB : ℝ) / (seedB : ℝ) ∧
        |Real.sqrt (seedDiscRRaw ((seg.sig100 : ℝ) / 100) ((Real.sqrt (Z 0))⁻¹) (Z 2)) -
          evalIntPoly seg.prho u / (seedS : ℝ)| ≤
          ((divHi (seg.errRh2BCert + (pmulInt seg.pTHiBCert dTB seg.pTHiBCert dTB).2 +
            edivHi (3 * (pmulInt seg.sHatBCert dsB seg.pTHiBCert dTB).2) 2) (2 * seg.rhoTubeB) : Int) : ℝ) /
            (seedB : ℝ) := by
    intro u hu Z hz0 hz1 hz2
    have htb := (htube_all u hu).2 Z hz0 hz1 hz2
    exact ⟨htb.1, htb.2.1, htb.2.2.1, htb.2.2.2.1, htb.2.2.2.2.1, htb.2.2.2.2.2.1,
      htb.2.2.2.2.2.2.1, htb.2.2.2.2.2.2.2.1, htb.2.2.2.2.2.2.2.2.1,
      htb.2.2.2.2.2.2.2.2.2.1, htb.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hdefect_of_q :
      ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ qVal : ℝ,
        |qVal - evalIntPoly seg.pq u / (seedS : ℝ)| ≤ (seg.dqBCert : ℝ) / (seedB : ℝ) →
        let dt : ℝ := ((dtNs : Int) : ℝ) / (tfTDen : ℝ)
        let sig : ℝ := (seg.sig100 : ℝ) / 100
        let What : ℝ := evalIntPoly seg.pW u / (seedS : ℝ)
        let Pihat : ℝ := evalIntPoly seg.pPi u / (seedS : ℝ)
        let That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
        ‖seedDVec (vec3Mk ((2 / dt) * (evalIntPoly (polyDeriv seg.pW) u / (seedS : ℝ)))
                          ((2 / dt) * (evalIntPoly (polyDeriv seg.pPi) u / (seedS : ℝ)))
                          ((2 / dt) * (evalIntPoly (polyDeriv seg.pT) u / (seedS : ℝ))) -
          tfRawFWith qVal sig What Pihat That
            ((Real.sqrt What)⁻¹) (Real.sqrt (seedDiscRRaw sig ((Real.sqrt What)⁻¹) That)))‖ ≤
          (epsDB : ℝ) / (seedB : ℝ) := by
    intro u hu qVal hdq_u
    have htb_c := (htube_all u hu).1
    have hqMax_u : |qVal| ≤ ((seg.qHatBCert + seg.dqBCert : Int) : ℝ) / (seedB : ℝ) := by
      have h1 : |qVal| ≤ |evalIntPoly seg.pq u / (seedS : ℝ)| +
          |qVal - evalIntPoly seg.pq u / (seedS : ℝ)| := by
        calc |qVal| = |(evalIntPoly seg.pq u / (seedS : ℝ)) +
              (qVal - evalIntPoly seg.pq u / (seedS : ℝ))| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have h2 := add_le_add htb_c.2.2.2.2.1 hdq_u
      have h3 : (seg.qHatBCert : ℝ) / (seedB : ℝ) + (seg.dqBCert : ℝ) / (seedB : ℝ) =
          ((seg.qHatBCert + seg.dqBCert : Int) : ℝ) / (seedB : ℝ) := by
        push_cast; rw [add_div]
      exact h1.trans (h3 ▸ h2)
    rw [h_epsDB_eq]
    exact raw_defect_at_yhat_bound hu hdt_pos rfl rfl rfl rfl rfl
      htb_c.1 htb_c.2.1 htb_c.2.2.1 htb_c.2.2.2.2.2.2.2.1
      hqMax_u hdq_u htb_c.2.2.2.2.2.1 (fun _ hs => hs ▸ htb_c.2.2.2.2.2.2.2.2)
  have hjac_of_q :
      ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ qVal : ℝ,
        |qVal - evalIntPoly seg.pq u / (seedS : ℝ)| ≤ (seg.dqBCert : ℝ) / (seedB : ℝ) →
        ∀ Z : Vec3,
          ‖seedDVec (Z - vec3Mk (evalIntPoly seg.pW u / (seedS : ℝ))
                                (evalIntPoly seg.pPi u / (seedS : ℝ))
                                (evalIntPoly seg.pT u / (seedS : ℝ)))‖ ≤
            (seg.rCapB : ℝ) / (seedB : ℝ) →
          let sig : ℝ := (seg.sig100 : ℝ) / 100
          let What : ℝ := evalIntPoly seg.pW u / (seedS : ℝ)
          let Pihat : ℝ := evalIntPoly seg.pPi u / (seedS : ℝ)
          let That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
          inner ℝ (seedDVec (Z - vec3Mk What Pihat That))
            (seedDVec (tfRawFWith qVal sig (Z 0) (Z 1) (Z 2)
              ((Real.sqrt (Z 0))⁻¹) (Real.sqrt (seedDiscRRaw sig ((Real.sqrt (Z 0))⁻¹) (Z 2))) -
              tfRawFWith qVal sig What Pihat That
                ((Real.sqrt What)⁻¹) (Real.sqrt (seedDiscRRaw sig ((Real.sqrt What)⁻¹) That)))) ≤
            ((muTotB : ℝ) / (seedB : ℝ)) * ‖seedDVec (Z - vec3Mk What Pihat That)‖ ^ 2 := by
    intro u hu qVal hdq_u Z hZ
    have htb_c := (htube_all u hu).1
    have htube_pt : ∀ W : Vec3,
        |W 0 - evalIntPoly seg.pW u / (seedS : ℝ)| ≤ ((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ) →
        |W 1 - evalIntPoly seg.pPi u / (seedS : ℝ)| ≤ (seg.rCapB : ℝ) / (seedB : ℝ) →
        |W 2 - evalIntPoly seg.pT u / (seedS : ℝ)| ≤ ((edivHi seg.rCapB 2 : Int) : ℝ) / (seedB : ℝ) →
        0 < W 0 ∧
        0 < seedDiscRRaw ((seg.sig100 : ℝ) / 100) ((Real.sqrt (W 0))⁻¹) (W 2) ∧
        |(Real.sqrt (W 0))⁻¹ - evalIntPoly seg.ps u / (seedS : ℝ)| ≤ (dsB : ℝ) / (seedB : ℝ) ∧
        |((Real.sqrt (W 0))⁻¹) ^ 3 - evalIntPoly seg.ps3 u / (seedS : ℝ)| ≤ (ds3B : ℝ) / (seedB : ℝ) ∧
        |Real.sqrt (seedDiscRRaw ((seg.sig100 : ℝ) / 100) ((Real.sqrt (W 0))⁻¹) (W 2)) -
          evalIntPoly seg.prho u / (seedS : ℝ)| ≤ (drhoB : ℝ) / (seedB : ℝ) ∧
        |(Real.sqrt (seedDiscRRaw ((seg.sig100 : ℝ) / 100) ((Real.sqrt (W 0))⁻¹) (W 2)))⁻¹ -
          evalIntPoly seg.prhoInv u / (seedS : ℝ)| ≤ (driB : ℝ) / (seedB : ℝ) := by
      intro W hw0 hw1 hw2
      have htb := (htube_all u hu).2 W hw0 hw1 hw2
      refine ⟨htb.2.2.2.2.2.2.1, htb.2.2.2.2.2.2.2.2.1, htb.2.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
      · rw [h_ds3B_eq]; exact htb.2.2.2.2.2.2.2.2.2.2.1
      · rw [h_drhoB_eq]; exact htb.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [h_driB_eq, h_drhoB_eq]; exact htb.2.2.2.2.2.2.2.2.2.2.2.2
    have hjac := raw_jacobian_one_sided_bound hu
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl⟩
      hd_len64' hc_sylv1' hc_sylv2' hc_sylv3'
      htb_c.1 htb_c.2.1 htb_c.2.2.1 htb_c.2.2.2.1 htb_c.2.2.2.2.1 hdq_u
      htb_c.2.2.2.2.2.1 htb_c.2.2.2.2.2.2.1 hZ htube_pt
    dsimp only at hjac
    rwa [hmuTot_eq] at hjac
  exact stepTfSeg_gronwall_core hchk_orig hinv hzip hsched hok hdt_pos hisLoOut_eq hisHiOut_eq
    hrStart_le_cap hnextW_eq hnextPi_eq hnextT_eq hd_anum hd_out hmu_nn hepsDtB_def hxB_def
    hexp_eight hrOutB_def hqBounds_for_z hd_qmPos' hqmRad_ge2' hdq_bound'
    (fun u hu => by rw [← hqmMid_eq]; exact hpqDiff_bound u hu)
    hjump_nn hcenter_jump hrStart_nojump hrStart_jump htube_pt_bounds hdefect_of_q hjac_of_q

private lemma checkTfSchedule_cons (curSig lastEnd : Int) (remJumps : List (Int × Int))
    (seg : TfSeg) (srest : List TfSeg) :
    checkTfSchedule curSig lastEnd remJumps (seg :: srest) =
      if seg.hasJump then
        match remJumps with
        | [] => false
        | (_, _) :: jrest =>
          checkOneTfSched curSig lastEnd remJumps seg &&
            checkTfSchedule seg.sig100 seg.t0Ns jrest srest
      else
        checkOneTfSched curSig lastEnd remJumps seg &&
          checkTfSchedule curSig lastEnd remJumps srest := by
  cases remJumps <;> cases h : seg.hasJump <;> simp [checkTfSchedule, checkOneTfSched, h]

private lemma foldl_linkTfSeg_sound :
    ∀ (l : List TfSeg) (curSig lastEnd : Int) (remJumps : List (Int × Int)) (st : TfState),
      TfStateInv st →
      (∀ x : ℝ, (lastEnd : ℝ) ≤ x →
        evalJumpSum x tfJumpList = (curSig : ℝ) + evalJumpSum x remJumps) →
      l.all checkOneTfSeg = true →
      l.all checkTfQmRad = true →
      checkTfSchedule curSig lastEnd remJumps l = true →
      (l.foldl linkTfSeg st).ok = true →
      TfStateInv (l.foldl linkTfSeg st) ∧
      TfListCovers curSig st.tPrevNs (l.foldl linkTfSeg st).tPrevNs l := by
  intro l
  induction l with
  | nil =>
    intro curSig lastEnd remJumps st hinv _ _ _ _ _
    exact ⟨hinv, rfl⟩
  | cons seg srest ih =>
    intro curSig lastEnd remJumps st hinv hzip hchk_all hqm_all hsched_all hok_all
    simp only [List.all_cons, Bool.and_eq_true] at hchk_all hqm_all
    simp only [List.foldl_cons] at hok_all ⊢
    have hstep_ok : (linkTfSeg st seg).ok = true := by
      cases hs : (linkTfSeg st seg).ok
      · exfalso
        have hf := foldl_linkTfSeg_ok_false srest (linkTfSeg st seg) hs
        rw [hf] at hok_all
        exact Bool.false_ne_true hok_all
      · rfl
    obtain ⟨_, htP, _, _, _, _, _, _, hlink_eq⟩ := unpack_linkTfSeg hstep_ok
    have hnext_tP : (linkTfSeg st seg).tPrevNs = seg.t1Ns := by rw [hlink_eq]
    rw [checkTfSchedule_cons] at hsched_all
    cases hhj : seg.hasJump
    · simp only [hhj, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hsched_all
      obtain ⟨hinv1, hle1, hle2, hjor, hseg⟩ :=
        stepTfSeg_sound hinv hzip hchk_all.1 hqm_all.1 hsched_all.1 hstep_ok
      have hsig_eq : seg.sig100 = curSig := by
        have h1 := hsched_all.1
        unfold checkOneTfSched at h1
        simp only [hhj, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1
        exact h1.1.2.2
      obtain ⟨hinv_end, hcov_rest⟩ :=
        ih curSig lastEnd remJumps (linkTfSeg st seg) hinv1 hzip hchk_all.2 hqm_all.2 hsched_all.2 hok_all
      rw [hnext_tP, ← hsig_eq] at hcov_rest
      exact ⟨hinv_end, htP.symm, hle1, hle2, hjor, hseg, hcov_rest⟩
    · simp only [hhj, ↓reduceIte] at hsched_all
      cases hrem : remJumps with
      | nil => rw [hrem] at hsched_all; exact Bool.false_ne_true hsched_all |>.elim
      | cons jhd jrest =>
        rcases jhd with ⟨tj, dsig⟩
        rw [hrem] at hsched_all
        simp only [Bool.and_eq_true] at hsched_all
        have hzip_cur : ∀ x : ℝ, (lastEnd : ℝ) ≤ x →
            evalJumpSum x tfJumpList = (curSig : ℝ) + evalJumpSum x ((tj, dsig) :: jrest) := by
          rwa [← hrem]
        obtain ⟨hinv1, hle1, hle2, hjor, hseg⟩ :=
          stepTfSeg_sound hinv hzip_cur hchk_all.1 hqm_all.1 hsched_all.1 hstep_ok
        have hzip_next : ∀ x : ℝ, (seg.t0Ns : ℝ) ≤ x →
            evalJumpSum x tfJumpList = (seg.sig100 : ℝ) + evalJumpSum x jrest := by
          intro x hx
          have hp := hsched_all.1
          unfold checkOneTfSched at hp
          simp only [hhj, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp
          rcases hp.1 with ⟨hlast_le, _, ht0_eq, hsig_eq, _, _, _⟩
          have hx_last : (lastEnd : ℝ) ≤ x := by
            have h1 : (lastEnd : ℝ) ≤ (seg.t0Ns : ℝ) := by exact_mod_cast (by omega : lastEnd ≤ seg.t0Ns)
            linarith
          have h1 : 1 ≤ x - (tj : ℝ) := by
            rw [ht0_eq] at hx; push_cast at hx; linarith
          rw [hzip_cur x hx_last]
          simp only [evalJumpSum, Real.smoothTransition.one_of_one_le h1, mul_one, ← add_assoc]
          rw [hsig_eq]; push_cast; ring
        obtain ⟨hinv_end, hcov_rest⟩ :=
          ih seg.sig100 seg.t0Ns jrest (linkTfSeg st seg) hinv1 hzip_next
            hchk_all.2 hqm_all.2 hsched_all.2 hok_all
        rw [hnext_tP] at hcov_rest
        exact ⟨hinv_end, htP.symm, hle1, hle2, hjor, hseg, hcov_rest⟩

private lemma finalTfState_inv_and_covers :
    TfStateInv expectedFinalTfState ∧ TfListCovers 0 0 (10 * tfTDen) allTfSegs := by
  have hok : (allTfSegs.foldl linkTfSeg initTfState).ok = true := by
    change finalTfState.ok = true
    rw [finalTfState_eq]; rfl
  obtain ⟨hinv, hcov⟩ :=
    foldl_linkTfSeg_sound allTfSegs 0 0 tfJumpList initTfState initTfState_inv
      (fun x _ => by simp) checkAllTfSegs_eq_true allTfSegs_qmRad_ok checkTfSchedule_ok hok
  change TfStateInv finalTfState at hinv
  change TfListCovers 0 initTfState.tPrevNs finalTfState.tPrevNs allTfSegs at hcov
  rw [finalTfState_eq] at hinv hcov
  exact ⟨hinv, hcov⟩

/-- Full 221-segment Chebyshev–Sylvester enclosure covering `[0, 10]` for `TrapFreeRationalBarrier`. -/
lemma allTfSegs_covers : TfListCovers 0 0 (10 * tfTDen) allTfSegs :=
  finalTfState_inv_and_covers.2

private lemma tf_terminal_at_ten :
    (∀ τ ∈ Set.Icc (0 : ℝ) (10 : ℝ), TfK1 τ (tfY τ)) ∧
    0 < tfQS1Sq (10 : ℝ) ∧
    tfQS1Sq (10 : ℝ) < (1 / 100 : ℝ) ∧
    (99 / 100 : ℝ) < tfW (10 : ℝ) ∧ tfW (10 : ℝ) < (101 / 100 : ℝ) ∧
    (35 / 100000 : ℝ) ≤ 1 - tfW (10 : ℝ) ∧
    (-5 : ℝ) < tfPi (10 : ℝ) ∧ tfPi (10 : ℝ) < (3 / 2 : ℝ) ∧
    (-18 / 1000 : ℝ) < tfT (10 : ℝ) ∧ tfT (10 : ℝ) < (-33 / 2000 : ℝ) := by
  have hSR : (0 : ℝ) < (seedS : ℝ) := seedS_pos
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have hTDR : (0 : ℝ) < (tfTDen : ℝ) := tfTDen_pos
  obtain ⟨hinv, _⟩ := finalTfState_inv_and_covers
  rcases hinv with ⟨_, _, hK1_end, hisLo_end, _, hnorm_end⟩
  have ht10 : (expectedFinalTfState.tPrevNs : ℝ) / (tfTDen : ℝ) = (10 : ℝ) := by
    norm_num [expectedFinalTfState, tfTDen]
  rw [ht10] at hK1_end hisLo_end hnorm_end
  -- `tfQS1Sq 10 < 1/100` via `tfExp16SBounds_spec`:
  set zm10 : Int := 200 * (10 * tfTDen) - 2 * expectedFinalTfState.is100Lo
  have hzm10_abs : |zm10| ≤ 800 * tfTDen := by decide
  have hzm10_hi : 2 * (10 : ℝ) - 2 * tfIsig (10 : ℝ) ≤ (zm10 : ℝ) / (100 * (tfTDen : ℝ)) := by
    have : (zm10 : ℝ) / (100 * (tfTDen : ℝ)) =
        2 * (10 : ℝ) - 2 * ((expectedFinalTfState.is100Lo : ℝ) / (100 * (tfTDen : ℝ))) := by
      dsimp only [zm10]; norm_num [expectedFinalTfState, tfTDen]
    rw [this]; linarith
  set z10 : ℝ := 2 * (10 : ℝ) - 2 * tfIsig (10 : ℝ)
  have hz10_ge : (-700 : ℝ) / 100 ≤ z10 := by
    -- Wait: let's also bound z10 from below using `hisHi_end`!
    have hisHi := finalTfState_inv_and_covers.1.2.2.2.2.1
    rw [ht10] at hisHi
    have h1 : (expectedFinalTfState.is100Hi : ℝ) / (100 * (tfTDen : ℝ)) ≤ (1350 / 100 : ℝ) := by
      norm_num [expectedFinalTfState, tfTDen]
    dsimp only [z10]; linarith
  set zm10Lo : Int := -700 * tfTDen
  have hzm10Lo_abs : |zm10Lo| ≤ 800 * tfTDen := by decide
  have hzm10_lo : (zm10Lo : ℝ) / (100 * (tfTDen : ℝ)) ≤ z10 := by
    have : (zm10Lo : ℝ) / (100 * (tfTDen : ℝ)) = (-700 : ℝ) / 100 := by
      dsimp only [zm10Lo]; norm_num [tfTDen]
    rwa [this]
  have hqm10_pos : 0 < (tfExp16SBounds zm10Lo zm10).1 := by decide
  have hq10_b := tfExp16SBounds_spec hzm10Lo_abs hzm10_abs hzm10_lo hzm10_hi hqm10_pos
  have hq10_lt : ((tfExp16SBounds zm10Lo zm10).2 : Int) * 100 < seedS := by decide
  have hq_lt100 : tfQS1Sq (10 : ℝ) < (1 / 100 : ℝ) := by
    have h1 : ((tfExp16SBounds zm10Lo zm10).2 : ℝ) / (seedS : ℝ) < (1 / 100 : ℝ) := by
      rw [div_lt_iff₀ hSR]
      have h2 : (((tfExp16SBounds zm10Lo zm10).2 * 100 : Int) : ℝ) < (seedS : ℝ) :=
        Int.cast_lt.mpr hq10_lt
      push_cast at h2; linarith
    unfold tfQS1Sq; exact lt_of_le_of_lt hq10_b.2 h1
  have hc := abs_comp_le_of_norm_seedDVec_le hnorm_end
  simp only [PiLp.sub_apply, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two] at hc
  have hW_eq : tfW 10 = tfY 10 0 := rfl
  have hPi_eq : tfPi 10 = tfY 10 1 := rfl
  have hT_eq : tfT 10 = tfY 10 2 := rfl
  rw [← hW_eq] at hc
  rw [← hPi_eq] at hc
  rw [← hT_eq] at hc
  have hW_b : |(expectedFinalTfState.w3S : ℝ) / (3 * (seedS : ℝ)) - tfW 10| ≤
      8 * ((expectedFinalTfState.rB : ℝ) / (seedB : ℝ)) := by
    rw [abs_sub_comm]; exact hc.1
  have hPi_b : |(expectedFinalTfState.pi3S : ℝ) / (3 * (seedS : ℝ)) - tfPi 10| ≤
      (expectedFinalTfState.rB : ℝ) / (seedB : ℝ) := by
    rw [abs_sub_comm]; exact hc.2.1
  have hT_b : |(expectedFinalTfState.t3S : ℝ) / (3 * (seedS : ℝ)) - tfT 10| ≤
      ((expectedFinalTfState.rB : ℝ) / (seedB : ℝ)) / 2 := by
    rw [abs_sub_comm]; exact hc.2.2
  norm_num [expectedFinalTfState, seedS, seedB] at hW_b hPi_b hT_b
  have hW_abs := abs_le.mp hW_b
  have hPi_abs := abs_le.mp hPi_b
  have hT_abs := abs_le.mp hT_b
  refine ⟨hK1_end, by unfold tfQS1Sq; positivity, hq_lt100,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### 5. 6-face invariant asymptotic box on `[10, ∞)`, positive ADM mass, and `trapFreeAfSeed` -/

private def TfTailOpen (Y : Vec3) : Prop :=
  (99 / 100 : ℝ) < Y 0 ∧ Y 0 < (101 / 100 : ℝ) ∧
  (-5 : ℝ) < Y 1 ∧ Y 1 < (3 / 2 : ℝ) ∧
  (-18 / 1000 : ℝ) < Y 2 ∧ Y 2 < (-33 / 2000 : ℝ)

private def TfTailClosed (Y : Vec3) : Prop :=
  (99 / 100 : ℝ) ≤ Y 0 ∧ Y 0 ≤ (101 / 100 : ℝ) ∧
  (-5 : ℝ) ≤ Y 1 ∧ Y 1 ≤ (3 / 2 : ℝ) ∧
  (-18 / 1000 : ℝ) ≤ Y 2 ∧ Y 2 ≤ (-33 / 2000 : ℝ)

private lemma not_deriv_pos_of_ge_on_Ico {f : ℝ → ℝ} {a b d : ℝ}
    (hab : a < b) (hd : HasDerivAt f d b) (hge : ∀ s ∈ Ico a b, f b ≤ f s) :
    d ≤ 0 := by
  by_contra hpos
  push Not at hpos
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hd.isLittleO.def (by linarith : (0 : ℝ) < d / 2))
  set s : ℝ := max ((a + b) / 2) (b - δ / 2)
  have hs_a : a ≤ s := le_trans (by linarith) (le_max_left _ _)
  have hs_b : s < b := max_lt (by linarith) (by linarith)
  have hdist : dist s b < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have := le_max_right ((a + b) / 2) (b - δ / 2)
    linarith
  have hb := hball hdist
  simp only [Real.norm_eq_abs, smul_eq_mul] at hb
  have hfs := hge s ⟨hs_a, hs_b⟩
  have hpos_lhs : 0 < f s - f b - (s - b) * d := by nlinarith
  rw [abs_of_pos hpos_lhs, abs_of_neg (by linarith : s - b < 0)] at hb
  nlinarith

private lemma not_deriv_neg_of_le_on_Ico {f : ℝ → ℝ} {a b d : ℝ}
    (hab : a < b) (hd : HasDerivAt f d b) (hle : ∀ s ∈ Ico a b, f s ≤ f b) :
    0 ≤ d := by
  have h := not_deriv_pos_of_ge_on_Ico hab hd.neg (fun s hs => neg_le_neg (hle s hs))
  linarith

private lemma tfIsig_linear_on_top {t : ℝ} (ht : (10 : ℝ) ≤ t) :
    tfIsig t = tfIsig 10 + (38 / 25 : ℝ) * (t - 10) := by
  exact tfIsig_linear_on_plateau
    (fun s hs => tfSigma_eq_top_of_ge_nine (by linarith [hs.1])) t ⟨ht, le_rfl⟩

private lemma tfQS1Sq_eq_on_top {t : ℝ} (ht : (10 : ℝ) ≤ t) :
    tfQS1Sq t = tfQS1Sq 10 * Real.exp (-(26 / 25 : ℝ) * (t - 10)) := by
  unfold tfQS1Sq
  rw [tfIsig_linear_on_top ht, mul_assoc, ← Real.exp_add]
  congr 2; ring

private lemma tfQS1Sq_bounds_on_top {t : ℝ} (ht : (10 : ℝ) ≤ t) :
    0 < tfQS1Sq t ∧ tfQS1Sq t < (1 / 100 : ℝ) := by
  have h10 := tf_terminal_at_ten
  rw [tfQS1Sq_eq_on_top ht]
  have hexp1 : Real.exp (-(26 / 25 : ℝ) * (t - 10)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  exact ⟨mul_pos h10.2.1 (Real.exp_pos _),
    lt_of_le_of_lt (mul_le_of_le_one_right (le_of_lt h10.2.1) hexp1) h10.2.2.1⟩

private lemma tfTailBox_geom_estimates {Y : Vec3} (hY : TfTailClosed Y) :
    let s := (Real.sqrt (Y 0))⁻¹
    let R := seedDiscRRaw (38 / 25 : ℝ) s (Y 2)
    (200 / 201 : ℝ) ≤ s ∧ s ≤ (199 / 198 : ℝ) ∧
    (-199 / 11000 : ℝ) ≤ s * Y 2 ∧ s * Y 2 ≤ (-11 / 670 : ℝ) ∧
    (12 / 100 : ℝ) ^ 2 ≤ R ∧ R ≤ (14 / 100 : ℝ) ^ 2 := by
  rcases hY with ⟨hw0, hw1, _, _, ht0, ht1⟩
  dsimp only
  have hsq_pos : 0 < Real.sqrt (Y 0) := Real.sqrt_pos.mpr (by linarith)
  have hsq_hi : Real.sqrt (Y 0) ≤ (201 / 200 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 201 / 200)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsq_lo : (198 / 199 : ℝ) ≤ Real.sqrt (Y 0) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 198 / 199)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs_lo : (200 / 201 : ℝ) ≤ (Real.sqrt (Y 0))⁻¹ := by
    have h1 := inv_anti₀ hsq_pos hsq_hi
    norm_num at h1; exact h1
  have hs_hi : (Real.sqrt (Y 0))⁻¹ ≤ (199 / 198 : ℝ) := by
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 198 / 199) hsq_lo
    norm_num at h1; exact h1
  have hsT_lo : (-199 / 11000 : ℝ) ≤ (Real.sqrt (Y 0))⁻¹ * Y 2 := by nlinarith
  have hsT_hi : (Real.sqrt (Y 0))⁻¹ * Y 2 ≤ (-11 / 670 : ℝ) := by nlinarith
  unfold seedDiscRRaw
  refine ⟨hs_lo, hs_hi, hsT_lo, hsT_hi, by nlinarith, by nlinarith⟩

set_option maxHeartbeats 800000 in
private lemma tfTailOpen_invariant {t : ℝ} (ht : (10 : ℝ) ≤ t) :
    TfTailOpen (tfY t) := by
  by_contra hnot_t
  let S_bad : Set ℝ := {s : ℝ | (10 : ℝ) ≤ s ∧ ¬ TfTailOpen (tfY s)}
  have hne : S_bad.Nonempty := ⟨t, ht, hnot_t⟩
  have hbdd : BddBelow S_bad := ⟨10, fun s hs => hs.1⟩
  have hopen_good : IsOpen {s : ℝ | TfTailOpen (tfY s)} := by
    unfold TfTailOpen
    have hc0 : Continuous (fun s => tfY s 0) := (contDiff_vec3_apply contDiff_tfY 0).continuous
    have hc1 : Continuous (fun s => tfY s 1) := (contDiff_vec3_apply contDiff_tfY 1).continuous
    have hc2 : Continuous (fun s => tfY s 2) := (contDiff_vec3_apply contDiff_tfY 2).continuous
    exact (isOpen_lt continuous_const hc0).inter <|
      (isOpen_lt hc0 continuous_const).inter <|
      (isOpen_lt continuous_const hc1).inter <|
      (isOpen_lt hc1 continuous_const).inter <|
      (isOpen_lt continuous_const hc2).inter (isOpen_lt hc2 continuous_const)
  have hclosed_bad : IsClosed S_bad := isClosed_Ici.inter hopen_good.isClosed_compl
  set b : ℝ := sInf S_bad
  have hb_mem : b ∈ S_bad := hclosed_bad.csInf_mem hne hbdd
  have hb_ge10 : (10 : ℝ) ≤ b := hb_mem.1
  have h10_good : TfTailOpen (tfY 10) := by
    have h10 := tf_terminal_at_ten
    exact ⟨h10.2.2.2.1, h10.2.2.2.2.1, h10.2.2.2.2.2.2.1, h10.2.2.2.2.2.2.2.1,
      h10.2.2.2.2.2.2.2.2.1, h10.2.2.2.2.2.2.2.2.2⟩
  have hb_gt10 : (10 : ℝ) < b := lt_of_le_of_ne hb_ge10 fun heq => hb_mem.2 (heq ▸ h10_good)
  have hgood_before : ∀ s ∈ Ico (10 : ℝ) b, TfTailOpen (tfY s) := by
    intro s hs
    by_contra hnb
    exact not_lt.mpr (csInf_le hbdd ⟨hs.1, hnb⟩) hs.2
  -- By continuity from `[10, b)`, `tfY b` lies in `TfTailClosed`:
  have hc0 : Continuous (fun s => tfY s 0) := (contDiff_vec3_apply contDiff_tfY 0).continuous
  have hc1 : Continuous (fun s => tfY s 1) := (contDiff_vec3_apply contDiff_tfY 1).continuous
  have hc2 : Continuous (fun s => tfY s 2) := (contDiff_vec3_apply contDiff_tfY 2).continuous
  have hnhds : (Ico (10 : ℝ) b).Nonempty ∧ ClusterPt b (𝓟 (Ico (10 : ℝ) b)) := by
    refine ⟨⟨10, left_mem_Ico.mpr hb_gt10⟩, ?_⟩
    rw [← mem_closure_iff_clusterPt, closure_Ico (ne_of_lt hb_gt10)]
    exact right_mem_Icc.mpr (le_of_lt hb_gt10)
  have hcl_le : ∀ {g1 g2 : ℝ → ℝ}, Continuous g1 → Continuous g2 →
      (∀ s ∈ Ico (10 : ℝ) b, g1 s ≤ g2 s) → g1 b ≤ g2 b := by
    intro g1 g2 hg1 hg2 hle
    have hclosed_le : IsClosed {s : ℝ | g1 s ≤ g2 s} := isClosed_le hg1 hg2
    have hsub : closure (Ico (10 : ℝ) b) ⊆ {s : ℝ | g1 s ≤ g2 s} :=
      hclosed_le.closure_subset_iff.mpr fun s hs => hle s hs
    rw [closure_Ico (ne_of_lt hb_gt10)] at hsub
    exact hsub (right_mem_Icc.mpr (le_of_lt hb_gt10))
  have hclosed_b : TfTailClosed (tfY b) :=
    ⟨hcl_le continuous_const hc0 (fun s hs => le_of_lt (hgood_before s hs).1),
     hcl_le hc0 continuous_const (fun s hs => le_of_lt (hgood_before s hs).2.1),
     hcl_le continuous_const hc1 (fun s hs => le_of_lt (hgood_before s hs).2.2.1),
     hcl_le hc1 continuous_const (fun s hs => le_of_lt (hgood_before s hs).2.2.2.1),
     hcl_le continuous_const hc2 (fun s hs => le_of_lt (hgood_before s hs).2.2.2.2.1),
     hcl_le hc2 continuous_const (fun s hs => le_of_lt (hgood_before s hs).2.2.2.2.2)⟩
  obtain ⟨hs_lo, hs_hi, hsT_lo, hsT_hi, hR_lo, hR_hi⟩ := tfTailBox_geom_estimates hclosed_b
  have hsig_b : tfSigma b = (38 / 25 : ℝ) := tfSigma_eq_top_of_ge_nine (by linarith)
  have hK1_b : TfK1 b (tfY b) := by
    rcases hclosed_b with ⟨hw0, hw1, hp0, hp1, ht0, ht1⟩
    refine ⟨by linarith, by linarith, hp0, by linarith, by linarith, by linarith, ?_⟩
    rw [hsig_b]; linarith
  have hraw_b := tfVecField_eq_raw_of_TfK1 hK1_b
  rw [hsig_b] at hraw_b
  have hd0 : HasDerivAt (fun s => tfY s 0) (tfVecField b (tfY b) 0) b :=
    hasDerivAt_vec3_apply (hasDerivAt_tfY b) 0
  have hd1 : HasDerivAt (fun s => tfY s 1) (tfVecField b (tfY b) 1) b :=
    hasDerivAt_vec3_apply (hasDerivAt_tfY b) 1
  have hd2 : HasDerivAt (fun s => tfY s 2) (tfVecField b (tfY b) 2) b :=
    hasDerivAt_vec3_apply (hasDerivAt_tfY b) 2
  rw [hraw_b] at hd0 hd1 hd2
  simp only [tfRawFWith, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two] at hd0 hd1 hd2
  obtain ⟨hq_pos, hq_lt⟩ := tfQS1Sq_bounds_on_top hb_ge10
  rcases hclosed_b with ⟨hw0, hw1, hp0, hp1, ht0, ht1⟩
  set sb : ℝ := (Real.sqrt (tfY b 0))⁻¹
  set rhob : ℝ := Real.sqrt (seedDiscRRaw (38 / 25 : ℝ) sb (tfY b 2))
  -- Common `W'` perturbation bound `≤ 1/200`:
  have hW_pert : |(1 / 4 : ℝ) * tfQS1Sq b * tfY b 1 *
      ((2 * (38 / 25 : ℝ) - 3 + 6 * sb * tfY b 2) * tfY b 1 - 4 * (tfY b 2) ^ 2)| ≤
      (1 / 200 : ℝ) := by
    have hPi_abs : |tfY b 1| ≤ 5 := abs_le.mpr ⟨hp0, by linarith⟩
    have hbrk_abs : |(2 * (38 / 25 : ℝ) - 3 + 6 * sb * tfY b 2) * tfY b 1 - 4 * (tfY b 2) ^ 2| ≤
        (2 / 5 : ℝ) := by
      have hT2 : (tfY b 2) ^ 2 ≤ (18 / 1000 : ℝ) ^ 2 := by nlinarith
      have hT2_nn : 0 ≤ (tfY b 2) ^ 2 := sq_nonneg _
      rw [abs_le]; constructor <;> nlinarith
    have h1 : |(1 / 4 : ℝ) * tfQS1Sq b * tfY b 1 *
        ((2 * (38 / 25 : ℝ) - 3 + 6 * sb * tfY b 2) * tfY b 1 - 4 * (tfY b 2) ^ 2)| =
        ((1 / 4 : ℝ) * tfQS1Sq b) * (|tfY b 1| *
          |(2 * (38 / 25 : ℝ) - 3 + 6 * sb * tfY b 2) * tfY b 1 - 4 * (tfY b 2) ^ 2|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos hq_pos]
      ring
    have hm1 : |tfY b 1| *
        |(2 * (38 / 25 : ℝ) - 3 + 6 * sb * tfY b 2) * tfY b 1 - 4 * (tfY b 2) ^ 2| ≤ 2 := by
      calc |tfY b 1| * |(2 * (38 / 25 : ℝ) - 3 + 6 * sb * tfY b 2) * tfY b 1 - 4 * (tfY b 2) ^ 2|
          ≤ 5 * (2 / 5 : ℝ) := mul_le_mul hPi_abs hbrk_abs (abs_nonneg _) (by norm_num)
        _ = 2 := by norm_num
    rw [h1]
    calc ((1 / 4 : ℝ) * tfQS1Sq b) *
          (|tfY b 1| * |(2 * (38 / 25 : ℝ) - 3 + 6 * sb * tfY b 2) * tfY b 1 - 4 * (tfY b 2) ^ 2|)
        ≤ ((1 / 4 : ℝ) * (1 / 100 : ℝ)) * 2 :=
          mul_le_mul (by linarith) hm1 (by positivity) (by norm_num)
      _ = (1 / 200 : ℝ) := by norm_num
  -- Case-split on which of the 6 boundary faces `tfY b` hits:
  rcases eq_or_lt_of_le hw0 with hw0_eq | hw0_lt
  · have hd_le := not_deriv_pos_of_ge_on_Ico hb_gt10 hd0
      (fun s hs => by rw [← hw0_eq]; exact le_of_lt (hgood_before s hs).1)
    rw [← hw0_eq] at hd_le
    linarith [(abs_le.mp hW_pert).1]
  · rcases eq_or_lt_of_le hw1 with hw1_eq | hw1_lt
    · have hd_ge := not_deriv_neg_of_le_on_Ico hb_gt10 hd0
        (fun s hs => by rw [hw1_eq]; exact le_of_lt (hgood_before s hs).2.1)
      rw [hw1_eq] at hd_ge
      linarith [(abs_le.mp hW_pert).2]
    · rcases eq_or_lt_of_le hp0 with hp0_eq | hp0_lt
      · have hd_le := not_deriv_pos_of_ge_on_Ico hb_gt10 hd1
          (fun s hs => by rw [← hp0_eq]; exact le_of_lt (hgood_before s hs).2.2.1)
        rw [← hp0_eq] at hd_le
        have hT2 : (tfY b 2) ^ 2 ≤ (18 / 1000 : ℝ) ^ 2 := by nlinarith
        nlinarith
      · rcases eq_or_lt_of_le hp1 with hp1_eq | hp1_lt
        · have hd_ge := not_deriv_neg_of_le_on_Ico hb_gt10 hd1
            (fun s hs => by rw [hp1_eq]; exact le_of_lt (hgood_before s hs).2.2.2.1)
          rw [hp1_eq] at hd_ge
          have hT2_nn : 0 ≤ (tfY b 2) ^ 2 := sq_nonneg _
          nlinarith
        · rcases eq_or_lt_of_le ht0 with ht0_eq | ht0_lt
          · have hd_le := not_deriv_pos_of_ge_on_Ico hb_gt10 hd2
              (fun s hs => by rw [← ht0_eq]; exact le_of_lt (hgood_before s hs).2.2.2.2.1)
            have hR_at : (131 / 1000 : ℝ) ^ 2 ≤ seedDiscRRaw (38 / 25 : ℝ) sb (tfY b 2) := by
              unfold seedDiscRRaw; rw [← ht0_eq]; nlinarith
            have hrho_at : (131 / 1000 : ℝ) ≤ rhob := by
              dsimp only [rhob]
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 131 / 1000)]
              exact Real.sqrt_le_sqrt hR_at
            rw [← ht0_eq] at hd_le
            nlinarith
          · rcases eq_or_lt_of_le ht1 with ht1_eq | ht1_lt
            · have hd_ge := not_deriv_neg_of_le_on_Ico hb_gt10 hd2
                (fun s hs => by rw [ht1_eq]; exact le_of_lt (hgood_before s hs).2.2.2.2.2)
              have hR_at : seedDiscRRaw (38 / 25 : ℝ) sb (tfY b 2) ≤ (124 / 1000 : ℝ) ^ 2 := by
                unfold seedDiscRRaw; rw [ht1_eq]; nlinarith
              have hrho_at : rhob ≤ (124 / 1000 : ℝ) := by
                dsimp only [rhob]
                rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 124 / 1000)]
                exact Real.sqrt_le_sqrt hR_at
              rw [ht1_eq] at hd_ge
              nlinarith
            · exact hb_mem.2 ⟨hw0_lt, hw1_lt, hp0_lt, hp1_lt, ht0_lt, ht1_lt⟩

/-- Global `TfK1` uncutoff invariance for all `t : ℝ`. -/
lemma tfK1_global (t : ℝ) : TfK1 t (tfY t) := by
  rcases le_or_gt t 0 with ht0 | ht0
  · unfold TfK1
    rw [tfY_eq_kasner_of_nonpos ht0, tfSigma_eq_zero_of_nonpos ht0]
    unfold tfY0 seedDiscRRaw
    simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two, Real.sqrt_one, inv_one]
    norm_num
  · rcases le_or_gt t 10 with ht10 | ht10
    · exact tf_terminal_at_ten.1 t ⟨le_of_lt ht0, ht10⟩
    · have ho := tfTailOpen_invariant (le_of_lt ht10)
      have hcl : TfTailClosed (tfY t) :=
        ⟨le_of_lt ho.1, le_of_lt ho.2.1, le_of_lt ho.2.2.1, le_of_lt ho.2.2.2.1,
         le_of_lt ho.2.2.2.2.1, le_of_lt ho.2.2.2.2.2⟩
      obtain ⟨_, _, _, _, hR_lo, _⟩ := tfTailBox_geom_estimates hcl
      rcases ho with ⟨w0, w1, p0, p1, t0, t1⟩
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
      rw [tfSigma_eq_top_of_ge_nine (by linarith)]; linarith

/-- Tail trajectory enclosure on `[10, ∞)` matching `tailBarrierBox` in `TrapFreeBarrierDefs.lean`. -/
lemma tfTail_encloses {t : ℝ} (ht : (10 : ℝ) ≤ t) :
    tfSigma t = (38 / 25 : ℝ) ∧
    (99 / 100 : ℝ) ≤ tfW t ∧ tfW t ≤ (101 / 100 : ℝ) ∧
    (99 / 100 : ℝ) ≤ (Real.sqrt (tfW t))⁻¹ ∧ (Real.sqrt (tfW t))⁻¹ ≤ (101 / 100 : ℝ) ∧
    (-5 : ℝ) ≤ tfPi t ∧ tfPi t ≤ (3 / 2 : ℝ) ∧
    (-18 / 1000 : ℝ) ≤ tfT t ∧ tfT t ≤ (-33 / 2000 : ℝ) ∧
    (12 / 100 : ℝ) ≤ Real.sqrt (seedDiscRRaw (tfSigma t) ((Real.sqrt (tfW t))⁻¹) (tfT t)) ∧
    Real.sqrt (seedDiscRRaw (tfSigma t) ((Real.sqrt (tfW t))⁻¹) (tfT t)) ≤ (14 / 100 : ℝ) ∧
    0 ≤ tfQS1Sq t ∧ tfQS1Sq t ≤ (1 / 100 : ℝ) := by
  have ho := tfTailOpen_invariant ht
  have hcl : TfTailClosed (tfY t) :=
    ⟨le_of_lt ho.1, le_of_lt ho.2.1, le_of_lt ho.2.2.1, le_of_lt ho.2.2.2.1,
     le_of_lt ho.2.2.2.2.1, le_of_lt ho.2.2.2.2.2⟩
  obtain ⟨hs_lo, hs_hi, _, _, hR_lo, hR_hi⟩ := tfTailBox_geom_estimates hcl
  have hsig : tfSigma t = (38 / 25 : ℝ) := tfSigma_eq_top_of_ge_nine (by linarith)
  obtain ⟨hq0, hq1⟩ := tfQS1Sq_bounds_on_top ht
  have hrho_lo : (12 / 100 : ℝ) ≤
      Real.sqrt (seedDiscRRaw (tfSigma t) ((Real.sqrt (tfW t))⁻¹) (tfT t)) := by
    rw [hsig, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12 / 100)]
    exact Real.sqrt_le_sqrt hR_lo
  have hrho_hi : Real.sqrt (seedDiscRRaw (tfSigma t) ((Real.sqrt (tfW t))⁻¹) (tfT t)) ≤ (14 / 100 : ℝ) := by
    rw [hsig, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14 / 100)]
    exact Real.sqrt_le_sqrt hR_hi
  dsimp only [tfW, tfPi, tfT] at hrho_lo hrho_hi ⊢
  exact ⟨hsig, hcl.1, hcl.2.1, by linarith, by linarith, hcl.2.2.1, hcl.2.2.2.1,
    hcl.2.2.2.2.1, hcl.2.2.2.2.2, hrho_lo, hrho_hi, le_of_lt hq0, le_of_lt hq1⟩

/-- Smooth discriminant square-root profile `tfRho(t) = √R(t)` on `ℝ`. -/
@[expose] def tfRho (t : ℝ) : ℝ :=
  Real.sqrt (seedDiscRRaw (tfSigma t) ((Real.sqrt (tfW t))⁻¹) (tfT t))

lemma contDiff_tfW : ContDiff ℝ (⊤ : ℕ∞) tfW :=
  contDiff_vec3_apply contDiff_tfY 0

lemma contDiff_tfPi : ContDiff ℝ (⊤ : ℕ∞) tfPi :=
  contDiff_vec3_apply contDiff_tfY 1

lemma contDiff_tfT : ContDiff ℝ (⊤ : ℕ∞) tfT :=
  contDiff_vec3_apply contDiff_tfY 2

lemma tfW_bounds (t : ℝ) : (1 / 2 : ℝ) ≤ tfW t ∧ tfW t ≤ 8 :=
  ⟨(tfK1_global t).1, (tfK1_global t).2.1⟩

lemma tfPi_bounds (t : ℝ) : (-5 : ℝ) ≤ tfPi t ∧ tfPi t ≤ 4 :=
  ⟨(tfK1_global t).2.2.1, (tfK1_global t).2.2.2.1⟩

lemma tfT_bounds (t : ℝ) : (-1 / 5 : ℝ) ≤ tfT t ∧ tfT t ≤ 11 / 10 :=
  ⟨(tfK1_global t).2.2.2.2.1, (tfK1_global t).2.2.2.2.2.1⟩

lemma tfRho_sq (t : ℝ) :
    (tfRho t) ^ 2 = seedDiscRRaw (tfSigma t) ((Real.sqrt (tfW t))⁻¹) (tfT t) :=
  Real.sq_sqrt (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 100) (tfK1_global t).2.2.2.2.2.2)

lemma tfRho_bounds (t : ℝ) : (1 / 10 : ℝ) ≤ tfRho t ∧ tfRho t ≤ 3 := by
  have hK := tfK1_global t
  have hlo : (1 / 10 : ℝ) ≤ tfRho t := by
    unfold tfRho
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    exact Real.sqrt_le_sqrt (by norm_num at hK ⊢; exact hK.2.2.2.2.2.2)
  have hhi : tfRho t ≤ 3 := by
    unfold tfRho
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    apply Real.sqrt_le_sqrt
    unfold seedDiscRRaw
    have hs_le : (Real.sqrt (tfW t))⁻¹ ≤ 2 := by
      have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (tfW t) := by
        calc (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2 : ℝ) := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
          _ ≤ Real.sqrt (tfW t) := Real.sqrt_le_sqrt hK.1
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hsq
      norm_num at hinv; exact hinv
    have hs_nn : 0 ≤ (Real.sqrt (tfW t))⁻¹ := by positivity
    have hT := tfT_bounds t
    have hsT_lo : (-2 / 5 : ℝ) ≤ (Real.sqrt (tfW t))⁻¹ * tfT t := by nlinarith [hT.1]
    have hT2 : (tfT t) ^ 2 ≤ (121 / 100 : ℝ) := by nlinarith [hT.1, hT.2]
    nlinarith [(tfSigma_bounds t).1]
  exact ⟨hlo, hhi⟩

lemma contDiff_tfRho : ContDiff ℝ (⊤ : ℕ∞) tfRho := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (Real.sqrt (tfW t))⁻¹) := by
    have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.sqrt (tfW t)) := by
      rw [contDiff_iff_contDiffAt]; intro t
      exact contDiff_tfW.contDiffAt.sqrt
        (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (tfW_bounds t).1))
    rw [contDiff_iff_contDiffAt]; intro t
    exact hsq.contDiffAt.inv
      (ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (tfW_bounds t).1)))
  have hR : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ => seedDiscRRaw (tfSigma t) ((Real.sqrt (tfW t))⁻¹) (tfT t)) := by
    unfold seedDiscRRaw
    exact (contDiff_tfT.pow 2).add
      (contDiff_const.mul ((contDiff_const.sub contDiff_tfSigma).sub
        ((contDiff_const.mul hs).mul contDiff_tfT)))
  unfold tfRho
  rw [contDiff_iff_contDiffAt]; intro t
  exact hR.contDiffAt.sqrt
    (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 100) (tfK1_global t).2.2.2.2.2.2))

lemma hasDerivAt_tfW (t : ℝ) :
    HasDerivAt tfW
      ((1 - tfW t) + (1 / 4 : ℝ) * tfQS1Sq t * tfPi t *
        ((2 * tfSigma t - 3 + 6 * (Real.sqrt (tfW t))⁻¹ * tfT t) * tfPi t - 4 * (tfT t) ^ 2)) t := by
  unfold tfW tfPi tfT
  have hd := hasDerivAt_tfY t
  rw [tfVecField_eq_raw_of_TfK1 (tfK1_global t)] at hd
  simpa only [tfRawFWith, vec3Mk_apply_zero] using hasDerivAt_vec3_apply hd 0

lemma hasDerivAt_tfPi (t : ℝ) :
    HasDerivAt tfPi
      ((2 * tfSigma t - 3 + 3 * (Real.sqrt (tfW t))⁻¹ * tfT t) * tfPi t +
        2 * (Real.sqrt (tfW t))⁻¹ * tfT t - 2 * (tfT t) ^ 2) t := by
  unfold tfW tfPi tfT
  have hd := hasDerivAt_tfY t
  rw [tfVecField_eq_raw_of_TfK1 (tfK1_global t)] at hd
  simpa only [tfRawFWith, vec3Mk_apply_one] using hasDerivAt_vec3_apply hd 1

lemma hasDerivAt_tfT (t : ℝ) :
    HasDerivAt tfT
      ((tfSigma t - 3) * tfT t +
        (Real.sqrt (tfW t))⁻¹ *
          (3 * (Real.sqrt (tfW t))⁻¹ * tfT t + tfSigma t - 2 + 4 * tfRho t)) t := by
  unfold tfRho tfW tfT
  have hd := hasDerivAt_tfY t
  rw [tfVecField_eq_raw_of_TfK1 (tfK1_global t)] at hd
  simpa only [tfRawFWith, vec3Mk_apply_two] using hasDerivAt_vec3_apply hd 2

lemma tf_eq_kasner_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    tfSigma t = 0 ∧ tfS1 t = -3 * (12 / 25 : ℝ) ∧
    tfW t = 1 ∧ tfPi t = 4 / 3 ∧ tfT t = 1 ∧ tfRho t = 1 / 2 := by
  have hY := tfY_eq_kasner_of_nonpos ht
  have hW : tfW t = 1 := by unfold tfW; rw [hY]; simp [tfY0]
  have hPi : tfPi t = 4 / 3 := by unfold tfPi; rw [hY]; simp [tfY0]
  have hT : tfT t = 1 := by unfold tfT; rw [hY]; simp [tfY0]
  have hsig := tfSigma_eq_zero_of_nonpos ht
  have hs1 : tfS1 t = -3 * (12 / 25 : ℝ) := by rw [tfS1_eq_of_nonpos ht]; ring
  have hrho : tfRho t = 1 / 2 := by
    unfold tfRho seedDiscRRaw
    rw [hsig, hW, hT, Real.sqrt_one, inv_one]
    have : (1 : ℝ) ^ 2 + 1 / 2 * (3 / 2 - 0 - 3 * 1 * 1) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  exact ⟨hsig, hs1, hW, hPi, hT, hrho⟩

private lemma extend_tf_exp_decay {f : ℝ → ℝ} {α C_tail : ℝ}
    (hf : Continuous f)
    (htail : ∀ t : ℝ, (10 : ℝ) ≤ t → |f t| ≤ C_tail * Real.exp (-α * t)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, (-1 : ℝ) ≤ t → |f t| ≤ C * Real.exp (-α * t) := by
  have hcont : Continuous (fun t : ℝ => Real.exp (α * t) * |f t|) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf.abs
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) (10 : ℝ)) hcont.continuousOn
  let C : ℝ := max 1 (max M C_tail)
  refine ⟨C, le_max_left _ _, fun t ht => ?_⟩
  rcases le_or_gt (10 : ℝ) t with hge | hlt
  · calc |f t| ≤ C_tail * Real.exp (-α * t) := htail t hge
      _ ≤ C * Real.exp (-α * t) :=
          mul_le_mul_of_nonneg_right
            ((le_max_right M C_tail).trans (le_max_right 1 _)) (le_of_lt (Real.exp_pos _))
  · have hb := hM t ⟨ht, le_of_lt hlt⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (abs_nonneg _))] at hb
    have hmul := mul_le_mul_of_nonneg_right hb (le_of_lt (Real.exp_pos (-α * t)))
    have hl : (Real.exp (α * t) * |f t|) * Real.exp (-α * t) = |f t| := by
      calc (Real.exp (α * t) * |f t|) * Real.exp (-α * t)
          = |f t| * (Real.exp (α * t) * Real.exp (-α * t)) := by ring
        _ = |f t| := by rw [← Real.exp_add]; norm_num
    rw [hl] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right
      ((le_max_left M C_tail).trans (le_max_right 1 _)) (le_of_lt (Real.exp_pos _)))

private lemma extend_tf_global_bound {f : ℝ → ℝ} {C_tail : ℝ}
    (hf : Continuous f)
    (hzero : ∀ t : ℝ, t < 0 → f t = 0)
    (htail : ∀ t : ℝ, (10 : ℝ) ≤ t → |f t| ≤ C_tail) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, |f t| ≤ C := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (10 : ℝ)) hf.continuousOn
  let C : ℝ := max 1 (max M C_tail)
  refine ⟨C, le_max_left _ _, fun t => ?_⟩
  rcases lt_or_ge t 0 with hneg | hnn
  · rw [hzero t hneg, abs_zero]
    exact le_trans zero_le_one (le_max_left _ _)
  · rcases le_or_gt (10 : ℝ) t with hge | hlt
    · exact (htail t hge).trans ((le_max_right M C_tail).trans (le_max_right 1 _))
    · have hb := hM t ⟨hnn, le_of_lt hlt⟩
      rw [Real.norm_eq_abs] at hb
      exact hb.trans ((le_max_left M C_tail).trans (le_max_right 1 _))

private def tfPhiTail (t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * tfPi t *
    ((2 * tfSigma t - 3 + 6 * (Real.sqrt (tfW t))⁻¹ * tfT t) * tfPi t - 4 * (tfT t) ^ 2)

private lemma exp_one_bounds_tf : (2 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ 3 := by
  constructor
  · have h := Real.add_one_le_exp (1 : ℝ); linarith
  · have h8 : ((7 / 8 : ℝ)) ^ 8 ≤ (Real.exp (-1 / 8 : ℝ)) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp (-1 / 8 : ℝ); linarith) 8
    rw [← Real.exp_nat_mul] at h8
    have heq8 : (8 : ℕ) * (-1 / 8 : ℝ) = (-1 : ℝ) := by push_cast; ring
    rw [heq8] at h8
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 3) (by linarith : (1 / 3 : ℝ) ≤ Real.exp (-1 : ℝ))
    rw [Real.exp_neg, inv_inv] at hinv
    linarith

set_option maxHeartbeats 1600000 in
lemma exists_tfSeed_global_asymptotics :
    ∃ (tfMassConst C_tf : ℝ),
      0 < tfMassConst ∧ 1 ≤ C_tf ∧
      (∀ t : ℝ, (-1 : ℝ) ≤ t →
        |Real.exp t * (1 - tfW t) - tfMassConst| ≤ C_tf * Real.exp (-(1 / 25 : ℝ) * t) ∧
        |tfW t - 1| ≤ C_tf * Real.exp (-t) ∧
        |deriv tfW t| ≤ C_tf * Real.exp (-t) ∧
        |deriv (deriv tfW) t| ≤ C_tf * Real.exp (-t) ∧
        |tfS1 t| ≤ C_tf * Real.exp (-(38 / 25 : ℝ) * t) ∧
        |deriv tfS1 t| ≤ C_tf * Real.exp (-(38 / 25 : ℝ) * t)) ∧
      (∀ t : ℝ,
        |deriv tfSigma t| ≤ C_tf ∧
        |deriv tfW t| ≤ C_tf ∧
        |deriv tfPi t| ≤ C_tf ∧
        |deriv tfT t| ≤ C_tf ∧
        |deriv tfRho t| ≤ C_tf) := by
  have h10 := tf_terminal_at_ten
  -- Tail derivative and `tfPhiTail` bounds on `[10, ∞)`:
  have htail_deriv_bounds : ∀ t : ℝ, (10 : ℝ) ≤ t →
      |tfPhiTail t| ≤ 1 ∧
      tfPhiTail t ≤ (1 / 400000 : ℝ) ∧
      |deriv tfW t| ≤ 1 ∧
      |deriv tfPi t| ≤ 1 ∧
      |deriv tfT t| ≤ 1 ∧
      |deriv tfRho t| ≤ 20 ∧
      |deriv tfPhiTail t| ≤ 80 := by
    intro t ht
    have ho := tfTailOpen_invariant ht
    have hcl : TfTailClosed (tfY t) :=
      ⟨le_of_lt ho.1, le_of_lt ho.2.1, le_of_lt ho.2.2.1, le_of_lt ho.2.2.2.1,
       le_of_lt ho.2.2.2.2.1, le_of_lt ho.2.2.2.2.2⟩
    obtain ⟨hs_lo, hs_hi, hsT_lo, hsT_hi, hR_lo, hR_hi⟩ := tfTailBox_geom_estimates hcl
    rcases hcl with ⟨hw0, hw1, hp0, hp1, ht0, ht1⟩
    change (99 / 100 : ℝ) ≤ tfW t at hw0
    change tfW t ≤ (101 / 100 : ℝ) at hw1
    change (-5 : ℝ) ≤ tfPi t at hp0
    change tfPi t ≤ (3 / 2 : ℝ) at hp1
    change (-18 / 1000 : ℝ) ≤ tfT t at ht0
    change tfT t ≤ (-33 / 2000 : ℝ) at ht1
    change (200 / 201 : ℝ) ≤ (Real.sqrt (tfW t))⁻¹ at hs_lo
    change (Real.sqrt (tfW t))⁻¹ ≤ (199 / 198 : ℝ) at hs_hi
    change (-199 / 11000 : ℝ) ≤ (Real.sqrt (tfW t))⁻¹ * tfT t at hsT_lo
    change (Real.sqrt (tfW t))⁻¹ * tfT t ≤ (-11 / 670 : ℝ) at hsT_hi
    change (12 / 100 : ℝ) ^ 2 ≤ seedDiscRRaw (38 / 25 : ℝ) ((Real.sqrt (tfW t))⁻¹) (tfT t) at hR_lo
    change seedDiscRRaw (38 / 25 : ℝ) ((Real.sqrt (tfW t))⁻¹) (tfT t) ≤ (14 / 100 : ℝ) ^ 2 at hR_hi
    have hsig : tfSigma t = (38 / 25 : ℝ) := tfSigma_eq_top_of_ge_nine (by linarith)
    obtain ⟨hq0, hq1⟩ := tfQS1Sq_bounds_on_top ht
    set s : ℝ := (Real.sqrt (tfW t))⁻¹
    have hT2 : (tfT t) ^ 2 ≤ (18 / 1000 : ℝ) ^ 2 := by nlinarith
    have hT2_nn : 0 ≤ (tfT t) ^ 2 := sq_nonneg _
    have hPhi_abs : |tfPhiTail t| ≤ 1 := by
      unfold tfPhiTail; rw [hsig]
      have hPi_abs : |tfPi t| ≤ 5 := abs_le.mpr ⟨hp0, by linarith⟩
      have hbrk : |(2 * (38 / 25 : ℝ) - 3 + 6 * s * tfT t) * tfPi t - 4 * (tfT t) ^ 2| ≤ (2 / 5 : ℝ) := by
        rw [abs_le]; constructor <;> nlinarith
      have h1 : |(1 / 4 : ℝ) * tfPi t *
          ((2 * (38 / 25 : ℝ) - 3 + 6 * s * tfT t) * tfPi t - 4 * (tfT t) ^ 2)| =
          (1 / 4 : ℝ) * |tfPi t| *
            |(2 * (38 / 25 : ℝ) - 3 + 6 * s * tfT t) * tfPi t - 4 * (tfT t) ^ 2| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      rw [h1]; nlinarith [abs_nonneg (tfPi t)]
    have hPhi_sharp : tfPhiTail t ≤ (1 / 400000 : ℝ) := by
      unfold tfPhiTail; rw [hsig]
      set a : ℝ := 2 * (38 / 25 : ℝ) - 3 + 6 * s * tfT t
      have ha_le : a ≤ -(1 / 20 : ℝ) := by dsimp only [a]; linarith
      -- `(1/4) * a * Π^2 - Π * T^2 <= -(1/80) * Π^2 - Π * T^2 <= 20 * T^4`:
      have hsq_complete : (1 / 4 : ℝ) * tfPi t * (a * tfPi t - 4 * (tfT t) ^ 2) ≤ 20 * (tfT t) ^ 4 := by
        have h1 : (1 / 4 : ℝ) * tfPi t * (a * tfPi t - 4 * (tfT t) ^ 2) ≤
            -(1 / 80 : ℝ) * (tfPi t) ^ 2 - tfPi t * (tfT t) ^ 2 := by nlinarith [sq_nonneg (tfPi t)]
        have h2 : -(1 / 80 : ℝ) * (tfPi t) ^ 2 - tfPi t * (tfT t) ^ 2 =
            20 * (tfT t) ^ 4 - (1 / 80 : ℝ) * (tfPi t + 40 * (tfT t) ^ 2) ^ 2 := by ring
        nlinarith [sq_nonneg (tfPi t + 40 * (tfT t) ^ 2)]
      have hT4 : 20 * (tfT t) ^ 4 ≤ 20 * ((18 / 1000 : ℝ) ^ 2) ^ 2 := by
        have : (tfT t) ^ 4 = ((tfT t) ^ 2) ^ 2 := by ring
        rw [this]; nlinarith
      linarith [show 20 * ((18 / 1000 : ℝ) ^ 2) ^ 2 ≤ (1 / 400000 : ℝ) by norm_num]
    have hdW_abs : |deriv tfW t| ≤ 1 := by
      have heq : deriv tfW t = (1 - tfW t) + tfQS1Sq t * tfPhiTail t := by
        rw [(hasDerivAt_tfW t).deriv]; unfold tfPhiTail; ring
      rw [heq]
      have htr := abs_add_le (1 - tfW t) (tfQS1Sq t * tfPhiTail t)
      have h1 : |1 - tfW t| ≤ (1 / 100 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |tfQS1Sq t * tfPhiTail t| ≤ (1 / 100 : ℝ) := by
        rw [abs_mul, abs_of_pos hq0]; nlinarith [abs_nonneg (tfPhiTail t)]
      linarith
    have hdPi_abs : |deriv tfPi t| ≤ 1 := by
      rw [(hasDerivAt_tfPi t).deriv, hsig, abs_le]; constructor <;> nlinarith
    have hrho_lo : (12 / 100 : ℝ) ≤ tfRho t := (tfTail_encloses ht).2.2.2.2.2.2.2.2.2.1
    have hrho_hi : tfRho t ≤ (14 / 100 : ℝ) := (tfTail_encloses ht).2.2.2.2.2.2.2.2.2.2.1
    have hdT_abs : |deriv tfT t| ≤ 1 := by
      rw [(hasDerivAt_tfT t).deriv, hsig, abs_le]; constructor <;> nlinarith
    -- Derivative of `s(t) = (√tfW(t))⁻¹` is `- (1/2) s^3 W'`:
    have hs_d : HasDerivAt (fun τ => (Real.sqrt (tfW τ))⁻¹)
        (-(1 / 2 : ℝ) * s ^ 3 * deriv tfW t) t := by
      have hW_pos : 0 < tfW t := by linarith
      have hsq_d : HasDerivAt (fun τ => Real.sqrt (tfW τ))
          (deriv tfW t / (2 * Real.sqrt (tfW t))) t :=
        ((hasDerivAt_tfW t).sqrt (ne_of_gt hW_pos)).congr_deriv (by rw [(hasDerivAt_tfW t).deriv])
      have hinv_d := hsq_d.inv (ne_of_gt (Real.sqrt_pos.mpr hW_pos))
      refine hinv_d.congr_deriv ?_
      dsimp only [s]
      have hne : Real.sqrt (tfW t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hW_pos)
      field_simp [hne]
    have hds_abs : |-(1 / 2 : ℝ) * s ^ 3 * deriv tfW t| ≤ 1 := by
      have hs3 : |s ^ 3| ≤ (199 / 198 : ℝ) ^ 3 := by
        rw [abs_of_pos (by positivity : (0 : ℝ) < s ^ 3)]
        exact pow_le_pow_left₀ (by positivity) hs_hi 3
      have : |-(1 / 2 : ℝ) * s ^ 3 * deriv tfW t| = (1 / 2 : ℝ) * |s ^ 3| * |deriv tfW t| := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [this]; nlinarith [abs_nonneg (s ^ 3), abs_nonneg (deriv tfW t)]
    have hdrho_abs : |deriv tfRho t| ≤ 20 := by
      have hR_pos : 0 < seedDiscRRaw (tfSigma t) s (tfT t) := by rw [hsig]; linarith
      have hd_sig0 : HasDerivAt tfSigma 0 t := by
        have hev : tfSigma =ᶠ[𝓝 t] (fun _ => (38 / 25 : ℝ)) :=
          Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : (9 : ℝ) < t)) fun τ hτ =>
            tfSigma_eq_top_of_ge_nine (le_of_lt hτ)
        exact (hasDerivAt_const t (38 / 25 : ℝ)).congr_of_eventuallyEq hev
      have hd_T := (hasDerivAt_tfT t).congr_deriv (hasDerivAt_tfT t).deriv.symm
      have hd_R : HasDerivAt (fun τ => seedDiscRRaw (tfSigma τ) ((Real.sqrt (tfW τ))⁻¹) (tfT τ))
          (2 * tfT t * deriv tfT t -
            (3 / 2 : ℝ) * ((-(1 / 2 : ℝ) * s ^ 3 * deriv tfW t) * tfT t + s * deriv tfT t)) t := by
        unfold seedDiscRRaw
        have h1 : HasDerivAt (fun τ => (tfT τ) ^ 2) (2 * tfT t * deriv tfT t) t := by
          convert hd_T.pow 2 using 1; ring
        have h2 : HasDerivAt (fun τ => 3 * (Real.sqrt (tfW τ))⁻¹ * tfT τ)
            (3 * ((-(1 / 2 : ℝ) * s ^ 3 * deriv tfW t) * tfT t + s * deriv tfT t)) t := by
          convert (hs_d.const_mul (3 : ℝ)).fun_mul hd_T using 1
          dsimp only [s]; ring
        have h3 := ((hd_sig0.const_sub (3 / 2 : ℝ)).fun_sub h2).const_mul (1 / 2 : ℝ)
        exact (h1.fun_add h3).congr_deriv (by ring)
      have hd_rho : HasDerivAt tfRho
          ((2 * tfT t * deriv tfT t -
            (3 / 2 : ℝ) * ((-(1 / 2 : ℝ) * s ^ 3 * deriv tfW t) * tfT t + s * deriv tfT t)) /
            (2 * tfRho t)) t := by
        unfold tfRho
        exact hd_R.sqrt (ne_of_gt hR_pos)
      rw [hd_rho.deriv, abs_div, abs_of_pos (by linarith : 0 < 2 * tfRho t),
        div_le_iff₀ (by linarith : 0 < 2 * tfRho t)]
      have hnum : |2 * tfT t * deriv tfT t -
          (3 / 2 : ℝ) * ((-(1 / 2 : ℝ) * s ^ 3 * deriv tfW t) * tfT t + s * deriv tfT t)| ≤ 3 := by
        have ht_abs : |tfT t| ≤ 1 / 50 := abs_le.mpr ⟨by linarith, by linarith⟩
        have htr1 := abs_sub (2 * tfT t * deriv tfT t)
          ((3 / 2 : ℝ) * ((-(1 / 2 : ℝ) * s ^ 3 * deriv tfW t) * tfT t + s * deriv tfT t))
        have htr2 := abs_add_le ((-(1 / 2 : ℝ) * s ^ 3 * deriv tfW t) * tfT t) (s * deriv tfT t)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htr1
        rw [abs_mul ((3 / 2 : ℝ)), abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at htr1
        rw [abs_mul, abs_mul s] at htr2
        rw [abs_of_pos (by positivity : 0 < s)] at htr2
        nlinarith [abs_nonneg (tfT t), abs_nonneg (deriv tfT t),
          abs_nonneg (-(1 / 2 : ℝ) * s ^ 3 * deriv tfW t)]
      nlinarith
    have hdPhi_abs : |deriv tfPhiTail t| ≤ 80 := by
      have hd_sig0 : HasDerivAt tfSigma 0 t := by
        have hev : tfSigma =ᶠ[𝓝 t] (fun _ => (38 / 25 : ℝ)) :=
          Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : (9 : ℝ) < t)) fun τ hτ =>
            tfSigma_eq_top_of_ge_nine (le_of_lt hτ)
        exact (hasDerivAt_const t (38 / 25 : ℝ)).congr_of_eventuallyEq hev
      have hd_Pi := (hasDerivAt_tfPi t).congr_deriv (hasDerivAt_tfPi t).deriv.symm
      have hd_T := (hasDerivAt_tfT t).congr_deriv (hasDerivAt_tfT t).deriv.symm
      have hd_brk : HasDerivAt
          (fun τ => (2 * tfSigma τ - 3 + 6 * (Real.sqrt (tfW τ))⁻¹ * tfT τ) * tfPi τ - 4 * (tfT τ) ^ 2)
          ((6 * ((-(1 / 2 : ℝ) * s ^ 3 * deriv tfW t) * tfT t + s * deriv tfT t)) * tfPi t +
            (2 * tfSigma t - 3 + 6 * s * tfT t) * deriv tfPi t - 8 * tfT t * deriv tfT t) t := by
        have h1 : HasDerivAt (fun τ => 2 * tfSigma τ - 3 + 6 * (Real.sqrt (tfW τ))⁻¹ * tfT τ)
            (6 * ((-(1 / 2 : ℝ) * s ^ 3 * deriv tfW t) * tfT t + s * deriv tfT t)) t := by
          have ha := ((hd_sig0.const_mul (2 : ℝ)).sub_const 3).fun_add ((hs_d.const_mul (6 : ℝ)).fun_mul hd_T)
          exact ha.congr_deriv (by dsimp only [s]; ring)
        have h2 : HasDerivAt (fun τ => 4 * (tfT τ) ^ 2) (8 * tfT t * deriv tfT t) t := by
          convert (hd_T.pow 2).const_mul (4 : ℝ) using 1
          ring
        exact ((h1.fun_mul hd_Pi).fun_sub h2).congr_deriv (by ring)
      have hd_Phi : HasDerivAt tfPhiTail
          (((1 / 4 : ℝ) * deriv tfPi t) *
              ((2 * tfSigma t - 3 + 6 * s * tfT t) * tfPi t - 4 * (tfT t) ^ 2) +
            ((1 / 4 : ℝ) * tfPi t) *
              ((6 * ((-(1 / 2 : ℝ) * s ^ 3 * deriv tfW t) * tfT t + s * deriv tfT t)) * tfPi t +
                (2 * tfSigma t - 3 + 6 * s * tfT t) * deriv tfPi t - 8 * tfT t * deriv tfT t)) t := by
        unfold tfPhiTail
        exact ((hd_Pi.const_mul (1 / 4 : ℝ)).fun_mul hd_brk).congr_deriv (by dsimp only [s])
      rw [hd_Phi.deriv, hsig]
      have hPi_abs : |tfPi t| ≤ 5 := abs_le.mpr ⟨hp0, by linarith⟩
      have ht_abs : |tfT t| ≤ 1 / 50 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hbrk_b : |(2 * (38 / 25 : ℝ) - 3 + 6 * s * tfT t) * tfPi t - 4 * (tfT t) ^ 2| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith
      have hdbrk_b :
          |(6 * ((-(1 / 2 : ℝ) * s ^ 3 * deriv tfW t) * tfT t + s * deriv tfT t)) * tfPi t +
            (2 * (38 / 25 : ℝ) - 3 + 6 * s * tfT t) * deriv tfPi t - 8 * tfT t * deriv tfT t| ≤ 62 := by
        have h_in : |(-(1 / 2 : ℝ) * s ^ 3 * deriv tfW t) * tfT t + s * deriv tfT t| ≤ 2 := by
          have htr := abs_add_le ((-(1 / 2 : ℝ) * s ^ 3 * deriv tfW t) * tfT t) (s * deriv tfT t)
          rw [abs_mul, abs_mul s, abs_of_pos (by positivity : 0 < s)] at htr
          nlinarith [abs_nonneg (-(1 / 2 : ℝ) * s ^ 3 * deriv tfW t), abs_nonneg (tfT t),
            abs_nonneg (deriv tfT t)]
        have hc_abs : |2 * (38 / 25 : ℝ) - 3 + 6 * s * tfT t| ≤ 1 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        have htr1 := abs_sub
          ((6 * ((-(1 / 2 : ℝ) * s ^ 3 * deriv tfW t) * tfT t + s * deriv tfT t)) * tfPi t +
            (2 * (38 / 25 : ℝ) - 3 + 6 * s * tfT t) * deriv tfPi t)
          (8 * tfT t * deriv tfT t)
        have htr2 := abs_add_le
          ((6 * ((-(1 / 2 : ℝ) * s ^ 3 * deriv tfW t) * tfT t + s * deriv tfT t)) * tfPi t)
          ((2 * (38 / 25 : ℝ) - 3 + 6 * s * tfT t) * deriv tfPi t)
        rw [abs_mul, abs_mul (6 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 6),
          abs_mul (2 * (38 / 25 : ℝ) - 3 + 6 * s * tfT t)] at htr2
        have h8 : |8 * tfT t * deriv tfT t| = 8 * |tfT t| * |deriv tfT t| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        rw [h8] at htr1
        nlinarith [abs_nonneg (tfPi t), abs_nonneg (deriv tfPi t),
          abs_nonneg (tfT t), abs_nonneg (deriv tfT t)]
      have htr := abs_add_le
        (((1 / 4 : ℝ) * deriv tfPi t) *
          ((2 * (38 / 25 : ℝ) - 3 + 6 * s * tfT t) * tfPi t - 4 * (tfT t) ^ 2))
        (((1 / 4 : ℝ) * tfPi t) *
          ((6 * ((-(1 / 2 : ℝ) * s ^ 3 * deriv tfW t) * tfT t + s * deriv tfT t)) * tfPi t +
            (2 * (38 / 25 : ℝ) - 3 + 6 * s * tfT t) * deriv tfPi t - 8 * tfT t * deriv tfT t))
      rw [abs_mul, abs_mul (1 / 4 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
        abs_mul ((1 / 4 : ℝ) * tfPi t), abs_mul (1 / 4 : ℝ),
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at htr
      nlinarith [abs_nonneg (deriv tfPi t), abs_nonneg (tfPi t)]
    exact ⟨hPhi_abs, hPhi_sharp, hdW_abs, hdPi_abs, hdT_abs, hdrho_abs, hdPhi_abs⟩
  -- Mass function `tfM(t) = e^t (1 - tfW(t))` on `[10, ∞)`:
  set tfM : ℝ → ℝ := fun s => Real.exp s * (1 - tfW s)
  have htfM_d : ∀ s : ℝ, HasDerivAt tfM (-Real.exp s * tfQS1Sq s * tfPhiTail s) s := by
    intro s
    have h1W := (hasDerivAt_tfW s).const_sub (1 : ℝ)
    convert (Real.hasDerivAt_exp s).mul h1W using 1
    unfold tfPhiTail; ring
  let Cq1 : ℝ := (Real.exp 10 * tfQS1Sq 10) * Real.exp ((1 / 25 : ℝ) * 10)
  have hCq1_pos : 0 < Cq1 := by dsimp only [Cq1]; positivity [h10.2.1]
  have heq_top_Cq1 : ∀ s : ℝ, (10 : ℝ) ≤ s →
      Real.exp s * tfQS1Sq s = Cq1 * Real.exp (-(1 / 25 : ℝ) * s) := by
    intro s hs
    rw [tfQS1Sq_eq_on_top hs]
    dsimp only [Cq1]
    calc Real.exp s * (tfQS1Sq 10 * Real.exp (-(26 / 25 : ℝ) * (s - 10)))
        = tfQS1Sq 10 * (Real.exp s * Real.exp (-(26 / 25 : ℝ) * (s - 10))) := by ring
      _ = tfQS1Sq 10 * (Real.exp 10 * Real.exp ((1 / 25 : ℝ) * 10) * Real.exp (-(1 / 25 : ℝ) * s)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ = ((Real.exp 10 * tfQS1Sq 10) * Real.exp ((1 / 25 : ℝ) * 10)) * Real.exp (-(1 / 25 : ℝ) * s) := by
          ring
  let KM : ℝ := 25 * Cq1
  have hKM_pos : 0 < KM := by dsimp only [KM]; positivity
  set uLo : ℝ → ℝ := fun s => tfM s - KM * Real.exp (-(1 / 25 : ℝ) * s)
  set uHi : ℝ → ℝ := fun s => tfM s + KM * Real.exp (-(1 / 25 : ℝ) * s)
  have hexp25_d : ∀ s : ℝ,
      HasDerivAt (fun τ => KM * Real.exp (-(1 / 25 : ℝ) * τ))
        (-Cq1 * Real.exp (-(1 / 25 : ℝ) * s)) s := by
    intro s
    have hlin : HasDerivAt (fun τ : ℝ => -(1 / 25 : ℝ) * τ) (-(1 / 25 : ℝ)) s :=
      ((hasDerivAt_id s).const_mul (-(1 / 25 : ℝ))).congr_deriv (by ring)
    convert (hlin.exp).const_mul KM using 1
    dsimp only [KM]; ring
  have huLo_d : ∀ s : ℝ,
      HasDerivAt uLo (-Real.exp s * tfQS1Sq s * tfPhiTail s + Cq1 * Real.exp (-(1 / 25 : ℝ) * s)) s := by
    intro s; convert (htfM_d s).sub (hexp25_d s) using 1; ring
  have huHi_d : ∀ s : ℝ,
      HasDerivAt uHi (-Real.exp s * tfQS1Sq s * tfPhiTail s - Cq1 * Real.exp (-(1 / 25 : ℝ) * s)) s := by
    intro s; convert (htfM_d s).add (hexp25_d s) using 1; ring
  have hderivM_abs_top : ∀ s : ℝ, (10 : ℝ) ≤ s →
      |Real.exp s * tfQS1Sq s * tfPhiTail s| ≤ Cq1 * Real.exp (-(1 / 25 : ℝ) * s) := by
    intro s hs
    have hPhi_b := (htail_deriv_bounds s hs).1
    rw [heq_top_Cq1 s hs, abs_mul, abs_of_pos (mul_pos hCq1_pos (Real.exp_pos _))]
    nlinarith [mul_pos hCq1_pos (Real.exp_pos (-(1 / 25 : ℝ) * s))]
  have hmono_uLo : MonotoneOn uLo (Ici (10 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (10 : ℝ))
    · exact (show Differentiable ℝ uLo from fun s => (huLo_d s).differentiableAt).continuous.continuousOn
    · exact (show Differentiable ℝ uLo from fun s => (huLo_d s).differentiableAt).differentiableOn
    · intro s hs
      rw [(huLo_d s).deriv]
      have habs := hderivM_abs_top s (interior_subset hs)
      have hrew : -Real.exp s * tfQS1Sq s * tfPhiTail s = -(Real.exp s * tfQS1Sq s * tfPhiTail s) := by ring
      rw [hrew]; linarith [(abs_le.mp habs).2]
  have hanti_uHi : AntitoneOn uHi (Ici (10 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (10 : ℝ))
    · exact (show Differentiable ℝ uHi from fun s => (huHi_d s).differentiableAt).continuous.continuousOn
    · exact (show Differentiable ℝ uHi from fun s => (huHi_d s).differentiableAt).differentiableOn
    · intro s hs
      rw [(huHi_d s).deriv]
      have habs := hderivM_abs_top s (interior_subset hs)
      have hrew : -Real.exp s * tfQS1Sq s * tfPhiTail s = -(Real.exp s * tfQS1Sq s * tfPhiTail s) := by ring
      rw [hrew]; linarith [(abs_le.mp habs).1]
  have huLo_le_uHi : ∀ s t : ℝ, (10 : ℝ) ≤ s → (10 : ℝ) ≤ t → uLo s ≤ uHi t := by
    intro s t hs ht
    let m : ℝ := max s t
    have hm : (10 : ℝ) ≤ m := le_trans hs (le_max_left s t)
    have h1 : uLo s ≤ uLo m := hmono_uLo hs hm (le_max_left s t)
    have h2 : uLo m ≤ uHi m := by
      dsimp only [uLo, uHi]; have : 0 < KM * Real.exp (-(1 / 25 : ℝ) * m) := by positivity
      linarith
    have h3 : uHi m ≤ uHi t := hanti_uHi ht hm (le_max_right s t)
    linarith
  let tfMassConst : ℝ := sSup (uLo '' Ici (10 : ℝ))
  have hbdd_uLo : BddAbove (uLo '' Ici (10 : ℝ)) :=
    ⟨uHi 10, by rintro _ ⟨s, hs, rfl⟩; exact huLo_le_uHi s 10 hs le_rfl⟩
  have hne_uLo : (uLo '' Ici (10 : ℝ)).Nonempty := ⟨uLo 10, ⟨10, Set.mem_Ici.mpr le_rfl, rfl⟩⟩
  have htfM_conv : ∀ t : ℝ, (10 : ℝ) ≤ t →
      |tfM t - tfMassConst| ≤ KM * Real.exp (-(1 / 25 : ℝ) * t) := by
    intro t ht
    have hlo : uLo t ≤ tfMassConst := le_csSup hbdd_uLo ⟨t, ht, rfl⟩
    have hhi : tfMassConst ≤ uHi t := by
      apply csSup_le hne_uLo; rintro _ ⟨s, hs, rfl⟩; exact huLo_le_uHi s t hs ht
    dsimp only [uLo, uHi] at hlo hhi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Strictly positive ADM mass `tfMassConst > 0`:
  have htfMassConst_pos : 0 < tfMassConst := by
    let Ksharp : ℝ := (25 / 400000 : ℝ) * Cq1
    set uSharp : ℝ → ℝ := fun s => tfM s - Ksharp * Real.exp (-(1 / 25 : ℝ) * s)
    have huSharp_d : ∀ s : ℝ,
        HasDerivAt uSharp
          (-Real.exp s * tfQS1Sq s * tfPhiTail s + (1 / 400000 : ℝ) * Cq1 * Real.exp (-(1 / 25 : ℝ) * s)) s := by
      intro s
      have hlin : HasDerivAt (fun τ : ℝ => -(1 / 25 : ℝ) * τ) (-(1 / 25 : ℝ)) s :=
        ((hasDerivAt_id s).const_mul (-(1 / 25 : ℝ))).congr_deriv (by ring)
      have hk : HasDerivAt (fun τ => Ksharp * Real.exp (-(1 / 25 : ℝ) * τ))
          (-(1 / 400000 : ℝ) * Cq1 * Real.exp (-(1 / 25 : ℝ) * s)) s := by
        convert (hlin.exp).const_mul Ksharp using 1
        dsimp only [Ksharp]; ring
      convert (htfM_d s).sub hk using 1; ring
    have hmono_sharp : MonotoneOn uSharp (Set.Ici (10 : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici (10 : ℝ))
      · exact (show Differentiable ℝ uSharp from fun s => (huSharp_d s).differentiableAt).continuous.continuousOn
      · exact (show Differentiable ℝ uSharp from fun s => (huSharp_d s).differentiableAt).differentiableOn
      · intro s hs
        rw [(huSharp_d s).deriv]
        have hrew : -Real.exp s * tfQS1Sq s * tfPhiTail s =
            -(Real.exp s * tfQS1Sq s) * tfPhiTail s := by ring
        rw [hrew, heq_top_Cq1 s (interior_subset hs)]
        have hp_sh := (htail_deriv_bounds s (interior_subset hs)).2.1
        have hpos_c : 0 < Cq1 * Real.exp (-(1 / 25 : ℝ) * s) := mul_pos hCq1_pos (Real.exp_pos _)
        have hmul := mul_le_mul_of_nonneg_left hp_sh (le_of_lt hpos_c)
        nlinarith
    have he10_lo : (1024 : ℝ) ≤ Real.exp 10 := by
      have : Real.exp (10 : ℝ) = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) exp_one_bounds_tf.1 10
    have he10_hi : Real.exp 10 ≤ (59049 : ℝ) := by
      have : Real.exp (10 : ℝ) = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc (Real.exp 1) ^ 10 ≤ (3 : ℝ) ^ 10 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) exp_one_bounds_tf.2 10
        _ = 59049 := by norm_num
    have hM10_lo : (1 / 3 : ℝ) ≤ tfM 10 := by
      dsimp only [tfM]; nlinarith [h10.2.2.2.2.2.1]
    have hdrop10 : Ksharp * Real.exp (-(1 / 25 : ℝ) * 10) ≤ (1 / 25 : ℝ) := by
      have hc : Ksharp * Real.exp (-(1 / 25 : ℝ) * 10) = (25 / 400000 : ℝ) * (Real.exp 10 * tfQS1Sq 10) := by
        dsimp only [Ksharp, Cq1]
        calc ((25 / 400000 : ℝ) * ((Real.exp 10 * tfQS1Sq 10) * Real.exp ((1 / 25 : ℝ) * 10))) *
              Real.exp (-(1 / 25 : ℝ) * 10)
            = (25 / 400000 : ℝ) * (Real.exp 10 * tfQS1Sq 10) *
                (Real.exp ((1 / 25 : ℝ) * 10) * Real.exp (-(1 / 25 : ℝ) * 10)) := by ring
          _ = (25 / 400000 : ℝ) * (Real.exp 10 * tfQS1Sq 10) := by rw [← Real.exp_add]; norm_num
      rw [hc]
      nlinarith [h10.2.1, h10.2.2.1, Real.exp_pos (10 : ℝ)]
    have huSharp10 : (1 / 4 : ℝ) ≤ uSharp 10 := by dsimp only [uSharp]; linarith
    let tBig : ℝ := 10 + 25 * (4 * KM + 1)
    have htBig_ge : (10 : ℝ) ≤ tBig := by dsimp only [tBig]; linarith
    have hM_tBig : (1 / 4 : ℝ) ≤ tfM tBig := by
      have h1 := huSharp10.trans (hmono_sharp (le_rfl : (10 : ℝ) ∈ Set.Ici (10 : ℝ)) htBig_ge htBig_ge)
      dsimp only [uSharp] at h1
      have : 0 < Ksharp * Real.exp (-(1 / 25 : ℝ) * tBig) := by dsimp only [Ksharp]; positivity
      linarith
    have hKM_decay : KM * Real.exp (-(1 / 25 : ℝ) * tBig) ≤ (1 / 8 : ℝ) := by
      have h1 : 8 * KM + 1 ≤ Real.exp (4 * KM + 1) := by
        have ha := Real.add_one_le_exp (2 * KM + (1 / 2 : ℝ))
        have hb : (Real.exp (2 * KM + (1 / 2 : ℝ))) ^ 2 = Real.exp (4 * KM + 1) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [← hb]
        have hc : 8 * KM + 1 ≤ (2 * KM + (3 / 2 : ℝ)) ^ 2 := by
          nlinarith [sq_nonneg (2 * KM - (1 / 2 : ℝ))]
        exact hc.trans (pow_le_pow_left₀ (by linarith) (by linarith) 2)
      have h2 : KM * Real.exp (-(4 * KM + 1)) ≤ (1 / 8 : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-(4 * KM + 1))))
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
        have : 0 < Real.exp (-(4 * KM + 1)) := Real.exp_pos _
        nlinarith
      have hexp_le : Real.exp (-(1 / 25 : ℝ) * tBig) ≤ Real.exp (-(4 * KM + 1)) :=
        Real.exp_le_exp.mpr (by dsimp only [tBig]; linarith)
      exact (mul_le_mul_of_nonneg_left hexp_le (le_of_lt hKM_pos)).trans h2
    have huLo_pos : 0 < uLo tBig := by dsimp only [uLo]; linarith
    exact lt_of_lt_of_le huLo_pos (le_csSup hbdd_uLo ⟨tBig, htBig_ge, rfl⟩)
  -- Tail `O(e^{-t})` and `O(e^{-(38/25) t})` decay bounds on `[10, ∞)`:
  let Cq0 : ℝ := tfQS1Sq 10 * Real.exp ((26 / 25 : ℝ) * 10)
  have hCq0_pos : 0 < Cq0 := by dsimp only [Cq0]; positivity [h10.2.1]
  have hq_le_exp1 : ∀ t : ℝ, (10 : ℝ) ≤ t → tfQS1Sq t ≤ Cq0 * Real.exp (-t) := by
    intro t ht
    rw [tfQS1Sq_eq_on_top ht]
    dsimp only [Cq0]
    have hr : tfQS1Sq 10 * Real.exp (-(26 / 25 : ℝ) * (t - 10)) =
        (tfQS1Sq 10 * Real.exp ((26 / 25 : ℝ) * 10)) * Real.exp (-(26 / 25 : ℝ) * t) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hr]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (le_of_lt hCq0_pos)
  let CW0 : ℝ := tfMassConst + KM
  have hW0_tail : ∀ t : ℝ, (10 : ℝ) ≤ t → |tfW t - 1| ≤ CW0 * Real.exp (-t) := by
    intro t ht
    have hconv := htfM_conv t ht
    have hexp1 : Real.exp (-(1 / 25 : ℝ) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hM_abs : |tfM t| ≤ CW0 := by
      have h1 := (abs_le.mp hconv).1
      have h2 := (abs_le.mp hconv).2
      have h3 : KM * Real.exp (-(1 / 25 : ℝ) * t) ≤ KM := by nlinarith
      dsimp only [CW0]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hl : |tfW t - 1| = Real.exp (-t) * |tfM t| := by
      dsimp only [tfM]
      rw [abs_mul, abs_of_pos (Real.exp_pos t), abs_sub_comm 1 (tfW t),
        ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hl, mul_comm]
    exact mul_le_mul_of_nonneg_right hM_abs (le_of_lt (Real.exp_pos _))
  let CW1 : ℝ := CW0 + Cq0
  have hW1_tail : ∀ t : ℝ, (10 : ℝ) ≤ t → |deriv tfW t| ≤ CW1 * Real.exp (-t) := by
    intro t ht
    have heq : deriv tfW t = -(tfW t - 1) + tfQS1Sq t * tfPhiTail t := by
      rw [(hasDerivAt_tfW t).deriv]; unfold tfPhiTail; ring
    rw [heq]
    have hPhi_b := (htail_deriv_bounds t ht).1
    have hq_pos := (tfQS1Sq_bounds_on_top ht).1
    have h1 : |-(tfW t - 1)| ≤ CW0 * Real.exp (-t) := by rw [abs_neg]; exact hW0_tail t ht
    have h2 : |tfQS1Sq t * tfPhiTail t| ≤ Cq0 * Real.exp (-t) := by
      rw [abs_mul, abs_of_pos hq_pos]
      calc tfQS1Sq t * |tfPhiTail t| ≤ (Cq0 * Real.exp (-t)) * 1 :=
            mul_le_mul (hq_le_exp1 t ht) hPhi_b (abs_nonneg _) (by positivity)
        _ = Cq0 * Real.exp (-t) := mul_one _
    have htr := abs_add_le (-(tfW t - 1)) (tfQS1Sq t * tfPhiTail t)
    dsimp only [CW1]; linarith
  let CW2 : ℝ := CW1 + 82 * Cq0
  have hW2_tail : ∀ t : ℝ, (10 : ℝ) ≤ t → |deriv (deriv tfW) t| ≤ CW2 * Real.exp (-t) := by
    intro t ht
    have hev : deriv tfW =ᶠ[𝓝 t] (fun s => (1 - tfW s) + tfQS1Sq s * tfPhiTail s) :=
      Filter.eventually_of_mem univ_mem fun s _ => by
        rw [(hasDerivAt_tfW s).deriv]; unfold tfPhiTail; ring
    have hsig_top : tfSigma t = (38 / 25 : ℝ) := tfSigma_eq_top_of_ge_nine (by linarith)
    have hq_d : HasDerivAt tfQS1Sq (-(26 / 25 : ℝ) * tfQS1Sq t) t := by
      unfold tfQS1Sq
      have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t :=
        ((hasDerivAt_id t).const_mul (2 : ℝ)).congr_deriv (by ring)
      have hlin : HasDerivAt (fun s => 2 * s - 2 * tfIsig s) (2 - 2 * tfSigma t) t :=
        h1.sub ((hasDerivAt_tfIsig t).const_mul (2 : ℝ))
      convert (hlin.exp).const_mul (142884 / 15625 : ℝ) using 1
      rw [hsig_top]; ring
    have hW_d : HasDerivAt (fun s => 1 - tfW s) (-deriv tfW t) t :=
      ((contDiff_tfW.differentiable (by simp) t).hasDerivAt).const_sub 1 |>.congr_deriv (by ring)
    have hcd_phi : ContDiff ℝ (⊤ : ℕ∞) tfPhiTail := by
      unfold tfPhiTail
      have hs : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (Real.sqrt (tfW s))⁻¹) := by
        have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.sqrt (tfW s)) := by
          rw [contDiff_iff_contDiffAt]; intro s
          exact contDiff_tfW.contDiffAt.sqrt (ne_of_gt (lt_of_lt_of_le (by norm_num) (tfW_bounds s).1))
        rw [contDiff_iff_contDiffAt]; intro s
        exact hsq.contDiffAt.inv (ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (tfW_bounds s).1)))
      exact (contDiff_const.mul contDiff_tfPi).mul
        (((((contDiff_const.mul contDiff_tfSigma).sub contDiff_const).add
          ((contDiff_const.mul hs).mul contDiff_tfT)).mul contDiff_tfPi).sub
            (contDiff_const.mul (contDiff_tfT.pow 2)))
    have hphi_d : HasDerivAt tfPhiTail (deriv tfPhiTail t) t :=
      (hcd_phi.differentiable (by simp) t).hasDerivAt
    have hddW : HasDerivAt (deriv tfW)
        (-deriv tfW t + ((-(26 / 25 : ℝ) * tfQS1Sq t) * tfPhiTail t + tfQS1Sq t * deriv tfPhiTail t)) t :=
      (hW_d.add (hq_d.mul hphi_d)).congr_of_eventuallyEq hev
    rw [hddW.deriv]
    have hcore := htail_deriv_bounds t ht
    have hq_pos := (tfQS1Sq_bounds_on_top ht).1
    have hq_exp := hq_le_exp1 t ht
    have h1 : |-deriv tfW t| ≤ CW1 * Real.exp (-t) := by rw [abs_neg]; exact hW1_tail t ht
    have h2 : |(-(26 / 25 : ℝ) * tfQS1Sq t) * tfPhiTail t| ≤ (2 * Cq0) * Real.exp (-t) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 26 / 25), abs_of_pos hq_pos]
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hq_exp (by norm_num : (0 : ℝ) ≤ 26 / 25))
        hcore.1 (abs_nonneg _) (by positivity)
      nlinarith [mul_pos hCq0_pos (Real.exp_pos (-t))]
    have h3 : |tfQS1Sq t * deriv tfPhiTail t| ≤ (80 * Cq0) * Real.exp (-t) := by
      rw [abs_mul, abs_of_pos hq_pos]
      have hm := mul_le_mul hq_exp hcore.2.2.2.2.2.2 (abs_nonneg _) (by positivity)
      nlinarith
    have ht1 := abs_add_le (-deriv tfW t)
      ((-(26 / 25 : ℝ) * tfQS1Sq t) * tfPhiTail t + tfQS1Sq t * deriv tfPhiTail t)
    have ht2 := abs_add_le ((-(26 / 25 : ℝ) * tfQS1Sq t) * tfPhiTail t) (tfQS1Sq t * deriv tfPhiTail t)
    dsimp only [CW2]; linarith
  let CS0 : ℝ := (36 / 25 : ℝ) * Real.exp (-tfIsig 10 + (38 / 25 : ℝ) * 10)
  have hS0_tail : ∀ t : ℝ, (10 : ℝ) ≤ t → |tfS1 t| ≤ CS0 * Real.exp (-(38 / 25 : ℝ) * t) := by
    intro t ht
    unfold tfS1
    rw [tfIsig_linear_on_top ht, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 36 / 25),
      abs_of_pos (Real.exp_pos _)]
    dsimp only [CS0]
    rw [mul_assoc, ← Real.exp_add]
    apply le_of_eq; congr 2; ring
  let CS1 : ℝ := (38 / 25 : ℝ) * CS0
  have hS1_tail : ∀ t : ℝ, (10 : ℝ) ≤ t → |deriv tfS1 t| ≤ CS1 * Real.exp (-(38 / 25 : ℝ) * t) := by
    intro t ht
    rw [(hasDerivAt_tfS1 t).deriv, tfSigma_eq_top_of_ge_nine (by linarith), abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 38 / 25)]
    calc (38 / 25 : ℝ) * |tfS1 t|
        ≤ (38 / 25 : ℝ) * (CS0 * Real.exp (-(38 / 25 : ℝ) * t)) :=
          mul_le_mul_of_nonneg_left (hS0_tail t ht) (by norm_num)
      _ = CS1 * Real.exp (-(38 / 25 : ℝ) * t) := by dsimp only [CS1]; ring
  -- Extend from `[10, ∞)` to `[-1, ∞)` and global derivative bounds on `ℝ`:
  have hcM : Continuous (fun t => Real.exp t * (1 - tfW t) - tfMassConst) :=
    (Real.continuous_exp.mul (continuous_const.sub contDiff_tfW.continuous)).sub continuous_const
  have hcW0 : Continuous (fun t => tfW t - 1) := contDiff_tfW.continuous.sub continuous_const
  have hcW1 : Continuous (deriv tfW) := (contDiff_tfW.of_le (by simp)).continuous_deriv le_rfl
  have hcW2 : Continuous (deriv (deriv tfW)) := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv tfW) := (contDiff_infty_iff_deriv.mp contDiff_tfW).2
    exact (h1.of_le (by simp)).continuous_deriv le_rfl
  have hcS0 : Continuous tfS1 := contDiff_tfS1.continuous
  have hcS1 : Continuous (deriv tfS1) := (contDiff_tfS1.of_le (by simp)).continuous_deriv le_rfl
  have hcSig1 : Continuous (deriv tfSigma) := (contDiff_tfSigma.of_le (by simp)).continuous_deriv le_rfl
  have hcPi1 : Continuous (deriv tfPi) := (contDiff_tfPi.of_le (by simp)).continuous_deriv le_rfl
  have hcT1 : Continuous (deriv tfT) := (contDiff_tfT.of_le (by simp)).continuous_deriv le_rfl
  have hcRho1 : Continuous (deriv tfRho) := (contDiff_tfRho.of_le (by simp)).continuous_deriv le_rfl
  obtain ⟨C0, hC0, hb0⟩ := extend_tf_exp_decay (α := 1 / 25) hcM htfM_conv
  obtain ⟨C1, hC1, hb1⟩ := extend_tf_exp_decay (α := 1) hcW0 (fun t ht => by simpa using hW0_tail t ht)
  obtain ⟨C2, hC2, hb2⟩ := extend_tf_exp_decay (α := 1) hcW1 (fun t ht => by simpa using hW1_tail t ht)
  obtain ⟨C3, hC3, hb3⟩ := extend_tf_exp_decay (α := 1) hcW2 (fun t ht => by simpa using hW2_tail t ht)
  obtain ⟨C4, hC4, hb4⟩ := extend_tf_exp_decay (α := 38 / 25) hcS0 hS0_tail
  obtain ⟨C5, hC5, hb5⟩ := extend_tf_exp_decay (α := 38 / 25) hcS1 hS1_tail
  have hzero_neg : ∀ (f : ℝ → ℝ) (c : ℝ), (∀ s ≤ 0, f s = c) → ∀ t < 0, deriv f t = 0 := by
    intro f c hfc t ht
    have hev : f =ᶠ[𝓝 t] (fun _ => c) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs => hfc s (le_of_lt hs)
    exact ((hasDerivAt_const t c).congr_of_eventuallyEq hev).deriv
  obtain ⟨C6, hC6, hb6⟩ := extend_tf_global_bound (C_tail := 0) hcSig1
    (hzero_neg tfSigma 0 fun _ hs => (tf_eq_kasner_of_nonpos hs).1)
    (fun t ht => by rw [deriv_tfSigma_eq_zero_of_ge_ten ht, abs_zero])
  obtain ⟨C7, hC7, hb7⟩ := extend_tf_global_bound hcW1
    (hzero_neg tfW 1 fun _ hs => (tf_eq_kasner_of_nonpos hs).2.2.1)
    (fun t ht => (htail_deriv_bounds t ht).2.2.1)
  obtain ⟨C8, hC8, hb8⟩ := extend_tf_global_bound hcPi1
    (hzero_neg tfPi (4 / 3) fun _ hs => (tf_eq_kasner_of_nonpos hs).2.2.2.1)
    (fun t ht => (htail_deriv_bounds t ht).2.2.2.1)
  obtain ⟨C9, hC9, hb9⟩ := extend_tf_global_bound hcT1
    (hzero_neg tfT 1 fun _ hs => (tf_eq_kasner_of_nonpos hs).2.2.2.2.1)
    (fun t ht => (htail_deriv_bounds t ht).2.2.2.2.1)
  obtain ⟨C10, hC10, hb10⟩ := extend_tf_global_bound hcRho1
    (hzero_neg tfRho (1 / 2) fun _ hs => (tf_eq_kasner_of_nonpos hs).2.2.2.2.2)
    (fun t ht => (htail_deriv_bounds t ht).2.2.2.2.2.1)
  let C_tf : ℝ := C0 + C1 + C2 + C3 + C4 + C5 + C6 + C7 + C8 + C9 + C10
  refine ⟨tfMassConst, C_tf, htfMassConst_pos, by dsimp only [C_tf]; linarith,
    fun t ht => ?_, fun t => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hb0 t ht).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [C_tf]; linarith) (le_of_lt (Real.exp_pos _)))
    · simpa using (hb1 t ht).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [C_tf]; linarith) (le_of_lt (Real.exp_pos _)))
    · simpa using (hb2 t ht).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [C_tf]; linarith) (le_of_lt (Real.exp_pos _)))
    · simpa using (hb3 t ht).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [C_tf]; linarith) (le_of_lt (Real.exp_pos _)))
    · exact (hb4 t ht).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [C_tf]; linarith) (le_of_lt (Real.exp_pos _)))
      -- deriv tfS1:
    · exact (hb5 t ht).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [C_tf]; linarith) (le_of_lt (Real.exp_pos _)))
  · exact ⟨(hb6 t).trans (by dsimp only [C_tf]; linarith),
      (hb7 t).trans (by dsimp only [C_tf]; linarith),
      (hb8 t).trans (by dsimp only [C_tf]; linarith),
      (hb9 t).trans (by dsimp only [C_tf]; linarith),
      (hb10 t).trans (by dsimp only [C_tf]; linarith)⟩

def tfMassRaw : ℝ := Classical.choose exists_tfSeed_global_asymptotics

def tfC_ode : ℝ := Classical.choose (Classical.choose_spec exists_tfSeed_global_asymptotics)

lemma tfC_ode_spec :
    0 < tfMassRaw ∧ 1 ≤ tfC_ode ∧
    (∀ t : ℝ, (-1 : ℝ) ≤ t →
      |Real.exp t * (1 - tfW t) - tfMassRaw| ≤ tfC_ode * Real.exp (-(1 / 25 : ℝ) * t) ∧
      |tfW t - 1| ≤ tfC_ode * Real.exp (-t) ∧
      |deriv tfW t| ≤ tfC_ode * Real.exp (-t) ∧
      |deriv (deriv tfW) t| ≤ tfC_ode * Real.exp (-t) ∧
      |tfS1 t| ≤ tfC_ode * Real.exp (-(38 / 25 : ℝ) * t) ∧
      |deriv tfS1 t| ≤ tfC_ode * Real.exp (-(38 / 25 : ℝ) * t)) ∧
    (∀ t : ℝ,
      |deriv tfSigma t| ≤ tfC_ode ∧
      |deriv tfW t| ≤ tfC_ode ∧
      |deriv tfPi t| ≤ tfC_ode ∧
      |deriv tfT t| ≤ tfC_ode ∧
      |deriv tfRho t| ≤ tfC_ode) :=
  Classical.choose_spec (Classical.choose_spec exists_tfSeed_global_asymptotics)

set_option warn.classDefReducibility false in
/-- Packaged `RadialSeedProfile` for the globally non-trapped asymptotically flat vacuum seed
with core Kasner amplitude `alpha0 = 12 / 25`. -/
@[expose] def tfProfile : RadialSeedProfile where
  alpha0 := (12 / 25 : ℝ)
  alpha0_bounds := by norm_num
  sigma := tfSigma
  s1 := tfS1
  qS1Sq := tfQS1Sq
  w := tfW
  pi := tfPi
  tFn := tfT
  rho := tfRho
  contDiff_sigma := contDiff_tfSigma
  contDiff_s1 := contDiff_tfS1
  contDiff_w := contDiff_tfW
  contDiff_pi := contDiff_tfPi
  contDiff_tFn := contDiff_tfT
  contDiff_rho := contDiff_tfRho
  sigma_abs_le t := abs_le.mpr ⟨by linarith [(tfSigma_bounds t).1], by linarith [(tfSigma_bounds t).2]⟩
  w_bounds := tfW_bounds
  pi_abs_le t := abs_le.mpr ⟨by linarith [(tfPi_bounds t).1], by linarith [(tfPi_bounds t).2]⟩
  tFn_abs_le t := abs_le.mpr ⟨by linarith [(tfT_bounds t).1], by linarith [(tfT_bounds t).2]⟩
  rho_abs_le t := abs_le.mpr ⟨by linarith [(tfRho_bounds t).1], by linarith [(tfRho_bounds t).2]⟩
  eq_kasner_of_nonpos ht := tf_eq_kasner_of_nonpos ht
  hasDerivAt_s1 := hasDerivAt_tfS1
  qS1Sq_eq_mul_s1_sq := tfQS1Sq_eq_mul_tfS1_sq
  rho_sq := tfRho_sq
  hasDerivAt_w := hasDerivAt_tfW
  hasDerivAt_pi := hasDerivAt_tfPi
  hasDerivAt_tFn := hasDerivAt_tfT
  C_ode := tfC_ode
  C_ode_ge_one := tfC_ode_spec.2.1
  C_ode_deriv := tfC_ode_spec.2.2.2

/-- Asymptotically flat exponential decay witness (`tfMassRaw > 0`) for `tfProfile`. -/
@[expose] def tfAsymptotics : AfProfileAsymptotics tfProfile where
  massRaw := tfMassRaw
  massRaw_pos := tfC_ode_spec.1
  decay := tfC_ode_spec.2.2.1

/-- Globally `C^∞` smooth, asymptotically flat 3D Einstein vacuum seed `(gSeed, kSeed)` on `ℝ³`
with constant flat-Kasner core `(I₃, (12/25) • kasnerMat3)` on `{‖y‖ ≤ 21/10}`, strictly positive
Schwarzschild ADM mass (`tfMassRaw > 0`), and global absence of compact trapped `2`-surfaces. -/
@[expose] def trapFreeAfSeed : SeedDecay4 :=
  seedDecayOfAfProfile tfProfile tfAsymptotics

end TruthMines.WeakCosmicCensorship
