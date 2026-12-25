/-
Copyright (c) 2026 Truth Mines Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.SeparatedSubsetSumsHarperBound.HarperIsoperimetric

/-!
# Closed-Form Critical Cuts, Dimension-Independent Cascade Profiles, and Two-Point Uniqueness

This module establishes the closed-form critical parameters `k0`, `u0`, `Am`, `Bm`, `c0` for
Harper's cascade function `harperCascade`, proves the Kruskal-Katona cascade peel-off identities
and dimension-independent constant-shift tables for `m ≥ 8` (combined with pure-kernel `decide`
verification for small dimensions), and derives the two-point monotone uniqueness lemmas driving
the self-similar `Q_m → Q_{m-2}` reduction.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.SeparatedSubsetSumsHarperBound

open Finset

/-! ## Binomial Ball Sums and Remainder Sequences -/

/-- Hamming-ball cardinality `B(m, w) = ∑_{i=0}^{w-1} C(m, i)`. -/
def ballSum (m w : ℕ) : ℕ :=
  ∑ i ∈ range w, Nat.choose m i

@[simp] theorem ballSum_zero (m : ℕ) : ballSum m 0 = 0 := rfl

theorem ballSum_succ (m w : ℕ) :
    ballSum m (w + 1) = ballSum m w + Nat.choose m w := by
  simp [ballSum, sum_range_succ]

theorem ballSum_one (m : ℕ) : ballSum m 1 = 1 := by
  simp [ballSum]

theorem ballSum_pos (m : ℕ) {w : ℕ} (hw : 1 ≤ w) : 1 ≤ ballSum m w := by
  have hsub : range 1 ⊆ range w := range_mono hw
  have hle : ∑ i ∈ range 1, Nat.choose m i ≤ ∑ i ∈ range w, Nat.choose m i :=
    sum_le_sum_of_subset hsub
  simpa [ballSum] using hle

theorem ballSum_full (m : ℕ) : ballSum m (m + 1) = 2 ^ m :=
  Nat.sum_range_choose m

/-- Pascal recurrence for Hamming balls: `B(m + 1, w + 1) + C(m, w) = 2 * B(m, w + 1)`. -/
theorem ballSum_pascal (m : ℕ) :
    ∀ w : ℕ, ballSum (m + 1) (w + 1) + Nat.choose m w = 2 * ballSum m (w + 1)
  | 0 => by simp [ballSum]
  | w + 1 => by
      have ih := ballSum_pascal m w
      rw [ballSum_succ (m + 1) (w + 1), Nat.choose_succ_succ m w,
        ballSum_succ m (w + 1)]
      simp only [Nat.succ_eq_add_one] at ih ⊢
      omega

/-- Half-cube symmetry for even dimensions: `2 * B(2q, q) + C(2q, q) = 2^(2q)`. -/
theorem two_mul_ballSum_even (q : ℕ) :
    2 * ballSum (2 * q) q + Nat.choose (2 * q) q = 2 ^ (2 * q) := by
  have hfull : ∑ i ∈ range (2 * q + 1), Nat.choose (2 * q) i = 2 ^ (2 * q) :=
    Nat.sum_range_choose (2 * q)
  have hsplit1 : ∑ i ∈ range (2 * q + 1), Nat.choose (2 * q) i =
      (∑ i ∈ range q, Nat.choose (2 * q) i) +
      ∑ i ∈ Ico q (2 * q + 1), Nat.choose (2 * q) i := by
    rw [← sum_range_add_sum_Ico _ (by omega : q ≤ 2 * q + 1)]
  have hsplit2 : ∑ i ∈ Ico q (2 * q + 1), Nat.choose (2 * q) i =
      Nat.choose (2 * q) q + ∑ i ∈ Ico (q + 1) (2 * q + 1), Nat.choose (2 * q) i := by
    rw [sum_eq_sum_Ico_succ_bot (by omega : q < 2 * q + 1)]
  have hsymm : ∑ i ∈ Ico (q + 1) (2 * q + 1), Nat.choose (2 * q) i =
      ∑ j ∈ range q, Nat.choose (2 * q) j := by
    refine sum_bij (fun i _ => 2 * q - i) ?_ ?_ ?_ ?_
    · intro i hi
      rcases mem_Ico.mp hi with ⟨h1, h2⟩
      exact mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (mem_Ico.mp hi₁).2
      have h2 := (mem_Ico.mp hi₂).2
      omega
    · intro j hj
      have hjl := mem_range.mp hj
      exact ⟨2 * q - j, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      have hil := (mem_Ico.mp hi).2
      exact (Nat.choose_symm (by omega : i ≤ 2 * q)).symm
  dsimp [ballSum]
  omega

/-- Half-cube symmetry for odd dimensions: `B(2q + 1, q + 1) = 2^(2q)`. -/
theorem ballSum_odd (q : ℕ) :
    ballSum (2 * q + 1) (q + 1) = 2 ^ (2 * q) := by
  have hp := ballSum_pascal (2 * q) q
  have he := two_mul_ballSum_even q
  rw [ballSum_succ (2 * q) q] at hp
  omega

/-- Remainder sequence for `k_0(m)` (`q = ⌊m / 2⌋`): `1 + ∑_{t=1}^{q-1} C(2t + 1, t + 2)`. -/
def remK0 (q : ℕ) : ℕ :=
  1 + ∑ t ∈ Ico 1 q, Nat.choose (2 * t + 1) (t + 2)

/-- Remainder sequence for `u_0(m)` (`q = ⌊m / 2⌋`): `2 + ∑_{t=1}^{q-1} C(2t + 1, t + 1)`. -/
def remU0 (q : ℕ) : ℕ :=
  2 + ∑ t ∈ Ico 1 q, Nat.choose (2 * t + 1) (t + 1)

/-- Remainder sequence for `A_m` (`q = ⌊(m + 1) / 2⌋`): `1 + ∑_{t=2}^q C(2t - 2, t)`. -/
def remAm (q : ℕ) : ℕ :=
  1 + ∑ t ∈ Ico 2 (q + 1), Nat.choose (2 * t - 2) t

/-- Remainder sequence for `c_0(m)` (`q = ⌊(m + 1) / 2⌋`): `∑_{t=3}^q C(2t - 2, t + 1)`. -/
def remC0 (q : ℕ) : ℕ :=
  ∑ t ∈ Ico 3 (q + 1), Nat.choose (2 * t - 2) (t + 1)

theorem remK0_succ {q : ℕ} (hq : 1 ≤ q) :
    remK0 (q + 1) = remK0 q + Nat.choose (2 * q + 1) (q + 2) := by
  dsimp [remK0]
  rw [sum_Ico_succ_top hq]
  omega

theorem remU0_succ {q : ℕ} (hq : 1 ≤ q) :
    remU0 (q + 1) = remU0 q + Nat.choose (2 * q + 1) (q + 1) := by
  dsimp [remU0]
  rw [sum_Ico_succ_top hq]
  omega

theorem remAm_succ {q : ℕ} (hq : 1 ≤ q) :
    remAm (q + 1) = remAm q + Nat.choose (2 * q) (q + 1) := by
  dsimp [remAm]
  rw [sum_Ico_succ_top (by omega : 2 ≤ q + 1)]
  have : 2 * (q + 1) - 2 = 2 * q := by omega
  rw [this]
  omega

theorem remC0_succ {q : ℕ} (hq : 2 ≤ q) :
    remC0 (q + 1) = remC0 q + Nat.choose (2 * q) (q + 2) := by
  dsimp [remC0]
  rw [sum_Ico_succ_top (by omega : 3 ≤ q + 1)]
  have : 2 * (q + 1) - 2 = 2 * q := by omega
  rw [this]

/-- Minimum critical cut `k_0(m) = min {1 ≤ k < 2^m | F_m(k) = k + H_m}`. -/
def k0 (m : ℕ) : ℕ :=
  if m = 0 then 0
  else if m = 1 then 1
  else ballSum m ((m - 1) / 2) + remK0 (m / 2)

/-- Critical neighborhood size `u_0(m) = k_0(m) + H_m`. -/
def u0 (m : ℕ) : ℕ :=
  k0 m + harperH m

/-- Maximum critical cut `A_m = 2^m + 1 - (k_0(m) + H_m)`. -/
def Am (m : ℕ) : ℕ :=
  if m = 0 then 0 else 2 ^ m + 1 - u0 m

/-- Upper critical neighborhood size `B_m = A_m + H_m`. -/
def Bm (m : ℕ) : ℕ :=
  Am m + harperH m

/-- Top-bit base count `c_0(m) = k_0(m + 1) - A_m` on `Q_m`. -/
def c0 (m : ℕ) : ℕ :=
  k0 (m + 1) - Am m
/-! ## Exact Algebraic and Ball-Remainder Identities -/

private theorem choose_add_one_pred (n q : ℕ) (hq : 1 ≤ q) :
    Nat.choose (n + 1) q = Nat.choose n (q - 1) + Nat.choose n q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  simpa using Nat.choose_succ_succ n k

private theorem ballSum_pred_add (n q : ℕ) (hq : 1 ≤ q) :
    ballSum n q = ballSum n (q - 1) + Nat.choose n (q - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  simpa using ballSum_succ n k

private theorem choose_even_symm_step (q : ℕ) (hq : 1 ≤ q) :
    Nat.choose (2 * q) (q + 1) = Nat.choose (2 * q) (q - 1) ∧
    Nat.choose (2 * q + 1) (q + 1) = Nat.choose (2 * q + 1) q ∧
    Nat.choose (2 * q + 1) (q + 2) = Nat.choose (2 * q + 1) (q - 1) ∧
    Nat.choose (2 * (q + 1)) (q + 1) =
      2 * Nat.choose (2 * q) q + 2 * Nat.choose (2 * q) (q - 1) ∧
    (2 ≤ q → Nat.choose (2 * (q + 1)) q =
      Nat.choose (2 * q) (q - 2) + 2 * Nat.choose (2 * q) (q - 1) + Nat.choose (2 * q) q) := by
  have hs1 : Nat.choose (2 * q) (q + 1) = Nat.choose (2 * q) (q - 1) := by
    have h := Nat.choose_symm (by omega : q - 1 ≤ 2 * q)
    have : 2 * q - (q - 1) = q + 1 := by omega
    rwa [this] at h
  have hs2 : Nat.choose (2 * q + 1) (q + 1) = Nat.choose (2 * q + 1) q := by
    have h := Nat.choose_symm (by omega : q ≤ 2 * q + 1)
    have : 2 * q + 1 - q = q + 1 := by omega
    rwa [this] at h
  have hs3 : Nat.choose (2 * q + 1) (q + 2) = Nat.choose (2 * q + 1) (q - 1) := by
    have h := Nat.choose_symm (by omega : q - 1 ≤ 2 * q + 1)
    have : 2 * q + 1 - (q - 1) = q + 2 := by omega
    rwa [this] at h
  have hp_odd1 : Nat.choose (2 * q + 1) q =
      Nat.choose (2 * q) (q - 1) + Nat.choose (2 * q) q :=
    choose_add_one_pred (2 * q) q hq
  have hp_even1 : Nat.choose (2 * (q + 1)) (q + 1) =
      2 * Nat.choose (2 * q) q + 2 * Nat.choose (2 * q) (q - 1) := by
    have : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
    rw [this, Nat.choose_succ_succ, hs2, hp_odd1]
    omega
  refine ⟨hs1, hs2, hs3, hp_even1, fun hq2 => ?_⟩
  have hp_odd0 : Nat.choose (2 * q + 1) (q - 1) =
      Nat.choose (2 * q) (q - 2) + Nat.choose (2 * q) (q - 1) := by
    have h := choose_add_one_pred (2 * q) (q - 1) (by omega)
    rwa [show q - 1 - 1 = q - 2 by omega] at h
  have hp_even0 : Nat.choose (2 * (q + 1)) q =
      Nat.choose (2 * q + 1) (q - 1) + Nat.choose (2 * q + 1) q := by
    have h2q : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
    rw [h2q]
    exact choose_add_one_pred (2 * q + 1) q hq
  omega

theorem rem_master_identities (q : ℕ) (hq : 1 ≤ q) :
    remK0 q + remAm q + harperH (2 * q) = Nat.choose (2 * q + 1) q + 1 ∧
    remU0 q + Nat.choose (2 * q) (q - 1) = remK0 q + harperH (2 * q) ∧
    (2 ≤ q → remC0 q + Nat.choose (2 * q) q = remAm q + Nat.choose (2 * q) (q - 1)) ∧
    remK0 q + Nat.choose (2 * q) q = 2 * remAm q + Nat.choose (2 * q) (q - 1) := by
  induction q with
  | zero => omega
  | succ q ih =>
      rcases eq_or_lt_of_le hq with h1 | hlt
      · have hq0 : q = 0 := by omega
        subst hq0
        refine ⟨by decide, by decide, fun h => by omega, by decide⟩
      · obtain ⟨ih1, ih2, ih3, ih4⟩ := ih (by omega)
        obtain ⟨hs1, hs2, hs3, hp_e1, hp_e0⟩ := choose_even_symm_step q (by omega)
        have hk := remK0_succ (by omega : 1 ≤ q)
        have hu := remU0_succ (by omega : 1 ≤ q)
        have ha := remAm_succ (by omega : 1 ≤ q)
        have hH : harperH (2 * (q + 1)) =
            harperH (2 * q) + Nat.choose (2 * q) q + Nat.choose (2 * q + 1) q := by
          have h1 := harperH_succ (2 * q)
          have h2 := harperH_succ (2 * q + 1)
          have hd1 : (2 * q) / 2 = q := by omega
          have hd2 : (2 * q + 1) / 2 = q := by omega
          have hidx : 2 * (q + 1) = 2 * q + 2 := by omega
          rw [hidx, h2, h1, hd1, hd2]
        have hnext_odd : Nat.choose (2 * (q + 1) + 1) (q + 1) =
            Nat.choose (2 * (q + 1)) q + Nat.choose (2 * (q + 1)) (q + 1) :=
          Nat.choose_succ_succ (2 * (q + 1)) q
        have hp_odd1 : Nat.choose (2 * q + 1) q =
            Nat.choose (2 * q) (q - 1) + Nat.choose (2 * q) q :=
          choose_add_one_pred (2 * q) q (by omega)
        refine ⟨?_, ?_, fun _ => ?_, ?_⟩
        · rcases (by omega : q = 1 ∨ 2 ≤ q) with rfl | hq2
          · decide
          · have hp_e0' := hp_e0 hq2
            have hp_odd0 : Nat.choose (2 * q + 1) (q - 1) =
                Nat.choose (2 * q) (q - 2) + Nat.choose (2 * q) (q - 1) := by
              simpa [show q - 1 - 1 = q - 2 by omega] using
                choose_add_one_pred (2 * q) (q - 1) (by omega)
            omega
        · have hsub : (q + 1) - 1 = q := by omega
          rw [hsub]
          rcases (by omega : q = 1 ∨ 2 ≤ q) with rfl | hq2
          · decide
          · have hp_e0' := hp_e0 hq2
            have hp_odd0 : Nat.choose (2 * q + 1) (q - 1) =
                Nat.choose (2 * q) (q - 2) + Nat.choose (2 * q) (q - 1) := by
              simpa [show q - 1 - 1 = q - 2 by omega] using
                choose_add_one_pred (2 * q) (q - 1) (by omega)
            omega
        · rcases (by omega : q = 1 ∨ 2 ≤ q) with rfl | hq2
          · decide
          · have ih3' := ih3 hq2
            have hp_e0' := hp_e0 hq2
            have hc := remC0_succ hq2
            have hs_c : Nat.choose (2 * q) (q + 2) = Nat.choose (2 * q) (q - 2) := by
              have h := Nat.choose_symm (by omega : q - 2 ≤ 2 * q)
              have : 2 * q - (q - 2) = q + 2 := by omega
              rwa [this] at h
            have hsub : (q + 1) - 1 = q := by omega
            rw [hsub]
            omega
        · have hsub : (q + 1) - 1 = q := by omega
          rw [hsub]
          rcases (by omega : q = 1 ∨ 2 ≤ q) with rfl | hq2
          · decide
          · have hp_e0' := hp_e0 hq2
            have hp_odd0 : Nat.choose (2 * q + 1) (q - 1) =
                Nat.choose (2 * q) (q - 2) + Nat.choose (2 * q) (q - 1) := by
              simpa [show q - 1 - 1 = q - 2 by omega] using
                choose_add_one_pred (2 * q) (q - 1) (by omega)
            omega

theorem rem_upper_bounds (q : ℕ) (hq : 4 ≤ q) :
    28 ≤ remK0 q ∧ remK0 q + 15 < Nat.choose (2 * q) (q + 1) ∧
    50 ≤ remU0 q ∧ remU0 q + 5 < Nat.choose (2 * q) q ∧
    21 ≤ remAm q ∧ remAm q + 10 < Nat.choose (2 * q - 1) q ∧
    7 ≤ remC0 q ∧ remC0 q + 6 < Nat.choose (2 * q - 1) (q + 1) := by
  induction q with
  | zero => omega
  | succ q ih =>
      rcases eq_or_lt_of_le hq with h4 | hlt
      · have hq3 : q = 3 := by omega
        subst hq3; decide
      · obtain ⟨hk_lo, hk_hi, hu_lo, hu_hi, ha_lo, ha_hi, hc_lo, hc_hi⟩ := ih (by omega)
        have hks := remK0_succ (by omega : 1 ≤ q)
        have hus := remU0_succ (by omega : 1 ≤ q)
        have has := remAm_succ (by omega : 1 ≤ q)
        have hcs := remC0_succ (by omega : 2 ≤ q)
        have hq12 : (q + 1) + 1 = q + 2 := by omega
        rw [hq12]
        have hmono1 : Nat.choose (2 * q) (q + 1) ≤ Nat.choose (2 * q + 1) (q + 1) :=
          Nat.choose_le_choose (q + 1) (by omega)
        have hp1 : Nat.choose (2 * (q + 1)) (q + 2) =
            Nat.choose (2 * q + 1) (q + 1) + Nat.choose (2 * q + 1) (q + 2) := by
          have : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
          rw [this, Nat.choose_succ_succ]
        have hmono2 : Nat.choose (2 * q) q ≤ Nat.choose (2 * q + 1) q :=
          Nat.choose_le_choose q (by omega)
        have hp2 : Nat.choose (2 * (q + 1)) (q + 1) =
            Nat.choose (2 * q + 1) q + Nat.choose (2 * q + 1) (q + 1) := by
          have : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
          rw [this, Nat.choose_succ_succ]
        have hmono3 : Nat.choose (2 * q - 1) q ≤ Nat.choose (2 * q) q :=
          Nat.choose_le_choose q (by omega)
        have hp3 : Nat.choose (2 * (q + 1) - 1) (q + 1) =
            Nat.choose (2 * q) q + Nat.choose (2 * q) (q + 1) := by
          have : 2 * (q + 1) - 1 = (2 * q) + 1 := by omega
          rw [this, Nat.choose_succ_succ]
        have hmono4 : Nat.choose (2 * q - 1) (q + 1) ≤ Nat.choose (2 * q) (q + 1) :=
          Nat.choose_le_choose (q + 1) (by omega)
        have hp4 : Nat.choose (2 * (q + 1) - 1) (q + 2) =
            Nat.choose (2 * q) (q + 1) + Nat.choose (2 * q) (q + 2) := by
          have : 2 * (q + 1) - 1 = (2 * q) + 1 := by omega
          rw [this, Nat.choose_succ_succ]
        omega

/-- Simultaneous ball-remainder decompositions and algebraic laws for `k0`, `u0`, `Am`, `Bm`, `c0`. -/
theorem param_identities_even (q : ℕ) (hq : 1 ≤ q) :
    k0 (2 * q) = ballSum (2 * q) (q - 1) + remK0 q ∧
    u0 (2 * q) = ballSum (2 * q) q + remU0 q ∧
    u0 (2 * q) < 2 ^ (2 * q) ∧
    Am (2 * q) = ballSum (2 * q) q + remAm q ∧
    u0 (2 * q) + Am (2 * q) = 2 ^ (2 * q) + 1 ∧
    (2 ≤ q → c0 (2 * q) = ballSum (2 * q) (q - 1) + remC0 q) ∧
    k0 (2 * q + 1) + Nat.choose (2 * q) q = 2 * Am (2 * q) := by
  obtain ⟨hI, hII, hIII, hIV⟩ := rem_master_identities q hq
  have hbe := two_mul_ballSum_even q
  have hbo := ballSum_odd q
  have hbs_pos : 1 ≤ ballSum (2 * q) q := ballSum_pos (2 * q) hq
  have hk_def : k0 (2 * q) = ballSum (2 * q) (q - 1) + remK0 q := by
    have h0 : 2 * q ≠ 0 := by omega
    have h1 : 2 * q ≠ 1 := by omega
    have hd1 : (2 * q - 1) / 2 = q - 1 := by omega
    have hd2 : (2 * q) / 2 = q := by omega
    simp [k0, h0, h1, hd1, hd2]
  have hbs_q : ballSum (2 * q) q = ballSum (2 * q) (q - 1) + Nat.choose (2 * q) (q - 1) :=
    ballSum_pred_add (2 * q) q hq
  have hu_eq : u0 (2 * q) = ballSum (2 * q) q + remU0 q := by
    dsimp [u0]; omega
  have hremAm_pos : 1 ≤ remAm q := by dsimp [remAm]; omega
  have hch_split : Nat.choose (2 * q + 1) q =
      Nat.choose (2 * q) (q - 1) + Nat.choose (2 * q) q :=
    choose_add_one_pred (2 * q) q hq
  have hu_lt : u0 (2 * q) < 2 ^ (2 * q) := by
    dsimp [u0] at hu_eq ⊢; omega
  have hAm_eq : Am (2 * q) = ballSum (2 * q) q + remAm q := by
    have h0 : 2 * q ≠ 0 := by omega
    simp only [Am, h0, ↓reduceIte]
    dsimp [u0] at hu_eq ⊢; omega
  have huAm : u0 (2 * q) + Am (2 * q) = 2 ^ (2 * q) + 1 := by omega
  have hk_odd : k0 (2 * q + 1) = ballSum (2 * q + 1) q + remK0 q := by
    have hq0 : q ≠ 0 := by omega
    have hd2 : (2 * q + 1) / 2 = q := by omega
    simp [k0, hq0, hd2]
  have hbs_odd : ballSum (2 * q + 1) (q + 1) =
      ballSum (2 * q + 1) q + Nat.choose (2 * q + 1) q := ballSum_succ _ _
  have hk_succ_rel : k0 (2 * q + 1) + Nat.choose (2 * q) q = 2 * Am (2 * q) := by
    omega
  refine ⟨hk_def, hu_eq, hu_lt, hAm_eq, huAm, fun hq2 => ?_, hk_succ_rel⟩
  have hIII' := hIII hq2
  dsimp [c0]
  omega

theorem param_identities_odd (q : ℕ) (hq : 1 ≤ q) :
    k0 (2 * q + 1) = ballSum (2 * q + 1) q + remK0 q ∧
    u0 (2 * q + 1) = ballSum (2 * q + 1) (q + 1) + remU0 q ∧
    u0 (2 * q + 1) < 2 ^ (2 * q + 1) ∧
    Am (2 * q + 1) = ballSum (2 * q + 1) q + remAm (q + 1) ∧
    u0 (2 * q + 1) + Am (2 * q + 1) = 2 ^ (2 * q + 1) + 1 ∧
    (2 ≤ q → c0 (2 * q + 1) = ballSum (2 * q + 1) (q - 1) + remC0 (q + 1)) ∧
    k0 (2 * q + 2) + Nat.choose (2 * q + 1) q = 2 * Am (2 * q + 1) := by
  obtain ⟨hI, hII, hIII, hIV⟩ := rem_master_identities q hq
  obtain ⟨hI1, hII1, hIII1, hIV1⟩ := rem_master_identities (q + 1) (by omega)
  have hbe := two_mul_ballSum_even q
  have hbs_pos : 1 ≤ ballSum (2 * q) q := ballSum_pos (2 * q) hq
  have hbo := ballSum_odd q
  have hbe1 := two_mul_ballSum_even (q + 1)
  have hk_def : k0 (2 * q + 1) = ballSum (2 * q + 1) q + remK0 q := by
    have hq0 : q ≠ 0 := by omega
    have hd2 : (2 * q + 1) / 2 = q := by omega
    simp [k0, hq0, hd2]
  have hH_odd : harperH (2 * q + 1) = harperH (2 * q) + Nat.choose (2 * q) q := by
    have h := harperH_succ (2 * q)
    have hd : (2 * q) / 2 = q := by omega
    rwa [hd] at h
  have hch_split : Nat.choose (2 * q + 1) q =
      Nat.choose (2 * q) (q - 1) + Nat.choose (2 * q) q :=
    choose_add_one_pred (2 * q) q hq
  have hbs_odd : ballSum (2 * q + 1) (q + 1) =
      ballSum (2 * q + 1) q + Nat.choose (2 * q + 1) q := ballSum_succ _ _
  have hu_eq : u0 (2 * q + 1) = ballSum (2 * q + 1) (q + 1) + remU0 q := by
    dsimp [u0]; omega
  have hpow : 2 ^ (2 * q + 1) = 2 * 2 ^ (2 * q) := by rw [pow_succ]; omega
  have has := remAm_succ hq
  have hs1 := (choose_even_symm_step q hq).1
  have hremAm_pos : 1 ≤ remAm q := by dsimp [remAm]; omega
  have hremAm1_pos : 1 ≤ remAm (q + 1) := by dsimp [remAm]; omega
  have hu_lt : u0 (2 * q + 1) < 2 ^ (2 * q + 1) := by
    dsimp [u0] at hu_eq ⊢; omega
  have hAm_eq : Am (2 * q + 1) = ballSum (2 * q + 1) q + remAm (q + 1) := by
    have h0 : 2 * q + 1 ≠ 0 := by omega
    simp only [Am, h0, ↓reduceIte]
    dsimp [u0] at hu_eq ⊢; omega
  have huAm : u0 (2 * q + 1) + Am (2 * q + 1) = 2 ^ (2 * q + 1) + 1 := by omega
  have hk_next : k0 (2 * q + 2) = ballSum (2 * q + 2) q + remK0 (q + 1) := by
    have hev := (param_identities_even (q + 1) (by omega)).1
    have hsub : (q + 1) - 1 = q := by omega
    have hidx : 2 * (q + 1) = 2 * q + 2 := by omega
    rwa [hsub, hidx] at hev
  have hbp : ballSum (2 * q + 2) (q + 1) + Nat.choose (2 * q + 1) q =
      2 * ballSum (2 * q + 1) (q + 1) := by
    simpa [show 2 * q + 1 + 1 = 2 * q + 2 by omega] using ballSum_pascal (2 * q + 1) q
  have hbp_split : ballSum (2 * q + 2) (q + 1) =
      ballSum (2 * q + 2) q + Nat.choose (2 * q + 2) q := ballSum_succ _ _
  have hch_next0 : Nat.choose (2 * q + 2) q =
      Nat.choose (2 * q + 1) (q - 1) + Nat.choose (2 * q + 1) q :=
    choose_add_one_pred (2 * q + 1) q hq
  have hks := remK0_succ hq
  obtain ⟨_, hs2, hs3, _, _⟩ := choose_even_symm_step q hq
  have hch_next1 : Nat.choose (2 * q + 2) (q + 1) = 2 * Nat.choose (2 * q + 1) q := by
    have : 2 * q + 2 = (2 * q + 1) + 1 := by omega
    rw [this, Nat.choose_succ_succ, hs2]; omega
  have hsub1 : (q + 1) - 1 = q := by omega
  have hidx2 : 2 * (q + 1) = 2 * q + 2 := by omega
  rw [hsub1, hidx2] at hIV1
  have hbs_odd_q : ballSum (2 * q + 1) q =
      ballSum (2 * q + 1) (q - 1) + Nat.choose (2 * q + 1) (q - 1) :=
    ballSum_pred_add (2 * q + 1) q hq
  have hk_succ_rel : k0 (2 * q + 2) + Nat.choose (2 * q + 1) q = 2 * Am (2 * q + 1) := by
    rw [hk_next, hAm_eq]
    clear hI hII hIII hIV hI1 hII1 hIII1 hbe hbs_pos hbo hbe1 hk_def hH_odd hch_split
      hu_eq hpow has hs1 hremAm_pos hremAm1_pos hu_lt huAm hks hs3 hk_next hAm_eq
    omega
  refine ⟨hk_def, hu_eq, hu_lt, hAm_eq, huAm, fun _ => ?_, hk_succ_rel⟩
  have hIII1' := hIII1 (by omega : 2 ≤ q + 1)
  rw [hsub1, hidx2] at hIII1'
  dsimp [c0]
  have hidx3 : 2 * q + 1 + 1 = 2 * q + 2 := by omega
  rw [hidx3, hk_next, hAm_eq]
  clear hI hII hIII hIV hI1 hII1 hIII1 hbe hbs_pos hbo hbe1 hk_def hH_odd hch_split
    hu_eq hpow has hs1 hremAm_pos hremAm1_pos hu_lt huAm hks hs3 hk_next hAm_eq hk_succ_rel
  omega

theorem algebraic_param_laws (m : ℕ) (hm : 1 ≤ m) :
    1 ≤ k0 m ∧
    1 ≤ Am m ∧
    u0 m + Am m = 2 ^ m + 1 ∧
    Bm m + k0 m = 2 ^ m + 1 ∧
    k0 (m + 1) + Nat.choose m (m / 2) = 2 * Am m ∧
    u0 (m + 1) = 2 * Am m + harperH m ∧
    c0 m + Am m = k0 (m + 1) ∧
    c0 m + Nat.choose m (m / 2) = Am m := by
  by_cases hm3 : m < 4
  · interval_cases m <;> decide
  · rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hq : 2 ≤ k := by omega
      obtain ⟨hk_eq, _, _, hAm_eq, huAm, hc0_eq, hks⟩ := param_identities_even k (by omega)
      have hIII' := (rem_master_identities k (by omega)).2.2.1 hq
      have hbs_q : ballSum (2 * k) k = ballSum (2 * k) (k - 1) + Nat.choose (2 * k) (k - 1) :=
        ballSum_pred_add (2 * k) k (by omega)
      have hk_pos : 1 ≤ k0 (2 * k) := by rw [hk_eq]; dsimp [remK0]; omega
      have hAm_pos : 1 ≤ Am (2 * k) := by rw [hAm_eq]; dsimp [remAm]; omega
      have hd : (2 * k) / 2 = k := by omega
      have hH : harperH (2 * k + 1) = harperH (2 * k) + Nat.choose (2 * k) k := by
        simpa [hd] using harperH_succ (2 * k)
      dsimp [u0, Bm, c0] at huAm ⊢
      rw [hd]
      omega
    · have hq : 2 ≤ k := by omega
      obtain ⟨hk_eq, _, _, hAm_eq, huAm, _, hks⟩ := param_identities_odd k (by omega)
      have hIII1' := (rem_master_identities (k + 1) (by omega)).2.2.1 (by omega)
      have hs2 : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k :=
        (choose_even_symm_step k (by omega)).2.1
      have hch_next0 : Nat.choose (2 * k + 2) k =
          Nat.choose (2 * k + 1) (k - 1) + Nat.choose (2 * k + 1) k :=
        choose_add_one_pred (2 * k + 1) k (by omega)
      have hch_next1 : Nat.choose (2 * k + 2) (k + 1) = 2 * Nat.choose (2 * k + 1) k := by
        have : 2 * k + 2 = (2 * k + 1) + 1 := by omega
        rw [this, Nat.choose_succ_succ, hs2]; omega
      rw [show (k + 1) - 1 = k by omega, show 2 * (k + 1) = 2 * k + 2 by omega] at hIII1'
      have hbs_odd_q : ballSum (2 * k + 1) k =
          ballSum (2 * k + 1) (k - 1) + Nat.choose (2 * k + 1) (k - 1) :=
        ballSum_pred_add (2 * k + 1) k (by omega)
      have hk_pos : 1 ≤ k0 (2 * k + 1) := by rw [hk_eq]; dsimp [remK0]; omega
      have hAm_pos : 1 ≤ Am (2 * k + 1) := by rw [hAm_eq]; dsimp [remAm]; omega
      have hd : (2 * k + 1) / 2 = k := by omega
      have hH : harperH (2 * k + 2) = harperH (2 * k + 1) + Nat.choose (2 * k + 1) k := by
        simpa [hd] using harperH_succ (2 * k + 1)
      have hidx : 2 * k + 1 + 1 = 2 * k + 2 := by omega
      dsimp [u0, Bm, c0] at huAm ⊢
      rw [hd, hidx]
      omega
/-! ## Kruskal-Katona Cascade Peel-Off Lemmas -/

theorem self_le_harperCascade (d : ℕ) {s : ℕ} (hs : s ≤ 2 ^ d) :
    s ≤ harperCascade d s := by
  obtain ⟨ℐ, hc, hi⟩ := exists_isHarperInitSeg_card d hs
  rw [← hc, ← card_closedNbhd_of_isHarperInitSeg hi]
  exact card_le_card (subset_closedNbhd ℐ)

theorem harperCascadeAux_acc :
    ∀ (k curMax r acc : ℕ),
      harperCascadeAux k curMax r acc = acc + harperCascadeAux k curMax r 0
  | 0, _, _, acc => by simp [harperCascadeAux]
  | k + 1, curMax, r, acc => by
      simp only [harperCascadeAux]
      split_ifs with hr
      · omega
      · rw [harperCascadeAux_acc k, harperCascadeAux_acc k (acc := 0 + _)]
        omega

theorem harperCascadeAux_curMax_eq {k b curMax r : ℕ}
    (hk : 1 ≤ k) (hb : b ≤ curMax) (hr : r < Nat.choose b k) :
    harperCascadeAux k curMax r 0 = harperCascadeAux k b r 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [harperCascadeAux]
  split_ifs with hr0
  · rfl
  · have hfilt : (Ico k' curMax).filter (fun a => Nat.choose a (k' + 1) ≤ r) =
        (Ico k' b).filter (fun a => Nat.choose a (k' + 1) ≤ r) := by
      ext x
      simp only [mem_filter, mem_Ico]
      refine ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨⟨h1, ?_⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, lt_of_lt_of_le h2 hb⟩, h3⟩⟩
      by_contra hge
      have hch := Nat.choose_le_choose (k' + 1) (le_of_not_gt hge)
      omega
    rw [hfilt]

theorem harperCascadeAux_peel {k a curMax r' : ℕ}
    (hka : k ≤ a) (hac : a < curMax) (hr_pos : 0 < r')
    (hr_hi : Nat.choose a (k + 1) + r' < Nat.choose (a + 1) (k + 1)) :
    harperCascadeAux (k + 1) curMax (Nat.choose a (k + 1) + r') 0 =
      Nat.choose a k + harperCascadeAux k a r' 0 := by
  have hne : Nat.choose a (k + 1) + r' ≠ 0 := by omega
  simp only [harperCascadeAux, hne, ↓reduceIte]
  let cand := (Ico k curMax).filter (fun x => Nat.choose x (k + 1) ≤ Nat.choose a (k + 1) + r')
  have hsup : cand.sup id = a := by
    apply le_antisymm
    · apply Finset.sup_le
      intro x hx
      dsimp only [id]
      have hxc := (mem_filter.mp hx).2
      by_contra hgt
      have hch := Nat.choose_le_choose (k + 1) (by omega : a + 1 ≤ x)
      omega
    · have ha_mem : a ∈ cand :=
        mem_filter.mpr ⟨mem_Ico.mpr ⟨hka, hac⟩, by omega⟩
      exact Finset.le_sup (f := id) ha_mem
  change harperCascadeAux k (cand.sup id)
      ((Nat.choose a (k + 1) + r') - Nat.choose (cand.sup id) (k + 1))
      (0 + Nat.choose (cand.sup id) k) = _
  rw [hsup, Nat.add_sub_cancel_left, Nat.zero_add, harperCascadeAux_acc]

private theorem ballSum_mono (m : ℕ) {w₁ w₂ : ℕ} (h : w₁ ≤ w₂) :
    ballSum m w₁ ≤ ballSum m w₂ := by
  dsimp [ballSum]
  exact sum_le_sum_of_subset (range_mono h)

private theorem findWeight_peel (m w r : ℕ) (hw : w ≤ m) (hr : r < Nat.choose m w) :
    ∀ (fuel j : ℕ),
      j ≤ w →
      w - j < fuel →
      harperCascade.findWeight m j (ballSum m w - ballSum m j + r) fuel = (w, r)
  | 0, j, _, hlt => by omega
  | fuel' + 1, j, hjw, hlt => by
      simp only [harperCascade.findWeight]
      rcases eq_or_lt_of_le hjw with rfl | hjlt
      · rw [Nat.sub_self, Nat.zero_add,
          ite_eq_right_iff.mpr (fun h => False.elim ((Nat.lt_irrefl r) (lt_of_lt_of_le hr h.2)))]
      · have hj_le_m : j ≤ m := le_of_lt (lt_of_lt_of_le hjlt hw)
        have hbs_ge : ballSum m j + Nat.choose m j ≤ ballSum m w := by
          rw [← ballSum_succ]
          exact ballSum_mono m hjlt
        have hcond : j ≤ m ∧ Nat.choose m j ≤ ballSum m w - ballSum m j + r :=
          ⟨hj_le_m, by omega⟩
        rw [ite_eq_left_iff.mpr (fun h => False.elim (h hcond))]
        have hrem_eq : (ballSum m w - ballSum m j + r) - Nat.choose m j =
            ballSum m w - ballSum m (j + 1) + r := by
          rw [ballSum_succ]
          omega
        rw [hrem_eq]
        exact findWeight_peel m w r hw hr fuel' (j + 1) (by omega) (by omega)

theorem harperCascade_of_ballSum_add {m w r : ℕ}
    (hw : w < m) (hr_pos : 0 < r) (hr_lt : r < Nat.choose m w) :
    harperCascade m (ballSum m w + r) =
      ballSum m (w + 1) + harperCascadeAux (m - w) m r 0 := by
  have hs_pos : ballSum m w + r ≠ 0 := by omega
  have hs_lt : ballSum m w + r < 2 ^ m := by
    calc ballSum m w + r < ballSum m w + Nat.choose m w := by omega
      _ = ballSum m (w + 1) := (ballSum_succ m w).symm
      _ ≤ ballSum m (m + 1) := ballSum_mono m (by omega)
      _ = 2 ^ m := ballSum_full m
  have hnot_ge : ¬ (2 ^ m ≤ ballSum m w + r) := by omega
  simp only [harperCascade, hs_pos, ↓reduceIte, hnot_ge]
  have hfw : harperCascade.findWeight m 0 (ballSum m w + r) (m + 1) = (w, r) := by
    simpa [ballSum_zero] using
      findWeight_peel m w r (le_of_lt hw) hr_lt (m + 1) 0 (by omega) (by omega)
  have hmin : min (m + 1) (w + 1) = w + 1 := Nat.min_eq_right (by omega)
  have hcond_neg : ¬ (r = 0 ∨ w = m) := by omega
  change (let wr := harperCascade.findWeight m 0 (ballSum m w + r) (m + 1)
    let base := ∑ i ∈ range (min (m + 1) (wr.1 + 1)), Nat.choose m i
    if wr.2 = 0 ∨ wr.1 = m then base
    else harperCascadeAux (m - wr.1) m wr.2 base) = _
  rw [hfw]
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h => False.elim (hcond_neg h)), hmin]
  change harperCascadeAux (m - w) m r (ballSum m (w + 1)) = _
  rw [harperCascadeAux_acc]
/-! ## Dimension-Independent Constant-Shift Tables for `m ≥ 8` -/

/-- Nonnegative constant shift table for `harperCascade m (k0 m - 5 + d)` (`0 ≤ d ≤ 20`, `m ≥ 8`). -/
def shiftK0Nat (d : ℕ) : ℕ :=
  match d with
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 3 | 4 => 6 | 5 => 8 | 6 => 9 | 7 => 9
  | 8 => 11 | 9 => 12 | 10 => 12 | 11 => 13 | 12 => 13 | 13 => 13 | 14 => 16
  | 15 => 18 | 16 => 19 | 17 => 19 | 18 => 21 | 19 => 22 | 20 => 22 | _ => 0

/-- Nonnegative constant shift table for `harperCascade m (u0 m - 7 + d)` (`0 ≤ d ≤ 12`, `m ≥ 8`). -/
def shiftU0Nat (d : ℕ) : ℕ :=
  match d with
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 2 | 4 => 3 | 5 => 3
  | 6 => 4 | 7 => 4 | 8 => 4 | 9 => 5 | 10 => 5 | 11 => 5 | 12 => 5 | _ => 0

/-- Nonnegative constant shift table for `harperCascade m (Am m - 15 + d)` (`0 ≤ d ≤ 25`, `m ≥ 8`). -/
def shiftAmNat (d : ℕ) : ℕ :=
  match d with
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 3 | 4 => 5 | 5 => 6 | 6 => 6 | 7 => 7
  | 8 => 7 | 9 => 7 | 10 => 10 | 11 => 12 | 12 => 13 | 13 => 13 | 14 => 15
  | 15 => 16 | 16 => 16 | 17 => 17 | 18 => 17 | 19 => 17 | 20 => 19
  | 21 => 20 | 22 => 20 | 23 => 21 | 24 => 21 | 25 => 21 | _ => 0

/-- Nonnegative constant shift table for `harperCascade m (c0 m + d)` (`0 ≤ d ≤ 6`, `m ≥ 8`). -/
def shiftC0Nat (d : ℕ) : ℕ :=
  match d with
  | 0 => 0 | 1 => 3 | 2 => 5 | 3 => 6 | 4 => 6 | 5 => 9 | 6 => 11 | _ => 0

private theorem aux_k0_profile (q : ℕ) (hq : 4 ≤ q) {d : ℕ} (hd : d ≤ 20) :
    harperCascadeAux (q + 1) (2 * q) (remK0 q - 5 + d) 0 + 8 =
      remU0 q + shiftK0Nat d := by
  induction q with
  | zero => omega
  | succ q ih =>
      rcases eq_or_lt_of_le hq with h4 | hlt
      · have hq3 : q = 3 := by omega
        subst hq3
        interval_cases d <;> decide
      · have ih' := ih (by omega)
        obtain ⟨hk_lo, hk_hi, _, _, _, _, _, _⟩ := rem_upper_bounds q (by omega)
        have hks := remK0_succ (by omega : 1 ≤ q)
        have hus := remU0_succ (by omega : 1 ≤ q)
        have hr_eq : remK0 (q + 1) - 5 + d =
            Nat.choose (2 * q + 1) (q + 2) + (remK0 q - 5 + d) := by omega
        have hp : Nat.choose (2 * q + 2) (q + 2) =
            Nat.choose (2 * q + 1) (q + 1) + Nat.choose (2 * q + 1) (q + 2) :=
          Nat.choose_succ_succ (2 * q + 1) (q + 1)
        have hmono : Nat.choose (2 * q) (q + 1) ≤ Nat.choose (2 * q + 1) (q + 1) :=
          Nat.choose_le_choose (q + 1) (by omega)
        have hhi : Nat.choose (2 * q + 1) (q + 2) + (remK0 q - 5 + d) <
            Nat.choose (2 * q + 2) (q + 2) := by omega
        have hpeel := harperCascadeAux_peel (k := q + 1) (a := 2 * q + 1)
          (curMax := 2 * (q + 1)) (r' := remK0 q - 5 + d)
          (by omega) (by omega) (by omega) (by simpa [show q + 1 + 1 = q + 2 by omega] using hhi)
        have hcur := harperCascadeAux_curMax_eq (k := q + 1) (b := 2 * q)
          (curMax := 2 * q + 1) (r := remK0 q - 5 + d)
          (by omega) (by omega) (by omega)
        rw [show q + 1 + 1 = q + 2 by omega] at hpeel ⊢
        rw [hr_eq, hpeel, hcur]
        omega

private theorem aux_u0_profile (q : ℕ) (hq : 4 ≤ q) {d : ℕ} (hd : d ≤ 12) :
    harperCascadeAux q (2 * q) (remU0 q - 7 + d) 0 + 5 =
      remU0 q + shiftU0Nat d := by
  induction q with
  | zero => omega
  | succ q ih =>
      rcases eq_or_lt_of_le hq with h4 | hlt
      · have hq3 : q = 3 := by omega
        subst hq3
        interval_cases d <;> decide
      · have ih' := ih (by omega)
        obtain ⟨_, _, hu_lo, hu_hi, _, _, _, _⟩ := rem_upper_bounds q (by omega)
        have hus := remU0_succ (by omega : 1 ≤ q)
        have hr_eq : remU0 (q + 1) - 7 + d =
            Nat.choose (2 * q + 1) (q + 1) + (remU0 q - 7 + d) := by omega
        have hp : Nat.choose (2 * q + 2) (q + 1) =
            Nat.choose (2 * q + 1) q + Nat.choose (2 * q + 1) (q + 1) :=
          Nat.choose_succ_succ (2 * q + 1) q
        have hmono : Nat.choose (2 * q) q ≤ Nat.choose (2 * q + 1) q :=
          Nat.choose_le_choose q (by omega)
        have hs2 : Nat.choose (2 * q + 1) q = Nat.choose (2 * q + 1) (q + 1) :=
          (choose_even_symm_step q (by omega)).2.1.symm
        have hhi : Nat.choose (2 * q + 1) (q + 1) + (remU0 q - 7 + d) <
            Nat.choose (2 * q + 2) (q + 1) := by omega
        have hpeel := harperCascadeAux_peel (k := q) (a := 2 * q + 1)
          (curMax := 2 * (q + 1)) (r' := remU0 q - 7 + d)
          (by omega) (by omega) (by omega) hhi
        have hcur := harperCascadeAux_curMax_eq (k := q) (b := 2 * q)
          (curMax := 2 * q + 1) (r := remU0 q - 7 + d)
          (by omega) (by omega) (by omega)
        rw [hr_eq, hpeel, hcur]
        omega

private theorem aux_Am_profile (q : ℕ) (hq : 4 ≤ q) {d : ℕ} (hd : d ≤ 25) :
    harperCascadeAux q (2 * q - 1) (remAm q - 15 + d) 0 + 16 + Nat.choose (2 * q) q =
      remAm q + harperH (2 * q) + shiftAmNat d := by
  induction q with
  | zero => omega
  | succ q ih =>
      rcases eq_or_lt_of_le hq with h4 | hlt
      · have hq3 : q = 3 := by omega
        subst hq3
        interval_cases d <;> decide
      · have ih' := ih (by omega)
        obtain ⟨_, _, _, _, ha_lo, ha_hi, _, _⟩ := rem_upper_bounds q (by omega)
        have has := remAm_succ (by omega : 1 ≤ q)
        have hr_eq : remAm (q + 1) - 15 + d =
            Nat.choose (2 * q) (q + 1) + (remAm q - 15 + d) := by omega
        have hp : Nat.choose (2 * q + 1) (q + 1) =
            Nat.choose (2 * q) q + Nat.choose (2 * q) (q + 1) :=
          Nat.choose_succ_succ (2 * q) q
        have hmono : Nat.choose (2 * q - 1) q ≤ Nat.choose (2 * q) q :=
          Nat.choose_le_choose q (by omega)
        have hcur_max : 2 * (q + 1) - 1 = 2 * q + 1 := by omega
        have hpeel := harperCascadeAux_peel (k := q) (a := 2 * q)
          (curMax := 2 * q + 1) (r' := remAm q - 15 + d)
          (by omega) (by omega) (by omega) (by omega)
        have hcur := harperCascadeAux_curMax_eq (k := q) (b := 2 * q - 1)
          (curMax := 2 * q) (r := remAm q - 15 + d)
          (by omega) (by omega) (by omega)
        have hH : harperH (2 * (q + 1)) =
            harperH (2 * q) + Nat.choose (2 * q) q + Nat.choose (2 * q + 1) q := by
          have h1 := harperH_succ (2 * q)
          have h2 := harperH_succ (2 * q + 1)
          have hd1 : (2 * q) / 2 = q := by omega
          have hd2 : (2 * q + 1) / 2 = q := by omega
          have hidx : 2 * (q + 1) = 2 * q + 2 := by omega
          rw [hidx, h2, h1, hd1, hd2]
        obtain ⟨hs1, hs2, _, hp_e1, _⟩ := choose_even_symm_step q (by omega)
        have hp_odd1 : Nat.choose (2 * q + 1) q =
            Nat.choose (2 * q) (q - 1) + Nat.choose (2 * q) q :=
          choose_add_one_pred (2 * q) q (by omega)
        rw [hcur_max, hr_eq, hpeel, hcur]
        omega

private theorem aux_c0_profile (q : ℕ) (hq : 4 ≤ q) {d : ℕ} (hd : d ≤ 6) :
    harperCascadeAux (q + 1) (2 * q - 1) (remC0 q + d) 0 + 2 =
      remAm q + shiftC0Nat d := by
  induction q with
  | zero => omega
  | succ q ih =>
      rcases eq_or_lt_of_le hq with h4 | hlt
      · have hq3 : q = 3 := by omega
        subst hq3
        interval_cases d <;> decide
      · have ih' := ih (by omega)
        obtain ⟨_, _, _, _, _, _, hc_lo, hc_hi⟩ := rem_upper_bounds q (by omega)
        have hcs := remC0_succ (by omega : 2 ≤ q)
        have has := remAm_succ (by omega : 1 ≤ q)
        have hr_eq : remC0 (q + 1) + d =
            Nat.choose (2 * q) (q + 2) + (remC0 q + d) := by omega
        have hp : Nat.choose (2 * q + 1) (q + 2) =
            Nat.choose (2 * q) (q + 1) + Nat.choose (2 * q) (q + 2) :=
          Nat.choose_succ_succ (2 * q) (q + 1)
        have hmono : Nat.choose (2 * q - 1) (q + 1) ≤ Nat.choose (2 * q) (q + 1) :=
          Nat.choose_le_choose (q + 1) (by omega)
        have hcur_max : 2 * (q + 1) - 1 = 2 * q + 1 := by omega
        have hhi : Nat.choose (2 * q) (q + 2) + (remC0 q + d) <
            Nat.choose (2 * q + 1) (q + 2) := by omega
        have hpeel := harperCascadeAux_peel (k := q + 1) (a := 2 * q)
          (curMax := 2 * q + 1) (r' := remC0 q + d)
          (by omega) (by omega) (by omega) (by simpa [show q + 1 + 1 = q + 2 by omega] using hhi)
        have hcur := harperCascadeAux_curMax_eq (k := q + 1) (b := 2 * q - 1)
          (curMax := 2 * q) (r := remC0 q + d)
          (by omega) (by omega) (by omega)
        rw [show q + 1 + 1 = q + 2 by omega] at hpeel ⊢
        rw [hcur_max, hr_eq, hpeel, hcur]
        omega

/-- Uniform evaluation of `harperCascade m (k0 m - 5 + d)` for all `m ≥ 8` and `0 ≤ d ≤ 20`. -/
theorem harperCascade_k0_shift (m : ℕ) (hm : 8 ≤ m) {d : ℕ} (hd : d ≤ 20) :
    harperCascade m (k0 m - 5 + d) + 8 = u0 m + shiftK0Nat d := by
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · have hq : 4 ≤ q := by omega
    obtain ⟨hk_lo, hk_hi, _, _, _, _, _, _⟩ := rem_upper_bounds q hq
    obtain ⟨hk_eq, hu_eq, _, _, _, _, _⟩ := param_identities_even q (by omega)
    have hs1 : Nat.choose (2 * q) (q + 1) = Nat.choose (2 * q) (q - 1) :=
      (choose_even_symm_step q (by omega)).1
    have harg : k0 (2 * q) - 5 + d = ballSum (2 * q) (q - 1) + (remK0 q - 5 + d) := by omega
    have hcasc := harperCascade_of_ballSum_add (m := 2 * q) (w := q - 1) (r := remK0 q - 5 + d)
      (by omega) (by omega) (by omega)
    have hw1 : (q - 1) + 1 = q := by omega
    have hmw : 2 * q - (q - 1) = q + 1 := by omega
    have haux := aux_k0_profile q hq hd
    rw [harg, hcasc, hw1, hmw]
    omega
  · have hq : 4 ≤ q := by omega
    obtain ⟨hk_lo, hk_hi, _, _, _, _, _, _⟩ := rem_upper_bounds q hq
    obtain ⟨hk_eq, hu_eq, _, _, _, _, _⟩ := param_identities_odd q (by omega)
    have hs1 : Nat.choose (2 * q) (q + 1) = Nat.choose (2 * q) (q - 1) :=
      (choose_even_symm_step q (by omega)).1
    have hp_odd1 : Nat.choose (2 * q + 1) q =
        Nat.choose (2 * q) (q - 1) + Nat.choose (2 * q) q :=
      choose_add_one_pred (2 * q) q (by omega)
    have harg : k0 (2 * q + 1) - 5 + d = ballSum (2 * q + 1) q + (remK0 q - 5 + d) := by omega
    have hcasc := harperCascade_of_ballSum_add (m := 2 * q + 1) (w := q) (r := remK0 q - 5 + d)
      (by omega) (by omega) (by omega)
    have hmw : 2 * q + 1 - q = q + 1 := by omega
    have hcur := harperCascadeAux_curMax_eq (k := q + 1) (b := 2 * q) (curMax := 2 * q + 1)
      (r := remK0 q - 5 + d) (by omega) (by omega) (by omega)
    rw [harg, hcasc, hmw, hcur]
    have haux := aux_k0_profile q hq hd
    omega

/-- Uniform evaluation of `harperCascade m (u0 m - 7 + d)` for all `m ≥ 8` and `0 ≤ d ≤ 12`. -/
theorem harperCascade_u0_shift (m : ℕ) (hm : 8 ≤ m) {d : ℕ} (hd : d ≤ 12) :
    harperCascade m (u0 m - 7 + d) + 5 = k0 m + harperH (m + 1) + shiftU0Nat d := by
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · have hq : 4 ≤ q := by omega
    obtain ⟨_, _, hu_lo, hu_hi, _, _, _, _⟩ := rem_upper_bounds q hq
    obtain ⟨hk_eq, hu_eq, _, _, _, _, _⟩ := param_identities_even q (by omega)
    have harg : u0 (2 * q) - 7 + d = ballSum (2 * q) q + (remU0 q - 7 + d) := by omega
    have hcasc := harperCascade_of_ballSum_add (m := 2 * q) (w := q) (r := remU0 q - 7 + d)
      (by omega) (by omega) (by omega)
    have hmw : 2 * q - q = q := by omega
    have hbs1 : ballSum (2 * q) (q + 1) =
        ballSum (2 * q) (q - 1) + Nat.choose (2 * q) (q - 1) + Nat.choose (2 * q) q := by
      rw [ballSum_succ (2 * q) q, ballSum_pred_add (2 * q) q (by omega)]
    have hH : harperH (2 * q + 1) = harperH (2 * q) + Nat.choose (2 * q) q := by
      have h := harperH_succ (2 * q)
      have hdiv : (2 * q) / 2 = q := by omega
      rwa [hdiv] at h
    have hII := (rem_master_identities q (by omega)).2.1
    have haux := aux_u0_profile q hq hd
    rw [harg, hcasc, hmw]
    omega
  · have hq : 4 ≤ q := by omega
    obtain ⟨_, _, hu_lo, hu_hi, _, _, _, _⟩ := rem_upper_bounds q hq
    obtain ⟨hk_eq, hu_eq, _, _, _, _, _⟩ := param_identities_odd q (by omega)
    have hs2 : Nat.choose (2 * q + 1) (q + 1) = Nat.choose (2 * q + 1) q :=
      (choose_even_symm_step q (by omega)).2.1
    have hmono : Nat.choose (2 * q) q ≤ Nat.choose (2 * q + 1) (q + 1) := by
      rw [hs2]; exact Nat.choose_le_choose q (by omega)
    have harg : u0 (2 * q + 1) - 7 + d =
        ballSum (2 * q + 1) (q + 1) + (remU0 q - 7 + d) := by omega
    have hcasc := harperCascade_of_ballSum_add (m := 2 * q + 1) (w := q + 1)
      (r := remU0 q - 7 + d) (by omega) (by omega) (by omega)
    have hmw : 2 * q + 1 - (q + 1) = q := by omega
    have hcur := harperCascadeAux_curMax_eq (k := q) (b := 2 * q) (curMax := 2 * q + 1)
      (r := remU0 q - 7 + d) (by omega) (by omega) (by omega)
    have hbs2 : ballSum (2 * q + 1) (q + 2) =
        ballSum (2 * q + 1) q + Nat.choose (2 * q + 1) q + Nat.choose (2 * q + 1) (q + 1) := by
      rw [show q + 2 = (q + 1) + 1 by omega, ballSum_succ, ballSum_succ]
    have hH : harperH (2 * q + 2) =
        harperH (2 * q) + Nat.choose (2 * q) q + Nat.choose (2 * q + 1) q := by
      have h1 := harperH_succ (2 * q)
      have h2 := harperH_succ (2 * q + 1)
      have hd1 : (2 * q) / 2 = q := by omega
      have hd2 : (2 * q + 1) / 2 = q := by omega
      rw [show 2 * q + 1 + 1 = 2 * q + 2 by omega] at h2
      rw [h2, h1, hd1, hd2]
    have hp_odd1 : Nat.choose (2 * q + 1) q =
        Nat.choose (2 * q) (q - 1) + Nat.choose (2 * q) q :=
      choose_add_one_pred (2 * q) q (by omega)
    have hII := (rem_master_identities q (by omega)).2.1
    have haux := aux_u0_profile q hq hd
    rw [harg, hcasc, show q + 1 + 1 = q + 2 by omega, hmw, hcur,
      show 2 * q + 1 + 1 = 2 * q + 2 by omega]
    omega

/-- Uniform evaluation of `harperCascade m (Am m - 15 + d)` for all `m ≥ 8` and `0 ≤ d ≤ 25`. -/
theorem harperCascade_Am_shift (m : ℕ) (hm : 8 ≤ m) {d : ℕ} (hd : d ≤ 25) :
    harperCascade m (Am m - 15 + d) + 16 = Bm m + shiftAmNat d := by
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · have hq : 4 ≤ q := by omega
    obtain ⟨_, _, _, _, ha_lo, ha_hi, _, _⟩ := rem_upper_bounds q hq
    obtain ⟨_, _, _, hAm_eq, _, _, _⟩ := param_identities_even q (by omega)
    have hmono : Nat.choose (2 * q - 1) q ≤ Nat.choose (2 * q) q :=
      Nat.choose_le_choose q (by omega)
    have harg : Am (2 * q) - 15 + d = ballSum (2 * q) q + (remAm q - 15 + d) := by omega
    have hcasc := harperCascade_of_ballSum_add (m := 2 * q) (w := q) (r := remAm q - 15 + d)
      (by omega) (by omega) (by omega)
    have hmw : 2 * q - q = q := by omega
    have hcur := harperCascadeAux_curMax_eq (k := q) (b := 2 * q - 1) (curMax := 2 * q)
      (r := remAm q - 15 + d) (by omega) (by omega) (by omega)
    have hbs1 : ballSum (2 * q) (q + 1) = ballSum (2 * q) q + Nat.choose (2 * q) q :=
      ballSum_succ _ _
    have haux := aux_Am_profile q hq hd
    dsimp [Bm]
    rw [harg, hcasc, hmw, hcur]
    omega
  · have hq : 4 ≤ q := by omega
    obtain ⟨_, _, _, _, ha_lo, ha_hi, _, _⟩ := rem_upper_bounds (q + 1) (by omega)
    obtain ⟨_, _, _, hAm_eq, _, _, _⟩ := param_identities_odd q (by omega)
    have h2q1 : 2 * (q + 1) - 1 = 2 * q + 1 := by omega
    rw [h2q1] at ha_hi
    have hs2 : Nat.choose (2 * q + 1) (q + 1) = Nat.choose (2 * q + 1) q :=
      (choose_even_symm_step q (by omega)).2.1
    have harg : Am (2 * q + 1) - 15 + d =
        ballSum (2 * q + 1) q + (remAm (q + 1) - 15 + d) := by omega
    have hcasc := harperCascade_of_ballSum_add (m := 2 * q + 1) (w := q)
      (r := remAm (q + 1) - 15 + d) (by omega) (by omega) (by omega)
    have hmw : 2 * q + 1 - q = q + 1 := by omega
    have hbs1 : ballSum (2 * q + 1) (q + 1) =
        ballSum (2 * q + 1) q + Nat.choose (2 * q + 1) q := ballSum_succ _ _
    have haux := aux_Am_profile (q + 1) (by omega) hd
    rw [h2q1] at haux
    have hH : harperH (2 * (q + 1)) = harperH (2 * q + 1) + Nat.choose (2 * q + 1) q := by
      have h := harperH_succ (2 * q + 1)
      have hd2 : (2 * q + 1) / 2 = q := by omega
      have hidx : 2 * (q + 1) = 2 * q + 1 + 1 := by omega
      rw [hidx, h, hd2]
    have hch_even : Nat.choose (2 * (q + 1)) (q + 1) = 2 * Nat.choose (2 * q + 1) q := by
      have : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
      rw [this, Nat.choose_succ_succ, hs2]; omega
    dsimp [Bm]
    rw [harg, hcasc, hmw]
    omega

/-- Uniform evaluation of `harperCascade m (c0 m + d)` for all `m ≥ 8` and `0 ≤ d ≤ 6`. -/
theorem harperCascade_c0_shift (m : ℕ) (hm : 8 ≤ m) {d : ℕ} (hd : d ≤ 6) :
    harperCascade m (c0 m + d) + 2 = Am m + shiftC0Nat d := by
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · have hq : 4 ≤ q := by omega
    obtain ⟨_, _, _, _, _, _, hc_lo, hc_hi⟩ := rem_upper_bounds q hq
    obtain ⟨_, _, _, hAm_eq, _, hc0_eq, _⟩ := param_identities_even q (by omega)
    have hc0' := hc0_eq (by omega)
    have hs1 : Nat.choose (2 * q) (q + 1) = Nat.choose (2 * q) (q - 1) :=
      (choose_even_symm_step q (by omega)).1
    have hmono : Nat.choose (2 * q - 1) (q + 1) ≤ Nat.choose (2 * q) (q - 1) := by
      rw [← hs1]; exact Nat.choose_le_choose (q + 1) (by omega)
    have harg : c0 (2 * q) + d = ballSum (2 * q) (q - 1) + (remC0 q + d) := by omega
    have hcasc := harperCascade_of_ballSum_add (m := 2 * q) (w := q - 1) (r := remC0 q + d)
      (by omega) (by omega) (by omega)
    have hw1 : (q - 1) + 1 = q := by omega
    have hmw : 2 * q - (q - 1) = q + 1 := by omega
    have hcur := harperCascadeAux_curMax_eq (k := q + 1) (b := 2 * q - 1) (curMax := 2 * q)
      (r := remC0 q + d) (by omega) (by omega) (by omega)
    have haux := aux_c0_profile q hq hd
    rw [harg, hcasc, hw1, hmw, hcur]
    omega
  · have hq : 4 ≤ q := by omega
    obtain ⟨_, _, _, _, _, _, hc_lo, hc_hi⟩ := rem_upper_bounds (q + 1) (by omega)
    obtain ⟨_, _, _, hAm_eq, _, hc0_eq, _⟩ := param_identities_odd q (by omega)
    have hc0' := hc0_eq (by omega)
    have h2q1 : 2 * (q + 1) - 1 = 2 * q + 1 := by omega
    have hq12 : (q + 1) + 1 = q + 2 := by omega
    rw [h2q1, hq12] at hc_hi
    have hs3 : Nat.choose (2 * q + 1) (q + 2) = Nat.choose (2 * q + 1) (q - 1) :=
      (choose_even_symm_step q (by omega)).2.2.1
    have harg : c0 (2 * q + 1) + d =
        ballSum (2 * q + 1) (q - 1) + (remC0 (q + 1) + d) := by omega
    have hcasc := harperCascade_of_ballSum_add (m := 2 * q + 1) (w := q - 1)
      (r := remC0 (q + 1) + d) (by omega) (by omega) (by rw [← hs3]; omega)
    have hw1 : (q - 1) + 1 = q := by omega
    have hmw : 2 * q + 1 - (q - 1) = q + 2 := by omega
    have haux := aux_c0_profile (q + 1) (by omega) hd
    rw [h2q1, hq12] at haux
    rw [harg, hcasc, hw1, hmw]
    omega
/-! ## Two-Point Monotone Uniqueness and Self-Similar Reduction Corollaries -/

/-- General two-point monotone uniqueness criterion for `(a, c)` with `c + a = s`:
if `harperCascade d c ≤ a` and `harperCascade d a ≤ u - a` (with `a ≤ 2^d`), and a candidate
pair `(a_star, c_star)` with `a_star + c_star = s` satisfies the strict neighbors
`a_star ≤ harperCascade d (c_star + 1)` and `u < harperCascade d (a_star + 1) + (a_star + 1)`,
then `(a, c) = (a_star, c_star)`. -/
theorem two_point_unique {d s u a c a_star c_star : ℕ}
    (hsum : c + a = s)
    (hale : a ≤ 2 ^ d)
    (hFc : harperCascade d c ≤ a)
    (hFa : harperCascade d a ≤ u - a)
    (hsum_star : a_star + c_star = s)
    (hc_hi : a_star ≤ harperCascade d (c_star + 1))
    (ha_hi : u < harperCascade d (a_star + 1) + (a_star + 1)) :
    a = a_star ∧ c = c_star := by
  have hc_le : c ≤ c_star := by
    by_contra hgt
    have hmono : harperCascade d (c_star + 1) ≤ harperCascade d c :=
      harperCascade_mono d (by omega : c_star + 1 ≤ c)
    omega
  have ha_le : a ≤ a_star := by
    by_contra hgt
    have ha_pos : 1 ≤ a := by omega
    have hself : a ≤ harperCascade d a := self_le_harperCascade d hale
    have hau : a ≤ u := by omega
    have hmono : harperCascade d (a_star + 1) ≤ harperCascade d a :=
      harperCascade_mono d (by omega : a_star + 1 ≤ a)
    omega
  omega

/-- Admissible binary offset triples `(e1, e2, e3) ∈ {0, 1}^3` at dimension `m`:
`e2 = 0` when `m < 4`, and `e3 = 0` when `m < 6`. -/
def ValidOffset (m e1 e2 e3 : ℕ) : Prop :=
  e1 ≤ 1 ∧ e2 ≤ 1 ∧ e3 ≤ 1 ∧ (m < 4 → e2 = 0) ∧ (m < 6 → e3 = 0)

theorem validOffset_shift {m e1 e2 e3 : ℕ} (_hm : 4 ≤ m) (hv : ValidOffset m e1 e2 e3) :
    ValidOffset (m - 2) e2 e3 0 := by
  have _ := _hm
  rcases hv with ⟨_, h2, h3, _, hm6⟩
  refine ⟨h2, h3, Nat.zero_le 1, fun hlt => hm6 (by omega), fun _ => rfl⟩

/-- Critical-cut bounds and exact `harperCascade` evaluations at `k0 m + o` and `Am m - o`
for all `m ≥ 2` and all admissible `(e1, e2, e3)`. -/
theorem crit_cut_bounds_and_eval {m e1 e2 e3 : ℕ} (_hm : 2 ≤ m)
    (hv : ValidOffset m e1 e2 e3) :
    let o := e1 + 3 * e2 + 10 * e3
    1 ≤ k0 m + o ∧
    u0 m + o ≤ 2 ^ m ∧
    harperCascade m (k0 m + o) = u0 m + o ∧
    1 ≤ Am m - o ∧
    o < Am m ∧
    Bm m - o ≤ 2 ^ m ∧
    harperCascade m (Am m - o) = Bm m - o := by
  dsimp only
  rcases hv with ⟨he1, he2, he3, hm4, hm6⟩
  by_cases hm8 : m < 8
  · have _ := _hm
    interval_cases m <;> interval_cases e1 <;> interval_cases e2 <;> interval_cases e3 <;>
      (revert hm4 hm6; decide)
  · have hm_ge : 8 ≤ m := by omega
    let o := e1 + 3 * e2 + 10 * e3
    obtain ⟨hk_pos, hAm_pos, huAm, hBmk, _, _, _, _⟩ := algebraic_param_laws m (by omega)
    have hk_ge : 28 ≤ k0 m := by
      rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
      · obtain ⟨hk_lo, _, _, _, _, _, _, _⟩ := rem_upper_bounds q (by omega)
        have := (param_identities_even q (by omega)).1; omega
      · obtain ⟨hk_lo, _, _, _, _, _, _, _⟩ := rem_upper_bounds q (by omega)
        have := (param_identities_odd q (by omega)).1; omega
    have hAm_ge : 21 ≤ Am m := by
      rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
      · obtain ⟨_, _, _, _, ha_lo, _, _, _⟩ := rem_upper_bounds q (by omega)
        have := (param_identities_even q (by omega)).2.2.2.1; omega
      · obtain ⟨_, _, _, _, ha_lo, _, _, _⟩ := rem_upper_bounds (q + 1) (by omega)
        have := (param_identities_odd q (by omega)).2.2.2.1; omega
    have hk_sh := harperCascade_k0_shift m hm_ge (d := 5 + o) (by omega)
    have hAm_sh := harperCascade_Am_shift m hm_ge (d := 15 - o) (by omega)
    have hk_arg : k0 m - 5 + (5 + o) = k0 m + o := by omega
    have hAm_arg : Am m - 15 + (15 - o) = Am m - o := by omega
    rw [hk_arg] at hk_sh
    rw [hAm_arg] at hAm_sh
    have hsh_k : shiftK0Nat (5 + o) = 8 + o := by
      dsimp only [o]; interval_cases e1 <;> interval_cases e2 <;> interval_cases e3 <;> decide
    have hsh_a : shiftAmNat (15 - o) + o = 16 := by
      dsimp only [o]; interval_cases e1 <;> interval_cases e2 <;> interval_cases e3 <;> decide
    dsimp only [o] at hk_sh hAm_sh hsh_k hsh_a
    omega

/-- Step 1 uniqueness at `k0 m + o` (`Q_m → Q_{m-1}`) for all `m ≥ 2`. -/
theorem step1_unique_k0 {m e1 e2 e3 a c : ℕ} (hm : 2 ≤ m)
    (hv : ValidOffset m e1 e2 e3)
    (hsum : c + a = k0 m + (e1 + 3 * e2 + 10 * e3))
    (hale : a ≤ 2 ^ (m - 1))
    (hFc : harperCascade (m - 1) c ≤ a)
    (hFa : harperCascade (m - 1) a ≤ (u0 m + (e1 + 3 * e2 + 10 * e3)) - a) :
    a = Am (m - 1) + e1 + 2 * e2 + 6 * e3 ∧
    c = c0 (m - 1) + e2 + 4 * e3 := by
  apply two_point_unique hsum hale hFc hFa
    (a_star := Am (m - 1) + e1 + 2 * e2 + 6 * e3)
    (c_star := c0 (m - 1) + e2 + 4 * e3)
  · have hlaw := (algebraic_param_laws (m - 1) (by omega)).2.2.2.2.2.2.1
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1] at hlaw
    omega
  · rcases hv with ⟨he1, he2, he3, hm4, hm6⟩
    by_cases hm9 : m < 9
    · interval_cases m <;> interval_cases e1 <;> interval_cases e2 <;> interval_cases e3 <;>
        (revert hm4 hm6; decide)
    · have hm1_ge : 8 ≤ m - 1 := by omega
      have hAm_ge : 21 ≤ Am (m - 1) := by
        rcases Nat.even_or_odd' (m - 1) with ⟨q, hq_eq | hq_eq⟩
        · rw [hq_eq]
          obtain ⟨_, _, _, _, ha_lo, _, _, _⟩ := rem_upper_bounds q (by omega)
          have := (param_identities_even q (by omega)).2.2.2.1; omega
        · rw [hq_eq]
          obtain ⟨_, _, _, _, ha_lo, _, _, _⟩ := rem_upper_bounds (q + 1) (by omega)
          have := (param_identities_odd q (by omega)).2.2.2.1; omega
      have hc_sh := harperCascade_c0_shift (m - 1) hm1_ge (d := e2 + 4 * e3 + 1) (by omega)
      have hc_arg : c0 (m - 1) + e2 + 4 * e3 + 1 = c0 (m - 1) + (e2 + 4 * e3 + 1) := by omega
      rw [hc_arg]
      have hsh : e1 + 2 * e2 + 6 * e3 + 2 ≤ shiftC0Nat (e2 + 4 * e3 + 1) := by
        interval_cases e1 <;> interval_cases e2 <;> interval_cases e3 <;> decide
      omega
  · rcases hv with ⟨he1, he2, he3, hm4, hm6⟩
    by_cases hm9 : m < 9
    · interval_cases m <;> interval_cases e1 <;> interval_cases e2 <;> interval_cases e3 <;>
        (revert hm4 hm6; decide)
    · have hm1_ge : 8 ≤ m - 1 := by omega
      have hAm_ge : 21 ≤ Am (m - 1) := by
        rcases Nat.even_or_odd' (m - 1) with ⟨q, hq_eq | hq_eq⟩
        · rw [hq_eq]
          obtain ⟨_, _, _, _, ha_lo, _, _, _⟩ := rem_upper_bounds q (by omega)
          have := (param_identities_even q (by omega)).2.2.2.1; omega
        · rw [hq_eq]
          obtain ⟨_, _, _, _, ha_lo, _, _, _⟩ := rem_upper_bounds (q + 1) (by omega)
          have := (param_identities_odd q (by omega)).2.2.2.1; omega
      have hu0_m : u0 m = 2 * Am (m - 1) + harperH (m - 1) := by
        have h := (algebraic_param_laws (m - 1) (by omega)).2.2.2.2.2.1
        have hm1 : m - 1 + 1 = m := by omega
        rwa [hm1] at h
      have ha_sh := harperCascade_Am_shift (m - 1) hm1_ge
        (d := 15 + e1 + 2 * e2 + 6 * e3 + 1) (by omega)
      have ha_arg : Am (m - 1) - 15 + (15 + e1 + 2 * e2 + 6 * e3 + 1) =
          Am (m - 1) + e1 + 2 * e2 + 6 * e3 + 1 := by omega
      rw [ha_arg] at ha_sh
      have hsh : 16 + (e1 + 3 * e2 + 10 * e3) <
          shiftAmNat (15 + e1 + 2 * e2 + 6 * e3 + 1) + (e1 + 2 * e2 + 6 * e3 + 1) := by
        interval_cases e1 <;> interval_cases e2 <;> interval_cases e3 <;> decide
      dsimp [Bm] at ha_sh
      omega

/-- Paired Step 2 uniqueness (`Q_{m-1} → Q_{m-2}`) for `a_0 = Am (m - 1) + 2*e2 + 6*e3`
and `a_1 = a_0 + 1` (`m ≥ 4`). -/
theorem step2_paired_unique_k0 {m e2 e3 t0_0 t1_0 t0_1 t1_1 : ℕ} (hm : 4 ≤ m)
    (hv0 : ValidOffset m 0 e2 e3)
    (hsum0 : t1_0 + t0_0 = Am (m - 1) + 2 * e2 + 6 * e3)
    (hsum1 : t1_1 + t0_1 = Am (m - 1) + 1 + 2 * e2 + 6 * e3)
    (ht0_mono : t0_0 ≤ t0_1)
    (ht0_1_le : t0_1 ≤ 2 ^ (m - 2))
    (hFt1_0 : harperCascade (m - 2) t1_0 ≤ t0_0)
    (hFt0_1 : harperCascade (m - 2) t0_1 ≤
      (u0 m + (1 + 3 * e2 + 10 * e3) - (Am (m - 1) + 1 + 2 * e2 + 6 * e3)) - t0_1) :
    let o2 := e2 + 3 * e3
    t0_0 = u0 (m - 2) + o2 ∧
    t1_0 = k0 (m - 2) - 1 + o2 ∧
    t0_1 = u0 (m - 2) + o2 ∧
    t1_1 = k0 (m - 2) + o2 := by
  dsimp only
  have hsum_star0 : (u0 (m - 2) + (e2 + 3 * e3)) + (k0 (m - 2) - 1 + (e2 + 3 * e3)) =
      Am (m - 1) + 2 * e2 + 6 * e3 := by
    have hk_pos := (algebraic_param_laws (m - 2) (by omega)).1
    have hu_m1 : u0 (m - 1) = 2 * Am (m - 2) + harperH (m - 2) := by
      have h := (algebraic_param_laws (m - 2) (by omega)).2.2.2.2.2.1
      rwa [show m - 2 + 1 = m - 1 by omega] at h
    have huAm_d : u0 (m - 2) + Am (m - 2) = 2 ^ (m - 2) + 1 :=
      (algebraic_param_laws (m - 2) (by omega)).2.2.1
    have huAm_m1 : u0 (m - 1) + Am (m - 1) = 2 ^ (m - 1) + 1 :=
      (algebraic_param_laws (m - 1) (by omega)).2.2.1
    have hpow : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
      have : m - 1 = (m - 2) + 1 := by omega
      rw [this, pow_succ]; omega
    dsimp [u0] at huAm_d ⊢
    omega
  have hua1_lt : (u0 m + (1 + 3 * e2 + 10 * e3) - (Am (m - 1) + 1 + 2 * e2 + 6 * e3)) <
      harperCascade (m - 2) (u0 (m - 2) + (e2 + 3 * e3) + 1) +
        (u0 (m - 2) + (e2 + 3 * e3) + 1) := by
    rcases hv0 with ⟨_, he2, he3, _, hm6⟩
    by_cases hm10 : m < 10
    · interval_cases m <;> interval_cases e2 <;> interval_cases e3 <;>
        (revert hm6; decide)
    · have hm2_ge : 8 ≤ m - 2 := by omega
      have hu_ge : 50 ≤ u0 (m - 2) := by
        rcases Nat.even_or_odd' (m - 2) with ⟨q, hq_eq | hq_eq⟩
        · rw [hq_eq]
          obtain ⟨_, _, hu_lo, _, _, _, _, _⟩ := rem_upper_bounds q (by omega)
          have := (param_identities_even q (by omega)).2.1; omega
        · rw [hq_eq]
          obtain ⟨_, _, hu_lo, _, _, _, _, _⟩ := rem_upper_bounds q (by omega)
          have := (param_identities_odd q (by omega)).2.1; omega
      have hu_sh := harperCascade_u0_shift (m - 2) hm2_ge
        (d := 7 + (e2 + 3 * e3) + 1) (by omega)
      have hu_arg : u0 (m - 2) - 7 + (7 + (e2 + 3 * e3) + 1) =
          u0 (m - 2) + (e2 + 3 * e3) + 1 := by omega
      rw [hu_arg] at hu_sh
      have hsh : 5 + (e2 + 4 * e3) <
          shiftU0Nat (7 + (e2 + 3 * e3) + 1) + ((e2 + 3 * e3) + 2) := by
        interval_cases e2 <;> interval_cases e3 <;> decide
      have hm21 : m - 2 + 1 = m - 1 := by omega
      rw [hm21] at hu_sh
      have hu0_m : u0 m = 2 * Am (m - 1) + harperH (m - 1) := by
        have h := (algebraic_param_laws (m - 1) (by omega)).2.2.2.2.2.1
        rwa [show m - 1 + 1 = m by omega] at h
      have hk_pos_2 := (algebraic_param_laws (m - 2) (by omega)).1
      have hAm1_eq : Am (m - 1) = u0 (m - 2) + k0 (m - 2) - 1 := by omega
      omega
  have ht0_1_ub : t0_1 ≤ u0 (m - 2) + (e2 + 3 * e3) := by
    by_contra hgt
    have ht_pos : 1 ≤ t0_1 := by omega
    have hself : t0_1 ≤ harperCascade (m - 2) t0_1 := self_le_harperCascade (m - 2) ht0_1_le
    have hmono : harperCascade (m - 2) (u0 (m - 2) + (e2 + 3 * e3) + 1) ≤
        harperCascade (m - 2) t0_1 :=
      harperCascade_mono (m - 2) (by omega)
    omega
  have ht0_0_lb : u0 (m - 2) + (e2 + 3 * e3) ≤ t0_0 := by
    by_contra hlt
    have hk_pos := (algebraic_param_laws (m - 2) (by omega)).1
    have ht1_ge : k0 (m - 2) + (e2 + 3 * e3) ≤ t1_0 := by omega
    have hv_sub : ValidOffset (m - 2) e2 e3 0 := validOffset_shift hm hv0
    have hcrit := (crit_cut_bounds_and_eval (m := m - 2) (by omega) hv_sub).2.2.1
    simp only [Nat.mul_zero, Nat.add_zero] at hcrit
    have hmono := harperCascade_mono (m - 2) ht1_ge
    rw [hcrit] at hmono
    omega
  have hk_pos := (algebraic_param_laws (m - 2) (by omega)).1
  omega

/-- Step 1 uniqueness at `Am m - o0` (`e1 = 0`, `o0 = 3*e2 + 10*e3`) for `m ≥ 4`. -/
theorem step1_unique_Am_even {m e2 e3 a c : ℕ} (hm : 4 ≤ m)
    (hv0 : ValidOffset m 0 e2 e3)
    (hsum : c + a = Am m - (3 * e2 + 10 * e3))
    (hale : a ≤ 2 ^ (m - 1))
    (hFc : harperCascade (m - 1) c ≤ a)
    (hFa : harperCascade (m - 1) a ≤ (Bm m - (3 * e2 + 10 * e3)) - a) :
    a = u0 (m - 1) - (2 * e2 + 6 * e3) ∧
    c = (k0 (m - 1) - 1) - (e2 + 4 * e3) := by
  rcases hv0 with ⟨_, he2, he3, _, hm6⟩
  have hk_m1_ge : e2 + 4 * e3 + 1 ≤ k0 (m - 1) := by
    by_cases hm9 : m < 9
    · interval_cases m <;> interval_cases e2 <;> interval_cases e3 <;>
        (revert hm6; decide)
    · rcases Nat.even_or_odd' (m - 1) with ⟨q, hq_eq | hq_eq⟩
      · rw [hq_eq]
        obtain ⟨hk_lo, _, _, _, _, _, _, _⟩ := rem_upper_bounds q (by omega)
        have := (param_identities_even q (by omega)).1; omega
      · rw [hq_eq]
        obtain ⟨hk_lo, _, _, _, _, _, _, _⟩ := rem_upper_bounds q (by omega)
        have := (param_identities_odd q (by omega)).1; omega
  have hu_m1_ge : 2 * e2 + 6 * e3 + 1 ≤ u0 (m - 1) := by
    by_cases hm9 : m < 9
    · interval_cases m <;> interval_cases e2 <;> interval_cases e3 <;>
        (revert hm6; decide)
    · dsimp [u0]
      rcases Nat.even_or_odd' (m - 1) with ⟨q, hq_eq | hq_eq⟩
      · rw [hq_eq]
        obtain ⟨hk_lo, _, _, _, _, _, _, _⟩ := rem_upper_bounds q (by omega)
        have := (param_identities_even q (by omega)).1; omega
      · rw [hq_eq]
        obtain ⟨hk_lo, _, _, _, _, _, _, _⟩ := rem_upper_bounds q (by omega)
        have := (param_identities_odd q (by omega)).1; omega
  have hAm_eq : Am m = u0 (m - 1) + k0 (m - 1) - 1 := by
    have huAm_m1 := (algebraic_param_laws (m - 1) (by omega)).2.2.1
    have huAm_m := (algebraic_param_laws m (by omega)).2.2.1
    have hu0_m : u0 m = 2 * Am (m - 1) + harperH (m - 1) := by
      have h := (algebraic_param_laws (m - 1) (by omega)).2.2.2.2.2.1
      rwa [show m - 1 + 1 = m by omega] at h
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have hm1 : (m - 1) + 1 = m := by omega
      calc 2 ^ m = 2 ^ ((m - 1) + 1) := by rw [hm1]
        _ = 2 * 2 ^ (m - 1) := by rw [pow_succ, mul_comm]
    dsimp [u0] at huAm_m1 ⊢
    omega
  apply two_point_unique hsum hale hFc hFa
    (a_star := u0 (m - 1) - (2 * e2 + 6 * e3))
    (c_star := (k0 (m - 1) - 1) - (e2 + 4 * e3))
  · omega
  · by_cases hm9 : m < 9
    · interval_cases m <;> interval_cases e2 <;> interval_cases e3 <;>
        (revert hm6; decide)
    · have hm1_ge : 8 ≤ m - 1 := by omega
      have hk_ge28 : 28 ≤ k0 (m - 1) := by
        rcases Nat.even_or_odd' (m - 1) with ⟨q, hq_eq | hq_eq⟩
        · rw [hq_eq]
          obtain ⟨hk_lo, _, _, _, _, _, _, _⟩ := rem_upper_bounds q (by omega)
          have := (param_identities_even q (by omega)).1; omega
        · rw [hq_eq]
          obtain ⟨hk_lo, _, _, _, _, _, _, _⟩ := rem_upper_bounds q (by omega)
          have := (param_identities_odd q (by omega)).1; omega
      have hk_sh := harperCascade_k0_shift (m - 1) hm1_ge (d := 5 - (e2 + 4 * e3)) (by omega)
      have hk_arg : k0 (m - 1) - 5 + (5 - (e2 + 4 * e3)) =
          (k0 (m - 1) - 1) - (e2 + 4 * e3) + 1 := by omega
      rw [hk_arg] at hk_sh
      have hsh : 8 ≤ (2 * e2 + 6 * e3) + shiftK0Nat (5 - (e2 + 4 * e3)) := by
        interval_cases e2 <;> interval_cases e3 <;> decide
      omega
  · by_cases hm9 : m < 9
    · interval_cases m <;> interval_cases e2 <;> interval_cases e3 <;>
        (revert hm6; decide)
    · have hm1_ge : 8 ≤ m - 1 := by omega
      have hu_ge50 : 50 ≤ u0 (m - 1) := by
        rcases Nat.even_or_odd' (m - 1) with ⟨q, hq_eq | hq_eq⟩
        · rw [hq_eq]
          obtain ⟨_, _, hu_lo, _, _, _, _, _⟩ := rem_upper_bounds q (by omega)
          have := (param_identities_even q (by omega)).2.1; omega
        · rw [hq_eq]
          obtain ⟨_, _, hu_lo, _, _, _, _, _⟩ := rem_upper_bounds q (by omega)
          have := (param_identities_odd q (by omega)).2.1; omega
      have hu_sh := harperCascade_u0_shift (m - 1) hm1_ge
        (d := 8 - (2 * e2 + 6 * e3)) (by omega)
      have hu_arg : u0 (m - 1) - 7 + (8 - (2 * e2 + 6 * e3)) =
          u0 (m - 1) - (2 * e2 + 6 * e3) + 1 := by omega
      rw [hu_arg] at hu_sh
      have hm11 : m - 1 + 1 = m := by omega
      rw [hm11] at hu_sh
      have hsh : 5 + 2 * e2 + 6 * e3 <
          shiftU0Nat (8 - (2 * e2 + 6 * e3)) + ((3 * e2 + 10 * e3) + 2) := by
        interval_cases e2 <;> interval_cases e3 <;> decide
      dsimp [Bm]
      omega

/-- Step 1 evaluation and uniqueness at `(k0 d - 1, u0 d - 2)` on `Q_d` for all `d ≥ 3`. -/
theorem step1_unique_k0_pred {d a c : ℕ} (hd : 3 ≤ d) :
    harperCascade d (k0 d - 1) = u0 d - 2 ∧
    (c + a = k0 d - 1 →
      a ≤ 2 ^ (d - 1) →
      harperCascade (d - 1) c ≤ a →
      harperCascade (d - 1) a ≤ (u0 d - 2) - a →
      a = Am (d - 1) - 1 ∧ c = c0 (d - 1)) := by
  have heval : harperCascade d (k0 d - 1) = u0 d - 2 := by
    by_cases hd8 : d < 8
    · interval_cases d <;> decide
    · have hk_ge : 28 ≤ k0 d := by
        rcases Nat.even_or_odd' d with ⟨q, rfl | rfl⟩
        · obtain ⟨hk_lo, _, _, _, _, _, _, _⟩ := rem_upper_bounds q (by omega)
          have := (param_identities_even q (by omega)).1; omega
        · obtain ⟨hk_lo, _, _, _, _, _, _, _⟩ := rem_upper_bounds q (by omega)
          have := (param_identities_odd q (by omega)).1; omega
      have hsh := harperCascade_k0_shift d (by omega) (d := 4) (by omega)
      have harg : k0 d - 5 + 4 = k0 d - 1 := by omega
      have hv : shiftK0Nat 4 = 6 := rfl
      rw [harg, hv] at hsh
      dsimp [u0] at hsh ⊢
      omega
  refine ⟨heval, fun hsum hale hFc hFa => ?_⟩
  apply two_point_unique hsum hale hFc hFa (a_star := Am (d - 1) - 1) (c_star := c0 (d - 1))
  · have hAm_pos := (algebraic_param_laws (d - 1) (by omega)).2.1
    have hlaw := (algebraic_param_laws (d - 1) (by omega)).2.2.2.2.2.2.1
    rw [show d - 1 + 1 = d by omega] at hlaw
    omega
  · by_cases hd9 : d < 9
    · interval_cases d <;> decide
    · have hAm_ge : 21 ≤ Am (d - 1) := by
        rcases Nat.even_or_odd' (d - 1) with ⟨q, hq_eq | hq_eq⟩
        · rw [hq_eq]
          obtain ⟨_, _, _, _, ha_lo, _, _, _⟩ := rem_upper_bounds q (by omega)
          have := (param_identities_even q (by omega)).2.2.2.1; omega
        · rw [hq_eq]
          obtain ⟨_, _, _, _, ha_lo, _, _, _⟩ := rem_upper_bounds (q + 1) (by omega)
          have := (param_identities_odd q (by omega)).2.2.2.1; omega
      have hc_sh := harperCascade_c0_shift (d - 1) (by omega) (d := 1) (by omega)
      have hv : shiftC0Nat 1 = 3 := rfl
      rw [hv] at hc_sh
      omega
  · have hAm_pos := (algebraic_param_laws (d - 1) (by omega)).2.1
    have ha1 : Am (d - 1) - 1 + 1 = Am (d - 1) := by omega
    rw [ha1]
    have hv_sub : ValidOffset (d - 1) 0 0 0 := ⟨by omega, by omega, by omega, fun _ => rfl, fun _ => rfl⟩
    have hcrit := (crit_cut_bounds_and_eval (m := d - 1) (by omega) hv_sub).2.2.2.2.2.2
    simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero] at hcrit
    rw [hcrit]
    have hu0_d : u0 d = 2 * Am (d - 1) + harperH (d - 1) := by
      have h := (algebraic_param_laws (d - 1) (by omega)).2.2.2.2.2.1
      rwa [show d - 1 + 1 = d by omega] at h
    dsimp [Bm]
    omega

/-- The two cascade identities at `s = k0 n + 5` (`n ≥ 6`):
`F_{n-1}(Am(n-1) + 4) = Bm(n-1) + 1` and `F_{n-2}(u0(n-2) + 2) + (u0(n-2) + 2) = Bm(n-1) + 3`. -/
theorem cascade_step_k0_add_five {n : ℕ} (hn : 6 ≤ n) :
    harperCascade (n - 1) (Am (n - 1) + 4) = Bm (n - 1) + 1 ∧
    harperCascade (n - 2) (u0 (n - 2) + 2) + (u0 (n - 2) + 2) = Bm (n - 1) + 3 := by
  constructor
  · by_cases hn9 : n < 9
    · interval_cases n <;> decide
    · have hAm_ge : 21 ≤ Am (n - 1) := by
        rcases Nat.even_or_odd' (n - 1) with ⟨q, hq_eq | hq_eq⟩
        · rw [hq_eq]
          obtain ⟨_, _, _, _, ha_lo, _, _, _⟩ := rem_upper_bounds q (by omega)
          have := (param_identities_even q (by omega)).2.2.2.1; omega
        · rw [hq_eq]
          obtain ⟨_, _, _, _, ha_lo, _, _, _⟩ := rem_upper_bounds (q + 1) (by omega)
          have := (param_identities_odd q (by omega)).2.2.2.1; omega
      have hsh := harperCascade_Am_shift (n - 1) (by omega) (d := 19) (by omega)
      have harg : Am (n - 1) - 15 + 19 = Am (n - 1) + 4 := by omega
      have hv : shiftAmNat 19 = 17 := rfl
      rw [harg, hv] at hsh
      omega
  · by_cases hn10 : n < 10
    · interval_cases n <;> decide
    · have hu_ge : 50 ≤ u0 (n - 2) := by
        rcases Nat.even_or_odd' (n - 2) with ⟨q, hq_eq | hq_eq⟩
        · rw [hq_eq]
          obtain ⟨_, _, hu_lo, _, _, _, _, _⟩ := rem_upper_bounds q (by omega)
          have := (param_identities_even q (by omega)).2.1; omega
        · rw [hq_eq]
          obtain ⟨_, _, hu_lo, _, _, _, _, _⟩ := rem_upper_bounds q (by omega)
          have := (param_identities_odd q (by omega)).2.1; omega
      have hsh := harperCascade_u0_shift (n - 2) (by omega) (d := 9) (by omega)
      have harg : u0 (n - 2) - 7 + 9 = u0 (n - 2) + 2 := by omega
      have hv : shiftU0Nat 9 = 5 := rfl
      have hn21 : n - 2 + 1 = n - 1 := by omega
      rw [harg, hv, hn21] at hsh
      have hAm1 : Am (n - 1) = u0 (n - 2) + k0 (n - 2) - 1 := by
        have huAm_2 := (algebraic_param_laws (n - 2) (by omega)).2.2.1
        have huAm_1 := (algebraic_param_laws (n - 1) (by omega)).2.2.1
        have hu0_1 : u0 (n - 1) = 2 * Am (n - 2) + harperH (n - 2) := by
          have h := (algebraic_param_laws (n - 2) (by omega)).2.2.2.2.2.1
          rwa [hn21] at h
        have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
          rw [← hn21, pow_succ]; omega
        dsimp [u0] at huAm_2 ⊢
        omega
      dsimp [Bm]
      omega

end TruthMines.Results.SeparatedSubsetSumsHarperBound
