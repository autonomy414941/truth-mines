module

public import TruthMines.Results.CircularTheta.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

open Finset Real
open scoped Classical
namespace TruthMines.Results.CircularTheta

/-! A shift by the modular inverse takes the difference recursion back
to the original variables. -/

private theorem pair_shift (q : ℕ) (u j k : ℤ) :
    S q ((2*j+1)*(k+u)) * S q (k+u-1) - S q ((2*j+1)*k) * S q (k+1) =
    S q ((j+1)*(2*k+u)) * S q (u*(j+1)-1) - S q (j*(2*k+u)) * S q (u*j+1) := by
  apply (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0))
  simp only [mul_sub (2 : ℝ), ← mul_assoc, S_S]
  ring_nf

namespace Grid
variable (g : Grid)

theorem shift (k : ℤ) :
    g.raw (k+g.u) * (S g.q (k+g.u) * S g.q (k+g.u-1)) =
    g.raw k * (S g.q k * S g.q (k+1)) := by
  rw [← mul_assoc, ← mul_assoc, raw_sine, raw_sine, sum_mul, sum_mul,
      ← sub_eq_zero, ← sum_sub_distrib]
  let T (j : ℕ) := g.d (j-1) * (S g.q (j*(2*k+g.u)) * S g.q (g.u*j-1))
  have hz : T 0 = 0 := by simp [T]
  have hp : T g.p = 0 := by
    have hh : g.u * g.p - 1 ≡ 0 [ZMOD g.q] := by
      rw [mul_comm]; simpa using g.inv.sub_right 1
    simp [T, S_mod_zero g.hq hh]
  rw [← sub_self (0 : ℝ)]
  conv_rhs => lhs; rw [← hp]
  conv_rhs => rhs; rw [← hz]
  rw [← sum_range_sub T]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [mul_assoc, mul_assoc (g.d j), ← mul_sub, pair_shift, mul_sub]
  have ht : g.d j * (S g.q (j*(2*k+g.u)) * S g.q (g.u*j+1)) = T j := by
    cases j with
    | zero => simp [hz]
    | succ j =>
      dsimp [T]
      rw [mul_left_comm, g.d_step hj, mul_left_comm]
  rw [ht]
  simp [T]

theorem root_pos {j : ℕ} (hj : 0 < j) (hj' : j < g.p) :
    g.raw (g.u * j) = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := g.shift (g.u * j)
    rw [← mul_add_one, ← Nat.cast_succ] at h
    have hz : g.raw (g.u * j) * (S g.q (g.u * j) * S g.q (g.u * j+1)) = 0 := by
      by_cases hjz : j = 0
      · simp [hjz]
      rw [ih (by omega) (by omega), zero_mul]
    rw [hz] at h
    have hi := g.interior (by omega : 0 < ((j+1 : ℕ) : ℤ)) (by omega)
    have h₀ : (g.u * ((j+1 : ℕ) : ℤ) - 1) % g.q ≠ 0 := by
      intro he
      have hh : g.u * ((j+1 : ℕ) : ℤ) - 1 ≡ 0 [ZMOD g.q] := by
        simpa [Int.ModEq] using he
      have h₁ : g.u * ((j+1 : ℕ) : ℤ) ≡ 1 [ZMOD g.q] := by simpa using hh.add_right 1
      have := g.large
      rw [Int.ModEq, Int.emod_eq_of_lt (by decide : (0 : ℤ) ≤ 1) (by omega)] at h₁
      omega
    exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero
      (S_ne_zero g.hq (zero_lt_one.trans hi.1).ne') (S_ne_zero g.hq h₀))

theorem root {k j : ℤ} (hj : 0 < j) (hj' : j < g.p)
    (h : (g.p : ℤ) * k ≡ j [ZMOD g.q]) : g.raw k = 0 := by
  have he := (g.cancel' k).symm.trans (h.mul_left g.u)
  rw [g.raw_congr he]
  simpa only [Int.toNat_of_nonneg hj.le] using
    g.root_pos (j := j.toNat) (by omega) (by omega)

theorem raw_support {k : ℤ} (hk : k % g.q ≠ 0) (hne : g.raw k ≠ 0) :
    (g.p : ℤ) ≤ ((g.p : ℤ)*k) % g.q ∧ ((g.p : ℤ)*k) % g.q ≤ (g.q : ℤ)-g.p := by
  let r := ((g.p : ℤ)*k) % g.q
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ g.hq'.ne'
  have hr₁ : r < g.q := Int.emod_lt_of_pos _ g.hq'
  have hr : (g.p : ℤ)*k ≡ r [ZMOD g.q] := (Int.mod_modEq _ _).symm
  have hz : r ≠ 0 := by
    intro he
    rw [he] at hr
    have := (g.cancel' k).symm.trans (hr.mul_left g.u)
    simp [Int.ModEq, hk] at this
  constructor
  · by_contra! h
    exact hne (g.root (by omega) h hr)
  · change r ≤ _
    by_contra! h
    have he : (g.p : ℤ) * (-k) ≡ (g.q : ℤ) - r [ZMOD g.q] := by
      rw [mul_neg]
      simpa using (Int.modulus_modEq_zero (n := (g.q : ℤ))).symm.sub hr
    exact hne ((g.raw_neg k).symm.trans (g.root (by omega) (by omega) he))

private theorem pair_nonneg (k : ℤ) :
    0 ≤ S g.q k * S g.q (k+1) := by
  let r := k % g.q
  have hr : 0 ≤ r := Int.emod_nonneg _ g.hq'.ne'
  have hr' : r < g.q := Int.emod_lt_of_pos _ g.hq'
  obtain ⟨t,he⟩ := Int.modEq_iff_add_fac.mp (Int.mod_modEq k g.q)
  have he' : k + 1 = r + 1 + g.q*t := by omega
  rw [he', he, S_pair g.hq]
  by_cases h : r = 0
  · change 0 ≤ S _ r * _
    rw [h]; simp
  by_cases hh : r + 1 = g.q
  · rw [hh, S_mod_zero g.hq Int.modulus_modEq_zero, mul_zero]
  exact (mul_pos (S_pos (by omega) hr') (S_pos (by omega) (by omega))).le

private theorem pair_pos {k : ℤ} (h : 1 < k % g.q) :
    0 < S g.q k * S g.q (k-1) := by
  have hr := Int.emod_lt_of_pos k g.hq'
  obtain ⟨t,he⟩ := Int.modEq_iff_add_fac.mp (Int.mod_modEq k g.q)
  have he' : k - 1 = k % g.q - 1 + g.q*t := by omega
  conv_rhs =>
    lhs; rw [he]
  conv_rhs =>
    rhs; rw [he']
  rw [S_pair g.hq]
  exact mul_pos (S_pos (by omega) hr) (S_pos (by omega) (by omega))

theorem raw_nonneg (k : ℤ) : 0 ≤ g.raw k := by
  have h (j : ℕ) (hj : j < g.q) : 0 ≤ g.raw (g.u * j) := by
    induction j with
    | zero => simpa using g.raw_zero_pos.le
    | succ j ih =>
      rcases lt_trichotomy (j+1) g.p with hl|he|hg
      · exact le_of_eq (g.root_pos (by omega) hl).symm
      · rw [he, mul_comm, g.raw_congr g.inv]
        exact g.raw_one_pos.le
      have hh := g.shift (g.u*j)
      rw [← mul_add_one, ← Nat.cast_succ] at hh
      have he := g.turn (by omega : 0 < ((j+1 : ℕ) : ℤ)) (by omega)
      have hn := g.turn_ne (by omega : 0 ≤ ((j+1 : ℕ) : ℤ)) (by omega) (by omega)
      have hpos := g.pair_pos (k := g.u * ((j+1 : ℕ) : ℤ)) (by omega)
      apply nonneg_of_mul_nonneg_left _ hpos
      rw [hh]
      exact mul_nonneg (ih (by omega)) (g.pair_nonneg _)
  let r := (g.p : ℤ) * k % g.q
  have hr : 0 ≤ r := Int.emod_nonneg _ g.hq'.ne'
  have hr' : r < g.q := Int.emod_lt_of_pos _ g.hq'
  have hm : r ≡ (g.p : ℤ)*k [ZMOD g.q] := Int.mod_modEq _ _
  rw [← g.raw_congr ((hm.mul_left g.u).trans (g.cancel' k))]
  simpa only [Int.toNat_of_nonneg hr] using h r.toNat (by omega)

theorem μ_nonneg (k : ℤ) : 0 ≤ g.μ k :=
  div_nonneg (g.raw_nonneg k) (mul_nonneg (by positivity) g.mass_pos.le)

theorem μ_zero_pos : 0 < g.μ 0 :=
  div_pos g.raw_zero_pos (mul_pos (by exact_mod_cast g.hq) g.mass_pos)

theorem μ_one_pos : 0 < g.μ 1 :=
  div_pos g.raw_one_pos (mul_pos (by exact_mod_cast g.hq) g.mass_pos)

theorem μ_congr {k l : ℤ} (h : k ≡ l [ZMOD g.q]) : g.μ k = g.μ l := by
  rw [μ, μ, g.raw_congr h]

theorem μ_neg (k : ℤ) : g.μ (-k) = g.μ k := by simp [μ, raw_neg]

theorem μ_support {k : ℤ} (hk : k % g.q ≠ 0) (hne : g.μ k ≠ 0) :
    (g.p : ℤ) ≤ ((g.p : ℤ)*k) % g.q ∧ ((g.p : ℤ)*k) % g.q ≤ (g.q : ℤ)-g.p :=
  g.raw_support hk (fun he => hne (by simp [μ,he]))

end Grid

end TruthMines.Results.CircularTheta
