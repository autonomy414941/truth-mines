/-
Adapted from Danil Pokulevskii, E160Upper/Scale.lean (Apache-2.0).
Source revision and changes are documented in NOTICE.md.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-!
# A finite geometric menu of scales

The mesh is 4^i/D for the sign matrices and 2^i/n for the block records.
The same search works for both.
-/

@[expose] public section

namespace TruthMines.Results.ProgressionColors.Mixing

theorem scale_index (n : ℕ) {b T : ℝ} (hb : 1 ≤ b) (hT : 1 ≤ T) (hcap : T ≤ (b^n)^2) :
    ∃ i : Fin (n+1), (b^i.val)^2 ≤ T ∧ T ≤ b^2*(b^i.val)^2 := by
  classical
  let P (i : ℕ) := (b^i)^2 ≤ T
  have hp : P 0 := by simpa [P] using hT
  let i := Nat.findGreatest P n
  have hi : P i := Nat.findGreatest_spec (Nat.zero_le n) hp
  have hin : i ≤ n := Nat.findGreatest_le n
  refine ⟨⟨i,Nat.lt_succ_of_le hin⟩,hi,?_⟩
  change T ≤ b^2*(b^i)^2
  rcases hin.eq_or_lt with he | hl
  · rw [he]
    exact hcap.trans (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hb))
  · have hg : ¬P (i+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self i) hl
    have hu := lt_of_not_ge hg
    rw [pow_succ' b i,mul_pow] at hu
    exact hu.le

/-- Choose a scale from a single menu for all energies in the range.
The radius 4^w / D is positive and never below 1/D. -/
theorem scale_select {D k q : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hcap : D^2*k*q ≤ 4^(5*k)) (S : ℝ) (h₁ : 1 ≤ S) (h₂ : S ≤ D * (q:ℝ)^2) :
    ∃ w : Fin (5*k+1), (1/(k:ℝ)^2)*D ≤ S / ((4:ℝ)^w.val / D)^2 ∧
      S / ((4:ℝ)^w.val / D)^2 ≤ 16*(1/(k:ℝ)^2)*D := by
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hQ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h₀ : 1 ≤ S * (k:ℝ)^2 * D :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ hK)) hd
  have hcap' : (D:ℝ)^2 * k * q ≤ (4:ℝ)^(5*k) := by exact_mod_cast hcap
  have hd' : (D:ℝ) ≤ (D:ℝ)^2 := by nlinarith
  have hu : S * (k:ℝ)^2 * D ≤ ((4:ℝ)^(5*k))^2 := by
    calc
      _ ≤ ((D:ℝ) * (q:ℝ)^2) * (k:ℝ)^2 * D := by gcongr
      _ = ((D:ℝ)*k*q)^2 := by ring
      _ ≤ ((D:ℝ)^2*k*q)^2 := by gcongr
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hcap' _
  obtain ⟨w,hl,hr⟩ := scale_index (5*k) (by norm_num : (1:ℝ) ≤ 4) h₀ hu
  rw [show (4:ℝ)^2 = 16 by norm_num] at hr
  have dk : (0:ℝ) < k := zero_lt_one.trans_le hK
  have dd : (0:ℝ) < D := zero_lt_one.trans_le hd
  refine ⟨w,?_,?_⟩
  · field_simp
    linarith only [hl]
  · field_simp
    linarith only [hr]

end TruthMines.Results.ProgressionColors.Mixing
