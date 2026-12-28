/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Irrational rotation ratios and record approximations

For an irrational ratio ξ, the running nearest-integer distance
has arbitrarily late strict record jumps. At a jump Q, a coprime
approximation determinant gives the exact lower bound on all nonzero
low two-torus modes. These are the arithmetic inputs of the actual
scalar and native bundle Carleman proofs. Their subsequent estimates
are in RecordMinimizerSaturatedCarleman3 and CappedBundleArithmetic5.
-/

@[expose] public section

noncomputable section

open Real

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-! ### 1. Record-breaking jumps of `min_{1 ≤ k ≤ n+1} |k ξ - round(k ξ)|` -/

/-- Distance from `k * ξ` to the nearest integer `round (k * ξ)`. -/
def distInt (ξ : ℝ) (k : ℕ) : ℝ :=
  |(k : ℝ) * ξ - (round ((k : ℝ) * ξ) : ℝ)|

/-- Running minimum `min_{1 ≤ k ≤ n + 1} distInt ξ k`. -/
def minDistSucc (ξ : ℝ) : ℕ → ℝ
  | 0 => distInt ξ 1
  | n + 1 => min (minDistSucc ξ n) (distInt ξ (n + 2))

lemma distInt_pos {ξ : ℝ} (hξ : Irrational ξ) {k : ℕ} (hk : 1 ≤ k) :
    0 < distInt ξ k := by
  unfold distInt
  rw [abs_pos, sub_ne_zero]
  intro heq
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let q : ℚ := (round ((k : ℝ) * ξ) : ℚ) / (k : ℚ)
  have hq : (q : ℝ) = ξ := by
    dsimp [q]
    push_cast
    rw [← heq, mul_div_cancel_left₀ ξ hk0]
  exact hξ.ne_rat q hq.symm

lemma minDistSucc_pos {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    0 < minDistSucc ξ n := by
  induction n with
  | zero => exact distInt_pos hξ (by omega)
  | succ n ih => exact lt_min ih (distInt_pos hξ (by omega))

lemma minDistSucc_le_distInt (ξ : ℝ) :
    ∀ {n k : ℕ}, 1 ≤ k → k ≤ n + 1 → minDistSucc ξ n ≤ distInt ξ k
  | 0, k, hk1, hk2 => by
      have hk : k = 1 := by omega
      subst hk; exact le_rfl
  | n + 1, k, hk1, hk2 => by
      by_cases hkn : k ≤ n + 1
      · exact (min_le_left _ _).trans (minDistSucc_le_distInt ξ hk1 hkn)
      · have hk : k = n + 2 := by omega
        subst hk; exact min_le_right _ _

lemma exists_attains_minDistSucc (ξ : ℝ) :
    ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ k ≤ n + 1 ∧ minDistSucc ξ n = distInt ξ k
  | 0 => ⟨1, le_rfl, le_rfl, rfl⟩
  | n + 1 => by
      rcases min_cases (minDistSucc ξ n) (distInt ξ (n + 2)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · obtain ⟨k, hk1, hk2, heq⟩ := exists_attains_minDistSucc ξ n
        exact ⟨k, hk1, by omega, hmin.trans heq⟩
      · exact ⟨n + 2, by omega, le_rfl, hmin⟩

lemma minDistSucc_le_dirichlet (ξ : ℝ) (N : ℕ) :
    minDistSucc ξ N ≤ 1 / ((N : ℝ) + 2) := by
  obtain ⟨k, hkpos, hkle, hbd⟩ := Real.exists_nat_abs_mul_sub_round_le ξ (Nat.succ_pos N)
  have h1 : minDistSucc ξ N ≤ distInt ξ k := minDistSucc_le_distInt ξ hkpos hkle
  refine h1.trans ?_
  simpa [distInt, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hbd

private lemma exists_jump_between {f : ℕ → ℝ} (B : ℕ) :
    ∀ d : ℕ, f (B + d) < f B → ∃ n : ℕ, B ≤ n ∧ f (n + 1) < f n
  | 0, h => False.elim (lt_irrefl _ h)
  | d + 1, h => by
      by_cases hlast : f (B + d + 1) < f (B + d)
      · exact ⟨B + d, Nat.le_add_right B d, hlast⟩
      · exact exists_jump_between B d ((not_lt.mp hlast).trans_lt h)

/-- Every irrational `ξ` admits arbitrarily large record-breaking jump indices
`minDistSucc ξ (n + 1) < minDistSucc ξ n`. -/
theorem exists_record_jump {ξ : ℝ} (hξ : Irrational ξ) (B : ℕ) :
    ∃ n : ℕ, B ≤ n ∧ minDistSucc ξ (n + 1) < minDistSucc ξ n := by
  have hpos : 0 < minDistSucc ξ B := minDistSucc_pos hξ B
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / minDistSucc ξ B)
  let N : ℕ := max B M
  have hBN : B ≤ N := le_max_left B M
  have hMN : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right B M)
  have hNpos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have hlt : 1 / ((N : ℝ) + 2) < minDistSucc ξ B := by
    rw [div_lt_iff₀ hNpos]
    have h1 : 1 < minDistSucc ξ B * (M : ℝ) := by
      have := (div_lt_iff₀ hpos).mp hM
      linarith
    have h2 : minDistSucc ξ B * (M : ℝ) < minDistSucc ξ B * ((N : ℝ) + 2) :=
      mul_lt_mul_of_pos_left (by linarith) hpos
    linarith
  have hf : minDistSucc ξ (B + (N - B)) < minDistSucc ξ B := by
    rw [Nat.add_sub_of_le hBN]
    exact (minDistSucc_le_dirichlet ξ N).trans_lt hlt
  exact exists_jump_between B (N - B) hf

/-! ### 2. Coprimality and universal `1 / (2 Q + 1)` lower bound at record jumps -/

lemma coprime_of_record_jump {ξ : ℝ} {n : ℕ}
    (hjump : minDistSucc ξ (n + 1) < minDistSucc ξ n) :
    Nat.Coprime (round ((n + 2 : ℕ) * ξ : ℝ)).natAbs (n + 2) := by
  have hdist : distInt ξ (n + 2) < minDistSucc ξ n := by
    have hmin : min (minDistSucc ξ n) (distInt ξ (n + 2)) < minDistSucc ξ n := hjump
    by_contra hge
    have hle : minDistSucc ξ n ≤ distInt ξ (n + 2) := not_lt.mp hge
    rw [min_eq_left hle] at hmin
    exact lt_irrefl _ hmin
  set j_star : ℤ := round (((n + 2 : ℕ) : ℝ) * ξ)
  set g : ℕ := Nat.gcd j_star.natAbs (n + 2)
  change g = 1
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  by_contra hg_ne
  have hg2 : 2 ≤ g := by omega
  let q₀ : ℕ := (n + 2) / g
  have hgq : g * q₀ = n + 2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right j_star.natAbs (n + 2))
  have hq_pos : 1 ≤ q₀ := by
    refine Nat.one_le_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, mul_zero] at hgq
    exact Nat.succ_ne_zero _ hgq.symm
  have hq_le : q₀ ≤ n + 1 := by
    have h2q : 2 * q₀ ≤ n + 2 := hgq ▸ Nat.mul_le_mul_right q₀ hg2
    linarith
  have hdvd_int : (g : ℤ) ∣ j_star :=
    Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left j_star.natAbs (n + 2))
  rcases hdvd_int with ⟨p₀, hp₀⟩
  have hmin_le : minDistSucc ξ n ≤ distInt ξ q₀ := minDistSucc_le_distInt ξ hq_pos hq_le
  have hround_le : distInt ξ q₀ ≤ |(q₀ : ℝ) * ξ - (p₀ : ℝ)| :=
    round_le ((q₀ : ℝ) * ξ) p₀
  have hscale : (g : ℝ) * |(q₀ : ℝ) * ξ - (p₀ : ℝ)| = distInt ξ (n + 2) := by
    have hg_nonneg : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
    rw [← abs_of_nonneg hg_nonneg, ← abs_mul]
    unfold distInt
    change |(g : ℝ) * ((q₀ : ℝ) * ξ - (p₀ : ℝ))| = |((n + 2 : ℕ) : ℝ) * ξ - (j_star : ℝ)|
    have hcast_q : (g : ℝ) * (q₀ : ℝ) = ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hgq
    have hcast_p : (g : ℝ) * (p₀ : ℝ) = (j_star : ℝ) := by exact_mod_cast hp₀.symm
    congr 1
    calc
      (g : ℝ) * ((q₀ : ℝ) * ξ - (p₀ : ℝ)) = ((g : ℝ) * (q₀ : ℝ)) * ξ - (g : ℝ) * (p₀ : ℝ) := by
        ring
      _ = ((n + 2 : ℕ) : ℝ) * ξ - (j_star : ℝ) := by rw [hcast_q, hcast_p]
  have hmin_nonneg : 0 ≤ minDistSucc ξ n :=
    (abs_nonneg _).trans (hdist.le)
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : 1 ≤ g)
  have hcontr : minDistSucc ξ n < minDistSucc ξ n :=
    calc
      minDistSucc ξ n = 1 * minDistSucc ξ n := (one_mul _).symm
      _ ≤ (g : ℝ) * minDistSucc ξ n := mul_le_mul_of_nonneg_right hg1 hmin_nonneg
      _ ≤ (g : ℝ) * |(q₀ : ℝ) * ξ - (p₀ : ℝ)| :=
        mul_le_mul_of_nonneg_left (hmin_le.trans hround_le) (by positivity)
      _ = distInt ξ (n + 2) := hscale
      _ < minDistSucc ξ n := hdist
  exact lt_irrefl _ hcontr

/-- At any record-breaking jump `minDistSucc ξ (n + 1) < minDistSucc ξ n`, `Q = n + 1` satisfies
`1 / (2 Q + 1) < minDistSucc ξ n`. -/
theorem minDistSucc_gt_of_record_jump {ξ : ℝ} {n : ℕ}
    (hjump : minDistSucc ξ (n + 1) < minDistSucc ξ n) :
    1 / (2 * ((n + 1 : ℕ) : ℝ) + 1) < minDistSucc ξ n := by
  have hcop : Nat.Coprime (round (((n + 2 : ℕ) : ℝ) * ξ)).natAbs (n + 2) :=
    coprime_of_record_jump hjump
  have hdist : distInt ξ (n + 2) < minDistSucc ξ n := by
    have hmin : min (minDistSucc ξ n) (distInt ξ (n + 2)) < minDistSucc ξ n := hjump
    by_contra hge
    rw [min_eq_left (not_lt.mp hge)] at hmin
    exact lt_irrefl _ hmin
  obtain ⟨k₀, hk1, hk2, hkeq⟩ := exists_attains_minDistSucc ξ n
  set j_star : ℤ := round (((n + 2 : ℕ) : ℝ) * ξ)
  set j₀ : ℤ := round ((k₀ : ℝ) * ξ)
  have hdet_ne : (k₀ : ℤ) * j_star - ((n + 2 : ℕ) : ℤ) * j₀ ≠ 0 := by
    intro hzero
    have heq_int : (k₀ : ℤ) * j_star = ((n + 2 : ℕ) : ℤ) * j₀ := sub_eq_zero.mp hzero
    have heq_nat : k₀ * j_star.natAbs = (n + 2) * j₀.natAbs := by
      have h1 := congr_arg Int.natAbs heq_int
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
      exact h1
    have hdvd : (n + 2) ∣ k₀ * j_star.natAbs := ⟨j₀.natAbs, heq_nat⟩
    have hdvd_k : (n + 2) ∣ k₀ := hcop.symm.dvd_of_dvd_mul_right hdvd
    have hle : n + 2 ≤ k₀ := Nat.le_of_dvd (by omega) hdvd_k
    omega
  have hdet_ge1 : (1 : ℝ) ≤ |((k₀ : ℝ) * (j_star : ℝ) - ((n + 2 : ℕ) : ℝ) * (j₀ : ℝ))| := by
    have hint1 : (1 : ℤ) ≤ |(k₀ : ℤ) * j_star - ((n + 2 : ℕ) : ℤ) * j₀| :=
      Int.one_le_abs hdet_ne
    exact_mod_cast hint1
  have hident :
      (k₀ : ℝ) * (j_star : ℝ) - ((n + 2 : ℕ) : ℝ) * (j₀ : ℝ) =
        ((n + 2 : ℕ) : ℝ) * ((k₀ : ℝ) * ξ - (j₀ : ℝ)) -
          (k₀ : ℝ) * (((n + 2 : ℕ) : ℝ) * ξ - (j_star : ℝ)) := by
    ring
  have htri :
      |((k₀ : ℝ) * (j_star : ℝ) - ((n + 2 : ℕ) : ℝ) * (j₀ : ℝ))| ≤
        ((n + 2 : ℕ) : ℝ) * distInt ξ k₀ + (k₀ : ℝ) * distInt ξ (n + 2) := by
    rw [hident]
    refine (abs_sub _ _).trans ?_
    have hn2_pos : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk0_pos : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg _
    rw [abs_mul, abs_of_nonneg hn2_pos, abs_mul, abs_of_nonneg hk0_pos]
    rfl
  have hk0_pos' : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk0_le' : (k₀ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hk2
  have hmin_nonneg : 0 ≤ minDistSucc ξ n := (abs_nonneg _).trans hdist.le
  have hstrict :
      (1 : ℝ) < (2 * ((n + 1 : ℕ) : ℝ) + 1) * minDistSucc ξ n := by
    have hstep1 :
        ((n + 2 : ℕ) : ℝ) * distInt ξ k₀ + (k₀ : ℝ) * distInt ξ (n + 2) <
          ((n + 2 : ℕ) : ℝ) * minDistSucc ξ n + (k₀ : ℝ) * minDistSucc ξ n := by
      rw [← hkeq]
      linarith [mul_lt_mul_of_pos_left hdist hk0_pos']
    have hstep2 :
        ((n + 2 : ℕ) : ℝ) * minDistSucc ξ n + (k₀ : ℝ) * minDistSucc ξ n ≤
          ((n + 2 : ℕ) : ℝ) * minDistSucc ξ n + ((n + 1 : ℕ) : ℝ) * minDistSucc ξ n := by
      linarith [mul_le_mul_of_nonneg_right hk0_le' hmin_nonneg]
    have hcast : ((n + 2 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) + 1 := by
      push_cast; ring
    calc
      (1 : ℝ) ≤ |((k₀ : ℝ) * (j_star : ℝ) - ((n + 2 : ℕ) : ℝ) * (j₀ : ℝ))| := hdet_ge1
      _ ≤ ((n + 2 : ℕ) : ℝ) * distInt ξ k₀ + (k₀ : ℝ) * distInt ξ (n + 2) := htri
      _ < ((n + 2 : ℕ) : ℝ) * minDistSucc ξ n + (k₀ : ℝ) * minDistSucc ξ n := hstep1
      _ ≤ ((n + 2 : ℕ) : ℝ) * minDistSucc ξ n + ((n + 1 : ℕ) : ℝ) * minDistSucc ξ n := hstep2
      _ = (2 * ((n + 1 : ℕ) : ℝ) + 1) * minDistSucc ξ n := by rw [← add_mul, hcast]
  have hden_pos : (0 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) + 1 := by positivity
  exact (div_lt_iff₀ hden_pos).mpr (by linarith)

/-- Universal linear-form lower bound at a record-breaking jump `Q = n + 1`: for every nonzero
`(m₁, m₂) ∈ ℤ² \ {(0, 0)}` with `|m₂| ≤ n + 1`, `1 / (2 (n + 1) + 1) < |m₁ + ξ m₂|`. -/
theorem abs_int_add_mul_gt_of_record_jump {ξ : ℝ} {n : ℕ}
    (hjump : minDistSucc ξ (n + 1) < minDistSucc ξ n)
    {m₁ m₂ : ℤ} (hne : m₁ ≠ 0 ∨ m₂ ≠ 0) (hm₂ : m₂.natAbs ≤ n + 1) :
    1 / (2 * ((n + 1 : ℕ) : ℝ) + 1) < |(m₁ : ℝ) + ξ * (m₂ : ℝ)| := by
  have hbase := minDistSucc_gt_of_record_jump hjump
  by_cases hm2_zero : m₂ = 0
  · subst hm2_zero
    have hm1_ne : m₁ ≠ 0 := hne.resolve_right (by decide)
    have hm1_ge1 : (1 : ℝ) ≤ |(m₁ : ℝ)| := by
      have : (1 : ℤ) ≤ |m₁| := Int.one_le_abs hm1_ne
      exact_mod_cast this
    have hlt1 : 1 / (2 * ((n + 1 : ℕ) : ℝ) + 1) < (1 : ℝ) := by
      have hden : (1 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) + 1 := by
        have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos n)
        linarith
      exact div_lt_one (by linarith) |>.mpr hden
    simpa using lt_of_lt_of_le hlt1 hm1_ge1
  · let k : ℕ := m₂.natAbs
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hm2_zero)
    have hk2 : k ≤ n + 1 := hm₂
    have hmin_k : minDistSucc ξ n ≤ distInt ξ k := minDistSucc_le_distInt ξ hk1 hk2
    rcases Int.natAbs_eq m₂ with hm2_pos | hm2_neg
    · have hEq : |(m₁ : ℝ) + ξ * (m₂ : ℝ)| = |(k : ℝ) * ξ - ((-m₁ : ℤ) : ℝ)| := by
        have hm2_cast : (m₂ : ℝ) = (k : ℝ) := by
          simpa [k] using congrArg (Int.cast : ℤ → ℝ) hm2_pos
        rw [hm2_cast]; push_cast; congr 1; ring
      rw [hEq]
      exact lt_of_lt_of_le hbase (hmin_k.trans (round_le ((k : ℝ) * ξ) (-m₁)))
    · have hEq : |(m₁ : ℝ) + ξ * (m₂ : ℝ)| = |(k : ℝ) * ξ - (m₁ : ℝ)| := by
        have hm2_cast : (m₂ : ℝ) = -(k : ℝ) := by
          simpa [k] using congrArg (Int.cast : ℤ → ℝ) hm2_neg
        rw [hm2_cast, ← abs_neg]; congr 1; ring
      rw [hEq]
      exact lt_of_lt_of_le hbase (hmin_k.trans (round_le ((k : ℝ) * ξ) m₁))

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
