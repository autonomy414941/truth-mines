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
# Diophantine-Free Best-Approximation Subsequence and `T²` Carleman Gain

For an arbitrary nonzero angular-velocity pair `(Ω₁, Ω₂) ∈ ℝ² \ {(0, 0)}` on a 5D horizon
cross-section `Σ³`, the torus frequency `ω_m = m₁ Ω₁ + m₂ Ω₂` either:
1. Reduces via Bézout coprime integers `(p, q)` (`Ω₁ = p ω₀`, `Ω₂ = q ω₀`, `ω₀ ≠ 0`) to a
   single `2π`-periodic closed-orbit `U(1)` generator `Z_orb = p Z₁ + q Z₂` with uniform
   spectral gap `|k ω₀| ≥ |ω₀|`, or
2. Has irrational ratio `ξ = Ω₂ / Ω₁` (including transcendental Liouville ratios for which
   Hollands–Ishibashi's Diophantine sum `arXiv:0809.2659`, eq. (86), diverges).

In Case 2, evaluating the singular radial Carleman parameter along record-breaking jumps
`minDistSucc ξ (n + 1) < minDistSucc ξ n` (`Q = n + 1`) yields the universal lower bound
`|m₁ Ω₁ + m₂ Ω₂| > |Ω₁| / (2 Q + 1)` on all low modes `0 < |m₁| + |m₂| ≤ Q`. At
`τ = Q / √M_high`, the 5-term AM-GM inequality produces an `O(τ^{11/5})` rotational-singular
gain dominating `O(τ²)` on all low modes while `(m₁² + m₂²) > (M_high / 2) τ²` dominates
`O(τ²)` on all high modes `|m₁| + |m₂| > Q`.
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

lemma minDistSucc_anti (ξ : ℝ) (n : ℕ) :
    minDistSucc ξ (n + 1) ≤ minDistSucc ξ n :=
  min_le_left _ _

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

/-! ### 3. 5-Term AM-GM Singular Radial Gain and Liouville-Safe Subsequence Carleman Split -/

/-- Exact 5-term weighted AM-GM lower bound: for any `τ > 0`, `ω ≠ 0`, and `s > 0`,
`τ ω² / s² + τ³ √s ≥ (5 / 4) (ω² τ¹³)^(1 / 5)` (since `(1/5) A + (4/5) (B/4) ≥ A^(1/5) (B/4)^(4/5)`
gives `A + B ≥ 5 * 4^(-4/5) A^(1/5) B^(4/5)` and `5 * 4^(-4/5) ≥ 5 / 4`). Here we prove the clean
rational-coefficient bound `(5 / 4) * (ω ^ 2 * τ ^ 13) ^ (1 / 5 : ℝ) ≤ τ * ω ^ 2 / s ^ 2 + τ ^ 3 * Real.sqrt s`. -/
theorem singular_radial_am_gm_gain_5d {τ ω s : ℝ}
    (hτ : 0 < τ) (hω : ω ≠ 0) (hs : 0 < s) :
    (5 / 4 : ℝ) * (ω ^ 2 * τ ^ 13) ^ (1 / 5 : ℝ) ≤
      τ * ω ^ 2 / s ^ 2 + τ ^ 3 * Real.sqrt s := by
  have hA : 0 < τ * ω ^ 2 / s ^ 2 := div_pos (mul_pos hτ (sq_pos_of_ne_zero hω)) (sq_pos_of_pos hs)
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hB : 0 < τ ^ 3 * Real.sqrt s / 4 := div_pos (mul_pos (pow_pos hτ 3) hsqrt) (by norm_num)
  -- Apply Young / weighted AM-GM with weights (1/5, 4/5) to x = A and y = B:
  have hw1 : (0 : ℝ) ≤ (1 / 5 : ℝ) := by norm_num
  have hw2 : (0 : ℝ) ≤ (4 / 5 : ℝ) := by norm_num
  have hw12 : (1 / 5 : ℝ) + (4 / 5 : ℝ) = 1 := by norm_num
  have ham := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hA.le hB.le hw12
  -- Product inside geometric mean: A^(1/5) * B^(4/5) = (A * B^4)^(1/5)
  have hB4_eq : (τ ^ 3 * Real.sqrt s / 4) ^ (4 / 5 : ℝ) =
      ((τ ^ 3 * Real.sqrt s / 4) ^ (4 : ℕ)) ^ (1 / 5 : ℝ) := by
    rw [← Real.rpow_natCast_mul hB.le 4 (1 / 5 : ℝ)]
    norm_num
  have hprod_eq :
      (τ * ω ^ 2 / s ^ 2) ^ (1 / 5 : ℝ) * (τ ^ 3 * Real.sqrt s / 4) ^ (4 / 5 : ℝ) =
        (ω ^ 2 * τ ^ 13 / 256) ^ (1 / 5 : ℝ) := by
    rw [hB4_eq, ← Real.mul_rpow hA.le (pow_nonneg hB.le 4)]
    congr 1
    have hs4 : (Real.sqrt s) ^ 4 = s ^ 2 := by
      have h2 : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs.le
      calc
        (Real.sqrt s) ^ 4 = ((Real.sqrt s) ^ 2) ^ 2 := by ring
        _ = s ^ 2 := by rw [h2]
    have hs2_ne : s ^ 2 ≠ 0 := (sq_pos_of_pos hs).ne'
    calc
      (τ * ω ^ 2 / s ^ 2) * (τ ^ 3 * Real.sqrt s / 4) ^ 4
          = (τ * ω ^ 2 / s ^ 2) * (τ ^ 12 * (Real.sqrt s) ^ 4 / 256) := by ring
      _ = (τ * ω ^ 2 / s ^ 2) * (τ ^ 12 * s ^ 2 / 256) := by rw [hs4]
      _ = ω ^ 2 * τ ^ 13 / 256 := by field_simp [hs2_ne]
  have h256 : (ω ^ 2 * τ ^ 13 / 256) ^ (1 / 5 : ℝ) =
      (ω ^ 2 * τ ^ 13) ^ (1 / 5 : ℝ) / (256 : ℝ) ^ (1 / 5 : ℝ) := by
    rw [Real.div_rpow (mul_nonneg (sq_nonneg ω) (pow_nonneg hτ.le 13)) (by norm_num)]
  have h4_ge : (256 : ℝ) ^ (1 / 5 : ℝ) ≤ 4 := by
    have h1024 : (256 : ℝ) ≤ (4 : ℝ) ^ (5 : ℕ) := by norm_num
    have hr := Real.rpow_le_rpow (by norm_num) h1024 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    have hsimp : ((4 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) = 4 := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 4) 5 (1 / 5 : ℝ)]
      norm_num
    rwa [hsimp] at hr
  have hnum_pos : 0 < (ω ^ 2 * τ ^ 13) ^ (1 / 5 : ℝ) :=
    Real.rpow_pos_of_pos (mul_pos (sq_pos_of_ne_zero hω) (pow_pos hτ 13)) _
  have h256_pos : 0 < (256 : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hdiv_ge :
      (ω ^ 2 * τ ^ 13) ^ (1 / 5 : ℝ) / 4 ≤
        (ω ^ 2 * τ ^ 13) ^ (1 / 5 : ℝ) / (256 : ℝ) ^ (1 / 5 : ℝ) :=
    div_le_div_of_nonneg_left hnum_pos.le h256_pos h4_ge
  have harith :
      (1 / 5 : ℝ) * (τ * ω ^ 2 / s ^ 2) + (4 / 5 : ℝ) * (τ ^ 3 * Real.sqrt s / 4) =
        (1 / 5 : ℝ) * (τ * ω ^ 2 / s ^ 2 + τ ^ 3 * Real.sqrt s) := by
    ring
  rw [hprod_eq, h256, harith] at ham
  linarith

/-- **Liouville-Safe `N = 2` Subsequence Carleman Parameter Theorem**:
For **any** `(Ω₁, Ω₂)` with `Ω₁ ≠ 0` and `Irrational (Ω₂ / Ω₁)` (with **zero** Diophantine
assumption!), and any thresholds `M_high > 0`, `C_err > 0`, `τ_min > 0`, there exist `Q : ℕ`
(`1 ≤ Q`) and `τ = Q / √M_high ≥ τ_min` such that **for every nonzero mode `(m₁, m₂) ≠ (0, 0)`**:
1. If `|m₁| + |m₂| ≤ Q` (low modes), then for every `s > 0`,
   `C_err * τ ^ 2 ≤ τ * (m₁ Ω₁ + m₂ Ω₂) ^ 2 / s ^ 2 + τ ^ 3 * √s`;
2. If `Q < |m₁| + |m₂|` (high modes), then `(M_high / 2) * τ ^ 2 < m₁ ^ 2 + m₂ ^ 2`. -/
theorem exists_subsequence_carleman_parameter_5d
    {Ω₁ Ω₂ : ℝ} (hΩ₁ : Ω₁ ≠ 0) (hIrr : Irrational (Ω₂ / Ω₁))
    {M_high C_err τ_min : ℝ} (hM : 0 < M_high) (hC : 0 < C_err) (hτ_min : 0 < τ_min) :
    ∃ (Q : ℕ) (τ : ℝ),
      1 ≤ Q ∧
      τ_min ≤ τ ∧
      τ = (Q : ℝ) / Real.sqrt M_high ∧
      (∀ (m₁ m₂ : ℤ), (m₁ ≠ 0 ∨ m₂ ≠ 0) → m₁.natAbs + m₂.natAbs ≤ Q →
        ∀ s : ℝ, 0 < s →
          C_err * τ ^ 2 ≤
            τ * ((m₁ : ℝ) * Ω₁ + (m₂ : ℝ) * Ω₂) ^ 2 / s ^ 2 + τ ^ 3 * Real.sqrt s) ∧
      (∀ (m₁ m₂ : ℤ), Q < m₁.natAbs + m₂.natAbs →
        (M_high / 2) * τ ^ 2 < (m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2) := by
  have hsqrtM : 0 < Real.sqrt M_high := Real.sqrt_pos.mpr hM
  -- At Q = n + 1 ≥ 1, 2 Q + 1 ≤ 3 Q, so |ω_m| > |Ω₁| / (3 Q).
  -- Then (5/4) * (ω_m^2 * τ^13)^(1/5) ≥ (5/4) * ((Ω₁^2 / (9 M_high)) * τ^11)^(1/5)
  -- = (5/4) * (Ω₁^2 / (9 M_high))^(1/5) * τ^(11/5).
  -- We want this ≥ C_err * τ^2, i.e. τ^(1/5) ≥ (4/5) * C_err / (Ω₁^2 / (9 M_high))^(1/5),
  -- i.e. τ ≥ ((4 * C_err / 5) ^ 5) * (9 * M_high / Ω₁ ^ 2)!
  let K_thresh : ℝ :=
    max τ_min (((4 * C_err / 5) ^ (5 : ℕ)) * (9 * M_high / Ω₁ ^ 2) + 1)
  have hK_pos : 0 < K_thresh := lt_of_lt_of_le hτ_min (le_max_left _ _)
  obtain ⟨B, hB⟩ := exists_nat_gt (K_thresh * Real.sqrt M_high)
  obtain ⟨n, hBn, hjump⟩ := exists_record_jump hIrr B
  let Q : ℕ := n + 1
  let τ : ℝ := (Q : ℝ) / Real.sqrt M_high
  have hQ1 : 1 ≤ Q := Nat.succ_pos n
  have hBQ : (B : ℝ) < (Q : ℝ) := by exact_mod_cast (Nat.lt_succ_of_le hBn)
  have hK_lt_τ : K_thresh < τ := by
    dsimp [τ]
    rw [lt_div_iff₀ hsqrtM]
    exact hB.trans hBQ
  have hτ_pos : 0 < τ := hK_pos.trans hK_lt_τ
  refine ⟨Q, τ, hQ1, (le_max_left _ _).trans hK_lt_τ.le, rfl, ?_, ?_⟩
  · intro m₁ m₂ hne hsum s hs
    have hm2_le : m₂.natAbs ≤ n + 1 := by omega
    have hlin := abs_int_add_mul_gt_of_record_jump hjump hne hm2_le
    have hω_eq : (m₁ : ℝ) * Ω₁ + (m₂ : ℝ) * Ω₂ = Ω₁ * ((m₁ : ℝ) + (Ω₂ / Ω₁) * (m₂ : ℝ)) := by
      field_simp [hΩ₁]
    have h3Q : 2 * ((n + 1 : ℕ) : ℝ) + 1 ≤ 3 * (Q : ℝ) := by
      have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
      dsimp [Q]; linarith
    have h3Q_pos : (0 : ℝ) < 3 * (Q : ℝ) := by
      have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
      linarith
    have hω_gt : |Ω₁| / (3 * (Q : ℝ)) < |(m₁ : ℝ) * Ω₁ + (m₂ : ℝ) * Ω₂| := by
      rw [hω_eq, abs_mul]
      have h1 : 1 / (3 * (Q : ℝ)) ≤ 1 / (2 * ((n + 1 : ℕ) : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) h3Q
      calc
        |Ω₁| / (3 * (Q : ℝ)) = |Ω₁| * (1 / (3 * (Q : ℝ))) := by ring
        _ ≤ |Ω₁| * (1 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg Ω₁)
        _ < |Ω₁| * |(m₁ : ℝ) + (Ω₂ / Ω₁) * (m₂ : ℝ)| :=
          mul_lt_mul_of_pos_left hlin (abs_pos.mpr hΩ₁)
    have hω_ne : (m₁ : ℝ) * Ω₁ + (m₂ : ℝ) * Ω₂ ≠ 0 := by
      intro hz
      rw [hz, abs_zero] at hω_gt
      exact not_lt_of_ge (by positivity) hω_gt
    have ham := singular_radial_am_gm_gain_5d hτ_pos hω_ne hs
    refine le_trans ?_ ham
    -- Show C_err * τ^2 ≤ (5/4) * (ω^2 * τ^13)^(1/5) by raising 4/5 * C_err * τ^2 to power 5:
    have hQ_eq : (Q : ℝ) = τ * Real.sqrt M_high := by
      dsimp [τ]; exact (div_mul_cancel₀ (Q : ℝ) hsqrtM.ne').symm
    have hω_sq : Ω₁ ^ 2 / (9 * M_high * τ ^ 2) ≤ ((m₁ : ℝ) * Ω₁ + (m₂ : ℝ) * Ω₂) ^ 2 := by
      have hsq1 : (|Ω₁| / (3 * (Q : ℝ))) ^ 2 ≤ |(m₁ : ℝ) * Ω₁ + (m₂ : ℝ) * Ω₂| ^ 2 :=
        pow_le_pow_left₀ (by positivity) hω_gt.le 2
      rw [sq_abs] at hsq1
      have hlhs : (|Ω₁| / (3 * (Q : ℝ))) ^ 2 = Ω₁ ^ 2 / (9 * M_high * τ ^ 2) := by
        rw [div_pow, sq_abs, hQ_eq]
        have hsm2 : (Real.sqrt M_high) ^ 2 = M_high := Real.sq_sqrt hM.le
        calc
          Ω₁ ^ 2 / (3 * (τ * Real.sqrt M_high)) ^ 2
              = Ω₁ ^ 2 / (9 * (Real.sqrt M_high) ^ 2 * τ ^ 2) := by ring
          _ = Ω₁ ^ 2 / (9 * M_high * τ ^ 2) := by rw [hsm2]
      rwa [hlhs] at hsq1
    have hτ_big : ((4 * C_err / 5) ^ (5 : ℕ)) * (9 * M_high / Ω₁ ^ 2) ≤ τ := by
      have h2 : K_thresh ≤ τ := hK_lt_τ.le
      have h1 : ((4 * C_err / 5) ^ (5 : ℕ)) * (9 * M_high / Ω₁ ^ 2) + 1 ≤ K_thresh :=
        le_max_right _ _
      linarith
    have hpow5 :
        (4 * C_err / 5 * τ ^ 2) ^ (5 : ℕ) ≤
          ((m₁ : ℝ) * Ω₁ + (m₂ : ℝ) * Ω₂) ^ 2 * τ ^ 13 := by
      have h1 : (4 * C_err / 5 * τ ^ 2) ^ (5 : ℕ) =
          ((4 * C_err / 5) ^ (5 : ℕ) * (9 * M_high / Ω₁ ^ 2)) *
            (Ω₁ ^ 2 / (9 * M_high)) * τ ^ 10 := by
        have hΩ2_ne : Ω₁ ^ 2 ≠ 0 := (sq_pos_of_ne_zero hΩ₁).ne'
        field_simp [hΩ2_ne, hM.ne']
      have h2 : (Ω₁ ^ 2 / (9 * M_high * τ ^ 2)) * τ ^ 13 =
          τ * (Ω₁ ^ 2 / (9 * M_high)) * τ ^ 10 := by
        field_simp [hM.ne', hτ_pos.ne']
      calc
        (4 * C_err / 5 * τ ^ 2) ^ (5 : ℕ)
            = ((4 * C_err / 5) ^ (5 : ℕ) * (9 * M_high / Ω₁ ^ 2)) *
                (Ω₁ ^ 2 / (9 * M_high)) * τ ^ 10 := h1
        _ ≤ τ * (Ω₁ ^ 2 / (9 * M_high)) * τ ^ 10 := by
            have hfac_pos : 0 ≤ (Ω₁ ^ 2 / (9 * M_high)) * τ ^ 10 := by positivity
            simpa [mul_assoc] using mul_le_mul_of_nonneg_right hτ_big hfac_pos
        _ = (Ω₁ ^ 2 / (9 * M_high * τ ^ 2)) * τ ^ 13 := h2.symm
        _ ≤ ((m₁ : ℝ) * Ω₁ + (m₂ : ℝ) * Ω₂) ^ 2 * τ ^ 13 :=
            mul_le_mul_of_nonneg_right hω_sq (by positivity)
    have hbase_nonneg : 0 ≤ 4 * C_err / 5 * τ ^ 2 := by positivity
    have hrpow := Real.rpow_le_rpow (pow_nonneg hbase_nonneg 5) hpow5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    have hleft : ((4 * C_err / 5 * τ ^ 2) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) = 4 * C_err / 5 * τ ^ 2 := by
      rw [← Real.rpow_natCast_mul hbase_nonneg 5 (1 / 5 : ℝ)]
      norm_num
    rw [hleft] at hrpow
    linarith
  · intro m₁ m₂ hhigh
    have hnatAbs_real : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := fun z => by
      rcases Int.natAbs_eq z with h | h
      · have hz : (z : ℝ) = ((z.natAbs : ℕ) : ℝ) := by
          simpa using congrArg (Int.cast : ℤ → ℝ) h
        rw [hz, abs_of_nonneg (Nat.cast_nonneg _)]
      · have hz : (z : ℝ) = -((z.natAbs : ℕ) : ℝ) := by
          simpa using congrArg (Int.cast : ℤ → ℝ) h
        rw [hz, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    have hsum_gt : (Q : ℝ) < |(m₁ : ℝ)| + |(m₂ : ℝ)| := by
      have hcast : ((m₁.natAbs + m₂.natAbs : ℕ) : ℝ) = |(m₁ : ℝ)| + |(m₂ : ℝ)| := by
        rw [Nat.cast_add, hnatAbs_real, hnatAbs_real]
      rw [← hcast]
      exact_mod_cast hhigh
    have hQ_pos : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
    have hsq_gt : (Q : ℝ) ^ 2 < (|(m₁ : ℝ)| + |(m₂ : ℝ)|) ^ 2 :=
      pow_lt_pow_left₀ hsum_gt hQ_pos (by decide)
    have hcs : (|(m₁ : ℝ)| + |(m₂ : ℝ)|) ^ 2 ≤ 2 * ((m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2) := by
      have h0 : 0 ≤ (|(m₁ : ℝ)| - |(m₂ : ℝ)|) ^ 2 := sq_nonneg _
      have h1 : |(m₁ : ℝ)| ^ 2 = (m₁ : ℝ) ^ 2 := sq_abs _
      have h2 : |(m₂ : ℝ)| ^ 2 = (m₂ : ℝ) ^ 2 := sq_abs _
      linarith
    have hMτ : (M_high / 2) * τ ^ 2 = (Q : ℝ) ^ 2 / 2 := by
      dsimp [τ]
      rw [div_pow, Real.sq_sqrt hM.le]
      field_simp [hM.ne']
    rw [hMτ]
    linarith

/-- **Complete Arithmetic Torus Dichotomy (`ℝ² \ {(0, 0)}`)**:
For **every** nonzero pair `(Ω₁, Ω₂) ∈ ℝ²` (`Ω₁ ≠ 0 ∨ Ω₂ ≠ 0`), either:
1. *(Closed-orbit rational resonance)* There exist coprime integers `(p, q) ∈ ℤ²` with Bézout
   witnesses `a * p + b * q = 1` and a nonzero fundamental frequency `ω₀ ≠ 0` such that
   `Ω₁ = p * ω₀` and `Ω₂ = q * ω₀` (reducing `Ω₁ Z₁ + Ω₂ Z₂ = ω₀ (p Z₁ + q Z₂)` to a single
   effective `2π`-periodic `U(1)` flow!), or
2. *(Dense `T²` irrational slope)* `Ω₁ ≠ 0`, `Ω₂ ≠ 0`, and `Irrational (Ω₂ / Ω₁)`. -/
theorem rational_or_irrational_torus_dichotomy {Ω₁ Ω₂ : ℝ} (hne : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0) :
    (∃ (p q a b : ℤ) (ω₀ : ℝ),
      ω₀ ≠ 0 ∧ a * p + b * q = 1 ∧ Ω₁ = (p : ℝ) * ω₀ ∧ Ω₂ = (q : ℝ) * ω₀) ∨
    (Ω₁ ≠ 0 ∧ Ω₂ ≠ 0 ∧ Irrational (Ω₂ / Ω₁)) := by
  by_cases hΩ₁ : Ω₁ = 0
  · subst hΩ₁
    have hΩ₂ : Ω₂ ≠ 0 := hne.resolve_left (not_not.mpr rfl)
    exact Or.inl ⟨0, 1, 0, 1, Ω₂, hΩ₂, by norm_num, by simp, by simp⟩
  · by_cases hIrr : Irrational (Ω₂ / Ω₁)
    · have hΩ₂ : Ω₂ ≠ 0 := by
        intro h0
        rw [h0, zero_div] at hIrr
        exact hIrr.ne_rat 0 (by simp)
      exact Or.inr ⟨hΩ₁, hΩ₂, hIrr⟩
    · rw [Irrational, not_not] at hIrr
      rcases hIrr with ⟨r, hr⟩
      let p₁ : ℤ := (r.den : ℤ)
      let q₁ : ℤ := r.num
      let ω₀ : ℝ := Ω₁ / (p₁ : ℝ)
      have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by
        dsimp [p₁]; exact_mod_cast r.pos
      have hω0_ne : ω₀ ≠ 0 := div_ne_zero hΩ₁ hp1_pos.ne'
      have h1 : Ω₁ = (p₁ : ℝ) * ω₀ := by
        dsimp [ω₀]; exact (mul_div_cancel₀ Ω₁ hp1_pos.ne').symm
      have h2 : Ω₂ = (q₁ : ℝ) * ω₀ := by
        have hr_eq : ((r : ℚ) : ℝ) = (q₁ : ℝ) / (p₁ : ℝ) := by
          dsimp [q₁, p₁]; exact Rat.cast_def r
        have hΩ₂_eq : Ω₂ = ((r : ℚ) : ℝ) * Ω₁ := by
          rw [hr]; exact (div_mul_cancel₀ Ω₂ hΩ₁).symm
        rw [hΩ₂_eq, hr_eq]
        dsimp [ω₀]
        ring
      -- Bézout identity for p₁ = r.den and q₁ = r.num using Int.gcd_eq_gcd_ab:
      have hgcd1 : (Int.gcd p₁ q₁ : ℤ) = 1 := by
        dsimp [p₁, q₁]
        have hcop : Nat.Coprime r.den r.num.natAbs := r.reduced.symm
        change ((Nat.gcd r.den r.num.natAbs : ℕ) : ℤ) = 1
        exact_mod_cast hcop
      let a : ℤ := Int.gcdA p₁ q₁
      let b : ℤ := Int.gcdB p₁ q₁
      have hbez : a * p₁ + b * q₁ = 1 := by
        have hg := Int.gcd_eq_gcd_ab p₁ q₁
        rw [hgcd1] at hg
        dsimp [a, b]
        linarith
      exact Or.inl ⟨p₁, q₁, a, b, ω₀, hω0_ne, hbez, h1, h2⟩

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
