import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Data.ZMod.Basic

/-!
# Von Staudt–Clausen `p`-Integrality, Mod-`p` Bernoulli Irregular Indices, Admissible Exponents, and the Raabe Binomial Identity

For an odd prime `p ≥ 7`, Chatchawan Panraksa (*Bernoulli numbers and the integer group
determinants of `C_p × C_p`*, `arXiv:2610.15262v2`, November 2026) proved that the least
positive integer `e = e(p)` for which `p^e ℤ ⊆ S(C_p × C_p)` satisfies
`e(p) = p + 3 + 2 r^u ≤ p + 3 + 2 r_p` (with equality `r^u = r_p` under Vandiver's conjecture
`p ∤ h_p^+`), where `r_p = r(I_p)` is the least admissible exponent for the set
`I_p = {1 ≤ i ≤ (p - 3)/2 : p ∣ num(B_{2i})}` of Bernoulli irregular indices, and established
in Lemma 4.9 the threshold bound `r_p ≤ R_0 = ⌈3k/2⌉` (`k = ⌊(p - 3)/4⌋`), `p + 3 + 2 R_0 ≤ ⌊7(p + 1)/4⌋`,
and the simplified uniform bound `e(p) ≤ ⌊7(p + 1)/4⌋` (Theorem A(c), Eq. (1.2)).

This module establishes the Bernoulli-number foundation used in `RaabePolynomialAndUniformBounds.lean`
to combine the classical Bernoulli falling-factorial polynomial
`W_one(z) = ∑_{j=0}^{2k} (B_j / j!) (z)_j` with the Raabe doubled polynomial
`W_two(z) = ∑_{j=0}^{2k} (2^j B_j / j!) (z)_j` via `P_raabe(z) = 2^{2k} W_one(z) - W_two(z)`.
Because both the `j = 2k` term (by `2^{2k} - 2^{2k} = 0`) and the `j = 2k - 1` term (since
`2k - 1 ≥ 3` is odd for `p ≥ 11`, so `B_{2k - 1} = 0`) vanish identically while
`P_raabe(1) = 2^{2k - 1} ≠ 0 (mod p)`, the degree drops by two (`deg P_raabe ≤ 2k - 2`), yielding
in `RaabePolynomialAndUniformBounds.lean`:

1. **Coupled Raabe degree-drop refinement of Panraksa's Lemma 4.9 threshold
   (`bernoulli_admissible_threshold_le_raabe`, `raabe_strictly_beats_panraksa_lemma_on_odd_quarter`)**:
   For every prime `p ≥ 11`, `r_p ≤ (3 * k - s) / 2`, where `s = |(I_p ∩ {1, ..., k})|` (satisfying
   the auxiliary bound `s ≤ k - 2`, `lower_quarter_irregular_card_le`, also immediate from
   `B_2 = 1/6, B_4 = -1/30`). This one-step degree-drop tightening of Lemma 4.9 improves
   `R_0 = ⌈3k/2⌉` by at least `1` whenever `k` is odd (`p ≡ 1, 7 (mod 8)`, `p ≥ 17`, lowering
   `p + 3 + 2 R_0` by at least `2`) or `s ≥ 1`.
2. **Resulting full-tail exponent bounds (`full_tail_exponent_le_coupled_raabe`,
   `full_tail_exponent_strict_improvement_all_primes`)**:
   For every prime `p ≥ 11` and every `I_unit ⊆ I_p`,
   `p + 3 + 2 * admissibleThreshold p I_unit ≤ p + 3 + 2 * ((3 * k - s) / 2) ≤ (7 * p + 3) / 4 - s`
   (where `p + 3 + 2 * ((3 * k - s) / 2)` lowers `p + 3 + 2 R_0` by at least `2` across all
   `p ≡ 1, 7 (mod 8)`, `p ≥ 17` or `s ≥ 1`, and `(7 * p + 3) / 4 - s` lies below simplified
   Eq. (1.2) `(7 * (p + 1)) / 4`).
-/

namespace TruthMines.VandiverBernoulliGroupDeterminants

open Nat Finset PowerSeries

/-! ## Von Staudt–Clausen `p`-integrality below `p - 1` and mod-`p` Bernoulli residues -/

private theorem dvd_bernoulli_even_den_prod_filter (m : ℕ) :
    ( _root_.bernoulli (2 * m) ).den ∣
      ∏ q ∈ (Finset.range (2 * m + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * m), q := by
  let S := (Finset.range (2 * m + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * m)
  let P : ℕ := ∏ q ∈ S, q
  let S_sum : ℕ := ∑ q ∈ S, (P / q)
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen m
  have hsum_int :
      (P : ℚ) * (∑ q ∈ S, (1 : ℚ) / (q : ℚ)) = (S_sum : ℚ) := by
    dsimp only [S_sum]
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq_prime : q.Prime := (Finset.mem_filter.mp hq).2.1
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
    have hq_dvd : q ∣ P := Finset.dvd_prod_of_mem _ hq
    have hmul : (P / q) * q = P := Nat.div_mul_cancel hq_dvd
    have hmul_q : ((P / q : ℕ) : ℚ) * (q : ℚ) = (P : ℚ) := by exact_mod_cast hmul
    rw [mul_one_div, eq_comm]
    exact (eq_div_iff hq_ne).mpr hmul_q
  have hber_int :
      (P : ℚ) * _root_.bernoulli (2 * m) =
        ((z * (P : ℤ) - (S_sum : ℤ) : ℤ) : ℚ) := by
    have hz' : _root_.bernoulli (2 * m) = (z : ℚ) - ∑ q ∈ S, (1 : ℚ) / (q : ℚ) := by
      linarith
    rw [hz', mul_sub, hsum_int]
    push_cast
    ring
  let N : ℤ := z * (P : ℤ) - (S_sum : ℤ)
  have hrat := (_root_.bernoulli (2 * m)).num_div_den
  have hden_ne : ((_root_.bernoulli (2 * m)).den : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (_root_.bernoulli (2 * m)).pos.ne'
  have hcross_q :
      (P : ℚ) * ((_root_.bernoulli (2 * m)).num : ℚ) =
        (N : ℚ) * ((_root_.bernoulli (2 * m)).den : ℚ) := by
    have h1 : (P : ℚ) * (((_root_.bernoulli (2 * m)).num : ℚ) /
        ((_root_.bernoulli (2 * m)).den : ℚ)) = (N : ℚ) := by
      rw [hrat]; exact hber_int
    rw [← mul_div_assoc] at h1
    exact (div_eq_iff hden_ne).mp h1
  have hcross_z :
      (P : ℤ) * (_root_.bernoulli (2 * m)).num =
        N * ((_root_.bernoulli (2 * m)).den : ℤ) := by
    exact_mod_cast hcross_q
  have hdvd_abs :
      (_root_.bernoulli (2 * m)).den ∣ (P * (_root_.bernoulli (2 * m)).num.natAbs) := by
    have hdvd_z : ((_root_.bernoulli (2 * m)).den : ℤ) ∣
        (P : ℤ) * (_root_.bernoulli (2 * m)).num := ⟨N, by linarith⟩
    have hdvd_nat := Int.natAbs_dvd_natAbs.mpr hdvd_z
    simpa [Int.natAbs_mul] using hdvd_nat
  exact ((_root_.bernoulli (2 * m)).reduced.symm).dvd_of_dvd_mul_right hdvd_abs

/-- By von Staudt–Clausen, for every odd prime `p` and every index `j < p - 1`, `p` does not
divide the denominator of the `j`-th Bernoulli number `B_j`. -/
theorem not_dvd_bernoulli_den_of_lt {p j : ℕ} (hp : p.Prime) (hp_odd : 3 ≤ p)
    (hj : j < p - 1) : ¬ p ∣ (_root_.bernoulli j).den := by
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | hodd
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hp.not_dvd_one]
    · intro hdvd
      rw [show m + m = 2 * m by omega] at hdvd hj
      have hdvd_prod := dvd_trans hdvd (dvd_bernoulli_even_den_prod_filter (m := m))
      rw [Prime.dvd_finsetProd_iff hp.prime] at hdvd_prod
      obtain ⟨q, hq_mem, hpq⟩ := hdvd_prod
      have hq_dvd : (q - 1) ∣ (2 * m) := (Finset.mem_filter.mp hq_mem).2.2
      have hq_le : q - 1 ≤ 2 * m := Nat.le_of_dvd (by omega) hq_dvd
      have hp_le_q : p ≤ q := Nat.le_of_dvd (Finset.mem_filter.mp hq_mem).2.1.pos hpq
      omega
  · rcases eq_or_ne j 1 with rfl | hj_ne
    · rw [_root_.bernoulli_one]
      have hden : ((-1 / 2 : ℚ)).den = 2 := by norm_num
      rw [hden]
      intro hdvd
      have hle := Nat.le_of_dvd (by decide) hdvd
      omega
    · have hgt : 1 < j := by
        obtain ⟨t, rfl⟩ := hodd
        omega
      rw [bernoulli_eq_zero_of_odd hodd hgt]
      simp [hp.not_dvd_one]

/-- Modulo-`p` residue of `B_j` in `ZMod p`. -/
def bernoulliMod (p j : ℕ) : ZMod p :=
  ((_root_.bernoulli j).num : ZMod p) * ((_root_.bernoulli j).den : ZMod p)⁻¹

/-- Canonical ring map from `p`-local rationals (`p ∤ q.den`) to `ZMod p`. -/
def ratMod (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * (q.den : ZMod p)⁻¹

theorem ratMod_bernoulli (p j : ℕ) :
    ratMod p (_root_.bernoulli j) = bernoulliMod p j := rfl

theorem ratMod_intCast (p : ℕ) (z : ℤ) :
    ratMod p (z : ℚ) = (z : ZMod p) := by
  simp [ratMod]

theorem ratMod_natCast (p n : ℕ) :
    ratMod p (n : ℚ) = (n : ZMod p) := by
  simp [ratMod]

theorem ratMod_add {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) :
    ratMod p (a + b) = ratMod p a + ratMod p b := by
  have had : (a.den : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hbd : (b.den : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hab_not_dvd : ¬ p ∣ (a + b).den := by
    intro hdvd
    have hmul := dvd_trans hdvd (Rat.add_den_dvd a b)
    rcases (Fact.out : p.Prime).dvd_mul.mp hmul with h1 | h2
    · exact ha h1
    · exact hb h2
  have habd : ((a + b).den : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hq : ((a + b).num : ℚ) / ((a + b).den : ℚ) =
      (a.num : ℚ) / (a.den : ℚ) + (b.num : ℚ) / (b.den : ℚ) := by
    rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
  have had_q : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.pos.ne'
  have hbd_q : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.pos.ne'
  have habd_q : ((a + b).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a + b).pos.ne'
  have hcross_q :
      ((a + b).num : ℚ) * (a.den : ℚ) * (b.den : ℚ) =
        ((a.num : ℚ) * (b.den : ℚ) + (b.num : ℚ) * (a.den : ℚ)) * ((a + b).den : ℚ) := by
    have h1 := congrArg (fun x : ℚ => x * ((a + b).den : ℚ) * (a.den : ℚ) * (b.den : ℚ)) hq
    field_simp at h1 ⊢
    linarith
  have hcross_z :
      (a + b).num * (a.den : ℤ) * (b.den : ℤ) =
        (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)) * ((a + b).den : ℤ) := by
    exact_mod_cast hcross_q
  have hcross_mod :
      ((a + b).num : ZMod p) * (a.den : ZMod p) * (b.den : ZMod p) =
        ((a.num : ZMod p) * (b.den : ZMod p) + (b.num : ZMod p) * (a.den : ZMod p)) *
          ((a + b).den : ZMod p) := by
    have h := congrArg (Int.cast : ℤ → ZMod p) hcross_z
    push_cast at h
    exact h
  unfold ratMod
  apply mul_right_cancel₀ habd
  apply mul_right_cancel₀ had
  apply mul_right_cancel₀ hbd
  calc
    ((a + b).num : ZMod p) * ((a + b).den : ZMod p)⁻¹ * ((a + b).den : ZMod p) *
        (a.den : ZMod p) * (b.den : ZMod p)
      = ((a + b).num : ZMod p) * (a.den : ZMod p) * (b.den : ZMod p) := by
        rw [inv_mul_cancel_right₀ habd]
    _ = ((a.num : ZMod p) * (b.den : ZMod p) + (b.num : ZMod p) * (a.den : ZMod p)) *
          ((a + b).den : ZMod p) := hcross_mod
    _ = ((a.num : ZMod p) * (a.den : ZMod p)⁻¹ + (b.num : ZMod p) * (b.den : ZMod p)⁻¹) *
          ((a + b).den : ZMod p) * (a.den : ZMod p) * (b.den : ZMod p) := by
        have ha_inv : (a.num : ZMod p) * (a.den : ZMod p)⁻¹ * (a.den : ZMod p) =
            (a.num : ZMod p) := inv_mul_cancel_right₀ had _
        have hb_inv : (b.num : ZMod p) * (b.den : ZMod p)⁻¹ * (b.den : ZMod p) =
            (b.num : ZMod p) := inv_mul_cancel_right₀ hbd _
        calc
          ((a.num : ZMod p) * (b.den : ZMod p) + (b.num : ZMod p) * (a.den : ZMod p)) *
              ((a + b).den : ZMod p)
            = ((a.num : ZMod p) * (a.den : ZMod p)⁻¹ * (a.den : ZMod p) * (b.den : ZMod p) +
                (b.num : ZMod p) * (b.den : ZMod p)⁻¹ * (b.den : ZMod p) * (a.den : ZMod p)) *
              ((a + b).den : ZMod p) := by rw [ha_inv, hb_inv]
          _ = ((a.num : ZMod p) * (a.den : ZMod p)⁻¹ + (b.num : ZMod p) * (b.den : ZMod p)⁻¹) *
              ((a + b).den : ZMod p) * (a.den : ZMod p) * (b.den : ZMod p) := by ring

theorem ratMod_mul {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) :
    ratMod p (a * b) = ratMod p a * ratMod p b := by
  have had : (a.den : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hbd : (b.den : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hab_not_dvd : ¬ p ∣ (a * b).den := by
    intro hdvd
    have hmul := dvd_trans hdvd (Rat.mul_den_dvd a b)
    rcases (Fact.out : p.Prime).dvd_mul.mp hmul with h1 | h2
    · exact ha h1
    · exact hb h2
  have habd : ((a * b).den : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hq : ((a * b).num : ℚ) / ((a * b).den : ℚ) =
      ((a.num : ℚ) / (a.den : ℚ)) * ((b.num : ℚ) / (b.den : ℚ)) := by
    rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
  have had_q : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.pos.ne'
  have hbd_q : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.pos.ne'
  have habd_q : ((a * b).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a * b).pos.ne'
  have hcross_q :
      ((a * b).num : ℚ) * (a.den : ℚ) * (b.den : ℚ) =
        (a.num : ℚ) * (b.num : ℚ) * ((a * b).den : ℚ) := by
    field_simp at hq ⊢
    linarith
  have hcross_z :
      (a * b).num * (a.den : ℤ) * (b.den : ℤ) =
        a.num * b.num * ((a * b).den : ℤ) := by
    exact_mod_cast hcross_q
  have hcross_mod :
      ((a * b).num : ZMod p) * (a.den : ZMod p) * (b.den : ZMod p) =
        (a.num : ZMod p) * (b.num : ZMod p) * ((a * b).den : ZMod p) := by
    have h := congrArg (Int.cast : ℤ → ZMod p) hcross_z
    push_cast at h
    exact h
  unfold ratMod
  apply mul_right_cancel₀ habd
  apply mul_right_cancel₀ had
  apply mul_right_cancel₀ hbd
  calc
    ((a * b).num : ZMod p) * ((a * b).den : ZMod p)⁻¹ * ((a * b).den : ZMod p) *
        (a.den : ZMod p) * (b.den : ZMod p)
      = ((a * b).num : ZMod p) * (a.den : ZMod p) * (b.den : ZMod p) := by
        rw [inv_mul_cancel_right₀ habd]
    _ = (a.num : ZMod p) * (b.num : ZMod p) * ((a * b).den : ZMod p) := hcross_mod
    _ = ((a.num : ZMod p) * (a.den : ZMod p)⁻¹ * ((b.num : ZMod p) * (b.den : ZMod p)⁻¹)) *
          ((a * b).den : ZMod p) * (a.den : ZMod p) * (b.den : ZMod p) := by
        have ha_inv : (a.num : ZMod p) * (a.den : ZMod p)⁻¹ * (a.den : ZMod p) =
            (a.num : ZMod p) := inv_mul_cancel_right₀ had _
        have hb_inv : (b.num : ZMod p) * (b.den : ZMod p)⁻¹ * (b.den : ZMod p) =
            (b.num : ZMod p) := inv_mul_cancel_right₀ hbd _
        calc
          (a.num : ZMod p) * (b.num : ZMod p) * ((a * b).den : ZMod p)
            = ((a.num : ZMod p) * (a.den : ZMod p)⁻¹ * (a.den : ZMod p)) *
                ((b.num : ZMod p) * (b.den : ZMod p)⁻¹ * (b.den : ZMod p)) *
              ((a * b).den : ZMod p) := by rw [ha_inv, hb_inv]
          _ = ((a.num : ZMod p) * (a.den : ZMod p)⁻¹ * ((b.num : ZMod p) * (b.den : ZMod p)⁻¹)) *
              ((a * b).den : ZMod p) * (a.den : ZMod p) * (b.den : ZMod p) := by ring

theorem ratMod_sum_not_dvd {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ¬ p ∣ (f i).den) :
    (¬ p ∣ (∑ i ∈ s, f i).den) ∧ ratMod p (∑ i ∈ s, f i) = ∑ i ∈ s, ratMod p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simp [(Fact.out : p.Prime).not_dvd_one]
    · simp [ratMod]
  | @insert a s ha ih =>
    have hfa : ¬ p ∣ (f a).den := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨?_, ?_⟩
    · intro hdvd
      have hmul := dvd_trans hdvd (Rat.add_den_dvd (f a) (∑ i ∈ s, f i))
      rcases (Fact.out : p.Prime).dvd_mul.mp hmul with h1 | h2
      · exact hfa h1
      · exact hfs.1 h2
    · rw [ratMod_add hfa hfs.1, hfs.2]

/-! ## Panraksa's Bernoulli irregular index set and admissible exponents -/

/-- Set of Bernoulli irregular indices `I_p = {1 ≤ i ≤ (p - 3)/2 : p ∣ num(B_{2i})}` for an
odd prime `p`. -/
def bernoulliIrregularIndices (p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ((p - 3) / 2)).filter (fun i => (p : ℤ) ∣ (_root_.bernoulli (2 * i)).num)

theorem mem_bernoulliIrregularIndices_iff {p i : ℕ} :
    i ∈ bernoulliIrregularIndices p ↔
      (1 ≤ i ∧ i ≤ (p - 3) / 2) ∧ (p : ℤ) ∣ (_root_.bernoulli (2 * i)).num := by
  simp [bernoulliIrregularIndices, Finset.mem_Icc]

theorem bernoulliMod_even_eq_zero_iff_mem_irregular {p i : ℕ} [Fact p.Prime]
    (hp_odd : 3 ≤ p) (hi_lo : 1 ≤ i) (hi_hi : i ≤ (p - 3) / 2) :
    bernoulliMod p (2 * i) = 0 ↔ i ∈ bernoulliIrregularIndices p := by
  have hj_lt : 2 * i < p - 1 := by omega
  have hnot_dvd := not_dvd_bernoulli_den_of_lt (Fact.out : p.Prime) hp_odd hj_lt
  have hden_ne : (((_root_.bernoulli (2 * i)).den : ZMod p)) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  unfold bernoulliMod
  constructor
  · intro h
    have hnum0 : (((_root_.bernoulli (2 * i)).num : ZMod p)) = 0 := by
      have hmul := congrArg (fun x => x * ((_root_.bernoulli (2 * i)).den : ZMod p)) h
      rwa [zero_mul, inv_mul_cancel_right₀ hden_ne] at hmul
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hnum0
    exact mem_bernoulliIrregularIndices_iff.mpr ⟨⟨hi_lo, hi_hi⟩, hnum0⟩
  · intro h
    have hdvd := (mem_bernoulliIrregularIndices_iff.mp h).2
    have hnum0 : (((_root_.bernoulli (2 * i)).num : ZMod p)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    rw [hnum0, zero_mul]

/-- Panraksa's admissibility predicate (`arXiv:2610.15262v2`, §1): `r ≥ 1` is admissible for
`I ⊆ {1, ..., (p - 3)/2}` iff `(2r + 1) i > r (p - 1)` for every `i ∈ I` with `r ∣ i`. -/
def IsAdmissibleExponent (p : ℕ) (I : Finset ℕ) (r : ℕ) : Prop :=
  1 ≤ r ∧ ∀ i ∈ I, r ∣ i → r * (p - 1) < (2 * r + 1) * i

instance instDecidableIsAdmissibleExponent (p : ℕ) (I : Finset ℕ) (r : ℕ) :
    Decidable (IsAdmissibleExponent p I r) := by
  unfold IsAdmissibleExponent
  infer_instance

theorem isAdmissibleExponent_above_half (p : ℕ) (I : Finset ℕ)
    (hI : ∀ i ∈ I, 1 ≤ i ∧ i ≤ (p - 3) / 2) {r : ℕ} (hr : (p - 3) / 2 < r) :
    IsAdmissibleExponent p I r := by
  refine ⟨by omega, fun i hi hdvd => ?_⟩
  have hi_bounds := hI i hi
  have hr_le_i : r ≤ i := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Panraksa's least admissible exponent `r(I) = min {r ≥ 1 : IsAdmissibleExponent p I r}`,
defined constructively with fallback `(p - 3) / 2 + 1` when `I` contains out-of-range indices. -/
def admissibleThreshold (p : ℕ) (I : Finset ℕ) : ℕ :=
  if h : ∃ r, r ≤ (p - 3) / 2 + 1 ∧ IsAdmissibleExponent p I r then
    Nat.find h
  else
    (p - 3) / 2 + 1

theorem admissibleThreshold_spec {p : ℕ} {I : Finset ℕ}
    (hI : ∀ i ∈ I, 1 ≤ i ∧ i ≤ (p - 3) / 2) :
    IsAdmissibleExponent p I (admissibleThreshold p I) := by
  have hex : ∃ r, r ≤ (p - 3) / 2 + 1 ∧ IsAdmissibleExponent p I r :=
    ⟨(p - 3) / 2 + 1, le_rfl, isAdmissibleExponent_above_half p I hI (Nat.lt_succ_self _)⟩
  unfold admissibleThreshold
  simp only [hex, ↓reduceDIte]
  exact (Nat.find_spec hex).2

theorem admissibleThreshold_le_of_admissible {p : ℕ} {I : Finset ℕ}
    (hI : ∀ i ∈ I, 1 ≤ i ∧ i ≤ (p - 3) / 2) {r : ℕ}
    (hr : IsAdmissibleExponent p I r) :
    admissibleThreshold p I ≤ r := by
  have hex : ∃ t, t ≤ (p - 3) / 2 + 1 ∧ IsAdmissibleExponent p I t :=
    ⟨(p - 3) / 2 + 1, le_rfl, isAdmissibleExponent_above_half p I hI (Nat.lt_succ_self _)⟩
  unfold admissibleThreshold
  simp only [hex, ↓reduceDIte]
  by_cases hle : r ≤ (p - 3) / 2 + 1
  · exact Nat.find_min' hex ⟨hle, hr⟩
  · exact le_trans (Nat.find_spec hex).1 (by omega)

theorem admissibleThreshold_mono {p : ℕ} {I J : Finset ℕ}
    (hI : ∀ i ∈ I, 1 ≤ i ∧ i ≤ (p - 3) / 2)
    (hJ : ∀ i ∈ J, 1 ≤ i ∧ i ≤ (p - 3) / 2)
    (hsub : I ⊆ J) :
    admissibleThreshold p I ≤ admissibleThreshold p J := by
  apply admissibleThreshold_le_of_admissible hI
  have hspec := admissibleThreshold_spec hJ
  exact ⟨hspec.1, fun i hi hdvd => hspec.2 i (hsub hi) hdvd⟩

/-! ## Classical and Raabe-doubled Bernoulli binomial identities over `ℚ` -/

/-- Classical Bernoulli reflection sum `∑_{j=0}^n C(n, j) B_j = (-1)^n B_n`. -/
theorem sum_choose_mul_bernoulli (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (n.choose j : ℚ) * _root_.bernoulli j) =
      (-1 : ℚ) ^ n * _root_.bernoulli n := by
  have heval := Polynomial.bernoulli_eval_one n
  rw [bernoulli'_eq_bernoulli] at heval
  rw [← heval]
  simp only [Polynomial.bernoulli, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    one_pow, mul_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Raabe doubling binomial identity**:
`∑_{j=0}^n C(n, j) 2^j B_j = (2 - 2^n) B_n` for every `n : ℕ`. -/
theorem sum_choose_two_pow_mul_bernoulli (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (n.choose j : ℚ) * (2 : ℚ) ^ j * _root_.bernoulli j) =
      (2 - (2 : ℚ) ^ n) * _root_.bernoulli n := by
  let E : PowerSeries ℚ := PowerSeries.exp ℚ
  let B : PowerSeries ℚ := bernoulliPowerSeries ℚ
  have hB : B * (E - 1) = PowerSeries.X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hE_sq : E ^ 2 = PowerSeries.rescale (2 : ℚ) E := by
    simpa using (PowerSeries.exp_pow_eq_rescale_exp (A := ℚ) 2)
  have hB_two : PowerSeries.rescale (2 : ℚ) B * (E ^ 2 - 1) = 2 * PowerSeries.X := by
    have hres := congrArg (PowerSeries.rescale (2 : ℚ)) hB
    rw [map_mul, map_sub, map_one, PowerSeries.rescale_X, ← hE_sq] at hres
    simpa [Algebra.smul_def, map_ofNat] using hres
  have h_lhs_mul : (E * PowerSeries.rescale (2 : ℚ) B) * (E ^ 2 - 1) =
      2 * PowerSeries.X * E := by
    calc
      (E * PowerSeries.rescale (2 : ℚ) B) * (E ^ 2 - 1)
        = E * (PowerSeries.rescale (2 : ℚ) B * (E ^ 2 - 1)) := by ring
      _ = E * (2 * PowerSeries.X) := by rw [hB_two]
      _ = 2 * PowerSeries.X * E := by ring
  have h_rhs_mul : (2 * B - PowerSeries.rescale (2 : ℚ) B) * (E ^ 2 - 1) =
      2 * PowerSeries.X * E := by
    have hsplit : E ^ 2 - 1 = (E - 1) * (E + 1) := by ring
    calc
      (2 * B - PowerSeries.rescale (2 : ℚ) B) * (E ^ 2 - 1)
        = 2 * (B * (E - 1)) * (E + 1) - PowerSeries.rescale (2 : ℚ) B * (E ^ 2 - 1) := by
          rw [hsplit]; ring
      _ = 2 * PowerSeries.X * (E + 1) - 2 * PowerSeries.X := by rw [hB, hB_two]
      _ = 2 * PowerSeries.X * E := by ring
  have hE_sq_ne : E ^ 2 - 1 ≠ 0 := by
    intro hzero
    have hc := congrArg (PowerSeries.coeff 1) hzero
    rw [hE_sq] at hc
    simp [E, PowerSeries.coeff_rescale, PowerSeries.coeff_exp] at hc
  have h_eq : E * PowerSeries.rescale (2 : ℚ) B = 2 * B - PowerSeries.rescale (2 : ℚ) B := by
    apply mul_right_cancel₀ hE_sq_ne
    rw [h_lhs_mul, h_rhs_mul]
  have hcoeff := congrArg (fun F => (n.factorial : ℚ) * PowerSeries.coeff n F) h_eq
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum] at hcoeff
  have h_lhs_coeff :
      (∑ k ∈ Finset.range (n + 1),
        (n.factorial : ℚ) * (PowerSeries.coeff k E *
          PowerSeries.coeff (n - k) (PowerSeries.rescale (2 : ℚ) B))) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℚ) * (2 : ℚ) ^ j * _root_.bernoulli j := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : n - (n - j) = j := Nat.sub_sub_self hj_le
    rw [Nat.succ_sub_succ_eq_sub, tsub_zero, hsub]
    simp only [E, B, bernoulliPowerSeries, PowerSeries.coeff_exp, PowerSeries.coeff_rescale,
      PowerSeries.coeff_mk]
    change (n.factorial : ℚ) * ((1 / ((n - j).factorial : ℚ)) *
        ((2 : ℚ) ^ j * (_root_.bernoulli j / (j.factorial : ℚ)))) =
      (n.choose j : ℚ) * (2 : ℚ) ^ j * _root_.bernoulli j
    rw [Nat.cast_choose ℚ hj_le]
    have hf1 : ((j.factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hf2 : (((n - j).factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hf1, hf2]
  have h_rhs_coeff :
      (n.factorial : ℚ) * PowerSeries.coeff n (2 * B - PowerSeries.rescale (2 : ℚ) B) =
        (2 - (2 : ℚ) ^ n) * _root_.bernoulli n := by
    have h2B : (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) := rfl
    rw [map_sub, h2B, PowerSeries.coeff_C_mul]
    simp only [B, bernoulliPowerSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
    change (n.factorial : ℚ) * (2 * (_root_.bernoulli n / (n.factorial : ℚ)) -
        (2 : ℚ) ^ n * (_root_.bernoulli n / (n.factorial : ℚ))) =
      (2 - (2 : ℚ) ^ n) * _root_.bernoulli n
    have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfn]
  linarith [hcoeff, h_lhs_coeff, h_rhs_coeff]


end TruthMines.VandiverBernoulliGroupDeterminants
