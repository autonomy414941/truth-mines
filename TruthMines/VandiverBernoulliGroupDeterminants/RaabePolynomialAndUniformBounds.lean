import TruthMines.VandiverBernoulliGroupDeterminants.BernoulliIrregularityAndRaabeIdentity
import Mathlib.Algebra.Polynomial.Roots

/-!
# Raabe Degree-Drop Polynomials and Coupled Refinement of Panraksa's Lemma 4.9 Threshold

Building on `BernoulliIrregularityAndRaabeIdentity`, this module constructs the Raabe degree-drop
falling-factorial polynomial `raabeDiffPoly p k` over `ZMod p` (`deg ≤ 2k - 2`, nonzero value
`2^{2k - 1}` at `X = 1`) and proves the coupled Raabe bound `r_p ≤ ⌊(3k - s)/2⌋`
(`bernoulli_admissible_threshold_le_raabe`, using the auxiliary lower-quarter lemma `s ≤ k - 2`,
which is also immediate from `B_2 = 1/6, B_4 = -1/30`). This one-step degree-drop tightening of
Panraksa's Lemma 4.9 threshold `R_0 = ⌈3k/2⌉` (`k = ⌊(p - 3)/4⌋`) improves `R_0` by at least `1`
whenever `k` is odd (`p ≡ 1, 7 (mod 8)`, `p ≥ 17`, lowering `p + 3 + 2 R_0` by at least `2` in
`raabe_strictly_beats_panraksa_lemma_on_odd_quarter`) or `s ≥ 1`, and yields the full-tail bounds
`p + 3 + 2 r(I_unit) ≤ p + 3 + 2 ⌊(3k - s)/2⌋ ≤ ⌊(7p + 3)/4⌋ - s`
(`full_tail_exponent_le_coupled_raabe`, `full_tail_exponent_strict_improvement_all_primes`).
-/

namespace TruthMines.VandiverBernoulliGroupDeterminants

open Nat Finset Polynomial

/-! ## Falling-factorial polynomials over `ZMod p` and the Raabe degree-drop polynomial -/

/-- Falling-factorial polynomial `(X)_j = X (X - 1) ⋯ (X - (j - 1))` over any commutative ring. -/
noncomputable def fallingFactorialPoly (R : Type*) [CommRing R] : ℕ → R[X]
  | 0 => 1
  | j + 1 => fallingFactorialPoly R j * (Polynomial.X - Polynomial.C (j : R))

theorem fallingFactorialPoly_natDegree_le (R : Type*) [CommRing R] (j : ℕ) :
    (fallingFactorialPoly R j).natDegree ≤ j := by
  induction j with
  | zero => simp [fallingFactorialPoly]
  | succ j ih =>
    unfold fallingFactorialPoly
    refine le_trans (Polynomial.natDegree_mul_le) ?_
    have hdeg : (Polynomial.X - Polynomial.C (j : R)).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      simp [Polynomial.natDegree_X_le]
    omega

theorem fallingFactorialPoly_eval_nat (R : Type*) [CommRing R] (n j : ℕ) :
    (fallingFactorialPoly R j).eval (n : R) = ((n.descFactorial j : ℕ) : R) := by
  induction j with
  | zero => simp [fallingFactorialPoly]
  | succ j ih =>
    unfold fallingFactorialPoly
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ih,
      Nat.descFactorial_succ, Nat.cast_mul, mul_comm ((n - j : ℕ) : R)]
    by_cases hjn : j ≤ n
    · rw [Nat.cast_sub hjn]
    · have hzero : (n.descFactorial j) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hjn)
      simp [hzero]

/-- The Raabe degree-drop polynomial
`P_raabe(X) = ∑_{j=0}^{2k} (2^{2k} - 2^j) (B_j / j!) (X)_j ∈ (ZMod p)[X]`. -/
noncomputable def raabeDiffPoly (p k : ℕ) : (ZMod p)[X] :=
  ∑ j ∈ Finset.range (2 * k + 1),
    Polynomial.C (((2 : ZMod p) ^ (2 * k) - (2 : ZMod p) ^ j) *
      bernoulliMod p j * ((j.factorial : ZMod p))⁻¹) *
      fallingFactorialPoly (ZMod p) j

theorem raabeDiffPoly_natDegree_le {p k : ℕ} (hk : 2 ≤ k) :
    (raabeDiffPoly p k).natDegree ≤ 2 * k - 2 := by
  unfold raabeDiffPoly
  have hsplit : 2 * k + 1 = (2 * k - 2 + 1) + 1 + 1 := by omega
  rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
  have h_top : ((2 : ZMod p) ^ (2 * k) - (2 : ZMod p) ^ (2 * k - 2 + 1 + 1)) = 0 := by
    have heq : 2 * k - 2 + 1 + 1 = 2 * k := by omega
    rw [heq, sub_self]
  have h_subtop : bernoulliMod p (2 * k - 2 + 1) = 0 := by
    have hodd : Odd (2 * k - 2 + 1) := ⟨k - 1, by omega⟩
    have hgt : 1 < 2 * k - 2 + 1 := by omega
    unfold bernoulliMod
    rw [bernoulli_eq_zero_of_odd hodd hgt]
    simp
  rw [h_top, zero_mul, zero_mul, map_zero, zero_mul, add_zero]
  rw [h_subtop, mul_zero, zero_mul, map_zero, zero_mul, add_zero]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj => ?_⟩
  have hj_le : j ≤ 2 * k - 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  dsimp only [Function.comp_apply]
  exact le_trans (Polynomial.natDegree_C_mul_le _ _)
    (le_trans (fallingFactorialPoly_natDegree_le (ZMod p) j) hj_le)

theorem raabeDiffPoly_eval_one {p k : ℕ} [Fact p.Prime] (hp_odd : 3 ≤ p) (hk : 1 ≤ k) :
    (raabeDiffPoly p k).eval (1 : ZMod p) = (2 : ZMod p) ^ (2 * k - 1) := by
  unfold raabeDiffPoly
  rw [Polynomial.eval_finsetSum]
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    rw [Ne, show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hrange : Finset.range (2 * k + 1) =
      insert 0 (insert 1 ((Finset.range (2 * k + 1)).filter (fun j => 2 ≤ j))) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]
    omega
  rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have htail : ∑ j ∈ (Finset.range (2 * k + 1)).filter (fun j => 2 ≤ j),
      (Polynomial.C (((2 : ZMod p) ^ (2 * k) - (2 : ZMod p) ^ j) *
        bernoulliMod p j * ((j.factorial : ZMod p))⁻¹) *
        fallingFactorialPoly (ZMod p) j).eval (1 : ZMod p) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    have hval := fallingFactorialPoly_eval_nat (ZMod p) 1 j
    have hdesc : (1 : ℕ).descFactorial j = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [show (1 : ZMod p) = ((1 : ℕ) : ZMod p) by norm_num, hval, hdesc]
    simp
  rw [htail, add_zero]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, show (1 : ZMod p) = ((1 : ℕ) : ZMod p) by norm_num,
    fallingFactorialPoly_eval_nat]
  have hb0 : bernoulliMod p 0 = 1 := by simp [bernoulliMod]
  have hb1 : bernoulliMod p 1 = -(2 : ZMod p)⁻¹ := by
    unfold bernoulliMod
    rw [_root_.bernoulli_one]
    have hnum : ((-1 / 2 : ℚ)).num = -1 := by norm_num
    have hden : ((-1 / 2 : ℚ)).den = 2 := by norm_num
    rw [hnum, hden]
    simp
  rw [hb0, hb1]
  simp only [Nat.descFactorial_zero, Nat.descFactorial_self, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, mul_one, pow_zero, pow_one]
  have hk_split : (2 : ZMod p) ^ (2 * k) = (2 : ZMod p) * (2 : ZMod p) ^ (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = 1 + (2 * k - 1) by omega, pow_add, pow_one]
  calc
    ((2 : ZMod p) ^ (2 * k) - 1) + ((2 : ZMod p) ^ (2 * k) - (2 : ZMod p)) * -(2 : ZMod p)⁻¹
      = ((2 : ZMod p) ^ (2 * k) - 1) * (2 : ZMod p) * (2 : ZMod p)⁻¹ -
          ((2 : ZMod p) ^ (2 * k) - (2 : ZMod p)) * (2 : ZMod p)⁻¹ := by
        rw [mul_inv_cancel_right₀ htwo_ne]; ring
    _ = ((2 : ZMod p) * (2 : ZMod p) ^ (2 * k) - (2 : ZMod p) ^ (2 * k)) * (2 : ZMod p)⁻¹ := by
        ring
    _ = (2 : ZMod p) ^ (2 * k) * (2 : ZMod p)⁻¹ := by ring
    _ = (2 : ZMod p) ^ (2 * k - 1) := by
        rw [hk_split, mul_comm (2 : ZMod p), mul_inv_cancel_right₀ htwo_ne]

theorem raabeDiffPoly_ne_zero {p k : ℕ} [Fact p.Prime] (hp_odd : 3 ≤ p) (hk : 1 ≤ k) :
    raabeDiffPoly p k ≠ 0 := by
  intro hzero
  have hev := raabeDiffPoly_eval_one (p := p) (k := k) hp_odd hk
  rw [hzero, Polynomial.eval_zero] at hev
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    rw [Ne, show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  exact pow_ne_zero (2 * k - 1) htwo_ne hev.symm

private theorem factorial_ne_zero_zmod {p j : ℕ} [Fact p.Prime] (hj : j < p) :
    ((j.factorial : ZMod p)) ≠ 0 := by
  induction j with
  | zero =>
    rw [Nat.factorial_zero, Nat.cast_one]
    exact one_ne_zero
  | succ j ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hj_ne : (((j + 1 : ℕ) : ZMod p)) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hfac_ne := ih (by omega)
    intro hmul
    have hinv := congrArg (fun x => (((j + 1 : ℕ) : ZMod p))⁻¹ * x) hmul
    rw [mul_zero, inv_mul_cancel_left₀ hj_ne] at hinv
    exact hfac_ne hinv

private theorem choose_mul_factorial_eq_desc (n j : ℕ) :
    n.choose j * j.factorial = n.descFactorial j := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]

/-- Exact evaluation of `raabeDiffPoly p k` at any natural number `n < p - 1` when all intermediate
Bernoulli numbers in `(2k, n]` vanish modulo `p`. -/
theorem raabeDiffPoly_eval_nat_eq_bernoulliMod {p k n : ℕ} [Fact p.Prime]
    (hp_odd : 3 ≤ p) (hk_lt : 2 * k < p - 1) (hn_lt : n < p - 1)
    (htail_zero : ∀ j, 2 * k < j → j ≤ n → bernoulliMod p j = 0) :
    (raabeDiffPoly p k).eval (n : ZMod p) =
      ((2 : ZMod p) ^ (2 * k) * (-1 : ZMod p) ^ n - (2 - (2 : ZMod p) ^ n)) *
        bernoulliMod p n := by
  let term : ℕ → ℚ := fun j =>
    ((2 : ℚ) ^ (2 * k) - (2 : ℚ) ^ j) * (n.choose j : ℚ) * _root_.bernoulli j
  have hterm_den : ∀ j, j < p - 1 → ¬ p ∣ (term j).den := by
    intro j hj
    dsimp only [term]
    have hint : (((2 : ℚ) ^ (2 * k) - (2 : ℚ) ^ j) * (n.choose j : ℚ)) =
        ((((2 : ℤ) ^ (2 * k) - (2 : ℤ) ^ j) * (n.choose j : ℤ) : ℤ) : ℚ) := by
      push_cast; ring
    rw [hint]
    intro hdvd
    have hmul := dvd_trans hdvd
      (Rat.mul_den_dvd ((((2 : ℤ) ^ (2 * k) - (2 : ℤ) ^ j) * (n.choose j : ℤ) : ℤ) : ℚ)
        (_root_.bernoulli j))
    simp only [Rat.den_intCast, one_mul] at hmul
    exact not_dvd_bernoulli_den_of_lt (Fact.out : p.Prime) hp_odd hj hmul
  have hterm_mod : ∀ j, j < p - 1 →
      ratMod p (term j) =
        (((2 : ZMod p) ^ (2 * k) - (2 : ZMod p) ^ j) *
          bernoulliMod p j * ((j.factorial : ZMod p))⁻¹) *
          ((n.descFactorial j : ℕ) : ZMod p) := by
    intro j hj
    dsimp only [term]
    let z_pref : ℤ := ((2 : ℤ) ^ (2 * k) - (2 : ℤ) ^ j) * (n.choose j : ℤ)
    have hint : (((2 : ℚ) ^ (2 * k) - (2 : ℚ) ^ j) * (n.choose j : ℚ)) = (z_pref : ℚ) := by
      dsimp only [z_pref]; push_cast; ring
    have hz_den : ¬ p ∣ (z_pref : ℚ).den := by
      rw [Rat.den_intCast]
      exact (Fact.out : p.Prime).not_dvd_one
    rw [hint, ratMod_mul hz_den
      (not_dvd_bernoulli_den_of_lt (Fact.out : p.Prime) hp_odd hj),
      ratMod_intCast, ratMod_bernoulli]
    have hfj_ne : ((j.factorial : ZMod p)) ≠ 0 := factorial_ne_zero_zmod (by omega)
    have hchoose_desc : (n.choose j) * j.factorial = n.descFactorial j :=
      choose_mul_factorial_eq_desc n j
    have hchoose_mod : ((n.choose j : ℕ) : ZMod p) =
        ((n.descFactorial j : ℕ) : ZMod p) * ((j.factorial : ZMod p))⁻¹ := by
      apply mul_right_cancel₀ hfj_ne
      rw [inv_mul_cancel_right₀ hfj_ne, ← Nat.cast_mul, hchoose_desc]
    dsimp only [z_pref]
    push_cast
    rw [hchoose_mod]
    ring
  have heval_sum :
      (raabeDiffPoly p k).eval (n : ZMod p) =
        ∑ j ∈ Finset.range (2 * k + 1), ratMod p (term j) := by
    unfold raabeDiffPoly
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < p - 1 := by
      have := Finset.mem_range.mp hj
      omega
    rw [Polynomial.eval_mul, Polynomial.eval_C, fallingFactorialPoly_eval_nat, hterm_mod j hj_lt]
  have hsum_align :
      ∑ j ∈ Finset.range (2 * k + 1), ratMod p (term j) =
        ∑ j ∈ Finset.range (n + 1), ratMod p (term j) := by
    by_cases hkn : n ≤ 2 * k
    · symm
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkn)) fun j hj1 hj2 => ?_
      have hj_gt : n < j := by
        simp only [Finset.mem_range, not_lt] at hj2
        omega
      have hj_lt : j < p - 1 := by
        have := Finset.mem_range.mp hj1
        omega
      rw [hterm_mod j hj_lt, Nat.descFactorial_eq_zero_iff_lt.mpr hj_gt]
      simp
    · refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj1 hj2 => ?_
      have hj_gt : 2 * k < j := by
        simp only [Finset.mem_range, not_lt] at hj2
        omega
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
      have hj_lt : j < p - 1 := by omega
      rw [hterm_mod j hj_lt, htail_zero j hj_gt hj_le]
      simp
  have hrat_total :
      ∑ j ∈ Finset.range (n + 1), term j =
        ((2 : ℚ) ^ (2 * k) * (-1 : ℚ) ^ n - (2 - (2 : ℚ) ^ n)) * _root_.bernoulli n := by
    have hsplit : ∑ j ∈ Finset.range (n + 1), term j =
        (2 : ℚ) ^ (2 * k) * (∑ j ∈ Finset.range (n + 1), (n.choose j : ℚ) * _root_.bernoulli j) -
          ∑ j ∈ Finset.range (n + 1), (n.choose j : ℚ) * (2 : ℚ) ^ j * _root_.bernoulli j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [term]; ring
    rw [hsplit, sum_choose_mul_bernoulli, sum_choose_two_pow_mul_bernoulli]
    ring
  rw [heval_sum, hsum_align,
    ← (ratMod_sum_not_dvd (Finset.range (n + 1)) term
      (fun j hj => hterm_den j (by have := Finset.mem_range.mp hj; omega))).2,
    hrat_total]
  let z_out : ℤ := (2 : ℤ) ^ (2 * k) * (-1 : ℤ) ^ n - (2 - (2 : ℤ) ^ n)
  have hint_pref :
      ((2 : ℚ) ^ (2 * k) * (-1 : ℚ) ^ n - (2 - (2 : ℚ) ^ n)) = (z_out : ℚ) := by
    dsimp only [z_out]; push_cast; ring
  have hz_out_den : ¬ p ∣ (z_out : ℚ).den := by
    rw [Rat.den_intCast]
    exact (Fact.out : p.Prime).not_dvd_one
  rw [hint_pref, ratMod_mul hz_out_den
    (not_dvd_bernoulli_den_of_lt (Fact.out : p.Prime) hp_odd hn_lt),
    ratMod_intCast, ratMod_bernoulli]
  dsimp only [z_out]
  push_cast
  ring

/-! ## Auxiliary lower-quarter irregularity lemma (`s ≤ k - 2`) -/

/-- Number of Bernoulli irregular indices of `p` in the lower quarter `{1, ..., (p - 3)/4}`. -/
def lowerQuarterIrregularCount (p : ℕ) : ℕ :=
  ((bernoulliIrregularIndices p).filter (fun i => i ≤ (p - 3) / 4)).card

/-- **Auxiliary lower-quarter irregularity lemma**: For every prime `p ≥ 11`, setting
`k = (p - 3) / 4`, at most `k - 2` indices `1 ≤ i ≤ k` satisfy `p ∣ num(B_{2i})` (also immediate
from `B_2 = 1/6, B_4 = -1/30` having numerators `±1`; proved here directly from the `k` odd roots
`{3, 5, ..., 2k + 1}` and `s` lower-quarter irregular even roots of `raabeDiffPoly p k`). -/
theorem lower_quarter_irregular_card_le {p : ℕ} (hp : p.Prime) (hp_eleven : 11 ≤ p) :
    lowerQuarterIrregularCount p ≤ (p - 3) / 4 - 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let k : ℕ := (p - 3) / 4
  have hk_two : 2 ≤ k := by omega
  have hp_odd : 3 ≤ p := by omega
  have hk_lt : 2 * k < p - 1 := by omega
  let oddRoots : Finset ℕ := (Finset.range k).image (fun m => 2 * m + 3)
  let evenIrreg : Finset ℕ :=
    ((bernoulliIrregularIndices p).filter (fun i => i ≤ k)).image (fun i => 2 * i)
  have hdisj : Disjoint oddRoots evenIrreg := by
    rw [Finset.disjoint_left]
    intro x hx_odd hx_even
    rcases Finset.mem_image.mp hx_odd with ⟨m, _, rfl⟩
    rcases Finset.mem_image.mp hx_even with ⟨i, _, hi_eq⟩
    omega
  have hcard_odd : oddRoots.card = k := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hcard_even : evenIrreg.card = lowerQuarterIrregularCount p := by
    unfold evenIrreg lowerQuarterIrregularCount
    exact Finset.card_image_of_injective _ (fun a b h => by omega)
  let rootVals : Finset (ZMod p) := (oddRoots ∪ evenIrreg).image (Nat.cast : ℕ → ZMod p)
  have hall_lt : ∀ x ∈ oddRoots ∪ evenIrreg, x < p := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx_o | hx_e
    · rcases Finset.mem_image.mp hx_o with ⟨m, hm, rfl⟩
      have hm_lt : m < k := Finset.mem_range.mp hm
      omega
    · rcases Finset.mem_image.mp hx_e with ⟨i, hi, rfl⟩
      have hi_le : i ≤ k := (Finset.mem_filter.mp hi).2
      omega
  have hinj_mod : Set.InjOn (Nat.cast : ℕ → ZMod p) ↑(oddRoots ∪ evenIrreg) := by
    intro a ha b hb hab
    have ha_lt := hall_lt a ha
    have hb_lt := hall_lt b hb
    have hval_a : (a : ZMod p).val = a := ZMod.val_natCast_of_lt ha_lt
    have hval_b : (b : ZMod p).val = b := ZMod.val_natCast_of_lt hb_lt
    rw [← hval_a, ← hval_b, hab]
  have hcard_roots : rootVals.card = k + lowerQuarterIrregularCount p := by
    rw [Finset.card_image_of_injOn hinj_mod, Finset.card_union_of_disjoint hdisj,
      hcard_odd, hcard_even]
  have hsub_roots : rootVals.val ≤ (raabeDiffPoly p k).roots := by
    rw [Multiset.le_iff_subset rootVals.nodup]
    intro z hz
    rw [Polynomial.mem_roots (raabeDiffPoly_ne_zero hp_odd (by omega)), Polynomial.IsRoot]
    rcases Finset.mem_image.mp (Finset.mem_def.mpr hz) with ⟨n, hn_mem, rfl⟩
    rcases Finset.mem_union.mp hn_mem with hn_odd | hn_even
    · rcases Finset.mem_image.mp hn_odd with ⟨m, hm, rfl⟩
      have hm_lt : m < k := Finset.mem_range.mp hm
      have hn_lt : 2 * m + 3 < p - 1 := by omega
      have htail : ∀ j, 2 * k < j → j ≤ 2 * m + 3 → bernoulliMod p j = 0 := by
        intro j hj1 hj2
        have hj_eq : j = 2 * k + 1 := by omega
        rw [hj_eq]
        unfold bernoulliMod
        rw [bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega)]
        simp
      rw [raabeDiffPoly_eval_nat_eq_bernoulliMod hp_odd hk_lt hn_lt htail]
      have hb_zero : bernoulliMod p (2 * m + 3) = 0 := by
        unfold bernoulliMod
        rw [bernoulli_eq_zero_of_odd ⟨m + 1, by omega⟩ (by omega)]
        simp
      rw [hb_zero, mul_zero]
    · rcases Finset.mem_image.mp hn_even with ⟨i, hi_mem, rfl⟩
      have hi_irreg : i ∈ bernoulliIrregularIndices p := (Finset.mem_filter.mp hi_mem).1
      have hi_le : i ≤ k := (Finset.mem_filter.mp hi_mem).2
      have hi_bounds := (mem_bernoulliIrregularIndices_iff.mp hi_irreg).1
      have hn_lt : 2 * i < p - 1 := by omega
      have htail : ∀ j, 2 * k < j → j ≤ 2 * i → bernoulliMod p j = 0 := by
        intro j hj1 hj2; omega
      rw [raabeDiffPoly_eval_nat_eq_bernoulliMod hp_odd hk_lt hn_lt htail]
      have hb_zero : bernoulliMod p (2 * i) = 0 :=
        (bernoulliMod_even_eq_zero_iff_mem_irregular hp_odd hi_bounds.1 hi_bounds.2).mpr hi_irreg
      rw [hb_zero, mul_zero]
  have hle_deg : rootVals.card ≤ (raabeDiffPoly p k).natDegree := by
    exact le_trans (Multiset.card_le_card hsub_roots) (Polynomial.card_roots' _)
  have hdeg := raabeDiffPoly_natDegree_le (p := p) hk_two
  omega

/-! ## Theorem 2 & Theorem 3: Coupled Raabe Sharpening of Panraksa Lemma 4.9 and Eq. (1.2) -/

/-- **Coupled Raabe upper bound on `r_p`**:
For every prime `p ≥ 11`, setting `k = (p - 3) / 4` and `s = lowerQuarterIrregularCount p`,
Panraksa's Bernoulli admissible threshold `r_p = admissibleThreshold p (bernoulliIrregularIndices p)`
satisfies
`r_p ≤ (3 * k - s) / 2 ≤ (3 * k) / 2`,
strictly improving Panraksa's Lemma 4.9 bound `R_0 = ⌈3k/2⌉ = (3 * k + 1) / 2` whenever `k` is odd
(`p ≡ 1, 7 (mod 8)`, `p ≥ 17`) or `s ≥ 1`. -/
theorem bernoulli_admissible_threshold_le_raabe {p : ℕ} (hp : p.Prime) (hp_eleven : 11 ≤ p) :
    admissibleThreshold p (bernoulliIrregularIndices p) ≤
      (3 * ((p - 3) / 4) - lowerQuarterIrregularCount p) / 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let k : ℕ := (p - 3) / 4
  let s : ℕ := lowerQuarterIrregularCount p
  let R : ℕ := (3 * k - s) / 2
  have hk_two : 2 ≤ k := by omega
  have hp_odd : 3 ≤ p := by omega
  have hs_le : s ≤ k - 2 := lower_quarter_irregular_card_le hp hp_eleven
  have hR_gt_k : k < R := by omega
  have hR_hi : 2 * R + 1 < p - 1 := by omega
  have hI_bounds : ∀ i ∈ bernoulliIrregularIndices p, 1 ≤ i ∧ i ≤ (p - 3) / 2 :=
    fun i hi => (mem_bernoulliIrregularIndices_iff.mp hi).1
  by_contra hnot_le
  have hgt : R < admissibleThreshold p (bernoulliIrregularIndices p) := Nat.lt_of_not_ge hnot_le
  have hrun : ∀ r, k < r → r ≤ R → r ∈ bernoulliIrregularIndices p := by
    intro r hr_lo hr_hi
    by_contra hnot_mem
    have hadm : IsAdmissibleExponent p (bernoulliIrregularIndices p) r := by
      refine ⟨by omega, fun i hi hdvd => ?_⟩
      have hi_b := hI_bounds i hi
      obtain ⟨m, rfl⟩ := hdvd
      have hm_pos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · omega
        · exact hm
      have hm_one : m = 1 := by
        by_contra hm_ne
        have hm_two : 2 ≤ m := by omega
        have : r * 2 ≤ r * m := Nat.mul_le_mul_left r hm_two
        omega
      rw [hm_one, mul_one] at hi
      exact False.elim (hnot_mem hi)
    have hle := admissibleThreshold_le_of_admissible hI_bounds hadm
    omega
  have htail_R : ∀ j, 2 * k < j → j ≤ 2 * R + 1 → bernoulliMod p j = 0 := by
    intro j hj_lo hj_hi
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | hodd
    · have hm_lo : k < m := by omega
      have hm_hi : m ≤ R := by omega
      have hm_irreg := hrun m hm_lo hm_hi
      have hm_b := hI_bounds m hm_irreg
      simpa [two_mul] using
        (bernoulliMod_even_eq_zero_iff_mem_irregular hp_odd hm_b.1 hm_b.2).mpr hm_irreg
    · unfold bernoulliMod
      rw [bernoulli_eq_zero_of_odd hodd (by omega)]
      simp
  let oddRoots : Finset ℕ := (Finset.range R).image (fun m => 2 * m + 3)
  let upperEven : Finset ℕ := (Finset.Ioc k R).image (fun m => 2 * m)
  let lowerEven : Finset ℕ :=
    ((bernoulliIrregularIndices p).filter (fun i => i ≤ k)).image (fun i => 2 * i)
  have hdisj_ou : Disjoint oddRoots upperEven := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨m1, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨m2, _, h⟩
    omega
  have hdisj_ol : Disjoint oddRoots lowerEven := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨m1, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨m2, _, h⟩
    omega
  have hdisj_ul : Disjoint upperEven lowerEven := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨m1, hm1, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨m2, hm2, h⟩
    have hm1_gt : k < m1 := (Finset.mem_Ioc.mp hm1).1
    have hm2_le : m2 ≤ k := (Finset.mem_filter.mp hm2).2
    omega
  let allNatRoots : Finset ℕ := (oddRoots ∪ upperEven) ∪ lowerEven
  have hcard_nat : allNatRoots.card = 2 * R - k + s := by
    have hdisj_left : Disjoint (oddRoots ∪ upperEven) lowerEven :=
      Finset.disjoint_union_left.mpr ⟨hdisj_ol, hdisj_ul⟩
    rw [Finset.card_union_of_disjoint hdisj_left, Finset.card_union_of_disjoint hdisj_ou]
    have hc1 : oddRoots.card = R := by
      rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
    have hc2 : upperEven.card = R - k := by
      rw [Finset.card_image_of_injective _ (fun a b h => by omega), Nat.card_Ioc]
    have hc3 : lowerEven.card = s := by
      exact Finset.card_image_of_injective _ (fun a b h => by omega)
    rw [hc1, hc2, hc3]
    omega
  have hall_le : ∀ n ∈ allNatRoots, n ≤ 2 * R + 1 := by
    intro n hn
    rcases Finset.mem_union.mp hn with hn_ou | hn_l
    · rcases Finset.mem_union.mp hn_ou with hn_o | hn_u
      · rcases Finset.mem_image.mp hn_o with ⟨m, hm, rfl⟩
        have := Finset.mem_range.mp hm; omega
      · rcases Finset.mem_image.mp hn_u with ⟨m, hm, rfl⟩
        have := (Finset.mem_Ioc.mp hm).2; omega
    · rcases Finset.mem_image.mp hn_l with ⟨i, hi, rfl⟩
      have := (Finset.mem_filter.mp hi).2; omega
  let rootVals : Finset (ZMod p) := allNatRoots.image (Nat.cast : ℕ → ZMod p)
  have hinj_mod : Set.InjOn (Nat.cast : ℕ → ZMod p) ↑allNatRoots := by
    intro a ha b hb hab
    have ha_lt : a < p := by have := hall_le a ha; omega
    have hb_lt : b < p := by have := hall_le b hb; omega
    rw [← ZMod.val_natCast_of_lt ha_lt, ← ZMod.val_natCast_of_lt hb_lt, hab]
  have hcard_roots : rootVals.card = 2 * R - k + s := by
    rw [Finset.card_image_of_injOn hinj_mod, hcard_nat]
  have hsub_roots : rootVals.val ≤ (raabeDiffPoly p k).roots := by
    rw [Multiset.le_iff_subset rootVals.nodup]
    intro z hz
    rw [Polynomial.mem_roots (raabeDiffPoly_ne_zero hp_odd (by omega)), Polynomial.IsRoot]
    rcases Finset.mem_image.mp (Finset.mem_def.mpr hz) with ⟨n, hn_mem, rfl⟩
    have hn_le := hall_le n hn_mem
    have hn_lt : n < p - 1 := by omega
    have hk_lt : 2 * k < p - 1 := by omega
    rw [raabeDiffPoly_eval_nat_eq_bernoulliMod hp_odd hk_lt hn_lt
      (fun j hj1 hj2 => htail_R j hj1 (le_trans hj2 hn_le))]
    have hb_zero : bernoulliMod p n = 0 := by
      rcases Finset.mem_union.mp hn_mem with hn_ou | hn_l
      · rcases Finset.mem_union.mp hn_ou with hn_o | hn_u
        · rcases Finset.mem_image.mp hn_o with ⟨m, _, rfl⟩
          unfold bernoulliMod
          rw [bernoulli_eq_zero_of_odd ⟨m + 1, by omega⟩ (by omega)]
          simp
        · rcases Finset.mem_image.mp hn_u with ⟨m, hm, rfl⟩
          have hm_in := Finset.mem_Ioc.mp hm
          exact htail_R (2 * m) (by omega) (by omega)
      · rcases Finset.mem_image.mp hn_l with ⟨i, hi, rfl⟩
        have hi_irreg := (Finset.mem_filter.mp hi).1
        have hi_b := hI_bounds i hi_irreg
        exact (bernoulliMod_even_eq_zero_iff_mem_irregular hp_odd hi_b.1 hi_b.2).mpr hi_irreg
    rw [hb_zero, mul_zero]
  have hle_deg : rootVals.card ≤ (raabeDiffPoly p k).natDegree :=
    le_trans (Multiset.card_le_card hsub_roots) (Polynomial.card_roots' _)
  have hdeg := raabeDiffPoly_natDegree_le (p := p) hk_two
  omega

/-- **Coupled Raabe full-tail bound `p + 3 + 2 r(I_unit) ≤ ⌊(7p + 3)/4⌋ - s`**:
For every prime `p ≥ 11` and every unit-vanishing index set `I_unit ⊆ bernoulliIrregularIndices p`,
Panraksa's exact full-tail exponent `e(p) = p + 3 + 2 * admissibleThreshold p I_unit` satisfies
`p + 3 + 2 * admissibleThreshold p I_unit ≤ (7 * p + 3) / 4 - lowerQuarterIrregularCount p`.
Compared against Panraksa's Lemma 4.9 bound `p + 3 + 2 * ⌈3k/2⌉`, this expression improves
Lemma 4.9 when `p ≡ 7 (mod 8)` or `s ≥ 1` (while `raabe_strictly_beats_panraksa_lemma_on_odd_quarter`
improves `p + 3 + 2 * ⌈3k/2⌉` by `2` across all `p ≥ 17` with `p ≡ 1` or `7 (mod 8)`), and equals
`p + 3 + 2 * ⌈3k/2⌉` when `p ≡ 1, 3, 5 (mod 8)` and `s = 0` (e.g. `p = 11`: `20 = 20`); the second
conjunct records the arithmetic comparison `⌊(7p + 3)/4⌋ - s < ⌊7(p + 1)/4⌋` against Panraksa's
simplified Eq. (1.2) (`⌊(7p + 3)/4⌋ = ⌊7(p + 1)/4⌋ - 1` for odd `p`). -/
theorem full_tail_exponent_strict_improvement_all_primes {p : ℕ} (hp : p.Prime)
    (hp_eleven : 11 ≤ p) {I_unit : Finset ℕ} (hsub : I_unit ⊆ bernoulliIrregularIndices p) :
    p + 3 + 2 * admissibleThreshold p I_unit ≤
        (7 * p + 3) / 4 - lowerQuarterIrregularCount p ∧
      (7 * p + 3) / 4 - lowerQuarterIrregularCount p < (7 * (p + 1)) / 4 := by
  have hI_p : ∀ i ∈ bernoulliIrregularIndices p, 1 ≤ i ∧ i ≤ (p - 3) / 2 :=
    fun i hi => (mem_bernoulliIrregularIndices_iff.mp hi).1
  have hI_u : ∀ i ∈ I_unit, 1 ≤ i ∧ i ≤ (p - 3) / 2 :=
    fun i hi => hI_p i (hsub hi)
  have hmono := admissibleThreshold_mono hI_u hI_p hsub
  have hraabe := bernoulli_admissible_threshold_le_raabe hp hp_eleven
  have hs_le := lower_quarter_irregular_card_le hp hp_eleven
  have hp_not_even : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  omega

theorem raabe_strictly_beats_panraksa_lemma_on_odd_quarter {p : ℕ} (hp : p.Prime)
    (hp_seventeen : 17 ≤ p) (hmod : p % 8 = 1 ∨ p % 8 = 7) :
    p + 3 + 2 * admissibleThreshold p (bernoulliIrregularIndices p) + 2 ≤
      p + 3 + 2 * ((3 * ((p - 3) / 4) + 1) / 2) := by
  have hraabe := bernoulli_admissible_threshold_le_raabe hp (by omega)
  omega

/-- **Sharper Coupled Raabe Full-Tail Bound `p + 3 + 2 r(I_unit) ≤ p + 3 + 2 ⌊(3k - s)/2⌋`**:
For every prime `p ≥ 11` and every `I_unit ⊆ bernoulliIrregularIndices p`,
`p + 3 + 2 * admissibleThreshold p I_unit ≤ p + 3 + 2 * ((3 * ((p - 3) / 4) - lowerQuarterIrregularCount p) / 2)`
(which equals `14t` for `p = 8t + 1` with `s = 0`, strictly improving both Lemma 4.9's `14t + 2`
and `⌊(7p + 3)/4⌋ - s = 14t + 2`). -/
theorem full_tail_exponent_le_coupled_raabe {p : ℕ} (hp : p.Prime)
    (hp_eleven : 11 ≤ p) {I_unit : Finset ℕ} (hsub : I_unit ⊆ bernoulliIrregularIndices p) :
    p + 3 + 2 * admissibleThreshold p I_unit ≤
      p + 3 + 2 * ((3 * ((p - 3) / 4) - lowerQuarterIrregularCount p) / 2) ∧
    p + 3 + 2 * ((3 * ((p - 3) / 4) - lowerQuarterIrregularCount p) / 2) ≤
      (7 * p + 3) / 4 - lowerQuarterIrregularCount p := by
  have hI_p : ∀ i ∈ bernoulliIrregularIndices p, 1 ≤ i ∧ i ≤ (p - 3) / 2 :=
    fun i hi => (mem_bernoulliIrregularIndices_iff.mp hi).1
  have hI_u : ∀ i ∈ I_unit, 1 ≤ i ∧ i ≤ (p - 3) / 2 :=
    fun i hi => hI_p i (hsub hi)
  have hmono := admissibleThreshold_mono hI_u hI_p hsub
  have hraabe := bernoulli_admissible_threshold_le_raabe hp hp_eleven
  have hs_le := lower_quarter_irregular_card_le hp hp_eleven
  have hp_not_even : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  omega

end TruthMines.VandiverBernoulliGroupDeterminants
