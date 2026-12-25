module

public import TruthMines.Results.HadamardMaximalDeterminant.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

/-!
# Diophantine and Parity Obstructions for Ehlich-Admissible Bicirculants

Proves:
- `sum_paf_eq_sq_seqSum`: `∑ s : Fin m, paf a s = (seqSum a) ^ 2`
- `paf_neg`: reflection symmetry `paf a (-s) = paf a s`
- `diophantine_sum_sq_of_ehlichAdmissible`: any Ehlich-admissible sign pair
  `(a, b)` with `N` positive lags `pafSum a b s = 2` satisfies
  `(seqSum a)^2 + (seqSum b)^2 = 4 * N + 2`
- `odd_length_of_ehlichAdmissible`: `m` must be odd (i.e. `2 * m + 1 ≡ 3 [MOD 4]`),
  ruling out `n ≡ 1 [MOD 4]` for Ehlich-admissible bordered bicirculants.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.HadamardMaximalDeterminant

open scoped BigOperators

theorem sum_paf_eq_sq_seqSum {m : ℕ} [NeZero m] (a : Fin m → ℤ) :
    ∑ s : Fin m, paf a s = (seqSum a) ^ 2 := by
  unfold paf seqSum
  rw [Finset.sum_comm]
  have hrow : ∀ j : Fin m, (∑ s : Fin m, a j * a (j + s)) = a j * ∑ k : Fin m, a k := by
    intro j
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft j) _ _ (fun s => rfl)
  simp_rw [hrow, ← Finset.sum_mul, sq]

theorem paf_neg {m : ℕ} [NeZero m] (a : Fin m → ℤ) (s : Fin m) :
    paf a (-s) = paf a s := by
  unfold paf
  refine Fintype.sum_equiv (Equiv.subRight s) _ _ ?_
  intro j
  simp only [Equiv.subRight_apply]
  have h1 : j - s + s = j := sub_add_cancel j s
  have h2 : j + (-s) = j - s := sub_eq_add_neg j s |>.symm
  rw [h2, mul_comm, h1]

theorem paf_zero_of_sign {m : ℕ} [NeZero m] {a : Fin m → ℤ}
    (ha : ∀ j, a j = 1 ∨ a j = -1) : paf a 0 = m := by
  unfold paf
  have hsq : ∀ j : Fin m, a j * a (j + 0) = 1 := by
    intro j
    rw [add_zero]
    rcases ha j with h | h <;> simp [h]
  simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem pafSum_zero_of_sign {m : ℕ} [NeZero m] {a b : Fin m → ℤ}
    (ha : ∀ j, a j = 1 ∨ a j = -1) (hb : ∀ j, b j = 1 ∨ b j = -1) :
    pafSum a b 0 = 2 * m := by
  unfold pafSum
  rw [paf_zero_of_sign ha, paf_zero_of_sign hb]
  ring

/-- **Diophantine Obstruction**: Any Ehlich-admissible sign pair `(a, b)` of length `m`
    with `N` nonzero lags satisfying `pafSum a b s = 2` satisfies
    `(seqSum a)^2 + (seqSum b)^2 = 4 * N + 2`. -/
theorem diophantine_sum_sq_of_ehlichAdmissible {m : ℕ} [NeZero m] {a b : Fin m → ℤ}
    (ha : ∀ j, a j = 1 ∨ a j = -1) (hb : ∀ j, b j = 1 ∨ b j = -1)
    (hadm : EhlichAdmissible a b) :
    (seqSum a) ^ 2 + (seqSum b) ^ 2 =
      4 * ((Finset.univ.filter (fun s : Fin m => s ≠ 0 ∧ pafSum a b s = 2)).card : ℤ) + 2 := by
  have hsum : ∑ s : Fin m, pafSum a b s = (seqSum a) ^ 2 + (seqSum b) ^ 2 := by
    unfold pafSum
    rw [Finset.sum_add_distrib, sum_paf_eq_sq_seqSum, sum_paf_eq_sq_seqSum]
  rw [← hsum]
  let Spos := Finset.univ.filter (fun s : Fin m => s ≠ 0 ∧ pafSum a b s = 2)
  let Sneg := Finset.univ.filter (fun s : Fin m => s ≠ 0 ∧ pafSum a b s = -2)
  have hsplit : (Finset.univ : Finset (Fin m)) = insert 0 (Spos ∪ Sneg) := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff, Spos, Sneg]
    by_cases hs : s = 0
    · left; exact hs
    · right
      rcases hadm s hs with h2 | hm2
      · left; exact ⟨hs, h2⟩
      · right; exact ⟨hs, hm2⟩
  have h0not : (0 : Fin m) ∉ Spos ∪ Sneg := by
    simp [Spos, Sneg]
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Spos, Sneg] at hs1 hs2
    omega
  have hcard : Spos.card + Sneg.card + 1 = m := by
    have hcard_univ : (insert (0 : Fin m) (Spos ∪ Sneg)).card = m := by
      rw [← hsplit, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_insert_of_notMem h0not, Finset.card_union_of_disjoint hdisj] at hcard_univ
    omega
  nth_rw 1 [hsplit]
  rw [Finset.sum_insert h0not, Finset.sum_union hdisj]
  have hsum_pos : ∑ s ∈ Spos, pafSum a b s = 2 * (Spos.card : ℤ) := by
    have hconst : ∀ s ∈ Spos, pafSum a b s = 2 := by
      intro s hs; exact (Finset.mem_filter.mp hs).2.2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    ring
  have hsum_neg : ∑ s ∈ Sneg, pafSum a b s = (-2) * (Sneg.card : ℤ) := by
    have hconst : ∀ s ∈ Sneg, pafSum a b s = -2 := by
      intro s hs; exact (Finset.mem_filter.mp hs).2.2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [pafSum_zero_of_sign ha hb, hsum_pos, hsum_neg]
  have hcard_z : (Spos.card : ℤ) + (Sneg.card : ℤ) + 1 = (m : ℤ) := by exact_mod_cast hcard
  linarith

/-- Parity obstruction: `seqSum a + m` is even for any sign sequence `a : Fin m → ℤ`. -/
theorem seqSum_add_length_even {m : ℕ} {a : Fin m → ℤ} (ha : ∀ j, a j = 1 ∨ a j = -1) :
    2 ∣ seqSum a + (m : ℤ) := by
  unfold seqSum
  have hsum : ∑ j : Fin m, (a j + 1) = (∑ j : Fin m, a j) + (m : ℤ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  rw [← hsum]
  refine Finset.dvd_sum fun j _ => ?_
  rcases ha j with h | h <;> simp [h]

/-- **Order Parity Obstruction**: An Ehlich-admissible sign pair `(a, b)` of length `m`
    can only exist when `m` is odd (so `2 * m + 1 ≡ 3 [MOD 4]`); in particular, no
    Ehlich-admissible bordered bicirculant exists for `n ≡ 1 [MOD 4]`. -/
theorem odd_length_of_ehlichAdmissible {m : ℕ} [NeZero m] {a b : Fin m → ℤ}
    (ha : ∀ j, a j = 1 ∨ a j = -1) (hb : ∀ j, b j = 1 ∨ b j = -1)
    (hadm : EhlichAdmissible a b) :
    m % 2 = 1 := by
  have hdio := diophantine_sum_sq_of_ehlichAdmissible ha hb hadm
  rcases seqSum_add_length_even ha with ⟨ka, hka⟩
  rcases seqSum_add_length_even hb with ⟨kb, hkb⟩
  by_contra hm
  have hm_even : m % 2 = 0 := by omega
  rcases Nat.dvd_of_mod_eq_zero hm_even with ⟨r, hr⟩
  have ha_even : 2 ∣ seqSum a := by
    refine ⟨ka - r, ?_⟩
    have hmz : (m : ℤ) = 2 * (r : ℤ) := by exact_mod_cast hr
    linarith
  have hb_even : 2 ∣ seqSum b := by
    refine ⟨kb - r, ?_⟩
    have hmz : (m : ℤ) = 2 * (r : ℤ) := by exact_mod_cast hr
    linarith
  rcases ha_even with ⟨ca, hca⟩
  rcases hb_even with ⟨cb, hcb⟩
  rw [hca, hcb] at hdio
  have h4 : (2 * ca) ^ 2 + (2 * cb) ^ 2 = 4 * (ca ^ 2 + cb ^ 2) := by ring
  rw [h4] at hdio
  omega

end TruthMines.Results.HadamardMaximalDeterminant