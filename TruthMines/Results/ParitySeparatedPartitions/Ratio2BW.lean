module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring
public import TruthMines.Results.ParitySeparatedPartitions.MasterBound
public import TruthMines.Results.ParitySeparatedPartitions.GaussIdentity

/-!
# Proof of Conjecture 10.3 (second part) under Convention (BW)

Proves **Conjecture 10.3 (second part)** of Alanazi–Kalita–Mahanta–Saikia (`arXiv:2611.38934v1`):
under the Ballantine–Welch convention,

`2 * p_ed_ou .bw n < p_ou_ed .bw n` for `n = 23` and all `n ≥ 25`,

together with the sharp boundary failure `p_ou_ed .bw 24 ≤ 2 * p_ed_ou .bw 24`
(where `p_ou_ed .bw 24 = 320 < 322 = 2 * p_ed_ou .bw 24`).

## Proof structure

1. **Exact reduction and partition recurrences**:
   - `p_ed_ou_bw_eq_oddPartCount_pred_add_q_ed_ou_bw`: exact identity
     `p_ed_ou .bw n = oddPartCount (n - 1) + q_ed_ou .bw n` for all `n ≥ 1`.
   - `partCount_eq_pred_add_noOne` and its iterated 2-, 3-, and 5-step forms.
   - Pure-addition reductions from `p_ou_ed_bw_eq_sum_oddPartLenGe`.
2. **Exact bijection for low-length odd partitions**:
   - `oddPartLenLtCount_eq_sum_bounded`: subtracting `1` from each part, halving, and
     conjugating via `gapEquiv` expresses `oddPartLenLtCount j n` exactly as a sum of
     half-weight `boundedPartCount l ((n - l) / 2)` terms.
3. **Large regime (`n ≥ 138`, i.e. `m = n / 2 ≥ 69`)**:
   - Combines the master bound `q_ed_ou .bw n ≤ partCount m`, four-term Gauss lower bounds
     (`oddPartCount_even_ge_4_terms`, `oddPartCount_odd_ge_4_terms`) for `j = 2, 3, 4, 5`,
     and `noOnePartCount_le_partCount_sub_12` (`m - 4 ≥ 65`) via an explicit 1-to-1
     matching leaving `partCount (m - 14)` free to crush `10 * boundedPartCount 4 m`.
   - `10 * boundedPartCount 4 m < boundedPartCount 7 (m - 14)` holds by telescoping polynomial
     bounds for `m ≥ 96` and kernel-verified DP for `69 ≤ m < 96`.
4. **Finite regime (`n = 23`, `25 ≤ n ≤ 137`, and sharp boundary `n = 24`)**:
   - Single-pass kernel-reducible DP computing `oddPartCount`, `q_ed_ou .bw`, and
     `oddPartLenLtCount` (for `j ∈ {2, 3, 4}`), discharged by `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ParitySeparatedPartitions

open scoped BigOperators

/-! ### Section 1: Exact Reduction and Partition Recurrences -/

/-- Exact relation between `p_ed_ou .bw n` and `q_ed_ou .bw n` for all `n ≥ 1`:
`p_ed_ou .bw n = oddPartCount (n - 1) + q_ed_ou .bw n`. -/
theorem p_ed_ou_bw_eq_oddPartCount_pred_add_q_ed_ou_bw {n : ℕ} (hn : 1 ≤ n) :
    p_ed_ou .bw n = oddPartCount (n - 1) + q_ed_ou .bw n := by
  have h1 := p_ed_ou_bw_eq_andrews_add_odd hn
  have h2 := p_ed_ou_andrews_eq_q_ed_ou_andrews n
  have h3 := q_ed_ou_bw_eq_andrews_add_oddGe3 hn
  have h4 := oddPartGe3Count_add_oddPartCount_pred hn
  omega

private theorem boundedPartCount_le_partCount (K n : ℕ) :
    boundedPartCount K n ≤ partCount n := by
  unfold boundedPartCount partCountSet partCount
  rw [← Finset.card_univ]
  exact Finset.card_le_card (Finset.subset_univ _)

/-- One-step partition recurrence: for `k ≥ 1`, `partCount k = partCount (k - 1) + noOnePartCount k`. -/
private theorem partCount_eq_pred_add_noOne {k : ℕ} (hk : 1 ≤ k) :
    partCount k = partCount (k - 1) + noOnePartCount k := by
  unfold partCount noOnePartCount noOneParts
  rw [← Finset.card_univ]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Nat.Partition k))) (p := fun p => 1 ∉ p.parts)
  rw [← hsplit, add_comm]
  congr 1
  rw [← Finset.card_univ]
  refine Finset.card_bij
    (fun p hp =>
      Nat.Partition.partitionWithPartEquiv (a := 1) le_rfl hk
        ⟨p, of_not_not (Finset.mem_filter.mp hp).2⟩)
    ?hi ?inj ?surj
  · intro _ _
    exact Finset.mem_univ _
  · intro p₁ hp₁ p₂ hp₂ h
    have heq := (Nat.Partition.partitionWithPartEquiv (a := 1) le_rfl hk).injective h
    exact congrArg Subtype.val heq
  · intro q _
    let r := (Nat.Partition.partitionWithPartEquiv (a := 1) le_rfl hk).symm q
    refine ⟨r.1, ?_, by simp [r]⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mpr r.2⟩

private theorem partCount_sub_2_add {m : ℕ} (hm : 2 ≤ m) :
    partCount m = partCount (m - 2) + noOnePartCount m + noOnePartCount (m - 1) := by
  have h1 := partCount_eq_pred_add_noOne (k := m) (by omega)
  have h2 := partCount_eq_pred_add_noOne (k := m - 1) (by omega)
  have hsub : m - 1 - 1 = m - 2 := by omega
  rw [hsub] at h2
  omega

private theorem partCount_sub_3_add {m : ℕ} (hm : 3 ≤ m) :
    partCount m =
      partCount (m - 3) + noOnePartCount m + noOnePartCount (m - 1) + noOnePartCount (m - 2) := by
  have h1 := partCount_sub_2_add (m := m) (by omega)
  have h2 := partCount_eq_pred_add_noOne (k := m - 2) (by omega)
  have hsub : m - 2 - 1 = m - 3 := by omega
  rw [hsub] at h2
  omega

private theorem partCount_sub_5_add {m : ℕ} (hm : 5 ≤ m) :
    partCount m =
      partCount (m - 5) + noOnePartCount m + noOnePartCount (m - 1) +
        noOnePartCount (m - 2) + noOnePartCount (m - 3) + noOnePartCount (m - 4) := by
  have h1 := partCount_sub_3_add (m := m) (by omega)
  have h2 := partCount_sub_2_add (m := m - 3) (by omega)
  have hs1 : m - 3 - 1 = m - 4 := by omega
  have hs2 : m - 3 - 2 = m - 5 := by omega
  rw [hs1, hs2] at h2
  omega

private theorem p_ou_ed_bw_ge_5_terms {n : ℕ} (hn : 16 ≤ n) :
    oddPartCount n + oddPartCount (n - 1) +
      oddPartLenGeCount 2 (n - 4) + oddPartLenGeCount 3 (n - 9) +
      oddPartLenGeCount 4 (n - 16) ≤ p_ou_ed .bw n := by
  rw [p_ou_ed_bw_eq_sum_oddPartLenGe n]
  let f : ℕ → ℕ := fun j => if j * j ≤ n then oddPartLenGeCount j (n - j * j) else 0
  have hsub : ({0, 1, 2, 3, 4} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    exact Finset.mem_range.mpr (by omega)
  have hle : (∑ j ∈ ({0, 1, 2, 3, 4} : Finset ℕ), f j) ≤ ∑ j ∈ Finset.range (n + 1), f j :=
    Finset.sum_le_sum_of_subset hsub
  have hsum :
      (∑ j ∈ ({0, 1, 2, 3, 4} : Finset ℕ), f j) =
        oddPartCount n + oddPartCount (n - 1) +
          oddPartLenGeCount 2 (n - 4) + oddPartLenGeCount 3 (n - 9) +
          oddPartLenGeCount 4 (n - 16) := by
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, f]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega)]
    rw [oddPartLenGeCount_zero, oddPartLenGeCount_one (by omega)]
    simp only [mul_zero, Nat.sub_zero, mul_one, Nat.reduceMul]
    omega
  rw [hsum] at hle
  exact hle

private theorem p_ou_ed_bw_ge_6_terms {n : ℕ} (hn : 25 ≤ n) :
    oddPartCount n + oddPartCount (n - 1) +
      oddPartLenGeCount 2 (n - 4) + oddPartLenGeCount 3 (n - 9) +
      oddPartLenGeCount 4 (n - 16) + oddPartLenGeCount 5 (n - 25) ≤ p_ou_ed .bw n := by
  rw [p_ou_ed_bw_eq_sum_oddPartLenGe n]
  let f : ℕ → ℕ := fun j => if j * j ≤ n then oddPartLenGeCount j (n - j * j) else 0
  have hsub : ({0, 1, 2, 3, 4, 5} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    exact Finset.mem_range.mpr (by omega)
  have hle : (∑ j ∈ ({0, 1, 2, 3, 4, 5} : Finset ℕ), f j) ≤ ∑ j ∈ Finset.range (n + 1), f j :=
    Finset.sum_le_sum_of_subset hsub
  have hsum :
      (∑ j ∈ ({0, 1, 2, 3, 4, 5} : Finset ℕ), f j) =
        oddPartCount n + oddPartCount (n - 1) +
          oddPartLenGeCount 2 (n - 4) + oddPartLenGeCount 3 (n - 9) +
          oddPartLenGeCount 4 (n - 16) + oddPartLenGeCount 5 (n - 25) := by
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, f]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), ite_eq_left (by omega)]
    rw [oddPartLenGeCount_zero, oddPartLenGeCount_one (by omega)]
    simp only [mul_zero, Nat.sub_zero, mul_one, Nat.reduceMul]
    omega
  rw [hsum] at hle
  exact hle

private theorem p_ou_ed_bw_eq_5_terms {n : ℕ} (h1 : 16 ≤ n) (h2 : n < 25) :
    p_ou_ed .bw n =
      oddPartCount n + oddPartCount (n - 1) +
        oddPartLenGeCount 2 (n - 4) + oddPartLenGeCount 3 (n - 9) +
        oddPartLenGeCount 4 (n - 16) := by
  rw [p_ou_ed_bw_eq_sum_oddPartLenGe n]
  have hsub : ({0, 1, 2, 3, 4} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_subset hsub]
  · simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega)]
    rw [oddPartLenGeCount_zero, oddPartLenGeCount_one (by omega)]
    simp only [mul_zero, Nat.sub_zero, mul_one, Nat.reduceMul]
    omega
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hge5 : 5 ≤ j := by omega
    have hsq : 25 ≤ j * j := Nat.mul_le_mul hge5 hge5
    rw [ite_eq_right (by omega)]

private theorem ratio2_of_5_terms {n : ℕ} (hn : 16 ≤ n)
    (h :
      oddPartCount (n - 1) + 2 * q_ed_ou .bw n +
          oddPartLenLtCount 2 (n - 4) + oddPartLenLtCount 3 (n - 9) +
          oddPartLenLtCount 4 (n - 16) <
        oddPartCount n + oddPartCount (n - 4) + oddPartCount (n - 9) + oddPartCount (n - 16)) :
    2 * p_ed_ou .bw n < p_ou_ed .bw n := by
  have hped := p_ed_ou_bw_eq_oddPartCount_pred_add_q_ed_ou_bw (n := n) (by omega)
  have hpou := p_ou_ed_bw_ge_5_terms hn
  have h2 := oddPartLenGeCount_add_lt 2 (n - 4)
  have h3 := oddPartLenGeCount_add_lt 3 (n - 9)
  have h4 := oddPartLenGeCount_add_lt 4 (n - 16)
  omega

private theorem ratio2_of_6_terms {n : ℕ} (hn : 25 ≤ n)
    (h :
      2 * q_ed_ou .bw n +
          oddPartLenLtCount 2 (n - 4) + oddPartLenLtCount 3 (n - 9) +
          oddPartLenLtCount 4 (n - 16) + oddPartLenLtCount 5 (n - 25) <
        oddPartCount (n - 4) + oddPartCount (n - 9) +
          oddPartCount (n - 16) + oddPartCount (n - 25)) :
    2 * p_ed_ou .bw n < p_ou_ed .bw n := by
  have hped := p_ed_ou_bw_eq_oddPartCount_pred_add_q_ed_ou_bw (n := n) (by omega)
  have hodd_mono := oddPartGe3Count_add_oddPartCount_pred (n := n) (by omega)
  have hpou := p_ou_ed_bw_ge_6_terms hn
  have h2 := oddPartLenGeCount_add_lt 2 (n - 4)
  have h3 := oddPartLenGeCount_add_lt 3 (n - 9)
  have h4 := oddPartLenGeCount_add_lt 4 (n - 16)
  have h5 := oddPartLenGeCount_add_lt 5 (n - 25)
  omega

/-! ### Section 2: Exact Bijection for Low-Length Odd Partitions -/

/-- Exact count of odd-part partitions of `n` of length `l`: subtracting `1` from each part,
halving, and conjugating via `gapEquiv` bijects them with partitions of `(n - l) / 2` into parts
at most `l`. -/
private theorem card_odds_exact_len (l n : ℕ) :
    ((Nat.Partition.odds n).filter (fun p => p.parts.card = l)).card =
      if l ≤ n ∧ Even (n - l) then boundedPartCount l ((n - l) / 2) else 0 := by
  by_cases hcond : l ≤ n ∧ Even (n - l)
  · rw [ite_eq_left hcond, ← card_boundedSubtype_eq l ((n - l) / 2), ← Fintype.card_coe]
    have h2half : 2 * ((n - l) / 2) + l = n := by
      rcases hcond.2 with ⟨k, hk⟩
      omega
    have hprops :
        ∀ (p : Nat.Partition n)
          (hp : p ∈ (Nat.Partition.odds n).filter (fun p => p.parts.card = l)),
          let w := sortedListEquiv l ⟨p.parts, (Finset.mem_filter.mp hp).2⟩
          (∀ i : Fin l, Odd (w.1 i)) ∧
          (∀ i : Fin l, (hi : i.1 + 1 < l) → w.1 ⟨i.1 + 1, hi⟩ / 2 ≤ w.1 i / 2) ∧
          (∑ i : Fin l, w.1 i / 2) = (n - l) / 2 := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hodd, hcard⟩
      simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
        true_and] at hodd
      dsimp only
      set w := sortedListEquiv l ⟨p.parts, hcard⟩
      have hw_odd : ∀ i : Fin l, Odd (w.1 i) := fun i =>
        Nat.not_even_iff_odd.mp
          (hodd (w.1 i) ((sortedListEquiv_mem l ⟨p.parts, hcard⟩ _).mpr ⟨i, rfl⟩))
      refine ⟨hw_odd, fun i hi => Nat.div_le_div_right (w.2 i hi), ?_⟩
      have hw_sum : (∑ i : Fin l, w.1 i) = n :=
        (sortedListEquiv_sum l ⟨p.parts, hcard⟩).trans p.parts_sum
      have hw_eq : ∀ i : Fin l, w.1 i = 2 * (w.1 i / 2) + 1 := by
        intro i
        rcases hw_odd i with ⟨k, hk⟩
        omega
      have hsum2 : n = 2 * (∑ i : Fin l, w.1 i / 2) + l := by
        calc
          n = ∑ i : Fin l, w.1 i := hw_sum.symm
          _ = ∑ i : Fin l, (2 * (w.1 i / 2) + 1) := Finset.sum_congr rfl fun i _ => hw_eq i
          _ = (∑ i : Fin l, 2 * (w.1 i / 2)) + ∑ _i : Fin l, 1 := Finset.sum_add_distrib
          _ = 2 * (∑ i : Fin l, w.1 i / 2) + l := by
                rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul, mul_one]
      omega
    let toBounded :
        {p // p ∈ (Nat.Partition.odds n).filter (fun p => p.parts.card = l)} →
        {q : Nat.Partition ((n - l) / 2) // ∀ x ∈ q.parts, x ≤ l} := fun p =>
      let w := sortedListEquiv l ⟨p.1.parts, (Finset.mem_filter.mp p.2).2⟩
      let hp := hprops p.1 p.2
      gapEquiv l ((n - l) / 2) ⟨fun i => w.1 i / 2, ⟨hp.2.1, hp.2.2⟩⟩
    refine Fintype.card_congr (Equiv.ofBijective toBounded ⟨?inj, ?surj⟩)
    · intro p₁ p₂ hEq
      have hvec := (gapEquiv l ((n - l) / 2)).injective hEq
      have hval := congrArg Subtype.val hvec
      have hodd1 := (hprops p₁.1 p₁.2).1
      have hodd2 := (hprops p₂.1 p₂.2).1
      have hw_eq :
          sortedListEquiv l ⟨p₁.1.parts, (Finset.mem_filter.mp p₁.2).2⟩ =
            sortedListEquiv l ⟨p₂.1.parts, (Finset.mem_filter.mp p₂.2).2⟩ := by
        apply Subtype.ext
        funext i
        have hdiv : (sortedListEquiv l ⟨p₁.1.parts, (Finset.mem_filter.mp p₁.2).2⟩).1 i / 2 =
            (sortedListEquiv l ⟨p₂.1.parts, (Finset.mem_filter.mp p₂.2).2⟩).1 i / 2 :=
          congrFun hval i
        rcases hodd1 i with ⟨k1, hk1⟩
        rcases hodd2 i with ⟨k2, hk2⟩
        omega
      have hs := (sortedListEquiv l).injective hw_eq
      exact Subtype.ext (Nat.Partition.ext (congrArg Subtype.val hs))
    · intro q
      let v := (gapEquiv l ((n - l) / 2)).symm q
      let w : Fin l → ℕ := fun i => 2 * v.1 i + 1
      have hw_dec : ∀ i : Fin l, (hi : i.1 + 1 < l) → w ⟨i.1 + 1, hi⟩ ≤ w i := by
        intro i hi
        have hv := v.2.1 i hi
        dsimp only [w]
        omega
      let s := (sortedListEquiv l).symm ⟨w, hw_dec⟩
      have hs_sort : (sortedListEquiv l s).1 = w :=
        congrArg Subtype.val ((sortedListEquiv l).apply_symm_apply ⟨w, hw_dec⟩)
      have hs_odd : ∀ x ∈ s.1, Odd x := by
        intro x hx
        rcases (sortedListEquiv_mem l s x).mp hx with ⟨i, hi⟩
        rw [hs_sort] at hi
        exact ⟨v.1 i, by dsimp only [w] at hi; omega⟩
      have hs_sum : s.1.sum = n := by
        rw [← sortedListEquiv_sum l s, hs_sort]
        calc
          (∑ i : Fin l, (2 * v.1 i + 1))
              = (∑ i : Fin l, 2 * v.1 i) + ∑ _i : Fin l, 1 := Finset.sum_add_distrib
          _ = 2 * (∑ i : Fin l, v.1 i) + l := by
                rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul, mul_one]
          _ = 2 * ((n - l) / 2) + l := by rw [v.2.2]
          _ = n := h2half
      let p : Nat.Partition n :=
        { parts := s.1
          parts_pos := fun hx => by
            rcases hs_odd _ hx with ⟨k, hk⟩
            omega
          parts_sum := hs_sum }
      have hp_mem : p ∈ (Nat.Partition.odds n).filter (fun p => p.parts.card = l) := by
        rw [Finset.mem_filter]
        refine ⟨?_, s.2⟩
        simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
          Finset.mem_univ, true_and]
        intro x hx
        exact Nat.not_even_iff_odd.mpr (hs_odd x hx)
      refine ⟨⟨p, hp_mem⟩, ?_⟩
      dsimp only [toBounded]
      conv_rhs => rw [← (gapEquiv l ((n - l) / 2)).apply_symm_apply q]
      congr 1
      apply Subtype.ext
      funext i
      dsimp only
      have hs_eq : (⟨p.parts, (Finset.mem_filter.mp hp_mem).2⟩ : {t : Multiset ℕ // t.card = l}) =
          s := Subtype.ext rfl
      rw [hs_eq, hs_sort]
      change (2 * v.1 i + 1) / 2 = v.1 i
      omega
  · rw [ite_eq_right hcond]
    suffices hEmp : ((Nat.Partition.odds n).filter (fun p => p.parts.card = l)) = ∅ by
      rw [hEmp, Finset.card_empty]
    ext p
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hodd hcard
    simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
      true_and] at hodd
    let w := sortedListEquiv l ⟨p.parts, hcard⟩
    have hw_odd : ∀ i : Fin l, Odd (w.1 i) := fun i =>
      Nat.not_even_iff_odd.mp
        (hodd (w.1 i) ((sortedListEquiv_mem l ⟨p.parts, hcard⟩ _).mpr ⟨i, rfl⟩))
    have hw_sum : (∑ i : Fin l, w.1 i) = n :=
      (sortedListEquiv_sum l ⟨p.parts, hcard⟩).trans p.parts_sum
    have hsum2 : n = 2 * (∑ i : Fin l, w.1 i / 2) + l := by
      calc
        n = ∑ i : Fin l, w.1 i := hw_sum.symm
        _ = ∑ i : Fin l, (2 * (w.1 i / 2) + 1) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rcases hw_odd i with ⟨k, hk⟩
              omega
        _ = (∑ i : Fin l, 2 * (w.1 i / 2)) + ∑ _i : Fin l, 1 := Finset.sum_add_distrib
        _ = 2 * (∑ i : Fin l, w.1 i / 2) + l := by
              rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, mul_one]
    exact hcond ⟨by omega, ⟨∑ i : Fin l, w.1 i / 2, by omega⟩⟩

/-- Exact formula expressing `oddPartLenLtCount j n` in terms of half-weight bounded partitions. -/
theorem oddPartLenLtCount_eq_sum_bounded (j n : ℕ) :
    oddPartLenLtCount j n =
      ∑ l ∈ Finset.range j,
        if l ≤ n ∧ Even (n - l) then boundedPartCount l ((n - l) / 2) else 0 := by
  unfold oddPartLenLtCount
  have hmaps : ∀ p ∈ oddPartLenLt j n, p.parts.card ∈ Finset.range j := fun p hp =>
    Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlt : l < j := Finset.mem_range.mp hl
  have hfilt :
      (oddPartLenLt j n).filter (fun p => p.parts.card = l) =
        (Nat.Partition.odds n).filter (fun p => p.parts.card = l) := by
    ext p
    simp only [oddPartLenLt, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, hc⟩
      exact ⟨hp, hc⟩
    · rintro ⟨hp, hc⟩
      exact ⟨⟨hp, by omega⟩, hc⟩
  rw [hfilt, card_odds_exact_len]

/-- Half-weight upper bound on `oddPartLenLtCount j n` for `n ≥ 1`. -/
private theorem oddPartLenLtCount_le_pred_mul_bounded_half {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    oddPartLenLtCount j n ≤ (j - 1) * boundedPartCount (j - 1) (n / 2) := by
  cases j with
  | zero =>
    simp [oddPartLenLtCount_eq_sum_bounded]
  | succ j' =>
    rw [oddPartLenLtCount_eq_sum_bounded, Finset.sum_range_succ']
    have h0 :
        (if 0 ≤ n ∧ Even (n - 0) then boundedPartCount 0 ((n - 0) / 2) else 0) = 0 := by
      split_ifs with h
      · rcases h.2 with ⟨k, hk⟩
        have hpos : n / 2 ≠ 0 := by omega
        unfold boundedPartCount
        have hIcc : Finset.Icc 1 0 = ∅ := by simp
        rw [Nat.sub_zero, hIcc, partCountSet_empty, ite_eq_right hpos]
      · rfl
    rw [h0, add_zero]
    simp only [Nat.add_sub_cancel]
    calc
      (∑ l ∈ Finset.range j',
          if l + 1 ≤ n ∧ Even (n - (l + 1)) then
            boundedPartCount (l + 1) ((n - (l + 1)) / 2)
          else 0)
          ≤ ∑ _l ∈ Finset.range j', boundedPartCount j' (n / 2) := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hlt : l < j' := Finset.mem_range.mp hl
            split_ifs
            · exact (boundedPartCount_mono_K (by omega) _).trans
                (boundedPartCount_mono_n (by omega) (by omega))
            · exact Nat.zero_le _
      _ = j' * boundedPartCount j' (n / 2) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ### Section 3: Large Regime (`n ≥ 138`, i.e. `m = n / 2 ≥ 69`) -/

/-- Telescoping bound: `10 * boundedPartCount 4 m < boundedPartCount 7 (m - 14)` for `m ≥ 96`. -/
private theorem bounded4_mul_10_lt_bounded7_large {m : ℕ} (hm : 96 ≤ m) :
    10 * boundedPartCount 4 m < boundedPartCount 7 (m - 14) := by
  set t := m - 14
  have ht : 82 ≤ t := by omega
  set C4 := Nat.factorial 3 * Nat.factorial 4
  set C7 := Nat.factorial 6 * Nat.factorial 7
  have hC7_pos : 0 < C7 := Nat.mul_pos (Nat.factorial_pos 6) (Nat.factorial_pos 7)
  have hfact : C7 = 25200 * C4 := by decide
  have hub : C4 * boundedPartCount 4 m ≤ (t + 24) ^ 3 := by
    have h := boundedPartCount_telescoping_ub (K := 4) (by decide) m
    have harg : m + 4 * (4 + 1) / 2 = t + 24 := by omega
    simpa [C4, harg] using h
  have hlb : t ^ 6 ≤ C7 * boundedPartCount 7 t := by
    simpa [C7] using boundedPartCount_telescoping_lb (K := 7) (by decide) t
  have hlin : 82 * (t + 24) ≤ 106 * t := by omega
  have hpow3 : 82 ^ 3 * (t + 24) ^ 3 ≤ 106 ^ 3 * t ^ 3 := by
    calc
      82 ^ 3 * (t + 24) ^ 3 = (82 * (t + 24)) ^ 3 := by ring
      _ ≤ (106 * t) ^ 3 := Nat.pow_le_pow_left hlin 3
      _ = 106 ^ 3 * t ^ 3 := by ring
  have hconst : 252000 * 106 ^ 3 < 82 ^ 6 := by decide
  have ht3_pos : 0 < t ^ 3 := Nat.pow_pos (by omega)
  have ht3_ge : 82 ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left ht 3
  have hstrict : 82 ^ 3 * (C7 * (10 * boundedPartCount 4 m)) < 82 ^ 3 * (C7 * boundedPartCount 7 t) := by
    calc
      82 ^ 3 * (C7 * (10 * boundedPartCount 4 m))
          = 252000 * (82 ^ 3 * (C4 * boundedPartCount 4 m)) := by rw [hfact]; ring
      _ ≤ 252000 * (82 ^ 3 * (t + 24) ^ 3) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hub)
      _ ≤ 252000 * (106 ^ 3 * t ^ 3) := Nat.mul_le_mul_left _ hpow3
      _ = (252000 * 106 ^ 3) * t ^ 3 := by ring
      _ < 82 ^ 6 * t ^ 3 := Nat.mul_lt_mul_of_pos_right hconst ht3_pos
      _ = 82 ^ 3 * (82 ^ 3 * t ^ 3) := by ring
      _ ≤ 82 ^ 3 * (t ^ 3 * t ^ 3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht3_ge)
      _ = 82 ^ 3 * t ^ 6 := by ring
      _ ≤ 82 ^ 3 * (C7 * boundedPartCount 7 t) := Nat.mul_le_mul_left _ hlb
  have h1 := Nat.lt_of_mul_lt_mul_left hstrict
  exact Nat.lt_of_mul_lt_mul_left h1

/-- Kernel-reducible check verifying `10 * boundedPartCount 4 m < boundedPartCount 7 (m - 14)`
for all `m ∈ [base, base + len - 1]`. -/
private def checkDeficitRange (base len N : ℕ) : Bool :=
  let b4 := dpBoundedList 4 N
  let b7 := dpBoundedList 7 N
  (List.range len).all (fun i =>
    let m := base + i
    decide (10 * b4[m]! < b7[m - 14]!))

private theorem checkDeficit69To95_eq_true : checkDeficitRange 69 27 95 = true := by
  decide +kernel

private theorem bounded4_mul_10_lt_bounded7_of_check {base len N m : ℕ}
    (hchk : checkDeficitRange base len N = true)
    (hbound : base + len ≤ N + 1) (hm1 : base ≤ m) (hm2 : m < base + len) :
    10 * boundedPartCount 4 m < boundedPartCount 7 (m - 14) := by
  unfold checkDeficitRange at hchk
  rw [List.all_eq_true] at hchk
  have hmem : m - base ∈ List.range len := List.mem_range.mpr (by omega)
  have h := hchk (m - base) hmem
  simp only [decide_eq_true_eq] at h
  have hadd : base + (m - base) = m := by omega
  rw [hadd] at h
  rw [dpBoundedList_getElem_eq_boundedPartCount 4 (by omega),
    dpBoundedList_getElem_eq_boundedPartCount 7 (by omega)] at h
  exact h

private theorem bounded4_mul_10_lt_partCount_sub_14 {m : ℕ} (hm : 69 ≤ m) :
    10 * boundedPartCount 4 m < partCount (m - 14) := by
  have hlt : 10 * boundedPartCount 4 m < boundedPartCount 7 (m - 14) := by
    by_cases h96 : 96 ≤ m
    · exact bounded4_mul_10_lt_bounded7_large h96
    · exact bounded4_mul_10_lt_bounded7_of_check checkDeficit69To95_eq_true (by decide) hm (by omega)
  exact lt_of_lt_of_le hlt (boundedPartCount_le_partCount 7 (m - 14))

private theorem sum_4_deficits_lt_partCount_sub_14 {n m : ℕ} (hm : 69 ≤ m) (hn1 : 26 ≤ n)
    (hn2 : n ≤ 2 * m + 1) :
    oddPartLenLtCount 2 (n - 4) + oddPartLenLtCount 3 (n - 9) +
      oddPartLenLtCount 4 (n - 16) + oddPartLenLtCount 5 (n - 25) <
        partCount (m - 14) := by
  have h2 : oddPartLenLtCount 2 (n - 4) ≤ 1 * boundedPartCount 4 m := by
    refine (oddPartLenLtCount_le_pred_mul_bounded_half (by omega) 2).trans ?_
    exact Nat.mul_le_mul_left 1
      ((boundedPartCount_mono_K (by decide : 1 ≤ 4) _).trans
        (boundedPartCount_mono_n (by decide : 1 ≤ 4) (by omega)))
  have h3 : oddPartLenLtCount 3 (n - 9) ≤ 2 * boundedPartCount 4 m := by
    refine (oddPartLenLtCount_le_pred_mul_bounded_half (by omega) 3).trans ?_
    exact Nat.mul_le_mul_left 2
      ((boundedPartCount_mono_K (by decide : 2 ≤ 4) _).trans
        (boundedPartCount_mono_n (by decide : 1 ≤ 4) (by omega)))
  have h4 : oddPartLenLtCount 4 (n - 16) ≤ 3 * boundedPartCount 4 m := by
    refine (oddPartLenLtCount_le_pred_mul_bounded_half (by omega) 4).trans ?_
    exact Nat.mul_le_mul_left 3
      ((boundedPartCount_mono_K (by decide : 3 ≤ 4) _).trans
        (boundedPartCount_mono_n (by decide : 1 ≤ 4) (by omega)))
  have h5 : oddPartLenLtCount 5 (n - 25) ≤ 4 * boundedPartCount 4 m := by
    refine (oddPartLenLtCount_le_pred_mul_bounded_half (by omega) 5).trans ?_
    exact Nat.mul_le_mul_left 4 (boundedPartCount_mono_n (by decide : 1 ≤ 4) (by omega))
  have h10 := bounded4_mul_10_lt_partCount_sub_14 hm
  omega

/-- Large even case: `2 * p_ed_ou .bw (2 * m) < p_ou_ed .bw (2 * m)` for all `m ≥ 69`. -/
private theorem conjecture_ratio2_bw_large_even {m : ℕ} (hm : 69 ≤ m) :
    2 * p_ed_ou .bw (2 * m) < p_ou_ed .bw (2 * m) := by
  refine ratio2_of_6_terms (by omega) ?_
  have hq := q_ed_ou_bw_even_le_partCount m (by omega)
  have hp2 := partCount_sub_2_add (m := m) (by omega)
  have hp5 := partCount_sub_5_add (m := m) (by omega)
  have hg2 : partCount (m - 2) + partCount (m - 5) + partCount (m - 7) ≤ oddPartCount (2 * m - 4) := by
    have h := oddPartCount_even_ge_4_terms (m - 2)
    have harg : 2 * (m - 2) = 2 * m - 4 := by omega
    have hs1 : m - 2 - 3 = m - 5 := by omega
    have hs2 : m - 2 - 5 = m - 7 := by omega
    rw [harg, ite_eq_left (by omega), ite_eq_left (by omega), hs1, hs2] at h
    omega
  have hg3 : partCount (m - 5) + partCount (m - 6) + partCount (m - 12) ≤ oddPartCount (2 * m - 9) := by
    have h := oddPartCount_odd_ge_4_terms (m - 5)
    have harg : 2 * (m - 5) + 1 = 2 * m - 9 := by omega
    have hs1 : m - 5 - 1 = m - 6 := by omega
    have hs2 : m - 5 - 7 = m - 12 := by omega
    rw [harg, ite_eq_left (by omega), ite_eq_left (by omega), hs1, hs2] at h
    omega
  have hg4 : partCount (m - 8) + partCount (m - 11) + partCount (m - 13) ≤ oddPartCount (2 * m - 16) := by
    have h := oddPartCount_even_ge_4_terms (m - 8)
    have harg : 2 * (m - 8) = 2 * m - 16 := by omega
    have hs1 : m - 8 - 3 = m - 11 := by omega
    have hs2 : m - 8 - 5 = m - 13 := by omega
    rw [harg, ite_eq_left (by omega), ite_eq_left (by omega), hs1, hs2] at h
    omega
  have hg5 : partCount (m - 13) + partCount (m - 14) ≤ oddPartCount (2 * m - 25) := by
    have h := oddPartCount_odd_ge_4_terms (m - 13)
    have harg : 2 * (m - 13) + 1 = 2 * m - 25 := by omega
    have hs1 : m - 13 - 1 = m - 14 := by omega
    rw [harg, ite_eq_left (by omega), hs1] at h
    omega
  have hn0a : noOnePartCount m ≤ partCount (m - 5) :=
    (noOnePartCount_le_partCount_sub_12 (by omega)).trans (partCount_mono (by omega))
  have hn0b : noOnePartCount m ≤ partCount (m - 6) :=
    (noOnePartCount_le_partCount_sub_12 (by omega)).trans (partCount_mono (by omega))
  have hn1a : noOnePartCount (m - 1) ≤ partCount (m - 7) :=
    (noOnePartCount_le_partCount_sub_12 (by omega)).trans (partCount_mono (by omega))
  have hn1b : noOnePartCount (m - 1) ≤ partCount (m - 8) :=
    (noOnePartCount_le_partCount_sub_12 (by omega)).trans (partCount_mono (by omega))
  have hn2 : noOnePartCount (m - 2) ≤ partCount (m - 11) :=
    (noOnePartCount_le_partCount_sub_12 (by omega)).trans (partCount_mono (by omega))
  have hn3 : noOnePartCount (m - 3) ≤ partCount (m - 12) :=
    (noOnePartCount_le_partCount_sub_12 (by omega)).trans (partCount_mono (by omega))
  have hn4 : noOnePartCount (m - 4) ≤ partCount (m - 13) :=
    (noOnePartCount_le_partCount_sub_12 (by omega)).trans (partCount_mono (by omega))
  have hdef := sum_4_deficits_lt_partCount_sub_14 (n := 2 * m) hm (by omega) (by omega)
  omega

/-- Large odd case: `2 * p_ed_ou .bw (2 * m + 1) < p_ou_ed .bw (2 * m + 1)` for all `m ≥ 69`. -/
private theorem conjecture_ratio2_bw_large_odd {m : ℕ} (hm : 69 ≤ m) :
    2 * p_ed_ou .bw (2 * m + 1) < p_ou_ed .bw (2 * m + 1) := by
  refine ratio2_of_6_terms (by omega) ?_
  have hq := q_ed_ou_bw_odd_le_partCount m
  have hp2 := partCount_sub_2_add (m := m) (by omega)
  have hp3 := partCount_sub_3_add (m := m) (by omega)
  have hg2 : partCount (m - 2) + partCount (m - 3) + partCount (m - 9) + partCount (m - 12) ≤
      oddPartCount (2 * m + 1 - 4) := by
    have h := oddPartCount_odd_ge_4_terms (m - 2)
    have harg : 2 * (m - 2) + 1 = 2 * m + 1 - 4 := by omega
    have hs1 : m - 2 - 1 = m - 3 := by omega
    have hs2 : m - 2 - 7 = m - 9 := by omega
    have hs3 : m - 2 - 10 = m - 12 := by omega
    rw [harg, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), hs1, hs2, hs3] at h
    exact h
  have hg3 : partCount (m - 4) + partCount (m - 7) + partCount (m - 9) ≤
      oddPartCount (2 * m + 1 - 9) := by
    have h := oddPartCount_even_ge_4_terms (m - 4)
    have harg : 2 * (m - 4) = 2 * m + 1 - 9 := by omega
    have hs1 : m - 4 - 3 = m - 7 := by omega
    have hs2 : m - 4 - 5 = m - 9 := by omega
    rw [harg, ite_eq_left (by omega), ite_eq_left (by omega), hs1, hs2] at h
    omega
  have hg4 : partCount (m - 8) + partCount (m - 9) ≤ oddPartCount (2 * m + 1 - 16) := by
    have h := oddPartCount_odd_ge_4_terms (m - 8)
    have harg : 2 * (m - 8) + 1 = 2 * m + 1 - 16 := by omega
    have hs1 : m - 8 - 1 = m - 9 := by omega
    rw [harg, ite_eq_left (by omega), hs1] at h
    omega
  have hg5 : partCount (m - 12) ≤ oddPartCount (2 * m + 1 - 25) := by
    have h := oddPartCount_even_ge_4_terms (m - 12)
    have harg : 2 * (m - 12) = 2 * m + 1 - 25 := by omega
    rw [harg] at h
    omega
  have hn0a : noOnePartCount m ≤ partCount (m - 4) :=
    (noOnePartCount_le_partCount_sub_12 (by omega)).trans (partCount_mono (by omega))
  have hn0b : noOnePartCount m ≤ partCount (m - 7) :=
    (noOnePartCount_le_partCount_sub_12 (by omega)).trans (partCount_mono (by omega))
  have hn1a : noOnePartCount (m - 1) ≤ partCount (m - 8) :=
    (noOnePartCount_le_partCount_sub_12 (by omega)).trans (partCount_mono (by omega))
  have hn1b : noOnePartCount (m - 1) ≤ partCount (m - 9) :=
    (noOnePartCount_le_partCount_sub_12 (by omega)).trans (partCount_mono (by omega))
  have hn2 : noOnePartCount (m - 2) ≤ partCount (m - 9) :=
    (noOnePartCount_le_partCount_sub_12 (by omega)).trans (partCount_mono (by omega))
  have hslack : partCount (m - 14) ≤ partCount (m - 9) := partCount_mono (by omega)
  have hdef := sum_4_deficits_lt_partCount_sub_14 (n := 2 * m + 1) hm (by omega) (by omega)
  omega

private theorem conjecture_ratio2_bw_large {n : ℕ} (hn : 138 ≤ n) :
    2 * p_ed_ou .bw n < p_ou_ed .bw n := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hEq : m + m = 2 * m := by ring
    rw [hEq]
    exact conjecture_ratio2_bw_large_even (by omega)
  · exact conjecture_ratio2_bw_large_odd (by omega)

/-! ### Section 4: Kernel-Verified DP for Small `n` (`n = 23`, `25 ≤ n ≤ 137`, and `n = 24`) -/

private theorem range'_one_succ (K : ℕ) :
    List.range' 1 (K + 1) = List.range' 1 K ++ [K + 1] := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.length_range'] at h1
  by_cases hi : i < K
  · rw [List.getElem_append_left (by simp [hi])]
    simp
  · have hiK : i = K := by omega
    subst hiK
    rw [List.getElem_append_right (by simp)]
    simp [add_comm]

private theorem dpBoundedList_zero (N : ℕ) :
    dpBoundedList 0 N = dpInitList N := rfl

private theorem dpBoundedList_succ (K N : ℕ) :
    dpBoundedList (K + 1) N = dpAddPartList (K + 1) (dpBoundedList K N) := by
  unfold dpBoundedList dpPartsList
  rw [range'_one_succ K, List.foldl_append]
  rfl

private theorem dpBoundedList_length (K N : ℕ) :
    (dpBoundedList K N).length = N + 1 := by
  unfold dpBoundedList
  refine dpPartsList_length List.nodup_range' ?_ N
  intro a ha
  rw [List.mem_range'] at ha
  omega

/-- List of odd part sizes `1, 3, ..., ≤ N`. -/
private def oddPartsList (N : ℕ) : List ℕ :=
  (List.range ((N + 1) / 2)).map (fun k => 2 * k + 1)

/-- DP table `[oddPartCount 0, ..., oddPartCount N]`. -/
private def dpOddsList (N : ℕ) : List ℕ :=
  dpPartsList (oddPartsList N) N

private theorem oddPartsList_nodup (N : ℕ) : (oddPartsList N).Nodup :=
  List.Nodup.map (fun _ _ h => by omega) List.nodup_range

private theorem oddPartsList_pos (N : ℕ) : ∀ a ∈ oddPartsList N, 0 < a := by
  intro a ha
  rcases List.mem_map.mp ha with ⟨k, _, rfl⟩
  omega

private theorem dpOddsList_getElem_eq_oddPartCount {N n : ℕ} (hn : n ≤ N) :
    (dpOddsList N)[n]! = oddPartCount n := by
  unfold dpOddsList
  rw [dpList_getElem_eq_partCountSet (oddPartsList_nodup N) (oddPartsList_pos N) hn]
  unfold partCountSet oddPartCount
  congr 1
  ext p
  simp only [partsInFinset, Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
    Finset.mem_univ, true_and, List.mem_toFinset, oddPartsList, List.mem_map, List.mem_range]
  constructor
  · intro h i hi
    rcases h i hi with ⟨k, _, rfl⟩
    intro ⟨r, hr⟩
    omega
  · intro h i hi
    have hle : i ≤ n := Nat.Partition.le_of_mem_parts hi
    rcases Nat.not_even_iff_odd.mp (h i hi) with ⟨k, hk⟩
    exact ⟨k, by omega, by omega⟩

/-- Elementwise addition truncated to the length of the accumulator `acc`. -/
private def listAddTrunc : List ℕ → List ℕ → List ℕ
  | _, [] => []
  | [], acc => acc
  | x :: xs, a :: acc => (x + a) :: listAddTrunc xs acc

private def addShiftedGo : ℕ → List ℕ → List ℕ → List ℕ
  | 0, src, acc => listAddTrunc src acc
  | _ + 1, _, [] => []
  | E + 1, src, a :: acc => a :: addShiftedGo E src acc

/-- Add `src` shifted right by `E` into `acc`, skipping in `O(1)` when `M < E`. -/
private def addShifted (M E : ℕ) (src acc : List ℕ) : List ℕ :=
  if E ≤ M then addShiftedGo E src acc else acc

private theorem listAddTrunc_length (src acc : List ℕ) :
    (listAddTrunc src acc).length = acc.length := by
  induction acc generalizing src with
  | nil => simp [listAddTrunc]
  | cons a acc ih =>
    cases src with
    | nil => simp [listAddTrunc]
    | cons x xs => simp [listAddTrunc, ih]

private theorem listAddTrunc_getElem! (src acc : List ℕ) (m : ℕ)
    (hm : m < acc.length) (hsrc : acc.length ≤ src.length) :
    (listAddTrunc src acc)[m]! = acc[m]! + src[m]! := by
  induction m generalizing src acc with
  | zero =>
    cases acc with
    | nil => simp at hm
    | cons a acc =>
      cases src with
      | nil => simp at hsrc
      | cons x xs =>
        simp [listAddTrunc]
        omega
  | succ m ih =>
    cases acc with
    | nil => simp at hm
    | cons a acc =>
      cases src with
      | nil => simp at hsrc
      | cons x xs =>
        simp only [listAddTrunc, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ]
        have h := ih xs acc (by simp at hm; omega) (by simp at hsrc; omega)
        simpa [List.getElem!_eq_getElem?_getD] using h

private theorem addShiftedGo_length (E : ℕ) (src acc : List ℕ) :
    (addShiftedGo E src acc).length = acc.length := by
  induction E generalizing acc with
  | zero => exact listAddTrunc_length src acc
  | succ E ih =>
    cases acc with
    | nil => simp [addShiftedGo]
    | cons a acc => simp [addShiftedGo, ih]

private theorem addShiftedGo_getElem! (E : ℕ) (src acc : List ℕ) (m : ℕ)
    (hm : m < acc.length) (hsrc : acc.length ≤ src.length) :
    (addShiftedGo E src acc)[m]! = acc[m]! + if E ≤ m then src[m - E]! else 0 := by
  induction E generalizing acc m with
  | zero =>
    simpa [addShiftedGo] using listAddTrunc_getElem! src acc m hm hsrc
  | succ E ih =>
    cases acc with
    | nil => simp at hm
    | cons a acc =>
      cases m with
      | zero => simp [addShiftedGo]
      | succ m =>
        simp only [addShiftedGo, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ]
        have h := ih acc m (by simp at hm; omega) (by simp at hsrc; omega)
        have hsub : m + 1 - (E + 1) = m - E := by omega
        have hle : (E + 1 ≤ m + 1) ↔ (E ≤ m) := by omega
        simpa [List.getElem!_eq_getElem?_getD, hsub, hle] using h

private theorem addShifted_length (M E : ℕ) (src acc : List ℕ) :
    (addShifted M E src acc).length = acc.length := by
  unfold addShifted
  split_ifs
  · exact addShiftedGo_length E src acc
  · rfl

private theorem addShifted_getElem! (M E : ℕ) (src acc : List ℕ) (m : ℕ)
    (hm : m ≤ M) (hacc : acc.length = M + 1) (hsrc : src.length = M + 1) :
    (addShifted M E src acc)[m]! = acc[m]! + if E ≤ m then src[m - E]! else 0 := by
  unfold addShifted
  split_ifs with hEM hEm
  · have h := addShiftedGo_getElem! E src acc m (by omega) (by omega)
    simpa [hEm] using h
  · have h := addShiftedGo_getElem! E src acc m (by omega) (by omega)
    simpa [hEm] using h
  · omega
  · omega

private def addExpsDP (M : ℕ) (es : List ℕ) (src acc : List ℕ) : List ℕ :=
  es.foldl (fun a E => addShifted M E src a) acc

private theorem addExpsDP_length (M : ℕ) (es : List ℕ) (src acc : List ℕ) :
    (addExpsDP M es src acc).length = acc.length := by
  unfold addExpsDP
  induction es generalizing acc with
  | nil => rfl
  | cons E es ih =>
    simp only [List.foldl_cons, ih, addShifted_length]

private theorem addExpsDP_getElem! (M : ℕ) (es : List ℕ) (src acc : List ℕ) (m : ℕ)
    (hm : m ≤ M) (hacc : acc.length = M + 1) (hsrc : src.length = M + 1) :
    (addExpsDP M es src acc)[m]! =
      acc[m]! + (es.map (fun E => if E ≤ m then src[m - E]! else 0)).sum := by
  unfold addExpsDP
  induction es generalizing acc with
  | nil => simp
  | cons E es ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hlen : (addShifted M E src acc).length = M + 1 := by
      rw [addShifted_length, hacc]
    rw [ih (addShifted M E src acc) hlen, addShifted_getElem! M E src acc m hm hacc hsrc]
    omega

private theorem list_sum_map_range (k : ℕ) (f : ℕ → ℕ) :
    ((List.range k).map f).sum = ∑ t ∈ Finset.range k, f t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

/-- Exponent list for the `L`-th block of `q_ed_ou .bw (2 * m)`. -/
private def qEvenExps (L : ℕ) : List ℕ :=
  (if L % 2 = 0 then [3 * (L / 2)] else []) ++
    (List.range ((L + 1) / 2)).map (fun t => (L - 2 * t) * (L + 2 * t + 1) / 2 + t)

/-- Exponent list for the `L`-th block of `q_ed_ou .bw (2 * m + 1)`. -/
private def qOddExps (L : ℕ) : List ℕ :=
  (if L % 2 = 1 then [3 * ((L - 1) / 2) + 1] else []) ++
    (List.range (L / 2)).map (fun t => (L - 2 * t - 1) * (L + 2 * t + 2) / 2 + t)

/-- Exact `L`-th summand of `q_ed_ou_bw_even_eq_sum_bounded`. -/
private def qEvenTerm (L m : ℕ) : ℕ :=
  (if Even L ∧ 3 * (L / 2) ≤ m then boundedPartCount L (m - 3 * (L / 2)) else 0) +
    ∑ t ∈ Finset.range ((L + 1) / 2),
      let E := (L - 2 * t) * (L + 2 * t + 1) / 2 + t
      if E ≤ m then boundedPartCount L (m - E) else 0

/-- Exact `L`-th summand of `q_ed_ou_bw_odd_eq_sum_bounded`. -/
private def qOddTerm (L m : ℕ) : ℕ :=
  (if Odd L ∧ 3 * ((L - 1) / 2) + 1 ≤ m then
      boundedPartCount L (m - (3 * ((L - 1) / 2) + 1)) else 0) +
    ∑ t ∈ Finset.range (L / 2),
      let E := (L - 2 * t - 1) * (L + 2 * t + 2) / 2 + t
      if E ≤ m then boundedPartCount L (m - E) else 0

private theorem qEvenTerm_eq_map_sum {L M m : ℕ} (hm : m ≤ M) :
    ((qEvenExps L).map (fun E => if E ≤ m then (dpBoundedList L M)[m - E]! else 0)).sum =
      qEvenTerm L m := by
  unfold qEvenExps qEvenTerm
  rw [List.map_append, List.sum_append, List.map_map, list_sum_map_range]
  congr 1
  · by_cases hL : L % 2 = 0
    · have hEv : Even L := Nat.even_iff.mpr hL
      rw [ite_eq_left hL]
      simp only [List.map_singleton, List.sum_singleton, hEv, true_and]
      split_ifs with hE
      · exact dpBoundedList_getElem_eq_boundedPartCount L (by omega)
      · rfl
    · have hNotEv : ¬ Even L := fun h => hL (Nat.even_iff.mp h)
      rw [ite_eq_right hL]
      simp [hNotEv]
  · refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [Function.comp_def]
    split_ifs with hE
    · exact dpBoundedList_getElem_eq_boundedPartCount L (by omega)
    · rfl

private theorem qOddTerm_eq_map_sum {L M m : ℕ} (hm : m ≤ M) :
    ((qOddExps L).map (fun E => if E ≤ m then (dpBoundedList L M)[m - E]! else 0)).sum =
      qOddTerm L m := by
  unfold qOddExps qOddTerm
  rw [List.map_append, List.sum_append, List.map_map, list_sum_map_range]
  congr 1
  · by_cases hL : L % 2 = 1
    · have hOd : Odd L := Nat.odd_iff.mpr hL
      rw [ite_eq_left hL]
      simp only [List.map_singleton, List.sum_singleton, hOd, true_and]
      split_ifs with hE
      · exact dpBoundedList_getElem_eq_boundedPartCount L (by omega)
      · rfl
    · have hNotOd : ¬ Odd L := fun h => hL (Nat.odd_iff.mp h)
      rw [ite_eq_right hL]
      simp [hNotOd]
  · refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [Function.comp_def]
    split_ifs with hE
    · exact dpBoundedList_getElem_eq_boundedPartCount L (by omega)
    · rfl

private theorem qEvenTerm_eq_zero_of_lt {L m : ℕ} (h : m < L) :
    qEvenTerm L m = 0 := by
  unfold qEvenTerm
  have h1 : ¬ (Even L ∧ 3 * (L / 2) ≤ m) := by
    rintro ⟨⟨k, hk⟩, hle⟩
    omega
  rw [ite_eq_right h1, zero_add]
  refine Finset.sum_eq_zero fun t ht => ?_
  have htl : t < (L + 1) / 2 := Finset.mem_range.mp ht
  have hlt : 2 * t < L := by omega
  have hgt : m < (L - 2 * t) * (L + 2 * t + 1) / 2 + t := by
    by_cases hd : L - 2 * t = 1
    · have hL : L = 2 * t + 1 := by omega
      have hmul : (L - 2 * t) * (L + 2 * t + 1) = 2 * L := by rw [hd]; omega
      rw [hmul, Nat.mul_div_cancel_left L (by decide)]
      omega
    · have hd2 : 2 ≤ L - 2 * t := by omega
      have hmul : 2 * (L + 1) ≤ (L - 2 * t) * (L + 2 * t + 1) :=
        Nat.mul_le_mul hd2 (by omega)
      have hdiv : L + 1 ≤ (L - 2 * t) * (L + 2 * t + 1) / 2 := by
        have := Nat.div_le_div_right (c := 2) hmul
        simpa using this
      omega
  dsimp only
  rw [ite_eq_right (by omega)]

private theorem qOddTerm_eq_zero_of_lt {L m : ℕ} (h : m < L) :
    qOddTerm L m = 0 := by
  unfold qOddTerm
  have h1 : ¬ (Odd L ∧ 3 * ((L - 1) / 2) + 1 ≤ m) := by
    rintro ⟨⟨k, hk⟩, hle⟩
    omega
  rw [ite_eq_right h1, zero_add]
  refine Finset.sum_eq_zero fun t ht => ?_
  have htl : t < L / 2 := Finset.mem_range.mp ht
  have hlt : 2 * t + 1 < L := by omega
  have hgt : m < (L - 2 * t - 1) * (L + 2 * t + 2) / 2 + t := by
    by_cases hd : L - 2 * t - 1 = 1
    · have hL : L = 2 * t + 2 := by omega
      have hmul : (L - 2 * t - 1) * (L + 2 * t + 2) = 2 * L := by rw [hd]; omega
      rw [hmul, Nat.mul_div_cancel_left L (by decide)]
      omega
    · have hd2 : 2 ≤ L - 2 * t - 1 := by omega
      have hmul : 2 * (L + 2) ≤ (L - 2 * t - 1) * (L + 2 * t + 2) :=
        Nat.mul_le_mul hd2 (by omega)
      have hdiv : L + 2 ≤ (L - 2 * t - 1) * (L + 2 * t + 2) / 2 := by
        have := Nat.div_le_div_right (c := 2) hmul
        simpa using this
      omega
  dsimp only
  rw [ite_eq_right (by omega)]

/-- Single-pass DP accumulator computing exact tables for `q_ed_ou .bw (2 * m)` and
`q_ed_ou .bw (2 * m + 1)` over `0 ≤ m ≤ M`. -/
private def dpQEdOuStep (M : ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → List ℕ → List ℕ × List ℕ
  | 0, _, _, accE, accO => (accE, accO)
  | rem + 1, L, cur, accE, accO =>
    let next := dpAddPartList L cur
    let accE' := addExpsDP M (qEvenExps L) next accE
    let accO' := addExpsDP M (qOddExps L) next accO
    dpQEdOuStep M rem (L + 1) next accE' accO'

private def dpQEdOuTables (M : ℕ) : List ℕ × List ℕ :=
  dpQEdOuStep M M 1 (dpInitList M) (List.replicate (M + 1) 0) (List.replicate (M + 1) 0)

private theorem dpQEdOuStep_spec (M : ℕ) :
    ∀ (rem L : ℕ) (cur accE accO : List ℕ),
      1 ≤ L →
      cur = dpBoundedList (L - 1) M →
      accE.length = M + 1 →
      accO.length = M + 1 →
      (dpQEdOuStep M rem L cur accE accO).1.length = M + 1 ∧
      (dpQEdOuStep M rem L cur accE accO).2.length = M + 1 ∧
      (∀ m ≤ M,
        (dpQEdOuStep M rem L cur accE accO).1[m]! =
          accE[m]! + ∑ l ∈ Finset.Icc L (L + rem - 1), qEvenTerm l m) ∧
      (∀ m ≤ M,
        (dpQEdOuStep M rem L cur accE accO).2[m]! =
          accO[m]! + ∑ l ∈ Finset.Icc L (L + rem - 1), qOddTerm l m) := by
  intro rem
  induction rem with
  | zero =>
    intro L cur accE accO hL _ hE hO
    have hIcc : Finset.Icc L (L - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    refine ⟨by simpa [dpQEdOuStep] using hE, by simpa [dpQEdOuStep] using hO, ?_, ?_⟩
    · intro m _
      simp [dpQEdOuStep, hIcc]
    · intro m _
      simp [dpQEdOuStep, hIcc]
  | succ rem ih =>
    intro L cur accE accO hL hcur hE hO
    dsimp only [dpQEdOuStep]
    have hnext : dpAddPartList L cur = dpBoundedList L M := by
      rw [hcur]
      have hEq : L = (L - 1) + 1 := by omega
      conv_lhs => rw [hEq]
      conv_rhs => rw [hEq]
      exact (dpBoundedList_succ (L - 1) M).symm
    let next := dpAddPartList L cur
    have hnext_len : next.length = M + 1 := by
      dsimp only [next]
      rw [hnext, dpBoundedList_length]
    let accE' := addExpsDP M (qEvenExps L) next accE
    let accO' := addExpsDP M (qOddExps L) next accO
    have hE' : accE'.length = M + 1 := by
      dsimp only [accE']
      rw [addExpsDP_length, hE]
    have hO' : accO'.length = M + 1 := by
      dsimp only [accO']
      rw [addExpsDP_length, hO]
    have hih := ih (L + 1) next accE' accO' (by omega) (by simpa [next] using hnext) hE' hO'
    have htopEq : L + 1 + rem - 1 = L + (rem + 1) - 1 := by omega
    rw [htopEq] at hih
    have hIcc_split :
        Finset.Icc L (L + (rem + 1) - 1) = insert L (Finset.Icc (L + 1) (L + (rem + 1) - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : L ∉ Finset.Icc (L + 1) (L + (rem + 1) - 1) := by simp
    refine ⟨hih.1, hih.2.1, ?_, ?_⟩
    · intro m hm
      rw [hih.2.2.1 m hm]
      dsimp only [accE', next]
      rw [addExpsDP_getElem! M (qEvenExps L) (dpAddPartList L cur) accE m hm hE (by simpa [next] using hnext_len),
        hnext, qEvenTerm_eq_map_sum hm, hIcc_split, Finset.sum_insert hnotmem, add_assoc]
    · intro m hm
      rw [hih.2.2.2 m hm]
      dsimp only [accO', next]
      rw [addExpsDP_getElem! M (qOddExps L) (dpAddPartList L cur) accO m hm hO (by simpa [next] using hnext_len),
        hnext, qOddTerm_eq_map_sum hm, hIcc_split, Finset.sum_insert hnotmem, add_assoc]

private theorem dpQEdOuTables_even_eq {M m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ M) :
    (dpQEdOuTables M).1[m]! = q_ed_ou .bw (2 * m) := by
  unfold dpQEdOuTables
  have hspec := dpQEdOuStep_spec M M 1 (dpInitList M)
    (List.replicate (M + 1) 0) (List.replicate (M + 1) 0)
    (by decide) rfl List.length_replicate List.length_replicate
  have hget := hspec.2.2.1 m hm2
  have hrep0 : (List.replicate (M + 1) 0)[m]! = 0 := by
    have hlt : m < (List.replicate (M + 1) 0).length := by rw [List.length_replicate]; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_replicate]
  have htop : 1 + M - 1 = M := by omega
  rw [hrep0, zero_add, htop] at hget
  rw [hget, q_ed_ou_bw_even_eq_sum_bounded m hm1]
  change (∑ L ∈ Finset.Icc 1 M, qEvenTerm L m) = ∑ L ∈ Finset.Icc 1 m, qEvenTerm L m
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hm2) fun L hLM hLm => ?_
  simp only [Finset.mem_Icc] at hLM hLm
  exact qEvenTerm_eq_zero_of_lt (by omega)

private theorem dpQEdOuTables_odd_eq {M m : ℕ} (hm : m ≤ M) :
    (dpQEdOuTables M).2[m]! = q_ed_ou .bw (2 * m + 1) := by
  unfold dpQEdOuTables
  have hspec := dpQEdOuStep_spec M M 1 (dpInitList M)
    (List.replicate (M + 1) 0) (List.replicate (M + 1) 0)
    (by decide) rfl List.length_replicate List.length_replicate
  have hget := hspec.2.2.2 m hm
  have hrep0 : (List.replicate (M + 1) 0)[m]! = 0 := by
    have hlt : m < (List.replicate (M + 1) 0).length := by rw [List.length_replicate]; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_replicate]
  have htop : 1 + M - 1 = M := by omega
  rw [hrep0, zero_add, htop] at hget
  rw [hget, q_ed_ou_bw_odd_eq_sum_bounded m]
  change (∑ L ∈ Finset.Icc 1 M, qOddTerm L m) = ∑ L ∈ Finset.Icc 1 m, qOddTerm L m
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hm) fun L hLM hLm => ?_
  simp only [Finset.mem_Icc] at hLM hLm
  exact qOddTerm_eq_zero_of_lt (by omega)

/-- Exact DP lookup for a single length-`l` odd-partition term using `dpBoundedList l M`. -/
private def oddLenTerm (b : List ℕ) (l r : ℕ) : ℕ :=
  if l ≤ r ∧ (r - l) % 2 = 0 then b[(r - l) / 2]! else 0

private def oddLenLt2 (b0 b1 : List ℕ) (r : ℕ) : ℕ :=
  oddLenTerm b0 0 r + oddLenTerm b1 1 r

private def oddLenLt3 (b0 b1 b2 : List ℕ) (r : ℕ) : ℕ :=
  oddLenTerm b0 0 r + oddLenTerm b1 1 r + oddLenTerm b2 2 r

private def oddLenLt4 (b0 b1 b2 b3 : List ℕ) (r : ℕ) : ℕ :=
  oddLenTerm b0 0 r + oddLenTerm b1 1 r + oddLenTerm b2 2 r + oddLenTerm b3 3 r

private theorem oddLenTerm_eq {l M r : ℕ} (hr : r / 2 ≤ M) :
    oddLenTerm (dpBoundedList l M) l r =
      if l ≤ r ∧ Even (r - l) then boundedPartCount l ((r - l) / 2) else 0 := by
  unfold oddLenTerm
  have hiff : (l ≤ r ∧ (r - l) % 2 = 0) ↔ (l ≤ r ∧ Even (r - l)) := by
    rw [Nat.even_iff]
  by_cases h : l ≤ r ∧ (r - l) % 2 = 0
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    exact dpBoundedList_getElem_eq_boundedPartCount l (by omega)
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]

private theorem oddLenLt2_eq {M r : ℕ} (hr : r / 2 ≤ M) :
    oddLenLt2 (dpBoundedList 0 M) (dpBoundedList 1 M) r = oddPartLenLtCount 2 r := by
  unfold oddLenLt2
  rw [oddPartLenLtCount_eq_sum_bounded 2 r, Finset.sum_range_succ, Finset.sum_range_one]
  rw [oddLenTerm_eq hr, oddLenTerm_eq hr]

private theorem oddLenLt3_eq {M r : ℕ} (hr : r / 2 ≤ M) :
    oddLenLt3 (dpBoundedList 0 M) (dpBoundedList 1 M) (dpBoundedList 2 M) r =
      oddPartLenLtCount 3 r := by
  unfold oddLenLt3
  rw [oddPartLenLtCount_eq_sum_bounded 3 r, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  rw [oddLenTerm_eq hr, oddLenTerm_eq hr, oddLenTerm_eq hr]

private theorem oddLenLt4_eq {M r : ℕ} (hr : r / 2 ≤ M) :
    oddLenLt4 (dpBoundedList 0 M) (dpBoundedList 1 M) (dpBoundedList 2 M) (dpBoundedList 3 M) r =
      oddPartLenLtCount 4 r := by
  unfold oddLenLt4
  rw [oddPartLenLtCount_eq_sum_bounded 4 r, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  rw [oddLenTerm_eq hr, oddLenTerm_eq hr, oddLenTerm_eq hr, oddLenTerm_eq hr]

/-- Single-pass kernel check verifying the pure-addition five-term inequality for `n = 23`
and all `n ∈ [25, 25 + len - 1]`. -/
private def checkSmallRange (N M len : ℕ) : Bool :=
  let odds := dpOddsList N
  let b0 := dpInitList M
  let b1 := dpAddPartList 1 b0
  let b2 := dpAddPartList 2 b1
  let b3 := dpAddPartList 3 b2
  let qs := dpQEdOuTables M
  let checkOne : ℕ → Bool := fun n =>
    let qn := if n % 2 = 0 then qs.1[n / 2]! else qs.2[n / 2]!
    let lhs := odds[n - 1]! + 2 * qn +
      oddLenLt2 b0 b1 (n - 4) + oddLenLt3 b0 b1 b2 (n - 9) + oddLenLt4 b0 b1 b2 b3 (n - 16)
    let rhs := odds[n]! + odds[n - 4]! + odds[n - 9]! + odds[n - 16]!
    decide (lhs < rhs)
  checkOne 23 && (List.range len).all (fun i => checkOne (25 + i))

private theorem checkSmallRange_137_eq_true : checkSmallRange 137 68 113 = true := by
  decide +kernel

/-- Generic soundness lemma for `checkSmallRange`, kept fully symbolic in `N`, `M`, `len`
so that DP tables are never unfolded during elaboration. -/
private theorem conjecture_ratio2_bw_of_check {N M len n : ℕ}
    (hchk : checkSmallRange N M len = true)
    (hN : 23 ≤ N) (hM : N / 2 ≤ M)
    (hn : n = 23 ∨ (25 ≤ n ∧ n < 25 + len)) (hnN : n ≤ N) :
    2 * p_ed_ou .bw n < p_ou_ed .bw n := by
  unfold checkSmallRange at hchk
  simp only [← dpBoundedList_zero, ← dpBoundedList_succ, Bool.and_eq_true, List.all_eq_true] at hchk
  have hone :
      (let qn := if n % 2 = 0 then (dpQEdOuTables M).1[n / 2]! else (dpQEdOuTables M).2[n / 2]!
       let lhs := (dpOddsList N)[n - 1]! + 2 * qn +
         oddLenLt2 (dpBoundedList 0 M) (dpBoundedList 1 M) (n - 4) +
         oddLenLt3 (dpBoundedList 0 M) (dpBoundedList 1 M) (dpBoundedList 2 M) (n - 9) +
         oddLenLt4 (dpBoundedList 0 M) (dpBoundedList 1 M) (dpBoundedList 2 M) (dpBoundedList 3 M)
           (n - 16)
       let rhs := (dpOddsList N)[n]! + (dpOddsList N)[n - 4]! +
         (dpOddsList N)[n - 9]! + (dpOddsList N)[n - 16]!
       decide (lhs < rhs)) = true := by
    rcases hn with rfl | ⟨h25, hlt⟩
    · exact hchk.1
    · have hmem : n - 25 ∈ List.range len := List.mem_range.mpr (by omega)
      have h := hchk.2 (n - 25) hmem
      have hadd : 25 + (n - 25) = n := by omega
      rwa [hadd] at h
  simp only [decide_eq_true_eq] at hone
  have hqn :
      (if n % 2 = 0 then (dpQEdOuTables M).1[n / 2]! else (dpQEdOuTables M).2[n / 2]!) =
        q_ed_ou .bw n := by
    split_ifs with hpar
    · rw [dpQEdOuTables_even_eq (by omega) (by omega)]
      congr 1
      omega
    · rw [dpQEdOuTables_odd_eq (by omega)]
      congr 1
      omega
  rw [hqn,
    dpOddsList_getElem_eq_oddPartCount (by omega),
    dpOddsList_getElem_eq_oddPartCount (by omega),
    dpOddsList_getElem_eq_oddPartCount (by omega),
    dpOddsList_getElem_eq_oddPartCount (by omega),
    dpOddsList_getElem_eq_oddPartCount (by omega),
    oddLenLt2_eq (by omega),
    oddLenLt3_eq (by omega),
    oddLenLt4_eq (by omega)] at hone
  exact ratio2_of_5_terms (by omega) hone

/-- Single-pass kernel check for an even `n ∈ [16, 24]` satisfying `p_ou_ed .bw n ≤ 2 * p_ed_ou .bw n`. -/
private def checkSharpEven (N M n : ℕ) : Bool :=
  let odds := dpOddsList N
  let b0 := dpInitList M
  let b1 := dpAddPartList 1 b0
  let b2 := dpAddPartList 2 b1
  let b3 := dpAddPartList 3 b2
  let qs := dpQEdOuTables M
  let lhs := odds[n]! + odds[n - 4]! + odds[n - 9]! + odds[n - 16]!
  let rhs := odds[n - 1]! + 2 * qs.1[n / 2]! +
    oddLenLt2 b0 b1 (n - 4) + oddLenLt3 b0 b1 b2 (n - 9) + oddLenLt4 b0 b1 b2 b3 (n - 16)
  decide (lhs ≤ rhs)

private theorem checkSharp24_eq_true : checkSharpEven 24 12 24 = true := by
  decide +kernel

private theorem sharp_of_check {N M n : ℕ} (hchk : checkSharpEven N M n = true)
    (h16 : 16 ≤ n) (h25 : n < 25) (hEven : n % 2 = 0) (hN : n ≤ N) (hM : n / 2 ≤ M) :
    p_ou_ed .bw n ≤ 2 * p_ed_ou .bw n := by
  unfold checkSharpEven at hchk
  simp only [← dpBoundedList_zero, ← dpBoundedList_succ, decide_eq_true_eq] at hchk
  have hqn : (dpQEdOuTables M).1[n / 2]! = q_ed_ou .bw n := by
    rw [dpQEdOuTables_even_eq (by omega) hM]
    exact congrArg (q_ed_ou .bw) (by omega)
  rw [dpOddsList_getElem_eq_oddPartCount (by omega),
    dpOddsList_getElem_eq_oddPartCount (by omega),
    dpOddsList_getElem_eq_oddPartCount (by omega),
    dpOddsList_getElem_eq_oddPartCount (by omega),
    dpOddsList_getElem_eq_oddPartCount (by omega),
    hqn,
    oddLenLt2_eq (by omega),
    oddLenLt3_eq (by omega),
    oddLenLt4_eq (by omega)] at hchk
  have hped := p_ed_ou_bw_eq_oddPartCount_pred_add_q_ed_ou_bw (n := n) (by omega)
  have hpou := p_ou_ed_bw_eq_5_terms h16 h25
  have h2 := oddPartLenGeCount_add_lt 2 (n - 4)
  have h3 := oddPartLenGeCount_add_lt 3 (n - 9)
  have h4 := oddPartLenGeCount_add_lt 4 (n - 16)
  omega

/-! ### Section 5: Main Theorems -/

/-- **Conjecture 10.3 (second part)** of Alanazi–Kalita–Mahanta–Saikia (`arXiv:2611.38934v1`):
under the Ballantine–Welch convention, `2 * p_ed_ou .bw n < p_ou_ed .bw n` for `n = 23`
and every `n ≥ 25`. -/
theorem conjecture_ratio2_bw {n : ℕ} (hn : n = 23 ∨ 25 ≤ n) :
    2 * p_ed_ou .bw n < p_ou_ed .bw n := by
  by_cases h138 : 138 ≤ n
  · exact conjecture_ratio2_bw_large h138
  · refine conjecture_ratio2_bw_of_check checkSmallRange_137_eq_true
      (by decide) (by decide) ?_ (by omega)
    rcases hn with rfl | h25
    · exact Or.inl rfl
    · exact Or.inr ⟨h25, by omega⟩

/-- Sharp boundary failure of Conjecture 10.3 (second part) at `n = 24`:
`p_ou_ed .bw 24 ≤ 2 * p_ed_ou .bw 24` (`320 ≤ 322`). -/
theorem conjecture_ratio2_bw_sharp_24 :
    p_ou_ed .bw 24 ≤ 2 * p_ed_ou .bw 24 :=
  sharp_of_check checkSharp24_eq_true (by decide) (by decide) (by decide) (by decide) (by decide)

end TruthMines.Results.ParitySeparatedPartitions
