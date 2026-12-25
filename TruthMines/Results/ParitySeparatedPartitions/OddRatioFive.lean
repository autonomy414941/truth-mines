module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring
public import TruthMines.Results.ParitySeparatedPartitions.Defs
public import TruthMines.Results.ParitySeparatedPartitions.BoundedPartitions
public import TruthMines.Results.ParitySeparatedPartitions.OddConventionA
public import TruthMines.Results.ParitySeparatedPartitions.Ratio5

/-!
# Odd Ratio-5 Separation for Parity-Separated Partitions (Remark 10.6 Open Problem)

Proves the odd-`n` ratio-5 threshold inequality posed in Remark 10.6 of
Alanazi–Kalita–Mahanta–Saikia (`arXiv:2611.38934v1`):
under Andrews' Convention (A),

* `5 * q_od_eu .andrews n < q_eu_od .andrews n` for every odd `n ≥ 61`
  (equivalently `5 * q_od_eu .andrews (2 * m + 1) < q_eu_od .andrews (2 * m + 1)` for all `m ≥ 30`),
* combined with `conjecture_ratio5_even_andrews`, `5 * q_od_eu .andrews n < q_eu_od .andrews n`
  for every integer `n ≥ 61` of either parity, and
* sharp failure `q_eu_od .andrews n ≤ 5 * q_od_eu .andrews n` for **every** odd `1 ≤ n ≤ 59`.

## Proof Architecture

1. **Exact staircase-unrolling / conjugate identity for `q_eu_od .andrews (2 * m + 1)`**
   (`q_eu_od_andrews_odd_eq_sum_bounded` and `q_eu_od_andrews_odd_eq_sum_partCount`):
   proves that the fiber of `Q_eu_od .andrews (2 * m + 1)` with `2 * j + 1` distinct odd parts
   and `ℓ` unrestricted even parts has exact cardinality
   `boundedPartCount (2 * j + 1 + ℓ) (m - (2 * j^2 + 4 * j + 1 + ℓ))`, yielding the closed-form
   decomposition
   `q_eu_od .andrews (2 * m + 1) = ∑ j, (partCount (m - 2*j*(j+1)) - boundedPartCount (2*j) (m - 2*j*(j+1)))`.
2. **Length decomposition of `q_od_eu .andrews (2 * m + 1)`**:
   splits `q_od_eu_andrews_odd_eq_sum_bounded m` into the `j = 0` slice (`noOnePartCount (m + 1)`)
   and the `j ≥ 1` slice `oddHigherSlice m`.
3. **Slice `j = 0` of `q_eu_od` dominates `noOnePartCount (m + 1) + 5 * oddHigherSlice m`** (`m ≥ 30`):
   maps `1` copy of `j = 0` and `5` copies of `j ≥ 1` for `L ≥ 11` into `M' = L + 3` via
   `sum_bounded_le_shifted_3` and closes the head `L ≤ 10` against `boundedPartCount 13 m`
   via telescoping polynomial bounds (`m ≥ 567`) and `O(N)` kernel DP (`30 ≤ m ≤ 566`).
4. **Slices `j = 1, 2` of `q_eu_od` dominate `4 * noOnePartCount (m + 1)`** (`m ≥ 132`):
   proves `boundedPartCount 4 W + 2 * noOnePartCount (W + 13) ≤ partCount W` for `W = m - 12 ≥ 120`
   by parity-split monotonicity `(L, b) ↦ 2 * L - 14 + b` on the tail `L ≥ 17`, telescoping
   polynomial bounds (`W ≥ 1077`), and `O(N)` kernel DP (`120 ≤ W ≤ 1076`).
5. **Exact kernel DP on `0 ≤ m ≤ 131`**:
   verifies both `5 * q_od_eu .andrews (2 * m + 1) < q_eu_od .andrews (2 * m + 1)` for
   `30 ≤ m ≤ 131` and the complete boundary failure `q_eu_od .andrews (2 * m + 1) ≤ 5 * q_od_eu .andrews (2 * m + 1)`
   for all `0 ≤ m ≤ 29`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ParitySeparatedPartitions

open scoped BigOperators

/-! ### Section 1: Exact Conjugate & Partition-Count Decomposition of `q_eu_od .andrews (2 * m + 1)` -/

private theorem antitone_of_step_odd5 {L : ℕ} {v : Fin L → ℕ}
    (hv : ∀ i : Fin L, (hi : i.1 + 1 < L) → v ⟨i.1 + 1, hi⟩ ≤ v i) :
    Antitone v := by
  intro i j hij
  have haux : ∀ d (a : ℕ) (ha : a + d < L), v ⟨a + d, ha⟩ ≤ v ⟨a, by omega⟩ := by
    intro d
    induction d with
    | zero => intro a ha; exact le_rfl
    | succ d ih =>
      intro a ha
      exact (hv ⟨a + d, by omega⟩ ha).trans (ih a (by omega))
  have h1 : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
  have h2 : (⟨i.1, i.2⟩ : Fin L) = i := Fin.ext rfl
  have hres := haux (j.1 - i.1) i.1 (by omega)
  rwa [h1, h2] at hres

private theorem univ_val_eq_finRange_odd5 (L : ℕ) :
    (Finset.univ : Finset (Fin L)).val = (List.finRange L : Multiset (Fin L)) := by
  refine (Multiset.Nodup.ext (Finset.nodup _)
    (Multiset.coe_nodup.mpr (List.nodup_finRange L))).mpr fun i => ?_
  simp

private theorem ofFn_filter_eq_map_odd5 {L : ℕ} (u : Fin L → ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    (List.ofFn u : Multiset ℕ).filter P =
      ((Finset.univ.filter fun i : Fin L => P (u i)).val).map u := by
  rw [List.ofFn_eq_map, ← Multiset.map_coe, ← univ_val_eq_finRange_odd5 L, Multiset.filter_map]
  rfl

private theorem card_filter_ofFn_odd5 {L : ℕ} (u : Fin L → ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    ((List.ofFn u : Multiset ℕ).filter P).card =
      (Finset.univ.filter fun i : Fin L => P (u i)).card := by
  rw [ofFn_filter_eq_map_odd5, Multiset.card_map]
  rfl

private theorem even_sum_of_forall_even_odd5 {s : Multiset ℕ} (h : ∀ x ∈ s, Even x) :
    Even s.sum := by
  induction s using Multiset.induction_on with
  | empty => exact Even.zero
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact (h a (Multiset.mem_cons_self a s)).add
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

private theorem sum_mod_two_eq_card_mod_two_odd5 {s : Multiset ℕ}
    (h : ∀ x ∈ s, Odd x) : s.sum % 2 = s.card % 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have ha : a % 2 = 1 := Nat.odd_iff.mp (h a (Multiset.mem_cons_self a s))
    have ih' := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    omega

private theorem odd_card_odd_parts_odd5 {m : ℕ} (p : Nat.Partition (2 * m + 1)) :
    Odd (partsOfParity .odd p).card := by
  have hsum := partsOfParity_sum_add_flip .even p
  simp only [Parity.flip_even] at hsum
  have heven : Even (partsOfParity .even p).sum :=
    even_sum_of_forall_even_odd5 fun x hx => (mem_partsOfParity.mp hx).2
  have hmod : (partsOfParity .odd p).sum % 2 = (partsOfParity .odd p).card % 2 :=
    sum_mod_two_eq_card_mod_two_odd5 fun x hx => (mem_partsOfParity.mp hx).2
  rcases heven with ⟨r, hr⟩
  rw [Nat.odd_iff]
  omega

private theorem odd_indices_prefix {L k : ℕ} {u : Fin L → ℕ}
    (hanti : Antitone u) (hk : k ≤ L)
    (hcard : (Finset.univ.filter fun i : Fin L => Odd (u i)).card = k)
    (hsep : ∀ i j : Fin L, Odd (u i) → Even (u j) → u j < u i) :
    ∀ i : Fin L, Odd (u i) ↔ i.1 < k := by
  set A := Finset.univ.filter fun i : Fin L => Odd (u i)
  set B := Finset.univ.filter fun i : Fin L => i.1 < k
  have hBcard : B.card = k := by
    rw [← Finset.card_range k]
    refine Finset.card_bij (fun i _ => i.1) ?hi1 ?inj1 ?surj1
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro r hr
      refine ⟨⟨r, by have := Finset.mem_range.mp hr; omega⟩, ?_, rfl⟩
      simp [Finset.mem_range.mp hr, B]
  have hdown : ∀ i ∈ A, ∀ j : Fin L, j.1 ≤ i.1 → j ∈ A := by
    intro i hi j hji
    have hoddi : Odd (u i) := (Finset.mem_filter.mp hi).2
    have hle : u i ≤ u j := hanti hji
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]
    by_contra hne
    have hlt := hsep i j hoddi (Nat.not_odd_iff_even.mp hne)
    omega
  have hsub : A ⊆ B := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, B]
    by_contra hge
    have hpref : (Finset.univ.filter fun j : Fin L => j.1 ≤ i.1) ⊆ A := by
      intro j hj
      exact hdown i hi j (Finset.mem_filter.mp hj).2
    have hpcard : (Finset.univ.filter fun j : Fin L => j.1 ≤ i.1).card = i.1 + 1 := by
      rw [← Finset.card_range (i.1 + 1)]
      refine Finset.card_bij (fun j _ => j.1) ?hi2 ?inj2 ?surj2
      · intro j hj; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro r hr
        refine ⟨⟨r, by have := Finset.mem_range.mp hr; omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := Finset.mem_range.mp hr
        omega
    have hle := Finset.card_le_card hpref
    omega
  have hAB : A = B := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro i
  have hmem : i ∈ A ↔ i ∈ B := by rw [hAB]
  simpa [A, B] using hmem

private theorem card_filter_lt_fin {L k : ℕ} (hk : k ≤ L) :
    (Finset.univ.filter fun i : Fin L => i.1 < k).card = k := by
  calc
    (Finset.univ.filter fun i : Fin L => i.1 < k).card = (Finset.range k).card := by
      refine Finset.card_bij (fun i _ => i.1) ?hi ?inj ?surj
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro r hr
        have hr' := Finset.mem_range.mp hr
        exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩, rfl⟩
    _ = k := Finset.card_range k

/-- Minimum `m` for a partition in `Q_eu_od .andrews (2 * m + 1)` with `ℓ` even lower parts
and `2 * j + 1` distinct odd upper parts. -/
def E_eu (ℓ j : ℕ) : ℕ :=
  2 * j * j + 4 * j + 1 + ℓ

private def gmin_eu (ℓ j : ℕ) : Fin (2 * j + 1 + ℓ) → ℕ :=
  fun i => if i.1 < 2 * j ∨ i.1 + 1 = 2 * j + 1 + ℓ then 1 else 0

private theorem two_mul_sum_fin_succ (K : ℕ) :
    2 * (∑ i : Fin K, (i.1 + 1)) = K * (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, mul_add, ih]
    ring

private theorem sum_gmin_eu (ℓ j : ℕ) :
    (∑ i : Fin (2 * j + 1 + ℓ), (i.1 + 1) * gmin_eu ℓ j i) + j = E_eu ℓ j := by
  unfold gmin_eu E_eu
  by_cases hℓ : ℓ = 0
  · subst hℓ
    have hall : ∀ i : Fin (2 * j + 1 + 0),
        (if i.1 < 2 * j ∨ i.1 + 1 = 2 * j + 1 + 0 then 1 else 0) = 1 := by
      intro i
      have hi := i.2
      rw [ite_eq_left (by omega)]
    have hsum :
        (∑ i : Fin (2 * j + 1 + 0), (i.1 + 1) *
          (if i.1 < 2 * j ∨ i.1 + 1 = 2 * j + 1 + 0 then 1 else 0)) =
        ∑ i : Fin (2 * j + 1 + 0), (i.1 + 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hall i, mul_one]
    rw [hsum]
    have h2 := two_mul_sum_fin_succ (2 * j + 1 + 0)
    have hring : (2 * j + 1 + 0) * (2 * j + 1 + 0 + 1) = 2 * (2 * j * j + 3 * j + 1) := by ring
    omega
  · set L := 2 * j + 1 + ℓ
    have hlast_not : ¬ (2 * j + ℓ < 2 * j) := by omega
    have hsplit :
        (∑ i : Fin L, (i.1 + 1) * (if i.1 < 2 * j ∨ i.1 + 1 = L then 1 else 0)) =
          (∑ i : Fin (2 * j), (i.1 + 1)) + L := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin L => i.1 < 2 * j)]
      congr 1
      · refine Finset.sum_bij (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (2 * j)))
          ?hi1 ?inj1 ?surj1 ?eq1
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro r _
          refine ⟨⟨r.1, by dsimp [L]; omega⟩, ?_, Fin.ext rfl⟩
          simp [r.2]
        · intro i hi
          have hlt := (Finset.mem_filter.mp hi).2
          dsimp only
          rw [ite_eq_left (Or.inl hlt), mul_one]
      · rw [Finset.sum_eq_single (⟨2 * j + ℓ, by dsimp [L]; omega⟩ : Fin L)]
        · have hEq : (2 * j + ℓ) + 1 = L := by dsimp [L]; omega
          dsimp only
          rw [ite_eq_left (Or.inr hEq), mul_one, hEq]
        · intro i hi hne
          have hnot_lt := (Finset.mem_filter.mp hi).2
          have hnot_eq : i.1 + 1 ≠ L := by
            intro hEq
            apply hne
            exact Fin.ext (by dsimp [L] at hEq ⊢; omega)
          rw [ite_eq_right (by tauto), mul_zero]
        · intro hnotmem
          exfalso
          apply hnotmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hlast_not
    rw [hsplit]
    have h2 := two_mul_sum_fin_succ (2 * j)
    have hring : (2 * j) * (2 * j + 1) = 2 * (2 * j * j + j) := by ring
    dsimp [L]
    omega

/-- Exact fiber count for `Q_eu_od .andrews (2 * m + 1)` with `ℓ` even lower parts
and `2 * j + 1` distinct odd upper parts. -/
theorem card_Q_eu_od_fiber (m ℓ j : ℕ) :
    ((Q_eu_od .andrews (2 * m + 1)).filter fun q =>
      (partsOfParity .even q).card = ℓ ∧ (partsOfParity .odd q).card = 2 * j + 1).card =
    if E_eu ℓ j ≤ m then boundedPartCount (2 * j + 1 + ℓ) (m - E_eu ℓ j) else 0 := by
  set S := (Q_eu_od .andrews (2 * m + 1)).filter fun q =>
    (partsOfParity .even q).card = ℓ ∧ (partsOfParity .odd q).card = 2 * j + 1
  set L := 2 * j + 1 + ℓ
  have hLpos : 1 ≤ L := by dsimp [L]; omega
  have hkL : 2 * j + 1 ≤ L := by dsimp [L]; omega
  have hminW := sum_gmin_eu ℓ j
  have hcardL : ∀ q ∈ S, q.parts.card = L := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨_, hE, hO⟩
    have h := congrArg Multiset.card (partsOfParity_add_flip .even q)
    rw [Multiset.card_add, Parity.flip_even, hE, hO] at h
    dsimp [L]; omega
  have hextract : ∀ (q : Nat.Partition (2 * m + 1)) (hq : q ∈ S),
      let u := (sortedListEquiv L ⟨q.parts, hcardL q hq⟩).1
      (∀ i : Fin L, Odd (u i) ↔ i.1 < 2 * j + 1) ∧
      (∀ i : Fin L, u i = if i.1 < 2 * j + 1 then 2 * (u i / 2) + 1 else 2 * (u i / 2)) ∧
      (∑ i : Fin L, u i / 2) + j = m ∧
      (∀ i : Fin L, (hi : i.1 + 1 < L) → u ⟨i.1 + 1, hi⟩ / 2 ≤ u i / 2) ∧
      (∀ i : Fin L, gmin_eu ℓ j i ≤
        if h : i.1 + 1 < L then u i / 2 - u ⟨i.1 + 1, h⟩ / 2 else u i / 2) := by
    intro q hq
    have hqL : q.parts.card = L := hcardL q hq
    rcases Finset.mem_filter.mp hq with ⟨hqQ, hqE, hqO⟩
    simp only [Q_eu_od, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      separatedPred, Parity.flip_even, satisfiesMult_distinct, satisfiesMult_unrestricted,
      forall_const, and_true, not_true_eq_false, false_implies] at hqQ
    rcases hqQ with ⟨hOnodup, hsep, hno1⟩
    set uVec := sortedListEquiv L ⟨q.parts, hqL⟩
    set u := uVec.1
    have hparts_eq : (List.ofFn u : Multiset ℕ) = q.parts :=
      congrArg Subtype.val ((sortedListEquiv L).left_inv ⟨q.parts, hqL⟩)
    have hfiltO : (Finset.univ.filter fun i : Fin L => Odd (u i)).card = 2 * j + 1 := by
      have hc := card_filter_ofFn_odd5 u (fun k => Parity.odd.matches k)
      rw [hparts_eq] at hc
      simpa using hc.symm.trans hqO
    have hsep_u : ∀ a b : Fin L, Odd (u a) → Even (u b) → u b < u a := by
      intro a b hodda hevb
      have hma : u a ∈ partsOfParity .odd q := by
        rw [mem_partsOfParity]
        exact ⟨(sortedListEquiv_mem L ⟨q.parts, hqL⟩ _).mpr ⟨a, rfl⟩, hodda⟩
      have hmb : u b ∈ partsOfParity .even q := by
        rw [mem_partsOfParity]
        exact ⟨(sortedListEquiv_mem L ⟨q.parts, hqL⟩ _).mpr ⟨b, rfl⟩, hevb⟩
      exact hsep _ hma _ hmb
    have hpref : ∀ i : Fin L, Odd (u i) ↔ i.1 < 2 * j + 1 :=
      odd_indices_prefix (sortedListEquiv_antitone L ⟨q.parts, hqL⟩) hkL hfiltO hsep_u
    have hu_form : ∀ i : Fin L,
        u i = if i.1 < 2 * j + 1 then 2 * (u i / 2) + 1 else 2 * (u i / 2) := by
      intro i
      split_ifs with hi
      · rcases (hpref i).mpr hi with ⟨r, hr⟩; omega
      · have hev : Even (u i) := Nat.not_odd_iff_even.mp fun ho => hi ((hpref i).mp ho)
        rcases hev with ⟨r, hr⟩; omega
    have hsum_u : ∑ i : Fin L, u i = 2 * m + 1 := by
      simpa [u, uVec] using (sortedListEquiv_sum L ⟨q.parts, hqL⟩).trans q.parts_sum
    have hsum_v : (∑ i : Fin L, u i / 2) + j = m := by
      have h1 : ∑ i : Fin L, u i =
          (∑ i : Fin L, 2 * (u i / 2)) + ∑ i : Fin L, (if i.1 < 2 * j + 1 then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hu_form i]
        split_ifs <;> omega
      have h2 : (∑ i : Fin L, (if i.1 < 2 * j + 1 then 1 else 0)) = 2 * j + 1 := by
        have : (∑ i : Fin L, (if i.1 < 2 * j + 1 then 1 else 0)) =
            (Finset.univ.filter fun i : Fin L => i.1 < 2 * j + 1).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [this, card_filter_lt_fin hkL]
      rw [h1, ← Finset.mul_sum, h2] at hsum_u
      omega
    have hv_dec : ∀ i : Fin L, (hi : i.1 + 1 < L) → u ⟨i.1 + 1, hi⟩ / 2 ≤ u i / 2 := fun i hi =>
      Nat.div_le_div_right (uVec.2 i hi)
    have hO_nodup_u : ∀ a b : Fin L, Odd (u a) → Odd (u b) → u a = u b → a = b := by
      have hOeq : partsOfParity .odd q =
          ((Finset.univ.filter fun i : Fin L => Parity.odd.matches (u i)).val).map u := by
        unfold partsOfParity
        rw [← hparts_eq]
        exact ofFn_filter_eq_map_odd5 u (fun k => Parity.odd.matches k)
      rw [hOeq, Multiset.nodup_map_iff_inj_on (Finset.nodup _)] at hOnodup
      intro a b ha hb heq
      have ham : a ∈ (Finset.univ.filter fun x : Fin L => Parity.odd.matches (u x)).val :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
      have hbm : b ∈ (Finset.univ.filter fun x : Fin L => Parity.odd.matches (u x)).val :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩
      exact hOnodup a ham b hbm heq
    have hgap : ∀ i : Fin L, gmin_eu ℓ j i ≤
        if h : i.1 + 1 < L then u i / 2 - u ⟨i.1 + 1, h⟩ / 2 else u i / 2 := by
      intro i
      unfold gmin_eu
      change (if i.1 < 2 * j ∨ i.1 + 1 = L then 1 else 0) ≤ _
      split_ifs with hcond hi
      · rcases hcond with hlt2j | heqL
        · have hi0 : i.1 < 2 * j + 1 := by omega
          have hi1 : i.1 + 1 < 2 * j + 1 := by omega
          have ho0 : Odd (u i) := (hpref i).mpr hi0
          have ho1 : Odd (u ⟨i.1 + 1, hi⟩) := (hpref ⟨i.1 + 1, hi⟩).mpr hi1
          have hne : u i ≠ u ⟨i.1 + 1, hi⟩ := fun heq => by
            have := hO_nodup_u i ⟨i.1 + 1, hi⟩ ho0 ho1 heq
            have hv := congrArg Fin.val this
            dsimp at hv; omega
          have hle : u ⟨i.1 + 1, hi⟩ ≤ u i := uVec.2 i hi
          have hf0 : u i = 2 * (u i / 2) + 1 := by
            have h := hu_form i
            rw [ite_eq_left hi0] at h
            exact h
          have hf1 : u ⟨i.1 + 1, hi⟩ = 2 * (u ⟨i.1 + 1, hi⟩ / 2) + 1 := by
            have h := hu_form ⟨i.1 + 1, hi⟩
            rw [ite_eq_left (show (⟨i.1 + 1, hi⟩ : Fin L).1 < 2 * j + 1 from hi1)] at h
            exact h
          omega
        · omega
      · have hmem : u i ∈ q.parts := (sortedListEquiv_mem L ⟨q.parts, hqL⟩ _).mpr ⟨i, rfl⟩
        have hpos := q.parts_pos hmem
        have hne1 : u i ≠ 1 := fun h => hno1 (by simpa [h] using hmem)
        omega
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    exact ⟨hpref, hu_form, hsum_v, hv_dec, hgap⟩
  have hjE : j ≤ E_eu ℓ j := by unfold E_eu; omega
  have hminW' : (∑ i : Fin L, (i.1 + 1) * gmin_eu ℓ j i) + j = E_eu ℓ j := hminW
  by_cases hEm : E_eu ℓ j ≤ m
  · rw [ite_eq_left hEm, ← card_boundedSubtype_eq L (m - E_eu ℓ j), ← Fintype.card_coe]
    have hWle : (∑ i : Fin L, (i.1 + 1) * gmin_eu ℓ j i) ≤ m - j := by omega
    have hsubEq : m - j - (∑ i : Fin L, (i.1 + 1) * gmin_eu ℓ j i) = m - E_eu ℓ j := by omega
    let toGap : {q // q ∈ S} →
        {g : Fin L → ℕ // (∀ i : Fin L, gmin_eu ℓ j i ≤ g i) ∧
          (∑ i : Fin L, (i.1 + 1) * g i) = m - j} := fun q =>
      let hq := hextract q.1 q.2
      let u := (sortedListEquiv L ⟨q.1.parts, hcardL q.1 q.2⟩).1
      let g := decVecEquivGapVec L (m - j)
        ⟨fun i => u i / 2, ⟨hq.2.2.2.1, by dsimp only [u]; have := hq.2.2.1; omega⟩⟩
      ⟨g.1, ⟨hq.2.2.2.2, g.2⟩⟩
    have hEquiv1 :
        {q // q ∈ S} ≃
        {g : Fin L → ℕ // (∀ i : Fin L, gmin_eu ℓ j i ≤ g i) ∧
          (∑ i : Fin L, (i.1 + 1) * g i) = m - j} :=
      Equiv.ofBijective toGap ⟨?inj, ?surj⟩
    · have hEquiv2 :
          {g : Fin L → ℕ // (∑ i : Fin L, (i.1 + 1) * g i) =
            m - j - ∑ i : Fin L, (i.1 + 1) * gmin_eu ℓ j i} ≃
          {g : Fin L → ℕ // (∑ i : Fin L, (i.1 + 1) * g i) = m - E_eu ℓ j} :=
        Equiv.subtypeEquivRight fun _ => by rw [hsubEq]
      exact Fintype.card_congr
        ((hEquiv1.trans (gapShiftEquiv L (m - j) (gmin_eu ℓ j) hWle)).trans
          (hEquiv2.trans (gapVecEquivBoundedPart L (m - E_eu ℓ j))))
    · intro q₁ q₂ h
      have hval : (toGap q₁).1 = (toGap q₂).1 := congrArg Subtype.val h
      have hq₁ := hextract q₁.1 q₁.2
      have hq₂ := hextract q₂.1 q₂.2
      have hqL₁ := hcardL q₁.1 q₁.2
      have hqL₂ := hcardL q₂.1 q₂.2
      have hg_eq :
          decVecEquivGapVec L (m - j)
            ⟨fun i => (sortedListEquiv L ⟨q₁.1.parts, hqL₁⟩).1 i / 2,
             ⟨hq₁.2.2.2.1, by dsimp only; have := hq₁.2.2.1; omega⟩⟩ =
          decVecEquivGapVec L (m - j)
            ⟨fun i => (sortedListEquiv L ⟨q₂.1.parts, hqL₂⟩).1 i / 2,
             ⟨hq₂.2.2.2.1, by dsimp only; have := hq₂.2.2.1; omega⟩⟩ :=
        Subtype.ext hval
      have hv_eq := congrArg Subtype.val ((decVecEquivGapVec L (m - j)).injective hg_eq)
      have hu_eq :
          sortedListEquiv L ⟨q₁.1.parts, hqL₁⟩ = sortedListEquiv L ⟨q₂.1.parts, hqL₂⟩ := by
        apply Subtype.ext
        funext i
        have hi := congrFun hv_eq i
        rw [hq₁.2.1 i, hq₂.2.1 i]
        dsimp only at hi
        rw [hi]
      have hs := (sortedListEquiv L).injective hu_eq
      exact Subtype.ext (Nat.Partition.ext (congrArg Subtype.val hs))
    · intro g
      let v := (decVecEquivGapVec L (m - j)).symm ⟨g.1, g.2.2⟩
      have hv_step : ∀ i : Fin L, (hi : i.1 + 1 < L) →
          v.1 i - v.1 ⟨i.1 + 1, hi⟩ = g.1 i := by
        intro i hi
        have hinv := congrFun (congrArg Subtype.val
          ((decVecEquivGapVec L (m - j)).right_inv ⟨g.1, g.2.2⟩)) i
        simpa [decVecEquivGapVec, v, dite_eq_left hi] using hinv
      have hv_last : ∀ i : Fin L, (hi : ¬ i.1 + 1 < L) → v.1 i = g.1 i := by
        intro i hi
        have hinv := congrFun (congrArg Subtype.val
          ((decVecEquivGapVec L (m - j)).right_inv ⟨g.1, g.2.2⟩)) i
        simpa [decVecEquivGapVec, v, dite_eq_right hi] using hinv
      let u : Fin L → ℕ := fun i => if i.1 < 2 * j + 1 then 2 * v.1 i + 1 else 2 * v.1 i
      have hu_dec : ∀ i : Fin L, (hi : i.1 + 1 < L) → u ⟨i.1 + 1, hi⟩ ≤ u i := by
        intro i hi
        have hle := v.2.1 i hi
        dsimp only [u]
        split_ifs <;> omega
      have hv_pos : ∀ i : Fin L, 1 ≤ v.1 i := by
        intro i
        have hanti := antitone_of_step_odd5 v.2.1
        have hle : v.1 ⟨L - 1, by omega⟩ ≤ v.1 i := hanti (show i.1 ≤ L - 1 by omega)
        have hlast := hv_last ⟨L - 1, by omega⟩ (by dsimp; omega)
        have hge := g.2.1 ⟨L - 1, by omega⟩
        have hmg : gmin_eu ℓ j ⟨L - 1, by omega⟩ = 1 := by
          unfold gmin_eu
          change (if (L - 1) < 2 * j ∨ (L - 1) + 1 = L then 1 else 0) = 1
          rw [ite_eq_left (Or.inr (by omega))]
        omega
      have hu_ge2 : ∀ i : Fin L, 2 ≤ u i := by
        intro i
        have := hv_pos i
        dsimp only [u]
        split_ifs <;> omega
      have hu_odd_iff : ∀ i : Fin L, Odd (u i) ↔ i.1 < 2 * j + 1 := by
        intro i
        dsimp only [u]
        split_ifs with hi
        · exact ⟨fun _ => hi, fun _ => ⟨v.1 i, rfl⟩⟩
        · exact ⟨fun h => absurd h (Nat.not_odd_iff_even.mpr (even_two_mul _)),
            fun h => absurd h hi⟩
      have hu_even_iff : ∀ i : Fin L, Even (u i) ↔ ¬ i.1 < 2 * j + 1 := by
        intro i
        rw [← Nat.not_odd_iff_even, hu_odd_iff]
      let s := (sortedListEquiv L).symm ⟨u, hu_dec⟩
      have hs_eq : s.1 = (List.ofFn u : Multiset ℕ) := rfl
      have hsum_s : s.1.sum = 2 * m + 1 := by
        rw [hs_eq, Multiset.sum_coe, List.sum_ofFn]
        have h1 : ∑ i : Fin L, u i =
            (∑ i : Fin L, 2 * v.1 i) + ∑ i : Fin L, (if i.1 < 2 * j + 1 then 1 else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [u]
          split_ifs <;> omega
        have h2 : (∑ i : Fin L, (if i.1 < 2 * j + 1 then 1 else 0)) = 2 * j + 1 := by
          have : (∑ i : Fin L, (if i.1 < 2 * j + 1 then 1 else 0)) =
              (Finset.univ.filter fun i : Fin L => i.1 < 2 * j + 1).card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [this, card_filter_lt_fin hkL]
        rw [h1, ← Finset.mul_sum, v.2.2, h2]
        omega
      let q : Nat.Partition (2 * m + 1) :=
        { parts := s.1
          parts_pos := by
            intro x hx
            rw [hs_eq] at hx
            rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hx) with ⟨i, rfl⟩
            have := hu_ge2 i; omega
          parts_sum := hsum_s }
      have hqO_card : (partsOfParity .odd q).card = 2 * j + 1 := by
        unfold partsOfParity
        have hc := card_filter_ofFn_odd5 u (fun k => Parity.odd.matches k)
        change ((List.ofFn u : Multiset ℕ).filter (fun k => Parity.odd.matches k)).card = 2 * j + 1
        rw [hc]
        have hfilt : (Finset.univ.filter fun i : Fin L => Parity.odd.matches (u i)) =
            Finset.univ.filter fun i : Fin L => i.1 < 2 * j + 1 := by
          ext i; simp [hu_odd_iff]
        rw [hfilt, card_filter_lt_fin hkL]
      have hqE_card : (partsOfParity .even q).card = ℓ := by
        have h := congrArg Multiset.card (partsOfParity_add_flip .even q)
        rw [Multiset.card_add, Parity.flip_even, hqO_card, show q.parts.card = L from s.2] at h
        dsimp [L] at h; omega
      have hq_mem : q ∈ S := by
        rw [Finset.mem_filter]
        refine ⟨?_, hqE_card, hqO_card⟩
        simp only [Q_eu_od, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          separatedPred, Parity.flip_even, satisfiesMult_distinct, satisfiesMult_unrestricted,
          forall_const, and_true, not_true_eq_false, false_implies]
        refine ⟨?_, ?_, ?_⟩
        · unfold partsOfParity
          change ((List.ofFn u : Multiset ℕ).filter (fun k => Parity.odd.matches k)).Nodup
          rw [ofFn_filter_eq_map_odd5, Multiset.nodup_map_iff_inj_on (Finset.nodup _)]
          intro a ha b hb heq
          have ha_mem : a ∈ Finset.univ.filter fun x : Fin L => Parity.odd.matches (u x) := ha
          have hb_mem : b ∈ Finset.univ.filter fun x : Fin L => Parity.odd.matches (u x) := hb
          have ha' : a.1 < 2 * j + 1 := (hu_odd_iff a).mp (Finset.mem_filter.mp ha_mem).2
          have hb' : b.1 < 2 * j + 1 := (hu_odd_iff b).mp (Finset.mem_filter.mp hb_mem).2
          have hstep_v : ∀ x : Fin L, x.1 < 2 * j → (hx : x.1 + 1 < L) →
              v.1 ⟨x.1 + 1, hx⟩ < v.1 x := by
            intro x hxj hx
            have hst := hv_step x hx
            have hge := g.2.1 x
            have hmg : gmin_eu ℓ j x = 1 := by
              unfold gmin_eu
              rw [ite_eq_left (Or.inl hxj)]
            omega
          have hstrict_pref : ∀ d (x : ℕ) (hxd : x + (d + 1) < 2 * j + 1),
              v.1 ⟨x + (d + 1), by omega⟩ < v.1 ⟨x, by omega⟩ := by
            intro d
            induction d with
            | zero =>
              intro x hxd
              exact hstep_v ⟨x, by omega⟩ (show x < 2 * j by omega) (by dsimp; omega)
            | succ d ih =>
              intro x hxd
              exact (hstep_v ⟨x + (d + 1), by omega⟩ (show x + (d + 1) < 2 * j by omega)
                (by dsimp; omega)).trans (ih x (by omega))
          by_contra hne
          have hne_val : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · have hlt_v := hstrict_pref (b.1 - a.1 - 1) a.1 (by omega)
            have h1 : (⟨a.1 + (b.1 - a.1 - 1 + 1), by omega⟩ : Fin L) = b :=
              Fin.ext (by dsimp; omega)
            have h2 : (⟨a.1, a.2⟩ : Fin L) = a := Fin.ext rfl
            rw [h1, h2] at hlt_v
            dsimp only [u] at heq
            rw [ite_eq_left ha', ite_eq_left hb'] at heq
            omega
          · have hlt_v := hstrict_pref (a.1 - b.1 - 1) b.1 (by omega)
            have h1 : (⟨b.1 + (a.1 - b.1 - 1 + 1), by omega⟩ : Fin L) = a :=
              Fin.ext (by dsimp; omega)
            have h2 : (⟨b.1, b.2⟩ : Fin L) = b := Fin.ext rfl
            rw [h1, h2] at hlt_v
            dsimp only [u] at heq
            rw [ite_eq_left ha', ite_eq_left hb'] at heq
            omega
        · intro x hx y hy
          rcases mem_partsOfParity.mp hx with ⟨hxq, hxo⟩
          rcases mem_partsOfParity.mp hy with ⟨hyq, hye⟩
          rw [show q.parts = (List.ofFn u : Multiset ℕ) from rfl] at hxq hyq
          rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hxq) with ⟨a, rfl⟩
          rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hyq) with ⟨b, rfl⟩
          have ha : a.1 < 2 * j + 1 := (hu_odd_iff a).mp hxo
          have hb : ¬ b.1 < 2 * j + 1 := (hu_even_iff b).mp hye
          have hanti := antitone_of_step_odd5 v.2.1
          have hle : v.1 b ≤ v.1 a := hanti (show a.1 ≤ b.1 by omega)
          dsimp only [u]
          rw [ite_eq_left ha, ite_eq_right hb]
          omega
        · intro h1
          change 1 ∈ (List.ofFn u : Multiset ℕ) at h1
          rcases List.mem_ofFn.mp (Multiset.mem_coe.mp h1) with ⟨i, hi⟩
          have := hu_ge2 i; omega
      refine ⟨⟨q, hq_mem⟩, ?_⟩
      apply Subtype.ext
      dsimp only [toGap]
      have hu_sorted :
          (sortedListEquiv L ⟨q.parts, hcardL q hq_mem⟩).1 = u := by
        have h1 : (⟨q.parts, hcardL q hq_mem⟩ :
            {s : Multiset ℕ // s.card = L}) = (sortedListEquiv L).symm ⟨u, hu_dec⟩ :=
          Subtype.ext rfl
        rw [h1]
        exact congrArg Subtype.val ((sortedListEquiv L).right_inv ⟨u, hu_dec⟩)
      have hdiv : (fun i : Fin L =>
          (sortedListEquiv L ⟨q.parts, hcardL q hq_mem⟩).1 i / 2) = v.1 := by
        funext i
        rw [hu_sorted]
        dsimp only [u]
        split_ifs <;> omega
      have hsub :
          (⟨fun i => (sortedListEquiv L ⟨q.parts, hcardL q hq_mem⟩).1 i / 2,
            ⟨(hextract q hq_mem).2.2.2.1,
              by dsimp only; have := (hextract q hq_mem).2.2.1; omega⟩⟩ :
            {w : Fin L → ℕ // (∀ i : Fin L, (hi : i.1 + 1 < L) → w ⟨i.1 + 1, hi⟩ ≤ w i) ∧
              (∑ i : Fin L, w i) = m - j}) = v :=
        Subtype.ext hdiv
      rw [hsub]
      exact congrArg Subtype.val ((decVecEquivGapVec L (m - j)).right_inv ⟨g.1, g.2.2⟩)
  · rw [ite_eq_right hEm]
    suffices hS0 : S = ∅ by rw [hS0, Finset.card_empty]
    ext q
    simp only [Finset.notMem_empty, iff_false]
    intro hq
    have h := hextract q hq
    set u := (sortedListEquiv L ⟨q.parts, hcardL q hq⟩).1
    have hsum_v : ∑ i : Fin L, u i / 2 = m - j := by omega
    let g := decVecEquivGapVec L (m - j) ⟨fun i => u i / 2, ⟨h.2.2.2.1, hsum_v⟩⟩
    have hle : (∑ i : Fin L, (i.1 + 1) * gmin_eu ℓ j i) ≤ ∑ i : Fin L, (i.1 + 1) * g.1 i :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h.2.2.2.2 i)
    rw [g.2] at hle
    omega

/-- Exact conjugate sum formula for `q_eu_od .andrews (2 * m + 1)`. -/
theorem q_eu_od_andrews_odd_eq_sum_bounded (m : ℕ) :
    q_eu_od .andrews (2 * m + 1) =
      ∑ j ∈ Finset.range (m + 1), ∑ ℓ ∈ Finset.range (m + 1),
        if E_eu ℓ j ≤ m then boundedPartCount (2 * j + 1 + ℓ) (m - E_eu ℓ j) else 0 := by
  unfold q_eu_od
  have hmaps : ∀ q ∈ Q_eu_od .andrews (2 * m + 1),
      ((partsOfParity .odd q).card / 2, (partsOfParity .even q).card) ∈
        Finset.range (m + 1) ×ˢ Finset.range (m + 1) := by
    intro q hq
    simp only [Q_eu_od, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      separatedPred, Parity.flip_even, satisfiesMult_distinct, satisfiesMult_unrestricted,
      forall_const, and_true, not_true_eq_false, false_implies] at hq
    have hge2 : ∀ x ∈ q.parts, 2 ≤ x := by
      intro x hx
      have hpos := q.parts_pos hx
      have hne1 : x ≠ 1 := fun h => hq.2.2 (h ▸ hx)
      omega
    have hsum2 := Multiset.card_nsmul_le_sum (s := q.parts) (a := 2) hge2
    rw [smul_eq_mul, q.parts_sum] at hsum2
    have hcards := congrArg Multiset.card (partsOfParity_add_flip .even q)
    rw [Multiset.card_add, Parity.flip_even] at hcards
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ _ => ?_
  have hfilt :
      (Q_eu_od .andrews (2 * m + 1)).filter
        (fun q => ((partsOfParity .odd q).card / 2, (partsOfParity .even q).card) = (j, ℓ)) =
      (Q_eu_od .andrews (2 * m + 1)).filter fun q =>
        (partsOfParity .even q).card = ℓ ∧ (partsOfParity .odd q).card = 2 * j + 1 := by
    ext q
    simp only [Finset.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨hq, h1, h2⟩
      rcases odd_card_odd_parts_odd5 q with ⟨r, hr⟩
      exact ⟨hq, h2, by omega⟩
    · rintro ⟨hq, h2, h1⟩
      exact ⟨hq, by omega, h2⟩
  rw [hfilt, card_Q_eu_od_fiber m ℓ j]

/-- Closed-form decomposition of `q_eu_od .andrews (2 * m + 1)` into classical partition counts. -/
theorem q_eu_od_andrews_odd_eq_sum_partCount (m : ℕ) :
    q_eu_od .andrews (2 * m + 1) =
      ∑ j ∈ Finset.range (m + 1),
        if 2 * j * j + 4 * j + 1 ≤ m then
          partCount (m - 2 * j * (j + 1)) - boundedPartCount (2 * j) (m - 2 * j * (j + 1))
        else 0 := by
  rw [q_eu_od_andrews_odd_eq_sum_bounded m]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2j : 2 * j * (j + 1) = 2 * j * j + 2 * j := by ring
  by_cases hj : 2 * j * j + 4 * j + 1 ≤ m
  · rw [ite_eq_left hj]
    set W := m - 2 * j * (j + 1)
    have hW_eq : W = m - (2 * j * j + 2 * j) := by dsimp [W]; rw [h2j]
    have htail := partCount_eq_bounded_add_tail (2 * j) W
    have hsub :
        partCount W - boundedPartCount (2 * j) W =
          ∑ M ∈ Finset.Icc (2 * j + 1) W, boundedPartCount M (W - M) := by omega
    rw [hsub, ← Finset.sum_filter]
    refine Finset.sum_bij (fun ℓ _ => 2 * j + 1 + ℓ) ?hi ?inj ?surj ?eq
    · intro ℓ hℓ
      rcases Finset.mem_filter.mp hℓ with ⟨_, hE⟩
      unfold E_eu at hE
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro ℓ₁ _ ℓ₂ _ h; omega
    · intro M hM
      rcases Finset.mem_Icc.mp hM with ⟨h1, h2⟩
      refine ⟨M - (2 * j + 1), ?_, by omega⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr (by omega), by unfold E_eu; omega⟩
    · intro ℓ _
      congr 1
      unfold E_eu
      omega
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    rw [ite_eq_right (by unfold E_eu; omega)]

/-! ### Section 2: Splitting `q_od_eu .andrews (2 * m + 1)` into `noOnePartCount (m + 1)` and `oddHigherSlice m` -/

/-- Minimum `m` for total length `L` and odd-part half-count `j` in `Q_od_eu .andrews (2 * m + 1)`. -/
private def shiftOdd (L j : ℕ) : ℕ :=
  E_od (L - (2 * j + 1)) j

/-- Sum of all `j ≥ 1` (`k = 2 * j + 1 ≥ 3` odd parts) fibers of `q_od_eu .andrews (2 * m + 1)`,
grouped by total part count `L = ℓ + (2 * j + 1)`. -/
private def oddHigherSlice (m : ℕ) : ℕ :=
  ∑ L ∈ Finset.Icc 3 m, ∑ j ∈ Finset.Icc 1 ((L - 1) / 2),
    if shiftOdd L j ≤ m then boundedPartCount L (m - shiftOdd L j) else 0

private theorem E_od_ge_len {ℓ j : ℕ} (hj : 1 ≤ j) :
    ℓ + (2 * j + 1) ≤ E_od ℓ j := by
  unfold E_od
  split_ifs with h0
  · have hmul : 2 * j + 1 ≤ (2 * j + 1) * (j + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
    omega
  · have h1 : ℓ ≤ (2 * j + 2) * ℓ :=
      Nat.le_mul_of_pos_left _ (by omega)
    have h2 : 2 * j + 1 ≤ (2 * j + 1) * (j + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
    omega

private theorem q_od_eu_j0_eq_noOnePartCount {m : ℕ} (hm : 1 ≤ m) :
    (∑ ℓ ∈ Finset.range (m + 1),
      if E_od ℓ 0 ≤ m then boundedPartCount (ℓ + 1) (m - E_od ℓ 0) else 0) =
    noOnePartCount (m + 1) := by
  rw [noOnePartCount_eq_sum_bounded (m + 1) (by omega)]
  refine Finset.sum_bij (fun ℓ _ => ℓ + 1) ?hi ?inj ?surj ?eq
  · intro ℓ hℓ
    have hlt := Finset.mem_range.mp hℓ
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro ℓ₁ _ ℓ₂ _ h; omega
  · intro L hL
    rcases Finset.mem_Icc.mp hL with ⟨h1, h2⟩
    exact ⟨L - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro ℓ _
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
    · have hE0 : E_od 0 0 = 1 := rfl
      rw [hE0, ite_eq_left hm, ite_eq_left (by omega : 2 * (0 + 1) ≤ m + 1)]
      have hsubEq : m + 1 - 2 * (0 + 1) = m - 1 := by omega
      rw [hsubEq]
    · have hE : E_od ℓ 0 = 2 * ℓ + 1 := by
        unfold E_od
        rw [ite_eq_right (by omega)]
      rw [hE]
      by_cases hle : 2 * ℓ + 1 ≤ m
      · rw [ite_eq_left hle, ite_eq_left (by omega : 2 * (ℓ + 1) ≤ m + 1)]
        congr 1; omega
      · rw [ite_eq_right hle, ite_eq_right (by omega : ¬ 2 * (ℓ + 1) ≤ m + 1)]

private theorem q_od_eu_jge1_eq_oddHigherSlice (m : ℕ) :
    (∑ j ∈ Finset.range m, ∑ ℓ ∈ Finset.range (m + 1),
      if E_od ℓ (j + 1) ≤ m then boundedPartCount (ℓ + (2 * (j + 1) + 1)) (m - E_od ℓ (j + 1))
      else 0) =
    oddHigherSlice m := by
  unfold oddHigherSlice
  have hL_prod :
      (∑ j ∈ Finset.range m, ∑ ℓ ∈ Finset.range (m + 1),
        if E_od ℓ (j + 1) ≤ m then
          boundedPartCount (ℓ + (2 * (j + 1) + 1)) (m - E_od ℓ (j + 1))
        else 0) =
      ∑ x ∈ (Finset.range m ×ˢ Finset.range (m + 1)).filter
        (fun x => E_od x.2 (x.1 + 1) ≤ m),
        boundedPartCount (x.2 + (2 * (x.1 + 1) + 1)) (m - E_od x.2 (x.1 + 1)) := by
    rw [← Finset.sum_product', Finset.sum_filter]
  have hR_prod :
      (∑ L ∈ Finset.Icc 3 m, ∑ j ∈ Finset.Icc 1 ((L - 1) / 2),
        if shiftOdd L j ≤ m then boundedPartCount L (m - shiftOdd L j) else 0) =
      ∑ y ∈ (Finset.Icc 3 m ×ˢ Finset.Icc 1 m).filter
        (fun y => 2 * y.2 + 1 ≤ y.1 ∧ shiftOdd y.1 y.2 ≤ m),
        boundedPartCount y.1 (m - shiftOdd y.1 y.2) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun L hL => ?_
    rcases Finset.mem_Icc.mp hL with ⟨hL3, hLm⟩
    have hsub : Finset.Icc 1 ((L - 1) / 2) ⊆ Finset.Icc 1 m :=
      Finset.Icc_subset_Icc_right (by omega)
    have hEq_sub :
        (∑ j ∈ Finset.Icc 1 ((L - 1) / 2),
          if 2 * j + 1 ≤ L ∧ shiftOdd L j ≤ m then boundedPartCount L (m - shiftOdd L j) else 0) =
        ∑ j ∈ Finset.Icc 1 m,
          if 2 * j + 1 ≤ L ∧ shiftOdd L j ≤ m then boundedPartCount L (m - shiftOdd L j) else 0 := by
      refine Finset.sum_subset hsub fun j hjIcc hjnot => ?_
      have hj1 := (Finset.mem_Icc.mp hjIcc).1
      have hnot2j : ¬ 2 * j + 1 ≤ L := fun h2j =>
        hjnot (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
      rw [ite_eq_right (fun h => hnot2j h.1)]
    rw [← hEq_sub]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjL := (Finset.mem_Icc.mp hj).2
    have h2j : 2 * j + 1 ≤ L := by omega
    by_cases hsh : shiftOdd L j ≤ m
    · rw [ite_eq_left hsh, ite_eq_left ⟨h2j, hsh⟩]
    · rw [ite_eq_right hsh, ite_eq_right (fun h => hsh h.2)]
  rw [hL_prod, hR_prod]
  refine Finset.sum_bij
    (fun x _ => (x.2 + (2 * (x.1 + 1) + 1), x.1 + 1))
    ?hi ?inj ?surj ?eq
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxP, hEm⟩
    rcases Finset.mem_product.mp hxP with ⟨hj, hℓ⟩
    have hL_le : x.2 + (2 * (x.1 + 1) + 1) ≤ m :=
      (E_od_ge_len (Nat.succ_pos x.1)).trans hEm
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨Finset.mem_Icc.mpr ⟨by omega, hL_le⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ⟨by omega, ?_⟩⟩
    dsimp only [shiftOdd]
    have hsub : x.2 + (2 * (x.1 + 1) + 1) - (2 * (x.1 + 1) + 1) = x.2 := by omega
    rwa [hsub]
  · rintro ⟨j₁, ℓ₁⟩ _ ⟨j₂, ℓ₂⟩ _ h
    rcases Prod.mk.inj h with ⟨hL, hj⟩
    exact Prod.ext (by omega) (by omega)
  · rintro ⟨L, j⟩ hy
    rcases Finset.mem_filter.mp hy with ⟨hyP, h2j, hEm⟩
    rcases Finset.mem_product.mp hyP with ⟨hLIcc, hjIcc⟩
    rcases Finset.mem_Icc.mp hLIcc with ⟨hL3, hLm⟩
    rcases Finset.mem_Icc.mp hjIcc with ⟨hj1, hjm⟩
    refine ⟨(j - 1, L - (2 * j + 1)), ?_, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
    rw [Finset.mem_filter, Finset.mem_product]
    have hjEq : (j - 1) + 1 = j := by omega
    refine ⟨⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
    dsimp only [shiftOdd] at hEm
    rwa [hjEq]
  · rintro ⟨j, ℓ⟩ _
    dsimp only [shiftOdd]
    have hsub : ℓ + (2 * (j + 1) + 1) - (2 * (j + 1) + 1) = ℓ := by omega
    rw [hsub]

private theorem q_od_eu_andrews_odd_split {m : ℕ} (hm : 1 ≤ m) :
    q_od_eu .andrews (2 * m + 1) = noOnePartCount (m + 1) + oddHigherSlice m := by
  rw [q_od_eu_andrews_odd_eq_sum_bounded m, Finset.sum_comm, Finset.sum_range_succ']
  rw [add_comm]
  congr 1
  · exact q_od_eu_j0_eq_noOnePartCount hm
  · exact q_od_eu_jge1_eq_oddHigherSlice m


/-! ### Section 3: Slice `j = 0` of `q_eu_od` Dominates `noOnePartCount (m + 1) + 5 * oddHigherSlice m` -/

/-- Closed-form triple assignment `(j, copy) ↦ (a, b, c)` for `j = 0` (`copy = 0`) and
`j ≥ 1` (`copy ∈ 0..4`), with `c ≥ 1` and
`a * (L + 1) + b * (L + 2) + c * (L + 3) ≤ shiftOdd L j` for all `L ≥ 11`. -/
private def quintTriple (x : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  match x.1, x.2 with
  | 0, _ => (0, 0, 1)
  | 1, 0 => (1, 0, 1)
  | 1, 1 => (0, 1, 1)
  | 1, 2 => (0, 0, 2)
  | 1, 3 => (2, 0, 1)
  | 1, 4 => (1, 1, 1)
  | 2, 0 => (0, 2, 1)
  | 2, 1 => (1, 0, 2)
  | 2, 2 => (0, 1, 2)
  | 2, 3 => (0, 0, 3)
  | 2, 4 => (3, 0, 1)
  | 3, 0 => (2, 1, 1)
  | 3, 1 => (1, 2, 1)
  | 3, 2 => (0, 3, 1)
  | 3, 3 => (2, 0, 2)
  | 3, 4 => (1, 1, 2)
  | 4, 0 => (0, 2, 2)
  | 4, 1 => (1, 0, 3)
  | 4, 2 => (0, 1, 3)
  | 4, 3 => (0, 0, 4)
  | 4, 4 => (2, 1, 2)
  | j, c => (j - 1 - c, c, 1)

private def tailIdxSet (L : ℕ) : Finset (ℕ × ℕ) :=
  insert (0, 0) (Finset.Icc 1 ((L - 1) / 2) ×ˢ Finset.range 5)

private theorem quintTriple_c_pos {L : ℕ} (x : ℕ × ℕ) (hx : x ∈ tailIdxSet L) :
    1 ≤ (quintTriple x).2.2 := by
  rcases Finset.mem_insert.mp hx with rfl | hmem
  · decide
  · rcases Finset.mem_product.mp hmem with ⟨hj, hc⟩
    have hc5 : x.2 < 5 := Finset.mem_range.mp hc
    rcases x with ⟨j, c⟩
    dsimp only at hc5 ⊢
    by_cases hj5 : 5 ≤ j
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj5
      simp [quintTriple]
    · have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
      rcases hj_cases with rfl | rfl | rfl | rfl | rfl <;>
        rcases hc_cases with rfl | rfl | rfl | rfl | rfl <;>
        decide

private theorem quintTriple_ge_5 {j c : ℕ} (hj : 5 ≤ j) :
    quintTriple (j, c) = (j - 1 - c, c, 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rfl

private theorem quintTriple_small_not_ge_5 {L : ℕ} {x : ℕ × ℕ} (hx : x ∈ tailIdxSet L)
    (hsmall : x.1 ≤ 4) :
    ¬ ((quintTriple x).2.2 = 1 ∧
        5 ≤ (quintTriple x).1 + (quintTriple x).2.1 + (quintTriple x).2.2) := by
  rcases Finset.mem_insert.mp hx with rfl | hmem
  · decide
  · rcases Finset.mem_product.mp hmem with ⟨hj, hc⟩
    have hc5 : x.2 < 5 := Finset.mem_range.mp hc
    rcases x with ⟨j, c⟩
    dsimp only at hsmall hc5 ⊢
    have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
      have := (Finset.mem_Icc.mp hj).1; omega
    have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl <;>
      rcases hc_cases with rfl | rfl | rfl | rfl | rfl <;>
      decide

private theorem quintTriple_injOn (L : ℕ) :
    Set.InjOn quintTriple (tailIdxSet L) := by
  intro x₁ hx₁ x₂ hx₂ hEq
  simp only [Finset.mem_coe] at hx₁ hx₂
  by_cases h51 : 5 ≤ x₁.1
  · have h52 : 5 ≤ x₂.1 := by
      by_contra hlt
      have hsm := quintTriple_small_not_ge_5 hx₂ (by omega)
      have hc1 : x₁.2 < 5 := by
        rcases Finset.mem_insert.mp hx₁ with rfl | hm
        · omega
        · exact Finset.mem_range.mp (Finset.mem_product.mp hm).2
      rcases x₁ with ⟨j₁, c₁⟩
      dsimp only at h51 hc1
      rw [← hEq, quintTriple_ge_5 h51] at hsm
      dsimp only at hsm
      exact hsm ⟨rfl, by omega⟩
    have hc1 : x₁.2 < 5 := by
      rcases Finset.mem_insert.mp hx₁ with rfl | hm
      · omega
      · exact Finset.mem_range.mp (Finset.mem_product.mp hm).2
    have hc2 : x₂.2 < 5 := by
      rcases Finset.mem_insert.mp hx₂ with rfl | hm
      · omega
      · exact Finset.mem_range.mp (Finset.mem_product.mp hm).2
    rcases x₁ with ⟨j₁, c₁⟩
    rcases x₂ with ⟨j₂, c₂⟩
    dsimp only at h51 h52 hc1 hc2
    rw [quintTriple_ge_5 h51, quintTriple_ge_5 h52] at hEq
    have ha : j₁ - 1 - c₁ = j₂ - 1 - c₂ := congrArg Prod.fst hEq
    have hb : c₁ = c₂ := congrArg (fun t => t.2.1) hEq
    exact Prod.ext (by omega) hb
  · by_cases h52 : 5 ≤ x₂.1
    · exfalso
      have hsm := quintTriple_small_not_ge_5 hx₁ (by omega)
      have hc2 : x₂.2 < 5 := by
        rcases Finset.mem_insert.mp hx₂ with rfl | hm
        · omega
        · exact Finset.mem_range.mp (Finset.mem_product.mp hm).2
      rcases x₂ with ⟨j₂, c₂⟩
      dsimp only at h52 hc2
      rw [hEq, quintTriple_ge_5 h52] at hsm
      dsimp only at hsm
      exact hsm ⟨rfl, by omega⟩
    · have hfin : ∀ y ∈ tailIdxSet L, y.1 ≤ 4 →
          y ∈ ({(0, 0),
                (1, 0), (1, 1), (1, 2), (1, 3), (1, 4),
                (2, 0), (2, 1), (2, 2), (2, 3), (2, 4),
                (3, 0), (3, 1), (3, 2), (3, 3), (3, 4),
                (4, 0), (4, 1), (4, 2), (4, 3), (4, 4)} : Finset (ℕ × ℕ)) := by
        intro y hy hy4
        rcases Finset.mem_insert.mp hy with rfl | hm
        · simp
        · rcases Finset.mem_product.mp hm with ⟨hj, hc⟩
          have hj1 := (Finset.mem_Icc.mp hj).1
          have hc5 := Finset.mem_range.mp hc
          rcases y with ⟨j, c⟩
          dsimp only at hy4 hj1 hc5
          have hj_c : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
          have hc_c : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
          rcases hj_c with rfl | rfl | rfl | rfl <;>
            rcases hc_c with rfl | rfl | rfl | rfl | rfl <;>
            simp
      have hm1 := hfin x₁ hx₁ (by omega)
      have hm2 := hfin x₂ hx₂ (by omega)
      have hsmall_inj :
          ∀ u₁ ∈ ({(0, 0),
                (1, 0), (1, 1), (1, 2), (1, 3), (1, 4),
                (2, 0), (2, 1), (2, 2), (2, 3), (2, 4),
                (3, 0), (3, 1), (3, 2), (3, 3), (3, 4),
                (4, 0), (4, 1), (4, 2), (4, 3), (4, 4)} : Finset (ℕ × ℕ)),
          ∀ u₂ ∈ ({(0, 0),
                (1, 0), (1, 1), (1, 2), (1, 3), (1, 4),
                (2, 0), (2, 1), (2, 2), (2, 3), (2, 4),
                (3, 0), (3, 1), (3, 2), (3, 3), (3, 4),
                (4, 0), (4, 1), (4, 2), (4, 3), (4, 4)} : Finset (ℕ × ℕ)),
            quintTriple u₁ = quintTriple u₂ → u₁ = u₂ := by
        decide
      exact hsmall_inj x₁ hm1 x₂ hm2 hEq

private theorem shiftOdd_ge_mul {L j : ℕ} (h2j : 2 * j + 1 ≤ L) :
    (j + 1) * L + j ≤ shiftOdd L j := by
  unfold shiftOdd E_od
  by_cases h0 : L - (2 * j + 1) = 0
  · rw [ite_eq_left h0]
    have hL : L = 2 * j + 1 := by omega
    rw [hL]
    have hring : (j + 1) * (2 * j + 1) = (2 * j + 1) * (j + 1) := by ring
    omega
  · rw [ite_eq_right h0]
    set ℓ := L - (2 * j + 1)
    have hL : L = ℓ + (2 * j + 1) := by omega
    rw [hL]
    have h1 : (j + 1) * (ℓ + (2 * j + 1)) + j =
        (j + 1) * ℓ + (2 * j + 1) * (j + 1) + j := by ring
    have h2 : (j + 1) * ℓ ≤ (2 * j + 2) * ℓ := Nat.mul_le_mul_right ℓ (by omega)
    omega

private theorem quintTriple_weight_le {L : ℕ} (hL : 11 ≤ L) (x : ℕ × ℕ)
    (hx : x ∈ tailIdxSet L) :
    (quintTriple x).1 * (L + 1) + (quintTriple x).2.1 * (L + 2) +
      (quintTriple x).2.2 * (L + 3) ≤ shiftOdd L x.1 := by
  by_cases h5 : 5 ≤ x.1
  · have hmem : x ∈ Finset.Icc 1 ((L - 1) / 2) ×ˢ Finset.range 5 := by
      rcases Finset.mem_insert.mp hx with rfl | hm
      · dsimp at h5; omega
      · exact hm
    rcases Finset.mem_product.mp hmem with ⟨hj, hc⟩
    have hjL := (Finset.mem_Icc.mp hj).2
    have hc5 := Finset.mem_range.mp hc
    rcases x with ⟨j, c⟩
    dsimp only at h5 hjL hc5 ⊢
    rw [quintTriple_ge_5 h5]
    dsimp only
    have hsh := shiftOdd_ge_mul (L := L) (j := j) (by omega)
    have hsum : (j - 1 - c) + c + 1 = j := by omega
    have hwt :
        (j - 1 - c) * (L + 1) + c * (L + 2) + 1 * (L + 3) = j * L + j + c + 2 := by
      have h1 : (j - 1 - c) * (L + 1) + c * (L + 1) + 1 * (L + 1) = j * (L + 1) := by
        rw [← add_mul, ← add_mul, hsum]
      have h2 : c * (L + 2) = c * (L + 1) + c := by ring
      have h3 : 1 * (L + 3) = 1 * (L + 1) + 2 := by ring
      have h4 : j * (L + 1) = j * L + j := by ring
      omega
    have hmul : (j + 1) * L = j * L + L := by ring
    omega
  · rcases Finset.mem_insert.mp hx with rfl | hm
    · simp only [quintTriple]
      unfold shiftOdd E_od
      rw [ite_eq_right (by omega)]
      omega
    · rcases Finset.mem_product.mp hm with ⟨hj, hc⟩
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hc5 := Finset.mem_range.mp hc
      rcases x with ⟨j, c⟩
      dsimp only at h5 hj1 hc5 ⊢
      have hj_c : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      have hc_c : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
      rcases hj_c with rfl | rfl | rfl | rfl
      · have hsh : shiftOdd L 1 = 4 * L - 5 := by
          unfold shiftOdd E_od; rw [ite_eq_right (by omega)]; omega
        rw [hsh]
        rcases hc_c with rfl | rfl | rfl | rfl | rfl <;> simp only [quintTriple] <;> omega
      · have hsh : shiftOdd L 2 = 6 * L - 13 := by
          unfold shiftOdd E_od; rw [ite_eq_right (by omega)]; omega
        rw [hsh]
        rcases hc_c with rfl | rfl | rfl | rfl | rfl <;> simp only [quintTriple] <;> omega
      · have hsh : shiftOdd L 3 = 8 * L - 25 := by
          unfold shiftOdd E_od; rw [ite_eq_right (by omega)]; omega
        rw [hsh]
        rcases hc_c with rfl | rfl | rfl | rfl | rfl <;> simp only [quintTriple] <;> omega
      · have hsh : shiftOdd L 4 = 10 * L - 41 := by
          unfold shiftOdd E_od; rw [ite_eq_right (by omega)]; omega
        rw [hsh]
        rcases hc_c with rfl | rfl | rfl | rfl | rfl <;> simp only [quintTriple] <;> omega

private theorem tail1_term_le {L m : ℕ} (hL : 11 ≤ L) :
    (if shiftOdd L 0 ≤ m then boundedPartCount L (m - shiftOdd L 0) else 0) +
      5 * (∑ j ∈ Finset.Icc 1 ((L - 1) / 2),
            if shiftOdd L j ≤ m then boundedPartCount L (m - shiftOdd L j) else 0) ≤
      if L + 3 ≤ m then boundedPartCount (L + 3) (m - (L + 3)) else 0 := by
  have hnotmem : (0, 0) ∉ Finset.Icc 1 ((L - 1) / 2) ×ˢ Finset.range 5 := by
    simp
  have hprod :
      (if shiftOdd L 0 ≤ m then boundedPartCount L (m - shiftOdd L 0) else 0) +
        5 * (∑ j ∈ Finset.Icc 1 ((L - 1) / 2),
              if shiftOdd L j ≤ m then boundedPartCount L (m - shiftOdd L j) else 0) =
      ∑ x ∈ tailIdxSet L,
        if shiftOdd L x.1 ≤ m then boundedPartCount L (m - shiftOdd L x.1) else 0 := by
    unfold tailIdxSet
    rw [Finset.sum_insert hnotmem]
    congr 1
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Finset.sum_const, smul_eq_mul]
  rw [hprod]
  exact sum_bounded_le_shifted_3 (by omega : 1 ≤ L)
    (tailIdxSet L) (fun x => shiftOdd L x.1) quintTriple
    (quintTriple_injOn L) (fun x hx => quintTriple_c_pos x hx)
    (fun x hx => quintTriple_weight_le hL x hx)

private theorem sum_tail1_le (m : ℕ) :
    (∑ L ∈ Finset.Icc 11 m,
      ((if shiftOdd L 0 ≤ m then boundedPartCount L (m - shiftOdd L 0) else 0) +
        5 * (∑ j ∈ Finset.Icc 1 ((L - 1) / 2),
              if shiftOdd L j ≤ m then boundedPartCount L (m - shiftOdd L j) else 0))) ≤
      ∑ M ∈ Finset.Icc 14 m, boundedPartCount M (m - M) := by
  calc
    (∑ L ∈ Finset.Icc 11 m,
      ((if shiftOdd L 0 ≤ m then boundedPartCount L (m - shiftOdd L 0) else 0) +
        5 * (∑ j ∈ Finset.Icc 1 ((L - 1) / 2),
              if shiftOdd L j ≤ m then boundedPartCount L (m - shiftOdd L j) else 0)))
        ≤ ∑ L ∈ Finset.Icc 11 m,
            if L + 3 ≤ m then boundedPartCount (L + 3) (m - (L + 3)) else 0 :=
          Finset.sum_le_sum fun L hL => tail1_term_le (Finset.mem_Icc.mp hL).1
    _ = ∑ M ∈ Finset.Icc 14 m, boundedPartCount M (m - M) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun L _ => L + 3) ?hi ?inj ?surj ?eq
          · intro L hL
            rcases Finset.mem_filter.mp hL with ⟨hLIcc, hL3⟩
            have h11 := (Finset.mem_Icc.mp hLIcc).1
            exact Finset.mem_Icc.mpr ⟨by omega, hL3⟩
          · intro L₁ _ L₂ _ h; omega
          · intro M hM
            rcases Finset.mem_Icc.mp hM with ⟨h14, hMm⟩
            refine ⟨M - 3, ?_, by omega⟩
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl

/-- Head sum (`1 ≤ L ≤ 10`) for `noOnePartCount (m + 1) + 5 * oddHigherSlice m`. -/
private def head1 (m : ℕ) : ℕ :=
  ∑ L ∈ Finset.Icc 1 10,
    ((if shiftOdd L 0 ≤ m then boundedPartCount L (m - shiftOdd L 0) else 0) +
      5 * (∑ j ∈ Finset.Icc 1 ((L - 1) / 2),
            if shiftOdd L j ≤ m then boundedPartCount L (m - shiftOdd L j) else 0))

private theorem head1_le_two_bucket {m : ℕ} (hm : 19 ≤ m) :
    1 + head1 m ≤ 150 * boundedPartCount 9 m + 21 * boundedPartCount 10 (m - 19) := by
  unfold head1
  rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 10)]
  have hle9 :
      (∑ L ∈ Finset.Icc 1 9,
        ((if shiftOdd L 0 ≤ m then boundedPartCount L (m - shiftOdd L 0) else 0) +
          5 * (∑ j ∈ Finset.Icc 1 ((L - 1) / 2),
                if shiftOdd L j ≤ m then boundedPartCount L (m - shiftOdd L j) else 0))) ≤
        149 * boundedPartCount 9 m := by
    have hterm : ∀ L ∈ Finset.Icc 1 9,
        (if shiftOdd L 0 ≤ m then boundedPartCount L (m - shiftOdd L 0) else 0) +
          5 * (∑ j ∈ Finset.Icc 1 ((L - 1) / 2),
                if shiftOdd L j ≤ m then boundedPartCount L (m - shiftOdd L j) else 0) ≤
          (1 + 5 * ((L - 1) / 2)) * boundedPartCount 9 m := by
      intro L hL
      rcases Finset.mem_Icc.mp hL with ⟨h1, h9⟩
      have h0 :
          (if shiftOdd L 0 ≤ m then boundedPartCount L (m - shiftOdd L 0) else 0) ≤
            boundedPartCount 9 m := by
        split_ifs
        · exact (boundedPartCount_mono_K h9 _).trans
            (boundedPartCount_mono_n (by decide) (Nat.sub_le _ _))
        · exact Nat.zero_le _
      have hj_le :
          (∑ j ∈ Finset.Icc 1 ((L - 1) / 2),
            if shiftOdd L j ≤ m then boundedPartCount L (m - shiftOdd L j) else 0) ≤
          ((L - 1) / 2) * boundedPartCount 9 m := by
        calc
          (∑ j ∈ Finset.Icc 1 ((L - 1) / 2),
            if shiftOdd L j ≤ m then boundedPartCount L (m - shiftOdd L j) else 0)
              ≤ ∑ _j ∈ Finset.Icc 1 ((L - 1) / 2), boundedPartCount 9 m := by
                refine Finset.sum_le_sum fun j _ => ?_
                split_ifs
                · exact (boundedPartCount_mono_K h9 _).trans
                    (boundedPartCount_mono_n (by decide) (Nat.sub_le _ _))
                · exact Nat.zero_le _
          _ = ((L - 1) / 2) * boundedPartCount 9 m := by
                have hcard : (Finset.Icc 1 ((L - 1) / 2)).card = (L - 1) / 2 := by
                  rw [Nat.card_Icc]; omega
                rw [Finset.sum_const, hcard, smul_eq_mul]
      have hmul5 := Nat.mul_le_mul_left 5 hj_le
      have hring : (1 + 5 * ((L - 1) / 2)) * boundedPartCount 9 m =
          boundedPartCount 9 m + 5 * (((L - 1) / 2) * boundedPartCount 9 m) := by ring
      omega
    calc
      (∑ L ∈ Finset.Icc 1 9, _)
          ≤ ∑ L ∈ Finset.Icc 1 9, (1 + 5 * ((L - 1) / 2)) * boundedPartCount 9 m :=
            Finset.sum_le_sum hterm
      _ = (∑ L ∈ Finset.Icc 1 9, (1 + 5 * ((L - 1) / 2))) * boundedPartCount 9 m := by
            rw [← Finset.sum_mul]
      _ ≤ 149 * boundedPartCount 9 m := by
            refine Nat.mul_le_mul_right _ ?_
            decide
  have h10 :
      (if shiftOdd 10 0 ≤ m then boundedPartCount 10 (m - shiftOdd 10 0) else 0) +
        5 * (∑ j ∈ Finset.Icc 1 ((10 - 1) / 2),
              if shiftOdd 10 j ≤ m then boundedPartCount 10 (m - shiftOdd 10 j) else 0) ≤
        21 * boundedPartCount 10 (m - 19) := by
    have hsh0 : shiftOdd 10 0 = 19 := by decide
    have hsh_ge : ∀ j ∈ Finset.Icc 1 ((10 - 1) / 2), 19 ≤ shiftOdd 10 j := by decide
    have h0 :
        (if shiftOdd 10 0 ≤ m then boundedPartCount 10 (m - shiftOdd 10 0) else 0) ≤
          boundedPartCount 10 (m - 19) := by
      rw [hsh0, ite_eq_left hm]
    have hj_le :
        (∑ j ∈ Finset.Icc 1 ((10 - 1) / 2),
          if shiftOdd 10 j ≤ m then boundedPartCount 10 (m - shiftOdd 10 j) else 0) ≤
        4 * boundedPartCount 10 (m - 19) := by
      calc
        (∑ j ∈ Finset.Icc 1 ((10 - 1) / 2),
          if shiftOdd 10 j ≤ m then boundedPartCount 10 (m - shiftOdd 10 j) else 0)
            ≤ ∑ _j ∈ Finset.Icc 1 ((10 - 1) / 2), boundedPartCount 10 (m - 19) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have h19 := hsh_ge j hj
              split_ifs
              · exact boundedPartCount_mono_n (by decide) (by omega)
              · exact Nat.zero_le _
        _ = 4 * boundedPartCount 10 (m - 19) := by
              have hcard4 : (Finset.Icc 1 ((10 - 1) / 2)).card = 4 := by decide
              rw [Finset.sum_const, hcard4, smul_eq_mul]
    omega
  have hb9_pos : 1 ≤ boundedPartCount 9 m := by
    have h0 : boundedPartCount 9 0 = 1 := by
      rw [boundedPartCount_eq_sum_maxPart 9 0]; decide
    exact h0 ▸ boundedPartCount_mono_n (by decide) (Nat.zero_le m)
  change 1 + ((∑ L ∈ Finset.Icc 1 9, _) +
    ((if shiftOdd 10 0 ≤ m then boundedPartCount 10 (m - shiftOdd 10 0) else 0) +
      5 * (∑ j ∈ Finset.Icc 1 ((10 - 1) / 2),
            if shiftOdd 10 j ≤ m then boundedPartCount 10 (m - shiftOdd 10 j) else 0))) ≤ _
  omega

private theorem head1_ineq_large {m : ℕ} (hm : 567 ≤ m) :
    1 + head1 m ≤ boundedPartCount 13 m := by
  have hD13_pos : 0 < 2982752926433280000 := by decide +kernel
  have hD13 : (13 - 1).factorial * (13 : ℕ).factorial = 2982752926433280000 := by decide +kernel
  have hD9 : (9 - 1).factorial * (9 : ℕ).factorial = 14631321600 := by decide +kernel
  have hD10 : (10 - 1).factorial * (10 : ℕ).factorial = 1316818944000 := by decide +kernel
  refine Nat.le_of_mul_le_mul_left ?_ hD13_pos
  have hlb := boundedPartCount_telescoping_lb (K := 13) (by decide) m
  have hub9 := boundedPartCount_telescoping_ub (K := 9) (by decide) m
  have hub10 := boundedPartCount_telescoping_ub (K := 10) (by decide) (m - 19)
  have hT9 : 9 * (9 + 1) / 2 = 45 := by decide
  have hT10 : 10 * (10 + 1) / 2 = 55 := by decide
  rw [hD13] at hlb
  rw [hD9, hT9] at hub9
  rw [hD10, hT10, show m - 19 + 55 = m + 36 by omega] at hub10
  change m ^ (13 - 1) ≤ 2982752926433280000 * boundedPartCount 13 m at hlb
  change 14631321600 * boundedPartCount 9 m ≤ (m + 45) ^ 8 at hub9
  change 1316818944000 * boundedPartCount 10 (m - 19) ≤ (m + 36) ^ 9 at hub10
  have hhead := head1_le_two_bucket (by omega : 19 ≤ m)
  have hstep1 :
      2982752926433280000 * (1 + head1 m) ≤
        30579120000 * (m + 45) ^ 8 + 47567520 * (m + 36) ^ 9 := by
    calc
      2982752926433280000 * (1 + head1 m)
          ≤ 2982752926433280000 * (150 * boundedPartCount 9 m + 21 * boundedPartCount 10 (m - 19)) :=
            Nat.mul_le_mul_left _ hhead
      _ = 30579120000 * (14631321600 * boundedPartCount 9 m) +
            47567520 * (1316818944000 * boundedPartCount 10 (m - 19)) := by ring
      _ ≤ 30579120000 * (m + 45) ^ 8 + 47567520 * (m + 36) ^ 9 :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hub9) (Nat.mul_le_mul_left _ hub10)
  refine hstep1.trans (le_trans ?_ hlb)
  have h567_pos : 0 < 567 ^ 9 := by decide +kernel
  refine Nat.le_of_mul_le_mul_left ?_ h567_pos
  have hp3 : 567 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hm 3
  have hB : 567 ^ 9 * (m + 45) ^ 8 ≤ 612 ^ 8 * m ^ 9 := by
    have hlin : 567 * (m + 45) ≤ 612 * m := by omega
    have hpow : (567 * (m + 45)) ^ 8 ≤ (612 * m) ^ 8 := Nat.pow_le_pow_left hlin 8
    have hmul : 567 * (567 * (m + 45)) ^ 8 ≤ m * (612 * m) ^ 8 := Nat.mul_le_mul hm hpow
    have h1 : 567 ^ 9 * (m + 45) ^ 8 = 567 * (567 * (m + 45)) ^ 8 := by ring
    have h2 : 612 ^ 8 * m ^ 9 = m * (612 * m) ^ 8 := by ring
    rw [h1, h2]; exact hmul
  have hC : 567 ^ 9 * (m + 36) ^ 9 ≤ 603 ^ 9 * m ^ 9 := by
    have hlin : 567 * (m + 36) ≤ 603 * m := by omega
    have hpow : (567 * (m + 36)) ^ 9 ≤ (603 * m) ^ 9 := Nat.pow_le_pow_left hlin 9
    have h1 : 567 ^ 9 * (m + 36) ^ 9 = (567 * (m + 36)) ^ 9 := by ring
    have h2 : 603 ^ 9 * m ^ 9 = (603 * m) ^ 9 := by ring
    rw [h1, h2]; exact hpow
  have hconst : 30579120000 * 612 ^ 8 + 47567520 * 603 ^ 9 ≤ 567 ^ 12 := by decide +kernel
  calc
    567 ^ 9 * (30579120000 * (m + 45) ^ 8 + 47567520 * (m + 36) ^ 9)
        = 30579120000 * (567 ^ 9 * (m + 45) ^ 8) + 47567520 * (567 ^ 9 * (m + 36) ^ 9) := by ring
    _ ≤ 30579120000 * (612 ^ 8 * m ^ 9) + 47567520 * (603 ^ 9 * m ^ 9) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hB) (Nat.mul_le_mul_left _ hC)
    _ = (30579120000 * 612 ^ 8 + 47567520 * 603 ^ 9) * m ^ 9 := by ring
    _ ≤ 567 ^ 12 * m ^ 9 := Nat.mul_le_mul_right _ hconst
    _ = 567 ^ 9 * (567 ^ 3 * m ^ 9) := by ring
    _ ≤ 567 ^ 9 * (m ^ 3 * m ^ 9) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp3)
    _ = 567 ^ 9 * m ^ (13 - 1) := by ring

/-! #### Fast `O(N)` Kernel-Verified DP for `30 ≤ m ≤ 566` -/

private theorem range'_succ_append_odd5 (s k : ℕ) :
    List.range' s (k + 1) = List.range' s k ++ [s + k] := by
  induction k generalizing s with
  | zero => simp [List.range']
  | succ k ih =>
    conv_lhs => rw [List.range'_succ]
    conv_rhs => rw [List.range'_succ]
    rw [List.cons_append]
    congr 1
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using ih (s + 1)

private theorem dpBoundedList_succ_odd5 (K N : ℕ) :
    dpBoundedList (K + 1) N = dpAddPartList (K + 1) (dpBoundedList K N) := by
  unfold dpBoundedList dpPartsList
  rw [range'_succ_append_odd5 1 K, List.foldl_append]
  have h1 : 1 + K = K + 1 := Nat.add_comm 1 K
  rw [h1]
  rfl

private theorem dpBoundedList_length_odd5 (K N : ℕ) :
    (dpBoundedList K N).length = N + 1 := by
  unfold dpBoundedList
  refine dpPartsList_length List.nodup_range' (fun a ha => ?_) N
  rw [List.mem_range'] at ha
  omega

private def listAddWeighted (w : ℕ) : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys => (x + w * y) :: listAddWeighted w xs ys
  | [], _ => []
  | _, [] => []

private theorem listAddWeighted_length (w : ℕ) (xs ys : List ℕ) :
    (listAddWeighted w xs ys).length = min xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [listAddWeighted]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listAddWeighted]
    | cons y ys =>
      simp only [listAddWeighted, List.length_cons, ih]
      omega

private theorem listAddWeighted_getElem! (w : ℕ) (xs ys : List ℕ) (m : ℕ)
    (hx : m < xs.length) (hy : m < ys.length) :
    (listAddWeighted w xs ys)[m]! = xs[m]! + w * ys[m]! := by
  induction xs generalizing ys m with
  | nil => simp at hx
  | cons x xs ih =>
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      cases m with
      | zero => simp [listAddWeighted]
      | succ m' =>
        simp only [listAddWeighted, List.getElem!_cons_succ]
        exact ih ys m' (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

private def addShiftedWeighted (w E : ℕ) (xs acc : List ℕ) : List ℕ :=
  listAddWeighted w acc (List.replicate E 0 ++ xs)

private theorem addShiftedWeighted_length (w E : ℕ) (xs acc : List ℕ) (h : acc.length ≤ xs.length) :
    (addShiftedWeighted w E xs acc).length = acc.length := by
  unfold addShiftedWeighted
  rw [listAddWeighted_length, List.length_append, List.length_replicate]
  omega

private theorem addShiftedWeighted_getElem! (w E : ℕ) (xs acc : List ℕ) (m : ℕ)
    (hm : m < acc.length) (h : acc.length ≤ xs.length) :
    (addShiftedWeighted w E xs acc)[m]! = acc[m]! + if E ≤ m then w * xs[m - E]! else 0 := by
  unfold addShiftedWeighted
  have hm2 : m < (List.replicate E 0 ++ xs).length := by
    rw [List.length_append, List.length_replicate]; omega
  rw [listAddWeighted_getElem! w acc (List.replicate E 0 ++ xs) m hm hm2]
  congr 1
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hm2, Option.getD_some]
  by_cases hEm : E ≤ m
  · rw [ite_eq_left hEm]
    have hge : (List.replicate E 0).length ≤ m := by simp [hEm]
    rw [List.getElem_append_right hge]
    simp only [List.length_replicate]
    have hlt : m - E < xs.length := by omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  · rw [ite_eq_right hEm]
    have hlt : m < (List.replicate E 0).length := by simp; omega
    rw [List.getElem_append_left hlt, List.getElem_replicate, mul_zero]

private def foldJRow (L : ℕ) (tL : List ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | k + 1, j, acc => foldJRow L tL k (j + 1) (addShiftedWeighted 5 (shiftOdd L j) tL acc)

private theorem foldJRow_spec (L N : ℕ) (tL : List ℕ) (htL : tL = dpBoundedList L N) :
    ∀ (k j : ℕ) (acc : List ℕ),
      1 ≤ j →
      acc.length = N + 1 →
      (foldJRow L tL k j acc).length = N + 1 ∧
      ∀ m ≤ N,
        (foldJRow L tL k j acc)[m]! =
          acc[m]! + 5 * (∑ r ∈ Finset.Icc j (j + k - 1),
            if shiftOdd L r ≤ m then boundedPartCount L (m - shiftOdd L r) else 0) := by
  intro k
  induction k with
  | zero =>
    intro j acc hj hacc
    have hIcc : Finset.Icc j (j + 0 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    refine ⟨by simpa [foldJRow] using hacc, fun m _ => ?_⟩
    rw [hIcc, Finset.sum_empty]
    simp [foldJRow]
  | succ k ih =>
    intro j acc hj hacc
    dsimp only [foldJRow]
    have htL_len : tL.length = N + 1 := by rw [htL, dpBoundedList_length_odd5]
    let acc' := addShiftedWeighted 5 (shiftOdd L j) tL acc
    have hacc'_len : acc'.length = N + 1 := by
      dsimp only [acc']
      rw [addShiftedWeighted_length _ _ _ _ (by omega), hacc]
    rcases ih (j + 1) acc' (by omega) hacc'_len with ⟨hlen, hget⟩
    have htop : j + 1 + k - 1 = j + (k + 1) - 1 := by omega
    rw [htop] at hget
    refine ⟨hlen, fun m hm => ?_⟩
    rw [hget m hm]
    have hstep : acc'[m]! =
        acc[m]! + if shiftOdd L j ≤ m then 5 * boundedPartCount L (m - shiftOdd L j) else 0 := by
      dsimp only [acc']
      rw [addShiftedWeighted_getElem! 5 (shiftOdd L j) tL acc m (by omega) (by omega)]
      congr 1
      split_ifs with hEm
      · rw [htL, dpBoundedList_getElem_eq_boundedPartCount L (by omega)]
      · rfl
    rw [hstep, add_assoc]
    congr 1
    have hIcc : Finset.Icc j (j + (k + 1) - 1) =
        insert j (Finset.Icc (j + 1) (j + (k + 1) - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add]
    congr 1
    split_ifs <;> ring

private def dpHead1Step : ℕ → ℕ → List ℕ → List ℕ → List ℕ × List ℕ
  | 0, _, cur, acc => (cur, acc)
  | rem + 1, L, cur, acc =>
      let next := dpAddPartList L cur
      let acc0 := addShiftedWeighted 1 (shiftOdd L 0) next acc
      let acc1 := foldJRow L next ((L - 1) / 2) 1 acc0
      dpHead1Step rem (L + 1) next acc1

private theorem dpHead1Step_spec (N : ℕ) :
    ∀ (rem L : ℕ) (cur acc : List ℕ),
      1 ≤ L →
      cur = dpBoundedList (L - 1) N →
      acc.length = N + 1 →
      (dpHead1Step rem L cur acc).1 = dpBoundedList (L + rem - 1) N ∧
      (dpHead1Step rem L cur acc).2.length = N + 1 ∧
      ∀ m ≤ N,
        (dpHead1Step rem L cur acc).2[m]! =
          acc[m]! + ∑ l ∈ Finset.Icc L (L + rem - 1),
            ((if shiftOdd l 0 ≤ m then boundedPartCount l (m - shiftOdd l 0) else 0) +
              5 * (∑ j ∈ Finset.Icc 1 ((l - 1) / 2),
                    if shiftOdd l j ≤ m then boundedPartCount l (m - shiftOdd l j) else 0)) := by
  intro rem
  induction rem with
  | zero =>
    intro L cur acc hL hcur hacc
    have hIcc : Finset.Icc L (L + 0 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    refine ⟨by simpa [dpHead1Step] using hcur, by simpa [dpHead1Step] using hacc,
      fun m _ => ?_⟩
    rw [hIcc, Finset.sum_empty]
    simp [dpHead1Step]
  | succ rem ih =>
    intro L cur acc hL hcur hacc
    dsimp only [dpHead1Step]
    have hnext : dpAddPartList L cur = dpBoundedList L N := by
      rw [hcur]
      have hEq : L = (L - 1) + 1 := by omega
      conv_lhs => rw [hEq]
      conv_rhs => rw [hEq]
      exact (dpBoundedList_succ_odd5 (L - 1) N).symm
    let next := dpAddPartList L cur
    have hnext_len : next.length = N + 1 := by
      dsimp only [next]; rw [hnext, dpBoundedList_length_odd5]
    let acc0 := addShiftedWeighted 1 (shiftOdd L 0) next acc
    have hacc0_len : acc0.length = N + 1 := by
      dsimp only [acc0]; rw [addShiftedWeighted_length _ _ _ _ (by omega), hacc]
    let acc1 := foldJRow L next ((L - 1) / 2) 1 acc0
    have hJ := foldJRow_spec L N next hnext ((L - 1) / 2) 1 acc0 le_rfl hacc0_len
    rcases ih (L + 1) next acc1 (by omega) (by simpa [next] using hnext) hJ.1 with
      ⟨hcur_f, hlen_f, hget_f⟩
    have htop : L + 1 + rem - 1 = L + (rem + 1) - 1 := by omega
    rw [htop] at hcur_f hget_f
    refine ⟨hcur_f, hlen_f, fun m hm => ?_⟩
    rw [hget_f m hm]
    have hacc1_get : acc1[m]! = acc[m]! +
        ((if shiftOdd L 0 ≤ m then boundedPartCount L (m - shiftOdd L 0) else 0) +
          5 * (∑ j ∈ Finset.Icc 1 ((L - 1) / 2),
                if shiftOdd L j ≤ m then boundedPartCount L (m - shiftOdd L j) else 0)) := by
      dsimp only [acc1]
      rw [hJ.2 m hm]
      have htopJ : 1 + (L - 1) / 2 - 1 = (L - 1) / 2 := by omega
      rw [htopJ]
      have h0_get : acc0[m]! = acc[m]! +
          if shiftOdd L 0 ≤ m then boundedPartCount L (m - shiftOdd L 0) else 0 := by
        dsimp only [acc0]
        rw [addShiftedWeighted_getElem! 1 (shiftOdd L 0) next acc m (by omega) (by omega)]
        congr 1
        split_ifs with hEm
        · rw [one_mul, show next = dpBoundedList L N from hnext,
            dpBoundedList_getElem_eq_boundedPartCount L (by omega)]
        · rfl
      rw [h0_get, add_assoc]
    rw [hacc1_get, add_assoc]
    congr 1
    have hIcc : Finset.Icc L (L + (rem + 1) - 1) =
        insert L (Finset.Icc (L + 1) (L + (rem + 1) - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]

private def checkOneAddLe : List ℕ → List ℕ → Bool
  | x :: xs, y :: ys => decide (1 + x ≤ y) && checkOneAddLe xs ys
  | [], [] => true
  | _, _ => false

private theorem checkOneAddLe_sound (xs ys : List ℕ) (h : checkOneAddLe xs ys = true) :
    ∀ i < xs.length, i < ys.length → 1 + xs[i]! ≤ ys[i]! := by
  induction xs generalizing ys with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    cases ys with
    | nil => simp [checkOneAddLe] at h
    | cons y ys =>
      simp only [checkOneAddLe, Bool.and_eq_true, decide_eq_true_eq] at h
      intro i hi1 hi2
      cases i with
      | zero => simpa using h.1
      | succ i' =>
        simp only [List.getElem!_cons_succ]
        exact ih ys h.2 i' (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)

private def verifyHead1DP (base N : ℕ) : Bool :=
  let res := dpHead1Step 10 1 (dpInitList N) (List.replicate (N + 1) 0)
  let t11 := dpAddPartList 11 res.1
  let t12 := dpAddPartList 12 t11
  let t13 := dpAddPartList 13 t12
  checkOneAddLe (res.2.drop base) (t13.drop base)

private theorem verifyHead1DP_30_566 : verifyHead1DP 30 566 = true := by
  decide +kernel

private theorem getElem_drop_eq_odd5 {xs : List ℕ} {d i : ℕ} (h : d + i < xs.length) :
    (xs.drop d)[i]! = xs[d + i]! := by
  have hlt : i < (xs.drop d).length := by simp; omega
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getElem_drop, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h,
    Option.getD_some]

private theorem head1_ineq_of_check {base N m : ℕ}
    (hchk : verifyHead1DP base N = true)
    (hm1 : base ≤ m) (hm2 : m ≤ N) :
    1 + head1 m ≤ boundedPartCount 13 m := by
  unfold verifyHead1DP at hchk
  dsimp only at hchk
  have hspec := dpHead1Step_spec N 10 1 (dpInitList N) (List.replicate (N + 1) 0)
    le_rfl rfl List.length_replicate
  have ht10 : (dpHead1Step 10 1 (dpInitList N) (List.replicate (N + 1) 0)).1 =
      dpBoundedList 10 N := hspec.1
  have ht13 :
      dpAddPartList 13 (dpAddPartList 12 (dpAddPartList 11
        (dpHead1Step 10 1 (dpInitList N) (List.replicate (N + 1) 0)).1)) =
      dpBoundedList 13 N := by
    rw [ht10, ← dpBoundedList_succ_odd5 10 N, ← dpBoundedList_succ_odd5 11 N,
      ← dpBoundedList_succ_odd5 12 N]
  rw [ht13] at hchk
  have hltL : m - base < ((dpHead1Step 10 1 (dpInitList N) (List.replicate (N + 1) 0)).2.drop base).length := by
    rw [List.length_drop, hspec.2.1]; omega
  have hltR : m - base < ((dpBoundedList 13 N).drop base).length := by
    rw [List.length_drop, dpBoundedList_length_odd5]; omega
  have hle := checkOneAddLe_sound _ _ hchk (m - base) hltL hltR
  rw [getElem_drop_eq_odd5 (by rw [hspec.2.1]; omega),
      getElem_drop_eq_odd5 (by rw [dpBoundedList_length_odd5]; omega),
      show base + (m - base) = m by omega] at hle
  rw [hspec.2.2 m hm2, dpBoundedList_getElem_eq_boundedPartCount 13 hm2] at hle
  have hz : (List.replicate (N + 1) 0)[m]! = 0 := by
    have hlt : m < (List.replicate (N + 1) 0).length := by
      rw [List.length_replicate]; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_replicate]
  rw [hz, zero_add] at hle
  exact hle

private theorem head1_ineq_small {m : ℕ} (hm1 : 30 ≤ m) (hm2 : m ≤ 566) :
    1 + head1 m ≤ boundedPartCount 13 m :=
  head1_ineq_of_check verifyHead1DP_30_566 hm1 hm2

/-- Slice `j = 0` of `q_eu_od .andrews (2 * m + 1)` (`partCount m`) strictly dominates
`noOnePartCount (m + 1) + 5 * oddHigherSlice m` for all `m ≥ 30`. -/
private theorem noOne_add_5_higher_lt_partCount {m : ℕ} (hm : 30 ≤ m) :
    noOnePartCount (m + 1) + 5 * oddHigherSlice m < partCount m := by
  have hno1 :
      noOnePartCount (m + 1) =
        ∑ L ∈ Finset.Icc 1 m,
          if shiftOdd L 0 ≤ m then boundedPartCount L (m - shiftOdd L 0) else 0 := by
    rw [noOnePartCount_eq_sum_bounded (m + 1) (by omega)]
    have htop : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot_top : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [htop, Finset.sum_insert hnot_top, ite_eq_right (by omega), zero_add]
    refine Finset.sum_congr rfl fun L hL => ?_
    have hL1 := (Finset.mem_Icc.mp hL).1
    by_cases h1 : L = 1
    · subst h1
      have hsh1 : shiftOdd 1 0 = 1 := rfl
      rw [hsh1, ite_eq_left (by omega), ite_eq_left (by omega)]
      have hsub1 : m + 1 - 2 * 1 = m - 1 := by omega
      rw [hsub1]
    · have hsh : shiftOdd L 0 = 2 * L - 1 := by
        unfold shiftOdd E_od
        rw [ite_eq_right (by omega)]
        omega
      rw [hsh]
      by_cases h2L : 2 * L ≤ m + 1
      · rw [ite_eq_left h2L, ite_eq_left (by omega)]
        congr 1; omega
      · rw [ite_eq_right h2L, ite_eq_right (by omega)]
  have hhigh :
      oddHigherSlice m =
        ∑ L ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 ((L - 1) / 2),
          if shiftOdd L j ≤ m then boundedPartCount L (m - shiftOdd L j) else 0 := by
    unfold oddHigherSlice
    have hsub : Finset.Icc 3 m ⊆ Finset.Icc 1 m := Finset.Icc_subset_Icc_left (by decide)
    refine Finset.sum_subset hsub fun L hLIcc hnot => ?_
    rcases Finset.mem_Icc.mp hLIcc with ⟨h1, hLm⟩
    have hL2 : L ≤ 2 := by
      by_contra h3
      exact hnot (Finset.mem_Icc.mpr ⟨by omega, hLm⟩)
    have hdiv0 : (L - 1) / 2 = 0 := by omega
    rw [hdiv0]
    simp
  have hcomb :
      noOnePartCount (m + 1) + 5 * oddHigherSlice m =
        ∑ L ∈ Finset.Icc 1 m,
          ((if shiftOdd L 0 ≤ m then boundedPartCount L (m - shiftOdd L 0) else 0) +
            5 * (∑ j ∈ Finset.Icc 1 ((L - 1) / 2),
                  if shiftOdd L j ≤ m then boundedPartCount L (m - shiftOdd L j) else 0)) := by
    rw [hno1, hhigh, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hcomb, partCount_eq_bounded_add_tail 13 m]
  have hdisj : Disjoint (Finset.Icc 1 10) (Finset.Icc 11 m) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have hunion : Finset.Icc 1 10 ∪ Finset.Icc 11 m = Finset.Icc 1 m := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [← hunion, Finset.sum_union hdisj]
  have hhead : 1 + head1 m ≤ boundedPartCount 13 m := by
    by_cases h567 : 567 ≤ m
    · exact head1_ineq_large h567
    · exact head1_ineq_small hm (by omega)
  have htail := sum_tail1_le m
  unfold head1 at hhead
  have h14 : (13 : ℕ) + 1 = 14 := rfl
  rw [h14]
  omega



/-! ### Section 4: Slices `j = 1, 2` of `q_eu_od` Dominate `2 * noOnePartCount (m + 1)` Each -/

private def head2 (W : ℕ) : ℕ :=
  boundedPartCount 4 W + 2 * ∑ L ∈ Finset.Icc 1 16, boundedPartCount L (W + 13 - 2 * L)

private theorem sum_tail2_le (W : ℕ) :
    2 * (∑ L ∈ Finset.Icc 17 (W + 13),
          if 2 * L ≤ W + 13 then boundedPartCount L (W + 13 - 2 * L) else 0) ≤
      ∑ M ∈ Finset.Icc 20 W, boundedPartCount M (W - M) := by
  let S := (Finset.Icc 17 (W + 13)).filter (fun L => 2 * L ≤ W + 13)
  have hfilter :
      (∑ L ∈ Finset.Icc 17 (W + 13),
        if 2 * L ≤ W + 13 then boundedPartCount L (W + 13 - 2 * L) else 0) =
      ∑ L ∈ S, boundedPartCount L (W + 13 - 2 * L) := by
    dsimp only [S]
    rw [Finset.sum_filter]
  let e0 : ℕ → ℕ := fun L => 2 * L - 14
  let e1 : ℕ → ℕ := fun L => 2 * L - 13
  have hle0 :
      (∑ L ∈ S, boundedPartCount L (W + 13 - 2 * L)) ≤
        ∑ M ∈ S.image e0, boundedPartCount M (W - M) := by
    rw [Finset.sum_image]
    · refine Finset.sum_le_sum fun L hL => ?_
      have h17 : 17 ≤ L := (Finset.mem_Icc.mp (Finset.mem_filter.mp hL).1).1
      have h2L : 2 * L ≤ W + 13 := (Finset.mem_filter.mp hL).2
      exact (boundedPartCount_mono_K (show L ≤ e0 L by dsimp only [e0]; omega) _).trans
        (boundedPartCount_mono_n (show 1 ≤ e0 L by dsimp only [e0]; omega)
          (show W + 13 - 2 * L ≤ W - e0 L by dsimp only [e0]; omega))
    · intro a ha b hb hEq
      simp only [Finset.mem_coe] at ha hb
      have ha17 : 17 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have hb17 : 17 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      dsimp only [e0] at hEq
      omega
  have hle1 :
      (∑ L ∈ S, boundedPartCount L (W + 13 - 2 * L)) ≤
        ∑ M ∈ S.image e1, boundedPartCount M (W - M) := by
    rw [Finset.sum_image]
    · refine Finset.sum_le_sum fun L hL => ?_
      have h17 : 17 ≤ L := (Finset.mem_Icc.mp (Finset.mem_filter.mp hL).1).1
      have h2L : 2 * L ≤ W + 13 := (Finset.mem_filter.mp hL).2
      exact (boundedPartCount_mono_K (show L ≤ e1 L by dsimp only [e1]; omega) _).trans
        (boundedPartCount_mono_n (show 1 ≤ e1 L by dsimp only [e1]; omega)
          (show W + 13 - 2 * L ≤ W - e1 L by dsimp only [e1]; omega))
    · intro a ha b hb hEq
      simp only [Finset.mem_coe] at ha hb
      have ha17 : 17 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have hb17 : 17 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      dsimp only [e1] at hEq
      omega
  have hdisj : Disjoint (S.image e0) (S.image e1) := by
    rw [Finset.disjoint_left]
    intro M hM0 hM1
    rcases Finset.mem_image.mp hM0 with ⟨L0, hL0, rfl⟩
    rcases Finset.mem_image.mp hM1 with ⟨L1, hL1, hEq⟩
    have h0 : 17 ≤ L0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hL0).1).1
    have h1 : 17 ≤ L1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hL1).1).1
    dsimp only [e0, e1] at hEq
    omega
  have hsub : S.image e0 ∪ S.image e1 ⊆ Finset.Icc 20 W := by
    intro M hM
    rcases Finset.mem_union.mp hM with hM0 | hM1
    · rcases Finset.mem_image.mp hM0 with ⟨L, hL, rfl⟩
      have h17 : 17 ≤ L := (Finset.mem_Icc.mp (Finset.mem_filter.mp hL).1).1
      have h2L : 2 * L ≤ W + 13 := (Finset.mem_filter.mp hL).2
      exact Finset.mem_Icc.mpr ⟨by dsimp only [e0]; omega, by dsimp only [e0]; omega⟩
    · rcases Finset.mem_image.mp hM1 with ⟨L, hL, rfl⟩
      have h17 : 17 ≤ L := (Finset.mem_Icc.mp (Finset.mem_filter.mp hL).1).1
      have h2L : 2 * L ≤ W + 13 := (Finset.mem_filter.mp hL).2
      exact Finset.mem_Icc.mpr ⟨by dsimp only [e1]; omega, by dsimp only [e1]; omega⟩
  rw [hfilter, two_mul]
  refine (Nat.add_le_add hle0 hle1).trans ?_
  rw [← Finset.sum_union hdisj]
  exact Finset.sum_le_sum_of_subset hsub

private theorem head2_le_two_bucket {W : ℕ} (_hW : 19 ≤ W) :
    head2 W ≤ 31 * boundedPartCount 15 (W + 11) + 2 * boundedPartCount 16 (W - 19) := by
  unfold head2
  have hsplit : Finset.Icc 1 16 = insert 16 (Finset.Icc 1 15) := by decide
  have hnot : (16 : ℕ) ∉ Finset.Icc 1 15 := by decide
  rw [hsplit, Finset.sum_insert hnot]
  have hb4 : boundedPartCount 4 W ≤ boundedPartCount 15 (W + 11) :=
    (boundedPartCount_mono_K (by decide) W).trans
      (boundedPartCount_mono_n (by decide) (by omega))
  have hsum15 :
      (∑ L ∈ Finset.Icc 1 15, boundedPartCount L (W + 13 - 2 * L)) ≤
        15 * boundedPartCount 15 (W + 11) := by
    calc
      (∑ L ∈ Finset.Icc 1 15, boundedPartCount L (W + 13 - 2 * L))
          ≤ ∑ _L ∈ Finset.Icc 1 15, boundedPartCount 15 (W + 11) := by
            refine Finset.sum_le_sum fun L hL => ?_
            rcases Finset.mem_Icc.mp hL with ⟨h1, h15⟩
            exact (boundedPartCount_mono_K h15 _).trans
              (boundedPartCount_mono_n (by decide) (by omega))
      _ = 15 * boundedPartCount 15 (W + 11) := by
            have hcard : (Finset.Icc 1 15).card = 15 := by decide
            rw [Finset.sum_const, hcard, smul_eq_mul]
  have h16 : W + 13 - 2 * 16 = W - 19 := by omega
  rw [h16]
  omega

private theorem head2_ineq_large {W : ℕ} (hW : 1077 ≤ W) :
    head2 W ≤ boundedPartCount 19 W := by
  have hD19_pos : 0 < 778817392288148379660189696000000 := by decide +kernel
  have hD19 : (19 - 1).factorial * (19 : ℕ).factorial = 778817392288148379660189696000000 := by decide +kernel
  have hD15 : (15 - 1).factorial * (15 : ℕ).factorial = 114000816848279961600000 := by decide +kernel
  have hD16 : (16 - 1).factorial * (16 : ℕ).factorial = 27360196043587190784000000 := by decide +kernel
  refine Nat.le_of_mul_le_mul_left ?_ hD19_pos
  have hlb := boundedPartCount_telescoping_lb (K := 19) (by decide) W
  have hub15 := boundedPartCount_telescoping_ub (K := 15) (by decide) (W + 11)
  have hub16 := boundedPartCount_telescoping_ub (K := 16) (by decide) (W - 19)
  have hT15 : 15 * (15 + 1) / 2 = 120 := by decide
  have hT16 : 16 * (16 + 1) / 2 = 136 := by decide
  rw [hD19] at hlb
  rw [hD15, hT15, show W + 11 + 120 = W + 131 by omega] at hub15
  rw [hD16, hT16, show W - 19 + 136 = W + 117 by omega] at hub16
  change W ^ (19 - 1) ≤ 778817392288148379660189696000000 * boundedPartCount 19 W at hlb
  change 114000816848279961600000 * boundedPartCount 15 (W + 11) ≤ (W + 131) ^ 14 at hub15
  change 27360196043587190784000000 * boundedPartCount 16 (W - 19) ≤ (W + 117) ^ 15 at hub16
  have hhead := head2_le_two_bucket (by omega : 19 ≤ W)
  have hstep1 :
      778817392288148379660189696000000 * head2 W ≤
        211782159360 * (W + 131) ^ 14 + 56930688 * (W + 117) ^ 15 := by
    calc
      778817392288148379660189696000000 * head2 W
          ≤ 778817392288148379660189696000000 * (31 * boundedPartCount 15 (W + 11) + 2 * boundedPartCount 16 (W - 19)) :=
            Nat.mul_le_mul_left _ hhead
      _ = 211782159360 * (114000816848279961600000 * boundedPartCount 15 (W + 11)) +
            56930688 * (27360196043587190784000000 * boundedPartCount 16 (W - 19)) := by ring
      _ ≤ 211782159360 * (W + 131) ^ 14 + 56930688 * (W + 117) ^ 15 :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hub15) (Nat.mul_le_mul_left _ hub16)
  refine hstep1.trans (le_trans ?_ hlb)
  have h1077_pos : 0 < 1077 ^ 15 := by decide +kernel
  refine Nat.le_of_mul_le_mul_left ?_ h1077_pos
  have hp3 : 1077 ^ 3 ≤ W ^ 3 := Nat.pow_le_pow_left hW 3
  have hB : 1077 ^ 15 * (W + 131) ^ 14 ≤ 1208 ^ 14 * W ^ 15 := by
    have hlin : 1077 * (W + 131) ≤ 1208 * W := by omega
    have hpow : (1077 * (W + 131)) ^ 14 ≤ (1208 * W) ^ 14 := Nat.pow_le_pow_left hlin 14
    have hmul : 1077 * (1077 * (W + 131)) ^ 14 ≤ W * (1208 * W) ^ 14 := Nat.mul_le_mul hW hpow
    have h1 : 1077 ^ 15 * (W + 131) ^ 14 = 1077 * (1077 * (W + 131)) ^ 14 := by ring
    have h2 : 1208 ^ 14 * W ^ 15 = W * (1208 * W) ^ 14 := by ring
    rw [h1, h2]; exact hmul
  have hC : 1077 ^ 15 * (W + 117) ^ 15 ≤ 1194 ^ 15 * W ^ 15 := by
    have hlin : 1077 * (W + 117) ≤ 1194 * W := by omega
    have hpow : (1077 * (W + 117)) ^ 15 ≤ (1194 * W) ^ 15 := Nat.pow_le_pow_left hlin 15
    have h1 : 1077 ^ 15 * (W + 117) ^ 15 = (1077 * (W + 117)) ^ 15 := by ring
    have h2 : 1194 ^ 15 * W ^ 15 = (1194 * W) ^ 15 := by ring
    rw [h1, h2]; exact hpow
  have hconst : 211782159360 * 1208 ^ 14 + 56930688 * 1194 ^ 15 ≤ 1077 ^ 18 := by decide +kernel
  calc
    1077 ^ 15 * (211782159360 * (W + 131) ^ 14 + 56930688 * (W + 117) ^ 15)
        = 211782159360 * (1077 ^ 15 * (W + 131) ^ 14) +
            56930688 * (1077 ^ 15 * (W + 117) ^ 15) := by ring
    _ ≤ 211782159360 * (1208 ^ 14 * W ^ 15) + 56930688 * (1194 ^ 15 * W ^ 15) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hB) (Nat.mul_le_mul_left _ hC)
    _ = (211782159360 * 1208 ^ 14 + 56930688 * 1194 ^ 15) * W ^ 15 := by ring
    _ ≤ 1077 ^ 18 * W ^ 15 := Nat.mul_le_mul_right _ hconst
    _ = 1077 ^ 15 * (1077 ^ 3 * W ^ 15) := by ring
    _ ≤ 1077 ^ 15 * (W ^ 3 * W ^ 15) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp3)
    _ = 1077 ^ 15 * W ^ (19 - 1) := by ring

private def dpHead2Step : ℕ → ℕ → List ℕ → List ℕ → List ℕ × List ℕ
  | 0, _, cur, acc => (cur, acc)
  | rem + 1, L, cur, acc =>
      let next := dpAddPartList L cur
      let acc1 := addShiftedWeighted 2 (2 * L) next acc
      dpHead2Step rem (L + 1) next acc1

private theorem dpHead2Step_spec (N : ℕ) :
    ∀ (rem L : ℕ) (cur acc : List ℕ),
      1 ≤ L →
      cur = dpBoundedList (L - 1) N →
      acc.length = N + 1 →
      (dpHead2Step rem L cur acc).1 = dpBoundedList (L + rem - 1) N ∧
      (dpHead2Step rem L cur acc).2.length = N + 1 ∧
      ∀ u ≤ N,
        (dpHead2Step rem L cur acc).2[u]! =
          acc[u]! + ∑ l ∈ Finset.Icc L (L + rem - 1),
            if 2 * l ≤ u then 2 * boundedPartCount l (u - 2 * l) else 0 := by
  intro rem
  induction rem with
  | zero =>
    intro L cur acc _ hcur hacc
    have hIcc : Finset.Icc L (L + 0 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    refine ⟨by simpa [dpHead2Step] using hcur, by simpa [dpHead2Step] using hacc,
      fun u _ => ?_⟩
    rw [hIcc, Finset.sum_empty]
    simp [dpHead2Step]
  | succ rem ih =>
    intro L cur acc hL hcur hacc
    dsimp only [dpHead2Step]
    have hnext : dpAddPartList L cur = dpBoundedList L N := by
      rw [hcur]
      have hEq : L = (L - 1) + 1 := by omega
      conv_lhs => rw [hEq]
      conv_rhs => rw [hEq]
      exact (dpBoundedList_succ_odd5 (L - 1) N).symm
    let next := dpAddPartList L cur
    have hnext_len : next.length = N + 1 := by
      dsimp only [next]; rw [hnext, dpBoundedList_length_odd5]
    let acc1 := addShiftedWeighted 2 (2 * L) next acc
    have hacc1_len : acc1.length = N + 1 := by
      dsimp only [acc1]; rw [addShiftedWeighted_length _ _ _ _ (by omega), hacc]
    rcases ih (L + 1) next acc1 (by omega) (by simpa [next] using hnext) hacc1_len with
      ⟨hcur_f, hlen_f, hget_f⟩
    have htop : L + 1 + rem - 1 = L + (rem + 1) - 1 := by omega
    rw [htop] at hcur_f hget_f
    refine ⟨hcur_f, hlen_f, fun u hu => ?_⟩
    rw [hget_f u hu]
    have hacc1_get : acc1[u]! = acc[u]! +
        if 2 * L ≤ u then 2 * boundedPartCount L (u - 2 * L) else 0 := by
      dsimp only [acc1]
      rw [addShiftedWeighted_getElem! 2 (2 * L) next acc u (by omega) (by omega)]
      congr 1
      split_ifs with hEu
      · rw [show next = dpBoundedList L N from hnext,
          dpBoundedList_getElem_eq_boundedPartCount L (by omega)]
      · rfl
    rw [hacc1_get, add_assoc]
    congr 1
    have hIcc : Finset.Icc L (L + (rem + 1) - 1) =
        insert L (Finset.Icc (L + 1) (L + (rem + 1) - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]

private def checkLeList : List ℕ → List ℕ → Bool
  | [], _ => true
  | x :: xs, y :: ys => decide (x ≤ y) && checkLeList xs ys
  | _ :: _, [] => false

private theorem checkLeList_sound (xs ys : List ℕ) (h : checkLeList xs ys = true) :
    ∀ i < xs.length, i < ys.length → xs[i]! ≤ ys[i]! := by
  induction xs generalizing ys with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    cases ys with
    | nil => simp [checkLeList] at h
    | cons y ys =>
      simp only [checkLeList, Bool.and_eq_true, decide_eq_true_eq] at h
      intro i hi1 hi2
      cases i with
      | zero => simpa using h.1
      | succ i' =>
        simp only [List.getElem!_cons_succ]
        exact ih ys h.2 i' (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)

private def verifyHead2DP (base Wmax : ℕ) : Bool :=
  let N := Wmax + 13
  let res := dpHead2Step 16 1 (dpInitList N) (List.replicate (N + 1) 0)
  let t17 := dpAddPartList 17 res.1
  let t18 := dpAddPartList 18 t17
  let t19 := dpAddPartList 19 t18
  let t4 := dpBoundedList 4 Wmax
  let lhs := listAddWeighted 1 t4 (res.2.drop 13)
  checkLeList (lhs.drop base) (t19.drop base)

private theorem verifyHead2DP_120_1076 : verifyHead2DP 120 1076 = true := by
  decide +kernel

private theorem head2_ineq_of_check {base Wmax W : ℕ}
    (hbase : 19 ≤ base)
    (hchk : verifyHead2DP base Wmax = true)
    (hW1 : base ≤ W) (hW2 : W ≤ Wmax) :
    head2 W ≤ boundedPartCount 19 W := by
  unfold verifyHead2DP at hchk
  dsimp only at hchk
  have hspec := dpHead2Step_spec (Wmax + 13) 16 1 (dpInitList (Wmax + 13))
    (List.replicate (Wmax + 13 + 1) 0) le_rfl rfl List.length_replicate
  have ht16 :
      (dpHead2Step 16 1 (dpInitList (Wmax + 13))
        (List.replicate (Wmax + 13 + 1) 0)).1 = dpBoundedList 16 (Wmax + 13) := hspec.1
  have ht19 :
      dpAddPartList 19 (dpAddPartList 18 (dpAddPartList 17
        (dpHead2Step 16 1 (dpInitList (Wmax + 13))
          (List.replicate (Wmax + 13 + 1) 0)).1)) =
      dpBoundedList 19 (Wmax + 13) := by
    rw [ht16, ← dpBoundedList_succ_odd5 16 (Wmax + 13),
      ← dpBoundedList_succ_odd5 17 (Wmax + 13),
      ← dpBoundedList_succ_odd5 18 (Wmax + 13)]
  rw [ht19] at hchk
  set acc16 := (dpHead2Step 16 1 (dpInitList (Wmax + 13))
    (List.replicate (Wmax + 13 + 1) 0)).2
  have hacc_len : acc16.length = Wmax + 13 + 1 := hspec.2.1
  have hlhs_len : (listAddWeighted 1 (dpBoundedList 4 Wmax) (acc16.drop 13)).length =
      Wmax + 1 := by
    rw [listAddWeighted_length, dpBoundedList_length_odd5, List.length_drop, hacc_len]
    omega
  have hltL : W - base <
      ((listAddWeighted 1 (dpBoundedList 4 Wmax) (acc16.drop 13)).drop base).length := by
    rw [List.length_drop, hlhs_len]; omega
  have hltR : W - base < ((dpBoundedList 19 (Wmax + 13)).drop base).length := by
    rw [List.length_drop, dpBoundedList_length_odd5]; omega
  have hle := checkLeList_sound _ _ hchk (W - base) hltL hltR
  rw [getElem_drop_eq_odd5 (by rw [hlhs_len]; omega),
      getElem_drop_eq_odd5 (by rw [dpBoundedList_length_odd5]; omega),
      show base + (W - base) = W by omega] at hle
  rw [dpBoundedList_getElem_eq_boundedPartCount 19 (by omega)] at hle
  rw [listAddWeighted_getElem! 1 (dpBoundedList 4 Wmax) (acc16.drop 13) W
      (by rw [dpBoundedList_length_odd5]; omega)
      (by rw [List.length_drop, hacc_len]; omega),
      one_mul,
      dpBoundedList_getElem_eq_boundedPartCount 4 hW2,
      getElem_drop_eq_odd5 (by rw [hacc_len]; omega),
      show 13 + W = W + 13 by omega] at hle
  have hacc_val : acc16[W + 13]! =
      (List.replicate (Wmax + 13 + 1) 0)[W + 13]! +
        ∑ l ∈ Finset.Icc 1 16,
          if 2 * l ≤ W + 13 then 2 * boundedPartCount l (W + 13 - 2 * l) else 0 :=
    hspec.2.2 (W + 13) (by omega)
  have hz : (List.replicate (Wmax + 13 + 1) 0)[W + 13]! = 0 := by
    have hlt : W + 13 < (List.replicate (Wmax + 13 + 1) 0).length := by
      rw [List.length_replicate]; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_replicate]
  rw [hacc_val, hz, zero_add] at hle
  have hsum_eq :
      (∑ l ∈ Finset.Icc 1 16,
        if 2 * l ≤ W + 13 then 2 * boundedPartCount l (W + 13 - 2 * l) else 0) =
      2 * ∑ l ∈ Finset.Icc 1 16, boundedPartCount l (W + 13 - 2 * l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl16 := (Finset.mem_Icc.mp hl).2
    exact ite_eq_left (by omega)
  rw [hsum_eq] at hle
  exact hle

private theorem head2_ineq_small {W : ℕ} (hW1 : 120 ≤ W) (hW2 : W ≤ 1076) :
    head2 W ≤ boundedPartCount 19 W :=
  head2_ineq_of_check (by decide) verifyHead2DP_120_1076 hW1 hW2

private theorem bounded_4_add_2_noOne_le_partCount {W : ℕ} (hW : 120 ≤ W) :
    boundedPartCount 4 W + 2 * noOnePartCount (W + 13) ≤ partCount W := by
  rw [noOnePartCount_eq_sum_bounded (W + 13) (by omega),
      partCount_eq_bounded_add_tail 19 W]
  have hdisj : Disjoint (Finset.Icc 1 16) (Finset.Icc 17 (W + 13)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have hunion : Finset.Icc 1 16 ∪ Finset.Icc 17 (W + 13) = Finset.Icc 1 (W + 13) := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [← hunion, Finset.sum_union hdisj, mul_add]
  have hhead_eq :
      (∑ L ∈ Finset.Icc 1 16,
        if 2 * L ≤ W + 13 then boundedPartCount L (W + 13 - 2 * L) else 0) =
      ∑ L ∈ Finset.Icc 1 16, boundedPartCount L (W + 13 - 2 * L) := by
    refine Finset.sum_congr rfl fun L hL => ?_
    have h16 := (Finset.mem_Icc.mp hL).2
    exact ite_eq_left (by omega)
  rw [hhead_eq]
  have hhead : head2 W ≤ boundedPartCount 19 W := by
    by_cases h1077 : 1077 ≤ W
    · exact head2_ineq_large h1077
    · exact head2_ineq_small hW (by omega)
  have htail := sum_tail2_le W
  unfold head2 at hhead
  have h20 : (19 : ℕ) + 1 = 20 := rfl
  rw [h20]
  omega

private theorem slice_2_le_slice_1 {m : ℕ} (_hm : 17 ≤ m) :
    partCount (m - 12) - boundedPartCount 4 (m - 12) ≤
      partCount (m - 4) - boundedPartCount 2 (m - 4) := by
  have h1 := partCount_eq_bounded_add_tail 2 (m - 4)
  have h2 := partCount_eq_bounded_add_tail 4 (m - 12)
  have hsub1 : partCount (m - 4) - boundedPartCount 2 (m - 4) =
      ∑ M ∈ Finset.Icc 3 (m - 4), boundedPartCount M (m - 4 - M) := by
    have h3 : (2 : ℕ) + 1 = 3 := rfl
    rw [h3] at h1; omega
  have hsub2 : partCount (m - 12) - boundedPartCount 4 (m - 12) =
      ∑ M ∈ Finset.Icc 5 (m - 12), boundedPartCount M (m - 12 - M) := by
    have h5 : (4 : ℕ) + 1 = 5 := rfl
    rw [h5] at h2; omega
  rw [hsub1, hsub2]
  calc
    (∑ M ∈ Finset.Icc 5 (m - 12), boundedPartCount M (m - 12 - M))
        ≤ ∑ M ∈ Finset.Icc 5 (m - 12), boundedPartCount M (m - 4 - M) := by
          refine Finset.sum_le_sum fun M hM => ?_
          have hM5 := (Finset.mem_Icc.mp hM).1
          exact boundedPartCount_mono_n (by omega) (by omega)
    _ ≤ ∑ M ∈ Finset.Icc 3 (m - 4), boundedPartCount M (m - 4 - M) := by
          refine Finset.sum_le_sum_of_subset fun M hM => ?_
          rcases Finset.mem_Icc.mp hM with ⟨h5, h12⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private theorem three_slices_le_q_eu_od {m : ℕ} (hm : 17 ≤ m) :
    partCount m +
      (partCount (m - 4) - boundedPartCount 2 (m - 4)) +
      (partCount (m - 12) - boundedPartCount 4 (m - 12)) ≤
    q_eu_od .andrews (2 * m + 1) := by
  rw [q_eu_od_andrews_odd_eq_sum_partCount m]
  let f : ℕ → ℕ := fun j =>
    if 2 * j * j + 4 * j + 1 ≤ m then
      partCount (m - 2 * j * (j + 1)) - boundedPartCount (2 * j) (m - 2 * j * (j + 1))
    else 0
  change _ ≤ ∑ j ∈ Finset.range (m + 1), f j
  let T : Finset ℕ := insert 0 (insert 1 {2})
  have hsub : T ⊆ Finset.range (m + 1) := by
    intro j hj
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_range]; omega
  have hle := Finset.sum_le_sum_of_subset (f := f) hsub
  have hT : ∑ j ∈ T, f j = f 0 + f 1 + f 2 := by
    have h0 : (0 : ℕ) ∉ (insert 1 ({2} : Finset ℕ)) := by decide
    have h1 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by decide
    dsimp only [T]
    rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_singleton, add_assoc]
  have hf0 : f 0 = partCount m := by
    dsimp only [f]
    rw [ite_eq_left (by omega)]
    have hb0 : boundedPartCount 0 m = 0 := by
      rw [boundedPartCount_eq_sum_maxPart 0 m]
      simp [show m ≠ 0 by omega]
    simp [hb0]
  have hf1 : f 1 = partCount (m - 4) - boundedPartCount 2 (m - 4) := by
    dsimp only [f]
    rw [ite_eq_left (by omega)]
  have hf2 : f 2 = partCount (m - 12) - boundedPartCount 4 (m - 12) := by
    dsimp only [f]
    rw [ite_eq_left (by omega)]
  rw [hT, hf0, hf1, hf2] at hle
  exact hle

private theorem conjecture_ratio5_odd_andrews_large {m : ℕ} (hm : 132 ≤ m) :
    5 * q_od_eu .andrews (2 * m + 1) < q_eu_od .andrews (2 * m + 1) := by
  have hsplit := q_od_eu_andrews_odd_split (by omega : 1 ≤ m)
  have hs0 := noOne_add_5_higher_lt_partCount (by omega : 30 ≤ m)
  have hW := bounded_4_add_2_noOne_le_partCount (W := m - 12) (by omega)
  rw [show m - 12 + 13 = m + 1 by omega] at hW
  have hs2 : 2 * noOnePartCount (m + 1) ≤ partCount (m - 12) - boundedPartCount 4 (m - 12) := by
    omega
  have hs1 : 2 * noOnePartCount (m + 1) ≤ partCount (m - 4) - boundedPartCount 2 (m - 4) :=
    hs2.trans (slice_2_le_slice_1 (by omega))
  have h3 := three_slices_le_q_eu_od (by omega : 17 ≤ m)
  rw [hsplit]
  omega


/-! ### Section 5: Streaming Kernel DP for `1 ≤ m ≤ 131` and Public Theorems -/

private def shiftEu (L j : ℕ) : ℕ := L + 2 * j * (j + 1)

private def addShiftedCap (N E : ℕ) (xs acc : List ℕ) : List ℕ :=
  if N < E then acc else addShiftedWeighted 1 E xs acc

private theorem addShiftedCap_length (N E : ℕ) (xs acc : List ℕ) (h : acc.length ≤ xs.length) :
    (addShiftedCap N E xs acc).length = acc.length := by
  unfold addShiftedCap
  by_cases hN : N < E
  · rw [ite_eq_left hN]
  · rw [ite_eq_right hN, addShiftedWeighted_length 1 E xs acc h]

private theorem addShiftedCap_getElem! (N E : ℕ) (xs acc : List ℕ) (m : ℕ)
    (hmN : m ≤ N) (hm : m < acc.length) (h : acc.length ≤ xs.length) :
    (addShiftedCap N E xs acc)[m]! = acc[m]! + if E ≤ m then xs[m - E]! else 0 := by
  unfold addShiftedCap
  by_cases hN : N < E
  · rw [ite_eq_left hN, ite_eq_right (show ¬ E ≤ m by omega), add_zero]
  · rw [ite_eq_right hN, addShiftedWeighted_getElem! 1 E xs acc m hm h]
    congr 1
    by_cases hEm : E ≤ m
    · rw [ite_eq_left hEm, ite_eq_left hEm, one_mul]
    · rw [ite_eq_right hEm, ite_eq_right hEm]

private def foldShiftCap (N : ℕ) (sh : ℕ → ℕ) (tL : List ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | k + 1, j, acc => foldShiftCap N sh tL k (j + 1) (addShiftedCap N (sh j) tL acc)

private theorem foldShiftCap_spec (L N : ℕ) (sh : ℕ → ℕ) (tL : List ℕ)
    (htL : tL = dpBoundedList L N) :
    ∀ (k j : ℕ) (acc : List ℕ),
      acc.length = N + 1 →
      (foldShiftCap N sh tL k j acc).length = N + 1 ∧
      ∀ m ≤ N,
        (foldShiftCap N sh tL k j acc)[m]! =
          acc[m]! + ∑ r ∈ Finset.range k,
            if sh (j + r) ≤ m then boundedPartCount L (m - sh (j + r)) else 0 := by
  intro k
  induction k with
  | zero =>
    intro j acc hacc
    refine ⟨by simpa [foldShiftCap] using hacc, fun m _ => ?_⟩
    simp [foldShiftCap]
  | succ k ih =>
    intro j acc hacc
    dsimp only [foldShiftCap]
    have htL_len : tL.length = N + 1 := by rw [htL, dpBoundedList_length_odd5]
    let acc' := addShiftedCap N (sh j) tL acc
    have hacc'_len : acc'.length = N + 1 := by
      dsimp only [acc']
      rw [addShiftedCap_length _ _ _ _ (by omega), hacc]
    rcases ih (j + 1) acc' hacc'_len with ⟨hlen, hget⟩
    refine ⟨hlen, fun m hm => ?_⟩
    rw [hget m hm]
    have hstep : acc'[m]! =
        acc[m]! + if sh j ≤ m then boundedPartCount L (m - sh j) else 0 := by
      dsimp only [acc']
      rw [addShiftedCap_getElem! N (sh j) tL acc m hm (by omega) (by omega)]
      congr 1
      by_cases hEm : sh j ≤ m
      · rw [ite_eq_left hEm, ite_eq_left hEm, htL,
          dpBoundedList_getElem_eq_boundedPartCount L (by omega)]
      · rw [ite_eq_right hEm, ite_eq_right hEm]
    rw [hstep, add_assoc]
    congr 1
    rw [Finset.sum_range_succ', add_comm]
    simp only [Nat.add_zero]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show j + (r + 1) = j + 1 + r by omega]

private def dpOddBothStep (N : ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → List ℕ → List ℕ × List ℕ × List ℕ
  | 0, _, cur, accOd, accEu => (cur, accOd, accEu)
  | rem + 1, L, cur, accOd, accEu =>
      let next := dpAddPartList L cur
      let accOd0 := addShiftedCap N (shiftOdd L 0) next accOd
      let accOd1 := foldShiftCap N (shiftOdd L) next (min ((L - 1) / 2) 8) 1 accOd0
      let accEu1 := foldShiftCap N (shiftEu L) next (min ((L + 1) / 2) 8) 0 accEu
      dpOddBothStep N rem (L + 1) next accOd1 accEu1

private theorem dpOddBothStep_spec (N : ℕ) (hN : N ≤ 131) :
    ∀ (rem L : ℕ) (cur accOd accEu : List ℕ),
      1 ≤ L →
      cur = dpBoundedList (L - 1) N →
      accOd.length = N + 1 →
      accEu.length = N + 1 →
      (dpOddBothStep N rem L cur accOd accEu).2.1.length = N + 1 ∧
      (dpOddBothStep N rem L cur accOd accEu).2.2.length = N + 1 ∧
      (∀ m ≤ N,
        (dpOddBothStep N rem L cur accOd accEu).2.1[m]! =
          accOd[m]! + ∑ l ∈ Finset.Icc L (L + rem - 1),
            ((if shiftOdd l 0 ≤ m then boundedPartCount l (m - shiftOdd l 0) else 0) +
              ∑ r ∈ Finset.range ((l - 1) / 2),
                if shiftOdd l (1 + r) ≤ m then
                  boundedPartCount l (m - shiftOdd l (1 + r))
                else 0)) ∧
      (∀ m ≤ N,
        (dpOddBothStep N rem L cur accOd accEu).2.2[m]! =
          accEu[m]! + ∑ l ∈ Finset.Icc L (L + rem - 1),
            ∑ r ∈ Finset.range ((l + 1) / 2),
              if shiftEu l r ≤ m then boundedPartCount l (m - shiftEu l r) else 0) := by
  intro rem
  induction rem with
  | zero =>
    intro L cur accOd accEu _ _ hOd hEu
    have hIcc : Finset.Icc L (L + 0 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    refine ⟨by simpa [dpOddBothStep] using hOd, by simpa [dpOddBothStep] using hEu,
      fun m _ => ?_, fun m _ => ?_⟩
    · rw [hIcc, Finset.sum_empty]; simp [dpOddBothStep]
    · rw [hIcc, Finset.sum_empty]; simp [dpOddBothStep]
  | succ rem ih =>
    intro L cur accOd accEu hL hcur hOd hEu
    dsimp only [dpOddBothStep]
    have hnext : dpAddPartList L cur = dpBoundedList L N := by
      rw [hcur]
      have hEq : L = (L - 1) + 1 := by omega
      conv_lhs => rw [hEq]
      conv_rhs => rw [hEq]
      exact (dpBoundedList_succ_odd5 (L - 1) N).symm
    let next := dpAddPartList L cur
    have hnext_len : next.length = N + 1 := by
      dsimp only [next]; rw [hnext, dpBoundedList_length_odd5]
    let accOd0 := addShiftedCap N (shiftOdd L 0) next accOd
    have hOd0_len : accOd0.length = N + 1 := by
      dsimp only [accOd0]; rw [addShiftedCap_length _ _ _ _ (by omega), hOd]
    let accOd1 := foldShiftCap N (shiftOdd L) next (min ((L - 1) / 2) 8) 1 accOd0
    have hOd1 := foldShiftCap_spec L N (shiftOdd L) next hnext
      (min ((L - 1) / 2) 8) 1 accOd0 hOd0_len
    let accEu1 := foldShiftCap N (shiftEu L) next (min ((L + 1) / 2) 8) 0 accEu
    have hEu1 := foldShiftCap_spec L N (shiftEu L) next hnext
      (min ((L + 1) / 2) 8) 0 accEu hEu
    rcases ih (L + 1) next accOd1 accEu1 (by omega) (by simpa [next] using hnext)
      hOd1.1 hEu1.1 with ⟨hlenOd, hlenEu, hgetOd, hgetEu⟩
    have htop : L + 1 + rem - 1 = L + (rem + 1) - 1 := by omega
    rw [htop] at hgetOd hgetEu
    have hIcc : Finset.Icc L (L + (rem + 1) - 1) =
        insert L (Finset.Icc (L + 1) (L + (rem + 1) - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    refine ⟨hlenOd, hlenEu, fun m hm => ?_, fun m hm => ?_⟩
    · rw [hgetOd m hm]
      have h0_get : accOd0[m]! = accOd[m]! +
          if shiftOdd L 0 ≤ m then boundedPartCount L (m - shiftOdd L 0) else 0 := by
        dsimp only [accOd0]
        rw [addShiftedCap_getElem! N (shiftOdd L 0) next accOd m hm (by omega) (by omega)]
        congr 1
        by_cases hEm : shiftOdd L 0 ≤ m
        · rw [ite_eq_left hEm, ite_eq_left hEm, show next = dpBoundedList L N from hnext,
            dpBoundedList_getElem_eq_boundedPartCount L (by omega)]
        · rw [ite_eq_right hEm, ite_eq_right hEm]
      have hcapOd :
          (∑ r ∈ Finset.range (min ((L - 1) / 2) 8),
            if shiftOdd L (1 + r) ≤ m then boundedPartCount L (m - shiftOdd L (1 + r)) else 0) =
          ∑ r ∈ Finset.range ((L - 1) / 2),
            if shiftOdd L (1 + r) ≤ m then boundedPartCount L (m - shiftOdd L (1 + r)) else 0 := by
        refine Finset.sum_subset (Finset.range_mono (Nat.min_le_left _ _)) fun r hr hnot => ?_
        rw [Finset.mem_range] at hr hnot
        have hr8 : 8 ≤ r := by omega
        have hbig : 153 ≤ shiftOdd L (1 + r) := by
          unfold shiftOdd E_od
          have hmul : (2 * 8 + 1) * (8 + 1) ≤ (2 * (1 + r) + 1) * ((1 + r) + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega
        exact ite_eq_right (by omega)
      have h1_get : accOd1[m]! = accOd[m]! +
          ((if shiftOdd L 0 ≤ m then boundedPartCount L (m - shiftOdd L 0) else 0) +
            ∑ r ∈ Finset.range ((L - 1) / 2),
              if shiftOdd L (1 + r) ≤ m then
                boundedPartCount L (m - shiftOdd L (1 + r))
              else 0) := by
        dsimp only [accOd1]
        rw [hOd1.2 m hm, hcapOd, h0_get, add_assoc]
      rw [h1_get, add_assoc, hIcc, Finset.sum_insert (by simp)]
    · rw [hgetEu m hm]
      have hcapEu :
          (∑ r ∈ Finset.range (min ((L + 1) / 2) 8),
            if shiftEu L r ≤ m then boundedPartCount L (m - shiftEu L r) else 0) =
          ∑ r ∈ Finset.range ((L + 1) / 2),
            if shiftEu L r ≤ m then boundedPartCount L (m - shiftEu L r) else 0 := by
        refine Finset.sum_subset (Finset.range_mono (Nat.min_le_left _ _)) fun r hr hnot => ?_
        rw [Finset.mem_range] at hr hnot
        have hr8 : 8 ≤ r := by omega
        have hbig : 144 ≤ shiftEu L r := by
          unfold shiftEu
          have hmul : 2 * 8 * (8 + 1) ≤ 2 * r * (r + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega
        exact ite_eq_right (by omega)
      have hEu_get : accEu1[m]! = accEu[m]! +
          ∑ r ∈ Finset.range ((L + 1) / 2),
            if shiftEu L r ≤ m then boundedPartCount L (m - shiftEu L r) else 0 := by
        dsimp only [accEu1]
        have hraw := hEu1.2 m hm
        simp only [Nat.zero_add] at hraw
        rw [hraw, hcapEu]
      rw [hEu_get, add_assoc, hIcc, Finset.sum_insert (by simp)]

private theorem od_dp_sum_eq_q_od_eu {N m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ N) :
    (∑ l ∈ Finset.Icc 1 N,
      ((if shiftOdd l 0 ≤ m then boundedPartCount l (m - shiftOdd l 0) else 0) +
        ∑ r ∈ Finset.range ((l - 1) / 2),
          if shiftOdd l (1 + r) ≤ m then
            boundedPartCount l (m - shiftOdd l (1 + r))
          else 0)) =
    q_od_eu .andrews (2 * m + 1) := by
  have hrange_eq : ∀ l : ℕ,
      (∑ r ∈ Finset.range ((l - 1) / 2),
        if shiftOdd l (1 + r) ≤ m then boundedPartCount l (m - shiftOdd l (1 + r)) else 0) =
      ∑ j ∈ Finset.Icc 1 ((l - 1) / 2),
        if shiftOdd l j ≤ m then boundedPartCount l (m - shiftOdd l j) else 0 := by
    intro l
    refine Finset.sum_bij (fun r _ => 1 + r) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_range] at hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro r1 _ r2 _ h; omega
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨h1, hk⟩
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hshrink :
      (∑ l ∈ Finset.Icc 1 N,
        ((if shiftOdd l 0 ≤ m then boundedPartCount l (m - shiftOdd l 0) else 0) +
          ∑ j ∈ Finset.Icc 1 ((l - 1) / 2),
            if shiftOdd l j ≤ m then boundedPartCount l (m - shiftOdd l j) else 0)) =
      ∑ l ∈ Finset.Icc 1 m,
        ((if shiftOdd l 0 ≤ m then boundedPartCount l (m - shiftOdd l 0) else 0) +
          ∑ j ∈ Finset.Icc 1 ((l - 1) / 2),
            if shiftOdd l j ≤ m then boundedPartCount l (m - shiftOdd l j) else 0) := by
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hm2) ?_).symm
    intro l hlN hnot
    rcases Finset.mem_Icc.mp hlN with ⟨hl1, _⟩
    have hml : m < l := by
      by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨hl1, by omega⟩)
    have h0 : ¬ shiftOdd l 0 ≤ m := by
      by_cases h1 : l = 1
      · omega
      · unfold shiftOdd E_od; rw [ite_eq_right (by omega)]; omega
    rw [ite_eq_right h0, zero_add]
    refine Finset.sum_eq_zero fun j hj => ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
    have hge : l ≤ shiftOdd l j := by
      unfold shiftOdd
      have hlen := E_od_ge_len (ℓ := l - (2 * j + 1)) (by omega : 0 < j)
      omega
    exact ite_eq_right (by omega)
  have hcongr :
      (∑ l ∈ Finset.Icc 1 N,
        ((if shiftOdd l 0 ≤ m then boundedPartCount l (m - shiftOdd l 0) else 0) +
          ∑ r ∈ Finset.range ((l - 1) / 2),
            if shiftOdd l (1 + r) ≤ m then
              boundedPartCount l (m - shiftOdd l (1 + r))
            else 0)) =
      ∑ l ∈ Finset.Icc 1 N,
        ((if shiftOdd l 0 ≤ m then boundedPartCount l (m - shiftOdd l 0) else 0) +
          ∑ j ∈ Finset.Icc 1 ((l - 1) / 2),
            if shiftOdd l j ≤ m then boundedPartCount l (m - shiftOdd l j) else 0) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hrange_eq l]
  rw [hcongr, hshrink, Finset.sum_add_distrib, q_od_eu_andrews_odd_split hm1]
  congr 1
  · rw [noOnePartCount_eq_sum_bounded (m + 1) (by omega)]
    have htop : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [htop, Finset.sum_insert (by simp), ite_eq_right (by omega), zero_add]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl1 := (Finset.mem_Icc.mp hl).1
    by_cases h1 : l = 1
    · subst h1
      have hsh1 : shiftOdd 1 0 = 1 := rfl
      rw [hsh1, ite_eq_left (by omega), ite_eq_left (by omega),
        show m + 1 - 2 * 1 = m - 1 by omega]
    · have hsh : shiftOdd l 0 = 2 * l - 1 := by
        unfold shiftOdd E_od; rw [ite_eq_right (by omega)]; omega
      rw [hsh]
      by_cases h2l : 2 * l ≤ m + 1
      · rw [ite_eq_left (by omega), ite_eq_left h2l]; congr 1; omega
      · rw [ite_eq_right (by omega), ite_eq_right h2l]
  · unfold oddHigherSlice
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_left (by decide)) ?_).symm
    intro l hlIcc hnot
    rcases Finset.mem_Icc.mp hlIcc with ⟨h1, hlm⟩
    have hl2 : l ≤ 2 := by
      by_contra h3; exact hnot (Finset.mem_Icc.mpr ⟨by omega, hlm⟩)
    rw [show (l - 1) / 2 = 0 by omega]
    simp

private theorem eu_dp_sum_eq_q_eu_od {N m : ℕ} (_hm1 : 1 ≤ m) (hm2 : m ≤ N) :
    (∑ l ∈ Finset.Icc 1 N,
      ∑ j ∈ Finset.range ((l + 1) / 2),
        if shiftEu l j ≤ m then boundedPartCount l (m - shiftEu l j) else 0) =
    q_eu_od .andrews (2 * m + 1) := by
  have hext :
      (∑ l ∈ Finset.Icc 1 N,
        ∑ j ∈ Finset.range ((l + 1) / 2),
          if shiftEu l j ≤ m then boundedPartCount l (m - shiftEu l j) else 0) =
      ∑ l ∈ Finset.Icc 1 N,
        ∑ j ∈ Finset.range (N + 1),
          if 2 * j + 1 ≤ l ∧ shiftEu l j ≤ m then boundedPartCount l (m - shiftEu l j) else 0 := by
    refine Finset.sum_congr rfl fun l hl => ?_
    rcases Finset.mem_Icc.mp hl with ⟨hl1, hlN⟩
    have h1 :
        (∑ j ∈ Finset.range ((l + 1) / 2),
          if shiftEu l j ≤ m then boundedPartCount l (m - shiftEu l j) else 0) =
        ∑ j ∈ Finset.range ((l + 1) / 2),
          if 2 * j + 1 ≤ l ∧ shiftEu l j ≤ m then
            boundedPartCount l (m - shiftEu l j)
          else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have h2j : 2 * j + 1 ≤ l := by omega
      by_cases hsh : shiftEu l j ≤ m
      · rw [ite_eq_left hsh, ite_eq_left ⟨h2j, hsh⟩]
      · rw [ite_eq_right hsh, ite_eq_right (fun h => hsh h.2)]
    rw [h1]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hjnot => ?_
    rw [Finset.mem_range] at hjnot
    exact ite_eq_right (fun h => by have := h.1; omega)
  rw [hext, Finset.sum_comm]
  have hshrinkJ :
      (∑ j ∈ Finset.range (N + 1), ∑ l ∈ Finset.Icc 1 N,
        if 2 * j + 1 ≤ l ∧ shiftEu l j ≤ m then boundedPartCount l (m - shiftEu l j) else 0) =
      ∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.Icc 1 N,
        if 2 * j + 1 ≤ l ∧ shiftEu l j ≤ m then boundedPartCount l (m - shiftEu l j) else 0 := by
    refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
    intro j _ hjnot
    rw [Finset.mem_range] at hjnot
    refine Finset.sum_eq_zero fun l _ => ?_
    refine ite_eq_right fun h => ?_
    have hsh := h.2
    unfold shiftEu at hsh
    have hge : m + 1 ≤ 2 * j * (j + 1) := by
      have hj1 : m + 1 ≤ j := by omega
      have hmul : m + 1 ≤ 2 * j * 1 := by omega
      exact hmul.trans (Nat.mul_le_mul_left (2 * j) (by omega))
    omega
  rw [hshrinkJ, q_eu_od_andrews_odd_eq_sum_partCount m]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hcond : 2 * j * j + 4 * j + 1 ≤ m
  · rw [ite_eq_left hcond]
    set r := m - 2 * j * (j + 1)
    have hr_lo : 2 * j + 1 ≤ r := by
      dsimp only [r]
      have hpoly : 2 * j * j + 4 * j + 1 = (2 * j + 1) + 2 * j * (j + 1) := by ring
      omega
    have hr_hi : r ≤ N := by dsimp only [r]; omega
    have hsubL : Finset.Icc (2 * j + 1) r ⊆ Finset.Icc 1 N := fun l hl => by
      rcases Finset.mem_Icc.mp hl with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hinner :
        (∑ l ∈ Finset.Icc 1 N,
          if 2 * j + 1 ≤ l ∧ shiftEu l j ≤ m then
            boundedPartCount l (m - shiftEu l j)
          else 0) =
        ∑ l ∈ Finset.Icc (2 * j + 1) r, boundedPartCount l (r - l) := by
      rw [← Finset.sum_subset hsubL]
      · refine Finset.sum_congr rfl fun l hl => ?_
        rcases Finset.mem_Icc.mp hl with ⟨h1, h2⟩
        have hsh : shiftEu l j ≤ m := by
          unfold shiftEu; dsimp only [r] at h2; omega
        rw [ite_eq_left ⟨h1, hsh⟩]
        congr 1; unfold shiftEu; dsimp only [r]; omega
      · intro l _ hlnot
        refine ite_eq_right fun h => hlnot ?_
        have hsh := h.2
        unfold shiftEu at hsh
        exact Finset.mem_Icc.mpr ⟨h.1, by dsimp only [r]; omega⟩
    rw [hinner]
    have htail := partCount_eq_bounded_add_tail (2 * j) r
    omega
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero fun l _ => ?_
    refine ite_eq_right fun h => hcond ?_
    rcases h with ⟨h1, h2⟩
    unfold shiftEu at h2
    have hpoly : 2 * j * j + 4 * j + 1 = (2 * j + 1) + 2 * j * (j + 1) := by ring
    omega

private def check5LtList : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => decide (5 * x < y) && check5LtList xs ys
  | _, _ => false

private theorem check5LtList_sound (xs ys : List ℕ) (h : check5LtList xs ys = true) :
    ∀ i < xs.length, i < ys.length → 5 * xs[i]! < ys[i]! := by
  induction xs generalizing ys with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    cases ys with
    | nil => simp [check5LtList] at h
    | cons y ys =>
      simp only [check5LtList, Bool.and_eq_true, decide_eq_true_eq] at h
      intro i hi1 hi2
      cases i with
      | zero => simpa using h.1
      | succ i' =>
        simp only [List.getElem!_cons_succ]
        exact ih ys h.2 i' (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)

private def checkLe5List : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => decide (y ≤ 5 * x) && checkLe5List xs ys
  | _, _ => false

private theorem checkLe5List_sound (xs ys : List ℕ) (h : checkLe5List xs ys = true) :
    ∀ i < xs.length, i < ys.length → ys[i]! ≤ 5 * xs[i]! := by
  induction xs generalizing ys with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    cases ys with
    | nil => simp [checkLe5List] at h
    | cons y ys =>
      simp only [checkLe5List, Bool.and_eq_true, decide_eq_true_eq] at h
      intro i hi1 hi2
      cases i with
      | zero => simpa using h.1
      | succ i' =>
        simp only [List.getElem!_cons_succ]
        exact ih ys h.2 i' (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)

private def verifyOddRatioMid (base N : ℕ) : Bool :=
  let z := List.replicate (N + 1) 0
  let res := dpOddBothStep N N 1 (dpInitList N) z z
  check5LtList (res.2.1.drop base) (res.2.2.drop base)

private theorem verifyOddRatioMid_30_131 : verifyOddRatioMid 30 131 = true := by
  decide +kernel

private def verifyOddRatioLow (base N : ℕ) : Bool :=
  let z := List.replicate (N + 1) 0
  let res := dpOddBothStep N N 1 (dpInitList N) z z
  checkLe5List (res.2.1.drop base) (res.2.2.drop base)

private theorem verifyOddRatioLow_1_29 : verifyOddRatioLow 1 29 = true := by
  decide +kernel

private theorem odd_ratio_mid_of_check {base N m : ℕ}
    (hbase : 1 ≤ base) (hN : N ≤ 131)
    (hchk : verifyOddRatioMid base N = true)
    (hm1 : base ≤ m) (hm2 : m ≤ N) :
    5 * q_od_eu .andrews (2 * m + 1) < q_eu_od .andrews (2 * m + 1) := by
  unfold verifyOddRatioMid at hchk
  dsimp only at hchk
  have hspec := dpOddBothStep_spec N hN N 1 (dpInitList N)
    (List.replicate (N + 1) 0) (List.replicate (N + 1) 0)
    le_rfl rfl List.length_replicate List.length_replicate
  have hlt1 : m - base <
      ((dpOddBothStep N N 1 (dpInitList N)
        (List.replicate (N + 1) 0) (List.replicate (N + 1) 0)).2.1.drop base).length := by
    rw [List.length_drop, hspec.1]; omega
  have hlt2 : m - base <
      ((dpOddBothStep N N 1 (dpInitList N)
        (List.replicate (N + 1) 0) (List.replicate (N + 1) 0)).2.2.drop base).length := by
    rw [List.length_drop, hspec.2.1]; omega
  have hlt := check5LtList_sound _ _ hchk (m - base) hlt1 hlt2
  rw [getElem_drop_eq_odd5 (by rw [hspec.1]; omega),
      getElem_drop_eq_odd5 (by rw [hspec.2.1]; omega),
      show base + (m - base) = m by omega] at hlt
  rw [hspec.2.2.1 m hm2, hspec.2.2.2 m hm2] at hlt
  have hz : (List.replicate (N + 1) 0)[m]! = 0 := by
    have hltz : m < (List.replicate (N + 1) 0).length := by
      rw [List.length_replicate]; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hltz, Option.getD_some,
      List.getElem_replicate]
  have htop : 1 + N - 1 = N := by omega
  rw [hz, zero_add, zero_add, htop] at hlt
  rwa [od_dp_sum_eq_q_od_eu (hbase.trans hm1) hm2,
       eu_dp_sum_eq_q_eu_od (hbase.trans hm1) hm2] at hlt

private theorem odd_ratio_low_of_check {base N m : ℕ}
    (hbase : 1 ≤ base) (hN : N ≤ 131)
    (hchk : verifyOddRatioLow base N = true)
    (hm1 : base ≤ m) (hm2 : m ≤ N) :
    q_eu_od .andrews (2 * m + 1) ≤ 5 * q_od_eu .andrews (2 * m + 1) := by
  unfold verifyOddRatioLow at hchk
  dsimp only at hchk
  have hspec := dpOddBothStep_spec N hN N 1 (dpInitList N)
    (List.replicate (N + 1) 0) (List.replicate (N + 1) 0)
    le_rfl rfl List.length_replicate List.length_replicate
  have hlt1 : m - base <
      ((dpOddBothStep N N 1 (dpInitList N)
        (List.replicate (N + 1) 0) (List.replicate (N + 1) 0)).2.1.drop base).length := by
    rw [List.length_drop, hspec.1]; omega
  have hlt2 : m - base <
      ((dpOddBothStep N N 1 (dpInitList N)
        (List.replicate (N + 1) 0) (List.replicate (N + 1) 0)).2.2.drop base).length := by
    rw [List.length_drop, hspec.2.1]; omega
  have hle := checkLe5List_sound _ _ hchk (m - base) hlt1 hlt2
  rw [getElem_drop_eq_odd5 (by rw [hspec.2.1]; omega),
      getElem_drop_eq_odd5 (by rw [hspec.1]; omega),
      show base + (m - base) = m by omega] at hle
  rw [hspec.2.2.1 m hm2, hspec.2.2.2 m hm2] at hle
  have hz : (List.replicate (N + 1) 0)[m]! = 0 := by
    have hltz : m < (List.replicate (N + 1) 0).length := by
      rw [List.length_replicate]; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hltz, Option.getD_some,
      List.getElem_replicate]
  have htop : 1 + N - 1 = N := by omega
  rw [hz, zero_add, zero_add, htop] at hle
  rwa [od_dp_sum_eq_q_od_eu (hbase.trans hm1) hm2,
       eu_dp_sum_eq_q_eu_od (hbase.trans hm1) hm2] at hle

/-- **Odd-`n` Ratio-5 Threshold in Convention (A)**
(Remark 10.6 of Alanazi–Kalita–Mahanta–Saikia, `arXiv:2611.38934v1`):
`5 * q_od_eu .andrews (2 * m + 1) < q_eu_od .andrews (2 * m + 1)` for every `m ≥ 30`
(i.e. every odd `n ≥ 61`). -/
theorem conjecture_ratio5_odd_andrews {m : ℕ} (hm : 30 ≤ m) :
    5 * q_od_eu .andrews (2 * m + 1) < q_eu_od .andrews (2 * m + 1) := by
  by_cases h132 : 132 ≤ m
  · exact conjecture_ratio5_odd_andrews_large h132
  · exact odd_ratio_mid_of_check (by decide) (by decide) verifyOddRatioMid_30_131 hm (by omega)

/-- **Odd-`n` Ratio-5 Inequality in Convention (A)**
(resolving Remark 10.6 of Alanazi–Kalita–Mahanta–Saikia, `arXiv:2611.38934v1`):
`5 * q_od_eu .andrews n < q_eu_od .andrews n` for every odd `n ≥ 61`. -/
theorem odd_andrews_5_mul_q_od_eu_lt_q_eu_od {n : ℕ} (hodd : Odd n) (hn : 61 ≤ n) :
    5 * q_od_eu .andrews n < q_eu_od .andrews n := by
  rcases hodd with ⟨m, rfl⟩
  exact conjecture_ratio5_odd_andrews (by omega)

/-- **Complete Sharpness Below `61`** (Remark 10.6 of `arXiv:2611.38934v1`):
for every odd `n < 61` (`1 ≤ n ≤ 59`), `q_eu_od .andrews n ≤ 5 * q_od_eu .andrews n`,
so `61` is the exact threshold for `5 * q_od_eu .andrews n < q_eu_od .andrews n` on odd `n`. -/
theorem odd_andrews_5_mul_q_od_eu_ge_q_eu_od_below_61
    {n : ℕ} (hodd : Odd n) (hn : n < 61) :
    q_eu_od .andrews n ≤ 5 * q_od_eu .andrews n := by
  rcases hodd with ⟨m, rfl⟩
  cases m with
  | zero =>
    have h0 : q_eu_od .andrews 1 = 0 := by
      simpa using q_eu_od_andrews_odd_eq_sum_partCount 0
    rw [show 2 * 0 + 1 = 1 by rfl, h0]
    exact Nat.zero_le _
  | succ m' =>
    exact odd_ratio_low_of_check (by decide) (by decide) verifyOddRatioLow_1_29
      (Nat.succ_pos m') (by omega)

end TruthMines.Results.ParitySeparatedPartitions
