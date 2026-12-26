module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.OfFn
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring
public import TruthMines.Results.ParitySeparatedPartitions.BoundedPartitions

/-!
# Unified Master Bound for `q_ed_ou .bw` and Proof of Conjecture 10.1 (first part)

Proves the unified master bound

`q_ed_ou .bw n ≤ partCount (n / 2)` for all `n ≥ 1`

(covering both even and odd `n` simultaneously), and deduces **Conjecture 10.1 (first part)** of
Alanazi–Kalita–Mahanta–Saikia (`arXiv:2611.38934v1`):

`q_ed_ou .bw (2 * m) < q_od_eu .bw (2 * m)` for all `m ≥ 4` (even `n > 6`),

together with the sharp boundary `q_od_eu .bw 6 = q_ed_ou .bw 6`.

## Proof structure

1. **Unified conjugate decomposition**: every `p ∈ Q_ed_ou .bw n` with `L` total parts and
   `r` odd upper parts (`r % 2 = n % 2`, `r ≤ L`) bijects via descending sorting, halving,
   `decVecEquivGapVec`, `gapShiftEquiv`, and `gapVecEquivBoundedPart` with partitions of
   `n / 2 - edOuExp L r` into parts at most `L`. Specializing `n = 2 * m` and `n = 2 * m + 1`
   gives `q_ed_ou_bw_even_eq_sum_bounded` and `q_ed_ou_bw_odd_eq_sum_bounded`.
2. **Tail domination (`L ≥ 10 → M = L + 2`)**: the injective pair map
   `r ↦ ((L - r) / 2 % 2, (L - r) / 2 / 2 + 1)` satisfies
   `a * (L + 1) + b * (L + 2) ≤ edOuExp L r` for all `L ≥ 10` and both parities, so
   `sum_bounded_le_shifted_2` embeds the tail `L ≥ 10` into `∑ M ∈ Icc 12 m, p_M(m - M)`.
3. **Finite head (`L ≤ 9` vs `boundedPartCount 11 m`)**:
   - For `m ≥ 690`: coarse monotonicity `edOuHead par m ≤ 29 * boundedPartCount 9 m` combined
     with `boundedPartCount_telescoping_ub` (`K = 9`) and `boundedPartCount_telescoping_lb`
     (`K = 11`).
   - For `m ≤ 689`: an `O(N)` kernel-reducible DP verification via `dpAddPartList` and
     shifted-list accumulation, discharged by `decide +kernel`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ParitySeparatedPartitions

open scoped BigOperators

/-! ### Section 1: Unified Conjugate Decomposition of `q_ed_ou .bw n` -/

/-- Minimum gap vector for length `L` and `r` odd upper parts:
gaps at positions `j ≥ r` (between distinct even lower parts) and at the final position `L - 1`
must be at least `1`. -/
def edOuGmin (L r : ℕ) (j : Fin L) : ℕ :=
  if r ≤ j.1 ∨ j.1 + 1 = L then 1 else 0

/-- Exponent shift `E(L, r)` for a fiber with `L` total parts and `r` odd upper parts. -/
def edOuExp (L r : ℕ) : ℕ :=
  (if r = L then L else (L - r) * (L + r + 1) / 2) + r / 2

/-- Block contribution at total part count `L` for parity `par ∈ {0, 1}` and half-weight `m`. -/
def edOuBlock (par L m : ℕ) : ℕ :=
  ∑ r ∈ (Finset.range (L + 1)).filter (fun r => r % 2 = par),
    if edOuExp L r ≤ m then boundedPartCount L (m - edOuExp L r) else 0

private theorem even_sub_mul_add_succ {L r : ℕ} (hr : r ≤ L) :
    2 ∣ (L - r) * (L + r + 1) := by
  rcases Nat.even_or_odd (L - r) with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (L + r + 1), by rw [hk]; ring⟩
  · refine ⟨(L - r) * (k + r + 1), ?_⟩
    have h1 : L + r + 1 = 2 * (k + r + 1) := by omega
    rw [h1]
    ring

private theorem sum_Icc_eq_sub_mul_div_two {L r : ℕ} (hr : r ≤ L) :
    (∑ k ∈ Finset.Icc (r + 1) L, k) = (L - r) * (L + r + 1) / 2 := by
  induction L with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    simp
  | succ L ih =>
    by_cases hEq : r = L + 1
    · subst hEq
      have hEmp : Finset.Icc (L + 1 + 1) (L + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hEmp]
      simp
    · have hrL : r ≤ L := by omega
      rw [Finset.sum_Icc_succ_top (by omega), ih hrL]
      have h2 : 2 ∣ (L - r) * (L + r + 1) := even_sub_mul_add_succ hrL
      have hsub : L + 1 - r = (L - r) + 1 := by omega
      set d := L - r
      have hL : L = d + r := by omega
      have hmul :
          2 * (d * (L + r + 1) / 2 + (L + 1)) = (L + 1 - r) * (L + 1 + r + 1) := by
        calc
          2 * (d * (L + r + 1) / 2 + (L + 1))
              = 2 * (d * (L + r + 1) / 2) + 2 * (L + 1) := by ring
          _ = d * (L + r + 1) + 2 * (L + 1) := by rw [Nat.mul_div_cancel' h2]
          _ = (d + 1) * (L + 1 + r + 1) := by rw [hL]; ring
          _ = (L + 1 - r) * (L + 1 + r + 1) := by rw [hsub]
      exact Nat.eq_div_of_mul_eq_right (by decide) hmul

private theorem sum_edOuGmin {L r : ℕ} (hL : 1 ≤ L) (hrL : r ≤ L) :
    (∑ j : Fin L, (j.1 + 1) * edOuGmin L r j) =
      if r = L then L else (L - r) * (L + r + 1) / 2 := by
  by_cases hEq : r = L
  · subst r
    rw [ite_eq_left rfl]
    let j0 : Fin L := ⟨L - 1, by omega⟩
    rw [Finset.sum_eq_single j0]
    · have h1 : j0.1 + 1 = L := by dsimp [j0]; omega
      simp [edOuGmin, h1]
    · intro j _ hne
      have hlt : j.1 + 1 ≠ L := fun h => hne (Fin.ext (by dsimp [j0]; omega))
      have hnotge : ¬ L ≤ j.1 := by omega
      simp [edOuGmin, hlt, hnotge]
    · intro hmem
      exact (hmem (Finset.mem_univ j0)).elim
  · rw [ite_eq_right hEq]
    have hEq' :
        (∑ j : Fin L, (j.1 + 1) * edOuGmin L r j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin L => r ≤ j.1), (j.1 + 1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold edOuGmin
      by_cases hj : r ≤ j.1
      · simp [hj]
      · have hnotlast : j.1 + 1 ≠ L := by omega
        simp [hj, hnotlast]
    rw [hEq', ← sum_Icc_eq_sub_mul_div_two hrL]
    refine Finset.sum_bij (fun j _ => j.1 + 1) ?hi ?inj ?surj ?eq
    · intro j hj
      have hrj : r ≤ j.1 := (Finset.mem_filter.mp hj).2
      exact Finset.mem_Icc.mpr ⟨by omega, j.2⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext (by omega)
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkL⟩
      refine ⟨⟨k - 1, by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro j _
      rfl

private theorem multiset_card_filter_eq_sum_map (s : Multiset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (s.filter P).card = (s.map (fun x => if P x then 1 else 0)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : P a
    · simp [ha, ih]
      omega
    · simp [ha, ih]

private theorem partsOfParity_odd_eq {n : ℕ} (p : Nat.Partition n) :
    partsOfParity .odd p = p.parts.filter Odd := by
  unfold partsOfParity
  exact Multiset.filter_congr fun k _ => Parity.matches_odd k

private theorem partsOfParity_even_eq {n : ℕ} (p : Nat.Partition n) :
    partsOfParity .even p = p.parts.filter Even := by
  unfold partsOfParity
  exact Multiset.filter_congr fun k _ => Parity.matches_even k

private theorem ofFn_multiset_card_filter {L : ℕ} (w : Fin L → ℕ)
    (P : ℕ → Prop) [DecidablePred P] :
    ((List.ofFn w : Multiset ℕ).filter P).card =
      (Finset.univ.filter (fun i : Fin L => P (w i))).card := by
  rw [multiset_card_filter_eq_sum_map]
  have hmap :
      ((List.ofFn w : Multiset ℕ).map (fun x => if P x then 1 else 0)).sum =
        ∑ i : Fin L, (if P (w i) then 1 else 0) := by
    change ((List.ofFn w).map (fun x => if P x then 1 else 0)).sum = _
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hmap, Finset.sum_boole, Nat.cast_id]

private theorem card_fin_filter_lt {L r : ℕ} (hrL : r ≤ L) :
    (Finset.univ.filter (fun i : Fin L => i.1 < r)).card = r := by
  conv_rhs => rw [← Finset.card_range r]
  refine Finset.card_bij (fun i _ => i.1) ?hi ?inj ?surj
  · intro i hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  · intro i₁ _ i₂ _ h
    exact Fin.ext h
  · intro k hk
    have hkr : k < r := Finset.mem_range.mp hk
    refine ⟨⟨k, by omega⟩, ?_, rfl⟩
    simp [hkr]

private theorem card_fin_filter_le {L : ℕ} (i : Fin L) :
    (Finset.univ.filter (fun k : Fin L => k.1 ≤ i.1)).card = i.1 + 1 := by
  have hEq :
      Finset.univ.filter (fun k : Fin L => k.1 ≤ i.1) =
        Finset.univ.filter (fun k : Fin L => k.1 < i.1 + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hEq]
  exact card_fin_filter_lt i.2

private theorem card_partsOfParity_odd_mod_two {n : ℕ} (p : Nat.Partition n) :
    (partsOfParity .odd p).card % 2 = n % 2 := by
  have hsum : (partsOfParity .even p).sum + (partsOfParity .odd p).sum = n :=
    partsOfParity_sum_add_flip .even p
  have heven : (partsOfParity .even p).sum % 2 = 0 := by
    have haux : ∀ s : Multiset ℕ, (∀ x ∈ s, Even x) → s.sum % 2 = 0 := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hs
        rcases hs a (Multiset.mem_cons_self a s) with ⟨k, hk⟩
        have ihs := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
        rw [Multiset.sum_cons]
        omega
    exact haux _ fun x hx => (mem_partsOfParity.mp hx).2
  have hodd : (partsOfParity .odd p).sum % 2 = (partsOfParity .odd p).card % 2 := by
    have haux : ∀ s : Multiset ℕ, (∀ x ∈ s, Odd x) → s.sum % 2 = s.card % 2 := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hs
        rcases hs a (Multiset.mem_cons_self a s) with ⟨k, hk⟩
        have ihs := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
        rw [Multiset.sum_cons, Multiset.card_cons]
        omega
    exact haux _ fun x hx => (mem_partsOfParity.mp hx).2
  omega

private theorem mem_Q_ed_ou_bw_bounds {n : ℕ} (hn : 1 ≤ n) {p : Nat.Partition n}
    (hp : p ∈ Q_ed_ou .bw n) :
    1 ≤ p.parts.card ∧ p.parts.card ≤ n / 2 ∧
      (partsOfParity .odd p).card ≤ p.parts.card ∧
      (partsOfParity .odd p).card % 2 = n % 2 := by
  have hno1 : 1 ∉ p.parts := by
    simp only [Q_ed_ou, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      separatedPred] at hp
    exact hp.2.2.2.1 trivial
  have hge2 : ∀ x ∈ p.parts, 2 ≤ x := by
    intro x hx
    have hpos := p.parts_pos hx
    have hne : x ≠ 1 := fun h => hno1 (h ▸ hx)
    omega
  have hcard_le : 2 * p.parts.card ≤ n := by
    have h := Multiset.card_nsmul_le_sum (s := p.parts) (a := 2) hge2
    simpa [smul_eq_mul, p.parts_sum, mul_comm] using h
  have hne0 : p.parts ≠ 0 := by
    intro h0
    have hs := p.parts_sum
    rw [h0, Multiset.sum_zero] at hs
    omega
  have hpos_card : 1 ≤ p.parts.card :=
    Nat.one_le_iff_ne_zero.mpr fun h => hne0 (Multiset.card_eq_zero.mp h)
  have hr_le : (partsOfParity .odd p).card ≤ p.parts.card :=
    Multiset.card_le_card (Multiset.filter_le _ _)
  exact ⟨hpos_card, by omega, hr_le, card_partsOfParity_odd_mod_two p⟩

/-- Forward structural characterization of the descending sorted parts vector `w` of
a partition `p ∈ Q_ed_ou .bw n` with `L` parts and `r` odd upper parts. -/
private theorem sorted_Q_ed_ou_props {n L r : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Q_ed_ou .bw n) (hL : p.parts.card = L)
    (hr : (partsOfParity .odd p).card = r) :
    let w := (sortedListEquiv L ⟨p.parts, hL⟩).1
    (∀ i : Fin L, i.1 < r → Odd (w i)) ∧
    (∀ i : Fin L, r ≤ i.1 → Even (w i)) ∧
    (∀ i : Fin L, 2 ≤ w i) ∧
    (∀ i : Fin L, (hi : i.1 + 1 < L) → r ≤ i.1 → w ⟨i.1 + 1, hi⟩ < w i) := by
  intro w
  have hp' := hp
  simp only [Q_ed_ou, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    separatedPred, Parity.flip_even, satisfiesMult_unrestricted, satisfiesMult_distinct,
    forall_const, reduceCtorEq, false_implies, and_true] at hp'
  rcases hp' with ⟨hEv_nodup, hsep, hno1⟩
  have hms : (List.ofFn w : Multiset ℕ) = p.parts :=
    congrArg Subtype.val ((sortedListEquiv L).left_inv ⟨p.parts, hL⟩)
  have hw_mem : ∀ i : Fin L, w i ∈ p.parts := fun i =>
    (sortedListEquiv_mem L ⟨p.parts, hL⟩ (w i)).mpr ⟨i, rfl⟩
  have hw_anti : Antitone w := sortedListEquiv_antitone L ⟨p.parts, hL⟩
  have hrL : r ≤ L := by
    rw [← hr, ← hL]
    exact Multiset.card_le_card (Multiset.filter_le _ _)
  let Iodd : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => Odd (w i))
  have hIodd_card : Iodd.card = r := by
    have h1 := ofFn_multiset_card_filter w Odd
    rw [hms] at h1
    rw [← h1, ← partsOfParity_odd_eq]
    exact hr
  have hlt_sep : ∀ i ∈ Iodd, ∀ j : Fin L, j ∉ Iodd → i.1 < j.1 := by
    intro i hi j hj
    have hi_odd : Odd (w i) := (Finset.mem_filter.mp hi).2
    have hj_even : Even (w j) := by
      have hnot : ¬ Odd (w j) := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      exact Nat.not_odd_iff_even.mp hnot
    have hU : w i ∈ partsOfParity .odd p := mem_partsOfParity.mpr ⟨hw_mem i, hi_odd⟩
    have hEv : w j ∈ partsOfParity .even p := mem_partsOfParity.mpr ⟨hw_mem j, hj_even⟩
    have hlt : w j < w i := hsep (w i) hU (w j) hEv
    by_contra hge
    have hle : w i ≤ w j := hw_anti (Fin.le_def.mpr (by omega))
    omega
  have hsub : Iodd ⊆ Finset.univ.filter (fun i : Fin L => i.1 < r) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hge
    have hle_sub : Finset.univ.filter (fun k : Fin L => k.1 ≤ i.1) ⊆ Iodd := by
      intro k hk
      have hki : k.1 ≤ i.1 := (Finset.mem_filter.mp hk).2
      by_contra hk_not
      have := hlt_sep i hi k hk_not
      omega
    have hcard_le := Finset.card_le_card hle_sub
    rw [card_fin_filter_le i, hIodd_card] at hcard_le
    omega
  have hIodd_eq : Iodd = Finset.univ.filter (fun i : Fin L => i.1 < r) := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [hIodd_card, card_fin_filter_lt hrL]
  have hodd_iff : ∀ i : Fin L, Odd (w i) ↔ i.1 < r := by
    intro i
    have hmem : i ∈ Iodd ↔ i ∈ Finset.univ.filter (fun i : Fin L => i.1 < r) := by
      rw [hIodd_eq]
    simpa [Iodd] using hmem
  have hodd : ∀ i : Fin L, i.1 < r → Odd (w i) := fun i hi => (hodd_iff i).mpr hi
  have heven : ∀ i : Fin L, r ≤ i.1 → Even (w i) := fun i hi => by
    rw [← Nat.not_odd_iff_even, hodd_iff i]
    omega
  have hge2 : ∀ i : Fin L, 2 ≤ w i := by
    intro i
    have hpos := p.parts_pos (hw_mem i)
    have hne : w i ≠ 1 := fun h => hno1 (h ▸ hw_mem i)
    omega
  have hstrict : ∀ i : Fin L, (hi : i.1 + 1 < L) → r ≤ i.1 → w ⟨i.1 + 1, hi⟩ < w i := by
    intro i hi hri
    have hle : w ⟨i.1 + 1, hi⟩ ≤ w i := (sortedListEquiv L ⟨p.parts, hL⟩).2 i hi
    by_contra hnotlt
    have hEq : w ⟨i.1 + 1, hi⟩ = w i := by omega
    let x := w i
    have hx_even : Even x := heven i hri
    have hcount_le : (partsOfParity .even p).count x ≤ 1 :=
      Multiset.nodup_iff_count_le_one.mp hEv_nodup x
    have hcount_eq : (partsOfParity .even p).count x = (p.parts.filter (fun y => x = y)).card := by
      rw [partsOfParity_even_eq, Multiset.count_filter_of_pos hx_even,
        Multiset.count_eq_card_filter_eq]
    have hcard_eq :
        (p.parts.filter (fun y => x = y)).card =
          (Finset.univ.filter (fun k : Fin L => x = w k)).card := by
      rw [← hms]
      exact ofFn_multiset_card_filter w (fun y => x = y)
    let j : Fin L := ⟨i.1 + 1, hi⟩
    have hij : i ≠ j := fun h => by
      have hv := congrArg Fin.val h
      dsimp [j] at hv
      omega
    have hpair_sub :
        ({i, j} : Finset (Fin L)) ⊆ Finset.univ.filter (fun k : Fin L => x = w k) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hk with rfl | rfl
      · rfl
      · exact hEq.symm
    have h2 : 2 ≤ (Finset.univ.filter (fun k : Fin L => x = w k)).card := by
      calc
        2 = ({i, j} : Finset (Fin L)).card := (Finset.card_pair hij).symm
        _ ≤ (Finset.univ.filter (fun k : Fin L => x = w k)).card := Finset.card_le_card hpair_sub
    omega
  exact ⟨hodd, heven, hge2, hstrict⟩

/-- Unified fiber bijection: for `L ≥ 1` and `r ≤ L` with `r % 2 = n % 2`,
the fiber of `Q_ed_ou .bw n` with `L` total parts and `r` odd upper parts has cardinality
`if edOuExp L r ≤ n / 2 then boundedPartCount L (n / 2 - edOuExp L r) else 0`. -/
private theorem card_Q_ed_ou_fiber {n L r : ℕ} (hL : 1 ≤ L)
    (hrL : r ≤ L) (hpar : r % 2 = n % 2) :
    ((Q_ed_ou .bw n).filter fun p => p.parts.card = L ∧ (partsOfParity .odd p).card = r).card =
      if edOuExp L r ≤ n / 2 then boundedPartCount L (n / 2 - edOuExp L r) else 0 := by
  set m := n / 2
  set t := r / 2
  set W := ∑ j : Fin L, (j.1 + 1) * edOuGmin L r j
  have hW_eq : W = if r = L then L else (L - r) * (L + r + 1) / 2 := sum_edOuGmin hL hrL
  have hE_eq : edOuExp L r = W + t := by
    unfold edOuExp
    rw [hW_eq]
  have h2m : 2 * m + n % 2 = n := by omega
  have h2t : 2 * t + n % 2 = r := by omega
  -- Helper extracting the halved vector `v` and gap vector `g` from any fiber member.
  have hforward :
      ∀ (p : Nat.Partition n)
        (hp : p ∈ (Q_ed_ou .bw n).filter
          (fun p => p.parts.card = L ∧ (partsOfParity .odd p).card = r)),
        let w := (sortedListEquiv L ⟨p.parts, (Finset.mem_filter.mp hp).2.1⟩).1
        let v : Fin L → ℕ := fun i => w i / 2
        (∀ i : Fin L, (hi : i.1 + 1 < L) → v ⟨i.1 + 1, hi⟩ ≤ v i) ∧
        (∑ i : Fin L, v i) + t = m ∧
        (∀ i : Fin L, 1 ≤ v i) ∧
        (∀ i : Fin L, (hi : i.1 + 1 < L) → r ≤ i.1 → v ⟨i.1 + 1, hi⟩ < v i) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpQ, hcard, hrcard⟩
    have ⟨hodd, heven, hge2, hstrict⟩ := sorted_Q_ed_ou_props hpQ hcard hrcard
    dsimp only
    set w := (sortedListEquiv L ⟨p.parts, hcard⟩).1
    refine ⟨fun i hi => Nat.div_le_div_right ((sortedListEquiv L ⟨p.parts, hcard⟩).2 i hi),
      ?_, fun i => by have := hge2 i; omega, ?_⟩
    · have hsum_w : (∑ i : Fin L, w i) = n :=
        (sortedListEquiv_sum L ⟨p.parts, hcard⟩).trans p.parts_sum
      have hw_split : ∀ i : Fin L, w i = 2 * (w i / 2) + if i.1 < r then 1 else 0 := by
        intro i
        by_cases hi : i.1 < r
        · rcases hodd i hi with ⟨k, hk⟩
          simp [hi, hk]
          omega
        · rcases heven i (by omega) with ⟨k, hk⟩
          simp [hi, hk]
          omega
      have hsum_eq :
          n = 2 * (∑ i : Fin L, w i / 2) + r := by
        calc
          n = ∑ i : Fin L, w i := hsum_w.symm
          _ = ∑ i : Fin L, (2 * (w i / 2) + if i.1 < r then 1 else 0) :=
              Finset.sum_congr rfl fun i _ => hw_split i
          _ = (∑ i : Fin L, 2 * (w i / 2)) + ∑ i : Fin L, (if i.1 < r then 1 else 0) :=
              Finset.sum_add_distrib
          _ = 2 * (∑ i : Fin L, w i / 2) + (Finset.univ.filter (fun i : Fin L => i.1 < r)).card := by
              rw [← Finset.mul_sum, Finset.sum_boole, Nat.cast_id]
          _ = 2 * (∑ i : Fin L, w i / 2) + r := by rw [card_fin_filter_lt hrL]
      omega
    · intro i hi hri
      rcases heven i hri with ⟨k1, hk1⟩
      rcases heven ⟨i.1 + 1, hi⟩ (by dsimp; omega) with ⟨k2, hk2⟩
      have hlt := hstrict i hi hri
      omega
  by_cases hEm : edOuExp L r ≤ m
  · rw [ite_eq_left hEm, ← card_boundedSubtype_eq L (m - edOuExp L r), ← Fintype.card_coe]
    have hWm : W ≤ m - t := by omega
    have hsubEq : m - t - W = m - edOuExp L r := by omega
    let toVec :
        {p // p ∈ (Q_ed_ou .bw n).filter fun p =>
            p.parts.card = L ∧ (partsOfParity .odd p).card = r} →
        {v : Fin L → ℕ //
          (∀ i : Fin L, (hi : i.1 + 1 < L) → v ⟨i.1 + 1, hi⟩ ≤ v i) ∧
          (∑ i : Fin L, v i) = m - t} := fun p =>
      let hcard := (Finset.mem_filter.mp p.2).2.1
      let w := (sortedListEquiv L ⟨p.1.parts, hcard⟩).1
      let hf := hforward p.1 p.2
      ⟨fun i => w i / 2,
        ⟨hf.1, by dsimp only; have hsum_v : (∑ i : Fin L, w i / 2) + t = m := hf.2.1; omega⟩⟩
    let toGapShift :
        {p // p ∈ (Q_ed_ou .bw n).filter fun p =>
            p.parts.card = L ∧ (partsOfParity .odd p).card = r} →
        {g : Fin L → ℕ // (∀ j : Fin L, edOuGmin L r j ≤ g j) ∧
          (∑ j : Fin L, (j.1 + 1) * g j) = m - t} := fun p =>
      let hcard := (Finset.mem_filter.mp p.2).2.1
      let w := (sortedListEquiv L ⟨p.1.parts, hcard⟩).1
      let hf := hforward p.1 p.2
      let g := decVecEquivGapVec L (m - t) (toVec p)
      have hg_min : ∀ j : Fin L, edOuGmin L r j ≤ g.1 j := by
        intro j
        change edOuGmin L r j ≤
          (if h : j.1 + 1 < L then w j / 2 - w ⟨j.1 + 1, h⟩ / 2 else w j / 2)
        unfold edOuGmin
        split_ifs with hj1 hj2 hj3
        · have hlt : w ⟨j.1 + 1, hj2⟩ / 2 < w j / 2 := by
            rcases hj1 with hrj | hlast
            · exact hf.2.2.2 j hj2 hrj
            · omega
          omega
        · exact hf.2.2.1 j
        · exact Nat.zero_le _
        · exact Nat.zero_le _
      ⟨g.1, ⟨hg_min, g.2⟩⟩
    let toPart :
        {p // p ∈ (Q_ed_ou .bw n).filter fun p =>
            p.parts.card = L ∧ (partsOfParity .odd p).card = r} →
        {q : Nat.Partition (m - edOuExp L r) // ∀ x ∈ q.parts, x ≤ L} := fun p =>
      let g' := gapShiftEquiv L (m - t) (edOuGmin L r) hWm (toGapShift p)
      gapVecEquivBoundedPart L (m - edOuExp L r) ⟨g'.1, by rw [← hsubEq]; exact g'.2⟩
    refine Fintype.card_congr (Equiv.ofBijective toPart ⟨?inj, ?surj⟩)
    · intro p₁ p₂ hEq
      have h1 := (gapVecEquivBoundedPart L (m - edOuExp L r)).injective hEq
      have hg'_eq :
          (gapShiftEquiv L (m - t) (edOuGmin L r) hWm (toGapShift p₁)).1 =
          (gapShiftEquiv L (m - t) (edOuGmin L r) hWm (toGapShift p₂)).1 :=
        Subtype.mk.inj h1
      have hshift : toGapShift p₁ = toGapShift p₂ :=
        (gapShiftEquiv L (m - t) (edOuGmin L r) hWm).injective (Subtype.ext hg'_eq)
      have hg_val : (decVecEquivGapVec L (m - t) (toVec p₁)).1 =
          (decVecEquivGapVec L (m - t) (toVec p₂)).1 := by
        have h := congrArg Subtype.val hshift
        exact h
      have hg_eq : decVecEquivGapVec L (m - t) (toVec p₁) =
          decVecEquivGapVec L (m - t) (toVec p₂) :=
        Subtype.ext hg_val
      have hv_eq := congrArg Subtype.val ((decVecEquivGapVec L (m - t)).injective hg_eq)
      rcases Finset.mem_filter.mp p₁.2 with ⟨hp1Q, hcard1, hr1⟩
      rcases Finset.mem_filter.mp p₂.2 with ⟨hp2Q, hcard2, hr2⟩
      have ⟨hodd1, heven1, _, _⟩ := sorted_Q_ed_ou_props hp1Q hcard1 hr1
      have ⟨hodd2, heven2, _, _⟩ := sorted_Q_ed_ou_props hp2Q hcard2 hr2
      have hw_eq :
          sortedListEquiv L ⟨p₁.1.parts, hcard1⟩ = sortedListEquiv L ⟨p₂.1.parts, hcard2⟩ := by
        apply Subtype.ext
        funext i
        have hvi : (sortedListEquiv L ⟨p₁.1.parts, hcard1⟩).1 i / 2 =
            (sortedListEquiv L ⟨p₂.1.parts, hcard2⟩).1 i / 2 := congrFun hv_eq i
        by_cases hi : i.1 < r
        · rcases hodd1 i hi with ⟨k1, hk1⟩
          rcases hodd2 i hi with ⟨k2, hk2⟩
          omega
        · rcases heven1 i (by omega) with ⟨k1, hk1⟩
          rcases heven2 i (by omega) with ⟨k2, hk2⟩
          omega
      have hs_eq := (sortedListEquiv L).injective hw_eq
      exact Subtype.ext (Nat.Partition.ext (congrArg Subtype.val hs_eq))
    · intro q
      let g'0 := (gapVecEquivBoundedPart L (m - edOuExp L r)).symm q
      let g' : {g : Fin L → ℕ // (∑ j : Fin L, (j.1 + 1) * g j) = m - t - W} :=
        ⟨g'0.1, by rw [hsubEq]; exact g'0.2⟩
      let gShift := (gapShiftEquiv L (m - t) (edOuGmin L r) hWm).symm g'
      let g : {g : Fin L → ℕ // (∑ j : Fin L, (j.1 + 1) * g j) = m - t} :=
        ⟨gShift.1, gShift.2.2⟩
      let v := (decVecEquivGapVec L (m - t)).symm g
      have hv_gap : (decVecEquivGapVec L (m - t) v).1 = g.1 :=
        congrArg Subtype.val ((decVecEquivGapVec L (m - t)).apply_symm_apply g)
      have hv_anti : Antitone v.1 := by
        intro i j hij
        have haux : ∀ d (a : ℕ) (ha : a + d < L), v.1 ⟨a + d, ha⟩ ≤ v.1 ⟨a, by omega⟩ := by
          intro d
          induction d with
          | zero => intro a ha; exact le_rfl
          | succ d ih =>
            intro a ha
            exact (v.2.1 ⟨a + d, by omega⟩ ha).trans (ih a (by omega))
        have h1 : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
        have h2 : (⟨i.1, i.2⟩ : Fin L) = i := Fin.ext rfl
        have hres := haux (j.1 - i.1) i.1 (by omega)
        rwa [h1, h2] at hres
      have hv_ge1 : ∀ i : Fin L, 1 ≤ v.1 i := by
        let jlast : Fin L := ⟨L - 1, by omega⟩
        have hlast_g : g.1 jlast = v.1 jlast := by
          have h := congrFun hv_gap jlast
          have hnotlt : ¬ jlast.1 + 1 < L := by dsimp [jlast]; omega
          simpa [decVecEquivGapVec, hnotlt] using h.symm
        have hg_last : 1 ≤ g.1 jlast := by
          have h := gShift.2.1 jlast
          have h1 : jlast.1 + 1 = L := by dsimp [jlast]; omega
          simpa [g, edOuGmin, h1] using h
        intro i
        have hle : v.1 jlast ≤ v.1 i := hv_anti (Fin.le_def.mpr (by dsimp [jlast]; omega))
        omega
      have hv_strict : ∀ i : Fin L, (hi : i.1 + 1 < L) → r ≤ i.1 → v.1 ⟨i.1 + 1, hi⟩ < v.1 i := by
        intro i hi hri
        have hgi : g.1 i = v.1 i - v.1 ⟨i.1 + 1, hi⟩ := by
          have h := congrFun hv_gap i
          simpa [decVecEquivGapVec, hi] using h.symm
        have hg1 : 1 ≤ g.1 i := by
          have h := gShift.2.1 i
          simpa [g, edOuGmin, hri] using h
        omega
      let w : Fin L → ℕ := fun i => if i.1 < r then 2 * v.1 i + 1 else 2 * v.1 i
      have hw_dec : ∀ i : Fin L, (hi : i.1 + 1 < L) → w ⟨i.1 + 1, hi⟩ ≤ w i := by
        intro i hi
        have hvle := v.2.1 i hi
        dsimp only [w]
        split_ifs <;> omega
      let s := (sortedListEquiv L).symm ⟨w, hw_dec⟩
      have hs_sort : (sortedListEquiv L s).1 = w :=
        congrArg Subtype.val ((sortedListEquiv L).apply_symm_apply ⟨w, hw_dec⟩)
      have hs_ge2 : ∀ x ∈ s.1, 2 ≤ x := by
        rw [sortedListEquiv_all_ge_iff, hs_sort]
        intro i
        have := hv_ge1 i
        dsimp only [w]
        split_ifs <;> omega
      have hs_sum : s.1.sum = n := by
        rw [← sortedListEquiv_sum L s, hs_sort]
        have hsplit : ∀ i : Fin L, w i = 2 * v.1 i + if i.1 < r then 1 else 0 := by
          intro i
          dsimp only [w]
          split_ifs <;> omega
        calc
          (∑ i : Fin L, w i)
              = ∑ i : Fin L, (2 * v.1 i + if i.1 < r then 1 else 0) :=
                Finset.sum_congr rfl fun i _ => hsplit i
          _ = (∑ i : Fin L, 2 * v.1 i) + ∑ i : Fin L, (if i.1 < r then 1 else 0) :=
                Finset.sum_add_distrib
          _ = 2 * (∑ i : Fin L, v.1 i) + (Finset.univ.filter (fun i : Fin L => i.1 < r)).card := by
                rw [← Finset.mul_sum, Finset.sum_boole, Nat.cast_id]
          _ = 2 * (m - t) + r := by rw [v.2.2, card_fin_filter_lt hrL]
          _ = n := by omega
      let p : Nat.Partition n :=
        { parts := s.1
          parts_pos := fun hx => lt_of_lt_of_le (by omega) (hs_ge2 _ hx)
          parts_sum := hs_sum }
      have hp_ms : (List.ofFn w : Multiset ℕ) = p.parts := rfl
      have hw_odd_iff : ∀ i : Fin L, Odd (w i) ↔ i.1 < r := by
        intro i
        dsimp only [w]
        split_ifs with hi
        · exact ⟨fun _ => hi, fun _ => ⟨v.1 i, rfl⟩⟩
        · constructor
          · intro ⟨k, hk⟩; omega
          · intro h; exact (hi h).elim
      have hw_even_iff : ∀ i : Fin L, Even (w i) ↔ r ≤ i.1 := by
        intro i
        rw [← Nat.not_odd_iff_even, hw_odd_iff i]
        omega
      have hp_rcard : (partsOfParity .odd p).card = r := by
        rw [partsOfParity_odd_eq, ← hp_ms, ofFn_multiset_card_filter]
        have hfilt :
            Finset.univ.filter (fun i : Fin L => Odd (w i)) =
              Finset.univ.filter (fun i : Fin L => i.1 < r) := by
          ext i
          simp [hw_odd_iff]
        rw [hfilt, card_fin_filter_lt hrL]
      have hp_ev_nodup : (partsOfParity .even p).Nodup := by
        rw [Multiset.nodup_iff_count_le_one]
        intro x
        by_cases hx : Even x
        · rw [partsOfParity_even_eq, Multiset.count_filter_of_pos hx,
            Multiset.count_eq_card_filter_eq, ← hp_ms, ofFn_multiset_card_filter]
          refine Finset.card_le_one.mpr ?_
          intro i₁ hi₁ i₂ hi₂
          have h1 : w i₁ = x := ((Finset.mem_filter.mp hi₁).2).symm
          have h2 : w i₂ = x := ((Finset.mem_filter.mp hi₂).2).symm
          have hr1 : r ≤ i₁.1 := (hw_even_iff i₁).mp (h1 ▸ hx)
          have hr2 : r ≤ i₂.1 := (hw_even_iff i₂).mp (h2 ▸ hx)
          have hw_strict_pair : ∀ a b : Fin L, r ≤ a.1 → a.1 < b.1 → w b < w a := by
            intro a b hra hab
            have ha1 : a.1 + 1 < L := by omega
            have hle : v.1 b ≤ v.1 ⟨a.1 + 1, ha1⟩ :=
              hv_anti (Fin.le_def.mpr (by dsimp; omega))
            have hlt : v.1 ⟨a.1 + 1, ha1⟩ < v.1 a := hv_strict a ha1 hra
            have hrb : r ≤ b.1 := by omega
            dsimp only [w]
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            omega
          rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
          · have := hw_strict_pair i₁ i₂ hr1 hlt; omega
          · exact Fin.ext heq
          · have := hw_strict_pair i₂ i₁ hr2 hgt; omega
        · rw [partsOfParity_even_eq, Multiset.count_filter_of_neg hx]
          exact Nat.zero_le 1
      have hp_sep : ∀ u ∈ partsOfParity .odd p, ∀ l ∈ partsOfParity .even p, l < u := by
        intro u hu l hl
        rcases mem_partsOfParity.mp hu with ⟨hu_mem, hu_odd⟩
        rcases mem_partsOfParity.mp hl with ⟨hl_mem, hl_even⟩
        rcases (sortedListEquiv_mem L s u).mp hu_mem with ⟨i, hi⟩
        rcases (sortedListEquiv_mem L s l).mp hl_mem with ⟨j, hj⟩
        rw [hs_sort] at hi hj
        have hir : i.1 < r := (hw_odd_iff i).mp (hi ▸ hu_odd)
        have hjr : r ≤ j.1 := (hw_even_iff j).mp (hj ▸ hl_even)
        have hv_le : v.1 j ≤ v.1 i := hv_anti (Fin.le_def.mpr (by omega))
        rw [← hi, ← hj]
        dsimp only [w]
        rw [ite_eq_left hir, ite_eq_right (by omega)]
        omega
      have hp_mem :
          p ∈ (Q_ed_ou .bw n).filter fun p =>
            p.parts.card = L ∧ (partsOfParity .odd p).card = r := by
        rw [Finset.mem_filter]
        refine ⟨?_, s.2, hp_rcard⟩
        simp only [Q_ed_ou, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          separatedPred, Parity.flip_even, satisfiesMult_unrestricted, satisfiesMult_distinct,
          forall_const, reduceCtorEq, false_implies, and_true]
        refine ⟨hp_ev_nodup, hp_sep, ?_⟩
        intro h1
        have := hs_ge2 1 h1
        omega
      refine ⟨⟨p, hp_mem⟩, ?_⟩
      dsimp only [toPart]
      have hsort_p : (sortedListEquiv L ⟨p.parts, (Finset.mem_filter.mp hp_mem).2.1⟩).1 = w := by
        have hsEq : (⟨p.parts, (Finset.mem_filter.mp hp_mem).2.1⟩ : {s : Multiset ℕ // s.card = L}) = s :=
          Subtype.ext rfl
        rw [hsEq, hs_sort]
      have hv_rec : toVec ⟨p, hp_mem⟩ = v := by
        apply Subtype.ext
        funext i
        dsimp only [toVec]
        rw [hsort_p]
        dsimp only [w]
        split_ifs <;> omega
      have hg_rec : toGapShift ⟨p, hp_mem⟩ = gShift := by
        apply Subtype.ext
        change (decVecEquivGapVec L (m - t) (toVec ⟨p, hp_mem⟩)).1 = gShift.1
        rw [hv_rec]
        exact hv_gap
      have hg'_rec :
          (gapShiftEquiv L (m - t) (edOuGmin L r) hWm (toGapShift ⟨p, hp_mem⟩)).1 = g'0.1 := by
        rw [hg_rec]
        exact congrArg Subtype.val ((gapShiftEquiv L (m - t) (edOuGmin L r) hWm).apply_symm_apply g')
      conv_rhs => rw [← (gapVecEquivBoundedPart L (m - edOuExp L r)).apply_symm_apply q]
      congr 1
      exact Subtype.ext hg'_rec
  · rw [ite_eq_right hEm]
    suffices hEmp :
        ((Q_ed_ou .bw n).filter fun p => p.parts.card = L ∧ (partsOfParity .odd p).card = r) = ∅ by
      rw [hEmp, Finset.card_empty]
    ext p
    simp only [Finset.notMem_empty, iff_false]
    intro hp
    have hf := hforward p hp
    have hcard := (Finset.mem_filter.mp hp).2.1
    set w := (sortedListEquiv L ⟨p.parts, hcard⟩).1
    let g := decVecEquivGapVec L (m - t)
      ⟨fun i => w i / 2, ⟨hf.1, by dsimp only; have hsum_v : (∑ i : Fin L, w i / 2) + t = m := hf.2.1; omega⟩⟩
    have hg_min : ∀ j : Fin L, edOuGmin L r j ≤ g.1 j := by
      intro j
      change edOuGmin L r j ≤
        (if h : j.1 + 1 < L then w j / 2 - w ⟨j.1 + 1, h⟩ / 2 else w j / 2)
      unfold edOuGmin
      split_ifs with hj1 hj2 hj3
      · have hlt : w ⟨j.1 + 1, hj2⟩ / 2 < w j / 2 := by
          rcases hj1 with hrj | hlast
          · exact hf.2.2.2 j hj2 hrj
          · omega
        omega
      · exact hf.2.2.1 j
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    have hWle : W ≤ m - t := by
      calc
        W = ∑ j : Fin L, (j.1 + 1) * edOuGmin L r j := rfl
        _ ≤ ∑ j : Fin L, (j.1 + 1) * g.1 j :=
            Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hg_min j)
        _ = m - t := g.2
    have htm : t ≤ m := by
      have hsum := hf.2.1
      omega
    omega

/-- Unified exact block decomposition of `q_ed_ou .bw n` for every `n ≥ 1`. -/
private theorem q_ed_ou_bw_eq_sum_block {n : ℕ} (hn : 1 ≤ n) :
    q_ed_ou .bw n = ∑ L ∈ Finset.Icc 1 (n / 2), edOuBlock (n % 2) L (n / 2) := by
  unfold q_ed_ou
  have hmapsL : ∀ p ∈ Q_ed_ou .bw n, p.parts.card ∈ Finset.Icc 1 (n / 2) := fun p hp =>
    Finset.mem_Icc.mpr ⟨(mem_Q_ed_ou_bw_bounds hn hp).1, (mem_Q_ed_ou_bw_bounds hn hp).2.1⟩
  rw [Finset.card_eq_sum_card_fiberwise hmapsL]
  refine Finset.sum_congr rfl fun L hL => ?_
  have hL1 : 1 ≤ L := (Finset.mem_Icc.mp hL).1
  let S := (Q_ed_ou .bw n).filter (fun p => p.parts.card = L)
  have hmapsR :
      ∀ p ∈ S, (partsOfParity .odd p).card ∈
        (Finset.range (L + 1)).filter (fun r => r % 2 = n % 2) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpQ, hcard⟩
    have hb := mem_Q_ed_ou_bw_bounds hn hpQ
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hb.2.2.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmapsR]
  unfold edOuBlock
  refine Finset.sum_congr rfl fun r hr => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hr
  have hfilt :
      S.filter (fun p => (partsOfParity .odd p).card = r) =
        (Q_ed_ou .bw n).filter (fun p => p.parts.card = L ∧ (partsOfParity .odd p).card = r) := by
    ext p
    simp only [S, Finset.mem_filter]
    tauto
  rw [hfilt]
  exact card_Q_ed_ou_fiber hL1 (by omega) hr.2

/-- Exact conjugate decomposition of `q_ed_ou .bw (2 * m)` for all `m ≥ 1`. -/
theorem q_ed_ou_bw_even_eq_sum_bounded (m : ℕ) (hm : 1 ≤ m) :
    q_ed_ou .bw (2 * m) =
      ∑ L ∈ Finset.Icc 1 m,
        ((if Even L ∧ 3 * (L / 2) ≤ m then boundedPartCount L (m - 3 * (L / 2)) else 0) +
         ∑ t ∈ Finset.range ((L + 1) / 2),
           let E := (L - 2 * t) * (L + 2 * t + 1) / 2 + t
           if E ≤ m then boundedPartCount L (m - E) else 0) := by
  have h := q_ed_ou_bw_eq_sum_block (n := 2 * m) (by omega)
  have hdiv : 2 * m / 2 = m := by omega
  have hmod : 2 * m % 2 = 0 := by omega
  rw [hdiv, hmod] at h
  rw [h]
  refine Finset.sum_congr rfl fun L _ => ?_
  unfold edOuBlock
  let I := (Finset.range (L + 1)).filter (fun r => r % 2 = 0)
  let Ilt := (Finset.range L).filter (fun r => r % 2 = 0)
  have hIlt_eq :
      (∑ r ∈ Ilt, if edOuExp L r ≤ m then boundedPartCount L (m - edOuExp L r) else 0) =
        ∑ t ∈ Finset.range ((L + 1) / 2),
          let E := (L - 2 * t) * (L + 2 * t + 1) / 2 + t
          if E ≤ m then boundedPartCount L (m - E) else 0 := by
    symm
    refine Finset.sum_bij (fun t _ => 2 * t) ?hi ?inj ?surj ?eq
    · intro t ht
      have htl : t < (L + 1) / 2 := Finset.mem_range.mp ht
      simp only [Ilt, Finset.mem_filter, Finset.mem_range]
      omega
    · intro t₁ _ t₂ _ hEq
      omega
    · intro r hr
      simp only [Ilt, Finset.mem_filter, Finset.mem_range] at hr
      refine ⟨r / 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro t ht
      have htl : t < (L + 1) / 2 := Finset.mem_range.mp ht
      have hne : 2 * t ≠ L := by omega
      have hE : edOuExp L (2 * t) = (L - 2 * t) * (L + 2 * t + 1) / 2 + t := by
        unfold edOuExp
        rw [ite_eq_right hne]
        omega
      dsimp only
      rw [hE]
  by_cases hEven : Even L
  · have hLmod : L % 2 = 0 := Nat.even_iff.mp hEven
    have hI : I = insert L Ilt := by
      ext r
      simp only [I, Ilt, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      omega
    have hnotmem : L ∉ Ilt := by simp [Ilt]
    have hEL : edOuExp L L = 3 * (L / 2) := by
      unfold edOuExp
      rw [ite_eq_left rfl]
      rcases hEven with ⟨k, rfl⟩
      omega
    rw [show (Finset.range (L + 1)).filter (fun r => r % 2 = 0) = I from rfl, hI,
      Finset.sum_insert hnotmem, hIlt_eq, hEL]
    simp [hEven]
  · have hLmod : L % 2 ≠ 0 := fun h0 => hEven (Nat.even_iff.mpr h0)
    have hI : I = Ilt := by
      ext r
      simp only [I, Ilt, Finset.mem_filter, Finset.mem_range]
      omega
    rw [show (Finset.range (L + 1)).filter (fun r => r % 2 = 0) = I from rfl, hI, hIlt_eq]
    simp [hEven]

/-- Exact conjugate decomposition of `q_ed_ou .bw (2 * m + 1)` for all `m : ℕ`. -/
theorem q_ed_ou_bw_odd_eq_sum_bounded (m : ℕ) :
    q_ed_ou .bw (2 * m + 1) =
      ∑ L ∈ Finset.Icc 1 m,
        ((if Odd L ∧ 3 * ((L - 1) / 2) + 1 ≤ m then
            boundedPartCount L (m - (3 * ((L - 1) / 2) + 1)) else 0) +
         ∑ t ∈ Finset.range (L / 2),
           let E := (L - 2 * t - 1) * (L + 2 * t + 2) / 2 + t
           if E ≤ m then boundedPartCount L (m - E) else 0) := by
  have h := q_ed_ou_bw_eq_sum_block (n := 2 * m + 1) (by omega)
  have hdiv : (2 * m + 1) / 2 = m := by omega
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  rw [hdiv, hmod] at h
  rw [h]
  refine Finset.sum_congr rfl fun L _ => ?_
  unfold edOuBlock
  let I := (Finset.range (L + 1)).filter (fun r => r % 2 = 1)
  let Ilt := (Finset.range L).filter (fun r => r % 2 = 1)
  have hIlt_eq :
      (∑ r ∈ Ilt, if edOuExp L r ≤ m then boundedPartCount L (m - edOuExp L r) else 0) =
        ∑ t ∈ Finset.range (L / 2),
          let E := (L - 2 * t - 1) * (L + 2 * t + 2) / 2 + t
          if E ≤ m then boundedPartCount L (m - E) else 0 := by
    symm
    refine Finset.sum_bij (fun t _ => 2 * t + 1) ?hi ?inj ?surj ?eq
    · intro t ht
      have htl : t < L / 2 := Finset.mem_range.mp ht
      simp only [Ilt, Finset.mem_filter, Finset.mem_range]
      omega
    · intro t₁ _ t₂ _ hEq
      omega
    · intro r hr
      simp only [Ilt, Finset.mem_filter, Finset.mem_range] at hr
      refine ⟨r / 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro t ht
      have htl : t < L / 2 := Finset.mem_range.mp ht
      have hne : 2 * t + 1 ≠ L := by omega
      have hE : edOuExp L (2 * t + 1) = (L - 2 * t - 1) * (L + 2 * t + 2) / 2 + t := by
        unfold edOuExp
        rw [ite_eq_right hne]
        have hsub : L - (2 * t + 1) = L - 2 * t - 1 := by omega
        have hadd : L + (2 * t + 1) + 1 = L + 2 * t + 2 := by omega
        have hdivt : (2 * t + 1) / 2 = t := by omega
        rw [hsub, hadd, hdivt]
      dsimp only
      rw [hE]
  by_cases hOdd : Odd L
  · have hLmod : L % 2 = 1 := Nat.odd_iff.mp hOdd
    have hI : I = insert L Ilt := by
      ext r
      simp only [I, Ilt, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      omega
    have hnotmem : L ∉ Ilt := by simp [Ilt]
    have hEL : edOuExp L L = 3 * ((L - 1) / 2) + 1 := by
      unfold edOuExp
      rw [ite_eq_left rfl]
      rcases hOdd with ⟨k, rfl⟩
      omega
    rw [show (Finset.range (L + 1)).filter (fun r => r % 2 = 1) = I from rfl, hI,
      Finset.sum_insert hnotmem, hIlt_eq, hEL]
    simp [hOdd]
  · have hLmod : L % 2 ≠ 1 := fun h1 => hOdd (Nat.odd_iff.mpr h1)
    have hI : I = Ilt := by
      ext r
      simp only [I, Ilt, Finset.mem_filter, Finset.mem_range]
      omega
    rw [show (Finset.range (L + 1)).filter (fun r => r % 2 = 1) = I from rfl, hI, hIlt_eq]
    simp [hOdd]

/-! ### Section 2: Tail Domination (`L ≥ 10 → M = L + 2`) -/

private theorem shifted_2_le_edOuExp {par L r : ℕ} (hpar : par < 2) (hL : 10 ≤ L)
    (hrL : r ≤ L) (hrpar : r % 2 = par) :
    let j := (L - r) / 2
    (j % 2) * (L + 1) + (j / 2 + 1) * (L + 2) ≤ edOuExp L r := by
  intro j
  set c := (L - r) % 2
  have hc : c = 0 ∨ c = 1 := by omega
  have hLr : L = r + 2 * j + c := by omega
  by_cases hEq : r = L
  · have hj0 : j = 0 := by omega
    unfold edOuExp
    rw [ite_eq_left hEq, hj0]
    omega
  · have hrlt : r < L := by omega
    have hE2 : 2 * edOuExp L r + par = (2 * j + c) * (2 * r + 2 * j + c + 1) + r := by
      unfold edOuExp
      rw [ite_eq_right hEq]
      have h2 : 2 ∣ (L - r) * (L + r + 1) := even_sub_mul_add_succ hrL
      have hsub : L - r = 2 * j + c := by omega
      have hadd : L + r + 1 = 2 * r + 2 * j + c + 1 := by omega
      have hr2 : 2 * (r / 2) + par = r := by omega
      calc
        2 * ((L - r) * (L + r + 1) / 2 + r / 2) + par
            = 2 * ((L - r) * (L + r + 1) / 2) + (2 * (r / 2) + par) := by ring
        _ = (L - r) * (L + r + 1) + r := by rw [Nat.mul_div_cancel' h2, hr2]
        _ = (2 * j + c) * (2 * r + 2 * j + c + 1) + r := by rw [hsub, hadd]
    suffices h2 :
        2 * ((j % 2) * (L + 1) + (j / 2 + 1) * (L + 2)) + par ≤
          (2 * j + c) * (2 * r + 2 * j + c + 1) + r by
      omega
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · have hc1 : c = 1 := by omega
      rw [hj0, hc1] at hLr ⊢
      simp only [Nat.zero_mod, zero_mul, Nat.zero_div, zero_add, one_mul, mul_zero]
      omega
    · have hF_ub :
          2 * ((j % 2) * (L + 1) + (j / 2 + 1) * (L + 2)) ≤ (j + 3) * L + 2 * j + 4 := by
        set q := j / 2
        have hrem : j % 2 = 0 ∨ j % 2 = 1 := by omega
        rcases hrem with h0 | h1
        · have hj2 : j = 2 * q := by omega
          rw [h0, hj2]
          have hle : 2 * q + 2 ≤ 2 * q + 3 := by omega
          have hmul := Nat.mul_le_mul_right L hle
          calc
            2 * (0 * (L + 1) + (q + 1) * (L + 2))
                = (2 * q + 2) * L + 2 * (2 * q) + 4 := by ring
            _ ≤ (2 * q + 3) * L + 2 * (2 * q) + 4 := by omega
        · have hj2 : j = 2 * q + 1 := by omega
          rw [h1, hj2]
          have : 2 * (1 * (L + 1) + (q + 1) * (L + 2)) = (2 * q + 1 + 3) * L + 2 * (2 * q + 1) + 4 := by
            ring
          omega
      refine (Nat.add_le_add_right hF_ub par).trans ?_
      rw [hLr]
      rcases hc with hc0 | hc1
      · rw [hc0] at hLr ⊢
        have hL10 : 10 ≤ r + 2 * j := by omega
        clear_value j
        match j with
        | 0 => omega
        | 1 =>
          have hr_bound : 8 + par ≤ r := by omega
          omega
        | 2 => omega
        | 3 => omega
        | k + 4 =>
          have hgoal :
              ((k + 4) + 3) * (r + 2 * (k + 4) + 0) + 2 * (k + 4) + 4 + par +
                ((3 * k + 10) * r + 2 * k * k + 10 * k + (4 - par)) =
              (2 * (k + 4) + 0) * (2 * r + 2 * (k + 4) + 0 + 1) + r := by
            have hpar4 : par + (4 - par) = 4 := by omega
            calc
              ((k + 4) + 3) * (r + 2 * (k + 4) + 0) + 2 * (k + 4) + 4 + par +
                  ((3 * k + 10) * r + 2 * k * k + 10 * k + (4 - par))
                  = ((k + 4) + 3) * (r + 2 * (k + 4)) + 2 * (k + 4) + 4 +
                      (3 * k + 10) * r + 2 * k * k + 10 * k + (par + (4 - par)) := by ring
              _ = ((k + 4) + 3) * (r + 2 * (k + 4)) + 2 * (k + 4) + 4 +
                    (3 * k + 10) * r + 2 * k * k + 10 * k + 4 := by rw [hpar4]
              _ = (2 * (k + 4) + 0) * (2 * r + 2 * (k + 4) + 0 + 1) + r := by ring
          omega
      · rw [hc1] at hLr ⊢
        have hL10 : 10 ≤ r + 2 * j + 1 := by omega
        clear_value j
        match j with
        | 0 => omega
        | 1 => omega
        | 2 => omega
        | k + 3 =>
          have hgoal :
              ((k + 3) + 3) * (r + 2 * (k + 3) + 1) + 2 * (k + 3) + 4 + par +
                ((3 * k + 9) * r + 2 * k * k + 9 * k + (4 - par)) =
              (2 * (k + 3) + 1) * (2 * r + 2 * (k + 3) + 1 + 1) + r := by
            have hpar4 : par + (4 - par) = 4 := by omega
            calc
              ((k + 3) + 3) * (r + 2 * (k + 3) + 1) + 2 * (k + 3) + 4 + par +
                  ((3 * k + 9) * r + 2 * k * k + 9 * k + (4 - par))
                  = ((k + 3) + 3) * (r + 2 * (k + 3) + 1) + 2 * (k + 3) + 4 +
                      (3 * k + 9) * r + 2 * k * k + 9 * k + (par + (4 - par)) := by ring
              _ = ((k + 3) + 3) * (r + 2 * (k + 3) + 1) + 2 * (k + 3) + 4 +
                    (3 * k + 9) * r + 2 * k * k + 9 * k + 4 := by rw [hpar4]
              _ = (2 * (k + 3) + 1) * (2 * r + 2 * (k + 3) + 1 + 1) + r := by ring
          omega

private theorem edOuBlock_le_shifted_2 {par L m : ℕ} (hpar : par < 2) (hL : 10 ≤ L) :
    edOuBlock par L m ≤ if L + 2 ≤ m then boundedPartCount (L + 2) (m - (L + 2)) else 0 := by
  unfold edOuBlock
  refine sum_bounded_le_shifted_2 (by omega : 1 ≤ L)
    ((Finset.range (L + 1)).filter (fun r => r % 2 = par))
    (edOuExp L)
    (fun r => ((L - r) / 2 % 2, (L - r) / 2 / 2 + 1))
    ?hinj ?hb ?hle
  · intro r₁ hr₁ r₂ hr₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    dsimp only at h1 h2
    omega
  · intro r _
    dsimp only
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    exact shifted_2_le_edOuExp hpar hL (by omega) hr.2

private theorem sum_tail_edOuBlock_le {par : ℕ} (hpar : par < 2) (m : ℕ) :
    (∑ L ∈ Finset.Icc 10 m, edOuBlock par L m) ≤
      ∑ M ∈ Finset.Icc 12 m, boundedPartCount M (m - M) := by
  calc
    (∑ L ∈ Finset.Icc 10 m, edOuBlock par L m)
        ≤ ∑ L ∈ Finset.Icc 10 m,
            if L + 2 ≤ m then boundedPartCount (L + 2) (m - (L + 2)) else 0 :=
          Finset.sum_le_sum fun L hL => edOuBlock_le_shifted_2 hpar (Finset.mem_Icc.mp hL).1
    _ = ∑ L ∈ (Finset.Icc 10 m).filter (fun L => L + 2 ≤ m),
          boundedPartCount (L + 2) (m - (L + 2)) := by
          rw [Finset.sum_filter]
    _ = ∑ M ∈ Finset.Icc 12 m, boundedPartCount M (m - M) := by
          refine Finset.sum_bij (fun L _ => L + 2) ?hi ?inj ?surj ?eq
          · intro L hL
            simp only [Finset.mem_filter, Finset.mem_Icc] at hL ⊢
            omega
          · intro L₁ _ L₂ _ h
            omega
          · intro M hM
            simp only [Finset.mem_Icc] at hM
            refine ⟨M - 2, ?_, by omega⟩
            simp only [Finset.mem_filter, Finset.mem_Icc]
            omega
          · intro L _
            rfl

/-! ### Section 3: Finite Head Bound (`L ≤ 9` vs `boundedPartCount 11 m`) -/

/-- Finite head sum over `L ∈ Finset.Icc 1 9`. -/
def edOuHead (par m : ℕ) : ℕ :=
  ∑ L ∈ Finset.Icc 1 9, edOuBlock par L m

private theorem sum_edOuBlock_le_head_add_tail (par m : ℕ) :
    (∑ L ∈ Finset.Icc 1 m, edOuBlock par L m) ≤
      edOuHead par m + ∑ L ∈ Finset.Icc 10 m, edOuBlock par L m := by
  by_cases hm : m ≤ 9
  · have hIcc : Finset.Icc 10 m = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.sum_empty, add_zero]
    exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hm)
  · have hdisj : Disjoint (Finset.Icc 1 9) (Finset.Icc 10 m) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    have hunion : Finset.Icc 1 9 ∪ Finset.Icc 10 m = Finset.Icc 1 m := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    rw [← hunion, Finset.sum_union hdisj]
    exact le_rfl

private theorem edOuHead_le_29_mul_bounded9 {par : ℕ} (hpar : par < 2) (m : ℕ) :
    edOuHead par m ≤ 29 * boundedPartCount 9 m := by
  unfold edOuHead
  have hterm : ∀ L ∈ Finset.Icc 1 9,
      edOuBlock par L m ≤
        ((Finset.range (L + 1)).filter (fun r => r % 2 = par)).card * boundedPartCount 9 m := by
    intro L hL
    rcases Finset.mem_Icc.mp hL with ⟨hL1, hL9⟩
    unfold edOuBlock
    calc
      (∑ r ∈ (Finset.range (L + 1)).filter (fun r => r % 2 = par),
          if edOuExp L r ≤ m then boundedPartCount L (m - edOuExp L r) else 0)
          ≤ ∑ _r ∈ (Finset.range (L + 1)).filter (fun r => r % 2 = par),
              boundedPartCount 9 m := by
            refine Finset.sum_le_sum fun r _ => ?_
            split_ifs
            · exact (boundedPartCount_mono_K hL9 _).trans
                (boundedPartCount_mono_n (by omega) (Nat.sub_le _ _))
            · exact Nat.zero_le _
      _ = ((Finset.range (L + 1)).filter (fun r => r % 2 = par)).card * boundedPartCount 9 m := by
            rw [Finset.sum_const, smul_eq_mul]
  have hcount :
      (∑ L ∈ Finset.Icc 1 9, ((Finset.range (L + 1)).filter (fun r => r % 2 = par)).card) ≤ 29 := by
    have hp : par = 0 ∨ par = 1 := by omega
    rcases hp with rfl | rfl <;> decide
  calc
    (∑ L ∈ Finset.Icc 1 9, edOuBlock par L m)
        ≤ ∑ L ∈ Finset.Icc 1 9,
            ((Finset.range (L + 1)).filter (fun r => r % 2 = par)).card * boundedPartCount 9 m :=
          Finset.sum_le_sum hterm
    _ = (∑ L ∈ Finset.Icc 1 9,
          ((Finset.range (L + 1)).filter (fun r => r % 2 = par)).card) * boundedPartCount 9 m := by
          rw [Finset.sum_mul]
    _ ≤ 29 * boundedPartCount 9 m := Nat.mul_le_mul_right _ hcount

private theorem mul29_bounded9_le_bounded11 {m : ℕ} (hm : 690 ≤ m) :
    29 * boundedPartCount 9 m ≤ boundedPartCount 11 m := by
  set C9 := (8 : ℕ).factorial * (9 : ℕ).factorial
  set C11 := (10 : ℕ).factorial * (11 : ℕ).factorial
  have hub : C9 * boundedPartCount 9 m ≤ (m + 45) ^ 8 := by
    simpa [C9] using boundedPartCount_telescoping_ub (K := 9) (by omega) m
  have hlb : m ^ 10 ≤ C11 * boundedPartCount 11 m := by
    simpa [C11] using boundedPartCount_telescoping_lb (K := 11) (by omega) m
  have hfact : C11 = 9900 * C9 := by
    have h10 : (10 : ℕ).factorial = 90 * (8 : ℕ).factorial := by
      rw [Nat.factorial_succ 9, Nat.factorial_succ 8]
      ring
    have h11 : (11 : ℕ).factorial = 110 * (9 : ℕ).factorial := by
      rw [Nat.factorial_succ 10, Nat.factorial_succ 9]
      ring
    dsimp only [C11, C9]
    rw [h10, h11]
    ring
  have hconst : 29 * 9900 * 735 ^ 8 ≤ 690 ^ 10 := by decide
  have hlin : 690 * (m + 45) ≤ 735 * m := by omega
  have hpow8 : 690 ^ 8 * (m + 45) ^ 8 ≤ 735 ^ 8 * m ^ 8 := by
    calc
      690 ^ 8 * (m + 45) ^ 8 = (690 * (m + 45)) ^ 8 := by ring
      _ ≤ (735 * m) ^ 8 := Nat.pow_le_pow_left hlin 8
      _ = 735 ^ 8 * m ^ 8 := by ring
  have hm2 : 690 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
  have hmain :
      690 ^ 8 * (C11 * (29 * boundedPartCount 9 m)) ≤
        690 ^ 8 * (C11 * boundedPartCount 11 m) := by
    calc
      690 ^ 8 * (C11 * (29 * boundedPartCount 9 m))
          = 29 * 9900 * (690 ^ 8 * (C9 * boundedPartCount 9 m)) := by
            rw [hfact]
            ring
      _ ≤ 29 * 9900 * (690 ^ 8 * (m + 45) ^ 8) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hub)
      _ ≤ 29 * 9900 * (735 ^ 8 * m ^ 8) := Nat.mul_le_mul_left _ hpow8
      _ = (29 * 9900 * 735 ^ 8) * m ^ 8 := by ring
      _ ≤ 690 ^ 10 * m ^ 8 := Nat.mul_le_mul_right _ hconst
      _ = 690 ^ 8 * (690 ^ 2 * m ^ 8) := by ring
      _ ≤ 690 ^ 8 * (m ^ 2 * m ^ 8) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm2)
      _ = 690 ^ 8 * m ^ 10 := by ring
      _ ≤ 690 ^ 8 * (C11 * boundedPartCount 11 m) :=
            Nat.mul_le_mul_left _ hlb
  have h690_pos : 0 < 690 ^ 8 := Nat.pow_pos (by omega)
  have hC11_pos : 0 < C11 := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have h1 := Nat.le_of_mul_le_mul_left hmain h690_pos
  exact Nat.le_of_mul_le_mul_left h1 hC11_pos

/-! #### Fast `O(N)` Kernel-Reducible DP Verification for `m ≤ 689` -/

private theorem range'_succ_eq_append (s K : ℕ) :
    List.range' s (K + 1) = List.range' s K ++ [s + K] := by
  induction K generalizing s with
  | zero => simp [List.range']
  | succ K ih =>
    conv_lhs => rw [List.range']
    conv_rhs => rw [List.range', List.cons_append]
    rw [ih (s + 1)]
    have hEq : s + 1 + K = s + (K + 1) := by omega
    rw [hEq]

private theorem dpBoundedList_zero (N : ℕ) :
    dpBoundedList 0 N = dpInitList N := rfl

private theorem dpBoundedList_succ (K N : ℕ) :
    dpBoundedList (K + 1) N = dpAddPartList (K + 1) (dpBoundedList K N) := by
  unfold dpBoundedList dpPartsList
  rw [range'_succ_eq_append 1 K, List.foldl_append]
  have h1 : 1 + K = K + 1 := by omega
  rw [h1]
  rfl

private theorem dpBoundedList_length (K N : ℕ) :
    (dpBoundedList K N).length = N + 1 := by
  unfold dpBoundedList
  refine dpPartsList_length List.nodup_range' (fun a ha => ?_) N
  rw [List.mem_range'] at ha
  omega

/-- Elementwise addition truncated to the length of the second list `acc`. -/
private def listAddTrunc : List ℕ → List ℕ → List ℕ
  | _, [] => []
  | [], acc => acc
  | x :: xs, a :: acc => (x + a) :: listAddTrunc xs acc

/-- Add `src` shifted right by `E` positions into `acc`, preserving `acc.length`. -/
private def addShifted : ℕ → List ℕ → List ℕ → List ℕ
  | 0, src, acc => listAddTrunc src acc
  | _ + 1, _, [] => []
  | E + 1, src, a :: acc => a :: addShifted E src acc

/-- Elementwise `≤` check on two lists of equal length. -/
private def listLe : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => decide (x ≤ y) && listLe xs ys
  | _, _ => false

/-- Exponent list for `(par, L)`. -/
private def edOuExpsForL (par L : ℕ) : List ℕ :=
  ((List.range (L + 1)).filter (fun r => decide (r % 2 = par))).map (edOuExp L)

/-- Accumulate all shifted terms of block `(par, L)` into `acc` in `O(acc.length)`. -/
private def addBlockDP (par L : ℕ) (src acc : List ℕ) : List ℕ :=
  (edOuExpsForL par L).foldl (fun a E => addShifted E src a) acc

/-- Single-pass `O(N)` check that `edOuHead 0 m ≤ boundedPartCount 11 m` and
`edOuHead 1 m ≤ boundedPartCount 11 m` for all `m ≤ N`. -/
private def checkHeadBoth (N : ℕ) : Bool :=
  let t0 := dpInitList N
  let t1 := dpAddPartList 1 t0
  let t2 := dpAddPartList 2 t1
  let t3 := dpAddPartList 3 t2
  let t4 := dpAddPartList 4 t3
  let t5 := dpAddPartList 5 t4
  let t6 := dpAddPartList 6 t5
  let t7 := dpAddPartList 7 t6
  let t8 := dpAddPartList 8 t7
  let t9 := dpAddPartList 9 t8
  let t10 := dpAddPartList 10 t9
  let t11 := dpAddPartList 11 t10
  let z := List.replicate (N + 1) 0
  let h0 := addBlockDP 0 9 t9 <| addBlockDP 0 8 t8 <| addBlockDP 0 7 t7 <|
            addBlockDP 0 6 t6 <| addBlockDP 0 5 t5 <| addBlockDP 0 4 t4 <|
            addBlockDP 0 3 t3 <| addBlockDP 0 2 t2 <| addBlockDP 0 1 t1 z
  let h1 := addBlockDP 1 9 t9 <| addBlockDP 1 8 t8 <| addBlockDP 1 7 t7 <|
            addBlockDP 1 6 t6 <| addBlockDP 1 5 t5 <| addBlockDP 1 4 t4 <|
            addBlockDP 1 3 t3 <| addBlockDP 1 2 t2 <| addBlockDP 1 1 t1 z
  listLe h0 t11 && listLe h1 t11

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

private theorem addShifted_length (E : ℕ) (src acc : List ℕ) :
    (addShifted E src acc).length = acc.length := by
  induction E generalizing acc with
  | zero => exact listAddTrunc_length src acc
  | succ E ih =>
    cases acc with
    | nil => simp [addShifted]
    | cons a acc => simp [addShifted, ih]

private theorem addShifted_getElem! (E : ℕ) (src acc : List ℕ) (m : ℕ)
    (hm : m < acc.length) (hsrc : acc.length ≤ src.length) :
    (addShifted E src acc)[m]! = acc[m]! + if E ≤ m then src[m - E]! else 0 := by
  induction E generalizing acc m with
  | zero =>
    simpa [addShifted] using listAddTrunc_getElem! src acc m hm hsrc
  | succ E ih =>
    cases acc with
    | nil => simp at hm
    | cons a acc =>
      cases m with
      | zero =>
        simp [addShifted]
      | succ m =>
        simp only [addShifted, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ]
        have h := ih acc m (by simp at hm; omega) (by simp at hsrc; omega)
        have hsub : m + 1 - (E + 1) = m - E := by omega
        have hle : (E + 1 ≤ m + 1) ↔ (E ≤ m) := by omega
        simpa [List.getElem!_eq_getElem?_getD, hsub, hle] using h

private theorem foldl_addShifted_length (es : List ℕ) (src acc : List ℕ) :
    (es.foldl (fun a E => addShifted E src a) acc).length = acc.length := by
  induction es generalizing acc with
  | nil => rfl
  | cons E es ih =>
    simp only [List.foldl_cons, ih, addShifted_length]

private theorem foldl_addShifted_getElem! (es : List ℕ) (src acc : List ℕ) (m : ℕ)
    (hm : m < acc.length) (hsrc : acc.length ≤ src.length) :
    (es.foldl (fun a E => addShifted E src a) acc)[m]! =
      acc[m]! + (es.map (fun E => if E ≤ m then src[m - E]! else 0)).sum := by
  induction es generalizing acc with
  | nil => simp
  | cons E es ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hlen : (addShifted E src acc).length = acc.length := addShifted_length E src acc
    rw [ih (addShifted E src acc) (by omega) (by omega), addShifted_getElem! E src acc m hm hsrc]
    omega

private theorem list_sum_map_eq_finset_sum {α : Type*} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (f : α → ℕ) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa [List.mem_toFinset] using hl.1), ih hl.2]

private theorem addBlockDP_getElem! (par L N : ℕ) (acc : List ℕ)
    (hacc : acc.length = N + 1) {m : ℕ} (hm : m ≤ N) :
    (addBlockDP par L (dpBoundedList L N) acc)[m]! = acc[m]! + edOuBlock par L m := by
  unfold addBlockDP edOuExpsForL
  have hlen_src : (dpBoundedList L N).length = N + 1 := dpBoundedList_length L N
  rw [foldl_addShifted_getElem! _ _ _ m (by omega) (by omega), List.map_map]
  congr 1
  have hnodup : ((List.range (L + 1)).filter (fun r => decide (r % 2 = par))).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [list_sum_map_eq_finset_sum _ hnodup]
  have htoFinset :
      ((List.range (L + 1)).filter (fun r => decide (r % 2 = par))).toFinset =
        (Finset.range (L + 1)).filter (fun r => r % 2 = par) := by
    ext r
    simp [List.mem_toFinset, List.mem_range]
  rw [htoFinset]
  unfold edOuBlock
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp only [Function.comp_def]
  split_ifs with hE
  · exact dpBoundedList_getElem_eq_boundedPartCount L (by omega)
  · rfl

private theorem listLe_getElem! {xs ys : List ℕ} (h : listLe xs ys = true) :
    xs.length = ys.length ∧ ∀ m < xs.length, xs[m]! ≤ ys[m]! := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons _ _ => simp [listLe] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [listLe] at h
    | cons y ys =>
      simp only [listLe, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases ih h.2 with ⟨hlen, hget⟩
      refine ⟨by simp [hlen], ?_⟩
      intro m hm
      cases m with
      | zero => simpa using h.1
      | succ m =>
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ]
        simpa [List.getElem!_eq_getElem?_getD] using hget m (by simp at hm; omega)

private theorem checkHeadBoth_689 : checkHeadBoth 689 = true := by
  decide +kernel

private theorem edOuHead_le_bounded11_of_check {N par m : ℕ}
    (hchk : checkHeadBoth N = true) (hpar : par < 2) (hm : m ≤ N) :
    edOuHead par m ≤ boundedPartCount 11 m := by
  unfold checkHeadBoth at hchk
  simp only [← dpBoundedList_zero, ← dpBoundedList_succ, Bool.and_eq_true] at hchk
  have hlen_block : ∀ p L a, a.length = N + 1 →
      (addBlockDP p L (dpBoundedList L N) a).length = N + 1 := by
    intro p L a ha
    unfold addBlockDP
    rw [foldl_addShifted_length, ha]
  have hz_len : (List.replicate (N + 1) 0).length = N + 1 := List.length_replicate
  have hz_get : (List.replicate (N + 1) 0)[m]! = 0 := by
    have hlt : m < (List.replicate (N + 1) 0).length := by rw [hz_len]; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_replicate]
  have hIcc9 : Finset.Icc 1 9 = {1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  have hhead_eq : ∀ p,
      edOuHead p m =
        edOuBlock p 1 m + edOuBlock p 2 m + edOuBlock p 3 m + edOuBlock p 4 m +
        edOuBlock p 5 m + edOuBlock p 6 m + edOuBlock p 7 m + edOuBlock p 8 m +
        edOuBlock p 9 m := by
    intro p
    unfold edOuHead
    rw [hIcc9]
    simp [Finset.sum_insert, Finset.sum_singleton]
    omega
  have hchain : ∀ p,
      let z := List.replicate (N + 1) 0
      let h := addBlockDP p 9 (dpBoundedList 9 N) <| addBlockDP p 8 (dpBoundedList 8 N) <|
               addBlockDP p 7 (dpBoundedList 7 N) <| addBlockDP p 6 (dpBoundedList 6 N) <|
               addBlockDP p 5 (dpBoundedList 5 N) <| addBlockDP p 4 (dpBoundedList 4 N) <|
               addBlockDP p 3 (dpBoundedList 3 N) <| addBlockDP p 2 (dpBoundedList 2 N) <|
               addBlockDP p 1 (dpBoundedList 1 N) z
      h.length = N + 1 ∧ h[m]! = edOuHead p m := by
    intro p
    let z := List.replicate (N + 1) 0
    let a1 := addBlockDP p 1 (dpBoundedList 1 N) z
    let a2 := addBlockDP p 2 (dpBoundedList 2 N) a1
    let a3 := addBlockDP p 3 (dpBoundedList 3 N) a2
    let a4 := addBlockDP p 4 (dpBoundedList 4 N) a3
    let a5 := addBlockDP p 5 (dpBoundedList 5 N) a4
    let a6 := addBlockDP p 6 (dpBoundedList 6 N) a5
    let a7 := addBlockDP p 7 (dpBoundedList 7 N) a6
    let a8 := addBlockDP p 8 (dpBoundedList 8 N) a7
    let a9 := addBlockDP p 9 (dpBoundedList 9 N) a8
    have h1 : a1.length = N + 1 := hlen_block p 1 z hz_len
    have h2 : a2.length = N + 1 := hlen_block p 2 a1 h1
    have h3 : a3.length = N + 1 := hlen_block p 3 a2 h2
    have h4 : a4.length = N + 1 := hlen_block p 4 a3 h3
    have h5 : a5.length = N + 1 := hlen_block p 5 a4 h4
    have h6 : a6.length = N + 1 := hlen_block p 6 a5 h5
    have h7 : a7.length = N + 1 := hlen_block p 7 a6 h6
    have h8 : a8.length = N + 1 := hlen_block p 8 a7 h7
    have h9 : a9.length = N + 1 := hlen_block p 9 a8 h8
    refine ⟨h9, ?_⟩
    change a9[m]! = edOuHead p m
    rw [show a9 = addBlockDP p 9 (dpBoundedList 9 N) a8 from rfl, addBlockDP_getElem! p 9 N a8 h8 hm,
        show a8 = addBlockDP p 8 (dpBoundedList 8 N) a7 from rfl, addBlockDP_getElem! p 8 N a7 h7 hm,
        show a7 = addBlockDP p 7 (dpBoundedList 7 N) a6 from rfl, addBlockDP_getElem! p 7 N a6 h6 hm,
        show a6 = addBlockDP p 6 (dpBoundedList 6 N) a5 from rfl, addBlockDP_getElem! p 6 N a5 h5 hm,
        show a5 = addBlockDP p 5 (dpBoundedList 5 N) a4 from rfl, addBlockDP_getElem! p 5 N a4 h4 hm,
        show a4 = addBlockDP p 4 (dpBoundedList 4 N) a3 from rfl, addBlockDP_getElem! p 4 N a3 h3 hm,
        show a3 = addBlockDP p 3 (dpBoundedList 3 N) a2 from rfl, addBlockDP_getElem! p 3 N a2 h2 hm,
        show a2 = addBlockDP p 2 (dpBoundedList 2 N) a1 from rfl, addBlockDP_getElem! p 2 N a1 h1 hm,
        show a1 = addBlockDP p 1 (dpBoundedList 1 N) z from rfl, addBlockDP_getElem! p 1 N z hz_len hm,
        hz_get, hhead_eq p]
    omega
  have hp : par = 0 ∨ par = 1 := by omega
  rcases hp with rfl | rfl
  · have ⟨hlen9, hget9⟩ := hchain 0
    have hle := (listLe_getElem! hchk.1).2 m (by rw [hlen9]; omega)
    rw [hget9, dpBoundedList_getElem_eq_boundedPartCount 11 hm] at hle
    exact hle
  · have ⟨hlen9, hget9⟩ := hchain 1
    have hle := (listLe_getElem! hchk.2).2 m (by rw [hlen9]; omega)
    rw [hget9, dpBoundedList_getElem_eq_boundedPartCount 11 hm] at hle
    exact hle

private theorem edOuHead_le_bounded11_of_le_689 {par m : ℕ} (hpar : par < 2) (hm : m ≤ 689) :
    edOuHead par m ≤ boundedPartCount 11 m :=
  edOuHead_le_bounded11_of_check checkHeadBoth_689 hpar hm

private theorem edOuHead_le_bounded11 {par : ℕ} (hpar : par < 2) (m : ℕ) :
    edOuHead par m ≤ boundedPartCount 11 m := by
  by_cases hm : m ≤ 689
  · exact edOuHead_le_bounded11_of_le_689 hpar hm
  · exact (edOuHead_le_29_mul_bounded9 hpar m).trans (mul29_bounded9_le_bounded11 (by omega))

/-! ### Section 4: Master Bound and Conjecture 10.1 (first part) -/

/-- Unified master bound: `q_ed_ou .bw n ≤ partCount (n / 2)` for every `n ≥ 1`. -/
theorem q_ed_ou_bw_le_partCount_half {n : ℕ} (hn : 1 ≤ n) :
    q_ed_ou .bw n ≤ partCount (n / 2) := by
  rw [q_ed_ou_bw_eq_sum_block hn, partCount_eq_bounded_add_tail 11 (n / 2)]
  have hpar : n % 2 < 2 := Nat.mod_lt n (by decide)
  calc
    (∑ L ∈ Finset.Icc 1 (n / 2), edOuBlock (n % 2) L (n / 2))
        ≤ edOuHead (n % 2) (n / 2) +
            ∑ L ∈ Finset.Icc 10 (n / 2), edOuBlock (n % 2) L (n / 2) :=
          sum_edOuBlock_le_head_add_tail (n % 2) (n / 2)
    _ ≤ boundedPartCount 11 (n / 2) +
          ∑ M ∈ Finset.Icc 12 (n / 2), boundedPartCount M (n / 2 - M) :=
          Nat.add_le_add (edOuHead_le_bounded11 hpar (n / 2))
            (sum_tail_edOuBlock_le hpar (n / 2))

/-- Even specialization of the master bound: `q_ed_ou .bw (2 * m) ≤ partCount m` for `m ≥ 1`. -/
theorem q_ed_ou_bw_even_le_partCount (m : ℕ) (hm : 1 ≤ m) :
    q_ed_ou .bw (2 * m) ≤ partCount m := by
  have h := q_ed_ou_bw_le_partCount_half (n := 2 * m) (by omega)
  have hdiv : 2 * m / 2 = m := by omega
  rwa [hdiv] at h

/-- Odd specialization of the master bound: `q_ed_ou .bw (2 * m + 1) ≤ partCount m` for all `m`. -/
theorem q_ed_ou_bw_odd_le_partCount (m : ℕ) :
    q_ed_ou .bw (2 * m + 1) ≤ partCount m := by
  have h := q_ed_ou_bw_le_partCount_half (n := 2 * m + 1) (by omega)
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rwa [hdiv] at h

/-- **Conjecture 10.1 (first part)** of Alanazi–Kalita–Mahanta–Saikia (`arXiv:2611.38934v1`):
under the Ballantine–Welch convention, `q_ed_ou .bw (2 * m) < q_od_eu .bw (2 * m)` for every
`m ≥ 4` (i.e., every even integer `n > 6`). -/
theorem conjecture_parity_even_bw {m : ℕ} (hm : 4 ≤ m) :
    q_ed_ou .bw (2 * m) < q_od_eu .bw (2 * m) := by
  have hle := q_ed_ou_bw_even_le_partCount m (by omega)
  have hge := q_od_eu_bw_ge_partCount_succ hm
  omega

/-- Sharp boundary of Conjecture 10.1 (first part) at `n = 6`:
`q_od_eu .bw 6 = q_ed_ou .bw 6` (`= 3`). -/
theorem conjecture_parity_even_bw_sharp_6 :
    q_od_eu .bw 6 = q_ed_ou .bw 6 := by
  have h_andrews6 : q_od_eu .andrews 6 = 0 := by
    unfold q_od_eu
    suffices hEmp : Q_od_eu .andrews 6 = ∅ by rw [hEmp, Finset.card_empty]
    ext p
    simp only [Finset.notMem_empty, iff_false]
    intro hp
    have hpar := card_partsOfParity_odd_mod_two p
    simp only [Q_od_eu, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      separatedPred, Parity.flip_odd, satisfiesMult_unrestricted, satisfiesMult_distinct,
      forall_const, reduceCtorEq, false_and, not_false_eq_true, ne_eq] at hp
    rcases hp with ⟨hL_nodup, _, hno1, hL_ne⟩
    set L := partsOfParity .odd p
    have hL_card_pos : 1 ≤ L.card :=
      Nat.one_le_iff_ne_zero.mpr fun h => hL_ne (Multiset.card_eq_zero.mp h)
    have hL_card_ge2 : 2 ≤ L.card := by omega
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hL_ne
    have hcons : a ::ₘ L.erase a = L := Multiset.cons_erase ha
    have herase_ne : L.erase a ≠ 0 := by
      intro h0
      have hc := congrArg Multiset.card hcons
      rw [h0, Multiset.card_cons, Multiset.card_zero] at hc
      omega
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero herase_ne
    have hab : a ≠ b := by
      rw [← hcons, Multiset.nodup_cons] at hL_nodup
      intro hEq
      exact hL_nodup.1 (hEq ▸ hb)
    have hb_mem : b ∈ L := Multiset.mem_of_mem_erase hb
    have ha_props := mem_partsOfParity.mp ha
    have hb_props := mem_partsOfParity.mp hb_mem
    have ha_pos := p.parts_pos ha_props.1
    have hb_pos := p.parts_pos hb_props.1
    have ha_ne1 : a ≠ 1 := fun h => hno1 (h ▸ ha_props.1)
    have hb_ne1 : b ≠ 1 := fun h => hno1 (h ▸ hb_props.1)
    rcases ha_props.2 with ⟨ka, hka⟩
    rcases hb_props.2 with ⟨kb, hkb⟩
    have hb_le : b ≤ (L.erase a).sum := Multiset.le_sum_of_mem hb
    have hL_sum : L.sum = a + (L.erase a).sum := by
      conv_lhs => rw [← hcons]
      rw [Multiset.sum_cons]
    have hL_le6 : L.sum ≤ 6 := by
      have hs := partsOfParity_sum_add_flip .odd p
      dsimp only [L]
      omega
    omega
  have hp3 : partCount 3 = 3 := by
    rw [← boundedPartCount_eq_partCount (le_refl 3),
      ← dpBoundedList_getElem_eq_boundedPartCount 3 (le_refl 3)]
    decide
  have h_od6 : q_od_eu .bw 6 = 3 := by
    have h := q_od_eu_bw_eq_andrews_add_even (m := 3) (by omega)
    simpa [h_andrews6, hp3] using h
  have h_ed6 : q_ed_ou .bw 6 = 3 := by
    have h := q_ed_ou_bw_eq_sum_block (n := 6) (by omega)
    have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
    have hF1 : (Finset.range 2).filter (fun r => r % 2 = 0) = {0} := by decide
    have hF2 : (Finset.range 3).filter (fun r => r % 2 = 0) = {0, 2} := by decide
    have hF3 : (Finset.range 4).filter (fun r => r % 2 = 0) = {0, 2} := by decide
    have h12 : boundedPartCount 1 2 = 1 := by
      rw [← dpBoundedList_getElem_eq_boundedPartCount 1 (N := 2) le_rfl]; decide
    have h20 : boundedPartCount 2 0 = 1 := by
      rw [← dpBoundedList_getElem_eq_boundedPartCount 2 (N := 0) le_rfl]; decide
    have hb1 : edOuBlock 0 1 3 = 1 := by
      unfold edOuBlock
      rw [hF1, Finset.sum_singleton]
      have hE : edOuExp 1 0 = 1 := by decide
      rw [hE]
      simpa using h12
    have hb2 : edOuBlock 0 2 3 = 2 := by
      unfold edOuBlock
      rw [hF2, Finset.sum_pair (by decide)]
      have hE0 : edOuExp 2 0 = 3 := by decide
      have hE2 : edOuExp 2 2 = 3 := by decide
      rw [hE0, hE2]
      simpa using congrArg (fun x => x + x) h20
    have hb3 : edOuBlock 0 3 3 = 0 := by
      unfold edOuBlock
      rw [hF3, Finset.sum_pair (by decide)]
      have hE0 : edOuExp 3 0 = 6 := by decide
      have hE2 : edOuExp 3 2 = 4 := by decide
      rw [hE0, hE2]
      decide
    rw [h]
    change (∑ L ∈ Finset.Icc 1 3, edOuBlock 0 L 3) = 3
    rw [hIcc3, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hb1, hb2, hb3]
    rfl
  rw [h_od6, h_ed6]

end TruthMines.Results.ParitySeparatedPartitions
