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

/-!
# Odd Convention (A) Parity-Separated Partition Inequality (Conjecture 10.1, second part)

Proves Conjecture 10.1 (second part) of Alanazi–Kalita–Mahanta–Saikia (`arXiv:2611.38934v1`):
in Convention (A) (Andrews' convention),
* `q_od_eu .andrews (2 * m + 1) < q_ed_ou .andrews (2 * m + 1)` for all `m ≥ 8`
  (i.e. all odd `n > 15`), and
* the sharp boundary failure `q_ed_ou .andrews 15 < q_od_eu .andrews 15`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ParitySeparatedPartitions

open scoped BigOperators

/-! ### Section 1: Sorted Parity Vectors and Section 8 Injection `φ` -/

private theorem even_sum_of_forall_even {s : Multiset ℕ} (h : ∀ x ∈ s, Even x) :
    Even s.sum := by
  induction s using Multiset.induction_on with
  | empty => exact Even.zero
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact (h a (Multiset.mem_cons_self a s)).add
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

private theorem sum_mod_two_eq_card_mod_two_of_forall_odd {s : Multiset ℕ}
    (h : ∀ x ∈ s, Odd x) : s.sum % 2 = s.card % 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have ha : a % 2 = 1 := Nat.odd_iff.mp (h a (Multiset.mem_cons_self a s))
    have ih' := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    omega

private theorem odd_card_partsOfParity_odd {m : ℕ} (p : Nat.Partition (2 * m + 1)) :
    Odd (partsOfParity .odd p).card := by
  have hsum := partsOfParity_sum_add_flip .even p
  simp only [Parity.flip_even] at hsum
  have heven : Even (partsOfParity .even p).sum :=
    even_sum_of_forall_even fun x hx => (mem_partsOfParity.mp hx).2
  have hmod : (partsOfParity .odd p).sum % 2 = (partsOfParity .odd p).card % 2 :=
    sum_mod_two_eq_card_mod_two_of_forall_odd fun x hx => (mem_partsOfParity.mp hx).2
  rcases heven with ⟨r, hr⟩
  rw [Nat.odd_iff]
  omega

/-- Sorted descending vector of the even parts of `p`. -/
private def evenVec {n : ℕ} (p : Nat.Partition n) : Fin (partsOfParity .even p).card → ℕ :=
  (sortedListEquiv _ ⟨partsOfParity .even p, rfl⟩).1

/-- Sorted descending vector of the odd parts of `p`. -/
def oddVec {n : ℕ} (p : Nat.Partition n) : Fin (partsOfParity .odd p).card → ℕ :=
  (sortedListEquiv _ ⟨partsOfParity .odd p, rfl⟩).1

private theorem evenVec_mem {n : ℕ} (p : Nat.Partition n) (i : Fin (partsOfParity .even p).card) :
    evenVec p i ∈ partsOfParity .even p :=
  (sortedListEquiv_mem _ ⟨partsOfParity .even p, rfl⟩ (evenVec p i)).mpr ⟨i, rfl⟩

private theorem oddVec_mem {n : ℕ} (p : Nat.Partition n) (j : Fin (partsOfParity .odd p).card) :
    oddVec p j ∈ partsOfParity .odd p :=
  (sortedListEquiv_mem _ ⟨partsOfParity .odd p, rfl⟩ (oddVec p j)).mpr ⟨j, rfl⟩

private theorem evenVec_even {n : ℕ} (p : Nat.Partition n) (i : Fin (partsOfParity .even p).card) :
    Even (evenVec p i) :=
  (mem_partsOfParity.mp (evenVec_mem p i)).2

private theorem oddVec_odd {n : ℕ} (p : Nat.Partition n) (j : Fin (partsOfParity .odd p).card) :
    Odd (oddVec p j) :=
  (mem_partsOfParity.mp (oddVec_mem p j)).2

private theorem evenVec_pos {n : ℕ} (p : Nat.Partition n) (i : Fin (partsOfParity .even p).card) :
    2 ≤ evenVec p i := by
  have hpos := p.parts_pos (mem_partsOfParity.mp (evenVec_mem p i)).1
  rcases evenVec_even p i with ⟨r, hr⟩
  omega

private theorem evenVec_dec {n : ℕ} (p : Nat.Partition n) (i : Fin (partsOfParity .even p).card)
    (hi : i.1 + 1 < (partsOfParity .even p).card) :
    evenVec p ⟨i.1 + 1, hi⟩ ≤ evenVec p i :=
  (sortedListEquiv _ ⟨partsOfParity .even p, rfl⟩).2 i hi

private theorem oddVec_dec {n : ℕ} (p : Nat.Partition n) (j : Fin (partsOfParity .odd p).card)
    (hj : j.1 + 1 < (partsOfParity .odd p).card) :
    oddVec p ⟨j.1 + 1, hj⟩ ≤ oddVec p j :=
  (sortedListEquiv _ ⟨partsOfParity .odd p, rfl⟩).2 j hj

private theorem evenVec_sum_add_oddVec_sum {n : ℕ} (p : Nat.Partition n) :
    (∑ i, evenVec p i) + (∑ j, oddVec p j) = n := by
  unfold evenVec oddVec
  rw [sortedListEquiv_sum _ ⟨partsOfParity .even p, rfl⟩,
    sortedListEquiv_sum _ ⟨partsOfParity .odd p, rfl⟩]
  have hs := partsOfParity_sum_add_flip .even p
  simpa only [Parity.flip_even] using hs

private theorem q_od_eu_oddVec_ge_3 {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Q_od_eu .andrews n) (j : Fin (partsOfParity .odd p).card) :
    3 ≤ oddVec p j := by
  simp only [Q_od_eu, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    separatedPred, Parity.flip_odd, satisfiesMult_unrestricted, satisfiesMult_distinct,
    forall_const, reduceCtorEq, false_and, not_false_eq_true, ne_eq] at hp
  have hmem := (mem_partsOfParity.mp (oddVec_mem p j)).1
  have hpos := p.parts_pos hmem
  have hne1 : oddVec p j ≠ 1 := fun h => hp.2.2.1 (by simpa [h] using hmem)
  rcases oddVec_odd p j with ⟨r, hr⟩
  omega

private theorem q_od_eu_oddVec_lt_evenVec {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Q_od_eu .andrews n) (i : Fin (partsOfParity .even p).card)
    (j : Fin (partsOfParity .odd p).card) :
    oddVec p j < evenVec p i := by
  simp only [Q_od_eu, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    separatedPred, Parity.flip_odd, satisfiesMult_unrestricted, satisfiesMult_distinct,
    forall_const, reduceCtorEq, false_and, not_false_eq_true, ne_eq] at hp
  exact hp.2.1 (evenVec p i) (evenVec_mem p i) (oddVec p j) (oddVec_mem p j)

private theorem q_od_eu_evenVec_ge_4 {m : ℕ} {p : Nat.Partition (2 * m + 1)}
    (hp : p ∈ Q_od_eu .andrews (2 * m + 1)) (i : Fin (partsOfParity .even p).card) :
    4 ≤ evenVec p i := by
  have hk_pos : 0 < (partsOfParity .odd p).card := by
    rcases odd_card_partsOfParity_odd p with ⟨r, hr⟩; omega
  have hlt := q_od_eu_oddVec_lt_evenVec hp i ⟨0, hk_pos⟩
  have h3 := q_od_eu_oddVec_ge_3 hp ⟨0, hk_pos⟩
  rcases evenVec_even p i with ⟨r, hr⟩
  omega

private theorem q_od_eu_oddVec_sdec {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Q_od_eu .andrews n) (j : Fin (partsOfParity .odd p).card)
    (hj : j.1 + 1 < (partsOfParity .odd p).card) :
    oddVec p ⟨j.1 + 1, hj⟩ < oddVec p j := by
  simp only [Q_od_eu, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    separatedPred, Parity.flip_odd, satisfiesMult_unrestricted, satisfiesMult_distinct,
    forall_const, reduceCtorEq, false_and, not_false_eq_true, ne_eq] at hp
  exact (sortedListEquiv_nodup_iff _ ⟨partsOfParity .odd p, rfl⟩).mp hp.1 j hj

private theorem strictAnti_of_step {L : ℕ} {v : Fin L → ℕ}
    (hv : ∀ i : Fin L, (hi : i.1 + 1 < L) → v ⟨i.1 + 1, hi⟩ < v i) : StrictAnti v := by
  intro a b hab
  have haux : ∀ d (x : ℕ) (hx : x + (d + 1) < L), v ⟨x + (d + 1), hx⟩ < v ⟨x, by omega⟩ := by
    intro d
    induction d with
    | zero => intro x hx; exact hv ⟨x, by omega⟩ hx
    | succ d ih =>
      intro x hx
      exact (hv ⟨x + (d + 1), by omega⟩ hx).trans (ih x (by omega))
  have h1 : (⟨a.1 + (b.1 - a.1 - 1 + 1), by omega⟩ : Fin L) = b := Fin.ext (by dsimp; omega)
  have h2 : (⟨a.1, a.2⟩ : Fin L) = a := Fin.ext rfl
  have hres := haux (b.1 - a.1 - 1) a.1 (by omega)
  rwa [h1, h2] at hres

/-- Leftover subset of `Q_od_eu .andrews (2 * m + 1)` not mapped by `φ`:
partitions with exactly `1` odd part and an even number of even parts. -/
def leftoverOdd (m : ℕ) : Finset (Nat.Partition (2 * m + 1)) :=
  (Q_od_eu .andrews (2 * m + 1)).filter fun p =>
    (partsOfParity .odd p).card = 1 ∧ Even (partsOfParity .even p).card

/-- Predicate stating that a partition has at least `3` odd parts and a middle tie
`o_{u} = o_{u + 1}` (0-indexed, `u = s / 2`) in descending sorted order of its odd parts. -/
def hasMidTie {n : ℕ} (p : Nat.Partition n) : Prop :=
  if h : 3 ≤ (partsOfParity .odd p).card then
    let s := (partsOfParity .odd p).card
    oddVec p ⟨s / 2, by omega⟩ = oddVec p ⟨s / 2 + 1, by omega⟩
  else False

instance {n : ℕ} (p : Nat.Partition n) : Decidable (hasMidTie p) := by
  unfold hasMidTie
  infer_instance

/-- Unused target subset `unusedU1 m ⊆ Q_ed_ou .andrews (2 * m + 1)`:
partitions with exactly `1` even part and `2 * u + 1 ≥ 3` odd parts with middle tie
`o_u = o_{u + 1}`. -/
def unusedU1 (m : ℕ) : Finset (Nat.Partition (2 * m + 1)) :=
  (Q_ed_ou .andrews (2 * m + 1)).filter fun q =>
    (partsOfParity .even q).card = 1 ∧ hasMidTie q

/-- Helper: build a `Nat.Partition n` from an odd vector `o` and an even vector `e`. -/
private def mkParityPartition {n s t : ℕ} (o : Fin s → ℕ) (e : Fin t → ℕ)
    (ho_pos : ∀ i, 0 < o i) (he_pos : ∀ j, 0 < e j)
    (hsum : (∑ i : Fin s, o i) + (∑ j : Fin t, e j) = n) : Nat.Partition n where
  parts := (List.ofFn o : Multiset ℕ) + (List.ofFn e : Multiset ℕ)
  parts_pos := by
    intro x hx
    rcases Multiset.mem_add.mp hx with h1 | h2
    · rcases List.mem_ofFn.mp (Multiset.mem_coe.mp h1) with ⟨i, rfl⟩
      exact ho_pos i
    · rcases List.mem_ofFn.mp (Multiset.mem_coe.mp h2) with ⟨j, rfl⟩
      exact he_pos j
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_coe, Multiset.sum_coe, List.sum_ofFn, List.sum_ofFn]
    exact hsum

private theorem partsOfParity_odd_mkParityPartition {n s t : ℕ} (o : Fin s → ℕ) (e : Fin t → ℕ)
    (ho_pos : ∀ i, 0 < o i) (he_pos : ∀ j, 0 < e j)
    (hsum : (∑ i : Fin s, o i) + (∑ j : Fin t, e j) = n)
    (ho_odd : ∀ i, Odd (o i)) (he_even : ∀ j, Even (e j)) :
    partsOfParity .odd (mkParityPartition o e ho_pos he_pos hsum) = (List.ofFn o : Multiset ℕ) := by
  unfold partsOfParity mkParityPartition
  dsimp only
  rw [Multiset.filter_add]
  have h1 : (List.ofFn o : Multiset ℕ).filter (fun k => Parity.odd.matches k) =
      (List.ofFn o : Multiset ℕ) := by
    refine Multiset.filter_eq_self.mpr fun x hx => ?_
    rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hx) with ⟨i, rfl⟩
    exact ho_odd i
  have h2 : (List.ofFn e : Multiset ℕ).filter (fun k => Parity.odd.matches k) = 0 := by
    refine Multiset.filter_eq_nil.mpr fun x hx => ?_
    rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hx) with ⟨j, rfl⟩
    exact Nat.not_odd_iff_even.mpr (he_even j)
  rw [h1, h2, add_zero]

private theorem partsOfParity_even_mkParityPartition {n s t : ℕ} (o : Fin s → ℕ) (e : Fin t → ℕ)
    (ho_pos : ∀ i, 0 < o i) (he_pos : ∀ j, 0 < e j)
    (hsum : (∑ i : Fin s, o i) + (∑ j : Fin t, e j) = n)
    (ho_odd : ∀ i, Odd (o i)) (he_even : ∀ j, Even (e j)) :
    partsOfParity .even (mkParityPartition o e ho_pos he_pos hsum) = (List.ofFn e : Multiset ℕ) := by
  unfold partsOfParity mkParityPartition
  dsimp only
  rw [Multiset.filter_add]
  have h1 : (List.ofFn o : Multiset ℕ).filter (fun k => Parity.even.matches k) = 0 := by
    refine Multiset.filter_eq_nil.mpr fun x hx => ?_
    rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hx) with ⟨i, rfl⟩
    exact Nat.not_even_iff_odd.mpr (ho_odd i)
  have h2 : (List.ofFn e : Multiset ℕ).filter (fun k => Parity.even.matches k) =
      (List.ofFn e : Multiset ℕ) := by
    refine Multiset.filter_eq_self.mpr fun x hx => ?_
    rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hx) with ⟨j, rfl⟩
    exact he_even j
  rw [h1, h2, zero_add]

private theorem mkParityPartition_mem_Q_ed_ou {n s t : ℕ} (o : Fin s → ℕ) (e : Fin t → ℕ)
    (ho_pos : ∀ i, 0 < o i) (he_pos : ∀ j, 0 < e j)
    (hsum : (∑ i : Fin s, o i) + (∑ j : Fin t, e j) = n)
    (ho_odd : ∀ i, Odd (o i)) (he_even : ∀ j, Even (e j))
    (ht : 1 ≤ t)
    (he_sdec : ∀ j : Fin t, (hj : j.1 + 1 < t) → e ⟨j.1 + 1, hj⟩ < e j)
    (hsep : ∀ i j, e j < o i)
    (he_ge2 : ∀ j, 2 ≤ e j) :
    mkParityPartition o e ho_pos he_pos hsum ∈ Q_ed_ou .andrews n := by
  have hU := partsOfParity_odd_mkParityPartition o e ho_pos he_pos hsum ho_odd he_even
  have hL := partsOfParity_even_mkParityPartition o e ho_pos he_pos hsum ho_odd he_even
  simp only [Q_ed_ou, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    separatedPred, Parity.flip_even, satisfiesMult_unrestricted, satisfiesMult_distinct,
    forall_const, reduceCtorEq, and_false, not_false_eq_true, ne_eq, hU, hL]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Multiset.coe_nodup.mpr (List.nodup_ofFn.mpr (strictAnti_of_step he_sdec).injective)
  · intro u hu l hl
    rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hu) with ⟨i, rfl⟩
    rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hl) with ⟨j, rfl⟩
    exact hsep i j
  · intro h1
    simp only [mkParityPartition, Multiset.mem_add, Multiset.mem_coe, List.mem_ofFn] at h1
    rcases h1 with ⟨i, hi⟩ | ⟨j, hj⟩
    · have h0 := hsep i ⟨0, by omega⟩
      have h2 := he_ge2 ⟨0, by omega⟩
      omega
    · have h2 := he_ge2 j
      omega
  · intro h0
    have hc := congrArg Multiset.card h0
    simp at hc
    omega

private theorem sortedListEquiv_ofFn_eq {L : ℕ} (v : Fin L → ℕ)
    (hv : ∀ i : Fin L, (hi : i.1 + 1 < L) → v ⟨i.1 + 1, hi⟩ ≤ v i)
    (hc : (List.ofFn v : Multiset ℕ).card = L) :
    (sortedListEquiv L ⟨(List.ofFn v : Multiset ℕ), hc⟩).1 = v := by
  exact congrArg Subtype.val ((sortedListEquiv L).right_inv ⟨v, hv⟩)

private theorem ofFn_eq_imp_eq {L : ℕ} {v₁ v₂ : Fin L → ℕ}
    (hv₁ : ∀ i : Fin L, (hi : i.1 + 1 < L) → v₁ ⟨i.1 + 1, hi⟩ ≤ v₁ i)
    (hv₂ : ∀ i : Fin L, (hi : i.1 + 1 < L) → v₂ ⟨i.1 + 1, hi⟩ ≤ v₂ i)
    (h : (List.ofFn v₁ : Multiset ℕ) = (List.ofFn v₂ : Multiset ℕ)) : v₁ = v₂ := by
  have h1 := sortedListEquiv_ofFn_eq v₁ hv₁ (by simp)
  have h2 := sortedListEquiv_ofFn_eq v₂ hv₂ (by simp)
  have hsub : (⟨(List.ofFn v₁ : Multiset ℕ), by simp⟩ : {s : Multiset ℕ // s.card = L}) =
      ⟨(List.ofFn v₂ : Multiset ℕ), by simp⟩ := Subtype.ext h
  rw [← h1, ← h2, hsub]

/-- Auxiliary `±1` sum identity for a prefix of length `c ≤ L`. -/
private theorem sum_pm_one {L c : ℕ} (hc : c ≤ L) (f : Fin L → ℕ) (hf : ∀ i, 1 ≤ f i) :
    (∑ i : Fin L, if i.1 < c then f i + 1 else f i - 1) + (L - c) =
      (∑ i : Fin L, f i) + c := by
  have hcard_lt : (Finset.univ.filter fun i : Fin L => i.1 < c).card = c := by
    calc
      (Finset.univ.filter fun i : Fin L => i.1 < c).card = (Finset.range c).card := by
        refine Finset.card_bij (fun i _ => i.1) ?hi ?inj ?surj
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro k hk
          have hkc := Finset.mem_range.mp hk
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkc⟩, rfl⟩
      _ = c := Finset.card_range c
  have hcard_ge : (Finset.univ.filter fun i : Fin L => ¬ i.1 < c).card = L - c := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L)))
      (p := fun i => i.1 < c)
    rw [hcard_lt, Finset.card_univ, Fintype.card_fin] at hadd
    omega
  rw [Finset.sum_ite]
  have h1 :
      (∑ i ∈ Finset.univ.filter (fun i : Fin L => i.1 < c), (f i + 1)) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin L => i.1 < c), f i) + c := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hcard_lt]
  have h2 :
      (∑ i ∈ Finset.univ.filter (fun i : Fin L => ¬ i.1 < c), (f i - 1)) + (L - c) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin L => ¬ i.1 < c), f i := by
    rw [← hcard_ge]
    conv_lhs =>
      arg 2
      rw [← mul_one (Finset.univ.filter (fun i : Fin L => ¬ i.1 < c)).card, ← smul_eq_mul,
        ← Finset.sum_const]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hf i)
  have htot := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin L)))
    (p := fun i => i.1 < c) (f := f)
  omega

/-- Auxiliary vector conversion `C(e; o)` (odd output parts). -/
private def convertCOdd (ℓ k : ℕ) (e : Fin ℓ → ℕ) (i : Fin ℓ) : ℕ :=
  if ℓ ≤ k then e i + 1
  else if i.1 < (ℓ + k) / 2 then e i + 1 else e i - 1

/-- Auxiliary vector conversion `C(e; o)` (even output parts). -/
private def convertCEven (ℓ k : ℕ) (o : Fin k → ℕ) (j : Fin k) : ℕ :=
  if ℓ ≤ k then if j.1 < (k - ℓ) / 2 then o j + 1 else o j - 1
  else o j - 1

private theorem convertCOdd_dec {ℓ k : ℕ} {e : Fin ℓ → ℕ}
    (he : ∀ i : Fin ℓ, (hi : i.1 + 1 < ℓ) → e ⟨i.1 + 1, hi⟩ ≤ e i) :
    ∀ i : Fin ℓ, (hi : i.1 + 1 < ℓ) →
      convertCOdd ℓ k e ⟨i.1 + 1, hi⟩ ≤ convertCOdd ℓ k e i := by
  intro i hi
  have hle := he i hi
  unfold convertCOdd
  dsimp only
  split_ifs <;> omega

private theorem convertCEven_sdec {ℓ k : ℕ} {o : Fin k → ℕ}
    (ho : ∀ j : Fin k, (hj : j.1 + 1 < k) → o ⟨j.1 + 1, hj⟩ < o j)
    (ho3 : ∀ j, 3 ≤ o j) :
    ∀ j : Fin k, (hj : j.1 + 1 < k) →
      convertCEven ℓ k o ⟨j.1 + 1, hj⟩ < convertCEven ℓ k o j := by
  intro j hj
  have hlt := ho j hj
  have hge := ho3 ⟨j.1 + 1, hj⟩
  unfold convertCEven
  dsimp only
  split_ifs <;> omega

private theorem convertCOdd_odd {ℓ k : ℕ} {e : Fin ℓ → ℕ}
    (he_even : ∀ i, Even (e i)) (he_pos : ∀ i, 1 ≤ e i) (i : Fin ℓ) :
    Odd (convertCOdd ℓ k e i) := by
  rcases he_even i with ⟨r, hr⟩
  have hpos := he_pos i
  unfold convertCOdd
  split_ifs
  · exact ⟨r, by omega⟩
  · exact ⟨r, by omega⟩
  · exact ⟨r - 1, by omega⟩

private theorem convertCEven_even {ℓ k : ℕ} {o : Fin k → ℕ}
    (ho_odd : ∀ j, Odd (o j)) (j : Fin k) :
    Even (convertCEven ℓ k o j) := by
  rcases ho_odd j with ⟨r, hr⟩
  unfold convertCEven
  split_ifs
  · exact ⟨r + 1, by omega⟩
  · exact ⟨r, by omega⟩
  · exact ⟨r, by omega⟩

private theorem convertCEven_ge_2 {ℓ k : ℕ} {o : Fin k → ℕ}
    (ho3 : ∀ j, 3 ≤ o j) (j : Fin k) :
    2 ≤ convertCEven ℓ k o j := by
  have h := ho3 j
  unfold convertCEven
  split_ifs <;> omega

private theorem convertCOdd_pos {ℓ k : ℕ} {e : Fin ℓ → ℕ}
    (he2 : ∀ i, 2 ≤ e i) (i : Fin ℓ) :
    0 < convertCOdd ℓ k e i := by
  have h := he2 i
  unfold convertCOdd
  split_ifs <;> omega

private theorem convertC_sep {ℓ k : ℕ} {e : Fin ℓ → ℕ} {o : Fin k → ℕ}
    (he_even : ∀ i, Even (e i)) (ho_odd : ∀ j, Odd (o j))
    (hsep : ∀ i j, o j < e i) (i : Fin ℓ) (j : Fin k) :
    convertCEven ℓ k o j < convertCOdd ℓ k e i := by
  rcases he_even i with ⟨re, hre⟩
  rcases ho_odd j with ⟨ro, hro⟩
  have hlt := hsep i j
  unfold convertCEven convertCOdd
  split_ifs <;> omega

private theorem convertC_sum {ℓ k : ℕ} {e : Fin ℓ → ℕ} {o : Fin k → ℕ}
    (hpar : ℓ % 2 = k % 2) (he1 : ∀ i, 1 ≤ e i) (ho1 : ∀ j, 1 ≤ o j) :
    (∑ i : Fin ℓ, convertCOdd ℓ k e i) + (∑ j : Fin k, convertCEven ℓ k o j) =
      (∑ i : Fin ℓ, e i) + (∑ j : Fin k, o j) := by
  by_cases hlk : ℓ ≤ k
  · have hE : (∑ i : Fin ℓ, convertCOdd ℓ k e i) = (∑ i : Fin ℓ, e i) + ℓ := by
      simp only [convertCOdd, ite_eq_left hlk, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hO : (∑ j : Fin k, convertCEven ℓ k o j) + (k - (k - ℓ) / 2) =
        (∑ j : Fin k, o j) + (k - ℓ) / 2 := by
      simp only [convertCEven, ite_eq_left hlk]
      exact sum_pm_one (by omega) o ho1
    omega
  · have hE : (∑ i : Fin ℓ, convertCOdd ℓ k e i) + (ℓ - (ℓ + k) / 2) =
        (∑ i : Fin ℓ, e i) + (ℓ + k) / 2 := by
      simp only [convertCOdd, ite_eq_right hlk]
      exact sum_pm_one (by omega) e he1
    have hO : (∑ j : Fin k, convertCEven ℓ k o j) + k = ∑ j : Fin k, o j := by
      simp only [convertCEven, ite_eq_right hlk]
      have h := sum_pm_one (c := 0) (Nat.zero_le k) o ho1
      simpa using h
    omega

private theorem convertCOdd_inj {ℓ k : ℕ} {e₁ e₂ : Fin ℓ → ℕ}
    (h1 : ∀ i, 1 ≤ e₁ i) (h2 : ∀ i, 1 ≤ e₂ i)
    (heq : convertCOdd ℓ k e₁ = convertCOdd ℓ k e₂) : e₁ = e₂ := by
  funext i
  have hi := congrFun heq i
  have h1i := h1 i
  have h2i := h2 i
  unfold convertCOdd at hi
  split_ifs at hi <;> omega

private theorem convertCEven_inj {ℓ k : ℕ} {o₁ o₂ : Fin k → ℕ}
    (h1 : ∀ j, 1 ≤ o₁ j) (h2 : ∀ j, 1 ≤ o₂ j)
    (heq : convertCEven ℓ k o₁ = convertCEven ℓ k o₂) : o₁ = o₂ := by
  funext j
  have hj := congrFun heq j
  have h1j := h1 j
  have h2j := h2 j
  unfold convertCEven at hj
  split_ifs at hj <;> omega

private theorem convertCOdd_no_mid_tie {ℓ : ℕ} {e : Fin ℓ → ℕ}
    (hℓ3 : 3 ≤ ℓ) (hℓodd : Odd ℓ)
    (he : ∀ i : Fin ℓ, (hi : i.1 + 1 < ℓ) → e ⟨i.1 + 1, hi⟩ ≤ e i) :
    convertCOdd ℓ 1 e ⟨ℓ / 2, by omega⟩ ≠ convertCOdd ℓ 1 e ⟨ℓ / 2 + 1, by omega⟩ := by
  have hstep : e ⟨ℓ / 2 + 1, by omega⟩ ≤ e ⟨ℓ / 2, by omega⟩ :=
    he ⟨ℓ / 2, by omega⟩ (by dsimp; omega)
  have hmod : ℓ % 2 = 1 := Nat.odd_iff.mp hℓodd
  have hnotle : ¬ ℓ ≤ 1 := by omega
  have hlt1 : ℓ / 2 < (ℓ + 1) / 2 := by omega
  have hnotlt2 : ¬ ℓ / 2 + 1 < (ℓ + 1) / 2 := by omega
  simp only [convertCOdd, ite_eq_right hnotle, ite_eq_left hlt1, ite_eq_right hnotlt2]
  omega

/-- Helper: peel off index `0` from a `Fin k` sum (`1 ≤ k`). -/
private theorem sum_fin_split_zero {k : ℕ} (hk : 1 ≤ k) (f : Fin k → ℕ) :
    (∑ j : Fin k, f j) = f ⟨0, by omega⟩ + ∑ j : Fin (k - 1), f ⟨j.1 + 1, by omega⟩ := by
  have hkEq : k - 1 + 1 = k := by omega
  have hL : (∑ j : Fin (k - 1 + 1), f ⟨j.1, by omega⟩) = ∑ j : Fin k, f j :=
    Fintype.sum_equiv (finCongr hkEq) _ _ fun _ => rfl
  rw [← hL, Fin.sum_univ_succ]
  rfl

/-- Case (a) image (`ℓ = 0`, `k ≥ 3` odd): `(o_0 + k - 1, o_1 - 1, ..., o_{k-1} - 1)`. -/
private def phiCaseA {m : ℕ} (p : Nat.Partition (2 * m + 1))
    (hp : p ∈ Q_od_eu .andrews (2 * m + 1))
    (hℓ0 : (partsOfParity .even p).card = 0)
    (hk3 : 3 ≤ (partsOfParity .odd p).card) : Nat.Partition (2 * m + 1) :=
  mkParityPartition
    (fun _ : Fin 1 => oddVec p ⟨0, by omega⟩ + ((partsOfParity .odd p).card - 1))
    (fun j : Fin ((partsOfParity .odd p).card - 1) => oddVec p ⟨j.1 + 1, by omega⟩ - 1)
    (fun _ => by have := q_od_eu_oddVec_ge_3 hp ⟨0, by omega⟩; omega)
    (fun j => by have := q_od_eu_oddVec_ge_3 hp ⟨j.1 + 1, by omega⟩; omega)
    (by
      have hsum := evenVec_sum_add_oddVec_sum p
      have h0 : (∑ i : Fin (partsOfParity .even p).card, evenVec p i) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        exact (Nat.not_lt_zero i.1 (hℓ0 ▸ i.2)).elim
      have hsplit := sum_fin_split_zero (by omega : 1 ≤ (partsOfParity .odd p).card) (oddVec p)
      have hsub :
          (∑ j : Fin ((partsOfParity .odd p).card - 1), (oddVec p ⟨j.1 + 1, by omega⟩ - 1)) +
            ((partsOfParity .odd p).card - 1) =
          ∑ j : Fin ((partsOfParity .odd p).card - 1), oddVec p ⟨j.1 + 1, by omega⟩ := by
        have h := sum_pm_one (L := (partsOfParity .odd p).card - 1) (c := 0) (Nat.zero_le _)
          (fun j => oddVec p ⟨j.1 + 1, by omega⟩)
          (fun j => by have := q_od_eu_oddVec_ge_3 hp ⟨j.1 + 1, by omega⟩; omega)
        simpa using h
      rw [Fin.sum_univ_one]
      omega)

/-- Case (b) image (`Odd ℓ`, `Odd k`): `C(e; o)`. -/
private def phiCaseB {m : ℕ} (p : Nat.Partition (2 * m + 1))
    (hp : p ∈ Q_od_eu .andrews (2 * m + 1))
    (hℓodd : Odd (partsOfParity .even p).card) : Nat.Partition (2 * m + 1) :=
  mkParityPartition
    (convertCOdd (partsOfParity .even p).card (partsOfParity .odd p).card (evenVec p))
    (convertCEven (partsOfParity .even p).card (partsOfParity .odd p).card (oddVec p))
    (fun i => convertCOdd_pos (fun x => by have := q_od_eu_evenVec_ge_4 hp x; omega) i)
    (fun j => by
      have h := convertCEven_ge_2 (ℓ := (partsOfParity .even p).card)
        (q_od_eu_oddVec_ge_3 hp) j
      omega)
    (by
      have hpar : (partsOfParity .even p).card % 2 = (partsOfParity .odd p).card % 2 := by
        rw [Nat.odd_iff.mp hℓodd, Nat.odd_iff.mp (odd_card_partsOfParity_odd p)]
      rw [convertC_sum hpar
        (fun i => by have := q_od_eu_evenVec_ge_4 hp i; omega)
        (fun j => by have := q_od_eu_oddVec_ge_3 hp j; omega)]
      exact evenVec_sum_add_oddVec_sum p)

/-- Case (c) image (`Even ℓ`, `2 ≤ ℓ`, `3 ≤ k` odd): `o_0 ∪ C(e; o_1, ..., o_{k-1})`. -/
private def phiCaseC {m : ℕ} (p : Nat.Partition (2 * m + 1))
    (hp : p ∈ Q_od_eu .andrews (2 * m + 1))
    (hℓeven : Even (partsOfParity .even p).card)
    (_hℓ2 : 2 ≤ (partsOfParity .even p).card)
    (hk3 : 3 ≤ (partsOfParity .odd p).card) : Nat.Partition (2 * m + 1) :=
  mkParityPartition
    (fun i : Fin ((partsOfParity .even p).card + 1) =>
      if h : i.1 < (partsOfParity .even p).card then
        convertCOdd (partsOfParity .even p).card ((partsOfParity .odd p).card - 1) (evenVec p) ⟨i.1, h⟩
      else oddVec p ⟨0, by omega⟩)
    (convertCEven (partsOfParity .even p).card ((partsOfParity .odd p).card - 1)
      (fun j : Fin ((partsOfParity .odd p).card - 1) => oddVec p ⟨j.1 + 1, by omega⟩))
    (fun i => by
      split_ifs with h
      · exact convertCOdd_pos (fun x => by have := q_od_eu_evenVec_ge_4 hp x; omega) ⟨i.1, h⟩
      · have := q_od_eu_oddVec_ge_3 hp ⟨0, by omega⟩; omega)
    (fun j => by
      have := convertCEven_ge_2 (ℓ := (partsOfParity .even p).card)
        (o := fun x : Fin ((partsOfParity .odd p).card - 1) => oddVec p ⟨x.1 + 1, by omega⟩)
        (fun x => q_od_eu_oddVec_ge_3 hp ⟨x.1 + 1, by omega⟩) j
      omega)
    (by
      have hpar : (partsOfParity .even p).card % 2 = ((partsOfParity .odd p).card - 1) % 2 := by
        have h1 : (partsOfParity .even p).card % 2 = 0 := Nat.even_iff.mp hℓeven
        have h2 : (partsOfParity .odd p).card % 2 = 1 := Nat.odd_iff.mp (odd_card_partsOfParity_odd p)
        omega
      have hsum_o' :
          (∑ i : Fin ((partsOfParity .even p).card + 1),
            if h : i.1 < (partsOfParity .even p).card then
              convertCOdd (partsOfParity .even p).card ((partsOfParity .odd p).card - 1) (evenVec p) ⟨i.1, h⟩
            else oddVec p ⟨0, by omega⟩) =
          (∑ i : Fin (partsOfParity .even p).card,
            convertCOdd (partsOfParity .even p).card ((partsOfParity .odd p).card - 1) (evenVec p) i) +
            oddVec p ⟨0, by omega⟩ := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp [i.2]
        · simp
      have hsplit := sum_fin_split_zero (by omega : 1 ≤ (partsOfParity .odd p).card) (oddVec p)
      have hC := convertC_sum (ℓ := (partsOfParity .even p).card)
        (k := (partsOfParity .odd p).card - 1) (e := evenVec p)
        (o := fun j : Fin ((partsOfParity .odd p).card - 1) => oddVec p ⟨j.1 + 1, by omega⟩)
        hpar
        (fun i => by have := q_od_eu_evenVec_ge_4 hp i; omega)
        (fun j => by have := q_od_eu_oddVec_ge_3 hp ⟨j.1 + 1, by omega⟩; omega)
      have hfull := evenVec_sum_add_oddVec_sum p
      omega)

private theorem phiCaseA_parts {m : ℕ} (p : Nat.Partition (2 * m + 1))
    (hp : p ∈ Q_od_eu .andrews (2 * m + 1))
    (hℓ0 : (partsOfParity .even p).card = 0)
    (hk3 : 3 ≤ (partsOfParity .odd p).card) :
    partsOfParity .odd (phiCaseA p hp hℓ0 hk3) =
      (List.ofFn (fun _ : Fin 1 => oddVec p ⟨0, by omega⟩ + ((partsOfParity .odd p).card - 1)) : Multiset ℕ) ∧
    partsOfParity .even (phiCaseA p hp hℓ0 hk3) =
      (List.ofFn (fun j : Fin ((partsOfParity .odd p).card - 1) => oddVec p ⟨j.1 + 1, by omega⟩ - 1) : Multiset ℕ) := by
  have ho_odd : ∀ _ : Fin 1, Odd (oddVec p ⟨0, by omega⟩ + ((partsOfParity .odd p).card - 1)) := fun _ => by
    rcases odd_card_partsOfParity_odd p with ⟨a, ha⟩
    rcases oddVec_odd p ⟨0, by omega⟩ with ⟨b, hb⟩
    exact ⟨a + b, by omega⟩
  have he_even : ∀ j : Fin ((partsOfParity .odd p).card - 1), Even (oddVec p ⟨j.1 + 1, by omega⟩ - 1) := fun j => by
    rcases oddVec_odd p ⟨j.1 + 1, by omega⟩ with ⟨b, hb⟩
    exact ⟨b, by omega⟩
  exact ⟨partsOfParity_odd_mkParityPartition _ _ _ _ _ ho_odd he_even,
    partsOfParity_even_mkParityPartition _ _ _ _ _ ho_odd he_even⟩

private theorem phiCaseB_parts {m : ℕ} (p : Nat.Partition (2 * m + 1))
    (hp : p ∈ Q_od_eu .andrews (2 * m + 1))
    (hℓodd : Odd (partsOfParity .even p).card) :
    partsOfParity .odd (phiCaseB p hp hℓodd) =
      (List.ofFn (convertCOdd (partsOfParity .even p).card (partsOfParity .odd p).card (evenVec p)) : Multiset ℕ) ∧
    partsOfParity .even (phiCaseB p hp hℓodd) =
      (List.ofFn (convertCEven (partsOfParity .even p).card (partsOfParity .odd p).card (oddVec p)) : Multiset ℕ) := by
  have ho_odd := convertCOdd_odd (k := (partsOfParity .odd p).card) (evenVec_even p)
    (fun i => by have := q_od_eu_evenVec_ge_4 hp i; omega)
  have he_even := convertCEven_even (ℓ := (partsOfParity .even p).card) (oddVec_odd p)
  exact ⟨partsOfParity_odd_mkParityPartition _ _ _ _ _ ho_odd he_even,
    partsOfParity_even_mkParityPartition _ _ _ _ _ ho_odd he_even⟩

private theorem phiCaseC_parts {m : ℕ} (p : Nat.Partition (2 * m + 1))
    (hp : p ∈ Q_od_eu .andrews (2 * m + 1))
    (hℓeven : Even (partsOfParity .even p).card)
    (hℓ2 : 2 ≤ (partsOfParity .even p).card)
    (hk3 : 3 ≤ (partsOfParity .odd p).card) :
    partsOfParity .odd (phiCaseC p hp hℓeven hℓ2 hk3) =
      (List.ofFn (fun i : Fin ((partsOfParity .even p).card + 1) =>
        if h : i.1 < (partsOfParity .even p).card then
          convertCOdd (partsOfParity .even p).card ((partsOfParity .odd p).card - 1) (evenVec p) ⟨i.1, h⟩
        else oddVec p ⟨0, by omega⟩) : Multiset ℕ) ∧
    partsOfParity .even (phiCaseC p hp hℓeven hℓ2 hk3) =
      (List.ofFn (convertCEven (partsOfParity .even p).card ((partsOfParity .odd p).card - 1)
        (fun j : Fin ((partsOfParity .odd p).card - 1) => oddVec p ⟨j.1 + 1, by omega⟩)) : Multiset ℕ) := by
  have ho_odd : ∀ i : Fin ((partsOfParity .even p).card + 1),
      Odd (if h : i.1 < (partsOfParity .even p).card then
        convertCOdd (partsOfParity .even p).card ((partsOfParity .odd p).card - 1) (evenVec p) ⟨i.1, h⟩
      else oddVec p ⟨0, by omega⟩) := fun i => by
    split_ifs with h
    · exact convertCOdd_odd (evenVec_even p)
        (fun x => by have := q_od_eu_evenVec_ge_4 hp x; omega) ⟨i.1, h⟩
    · exact oddVec_odd p ⟨0, by omega⟩
  have he_even := convertCEven_even (ℓ := (partsOfParity .even p).card)
    (fun j : Fin ((partsOfParity .odd p).card - 1) => oddVec_odd p ⟨j.1 + 1, by omega⟩)
  exact ⟨partsOfParity_odd_mkParityPartition _ _ _ _ _ ho_odd he_even,
    partsOfParity_even_mkParityPartition _ _ _ _ _ ho_odd he_even⟩

private theorem phiCaseA_mem_and_cards {m : ℕ} (p : Nat.Partition (2 * m + 1))
    (hp : p ∈ Q_od_eu .andrews (2 * m + 1))
    (hℓ0 : (partsOfParity .even p).card = 0)
    (hk3 : 3 ≤ (partsOfParity .odd p).card) :
    phiCaseA p hp hℓ0 hk3 ∈ Q_ed_ou .andrews (2 * m + 1) \ unusedU1 m ∧
    (partsOfParity .odd (phiCaseA p hp hℓ0 hk3)).card = 1 ∧
    (partsOfParity .even (phiCaseA p hp hℓ0 hk3)).card = (partsOfParity .odd p).card - 1 := by
  have hparts := phiCaseA_parts p hp hℓ0 hk3
  have hcU : (partsOfParity .odd (phiCaseA p hp hℓ0 hk3)).card = 1 := by simp [hparts.1]
  have hcL : (partsOfParity .even (phiCaseA p hp hℓ0 hk3)).card = (partsOfParity .odd p).card - 1 := by
    simp [hparts.2]
  have hmem : phiCaseA p hp hℓ0 hk3 ∈ Q_ed_ou .andrews (2 * m + 1) := by
    refine mkParityPartition_mem_Q_ed_ou _ _ _ _ _
      (fun _ => by
        rcases odd_card_partsOfParity_odd p with ⟨a, ha⟩
        rcases oddVec_odd p ⟨0, by omega⟩ with ⟨b, hb⟩
        exact ⟨a + b, by omega⟩)
      (fun j => by rcases oddVec_odd p ⟨j.1 + 1, by omega⟩ with ⟨b, hb⟩; exact ⟨b, by omega⟩)
      (by omega)
      (fun j hj => by
        have hlt := q_od_eu_oddVec_sdec hp ⟨j.1 + 1, by omega⟩ (by dsimp; omega)
        have h3 := q_od_eu_oddVec_ge_3 hp ⟨j.1 + 1 + 1, by omega⟩
        dsimp only at hlt ⊢
        omega)
      (fun _ j => by
        have hanti : Antitone (oddVec p) := sortedListEquiv_antitone _ ⟨partsOfParity .odd p, rfl⟩
        have hle : oddVec p ⟨j.1 + 1, by omega⟩ ≤ oddVec p ⟨0, by omega⟩ := hanti (Nat.zero_le _)
        have h3 := q_od_eu_oddVec_ge_3 hp ⟨j.1 + 1, by omega⟩
        omega)
      (fun j => by have := q_od_eu_oddVec_ge_3 hp ⟨j.1 + 1, by omega⟩; omega)
  refine ⟨Finset.mem_sdiff.mpr ⟨hmem, ?_⟩, hcU, hcL⟩
  intro hun
  have h1 := (Finset.mem_filter.mp hun).2.1
  omega

private theorem sortedListEquiv_congr_card {L₁ L₂ : ℕ} (hL : L₁ = L₂)
    (s₁ : {s : Multiset ℕ // s.card = L₁}) (s₂ : {s : Multiset ℕ // s.card = L₂})
    (hs : s₁.1 = s₂.1) (i : Fin L₁) :
    (sortedListEquiv L₁ s₁).1 i = (sortedListEquiv L₂ s₂).1 ⟨i.1, hL ▸ i.2⟩ := by
  subst hL
  have : s₁ = s₂ := Subtype.ext hs
  subst this
  rfl

private theorem phiCaseB_mem_and_cards {m : ℕ} (p : Nat.Partition (2 * m + 1))
    (hp : p ∈ Q_od_eu .andrews (2 * m + 1))
    (hℓodd : Odd (partsOfParity .even p).card) :
    phiCaseB p hp hℓodd ∈ Q_ed_ou .andrews (2 * m + 1) \ unusedU1 m ∧
    (partsOfParity .odd (phiCaseB p hp hℓodd)).card = (partsOfParity .even p).card ∧
    (partsOfParity .even (phiCaseB p hp hℓodd)).card = (partsOfParity .odd p).card := by
  have hparts := phiCaseB_parts p hp hℓodd
  have hcU : (partsOfParity .odd (phiCaseB p hp hℓodd)).card = (partsOfParity .even p).card := by
    simp [hparts.1]
  have hcL : (partsOfParity .even (phiCaseB p hp hℓodd)).card = (partsOfParity .odd p).card := by
    simp [hparts.2]
  have hk_pos : 1 ≤ (partsOfParity .odd p).card := by
    rcases odd_card_partsOfParity_odd p with ⟨r, hr⟩; omega
  have hmem : phiCaseB p hp hℓodd ∈ Q_ed_ou .andrews (2 * m + 1) := by
    refine mkParityPartition_mem_Q_ed_ou _ _ _ _ _
      (convertCOdd_odd (evenVec_even p) (fun i => by have := q_od_eu_evenVec_ge_4 hp i; omega))
      (convertCEven_even (oddVec_odd p))
      hk_pos
      (convertCEven_sdec (q_od_eu_oddVec_sdec hp) (q_od_eu_oddVec_ge_3 hp))
      (convertC_sep (evenVec_even p) (oddVec_odd p) (q_od_eu_oddVec_lt_evenVec hp))
      (convertCEven_ge_2 (q_od_eu_oddVec_ge_3 hp))
  refine ⟨Finset.mem_sdiff.mpr ⟨hmem, ?_⟩, hcU, hcL⟩
  intro hun
  rcases (Finset.mem_filter.mp hun).2 with ⟨he1, htie⟩
  have hk1 : (partsOfParity .odd p).card = 1 := by omega
  unfold hasMidTie at htie
  split_ifs at htie with hs3
  · have hℓ3 : 3 ≤ (partsOfParity .even p).card := by omega
    have hval : ∀ i : Fin (partsOfParity .odd (phiCaseB p hp hℓodd)).card,
        oddVec (phiCaseB p hp hℓodd) i =
          convertCOdd (partsOfParity .even p).card (partsOfParity .odd p).card (evenVec p)
            ⟨i.1, hcU ▸ i.2⟩ := by
      intro i
      unfold oddVec
      rw [sortedListEquiv_congr_card hcU ⟨partsOfParity .odd (phiCaseB p hp hℓodd), rfl⟩
        ⟨(List.ofFn (convertCOdd (partsOfParity .even p).card (partsOfParity .odd p).card (evenVec p)) : Multiset ℕ), by simp⟩
        hparts.1 i]
      have hsort := sortedListEquiv_ofFn_eq
        (convertCOdd (partsOfParity .even p).card (partsOfParity .odd p).card (evenVec p))
        (convertCOdd_dec (evenVec_dec p)) (by simp)
      exact congrFun hsort ⟨i.1, hcU ▸ i.2⟩
    dsimp only at htie
    rw [hval ⟨(partsOfParity .odd (phiCaseB p hp hℓodd)).card / 2, by omega⟩,
      hval ⟨(partsOfParity .odd (phiCaseB p hp hℓodd)).card / 2 + 1, by omega⟩] at htie
    have hneq := convertCOdd_no_mid_tie hℓ3 hℓodd (evenVec_dec p)
    have hEq1 : (⟨(partsOfParity .odd (phiCaseB p hp hℓodd)).card / 2, by omega⟩ :
        Fin (partsOfParity .even p).card) =
        ⟨(partsOfParity .even p).card / 2, by omega⟩ := Fin.ext (by simp [hcU])
    have hEq2 : (⟨(partsOfParity .odd (phiCaseB p hp hℓodd)).card / 2 + 1, by omega⟩ :
        Fin (partsOfParity .even p).card) =
        ⟨(partsOfParity .even p).card / 2 + 1, by omega⟩ := Fin.ext (by simp [hcU])
    rw [hEq1, hEq2, hk1] at htie
    exact hneq htie

private theorem phiCaseC_mem_and_cards {m : ℕ} (p : Nat.Partition (2 * m + 1))
    (hp : p ∈ Q_od_eu .andrews (2 * m + 1))
    (hℓeven : Even (partsOfParity .even p).card)
    (hℓ2 : 2 ≤ (partsOfParity .even p).card)
    (hk3 : 3 ≤ (partsOfParity .odd p).card) :
    phiCaseC p hp hℓeven hℓ2 hk3 ∈ Q_ed_ou .andrews (2 * m + 1) \ unusedU1 m ∧
    (partsOfParity .odd (phiCaseC p hp hℓeven hℓ2 hk3)).card = (partsOfParity .even p).card + 1 ∧
    (partsOfParity .even (phiCaseC p hp hℓeven hℓ2 hk3)).card = (partsOfParity .odd p).card - 1 := by
  have hparts := phiCaseC_parts p hp hℓeven hℓ2 hk3
  have hcU : (partsOfParity .odd (phiCaseC p hp hℓeven hℓ2 hk3)).card = (partsOfParity .even p).card + 1 := by
    simp [hparts.1]
  have hcL : (partsOfParity .even (phiCaseC p hp hℓeven hℓ2 hk3)).card = (partsOfParity .odd p).card - 1 := by
    simp [hparts.2]
  have hmem : phiCaseC p hp hℓeven hℓ2 hk3 ∈ Q_ed_ou .andrews (2 * m + 1) := by
    refine mkParityPartition_mem_Q_ed_ou _ _ _ _ _
      (fun i => by
        split_ifs with h
        · exact convertCOdd_odd (evenVec_even p)
            (fun x => by have := q_od_eu_evenVec_ge_4 hp x; omega) ⟨i.1, h⟩
        · exact oddVec_odd p ⟨0, by omega⟩)
      (convertCEven_even (fun j => oddVec_odd p ⟨j.1 + 1, by omega⟩))
      (by omega)
      (convertCEven_sdec
        (fun j hj => q_od_eu_oddVec_sdec hp ⟨j.1 + 1, by omega⟩ (by dsimp; omega))
        (fun j => q_od_eu_oddVec_ge_3 hp ⟨j.1 + 1, by omega⟩))
      (fun i j => by
        split_ifs with h
        · exact convertC_sep (evenVec_even p) (fun x => oddVec_odd p ⟨x.1 + 1, by omega⟩)
            (fun x y => q_od_eu_oddVec_lt_evenVec hp x ⟨y.1 + 1, by omega⟩) ⟨i.1, h⟩ j
        · have hanti : StrictAnti (oddVec p) := strictAnti_of_step (q_od_eu_oddVec_sdec hp)
          have hlt : oddVec p ⟨j.1 + 1, by omega⟩ < oddVec p ⟨0, by omega⟩ :=
            hanti (by show (0 : ℕ) < j.1 + 1; omega)
          rcases oddVec_odd p ⟨0, by omega⟩ with ⟨r0, hr0⟩
          rcases oddVec_odd p ⟨j.1 + 1, by omega⟩ with ⟨rj, hrj⟩
          unfold convertCEven
          dsimp only
          split_ifs <;> omega)
      (convertCEven_ge_2 (fun j => q_od_eu_oddVec_ge_3 hp ⟨j.1 + 1, by omega⟩))
  refine ⟨Finset.mem_sdiff.mpr ⟨hmem, ?_⟩, hcU, hcL⟩
  intro hun
  have h1 := (Finset.mem_filter.mp hun).2.1
  omega

/-- Helper: reconstruct partition equality from equality of its sorted even and odd vectors. -/
private theorem partition_ext_of_sorted_eq {n : ℕ} {p₁ p₂ : Nat.Partition n}
    (hℓ : (partsOfParity .even p₁).card = (partsOfParity .even p₂).card)
    (hk : (partsOfParity .odd p₁).card = (partsOfParity .odd p₂).card)
    (he : ∀ i : Fin (partsOfParity .even p₁).card,
      evenVec p₁ i = evenVec p₂ ⟨i.1, hℓ ▸ i.2⟩)
    (ho : ∀ j : Fin (partsOfParity .odd p₁).card,
      oddVec p₁ j = oddVec p₂ ⟨j.1, hk ▸ j.2⟩) :
    p₁ = p₂ := by
  have he_ms : partsOfParity .even p₁ = partsOfParity .even p₂ := by
    have h1 : (List.ofFn (evenVec p₁) : Multiset ℕ) = partsOfParity .even p₁ :=
      congrArg Subtype.val ((sortedListEquiv _).left_inv ⟨partsOfParity .even p₁, rfl⟩)
    have h2 : (List.ofFn (evenVec p₂) : Multiset ℕ) = partsOfParity .even p₂ :=
      congrArg Subtype.val ((sortedListEquiv _).left_inv ⟨partsOfParity .even p₂, rfl⟩)
    rw [← h1, ← h2]
    congr 1
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, hℓ]) fun idx h1' h2' => ?_
    simp only [List.length_ofFn] at h1' h2'
    simp only [List.getElem_ofFn]
    exact he ⟨idx, h1'⟩
  have ho_ms : partsOfParity .odd p₁ = partsOfParity .odd p₂ := by
    have h1 : (List.ofFn (oddVec p₁) : Multiset ℕ) = partsOfParity .odd p₁ :=
      congrArg Subtype.val ((sortedListEquiv _).left_inv ⟨partsOfParity .odd p₁, rfl⟩)
    have h2 : (List.ofFn (oddVec p₂) : Multiset ℕ) = partsOfParity .odd p₂ :=
      congrArg Subtype.val ((sortedListEquiv _).left_inv ⟨partsOfParity .odd p₂, rfl⟩)
    rw [← h1, ← h2]
    congr 1
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, hk]) fun idx h1' h2' => ?_
    simp only [List.length_ofFn] at h1' h2'
    simp only [List.getElem_ofFn]
    exact ho ⟨idx, h1'⟩
  apply Nat.Partition.ext
  rw [← partsOfParity_add_flip .even p₁, ← partsOfParity_add_flip .even p₂]
  simp only [Parity.flip_even, he_ms, ho_ms]

private theorem caseA_inj {m : ℕ} {p₁ p₂ : Nat.Partition (2 * m + 1)}
    (hp₁ : p₁ ∈ Q_od_eu .andrews (2 * m + 1)) (hp₂ : p₂ ∈ Q_od_eu .andrews (2 * m + 1))
    (h1_0 : (partsOfParity .even p₁).card = 0) (h2_0 : (partsOfParity .even p₂).card = 0)
    (hk1 : 3 ≤ (partsOfParity .odd p₁).card) (hk2 : 3 ≤ (partsOfParity .odd p₂).card)
    (heq : phiCaseA p₁ hp₁ h1_0 hk1 = phiCaseA p₂ hp₂ h2_0 hk2) : p₁ = p₂ := by
  have hc1 := phiCaseA_mem_and_cards p₁ hp₁ h1_0 hk1
  have hc2 := phiCaseA_mem_and_cards p₂ hp₂ h2_0 hk2
  have hcL : (partsOfParity .even (phiCaseA p₁ hp₁ h1_0 hk1)).card =
      (partsOfParity .even (phiCaseA p₂ hp₂ h2_0 hk2)).card :=
    congrArg (fun q => (partsOfParity .even q).card) heq
  have hk_eq : (partsOfParity .odd p₁).card = (partsOfParity .odd p₂).card := by omega
  have hℓ_eq : (partsOfParity .even p₁).card = (partsOfParity .even p₂).card := by omega
  have hU_eq : partsOfParity .odd (phiCaseA p₁ hp₁ h1_0 hk1) =
      partsOfParity .odd (phiCaseA p₂ hp₂ h2_0 hk2) := congrArg (partsOfParity .odd) heq
  have hL_eq : partsOfParity .even (phiCaseA p₁ hp₁ h1_0 hk1) =
      partsOfParity .even (phiCaseA p₂ hp₂ h2_0 hk2) := congrArg (partsOfParity .even) heq
  rw [(phiCaseA_parts p₁ hp₁ h1_0 hk1).1, (phiCaseA_parts p₂ hp₂ h2_0 hk2).1] at hU_eq
  have ho0_eq : oddVec p₁ ⟨0, by omega⟩ = oddVec p₂ ⟨0, by omega⟩ := by
    have hv := ofFn_eq_imp_eq (fun _ hi => by omega) (fun _ hi => by omega) hU_eq
    have h0 := congrFun hv ⟨0, by omega⟩
    omega
  rw [(phiCaseA_parts p₁ hp₁ h1_0 hk1).2, (phiCaseA_parts p₂ hp₂ h2_0 hk2).2] at hL_eq
  have hL2 :
      (List.ofFn (fun j : Fin ((partsOfParity .odd p₂).card - 1) =>
        oddVec p₂ ⟨j.1 + 1, by omega⟩ - 1) : Multiset ℕ) =
      (List.ofFn (fun j : Fin ((partsOfParity .odd p₁).card - 1) =>
        oddVec p₂ ⟨j.1 + 1, by omega⟩ - 1) : Multiset ℕ) := by
    congr 1
    refine List.ext_getElem (by simp [hk_eq]) fun idx h1 h2 => ?_
    simp
  rw [hL2] at hL_eq
  have hevec := ofFn_eq_imp_eq
    (fun j hj => by have := q_od_eu_oddVec_sdec hp₁ ⟨j.1 + 1, by omega⟩ (by dsimp; omega); omega)
    (fun j hj => by have := q_od_eu_oddVec_sdec hp₂ ⟨j.1 + 1, by omega⟩ (by dsimp; omega); omega)
    hL_eq
  refine partition_ext_of_sorted_eq hℓ_eq hk_eq (fun i => (Nat.not_lt_zero i.1 (h1_0 ▸ i.2)).elim) (fun j => ?_)
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · have hj1 : j = ⟨0, by omega⟩ := Fin.ext hj0
    have hj2 : (⟨j.1, hk_eq ▸ j.2⟩ : Fin (partsOfParity .odd p₂).card) = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hj2, hj1]; exact ho0_eq
  · have hjm : oddVec p₁ ⟨j.1 - 1 + 1, by omega⟩ - 1 = oddVec p₂ ⟨j.1 - 1 + 1, by omega⟩ - 1 :=
      congrFun hevec ⟨j.1 - 1, by omega⟩
    have hj1 : (⟨j.1 - 1 + 1, by omega⟩ : Fin (partsOfParity .odd p₁).card) = j :=
      Fin.ext (by dsimp; omega)
    have hj2 : (⟨j.1 - 1 + 1, by omega⟩ : Fin (partsOfParity .odd p₂).card) = ⟨j.1, hk_eq ▸ j.2⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hj1, hj2] at hjm
    have h1' := q_od_eu_oddVec_ge_3 hp₁ j
    have h2' := q_od_eu_oddVec_ge_3 hp₂ ⟨j.1, hk_eq ▸ j.2⟩
    omega

private theorem caseB_inj {m : ℕ} {p₁ p₂ : Nat.Partition (2 * m + 1)}
    (hp₁ : p₁ ∈ Q_od_eu .andrews (2 * m + 1)) (hp₂ : p₂ ∈ Q_od_eu .andrews (2 * m + 1))
    (h1_odd : Odd (partsOfParity .even p₁).card) (h2_odd : Odd (partsOfParity .even p₂).card)
    (heq : phiCaseB p₁ hp₁ h1_odd = phiCaseB p₂ hp₂ h2_odd) : p₁ = p₂ := by
  have hc1 := phiCaseB_mem_and_cards p₁ hp₁ h1_odd
  have hc2 := phiCaseB_mem_and_cards p₂ hp₂ h2_odd
  have hℓ_eq : (partsOfParity .even p₁).card = (partsOfParity .even p₂).card := by
    have h := congrArg (fun q => (partsOfParity .odd q).card) heq; omega
  have hk_eq : (partsOfParity .odd p₁).card = (partsOfParity .odd p₂).card := by
    have h := congrArg (fun q => (partsOfParity .even q).card) heq; omega
  have hU_eq := congrArg (partsOfParity .odd) heq
  have hL_eq := congrArg (partsOfParity .even) heq
  rw [(phiCaseB_parts p₁ hp₁ h1_odd).1, (phiCaseB_parts p₂ hp₂ h2_odd).1] at hU_eq
  rw [(phiCaseB_parts p₁ hp₁ h1_odd).2, (phiCaseB_parts p₂ hp₂ h2_odd).2] at hL_eq
  let e₂' : Fin (partsOfParity .even p₁).card → ℕ := fun i => evenVec p₂ ⟨i.1, hℓ_eq ▸ i.2⟩
  let o₂' : Fin (partsOfParity .odd p₁).card → ℕ := fun j => oddVec p₂ ⟨j.1, hk_eq ▸ j.2⟩
  have hU2 :
      (List.ofFn (convertCOdd (partsOfParity .even p₂).card (partsOfParity .odd p₂).card (evenVec p₂)) : Multiset ℕ) =
      (List.ofFn (convertCOdd (partsOfParity .even p₁).card (partsOfParity .odd p₁).card e₂') : Multiset ℕ) := by
    congr 1
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, hℓ_eq]) fun idx h1 h2 => ?_
    simp only [List.length_ofFn] at h1 h2
    simp only [List.getElem_ofFn, convertCOdd, e₂']
    split_ifs <;> first | rfl | omega
  have hL2 :
      (List.ofFn (convertCEven (partsOfParity .even p₂).card (partsOfParity .odd p₂).card (oddVec p₂)) : Multiset ℕ) =
      (List.ofFn (convertCEven (partsOfParity .even p₁).card (partsOfParity .odd p₁).card o₂') : Multiset ℕ) := by
    congr 1
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, hk_eq]) fun idx h1 h2 => ?_
    simp only [List.length_ofFn] at h1 h2
    simp only [List.getElem_ofFn, convertCEven, o₂']
    split_ifs <;> first | rfl | omega
  rw [hU2] at hU_eq
  rw [hL2] at hL_eq
  have he_conv := ofFn_eq_imp_eq
    (convertCOdd_dec (evenVec_dec p₁))
    (convertCOdd_dec (fun i hi => evenVec_dec p₂ ⟨i.1, by omega⟩ (by dsimp; omega)))
    hU_eq
  have ho_conv := ofFn_eq_imp_eq
    (fun j hj => le_of_lt (convertCEven_sdec (q_od_eu_oddVec_sdec hp₁) (q_od_eu_oddVec_ge_3 hp₁) j hj))
    (fun j hj => le_of_lt (convertCEven_sdec (o := o₂')
      (fun x hx => q_od_eu_oddVec_sdec hp₂ ⟨x.1, by omega⟩ (by dsimp; omega))
      (fun x => q_od_eu_oddVec_ge_3 hp₂ ⟨x.1, by omega⟩) j hj))
    hL_eq
  have he_eq := convertCOdd_inj
    (fun i => by have := q_od_eu_evenVec_ge_4 hp₁ i; omega)
    (fun i => by dsimp only [e₂']; have := q_od_eu_evenVec_ge_4 hp₂ ⟨i.1, by omega⟩; omega) he_conv
  have ho_eq := convertCEven_inj
    (fun j => by have := q_od_eu_oddVec_ge_3 hp₁ j; omega)
    (fun j => by dsimp only [o₂']; have := q_od_eu_oddVec_ge_3 hp₂ ⟨j.1, by omega⟩; omega) ho_conv
  exact partition_ext_of_sorted_eq hℓ_eq hk_eq (congrFun he_eq) (congrFun ho_eq)

private theorem caseC_inj {m : ℕ} {p₁ p₂ : Nat.Partition (2 * m + 1)}
    (hp₁ : p₁ ∈ Q_od_eu .andrews (2 * m + 1)) (hp₂ : p₂ ∈ Q_od_eu .andrews (2 * m + 1))
    (h1_ev : Even (partsOfParity .even p₁).card) (h2_ev : Even (partsOfParity .even p₂).card)
    (h1_2 : 2 ≤ (partsOfParity .even p₁).card) (h2_2 : 2 ≤ (partsOfParity .even p₂).card)
    (hk1 : 3 ≤ (partsOfParity .odd p₁).card) (hk2 : 3 ≤ (partsOfParity .odd p₂).card)
    (heq : phiCaseC p₁ hp₁ h1_ev h1_2 hk1 = phiCaseC p₂ hp₂ h2_ev h2_2 hk2) : p₁ = p₂ := by
  have hc1 := phiCaseC_mem_and_cards p₁ hp₁ h1_ev h1_2 hk1
  have hc2 := phiCaseC_mem_and_cards p₂ hp₂ h2_ev h2_2 hk2
  have hℓ_eq : (partsOfParity .even p₁).card = (partsOfParity .even p₂).card := by
    have h := congrArg (fun q => (partsOfParity .odd q).card) heq; omega
  have hk_eq : (partsOfParity .odd p₁).card = (partsOfParity .odd p₂).card := by
    have h := congrArg (fun q => (partsOfParity .even q).card) heq; omega
  have hU_eq := congrArg (partsOfParity .odd) heq
  have hL_eq := congrArg (partsOfParity .even) heq
  rw [(phiCaseC_parts p₁ hp₁ h1_ev h1_2 hk1).1, (phiCaseC_parts p₂ hp₂ h2_ev h2_2 hk2).1] at hU_eq
  rw [(phiCaseC_parts p₁ hp₁ h1_ev h1_2 hk1).2, (phiCaseC_parts p₂ hp₂ h2_ev h2_2 hk2).2] at hL_eq
  let e₂' : Fin (partsOfParity .even p₁).card → ℕ := fun i => evenVec p₂ ⟨i.1, hℓ_eq ▸ i.2⟩
  let o₂' : Fin (partsOfParity .odd p₁).card → ℕ := fun j => oddVec p₂ ⟨j.1, hk_eq ▸ j.2⟩
  let v₁ : Fin ((partsOfParity .even p₁).card + 1) → ℕ := fun i =>
    if h : i.1 < (partsOfParity .even p₁).card then
      convertCOdd (partsOfParity .even p₁).card ((partsOfParity .odd p₁).card - 1) (evenVec p₁) ⟨i.1, h⟩
    else oddVec p₁ ⟨0, by omega⟩
  let v₂ : Fin ((partsOfParity .even p₁).card + 1) → ℕ := fun i =>
    if h : i.1 < (partsOfParity .even p₁).card then
      convertCOdd (partsOfParity .even p₁).card ((partsOfParity .odd p₁).card - 1) e₂' ⟨i.1, h⟩
    else o₂' ⟨0, by omega⟩
  let oT₁ : Fin ((partsOfParity .odd p₁).card - 1) → ℕ := fun j => oddVec p₁ ⟨j.1 + 1, by omega⟩
  let oT₂ : Fin ((partsOfParity .odd p₁).card - 1) → ℕ := fun j => o₂' ⟨j.1 + 1, by omega⟩
  have hU2 :
      (List.ofFn (fun i : Fin ((partsOfParity .even p₂).card + 1) =>
        if h : i.1 < (partsOfParity .even p₂).card then
          convertCOdd (partsOfParity .even p₂).card ((partsOfParity .odd p₂).card - 1) (evenVec p₂) ⟨i.1, h⟩
        else oddVec p₂ ⟨0, by omega⟩) : Multiset ℕ) =
      (List.ofFn v₂ : Multiset ℕ) := by
    congr 1
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, hℓ_eq]) fun idx h1 h2 => ?_
    simp only [List.length_ofFn] at h1 h2
    simp only [List.getElem_ofFn, v₂]
    by_cases h : idx < (partsOfParity .even p₂).card
    · have h' : idx < (partsOfParity .even p₁).card := by omega
      simp only [dite_eq_left h, dite_eq_left h', convertCOdd, e₂']
      split_ifs <;> first | rfl | omega
    · have h' : ¬ idx < (partsOfParity .even p₁).card := by omega
      simp only [dite_eq_right h, dite_eq_right h', o₂']
  have hL2 :
      (List.ofFn (convertCEven (partsOfParity .even p₂).card ((partsOfParity .odd p₂).card - 1)
        (fun j : Fin ((partsOfParity .odd p₂).card - 1) => oddVec p₂ ⟨j.1 + 1, by omega⟩)) : Multiset ℕ) =
      (List.ofFn (convertCEven (partsOfParity .even p₁).card ((partsOfParity .odd p₁).card - 1) oT₂) : Multiset ℕ) := by
    congr 1
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, hk_eq]) fun idx h1 h2 => ?_
    simp only [List.length_ofFn] at h1 h2
    simp only [List.getElem_ofFn, convertCEven, oT₂, o₂']
    split_ifs <;> first | rfl | omega
  rw [hU2] at hU_eq
  rw [hL2] at hL_eq
  have hv_dec : ∀ (e : Fin (partsOfParity .even p₁).card → ℕ)
      (o : Fin (partsOfParity .odd p₁).card → ℕ),
      (∀ i : Fin (partsOfParity .even p₁).card,
        (hi : i.1 + 1 < (partsOfParity .even p₁).card) → e ⟨i.1 + 1, hi⟩ ≤ e i) →
      (∀ i, Even (e i)) → (∀ j, Odd (o j)) → (∀ i j, o j < e i) →
      ∀ i : Fin ((partsOfParity .even p₁).card + 1),
        (hi : i.1 + 1 < (partsOfParity .even p₁).card + 1) →
        (if h : i.1 + 1 < (partsOfParity .even p₁).card then
          convertCOdd (partsOfParity .even p₁).card ((partsOfParity .odd p₁).card - 1) e ⟨i.1 + 1, h⟩
        else o ⟨0, by omega⟩) ≤
        (if h : i.1 < (partsOfParity .even p₁).card then
          convertCOdd (partsOfParity .even p₁).card ((partsOfParity .odd p₁).card - 1) e ⟨i.1, h⟩
        else o ⟨0, by omega⟩) := by
    intro e o hdec hev hod hsp i hi
    split_ifs with h1 h2 h3
    · exact convertCOdd_dec hdec ⟨i.1, h2⟩ h1
    · exfalso; omega
    · rcases hev ⟨i.1, h3⟩ with ⟨re, hre⟩
      rcases hod ⟨0, by omega⟩ with ⟨ro, hro⟩
      have hlt := hsp ⟨i.1, h3⟩ ⟨0, by omega⟩
      unfold convertCOdd; split_ifs <;> omega
    · exact le_rfl
  have hv_eq := ofFn_eq_imp_eq
    (hv_dec (evenVec p₁) (oddVec p₁) (evenVec_dec p₁) (evenVec_even p₁) (oddVec_odd p₁)
      (q_od_eu_oddVec_lt_evenVec hp₁))
    (hv_dec e₂' o₂'
      (fun i hi => evenVec_dec p₂ ⟨i.1, hℓ_eq ▸ i.2⟩ (by dsimp; omega))
      (fun i => evenVec_even p₂ ⟨i.1, hℓ_eq ▸ i.2⟩)
      (fun j => oddVec_odd p₂ ⟨j.1, hk_eq ▸ j.2⟩)
      (fun i j => q_od_eu_oddVec_lt_evenVec hp₂ ⟨i.1, hℓ_eq ▸ i.2⟩ ⟨j.1, hk_eq ▸ j.2⟩))
    hU_eq
  have ho0_eq : oddVec p₁ ⟨0, by omega⟩ = o₂' ⟨0, by omega⟩ := by
    have hlast := congrFun hv_eq ⟨(partsOfParity .even p₁).card, by omega⟩
    simpa [v₁, v₂] using hlast
  have he_conv :
      convertCOdd (partsOfParity .even p₁).card ((partsOfParity .odd p₁).card - 1) (evenVec p₁) =
      convertCOdd (partsOfParity .even p₁).card ((partsOfParity .odd p₁).card - 1) e₂' := by
    funext i
    have hi := congrFun hv_eq ⟨i.1, by omega⟩
    simpa [v₁, v₂, i.2] using hi
  have hoT_conv := ofFn_eq_imp_eq
    (fun j hj => le_of_lt (convertCEven_sdec (o := oT₁)
      (fun x hx => q_od_eu_oddVec_sdec hp₁ ⟨x.1 + 1, by omega⟩ (by dsimp; omega))
      (fun x => q_od_eu_oddVec_ge_3 hp₁ ⟨x.1 + 1, by omega⟩) j hj))
    (fun j hj => le_of_lt (convertCEven_sdec (o := oT₂)
      (fun x hx => q_od_eu_oddVec_sdec hp₂ ⟨x.1 + 1, by omega⟩ (by dsimp; omega))
      (fun x => q_od_eu_oddVec_ge_3 hp₂ ⟨x.1 + 1, by omega⟩) j hj))
    hL_eq
  have he_eq := convertCOdd_inj
    (fun i => by have := q_od_eu_evenVec_ge_4 hp₁ i; omega)
    (fun i => by dsimp only [e₂']; have := q_od_eu_evenVec_ge_4 hp₂ ⟨i.1, by omega⟩; omega) he_conv
  have hoT_eq := convertCEven_inj (o₁ := oT₁) (o₂ := oT₂)
    (fun j => by dsimp only [oT₁]; have := q_od_eu_oddVec_ge_3 hp₁ ⟨j.1 + 1, by omega⟩; omega)
    (fun j => by dsimp only [oT₂, o₂']; have := q_od_eu_oddVec_ge_3 hp₂ ⟨j.1 + 1, by omega⟩; omega) hoT_conv
  refine partition_ext_of_sorted_eq hℓ_eq hk_eq (congrFun he_eq) (fun j => ?_)
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · have hj1 : j = ⟨0, by omega⟩ := Fin.ext hj0
    have hj2 : (⟨j.1, hk_eq ▸ j.2⟩ : Fin (partsOfParity .odd p₂).card) = ⟨0, by omega⟩ := Fin.ext hj0
    simpa [hj1, hj2, o₂'] using ho0_eq
  · have hjm := congrFun hoT_eq ⟨j.1 - 1, by omega⟩
    dsimp only [oT₁, oT₂, o₂'] at hjm
    have hj1 : (⟨j.1 - 1 + 1, by omega⟩ : Fin (partsOfParity .odd p₁).card) = j :=
      Fin.ext (by dsimp; omega)
    have hj2 : (⟨j.1 - 1 + 1, by omega⟩ : Fin (partsOfParity .odd p₂).card) = ⟨j.1, hk_eq ▸ j.2⟩ :=
      Fin.ext (by dsimp; omega)
    simpa [hj1, hj2] using hjm

/-- Section 8 injection `φ` on `(Q_od_eu .andrews (2 * m + 1)) \ leftoverOdd m`. -/
private def phiOdd {m : ℕ} (p : Nat.Partition (2 * m + 1))
    (hp : p ∈ Q_od_eu .andrews (2 * m + 1) \ leftoverOdd m) : Nat.Partition (2 * m + 1) :=
  have hpQ : p ∈ Q_od_eu .andrews (2 * m + 1) := (Finset.mem_sdiff.mp hp).1
  have hpNL : p ∉ leftoverOdd m := (Finset.mem_sdiff.mp hp).2
  have hk_odd : Odd (partsOfParity .odd p).card := odd_card_partsOfParity_odd p
  if hℓ0 : (partsOfParity .even p).card = 0 then
    have hk3 : 3 ≤ (partsOfParity .odd p).card := by
      have hne1 : (partsOfParity .odd p).card ≠ 1 := fun h1 =>
        hpNL (Finset.mem_filter.mpr ⟨hpQ, h1, by rw [hℓ0]; exact Even.zero⟩)
      rcases hk_odd with ⟨r, hr⟩; omega
    phiCaseA p hpQ hℓ0 hk3
  else if hℓodd : Odd (partsOfParity .even p).card then
    phiCaseB p hpQ hℓodd
  else
    have hℓeven : Even (partsOfParity .even p).card := Nat.not_odd_iff_even.mp hℓodd
    have hℓ2 : 2 ≤ (partsOfParity .even p).card := by rcases hℓeven with ⟨r, hr⟩; omega
    have hk3 : 3 ≤ (partsOfParity .odd p).card := by
      have hne1 : (partsOfParity .odd p).card ≠ 1 := fun h1 =>
        hpNL (Finset.mem_filter.mpr ⟨hpQ, h1, hℓeven⟩)
      rcases hk_odd with ⟨r, hr⟩; omega
    phiCaseC p hpQ hℓeven hℓ2 hk3

/-- Section 8 injection theorem restricted to Convention (A) for all odd `2 * m + 1` (`m ≥ 1`). -/
theorem q_ed_ou_andrews_odd_sub_leftover (m : ℕ) (_hm : 1 ≤ m) :
    q_od_eu .andrews (2 * m + 1) + (unusedU1 m).card ≤
      q_ed_ou .andrews (2 * m + 1) + (leftoverOdd m).card := by
  have hsub_left : leftoverOdd m ⊆ Q_od_eu .andrews (2 * m + 1) := Finset.filter_subset _ _
  have hsub_un : unusedU1 m ⊆ Q_ed_ou .andrews (2 * m + 1) := Finset.filter_subset _ _
  have hcard_dom :
      (Q_od_eu .andrews (2 * m + 1) \ leftoverOdd m).card + (leftoverOdd m).card =
        q_od_eu .andrews (2 * m + 1) := by
    unfold q_od_eu
    rw [Finset.card_sdiff_add_card_eq_card hsub_left]
  have hcard_cod :
      (Q_ed_ou .andrews (2 * m + 1) \ unusedU1 m).card + (unusedU1 m).card =
        q_ed_ou .andrews (2 * m + 1) := by
    unfold q_ed_ou
    rw [Finset.card_sdiff_add_card_eq_card hsub_un]
  suffices hinj :
      (Q_od_eu .andrews (2 * m + 1) \ leftoverOdd m).card ≤
        (Q_ed_ou .andrews (2 * m + 1) \ unusedU1 m).card by omega
  refine Finset.card_le_card_of_injOn
    (fun p => if h : p ∈ Q_od_eu .andrews (2 * m + 1) \ leftoverOdd m then phiOdd p h else p)
    ?maps ?inj
  · intro p hp
    simp only [Finset.mem_coe] at hp ⊢
    rw [dite_eq_left hp]
    unfold phiOdd
    split_ifs with hℓ0 hℓodd
    · exact (phiCaseA_mem_and_cards p _ hℓ0 _).1
    · exact (phiCaseB_mem_and_cards p _ hℓodd).1
    · exact (phiCaseC_mem_and_cards p _ _ _ _).1
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe] at hp₁ hp₂
    dsimp only at heq
    rw [dite_eq_left hp₁, dite_eq_left hp₂] at heq
    have hk1_odd : Odd (partsOfParity .odd p₁).card := odd_card_partsOfParity_odd p₁
    have hk2_odd : Odd (partsOfParity .odd p₂).card := odd_card_partsOfParity_odd p₂
    have hp1Q : p₁ ∈ Q_od_eu .andrews (2 * m + 1) := (Finset.mem_sdiff.mp hp₁).1
    have hp2Q : p₂ ∈ Q_od_eu .andrews (2 * m + 1) := (Finset.mem_sdiff.mp hp₂).1
    have hp1NL : p₁ ∉ leftoverOdd m := (Finset.mem_sdiff.mp hp₁).2
    have hp2NL : p₂ ∉ leftoverOdd m := (Finset.mem_sdiff.mp hp₂).2
    have hphi_eq : ∀ (p : Nat.Partition (2 * m + 1))
        (hp : p ∈ Q_od_eu .andrews (2 * m + 1) \ leftoverOdd m),
        (∀ hℓ0 : (partsOfParity .even p).card = 0,
          ∀ hk3 : 3 ≤ (partsOfParity .odd p).card,
            phiOdd p hp = phiCaseA p (Finset.mem_sdiff.mp hp).1 hℓ0 hk3) ∧
        (∀ hℓ0 : (partsOfParity .even p).card ≠ 0,
          ∀ hℓodd : Odd (partsOfParity .even p).card,
            phiOdd p hp = phiCaseB p (Finset.mem_sdiff.mp hp).1 hℓodd) ∧
        (∀ hℓ0 : (partsOfParity .even p).card ≠ 0,
          ∀ hℓeven : Even (partsOfParity .even p).card,
          ∀ hℓ2 : 2 ≤ (partsOfParity .even p).card,
          ∀ hk3 : 3 ≤ (partsOfParity .odd p).card,
            phiOdd p hp = phiCaseC p (Finset.mem_sdiff.mp hp).1 hℓeven hℓ2 hk3) := by
      intro p hp
      refine ⟨fun hℓ0 hk3 => ?_, fun hℓ0 hℓodd => ?_, fun hℓ0 hℓeven hℓ2 hk3 => ?_⟩
      · unfold phiOdd; rw [dite_eq_left hℓ0]
      · unfold phiOdd; rw [dite_eq_right hℓ0, dite_eq_left hℓodd]
      · unfold phiOdd; rw [dite_eq_right hℓ0, dite_eq_right (Nat.not_odd_iff_even.mpr hℓeven)]
    by_cases h1_0 : (partsOfParity .even p₁).card = 0
    · have hk1_3 : 3 ≤ (partsOfParity .odd p₁).card := by
        have hne1 : (partsOfParity .odd p₁).card ≠ 1 := fun h1 =>
          hp1NL (Finset.mem_filter.mpr ⟨hp1Q, h1, by rw [h1_0]; exact Even.zero⟩)
        rcases hk1_odd with ⟨r, hr⟩; omega
      rw [(hphi_eq p₁ hp₁).1 h1_0 hk1_3] at heq
      have hc1 := phiCaseA_mem_and_cards p₁ hp1Q h1_0 hk1_3
      by_cases h2_0 : (partsOfParity .even p₂).card = 0
      · have hk2_3 : 3 ≤ (partsOfParity .odd p₂).card := by
          have hne1 : (partsOfParity .odd p₂).card ≠ 1 := fun h1 =>
            hp2NL (Finset.mem_filter.mpr ⟨hp2Q, h1, by rw [h2_0]; exact Even.zero⟩)
          rcases hk2_odd with ⟨r, hr⟩; omega
        rw [(hphi_eq p₂ hp₂).1 h2_0 hk2_3] at heq
        exact caseA_inj hp1Q hp2Q h1_0 h2_0 hk1_3 hk2_3 heq
      · by_cases h2_odd : Odd (partsOfParity .even p₂).card
        · rw [(hphi_eq p₂ hp₂).2.1 h2_0 h2_odd] at heq
          have hc2 := phiCaseB_mem_and_cards p₂ hp2Q h2_odd
          have h := congrArg (fun q => (partsOfParity .even q).card) heq
          rcases hk1_odd with ⟨a, ha⟩; rcases hk2_odd with ⟨b, hb⟩; omega
        · have h2_ev : Even (partsOfParity .even p₂).card := Nat.not_odd_iff_even.mp h2_odd
          have h2_2 : 2 ≤ (partsOfParity .even p₂).card := by rcases h2_ev with ⟨r, hr⟩; omega
          have hk2_3 : 3 ≤ (partsOfParity .odd p₂).card := by
            have hne1 : (partsOfParity .odd p₂).card ≠ 1 := fun h1 =>
              hp2NL (Finset.mem_filter.mpr ⟨hp2Q, h1, h2_ev⟩)
            rcases hk2_odd with ⟨r, hr⟩; omega
          rw [(hphi_eq p₂ hp₂).2.2 h2_0 h2_ev h2_2 hk2_3] at heq
          have hc2 := phiCaseC_mem_and_cards p₂ hp2Q h2_ev h2_2 hk2_3
          have h := congrArg (fun q => (partsOfParity .odd q).card) heq
          omega
    · by_cases h1_odd : Odd (partsOfParity .even p₁).card
      · rw [(hphi_eq p₁ hp₁).2.1 h1_0 h1_odd] at heq
        have hc1 := phiCaseB_mem_and_cards p₁ hp1Q h1_odd
        by_cases h2_0 : (partsOfParity .even p₂).card = 0
        · have hk2_3 : 3 ≤ (partsOfParity .odd p₂).card := by
            have hne1 : (partsOfParity .odd p₂).card ≠ 1 := fun h1 =>
              hp2NL (Finset.mem_filter.mpr ⟨hp2Q, h1, by rw [h2_0]; exact Even.zero⟩)
            rcases hk2_odd with ⟨r, hr⟩; omega
          rw [(hphi_eq p₂ hp₂).1 h2_0 hk2_3] at heq
          have hc2 := phiCaseA_mem_and_cards p₂ hp2Q h2_0 hk2_3
          have h := congrArg (fun q => (partsOfParity .even q).card) heq
          rcases hk1_odd with ⟨a, ha⟩; rcases hk2_odd with ⟨b, hb⟩; omega
        · by_cases h2_odd : Odd (partsOfParity .even p₂).card
          · rw [(hphi_eq p₂ hp₂).2.1 h2_0 h2_odd] at heq
            exact caseB_inj hp1Q hp2Q h1_odd h2_odd heq
          · have h2_ev : Even (partsOfParity .even p₂).card := Nat.not_odd_iff_even.mp h2_odd
            have h2_2 : 2 ≤ (partsOfParity .even p₂).card := by rcases h2_ev with ⟨r, hr⟩; omega
            have hk2_3 : 3 ≤ (partsOfParity .odd p₂).card := by
              have hne1 : (partsOfParity .odd p₂).card ≠ 1 := fun h1 =>
                hp2NL (Finset.mem_filter.mpr ⟨hp2Q, h1, h2_ev⟩)
              rcases hk2_odd with ⟨r, hr⟩; omega
            rw [(hphi_eq p₂ hp₂).2.2 h2_0 h2_ev h2_2 hk2_3] at heq
            have hc2 := phiCaseC_mem_and_cards p₂ hp2Q h2_ev h2_2 hk2_3
            have h := congrArg (fun q => (partsOfParity .even q).card) heq
            rcases hk1_odd with ⟨a, ha⟩; rcases hk2_odd with ⟨b, hb⟩; omega
      · have h1_ev : Even (partsOfParity .even p₁).card := Nat.not_odd_iff_even.mp h1_odd
        have h1_2 : 2 ≤ (partsOfParity .even p₁).card := by rcases h1_ev with ⟨r, hr⟩; omega
        have hk1_3 : 3 ≤ (partsOfParity .odd p₁).card := by
          have hne1 : (partsOfParity .odd p₁).card ≠ 1 := fun h1 =>
            hp1NL (Finset.mem_filter.mpr ⟨hp1Q, h1, h1_ev⟩)
          rcases hk1_odd with ⟨r, hr⟩; omega
        rw [(hphi_eq p₁ hp₁).2.2 h1_0 h1_ev h1_2 hk1_3] at heq
        have hc1 := phiCaseC_mem_and_cards p₁ hp1Q h1_ev h1_2 hk1_3
        by_cases h2_0 : (partsOfParity .even p₂).card = 0
        · have hk2_3 : 3 ≤ (partsOfParity .odd p₂).card := by
            have hne1 : (partsOfParity .odd p₂).card ≠ 1 := fun h1 =>
              hp2NL (Finset.mem_filter.mpr ⟨hp2Q, h1, by rw [h2_0]; exact Even.zero⟩)
            rcases hk2_odd with ⟨r, hr⟩; omega
          rw [(hphi_eq p₂ hp₂).1 h2_0 hk2_3] at heq
          have hc2 := phiCaseA_mem_and_cards p₂ hp2Q h2_0 hk2_3
          have h := congrArg (fun q => (partsOfParity .odd q).card) heq
          omega
        · by_cases h2_odd : Odd (partsOfParity .even p₂).card
          · rw [(hphi_eq p₂ hp₂).2.1 h2_0 h2_odd] at heq
            have hc2 := phiCaseB_mem_and_cards p₂ hp2Q h2_odd
            have h := congrArg (fun q => (partsOfParity .even q).card) heq
            rcases hk1_odd with ⟨a, ha⟩; rcases hk2_odd with ⟨b, hb⟩; omega
          · have h2_ev : Even (partsOfParity .even p₂).card := Nat.not_odd_iff_even.mp h2_odd
            have h2_2 : 2 ≤ (partsOfParity .even p₂).card := by rcases h2_ev with ⟨r, hr⟩; omega
            have hk2_3 : 3 ≤ (partsOfParity .odd p₂).card := by
              have hne1 : (partsOfParity .odd p₂).card ≠ 1 := fun h1 =>
                hp2NL (Finset.mem_filter.mpr ⟨hp2Q, h1, h2_ev⟩)
              rcases hk2_odd with ⟨r, hr⟩; omega
            rw [(hphi_eq p₂ hp₂).2.2 h2_0 h2_ev h2_2 hk2_3] at heq
            exact caseC_inj hp1Q hp2Q h1_ev h2_ev h1_2 h2_2 hk1_3 hk2_3 heq

/-! ### Section 2: Exact Gap-Coordinate Fiber Counts -/

private theorem two_mul_sum_fin_val (n : ℕ) :
    2 * (∑ i : Fin n, i.1) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring

private theorem sum_fin_succ_eq_tri (n : ℕ) :
    (∑ i : Fin n, (i.1 + 1)) = n * (n + 1) / 2 := by
  have h2 : 2 * (∑ i : Fin n, (i.1 + 1)) = n * (n + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, mul_add, two_mul_sum_fin_val]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring
  exact Nat.eq_div_of_mul_eq_right (by decide) h2

private theorem decVecEquivGapVec_symm_step {L m : ℕ}
    (g : {g : Fin L → ℕ // (∑ j : Fin L, (j.1 + 1) * g j) = m})
    (i : Fin L) (hi : i.1 + 1 < L) :
    ((decVecEquivGapVec L m).symm g).1 i =
      g.1 i + ((decVecEquivGapVec L m).symm g).1 ⟨i.1 + 1, hi⟩ := by
  have hr := congrFun (congrArg Subtype.val ((decVecEquivGapVec L m).right_inv g)) i
  change (if h : i.1 + 1 < L then
      ((decVecEquivGapVec L m).symm g).1 i - ((decVecEquivGapVec L m).symm g).1 ⟨i.1 + 1, h⟩
    else ((decVecEquivGapVec L m).symm g).1 i) = g.1 i at hr
  rw [dite_eq_left hi] at hr
  have hle := ((decVecEquivGapVec L m).symm g).2.1 i hi
  omega

private theorem decVecEquivGapVec_symm_last {L m : ℕ}
    (g : {g : Fin L → ℕ // (∑ j : Fin L, (j.1 + 1) * g j) = m})
    (i : Fin L) (hi : ¬ i.1 + 1 < L) :
    ((decVecEquivGapVec L m).symm g).1 i = g.1 i := by
  have hr := congrFun (congrArg Subtype.val ((decVecEquivGapVec L m).right_inv g)) i
  change (if h : i.1 + 1 < L then
      ((decVecEquivGapVec L m).symm g).1 i - ((decVecEquivGapVec L m).symm g).1 ⟨i.1 + 1, h⟩
    else ((decVecEquivGapVec L m).symm g).1 i) = g.1 i at hr
  rw [dite_eq_right hi] at hr
  exact hr

private theorem antitone_of_step {L : ℕ} {v : Fin L → ℕ}
    (hv : ∀ i : Fin L, (hi : i.1 + 1 < L) → v ⟨i.1 + 1, hi⟩ ≤ v i) : Antitone v := by
  intro a b hab
  have haux : ∀ d (x : ℕ) (hx : x + d < L), v ⟨x + d, hx⟩ ≤ v ⟨x, by omega⟩ := by
    intro d
    induction d with
    | zero => intro x hx; exact le_rfl
    | succ d ih => intro x hx; exact (hv ⟨x + d, by omega⟩ hx).trans (ih x (by omega))
  have h1 : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin L) = b := Fin.ext (by dsimp; omega)
  have h2 : (⟨a.1, a.2⟩ : Fin L) = a := Fin.ext rfl
  have hres := haux (b.1 - a.1) a.1 (by omega)
  rwa [h1, h2] at hres

private theorem mkParityPartition_mem_Q_od_eu {n ℓ k : ℕ} (o : Fin k → ℕ) (e : Fin ℓ → ℕ)
    (ho_pos : ∀ j, 0 < o j) (he_pos : ∀ i, 0 < e i)
    (hsum : (∑ j : Fin k, o j) + (∑ i : Fin ℓ, e i) = n)
    (ho_odd : ∀ j, Odd (o j)) (he_even : ∀ i, Even (e i))
    (hk : 1 ≤ k)
    (ho_sdec : ∀ j : Fin k, (hj : j.1 + 1 < k) → o ⟨j.1 + 1, hj⟩ < o j)
    (hsep : ∀ i j, o j < e i)
    (ho_ge3 : ∀ j, 3 ≤ o j) :
    mkParityPartition o e ho_pos he_pos hsum ∈ Q_od_eu .andrews n := by
  have hL := partsOfParity_odd_mkParityPartition o e ho_pos he_pos hsum ho_odd he_even
  have hU := partsOfParity_even_mkParityPartition o e ho_pos he_pos hsum ho_odd he_even
  simp only [Q_od_eu, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    separatedPred, Parity.flip_odd, satisfiesMult_unrestricted, satisfiesMult_distinct,
    forall_const, reduceCtorEq, false_and, not_false_eq_true, ne_eq, hU, hL]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Multiset.coe_nodup.mpr (List.nodup_ofFn.mpr (strictAnti_of_step ho_sdec).injective)
  · intro u hu l hl
    rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hu) with ⟨i, rfl⟩
    rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hl) with ⟨j, rfl⟩
    exact hsep i j
  · intro h1
    simp only [mkParityPartition, Multiset.mem_add, Multiset.mem_coe, List.mem_ofFn] at h1
    rcases h1 with ⟨j, hj⟩ | ⟨i, hi⟩
    · have h3 := ho_ge3 j; omega
    · have hlt := hsep i ⟨0, by omega⟩
      have h3 := ho_ge3 ⟨0, by omega⟩
      omega
  · intro h0
    have hc := congrArg Multiset.card h0
    simp at hc
    omega

private theorem q_ed_ou_evenVec_sdec {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Q_ed_ou .andrews n) (i : Fin (partsOfParity .even p).card)
    (hi : i.1 + 1 < (partsOfParity .even p).card) :
    evenVec p ⟨i.1 + 1, hi⟩ < evenVec p i := by
  simp only [Q_ed_ou, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    separatedPred, Parity.flip_even, satisfiesMult_unrestricted, satisfiesMult_distinct,
    forall_const, reduceCtorEq, and_false, not_false_eq_true, ne_eq] at hp
  exact (sortedListEquiv_nodup_iff _ ⟨partsOfParity .even p, rfl⟩).mp hp.1 i hi

private theorem q_ed_ou_evenVec_lt_oddVec {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Q_ed_ou .andrews n) (j : Fin (partsOfParity .odd p).card)
    (i : Fin (partsOfParity .even p).card) :
    evenVec p i < oddVec p j := by
  simp only [Q_ed_ou, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    separatedPred, Parity.flip_even, satisfiesMult_unrestricted, satisfiesMult_distinct,
    forall_const, reduceCtorEq, and_false, not_false_eq_true, ne_eq] at hp
  exact hp.2.1 (oddVec p j) (oddVec_mem p j) (evenVec p i) (evenVec_mem p i)

private theorem q_ed_ou_even_card_pos {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Q_ed_ou .andrews n) : 1 ≤ (partsOfParity .even p).card := by
  simp only [Q_ed_ou, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    separatedPred, Parity.flip_even, satisfiesMult_unrestricted, satisfiesMult_distinct,
    forall_const, reduceCtorEq, and_false, not_false_eq_true, ne_eq] at hp
  exact Nat.one_le_iff_ne_zero.mpr fun hc => hp.2.2.2 (Multiset.card_eq_zero.mp hc)

/-- Minimum `m` for a partition in `Q_od_eu .andrews (2 * m + 1)` with `ℓ` even parts
and `2 * j + 1` odd parts. -/
def E_od (ℓ j : ℕ) : ℕ :=
  (if ℓ = 0 then 0 else (2 * j + 2) * ℓ) + (2 * j + 1) * (j + 1) + j

private def gmin_od (ℓ j : ℕ) : Fin (ℓ + (2 * j + 1)) → ℕ :=
  fun i => if ℓ ≤ i.1 + 1 then 1 else 0

private theorem sum_gmin_od (ℓ j : ℕ) :
    (∑ i : Fin (ℓ + (2 * j + 1)), (i.1 + 1) * gmin_od ℓ j i) + j = E_od ℓ j := by
  unfold gmin_od E_od
  by_cases hℓ : ℓ = 0
  · subst hℓ
    simp only [zero_add, zero_le, ↓reduceIte, mul_one, sum_fin_succ_eq_tri]
    have hmul : (2 * j + 1) * (2 * j + 1 + 1) / 2 = (2 * j + 1) * (j + 1) := by
      have : (2 * j + 1) * (2 * j + 1 + 1) = 2 * ((2 * j + 1) * (j + 1)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by decide)]
    rw [hmul]
  · rw [ite_eq_right hℓ]
    have hfilt :
        (∑ i : Fin (ℓ + (2 * j + 1)), (i.1 + 1) * if ℓ ≤ i.1 + 1 then 1 else 0) =
          ∑ r : Fin (2 * j + 2), (ℓ + r.1) := by
      have h1 :
          (∑ i : Fin (ℓ + (2 * j + 1)), (i.1 + 1) * if ℓ ≤ i.1 + 1 then 1 else 0) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (ℓ + (2 * j + 1)) => ℓ ≤ i.1 + 1), (i.1 + 1) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      rw [h1]
      refine Finset.sum_bij (fun i _ => ⟨i.1 + 1 - ℓ, by have := i.2; omega⟩) ?hi ?inj ?surj ?eq
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ h
        have h1' := (Finset.mem_filter.mp hi₁).2
        have h2' := (Finset.mem_filter.mp hi₂).2
        have hv := congrArg Fin.val h
        dsimp only at hv
        exact Fin.ext (by omega)
      · intro r _
        refine ⟨⟨ℓ - 1 + r.1, by omega⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · exact Fin.ext (by dsimp; omega)
      · intro i hi
        have h' := (Finset.mem_filter.mp hi).2
        dsimp only; omega
    rw [hfilt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    have hsum_r : (∑ r : Fin (2 * j + 2), r.1) = (2 * j + 1) * (j + 1) := by
      have h2 := two_mul_sum_fin_val (2 * j + 2)
      have hsub : 2 * j + 2 - 1 = 2 * j + 1 := by omega
      have hmul : (2 * j + 2) * (2 * j + 2 - 1) = 2 * ((2 * j + 1) * (j + 1)) := by
        rw [hsub]; ring
      omega
    rw [hsum_r]

/-- Helper: sum of a split vector `Fin (a + b) → ℕ`. -/
private theorem sum_fin_add_split {a b : ℕ} (f : Fin (a + b) → ℕ) :
    (∑ i : Fin (a + b), f i) =
      (∑ i : Fin a, f ⟨i.1, by omega⟩) + (∑ r : Fin b, f ⟨a + r.1, by omega⟩) := by
  rw [Fin.sum_univ_add]
  rfl

/-- Exact fiber count for `Q_od_eu .andrews (2 * m + 1)` with `ℓ` even parts and `2 * j + 1` odd parts. -/
theorem card_Q_od_eu_fiber (m ℓ j : ℕ) :
    ((Q_od_eu .andrews (2 * m + 1)).filter fun p =>
      (partsOfParity .even p).card = ℓ ∧ (partsOfParity .odd p).card = 2 * j + 1).card =
    if E_od ℓ j ≤ m then boundedPartCount (ℓ + (2 * j + 1)) (m - E_od ℓ j) else 0 := by
  set S := (Q_od_eu .andrews (2 * m + 1)).filter fun p =>
    (partsOfParity .even p).card = ℓ ∧ (partsOfParity .odd p).card = 2 * j + 1
  let L := ℓ + (2 * j + 1)
  have hsum_min : (∑ i : Fin L, (i.1 + 1) * gmin_od ℓ j i) + j = E_od ℓ j := sum_gmin_od ℓ j
  let toVec : ∀ p ∈ S, Fin L → ℕ := fun p hp i =>
    if h : i.1 < ℓ then evenVec p ⟨i.1, by have := (Finset.mem_filter.mp hp).2.1; omega⟩ / 2
    else oddVec p ⟨i.1 - ℓ, by have := (Finset.mem_filter.mp hp).2.2; omega⟩ / 2
  have hvec_props : ∀ p (hp : p ∈ S),
      (∀ i : Fin L, (hi : i.1 + 1 < L) → toVec p hp ⟨i.1 + 1, hi⟩ ≤ toVec p hp i) ∧
      (∑ i : Fin L, toVec p hp i) + j = m ∧
      (∀ i : Fin L, gmin_od ℓ j i ≤
        if h : i.1 + 1 < L then toVec p hp i - toVec p hp ⟨i.1 + 1, h⟩ else toVec p hp i) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpQ, hℓc, hkc⟩
    have hstep : ∀ i : Fin L, (hi : i.1 + 1 < L) →
        toVec p hp ⟨i.1 + 1, hi⟩ + (if ℓ ≤ i.1 + 1 then 1 else 0) ≤ toVec p hp i := by
      intro i hi
      dsimp only [toVec]
      by_cases h1 : i.1 + 1 < ℓ
      · have h2 : i.1 < ℓ := by omega
        have h3 : ¬ ℓ ≤ i.1 + 1 := by omega
        simp only [dite_eq_left h1, dite_eq_left h2, ite_eq_right h3, add_zero]
        have hle : evenVec p ⟨i.1 + 1, by omega⟩ ≤ evenVec p ⟨i.1, by omega⟩ :=
          evenVec_dec p ⟨i.1, by omega⟩ (by dsimp; omega)
        omega
      · have h3 : ℓ ≤ i.1 + 1 := by omega
        rw [dite_eq_right h1, ite_eq_left h3]
        by_cases h2 : i.1 < ℓ
        · rw [dite_eq_left h2]
          have hlt := q_od_eu_oddVec_lt_evenVec hpQ ⟨i.1, by omega⟩ ⟨i.1 + 1 - ℓ, by omega⟩
          rcases evenVec_even p ⟨i.1, by omega⟩ with ⟨re, hre⟩
          rcases oddVec_odd p ⟨i.1 + 1 - ℓ, by omega⟩ with ⟨ro, hro⟩
          omega
        · rw [dite_eq_right h2]
          have hlt : oddVec p ⟨(i.1 - ℓ) + 1, by omega⟩ < oddVec p ⟨i.1 - ℓ, by omega⟩ :=
            q_od_eu_oddVec_sdec hpQ ⟨i.1 - ℓ, by omega⟩ (by dsimp; omega)
          have hidx : (⟨i.1 + 1 - ℓ, by omega⟩ : Fin (partsOfParity .odd p).card) =
              ⟨(i.1 - ℓ) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]
          rcases oddVec_odd p ⟨i.1 - ℓ, by omega⟩ with ⟨r1, hr1⟩
          rcases oddVec_odd p ⟨(i.1 - ℓ) + 1, by omega⟩ with ⟨r2, hr2⟩
          omega
    have hdec : ∀ i : Fin L, (hi : i.1 + 1 < L) → toVec p hp ⟨i.1 + 1, hi⟩ ≤ toVec p hp i := by
      intro i hi; have := hstep i hi; omega
    have hsum_v : (∑ i : Fin L, toVec p hp i) + j = m := by
      have htot := evenVec_sum_add_oddVec_sum p
      have hE2 : 2 * (∑ i : Fin ℓ, evenVec p ⟨i.1, by omega⟩ / 2) =
          ∑ i : Fin (partsOfParity .even p).card, evenVec p i := by
        rw [Finset.mul_sum]
        refine Eq.trans ?_ (Fintype.sum_equiv (finCongr hℓc.symm) _ _ fun _ => rfl)
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases evenVec_even p ⟨i.1, by omega⟩ with ⟨r, hr⟩
        change 2 * (evenVec p ⟨i.1, by omega⟩ / 2) = evenVec p ⟨i.1, by omega⟩
        omega
      have hO2 : 2 * (∑ r : Fin (2 * j + 1), oddVec p ⟨r.1, by omega⟩ / 2) + (2 * j + 1) =
          ∑ r : Fin (partsOfParity .odd p).card, oddVec p r := by
        rw [Finset.mul_sum]
        have hadd : (∑ r : Fin (2 * j + 1), 2 * (oddVec p ⟨r.1, by omega⟩ / 2)) + (2 * j + 1) =
            ∑ r : Fin (2 * j + 1), (2 * (oddVec p ⟨r.1, by omega⟩ / 2) + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
        rw [hadd]
        refine Eq.trans ?_ (Fintype.sum_equiv (finCongr hkc.symm) _ _ fun _ => rfl)
        refine Finset.sum_congr rfl fun r _ => ?_
        rcases oddVec_odd p ⟨r.1, by omega⟩ with ⟨x, hx⟩
        change 2 * (oddVec p ⟨r.1, by omega⟩ / 2) + 1 = oddVec p ⟨r.1, by omega⟩
        omega
      have hsplit : (∑ i : Fin L, toVec p hp i) =
          (∑ i : Fin ℓ, evenVec p ⟨i.1, by omega⟩ / 2) +
          (∑ r : Fin (2 * j + 1), oddVec p ⟨r.1, by omega⟩ / 2) := by
        rw [sum_fin_add_split]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => by simp [toVec, i.2]
        · refine Finset.sum_congr rfl fun r _ => by
            have hnot : ¬ ℓ + r.1 < ℓ := by omega
            have hsub : ℓ + r.1 - ℓ = r.1 := by omega
            simp only [toVec, dite_eq_right hnot, hsub]
      omega
    have hgmin : ∀ i : Fin L, gmin_od ℓ j i ≤
        if h : i.1 + 1 < L then toVec p hp i - toVec p hp ⟨i.1 + 1, h⟩ else toVec p hp i := by
      intro i
      unfold gmin_od
      by_cases hlt : i.1 + 1 < L
      · rw [dite_eq_left hlt]
        have := hstep i hlt
        split_ifs at this ⊢ <;> omega
      · rw [dite_eq_right hlt, ite_eq_left (by omega)]
        dsimp only [toVec]
        have hnot : ¬ i.1 < ℓ := by omega
        rw [dite_eq_right hnot]
        have h3 := q_od_eu_oddVec_ge_3 hpQ ⟨i.1 - ℓ, by omega⟩
        omega
    exact ⟨hdec, hsum_v, hgmin⟩
  by_cases hEm : E_od ℓ j ≤ m
  · rw [ite_eq_left hEm, ← card_boundedSubtype_eq L (m - E_od ℓ j), ← Fintype.card_coe]
    have hE_le : (∑ i : Fin L, (i.1 + 1) * gmin_od ℓ j i) ≤ m - j := by omega
    have hsub_eq : m - j - ∑ i : Fin L, (i.1 + 1) * gmin_od ℓ j i = m - E_od ℓ j := by omega
    let toGap : {p // p ∈ S} →
        {g : Fin L → ℕ // (∀ i : Fin L, gmin_od ℓ j i ≤ g i) ∧ (∑ i : Fin L, (i.1 + 1) * g i) = m - j} :=
      fun p =>
        let hpv := hvec_props p.1 p.2
        let g := decVecEquivGapVec L (m - j) ⟨toVec p.1 p.2, ⟨hpv.1, by omega⟩⟩
        ⟨g.1, ⟨hpv.2.2, g.2⟩⟩
    have hbij : Function.Bijective toGap := by
      constructor
      · intro p₁ p₂ heq
        have hval : (toGap p₁).1 = (toGap p₂).1 := congrArg Subtype.val heq
        have hg_eq : (decVecEquivGapVec L (m - j) ⟨toVec p₁.1 p₁.2, ⟨(hvec_props p₁.1 p₁.2).1, by have := (hvec_props p₁.1 p₁.2).2.1; omega⟩⟩) =
            (decVecEquivGapVec L (m - j) ⟨toVec p₂.1 p₂.2, ⟨(hvec_props p₂.1 p₂.2).1, by have := (hvec_props p₂.1 p₂.2).2.1; omega⟩⟩) :=
          Subtype.ext hval
        have hv_eq : toVec p₁.1 p₁.2 = toVec p₂.1 p₂.2 :=
          congrArg Subtype.val ((decVecEquivGapVec L (m - j)).injective hg_eq)
        have hℓ1 := (Finset.mem_filter.mp p₁.2).2.1
        have hk1 := (Finset.mem_filter.mp p₁.2).2.2
        have hℓ2 := (Finset.mem_filter.mp p₂.2).2.1
        have hk2 := (Finset.mem_filter.mp p₂.2).2.2
        apply Subtype.ext
        refine partition_ext_of_sorted_eq (by omega) (by omega) (fun i => ?_) (fun r => ?_)
        · have hi := congrFun hv_eq ⟨i.1, by omega⟩
          dsimp only [toVec] at hi
          rw [dite_eq_left (by omega), dite_eq_left (by omega)] at hi
          have hfin : (⟨i.1, by omega⟩ : Fin (partsOfParity .even p₁.1).card) = i := Fin.ext rfl
          rw [hfin] at hi
          rcases evenVec_even p₁.1 i with ⟨a, ha⟩
          rcases evenVec_even p₂.1 ⟨i.1, by omega⟩ with ⟨b, hb⟩
          omega
        · have hr := congrFun hv_eq ⟨ℓ + r.1, by omega⟩
          dsimp only [toVec] at hr
          have hnot : ¬ ℓ + r.1 < ℓ := by omega
          have hsub : ℓ + r.1 - ℓ = r.1 := by omega
          rw [dite_eq_right hnot, dite_eq_right hnot] at hr
          simp only [hsub] at hr
          have hfin : (⟨r.1, by omega⟩ : Fin (partsOfParity .odd p₁.1).card) = r := Fin.ext rfl
          rw [hfin] at hr
          rcases oddVec_odd p₁.1 r with ⟨a, ha⟩
          rcases oddVec_odd p₂.1 ⟨r.1, by omega⟩ with ⟨b, hb⟩
          omega
      · intro g
        let v := (decVecEquivGapVec L (m - j)).symm ⟨g.1, g.2.2⟩
        have hv_anti : Antitone v.1 := antitone_of_step v.2.1
        have hv_ge1_last : 1 ≤ v.1 ⟨L - 1, by omega⟩ := by
          have hlast := decVecEquivGapVec_symm_last ⟨g.1, g.2.2⟩ ⟨L - 1, by omega⟩ (by dsimp; omega)
          have hg := g.2.1 ⟨L - 1, by omega⟩
          unfold gmin_od at hg; dsimp only at hg; rw [ite_eq_left (by omega)] at hg
          change v.1 ⟨L - 1, by omega⟩ = g.1 ⟨L - 1, by omega⟩ at hlast
          omega
        let e : Fin ℓ → ℕ := fun i => 2 * v.1 ⟨i.1, by omega⟩
        let o : Fin (2 * j + 1) → ℕ := fun r => 2 * v.1 ⟨ℓ + r.1, by omega⟩ + 1
        have ho_ge3 : ∀ r, 3 ≤ o r := fun r => by
          have hle : v.1 ⟨L - 1, by omega⟩ ≤ v.1 ⟨ℓ + r.1, by omega⟩ :=
            hv_anti (by show ℓ + r.1 ≤ L - 1; omega)
          dsimp [o]; omega
        have hsep : ∀ i r, o r < e i := fun i r => by
          have hℓpos : 1 ≤ ℓ := by have := i.2; omega
          have h1 : v.1 ⟨ℓ - 1, by omega⟩ ≤ v.1 ⟨i.1, by omega⟩ :=
            hv_anti (by show i.1 ≤ ℓ - 1; omega)
          have h2 : v.1 ⟨ℓ + r.1, by omega⟩ ≤ v.1 ⟨ℓ, by omega⟩ :=
            hv_anti (by show ℓ ≤ ℓ + r.1; omega)
          have hgap := decVecEquivGapVec_symm_step ⟨g.1, g.2.2⟩ ⟨ℓ - 1, by omega⟩ (by dsimp; omega)
          have hidx : (⟨ℓ - 1 + 1, by omega⟩ : Fin L) = ⟨ℓ, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx] at hgap
          have hg := g.2.1 ⟨ℓ - 1, by omega⟩
          unfold gmin_od at hg; dsimp only at hg; rw [ite_eq_left (by omega)] at hg
          change v.1 ⟨ℓ - 1, by omega⟩ = g.1 ⟨ℓ - 1, by omega⟩ + v.1 ⟨ℓ, by omega⟩ at hgap
          dsimp [o, e]; omega
        have ho_sdec : ∀ r : Fin (2 * j + 1), (hr : r.1 + 1 < 2 * j + 1) →
            o ⟨r.1 + 1, hr⟩ < o r := fun r hr => by
          have hgap := decVecEquivGapVec_symm_step ⟨g.1, g.2.2⟩ ⟨ℓ + r.1, by omega⟩ (by dsimp; omega)
          have hidx : (⟨ℓ + r.1 + 1, by omega⟩ : Fin L) = ⟨ℓ + (r.1 + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at hgap
          have hg := g.2.1 ⟨ℓ + r.1, by omega⟩
          unfold gmin_od at hg; dsimp only at hg; rw [ite_eq_left (by omega)] at hg
          change v.1 ⟨ℓ + r.1, by omega⟩ = g.1 ⟨ℓ + r.1, by omega⟩ + v.1 ⟨ℓ + (r.1 + 1), by omega⟩ at hgap
          dsimp [o]; omega
        have hsum_p : (∑ r : Fin (2 * j + 1), o r) + (∑ i : Fin ℓ, e i) = 2 * m + 1 := by
          have hsplit : (∑ i : Fin L, v.1 i) =
              (∑ i : Fin ℓ, v.1 ⟨i.1, by omega⟩) + (∑ r : Fin (2 * j + 1), v.1 ⟨ℓ + r.1, by omega⟩) :=
            sum_fin_add_split v.1
          have hsum_e : (∑ i : Fin ℓ, e i) = 2 * ∑ i : Fin ℓ, v.1 ⟨i.1, by omega⟩ := by
            rw [Finset.mul_sum]
          have hsum_o : (∑ r : Fin (2 * j + 1), o r) =
              2 * (∑ r : Fin (2 * j + 1), v.1 ⟨ℓ + r.1, by omega⟩) + (2 * j + 1) := by
            simp only [o, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          have hvm := v.2.2
          omega
        have ho_pos : ∀ r, 0 < o r := fun r => by have := ho_ge3 r; omega
        have he_pos : ∀ i, 0 < e i := fun i => by
          have := hsep i ⟨0, by omega⟩; have := ho_ge3 ⟨0, by omega⟩; omega
        let p := mkParityPartition o e ho_pos he_pos hsum_p
        have hU := partsOfParity_even_mkParityPartition o e ho_pos he_pos hsum_p
          (fun r => ⟨v.1 ⟨ℓ + r.1, by omega⟩, rfl⟩) (fun i => ⟨v.1 ⟨i.1, by omega⟩, by dsimp [e]; omega⟩)
        have hL' := partsOfParity_odd_mkParityPartition o e ho_pos he_pos hsum_p
          (fun r => ⟨v.1 ⟨ℓ + r.1, by omega⟩, rfl⟩) (fun i => ⟨v.1 ⟨i.1, by omega⟩, by dsimp [e]; omega⟩)
        have hcE : (partsOfParity .even p).card = ℓ := by simp [p, hU]
        have hcO : (partsOfParity .odd p).card = 2 * j + 1 := by simp [p, hL']
        have hpS : p ∈ S := by
          refine Finset.mem_filter.mpr ⟨?_, hcE, hcO⟩
          exact mkParityPartition_mem_Q_od_eu o e ho_pos he_pos hsum_p
            (fun r => ⟨v.1 ⟨ℓ + r.1, by omega⟩, rfl⟩)
            (fun i => ⟨v.1 ⟨i.1, by omega⟩, by dsimp [e]; omega⟩)
            (by omega) ho_sdec hsep ho_ge3
        refine ⟨⟨p, hpS⟩, ?_⟩
        apply Subtype.ext
        have he_dec : ∀ i : Fin ℓ, (hi : i.1 + 1 < ℓ) → e ⟨i.1 + 1, hi⟩ ≤ e i := fun i hi => by
          have h : v.1 ⟨i.1 + 1, by omega⟩ ≤ v.1 ⟨i.1, by omega⟩ := v.2.1 ⟨i.1, by omega⟩ (by dsimp; omega)
          dsimp [e]; omega
        have ho_dec : ∀ r : Fin (2 * j + 1), (hr : r.1 + 1 < 2 * j + 1) → o ⟨r.1 + 1, hr⟩ ≤ o r := fun r hr =>
          le_of_lt (ho_sdec r hr)
        have hvec_eq : toVec p hpS = v.1 := by
          funext i
          dsimp only [toVec]
          split_ifs with h
          · unfold evenVec
            rw [sortedListEquiv_congr_card hcE ⟨partsOfParity .even p, rfl⟩
              ⟨(List.ofFn e : Multiset ℕ), by simp⟩ hU ⟨i.1, by omega⟩,
              sortedListEquiv_ofFn_eq e he_dec (by simp)]
            dsimp [e]; omega
          · unfold oddVec
            rw [sortedListEquiv_congr_card hcO ⟨partsOfParity .odd p, rfl⟩
              ⟨(List.ofFn o : Multiset ℕ), by simp⟩ hL' ⟨i.1 - ℓ, by omega⟩,
              sortedListEquiv_ofFn_eq o ho_dec (by simp)]
            have hidx : (⟨ℓ + (i.1 - ℓ), by omega⟩ : Fin L) = i := Fin.ext (by dsimp; omega)
            dsimp [o]; rw [hidx]; omega
        have hsub :
            (⟨toVec p hpS, ⟨(hvec_props p hpS).1, by have := (hvec_props p hpS).2.1; omega⟩⟩ :
              {v : Fin L → ℕ // (∀ i : Fin L, (hi : i.1 + 1 < L) → v ⟨i.1 + 1, hi⟩ ≤ v i) ∧
                (∑ i : Fin L, v i) = m - j}) = v := Subtype.ext hvec_eq
        dsimp only [toGap]
        rw [hsub]
        exact congrArg Subtype.val ((decVecEquivGapVec L (m - j)).apply_symm_apply ⟨g.1, g.2.2⟩)
    let e1 := Equiv.ofBijective toGap hbij
    let e2 := gapShiftEquiv L (m - j) (gmin_od ℓ j) hE_le
    let e3 : {g : Fin L → ℕ // (∑ i : Fin L, (i.1 + 1) * g i) = m - j - ∑ i : Fin L, (i.1 + 1) * gmin_od ℓ j i} ≃
        {g : Fin L → ℕ // (∑ i : Fin L, (i.1 + 1) * g i) = m - E_od ℓ j} :=
      Equiv.subtypeEquivRight fun _ => by rw [hsub_eq]
    let e4 := gapVecEquivBoundedPart L (m - E_od ℓ j)
    exact Fintype.card_congr ((e1.trans e2).trans (e3.trans e4))
  · rw [ite_eq_right hEm]
    suffices hS : S = ∅ by rw [hS, Finset.card_empty]
    ext p
    simp only [Finset.notMem_empty, iff_false]
    intro hp
    have hpv := hvec_props p hp
    let g := decVecEquivGapVec L (m - j) ⟨toVec p hp, ⟨hpv.1, by omega⟩⟩
    have hle_sum : (∑ i : Fin L, (i.1 + 1) * gmin_od ℓ j i) ≤ ∑ i : Fin L, (i.1 + 1) * g.1 i :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hpv.2.2 i)
    rw [g.2] at hle_sum
    omega

/-- Exact gap-coordinate formula for `(leftoverOdd m).card` (`m ≥ 1`). -/
theorem leftoverOdd_card (m : ℕ) (hm : 1 ≤ m) :
    (leftoverOdd m).card =
      1 + ∑ t ∈ Finset.Icc 1 m,
        if 4 * t + 1 ≤ m then boundedPartCount (2 * t + 1) (m - (4 * t + 1)) else 0 := by
  have hmaps : ∀ p ∈ leftoverOdd m, (partsOfParity .even p).card / 2 ∈ Finset.range (m + 1) := by
    intro p hp
    have hpQ := (Finset.mem_filter.mp hp).1
    have hsum := evenVec_sum_add_oddVec_sum p
    have h4 : 4 * (partsOfParity .even p).card ≤ ∑ i, evenVec p i := by
      have := Finset.sum_le_sum (s := Finset.univ)
        (f := fun _ : Fin (partsOfParity .even p).card => 4) (g := evenVec p)
        fun i _ => q_od_eu_evenVec_ge_4 hpQ i
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
    exact Finset.mem_range.mpr (by omega)
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_range_succ']
  rw [add_comm]
  congr 1
  · have hfilt0 :
        (leftoverOdd m).filter (fun p => (partsOfParity .even p).card / 2 = 0) =
        (Q_od_eu .andrews (2 * m + 1)).filter fun p =>
          (partsOfParity .even p).card = 0 ∧ (partsOfParity .odd p).card = 2 * 0 + 1 := by
      ext p
      simp only [leftoverOdd, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hpQ, hk1, ⟨r, hr⟩⟩, hdiv⟩
        exact ⟨hpQ, by omega, by omega⟩
      · rintro ⟨hpQ, h0, hk1⟩
        exact ⟨⟨hpQ, by omega, by rw [h0]; exact Even.zero⟩, by omega⟩
    rw [hfilt0, card_Q_od_eu_fiber m 0 0]
    have hE : E_od 0 0 = 1 := rfl
    rw [hE, ite_eq_left hm]
    unfold boundedPartCount
    have hIcc : Finset.Icc 1 1 = {1} := by decide
    rw [zero_add, hIcc, partCountSet_singleton_one]
  · refine Finset.sum_bij (fun t _ => t + 1) ?hi ?inj ?surj ?eq
    · intro t ht; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩
    · intro a _ b _ h; omega
    · intro t ht; rcases Finset.mem_Icc.mp ht with ⟨h1, hm'⟩
      exact ⟨t - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro t _
      set u := t + 1
      have hfiltu :
          (leftoverOdd m).filter (fun p => (partsOfParity .even p).card / 2 = u) =
          (Q_od_eu .andrews (2 * m + 1)).filter fun p =>
            (partsOfParity .even p).card = 2 * u ∧ (partsOfParity .odd p).card = 2 * 0 + 1 := by
        ext p
        simp only [leftoverOdd, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hpQ, hk1, ⟨r, hr⟩⟩, hdiv⟩
          exact ⟨hpQ, by omega, by omega⟩
        · rintro ⟨hpQ, h2u, hk1⟩
          exact ⟨⟨hpQ, by omega, ⟨u, by omega⟩⟩, by omega⟩
      rw [hfiltu, card_Q_od_eu_fiber m (2 * u) 0]
      have hE : E_od (2 * u) 0 = 4 * u + 1 := by unfold E_od; rw [ite_eq_right (by omega)]; ring
      rw [hE]

/-- Exact conjugate sum formula for `q_od_eu .andrews (2 * m + 1)`. -/
theorem q_od_eu_andrews_odd_eq_sum_bounded (m : ℕ) :
    q_od_eu .andrews (2 * m + 1) =
      ∑ ℓ ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        if E_od ℓ j ≤ m then boundedPartCount (ℓ + (2 * j + 1)) (m - E_od ℓ j) else 0 := by
  unfold q_od_eu
  have hmaps : ∀ p ∈ Q_od_eu .andrews (2 * m + 1),
      ((partsOfParity .even p).card, (partsOfParity .odd p).card / 2) ∈
        Finset.range (m + 1) ×ˢ Finset.range (m + 1) := by
    intro p hp
    have hsum := evenVec_sum_add_oddVec_sum p
    have h4 : 4 * (partsOfParity .even p).card ≤ ∑ i, evenVec p i := by
      have := Finset.sum_le_sum (s := Finset.univ)
        (f := fun _ : Fin (partsOfParity .even p).card => 4) (g := evenVec p)
        fun i _ => q_od_eu_evenVec_ge_4 hp i
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
    have h3 : 3 * (partsOfParity .odd p).card ≤ ∑ j, oddVec p j := by
      have := Finset.sum_le_sum (s := Finset.univ)
        (f := fun _ : Fin (partsOfParity .odd p).card => 3) (g := oddVec p)
        fun j _ => q_od_eu_oddVec_ge_3 hp j
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_product]
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun j _ => ?_
  have hfilt :
      (Q_od_eu .andrews (2 * m + 1)).filter
        (fun p => ((partsOfParity .even p).card, (partsOfParity .odd p).card / 2) = (ℓ, j)) =
      (Q_od_eu .andrews (2 * m + 1)).filter fun p =>
        (partsOfParity .even p).card = ℓ ∧ (partsOfParity .odd p).card = 2 * j + 1 := by
    ext p
    simp only [Finset.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨hp, h1, h2⟩
      rcases odd_card_partsOfParity_odd p with ⟨r, hr⟩
      exact ⟨hp, h1, by omega⟩
    · rintro ⟨hp, h1, h2⟩
      exact ⟨hp, h1, by omega⟩
  rw [hfilt, card_Q_od_eu_fiber m ℓ j]

/-- Minimum `m` for a partition in `Q_ed_ou .andrews (2 * m + 1)` with `2 * u + 1` odd parts
and `t ≥ 1` even parts. -/
def E_ed (u t : ℕ) : ℕ :=
  t * (2 * u + 1) + t * (t + 1) / 2 + u

private def gmin_ed (u t : ℕ) : Fin (2 * u + 1 + t) → ℕ :=
  fun i => if 2 * u + 1 ≤ i.1 then 1 else 0

private theorem sum_gmin_ed (u t : ℕ) :
    (∑ i : Fin (2 * u + 1 + t), (i.1 + 1) * gmin_ed u t i) + u = E_ed u t := by
  unfold gmin_ed E_ed
  rw [sum_fin_add_split]
  have h1 : (∑ i : Fin (2 * u + 1), (i.1 + 1) * if 2 * u + 1 ≤ i.1 then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ 2 * u + 1 ≤ i.1 := by omega
    simp [this]
  have h2 :
      (∑ r : Fin t, (2 * u + 1 + r.1 + 1) * if 2 * u + 1 ≤ 2 * u + 1 + r.1 then 1 else 0) =
        t * (2 * u + 1) + t * (t + 1) / 2 := by
    have hsimp :
        (∑ r : Fin t, (2 * u + 1 + r.1 + 1) * if 2 * u + 1 ≤ 2 * u + 1 + r.1 then 1 else 0) =
          ∑ r : Fin t, ((2 * u + 1) + (r.1 + 1)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [ite_eq_left (by omega), mul_one]; omega
    rw [hsimp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, sum_fin_succ_eq_tri]
  rw [h1, zero_add, h2]

/-- Equivalence between gap vectors with one forbidden gap `g idx = 0` and
partitions in `partsInFinset ((Icc 1 L).erase (idx.1 + 1)) m`. -/
private def gapVecEraseEquiv (L m : ℕ) (idx : Fin L) :
    {g : Fin L → ℕ // g idx = 0 ∧ (∑ j : Fin L, (j.1 + 1) * g j) = m} ≃
      {q : Nat.Partition m // q ∈ partsInFinset ((Finset.Icc 1 L).erase (idx.1 + 1)) m} where
  toFun g :=
    let p := gapVecEquivBoundedPart L m ⟨g.1, g.2.2⟩
    have hmem : p.1 ∈ partsInFinset ((Finset.Icc 1 L).erase (idx.1 + 1)) m := by
      simp only [partsInFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, Finset.mem_Icc]
      intro x hx
      refine ⟨?_, p.1.parts_pos hx, p.2 x hx⟩
      intro hEq
      have hcnt : p.1.parts.count (idx.1 + 1) = g.1 idx :=
        congrFun (congrArg Subtype.val ((gapVecEquivBoundedPart L m).left_inv ⟨g.1, g.2.2⟩)) idx
      rw [g.2.1] at hcnt
      exact (Multiset.count_eq_zero.mp hcnt) (hEq ▸ hx)
    ⟨p.1, hmem⟩
  invFun q :=
    have hle : ∀ x ∈ q.1.parts, x ≤ L := fun x hx =>
      (Finset.mem_Icc.mp (Finset.mem_erase.mp ((Finset.mem_filter.mp q.2).2 x hx)).2).2
    let g := (gapVecEquivBoundedPart L m).symm ⟨q.1, hle⟩
    have hg0 : g.1 idx = 0 := by
      dsimp only [g, gapVecEquivBoundedPart]
      refine Multiset.count_eq_zero.mpr fun hmem => ?_
      exact (Finset.mem_erase.mp ((Finset.mem_filter.mp q.2).2 (idx.1 + 1) hmem)).1 rfl
    ⟨g.1, ⟨hg0, g.2⟩⟩
  left_inv g := Subtype.ext (congrArg (fun x => x.1) ((gapVecEquivBoundedPart L m).left_inv ⟨g.1, g.2.2⟩))
  right_inv q := Subtype.ext (congrArg (fun x => x.1) ((gapVecEquivBoundedPart L m).right_inv
    ⟨q.1, fun x hx => (Finset.mem_Icc.mp (Finset.mem_erase.mp ((Finset.mem_filter.mp q.2).2 x hx)).2).2⟩))

/-- Shared equivalence for a fixed `(u, t)` fiber of `Q_ed_ou .andrews (2 * m + 1)`, optionally
restricting to middle-tie partitions (`g u = 0`) when `onlyTie = true`. -/
private theorem card_Q_ed_ou_fiber_aux (m u t : ℕ) (ht : 1 ≤ t) (onlyTie : Bool) :
    ((Q_ed_ou .andrews (2 * m + 1)).filter fun p =>
      (partsOfParity .odd p).card = 2 * u + 1 ∧ (partsOfParity .even p).card = t ∧
        (onlyTie = true → 1 ≤ u ∧ hasMidTie p)).card =
    if E_ed u t ≤ m then
      if onlyTie = true then
        if 1 ≤ u then partCountSet ((Finset.Icc 1 (2 * u + 1 + t)).erase (u + 1)) (m - E_ed u t)
        else 0
      else boundedPartCount (2 * u + 1 + t) (m - E_ed u t)
    else 0 := by
  set S := (Q_ed_ou .andrews (2 * m + 1)).filter fun p =>
    (partsOfParity .odd p).card = 2 * u + 1 ∧ (partsOfParity .even p).card = t ∧
      (onlyTie = true → 1 ≤ u ∧ hasMidTie p)
  let s := 2 * u + 1
  let L := s + t
  have hsum_min : (∑ i : Fin L, (i.1 + 1) * gmin_ed u t i) + u = E_ed u t := sum_gmin_ed u t
  let toVec : ∀ p ∈ S, Fin L → ℕ := fun p hp i =>
    if h : i.1 < s then oddVec p ⟨i.1, by have := (Finset.mem_filter.mp hp).2.1; omega⟩ / 2
    else evenVec p ⟨i.1 - s, by have := (Finset.mem_filter.mp hp).2.2.1; omega⟩ / 2
  have hvec_props : ∀ p (hp : p ∈ S),
      (∀ i : Fin L, (hi : i.1 + 1 < L) → toVec p hp ⟨i.1 + 1, hi⟩ ≤ toVec p hp i) ∧
      (∑ i : Fin L, toVec p hp i) + u = m ∧
      (∀ i : Fin L, gmin_ed u t i ≤
        if h : i.1 + 1 < L then toVec p hp i - toVec p hp ⟨i.1 + 1, h⟩ else toVec p hp i) ∧
      (onlyTie = true → 1 ≤ u ∧ toVec p hp ⟨u, by omega⟩ = toVec p hp ⟨u + 1, by omega⟩) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpQ, hsc, htc, htie_imp⟩
    have hstep : ∀ i : Fin L, (hi : i.1 + 1 < L) →
        toVec p hp ⟨i.1 + 1, hi⟩ + (if s ≤ i.1 then 1 else 0) ≤ toVec p hp i := by
      intro i hi
      dsimp only [toVec]
      by_cases h1 : i.1 + 1 < s
      · have h2 : i.1 < s := by omega
        have h3 : ¬ s ≤ i.1 := by omega
        simp only [dite_eq_left h1, dite_eq_left h2, ite_eq_right h3, add_zero]
        have hle : oddVec p ⟨i.1 + 1, by omega⟩ ≤ oddVec p ⟨i.1, by omega⟩ :=
          oddVec_dec p ⟨i.1, by omega⟩ (by dsimp; omega)
        omega
      · rw [dite_eq_right h1]
        by_cases h2 : i.1 < s
        · have h3 : ¬ s ≤ i.1 := by omega
          simp only [dite_eq_left h2, ite_eq_right h3, add_zero]
          have hlt := q_ed_ou_evenVec_lt_oddVec hpQ ⟨i.1, by omega⟩ ⟨i.1 + 1 - s, by omega⟩
          rcases oddVec_odd p ⟨i.1, by omega⟩ with ⟨ro, hro⟩
          rcases evenVec_even p ⟨i.1 + 1 - s, by omega⟩ with ⟨re, hre⟩
          omega
        · have h3 : s ≤ i.1 := by omega
          simp only [dite_eq_right h2, ite_eq_left h3]
          have hlt : evenVec p ⟨(i.1 - s) + 1, by omega⟩ < evenVec p ⟨i.1 - s, by omega⟩ :=
            q_ed_ou_evenVec_sdec hpQ ⟨i.1 - s, by omega⟩ (by dsimp; omega)
          have hidx : (⟨i.1 + 1 - s, by omega⟩ : Fin (partsOfParity .even p).card) =
              ⟨(i.1 - s) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]
          rcases evenVec_even p ⟨i.1 - s, by omega⟩ with ⟨r1, hr1⟩
          rcases evenVec_even p ⟨(i.1 - s) + 1, by omega⟩ with ⟨r2, hr2⟩
          omega
    have hdec : ∀ i : Fin L, (hi : i.1 + 1 < L) → toVec p hp ⟨i.1 + 1, hi⟩ ≤ toVec p hp i := by
      intro i hi; have := hstep i hi; omega
    have hsum_v : (∑ i : Fin L, toVec p hp i) + u = m := by
      have htot := evenVec_sum_add_oddVec_sum p
      have hO2 : 2 * (∑ i : Fin s, oddVec p ⟨i.1, by omega⟩ / 2) + s =
          ∑ i : Fin (partsOfParity .odd p).card, oddVec p i := by
        rw [Finset.mul_sum]
        have hadd : (∑ i : Fin s, 2 * (oddVec p ⟨i.1, by omega⟩ / 2)) + s =
            ∑ i : Fin s, (2 * (oddVec p ⟨i.1, by omega⟩ / 2) + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
        rw [hadd]
        refine Eq.trans ?_ (Fintype.sum_equiv (finCongr hsc.symm) _ _ fun _ => rfl)
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases oddVec_odd p ⟨i.1, by omega⟩ with ⟨x, hx⟩
        change 2 * (oddVec p ⟨i.1, by omega⟩ / 2) + 1 = oddVec p ⟨i.1, by omega⟩
        omega
      have hE2 : 2 * (∑ r : Fin t, evenVec p ⟨r.1, by omega⟩ / 2) =
          ∑ r : Fin (partsOfParity .even p).card, evenVec p r := by
        rw [Finset.mul_sum]
        refine Eq.trans ?_ (Fintype.sum_equiv (finCongr htc.symm) _ _ fun _ => rfl)
        refine Finset.sum_congr rfl fun r _ => ?_
        rcases evenVec_even p ⟨r.1, by omega⟩ with ⟨x, hx⟩
        change 2 * (evenVec p ⟨r.1, by omega⟩ / 2) = evenVec p ⟨r.1, by omega⟩
        omega
      have hsplit : (∑ i : Fin L, toVec p hp i) =
          (∑ i : Fin s, oddVec p ⟨i.1, by omega⟩ / 2) +
          (∑ r : Fin t, evenVec p ⟨r.1, by omega⟩ / 2) := by
        rw [sum_fin_add_split]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => by simp [toVec, i.2]
        · refine Finset.sum_congr rfl fun r _ => by
            have hnot : ¬ s + r.1 < s := by omega
            have hsub : s + r.1 - s = r.1 := by omega
            simp only [toVec, dite_eq_right hnot, hsub]
      omega
    have hgmin : ∀ i : Fin L, gmin_ed u t i ≤
        if h : i.1 + 1 < L then toVec p hp i - toVec p hp ⟨i.1 + 1, h⟩ else toVec p hp i := by
      intro i
      unfold gmin_ed
      by_cases hlt : i.1 + 1 < L
      · rw [dite_eq_left hlt]
        have := hstep i hlt
        split_ifs at this ⊢ <;> omega
      · rw [dite_eq_right hlt, ite_eq_left (by omega)]
        dsimp only [toVec]
        have hnot : ¬ i.1 < s := by omega
        rw [dite_eq_right hnot]
        have h2 := evenVec_pos p ⟨i.1 - s, by omega⟩
        omega
    have htie_v : onlyTie = true → 1 ≤ u ∧ toVec p hp ⟨u, by omega⟩ = toVec p hp ⟨u + 1, by omega⟩ := by
      intro htrue
      rcases htie_imp htrue with ⟨hu1, hmt⟩
      refine ⟨hu1, ?_⟩
      unfold hasMidTie at hmt
      rw [dite_eq_left (by omega)] at hmt
      have hdiv : (partsOfParity .odd p).card / 2 = u := by omega
      have hEq1 : (⟨(partsOfParity .odd p).card / 2, by omega⟩ : Fin (partsOfParity .odd p).card) =
          ⟨u, by omega⟩ := Fin.ext hdiv
      have hEq2 : (⟨(partsOfParity .odd p).card / 2 + 1, by omega⟩ : Fin (partsOfParity .odd p).card) =
          ⟨u + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      dsimp only at hmt
      rw [hEq1, hEq2] at hmt
      dsimp only [toVec]
      rw [dite_eq_left (by omega), dite_eq_left (by omega), hmt]
    exact ⟨hdec, hsum_v, hgmin, htie_v⟩
  by_cases hEm : E_ed u t ≤ m
  · rw [ite_eq_left hEm]
    by_cases hbad : onlyTie = true ∧ ¬ 1 ≤ u
    · rcases hbad with ⟨htrue, hu0⟩
      rw [ite_eq_left htrue, ite_eq_right hu0]
      suffices hS : S = ∅ by rw [hS, Finset.card_empty]
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp; exact hu0 ((hvec_props p hp).2.2.2 htrue).1
    · have hE_le : (∑ i : Fin L, (i.1 + 1) * gmin_ed u t i) ≤ m - u := by omega
      have hsub_eq : m - u - ∑ i : Fin L, (i.1 + 1) * gmin_ed u t i = m - E_ed u t := by omega
      let G := {g : Fin L → ℕ // (∀ i : Fin L, gmin_ed u t i ≤ g i) ∧
        (onlyTie = true → g ⟨u, by omega⟩ = 0) ∧
        (∑ i : Fin L, (i.1 + 1) * g i) = m - u}
      let toGap : {p // p ∈ S} → G := fun p =>
        let hpv := hvec_props p.1 p.2
        let g := decVecEquivGapVec L (m - u) ⟨toVec p.1 p.2, ⟨hpv.1, by omega⟩⟩
        have hg_tie : onlyTie = true → g.1 ⟨u, by omega⟩ = 0 := by
          intro htrue
          have hv_eq := (hpv.2.2.2 htrue).2
          change (if h : u + 1 < L then toVec p.1 p.2 ⟨u, by omega⟩ - toVec p.1 p.2 ⟨u + 1, h⟩
            else toVec p.1 p.2 ⟨u, by omega⟩) = 0
          rw [dite_eq_left (by omega), hv_eq, Nat.sub_self]
        ⟨g.1, ⟨hpv.2.2.1, hg_tie, g.2⟩⟩
      have hbij : Function.Bijective toGap := by
        constructor
        · intro p₁ p₂ heq
          have hval : (toGap p₁).1 = (toGap p₂).1 := congrArg Subtype.val heq
          have hg_eq : (decVecEquivGapVec L (m - u) ⟨toVec p₁.1 p₁.2, ⟨(hvec_props p₁.1 p₁.2).1, by have := (hvec_props p₁.1 p₁.2).2.1; omega⟩⟩) =
              (decVecEquivGapVec L (m - u) ⟨toVec p₂.1 p₂.2, ⟨(hvec_props p₂.1 p₂.2).1, by have := (hvec_props p₂.1 p₂.2).2.1; omega⟩⟩) :=
            Subtype.ext hval
          have hv_eq : toVec p₁.1 p₁.2 = toVec p₂.1 p₂.2 :=
            congrArg Subtype.val ((decVecEquivGapVec L (m - u)).injective hg_eq)
          have hs1 := (Finset.mem_filter.mp p₁.2).2.1
          have ht1 := (Finset.mem_filter.mp p₁.2).2.2.1
          have hs2 := (Finset.mem_filter.mp p₂.2).2.1
          have ht2 := (Finset.mem_filter.mp p₂.2).2.2.1
          apply Subtype.ext
          refine partition_ext_of_sorted_eq (by omega) (by omega) (fun r => ?_) (fun i => ?_)
          · have hr := congrFun hv_eq ⟨s + r.1, by omega⟩
            dsimp only [toVec] at hr
            have hnot : ¬ s + r.1 < s := by omega
            have hsub : s + r.1 - s = r.1 := by omega
            rw [dite_eq_right hnot, dite_eq_right hnot] at hr
            simp only [hsub] at hr
            have hfin : (⟨r.1, by omega⟩ : Fin (partsOfParity .even p₁.1).card) = r := Fin.ext rfl
            rw [hfin] at hr
            rcases evenVec_even p₁.1 r with ⟨a, ha⟩
            rcases evenVec_even p₂.1 ⟨r.1, by omega⟩ with ⟨b, hb⟩
            omega
          · have hi := congrFun hv_eq ⟨i.1, by omega⟩
            dsimp only [toVec] at hi
            rw [dite_eq_left (by omega), dite_eq_left (by omega)] at hi
            have hfin : (⟨i.1, by omega⟩ : Fin (partsOfParity .odd p₁.1).card) = i := Fin.ext rfl
            rw [hfin] at hi
            rcases oddVec_odd p₁.1 i with ⟨a, ha⟩
            rcases oddVec_odd p₂.1 ⟨i.1, by omega⟩ with ⟨b, hb⟩
            omega
        · intro g
          let v := (decVecEquivGapVec L (m - u)).symm ⟨g.1, g.2.2.2⟩
          have hv_anti : Antitone v.1 := antitone_of_step v.2.1
          have hv_ge1_last : 1 ≤ v.1 ⟨L - 1, by omega⟩ := by
            have hlast := decVecEquivGapVec_symm_last ⟨g.1, g.2.2.2⟩ ⟨L - 1, by omega⟩ (by dsimp; omega)
            have hg := g.2.1 ⟨L - 1, by omega⟩
            unfold gmin_ed at hg; dsimp only at hg; rw [ite_eq_left (by omega)] at hg
            change v.1 ⟨L - 1, by omega⟩ = g.1 ⟨L - 1, by omega⟩ at hlast
            omega
          let o : Fin s → ℕ := fun i => 2 * v.1 ⟨i.1, by omega⟩ + 1
          let e : Fin t → ℕ := fun r => 2 * v.1 ⟨s + r.1, by omega⟩
          have he_ge2 : ∀ r, 2 ≤ e r := fun r => by
            have hle : v.1 ⟨L - 1, by omega⟩ ≤ v.1 ⟨s + r.1, by omega⟩ :=
              hv_anti (by show s + r.1 ≤ L - 1; omega)
            dsimp [e]; omega
          have hsep : ∀ i r, e r < o i := fun i r => by
            have hle : v.1 ⟨s + r.1, by omega⟩ ≤ v.1 ⟨i.1, by omega⟩ :=
              hv_anti (by show i.1 ≤ s + r.1; omega)
            dsimp [o, e]; omega
          have he_sdec : ∀ r : Fin t, (hr : r.1 + 1 < t) → e ⟨r.1 + 1, hr⟩ < e r := fun r hr => by
            have hgap := decVecEquivGapVec_symm_step ⟨g.1, g.2.2.2⟩ ⟨s + r.1, by omega⟩ (by dsimp; omega)
            have hidx : (⟨s + r.1 + 1, by omega⟩ : Fin L) = ⟨s + (r.1 + 1), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx] at hgap
            have hg := g.2.1 ⟨s + r.1, by omega⟩
            unfold gmin_ed at hg; dsimp only at hg; rw [ite_eq_left (by omega)] at hg
            change v.1 ⟨s + r.1, by omega⟩ = g.1 ⟨s + r.1, by omega⟩ + v.1 ⟨s + (r.1 + 1), by omega⟩ at hgap
            dsimp [e]; omega
          have hsum_p : (∑ i : Fin s, o i) + (∑ r : Fin t, e r) = 2 * m + 1 := by
            have hsplit : (∑ i : Fin L, v.1 i) =
                (∑ i : Fin s, v.1 ⟨i.1, by omega⟩) + (∑ r : Fin t, v.1 ⟨s + r.1, by omega⟩) :=
              sum_fin_add_split v.1
            have hsum_o : (∑ i : Fin s, o i) =
                2 * (∑ i : Fin s, v.1 ⟨i.1, by omega⟩) + s := by
              simp only [o, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
            have hsum_e : (∑ r : Fin t, e r) = 2 * ∑ r : Fin t, v.1 ⟨s + r.1, by omega⟩ := by
              rw [Finset.mul_sum]
            have hvm := v.2.2
            omega
          have ho_pos : ∀ i, 0 < o i := fun i => by dsimp [o]; omega
          have he_pos : ∀ r, 0 < e r := fun r => by have := he_ge2 r; omega
          let p := mkParityPartition o e ho_pos he_pos hsum_p
          have hU := partsOfParity_odd_mkParityPartition o e ho_pos he_pos hsum_p
            (fun i => ⟨v.1 ⟨i.1, by omega⟩, rfl⟩) (fun r => ⟨v.1 ⟨s + r.1, by omega⟩, by dsimp [e]; omega⟩)
          have hL' := partsOfParity_even_mkParityPartition o e ho_pos he_pos hsum_p
            (fun i => ⟨v.1 ⟨i.1, by omega⟩, rfl⟩) (fun r => ⟨v.1 ⟨s + r.1, by omega⟩, by dsimp [e]; omega⟩)
          have hcO : (partsOfParity .odd p).card = s := by
            simp only [p, hU, Multiset.coe_card, List.length_ofFn]
          have hcE : (partsOfParity .even p).card = t := by
            simp only [p, hL', Multiset.coe_card, List.length_ofFn]
          have ho_dec : ∀ i : Fin s, (hi : i.1 + 1 < s) → o ⟨i.1 + 1, hi⟩ ≤ o i := fun i hi => by
            have h : v.1 ⟨i.1 + 1, by omega⟩ ≤ v.1 ⟨i.1, by omega⟩ := v.2.1 ⟨i.1, by omega⟩ (by dsimp; omega)
            dsimp [o]; omega
          have he_dec : ∀ r : Fin t, (hr : r.1 + 1 < t) → e ⟨r.1 + 1, hr⟩ ≤ e r := fun r hr =>
            le_of_lt (he_sdec r hr)
          have hpS : p ∈ S := by
            refine Finset.mem_filter.mpr ⟨?_, hcO, hcE, ?_⟩
            · exact mkParityPartition_mem_Q_ed_ou o e ho_pos he_pos hsum_p
                (fun i => ⟨v.1 ⟨i.1, by omega⟩, rfl⟩)
                (fun r => ⟨v.1 ⟨s + r.1, by omega⟩, by dsimp [e]; omega⟩)
                ht he_sdec hsep he_ge2
            · intro htrue
              have hu1 : 1 ≤ u := by by_contra hc; exact hbad ⟨htrue, hc⟩
              refine ⟨hu1, ?_⟩
              unfold hasMidTie
              rw [dite_eq_left (by omega)]
              dsimp only
              unfold oddVec
              rw [sortedListEquiv_congr_card hcO ⟨partsOfParity .odd p, rfl⟩
                ⟨(List.ofFn o : Multiset ℕ), by simp only [Multiset.coe_card, List.length_ofFn]⟩ hU _,
                sortedListEquiv_congr_card hcO ⟨partsOfParity .odd p, rfl⟩
                ⟨(List.ofFn o : Multiset ℕ), by simp only [Multiset.coe_card, List.length_ofFn]⟩ hU _,
                sortedListEquiv_ofFn_eq o ho_dec (by simp only [Multiset.coe_card, List.length_ofFn])]
              have hgap := decVecEquivGapVec_symm_step ⟨g.1, g.2.2.2⟩ ⟨u, by omega⟩ (by dsimp; omega)
              have hg0 := g.2.2.1 htrue
              have hdiv : (partsOfParity .odd p).card / 2 = u := by omega
              have hEq1 : (⟨(partsOfParity .odd p).card / 2, by omega⟩ : Fin s) = ⟨u, by omega⟩ :=
                Fin.ext hdiv
              have hEq2 : (⟨(partsOfParity .odd p).card / 2 + 1, by omega⟩ : Fin s) =
                  ⟨u + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hEq1, hEq2]
              change v.1 ⟨u, by omega⟩ = g.1 ⟨u, by omega⟩ + v.1 ⟨u + 1, by omega⟩ at hgap
              dsimp only [o]
              omega
          refine ⟨⟨p, hpS⟩, ?_⟩
          apply Subtype.ext
          have hvec_eq : toVec p hpS = v.1 := by
            funext i
            dsimp only [toVec]
            split_ifs with h
            · unfold oddVec
              rw [sortedListEquiv_congr_card hcO ⟨partsOfParity .odd p, rfl⟩
                ⟨(List.ofFn o : Multiset ℕ), by simp only [Multiset.coe_card, List.length_ofFn]⟩ hU ⟨i.1, by omega⟩,
                sortedListEquiv_ofFn_eq o ho_dec (by simp only [Multiset.coe_card, List.length_ofFn])]
              dsimp [o]; omega
            · unfold evenVec
              rw [sortedListEquiv_congr_card hcE ⟨partsOfParity .even p, rfl⟩
                ⟨(List.ofFn e : Multiset ℕ), by simp⟩ hL' ⟨i.1 - s, by omega⟩,
                sortedListEquiv_ofFn_eq e he_dec (by simp)]
              have hidx : (⟨s + (i.1 - s), by omega⟩ : Fin L) = i := Fin.ext (by dsimp; omega)
              dsimp [e]; rw [hidx]; omega
          have hsub :
              (⟨toVec p hpS, ⟨(hvec_props p hpS).1, by have := (hvec_props p hpS).2.1; omega⟩⟩ :
                {v : Fin L → ℕ // (∀ i : Fin L, (hi : i.1 + 1 < L) → v ⟨i.1 + 1, hi⟩ ≤ v i) ∧
                  (∑ i : Fin L, v i) = m - u}) = v := Subtype.ext hvec_eq
          dsimp only [toGap]
          rw [hsub]
          exact congrArg Subtype.val ((decVecEquivGapVec L (m - u)).apply_symm_apply ⟨g.1, g.2.2.2⟩)
      let e1 : {p // p ∈ S} ≃ G := Equiv.ofBijective toGap hbij
      have hgmin_u : gmin_ed u t ⟨u, by omega⟩ = 0 := by
        unfold gmin_ed; rw [ite_eq_right (by dsimp; omega)]
      cases onlyTie with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← card_boundedSubtype_eq L (m - E_ed u t), ← Fintype.card_coe]
        let e2 : G ≃ {g : Fin L → ℕ // (∀ i : Fin L, gmin_ed u t i ≤ g i) ∧
            (∑ i : Fin L, (i.1 + 1) * g i) = m - u} :=
          Equiv.subtypeEquivRight fun _ => by simp
        let e3 := gapShiftEquiv L (m - u) (gmin_ed u t) hE_le
        let e4 : {g : Fin L → ℕ // (∑ i : Fin L, (i.1 + 1) * g i) = m - u - ∑ i : Fin L, (i.1 + 1) * gmin_ed u t i} ≃
            {g : Fin L → ℕ // (∑ i : Fin L, (i.1 + 1) * g i) = m - E_ed u t} :=
          Equiv.subtypeEquivRight fun _ => by rw [hsub_eq]
        exact Fintype.card_congr (((e1.trans e2).trans e3).trans (e4.trans (gapVecEquivBoundedPart L (m - E_ed u t))))
      | true =>
        have hu1 : 1 ≤ u := by by_contra hc; exact hbad ⟨rfl, hc⟩
        simp only [↓reduceIte, hu1]
        unfold partCountSet
        rw [← Fintype.card_coe, ← Fintype.card_coe]
        let eShift : G ≃ {g : Fin L → ℕ // g ⟨u, by omega⟩ = 0 ∧ (∑ j : Fin L, (j.1 + 1) * g j) = m - E_ed u t} :=
          { toFun := fun g =>
              let g' := gapShiftEquiv L (m - u) (gmin_ed u t) hE_le ⟨g.1, ⟨g.2.1, g.2.2.2⟩⟩
              ⟨g'.1, ⟨by
                change g.1 ⟨u, by omega⟩ - gmin_ed u t ⟨u, by omega⟩ = 0
                rw [g.2.2.1 rfl, hgmin_u],
                by rw [g'.2, hsub_eq]⟩⟩
            invFun := fun g' =>
              let g := (gapShiftEquiv L (m - u) (gmin_ed u t) hE_le).symm ⟨g'.1, by rw [g'.2.2, hsub_eq]⟩
              ⟨g.1, ⟨g.2.1, fun _ => by
                change g'.1 ⟨u, by omega⟩ + gmin_ed u t ⟨u, by omega⟩ = 0
                rw [g'.2.1, hgmin_u], g.2.2⟩⟩
            left_inv := fun g => Subtype.ext (congrArg (fun x => x.1)
              ((gapShiftEquiv L (m - u) (gmin_ed u t) hE_le).left_inv ⟨g.1, ⟨g.2.1, g.2.2.2⟩⟩))
            right_inv := fun g' => Subtype.ext (congrArg (fun x => x.1)
              ((gapShiftEquiv L (m - u) (gmin_ed u t) hE_le).right_inv ⟨g'.1, by rw [g'.2.2, hsub_eq]⟩)) }
        exact Fintype.card_congr ((e1.trans eShift).trans (gapVecEraseEquiv L (m - E_ed u t) ⟨u, by omega⟩))
  · rw [ite_eq_right hEm]
    suffices hS : S = ∅ by rw [hS, Finset.card_empty]
    ext p
    simp only [Finset.notMem_empty, iff_false]
    intro hp
    have hpv := hvec_props p hp
    let g := decVecEquivGapVec L (m - u) ⟨toVec p hp, ⟨hpv.1, by omega⟩⟩
    have hle_sum : (∑ i : Fin L, (i.1 + 1) * gmin_ed u t i) ≤ ∑ i : Fin L, (i.1 + 1) * g.1 i :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hpv.2.2.1 i)
    rw [g.2] at hle_sum
    omega

/-- Exact gap-coordinate formula for `(unusedU1 m).card`. -/
theorem unusedU1_card (m : ℕ) :
    (unusedU1 m).card =
      ∑ u ∈ Finset.Icc 1 m,
        if 3 * u + 2 ≤ m then
          partCountSet ((Finset.Icc 1 (2 * u + 2)).erase (u + 1)) (m - (3 * u + 2))
        else 0 := by
  have hmaps : ∀ q ∈ unusedU1 m, (partsOfParity .odd q).card / 2 ∈ Finset.Icc 1 m := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqQ, he1, hmt⟩
    unfold hasMidTie at hmt
    split_ifs at hmt with hs3
    have hsum := evenVec_sum_add_oddVec_sum q
    have h3 : 3 * (partsOfParity .odd q).card ≤ ∑ j, oddVec q j := by
      have := Finset.sum_le_sum (s := Finset.univ)
        (f := fun _ : Fin (partsOfParity .odd q).card => 3) (g := oddVec q)
        fun j _ => by
          have hlt := q_ed_ou_evenVec_lt_oddVec hqQ j ⟨0, by omega⟩
          have h2 := evenVec_pos q ⟨0, by omega⟩
          omega
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
  have hfilt :
      (unusedU1 m).filter (fun q => (partsOfParity .odd q).card / 2 = u) =
      (Q_ed_ou .andrews (2 * m + 1)).filter fun q =>
        (partsOfParity .odd q).card = 2 * u + 1 ∧ (partsOfParity .even q).card = 1 ∧
          (true = true → 1 ≤ u ∧ hasMidTie q) := by
    ext q
    simp only [unusedU1, Finset.mem_filter, true_implies]
    constructor
    · rintro ⟨⟨hqQ, he1, hmt⟩, hdiv⟩
      rcases odd_card_partsOfParity_odd q with ⟨r, hr⟩
      exact ⟨hqQ, by omega, he1, hu1, hmt⟩
    · rintro ⟨hqQ, hs, he1, _, hmt⟩
      exact ⟨⟨hqQ, he1, hmt⟩, by omega⟩
  rw [hfilt, card_Q_ed_ou_fiber_aux m u 1 le_rfl true]
  have hE : E_ed u 1 = 3 * u + 2 := by unfold E_ed; omega
  have hL : 2 * u + 1 + 1 = 2 * u + 2 := by omega
  simp only [hE, ↓reduceIte, hu1, hL]

/-- Exact conjugate sum formula for `q_ed_ou .andrews (2 * m + 1)`. -/
theorem q_ed_ou_andrews_odd_eq_sum_bounded (m : ℕ) :
    q_ed_ou .andrews (2 * m + 1) =
      ∑ u ∈ Finset.range (m + 1), ∑ t ∈ Finset.Icc 1 m,
        if E_ed u t ≤ m then boundedPartCount (2 * u + 1 + t) (m - E_ed u t) else 0 := by
  unfold q_ed_ou
  have hmaps : ∀ q ∈ Q_ed_ou .andrews (2 * m + 1),
      ((partsOfParity .odd q).card / 2, (partsOfParity .even q).card) ∈
        Finset.range (m + 1) ×ˢ Finset.Icc 1 m := by
    intro q hq
    have ht1 : 1 ≤ (partsOfParity .even q).card := q_ed_ou_even_card_pos hq
    have hsum := evenVec_sum_add_oddVec_sum q
    have h2 : 2 * (partsOfParity .even q).card ≤ ∑ i, evenVec q i := by
      have := Finset.sum_le_sum (s := Finset.univ)
        (f := fun _ : Fin (partsOfParity .even q).card => 2) (g := evenVec q)
        fun i _ => evenVec_pos q i
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
    have h3 : 3 * (partsOfParity .odd q).card ≤ ∑ j, oddVec q j := by
      have := Finset.sum_le_sum (s := Finset.univ)
        (f := fun _ : Fin (partsOfParity .odd q).card => 3) (g := oddVec q)
        fun j _ => by
          have hlt := q_ed_ou_evenVec_lt_oddVec hq j ⟨0, by omega⟩
          have h2' := evenVec_pos q ⟨0, by omega⟩
          omega
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ⟨ht1, by omega⟩⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t ht => ?_
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have hfilt :
      (Q_ed_ou .andrews (2 * m + 1)).filter
        (fun q => ((partsOfParity .odd q).card / 2, (partsOfParity .even q).card) = (u, t)) =
      (Q_ed_ou .andrews (2 * m + 1)).filter fun q =>
        (partsOfParity .odd q).card = 2 * u + 1 ∧ (partsOfParity .even q).card = t ∧
          (false = true → 1 ≤ u ∧ hasMidTie q) := by
    ext q
    simp only [Finset.mem_filter, Prod.mk.injEq, Bool.false_eq_true, false_implies, and_true]
    constructor
    · rintro ⟨hq, h1, h2⟩
      rcases odd_card_partsOfParity_odd q with ⟨r, hr⟩
      exact ⟨hq, by omega, h2⟩
    · rintro ⟨hq, h1, h2⟩
      exact ⟨hq, by omega, h2⟩
  rw [hfilt, card_Q_ed_ou_fiber_aux m u t ht1 false]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-! ### Section 3: Tail Domination (`t ≥ 7 → u = t + 1`) -/

private theorem partCountSet_pair_one {a : ℕ} (ha : 2 ≤ a) (n : ℕ) :
    partCountSet ({1, a} : Finset ℕ) n = n / a + 1 := by
  have hEq : ({1, a} : Finset ℕ) = insert a ({1} : Finset ℕ) := by
    ext x; simp [or_comm]
  have hna : a ∉ ({1} : Finset ℕ) := by simp; omega
  rw [hEq, partCountSet_insert_sum (by omega : 0 < a) hna n]
  simp [partCountSet_singleton_one]

private theorem partCountSet_pair_one_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (n : ℕ) :
    partCountSet ({1, b} : Finset ℕ) n ≤ partCountSet ({1, a} : Finset ℕ) n := by
  rw [partCountSet_pair_one ha n, partCountSet_pair_one (by omega) n]
  exact Nat.add_le_add_right (Nat.div_le_div_left hab (by omega)) 1

private theorem partCountSet_convolve_mono {A₁ A₂ B : Finset ℕ}
    (h1 : Disjoint A₁ B) (h2 : Disjoint A₂ B)
    (hle : ∀ j, partCountSet A₁ j ≤ partCountSet A₂ j) (n : ℕ) :
    partCountSet (A₁ ∪ B) n ≤ partCountSet (A₂ ∪ B) n := by
  rw [partCountSet_convolution h1 n, partCountSet_convolution h2 n]
  exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hle j)

private theorem partCountSet_123_eq (n : ℕ) :
    partCountSet ({1, 2, 3} : Finset ℕ) n = ((n + 3) ^ 2 + 3) / 12 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hEq : ({1, 2, 3} : Finset ℕ) = insert 3 ({1, 2} : Finset ℕ) := by
      ext x; simp; tauto
    have h3 : (3 : ℕ) ∉ ({1, 2} : Finset ℕ) := by decide
    rw [hEq, partCountSet_insert_step (by decide : 0 < 3) h3 n, ← hEq,
      partCountSet_pair_one (by decide : 2 ≤ 2) n]
    by_cases h3n : 3 ≤ n
    · rw [ite_eq_left h3n, ih (n - 3) (by omega)]
      have hsub : n - 3 + 3 = n := by omega
      rw [hsub]
      set q := n / 6
      set r := n % 6
      have hn : n = 6 * q + r := by omega
      have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
      rcases hr with hr | hr | hr | hr | hr | hr <;> (rw [hr] at hn; rw [hn])
      · have h1 : (6 * q + 0) ^ 2 + 3 = 12 * (3 * q ^ 2) + 3 := by ring
        have h2 : (6 * q + 0 + 3) ^ 2 + 3 = 12 * (3 * q ^ 2 + 3 * q + 1) := by ring
        omega
      · have h1 : (6 * q + 1) ^ 2 + 3 = 12 * (3 * q ^ 2 + q) + 4 := by ring
        have h2 : (6 * q + 1 + 3) ^ 2 + 3 = 12 * (3 * q ^ 2 + 4 * q + 1) + 7 := by ring
        omega
      · have h1 : (6 * q + 2) ^ 2 + 3 = 12 * (3 * q ^ 2 + 2 * q) + 7 := by ring
        have h2 : (6 * q + 2 + 3) ^ 2 + 3 = 12 * (3 * q ^ 2 + 5 * q + 2) + 4 := by ring
        omega
      · have h1 : (6 * q + 3) ^ 2 + 3 = 12 * (3 * q ^ 2 + 3 * q + 1) := by ring
        have h2 : (6 * q + 3 + 3) ^ 2 + 3 = 12 * (3 * q ^ 2 + 6 * q + 3) + 3 := by ring
        omega
      · have h1 : (6 * q + 4) ^ 2 + 3 = 12 * (3 * q ^ 2 + 4 * q + 1) + 7 := by ring
        have h2 : (6 * q + 4 + 3) ^ 2 + 3 = 12 * (3 * q ^ 2 + 7 * q + 4) + 4 := by ring
        omega
      · have h1 : (6 * q + 5) ^ 2 + 3 = 12 * (3 * q ^ 2 + 5 * q + 2) + 4 := by ring
        have h2 : (6 * q + 5 + 3) ^ 2 + 3 = 12 * (3 * q ^ 2 + 8 * q + 5) + 7 := by ring
        omega
    · rw [ite_eq_right h3n, add_zero]
      have hn : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hn with rfl | rfl | rfl <;> decide

private theorem b123_bounds (n : ℕ) :
    (n + 3) ^ 2 ≤ 12 * partCountSet ({1, 2, 3} : Finset ℕ) n + 8 ∧
    12 * partCountSet ({1, 2, 3} : Finset ℕ) n ≤ (n + 3) ^ 2 + 3 := by
  rw [partCountSet_123_eq]
  omega

private theorem b123_3_vs_3 {t r : ℕ} (ht : 7 ≤ t) (hr : t - 4 ≤ r) :
    partCountSet ({1, 2, 3} : Finset ℕ) (r - (t - 4)) +
      (if 2 * t - 3 ≤ r then partCountSet ({1, 2, 3} : Finset ℕ) (r - (2 * t - 3)) else 0) +
      (if 4 * t - 1 ≤ r then partCountSet ({1, 2, 3} : Finset ℕ) (r - (4 * t - 1)) else 0) ≤
    partCountSet ({1, 2, 3} : Finset ℕ) r +
      (if 2 * t + 3 ≤ r then partCountSet ({1, 2, 3} : Finset ℕ) (r - (2 * t + 3)) else 0) +
      (if 2 * t + 4 ≤ r then partCountSet ({1, 2, 3} : Finset ℕ) (r - (2 * t + 4)) else 0) := by
  set b := partCountSet ({1, 2, 3} : Finset ℕ)
  have hmono : ∀ x y, x ≤ y → b x ≤ b y := fun _ _ hxy =>
    partCountSet_mono_n (by decide : (1 : ℕ) ∈ ({1, 2, 3} : Finset ℕ)) hxy
  by_cases h1 : r < 2 * t - 3
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]
    exact (hmono _ _ (by omega)).trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))
  · by_cases h2 : r < 2 * t + 4
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), add_zero]
      suffices h : b (r - (t - 4)) + b (r - (2 * t - 3)) ≤ b r by omega
      have hb0 := (b123_bounds (r - (t - 4))).2
      have hb1 := (b123_bounds (r - (2 * t - 3))).2
      have hbr := (b123_bounds r).1
      set t0 := t - 7
      set d := r - (2 * t - 3)
      have htEq : t = t0 + 7 := by omega
      have hrEq : r = 2 * t0 + d + 11 := by omega
      have hd : d ≤ 6 := by omega
      have hd2 : d ^ 2 ≤ 36 := by
        have hmul : d * d ≤ 6 * 6 := Nat.mul_le_mul hd hd
        simpa [sq] using hmul
      have hsub0 : r - (t - 4) + 3 = t0 + d + 11 := by omega
      have hsub1 : r - (2 * t - 3) + 3 = d + 3 := by omega
      have hsubr : r + 3 = 2 * t0 + d + 14 := by omega
      have hpoly :
          (t0 + d + 11) ^ 2 + 3 + ((d + 3) ^ 2 + 3) + 8 +
            (3 * t0 ^ 2 + 2 * t0 * d + 34 * t0 + 16) + 36 =
          (2 * t0 + d + 14) ^ 2 + d ^ 2 := by ring
      dsimp only [b] at hb0 hb1 hbr ⊢
      rw [hsub0] at hb0; rw [hsub1] at hb1; rw [hsubr] at hbr
      omega
    · by_cases h3 : r < 4 * t - 1
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), add_zero, ite_eq_left (by omega), ite_eq_left (by omega)]
        have hb0 := (b123_bounds (r - (t - 4))).2
        have hb1 := (b123_bounds (r - (2 * t - 3))).2
        have hbr := (b123_bounds r).1
        have hbr3 := (b123_bounds (r - (2 * t + 3))).1
        have hbr4 := (b123_bounds (r - (2 * t + 4))).1
        set t0 := t - 7
        set u := r - (2 * t + 4)
        have hsub0 : r - (t - 4) + 3 = t0 + u + 18 := by omega
        have hsub1 : r - (2 * t - 3) + 3 = u + 10 := by omega
        have hsubr : r + 3 = 2 * t0 + u + 21 := by omega
        have hsub3 : r - (2 * t + 3) + 3 = u + 4 := by omega
        have hsub4 : r - (2 * t + 4) + 3 = u + 3 := by omega
        have hpoly :
            ((t0 + u + 18) ^ 2 + 3) + ((u + 10) ^ 2 + 3) + 24 +
              (3 * t0 ^ 2 + 2 * t0 * u + u ^ 2 + 48 * t0 + 12) =
            (2 * t0 + u + 21) ^ 2 + (u + 4) ^ 2 + (u + 3) ^ 2 := by ring
        dsimp only [b] at hb0 hb1 hbr hbr3 hbr4 ⊢
        rw [hsub0] at hb0; rw [hsub1] at hb1; rw [hsubr] at hbr; rw [hsub3] at hbr3; rw [hsub4] at hbr4
        omega
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
        have hb0 := (b123_bounds (r - (t - 4))).2
        have hb1 := (b123_bounds (r - (2 * t - 3))).2
        have hb3 := (b123_bounds (r - (4 * t - 1))).2
        have hbr := (b123_bounds r).1
        have hbr3 := (b123_bounds (r - (2 * t + 3))).1
        have hbr4 := (b123_bounds (r - (2 * t + 4))).1
        set t0 := t - 7
        set u := r - (4 * t - 1)
        have hsub0 : r - (t - 4) + 3 = 3 * t0 + u + 27 := by omega
        have hsub1 : r - (2 * t - 3) + 3 = 2 * t0 + u + 19 := by omega
        have hsub3' : r - (4 * t - 1) + 3 = u + 3 := by omega
        have hsubr : r + 3 = 4 * t0 + u + 30 := by omega
        have hsub3 : r - (2 * t + 3) + 3 = 2 * t0 + u + 13 := by omega
        have hsub4 : r - (2 * t + 4) + 3 = 2 * t0 + u + 12 := by omega
        have hpoly :
            ((3 * t0 + u + 27) ^ 2 + 3) + ((2 * t0 + u + 19) ^ 2 + 3) + ((u + 3) ^ 2 + 3) + 24 +
              (11 * t0 ^ 2 + 6 * t0 * u + 102 * t0 + 12 * u + 81) =
            (4 * t0 + u + 30) ^ 2 + (2 * t0 + u + 13) ^ 2 + (2 * t0 + u + 12) ^ 2 := by ring
        dsimp only [b] at hb0 hb1 hb3 hbr hbr3 hbr4 ⊢
        rw [hsub0] at hb0; rw [hsub1] at hb1; rw [hsub3'] at hb3
        rw [hsubr] at hbr; rw [hsub3] at hbr3; rw [hsub4] at hbr4
        omega

private theorem tail_core_le {t r : ℕ} (ht : 7 ≤ t) (hr : t - 4 ≤ r) :
    partCountSet ({1, 2, 3, t + 1} : Finset ℕ) (r - (t - 4)) ≤
      partCountSet ({1, 2, 3, 2 * t + 2, 2 * t + 3, 2 * t + 4} : Finset ℕ) r := by
  set b := partCountSet ({1, 2, 3} : Finset ℕ)
  have hmono : ∀ x y, x ≤ y → b x ≤ b y := fun _ _ hxy =>
    partCountSet_mono_n (by decide : (1 : ℕ) ∈ ({1, 2, 3} : Finset ℕ)) hxy
  -- Expand LHS using `partCountSet_insert_sum` for `t + 1`.
  have hL_set : ({1, 2, 3, t + 1} : Finset ℕ) = insert (t + 1) ({1, 2, 3} : Finset ℕ) := by
    ext x; simp; tauto
  have hL_not : t + 1 ∉ ({1, 2, 3} : Finset ℕ) := by simp; omega
  rw [hL_set, partCountSet_insert_sum (by omega : 0 < t + 1) hL_not (r - (t - 4))]
  -- Lower-bound RHS by peeling off `2*t + 4`, `2*t + 3`, `2*t + 2`.
  set S1 : Finset ℕ := {1, 2, 3, 2 * t + 2}
  set S2 : Finset ℕ := {1, 2, 3, 2 * t + 2, 2 * t + 3}
  have hR_set2 : ({1, 2, 3, 2 * t + 2, 2 * t + 3, 2 * t + 4} : Finset ℕ) = insert (2 * t + 4) S2 := by
    ext x; simp only [S2, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hR_not2 : 2 * t + 4 ∉ S2 := by simp only [S2, Finset.mem_insert, Finset.mem_singleton]; omega
  have hR_set1 : S2 = insert (2 * t + 3) S1 := by
    ext x; simp only [S2, S1, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hR_not1 : 2 * t + 3 ∉ S1 := by simp only [S1, Finset.mem_insert, Finset.mem_singleton]; omega
  have hR_set0 : S1 = insert (2 * t + 2) ({1, 2, 3} : Finset ℕ) := by
    ext x; simp only [S1, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hR_not0 : 2 * t + 2 ∉ ({1, 2, 3} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hsub_123_S2 : ({1, 2, 3} : Finset ℕ) ⊆ S2 := by
    intro x hx; simp [S2] at hx ⊢; tauto
  have hRHS_lb1 :
      partCountSet S2 r + (if 2 * t + 4 ≤ r then b (r - (2 * t + 4)) else 0) ≤
        partCountSet ({1, 2, 3, 2 * t + 2, 2 * t + 3, 2 * t + 4} : Finset ℕ) r := by
    rw [hR_set2, partCountSet_insert_sum (by omega : 0 < 2 * t + 4) hR_not2 r]
    by_cases h24 : 2 * t + 4 ≤ r
    · rw [ite_eq_left h24]
      have hq : 1 ≤ r / (2 * t + 4) := Nat.div_pos h24 (by omega)
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (r / (2 * t + 4) + 1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        exact Finset.mem_range.mpr (by omega)
      have hle := Finset.sum_le_sum_of_subset hsub (f := fun s => partCountSet S2 (r - s * (2 * t + 4)))
      simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), zero_mul, Nat.sub_zero, one_mul] at hle
      have hm : b (r - (2 * t + 4)) ≤ partCountSet S2 (r - (2 * t + 4)) :=
        partCountSet_mono_set hsub_123_S2 (r - (2 * t + 4))
      omega
    · rw [ite_eq_right h24, add_zero]
      have h0 : 0 ∈ Finset.range (r / (2 * t + 4) + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      have := Finset.single_le_sum (f := fun s => partCountSet S2 (r - s * (2 * t + 4)))
        (fun _ _ => Nat.zero_le _) h0
      simpa using this
  have hRHS_lb2 :
      partCountSet S1 r + (if 2 * t + 3 ≤ r then partCountSet S1 (r - (2 * t + 3)) else 0) ≤
        partCountSet S2 r := by
    rw [hR_set1, partCountSet_insert_sum (by omega : 0 < 2 * t + 3) hR_not1 r]
    by_cases h23 : 2 * t + 3 ≤ r
    · rw [ite_eq_left h23]
      have hq : 1 ≤ r / (2 * t + 3) := Nat.div_pos h23 (by omega)
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (r / (2 * t + 3) + 1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        exact Finset.mem_range.mpr (by omega)
      have hle := Finset.sum_le_sum_of_subset hsub (f := fun j => partCountSet S1 (r - j * (2 * t + 3)))
      simpa [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] using hle
    · rw [ite_eq_right h23, add_zero]
      have h0 : 0 ∈ Finset.range (r / (2 * t + 3) + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      have := Finset.single_le_sum (f := fun j => partCountSet S1 (r - j * (2 * t + 3)))
        (fun _ _ => Nat.zero_le _) h0
      simpa using this
  have hS1_expand : ∀ n,
      partCountSet S1 n = b n + ∑ m ∈ Finset.Icc 1 (n / (2 * t + 2)), b (n - m * (2 * t + 2)) := by
    intro n
    rw [hR_set0, partCountSet_insert_sum (by omega : 0 < 2 * t + 2) hR_not0 n,
      Finset.sum_range_succ']
    simp only [zero_mul, Nat.sub_zero, add_comm (b n)]
    congr 1
    refine Finset.sum_bij (fun x _ => x + 1) ?hi ?inj ?surj ?eq
    · intro x hx; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hx; omega⟩
    · intro x₁ _ x₂ _ h; omega
    · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
      exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  -- Split LHS range into `{0, 1, 3}`, even `q ≥ 2`, and odd `q ≥ 5`.
  set Q := (r - (t - 4)) / (t + 1)
  let R := Finset.range (Q + 1)
  let R_spec := R.filter fun q => q = 0 ∨ q = 1 ∨ q = 3
  let R_even := R.filter fun q => 2 ≤ q ∧ q % 2 = 0
  let R_odd := R.filter fun q => 5 ≤ q ∧ q % 2 = 1
  have hR_cover : R ⊆ R_spec ∪ (R_even ∪ R_odd) := by
    intro q hq
    simp only [Finset.mem_union, R_spec, R_even, R_odd, Finset.mem_filter]
    by_cases h0 : q = 0 ∨ q = 1 ∨ q = 3
    · exact Or.inl ⟨hq, h0⟩
    · by_cases hev : q % 2 = 0
      · exact Or.inr (Or.inl ⟨hq, by omega, hev⟩)
      · exact Or.inr (Or.inr ⟨hq, by omega, by omega⟩)
  have hLHS_split :
      (∑ q ∈ R, b (r - (t - 4) - q * (t + 1))) ≤
        (∑ q ∈ R_spec, b (r - (t - 4) - q * (t + 1))) +
        (∑ q ∈ R_even, b (r - (t - 4) - q * (t + 1))) +
        (∑ q ∈ R_odd, b (r - (t - 4) - q * (t + 1))) := by
    have h1 := Finset.sum_le_sum_of_subset (f := fun q => b (r - (t - 4) - q * (t + 1))) hR_cover
    have h2 := Finset.sum_union_inter (s₁ := R_spec) (s₂ := R_even ∪ R_odd)
      (f := fun q => b (r - (t - 4) - q * (t + 1)))
    have h3 := Finset.sum_union_inter (s₁ := R_even) (s₂ := R_odd)
      (f := fun q => b (r - (t - 4) - q * (t + 1)))
    omega
  -- Part A: `R_spec` bounded by `b123_3_vs_3`.
  have hPartA :
      (∑ q ∈ R_spec, b (r - (t - 4) - q * (t + 1))) ≤
        b (r - (t - 4)) +
          (if 2 * t - 3 ≤ r then b (r - (2 * t - 3)) else 0) +
          (if 4 * t - 1 ≤ r then b (r - (4 * t - 1)) else 0) := by
    have hsub : R_spec ⊆ {0, 1, 3} := by
      intro q hq
      rcases (Finset.mem_filter.mp hq).2 with rfl | rfl | rfl <;> simp
    have hsum_ite :
        (∑ q ∈ R_spec, b (r - (t - 4) - q * (t + 1))) =
          ∑ q ∈ ({0, 1, 3} : Finset ℕ),
            if q ∈ R_spec then b (r - (t - 4) - q * (t + 1)) else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext q; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
    rw [hsum_ite]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton]
    have h0le : (if 0 ∈ R_spec then b (r - (t - 4) - 0 * (t + 1)) else 0) ≤ b (r - (t - 4)) := by
      split_ifs <;> simp
    have h1le : (if 1 ∈ R_spec then b (r - (t - 4) - 1 * (t + 1)) else 0) ≤
        if 2 * t - 3 ≤ r then b (r - (2 * t - 3)) else 0 := by
      split_ifs with h1m h2t
      · have hEq : r - (t - 4) - 1 * (t + 1) = r - (2 * t - 3) := by omega
        rw [hEq]
      · exfalso
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp h1m).1
        have hdiv : 1 ≤ (r - (t - 4)) / (t + 1) := by omega
        have hmul := Nat.div_mul_le_self (r - (t - 4)) (t + 1)
        have : t + 1 ≤ (r - (t - 4)) / (t + 1) * (t + 1) := by
          calc t + 1 = 1 * (t + 1) := (one_mul _).symm
            _ ≤ _ := Nat.mul_le_mul_right _ hdiv
        omega
      · exact Nat.zero_le _
      · exact le_rfl
    have h3le : (if 3 ∈ R_spec then b (r - (t - 4) - 3 * (t + 1)) else 0) ≤
        if 4 * t - 1 ≤ r then b (r - (4 * t - 1)) else 0 := by
      split_ifs with h3m h4t
      · have hEq : r - (t - 4) - 3 * (t + 1) = r - (4 * t - 1) := by omega
        rw [hEq]
      · exfalso
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp h3m).1
        have hdiv : 3 ≤ (r - (t - 4)) / (t + 1) := by omega
        have hmul := Nat.div_mul_le_self (r - (t - 4)) (t + 1)
        have : 3 * (t + 1) ≤ (r - (t - 4)) / (t + 1) * (t + 1) :=
          Nat.mul_le_mul_right _ hdiv
        omega
      · exact Nat.zero_le _
      · exact le_rfl
    omega
  -- Part B: `R_even` injected into `Icc 1 (r / (2 * t + 2))` via `q ↦ q / 2`.
  have hPartB :
      (∑ q ∈ R_even, b (r - (t - 4) - q * (t + 1))) ≤
        ∑ m ∈ Finset.Icc 1 (r / (2 * t + 2)), b (r - m * (2 * t + 2)) := by
    calc
      (∑ q ∈ R_even, b (r - (t - 4) - q * (t + 1)))
          ≤ ∑ q ∈ R_even, b (r - (q / 2) * (2 * t + 2)) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hqev := (Finset.mem_filter.mp hq).2.2
            have h2q : 2 * (q / 2) = q := by omega
            have hq2mul : (q / 2) * (2 * t + 2) = q * (t + 1) := by
              calc (q / 2) * (2 * t + 2) = (2 * (q / 2)) * (t + 1) := by ring
                _ = q * (t + 1) := by rw [h2q]
            exact hmono _ _ (by omega)
      _ = ∑ m ∈ R_even.image (· / 2), b (r - m * (2 * t + 2)) := by
            symm
            refine Finset.sum_image fun q₁ hq₁ q₂ hq₂ h => ?_
            have h1 := (Finset.mem_filter.mp hq₁).2.2
            have h2 := (Finset.mem_filter.mp hq₂).2.2
            omega
      _ ≤ ∑ m ∈ Finset.Icc 1 (r / (2 * t + 2)), b (r - m * (2 * t + 2)) := by
            refine Finset.sum_le_sum_of_subset ?_
            intro m hm
            rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
            rcases Finset.mem_filter.mp hq with ⟨hqR, hq2, hqev⟩
            have hqQ : q ≤ (r - (t - 4)) / (t + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hqR)
            have hmul : q * (t + 1) ≤ r - (t - 4) :=
              (Nat.mul_le_mul_right (t + 1) hqQ).trans (Nat.div_mul_le_self _ _)
            have h2q : 2 * (q / 2) = q := by omega
            have hq2mul : (q / 2) * (2 * t + 2) = q * (t + 1) := by
              calc (q / 2) * (2 * t + 2) = (2 * (q / 2)) * (t + 1) := by ring
                _ = q * (t + 1) := by rw [h2q]
            have hdiv : q / 2 ≤ r / (2 * t + 2) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
            exact Finset.mem_Icc.mpr ⟨by omega, hdiv⟩
  -- Part C: `R_odd` injected into `Icc 1 ((r - (2 * t + 3)) / (2 * t + 2))` via `q ↦ q / 2 - 1`.
  have hPartC :
      (∑ q ∈ R_odd, b (r - (t - 4) - q * (t + 1))) ≤
        if 2 * t + 3 ≤ r then
          ∑ i ∈ Finset.Icc 1 ((r - (2 * t + 3)) / (2 * t + 2)), b (r - (2 * t + 3) - i * (2 * t + 2))
        else 0 := by
    by_cases h23 : 2 * t + 3 ≤ r
    · rw [ite_eq_left h23]
      calc
        (∑ q ∈ R_odd, b (r - (t - 4) - q * (t + 1)))
            ≤ ∑ q ∈ R_odd, b (r - (2 * t + 3) - (q / 2 - 1) * (2 * t + 2)) := by
              refine Finset.sum_le_sum fun q hq => ?_
              rcases (Finset.mem_filter.mp hq).2 with ⟨hq5, hqod⟩
              set i := q / 2 - 1
              have hqEq : q = 2 * i + 3 := by omega
              have hwt : (2 * t + 3) + i * (2 * t + 2) ≤ (t - 4) + q * (t + 1) := by
                rw [hqEq]
                have h1 : (2 * i + 3) * (t + 1) = i * (2 * t + 2) + 3 * t + 3 := by ring
                omega
              exact hmono _ _ (by omega)
        _ = ∑ i ∈ R_odd.image (fun q => q / 2 - 1), b (r - (2 * t + 3) - i * (2 * t + 2)) := by
              symm
              refine Finset.sum_image fun q₁ hq₁ q₂ hq₂ h => ?_
              have h1 := (Finset.mem_filter.mp hq₁).2
              have h2 := (Finset.mem_filter.mp hq₂).2
              omega
        _ ≤ ∑ i ∈ Finset.Icc 1 ((r - (2 * t + 3)) / (2 * t + 2)), b (r - (2 * t + 3) - i * (2 * t + 2)) := by
              refine Finset.sum_le_sum_of_subset ?_
              intro i hi
              rcases Finset.mem_image.mp hi with ⟨q, hq, rfl⟩
              rcases Finset.mem_filter.mp hq with ⟨hqR, hq5, hqod⟩
              have hqQ : q ≤ (r - (t - 4)) / (t + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hqR)
              have hmul : q * (t + 1) ≤ r - (t - 4) :=
                (Nat.mul_le_mul_right (t + 1) hqQ).trans (Nat.div_mul_le_self _ _)
              set idx := q / 2 - 1
              have hqEq : q = 2 * idx + 3 := by omega
              have hwt : (2 * t + 3) + idx * (2 * t + 2) ≤ (t - 4) + q * (t + 1) := by
                rw [hqEq]
                have h1 : (2 * idx + 3) * (t + 1) = idx * (2 * t + 2) + 3 * t + 3 := by ring
                omega
              have hdiv : idx ≤ (r - (2 * t + 3)) / (2 * t + 2) :=
                (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
              exact Finset.mem_Icc.mpr ⟨by omega, hdiv⟩
    · rw [ite_eq_right h23]
      have hEmpty : R_odd = ∅ := by
        ext q
        simp only [R_odd, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hqR hq5 _
        have hqQ : q ≤ (r - (t - 4)) / (t + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hqR)
        have hmul : 5 * (t + 1) ≤ r - (t - 4) :=
          (Nat.mul_le_mul_right (t + 1) (hq5.trans hqQ)).trans (Nat.div_mul_le_self _ _)
        omega
      rw [hEmpty, Finset.sum_empty]
  have h3v3 :
      b (r - (t - 4)) + (if 2 * t - 3 ≤ r then b (r - (2 * t - 3)) else 0) +
        (if 4 * t - 1 ≤ r then b (r - (4 * t - 1)) else 0) ≤
      b r + (if 2 * t + 3 ≤ r then b (r - (2 * t + 3)) else 0) +
        (if 2 * t + 4 ≤ r then b (r - (2 * t + 4)) else 0) :=
    b123_3_vs_3 ht hr
  have hS1_r := hS1_expand r
  have hS1_r23 :
      (if 2 * t + 3 ≤ r then partCountSet S1 (r - (2 * t + 3)) else 0) =
        (if 2 * t + 3 ≤ r then b (r - (2 * t + 3)) else 0) +
        (if 2 * t + 3 ≤ r then
          ∑ i ∈ Finset.Icc 1 ((r - (2 * t + 3)) / (2 * t + 2)), b (r - (2 * t + 3) - i * (2 * t + 2))
        else 0) := by
    split_ifs with h23
    · exact hS1_expand (r - (2 * t + 3))
    · simp
  change (∑ q ∈ R, b (r - (t - 4) - q * (t + 1))) ≤ _
  omega

/-- Tail domination (`t ≥ 7 → u = t + 1`): every tail term of `leftoverOdd` is dominated by
the shifted term `u = t + 1` of `unusedU1`. -/
theorem tail_domination_term {t : ℕ} (ht : 7 ≤ t) (m : ℕ) :
    (if 4 * t + 1 ≤ m then boundedPartCount (2 * t + 1) (m - (4 * t + 1)) else 0) ≤
      if 3 * (t + 1) + 2 ≤ m then
        partCountSet ((Finset.Icc 1 (2 * (t + 1) + 2)).erase (t + 2)) (m - (3 * (t + 1) + 2))
      else 0 := by
  by_cases hm : 4 * t + 1 ≤ m
  · have hm' : 3 * (t + 1) + 2 ≤ m := by omega
    rw [ite_eq_left hm, ite_eq_left hm']
    set k := m - (3 * (t + 1) + 2)
    have hk : t - 4 ≤ k := by omega
    have hsub : m - (4 * t + 1) = k - (t - 4) := by omega
    have hL_eq : 2 * (t + 1) + 2 = 2 * t + 4 := by omega
    rw [hsub, hL_eq]
    unfold boundedPartCount
    set S_base : Finset ℕ :=
      ((((Finset.Icc 1 (2 * t + 1)).erase 1).erase 2).erase 3 |>.erase (t + 1)).erase (t + 2)
    set S_keep : Finset ℕ := insert (t + 2) S_base
    -- Step 1: replace `{1, t + 1}` with `{1, t + 2}` on RHS via `partCountSet_pair_one_anti`.
    let R_rest : Finset ℕ := S_base ∪ {2, 3, 2 * t + 2, 2 * t + 3, 2 * t + 4}
    have hdisj1 : Disjoint ({1, t + 2} : Finset ℕ) R_rest := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      simp only [R_rest, S_base, Finset.mem_union, Finset.mem_erase, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton] at hx2
      omega
    have hdisj2 : Disjoint ({1, t + 1} : Finset ℕ) R_rest := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      simp only [R_rest, S_base, Finset.mem_union, Finset.mem_erase, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton] at hx2
      omega
    have hRHS_eq : ((Finset.Icc 1 (2 * t + 4)).erase (t + 2)) = ({1, t + 1} : Finset ℕ) ∪ R_rest := by
      ext x
      simp only [R_rest, S_base, Finset.mem_union, Finset.mem_erase, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton]
      omega
    have hMID_eq : ({1, t + 2} : Finset ℕ) ∪ R_rest =
        S_keep ∪ ({1, 2, 3, 2 * t + 2, 2 * t + 3, 2 * t + 4} : Finset ℕ) := by
      ext x
      simp only [S_keep, R_rest, S_base, Finset.mem_union, Finset.mem_erase, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton]
      omega
    have hLHS_eq : Finset.Icc 1 (2 * t + 1) = S_keep ∪ ({1, 2, 3, t + 1} : Finset ℕ) := by
      ext x
      simp only [S_keep, S_base, Finset.mem_union, Finset.mem_erase, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj_L : Disjoint S_keep ({1, 2, 3, t + 1} : Finset ℕ) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [S_keep, S_base, Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc] at hx1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      omega
    have hdisj_R : Disjoint S_keep ({1, 2, 3, 2 * t + 2, 2 * t + 3, 2 * t + 4} : Finset ℕ) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [S_keep, S_base, Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc] at hx1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      omega
    have hstep1 :
        partCountSet (S_keep ∪ ({1, 2, 3, 2 * t + 2, 2 * t + 3, 2 * t + 4} : Finset ℕ)) k ≤
          partCountSet ((Finset.Icc 1 (2 * t + 4)).erase (t + 2)) k := by
      rw [← hMID_eq, hRHS_eq]
      exact partCountSet_convolve_mono hdisj1 hdisj2
        (partCountSet_pair_one_anti (by omega) (by omega)) k
    refine le_trans ?_ hstep1
    rw [hLHS_eq, partCountSet_convolution hdisj_L (k - (t - 4)),
      partCountSet_convolution hdisj_R k]
    have hrange : Finset.range (k - (t - 4) + 1) ⊆ Finset.range (k + 1) :=
      Finset.range_mono (by omega)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hrange)
    refine Finset.sum_le_sum fun j hj => ?_
    have hjle : j ≤ k - (t - 4) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsubEq : k - (t - 4) - j = (k - j) - (t - 4) := by omega
    rw [hsubEq]
    exact Nat.mul_le_mul_left _ (tail_core_le ht (by omega))
  · rw [ite_eq_right hm]; exact Nat.zero_le _

/-! ### Section 4: Finite Head Domination (`m ≥ 24`) -/

private def headLeft (m : ℕ) : ℕ :=
  1 + ∑ t ∈ Finset.Icc 1 6,
    if 4 * t + 1 ≤ m then boundedPartCount (2 * t + 1) (m - (4 * t + 1)) else 0

private def headRight (m : ℕ) : ℕ :=
  ∑ u ∈ Finset.Icc 1 7,
    if 3 * u + 2 ≤ m then
      partCountSet ((Finset.Icc 1 (2 * u + 2)).erase (u + 1)) (m - (3 * u + 2))
    else 0

private theorem prod_Icc_one_eq_fact (K : ℕ) :
    ∏ a ∈ Finset.Icc 1 K, a = Nat.factorial K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le K)), ih, Nat.factorial_succ,
      mul_comm]

private theorem head_lt_large {m : ℕ} (hm : 680 ≤ m) : headLeft m < headRight m := by
  -- Lower bound `headRight m` by its `u = 7` term.
  set S7 : Finset ℕ := (Finset.Icc 1 16).erase 8
  have hR_ge : partCountSet S7 (m - 23) ≤ headRight m := by
    unfold headRight
    have h7 : 7 ∈ Finset.Icc 1 7 := by decide
    have hle := Finset.single_le_sum
      (f := fun u => if 3 * u + 2 ≤ m then
        partCountSet ((Finset.Icc 1 (2 * u + 2)).erase (u + 1)) (m - (3 * u + 2)) else 0)
      (fun _ _ => Nat.zero_le _) h7
    rw [ite_eq_left (by omega)] at hle
    exact hle
  have h1S7 : 1 ∈ S7 := by decide
  have hposS7 : ∀ a ∈ S7, 0 < a := by decide
  have hcardS7 : S7.card - 1 = 14 := by decide
  have hprod8 : 8 * (∏ a ∈ S7, a) = Nat.factorial 16 := by
    have h8 : 8 ∈ Finset.Icc 1 16 := by decide
    rw [Finset.mul_prod_erase (Finset.Icc 1 16) (fun a => a) h8, prod_Icc_one_eq_fact 16]
  have hlb7 := partCountSet_telescoping_lb h1S7 hposS7 (m - 23)
  rw [hcardS7] at hlb7
  -- Upper bound `headLeft m` by `boundedPartCount 13 (m - 25) + 6 * boundedPartCount 11 (m - 5)`.
  have hL_le : headLeft m ≤ boundedPartCount 13 (m - 25) + 6 * boundedPartCount 11 (m - 5) := by
    unfold headLeft
    have hsplit :
        (∑ t ∈ Finset.Icc 1 6, if 4 * t + 1 ≤ m then boundedPartCount (2 * t + 1) (m - (4 * t + 1)) else 0) =
          (∑ t ∈ Finset.Icc 1 5, boundedPartCount (2 * t + 1) (m - (4 * t + 1))) +
            boundedPartCount 13 (m - 25) := by
      rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 6), ite_eq_left (by omega)]
      refine congrArg₂ (· + ·) ?_ rfl
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht5 := (Finset.mem_Icc.mp ht).2
      rw [ite_eq_left (by omega)]
    rw [hsplit]
    have h1_le : 1 ≤ boundedPartCount 11 (m - 5) := by
      have h1 : partCountSet ({1} : Finset ℕ) (m - 5) ≤ boundedPartCount 11 (m - 5) :=
        partCountSet_mono_set (by decide : ({1} : Finset ℕ) ⊆ Finset.Icc 1 11) (m - 5)
      rw [partCountSet_singleton_one] at h1
      exact h1
    have h5_le :
        (∑ t ∈ Finset.Icc 1 5, boundedPartCount (2 * t + 1) (m - (4 * t + 1))) ≤
          5 * boundedPartCount 11 (m - 5) := by
      calc
        (∑ t ∈ Finset.Icc 1 5, boundedPartCount (2 * t + 1) (m - (4 * t + 1)))
            ≤ ∑ _t ∈ Finset.Icc 1 5, boundedPartCount 11 (m - 5) := by
              refine Finset.sum_le_sum fun t ht => ?_
              rcases Finset.mem_Icc.mp ht with ⟨ht1, ht5⟩
              exact (boundedPartCount_mono_K (by omega : 2 * t + 1 ≤ 11) _).trans
                (boundedPartCount_mono_n (by decide : 1 ≤ 11) (by omega))
        _ = 5 * boundedPartCount 11 (m - 5) := by simp
    omega
  have hub13 := boundedPartCount_telescoping_ub (by decide : 1 ≤ 13) (m - 25)
  have hub11 := boundedPartCount_telescoping_ub (by decide : 1 ≤ 11) (m - 5)
  have hshift13 : m - 25 + 13 * (13 + 1) / 2 = m + 66 := by omega
  have hshift11 : m - 5 + 11 * (11 + 1) / 2 ≤ m + 66 := by omega
  rw [hshift13] at hub13
  have hub11' : Nat.factorial 10 * Nat.factorial 11 * boundedPartCount 11 (m - 5) ≤ (m + 66) ^ 10 :=
    hub11.trans (Nat.pow_le_pow_left hshift11 10)
  -- Scale both bounds to denominator `D_lb := 14! * ∏ S7` via pure factorial recurrences.
  set D_lb := Nat.factorial 14 * (∏ a ∈ S7, a)
  have hf14 : Nat.factorial 14 = 14 * 13 * Nat.factorial 12 := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; ring
  have hf16 : Nat.factorial 16 = 16 * 15 * 14 * Nat.factorial 13 := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; ring
  have hf12 : Nat.factorial 12 = 12 * 11 * Nat.factorial 10 := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; ring
  have hf13 : Nat.factorial 13 = 13 * 12 * Nat.factorial 11 := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; ring
  have hA8 : 8 * D_lb = 8 * (76440 * (Nat.factorial 12 * Nat.factorial 13)) := by
    calc
      8 * D_lb = Nat.factorial 14 * (8 * ∏ a ∈ S7, a) := by dsimp [D_lb]; ring
      _ = Nat.factorial 14 * Nat.factorial 16 := by rw [hprod8]
      _ = (14 * 13 * Nat.factorial 12) * (16 * 15 * 14 * Nat.factorial 13) := by rw [hf14, hf16]
      _ = 8 * (76440 * (Nat.factorial 12 * Nat.factorial 13)) := by ring
  have hA_eq : D_lb = 76440 * (Nat.factorial 12 * Nat.factorial 13) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) hA8
  have hB_eq : 6 * D_lb = 9444314880 * (Nat.factorial 10 * Nat.factorial 11) := by
    rw [hA_eq, hf12, hf13]; ring
  have hLHS_scaled :
      D_lb * headLeft m ≤ 76440 * (m + 66) ^ 12 + 9444314880 * (m + 66) ^ 10 := by
    calc
      D_lb * headLeft m
          ≤ D_lb * (boundedPartCount 13 (m - 25) + 6 * boundedPartCount 11 (m - 5)) :=
            Nat.mul_le_mul_left D_lb hL_le
      _ = 76440 * (Nat.factorial 12 * Nat.factorial 13 * boundedPartCount 13 (m - 25)) +
            9444314880 * (Nat.factorial 10 * Nat.factorial 11 * boundedPartCount 11 (m - 5)) := by
            rw [mul_add, ← mul_assoc, mul_comm D_lb 6, hB_eq, hA_eq]; ring
      _ ≤ 76440 * (m + 66) ^ 12 + 9444314880 * (m + 66) ^ 10 :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hub13) (Nat.mul_le_mul_left _ hub11')
  -- Homogeneous ratio bound at `u = m - 23 ≥ 657`.
  set u := m - 23
  have hu : 657 ≤ u := by omega
  have hlin : 657 * (m + 66) ≤ 746 * u := by omega
  have hpow12 : 657 ^ 14 * (m + 66) ^ 12 ≤ 746 ^ 12 * u ^ 14 := by
    have h1 := Nat.pow_le_pow_left hlin 12
    rw [mul_pow, mul_pow] at h1
    have h2 : 657 ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hu 2
    calc
      657 ^ 14 * (m + 66) ^ 12 = 657 ^ 2 * (657 ^ 12 * (m + 66) ^ 12) := by ring
      _ ≤ u ^ 2 * (746 ^ 12 * u ^ 12) := Nat.mul_le_mul h2 h1
      _ = 746 ^ 12 * u ^ 14 := by ring
  have hpow10 : 657 ^ 14 * (m + 66) ^ 10 ≤ 746 ^ 10 * u ^ 14 := by
    have h1 := Nat.pow_le_pow_left hlin 10
    rw [mul_pow, mul_pow] at h1
    have h2 : 657 ^ 4 ≤ u ^ 4 := Nat.pow_le_pow_left hu 4
    calc
      657 ^ 14 * (m + 66) ^ 10 = 657 ^ 4 * (657 ^ 10 * (m + 66) ^ 10) := by ring
      _ ≤ u ^ 4 * (746 ^ 10 * u ^ 10) := Nat.mul_le_mul h2 h1
      _ = 746 ^ 10 * u ^ 14 := by ring
  have hconst : 76440 * 746 ^ 12 + 9444314880 * 746 ^ 10 < 657 ^ 14 := by decide +kernel
  have hu_pos : 0 < u ^ 14 := Nat.pow_pos (by omega)
  have hstrict_u : 76440 * (m + 66) ^ 12 + 9444314880 * (m + 66) ^ 10 < u ^ 14 := by
    have hmul :
        657 ^ 14 * (76440 * (m + 66) ^ 12 + 9444314880 * (m + 66) ^ 10) < 657 ^ 14 * u ^ 14 := by
      calc
        657 ^ 14 * (76440 * (m + 66) ^ 12 + 9444314880 * (m + 66) ^ 10)
            = 76440 * (657 ^ 14 * (m + 66) ^ 12) + 9444314880 * (657 ^ 14 * (m + 66) ^ 10) := by ring
        _ ≤ 76440 * (746 ^ 12 * u ^ 14) + 9444314880 * (746 ^ 10 * u ^ 14) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hpow12) (Nat.mul_le_mul_left _ hpow10)
        _ = (76440 * 746 ^ 12 + 9444314880 * 746 ^ 10) * u ^ 14 := by ring
        _ < 657 ^ 14 * u ^ 14 := Nat.mul_lt_mul_of_pos_right hconst hu_pos
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hD_lt : D_lb * headLeft m < D_lb * headRight m := by
    calc
      D_lb * headLeft m ≤ 76440 * (m + 66) ^ 12 + 9444314880 * (m + 66) ^ 10 := hLHS_scaled
      _ < u ^ 14 := hstrict_u
      _ ≤ D_lb * partCountSet S7 u := hlb7
      _ ≤ D_lb * headRight m := Nat.mul_le_mul_left D_lb hR_ge
  exact Nat.lt_of_mul_lt_mul_left hD_lt

/-- Lockstep `O(N)` checker for `headLeft m < headRight m` on `24 ≤ m ≤ 679`. -/
private def checkHeadGo : ℕ →
    List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ →
    List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => true
  | k + 1, l1, l2, l3, l4, l5, l6, r1, r2, r3, r4, r5, r6, r7 =>
      match l1, l2, l3, l4, l5, l6, r1, r2, r3, r4, r5, r6, r7 with
      | a1 :: t1, a2 :: t2, a3 :: t3, a4 :: t4, a5 :: t5, a6 :: t6,
        b1 :: u1, b2 :: u2, b3 :: u3, b4 :: u4, b5 :: u5, b6 :: u6, b7 :: u7 =>
          decide (1 + a1 + a2 + a3 + a4 + a5 + a6 < b1 + b2 + b3 + b4 + b5 + b6 + b7) &&
          checkHeadGo k t1 t2 t3 t4 t5 t6 u1 u2 u3 u4 u5 u6 u7
      | _, _, _, _, _, _, _, _, _, _, _, _, _ => false

private theorem checkHeadGo_sound :
    ∀ (steps : ℕ)
      (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 b7 : List ℕ),
      checkHeadGo steps a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 b7 = true →
      ∀ i < steps,
        1 + a1[i]! + a2[i]! + a3[i]! + a4[i]! + a5[i]! + a6[i]! <
          b1[i]! + b2[i]! + b3[i]! + b4[i]! + b5[i]! + b6[i]! + b7[i]! := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ i hi; omega
  | succ k ih =>
    intro a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 b7 hchk i hi
    dsimp only [checkHeadGo] at hchk
    split at hchk
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      cases i with
      | zero => simpa using hchk.1
      | succ i' => simpa using ih _ _ _ _ _ _ _ _ _ _ _ _ _ hchk.2 i' (by omega)
    · exact absurd hchk (by decide)

private def checkHeadMid : Bool :=
  let N := 679
  let a1 := (dpBoundedList 3 N).drop 19
  let a2 := (dpBoundedList 5 N).drop 15
  let a3 := (dpBoundedList 7 N).drop 11
  let a4 := (dpBoundedList 9 N).drop 7
  let a5 := (dpBoundedList 11 N).drop 3
  let a6 := 0 :: dpBoundedList 13 N
  let b1 := (dpPartsList ((List.range' 1 4).erase 2) N).drop 19
  let b2 := (dpPartsList ((List.range' 1 6).erase 3) N).drop 16
  let b3 := (dpPartsList ((List.range' 1 8).erase 4) N).drop 13
  let b4 := (dpPartsList ((List.range' 1 10).erase 5) N).drop 10
  let b5 := (dpPartsList ((List.range' 1 12).erase 6) N).drop 7
  let b6 := (dpPartsList ((List.range' 1 14).erase 7) N).drop 4
  let b7 := (dpPartsList ((List.range' 1 16).erase 8) N).drop 1
  checkHeadGo 656 a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 b7

private theorem checkHeadMid_true : checkHeadMid = true := by
  decide +kernel

private theorem dpParts_erase_getElem (K c N n : ℕ) (hn : n ≤ N) :
    (dpPartsList ((List.range' 1 K).erase c) N)[n]! =
      partCountSet ((Finset.Icc 1 K).erase c) n := by
  have hnodup : ((List.range' 1 K).erase c).Nodup := List.Nodup.erase c List.nodup_range'
  have hpos : ∀ a ∈ (List.range' 1 K).erase c, 0 < a := fun a ha => by
    have := List.mem_range'.mp (List.mem_of_mem_erase ha)
    omega
  have htoFinset : ((List.range' 1 K).erase c).toFinset = (Finset.Icc 1 K).erase c := by
    ext a
    simp only [List.mem_toFinset, Finset.mem_erase, Finset.mem_Icc]
    rw [List.Nodup.mem_erase_iff List.nodup_range']
    simp only [List.mem_range']
    constructor
    · rintro ⟨hne, i, hi, rfl⟩; exact ⟨hne, by omega, by omega⟩
    · rintro ⟨hne, h1, hK⟩; exact ⟨hne, a - 1, by omega, by omega⟩
  rw [dpList_getElem_eq_partCountSet hnodup hpos hn, htoFinset]

private theorem getElem_drop_eq {xs : List ℕ} {d i : ℕ} (h : d + i < xs.length) :
    (xs.drop d)[i]! = xs[d + i]! := by
  have hlt : i < (xs.drop d).length := by simp; omega
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getElem_drop, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private theorem head_lt_mid {m : ℕ} (hm1 : 24 ≤ m) (hm2 : m < 680) :
    headLeft m < headRight m := by
  have hchk := checkHeadMid_true
  dsimp only [checkHeadMid] at hchk
  have h := checkHeadGo_sound 656 _ _ _ _ _ _ _ _ _ _ _ _ _ hchk (m - 24) (by omega)
  have hlenB : ∀ K, (dpBoundedList K 679).length = 680 := fun K => by
    unfold dpBoundedList
    exact dpPartsList_length List.nodup_range' (fun a ha => by rw [List.mem_range'] at ha; omega) 679
  have hlenE : ∀ K c, (dpPartsList ((List.range' 1 K).erase c) 679).length = 680 := fun K c =>
    dpPartsList_length (List.Nodup.erase c List.nodup_range')
      (fun a ha => by have := List.mem_range'.mp (List.mem_of_mem_erase ha); omega) 679
  have ha1 : ((dpBoundedList 3 679).drop 19)[m - 24]! = boundedPartCount 3 (m - 5) := by
    rw [getElem_drop_eq (by rw [hlenB]; omega), show 19 + (m - 24) = m - 5 by omega]
    exact dpBoundedList_getElem_eq_boundedPartCount 3 (by omega)
  have ha2 : ((dpBoundedList 5 679).drop 15)[m - 24]! = boundedPartCount 5 (m - 9) := by
    rw [getElem_drop_eq (by rw [hlenB]; omega), show 15 + (m - 24) = m - 9 by omega]
    exact dpBoundedList_getElem_eq_boundedPartCount 5 (by omega)
  have ha3 : ((dpBoundedList 7 679).drop 11)[m - 24]! = boundedPartCount 7 (m - 13) := by
    rw [getElem_drop_eq (by rw [hlenB]; omega), show 11 + (m - 24) = m - 13 by omega]
    exact dpBoundedList_getElem_eq_boundedPartCount 7 (by omega)
  have ha4 : ((dpBoundedList 9 679).drop 7)[m - 24]! = boundedPartCount 9 (m - 17) := by
    rw [getElem_drop_eq (by rw [hlenB]; omega), show 7 + (m - 24) = m - 17 by omega]
    exact dpBoundedList_getElem_eq_boundedPartCount 9 (by omega)
  have ha5 : ((dpBoundedList 11 679).drop 3)[m - 24]! = boundedPartCount 11 (m - 21) := by
    rw [getElem_drop_eq (by rw [hlenB]; omega), show 3 + (m - 24) = m - 21 by omega]
    exact dpBoundedList_getElem_eq_boundedPartCount 11 (by omega)
  have ha6 : (0 :: dpBoundedList 13 679)[m - 24]! =
      if 25 ≤ m then boundedPartCount 13 (m - 25) else 0 := by
    by_cases h25 : 25 ≤ m
    · rw [ite_eq_left h25]
      have hidx : m - 24 = (m - 25) + 1 := by omega
      rw [hidx]
      have hlt : m - 25 < (dpBoundedList 13 679).length := by rw [hlenB]; omega
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ]
      rw [← List.getElem!_eq_getElem?_getD]
      exact dpBoundedList_getElem_eq_boundedPartCount 13 (by omega)
    · rw [ite_eq_right h25]
      have h0 : m - 24 = 0 := by omega
      simp [h0]
  have hb1 : ((dpPartsList ((List.range' 1 4).erase 2) 679).drop 19)[m - 24]! =
      partCountSet ((Finset.Icc 1 4).erase 2) (m - 5) := by
    rw [getElem_drop_eq (by rw [hlenE]; omega), show 19 + (m - 24) = m - 5 by omega]
    exact dpParts_erase_getElem 4 2 679 (m - 5) (by omega)
  have hb2 : ((dpPartsList ((List.range' 1 6).erase 3) 679).drop 16)[m - 24]! =
      partCountSet ((Finset.Icc 1 6).erase 3) (m - 8) := by
    rw [getElem_drop_eq (by rw [hlenE]; omega), show 16 + (m - 24) = m - 8 by omega]
    exact dpParts_erase_getElem 6 3 679 (m - 8) (by omega)
  have hb3 : ((dpPartsList ((List.range' 1 8).erase 4) 679).drop 13)[m - 24]! =
      partCountSet ((Finset.Icc 1 8).erase 4) (m - 11) := by
    rw [getElem_drop_eq (by rw [hlenE]; omega), show 13 + (m - 24) = m - 11 by omega]
    exact dpParts_erase_getElem 8 4 679 (m - 11) (by omega)
  have hb4 : ((dpPartsList ((List.range' 1 10).erase 5) 679).drop 10)[m - 24]! =
      partCountSet ((Finset.Icc 1 10).erase 5) (m - 14) := by
    rw [getElem_drop_eq (by rw [hlenE]; omega), show 10 + (m - 24) = m - 14 by omega]
    exact dpParts_erase_getElem 10 5 679 (m - 14) (by omega)
  have hb5 : ((dpPartsList ((List.range' 1 12).erase 6) 679).drop 7)[m - 24]! =
      partCountSet ((Finset.Icc 1 12).erase 6) (m - 17) := by
    rw [getElem_drop_eq (by rw [hlenE]; omega), show 7 + (m - 24) = m - 17 by omega]
    exact dpParts_erase_getElem 12 6 679 (m - 17) (by omega)
  have hb6 : ((dpPartsList ((List.range' 1 14).erase 7) 679).drop 4)[m - 24]! =
      partCountSet ((Finset.Icc 1 14).erase 7) (m - 20) := by
    rw [getElem_drop_eq (by rw [hlenE]; omega), show 4 + (m - 24) = m - 20 by omega]
    exact dpParts_erase_getElem 14 7 679 (m - 20) (by omega)
  have hb7 : ((dpPartsList ((List.range' 1 16).erase 8) 679).drop 1)[m - 24]! =
      partCountSet ((Finset.Icc 1 16).erase 8) (m - 23) := by
    rw [getElem_drop_eq (by rw [hlenE]; omega), show 1 + (m - 24) = m - 23 by omega]
    exact dpParts_erase_getElem 16 8 679 (m - 23) (by omega)
  rw [ha1, ha2, ha3, ha4, ha5, ha6, hb1, hb2, hb3, hb4, hb5, hb6, hb7] at h
  have hL_eq : headLeft m =
      1 + boundedPartCount 3 (m - 5) + boundedPartCount 5 (m - 9) +
      boundedPartCount 7 (m - 13) + boundedPartCount 9 (m - 17) +
      boundedPartCount 11 (m - 21) + (if 25 ≤ m then boundedPartCount 13 (m - 25) else 0) := by
    unfold headLeft
    rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 6),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 5),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 4),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton]
    rw [ite_eq_left (by omega : 4 * 1 + 1 ≤ m), ite_eq_left (by omega : 4 * 2 + 1 ≤ m),
      ite_eq_left (by omega : 4 * 3 + 1 ≤ m), ite_eq_left (by omega : 4 * 4 + 1 ≤ m),
      ite_eq_left (by omega : 4 * 5 + 1 ≤ m)]
    change 1 + (boundedPartCount 3 (m - 5) + boundedPartCount 5 (m - 9) +
      boundedPartCount 7 (m - 13) + boundedPartCount 9 (m - 17) +
      boundedPartCount 11 (m - 21) + (if 25 ≤ m then boundedPartCount 13 (m - 25) else 0)) = _
    omega
  have hR_eq : headRight m =
      partCountSet ((Finset.Icc 1 4).erase 2) (m - 5) +
      partCountSet ((Finset.Icc 1 6).erase 3) (m - 8) +
      partCountSet ((Finset.Icc 1 8).erase 4) (m - 11) +
      partCountSet ((Finset.Icc 1 10).erase 5) (m - 14) +
      partCountSet ((Finset.Icc 1 12).erase 6) (m - 17) +
      partCountSet ((Finset.Icc 1 14).erase 7) (m - 20) +
      partCountSet ((Finset.Icc 1 16).erase 8) (m - 23) := by
    unfold headRight
    rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 7),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 6),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 5),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 4),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton]
    rw [ite_eq_left (by omega : 3 * 1 + 2 ≤ m), ite_eq_left (by omega : 3 * 2 + 2 ≤ m),
      ite_eq_left (by omega : 3 * 3 + 2 ≤ m), ite_eq_left (by omega : 3 * 4 + 2 ≤ m),
      ite_eq_left (by omega : 3 * 5 + 2 ≤ m), ite_eq_left (by omega : 3 * 6 + 2 ≤ m),
      ite_eq_left (by omega : 3 * 7 + 2 ≤ m)]
  rw [hL_eq, hR_eq]
  exact h

private theorem leftoverOdd_lt_unusedU1 {m : ℕ} (hm : 24 ≤ m) :
    (leftoverOdd m).card < (unusedU1 m).card := by
  rw [leftoverOdd_card m (by omega), unusedU1_card m]
  have hL_split :
      (1 + ∑ t ∈ Finset.Icc 1 m, if 4 * t + 1 ≤ m then boundedPartCount (2 * t + 1) (m - (4 * t + 1)) else 0) =
        headLeft m + ∑ t ∈ Finset.Icc 7 (m - 1),
          if 4 * t + 1 ≤ m then boundedPartCount (2 * t + 1) (m - (4 * t + 1)) else 0 := by
    unfold headLeft
    rw [add_assoc]
    congr 1
    have htop : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [htop, Finset.sum_insert (by simp; omega), ite_eq_right (by omega), zero_add]
    have hdisj : Disjoint (Finset.Icc 1 6) (Finset.Icc 7 (m - 1)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    have hunion : Finset.Icc 1 6 ∪ Finset.Icc 7 (m - 1) = Finset.Icc 1 (m - 1) := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_union hdisj]
  have hR_split :
      (∑ u ∈ Finset.Icc 1 m,
        if 3 * u + 2 ≤ m then
          partCountSet ((Finset.Icc 1 (2 * u + 2)).erase (u + 1)) (m - (3 * u + 2))
        else 0) =
      headRight m +
        ∑ u ∈ Finset.Icc 8 m,
          if 3 * u + 2 ≤ m then
            partCountSet ((Finset.Icc 1 (2 * u + 2)).erase (u + 1)) (m - (3 * u + 2))
          else 0 := by
    unfold headRight
    have hdisj : Disjoint (Finset.Icc 1 7) (Finset.Icc 8 m) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    have hunion : Finset.Icc 1 7 ∪ Finset.Icc 8 m = Finset.Icc 1 m := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_union hdisj]
  rw [hL_split, hR_split]
  have hhead : headLeft m < headRight m := by
    by_cases h680 : 680 ≤ m
    · exact head_lt_large h680
    · exact head_lt_mid hm (by omega)
  have htail :
      (∑ t ∈ Finset.Icc 7 (m - 1),
        if 4 * t + 1 ≤ m then boundedPartCount (2 * t + 1) (m - (4 * t + 1)) else 0) ≤
      ∑ u ∈ Finset.Icc 8 m,
        if 3 * u + 2 ≤ m then
          partCountSet ((Finset.Icc 1 (2 * u + 2)).erase (u + 1)) (m - (3 * u + 2))
        else 0 := by
    have hshift :
        (∑ u ∈ Finset.Icc 8 m,
          if 3 * u + 2 ≤ m then
            partCountSet ((Finset.Icc 1 (2 * u + 2)).erase (u + 1)) (m - (3 * u + 2))
          else 0) =
        ∑ t ∈ Finset.Icc 7 (m - 1),
          if 3 * (t + 1) + 2 ≤ m then
            partCountSet ((Finset.Icc 1 (2 * (t + 1) + 2)).erase (t + 2)) (m - (3 * (t + 1) + 2))
          else 0 := by
      symm
      refine Finset.sum_bij (fun t _ => t + 1) ?hi ?inj ?surj ?eq
      · intro t ht; rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ h; omega
      · intro u hu; rcases Finset.mem_Icc.mp hu with ⟨h1, h2⟩
        exact ⟨u - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hshift]
    exact Finset.sum_le_sum fun t ht => tail_domination_term (Finset.mem_Icc.mp ht).1 m
  omega

/-! ### Section 5: Small Odd Values (`7 ≤ m ≤ 23`) and Main Theorems -/

private def dpOddOd (m : ℕ) : ℕ :=
  ((List.range (m + 1)).map fun ℓ =>
    ((List.range (m + 1)).map fun j =>
      if E_od ℓ j ≤ m then (dpBoundedList (ℓ + (2 * j + 1)) m)[m - E_od ℓ j]! else 0).sum).sum

private def dpOddEd (m : ℕ) : ℕ :=
  ((List.range (m + 1)).map fun u =>
    ((List.range' 1 m).map fun t =>
      if E_ed u t ≤ m then (dpBoundedList (2 * u + 1 + t) m)[m - E_ed u t]! else 0).sum).sum

private theorem sum_range_eq_list_map_sum (n : ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ Finset.range n, f x) = ((List.range n).map f).sum := by
  have h1 : Finset.range n = (List.range n).toFinset := by
    ext x; simp
  rw [h1, List.sum_toFinset _ List.nodup_range]

private theorem sum_Icc_one_eq_list_map_sum (n : ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ Finset.Icc 1 n, f x) = ((List.range' 1 n).map f).sum := by
  have h1 : Finset.Icc 1 n = (List.range' 1 n).toFinset := by
    ext x
    simp only [Finset.mem_Icc, List.mem_toFinset, List.mem_range']
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [h1, List.sum_toFinset _ List.nodup_range']

private theorem dpOddOd_eq (m : ℕ) : dpOddOd m = q_od_eu .andrews (2 * m + 1) := by
  rw [q_od_eu_andrews_odd_eq_sum_bounded m]
  unfold dpOddOd
  rw [sum_range_eq_list_map_sum]
  congr 1
  refine List.map_congr_left fun ℓ _ => ?_
  rw [sum_range_eq_list_map_sum]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  split_ifs with hE
  · exact dpBoundedList_getElem_eq_boundedPartCount _ (by omega)
  · rfl

private theorem dpOddEd_eq (m : ℕ) : dpOddEd m = q_ed_ou .andrews (2 * m + 1) := by
  rw [q_ed_ou_andrews_odd_eq_sum_bounded m]
  unfold dpOddEd
  rw [sum_range_eq_list_map_sum]
  congr 1
  refine List.map_congr_left fun u _ => ?_
  rw [sum_Icc_one_eq_list_map_sum]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  split_ifs with hE
  · exact dpBoundedList_getElem_eq_boundedPartCount _ (by omega)
  · rfl

private theorem check_small_odd_8_23 :
    ((List.range' 8 16).all fun m => decide (dpOddOd m < dpOddEd m)) = true := by
  decide +kernel

private theorem check_sharp_7 : dpOddEd 7 < dpOddOd 7 := by
  decide +kernel

/-- Conjecture 10.1 (second part) of Alanazi–Kalita–Mahanta–Saikia (`arXiv:2611.38934v1`):
in Convention (A), `q_od_eu .andrews (2 * m + 1) < q_ed_ou .andrews (2 * m + 1)`
for all `m ≥ 8` (i.e. all odd integers `n > 15`). -/
theorem conjecture_parity_odd_andrews {m : ℕ} (hm : 8 ≤ m) :
    q_od_eu .andrews (2 * m + 1) < q_ed_ou .andrews (2 * m + 1) := by
  by_cases h24 : 24 ≤ m
  · have hinj := q_ed_ou_andrews_odd_sub_leftover m (by omega)
    have hlt := leftoverOdd_lt_unusedU1 h24
    omega
  · have hmem : m ∈ List.range' 8 16 := by
      rw [List.mem_range']
      exact ⟨m - 8, by omega, by omega⟩
    have hlt : dpOddOd m < dpOddEd m := by
      have hall := List.all_eq_true.mp check_small_odd_8_23 m hmem
      exact of_decide_eq_true hall
    rw [dpOddOd_eq, dpOddEd_eq] at hlt
    exact hlt

/-- Sharp boundary failure of Conjecture 10.1 (second part) at `n = 15`:
`q_ed_ou .andrews 15 < q_od_eu .andrews 15` (`7 < 8`). -/
theorem conjecture_parity_odd_andrews_sharp_15 :
    q_ed_ou .andrews 15 < q_od_eu .andrews 15 := by
  have h := check_sharp_7
  rw [dpOddEd_eq 7, dpOddOd_eq 7] at h
  exact h

end TruthMines.Results.ParitySeparatedPartitions
