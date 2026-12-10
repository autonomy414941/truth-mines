import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.Sort
import TruthMines.ParitySeparatedPartitions.Defs
import TruthMines.ParitySeparatedPartitions.BoundedPartitions
import TruthMines.ParitySeparatedPartitions.OddConventionA

/-!
# Even Convention (A) Parity-Separated Partition Inequality (Remark 10.2 Open Problem)

Proves the even-`n` Convention (A) parity-bias inequality posed in Remark 10.2 of
Alanazi–Kalita–Mahanta–Saikia (`arXiv:2611.38934v1`):
* `q_od_eu .andrews (2 * m) < q_ed_ou .andrews (2 * m)` for every `m ≥ 1`
  (i.e. `q_od_eu .andrews n < q_ed_ou .andrews n` for every even `n ≥ 2`), and
* combined with `conjecture_parity_odd_andrews`, `q_od_eu .andrews n < q_ed_ou .andrews n`
  for every integer `n > 15` of either parity.

The proof constructs an explicit, purely combinatorial injection from
`Q_od_eu .andrews (2 * m)` into `(Q_ed_ou .andrews (2 * m)).erase {2 * m}`:
for any `p ∈ Q_od_eu .andrews (2 * m)`, the number `k` of odd parts is even and `k ≥ 2`.
* When the number `ℓ` of even parts is even (`ℓ ≡ 0 ≡ k (mod 2)`), `C(e; o)` produces
  `ℓ` odd upper parts and `k ≥ 2` (even) distinct even lower parts.
* When `ℓ` is odd (`ℓ ≡ 1 ≡ k - 1 (mod 2)`), peeling off the largest odd part `o_0`
  and applying `o_0 ∪ C(e; o_1, ..., o_{k - 1})` produces `ℓ + 1 ≥ 2` odd upper parts
  (with `o_0` uniquely in the last sorted position) and `k - 1 ≥ 1` (odd) distinct even
  lower parts.
The two branches have disjoint images by parity of the output even-part count, and both
miss the single-part even partition `{2 * m} ∈ Q_ed_ou .andrews (2 * m)` (`0` odd parts,
`1` even part).
-/

set_option autoImplicit false

namespace TruthMines.ParitySeparatedPartitions

open scoped BigOperators

/-! ### Section 1: Sorted Parity Vectors and Even-Weight Parity Invariants -/

private theorem even_sum_of_forall_even_ev {s : Multiset ℕ} (h : ∀ x ∈ s, Even x) :
    Even s.sum := by
  induction s using Multiset.induction_on with
  | empty => exact Even.zero
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact (h a (Multiset.mem_cons_self a s)).add
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

private theorem sum_mod_two_eq_card_mod_two_of_forall_odd_ev {s : Multiset ℕ}
    (h : ∀ x ∈ s, Odd x) : s.sum % 2 = s.card % 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have ha : a % 2 = 1 := Nat.odd_iff.mp (h a (Multiset.mem_cons_self a s))
    have ih' := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    omega

private theorem even_card_partsOfParity_odd {m : ℕ} (p : Nat.Partition (2 * m)) :
    Even (partsOfParity .odd p).card := by
  have hsum := partsOfParity_sum_add_flip .even p
  simp only [Parity.flip_even] at hsum
  have heven : Even (partsOfParity .even p).sum :=
    even_sum_of_forall_even_ev fun x hx => (mem_partsOfParity.mp hx).2
  have hmod : (partsOfParity .odd p).sum % 2 = (partsOfParity .odd p).card % 2 :=
    sum_mod_two_eq_card_mod_two_of_forall_odd_ev fun x hx => (mem_partsOfParity.mp hx).2
  rcases heven with ⟨r, hr⟩
  rw [Nat.even_iff]
  omega

private theorem q_od_eu_even_odd_card_ge_two {m : ℕ} {p : Nat.Partition (2 * m)}
    (hp : p ∈ Q_od_eu .andrews (2 * m)) :
    2 ≤ (partsOfParity .odd p).card := by
  have hev := even_card_partsOfParity_odd p
  simp only [Q_od_eu, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    separatedPred, Parity.flip_odd, satisfiesMult_unrestricted, satisfiesMult_distinct,
    forall_const, reduceCtorEq, false_and, not_false_eq_true, ne_eq] at hp
  have hne : (partsOfParity .odd p).card ≠ 0 := fun h0 =>
    hp.2.2.2 (Multiset.card_eq_zero.mp h0)
  rcases hev with ⟨r, hr⟩
  omega

private def evenVecEv {n : ℕ} (p : Nat.Partition n) : Fin (partsOfParity .even p).card → ℕ :=
  (sortedListEquiv _ ⟨partsOfParity .even p, rfl⟩).1

private def oddVecEv {n : ℕ} (p : Nat.Partition n) : Fin (partsOfParity .odd p).card → ℕ :=
  (sortedListEquiv _ ⟨partsOfParity .odd p, rfl⟩).1

private theorem evenVecEv_mem {n : ℕ} (p : Nat.Partition n)
    (i : Fin (partsOfParity .even p).card) :
    evenVecEv p i ∈ partsOfParity .even p :=
  (sortedListEquiv_mem _ ⟨partsOfParity .even p, rfl⟩ (evenVecEv p i)).mpr ⟨i, rfl⟩

private theorem oddVecEv_mem {n : ℕ} (p : Nat.Partition n)
    (j : Fin (partsOfParity .odd p).card) :
    oddVecEv p j ∈ partsOfParity .odd p :=
  (sortedListEquiv_mem _ ⟨partsOfParity .odd p, rfl⟩ (oddVecEv p j)).mpr ⟨j, rfl⟩

private theorem evenVecEv_even {n : ℕ} (p : Nat.Partition n)
    (i : Fin (partsOfParity .even p).card) :
    Even (evenVecEv p i) :=
  (mem_partsOfParity.mp (evenVecEv_mem p i)).2

private theorem oddVecEv_odd {n : ℕ} (p : Nat.Partition n)
    (j : Fin (partsOfParity .odd p).card) :
    Odd (oddVecEv p j) :=
  (mem_partsOfParity.mp (oddVecEv_mem p j)).2

private theorem evenVecEv_dec {n : ℕ} (p : Nat.Partition n)
    (i : Fin (partsOfParity .even p).card)
    (hi : i.1 + 1 < (partsOfParity .even p).card) :
    evenVecEv p ⟨i.1 + 1, hi⟩ ≤ evenVecEv p i :=
  (sortedListEquiv _ ⟨partsOfParity .even p, rfl⟩).2 i hi

private theorem evenVecEv_sum_add_oddVecEv_sum {n : ℕ} (p : Nat.Partition n) :
    (∑ i, evenVecEv p i) + (∑ j, oddVecEv p j) = n := by
  unfold evenVecEv oddVecEv
  rw [sortedListEquiv_sum _ ⟨partsOfParity .even p, rfl⟩,
    sortedListEquiv_sum _ ⟨partsOfParity .odd p, rfl⟩]
  have hs := partsOfParity_sum_add_flip .even p
  simpa only [Parity.flip_even] using hs

private theorem q_od_eu_oddVecEv_ge_three {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Q_od_eu .andrews n) (j : Fin (partsOfParity .odd p).card) :
    3 ≤ oddVecEv p j := by
  simp only [Q_od_eu, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    separatedPred, Parity.flip_odd, satisfiesMult_unrestricted, satisfiesMult_distinct,
    forall_const, reduceCtorEq, false_and, not_false_eq_true, ne_eq] at hp
  have hmem := (mem_partsOfParity.mp (oddVecEv_mem p j)).1
  have hpos := p.parts_pos hmem
  have hne1 : oddVecEv p j ≠ 1 := fun h => hp.2.2.1 (by simpa [h] using hmem)
  rcases oddVecEv_odd p j with ⟨r, hr⟩
  omega

private theorem q_od_eu_oddVecEv_lt_evenVecEv {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Q_od_eu .andrews n) (i : Fin (partsOfParity .even p).card)
    (j : Fin (partsOfParity .odd p).card) :
    oddVecEv p j < evenVecEv p i := by
  simp only [Q_od_eu, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    separatedPred, Parity.flip_odd, satisfiesMult_unrestricted, satisfiesMult_distinct,
    forall_const, reduceCtorEq, false_and, not_false_eq_true, ne_eq] at hp
  exact hp.2.1 (evenVecEv p i) (evenVecEv_mem p i) (oddVecEv p j) (oddVecEv_mem p j)

private theorem q_od_eu_even_evenVecEv_ge_four {m : ℕ} {p : Nat.Partition (2 * m)}
    (hp : p ∈ Q_od_eu .andrews (2 * m)) (i : Fin (partsOfParity .even p).card) :
    4 ≤ evenVecEv p i := by
  have hk2 := q_od_eu_even_odd_card_ge_two hp
  have hlt := q_od_eu_oddVecEv_lt_evenVecEv hp i ⟨0, by omega⟩
  have h3 := q_od_eu_oddVecEv_ge_three hp ⟨0, by omega⟩
  rcases evenVecEv_even p i with ⟨r, hr⟩
  omega

private theorem q_od_eu_oddVecEv_sdec {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Q_od_eu .andrews n) (j : Fin (partsOfParity .odd p).card)
    (hj : j.1 + 1 < (partsOfParity .odd p).card) :
    oddVecEv p ⟨j.1 + 1, hj⟩ < oddVecEv p j := by
  simp only [Q_od_eu, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    separatedPred, Parity.flip_odd, satisfiesMult_unrestricted, satisfiesMult_distinct,
    forall_const, reduceCtorEq, false_and, not_false_eq_true, ne_eq] at hp
  exact (sortedListEquiv_nodup_iff _ ⟨partsOfParity .odd p, rfl⟩).mp hp.1 j hj

private theorem strictAnti_of_step_ev {L : ℕ} {v : Fin L → ℕ}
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

/-! ### Section 2: Parity Conversion Operators and `Q_ed_ou` Constructor -/

private def mkParityPartitionEv {n s t : ℕ} (o : Fin s → ℕ) (e : Fin t → ℕ)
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

private theorem partsOfParity_odd_mkEv {n s t : ℕ} (o : Fin s → ℕ) (e : Fin t → ℕ)
    (ho_pos : ∀ i, 0 < o i) (he_pos : ∀ j, 0 < e j)
    (hsum : (∑ i : Fin s, o i) + (∑ j : Fin t, e j) = n)
    (ho_odd : ∀ i, Odd (o i)) (he_even : ∀ j, Even (e j)) :
    partsOfParity .odd (mkParityPartitionEv o e ho_pos he_pos hsum) =
      (List.ofFn o : Multiset ℕ) := by
  unfold partsOfParity mkParityPartitionEv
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

private theorem partsOfParity_even_mkEv {n s t : ℕ} (o : Fin s → ℕ) (e : Fin t → ℕ)
    (ho_pos : ∀ i, 0 < o i) (he_pos : ∀ j, 0 < e j)
    (hsum : (∑ i : Fin s, o i) + (∑ j : Fin t, e j) = n)
    (ho_odd : ∀ i, Odd (o i)) (he_even : ∀ j, Even (e j)) :
    partsOfParity .even (mkParityPartitionEv o e ho_pos he_pos hsum) =
      (List.ofFn e : Multiset ℕ) := by
  unfold partsOfParity mkParityPartitionEv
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

private theorem mkEv_mem_Q_ed_ou {n s t : ℕ} (o : Fin s → ℕ) (e : Fin t → ℕ)
    (ho_pos : ∀ i, 0 < o i) (he_pos : ∀ j, 0 < e j)
    (hsum : (∑ i : Fin s, o i) + (∑ j : Fin t, e j) = n)
    (ho_odd : ∀ i, Odd (o i)) (he_even : ∀ j, Even (e j))
    (ht : 1 ≤ t)
    (he_sdec : ∀ j : Fin t, (hj : j.1 + 1 < t) → e ⟨j.1 + 1, hj⟩ < e j)
    (hsep : ∀ i j, e j < o i)
    (he_ge2 : ∀ j, 2 ≤ e j) :
    mkParityPartitionEv o e ho_pos he_pos hsum ∈ Q_ed_ou .andrews n := by
  have hU := partsOfParity_odd_mkEv o e ho_pos he_pos hsum ho_odd he_even
  have hL := partsOfParity_even_mkEv o e ho_pos he_pos hsum ho_odd he_even
  simp only [Q_ed_ou, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    separatedPred, Parity.flip_even, satisfiesMult_unrestricted, satisfiesMult_distinct,
    forall_const, reduceCtorEq, and_false, not_false_eq_true, ne_eq, hU, hL]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Multiset.coe_nodup.mpr (List.nodup_ofFn.mpr (strictAnti_of_step_ev he_sdec).injective)
  · intro u hu l hl
    rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hu) with ⟨i, rfl⟩
    rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hl) with ⟨j, rfl⟩
    exact hsep i j
  · intro h1
    simp only [mkParityPartitionEv, Multiset.mem_add, Multiset.mem_coe, List.mem_ofFn] at h1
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

private theorem ofFn_eq_imp_eq_ev {L : ℕ} {v₁ v₂ : Fin L → ℕ}
    (hv₁ : ∀ i : Fin L, (hi : i.1 + 1 < L) → v₁ ⟨i.1 + 1, hi⟩ ≤ v₁ i)
    (hv₂ : ∀ i : Fin L, (hi : i.1 + 1 < L) → v₂ ⟨i.1 + 1, hi⟩ ≤ v₂ i)
    (h : (List.ofFn v₁ : Multiset ℕ) = (List.ofFn v₂ : Multiset ℕ)) : v₁ = v₂ := by
  have h1 : (sortedListEquiv L ⟨(List.ofFn v₁ : Multiset ℕ), by simp⟩).1 = v₁ :=
    congrArg Subtype.val ((sortedListEquiv L).right_inv ⟨v₁, hv₁⟩)
  have h2 : (sortedListEquiv L ⟨(List.ofFn v₂ : Multiset ℕ), by simp⟩).1 = v₂ :=
    congrArg Subtype.val ((sortedListEquiv L).right_inv ⟨v₂, hv₂⟩)
  have hsub : (⟨(List.ofFn v₁ : Multiset ℕ), by simp⟩ : {s : Multiset ℕ // s.card = L}) =
      ⟨(List.ofFn v₂ : Multiset ℕ), by simp⟩ := Subtype.ext h
  rw [← h1, ← h2, hsub]

private theorem sum_pm_one_ev {L c : ℕ} (hc : c ≤ L) (f : Fin L → ℕ) (hf : ∀ i, 1 ≤ f i) :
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

private def convOddEv (ℓ k : ℕ) (e : Fin ℓ → ℕ) (i : Fin ℓ) : ℕ :=
  if ℓ ≤ k then e i + 1
  else if i.1 < (ℓ + k) / 2 then e i + 1 else e i - 1

private def convEvenEv (ℓ k : ℕ) (o : Fin k → ℕ) (j : Fin k) : ℕ :=
  if ℓ ≤ k then if j.1 < (k - ℓ) / 2 then o j + 1 else o j - 1
  else o j - 1

private theorem convOddEv_dec {ℓ k : ℕ} {e : Fin ℓ → ℕ}
    (he : ∀ i : Fin ℓ, (hi : i.1 + 1 < ℓ) → e ⟨i.1 + 1, hi⟩ ≤ e i) :
    ∀ i : Fin ℓ, (hi : i.1 + 1 < ℓ) →
      convOddEv ℓ k e ⟨i.1 + 1, hi⟩ ≤ convOddEv ℓ k e i := by
  intro i hi
  have hle := he i hi
  unfold convOddEv; dsimp only; split_ifs <;> omega

private theorem convEvenEv_sdec {ℓ k : ℕ} {o : Fin k → ℕ}
    (ho : ∀ j : Fin k, (hj : j.1 + 1 < k) → o ⟨j.1 + 1, hj⟩ < o j)
    (ho3 : ∀ j, 3 ≤ o j) :
    ∀ j : Fin k, (hj : j.1 + 1 < k) →
      convEvenEv ℓ k o ⟨j.1 + 1, hj⟩ < convEvenEv ℓ k o j := by
  intro j hj
  have hlt := ho j hj
  have hge := ho3 ⟨j.1 + 1, hj⟩
  unfold convEvenEv; dsimp only; split_ifs <;> omega

private theorem convOddEv_odd {ℓ k : ℕ} {e : Fin ℓ → ℕ}
    (he_even : ∀ i, Even (e i)) (he_pos : ∀ i, 1 ≤ e i) (i : Fin ℓ) :
    Odd (convOddEv ℓ k e i) := by
  rcases he_even i with ⟨r, hr⟩
  have hpos := he_pos i
  unfold convOddEv
  split_ifs
  · exact ⟨r, by omega⟩
  · exact ⟨r, by omega⟩
  · exact ⟨r - 1, by omega⟩

private theorem convEvenEv_even {ℓ k : ℕ} {o : Fin k → ℕ}
    (ho_odd : ∀ j, Odd (o j)) (j : Fin k) :
    Even (convEvenEv ℓ k o j) := by
  rcases ho_odd j with ⟨r, hr⟩
  unfold convEvenEv
  split_ifs
  · exact ⟨r + 1, by omega⟩
  · exact ⟨r, by omega⟩
  · exact ⟨r, by omega⟩

private theorem convEvenEv_ge_two {ℓ k : ℕ} {o : Fin k → ℕ}
    (ho3 : ∀ j, 3 ≤ o j) (j : Fin k) :
    2 ≤ convEvenEv ℓ k o j := by
  have h := ho3 j
  unfold convEvenEv; split_ifs <;> omega

private theorem convOddEv_pos {ℓ k : ℕ} {e : Fin ℓ → ℕ}
    (he2 : ∀ i, 2 ≤ e i) (i : Fin ℓ) :
    0 < convOddEv ℓ k e i := by
  have h := he2 i
  unfold convOddEv; split_ifs <;> omega

private theorem convEv_sep {ℓ k : ℕ} {e : Fin ℓ → ℕ} {o : Fin k → ℕ}
    (he_even : ∀ i, Even (e i)) (ho_odd : ∀ j, Odd (o j))
    (hsep : ∀ i j, o j < e i) (i : Fin ℓ) (j : Fin k) :
    convEvenEv ℓ k o j < convOddEv ℓ k e i := by
  rcases he_even i with ⟨re, hre⟩
  rcases ho_odd j with ⟨ro, hro⟩
  have hlt := hsep i j
  unfold convEvenEv convOddEv; split_ifs <;> omega

private theorem convEv_sum {ℓ k : ℕ} {e : Fin ℓ → ℕ} {o : Fin k → ℕ}
    (hpar : ℓ % 2 = k % 2) (he1 : ∀ i, 1 ≤ e i) (ho1 : ∀ j, 1 ≤ o j) :
    (∑ i : Fin ℓ, convOddEv ℓ k e i) + (∑ j : Fin k, convEvenEv ℓ k o j) =
      (∑ i : Fin ℓ, e i) + (∑ j : Fin k, o j) := by
  by_cases hlk : ℓ ≤ k
  · have hE : (∑ i : Fin ℓ, convOddEv ℓ k e i) = (∑ i : Fin ℓ, e i) + ℓ := by
      simp only [convOddEv, ite_eq_left hlk, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hO : (∑ j : Fin k, convEvenEv ℓ k o j) + (k - (k - ℓ) / 2) =
        (∑ j : Fin k, o j) + (k - ℓ) / 2 := by
      simp only [convEvenEv, ite_eq_left hlk]
      exact sum_pm_one_ev (by omega) o ho1
    omega
  · have hE : (∑ i : Fin ℓ, convOddEv ℓ k e i) + (ℓ - (ℓ + k) / 2) =
        (∑ i : Fin ℓ, e i) + (ℓ + k) / 2 := by
      simp only [convOddEv, ite_eq_right hlk]
      exact sum_pm_one_ev (by omega) e he1
    have hO : (∑ j : Fin k, convEvenEv ℓ k o j) + k = ∑ j : Fin k, o j := by
      simp only [convEvenEv, ite_eq_right hlk]
      have h := sum_pm_one_ev (c := 0) (Nat.zero_le k) o ho1
      simpa using h
    omega

private theorem convOddEv_inj {ℓ k : ℕ} {e₁ e₂ : Fin ℓ → ℕ}
    (h1 : ∀ i, 1 ≤ e₁ i) (h2 : ∀ i, 1 ≤ e₂ i)
    (heq : convOddEv ℓ k e₁ = convOddEv ℓ k e₂) : e₁ = e₂ := by
  funext i
  have hi := congrFun heq i
  have h1i := h1 i
  have h2i := h2 i
  unfold convOddEv at hi; split_ifs at hi <;> omega

private theorem convEvenEv_inj {ℓ k : ℕ} {o₁ o₂ : Fin k → ℕ}
    (h1 : ∀ j, 1 ≤ o₁ j) (h2 : ∀ j, 1 ≤ o₂ j)
    (heq : convEvenEv ℓ k o₁ = convEvenEv ℓ k o₂) : o₁ = o₂ := by
  funext j
  have hj := congrFun heq j
  have h1j := h1 j
  have h2j := h2 j
  unfold convEvenEv at hj; split_ifs at hj <;> omega

private theorem sum_fin_split_zero_ev {k : ℕ} (hk : 1 ≤ k) (f : Fin k → ℕ) :
    (∑ j : Fin k, f j) = f ⟨0, by omega⟩ + ∑ j : Fin (k - 1), f ⟨j.1 + 1, by omega⟩ := by
  have hkEq : k - 1 + 1 = k := by omega
  have hL : (∑ j : Fin (k - 1 + 1), f ⟨j.1, by omega⟩) = ∑ j : Fin k, f j :=
    Fintype.sum_equiv (finCongr hkEq) _ _ fun _ => rfl
  rw [← hL, Fin.sum_univ_succ]
  rfl

private theorem partition_ext_of_sorted_eq_ev {n : ℕ} {p₁ p₂ : Nat.Partition n}
    (hℓ : (partsOfParity .even p₁).card = (partsOfParity .even p₂).card)
    (hk : (partsOfParity .odd p₁).card = (partsOfParity .odd p₂).card)
    (he : ∀ i : Fin (partsOfParity .even p₁).card,
      evenVecEv p₁ i = evenVecEv p₂ ⟨i.1, hℓ ▸ i.2⟩)
    (ho : ∀ j : Fin (partsOfParity .odd p₁).card,
      oddVecEv p₁ j = oddVecEv p₂ ⟨j.1, hk ▸ j.2⟩) :
    p₁ = p₂ := by
  have he_ms : partsOfParity .even p₁ = partsOfParity .even p₂ := by
    have h1 : (List.ofFn (evenVecEv p₁) : Multiset ℕ) = partsOfParity .even p₁ :=
      congrArg Subtype.val ((sortedListEquiv _).left_inv ⟨partsOfParity .even p₁, rfl⟩)
    have h2 : (List.ofFn (evenVecEv p₂) : Multiset ℕ) = partsOfParity .even p₂ :=
      congrArg Subtype.val ((sortedListEquiv _).left_inv ⟨partsOfParity .even p₂, rfl⟩)
    rw [← h1, ← h2]
    congr 1
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, hℓ]) fun idx h1' h2' => ?_
    simp only [List.length_ofFn] at h1' h2'
    simp only [List.getElem_ofFn]
    exact he ⟨idx, h1'⟩
  have ho_ms : partsOfParity .odd p₁ = partsOfParity .odd p₂ := by
    have h1 : (List.ofFn (oddVecEv p₁) : Multiset ℕ) = partsOfParity .odd p₁ :=
      congrArg Subtype.val ((sortedListEquiv _).left_inv ⟨partsOfParity .odd p₁, rfl⟩)
    have h2 : (List.ofFn (oddVecEv p₂) : Multiset ℕ) = partsOfParity .odd p₂ :=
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

/-! ### Section 3: Explicit Strict Injection `phiEven` and Main Theorems -/

/-- Single-part even partition `{2 * m} ∈ Q_ed_ou .andrews (2 * m)` (`m ≥ 1`),
which has `0` odd parts and `1` even part and lies outside the image of `phiEven`. -/
private def singleEvenPart (m : ℕ) (hm : 1 ≤ m) : Nat.Partition (2 * m) :=
  mkParityPartitionEv
    (fun i : Fin 0 => i.elim0)
    (fun _ : Fin 1 => 2 * m)
    (fun i => i.elim0)
    (fun _ => by omega)
    (by simp)

private theorem singleEvenPart_mem_and_cards (m : ℕ) (hm : 1 ≤ m) :
    singleEvenPart m hm ∈ Q_ed_ou .andrews (2 * m) ∧
    (partsOfParity .odd (singleEvenPart m hm)).card = 0 ∧
    (partsOfParity .even (singleEvenPart m hm)).card = 1 := by
  have ho_odd : ∀ i : Fin 0, Odd (i.elim0 : ℕ) := fun i => i.elim0
  have he_even : ∀ _ : Fin 1, Even (2 * m) := fun _ => ⟨m, by omega⟩
  have hsum0 : (∑ i : Fin 0, (i.elim0 : ℕ)) + (∑ _ : Fin 1, 2 * m) = 2 * m := by simp
  have hU := partsOfParity_odd_mkEv (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => 2 * m)
    (fun i => i.elim0) (fun _ => by omega) hsum0 ho_odd he_even
  have hL := partsOfParity_even_mkEv (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => 2 * m)
    (fun i => i.elim0) (fun _ => by omega) hsum0 ho_odd he_even
  refine ⟨?_, by simp [singleEvenPart, hU], by simp [singleEvenPart, hL]⟩
  exact mkEv_mem_Q_ed_ou (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => 2 * m)
    (fun i => i.elim0) (fun _ => by omega) hsum0 ho_odd he_even le_rfl
    (fun j hj => by omega) (fun i => i.elim0) (fun _ => by omega)

/-- Branch A (`Even ℓ`, `Even k`, `2 ≤ k`): direct conversion `C(e; o)`. -/
private def phiEvenCaseA {m : ℕ} (p : Nat.Partition (2 * m))
    (hp : p ∈ Q_od_eu .andrews (2 * m))
    (hℓeven : Even (partsOfParity .even p).card) : Nat.Partition (2 * m) :=
  mkParityPartitionEv
    (convOddEv (partsOfParity .even p).card (partsOfParity .odd p).card (evenVecEv p))
    (convEvenEv (partsOfParity .even p).card (partsOfParity .odd p).card (oddVecEv p))
    (fun i => convOddEv_pos (fun x => by have := q_od_eu_even_evenVecEv_ge_four hp x; omega) i)
    (fun j => by
      have := convEvenEv_ge_two (ℓ := (partsOfParity .even p).card)
        (q_od_eu_oddVecEv_ge_three hp) j
      omega)
    (by
      have hpar : (partsOfParity .even p).card % 2 = (partsOfParity .odd p).card % 2 := by
        rw [Nat.even_iff.mp hℓeven, Nat.even_iff.mp (even_card_partsOfParity_odd p)]
      rw [convEv_sum hpar
        (fun i => by have := q_od_eu_even_evenVecEv_ge_four hp i; omega)
        (fun j => by have := q_od_eu_oddVecEv_ge_three hp j; omega)]
      exact evenVecEv_sum_add_oddVecEv_sum p)

private theorem phiEvenCaseA_parts {m : ℕ} (p : Nat.Partition (2 * m))
    (hp : p ∈ Q_od_eu .andrews (2 * m))
    (hℓeven : Even (partsOfParity .even p).card) :
    partsOfParity .odd (phiEvenCaseA p hp hℓeven) =
      (List.ofFn (convOddEv (partsOfParity .even p).card (partsOfParity .odd p).card
        (evenVecEv p)) : Multiset ℕ) ∧
    partsOfParity .even (phiEvenCaseA p hp hℓeven) =
      (List.ofFn (convEvenEv (partsOfParity .even p).card (partsOfParity .odd p).card
        (oddVecEv p)) : Multiset ℕ) := by
  have ho_odd := convOddEv_odd (k := (partsOfParity .odd p).card) (evenVecEv_even p)
    (fun i => by have := q_od_eu_even_evenVecEv_ge_four hp i; omega)
  have he_even := convEvenEv_even (ℓ := (partsOfParity .even p).card) (oddVecEv_odd p)
  exact ⟨partsOfParity_odd_mkEv _ _ _ _ _ ho_odd he_even,
    partsOfParity_even_mkEv _ _ _ _ _ ho_odd he_even⟩

private theorem phiEvenCaseA_mem_and_cards {m : ℕ} (p : Nat.Partition (2 * m))
    (hp : p ∈ Q_od_eu .andrews (2 * m))
    (hℓeven : Even (partsOfParity .even p).card) :
    phiEvenCaseA p hp hℓeven ∈ Q_ed_ou .andrews (2 * m) ∧
    (partsOfParity .odd (phiEvenCaseA p hp hℓeven)).card = (partsOfParity .even p).card ∧
    (partsOfParity .even (phiEvenCaseA p hp hℓeven)).card = (partsOfParity .odd p).card := by
  have hparts := phiEvenCaseA_parts p hp hℓeven
  have hk2 := q_od_eu_even_odd_card_ge_two hp
  refine ⟨?_, by simp [hparts.1], by simp [hparts.2]⟩
  exact mkEv_mem_Q_ed_ou _ _ _ _ _
    (convOddEv_odd (evenVecEv_even p)
      (fun i => by have := q_od_eu_even_evenVecEv_ge_four hp i; omega))
    (convEvenEv_even (oddVecEv_odd p))
    (by omega)
    (convEvenEv_sdec (q_od_eu_oddVecEv_sdec hp) (q_od_eu_oddVecEv_ge_three hp))
    (convEv_sep (evenVecEv_even p) (oddVecEv_odd p) (q_od_eu_oddVecEv_lt_evenVecEv hp))
    (convEvenEv_ge_two (q_od_eu_oddVecEv_ge_three hp))

/-- Branch B (`Odd ℓ`, `Even k`, `2 ≤ k`): `o_0 ∪ C(e; o_1, ..., o_{k - 1})`. -/
private def phiEvenCaseB {m : ℕ} (p : Nat.Partition (2 * m))
    (hp : p ∈ Q_od_eu .andrews (2 * m))
    (hℓodd : Odd (partsOfParity .even p).card)
    (hk2 : 2 ≤ (partsOfParity .odd p).card) : Nat.Partition (2 * m) :=
  mkParityPartitionEv
    (fun i : Fin ((partsOfParity .even p).card + 1) =>
      if h : i.1 < (partsOfParity .even p).card then
        convOddEv (partsOfParity .even p).card ((partsOfParity .odd p).card - 1)
          (evenVecEv p) ⟨i.1, h⟩
      else oddVecEv p ⟨0, by omega⟩)
    (convEvenEv (partsOfParity .even p).card ((partsOfParity .odd p).card - 1)
      (fun j : Fin ((partsOfParity .odd p).card - 1) => oddVecEv p ⟨j.1 + 1, by omega⟩))
    (fun i => by
      split_ifs with h
      · exact convOddEv_pos (fun x => by have := q_od_eu_even_evenVecEv_ge_four hp x; omega)
          ⟨i.1, h⟩
      · have := q_od_eu_oddVecEv_ge_three hp ⟨0, by omega⟩; omega)
    (fun j => by
      have := convEvenEv_ge_two (ℓ := (partsOfParity .even p).card)
        (o := fun x : Fin ((partsOfParity .odd p).card - 1) => oddVecEv p ⟨x.1 + 1, by omega⟩)
        (fun x => q_od_eu_oddVecEv_ge_three hp ⟨x.1 + 1, by omega⟩) j
      omega)
    (by
      have hpar : (partsOfParity .even p).card % 2 =
          ((partsOfParity .odd p).card - 1) % 2 := by
        have h1 : (partsOfParity .even p).card % 2 = 1 := Nat.odd_iff.mp hℓodd
        have h2 : (partsOfParity .odd p).card % 2 = 0 :=
          Nat.even_iff.mp (even_card_partsOfParity_odd p)
        omega
      have hsum_o' :
          (∑ i : Fin ((partsOfParity .even p).card + 1),
            if h : i.1 < (partsOfParity .even p).card then
              convOddEv (partsOfParity .even p).card ((partsOfParity .odd p).card - 1)
                (evenVecEv p) ⟨i.1, h⟩
            else oddVecEv p ⟨0, by omega⟩) =
          (∑ i : Fin (partsOfParity .even p).card,
            convOddEv (partsOfParity .even p).card ((partsOfParity .odd p).card - 1)
              (evenVecEv p) i) +
            oddVecEv p ⟨0, by omega⟩ := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp [i.2]
        · simp
      have hsplit := sum_fin_split_zero_ev (by omega : 1 ≤ (partsOfParity .odd p).card)
        (oddVecEv p)
      have hC := convEv_sum (ℓ := (partsOfParity .even p).card)
        (k := (partsOfParity .odd p).card - 1) (e := evenVecEv p)
        (o := fun j : Fin ((partsOfParity .odd p).card - 1) => oddVecEv p ⟨j.1 + 1, by omega⟩)
        hpar
        (fun i => by have := q_od_eu_even_evenVecEv_ge_four hp i; omega)
        (fun j => by have := q_od_eu_oddVecEv_ge_three hp ⟨j.1 + 1, by omega⟩; omega)
      have hfull := evenVecEv_sum_add_oddVecEv_sum p
      omega)

private theorem phiEvenCaseB_parts {m : ℕ} (p : Nat.Partition (2 * m))
    (hp : p ∈ Q_od_eu .andrews (2 * m))
    (hℓodd : Odd (partsOfParity .even p).card)
    (hk2 : 2 ≤ (partsOfParity .odd p).card) :
    partsOfParity .odd (phiEvenCaseB p hp hℓodd hk2) =
      (List.ofFn (fun i : Fin ((partsOfParity .even p).card + 1) =>
        if h : i.1 < (partsOfParity .even p).card then
          convOddEv (partsOfParity .even p).card ((partsOfParity .odd p).card - 1)
            (evenVecEv p) ⟨i.1, h⟩
        else oddVecEv p ⟨0, by omega⟩) : Multiset ℕ) ∧
    partsOfParity .even (phiEvenCaseB p hp hℓodd hk2) =
      (List.ofFn (convEvenEv (partsOfParity .even p).card ((partsOfParity .odd p).card - 1)
        (fun j : Fin ((partsOfParity .odd p).card - 1) =>
          oddVecEv p ⟨j.1 + 1, by omega⟩)) : Multiset ℕ) := by
  have ho_odd : ∀ i : Fin ((partsOfParity .even p).card + 1),
      Odd (if h : i.1 < (partsOfParity .even p).card then
        convOddEv (partsOfParity .even p).card ((partsOfParity .odd p).card - 1)
          (evenVecEv p) ⟨i.1, h⟩
      else oddVecEv p ⟨0, by omega⟩) := fun i => by
    split_ifs with h
    · exact convOddEv_odd (evenVecEv_even p)
        (fun x => by have := q_od_eu_even_evenVecEv_ge_four hp x; omega) ⟨i.1, h⟩
    · exact oddVecEv_odd p ⟨0, by omega⟩
  have he_even := convEvenEv_even (ℓ := (partsOfParity .even p).card)
    (fun j : Fin ((partsOfParity .odd p).card - 1) => oddVecEv_odd p ⟨j.1 + 1, by omega⟩)
  exact ⟨partsOfParity_odd_mkEv _ _ _ _ _ ho_odd he_even,
    partsOfParity_even_mkEv _ _ _ _ _ ho_odd he_even⟩

private theorem phiEvenCaseB_mem_and_cards {m : ℕ} (p : Nat.Partition (2 * m))
    (hp : p ∈ Q_od_eu .andrews (2 * m))
    (hℓodd : Odd (partsOfParity .even p).card)
    (hk2 : 2 ≤ (partsOfParity .odd p).card) :
    phiEvenCaseB p hp hℓodd hk2 ∈ Q_ed_ou .andrews (2 * m) ∧
    (partsOfParity .odd (phiEvenCaseB p hp hℓodd hk2)).card = (partsOfParity .even p).card + 1 ∧
    (partsOfParity .even (phiEvenCaseB p hp hℓodd hk2)).card = (partsOfParity .odd p).card - 1 := by
  have hparts := phiEvenCaseB_parts p hp hℓodd hk2
  refine ⟨?_, by simp [hparts.1], by simp [hparts.2]⟩
  exact mkEv_mem_Q_ed_ou _ _ _ _ _
    (fun i => by
      split_ifs with h
      · exact convOddEv_odd (evenVecEv_even p)
          (fun x => by have := q_od_eu_even_evenVecEv_ge_four hp x; omega) ⟨i.1, h⟩
      · exact oddVecEv_odd p ⟨0, by omega⟩)
    (convEvenEv_even (fun j => oddVecEv_odd p ⟨j.1 + 1, by omega⟩))
    (by omega)
    (convEvenEv_sdec
      (fun j hj => q_od_eu_oddVecEv_sdec hp ⟨j.1 + 1, by omega⟩ (by dsimp; omega))
      (fun j => q_od_eu_oddVecEv_ge_three hp ⟨j.1 + 1, by omega⟩))
    (fun i j => by
      split_ifs with h
      · exact convEv_sep (evenVecEv_even p) (fun x => oddVecEv_odd p ⟨x.1 + 1, by omega⟩)
          (fun x y => q_od_eu_oddVecEv_lt_evenVecEv hp x ⟨y.1 + 1, by omega⟩) ⟨i.1, h⟩ j
      · have hanti : StrictAnti (oddVecEv p) := strictAnti_of_step_ev (q_od_eu_oddVecEv_sdec hp)
        have hlt : oddVecEv p ⟨j.1 + 1, by omega⟩ < oddVecEv p ⟨0, by omega⟩ :=
          hanti (by show (0 : ℕ) < j.1 + 1; omega)
        rcases oddVecEv_odd p ⟨0, by omega⟩ with ⟨r0, hr0⟩
        rcases oddVecEv_odd p ⟨j.1 + 1, by omega⟩ with ⟨rj, hrj⟩
        unfold convEvenEv; dsimp only; split_ifs <;> omega)
    (convEvenEv_ge_two (fun j => q_od_eu_oddVecEv_ge_three hp ⟨j.1 + 1, by omega⟩))

private theorem phiEvenCaseA_inj {m : ℕ} {p₁ p₂ : Nat.Partition (2 * m)}
    (hp₁ : p₁ ∈ Q_od_eu .andrews (2 * m)) (hp₂ : p₂ ∈ Q_od_eu .andrews (2 * m))
    (h1_ev : Even (partsOfParity .even p₁).card) (h2_ev : Even (partsOfParity .even p₂).card)
    (heq : phiEvenCaseA p₁ hp₁ h1_ev = phiEvenCaseA p₂ hp₂ h2_ev) : p₁ = p₂ := by
  have hc1 := phiEvenCaseA_mem_and_cards p₁ hp₁ h1_ev
  have hc2 := phiEvenCaseA_mem_and_cards p₂ hp₂ h2_ev
  have hℓ_eq : (partsOfParity .even p₁).card = (partsOfParity .even p₂).card := by
    have h := congrArg (fun q => (partsOfParity .odd q).card) heq; omega
  have hk_eq : (partsOfParity .odd p₁).card = (partsOfParity .odd p₂).card := by
    have h := congrArg (fun q => (partsOfParity .even q).card) heq; omega
  have hU_eq := congrArg (partsOfParity .odd) heq
  have hL_eq := congrArg (partsOfParity .even) heq
  rw [(phiEvenCaseA_parts p₁ hp₁ h1_ev).1, (phiEvenCaseA_parts p₂ hp₂ h2_ev).1] at hU_eq
  rw [(phiEvenCaseA_parts p₁ hp₁ h1_ev).2, (phiEvenCaseA_parts p₂ hp₂ h2_ev).2] at hL_eq
  let e₂' : Fin (partsOfParity .even p₁).card → ℕ := fun i => evenVecEv p₂ ⟨i.1, hℓ_eq ▸ i.2⟩
  let o₂' : Fin (partsOfParity .odd p₁).card → ℕ := fun j => oddVecEv p₂ ⟨j.1, hk_eq ▸ j.2⟩
  have hU2 :
      (List.ofFn (convOddEv (partsOfParity .even p₂).card (partsOfParity .odd p₂).card
        (evenVecEv p₂)) : Multiset ℕ) =
      (List.ofFn (convOddEv (partsOfParity .even p₁).card (partsOfParity .odd p₁).card
        e₂') : Multiset ℕ) := by
    congr 1
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, hℓ_eq]) fun idx h1 h2 => ?_
    simp only [List.length_ofFn] at h1 h2
    simp only [List.getElem_ofFn, convOddEv, e₂']
    split_ifs <;> first | rfl | omega
  have hL2 :
      (List.ofFn (convEvenEv (partsOfParity .even p₂).card (partsOfParity .odd p₂).card
        (oddVecEv p₂)) : Multiset ℕ) =
      (List.ofFn (convEvenEv (partsOfParity .even p₁).card (partsOfParity .odd p₁).card
        o₂') : Multiset ℕ) := by
    congr 1
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, hk_eq]) fun idx h1 h2 => ?_
    simp only [List.length_ofFn] at h1 h2
    simp only [List.getElem_ofFn, convEvenEv, o₂']
    split_ifs <;> first | rfl | omega
  rw [hU2] at hU_eq
  rw [hL2] at hL_eq
  have he_conv := ofFn_eq_imp_eq_ev
    (convOddEv_dec (evenVecEv_dec p₁))
    (convOddEv_dec (fun i hi => evenVecEv_dec p₂ ⟨i.1, by omega⟩ (by dsimp; omega)))
    hU_eq
  have ho_conv := ofFn_eq_imp_eq_ev
    (fun j hj => le_of_lt (convEvenEv_sdec (q_od_eu_oddVecEv_sdec hp₁)
      (q_od_eu_oddVecEv_ge_three hp₁) j hj))
    (fun j hj => le_of_lt (convEvenEv_sdec (o := o₂')
      (fun x hx => q_od_eu_oddVecEv_sdec hp₂ ⟨x.1, by omega⟩ (by dsimp; omega))
      (fun x => q_od_eu_oddVecEv_ge_three hp₂ ⟨x.1, by omega⟩) j hj))
    hL_eq
  have he_eq := convOddEv_inj
    (fun i => by have := q_od_eu_even_evenVecEv_ge_four hp₁ i; omega)
    (fun i => by dsimp only [e₂']; have := q_od_eu_even_evenVecEv_ge_four hp₂ ⟨i.1, by omega⟩; omega)
    he_conv
  have ho_eq := convEvenEv_inj
    (fun j => by have := q_od_eu_oddVecEv_ge_three hp₁ j; omega)
    (fun j => by dsimp only [o₂']; have := q_od_eu_oddVecEv_ge_three hp₂ ⟨j.1, by omega⟩; omega)
    ho_conv
  exact partition_ext_of_sorted_eq_ev hℓ_eq hk_eq (congrFun he_eq) (congrFun ho_eq)

private theorem phiEvenCaseB_inj {m : ℕ} {p₁ p₂ : Nat.Partition (2 * m)}
    (hp₁ : p₁ ∈ Q_od_eu .andrews (2 * m)) (hp₂ : p₂ ∈ Q_od_eu .andrews (2 * m))
    (h1_odd : Odd (partsOfParity .even p₁).card) (h2_odd : Odd (partsOfParity .even p₂).card)
    (hk1 : 2 ≤ (partsOfParity .odd p₁).card) (hk2 : 2 ≤ (partsOfParity .odd p₂).card)
    (heq : phiEvenCaseB p₁ hp₁ h1_odd hk1 = phiEvenCaseB p₂ hp₂ h2_odd hk2) : p₁ = p₂ := by
  have hc1 := phiEvenCaseB_mem_and_cards p₁ hp₁ h1_odd hk1
  have hc2 := phiEvenCaseB_mem_and_cards p₂ hp₂ h2_odd hk2
  have hℓ_eq : (partsOfParity .even p₁).card = (partsOfParity .even p₂).card := by
    have h := congrArg (fun q => (partsOfParity .odd q).card) heq; omega
  have hk_eq : (partsOfParity .odd p₁).card = (partsOfParity .odd p₂).card := by
    have h := congrArg (fun q => (partsOfParity .even q).card) heq; omega
  have hU_eq := congrArg (partsOfParity .odd) heq
  have hL_eq := congrArg (partsOfParity .even) heq
  rw [(phiEvenCaseB_parts p₁ hp₁ h1_odd hk1).1, (phiEvenCaseB_parts p₂ hp₂ h2_odd hk2).1] at hU_eq
  rw [(phiEvenCaseB_parts p₁ hp₁ h1_odd hk1).2, (phiEvenCaseB_parts p₂ hp₂ h2_odd hk2).2] at hL_eq
  let e₂' : Fin (partsOfParity .even p₁).card → ℕ := fun i => evenVecEv p₂ ⟨i.1, hℓ_eq ▸ i.2⟩
  let o₂' : Fin (partsOfParity .odd p₁).card → ℕ := fun j => oddVecEv p₂ ⟨j.1, hk_eq ▸ j.2⟩
  let v₁ : Fin ((partsOfParity .even p₁).card + 1) → ℕ := fun i =>
    if h : i.1 < (partsOfParity .even p₁).card then
      convOddEv (partsOfParity .even p₁).card ((partsOfParity .odd p₁).card - 1)
        (evenVecEv p₁) ⟨i.1, h⟩
    else oddVecEv p₁ ⟨0, by omega⟩
  let v₂ : Fin ((partsOfParity .even p₁).card + 1) → ℕ := fun i =>
    if h : i.1 < (partsOfParity .even p₁).card then
      convOddEv (partsOfParity .even p₁).card ((partsOfParity .odd p₁).card - 1)
        e₂' ⟨i.1, h⟩
    else o₂' ⟨0, by omega⟩
  let oT₁ : Fin ((partsOfParity .odd p₁).card - 1) → ℕ :=
    fun j => oddVecEv p₁ ⟨j.1 + 1, by omega⟩
  let oT₂ : Fin ((partsOfParity .odd p₁).card - 1) → ℕ :=
    fun j => o₂' ⟨j.1 + 1, by omega⟩
  have hU2 :
      (List.ofFn (fun i : Fin ((partsOfParity .even p₂).card + 1) =>
        if h : i.1 < (partsOfParity .even p₂).card then
          convOddEv (partsOfParity .even p₂).card ((partsOfParity .odd p₂).card - 1)
            (evenVecEv p₂) ⟨i.1, h⟩
        else oddVecEv p₂ ⟨0, by omega⟩) : Multiset ℕ) =
      (List.ofFn v₂ : Multiset ℕ) := by
    congr 1
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, hℓ_eq]) fun idx h1 h2 => ?_
    simp only [List.length_ofFn] at h1 h2
    simp only [List.getElem_ofFn, v₂]
    by_cases h : idx < (partsOfParity .even p₂).card
    · have h' : idx < (partsOfParity .even p₁).card := by omega
      simp only [dite_eq_left h, dite_eq_left h', convOddEv, e₂']
      split_ifs <;> first | rfl | omega
    · have h' : ¬ idx < (partsOfParity .even p₁).card := by omega
      simp only [dite_eq_right h, dite_eq_right h', o₂']
  have hL2 :
      (List.ofFn (convEvenEv (partsOfParity .even p₂).card ((partsOfParity .odd p₂).card - 1)
        (fun j : Fin ((partsOfParity .odd p₂).card - 1) =>
          oddVecEv p₂ ⟨j.1 + 1, by omega⟩)) : Multiset ℕ) =
      (List.ofFn (convEvenEv (partsOfParity .even p₁).card ((partsOfParity .odd p₁).card - 1)
        oT₂) : Multiset ℕ) := by
    congr 1
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, hk_eq]) fun idx h1 h2 => ?_
    simp only [List.length_ofFn] at h1 h2
    simp only [List.getElem_ofFn, convEvenEv, oT₂, o₂']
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
          convOddEv (partsOfParity .even p₁).card ((partsOfParity .odd p₁).card - 1) e ⟨i.1 + 1, h⟩
        else o ⟨0, by omega⟩) ≤
        (if h : i.1 < (partsOfParity .even p₁).card then
          convOddEv (partsOfParity .even p₁).card ((partsOfParity .odd p₁).card - 1) e ⟨i.1, h⟩
        else o ⟨0, by omega⟩) := by
    intro e o hdec hev hod hsp i hi
    split_ifs with h1 h2 h3
    · exact convOddEv_dec hdec ⟨i.1, h2⟩ h1
    · exfalso; omega
    · rcases hev ⟨i.1, h3⟩ with ⟨re, hre⟩
      rcases hod ⟨0, by omega⟩ with ⟨ro, hro⟩
      have hlt := hsp ⟨i.1, h3⟩ ⟨0, by omega⟩
      unfold convOddEv; split_ifs <;> omega
    · exact le_rfl
  have hv_eq := ofFn_eq_imp_eq_ev
    (hv_dec (evenVecEv p₁) (oddVecEv p₁) (evenVecEv_dec p₁) (evenVecEv_even p₁) (oddVecEv_odd p₁)
      (q_od_eu_oddVecEv_lt_evenVecEv hp₁))
    (hv_dec e₂' o₂'
      (fun i hi => evenVecEv_dec p₂ ⟨i.1, hℓ_eq ▸ i.2⟩ (by dsimp; omega))
      (fun i => evenVecEv_even p₂ ⟨i.1, hℓ_eq ▸ i.2⟩)
      (fun j => oddVecEv_odd p₂ ⟨j.1, hk_eq ▸ j.2⟩)
      (fun i j => q_od_eu_oddVecEv_lt_evenVecEv hp₂ ⟨i.1, hℓ_eq ▸ i.2⟩ ⟨j.1, hk_eq ▸ j.2⟩))
    hU_eq
  have ho0_eq : oddVecEv p₁ ⟨0, by omega⟩ = o₂' ⟨0, by omega⟩ := by
    have hlast := congrFun hv_eq ⟨(partsOfParity .even p₁).card, by omega⟩
    simpa [v₁, v₂] using hlast
  have he_conv :
      convOddEv (partsOfParity .even p₁).card ((partsOfParity .odd p₁).card - 1) (evenVecEv p₁) =
      convOddEv (partsOfParity .even p₁).card ((partsOfParity .odd p₁).card - 1) e₂' := by
    funext i
    have hi := congrFun hv_eq ⟨i.1, by omega⟩
    simpa [v₁, v₂, i.2] using hi
  have hoT_conv := ofFn_eq_imp_eq_ev
    (fun j hj => le_of_lt (convEvenEv_sdec (o := oT₁)
      (fun x hx => q_od_eu_oddVecEv_sdec hp₁ ⟨x.1 + 1, by omega⟩ (by dsimp; omega))
      (fun x => q_od_eu_oddVecEv_ge_three hp₁ ⟨x.1 + 1, by omega⟩) j hj))
    (fun j hj => le_of_lt (convEvenEv_sdec (o := oT₂)
      (fun x hx => q_od_eu_oddVecEv_sdec hp₂ ⟨x.1 + 1, by omega⟩ (by dsimp; omega))
      (fun x => q_od_eu_oddVecEv_ge_three hp₂ ⟨x.1 + 1, by omega⟩) j hj))
    hL_eq
  have he_eq := convOddEv_inj
    (fun i => by have := q_od_eu_even_evenVecEv_ge_four hp₁ i; omega)
    (fun i => by dsimp only [e₂']; have := q_od_eu_even_evenVecEv_ge_four hp₂ ⟨i.1, by omega⟩; omega)
    he_conv
  have hoT_eq := convEvenEv_inj (o₁ := oT₁) (o₂ := oT₂)
    (fun j => by dsimp only [oT₁]; have := q_od_eu_oddVecEv_ge_three hp₁ ⟨j.1 + 1, by omega⟩; omega)
    (fun j => by dsimp only [oT₂, o₂']; have := q_od_eu_oddVecEv_ge_three hp₂ ⟨j.1 + 1, by omega⟩; omega)
    hoT_conv
  refine partition_ext_of_sorted_eq_ev hℓ_eq hk_eq (congrFun he_eq) (fun j => ?_)
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · have hj1 : j = ⟨0, by omega⟩ := Fin.ext hj0
    have hj2 : (⟨j.1, hk_eq ▸ j.2⟩ : Fin (partsOfParity .odd p₂).card) = ⟨0, by omega⟩ :=
      Fin.ext hj0
    simpa [hj1, hj2, o₂'] using ho0_eq
  · have hjm := congrFun hoT_eq ⟨j.1 - 1, by omega⟩
    dsimp only [oT₁, oT₂, o₂'] at hjm
    have hj1 : (⟨j.1 - 1 + 1, by omega⟩ : Fin (partsOfParity .odd p₁).card) = j :=
      Fin.ext (by dsimp; omega)
    have hj2 : (⟨j.1 - 1 + 1, by omega⟩ : Fin (partsOfParity .odd p₂).card) =
        ⟨j.1, hk_eq ▸ j.2⟩ := Fin.ext (by dsimp; omega)
    simpa [hj1, hj2] using hjm

/-- Combined strict injection `phiEven : Q_od_eu .andrews (2 * m) → Q_ed_ou .andrews (2 * m)`. -/
private def phiEven {m : ℕ} (p : Nat.Partition (2 * m))
    (hp : p ∈ Q_od_eu .andrews (2 * m)) : Nat.Partition (2 * m) :=
  if hℓ : Even (partsOfParity .even p).card then
    phiEvenCaseA p hp hℓ
  else
    phiEvenCaseB p hp (Nat.not_even_iff_odd.mp hℓ) (q_od_eu_even_odd_card_ge_two hp)

/-- **Even-`n` Convention (A) Parity-Bias Theorem** (Remark 10.2 of `arXiv:2611.38934v1`):
for every `m ≥ 1`, `q_od_eu .andrews (2 * m) < q_ed_ou .andrews (2 * m)`. -/
theorem conjecture_parity_even_andrews {m : ℕ} (hm : 1 ≤ m) :
    q_od_eu .andrews (2 * m) < q_ed_ou .andrews (2 * m) := by
  unfold q_od_eu q_ed_ou
  have hsingle := singleEvenPart_mem_and_cards m hm
  have hcard_erase :
      ((Q_ed_ou .andrews (2 * m)).erase (singleEvenPart m hm)).card + 1 =
        (Q_ed_ou .andrews (2 * m)).card :=
    Finset.card_erase_add_one hsingle.1
  suffices hle :
      (Q_od_eu .andrews (2 * m)).card ≤
        ((Q_ed_ou .andrews (2 * m)).erase (singleEvenPart m hm)).card by omega
  refine Finset.card_le_card_of_injOn
    (fun p => if h : p ∈ Q_od_eu .andrews (2 * m) then phiEven p h else p)
    ?maps ?inj
  · intro p hp
    simp only [Finset.mem_coe] at hp ⊢
    rw [dite_eq_left hp, Finset.mem_erase]
    unfold phiEven
    by_cases hℓ : Even (partsOfParity .even p).card
    · rw [dite_eq_left hℓ]
      have hc := phiEvenCaseA_mem_and_cards p hp hℓ
      have hk2 := q_od_eu_even_odd_card_ge_two hp
      refine ⟨?_, hc.1⟩
      intro hEq
      have hce := congrArg (fun q => (partsOfParity .even q).card) hEq
      rw [hc.2.2, hsingle.2.2] at hce
      omega
    · rw [dite_eq_right hℓ]
      have hℓodd := Nat.not_even_iff_odd.mp hℓ
      have hc := phiEvenCaseB_mem_and_cards p hp hℓodd (q_od_eu_even_odd_card_ge_two hp)
      refine ⟨?_, hc.1⟩
      intro hEq
      have hco := congrArg (fun q => (partsOfParity .odd q).card) hEq
      rw [hc.2.1, hsingle.2.1] at hco
      omega
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe] at hp₁ hp₂
    dsimp only at heq
    rw [dite_eq_left hp₁, dite_eq_left hp₂] at heq
    unfold phiEven at heq
    by_cases hℓ1 : Even (partsOfParity .even p₁).card <;>
      by_cases hℓ2 : Even (partsOfParity .even p₂).card
    · rw [dite_eq_left hℓ1, dite_eq_left hℓ2] at heq
      exact phiEvenCaseA_inj hp₁ hp₂ hℓ1 hℓ2 heq
    · rw [dite_eq_left hℓ1, dite_eq_right hℓ2] at heq
      exfalso
      have hk2_ge := q_od_eu_even_odd_card_ge_two hp₂
      have hc1 := (phiEvenCaseA_mem_and_cards p₁ hp₁ hℓ1).2.2
      have hc2 := (phiEvenCaseB_mem_and_cards p₂ hp₂ (Nat.not_even_iff_odd.mp hℓ2) hk2_ge).2.2
      have hk1 := Nat.even_iff.mp (even_card_partsOfParity_odd p₁)
      have hk2 := Nat.even_iff.mp (even_card_partsOfParity_odd p₂)
      have hce := congrArg (fun q => (partsOfParity .even q).card) heq
      omega
    · rw [dite_eq_right hℓ1, dite_eq_left hℓ2] at heq
      exfalso
      have hk1_ge := q_od_eu_even_odd_card_ge_two hp₁
      have hc1 := (phiEvenCaseB_mem_and_cards p₁ hp₁ (Nat.not_even_iff_odd.mp hℓ1) hk1_ge).2.2
      have hc2 := (phiEvenCaseA_mem_and_cards p₂ hp₂ hℓ2).2.2
      have hk1 := Nat.even_iff.mp (even_card_partsOfParity_odd p₁)
      have hk2 := Nat.even_iff.mp (even_card_partsOfParity_odd p₂)
      have hce := congrArg (fun q => (partsOfParity .even q).card) heq
      omega
    · rw [dite_eq_right hℓ1, dite_eq_right hℓ2] at heq
      exact phiEvenCaseB_inj hp₁ hp₂ (Nat.not_even_iff_odd.mp hℓ1)
        (Nat.not_even_iff_odd.mp hℓ2)
        (q_od_eu_even_odd_card_ge_two hp₁) (q_od_eu_even_odd_card_ge_two hp₂) heq

/-- **Remark 10.2 Open Problem of Alanazi–Kalita–Mahanta–Saikia** (`arXiv:2611.38934v1`):
in Convention (A), `q_od_eu .andrews n < q_ed_ou .andrews n` for every even `n ≥ 2`. -/
theorem even_andrews_q_od_eu_lt_q_ed_ou {n : ℕ} (heven : Even n) (hn : 2 ≤ n) :
    q_od_eu .andrews n < q_ed_ou .andrews n := by
  rcases heven with ⟨m, rfl⟩
  have h2m : m + m = 2 * m := by omega
  rw [h2m]
  exact conjecture_parity_even_andrews (by omega)

/-- **Unified Convention (A) Parity-Bias Theorem for All `n > 15`**:
combining `even_andrews_q_od_eu_lt_q_ed_ou` (even `n ≥ 2`) and `conjecture_parity_odd_andrews`
(odd `n > 15`), `q_od_eu .andrews n < q_ed_ou .andrews n` holds for every integer `n > 15`
regardless of parity (sharp at `n = 15`, where `7 < 8`). -/
theorem andrews_q_od_eu_lt_q_ed_ou_of_gt_fifteen {n : ℕ} (hn : 15 < n) :
    q_od_eu .andrews n < q_ed_ou .andrews n := by
  rcases Nat.even_or_odd n with heven | hodd
  · exact even_andrews_q_od_eu_lt_q_ed_ou heven (by omega)
  · rcases hodd with ⟨m, rfl⟩
    exact conjecture_parity_odd_andrews (by omega)

end TruthMines.ParitySeparatedPartitions
