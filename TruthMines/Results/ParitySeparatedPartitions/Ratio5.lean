module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring
public import TruthMines.Results.ParitySeparatedPartitions.BoundedPartitions

/-!
# Ratio-5 Separation for Parity-Separated Partitions (Conjecture 10.3, first part)

Proves Conjecture 10.3 (first part) of Alanazi–Kalita–Mahanta–Saikia (`arXiv:2611.38934v1`):
under Andrews' Convention (A), for all `m ≥ 1` (all even `n = 2 * m ≥ 2`),

  `5 * q_od_eu .andrews (2 * m) < q_eu_od .andrews (2 * m)`.

The proof combines four components:

1. **Staircase transfer injection** (`q_od_eu_andrews_add_partCount_le_q_eu_od`):
   maps `Q_od_eu .andrews (2 * m)` injectively into the non-all-even subset of
   `Q_eu_od .andrews (2 * m)` via the staircase shift of Lemma 2.1(S), while all-even
   partitions of `2 * m` contribute `partCount m` via `evenPartsEquiv`.
2. **Exact conjugate decomposition** (`q_od_eu_andrews_even_eq_sum_bounded`):
   decomposes `q_od_eu .andrews (2 * m)` by total part count `L` and odd-part half-count `t`
   using `sortedListEquiv`, `decVecEquivGapVec`, `gapShiftEquiv`, and `gapVecEquivBoundedPart`.
3. **Tail domination** (`L ≥ 9`): maps `4` copies of each `(L, t)` term injectively into
   `boundedPartCount (L + 3) (m - (L + 3))` via `sum_bounded_le_shifted_3`.
4. **Head inequality** (`L ≤ 8` vs `boundedPartCount 11 m`): proved for `m ≥ 299` via
   `boundedPartCount_telescoping_lb` and `boundedPartCount_telescoping_ub`, and for
   `1 ≤ m ≤ 298` via the `O(N)` kernel-reducible DP (`decide +kernel`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ParitySeparatedPartitions

open scoped BigOperators

/-! ### Common Helpers -/

private theorem partsOfParity_odd_eq_zero_iff' {n : ℕ} (p : Nat.Partition n) :
    partsOfParity .odd p = 0 ↔ ∀ i ∈ p.parts, Even i := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  constructor
  · intro h i hi
    by_contra hne
    exact h i (mem_partsOfParity.mpr ⟨hi, Nat.not_even_iff_odd.mp hne⟩)
  · intro h i hi
    rcases mem_partsOfParity.mp hi with ⟨hip, hodd⟩
    exact (Nat.not_even_iff_odd.mpr hodd) (h i hip)

private theorem antitone_of_step {L : ℕ} {v : Fin L → ℕ}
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

private theorem strictAnti_of_step {L : ℕ} {v : Fin L → ℕ}
    (hv : ∀ i : Fin L, (hi : i.1 + 1 < L) → v ⟨i.1 + 1, hi⟩ < v i) :
    StrictAnti v := by
  intro i j hij
  have haux : ∀ d (a : ℕ) (ha : a + (d + 1) < L), v ⟨a + (d + 1), ha⟩ < v ⟨a, by omega⟩ := by
    intro d
    induction d with
    | zero => intro a ha; exact hv ⟨a, by omega⟩ ha
    | succ d ih =>
      intro a ha
      exact (hv ⟨a + (d + 1), by omega⟩ ha).trans (ih a (by omega))
  have h1 : (⟨i.1 + (j.1 - i.1 - 1 + 1), by omega⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
  have h2 : (⟨i.1, i.2⟩ : Fin L) = i := Fin.ext rfl
  have hres := haux (j.1 - i.1 - 1) i.1 (by omega)
  rwa [h1, h2] at hres

private theorem step_ge_2_diff {k : ℕ} {o : Fin k → ℕ}
    (ho : ∀ i : Fin k, (hi : i.1 + 1 < k) → o ⟨i.1 + 1, hi⟩ + 2 ≤ o i) :
    ∀ (i j : Fin k), i.1 ≤ j.1 → o j + 2 * (j.1 - i.1) ≤ o i := by
  have haux : ∀ d (a : ℕ) (ha : a + d < k), o ⟨a + d, ha⟩ + 2 * d ≤ o ⟨a, by omega⟩ := by
    intro d
    induction d with
    | zero => intro a ha; simp
    | succ d ih =>
      intro a ha
      have h1 := ho ⟨a + d, by omega⟩ ha
      dsimp only at h1
      have hidx : (⟨a + d + 1, ha⟩ : Fin k) = ⟨a + (d + 1), ha⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at h1
      have h2 := ih a (by omega)
      omega
  intro i j hij
  have h1 : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
  have h2 : (⟨i.1, i.2⟩ : Fin k) = i := Fin.ext rfl
  have hres := haux (j.1 - i.1) i.1 (by omega)
  rwa [h1, h2] at hres

private theorem sum_fin_split {n a : ℕ} (ha : a ≤ n) (f : Fin n → ℕ) :
    (∑ i : Fin n, f i) =
      (∑ i : Fin a, f ⟨i.1, by omega⟩) +
      (∑ j : Fin (n - a), f ⟨a + j.1, by omega⟩) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.1 < a)]
  congr 1
  · refine Finset.sum_bij (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin a))
      ?hi1 ?inj1 ?surj1 ?eq1
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro i _
      refine ⟨⟨i.1, by omega⟩, ?_, Fin.ext rfl⟩
      simp [i.2]
    · intro _ _; rfl
  · refine Finset.sum_bij (fun i hi => (⟨i.1 - a, by
        have hna := (Finset.mem_filter.mp hi).2
        omega⟩ : Fin (n - a))) ?hi2 ?inj2 ?surj2 ?eq2
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ h
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      have hv := Fin.mk.inj h
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨a + j.1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      simp
    · intro i hi
      have hna := (Finset.mem_filter.mp hi).2
      congr 1
      exact Fin.ext (by dsimp; omega)

private theorem ofFn_eq_ofFn_imp_eq {n : ℕ} {f g : Fin n → ℕ}
    (hf : ∀ i : Fin n, (hi : i.1 + 1 < n) → f ⟨i.1 + 1, hi⟩ ≤ f i)
    (hg : ∀ i : Fin n, (hi : i.1 + 1 < n) → g ⟨i.1 + 1, hi⟩ ≤ g i)
    (heq : (List.ofFn f : Multiset ℕ) = (List.ofFn g : Multiset ℕ)) :
    f = g := by
  have h1 : (sortedListEquiv n).symm ⟨f, hf⟩ = (sortedListEquiv n).symm ⟨g, hg⟩ :=
    Subtype.ext heq
  have h2 := (sortedListEquiv n).symm.injective h1
  exact congrArg Subtype.val h2

private theorem univ_val_eq_finRange (L : ℕ) :
    (Finset.univ : Finset (Fin L)).val = (List.finRange L : Multiset (Fin L)) := by
  refine (Multiset.Nodup.ext (Finset.nodup _)
    (Multiset.coe_nodup.mpr (List.nodup_finRange L))).mpr fun i => ?_
  simp

private theorem ofFn_filter_eq_map {L : ℕ} (u : Fin L → ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (List.ofFn u : Multiset ℕ).filter P =
      ((Finset.univ.filter fun i : Fin L => P (u i)).val).map u := by
  rw [List.ofFn_eq_map, ← Multiset.map_coe, ← univ_val_eq_finRange L, Multiset.filter_map]
  rfl

private theorem card_filter_ofFn {L : ℕ} (u : Fin L → ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((List.ofFn u : Multiset ℕ).filter P).card =
      (Finset.univ.filter fun i : Fin L => P (u i)).card := by
  rw [ofFn_filter_eq_map, Multiset.card_map]
  rfl

private theorem even_sum_of_all_even (s : Multiset ℕ) (hs : ∀ x ∈ s, Even x) : Even s.sum := by
  induction s using Multiset.induction_on with
  | empty => exact Even.zero
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact (hs a (Multiset.mem_cons_self a s)).add
      (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx))

private theorem even_sum_iff_even_card_of_all_odd (s : Multiset ℕ) (hs : ∀ x ∈ s, Odd x) :
    Even s.sum ↔ Even s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have ha : Odd a := hs a (Multiset.mem_cons_self a s)
    have ih' := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rcases ha with ⟨r, rfl⟩
    constructor
    · intro h
      have hodd : Odd s.sum := by
        rcases h with ⟨k, hk⟩
        exact ⟨k - r - 1, by omega⟩
      have hne : ¬ Even s.card := fun he => (Nat.not_even_iff_odd.mpr hodd) (ih'.mpr he)
      rcases Nat.not_even_iff_odd.mp hne with ⟨c, hc⟩
      exact ⟨c + 1, by omega⟩
    · intro h
      have hodd_c : Odd s.card := by
        rcases h with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
      have hne : ¬ Even s.sum := fun he => (Nat.not_even_iff_odd.mpr hodd_c) (ih'.mp he)
      rcases Nat.not_even_iff_odd.mp hne with ⟨u, hu⟩
      exact ⟨r + u + 1, by omega⟩

/-! ### Section 1: Staircase Transfer Injection -/

/-- Upper odd vector of the staircase transfer map on `(e, o)`. -/
private def staircaseOdd {ℓ k : ℕ} (e : Fin ℓ → ℕ) (o : Fin k → ℕ) : Fin k → ℕ :=
  let r := min ℓ k
  fun i =>
    if h : i.1 < r then e ⟨i.1, by omega⟩ + (2 * (r - 1 - i.1) + 1)
    else o ⟨i.1 - r, by omega⟩

/-- Lower even vector of the staircase transfer map on `(e, o)`. -/
private def staircaseEven {ℓ k : ℕ} (e : Fin ℓ → ℕ) (o : Fin k → ℕ) : Fin ℓ → ℕ :=
  let r := min ℓ k
  fun j =>
    if h : j.1 < ℓ - r then e ⟨r + j.1, by omega⟩
    else o ⟨k - r + (j.1 - (ℓ - r)), by omega⟩ - (2 * (r - 1 - (j.1 - (ℓ - r))) + 1)

private theorem staircaseOdd_odd {ℓ k : ℕ} {e : Fin ℓ → ℕ} {o : Fin k → ℕ}
    (he_even : ∀ i : Fin ℓ, Even (e i)) (ho_odd : ∀ j : Fin k, Odd (o j)) :
    ∀ i : Fin k, Odd (staircaseOdd e o i) := by
  intro i
  unfold staircaseOdd
  split_ifs with h
  · rcases he_even ⟨i.1, by omega⟩ with ⟨x, hx⟩
    exact ⟨x + (min ℓ k - 1 - i.1), by omega⟩
  · exact ho_odd ⟨i.1 - min ℓ k, by omega⟩

private theorem staircaseEven_even_ge_2 {ℓ k : ℕ} {e : Fin ℓ → ℕ} {o : Fin k → ℕ}
    (he_even : ∀ i : Fin ℓ, Even (e i))
    (he_ge2 : ∀ i : Fin ℓ, 2 ≤ e i)
    (ho_odd : ∀ j : Fin k, Odd (o j))
    (ho_ge3 : ∀ j : Fin k, 3 ≤ o j)
    (ho_step : ∀ j : Fin k, (hj : j.1 + 1 < k) → o ⟨j.1 + 1, hj⟩ + 2 ≤ o j) :
    ∀ j : Fin ℓ, Even (staircaseEven e o j) ∧ 2 ≤ staircaseEven e o j := by
  intro j
  unfold staircaseEven
  set r := min ℓ k
  split_ifs with h
  · exact ⟨he_even ⟨r + j.1, by omega⟩, he_ge2 ⟨r + j.1, by omega⟩⟩
  · set u := j.1 - (ℓ - r)
    have hur : u < r := by omega
    have hkpos : 0 < k := by omega
    have hdiff := step_ge_2_diff ho_step ⟨k - r + u, by omega⟩ ⟨k - 1, by omega⟩ (by dsimp; omega)
    have hlast := ho_ge3 ⟨k - 1, by omega⟩
    have hge : 2 * (r - 1 - u) + 1 + 2 ≤ o ⟨k - r + u, by omega⟩ := by
      have hidx : (k - 1) - (k - r + u) = r - 1 - u := by omega
      dsimp only at hdiff
      rw [hidx] at hdiff
      omega
    rcases ho_odd ⟨k - r + u, by omega⟩ with ⟨x, hx⟩
    dsimp only [r, u] at hge hx
    refine ⟨⟨x - (min ℓ k - 1 - (j.1 - (ℓ - min ℓ k))), by omega⟩, by omega⟩

private theorem staircaseOdd_ge_3 {ℓ k : ℕ} {e : Fin ℓ → ℕ} {o : Fin k → ℕ}
    (he_ge2 : ∀ i : Fin ℓ, 2 ≤ e i) (ho_ge3 : ∀ j : Fin k, 3 ≤ o j) :
    ∀ i : Fin k, 3 ≤ staircaseOdd e o i := by
  intro i
  unfold staircaseOdd
  split_ifs with h
  · have := he_ge2 ⟨i.1, by omega⟩
    omega
  · exact ho_ge3 ⟨i.1 - min ℓ k, by omega⟩

private theorem staircaseOdd_strict_step {ℓ k : ℕ} {e : Fin ℓ → ℕ} {o : Fin k → ℕ}
    (he_dec : ∀ i : Fin ℓ, (hi : i.1 + 1 < ℓ) → e ⟨i.1 + 1, hi⟩ ≤ e i)
    (ho_strict : ∀ j : Fin k, (hj : j.1 + 1 < k) → o ⟨j.1 + 1, hj⟩ < o j)
    (hsep : ∀ (i : Fin ℓ) (j : Fin k), o j < e i) :
    ∀ i : Fin k, (hi : i.1 + 1 < k) → staircaseOdd e o ⟨i.1 + 1, hi⟩ < staircaseOdd e o i := by
  intro i hi
  unfold staircaseOdd
  dsimp only
  by_cases h1 : i.1 + 1 < min ℓ k
  · have h0 : i.1 < min ℓ k := by omega
    rw [dite_eq_left h1, dite_eq_left h0]
    have hle := he_dec ⟨i.1, by omega⟩ (by dsimp; omega)
    dsimp only at hle
    omega
  · by_cases h0 : i.1 < min ℓ k
    · rw [dite_eq_right h1, dite_eq_left h0]
      have hlt := hsep ⟨i.1, by omega⟩ ⟨i.1 + 1 - min ℓ k, by omega⟩
      omega
    · rw [dite_eq_right h1, dite_eq_right h0]
      have hidx : (⟨i.1 + 1 - min ℓ k, by omega⟩ : Fin k) = ⟨(i.1 - min ℓ k) + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
      exact ho_strict ⟨i.1 - min ℓ k, by omega⟩ (by dsimp; omega)

private theorem staircaseEven_weak_step {ℓ k : ℕ} {e : Fin ℓ → ℕ} {o : Fin k → ℕ}
    (he_dec : ∀ i : Fin ℓ, (hi : i.1 + 1 < ℓ) → e ⟨i.1 + 1, hi⟩ ≤ e i)
    (ho_step : ∀ j : Fin k, (hj : j.1 + 1 < k) → o ⟨j.1 + 1, hj⟩ + 2 ≤ o j)
    (hsep : ∀ (i : Fin ℓ) (j : Fin k), o j < e i) :
    ∀ j : Fin ℓ, (hj : j.1 + 1 < ℓ) → staircaseEven e o ⟨j.1 + 1, hj⟩ ≤ staircaseEven e o j := by
  intro j hj
  unfold staircaseEven
  dsimp only
  by_cases h1 : j.1 + 1 < ℓ - min ℓ k
  · have h0 : j.1 < ℓ - min ℓ k := by omega
    rw [dite_eq_left h1, dite_eq_left h0]
    have hidx : (⟨min ℓ k + (j.1 + 1), by omega⟩ : Fin ℓ) = ⟨(min ℓ k + j.1) + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]
    exact he_dec ⟨min ℓ k + j.1, by omega⟩ (by dsimp; omega)
  · by_cases h0 : j.1 < ℓ - min ℓ k
    · rw [dite_eq_right h1, dite_eq_left h0]
      have hlt := hsep ⟨min ℓ k + j.1, by omega⟩ ⟨k - min ℓ k + (j.1 + 1 - (ℓ - min ℓ k)), by omega⟩
      omega
    · rw [dite_eq_right h1, dite_eq_right h0]
      have hidx :
          (⟨k - min ℓ k + (j.1 + 1 - (ℓ - min ℓ k)), by omega⟩ : Fin k) =
          ⟨(k - min ℓ k + (j.1 - (ℓ - min ℓ k))) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]
      have hst := ho_step ⟨k - min ℓ k + (j.1 - (ℓ - min ℓ k)), by omega⟩ (by dsimp; omega)
      dsimp only at hst
      omega

private theorem staircase_separated {ℓ k : ℕ} {e : Fin ℓ → ℕ} {o : Fin k → ℕ}
    (he_dec : ∀ i : Fin ℓ, (hi : i.1 + 1 < ℓ) → e ⟨i.1 + 1, hi⟩ ≤ e i)
    (ho_step : ∀ j : Fin k, (hj : j.1 + 1 < k) → o ⟨j.1 + 1, hj⟩ + 2 ≤ o j)
    (ho_ge3 : ∀ j : Fin k, 3 ≤ o j)
    (hsep : ∀ (i : Fin ℓ) (j : Fin k), o j < e i) :
    ∀ (j : Fin ℓ) (i : Fin k), staircaseEven e o j < staircaseOdd e o i := by
  intro j i
  have hℓpos : 0 < ℓ := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have ho_strict : ∀ t : Fin k, (ht : t.1 + 1 < k) → o ⟨t.1 + 1, ht⟩ < o t := fun t ht => by
    have := ho_step t ht; omega
  have he'_anti : Antitone (staircaseEven e o) :=
    antitone_of_step (staircaseEven_weak_step he_dec ho_step hsep)
  have ho'_anti : Antitone (staircaseOdd e o) :=
    antitone_of_step fun t ht => le_of_lt (staircaseOdd_strict_step he_dec ho_strict hsep t ht)
  have h0j : staircaseEven e o j ≤ staircaseEven e o ⟨0, hℓpos⟩ :=
    he'_anti (Nat.zero_le j.1)
  have hik : staircaseOdd e o ⟨k - 1, by omega⟩ ≤ staircaseOdd e o i :=
    ho'_anti (by show i.1 ≤ k - 1; omega)
  suffices hmid : staircaseEven e o ⟨0, hℓpos⟩ < staircaseOdd e o ⟨k - 1, by omega⟩ by
    omega
  unfold staircaseEven staircaseOdd
  dsimp only
  by_cases hℓk : ℓ ≤ k
  · have hr : min ℓ k = ℓ := Nat.min_eq_left hℓk
    have hneg : ¬ (0 < ℓ - min ℓ k) := by omega
    rw [dite_eq_right hneg]
    have hpos_o : 3 ≤ o ⟨k - min ℓ k + (0 - (ℓ - min ℓ k)), by omega⟩ := ho_ge3 _
    by_cases hkr : k - 1 < min ℓ k
    · rw [dite_eq_left hkr]
      have hlt := hsep ⟨k - 1, by omega⟩ ⟨k - min ℓ k + (0 - (ℓ - min ℓ k)), by omega⟩
      omega
    · rw [dite_eq_right hkr]
      have hdiff := step_ge_2_diff ho_step ⟨k - 1 - min ℓ k, by omega⟩
        ⟨k - min ℓ k + (0 - (ℓ - min ℓ k)), by omega⟩ (by dsimp; omega)
      dsimp only at hdiff
      omega
  · have hr : min ℓ k = k := Nat.min_eq_right (by omega)
    have hpos_e : 0 < ℓ - min ℓ k := by omega
    have hpos_o : k - 1 < min ℓ k := by omega
    rw [dite_eq_left hpos_e, dite_eq_left hpos_o]
    have hle := (antitone_of_step he_dec)
      (show (⟨k - 1, by omega⟩ : Fin ℓ) ≤ ⟨min ℓ k + 0, by omega⟩ by show k - 1 ≤ min ℓ k + 0; omega)
    omega

private theorem staircase_sum {ℓ k : ℕ} {e : Fin ℓ → ℕ} {o : Fin k → ℕ}
    (ho_ge3 : ∀ j : Fin k, 3 ≤ o j)
    (ho_step : ∀ j : Fin k, (hj : j.1 + 1 < k) → o ⟨j.1 + 1, hj⟩ + 2 ≤ o j) :
    (∑ i : Fin k, staircaseOdd e o i) + (∑ j : Fin ℓ, staircaseEven e o j) =
      (∑ i : Fin ℓ, e i) + (∑ j : Fin k, o j) := by
  set r := min ℓ k
  have hrk : r ≤ k := Nat.min_le_right ℓ k
  have hrℓ : r ≤ ℓ := Nat.min_le_left ℓ k
  have h1 := sum_fin_split hrk (staircaseOdd e o)
  have h2 := sum_fin_split (show ℓ - r ≤ ℓ by omega) (staircaseEven e o)
  have h1a :
      (∑ i : Fin r, staircaseOdd e o ⟨i.1, by omega⟩) =
        ∑ i : Fin r, (e ⟨i.1, by omega⟩ + (2 * (r - 1 - i.1) + 1)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold staircaseOdd
    simp [r, i.2]
  have h1b :
      (∑ u : Fin (k - r), staircaseOdd e o ⟨r + u.1, by omega⟩) =
        ∑ u : Fin (k - r), o ⟨u.1, by omega⟩ := by
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold staircaseOdd
    have hnot : ¬ (r + u.1 < r) := by omega
    simp only [r, dite_eq_right hnot]
    congr 1
    exact Fin.ext (by dsimp; omega)
  have h2a :
      (∑ j : Fin (ℓ - r), staircaseEven e o ⟨j.1, by omega⟩) =
        ∑ j : Fin (ℓ - r), e ⟨r + j.1, by omega⟩ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold staircaseEven
    simp [r, j.2]
  have h2b :
      (∑ u : Fin (ℓ - (ℓ - r)), staircaseEven e o ⟨(ℓ - r) + u.1, by omega⟩) =
        ∑ u : Fin r, (o ⟨k - r + u.1, by omega⟩ - (2 * (r - 1 - u.1) + 1)) := by
    refine Finset.sum_bij (fun u _ => (⟨u.1, by omega⟩ : Fin r)) ?hi1 ?inj1 ?surj1 ?eq1
    · intro _ _; exact Finset.mem_univ _
    · intro u₁ _ u₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro u _; exact ⟨⟨u.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro u _
      unfold staircaseEven
      have hnot : ¬ ((ℓ - r) + u.1 < ℓ - r) := by omega
      simp only [r, dite_eq_right hnot]
      have hsub : (ℓ - r) + u.1 - (ℓ - r) = u.1 := by omega
      have hidx :
          (⟨k - r + ((ℓ - r) + u.1 - (ℓ - r)), by omega⟩ : Fin k) =
          ⟨k - r + u.1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, hsub]
  rw [h1, h2, h1a, h1b, h2a, h2b]
  have hpair :
      (∑ i : Fin r, (e ⟨i.1, by omega⟩ + (2 * (r - 1 - i.1) + 1))) +
        (∑ u : Fin r, (o ⟨k - r + u.1, by omega⟩ - (2 * (r - 1 - u.1) + 1))) =
      (∑ i : Fin r, e ⟨i.1, by omega⟩) + (∑ u : Fin r, o ⟨k - r + u.1, by omega⟩) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hu : u.1 < r := u.2
    have hdiff := step_ge_2_diff ho_step ⟨k - r + u.1, by omega⟩ ⟨k - 1, by omega⟩
      (by dsimp; omega)
    have hlast := ho_ge3 ⟨k - 1, by omega⟩
    have hidx : (k - 1) - (k - r + u.1) = r - 1 - u.1 := by omega
    dsimp only at hdiff
    rw [hidx] at hdiff
    omega
  have he_sum := sum_fin_split hrℓ e
  have ho_sum := sum_fin_split (show k - r ≤ k by omega) o
  have ho_tail :
      (∑ u : Fin (k - (k - r)), o ⟨(k - r) + u.1, by omega⟩) =
        ∑ u : Fin r, o ⟨k - r + u.1, by omega⟩ := by
    refine Finset.sum_bij (fun u _ => (⟨u.1, by omega⟩ : Fin r)) ?hi2 ?inj2 ?surj2 ?eq2
    · intro _ _; exact Finset.mem_univ _
    · intro u₁ _ u₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro u _; exact ⟨⟨u.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro u _; rfl
  rw [ho_tail] at ho_sum
  omega

private theorem staircase_recover {ℓ k : ℕ}
    {e₁ e₂ : Fin ℓ → ℕ} {o₁ o₂ : Fin k → ℕ}
    (ho₁_ge3 : ∀ j : Fin k, 3 ≤ o₁ j)
    (ho₁_step : ∀ j : Fin k, (hj : j.1 + 1 < k) → o₁ ⟨j.1 + 1, hj⟩ + 2 ≤ o₁ j)
    (ho₂_ge3 : ∀ j : Fin k, 3 ≤ o₂ j)
    (ho₂_step : ∀ j : Fin k, (hj : j.1 + 1 < k) → o₂ ⟨j.1 + 1, hj⟩ + 2 ≤ o₂ j)
    (hodd : staircaseOdd e₁ o₁ = staircaseOdd e₂ o₂)
    (heven : staircaseEven e₁ o₁ = staircaseEven e₂ o₂) :
    e₁ = e₂ ∧ o₁ = o₂ := by
  set r := min ℓ k
  constructor
  · funext i
    by_cases hir : i.1 < r
    · have h := congrFun hodd ⟨i.1, by omega⟩
      unfold staircaseOdd at h
      simp only [r, dite_eq_left hir] at h
      have hi_eq : (⟨i.1, by omega⟩ : Fin ℓ) = i := Fin.ext rfl
      rw [hi_eq] at h
      omega
    · have h := congrFun heven ⟨i.1 - r, by omega⟩
      unfold staircaseEven at h
      have hlt : i.1 - r < ℓ - r := by omega
      simp only [r, dite_eq_left hlt] at h
      have hidx : (⟨r + (i.1 - r), by omega⟩ : Fin ℓ) = i := Fin.ext (by dsimp; omega)
      rwa [hidx] at h
  · funext j
    by_cases hj : j.1 < k - r
    · have h := congrFun hodd ⟨r + j.1, by omega⟩
      unfold staircaseOdd at h
      have hnot : ¬ (r + j.1 < r) := by omega
      simp only [r, dite_eq_right hnot] at h
      have hidx : (⟨r + j.1 - r, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
      rwa [hidx] at h
    · set u := j.1 - (k - r)
      have hur : u < r := by omega
      have h := congrFun heven ⟨(ℓ - r) + u, by omega⟩
      unfold staircaseEven at h
      have hnot : ¬ ((ℓ - r) + u < ℓ - r) := by omega
      simp only [r, dite_eq_right hnot] at h
      have hsub : (ℓ - r) + u - (ℓ - r) = u := by omega
      have hidx : (⟨k - r + ((ℓ - r) + u - (ℓ - r)), by omega⟩ : Fin k) = j :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hsub] at h
      have hd1 := step_ge_2_diff ho₁_step j ⟨k - 1, by omega⟩ (by dsimp; omega)
      have hd2 := step_ge_2_diff ho₂_step j ⟨k - 1, by omega⟩ (by dsimp; omega)
      have h31 := ho₁_ge3 ⟨k - 1, by omega⟩
      have h32 := ho₂_ge3 ⟨k - 1, by omega⟩
      dsimp only at hd1 hd2
      have hku : (k - 1) - j.1 = r - 1 - u := by omega
      rw [hku] at hd1 hd2
      omega

private theorem staircase_inj_aux {ℓ₁ k₁ ℓ₂ k₂ : ℕ}
    {e₁ : Fin ℓ₁ → ℕ} {o₁ : Fin k₁ → ℕ} {e₂ : Fin ℓ₂ → ℕ} {o₂ : Fin k₂ → ℕ}
    (he₁_dec : ∀ i : Fin ℓ₁, (hi : i.1 + 1 < ℓ₁) → e₁ ⟨i.1 + 1, hi⟩ ≤ e₁ i)
    (ho₁_ge3 : ∀ j : Fin k₁, 3 ≤ o₁ j)
    (ho₁_step : ∀ j : Fin k₁, (hj : j.1 + 1 < k₁) → o₁ ⟨j.1 + 1, hj⟩ + 2 ≤ o₁ j)
    (hsep₁ : ∀ (i : Fin ℓ₁) (j : Fin k₁), o₁ j < e₁ i)
    (he₂_dec : ∀ i : Fin ℓ₂, (hi : i.1 + 1 < ℓ₂) → e₂ ⟨i.1 + 1, hi⟩ ≤ e₂ i)
    (ho₂_ge3 : ∀ j : Fin k₂, 3 ≤ o₂ j)
    (ho₂_step : ∀ j : Fin k₂, (hj : j.1 + 1 < k₂) → o₂ ⟨j.1 + 1, hj⟩ + 2 ≤ o₂ j)
    (hsep₂ : ∀ (i : Fin ℓ₂) (j : Fin k₂), o₂ j < e₂ i)
    (hodd_ms : (List.ofFn (staircaseOdd e₁ o₁) : Multiset ℕ) =
      (List.ofFn (staircaseOdd e₂ o₂) : Multiset ℕ))
    (heven_ms : (List.ofFn (staircaseEven e₁ o₁) : Multiset ℕ) =
      (List.ofFn (staircaseEven e₂ o₂) : Multiset ℕ)) :
    (List.ofFn e₁ : Multiset ℕ) = (List.ofFn e₂ : Multiset ℕ) ∧
    (List.ofFn o₁ : Multiset ℕ) = (List.ofFn o₂ : Multiset ℕ) := by
  have hk : k₁ = k₂ := by
    have hc := congrArg Multiset.card hodd_ms
    simpa using hc
  have hℓ : ℓ₁ = ℓ₂ := by
    have hc := congrArg Multiset.card heven_ms
    simpa using hc
  subst hk
  subst hℓ
  have ho₁_strict : ∀ j : Fin k₁, (hj : j.1 + 1 < k₁) → o₁ ⟨j.1 + 1, hj⟩ < o₁ j := fun j hj => by
    have := ho₁_step j hj; omega
  have ho₂_strict : ∀ j : Fin k₁, (hj : j.1 + 1 < k₁) → o₂ ⟨j.1 + 1, hj⟩ < o₂ j := fun j hj => by
    have := ho₂_step j hj; omega
  have hodd_eq : staircaseOdd e₁ o₁ = staircaseOdd e₂ o₂ :=
    ofFn_eq_ofFn_imp_eq
      (fun i hi => le_of_lt (staircaseOdd_strict_step he₁_dec ho₁_strict hsep₁ i hi))
      (fun i hi => le_of_lt (staircaseOdd_strict_step he₂_dec ho₂_strict hsep₂ i hi))
      hodd_ms
  have heven_eq : staircaseEven e₁ o₁ = staircaseEven e₂ o₂ :=
    ofFn_eq_ofFn_imp_eq
      (staircaseEven_weak_step he₁_dec ho₁_step hsep₁)
      (staircaseEven_weak_step he₂_dec ho₂_step hsep₂)
      heven_ms
  rcases staircase_recover ho₁_ge3 ho₁_step ho₂_ge3 ho₂_step hodd_eq heven_eq with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

/-- Extract the structural hypotheses on sorted even and odd vectors from `p ∈ Q_od_eu .andrews n`. -/
private theorem q_od_eu_vec_props {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Q_od_eu .andrews n) :
    let E := partsOfParity .even p
    let O := partsOfParity .odd p
    let e := (sortedListEquiv E.card ⟨E, rfl⟩).1
    let o := (sortedListEquiv O.card ⟨O, rfl⟩).1
    (∀ i, Even (e i)) ∧
    (∀ i, 2 ≤ e i) ∧
    (∀ j, Odd (o j)) ∧
    (∀ j, 3 ≤ o j) ∧
    (∀ j : Fin O.card, (hj : j.1 + 1 < O.card) → o ⟨j.1 + 1, hj⟩ + 2 ≤ o j) ∧
    (∀ (i : Fin E.card) (j : Fin O.card), o j < e i) ∧
    0 < O.card := by
  simp only [Q_od_eu, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    separatedPred, Parity.flip_odd, satisfiesMult_unrestricted, satisfiesMult_distinct,
    forall_const, reduceCtorEq, false_and, not_false_eq_true, ne_eq] at hp
  rcases hp with ⟨hOnodup, hsep, hno1, hOne⟩
  set E := partsOfParity .even p
  set O := partsOfParity .odd p
  set eVec := sortedListEquiv E.card ⟨E, rfl⟩
  set oVec := sortedListEquiv O.card ⟨O, rfl⟩
  have he_mem : ∀ i : Fin E.card, eVec.1 i ∈ E := fun i =>
    (sortedListEquiv_mem E.card ⟨E, rfl⟩ _).mpr ⟨i, rfl⟩
  have ho_mem : ∀ j : Fin O.card, oVec.1 j ∈ O := fun j =>
    (sortedListEquiv_mem O.card ⟨O, rfl⟩ _).mpr ⟨j, rfl⟩
  have he_even : ∀ i, Even (eVec.1 i) := fun i => (mem_partsOfParity.mp (he_mem i)).2
  have ho_odd : ∀ j, Odd (oVec.1 j) := fun j => (mem_partsOfParity.mp (ho_mem j)).2
  have he_ge2 : ∀ i, 2 ≤ eVec.1 i := by
    intro i
    have hpos := p.parts_pos (mem_partsOfParity.mp (he_mem i)).1
    rcases he_even i with ⟨x, hx⟩
    omega
  have ho_ge3 : ∀ j, 3 ≤ oVec.1 j := by
    intro j
    have hmem := (mem_partsOfParity.mp (ho_mem j)).1
    have hpos := p.parts_pos hmem
    have hne1 : oVec.1 j ≠ 1 := fun h => hno1 (h ▸ hmem)
    rcases ho_odd j with ⟨x, hx⟩
    omega
  have ho_strict := (sortedListEquiv_nodup_iff O.card ⟨O, rfl⟩).mp hOnodup
  have ho_step : ∀ j : Fin O.card, (hj : j.1 + 1 < O.card) → oVec.1 ⟨j.1 + 1, hj⟩ + 2 ≤ oVec.1 j := by
    intro j hj
    have hlt : oVec.1 ⟨j.1 + 1, hj⟩ < oVec.1 j := ho_strict j hj
    rcases ho_odd j with ⟨x, hx⟩
    rcases ho_odd ⟨j.1 + 1, hj⟩ with ⟨y, hy⟩
    omega
  have hsep' : ∀ (i : Fin E.card) (j : Fin O.card), oVec.1 j < eVec.1 i := fun i j =>
    hsep _ (he_mem i) _ (ho_mem j)
  have hOpos : 0 < O.card := Nat.pos_of_ne_zero fun h0 => hOne (Multiset.card_eq_zero.mp h0)
  exact ⟨he_even, he_ge2, ho_odd, ho_ge3, ho_step, hsep', hOpos⟩

/-- Staircase transfer map sending `Q_od_eu .andrews (2 * m)` into `Q_eu_od .andrews (2 * m)`. -/
private def staircasePartition {m : ℕ} (p : Nat.Partition (2 * m))
    (hp : p ∈ Q_od_eu .andrews (2 * m)) : Nat.Partition (2 * m) :=
  let E := partsOfParity .even p
  let O := partsOfParity .odd p
  let e := (sortedListEquiv E.card ⟨E, rfl⟩).1
  let o := (sortedListEquiv O.card ⟨O, rfl⟩).1
  let props := q_od_eu_vec_props hp
  { parts := (List.ofFn (staircaseOdd e o) : Multiset ℕ) +
      (List.ofFn (staircaseEven e o) : Multiset ℕ)
    parts_pos := by
      intro x hx
      rcases Multiset.mem_add.mp hx with hxo | hxe
      · rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hxo) with ⟨i, rfl⟩
        have h3 : 3 ≤ staircaseOdd e o i := staircaseOdd_ge_3 props.2.1 props.2.2.2.1 i
        omega
      · rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hxe) with ⟨j, rfl⟩
        have h2 : 2 ≤ staircaseEven e o j := (staircaseEven_even_ge_2 props.1 props.2.1
          props.2.2.1 props.2.2.2.1 props.2.2.2.2.1 j).2
        omega
    parts_sum := by
      rw [Multiset.sum_add, Multiset.sum_coe, Multiset.sum_coe, List.sum_ofFn, List.sum_ofFn]
      rw [staircase_sum props.2.2.2.1 props.2.2.2.2.1]
      rw [sortedListEquiv_sum E.card ⟨E, rfl⟩, sortedListEquiv_sum O.card ⟨O, rfl⟩]
      simpa [E, O] using partsOfParity_sum_add_flip .even p }

private theorem staircasePartition_odd_even {m : ℕ} (p : Nat.Partition (2 * m))
    (hp : p ∈ Q_od_eu .andrews (2 * m)) :
    let E := partsOfParity .even p
    let O := partsOfParity .odd p
    let e := (sortedListEquiv E.card ⟨E, rfl⟩).1
    let o := (sortedListEquiv O.card ⟨O, rfl⟩).1
    partsOfParity .odd (staircasePartition p hp) = (List.ofFn (staircaseOdd e o) : Multiset ℕ) ∧
    partsOfParity .even (staircasePartition p hp) = (List.ofFn (staircaseEven e o) : Multiset ℕ) := by
  set E := partsOfParity .even p
  set O := partsOfParity .odd p
  set e := (sortedListEquiv E.card ⟨E, rfl⟩).1
  set o := (sortedListEquiv O.card ⟨O, rfl⟩).1
  have props := q_od_eu_vec_props hp
  have hodd_all : ∀ x ∈ (List.ofFn (staircaseOdd e o) : Multiset ℕ), Odd x := by
    intro x hx
    rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hx) with ⟨i, rfl⟩
    exact staircaseOdd_odd props.1 props.2.2.1 i
  have heven_all : ∀ x ∈ (List.ofFn (staircaseEven e o) : Multiset ℕ), Even x := by
    intro x hx
    rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hx) with ⟨j, rfl⟩
    exact (staircaseEven_even_ge_2 props.1 props.2.1 props.2.2.1
      props.2.2.2.1 props.2.2.2.2.1 j).1
  constructor
  · unfold partsOfParity staircasePartition
    dsimp only
    rw [Multiset.filter_add]
    have h1 : (List.ofFn (staircaseOdd e o) : Multiset ℕ).filter (fun k => Parity.odd.matches k) =
        (List.ofFn (staircaseOdd e o) : Multiset ℕ) :=
      Multiset.filter_eq_self.mpr fun x hx => hodd_all x hx
    have h2 : (List.ofFn (staircaseEven e o) : Multiset ℕ).filter (fun k => Parity.odd.matches k) = 0 :=
      Multiset.filter_eq_nil.mpr fun x hx => Nat.not_odd_iff_even.mpr (heven_all x hx)
    rw [h1, h2, add_zero]
  · unfold partsOfParity staircasePartition
    dsimp only
    rw [Multiset.filter_add]
    have h1 : (List.ofFn (staircaseOdd e o) : Multiset ℕ).filter (fun k => Parity.even.matches k) = 0 :=
      Multiset.filter_eq_nil.mpr fun x hx => Nat.not_even_iff_odd.mpr (hodd_all x hx)
    have h2 : (List.ofFn (staircaseEven e o) : Multiset ℕ).filter (fun k => Parity.even.matches k) =
        (List.ofFn (staircaseEven e o) : Multiset ℕ) :=
      Multiset.filter_eq_self.mpr fun x hx => heven_all x hx
    rw [h1, h2, zero_add]

/-- Staircase transfer inequality (Remark 10.4 / Lemma 2.1(S) of `arXiv:2611.38934v1`):
for every `m ≥ 1`, `q_od_eu .andrews (2 * m) + partCount m ≤ q_eu_od .andrews (2 * m)`. -/
theorem q_od_eu_andrews_add_partCount_le_q_eu_od {m : ℕ} (_hm : 1 ≤ m) :
    q_od_eu .andrews (2 * m) + partCount m ≤ q_eu_od .andrews (2 * m) := by
  unfold q_od_eu q_eu_od
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Q_eu_od .andrews (2 * m)) (p := fun p => partsOfParity .odd p ≠ 0)
  rw [← hsplit]
  have heven_card :
      ((Q_eu_od .andrews (2 * m)).filter fun p => ¬ partsOfParity .odd p ≠ 0).card =
        partCount m := by
    have hfilter :
        (Q_eu_od .andrews (2 * m)).filter (fun p => ¬ partsOfParity .odd p ≠ 0) =
          Finset.univ.filter (fun p : Nat.Partition (2 * m) => ∀ i ∈ p.parts, Even i) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Q_eu_od, separatedFinset,
        separatedPred, Parity.flip_even, satisfiesMult_distinct, satisfiesMult_unrestricted,
        forall_const, and_true, not_true_eq_false, false_implies]
      constructor
      · intro h
        exact (partsOfParity_odd_eq_zero_iff' p).mp h.2
      · intro heven
        have hO0 : partsOfParity .odd p = 0 := (partsOfParity_odd_eq_zero_iff' p).mpr heven
        refine ⟨⟨?_, ?_, ?_⟩, hO0⟩
        · simp [hO0]
        · intro u hu
          simp [hO0] at hu
        · intro h1
          exact Nat.not_even_one (heven 1 h1)
    rw [hfilter, partCount, ← Fintype.card_subtype]
    exact (Fintype.card_congr (evenPartsEquiv m)).symm
  rw [heven_card]
  refine Nat.add_le_add_right ?_ (partCount m)
  refine Finset.card_le_card_of_injOn
    (fun p => if hp : p ∈ Q_od_eu .andrews (2 * m) then staircasePartition p hp else p)
    ?maps ?inj
  · intro p hp
    have hp' : p ∈ Q_od_eu .andrews (2 * m) := hp
    simp only [Finset.mem_coe, Finset.mem_filter, Q_eu_od, separatedFinset, Finset.mem_univ,
      true_and, separatedPred, Parity.flip_even, satisfiesMult_distinct,
      satisfiesMult_unrestricted, forall_const, and_true, not_true_eq_false, false_implies,
      dite_eq_left hp']
    have props := q_od_eu_vec_props hp'
    have hpe := staircasePartition_odd_even p hp'
    set E := partsOfParity .even p
    set O := partsOfParity .odd p
    set eVec := sortedListEquiv E.card ⟨E, rfl⟩
    set oVec := sortedListEquiv O.card ⟨O, rfl⟩
    have ho_strict : ∀ j : Fin O.card, (hj : j.1 + 1 < O.card) → oVec.1 ⟨j.1 + 1, hj⟩ < oVec.1 j :=
      fun j hj => by
        have hst : oVec.1 ⟨j.1 + 1, hj⟩ + 2 ≤ oVec.1 j := props.2.2.2.2.1 j hj
        omega
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hpe.1, Multiset.coe_nodup, List.nodup_ofFn]
      exact (strictAnti_of_step (staircaseOdd_strict_step eVec.2 ho_strict props.2.2.2.2.2.1)).injective
    · intro u hu l hl
      rw [hpe.1] at hu
      rw [hpe.2] at hl
      rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hu) with ⟨i, rfl⟩
      rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hl) with ⟨j, rfl⟩
      exact staircase_separated eVec.2 props.2.2.2.2.1 props.2.2.2.1 props.2.2.2.2.2.1 j i
    · intro h1
      change 1 ∈ (List.ofFn (staircaseOdd eVec.1 oVec.1) : Multiset ℕ) +
        (List.ofFn (staircaseEven eVec.1 oVec.1) : Multiset ℕ) at h1
      rcases Multiset.mem_add.mp h1 with h1o | h1e
      · rcases List.mem_ofFn.mp (Multiset.mem_coe.mp h1o) with ⟨i, hi⟩
        have h3 : 3 ≤ staircaseOdd eVec.1 oVec.1 i :=
          staircaseOdd_ge_3 props.2.1 props.2.2.2.1 i
        omega
      · rcases List.mem_ofFn.mp (Multiset.mem_coe.mp h1e) with ⟨j, hj⟩
        have h2 : 2 ≤ staircaseEven eVec.1 oVec.1 j :=
          (staircaseEven_even_ge_2 props.1 props.2.1 props.2.2.1
            props.2.2.2.1 props.2.2.2.2.1 j).2
        omega
    · rw [hpe.1]
      intro h0
      have hc := congrArg Multiset.card h0
      simp only [Multiset.coe_card, List.length_ofFn, Multiset.card_zero] at hc
      have := props.2.2.2.2.2.2
      omega
  · intro p₁ hp₁ p₂ hp₂ hEq
    have hp₁' : p₁ ∈ Q_od_eu .andrews (2 * m) := hp₁
    have hp₂' : p₂ ∈ Q_od_eu .andrews (2 * m) := hp₂
    dsimp only at hEq
    rw [dite_eq_left hp₁', dite_eq_left hp₂'] at hEq
    have hpe₁ := staircasePartition_odd_even p₁ hp₁'
    have hpe₂ := staircasePartition_odd_even p₂ hp₂'
    have hodd_ms :
        (List.ofFn (staircaseOdd
          (sortedListEquiv (partsOfParity .even p₁).card ⟨partsOfParity .even p₁, rfl⟩).1
          (sortedListEquiv (partsOfParity .odd p₁).card ⟨partsOfParity .odd p₁, rfl⟩).1) :
          Multiset ℕ) =
        (List.ofFn (staircaseOdd
          (sortedListEquiv (partsOfParity .even p₂).card ⟨partsOfParity .even p₂, rfl⟩).1
          (sortedListEquiv (partsOfParity .odd p₂).card ⟨partsOfParity .odd p₂, rfl⟩).1) :
          Multiset ℕ) := by
      rw [← hpe₁.1, ← hpe₂.1, hEq]
    have heven_ms :
        (List.ofFn (staircaseEven
          (sortedListEquiv (partsOfParity .even p₁).card ⟨partsOfParity .even p₁, rfl⟩).1
          (sortedListEquiv (partsOfParity .odd p₁).card ⟨partsOfParity .odd p₁, rfl⟩).1) :
          Multiset ℕ) =
        (List.ofFn (staircaseEven
          (sortedListEquiv (partsOfParity .even p₂).card ⟨partsOfParity .even p₂, rfl⟩).1
          (sortedListEquiv (partsOfParity .odd p₂).card ⟨partsOfParity .odd p₂, rfl⟩).1) :
          Multiset ℕ) := by
      rw [← hpe₁.2, ← hpe₂.2, hEq]
    have props₁ := q_od_eu_vec_props hp₁'
    have props₂ := q_od_eu_vec_props hp₂'
    have ⟨hE_eq, hO_eq⟩ := staircase_inj_aux
      (sortedListEquiv (partsOfParity .even p₁).card ⟨partsOfParity .even p₁, rfl⟩).2
      props₁.2.2.2.1 props₁.2.2.2.2.1 props₁.2.2.2.2.2.1
      (sortedListEquiv (partsOfParity .even p₂).card ⟨partsOfParity .even p₂, rfl⟩).2
      props₂.2.2.2.1 props₂.2.2.2.2.1 props₂.2.2.2.2.2.1
      hodd_ms heven_ms
    have hE₁ : (List.ofFn (sortedListEquiv (partsOfParity .even p₁).card
        ⟨partsOfParity .even p₁, rfl⟩).1 : Multiset ℕ) = partsOfParity .even p₁ :=
      congrArg Subtype.val ((sortedListEquiv _).left_inv ⟨partsOfParity .even p₁, rfl⟩)
    have hE₂ : (List.ofFn (sortedListEquiv (partsOfParity .even p₂).card
        ⟨partsOfParity .even p₂, rfl⟩).1 : Multiset ℕ) = partsOfParity .even p₂ :=
      congrArg Subtype.val ((sortedListEquiv _).left_inv ⟨partsOfParity .even p₂, rfl⟩)
    have hO₁ : (List.ofFn (sortedListEquiv (partsOfParity .odd p₁).card
        ⟨partsOfParity .odd p₁, rfl⟩).1 : Multiset ℕ) = partsOfParity .odd p₁ :=
      congrArg Subtype.val ((sortedListEquiv _).left_inv ⟨partsOfParity .odd p₁, rfl⟩)
    have hO₂ : (List.ofFn (sortedListEquiv (partsOfParity .odd p₂).card
        ⟨partsOfParity .odd p₂, rfl⟩).1 : Multiset ℕ) = partsOfParity .odd p₂ :=
      congrArg Subtype.val ((sortedListEquiv _).left_inv ⟨partsOfParity .odd p₂, rfl⟩)
    rw [hE₁, hE₂] at hE_eq
    rw [hO₁, hO₂] at hO_eq
    apply Nat.Partition.ext
    rw [← partsOfParity_add_flip .even p₁, ← partsOfParity_add_flip .even p₂,
      Parity.flip_even, hE_eq, hO_eq]

/-! ### Section 2: Exact Conjugate Decomposition of `q_od_eu .andrews (2 * m)` -/

/-- Minimum shift `E(L, t)` for length `L` and `2 * t` distinct odd parts. -/
private def shiftE (L t : ℕ) : ℕ :=
  if 2 * t = L then 2 * t * t + 2 * t else (2 * t + 1) * L - 2 * t * t

/-- Minimum required gap vector for length `L` and `2 * t` distinct odd parts. -/
private def minGap (L t : ℕ) (j : Fin L) : ℕ :=
  if L - 2 * t ≤ j.1 + 1 then 1 else 0

private theorem sum_Icc_one_twice (K : ℕ) :
    2 * (∑ x ∈ Finset.Icc 1 K, x) = K * (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le K)), mul_add, ih]
    ring

private theorem sum_minGap_add_t {L t : ℕ} (ht : 1 ≤ t) (h2t : 2 * t ≤ L) :
    (∑ j : Fin L, (j.1 + 1) * minGap L t j) + t = shiftE L t := by
  unfold shiftE minGap
  by_cases hEq : 2 * t = L
  · rw [ite_eq_left hEq]
    have hsum : (∑ j : Fin L, (j.1 + 1) * (if L - 2 * t ≤ j.1 + 1 then 1 else 0)) =
        ∑ x ∈ Finset.Icc 1 L, x := by
      refine Finset.sum_bij (fun j _ => j.1 + 1) ?hi1 ?inj1 ?surj1 ?eq1
      · intro j _; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, j.2⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
      · intro x hx
        rcases Finset.mem_Icc.mp hx with ⟨h1, hL⟩
        exact ⟨⟨x - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro j _
        have h0 : L - 2 * t ≤ j.1 + 1 := by omega
        simp [h0]
    rw [hsum]
    have h2 := sum_Icc_one_twice L
    have hring : L * (L + 1) = 2 * (2 * t * t + t) := by
      rw [← hEq]
      ring
    omega
  · rw [ite_eq_right hEq]
    set r := L - 2 * t
    have hr1 : 1 ≤ r := by omega
    set r' := r - 1
    have hL_eq : L = r' + 1 + 2 * t := by omega
    have hsum :
        (∑ j : Fin L, (j.1 + 1) * (if r ≤ j.1 + 1 then 1 else 0)) =
          ∑ x ∈ Finset.Icc r L, x := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin L => r ≤ j.1 + 1)]
      have hzero :
          (∑ j ∈ Finset.univ.filter (fun j : Fin L => ¬ r ≤ j.1 + 1),
            (j.1 + 1) * (if r ≤ j.1 + 1 then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hnot := (Finset.mem_filter.mp hj).2
        simp [hnot]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun j _ => j.1 + 1) ?hi2 ?inj2 ?surj2 ?eq2
      · intro j hj
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
      · intro x hx
        rcases Finset.mem_Icc.mp hx with ⟨hrx, hxL⟩
        refine ⟨⟨x - 1, by omega⟩, ?_, by dsimp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro j hj
        simp [(Finset.mem_filter.mp hj).2]
    rw [hsum]
    have hsplit : (∑ x ∈ Finset.Icc 1 r', x) + (∑ x ∈ Finset.Icc r L, x) =
        ∑ x ∈ Finset.Icc 1 L, x := by
      have hdisj : Disjoint (Finset.Icc 1 r') (Finset.Icc r L) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2
        omega
      have hunion : Finset.Icc 1 r' ∪ Finset.Icc r L = Finset.Icc 1 L := by
        ext x
        simp only [Finset.mem_union, Finset.mem_Icc]
        omega
      rw [← Finset.sum_union hdisj, hunion]
    have h2r' := sum_Icc_one_twice r'
    have h2L := sum_Icc_one_twice L
    set W := (2 * t + 1) * (r' + 1) + 2 * t * t + t
    have hW1 : r' * (r' + 1) + 2 * W = L * (L + 1) := by
      rw [hL_eq]
      dsimp only [W]
      ring
    have hW2 : W + t + 2 * t * t = (2 * t + 1) * L := by
      rw [hL_eq]
      dsimp only [W]
      ring
    have hS : (∑ x ∈ Finset.Icc r L, x) = W := by omega
    rw [hS]
    omega

private theorem even_indices_prefix {L r : ℕ} {u : Fin L → ℕ}
    (hanti : Antitone u) (hr : r ≤ L)
    (hcard : (Finset.univ.filter fun i : Fin L => Even (u i)).card = r)
    (hsep : ∀ i j : Fin L, Even (u i) → Odd (u j) → u j < u i) :
    ∀ i : Fin L, Even (u i) ↔ i.1 < r := by
  set A := Finset.univ.filter fun i : Fin L => Even (u i)
  set B := Finset.univ.filter fun i : Fin L => i.1 < r
  have hBcard : B.card = r := by
    rw [← Finset.card_range r]
    refine Finset.card_bij (fun i _ => i.1) ?hi1 ?inj1 ?surj1
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro k hk
      refine ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩, ?_, rfl⟩
      simp [Finset.mem_range.mp hk, B]
  have hdown : ∀ i ∈ A, ∀ j : Fin L, j.1 ≤ i.1 → j ∈ A := by
    intro i hi j hji
    have hevi : Even (u i) := (Finset.mem_filter.mp hi).2
    have hle : u i ≤ u j := hanti hji
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]
    by_contra hne
    have hlt := hsep i j hevi (Nat.not_even_iff_odd.mp hne)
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
      · intro k hk
        refine ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := Finset.mem_range.mp hk
        omega
    have hle := Finset.card_le_card hpref
    omega
  have hAB : A = B := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro i
  have hmem : i ∈ A ↔ i ∈ B := by rw [hAB]
  simpa [A, B] using hmem

private theorem card_filter_ge_fin {L r : ℕ} (hr : r ≤ L) :
    (Finset.univ.filter fun i : Fin L => ¬ i.1 < r).card = L - r := by
  rw [← Finset.card_range (L - r)]
  refine Finset.card_bij (fun i _ => i.1 - r) ?hi ?inj ?surj
  · intro i hi
    have := (Finset.mem_filter.mp hi).2
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ h
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    exact Fin.ext (by omega)
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    refine ⟨⟨r + k, by omega⟩, ?_, by dsimp; omega⟩
    simp

private theorem card_fiber_L_t (m L t : ℕ) (ht : 1 ≤ t) (h2t : 2 * t ≤ L) :
    ((Q_od_eu .andrews (2 * m)).filter fun p =>
        p.parts.card = L ∧ (partsOfParity .odd p).card = 2 * t).card =
      if shiftE L t ≤ m then boundedPartCount L (m - shiftE L t) else 0 := by
  set S := (Q_od_eu .andrews (2 * m)).filter fun p =>
    p.parts.card = L ∧ (partsOfParity .odd p).card = 2 * t
  set r := L - 2 * t
  have hrL : r ≤ L := Nat.sub_le L (2 * t)
  have hminW := sum_minGap_add_t ht h2t
  -- Shared extraction of parity prefix, sum, and gap lower bound for any `p ∈ S`
  have hextract : ∀ (p : Nat.Partition (2 * m)) (hp : p ∈ S),
      let u := (sortedListEquiv L ⟨p.parts, (Finset.mem_filter.mp hp).2.1⟩).1
      (∀ i : Fin L, Even (u i) ↔ i.1 < r) ∧
      (∀ i : Fin L, u i = if i.1 < r then 2 * (u i / 2) else 2 * (u i / 2) + 1) ∧
      (∑ i : Fin L, u i / 2) + t = m ∧
      (∀ i : Fin L, (hi : i.1 + 1 < L) → u ⟨i.1 + 1, hi⟩ / 2 ≤ u i / 2) ∧
      (∀ j : Fin L, minGap L t j ≤
        if h : j.1 + 1 < L then u j / 2 - u ⟨j.1 + 1, h⟩ / 2 else u j / 2) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpQ, hpL, hpO⟩
    simp only [Q_od_eu, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      separatedPred, Parity.flip_odd, satisfiesMult_unrestricted, satisfiesMult_distinct,
      forall_const, reduceCtorEq, false_and, not_false_eq_true, ne_eq] at hpQ
    rcases hpQ with ⟨hOnodup, hsep, hno1, _⟩
    set uVec := sortedListEquiv L ⟨p.parts, hpL⟩
    set u := uVec.1
    have hparts_eq : (List.ofFn u : Multiset ℕ) = p.parts :=
      congrArg Subtype.val ((sortedListEquiv L).left_inv ⟨p.parts, hpL⟩)
    have hEcard : (partsOfParity .even p).card = r := by
      have hsum_c := congrArg Multiset.card (partsOfParity_add_flip .even p)
      rw [Multiset.card_add, Parity.flip_even, hpO, hpL] at hsum_c
      omega
    have hfiltE : (Finset.univ.filter fun i : Fin L => Even (u i)).card = r := by
      have hc := card_filter_ofFn u (fun k => Parity.even.matches k)
      rw [hparts_eq] at hc
      exact hc.symm.trans hEcard
    have hsep_u : ∀ i j : Fin L, Even (u i) → Odd (u j) → u j < u i := by
      intro i j hevi hoddj
      have hmi : u i ∈ partsOfParity .even p := by
        rw [mem_partsOfParity]
        exact ⟨(sortedListEquiv_mem L ⟨p.parts, hpL⟩ _).mpr ⟨i, rfl⟩, hevi⟩
      have hmj : u j ∈ partsOfParity .odd p := by
        rw [mem_partsOfParity]
        exact ⟨(sortedListEquiv_mem L ⟨p.parts, hpL⟩ _).mpr ⟨j, rfl⟩, hoddj⟩
      exact hsep _ hmi _ hmj
    have hpref : ∀ i : Fin L, Even (u i) ↔ i.1 < r :=
      even_indices_prefix (sortedListEquiv_antitone L ⟨p.parts, hpL⟩) hrL hfiltE hsep_u
    have hu_form : ∀ i : Fin L, u i = if i.1 < r then 2 * (u i / 2) else 2 * (u i / 2) + 1 := by
      intro i
      split_ifs with hi
      · rcases (hpref i).mpr hi with ⟨k, hk⟩
        omega
      · have hodd : Odd (u i) := Nat.not_even_iff_odd.mp fun he => hi ((hpref i).mp he)
        rcases hodd with ⟨k, hk⟩
        omega
    have hsum_u : ∑ i : Fin L, u i = 2 * m := by
      simpa [u, uVec] using (sortedListEquiv_sum L ⟨p.parts, hpL⟩).trans p.parts_sum
    have hsum_v : (∑ i : Fin L, u i / 2) + t = m := by
      have h1 : ∑ i : Fin L, u i =
          (∑ i : Fin L, 2 * (u i / 2)) + ∑ i : Fin L, (if i.1 < r then 0 else 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hu_form i]
        split_ifs <;> omega
      have h2 : (∑ i : Fin L, (if i.1 < r then 0 else 1)) = 2 * t := by
        have : (∑ i : Fin L, (if i.1 < r then 0 else 1)) =
            (Finset.univ.filter fun i : Fin L => ¬ i.1 < r).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> rfl
        rw [this, card_filter_ge_fin hrL]
        omega
      rw [h1, ← Finset.mul_sum, h2] at hsum_u
      omega
    have hv_dec : ∀ i : Fin L, (hi : i.1 + 1 < L) → u ⟨i.1 + 1, hi⟩ / 2 ≤ u i / 2 := fun i hi =>
      Nat.div_le_div_right (uVec.2 i hi)
    have hO_nodup_u : ∀ i j : Fin L, Odd (u i) → Odd (u j) → u i = u j → i = j := by
      have hOeq : partsOfParity .odd p =
          ((Finset.univ.filter fun i : Fin L => Parity.odd.matches (u i)).val).map u := by
        unfold partsOfParity
        rw [← hparts_eq]
        exact ofFn_filter_eq_map u (fun k => Parity.odd.matches k)
      rw [hOeq, Multiset.nodup_map_iff_inj_on (Finset.nodup _)] at hOnodup
      intro i j hi hj heq
      have him : i ∈ (Finset.univ.filter fun a : Fin L => Parity.odd.matches (u a)).val :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hjm : j ∈ (Finset.univ.filter fun a : Fin L => Parity.odd.matches (u a)).val :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      exact hOnodup i him j hjm heq
    have hgap : ∀ j : Fin L, minGap L t j ≤
        if h : j.1 + 1 < L then u j / 2 - u ⟨j.1 + 1, h⟩ / 2 else u j / 2 := by
      intro j
      unfold minGap
      split_ifs with hrg hj
      · have hj1_odd : Odd (u ⟨j.1 + 1, hj⟩) :=
          Nat.not_even_iff_odd.mp fun he => by
            have := (hpref ⟨j.1 + 1, hj⟩).mp he
            dsimp at this
            omega
        by_cases hjr : j.1 < r
        · have hj_even : Even (u j) := (hpref j).mpr hjr
          have hlt := hsep_u j ⟨j.1 + 1, hj⟩ hj_even hj1_odd
          have hf1 := hu_form j
          have hf2 := hu_form ⟨j.1 + 1, hj⟩
          rw [ite_eq_left hjr] at hf1
          rw [ite_eq_right (by dsimp; omega)] at hf2
          omega
        · have hj_odd : Odd (u j) :=
            Nat.not_even_iff_odd.mp fun he => hjr ((hpref j).mp he)
          have hne : u j ≠ u ⟨j.1 + 1, hj⟩ := fun heq => by
            have := hO_nodup_u j ⟨j.1 + 1, hj⟩ hj_odd hj1_odd heq
            have hv := congrArg Fin.val this
            dsimp at hv
            omega
          have hle : u ⟨j.1 + 1, hj⟩ ≤ u j := uVec.2 j hj
          have hf1 := hu_form j
          have hf2 := hu_form ⟨j.1 + 1, hj⟩
          rw [ite_eq_right hjr] at hf1
          rw [ite_eq_right (by dsimp; omega)] at hf2
          omega
      · have hnot : ¬ j.1 < r := by omega
        have hj_odd : Odd (u j) :=
          Nat.not_even_iff_odd.mp fun he => hnot ((hpref j).mp he)
        have hj_mem : u j ∈ p.parts := (sortedListEquiv_mem L ⟨p.parts, hpL⟩ _).mpr ⟨j, rfl⟩
        have hpos := p.parts_pos hj_mem
        have hne1 : u j ≠ 1 := fun h => hno1 (h ▸ hj_mem)
        have hf := hu_form j
        rw [ite_eq_right hnot] at hf
        omega
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    exact ⟨hpref, hu_form, hsum_v, hv_dec, hgap⟩
  by_cases hEm : shiftE L t ≤ m
  · rw [ite_eq_left hEm, ← card_boundedSubtype_eq L (m - shiftE L t), ← Fintype.card_coe]
    have hWle : (∑ j : Fin L, (j.1 + 1) * minGap L t j) ≤ m - t := by omega
    have hsubEq : m - t - (∑ j : Fin L, (j.1 + 1) * minGap L t j) = m - shiftE L t := by omega
    let toGap : {p // p ∈ S} →
        {g : Fin L → ℕ // (∀ j : Fin L, minGap L t j ≤ g j) ∧
          (∑ j : Fin L, (j.1 + 1) * g j) = m - t} := fun p =>
      let hp := hextract p.1 p.2
      let hpL : p.1.parts.card = L := (Finset.mem_filter.mp p.2).2.1
      let u := (sortedListEquiv L ⟨p.1.parts, hpL⟩).1
      let g := decVecEquivGapVec L (m - t)
        ⟨fun i => u i / 2, ⟨hp.2.2.2.1, by dsimp only [u]; have := hp.2.2.1; omega⟩⟩
      ⟨g.1, ⟨hp.2.2.2.2, g.2⟩⟩
    have hEquiv1 :
        {p // p ∈ S} ≃
        {g : Fin L → ℕ // (∀ j : Fin L, minGap L t j ≤ g j) ∧
          (∑ j : Fin L, (j.1 + 1) * g j) = m - t} :=
      Equiv.ofBijective toGap ⟨?inj, ?surj⟩
    · have hEquiv2 :
          {g : Fin L → ℕ // (∑ j : Fin L, (j.1 + 1) * g j) =
            m - t - ∑ j : Fin L, (j.1 + 1) * minGap L t j} ≃
          {g : Fin L → ℕ // (∑ j : Fin L, (j.1 + 1) * g j) = m - shiftE L t} :=
        Equiv.subtypeEquivRight fun _ => by rw [hsubEq]
      exact Fintype.card_congr
        ((hEquiv1.trans (gapShiftEquiv L (m - t) (minGap L t) hWle)).trans
          (hEquiv2.trans (gapVecEquivBoundedPart L (m - shiftE L t))))
    · intro p₁ p₂ h
      have hval : (toGap p₁).1 = (toGap p₂).1 := congrArg Subtype.val h
      have hp₁ := hextract p₁.1 p₁.2
      have hp₂ := hextract p₂.1 p₂.2
      have hpL₁ : p₁.1.parts.card = L := (Finset.mem_filter.mp p₁.2).2.1
      have hpL₂ : p₂.1.parts.card = L := (Finset.mem_filter.mp p₂.2).2.1
      have hg_eq :
          decVecEquivGapVec L (m - t)
            ⟨fun i => (sortedListEquiv L ⟨p₁.1.parts, hpL₁⟩).1 i / 2,
             ⟨hp₁.2.2.2.1, by dsimp only; have := hp₁.2.2.1; omega⟩⟩ =
          decVecEquivGapVec L (m - t)
            ⟨fun i => (sortedListEquiv L ⟨p₂.1.parts, hpL₂⟩).1 i / 2,
             ⟨hp₂.2.2.2.1, by dsimp only; have := hp₂.2.2.1; omega⟩⟩ :=
        Subtype.ext hval
      have hv_eq := congrArg Subtype.val ((decVecEquivGapVec L (m - t)).injective hg_eq)
      have hu_eq :
          sortedListEquiv L ⟨p₁.1.parts, hpL₁⟩ = sortedListEquiv L ⟨p₂.1.parts, hpL₂⟩ := by
        apply Subtype.ext
        funext i
        have hi := congrFun hv_eq i
        rw [hp₁.2.1 i, hp₂.2.1 i]
        dsimp only at hi
        rw [hi]
      have hs := (sortedListEquiv L).injective hu_eq
      exact Subtype.ext (Nat.Partition.ext (congrArg Subtype.val hs))
    · intro g
      let v := (decVecEquivGapVec L (m - t)).symm ⟨g.1, g.2.2⟩
      have hv_step : ∀ i : Fin L, (hi : i.1 + 1 < L) →
          v.1 i - v.1 ⟨i.1 + 1, hi⟩ = g.1 i := by
        intro i hi
        have hinv := congrFun (congrArg Subtype.val
          ((decVecEquivGapVec L (m - t)).right_inv ⟨g.1, g.2.2⟩)) i
        simpa [decVecEquivGapVec, v, dite_eq_left hi] using hinv
      have hv_last : ∀ i : Fin L, (hi : ¬ i.1 + 1 < L) → v.1 i = g.1 i := by
        intro i hi
        have hinv := congrFun (congrArg Subtype.val
          ((decVecEquivGapVec L (m - t)).right_inv ⟨g.1, g.2.2⟩)) i
        simpa [decVecEquivGapVec, v, dite_eq_right hi] using hinv
      let u : Fin L → ℕ := fun i => if i.1 < r then 2 * v.1 i else 2 * v.1 i + 1
      have hu_dec : ∀ i : Fin L, (hi : i.1 + 1 < L) → u ⟨i.1 + 1, hi⟩ ≤ u i := by
        intro i hi
        dsimp only [u]
        split_ifs with h1 h0
        · have := v.2.1 i hi; omega
        · omega
        · have hge := g.2.1 i
          have hmg : minGap L t i = 1 := by unfold minGap; rw [ite_eq_left (by omega)]
          have hst := hv_step i hi
          omega
        · have hge := g.2.1 i
          have hmg : minGap L t i = 1 := by unfold minGap; rw [ite_eq_left (by omega)]
          have hst := hv_step i hi
          omega
      have hv_pos : ∀ i : Fin L, 1 ≤ v.1 i := by
        intro i
        have hanti := antitone_of_step v.2.1
        have hle : v.1 ⟨L - 1, by omega⟩ ≤ v.1 i := hanti (show i.1 ≤ L - 1 by omega)
        have hlast := hv_last ⟨L - 1, by omega⟩ (by dsimp; omega)
        have hge := g.2.1 ⟨L - 1, by omega⟩
        have hmg : minGap L t ⟨L - 1, by omega⟩ = 1 := by
          unfold minGap; rw [ite_eq_left (by dsimp; omega)]
        omega
      have hu_ge2 : ∀ i : Fin L, 2 ≤ u i := by
        intro i
        have := hv_pos i
        dsimp only [u]
        split_ifs <;> omega
      have hu_even_iff : ∀ i : Fin L, Even (u i) ↔ i.1 < r := by
        intro i
        dsimp only [u]
        split_ifs with hi
        · exact ⟨fun _ => hi, fun _ => even_two_mul _⟩
        · exact ⟨fun h => absurd h (Nat.not_even_iff_odd.mpr ⟨v.1 i, rfl⟩), fun h => absurd h hi⟩
      have hu_odd_iff : ∀ i : Fin L, Odd (u i) ↔ ¬ i.1 < r := by
        intro i
        rw [← Nat.not_even_iff_odd, hu_even_iff]
      let s := (sortedListEquiv L).symm ⟨u, hu_dec⟩
      have hs_eq : s.1 = (List.ofFn u : Multiset ℕ) := rfl
      have hsum_s : s.1.sum = 2 * m := by
        rw [hs_eq, Multiset.sum_coe, List.sum_ofFn]
        have h1 : ∑ i : Fin L, u i =
            (∑ i : Fin L, 2 * v.1 i) + ∑ i : Fin L, (if i.1 < r then 0 else 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [u]
          split_ifs <;> omega
        have h2 : (∑ i : Fin L, (if i.1 < r then 0 else 1)) = 2 * t := by
          have : (∑ i : Fin L, (if i.1 < r then 0 else 1)) =
              (Finset.univ.filter fun i : Fin L => ¬ i.1 < r).card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> rfl
          rw [this, card_filter_ge_fin hrL]
          omega
        rw [h1, ← Finset.mul_sum, v.2.2, h2]
        omega
      let p : Nat.Partition (2 * m) :=
        { parts := s.1
          parts_pos := by
            intro x hx
            rw [hs_eq] at hx
            rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hx) with ⟨i, rfl⟩
            have := hu_ge2 i
            omega
          parts_sum := hsum_s }
      have hpO_card : (partsOfParity .odd p).card = 2 * t := by
        unfold partsOfParity
        have hc := card_filter_ofFn u (fun k => Parity.odd.matches k)
        change ((List.ofFn u : Multiset ℕ).filter (fun k => Parity.odd.matches k)).card = 2 * t
        rw [hc]
        have hfilt : (Finset.univ.filter fun i : Fin L => Parity.odd.matches (u i)) =
            Finset.univ.filter fun i : Fin L => ¬ i.1 < r := by
          ext i
          simp [hu_odd_iff]
        rw [hfilt, card_filter_ge_fin hrL]
        omega
      have hp_mem : p ∈ S := by
        rw [Finset.mem_filter]
        refine ⟨?_, s.2, hpO_card⟩
        simp only [Q_od_eu, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          separatedPred, Parity.flip_odd, satisfiesMult_unrestricted, satisfiesMult_distinct,
          forall_const, reduceCtorEq, false_and, not_false_eq_true, ne_eq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · unfold partsOfParity
          change ((List.ofFn u : Multiset ℕ).filter (fun k => Parity.odd.matches k)).Nodup
          rw [ofFn_filter_eq_map, Multiset.nodup_map_iff_inj_on (Finset.nodup _)]
          intro i hi j hj heq
          have hi_mem : i ∈ Finset.univ.filter fun a : Fin L => Parity.odd.matches (u a) := hi
          have hj_mem : j ∈ Finset.univ.filter fun a : Fin L => Parity.odd.matches (u a) := hj
          have hi' : ¬ i.1 < r := (hu_odd_iff i).mp (Finset.mem_filter.mp hi_mem).2
          have hj' : ¬ j.1 < r := (hu_odd_iff j).mp (Finset.mem_filter.mp hj_mem).2
          have hstep_v : ∀ a : Fin L, r ≤ a.1 → (ha : a.1 + 1 < L) → v.1 ⟨a.1 + 1, ha⟩ < v.1 a := by
            intro a har ha
            have hst := hv_step a ha
            have hge := g.2.1 a
            have hmg : minGap L t a = 1 := by unfold minGap; rw [ite_eq_left (by omega)]
            omega
          have hstrict_tail : ∀ d (a : ℕ) (har : r ≤ a) (had : a + (d + 1) < L),
              v.1 ⟨a + (d + 1), had⟩ < v.1 ⟨a, by omega⟩ := by
            intro d
            induction d with
            | zero => intro a har had; exact hstep_v ⟨a, by omega⟩ har had
            | succ d ih =>
              intro a har had
              exact (hstep_v ⟨a + (d + 1), by omega⟩ (by dsimp; omega) had).trans
                (ih a har (by omega))
          by_contra hne
          have hne_val : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · have hlt_v := hstrict_tail (j.1 - i.1 - 1) i.1 (by omega) (by omega)
            have h1 : (⟨i.1 + (j.1 - i.1 - 1 + 1), by omega⟩ : Fin L) = j :=
              Fin.ext (by dsimp; omega)
            have h2 : (⟨i.1, i.2⟩ : Fin L) = i := Fin.ext rfl
            rw [h1, h2] at hlt_v
            dsimp only [u] at heq
            rw [ite_eq_right hi', ite_eq_right hj'] at heq
            omega
          · have hlt_v := hstrict_tail (i.1 - j.1 - 1) j.1 (by omega) (by omega)
            have h1 : (⟨j.1 + (i.1 - j.1 - 1 + 1), by omega⟩ : Fin L) = i :=
              Fin.ext (by dsimp; omega)
            have h2 : (⟨j.1, j.2⟩ : Fin L) = j := Fin.ext rfl
            rw [h1, h2] at hlt_v
            dsimp only [u] at heq
            rw [ite_eq_right hi', ite_eq_right hj'] at heq
            omega
        · intro x hx y hy
          rcases mem_partsOfParity.mp hx with ⟨hxp, hxe⟩
          rcases mem_partsOfParity.mp hy with ⟨hyp, hyo⟩
          rw [show p.parts = (List.ofFn u : Multiset ℕ) from rfl] at hxp hyp
          rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hxp) with ⟨i, rfl⟩
          rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hyp) with ⟨j, rfl⟩
          have hi : i.1 < r := (hu_even_iff i).mp hxe
          have hj : ¬ j.1 < r := (hu_odd_iff j).mp hyo
          have hanti := antitone_of_step v.2.1
          have h1 : v.1 ⟨r - 1, by omega⟩ ≤ v.1 i := hanti (show i.1 ≤ r - 1 by omega)
          have h2 : v.1 j ≤ v.1 ⟨r, by omega⟩ := hanti (show r ≤ j.1 by omega)
          have hst := hv_step ⟨r - 1, by omega⟩ (by dsimp; omega)
          have hge := g.2.1 ⟨r - 1, by omega⟩
          have hmg : minGap L t ⟨r - 1, by omega⟩ = 1 := by
            unfold minGap; rw [ite_eq_left (by dsimp; omega)]
          have hidx : (⟨r - 1 + 1, by omega⟩ : Fin L) = ⟨r, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx] at hst
          dsimp only [u]
          rw [ite_eq_left hi, ite_eq_right hj]
          omega
        · intro h1
          change 1 ∈ (List.ofFn u : Multiset ℕ) at h1
          rcases List.mem_ofFn.mp (Multiset.mem_coe.mp h1) with ⟨i, hi⟩
          have := hu_ge2 i
          omega
        · intro h0
          rw [h0, Multiset.card_zero] at hpO_card
          omega
      refine ⟨⟨p, hp_mem⟩, ?_⟩
      apply Subtype.ext
      dsimp only [toGap]
      have hu_sorted :
          (sortedListEquiv L ⟨p.parts, (Finset.mem_filter.mp hp_mem).2.1⟩).1 = u := by
        have h1 : (⟨p.parts, (Finset.mem_filter.mp hp_mem).2.1⟩ :
            {s : Multiset ℕ // s.card = L}) = (sortedListEquiv L).symm ⟨u, hu_dec⟩ :=
          Subtype.ext rfl
        rw [h1]
        exact congrArg Subtype.val ((sortedListEquiv L).right_inv ⟨u, hu_dec⟩)
      have hdiv : (fun i : Fin L =>
          (sortedListEquiv L ⟨p.parts, (Finset.mem_filter.mp hp_mem).2.1⟩).1 i / 2) = v.1 := by
        funext i
        rw [hu_sorted]
        dsimp only [u]
        split_ifs <;> omega
      have hsub :
          (⟨fun i => (sortedListEquiv L ⟨p.parts, (Finset.mem_filter.mp hp_mem).2.1⟩).1 i / 2,
            ⟨(hextract p hp_mem).2.2.2.1, by dsimp only; have := (hextract p hp_mem).2.2.1; omega⟩⟩ :
            {w : Fin L → ℕ // (∀ i : Fin L, (hi : i.1 + 1 < L) → w ⟨i.1 + 1, hi⟩ ≤ w i) ∧
              (∑ i : Fin L, w i) = m - t}) = v :=
        Subtype.ext hdiv
      rw [hsub]
      exact congrArg Subtype.val ((decVecEquivGapVec L (m - t)).right_inv ⟨g.1, g.2.2⟩)
  · rw [ite_eq_right hEm]
    suffices hS0 : S = ∅ by rw [hS0, Finset.card_empty]
    ext p
    simp only [Finset.notMem_empty, iff_false]
    intro hp
    have h := hextract p hp
    set u := (sortedListEquiv L ⟨p.parts, (Finset.mem_filter.mp hp).2.1⟩).1
    have ht_le : t ≤ m := by omega
    have hsum_v : ∑ i : Fin L, u i / 2 = m - t := by omega
    let g := decVecEquivGapVec L (m - t) ⟨fun i => u i / 2, ⟨h.2.2.2.1, hsum_v⟩⟩
    have hle : (∑ j : Fin L, (j.1 + 1) * minGap L t j) ≤ ∑ j : Fin L, (j.1 + 1) * g.1 j :=
      Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (h.2.2.2.2 j)
    rw [g.2] at hle
    omega

/-- Unified conjugate decomposition of `q_od_eu .andrews (2 * m)` in terms of `shiftE`. -/
private theorem q_od_eu_andrews_even_eq_sum_shiftE (m : ℕ) :
    q_od_eu .andrews (2 * m) =
      ∑ L ∈ Finset.Icc 2 m, ∑ t ∈ Finset.Icc 1 (L / 2),
        if shiftE L t ≤ m then boundedPartCount L (m - shiftE L t) else 0 := by
  unfold q_od_eu
  have hodd_even : ∀ p ∈ Q_od_eu .andrews (2 * m),
      Even (partsOfParity .odd p).card ∧ 2 ≤ (partsOfParity .odd p).card := by
    intro p hp
    have props := q_od_eu_vec_props hp
    have hOodd : ∀ x ∈ partsOfParity .odd p, Odd x := fun x hx => (mem_partsOfParity.mp hx).2
    have hEeven : ∀ x ∈ partsOfParity .even p, Even x := fun x hx => (mem_partsOfParity.mp hx).2
    have hsumE : Even (partsOfParity .even p).sum := even_sum_of_all_even _ hEeven
    have hsumTot := partsOfParity_sum_add_flip .even p
    rw [Parity.flip_even] at hsumTot
    have hsumO : Even (partsOfParity .odd p).sum := by
      rcases hsumE with ⟨e, he⟩
      exact ⟨m - e, by omega⟩
    have hevC : Even (partsOfParity .odd p).card :=
      (even_sum_iff_even_card_of_all_odd _ hOodd).mp hsumO
    have hpos : 0 < (partsOfParity .odd p).card := props.2.2.2.2.2.2
    rcases hevC with ⟨c, hc⟩
    exact ⟨⟨c, hc⟩, by omega⟩
  have hmapsL : ∀ p ∈ Q_od_eu .andrews (2 * m), p.parts.card ∈ Finset.Icc 2 m := by
    intro p hp
    have hO := hodd_even p hp
    have hcard_le : (partsOfParity .odd p).card ≤ p.parts.card := by
      have h := congrArg Multiset.card (partsOfParity_add_flip .odd p)
      rw [Multiset.card_add] at h
      omega
    have hno1 : 1 ∉ p.parts := by
      simp only [Q_od_eu, separatedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        separatedPred, forall_const] at hp
      exact hp.2.2.2.1
    have hge2 : ∀ x ∈ p.parts, 2 ≤ x := by
      intro x hx
      have hpos := p.parts_pos hx
      have hne1 : x ≠ 1 := fun h => hno1 (h ▸ hx)
      omega
    have hsum_ge := Multiset.card_nsmul_le_sum (s := p.parts) (a := 2) hge2
    rw [smul_eq_mul, p.parts_sum] at hsum_ge
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise hmapsL]
  refine Finset.sum_congr rfl fun L hL => ?_
  have hmapsT : ∀ p ∈ (Q_od_eu .andrews (2 * m)).filter (fun p => p.parts.card = L),
      (partsOfParity .odd p).card / 2 ∈ Finset.Icc 1 (L / 2) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpQ, hpL⟩
    have hO := hodd_even p hpQ
    have hcard_le : (partsOfParity .odd p).card ≤ L := by
      have h := congrArg Multiset.card (partsOfParity_add_flip .odd p)
      rw [Multiset.card_add, hpL] at h
      omega
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.div_le_div_right hcard_le⟩
  rw [Finset.card_eq_sum_card_fiberwise hmapsT]
  refine Finset.sum_congr rfl fun t ht => ?_
  rcases Finset.mem_Icc.mp ht with ⟨ht1, htL⟩
  have h2t : 2 * t ≤ L := by omega
  have hfilt :
      ((Q_od_eu .andrews (2 * m)).filter (fun p => p.parts.card = L)).filter
        (fun p => (partsOfParity .odd p).card / 2 = t) =
      (Q_od_eu .andrews (2 * m)).filter
        (fun p => p.parts.card = L ∧ (partsOfParity .odd p).card = 2 * t) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpQ, hpL⟩, hdiv⟩
      rcases (hodd_even p hpQ).1 with ⟨c, hc⟩
      exact ⟨hpQ, hpL, by omega⟩
    · rintro ⟨hpQ, hpL, hcard⟩
      exact ⟨⟨hpQ, hpL⟩, by omega⟩
  rw [hfilt]
  exact card_fiber_L_t m L t ht1 h2t

/-- Exact conjugate decomposition of `q_od_eu .andrews (2 * m)` into bounded partition counts. -/
theorem q_od_eu_andrews_even_eq_sum_bounded (m : ℕ) :
    q_od_eu .andrews (2 * m) =
      ∑ L ∈ Finset.Icc 2 m,
        ((if Even L ∧ 2 * (L / 2) * (L / 2) + 2 * (L / 2) ≤ m then
            boundedPartCount L (m - (2 * (L / 2) * (L / 2) + 2 * (L / 2))) else 0) +
         ∑ t ∈ Finset.Icc 1 ((L - 1) / 2),
           let E := (2 * t + 1) * L - 2 * t * t
           if E ≤ m then boundedPartCount L (m - E) else 0) := by
  rw [q_od_eu_andrews_even_eq_sum_shiftE m]
  refine Finset.sum_congr rfl fun L hL => ?_
  have hL2 : 2 ≤ L := (Finset.mem_Icc.mp hL).1
  by_cases hEv : Even L
  · rcases hEv with ⟨k, rfl⟩
    have hk : 1 ≤ k := by omega
    have hdiv1 : (k + k) / 2 = k := by omega
    have hdiv2 : (k + k - 1) / 2 = k - 1 := by omega
    have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k ∉ Finset.Icc 1 (k - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hdiv1, hdiv2, hIcc, Finset.sum_insert hnot]
    congr 1
    · have hev : Even (k + k) := ⟨k, rfl⟩
      have hsh : shiftE (k + k) k = 2 * k * k + 2 * k := by
        unfold shiftE
        rw [ite_eq_left (by omega)]
      rw [hsh]
      simp [hev]
    · refine Finset.sum_congr rfl fun t ht => ?_
      have htk : t ≤ k - 1 := (Finset.mem_Icc.mp ht).2
      have hsh : shiftE (k + k) t = (2 * t + 1) * (k + k) - 2 * t * t := by
        unfold shiftE
        rw [ite_eq_right (by omega)]
      rw [hsh]
  · have hodd : Odd L := Nat.not_even_iff_odd.mp hEv
    rcases hodd with ⟨k, rfl⟩
    have hdiv : (2 * k + 1 - 1) / 2 = (2 * k + 1) / 2 := by omega
    rw [ite_eq_right (by intro h; exact hEv h.1), zero_add, hdiv]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hsh : shiftE (2 * k + 1) t = (2 * t + 1) * (2 * k + 1) - 2 * t * t := by
      unfold shiftE
      rw [ite_eq_right (by omega)]
    rw [hsh]

/-! ### Section 3: Tail Domination (`L ≥ 9 → M = L + 3`) -/

/-- Explicit closed-form injection `(t, copy) ↦ (a, b, c)` for `t ≥ 1`, `copy : Fin 4`
with `c ≥ 1` and `a * (L + 1) + b * (L + 2) + c * (L + 3) ≤ shiftE L t` for all `L ≥ 9`. -/
private def tripleOf (t : ℕ) (copy : Fin 4) : ℕ × ℕ × ℕ :=
  match t, copy.1 with
  | 1, 0 => (0, 0, 1)
  | 1, 1 => (1, 0, 1)
  | 1, 2 => (0, 1, 1)
  | 1, 3 => (0, 0, 2)
  | 2, 0 => (2, 0, 1)
  | 2, 1 => (1, 1, 1)
  | 2, 2 => (0, 2, 1)
  | 2, 3 => (1, 0, 2)
  | 3, 0 => (0, 1, 2)
  | 3, 1 => (0, 0, 3)
  | 3, 2 => (2, 0, 2)
  | 3, 3 => (1, 1, 2)
  | t, c => (t - 1 - c, c, 1)

private theorem tripleOf_c_pos (t : ℕ) (c : Fin 4) : 1 ≤ (tripleOf t c).2.2 := by
  rcases c with ⟨c, hc⟩
  match t, c with
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => simp [tripleOf]
  | 0, _ => simp [tripleOf]
  | _ + 4, _ => simp [tripleOf]

private theorem tripleOf_ge_4 {t : ℕ} (ht : 4 ≤ t) (c : Fin 4) :
    tripleOf t c = (t - 1 - c.1, c.1, 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

private theorem tripleOf_small_not_ge_4 {t : ℕ} (ht1 : 1 ≤ t) (ht3 : t ≤ 3) (c : Fin 4) :
    ¬ ((tripleOf t c).2.2 = 1 ∧ 4 ≤ (tripleOf t c).1 + (tripleOf t c).2.1 + (tripleOf t c).2.2) := by
  rcases c with ⟨_ | _ | _ | _ | _, hc⟩ <;> try omega
  all_goals
    have : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases this with rfl | rfl | rfl <;> simp [tripleOf]

private theorem tripleOf_inj {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    {c₁ c₂ : Fin 4} (h : tripleOf t₁ c₁ = tripleOf t₂ c₂) :
    t₁ = t₂ ∧ c₁ = c₂ := by
  by_cases h41 : 4 ≤ t₁
  · have hEq1 := tripleOf_ge_4 h41 c₁
    have h42 : 4 ≤ t₂ := by
      by_contra hlt
      have hsmall := tripleOf_small_not_ge_4 ht₂ (by omega) c₂
      rw [← h, hEq1] at hsmall
      dsimp only at hsmall
      exact hsmall ⟨rfl, by omega⟩
    have hEq2 := tripleOf_ge_4 h42 c₂
    rw [hEq1, hEq2] at h
    have ha : t₁ - 1 - c₁.1 = t₂ - 1 - c₂.1 := congrArg Prod.fst h
    have hb : c₁.1 = c₂.1 := congrArg (fun x => x.2.1) h
    exact ⟨by omega, Fin.ext hb⟩
  · by_cases h42 : 4 ≤ t₂
    · exfalso
      have hEq2 := tripleOf_ge_4 h42 c₂
      have hsmall := tripleOf_small_not_ge_4 ht₁ (by omega) c₁
      rw [h, hEq2] at hsmall
      dsimp only at hsmall
      exact hsmall ⟨rfl, by omega⟩
    · have ht1 : t₁ = 1 ∨ t₁ = 2 ∨ t₁ = 3 := by omega
      have ht2 : t₂ = 1 ∨ t₂ = 2 ∨ t₂ = 3 := by omega
      rcases c₁ with ⟨_ | _ | _ | _ | _, hc₁⟩ <;> try omega
      all_goals rcases c₂ with ⟨_ | _ | _ | _ | _, hc₂⟩ <;> try omega
      all_goals rcases ht1 with rfl | rfl | rfl <;> rcases ht2 with rfl | rfl | rfl
      all_goals simp [tripleOf] at h ⊢

private theorem shiftE_ge_mul {L t : ℕ} (h2t : 2 * t ≤ L) :
    (t + 1) * L ≤ shiftE L t := by
  unfold shiftE
  by_cases hEq : 2 * t = L
  · rw [ite_eq_left hEq]
    have : (t + 1) * L = 2 * t * t + 2 * t := by
      rw [← hEq]
      ring
    omega
  · rw [ite_eq_right hEq]
    have hmul : 2 * t * t ≤ t * L := by
      have h1 := Nat.mul_le_mul_left t h2t
      have h2 : 2 * t * t = t * (2 * t) := by ring
      omega
    have hring : (t + 1) * L + t * L = (2 * t + 1) * L := by ring
    omega

private theorem tripleOf_weight_le {L t : ℕ} (hL : 9 ≤ L) (ht : 1 ≤ t) (h2t : 2 * t ≤ L)
    (c : Fin 4) :
    (tripleOf t c).1 * (L + 1) + (tripleOf t c).2.1 * (L + 2) + (tripleOf t c).2.2 * (L + 3) ≤
      shiftE L t := by
  by_cases h4 : 4 ≤ t
  · rw [tripleOf_ge_4 h4 c]
    dsimp only
    have hshift := shiftE_ge_mul h2t
    have hc3 : c.1 ≤ 3 := by omega
    have hsum_abc : (t - 1 - c.1) + c.1 + 1 = t := by omega
    have hwt :
        (t - 1 - c.1) * (L + 1) + c.1 * (L + 2) + 1 * (L + 3) = t * L + t + c.1 + 2 := by
      have h1 : (t - 1 - c.1) * (L + 1) + c.1 * (L + 1) + 1 * (L + 1) = t * (L + 1) := by
        rw [← add_mul, ← add_mul, hsum_abc]
      have h2 : c.1 * (L + 2) = c.1 * (L + 1) + c.1 := by ring
      have h3 : 1 * (L + 3) = 1 * (L + 1) + 2 := by ring
      have h4' : t * (L + 1) = t * L + t := by ring
      omega
    rw [hwt]
    have hring : (t + 1) * L = t * L + L := by ring
    omega
  · have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases ht_cases with rfl | rfl | rfl
    · have hsh : shiftE L 1 = 3 * L - 2 := by unfold shiftE; rw [ite_eq_right (by omega)]
      rw [hsh]
      rcases c with ⟨_ | _ | _ | _ | _, hc⟩ <;> simp only [tripleOf] <;> omega
    · have hsh : shiftE L 2 = 5 * L - 8 := by unfold shiftE; rw [ite_eq_right (by omega)]
      rw [hsh]
      rcases c with ⟨_ | _ | _ | _ | _, hc⟩ <;> simp only [tripleOf] <;> omega
    · have hsh : shiftE L 3 = 7 * L - 18 := by unfold shiftE; rw [ite_eq_right (by omega)]
      rw [hsh]
      rcases c with ⟨_ | _ | _ | _ | _, hc⟩ <;> simp only [tripleOf] <;> omega

private theorem tail_term_le {L m : ℕ} (hL : 9 ≤ L) :
    4 * (∑ t ∈ Finset.Icc 1 (L / 2),
          if shiftE L t ≤ m then boundedPartCount L (m - shiftE L t) else 0) ≤
      if L + 3 ≤ m then boundedPartCount (L + 3) (m - (L + 3)) else 0 := by
  have hprod :
      4 * (∑ t ∈ Finset.Icc 1 (L / 2),
            if shiftE L t ≤ m then boundedPartCount L (m - shiftE L t) else 0) =
      ∑ x ∈ Finset.Icc 1 (L / 2) ×ˢ (Finset.univ : Finset (Fin 4)),
        if shiftE L x.1 ≤ m then boundedPartCount L (m - shiftE L x.1) else 0 := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [Finset.sum_const, smul_eq_mul]
  rw [hprod]
  refine sum_bounded_le_shifted_3 (by omega : 1 ≤ L)
    (Finset.Icc 1 (L / 2) ×ˢ (Finset.univ : Finset (Fin 4)))
    (fun x => shiftE L x.1) (fun x => tripleOf x.1 x.2) ?inj ?hc ?hle
  · intro x₁ hx₁ x₂ hx₂ hEq
    have ht1 : 1 ≤ x₁.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hx₁).1).1
    have ht2 : 1 ≤ x₂.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hx₂).1).1
    have ⟨ht, hc⟩ := tripleOf_inj ht1 ht2 hEq
    exact Prod.ext ht hc
  · intro x _
    exact tripleOf_c_pos x.1 x.2
  · intro x hx
    rcases Finset.mem_Icc.mp (Finset.mem_product.mp hx).1 with ⟨ht1, ht2⟩
    exact tripleOf_weight_le hL ht1 (by omega) x.2

private theorem sum_tail_le (m : ℕ) :
    4 * (∑ L ∈ Finset.Icc 9 m, ∑ t ∈ Finset.Icc 1 (L / 2),
          if shiftE L t ≤ m then boundedPartCount L (m - shiftE L t) else 0) ≤
      ∑ M ∈ Finset.Icc 12 m, boundedPartCount M (m - M) := by
  rw [Finset.mul_sum]
  calc
    ∑ L ∈ Finset.Icc 9 m,
        4 * (∑ t ∈ Finset.Icc 1 (L / 2),
          if shiftE L t ≤ m then boundedPartCount L (m - shiftE L t) else 0)
        ≤ ∑ L ∈ Finset.Icc 9 m,
            if L + 3 ≤ m then boundedPartCount (L + 3) (m - (L + 3)) else 0 :=
          Finset.sum_le_sum fun L hL => tail_term_le (Finset.mem_Icc.mp hL).1
    _ = ∑ M ∈ Finset.Icc 12 m, boundedPartCount M (m - M) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun L _ => L + 3) ?hi ?inj ?surj ?eq
          · intro L hL
            rcases Finset.mem_filter.mp hL with ⟨hLIcc, hL3⟩
            have hL9 := (Finset.mem_Icc.mp hLIcc).1
            exact Finset.mem_Icc.mpr ⟨by omega, hL3⟩
          · intro L₁ _ L₂ _ h; omega
          · intro M hM
            rcases Finset.mem_Icc.mp hM with ⟨h12, hMm⟩
            refine ⟨M - 3, ?_, by omega⟩
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl

/-! ### Section 4: Head Inequality (`L ≤ 8` vs `boundedPartCount 11 m`) -/

private def headSum (m : ℕ) : ℕ :=
  ∑ L ∈ Finset.Icc 2 8, ∑ t ∈ Finset.Icc 1 (L / 2),
    if shiftE L t ≤ m then boundedPartCount L (m - shiftE L t) else 0

private theorem headSum_eq_explicit (m : ℕ) :
    headSum m =
      (if 4 ≤ m then boundedPartCount 2 (m - 4) else 0) +
      (if 7 ≤ m then boundedPartCount 3 (m - 7) else 0) +
      (if 10 ≤ m then boundedPartCount 4 (m - 10) else 0) +
      (if 12 ≤ m then boundedPartCount 4 (m - 12) else 0) +
      (if 13 ≤ m then boundedPartCount 5 (m - 13) else 0) +
      (if 17 ≤ m then boundedPartCount 5 (m - 17) else 0) +
      (if 16 ≤ m then boundedPartCount 6 (m - 16) else 0) +
      (if 22 ≤ m then boundedPartCount 6 (m - 22) else 0) +
      (if 24 ≤ m then boundedPartCount 6 (m - 24) else 0) +
      (if 19 ≤ m then boundedPartCount 7 (m - 19) else 0) +
      (if 27 ≤ m then boundedPartCount 7 (m - 27) else 0) +
      (if 31 ≤ m then boundedPartCount 7 (m - 31) else 0) +
      (if 22 ≤ m then boundedPartCount 8 (m - 22) else 0) +
      (if 32 ≤ m then boundedPartCount 8 (m - 32) else 0) +
      (if 38 ≤ m then boundedPartCount 8 (m - 38) else 0) +
      (if 40 ≤ m then boundedPartCount 8 (m - 40) else 0) := by
  have hIcc28 : Finset.Icc 2 8 = {2, 3, 4, 5, 6, 7, 8} := by decide
  have hIcc11 : Finset.Icc 1 1 = {1} := by decide
  have hIcc12 : Finset.Icc 1 2 = {1, 2} := by decide
  have hIcc13 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hIcc14 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  unfold headSum
  rw [hIcc28]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.reduceDiv,
    hIcc11, hIcc12, hIcc13, hIcc14, shiftE, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub,
    ↓reduceIte, add_assoc]

/-! #### Part 4a: Telescoping Polynomial Bound for `m ≥ 299` -/

private theorem headSum_le_two_bucket {m : ℕ} (hm : 22 ≤ m) :
    headSum m ≤ 12 * boundedPartCount 7 m + 4 * boundedPartCount 8 (m - 22) := by
  rw [headSum_eq_explicit m]
  have hterm7 : ∀ (L E : ℕ), 1 ≤ L → L ≤ 7 →
      (if E ≤ m then boundedPartCount L (m - E) else 0) ≤ boundedPartCount 7 m := by
    intro L E hL1 hL7
    split_ifs with hEm
    · exact (boundedPartCount_mono_K hL7 (m - E)).trans
        (boundedPartCount_mono_n (by omega) (Nat.sub_le m E))
    · exact Nat.zero_le _
  have hterm8 : ∀ (E : ℕ), 22 ≤ E →
      (if E ≤ m then boundedPartCount 8 (m - E) else 0) ≤ boundedPartCount 8 (m - 22) := by
    intro E hE
    split_ifs with hEm
    · exact boundedPartCount_mono_n (by omega) (by omega)
    · exact Nat.zero_le _
  have h1 := hterm7 2 4 (by omega) (by omega)
  have h2 := hterm7 3 7 (by omega) (by omega)
  have h3 := hterm7 4 10 (by omega) (by omega)
  have h4 := hterm7 4 12 (by omega) (by omega)
  have h5 := hterm7 5 13 (by omega) (by omega)
  have h6 := hterm7 5 17 (by omega) (by omega)
  have h7 := hterm7 6 16 (by omega) (by omega)
  have h8 := hterm7 6 22 (by omega) (by omega)
  have h9 := hterm7 6 24 (by omega) (by omega)
  have h10 := hterm7 7 19 (by omega) (by omega)
  have h11 := hterm7 7 27 (by omega) (by omega)
  have h12 := hterm7 7 31 (by omega) (by omega)
  have h13 := hterm8 22 (by omega)
  have h14 := hterm8 32 (by omega)
  have h15 := hterm8 38 (by omega)
  have h16 := hterm8 40 (by omega)
  omega

private theorem poly_bound_ge_299 {m : ℕ} (hm : 299 ≤ m) :
    144850083840000 + 1916006400 * (m + 28) ^ 6 + 11404800 * (m + 14) ^ 7 ≤ m ^ 10 := by
  have h299_pos : 0 < 299 ^ 7 := by decide
  refine Nat.le_of_mul_le_mul_left ?_ h299_pos
  have hp7 : 299 ^ 7 ≤ m ^ 7 := Nat.pow_le_pow_left hm 7
  have hp3 : 299 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hm 3
  have hA : 299 ^ 7 * 144850083840000 ≤ 144850083840000 * m ^ 7 := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left 144850083840000 hp7
  have hB : 299 ^ 7 * (1916006400 * (m + 28) ^ 6) ≤ (1916006400 * 327 ^ 6) * m ^ 7 := by
    have hlin : 299 * (m + 28) ≤ 327 * m := by omega
    have hpow : (299 * (m + 28)) ^ 6 ≤ (327 * m) ^ 6 := Nat.pow_le_pow_left hlin 6
    have hmul : 299 * (299 * (m + 28)) ^ 6 ≤ m * (327 * m) ^ 6 := Nat.mul_le_mul hm hpow
    have h1 : 299 ^ 7 * (m + 28) ^ 6 = 299 * (299 * (m + 28)) ^ 6 := by ring
    have h2 : 327 ^ 6 * m ^ 7 = m * (327 * m) ^ 6 := by ring
    have h3 : 299 ^ 7 * (m + 28) ^ 6 ≤ 327 ^ 6 * m ^ 7 := by rw [h1, h2]; exact hmul
    calc
      299 ^ 7 * (1916006400 * (m + 28) ^ 6)
          = 1916006400 * (299 ^ 7 * (m + 28) ^ 6) := by ring
      _ ≤ 1916006400 * (327 ^ 6 * m ^ 7) := Nat.mul_le_mul_left 1916006400 h3
      _ = (1916006400 * 327 ^ 6) * m ^ 7 := by ring
  have hC : 299 ^ 7 * (11404800 * (m + 14) ^ 7) ≤ (11404800 * 313 ^ 7) * m ^ 7 := by
    have hlin : 299 * (m + 14) ≤ 313 * m := by omega
    have hpow : (299 * (m + 14)) ^ 7 ≤ (313 * m) ^ 7 := Nat.pow_le_pow_left hlin 7
    have h1 : 299 ^ 7 * (m + 14) ^ 7 = (299 * (m + 14)) ^ 7 := by ring
    have h2 : 313 ^ 7 * m ^ 7 = (313 * m) ^ 7 := by ring
    have h3 : 299 ^ 7 * (m + 14) ^ 7 ≤ 313 ^ 7 * m ^ 7 := by rw [h1, h2]; exact hpow
    calc
      299 ^ 7 * (11404800 * (m + 14) ^ 7)
          = 11404800 * (299 ^ 7 * (m + 14) ^ 7) := by ring
      _ ≤ 11404800 * (313 ^ 7 * m ^ 7) := Nat.mul_le_mul_left 11404800 h3
      _ = (11404800 * 313 ^ 7) * m ^ 7 := by ring
  have hconst :
      144850083840000 + 1916006400 * 327 ^ 6 + 11404800 * 313 ^ 7 ≤ 299 ^ 10 := by decide
  calc
    299 ^ 7 * (144850083840000 + 1916006400 * (m + 28) ^ 6 + 11404800 * (m + 14) ^ 7)
        = 299 ^ 7 * 144850083840000 + 299 ^ 7 * (1916006400 * (m + 28) ^ 6) +
          299 ^ 7 * (11404800 * (m + 14) ^ 7) := by ring
    _ ≤ 144850083840000 * m ^ 7 + (1916006400 * 327 ^ 6) * m ^ 7 +
          (11404800 * 313 ^ 7) * m ^ 7 := by omega
    _ = (144850083840000 + 1916006400 * 327 ^ 6 + 11404800 * 313 ^ 7) * m ^ 7 := by ring
    _ ≤ 299 ^ 10 * m ^ 7 := Nat.mul_le_mul_right (m ^ 7) hconst
    _ = 299 ^ 7 * (299 ^ 3 * m ^ 7) := by ring
    _ ≤ 299 ^ 7 * (m ^ 3 * m ^ 7) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp3)
    _ = 299 ^ 7 * m ^ 10 := by ring

private theorem head_ineq_large {m : ℕ} (hm : 299 ≤ m) :
    1 + 4 * headSum m ≤ boundedPartCount 11 m := by
  have hD11_pos : 0 < 144850083840000 := by decide
  refine Nat.le_of_mul_le_mul_left ?_ hD11_pos
  have hlb := boundedPartCount_telescoping_lb (K := 11) (by omega) m
  have hub7 := boundedPartCount_telescoping_ub (K := 7) (by omega) m
  have hub8 := boundedPartCount_telescoping_ub (K := 8) (by omega) (m - 22)
  have hD11 : (11 - 1).factorial * (11 : ℕ).factorial = 144850083840000 := by decide
  have hD7 : (7 - 1).factorial * (7 : ℕ).factorial = 3628800 := by decide
  have hD8 : (8 - 1).factorial * (8 : ℕ).factorial = 203212800 := by decide
  have hT7 : 7 * (7 + 1) / 2 = 28 := by decide
  have hT8 : 8 * (8 + 1) / 2 = 36 := by decide
  rw [hD11] at hlb
  rw [hD7, hT7] at hub7
  rw [hD8, hT8] at hub8
  have hm22 : m - 22 + 36 = m + 14 := by omega
  rw [hm22] at hub8
  change m ^ 10 ≤ 144850083840000 * boundedPartCount 11 m at hlb
  change 3628800 * boundedPartCount 7 m ≤ (m + 28) ^ 6 at hub7
  change 203212800 * boundedPartCount 8 (m - 22) ≤ (m + 14) ^ 7 at hub8
  have hhead := headSum_le_two_bucket (by omega : 22 ≤ m)
  have h1 : 1 + 4 * headSum m ≤ 1 + 48 * boundedPartCount 7 m + 16 * boundedPartCount 8 (m - 22) := by
    omega
  have hpoly := poly_bound_ge_299 hm
  calc
    144850083840000 * (1 + 4 * headSum m)
        ≤ 144850083840000 * (1 + 48 * boundedPartCount 7 m + 16 * boundedPartCount 8 (m - 22)) :=
          Nat.mul_le_mul_left _ h1
    _ = 144850083840000 + 1916006400 * (3628800 * boundedPartCount 7 m) +
          11404800 * (203212800 * boundedPartCount 8 (m - 22)) := by ring
    _ ≤ 144850083840000 + 1916006400 * (m + 28) ^ 6 + 11404800 * (m + 14) ^ 7 := by
          have h7' := Nat.mul_le_mul_left 1916006400 hub7
          have h8' := Nat.mul_le_mul_left 11404800 hub8
          omega
    _ ≤ m ^ 10 := hpoly
    _ ≤ 144850083840000 * boundedPartCount 11 m := hlb

/-! #### Part 4b: Fast `O(N)` Kernel-Reducible DP Verification for `1 ≤ m ≤ 298` -/

private theorem range'_succ_eq_append (s k : ℕ) :
    List.range' s (k + 1) = List.range' s k ++ [s + k] := by
  induction k generalizing s with
  | zero => simp [List.range']
  | succ k ih =>
    conv_lhs => rw [List.range'_succ]
    conv_rhs => rw [List.range'_succ]
    rw [List.cons_append]
    congr 1
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using ih (s + 1)

private theorem dpBoundedList_succ (K N : ℕ) :
    dpBoundedList (K + 1) N = dpAddPartList (K + 1) (dpBoundedList K N) := by
  unfold dpBoundedList dpPartsList
  rw [range'_succ_eq_append 1 K, List.foldl_append]
  have h1 : 1 + K = K + 1 := Nat.add_comm 1 K
  rw [h1]
  rfl

private theorem dpBoundedList_length (K N : ℕ) :
    (dpBoundedList K N).length = N + 1 := by
  unfold dpBoundedList
  refine dpPartsList_length List.nodup_range' (fun a ha => ?_) N
  rw [List.mem_range'] at ha
  omega

/-- Pointwise sum of two equal-length DP lists in `O(N)` kernel steps. -/
private def listAdd : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys => (x + y) :: listAdd xs ys
  | [], _ => []
  | _, [] => []

private theorem listAdd_length (xs ys : List ℕ) :
    (listAdd xs ys).length = min xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [listAdd]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listAdd]
    | cons y ys =>
      simp only [listAdd, List.length_cons, ih]
      omega

private theorem listAdd_getElem! (xs ys : List ℕ) (m : ℕ)
    (hx : m < xs.length) (hy : m < ys.length) :
    (listAdd xs ys)[m]! = xs[m]! + ys[m]! := by
  induction xs generalizing ys m with
  | nil => simp at hx
  | cons x xs ih =>
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      cases m with
      | zero => simp [listAdd]
      | succ m' =>
        simp only [listAdd, List.getElem!_cons_succ]
        exact ih ys m' (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

/-- Add a right-shifted DP list `xs` (offset `E`) into accumulator `acc` in `O(acc.length)` steps. -/
private def addShifted (E : ℕ) (xs acc : List ℕ) : List ℕ :=
  listAdd acc (List.replicate E 0 ++ xs)

private theorem addShifted_length (E : ℕ) (xs acc : List ℕ) (h : acc.length ≤ xs.length) :
    (addShifted E xs acc).length = acc.length := by
  unfold addShifted
  rw [listAdd_length, List.length_append, List.length_replicate]
  omega

private theorem addShifted_getElem! (E : ℕ) (xs acc : List ℕ) (m : ℕ)
    (hm : m < acc.length) (h : acc.length ≤ xs.length) :
    (addShifted E xs acc)[m]! = acc[m]! + if E ≤ m then xs[m - E]! else 0 := by
  unfold addShifted
  have hm2 : m < (List.replicate E 0 ++ xs).length := by
    rw [List.length_append, List.length_replicate]
    omega
  rw [listAdd_getElem! acc (List.replicate E 0 ++ xs) m hm hm2]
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
    rw [List.getElem_append_left hlt, List.getElem_replicate]

/-- Tail check `∀ m, 1 + 4 * hs[m]! ≤ bs[m]!` in `O(N)` kernel steps. -/
private def checkHeadTail : List ℕ → List ℕ → Bool
  | [], [] => true
  | h :: hs, b :: bs => decide (1 + 4 * h ≤ b) && checkHeadTail hs bs
  | _, _ => false

private theorem checkHeadTail_sound (hs bs : List ℕ) (h : checkHeadTail hs bs = true) :
    hs.length = bs.length ∧ ∀ m, m < hs.length → 1 + 4 * hs[m]! ≤ bs[m]! := by
  induction hs generalizing bs with
  | nil =>
    cases bs with
    | nil => simp
    | cons _ _ => simp [checkHeadTail] at h
  | cons x xs ih =>
    cases bs with
    | nil => simp [checkHeadTail] at h
    | cons y ys =>
      simp only [checkHeadTail, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨hxy, htail⟩
      rcases ih ys htail with ⟨hlen, hall⟩
      refine ⟨by simp [hlen], fun m hm => ?_⟩
      cases m with
      | zero => simpa using hxy
      | succ m' =>
        simp only [List.getElem!_cons_succ]
        exact hall m' (Nat.lt_of_succ_lt_succ hm)

/-- Check `1 + 4 * head[m]! ≤ b[m]!` for all `1 ≤ m ≤ N`, skipping `m = 0`. -/
private def checkHeadLists : List ℕ → List ℕ → Bool
  | _ :: hs, _ :: bs => checkHeadTail hs bs
  | _, _ => false

private theorem checkHeadLists_sound (hs bs : List ℕ) (h : checkHeadLists hs bs = true) :
    ∀ m, 1 ≤ m → m < hs.length → 1 + 4 * hs[m]! ≤ bs[m]! := by
  cases hs with
  | nil => simp [checkHeadLists] at h
  | cons x xs =>
    cases bs with
    | nil => simp [checkHeadLists] at h
    | cons y ys =>
      simp only [checkHeadLists] at h
      have ⟨_, hall⟩ := checkHeadTail_sound xs ys h
      intro m hm1 hm_lt
      cases m with
      | zero => omega
      | succ m' =>
        simp only [List.getElem!_cons_succ]
        exact hall m' (Nat.lt_of_succ_lt_succ hm_lt)

/-- Build `[headSum 0, ..., headSum N]` and `[boundedPartCount 11 0, ..., boundedPartCount 11 N]`
sharing the incremental DP tables `t1 .. t11`, then verify `1 + 4 * headSum m ≤ boundedPartCount 11 m`
for all `1 ≤ m ≤ N`. -/
private def buildHeadPair (N : ℕ) : List ℕ × List ℕ :=
  let t1 := dpBoundedList 1 N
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
  let acc :=
    z
    |> addShifted 4 t2
    |> addShifted 7 t3
    |> addShifted 10 t4
    |> addShifted 12 t4
    |> addShifted 13 t5
    |> addShifted 17 t5
    |> addShifted 16 t6
    |> addShifted 22 t6
    |> addShifted 24 t6
    |> addShifted 19 t7
    |> addShifted 27 t7
    |> addShifted 31 t7
    |> addShifted 22 t8
    |> addShifted 32 t8
    |> addShifted 38 t8
    |> addShifted 40 t8
  (acc, t11)

private def verifyHeadDP (N : ℕ) : Bool :=
  let p := buildHeadPair N
  checkHeadLists p.1 p.2

private theorem verifyHeadDP_298 : verifyHeadDP 298 = true := by
  decide +kernel

private theorem buildHeadPair_spec (N : ℕ) :
    (buildHeadPair N).1.length = N + 1 ∧
    (∀ m, m ≤ N → (buildHeadPair N).1[m]! = headSum m) ∧
    (∀ m, m ≤ N → (buildHeadPair N).2[m]! = boundedPartCount 11 m) := by
  have ht2 : dpAddPartList 2 (dpBoundedList 1 N) = dpBoundedList 2 N := (dpBoundedList_succ 1 N).symm
  have ht3 : dpAddPartList 3 (dpBoundedList 2 N) = dpBoundedList 3 N := (dpBoundedList_succ 2 N).symm
  have ht4 : dpAddPartList 4 (dpBoundedList 3 N) = dpBoundedList 4 N := (dpBoundedList_succ 3 N).symm
  have ht5 : dpAddPartList 5 (dpBoundedList 4 N) = dpBoundedList 5 N := (dpBoundedList_succ 4 N).symm
  have ht6 : dpAddPartList 6 (dpBoundedList 5 N) = dpBoundedList 6 N := (dpBoundedList_succ 5 N).symm
  have ht7 : dpAddPartList 7 (dpBoundedList 6 N) = dpBoundedList 7 N := (dpBoundedList_succ 6 N).symm
  have ht8 : dpAddPartList 8 (dpBoundedList 7 N) = dpBoundedList 8 N := (dpBoundedList_succ 7 N).symm
  have ht9 : dpAddPartList 9 (dpBoundedList 8 N) = dpBoundedList 9 N := (dpBoundedList_succ 8 N).symm
  have ht10 : dpAddPartList 10 (dpBoundedList 9 N) = dpBoundedList 10 N := (dpBoundedList_succ 9 N).symm
  have ht11 : dpAddPartList 11 (dpBoundedList 10 N) = dpBoundedList 11 N := (dpBoundedList_succ 10 N).symm
  have hlenK : ∀ K, (dpBoundedList K N).length = N + 1 := fun K => dpBoundedList_length K N
  have hstep_len : ∀ (E K : ℕ) (acc : List ℕ),
      acc.length = N + 1 → (addShifted E (dpBoundedList K N) acc).length = N + 1 := by
    intro E K acc hacc
    rw [addShifted_length E (dpBoundedList K N) acc (by rw [hacc, hlenK]), hacc]
  have hstep_get : ∀ (E K : ℕ) (acc : List ℕ) (m : ℕ),
      acc.length = N + 1 → m ≤ N →
      (addShifted E (dpBoundedList K N) acc)[m]! =
        acc[m]! + if E ≤ m then boundedPartCount K (m - E) else 0 := by
    intro E K acc m hacc hm
    rw [addShifted_getElem! E (dpBoundedList K N) acc m (by omega) (by rw [hacc, hlenK])]
    congr 1
    split_ifs with hEm
    · exact dpBoundedList_getElem_eq_boundedPartCount K (by omega)
    · rfl
  unfold buildHeadPair
  dsimp only
  rw [ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11]
  have hz_len : (List.replicate (N + 1) 0).length = N + 1 := List.length_replicate
  have hl1 := hstep_len 4 2 _ hz_len
  have hl2 := hstep_len 7 3 _ hl1
  have hl3 := hstep_len 10 4 _ hl2
  have hl4 := hstep_len 12 4 _ hl3
  have hl5 := hstep_len 13 5 _ hl4
  have hl6 := hstep_len 17 5 _ hl5
  have hl7 := hstep_len 16 6 _ hl6
  have hl8 := hstep_len 22 6 _ hl7
  have hl9 := hstep_len 24 6 _ hl8
  have hl10 := hstep_len 19 7 _ hl9
  have hl11 := hstep_len 27 7 _ hl10
  have hl12 := hstep_len 31 7 _ hl11
  have hl13 := hstep_len 22 8 _ hl12
  have hl14 := hstep_len 32 8 _ hl13
  have hl15 := hstep_len 38 8 _ hl14
  have hl16 := hstep_len 40 8 _ hl15
  refine ⟨hl16, ?_, fun m hm => dpBoundedList_getElem_eq_boundedPartCount 11 hm⟩
  intro m hm
  rw [hstep_get 40 8 _ m hl15 hm,
      hstep_get 38 8 _ m hl14 hm,
      hstep_get 32 8 _ m hl13 hm,
      hstep_get 22 8 _ m hl12 hm,
      hstep_get 31 7 _ m hl11 hm,
      hstep_get 27 7 _ m hl10 hm,
      hstep_get 19 7 _ m hl9 hm,
      hstep_get 24 6 _ m hl8 hm,
      hstep_get 22 6 _ m hl7 hm,
      hstep_get 16 6 _ m hl6 hm,
      hstep_get 17 5 _ m hl5 hm,
      hstep_get 13 5 _ m hl4 hm,
      hstep_get 12 4 _ m hl3 hm,
      hstep_get 10 4 _ m hl2 hm,
      hstep_get 7 3 _ m hl1 hm,
      hstep_get 4 2 _ m hz_len hm]
  have hz_get : (List.replicate (N + 1) 0)[m]! = 0 := by
    have hlt : m < (List.replicate (N + 1) 0).length := by simp; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_replicate]
  rw [hz_get, zero_add, headSum_eq_explicit m]

private theorem head_ineq_small {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 298) :
    1 + 4 * headSum m ≤ boundedPartCount 11 m := by
  have hspec := buildHeadPair_spec 298
  have hchk := checkHeadLists_sound (buildHeadPair 298).1 (buildHeadPair 298).2 verifyHeadDP_298
    m hm1 (by rw [hspec.1]; omega)
  rwa [hspec.2.1 m hm2, hspec.2.2 m hm2] at hchk

private theorem head_ineq {m : ℕ} (hm : 1 ≤ m) :
    1 + 4 * headSum m ≤ boundedPartCount 11 m := by
  by_cases h299 : 299 ≤ m
  · exact head_ineq_large h299
  · exact head_ineq_small hm (by omega)

/-! ### Section 5: Main Theorems -/

/-- Stronger partition-count domination for all `m ≥ 1`:
`4 * q_od_eu .andrews (2 * m) < partCount m`. -/
theorem q_od_eu_andrews_mul_4_lt_partCount {m : ℕ} (hm : 1 ≤ m) :
    4 * q_od_eu .andrews (2 * m) < partCount m := by
  rw [q_od_eu_andrews_even_eq_sum_shiftE m, partCount_eq_bounded_add_tail 11 m]
  have hsplit :
      (∑ L ∈ Finset.Icc 2 m, ∑ t ∈ Finset.Icc 1 (L / 2),
        if shiftE L t ≤ m then boundedPartCount L (m - shiftE L t) else 0) ≤
      headSum m +
        ∑ L ∈ Finset.Icc 9 m, ∑ t ∈ Finset.Icc 1 (L / 2),
          if shiftE L t ≤ m then boundedPartCount L (m - shiftE L t) else 0 := by
    have hdisj : Disjoint (Finset.Icc 2 8) (Finset.Icc 9 m) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    have hsub : Finset.Icc 2 m ⊆ Finset.Icc 2 8 ∪ Finset.Icc 9 m := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_Icc] at hx ⊢
      omega
    unfold headSum
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset hsub
  have hhead := head_ineq hm
  have htail := sum_tail_le m
  have h12 : (11 : ℕ) + 1 = 12 := rfl
  rw [h12]
  omega

/-- Conjecture 10.3 (first part) of Alanazi–Kalita–Mahanta–Saikia (`arXiv:2611.38934v1`):
under Andrews' Convention (A), for every `m ≥ 1` (every even integer `2 * m ≥ 2`),
`5 * q_od_eu .andrews (2 * m) < q_eu_od .andrews (2 * m)`. -/
theorem conjecture_ratio5_even_andrews {m : ℕ} (hm : 1 ≤ m) :
    5 * q_od_eu .andrews (2 * m) < q_eu_od .andrews (2 * m) := by
  have h1 := q_od_eu_andrews_mul_4_lt_partCount hm
  have h2 := q_od_eu_andrews_add_partCount_le_q_eu_od hm
  omega

end TruthMines.Results.ParitySeparatedPartitions
