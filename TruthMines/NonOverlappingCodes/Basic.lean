/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# Non-Overlapping Codes and Nested Partition Decompositions

A fixed-length block code `C ⊆ Σ_q^n` over an alphabet of size `q` is *non-overlapping*
(also called *cross-bifix-free* or *strongly comma-free*) if no nonempty proper prefix of
any codeword equals a suffix of any codeword (including the same codeword).

This module defines non-overlapping codes in both the list model (`List (Fin q)` of length `n`)
and the function model (`Fin n → Fin q`), proves their exact cardinality equivalence, constructs
Blackburn's partition codes `I^{n-1} J` attaining `B_n(q) = max_{1 ≤ s < q} s^{n-1}(q - s)`, and
establishes the exact Fimmel–Stanovnik–Blackburn combinatorial reduction: for every `n ≥ 2` and
`q ≥ 2`, the maximum size `S_n(q)` of a `q`-ary non-overlapping code of length `n` equals the
maximum of `∑_{j=1}^{n-1} ℓ_j r_{n-j}` over feasible integer partition profiles `(ℓ, r)` with
`1 ≤ r_1 ≤ ℓ_1` and `ℓ_1 + r_1 = q`.
-/

namespace TruthMines.NonOverlappingCodes

open scoped BigOperators

/-- Word `u` overlaps word `v` if some nonempty proper prefix of `u` is a suffix of `v`. -/
def Overlaps {α : Type*} (u v : List α) : Prop :=
  ∃ p : List α, p ≠ [] ∧ p.length < u.length ∧ p <+: u ∧ p <:+ v

/-- A finite set of words is non-overlapping if no codeword overlaps itself or another codeword. -/
def IsNonOverlapping {α : Type*} (C : Finset (List α)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, ¬ Overlaps u v

/-- A `q`-ary non-overlapping code of length `n` in `List (Fin q)`. -/
def IsNonOverlappingCode (q n : ℕ) (C : Finset (List (Fin q))) : Prop :=
  (∀ w ∈ C, w.length = n) ∧ IsNonOverlapping C

/-- Function-model overlap predicate on `Fin n → Fin q` (Blackburn 2015 / 2026). -/
def OverlapsFin {q n : ℕ} (u v : Fin n → Fin q) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ s < n ∧
    ((∀ (i : ℕ) (_ : s ≤ i) (hin : i < n),
        u ⟨i - s, by omega⟩ = v ⟨i, hin⟩) ∨
     (∀ (i : ℕ) (_ : s ≤ i) (hin : i < n),
        v ⟨i - s, by omega⟩ = u ⟨i, hin⟩))

/-- Function-model non-overlapping code in `Fin n → Fin q`. -/
def IsNonOverlappingFin {q n : ℕ} (C : Finset (Fin n → Fin q)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, ¬ OverlapsFin u v

/-- The ambient finite set of all `q`-ary words of length `n` as `List (Fin q)`. -/
def allWords (q n : ℕ) : Finset (List (Fin q)) :=
  (Finset.univ : Finset (Fin n → Fin q)).image List.ofFn

lemma mem_allWords_iff {q n : ℕ} {w : List (Fin q)} :
    w ∈ allWords q n ↔ w.length = n := by
  simp only [allWords, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩
    simp
  · intro hw
    refine ⟨fun i => w[i.1]'(by omega), ?_⟩
    apply List.ext_getElem
    · simp [hw]
    · intro i h1 h2
      simp

lemma card_allWords (q n : ℕ) : (allWords q n).card = q ^ n := by
  rw [allWords, Finset.card_image_of_injective _ List.ofFn_injective]
  simp

lemma subset_allWords_of_isNonOverlappingCode {q n : ℕ} {C : Finset (List (Fin q))}
    (hC : IsNonOverlappingCode q n C) : C ⊆ allWords q n := by
  intro w hw
  exact mem_allWords_iff.mpr (hC.1 w hw)

lemma card_le_pow_of_isNonOverlappingCode {q n : ℕ} {C : Finset (List (Fin q))}
    (hC : IsNonOverlappingCode q n C) : C.card ≤ q ^ n := by
  calc
    C.card ≤ (allWords q n).card := Finset.card_le_card (subset_allWords_of_isNonOverlappingCode hC)
    _ = q ^ n := card_allWords q n

noncomputable instance decidableIsNonOverlappingCode (q n : ℕ) :
    DecidablePred (IsNonOverlappingCode q n) :=
  Classical.decPred _

/-- Maximum cardinality `S_n(q)` of a `q`-ary non-overlapping code of length `n`. -/
noncomputable def maxNonOverlappingCard (q n : ℕ) : ℕ :=
  ((allWords q n).powerset.filter (IsNonOverlappingCode q n)).sup Finset.card

lemma empty_isNonOverlappingCode (q n : ℕ) : IsNonOverlappingCode q n ∅ := by
  refine ⟨by simp, ?_⟩
  intro u hu
  simp at hu

lemma card_le_maxNonOverlappingCard {q n : ℕ} {C : Finset (List (Fin q))}
    (hC : IsNonOverlappingCode q n C) : C.card ≤ maxNonOverlappingCard q n := by
  apply Finset.le_sup (f := Finset.card)
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨subset_allWords_of_isNonOverlappingCode hC, hC⟩

lemma exists_maxNonOverlappingCode (q n : ℕ) :
    ∃ C : Finset (List (Fin q)),
      IsNonOverlappingCode q n C ∧ C.card = maxNonOverlappingCard q n := by
  classical
  set S := (allWords q n).powerset.filter (IsNonOverlappingCode q n)
  have hne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨by simp, empty_isNonOverlappingCode q n⟩⟩
  obtain ⟨C, hCS, hmax⟩ := Finset.exists_max_image S Finset.card hne
  have hC : IsNonOverlappingCode q n C := (Finset.mem_filter.mp hCS).2
  refine ⟨C, hC, le_antisymm (card_le_maxNonOverlappingCard hC) ?_⟩
  exact Finset.sup_le fun D hDS => hmax D hDS

/-! ### Equivalence with the function model `Fin n → Fin q` -/

private lemma overlaps_ofFn_dir {q n : ℕ} (u v : Fin n → Fin q)
    (hov : Overlaps (List.ofFn u) (List.ofFn v)) :
    ∃ s : ℕ, 1 ≤ s ∧ s < n ∧
      ∀ (i : ℕ) (_ : s ≤ i) (hin : i < n), u ⟨i - s, by omega⟩ = v ⟨i, hin⟩ := by
  rcases hov with ⟨p, hpne, hplen, ⟨t1, ht1⟩, ⟨t2, ht2⟩⟩
  simp only [List.length_ofFn] at hplen
  have hppos : 0 < p.length := List.length_pos_iff.mpr hpne
  have ht2len : t2.length = n - p.length := by
    have := congrArg List.length ht2
    simp only [List.length_append, List.length_ofFn] at this
    omega
  refine ⟨n - p.length, by omega, by omega, ?_⟩
  have hpt1 : (p ++ t1).length = n := by rw [ht1, List.length_ofFn]
  have hpt2 : (t2 ++ p).length = n := by rw [ht2, List.length_ofFn]
  intro i hi hin
  have h_u : u ⟨i - (n - p.length), by omega⟩ = p[i - (n - p.length)]'(by omega) := by
    have h1 : (List.ofFn u)[i - (n - p.length)]'(by simp; omega) =
        u ⟨i - (n - p.length), by omega⟩ := by simp
    have h2 : (p ++ t1)[i - (n - p.length)]'(by omega) = p[i - (n - p.length)]'(by omega) :=
      List.getElem_append_left (by omega)
    have h3 : (p ++ t1)[i - (n - p.length)]'(by omega) =
        (List.ofFn u)[i - (n - p.length)]'(by simp; omega) := by simp [ht1]
    exact h1.symm.trans (h3.symm.trans h2)
  have h_v : v ⟨i, hin⟩ = p[i - (n - p.length)]'(by omega) := by
    have h1 : (List.ofFn v)[i]'(by simp; exact hin) = v ⟨i, hin⟩ := by simp
    have h2 : (t2 ++ p)[i]'(by omega) = p[i - t2.length]'(by omega) :=
      List.getElem_append_right (by omega)
    have h3 : (t2 ++ p)[i]'(by omega) = (List.ofFn v)[i]'(by simp; exact hin) := by simp [ht2]
    have h4 : p[i - t2.length]'(by omega) = p[i - (n - p.length)]'(by omega) := by
      congr 1; rw [ht2len]
    exact h1.symm.trans (h3.symm.trans (h2.trans h4))
  exact h_u.trans h_v.symm

private lemma overlaps_ofFn_rev {q n : ℕ} (u v : Fin n → Fin q) {s : ℕ}
    (hs1 : 1 ≤ s) (hsn : s < n)
    (hdir : ∀ (i : ℕ) (_ : s ≤ i) (hin : i < n), u ⟨i - s, by omega⟩ = v ⟨i, hin⟩) :
    Overlaps (List.ofFn u) (List.ofFn v) := by
  refine ⟨(List.ofFn u).take (n - s), ?_, ?_, List.take_prefix _ _, ?_⟩
  · intro hemp
    have := congrArg List.length hemp
    simp at this
    omega
  · simp
    omega
  · refine ⟨(List.ofFn v).take s, ?_⟩
    have hdrop : (List.ofFn u).take (n - s) = (List.ofFn v).drop s := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.length_take, List.length_ofFn] at h1
        have hin : i < n - s := by omega
        simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
        have hcall := hdir (s + i) (by omega) (by omega)
        rw [← hcall]
        congr 1
        ext
        dsimp only
        omega
    rw [hdrop, List.take_append_drop]

lemma overlaps_ofFn_iff {q n : ℕ} (u v : Fin n → Fin q) :
    Overlaps (List.ofFn u) (List.ofFn v) ∨ Overlaps (List.ofFn v) (List.ofFn u) ↔
      OverlapsFin u v := by
  constructor
  · rintro (h | h)
    · rcases overlaps_ofFn_dir u v h with ⟨s, hs1, hsn, hd⟩
      exact ⟨s, hs1, hsn, Or.inl hd⟩
    · rcases overlaps_ofFn_dir v u h with ⟨s, hs1, hsn, hd⟩
      exact ⟨s, hs1, hsn, Or.inr hd⟩
  · rintro ⟨s, hs1, hsn, h | h⟩
    · exact Or.inl (overlaps_ofFn_rev u v hs1 hsn h)
    · exact Or.inr (overlaps_ofFn_rev v u hs1 hsn h)

lemma isNonOverlappingFin_iff_image_ofFn {q n : ℕ} (C : Finset (Fin n → Fin q)) :
    IsNonOverlappingFin C ↔ IsNonOverlappingCode q n (C.image List.ofFn) := by
  constructor
  · intro hC
    refine ⟨?_, ?_⟩
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩
      simp
    · intro w1 hw1 w2 hw2 hov
      rcases Finset.mem_image.mp hw1 with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨v, hv, rfl⟩
      exact hC u hu v hv ((overlaps_ofFn_iff u v).mp (Or.inl hov))
  · rintro ⟨_, hno⟩ u hu v hv hov
    rcases (overlaps_ofFn_iff u v).mpr hov with h1 | h2
    · exact hno _ (Finset.mem_image_of_mem _ hu) _ (Finset.mem_image_of_mem _ hv) h1
    · exact hno _ (Finset.mem_image_of_mem _ hv) _ (Finset.mem_image_of_mem _ hu) h2

lemma card_image_ofFn {q n : ℕ} (C : Finset (Fin n → Fin q)) :
    (C.image List.ofFn).card = C.card :=
  Finset.card_image_of_injective C List.ofFn_injective

lemma card_fin_le_maxNonOverlappingCard {q n : ℕ} {C : Finset (Fin n → Fin q)}
    (hC : IsNonOverlappingFin C) : C.card ≤ maxNonOverlappingCard q n := by
  rw [← card_image_ofFn C]
  exact card_le_maxNonOverlappingCard ((isNonOverlappingFin_iff_image_ofFn C).mp hC)

/-! ### Blackburn partition codes `I^{n-1} J` and `B_n(q)` -/

/-- Elementwise word concatenation `A B = {u ++ v : u ∈ A, v ∈ B}`. -/
def wordConcat {α : Type*} [DecidableEq α] (A B : Finset (List α)) : Finset (List α) :=
  (A ×ˢ B).image (fun p => p.1 ++ p.2)

lemma mem_wordConcat {α : Type*} [DecidableEq α] {A B : Finset (List α)} {w : List α} :
    w ∈ wordConcat A B ↔ ∃ u ∈ A, ∃ v ∈ B, u ++ v = w := by
  simp only [wordConcat, Finset.mem_image, Finset.mem_product, Prod.exists]
  tauto

lemma card_wordConcat_of_fixed_left_length {α : Type*} [DecidableEq α]
    {A B : Finset (List α)} {a : ℕ} (hA : ∀ u ∈ A, u.length = a) :
    (wordConcat A B).card = A.card * B.card := by
  rw [wordConcat, Finset.card_image_of_injOn, Finset.card_product]
  intro p1 hp1 p2 hp2 heq
  rcases Finset.mem_product.mp hp1 with ⟨hu1, _⟩
  rcases Finset.mem_product.mp hp2 with ⟨hu2, _⟩
  have hlen : p1.1.length = p2.1.length := by rw [hA p1.1 hu1, hA p2.1 hu2]
  have ⟨h1, h2⟩ := List.append_inj heq hlen
  exact Prod.ext h1 h2

/-- The Blackburn partition bound `B_n(q) = max_{1 ≤ s < q} s^{n-1} (q - s)`. -/
def blackburnBound (n q : ℕ) : ℕ :=
  (Finset.Icc 1 (q - 1)).sup (fun s => s ^ (n - 1) * (q - s))

lemma le_blackburnBound (n q s : ℕ) (hs1 : 1 ≤ s) (hsq : s < q) :
    s ^ (n - 1) * (q - s) ≤ blackburnBound n q := by
  apply Finset.le_sup (f := fun t => t ^ (n - 1) * (q - t))
  rw [Finset.mem_Icc]
  omega

lemma blackburnBound_le_iff {n q M : ℕ} :
    blackburnBound n q ≤ M ↔ ∀ s : ℕ, 1 ≤ s → s < q → s ^ (n - 1) * (q - s) ≤ M := by
  unfold blackburnBound
  rw [Finset.sup_le_iff]
  constructor
  · intro h s hs1 hsq
    exact h s (Finset.mem_Icc.mpr ⟨hs1, by omega⟩)
  · intro h s hs
    rcases Finset.mem_Icc.mp hs with ⟨hs1, hs2⟩
    exact h s hs1 (by omega)

/-- Blackburn's explicit partition code `I^{n-1} J` in `List (Fin q)` of length `n`. -/
def blackburnCode {q : ℕ} (n : ℕ) (I J : Finset (Fin q)) : Finset (List (Fin q)) :=
  (allWords q n).filter fun w =>
    (∀ a ∈ w.take (n - 1), a ∈ I) ∧ (∀ b ∈ w.drop (n - 1), b ∈ J)

lemma isNonOverlappingCode_blackburnCode {q n : ℕ} (hn : 2 ≤ n)
    (I J : Finset (Fin q)) (hdisj : Disjoint I J) :
    IsNonOverlappingCode q n (blackburnCode n I J) := by
  refine ⟨fun w hw => mem_allWords_iff.mp (Finset.mem_filter.mp hw).1, ?_⟩
  intro u hu v hv ⟨p, hpne, hplen, ⟨t1, ht1⟩, ⟨t2, ht2⟩⟩
  have hulen : u.length = n := mem_allWords_iff.mp (Finset.mem_filter.mp hu).1
  have hvlen : v.length = n := mem_allWords_iff.mp (Finset.mem_filter.mp hv).1
  have huI : ∀ a ∈ u.take (n - 1), a ∈ I := (Finset.mem_filter.mp hu).2.1
  have hvJ : ∀ b ∈ v.drop (n - 1), b ∈ J := (Finset.mem_filter.mp hv).2.2
  have hpt1 : (p ++ t1).length = n := by rw [ht1, hulen]
  have hpt2 : (t2 ++ p).length = n := by rw [ht2, hvlen]
  have hppos : 1 ≤ p.length := List.length_pos_iff.mpr hpne
  have hplen_le : p.length ≤ n - 1 := by omega
  let x := p[p.length - 1]'(by omega)
  have hx_in_I : x ∈ I := by
    apply huI
    have hx_eq : x = u[p.length - 1]'(by omega) := by
      have h1 : (p ++ t1)[p.length - 1]'(by omega) = p[p.length - 1]'(by omega) :=
        List.getElem_append_left (by omega)
      have h2 : (p ++ t1)[p.length - 1]'(by omega) = u[p.length - 1]'(by omega) := by
        simp [ht1]
      exact h1.symm.trans h2
    rw [hx_eq]
    have htake : (u.take (n - 1))[p.length - 1]'(by simp [hulen]; omega) =
        u[p.length - 1]'(by omega) := by simp
    rw [← htake]
    exact List.getElem_mem _
  have hx_in_J : x ∈ J := by
    apply hvJ
    have ht2len : t2.length = n - p.length := by
      have := congrArg List.length ht2
      simp only [List.length_append, hvlen] at this
      omega
    have hx_eq : x = v[n - 1]'(by omega) := by
      have h1 : (t2 ++ p)[n - 1]'(by omega) = p[(n - 1) - t2.length]'(by omega) :=
        List.getElem_append_right (by omega)
      have h2 : (t2 ++ p)[n - 1]'(by omega) = v[n - 1]'(by omega) := by
        simp [ht2]
      have h3 : p[(n - 1) - t2.length]'(by omega) = p[p.length - 1]'(by omega) := by
        congr 1; omega
      exact h3.symm.trans (h1.symm.trans h2)
    rw [hx_eq]
    have hdrop : (v.drop (n - 1))[0]'(by simp [hvlen]; omega) =
        v[n - 1]'(by omega) := by simp
    rw [← hdrop]
    exact List.getElem_mem _
  exact Finset.disjoint_left.mp hdisj hx_in_I hx_in_J

/-! ### Balanced word pairs and nested partition systems (Fimmel–Stanovnik–Blackburn) -/

/-- A pair `(X, Y)` of word sets is *balanced* (Blackburn 2026, Definition 1) if whenever a
nonempty suffix `s` of `x ∈ X` equals a prefix of `y ∈ Y`, `s` is all of `x` or all of `y`. -/
def IsBalancedPair {α : Type*} (X Y : Finset (List α)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ s : List α, s ≠ [] → s <:+ x → s <+: y → s = x ∨ s = y

lemma isNonOverlapping_of_isBalancedPair_self {α : Type*} {X : Finset (List α)} {n : ℕ}
    (hlen : ∀ w ∈ X, w.length = n) (hbal : IsBalancedPair X X) :
    IsNonOverlapping X := by
  intro u hu v hv ⟨p, hpne, hplen, hpre, hsuf⟩
  rcases hbal v hv u hu p hpne hsuf hpre with hpv | hpu
  · rw [hpv, hlen v hv, hlen u hu] at hplen
    exact Nat.lt_irrefl _ hplen
  · rw [hpu] at hplen
    exact Nat.lt_irrefl _ hplen

lemma suffix_append_cases {α : Type*} {w0 w1 s : List α} (hs : s <:+ w0 ++ w1) :
    s <:+ w1 ∨ (w1.length < s.length ∧ ∃ σ : List α, σ ≠ [] ∧ s = σ ++ w1 ∧ σ <:+ w0) := by
  rcases hs with ⟨t, ht⟩
  induction' t with a t ih generalizing w0
  · simp only [List.nil_append] at ht
    by_cases hw0 : w0 = []
    · left
      rw [hw0, List.nil_append] at ht
      exact ⟨[], by simp [ht]⟩
    · right
      have hpos : 0 < w0.length := List.length_pos_iff.mpr hw0
      refine ⟨by rw [ht, List.length_append]; omega, w0, hw0, ht, ⟨[], List.nil_append _⟩⟩
  · cases' w0 with b w0'
    · left
      simp only [List.nil_append, List.cons_append] at ht
      refine ⟨a :: t, ?_⟩
      simpa using ht
    · simp only [List.cons_append, List.cons.injEq] at ht
      rcases ih ht.2 with hleft | ⟨hlen, σ, hσne, hs_eq, ⟨u, hu⟩⟩
      · exact Or.inl hleft
      · exact Or.inr ⟨hlen, σ, hσne, hs_eq, ⟨b :: u, by simp [hu]⟩⟩

lemma prefix_append_cases {α : Type*} {w0 w1 p : List α} (hp : p <+: w0 ++ w1) :
    (p.length < w0.length ∧ p <+: w0) ∨
    (p.length = w0.length ∧ p = w0) ∨
    (w0.length < p.length ∧ ∃ π : List α, π ≠ [] ∧ p = w0 ++ π ∧ π <+: w1) := by
  induction' w0 with a w0 ih generalizing p
  · cases' p with b p'
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · right; right
      simp only [List.nil_append, List.length_nil, List.length_cons] at hp ⊢
      exact ⟨by omega, b :: p', by simp, rfl, hp⟩
  · cases' p with b p'
    · left
      simp only [List.length_nil, List.length_cons]
      exact ⟨by omega, List.nil_prefix⟩
    · rcases hp with ⟨t, ht⟩
      simp only [List.cons_append, List.cons.injEq] at ht
      rcases ht with ⟨rfl, ht'⟩
      rcases ih ⟨t, ht'⟩ with ⟨hlt, ⟨u, hu⟩⟩ | ⟨heq, rfl⟩ | ⟨hgt, π, hπne, rfl, hπpre⟩
      · left
        exact ⟨by simp; omega, ⟨u, by simp [hu]⟩⟩
      · right; left
        exact ⟨rfl, rfl⟩
      · right; right
        exact ⟨by simp only [List.length_cons]; omega, π, hπne, by simp, hπpre⟩

/-- A nested partition system up to length `n` over `Fin q` (Fimmel et al. 2023;
Stanovnik–Moškon–Mraz 2024; Blackburn 2026). -/
structure NestedPartition (q n : ℕ) where
  X : ℕ → Finset (List (Fin q))
  L : ℕ → Finset (List (Fin q))
  R : ℕ → Finset (List (Fin q))
  len_X : ∀ i, 1 ≤ i → i ≤ n → ∀ w ∈ X i, w.length = i
  sub_L : ∀ i, 1 ≤ i → i ≤ n - 1 → L i ⊆ X i
  sub_R : ∀ i, 1 ≤ i → i ≤ n - 1 → R i ⊆ X i
  disj_LR : ∀ i, 1 ≤ i → i ≤ n - 1 → Disjoint (L i) (R i)
  union_LR : ∀ i, 1 ≤ i → i ≤ n - 1 → L i ∪ R i = X i
  step_X : ∀ i, 2 ≤ i → i ≤ n →
    X i = (Finset.Icc 1 (i - 1)).biUnion (fun a => wordConcat (L a) (R (i - a)))

namespace NestedPartition

lemma len_L {q n : ℕ} (P : NestedPartition q n) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n - 1)
    {w : List (Fin q)} (hw : w ∈ P.L i) : w.length = i :=
  P.len_X i hi1 (by omega) w (P.sub_L i hi1 hin hw)

lemma len_R {q n : ℕ} (P : NestedPartition q n) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n - 1)
    {w : List (Fin q)} (hw : w ∈ P.R i) : w.length = i :=
  P.len_X i hi1 (by omega) w (P.sub_R i hi1 hin hw)

/-- Theorem 2 of Blackburn (2026): every pair `(X_i, X_j)` with `2 ≤ i, j ≤ n` is balanced. -/
theorem isBalancedPair {q n : ℕ} (P : NestedPartition q n) :
    ∀ {i j : ℕ}, 2 ≤ i → i ≤ n → 2 ≤ j → j ≤ n → IsBalancedPair (P.X i) (P.X j) := by
  suffices h : ∀ r : ℕ, ∀ i j : ℕ, i + j = r → 2 ≤ i → i ≤ n → 2 ≤ j → j ≤ n →
      IsBalancedPair (P.X i) (P.X j) by
    intro i j hi1 hi2 hj1 hj2
    exact h (i + j) i j rfl hi1 hi2 hj1 hj2
  intro r
  induction' r using Nat.strong_induction_on with r ih
  intro i j hij hi1 hi2 hj1 hj2 w hw w' hw' s hsne hsuf hpre
  rw [P.step_X i hi1 hi2, Finset.mem_biUnion] at hw
  rcases hw with ⟨i0, hi0_mem, hw_cat⟩
  rcases Finset.mem_Icc.mp hi0_mem with ⟨hi0_ge, hi0_le⟩
  rcases mem_wordConcat.mp hw_cat with ⟨w0, hw0L, w1, hw1R, rfl⟩
  set i1 := i - i0
  have hi1_ge : 1 ≤ i1 := by omega
  have hw0_len : w0.length = i0 := P.len_L hi0_ge (by omega) hw0L
  have hw1_len : w1.length = i1 := P.len_R hi1_ge (by omega) hw1R
  have hs_le_w' : s.length ≤ j := by
    rcases hpre with ⟨t, ht⟩
    have := P.len_X j (by omega) hj2 w' hw'
    rw [← ht, List.length_append] at this
    omega
  rcases suffix_append_cases hsuf with hs_w1 | ⟨hgt_w1, σ, hσne, rfl, hσsuf⟩
  · by_cases hlt_w1 : s.length < w1.length
    · have hi1_ge2 : 2 ≤ i1 := by
        have := List.length_pos_iff.mpr hsne
        omega
      have hbal := ih (i1 + j) (by omega) i1 j rfl hi1_ge2 (by omega) hj1 hj2
      rcases hbal w1 (P.sub_R i1 hi1_ge (by omega) hw1R) w' hw' s hsne hs_w1 hpre with rfl | rfl
      · exact False.elim (Nat.lt_irrefl _ hlt_w1)
      · exact Or.inr rfl
    · have heq_w1 : s = w1 := by
        rcases hs_w1 with ⟨t, ht⟩
        have hlen_le : s.length ≤ w1.length := by
          have := congrArg List.length ht
          rw [List.length_append] at this
          omega
        have ht0 : t = [] := by
          have := congrArg List.length ht
          rw [List.length_append] at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        rw [ht0, List.nil_append] at ht
        exact ht
      rw [heq_w1] at hpre ⊢
      rw [P.step_X j hj1 hj2, Finset.mem_biUnion] at hw'
      rcases hw' with ⟨j0, hj0_mem, hw'_cat⟩
      rcases Finset.mem_Icc.mp hj0_mem with ⟨hj0_ge, hj0_le⟩
      rcases mem_wordConcat.mp hw'_cat with ⟨w'0, hw'0L, w'1, hw'1R, rfl⟩
      set j1 := j - j0
      have hj1_ge : 1 ≤ j1 := by omega
      have hw'0_len : w'0.length = j0 := P.len_L hj0_ge (by omega) hw'0L
      have hw'1_len : w'1.length = j1 := P.len_R hj1_ge (by omega) hw'1R
      rcases prefix_append_cases hpre with ⟨hlt0, hpre0⟩ | ⟨heq0, heq_w'0⟩ | ⟨hgt0, π, hπne, hw1_eq, hπpre⟩
      · have hj0_ge2 : 2 ≤ j0 := by omega
        have hbal := ih (i + j0) (by omega) i j0 rfl hi1 hi2 hj0_ge2 (by omega)
        have hw_mem : w0 ++ w1 ∈ P.X i := by
          rw [P.step_X i hi1 hi2, Finset.mem_biUnion]
          exact ⟨i0, hi0_mem, mem_wordConcat.mpr ⟨w0, hw0L, w1, hw1R, rfl⟩⟩
        rcases hbal (w0 ++ w1) hw_mem w'0 (P.sub_L j0 hj0_ge (by omega) hw'0L) w1
          (by rw [← heq_w1]; exact hsne) ⟨w0, rfl⟩ hpre0 with h1 | h2
        · exact Or.inl h1
        · rw [h2] at hlt0
          exact False.elim (Nat.lt_irrefl _ hlt0)
      · have hij_idx : i1 = j0 := by omega
        rw [hij_idx] at hw1R
        rw [heq_w'0] at hw1R
        exact False.elim (Finset.disjoint_left.mp (P.disj_LR j0 hj0_ge (by omega)) hw'0L hw1R)
      · have hπsuf : π <:+ w0 ++ w1 := ⟨w0 ++ w'0, by rw [List.append_assoc, ← hw1_eq]⟩
        have hw_mem : w0 ++ w1 ∈ P.X i := by
          rw [P.step_X i hi1 hi2, Finset.mem_biUnion]
          exact ⟨i0, hi0_mem, mem_wordConcat.mpr ⟨w0, hw0L, w1, hw1R, rfl⟩⟩
        have hπ_case : π = w0 ++ w1 ∨ π = w'1 := by
          by_cases hj1_1 : j1 = 1
          · right
            rcases hπpre with ⟨t, ht⟩
            have hπpos : 1 ≤ π.length := List.length_pos_iff.mpr hπne
            have ht0 : t = [] := by
              have := congrArg List.length ht
              rw [List.length_append, hw'1_len, hj1_1] at this
              exact List.eq_nil_of_length_eq_zero (by omega)
            rw [ht0, List.append_nil] at ht
            exact ht
          · have hbal := ih (i + j1) (by omega) i j1 rfl hi1 hi2 (by omega) (by omega)
            exact hbal (w0 ++ w1) hw_mem w'1 (P.sub_R j1 hj1_ge (by omega) hw'1R) π hπne hπsuf hπpre
        rcases hπ_case with h1 | h2
        · have := congrArg List.length hw1_eq
          rw [h1, List.length_append, List.length_append] at this
          omega
        · right
          rw [hw1_eq, h2]
  · have hσpre : σ <+: w' := List.IsPrefix.trans ⟨w1, rfl⟩ hpre
    have hσ_case : σ = w0 ∨ σ = w' := by
      by_cases hi0_1 : i0 = 1
      · left
        rcases hσsuf with ⟨t, ht⟩
        have hσpos : 1 ≤ σ.length := List.length_pos_iff.mpr hσne
        have ht0 : t = [] := by
          have := congrArg List.length ht
          rw [List.length_append, hw0_len, hi0_1] at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        rw [ht0, List.nil_append] at ht
        exact ht
      · have hbal := ih (i0 + j) (by omega) i0 j rfl (by omega) (by omega) hj1 hj2
        exact hbal w0 (P.sub_L i0 hi0_ge (by omega) hw0L) w' hw' σ hσne hσsuf hσpre
    rcases hσ_case with rfl | rfl
    · exact Or.inl rfl
    · simp only [List.length_append] at hs_le_w'
      have := P.len_X j (by omega) hj2 σ hw'
      omega

/-- Corollary 5 of Blackburn (2026): the union `X_i = ⋃_{a=1}^{i-1} L_a R_{i-a}` is disjoint. -/
theorem pairwiseDisjoint_concat {q n : ℕ} (P : NestedPartition q n) {i : ℕ}
    (hi1 : 2 ≤ i) (hi2 : i ≤ n) :
    (Finset.Icc 1 (i - 1) : Set ℕ).PairwiseDisjoint
      (fun a => wordConcat (P.L a) (P.R (i - a))) := by
  intro a ha a' ha' hne
  rw [Function.onFun, Finset.disjoint_left]
  intro w hwa hwa'
  wlog hlt : a < a' generalizing a a'
  · exact this ha' ha hne.symm hwa' hwa (by omega)
  rcases Finset.mem_Icc.mp ha with ⟨ha1, ha2⟩
  rcases Finset.mem_Icc.mp ha' with ⟨ha'1, ha'2⟩
  rcases mem_wordConcat.mp hwa with ⟨u1, hu1, v1, hv1, rfl⟩
  rcases mem_wordConcat.mp hwa' with ⟨u2, hu2, v2, hv2, heq⟩
  have hu1_len : u1.length = a := P.len_L ha1 (by omega) hu1
  have hv1_len : v1.length = i - a := P.len_R (by omega) (by omega) hv1
  have hu2_len : u2.length = a' := P.len_L ha'1 (by omega) hu2
  have hv2_len : v2.length = i - a' := P.len_R (by omega) (by omega) hv2
  set t := u2.drop a
  have ht_len : t.length = a' - a := by simp [t, hu2_len]
  have ht_ne : t ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [ht_len] at this
    omega
  have hu2_eq : u2 = u1 ++ t := by
    have htake : u2.take a = u1 := by
      have h1 : (u2 ++ v2).take a = u2.take a :=
        List.take_append_of_le_length (by omega)
      have h2 : (u1 ++ v1).take a = u1 := by
        rw [← hu1_len, List.take_left]
      rw [← h1, heq, h2]
    conv_lhs => rw [← List.take_append_drop a u2, htake]
  have hv1_eq : v1 = t ++ v2 := by
    rw [hu2_eq, List.append_assoc] at heq
    exact (List.append_right_inj u1).mp heq.symm
  have hbal := P.isBalancedPair (i := a') (j := i - a) (by omega) (by omega) (by omega) (by omega)
  rcases hbal u2 (P.sub_L a' ha'1 (by omega) hu2) v1 (P.sub_R (i - a) (by omega) (by omega) hv1)
    t ht_ne ⟨u1, hu2_eq.symm⟩ ⟨v2, hv1_eq.symm⟩ with h1 | h2
  · have := congrArg List.length h1
    rw [ht_len, hu2_len] at this
    omega
  · have := congrArg List.length h2
    rw [ht_len, hv1_len] at this
    omega

theorem card_X_eq {q n : ℕ} (P : NestedPartition q n) {i : ℕ} (hi1 : 2 ≤ i) (hi2 : i ≤ n) :
    (P.X i).card = ∑ a ∈ Finset.Icc 1 (i - 1), (P.L a).card * (P.R (i - a)).card := by
  rw [P.step_X i hi1 hi2, Finset.card_biUnion (P.pairwiseDisjoint_concat hi1 hi2)]
  apply Finset.sum_congr rfl
  intro a ha
  rcases Finset.mem_Icc.mp ha with ⟨ha1, ha2⟩
  exact card_wordConcat_of_fixed_left_length (fun u hu => P.len_L ha1 (by omega) hu)

theorem isNonOverlappingCode_X_n {q n : ℕ} (P : NestedPartition q n) (hn : 2 ≤ n) :
    IsNonOverlappingCode q n (P.X n) := by
  refine ⟨P.len_X n (by omega) (le_refl n), ?_⟩
  exact isNonOverlapping_of_isBalancedPair_self
    (P.len_X n (by omega) (le_refl n)) (P.isBalancedPair hn (le_refl n) hn (le_refl n))

end NestedPartition

/-! ### Feasible integer profiles and exact combinatorial reduction -/

/-- A feasible integer partition profile for `q`-ary length-`n` non-overlapping codes. -/
structure FeasibleProfile (q n : ℕ) where
  l : ℕ → ℕ
  r : ℕ → ℕ
  l1_pos : 1 ≤ l 1
  r1_pos : 1 ≤ r 1
  level1_sum : l 1 + r 1 = q
  level_step : ∀ i, 2 ≤ i → i ≤ n - 1 →
    l i + r i = ∑ j ∈ Finset.Icc 1 (i - 1), l j * r (i - j)

namespace FeasibleProfile

/-- Cardinality `w_n = ∑_{j=1}^{n-1} ℓ_j r_{n-j}` realized by a feasible profile. -/
def size {q n : ℕ} (F : FeasibleProfile q n) : ℕ :=
  ∑ j ∈ Finset.Icc 1 (n - 1), F.l j * F.r (n - j)

/-- Reversing codewords swaps `ℓ_i` and `r_i` while preserving feasibility and code size. -/
def symm {q n : ℕ} (F : FeasibleProfile q n) : FeasibleProfile q n where
  l := F.r
  r := F.l
  l1_pos := F.r1_pos
  r1_pos := F.l1_pos
  level1_sum := by rw [add_comm, F.level1_sum]
  level_step := by
    intro i hi1 hi2
    rw [add_comm, F.level_step i hi1 hi2]
    refine Finset.sum_bij (fun j _ => i - j) ?_ ?_ ?_ ?_
    · intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j1 hj1 j2 hj2 heq
      rcases Finset.mem_Icc.mp hj1 with ⟨_, h1⟩
      rcases Finset.mem_Icc.mp hj2 with ⟨_, h2⟩
      omega
    · intro b hb
      rcases Finset.mem_Icc.mp hb with ⟨h1, h2⟩
      exact ⟨i - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
      rw [Nat.sub_sub_self (by omega), mul_comm]

lemma size_symm {q n : ℕ} (F : FeasibleProfile q n) : F.symm.size = F.size := by
  unfold size symm
  dsimp
  refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j1 hj1 j2 hj2 heq
    rcases Finset.mem_Icc.mp hj1 with ⟨_, h1⟩
    rcases Finset.mem_Icc.mp hj2 with ⟨_, h2⟩
    omega
  · intro b hb
    rcases Finset.mem_Icc.mp hb with ⟨h1, h2⟩
    exact ⟨n - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
    rw [Nat.sub_sub_self (by omega), mul_comm]

/-- Every Blackburn split `1 ≤ s < q` defines a feasible profile of size `s^{n-1}(q - s)`. -/
def ofBlackburnSplit (q n s : ℕ) (_hn : 2 ≤ n) (hs1 : 1 ≤ s) (hsq : s < q) :
    FeasibleProfile q n where
  l := fun i => if i = 1 then s else 0
  r := fun i => if i = 1 then q - s else if 2 ≤ i then s ^ (i - 1) * (q - s) else 0
  l1_pos := by simp [hs1]
  r1_pos := by simp; omega
  level1_sum := by simp; omega
  level_step := by
    intro i hi1 _
    have hi_ne1 : i ≠ 1 := by omega
    simp only [hi_ne1, ↓reduceIte, hi1, zero_add]
    rw [Finset.sum_eq_single 1]
    · by_cases hi2' : i = 2
      · subst hi2'
        simp
      · have h1 : i - 1 ≠ 1 := by omega
        have h2 : 2 ≤ i - 1 := by omega
        simp only [↓reduceIte, h1, h2]
        rw [← mul_assoc, ← pow_succ']
        congr 2
        omega
    · intro j _ hjne
      simp [hjne]
    · intro hnot
      exfalso
      apply hnot
      exact Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩

lemma size_ofBlackburnSplit (q n s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hsq : s < q) :
    (ofBlackburnSplit q n s hn hs1 hsq).size = s ^ (n - 1) * (q - s) := by
  unfold size ofBlackburnSplit
  dsimp
  rw [Finset.sum_eq_single 1]
  · by_cases hn2 : n = 2
    · subst hn2
      simp
    · have h1 : n - 1 ≠ 1 := by omega
      have h2 : 2 ≤ n - 1 := by omega
      simp only [↓reduceIte, h1, h2]
      rw [← mul_assoc, ← pow_succ']
      congr 2
      omega
  · intro j _ hjne
    simp [hjne]
  · intro hnot
    exfalso
    apply hnot
    exact Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩

end FeasibleProfile

/-- Recursive level builder realizing a `FeasibleProfile q n` as explicit `Finset` word sets. -/
noncomputable def buildForwardSys {q n : ℕ} (F : FeasibleProfile q n) :
    ℕ → Finset (List (Fin q)) × Finset (List (Fin q)) × Finset (List (Fin q))
  | 0 => (∅, ∅, ∅)
  | 1 =>
    let X1 := allWords q 1
    if hle : F.l 1 ≤ X1.card then
      let L1 := Classical.choose (Finset.exists_subset_card_eq hle)
      (X1, L1, X1 \ L1)
    else (X1, ∅, X1)
  | k + 2 =>
    let i := k + 2
    let Xi := (Finset.Icc 1 (i - 1)).attach.biUnion fun ⟨a, ha⟩ =>
      have _ : a < i := by have := (Finset.mem_Icc.mp ha).2; omega
      have _ : i - a < i := by have := (Finset.mem_Icc.mp ha).1; omega
      wordConcat (buildForwardSys F a).2.1 (buildForwardSys F (i - a)).2.2
    if hle : F.l i ≤ Xi.card then
      let Li := Classical.choose (Finset.exists_subset_card_eq hle)
      (Xi, Li, Xi \ Li)
    else (Xi, ∅, Xi)
termination_by i => i

private lemma buildForwardSys_sub_L {q n : ℕ} (F : FeasibleProfile q n) (i : ℕ) :
    (buildForwardSys F i).2.1 ⊆ (buildForwardSys F i).1 := by
  rcases i with _ | _ | k
  · simp [buildForwardSys]
  · rw [buildForwardSys]
    dsimp only
    split_ifs with hle
    · exact (Classical.choose_spec (Finset.exists_subset_card_eq hle)).1
    · exact Finset.empty_subset _
  · rw [buildForwardSys]
    dsimp only
    split_ifs with hle
    · exact (Classical.choose_spec (Finset.exists_subset_card_eq hle)).1
    · exact Finset.empty_subset _

private lemma buildForwardSys_sub_R {q n : ℕ} (F : FeasibleProfile q n) (i : ℕ) :
    (buildForwardSys F i).2.2 ⊆ (buildForwardSys F i).1 := by
  rcases i with _ | _ | k
  · simp [buildForwardSys]
  · rw [buildForwardSys]; dsimp only; split_ifs with hle
    · exact Finset.sdiff_subset
    · exact Finset.Subset.refl _
  · rw [buildForwardSys]; dsimp only; split_ifs with hle
    · exact Finset.sdiff_subset
    · exact Finset.Subset.refl _

private lemma buildForwardSys_disj {q n : ℕ} (F : FeasibleProfile q n) (i : ℕ) :
    Disjoint (buildForwardSys F i).2.1 (buildForwardSys F i).2.2 := by
  rcases i with _ | _ | k
  · simp [buildForwardSys]
  · rw [buildForwardSys]; dsimp only; split_ifs with hle
    · exact Finset.disjoint_sdiff
    · exact Finset.disjoint_empty_left _
  · rw [buildForwardSys]; dsimp only; split_ifs with hle
    · exact Finset.disjoint_sdiff
    · exact Finset.disjoint_empty_left _

private lemma buildForwardSys_union {q n : ℕ} (F : FeasibleProfile q n) (i : ℕ) :
    (buildForwardSys F i).2.1 ∪ (buildForwardSys F i).2.2 = (buildForwardSys F i).1 := by
  rcases i with _ | _ | k
  · rw [buildForwardSys]; simp
  · rw [buildForwardSys]
    dsimp only
    split_ifs with hle
    · exact Finset.union_sdiff_of_subset (Classical.choose_spec (Finset.exists_subset_card_eq hle)).1
    · simp
  · rw [buildForwardSys]
    dsimp only
    split_ifs with hle
    · exact Finset.union_sdiff_of_subset (Classical.choose_spec (Finset.exists_subset_card_eq hle)).1
    · simp

private lemma buildForwardSys_step_X {q n : ℕ} (F : FeasibleProfile q n) {i : ℕ} (hi2 : 2 ≤ i) :
    (buildForwardSys F i).1 =
      (Finset.Icc 1 (i - 1)).biUnion
        (fun a => wordConcat (buildForwardSys F a).2.1 (buildForwardSys F (i - a)).2.2) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  conv_lhs => rw [buildForwardSys]
  dsimp only
  have hatt : (Finset.Icc 1 (k + 2 - 1)).attach.biUnion
      (fun ⟨a, _⟩ => wordConcat (buildForwardSys F a).2.1 (buildForwardSys F (k + 2 - a)).2.2) =
      (Finset.Icc 1 (k + 2 - 1)).biUnion
      (fun a => wordConcat (buildForwardSys F a).2.1 (buildForwardSys F (k + 2 - a)).2.2) := by
    ext w; simp
  split_ifs <;> exact hatt

/-- Forward realization: every feasible integer profile `(ℓ, r)` for `(q, n)` with `n ≥ 2` is
realized by an explicit word-level `q`-ary non-overlapping code of length `n` and size `F.size`. -/
theorem exists_code_of_feasibleProfile {q n : ℕ} (hn : 2 ≤ n) (F : FeasibleProfile q n) :
    ∃ C : Finset (List (Fin q)), IsNonOverlappingCode q n C ∧ C.card = F.size := by
  classical
  let P : NestedPartition q n := {
    X := fun i => (buildForwardSys F i).1
    L := fun i => (buildForwardSys F i).2.1
    R := fun i => (buildForwardSys F i).2.2
    len_X := by
      intro i hi1 _
      induction' i using Nat.strong_induction_on with i ih
      by_cases h1 : i = 1
      · subst h1
        rw [buildForwardSys]
        dsimp only
        split_ifs
        · intro w hw; exact mem_allWords_iff.mp hw
        · intro w hw; exact mem_allWords_iff.mp hw
      · have hi2 : 2 ≤ i := by omega
        rw [buildForwardSys_step_X F hi2]
        intro w hw
        rw [Finset.mem_biUnion] at hw
        rcases hw with ⟨a, ha, hw_cat⟩
        rcases Finset.mem_Icc.mp ha with ⟨ha1, ha2⟩
        rcases mem_wordConcat.mp hw_cat with ⟨u, hu, v, hv, rfl⟩
        rw [List.length_append,
          ih a (by omega) ha1 (by omega) u (buildForwardSys_sub_L F a hu),
          ih (i - a) (by omega) (by omega) (by omega) v (buildForwardSys_sub_R F (i - a) hv)]
        omega
    sub_L := fun i _ _ => buildForwardSys_sub_L F i
    sub_R := fun i _ _ => buildForwardSys_sub_R F i
    disj_LR := fun i _ _ => buildForwardSys_disj F i
    union_LR := fun i _ _ => buildForwardSys_union F i
    step_X := fun i hi2 _ => buildForwardSys_step_X F hi2
  }
  have hcards : ∀ i, 1 ≤ i → i ≤ n - 1 → (P.L i).card = F.l i ∧ (P.R i).card = F.r i := by
    intro i hi1 hin
    induction' i using Nat.strong_induction_on with i ih
    by_cases h1 : i = 1
    · subst h1
      have hX1 : (allWords q 1).card = q := by simpa using card_allWords q 1
      have hle : F.l 1 ≤ (allWords q 1).card := by
        rw [hX1]
        have := F.level1_sum
        omega
      have hL1 : (P.L 1).card = F.l 1 := by
        change (buildForwardSys F 1).2.1.card = F.l 1
        rw [buildForwardSys]
        dsimp only
        simp only [hle, ↓reduceDIte]
        exact (Classical.choose_spec (Finset.exists_subset_card_eq hle)).2
      have hPX1 : (P.X 1).card = q := by
        change (buildForwardSys F 1).1.card = q
        rw [buildForwardSys]
        dsimp only
        split_ifs
        exact hX1
      have hsum : (P.L 1).card + (P.R 1).card = (P.X 1).card := by
        rw [← Finset.card_union_of_disjoint (P.disj_LR 1 (le_refl 1) hin),
          P.union_LR 1 (le_refl 1) hin]
      have := F.level1_sum
      exact ⟨hL1, by omega⟩
    · have hi2 : 2 ≤ i := by omega
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
      have hXcard : (P.X (k + 2)).card = F.l (k + 2) + F.r (k + 2) := by
        rw [P.card_X_eq hi2 (by omega), F.level_step (k + 2) hi2 hin]
        apply Finset.sum_congr rfl
        intro a ha
        rcases Finset.mem_Icc.mp ha with ⟨ha1, ha2⟩
        rw [(ih a (by omega) ha1 (by omega)).1, (ih (k + 2 - a) (by omega) (by omega) (by omega)).2]
      have hatt_eq : ((Finset.Icc 1 (k + 2 - 1)).attach.biUnion
          (fun ⟨a, _⟩ => wordConcat (buildForwardSys F a).2.1 (buildForwardSys F (k + 2 - a)).2.2)) =
          P.X (k + 2) := by
        change _ = (buildForwardSys F (k + 2)).1
        rw [buildForwardSys_step_X F hi2]
        ext w; simp
      have hle' : F.l (k + 2) ≤ ((Finset.Icc 1 (k + 2 - 1)).attach.biUnion
          (fun ⟨a, _⟩ => wordConcat (buildForwardSys F a).2.1 (buildForwardSys F (k + 2 - a)).2.2)).card := by
        rw [hatt_eq]; omega
      have hLi : (P.L (k + 2)).card = F.l (k + 2) := by
        change (buildForwardSys F (k + 2)).2.1.card = F.l (k + 2)
        conv_lhs => rw [buildForwardSys]
        dsimp only
        simp only [hle', ↓reduceDIte]
        exact (Classical.choose_spec (Finset.exists_subset_card_eq hle')).2
      have hsum : (P.L (k + 2)).card + (P.R (k + 2)).card = (P.X (k + 2)).card := by
        rw [← Finset.card_union_of_disjoint (P.disj_LR (k + 2) hi1 hin),
          P.union_LR (k + 2) hi1 hin]
      exact ⟨hLi, by omega⟩
  refine ⟨P.X n, P.isNonOverlappingCode_X_n hn, ?_⟩
  rw [P.card_X_eq hn (le_refl n)]
  unfold FeasibleProfile.size
  apply Finset.sum_congr rfl
  intro a ha
  rcases Finset.mem_Icc.mp ha with ⟨ha1, ha2⟩
  rw [(hcards a ha1 ha2).1, (hcards (n - a) (by omega) (by omega)).2]

lemma blackburnBound_le_maxNonOverlappingCard {q n : ℕ} (hn : 2 ≤ n) :
    blackburnBound n q ≤ maxNonOverlappingCard q n := by
  rw [blackburnBound_le_iff]
  intro s hs1 hsq
  obtain ⟨C, hC, hcard⟩ :=
    exists_code_of_feasibleProfile hn (FeasibleProfile.ofBlackburnSplit q n s hn hs1 hsq)
  rw [← FeasibleProfile.size_ofBlackburnSplit q n s hn hs1 hsq, ← hcard]
  exact card_le_maxNonOverlappingCard hC

/-- Concatenation of a list of word blocks. -/
private def catBlocks {α : Type*} : List (List α) → List α
  | [] => []
  | b :: bs => b ++ catBlocks bs

private lemma catBlocks_append {α : Type*} (xs ys : List (List α)) :
    catBlocks (xs ++ ys) = catBlocks xs ++ catBlocks ys := by
  induction' xs with x xs ih
  · rfl
  · simp [catBlocks, ih, List.append_assoc]

private lemma catBlocks_map_singleton {α : Type*} (w : List α) :
    catBlocks (w.map fun a => [a]) = w := by
  induction' w with a rest ih
  · rfl
  · simp [catBlocks, ih]

/-- Recursive level decomposition of an arbitrary code `C ⊆ Σ_q^n` into `(X_i, L_i, R_i)`. -/
noncomputable def buildConverseSys {q : ℕ} (n : ℕ) (C : Finset (List (Fin q))) :
    ℕ → Finset (List (Fin q)) × Finset (List (Fin q)) × Finset (List (Fin q))
  | 0 => (∅, ∅, ∅)
  | 1 =>
    let X1 := allWords q 1
    let L1 := X1.filter fun u => ∃ c ∈ C, u.length < n ∧ u <+: c
    (X1, L1, X1 \ L1)
  | k + 2 =>
    let i := k + 2
    let Xi := (Finset.Icc 1 (i - 1)).attach.biUnion fun ⟨a, ha⟩ =>
      have _ : a < i := by have := (Finset.mem_Icc.mp ha).2; omega
      have _ : i - a < i := by have := (Finset.mem_Icc.mp ha).1; omega
      wordConcat (buildConverseSys n C a).2.1 (buildConverseSys n C (i - a)).2.2
    let Li := Xi.filter fun u => ∃ c ∈ C, u.length < n ∧ u <+: c
    (Xi, Li, Xi \ Li)
termination_by i => i

private lemma buildConverseSys_sub_L {q : ℕ} (n : ℕ) (C : Finset (List (Fin q))) (i : ℕ) :
    (buildConverseSys n C i).2.1 ⊆ (buildConverseSys n C i).1 := by
  rcases i with _ | _ | k
  · simp [buildConverseSys]
  · rw [buildConverseSys]; exact Finset.filter_subset _ _
  · rw [buildConverseSys]; exact Finset.filter_subset _ _

private lemma buildConverseSys_sub_R {q : ℕ} (n : ℕ) (C : Finset (List (Fin q))) (i : ℕ) :
    (buildConverseSys n C i).2.2 ⊆ (buildConverseSys n C i).1 := by
  rcases i with _ | _ | k
  · simp [buildConverseSys]
  · rw [buildConverseSys]; exact Finset.sdiff_subset
  · rw [buildConverseSys]; exact Finset.sdiff_subset

private lemma buildConverseSys_disj {q : ℕ} (n : ℕ) (C : Finset (List (Fin q))) (i : ℕ) :
    Disjoint (buildConverseSys n C i).2.1 (buildConverseSys n C i).2.2 := by
  rcases i with _ | _ | k
  · simp [buildConverseSys]
  · rw [buildConverseSys]; exact Finset.disjoint_sdiff
  · rw [buildConverseSys]; exact Finset.disjoint_sdiff

private lemma buildConverseSys_union {q : ℕ} (n : ℕ) (C : Finset (List (Fin q))) (i : ℕ) :
    (buildConverseSys n C i).2.1 ∪ (buildConverseSys n C i).2.2 = (buildConverseSys n C i).1 := by
  rcases i with _ | _ | k
  · rw [buildConverseSys]; simp
  · rw [buildConverseSys]; exact Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  · rw [buildConverseSys]; exact Finset.union_sdiff_of_subset (Finset.filter_subset _ _)

private lemma buildConverseSys_step_X {q : ℕ} (n : ℕ) (C : Finset (List (Fin q))) {i : ℕ} (hi2 : 2 ≤ i) :
    (buildConverseSys n C i).1 =
      (Finset.Icc 1 (i - 1)).biUnion
        (fun a => wordConcat (buildConverseSys n C a).2.1 (buildConverseSys n C (i - a)).2.2) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  conv_lhs => rw [buildConverseSys]
  ext w; simp

private lemma buildConverseSys_mem_L_iff {q : ℕ} (n : ℕ) (C : Finset (List (Fin q)))
    {i : ℕ} (hi1 : 1 ≤ i) {u : List (Fin q)} (hu : u ∈ (buildConverseSys n C i).1) :
    u ∈ (buildConverseSys n C i).2.1 ↔ ∃ c ∈ C, u.length < n ∧ u <+: c := by
  rcases i with _ | _ | k
  · omega
  · revert hu; rw [buildConverseSys]; intro hu
    dsimp only at hu ⊢
    simp only [Finset.mem_filter, hu, true_and]
  · revert hu; rw [buildConverseSys]; intro hu
    dsimp only at hu ⊢
    simp only [Finset.mem_filter, hu, true_and]

/-- Converse decomposition (Fimmel et al. 2023; Stanovnik–Moškon–Mraz 2024; Blackburn 2026):
every nonempty `q`-ary non-overlapping code `C` of length `n ≥ 2` (with `q ≥ 2`) is contained in
its nested-partition closure `X_n`, giving a feasible integer profile `F` with `|C| ≤ F.size`. -/
theorem exists_feasibleProfile_ge_card {q n : ℕ} (_hq : 2 ≤ q) (hn : 2 ≤ n)
    {C : Finset (List (Fin q))} (hC : IsNonOverlappingCode q n C) (hne : C.Nonempty) :
    ∃ F : FeasibleProfile q n, C.card ≤ F.size := by
  classical
  let P : NestedPartition q n := {
    X := fun i => (buildConverseSys n C i).1
    L := fun i => (buildConverseSys n C i).2.1
    R := fun i => (buildConverseSys n C i).2.2
    len_X := by
      intro i hi1 _
      induction' i using Nat.strong_induction_on with i ih
      by_cases h1 : i = 1
      · subst h1
        rw [buildConverseSys]
        intro w hw; exact mem_allWords_iff.mp hw
      · have hi2 : 2 ≤ i := by omega
        rw [buildConverseSys_step_X n C hi2]
        intro w hw
        rw [Finset.mem_biUnion] at hw
        rcases hw with ⟨a, ha, hw_cat⟩
        rcases Finset.mem_Icc.mp ha with ⟨ha1, ha2⟩
        rcases mem_wordConcat.mp hw_cat with ⟨u, hu, v, hv, rfl⟩
        rw [List.length_append,
          ih a (by omega) ha1 (by omega) u (buildConverseSys_sub_L n C a hu),
          ih (i - a) (by omega) (by omega) (by omega) v (buildConverseSys_sub_R n C (i - a) hv)]
        omega
    sub_L := fun i _ _ => buildConverseSys_sub_L n C i
    sub_R := fun i _ _ => buildConverseSys_sub_R n C i
    disj_LR := fun i _ _ => buildConverseSys_disj n C i
    union_LR := fun i _ _ => buildConverseSys_union n C i
    step_X := fun i hi2 _ => buildConverseSys_step_X n C hi2
  }
  have hX1_eq : P.X 1 = allWords q 1 := by
    change (buildConverseSys n C 1).1 = allWords q 1
    rw [buildConverseSys]
  have hX1_card : (P.X 1).card = q := by
    rw [hX1_eq]; simpa using card_allWords q 1
  have hL_iff : ∀ i, 1 ≤ i → ∀ u ∈ P.X i,
      u ∈ P.L i ↔ ∃ c ∈ C, u.length < n ∧ u <+: c :=
    fun i hi1 _ hu => buildConverseSys_mem_L_iff n C hi1 hu
  have hC_sub_Xn : C ⊆ P.X n := by
    intro w hwC
    have hw_len : w.length = n := hC.1 w hwC
    have hmerge : ∀ k : ℕ, 2 ≤ k →
        (∃ blks : List (List (Fin q)),
          blks.length = k ∧ catBlocks blks = w ∧
          ∀ b ∈ blks, 1 ≤ b.length ∧ b.length ≤ n - 1 ∧ b ∈ P.X b.length) →
        w ∈ P.X n := by
      intro k
      induction' k using Nat.strong_induction_on with k ih
      intro hk2 ⟨blks, hblen, hbjoin, hball⟩
      by_cases hk_eq2 : k = 2
      · rcases blks with _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩ <;> try (simp [hk_eq2] at hblen)
        simp only [catBlocks, List.append_nil] at hbjoin
        have hb1_prop := hball b1 (by simp)
        have hb2_prop := hball b2 (by simp)
        have hsum_len : b1.length + b2.length = n := by
          rw [← List.length_append, hbjoin, hw_len]
        have hb1_L : b1 ∈ P.L b1.length := by
          rw [hL_iff b1.length hb1_prop.1 b1 hb1_prop.2.2]
          exact ⟨w, hwC, by omega, ⟨b2, hbjoin⟩⟩
        have hb2_R : b2 ∈ P.R b2.length := by
          have hunion := P.union_LR b2.length hb2_prop.1 hb2_prop.2.1
          rcases Finset.mem_union.mp (hunion.symm ▸ hb2_prop.2.2) with hL | hR
          · exfalso
            rcases (hL_iff b2.length hb2_prop.1 b2
              (P.sub_L _ hb2_prop.1 hb2_prop.2.1 hL)).mp hL with ⟨c, hcC, hlt_c, hpre_c⟩
            have hb2_ne : b2 ≠ [] := List.length_pos_iff.mp (by omega)
            exact hC.2 c hcC w hwC ⟨b2, hb2_ne,
              by rw [hC.1 c hcC]; exact hlt_c, hpre_c, ⟨b1, hbjoin⟩⟩
          · exact hR
        rw [P.step_X n hn (le_refl n), Finset.mem_biUnion]
        refine ⟨b1.length, Finset.mem_Icc.mpr ⟨hb1_prop.1, hb1_prop.2.1⟩, ?_⟩
        have h2len : n - b1.length = b2.length := by omega
        rw [h2len]
        exact mem_wordConcat.mpr ⟨b1, hb1_L, b2, hb2_R, hbjoin⟩
      · have hk3 : 3 ≤ k := by omega
        have hfirst_L : ∀ b0 tail, blks = b0 :: tail → b0 ∈ P.L b0.length := by
          intro b0 tail hcons
          have hb0 := hball b0 (by rw [hcons]; simp)
          rw [hL_iff b0.length hb0.1 b0 hb0.2.2]
          refine ⟨w, hwC, by omega, ⟨catBlocks tail, ?_⟩⟩
          rw [← hbjoin, hcons, catBlocks]
        have hlast_R : ∀ init blast, blks = init ++ [blast] → blast ∈ P.R blast.length := by
          intro init blast hsnoc
          have hbl := hball blast (by rw [hsnoc]; simp)
          have hunion := P.union_LR blast.length hbl.1 hbl.2.1
          rcases Finset.mem_union.mp (hunion.symm ▸ hbl.2.2) with hL | hR
          · exfalso
            rcases (hL_iff blast.length hbl.1 blast
              (P.sub_L _ hbl.1 hbl.2.1 hL)).mp hL with ⟨c, hcC, hlt_c, hpre_c⟩
            have hsuf_w : blast <:+ w := by
              refine ⟨catBlocks init, ?_⟩
              simp only [← hbjoin, hsnoc, catBlocks_append, catBlocks, List.append_nil]
            have hbl_ne : blast ≠ [] := List.length_pos_iff.mp (by omega)
            exact hC.2 c hcC w hwC ⟨blast, hbl_ne,
              by rw [hC.1 c hcC]; exact hlt_c, hpre_c, hsuf_w⟩
          · exact hR
        have htrans : ∀ (xs : List (List (Fin q))),
            2 ≤ xs.length →
            (∀ b ∈ xs, b ∈ P.L b.length ∨ b ∈ P.R b.length) →
            (∀ h t, xs = h :: t → h ∈ P.L h.length) →
            (∀ init l, xs = init ++ [l] → l ∈ P.R l.length) →
            ∃ pref suf u v, xs = pref ++ [u, v] ++ suf ∧
              u ∈ P.L u.length ∧ v ∈ P.R v.length := by
          intro xs
          induction' xs with x rest ih_xs
          · intro hlen; simp at hlen
          · intro hlen hall hhd hlst
            rcases rest with _ | ⟨y, tail⟩
            · simp at hlen
            · have hxL : x ∈ P.L x.length := hhd x (y :: tail) rfl
              rcases hall y (by simp) with hyL | hyR
              · rcases tail with _ | ⟨z, tail'⟩
                · have hyR' : y ∈ P.R y.length := hlst [x] y rfl
                  exact ⟨[], [], x, y, rfl, hxL, hyR'⟩
                · obtain ⟨pref, suf, u, v, heq, huL, hvR⟩ :=
                    ih_xs (by simp) (fun b hb => hall b (List.mem_cons_of_mem _ hb))
                      (fun h t hcons => by cases hcons; exact hyL)
                      (fun init l hsnoc => hlst (x :: init) l (by simp [hsnoc]))
                  refine ⟨x :: pref, suf, u, v, ?_, huL, hvR⟩
                  simp [heq]
              · exact ⟨[], tail, x, y, rfl, hxL, hyR⟩
        obtain ⟨pref, suf, u, v, hblks_eq, huL, hvR⟩ :=
          htrans blks (by omega)
            (fun b hb => Finset.mem_union.mp
              ((P.union_LR b.length (hball b hb).1 (hball b hb).2.1).symm ▸ (hball b hb).2.2))
            hfirst_L hlast_R
        let blks' := pref ++ [u ++ v] ++ suf
        apply ih (k - 1) (by omega) (by omega)
        refine ⟨blks', ?_, ?_, ?_⟩
        · have := congrArg List.length hblks_eq
          simp only [blks', List.length_append, List.length_cons, List.length_nil] at this ⊢
          omega
        · have hcat1 : catBlocks blks = catBlocks pref ++ (u ++ (v ++ catBlocks suf)) := by
            simp only [hblks_eq, catBlocks_append, catBlocks, List.append_nil, List.append_assoc]
          have hcat2 : catBlocks blks' = catBlocks pref ++ (u ++ (v ++ catBlocks suf)) := by
            simp only [blks', catBlocks_append, catBlocks, List.append_nil, List.append_assoc]
          rw [hcat2, ← hcat1, hbjoin]
        · intro b hb
          simp only [blks', List.append_assoc, List.mem_append, List.mem_singleton] at hb
          rcases hb with hpref | rfl | hsuf
          · exact hball b (by rw [hblks_eq]; simp [hpref])
          · have hu_p := hball u (by rw [hblks_eq]; simp)
            have hv_p := hball v (by rw [hblks_eq]; simp)
            have hother_pos : 1 ≤ (catBlocks pref).length + (catBlocks suf).length := by
              have hlen_ps : pref.length + suf.length = k - 2 := by
                have := congrArg List.length hblks_eq
                simp only [List.length_append, List.length_cons, List.length_nil] at this
                omega
              by_cases hp : pref = []
              · have hsne : suf ≠ [] := by
                  intro hs; subst hp hs; simp at hlen_ps; omega
                rcases List.exists_cons_of_ne_nil hsne with ⟨s0, srest, hs_eq⟩
                have hs0_p := hball s0 (by rw [hblks_eq, hs_eq]; simp)
                rw [hs_eq, catBlocks, List.length_append]
                omega
              · rcases List.exists_cons_of_ne_nil hp with ⟨p0, prest, hp_eq⟩
                have hp0_p := hball p0 (by rw [hblks_eq, hp_eq]; simp)
                rw [hp_eq, catBlocks, List.length_append]
                omega
            have huv_tot :
                (catBlocks pref).length + (u ++ v).length + (catBlocks suf).length = n := by
              have hcat1 : catBlocks blks = catBlocks pref ++ (u ++ (v ++ catBlocks suf)) := by
                simp only [hblks_eq, catBlocks_append, catBlocks, List.append_nil, List.append_assoc]
              have := congrArg List.length (hcat1.symm.trans hbjoin)
              simp only [List.length_append, hw_len] at this
              rw [List.length_append]
              omega
            have huv_ge2 : 2 ≤ (u ++ v).length := by rw [List.length_append]; omega
            have huv_le : (u ++ v).length ≤ n - 1 := by omega
            refine ⟨by omega, huv_le, ?_⟩
            rw [P.step_X (u ++ v).length huv_ge2 (by omega), Finset.mem_biUnion]
            refine ⟨u.length, Finset.mem_Icc.mpr ⟨hu_p.1, by rw [List.length_append]; omega⟩, ?_⟩
            have hsub : (u ++ v).length - u.length = v.length := by
              rw [List.length_append]; omega
            rw [hsub]
            exact mem_wordConcat.mpr ⟨u, huL, v, hvR, rfl⟩
          · exact hball b (by rw [hblks_eq]; simp [hsuf])
    apply hmerge n hn
    refine ⟨w.map fun a => [a], by simp [hw_len], catBlocks_map_singleton w, ?_⟩
    intro b hb
    rcases List.mem_map.mp hb with ⟨a, _, rfl⟩
    refine ⟨by simp, by simp; omega, ?_⟩
    simp only [List.length_singleton, hX1_eq, mem_allWords_iff]
  rcases hne with ⟨c0, hc0⟩
  have hc0_len : c0.length = n := hC.1 c0 hc0
  have hc0_ne : c0 ≠ [] := by intro h; simp [h] at hc0_len; omega
  have hL1_pos : 1 ≤ (P.L 1).card := by
    apply Finset.card_pos.mpr
    refine ⟨c0.take 1, ?_⟩
    have hmemX1 : c0.take 1 ∈ P.X 1 := by
      rw [hX1_eq, mem_allWords_iff]
      simp [hc0_len]; omega
    rw [hL_iff 1 (le_refl 1) _ hmemX1]
    exact ⟨c0, hc0, by simp [hc0_len]; omega, List.take_prefix 1 c0⟩
  have hR1_pos : 1 ≤ (P.R 1).card := by
    apply Finset.card_pos.mpr
    refine ⟨[c0.getLast hc0_ne], ?_⟩
    have hmemX1 : [c0.getLast hc0_ne] ∈ P.X 1 := by
      rw [hX1_eq, mem_allWords_iff]; simp
    have hun := P.union_LR 1 (le_refl 1) (by omega)
    rcases Finset.mem_union.mp (hun.symm ▸ hmemX1) with hL | hR
    · exfalso
      rcases (hL_iff 1 (le_refl 1) _ (P.sub_L 1 (le_refl 1) (by omega) hL)).mp hL
        with ⟨c, hcC, _, hpre_c⟩
      have hsuf_c0 : [c0.getLast hc0_ne] <:+ c0 :=
        ⟨c0.dropLast, List.dropLast_append_getLast hc0_ne⟩
      exact hC.2 c hcC c0 hc0 ⟨[c0.getLast hc0_ne], by simp,
        by rw [hC.1 c hcC]; simp; omega, hpre_c, hsuf_c0⟩
    · exact hR
  let F : FeasibleProfile q n := {
    l := fun i => (P.L i).card
    r := fun i => (P.R i).card
    l1_pos := hL1_pos
    r1_pos := hR1_pos
    level1_sum := by
      rw [← Finset.card_union_of_disjoint (P.disj_LR 1 (le_refl 1) (by omega)),
        P.union_LR 1 (le_refl 1) (by omega), hX1_card]
    level_step := by
      intro i hi2 hin
      rw [← Finset.card_union_of_disjoint (P.disj_LR i (by omega) hin),
        P.union_LR i (by omega) hin, P.card_X_eq hi2 (by omega)]
  }
  refine ⟨F, ?_⟩
  calc
    C.card ≤ (P.X n).card := Finset.card_le_card hC_sub_Xn
    _ = F.size := P.card_X_eq hn (le_refl n)

/-- Master combinatorial reduction: for `q ≥ 2` and `n ≥ 2`, `S_n(q) ≤ M` holds whenever
every feasible integer profile `F` with `F.r 1 ≤ F.l 1` satisfies `F.size ≤ M`. -/
theorem maxNonOverlappingCard_le_of_profile_bound {q n M : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n)
    (hbound : ∀ F : FeasibleProfile q n, F.r 1 ≤ F.l 1 → F.size ≤ M) :
    maxNonOverlappingCard q n ≤ M := by
  obtain ⟨C, hC, hcard⟩ := exists_maxNonOverlappingCode q n
  rw [← hcard]
  by_cases hne : C.Nonempty
  · obtain ⟨F, hF⟩ := exists_feasibleProfile_ge_card hq hn hC hne
    by_cases hle : F.r 1 ≤ F.l 1
    · exact hF.trans (hbound F hle)
    · rw [← F.size_symm] at hF
      exact hF.trans (hbound F.symm (by dsimp [FeasibleProfile.symm]; omega))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le M

theorem maxNonOverlappingCard_eq_of_profile_bound {q n M : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n)
    (hachieves : ∃ F : FeasibleProfile q n, F.size = M)
    (hbound : ∀ F : FeasibleProfile q n, F.r 1 ≤ F.l 1 → F.size ≤ M) :
    maxNonOverlappingCard q n = M := by
  apply le_antisymm (maxNonOverlappingCard_le_of_profile_bound hq hn hbound)
  rcases hachieves with ⟨F, rfl⟩
  obtain ⟨C, hC, hcard⟩ := exists_code_of_feasibleProfile hn F
  rw [← hcard]
  exact card_le_maxNonOverlappingCard hC

end TruthMines.NonOverlappingCodes
