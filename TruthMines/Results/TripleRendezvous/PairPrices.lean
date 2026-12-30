module

public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.FieldSimp
public import TruthMines.Core.Automata.SubsetReset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Prices for pairs

We add a surcharge to the cost of a cell according to its merging time.
A letter can increase that time by at most one. Exempt every level that
can be the merging time of a pair incident to a vertex of small degree.
This costs at most `n D` levels. At the remaining levels a small relative
increase suffices to make the price of a slow pair equal to that of two
singletons.
-/

@[expose] public section

open TruthMines.Core.Automata Finset

open TruthMines.Core.Automata.SubsetReset

namespace TruthMines.Results.TripleRendezvous.Pricing

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {B D b m : ℕ}

/-- The surcharge is zero up to time `n` and equal to the base cost from
time `B` on. A positive increase requires a high degree at both endpoints. -/
structure Prices (A : Automaton Q α) (B D b : ℕ) where
  fee : ℕ → ℚ
  nonneg : ∀ t, 0 ≤ fee t
  bound : ∀ t, fee t ≤ 64 * Fintype.card Q
  cheap : ∀ {t}, t ≤ Fintype.card Q → fee t = 0
  full : ∀ {t}, B ≤ t → fee t = 64 * Fintype.card Q
  step : ∀ {s t}, t ≤ s + 1 → fee s < fee t →
    b * (fee t - fee s) ≤ 1 + fee s ∧
    ∀ x y : Q, x ≠ y → time A {x,y} = s → D ≤ A.mergeDeg B x

/-- Exclude the early levels and the merging times at low-degree vertices. -/
private noncomputable def skipped (A : Automaton Q α) (B D : ℕ) : Finset ℕ :=
  range (Fintype.card Q) ∪ univ.biUnion fun x : Q =>
    if A.mergeDeg B x < D then
      (A.mergeNeighbors B x).image (fun y => time A {x,y})
    else ∅

private lemma skipped_bound :
    #(skipped A B D) ≤ Fintype.card Q + Fintype.card Q * D := by
  unfold skipped
  refine (card_union_le _ _).trans (Nat.add_le_add (card_range _).le ?_)
  refine card_biUnion_le.trans ?_
  rw [← card_univ (α := Q)]
  apply sum_le_card_nsmul
  intro x _
  split
  · exact card_image_le.trans (le_of_lt (by assumption : A.mergeDeg B x < D))
  · simp

private lemma skip_low (hs : A.IsSynchronizing) {x y : Q} (hne : x ≠ y)
    (ht : time A {x,y} ≤ B) (hd : A.mergeDeg B x < D) :
    time A {x,y} ∈ skipped A B D := by
  refine mem_union_right _ (mem_biUnion.mpr ⟨x, mem_univ _, ?_⟩)
  rw [ite_eq_left hd]
  exact mem_image.mpr ⟨y, A.mem_mergeNeighbors.mpr
    (edge hs ht (by simp) (by simp) hne), rfl⟩

private lemma level_step (E : Finset ℕ) {s t : ℕ} (ht : t ≤ s + 1)
    (h : #(range s \ E) < #(range t \ E)) :
    #(range t \ E) ≤ #(range s \ E) + 1 ∧ s ∉ E := by
  have sub : range t \ E ⊆ insert s (range s \ E) := by
    intro i hi
    obtain ⟨hi, hne⟩ := mem_sdiff.mp hi
    have := mem_range.mp hi
    by_cases he : i = s
    · exact mem_insert.mpr (.inl he)
    · exact mem_insert.mpr (.inr (mem_sdiff.mpr ⟨mem_range.mpr (by omega), hne⟩))
  refine ⟨(card_le_card sub).trans (card_insert_le _ _), fun hs => ?_⟩
  apply h.not_ge
  apply card_le_card
  intro i hi
  exact (mem_insert.mp (sub hi)).resolve_left fun he =>
    (mem_sdiff.mp hi).2 (he.symm ▸ hs)

omit [DecidableEq Q] in
private lemma power_bound (hb : 0 < b) (hm : Fintype.card Q ≤ 2 ^ m)
    {r : ℕ} (hr : b * (m + 7) ≤ r) :
    64 * (Fintype.card Q : ℚ) ≤ (1 + 1 / (b : ℚ)) ^ r - 1 := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hq : (1 : ℚ) ≤ 1 + 1 / (b : ℚ) := by simp
  have hp : (2 : ℚ) ≤ (1 + 1 / (b : ℚ)) ^ b := by
    refine le_trans ?_ (one_add_mul_le_pow (a := 1 / (b : ℚ)) (by linarith) b)
    rw [mul_one_div, div_self hb'.ne']
    norm_num
  have h := pow_le_pow_right₀ hq hr
  rw [pow_mul] at h
  have he := (pow_le_pow_left₀ (by norm_num) hp (m + 7)).trans h
  rw [pow_add] at he
  have hm' : (Fintype.card Q : ℚ) ≤ (2 : ℚ) ^ m := by exact_mod_cast hm
  have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ m := one_le_pow₀ (by norm_num)
  norm_num at he ⊢
  linarith

/-- Construct the profile by exponentiating the number of unskipped levels. -/
lemma prices_exist (hs : A.IsSynchronizing) (hb : 0 < b)
    (hm : Fintype.card Q ≤ 2 ^ m)
    (hB : Fintype.card Q + Fintype.card Q * D + b * (m + 7) ≤ B) :
    Nonempty (Prices A B D b) := by
  let E := skipped A B D
  let r (t : ℕ) := #(range t \ E)
  let q : ℚ := 1 + 1 / (b : ℚ)
  let L : ℚ := 64 * Fintype.card Q
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hq : 1 ≤ q := by simp [q]
  have hL : 0 ≤ L := by unfold L; positivity
  have full (t : ℕ) (ht : B ≤ t) : min L (q ^ r t - 1) = L := by
    apply min_eq_left
    apply power_bound hb hm
    have he : E.card ≤ Fintype.card Q + Fintype.card Q * D := skipped_bound
    have hcard := card_le_card_sdiff_add_card (s := range t) (t := E)
    rw [card_range] at hcard
    unfold r
    omega
  refine ⟨⟨fun t => min L (q ^ r t - 1), fun t =>
    le_min hL (sub_nonneg.mpr (one_le_pow₀ hq)), fun _ => min_le_left _ _,
    ?_, fun {t} => full t, ?_⟩⟩
  · intro t ht
    have he : range t ⊆ E := (range_subset_range.mpr ht).trans (subset_union_left)
    have hz : r t = 0 := card_eq_zero.mpr (sdiff_eq_empty_iff_subset.mpr he)
    simp only [hz, pow_zero, sub_self, min_eq_right hL]
  · intro s t ht hlt
    have hr : r s < r t := by
      by_contra! h
      exact hlt.not_ge (min_le_min le_rfl (sub_le_sub (pow_le_pow_right₀ hq h) le_rfl))
    have hsmall : q ^ r s - 1 < L := by
      by_contra! h
      rw [min_eq_left h] at hlt
      exact hlt.not_ge (min_le_left _ _)
    obtain ⟨hstep, hfree⟩ := level_step E ht hr
    constructor
    · rw [min_eq_right hsmall.le]
      have hpow : q ^ r t ≤ q ^ (r s + 1) := pow_le_pow_right₀ hq hstep
      have hh : min L (q ^ r t - 1) ≤ q ^ (r s + 1) - 1 :=
        (min_le_right _ _).trans (sub_le_sub hpow le_rfl)
      refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub hh le_rfl) hb'.le) ?_
      rw [pow_succ]
      change (b : ℚ) * (q ^ r s * (1 + 1 / (b : ℚ)) - 1 - (q ^ r s - 1)) ≤ _
      field_simp
      linarith
    · intro x y hxy he
      by_contra! h
      have hsb : s < B := by
        by_contra! h'
        rw [full _ h'] at hlt
        exact hlt.not_ge (min_le_left _ _)
      exact hfree (he ▸ skip_low hs hxy (he.le.trans hsb.le) h)

end TruthMines.Results.TripleRendezvous.Pricing
