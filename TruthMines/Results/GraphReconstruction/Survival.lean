module

public import TruthMines.Results.GraphReconstruction.Statement
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Disjoint two-edge tests under random overwrites

A test survives if neither of its two edge locations is offered to the
adversary. For a generating function with base in (0,1], a single uniform
draw is bounded by the independent thinning formula. This estimate iterates
both with and without replacement.
-/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace TruthMines.Results.GraphReconstruction

variable {ι α : Type*} {T : Finset ι} {F : ι → Finset α} {ρ : ℝ}

/-- Positions all of whose required locations avoid S. -/
def live (T : Finset ι) (F : ι → Finset α) (S : Finset α) : Finset ι :=
  T.filter fun i => Disjoint (F i) S

theorem mem_live {i : ι} {S : Finset α} : i ∈ live T F S ↔ i ∈ T ∧ Disjoint (F i) S :=
  mem_filter

private theorem lost_at_most_one (hp : (T : Set ι).PairwiseDisjoint F)
    (S : Finset α) (e : α) :
    (live T F S).card ≤ (live T F (insert e S)).card + 1 := by
  by_cases h : ∃ i ∈ live T F S, e ∈ F i
  · obtain ⟨i, hi, he⟩ := h
    apply le_trans _ (card_insert_le i _)
    apply card_le_card
    intro j hj
    by_cases hij : i = j
    · exact mem_insert.mpr (.inl hij.symm)
    obtain ⟨hj, hd⟩ := mem_filter.mp hj
    exact mem_insert_of_mem (mem_filter.mpr ⟨hj, disjoint_insert_right.mpr
      ⟨disjoint_left.mp (hp (mem_filter.mp hi).1 hj hij) he, hd⟩⟩)
  · apply le_trans _ (Nat.le_succ _)
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1, disjoint_insert_right.mpr
      ⟨fun hje => h ⟨j, hj, hje⟩, (mem_filter.mp hj).2⟩⟩

private theorem one_draw (hp : (T : Set ι).PairwiseDisjoint F)
    (hf : ∀ i ∈ T, (F i).card ≤ 2) (S E : Finset α) (he : 0 < E.card)
    (hρ : 0 < ρ) (hr : ρ ≤ 1) :
    (∑ e ∈ E, ρ ^ (live T F (insert e S)).card) ≤
      E.card * (1 - (1 - ρ) * (1 - 2 / E.card)) ^ (live T F S).card := by
  let R := live T F S
  let B := R.biUnion F
  let u := (1 - ρ) / ρ
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hr) hρ.le
  have hcard : (E.filter fun e => e ∈ B).card ≤ 2 * R.card := by
    calc
      _ ≤ B.card := card_le_card fun _ h => (mem_filter.mp h).2
      _ ≤ ∑ j ∈ R, (F j).card := card_biUnion_le
      _ ≤ ∑ _j ∈ R, 2 := sum_le_sum fun i hi => hf _ (mem_filter.mp hi).1
      _ = _ := by simp [Nat.mul_comm]
  have hsum (e : α) : ρ ^ (live T F (insert e S)).card ≤
      ρ ^ R.card * (1 + if e ∈ B then u else 0) := by
    by_cases hb : e ∈ B
    · rw [ite_eq_left hb, show 1 + u = 1 / ρ by unfold u; field_simp; ring,
        ← mul_div_assoc, mul_one, le_div_iff₀ hρ, ← pow_succ]
      exact pow_le_pow_of_le_one hρ.le hr (lost_at_most_one hp S e)
    · rw [ite_eq_right hb, add_zero, mul_one]
      apply pow_le_pow_of_le_one hρ.le hr
      apply card_le_card
      intro i hi
      have hni : e ∉ F i := fun hem => hb (mem_biUnion.mpr ⟨i, hi, hem⟩)
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, disjoint_insert_right.mpr
        ⟨hni, (mem_filter.mp hi).2⟩⟩
  have hE : (0 : ℝ) < E.card := by exact_mod_cast he
  let a := 2 * u / E.card
  have ha : 0 ≤ a := by unfold a; positivity
  calc
    _ ≤ ∑ e ∈ E, ρ ^ R.card * (1 + if e ∈ B then u else 0) :=
      sum_le_sum fun e _ => hsum e
    _ = ρ ^ R.card * (E.card + (E.filter fun e => e ∈ B).card * u) := by
      rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
        nsmul_eq_mul, mul_one]
    _ ≤ ρ ^ R.card * (E.card + (2 * (R.card : ℝ)) * u) := by
      exact mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hu) _) (by positivity)
    _ = E.card * (ρ ^ R.card * (1 + R.card * a)) := by
      unfold a
      field_simp
    _ ≤ E.card * (ρ ^ R.card * (1 + a) ^ R.card) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (one_add_mul_le_pow (by linarith) _) (by positivity)) hE.le
    _ = _ := by
      rw [← mul_pow]
      have hbase : ρ * (1 + a) = 1 - (1 - ρ) * (1 - 2 / E.card) := by
        unfold a u
        field_simp
        ring
      rw [hbase]

private theorem update_range {M : ℕ} (hm : 2 ≤ M) (hρ : 0 < ρ) (hr : ρ ≤ 1) :
    0 < 1 - (1 - ρ) * (1 - 2 / M) ∧ 1 - (1 - ρ) * (1 - 2 / M) ≤ 1 := by
  have hm' : (2 : ℝ) ≤ M := by exact_mod_cast hm
  have he : (0 : ℝ) < M := by linarith
  have hl : 0 ≤ 1 - (2 : ℝ) / M := sub_nonneg.mpr (div_le_one_of_le₀ hm' he.le)
  have hu : 1 - (2 : ℝ) / M ≤ 1 := sub_le_self _ (by positivity)
  have h1 := mul_nonneg (sub_nonneg.mpr hr) hl
  have h2 := mul_le_of_le_one_right (sub_nonneg.mpr hr) hu
  constructor <;> linarith

private theorem drawn_cons {E : Finset α} {k : ℕ} (e : E) (s : Fin k → E) :
    drawn (Fin.cons e s) = insert e.val (drawn s) := by
  ext a
  simp only [drawn, mem_insert, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.cases
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨i.succ, rfl⟩

/-- Generating function bound for uniform independent draws with replacement. -/
theorem live_draws (hp : (T : Set ι).PairwiseDisjoint F)
    (hf : ∀ i ∈ T, (F i).card ≤ 2) {E : Finset α} (he : 2 ≤ E.card) (k : ℕ)
    (hρ : 0 < ρ) (hr : ρ ≤ 1) :
    (∑ s : Fin k → E, ρ ^ (live T F (drawn s)).card) ≤
      (E.card : ℝ) ^ k * (1 - (1 - ρ) * (1 - 2 / E.card) ^ k) ^ T.card := by
  induction k generalizing ρ with
  | zero =>
    have h0 (s : Fin 0 → E) : drawn s = ∅ := by simp [drawn]
    simp [h0, live]
  | succ k ih =>
    let f (s : Fin (k + 1) → E) := ρ ^ (live T F (drawn s)).card
    let r := 1 - (1 - ρ) * (1 - 2 / E.card)
    have hsum : ∑ s, f s =
        ∑ s : Fin k → E, ∑ e ∈ E, ρ ^ (live T F (insert e (drawn s))).card := by
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => ↥E)) f,
        Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_subtype E (p := (· ∈ E)) (fun _ => Iff.rfl)]
      refine sum_congr rfl fun e _ => ?_
      change ρ ^ (live T F (drawn (Fin.cons e s))).card = _
      rw [drawn_cons]
    have hr' := update_range he hρ hr
    calc
      _ = _ := hsum
      _ ≤ ∑ s : Fin k → E, E.card * r ^ (live T F (drawn s)).card :=
        sum_le_sum fun s _ => one_draw hp hf (drawn s) E (by omega) hρ hr
      _ = E.card * ∑ s : Fin k → E, r ^ (live T F (drawn s)).card := (mul_sum _ _ _).symm
      _ ≤ E.card * ((E.card : ℝ) ^ k * (1 - (1 - r) * (1 - 2 / E.card) ^ k) ^ T.card) :=
        mul_le_mul_of_nonneg_left (ih hr'.1 hr'.2) (by positivity)
      _ = _ := by
        unfold r
        rw [sub_sub_cancel, pow_succ' (E.card : ℝ), pow_succ' (1 - (2 : ℝ) / E.card),
          mul_assoc (1 - ρ), mul_assoc]

private theorem sum_insert (E : Finset α) (j : ℕ) (f : Finset α → ℝ) :
    (∑ S ∈ E.powersetCard j, ∑ e ∈ E \ S, f (insert e S)) =
      (j + 1 : ℝ) * ∑ S ∈ E.powersetCard (j + 1), f S := by
  have he : (∑ S ∈ E.powersetCard (j + 1), ∑ _e ∈ S, f S) =
      (j + 1 : ℝ) * ∑ S ∈ E.powersetCard (j + 1), f S := by
    rw [mul_sum]
    refine sum_congr rfl fun S hs => ?_
    rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hs).2]
    push_cast
    rfl
  rw [← he, sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.2 p.1, p.2⟩) (fun p _ => ⟨p.1.erase p.2, p.2⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨S, e⟩ hp
    obtain ⟨hs, he⟩ := mem_sigma.mp hp
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
    obtain ⟨he, hn⟩ := mem_sdiff.mp he
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset he hsub, ?_⟩, mem_insert_self _ _⟩
    exact (card_insert_of_notMem hn).trans (congrArg (· + 1) hcard)
  · rintro ⟨S, e⟩ hp
    obtain ⟨hs, he⟩ := mem_sigma.mp hp
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hsub, ?_⟩,
      mem_sdiff.mpr ⟨hsub he, notMem_erase _ _⟩⟩
    exact Nat.succ.inj ((card_erase_add_one he).trans hcard)
  · rintro ⟨S, e⟩ hp
    have hn : e ∉ S := (mem_sdiff.mp (mem_sigma.mp hp).2).2
    simp only [erase_insert hn]
  · rintro ⟨S, e⟩ hp
    have he : e ∈ S := (mem_sigma.mp hp).2
    simp only [insert_erase he]

private theorem sum_next (E : Finset α) (j : ℕ) (f g : Finset α → ℝ) {a : ℝ}
    (hstep : ∀ S ∈ E.powersetCard j, (∑ e ∈ E \ S, f (insert e S)) ≤ (E \ S).card * g S)
    (hprev : (∑ S ∈ E.powersetCard j, g S) ≤ (E.powersetCard j).card * a) :
    (∑ S ∈ E.powersetCard (j + 1), f S) ≤ (E.powersetCard (j + 1)).card * a := by
  have hc : ∀ S ∈ E.powersetCard j, (E \ S).card = E.card - j := by
    intro S hs
    rw [card_sdiff_of_subset (mem_powersetCard.mp hs).1, (mem_powersetCard.mp hs).2]
  have hscale : ((E.card - j : ℕ) : ℝ) * (E.powersetCard j).card =
      (j + 1 : ℝ) * (E.powersetCard (j + 1)).card := by
    have h := sum_insert E j (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    rw [← h, mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun S hs => by rw [hc _ hs]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (j + 1 : ℝ))
  rw [← sum_insert]
  refine (sum_le_sum hstep).trans ?_
  calc
    _ = ∑ S ∈ E.powersetCard j, ((E.card - j : ℕ) : ℝ) * g S :=
      sum_congr rfl fun S hs => by rw [hc _ hs]
    _ ≤ ((E.card - j : ℕ) : ℝ) * ((E.powersetCard j).card * a) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hprev (by positivity)
    _ = _ := by rw [← mul_assoc, hscale, mul_assoc]

/-- Probability that a fixed pair of locations survives a uniform k-subset
of M locations, for M ≥ 2 and k < M. -/
def pairSurvival (M k : ℕ) : ℝ :=
  ((M : ℝ) - k) * (M - k - 1) / (M * ((M : ℝ) - 1))

private theorem pairSurvival_succ {M k : ℕ} (h : k + 2 ≤ M) :
    pairSurvival M (k + 1) = (1 - 2 / ((M - k : ℕ) : ℝ)) * pairSurvival M k := by
  have hn : (0 : ℝ) < M - (k : ℝ) := sub_pos.mpr (by exact_mod_cast (show k < M by omega))
  unfold pairSurvival
  rw [Nat.cast_sub (show k ≤ M by omega)]
  push_cast
  field_simp
  ring

/-- Generating function bound for uniform samples without replacement. -/
theorem live_subsets (hp : (T : Set ι).PairwiseDisjoint F)
    (hf : ∀ i ∈ T, (F i).card ≤ 2) {E : Finset α} (he : 2 ≤ E.card) {k : ℕ}
    (hk : k < E.card) (hρ : 0 < ρ) (hr : ρ ≤ 1) :
    (∑ S ∈ E.powersetCard k, ρ ^ (live T F S).card) ≤
      (E.powersetCard k).card * (1 - (1 - ρ) * pairSurvival E.card k) ^ T.card := by
  induction k generalizing ρ with
  | zero =>
    have hE : (2 : ℝ) ≤ E.card := by exact_mod_cast he
    have hb : pairSurvival E.card 0 = 1 := by
      simp only [pairSurvival, Nat.cast_zero, sub_zero]
      exact div_self (mul_pos (by linarith) (by linarith)).ne'
    simp [hb, live]
  | succ k ih =>
    let r := 1 - (1 - ρ) * (1 - 2 / ((E.card - k : ℕ) : ℝ))
    have hr' : 0 < r ∧ r ≤ 1 := update_range (by omega) hρ hr
    apply sum_next E k _ (fun S => r ^ (live T F S).card)
    · intro S hs
      have heq : (E \ S).card = E.card - k := by
        rw [card_sdiff_of_subset (mem_powersetCard.mp hs).1, (mem_powersetCard.mp hs).2]
      have h := one_draw hp hf S (E \ S) (by omega) hρ hr
      rw [heq] at h ⊢
      exact h
    · have h := ih (by omega) hr'.1 hr'.2
      unfold r at h
      rw [sub_sub_cancel, mul_assoc (1 - ρ), ← pairSurvival_succ (by omega)] at h
      exact h

end TruthMines.Results.GraphReconstruction
