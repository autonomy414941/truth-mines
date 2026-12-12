import TruthMines.NoThreeInLine.OddOrderSymmetryObstructions

/-!
# Counting occupied radii on a fully symmetric grid

One half-open quadrant contributes exactly one point per occupied positive
horizontal distance from the central column. This turns the size threshold
`2n - 6` into the search for all covers omitting at most one radius.
-/

namespace TruthMines.NoThreeInLine

/-- Both midline reflections and the diagonal swap generate all eight grid symmetries. -/
def IsFullySymmetric {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  IsDoubleOrthoInvariant S ∧ IsDiagSwapInvariant S

variable {m : ℕ}

private def sector (S : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))) :=
  S.filter fun p => m < p.1.val ∧ m ≤ p.2.val

/-- The positive distances occurring in the quadrant `x > m, y ≥ m`. -/
def occupiedRadii (S : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))) : Finset ℕ :=
  (sector S).image fun p => p.1.val - m

/-- Positive distances absent from this quadrant. -/
def omittedRadii (S : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))) : Finset ℕ :=
  ((Finset.range (m + 1)).erase 0) \ occupiedRadii S

variable {S : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))}

/-- In one column, two different points on or above the central row would yield
a third by reflecting the higher point in the central row. -/
private theorem sector_unique (hn : IsNoThreeInLine S) (hv : IsVertReflectInvariant S)
    {p q : (Fin (2 * m + 1) × Fin (2 * m + 1))} (hp : p ∈ sector S) (hq : q ∈ sector S)
    (hx : p.1.val - m = q.1.val - m) : p = q := by
  obtain ⟨hpS, hpx, hpy⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqS, hqx, hqy⟩ := Finset.mem_filter.mp hq
  have he : p.1 = q.1 := Fin.ext (by omega)
  rcases lt_trichotomy p.2.val q.2.val with h | h | h
  · apply False.elim
    apply hn p hpS q hqS (vertReflect q) (hv q hqS) _ _ _ (areCollinear_of_same_col he he)
    all_goals simp only [vertReflect, Ne, Prod.ext_iff, Fin.ext_iff]; omega
  · exact Prod.ext he (Fin.ext h)
  · apply False.elim
    apply hn p hpS q hqS (vertReflect p) (hv p hpS) _ _ _ (areCollinear_of_same_col he rfl)
    all_goals simp only [vertReflect, Ne, Prod.ext_iff, Fin.ext_iff]; omega

private theorem card_eq_four_sector (hn : IsNoThreeInLine S) (hs : IsFullySymmetric S)
    (hsize : 1 < S.card) : S.card = 4 * (sector S).card := by
  let r := quarterTurn m
  have hr : ∀ p ∈ S, r p ∈ S := fun p hp => hs.1.1 _ (hs.2 p hp)
  have hfour (p : (Fin (2 * m + 1) × Fin (2 * m + 1))) : r (r (r (r p))) = p := by
    unfold r
    rw [quarterTurn_twice, quarterTurn_twice, halfTurn_involutive]
  have rot (f : (Fin (2 * m + 1) × Fin (2 * m + 1)) → ℕ) : ∑ p ∈ S, f (r p) = ∑ p ∈ S, f p :=
    Finset.sum_nbij' r (fun p => r (r (r p))) hr
      (fun p hp => hr _ (hr _ (hr p hp))) (fun p _ => hfour p) (fun p _ => hfour p)
      (fun _ _ => rfl)
  let w := fun p : (Fin (2 * m + 1) × Fin (2 * m + 1)) => if m < p.1.val ∧ m ≤ p.2.val then 1 else (0 : ℕ)
  have hw : ∑ p ∈ S, w p = (sector S).card := by
    unfold sector w
    rw [← Finset.sum_filter]
    simp
  have hc : gridCenter m ∉ S := by
    have hh : ∀ p ∈ S, halfTurn m p ∈ S := by
      intro p hp
      rw [← quarterTurn_twice]
      exact hr _ (hr p hp)
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hsize
    by_cases h : p = gridCenter m
    · exact center_not_mem_of_halfTurnInvariant hn hh hq (fun e => hpq (h.trans e.symm))
    exact center_not_mem_of_halfTurnInvariant hn hh hp h
  have hone (p : (Fin (2 * m + 1) × Fin (2 * m + 1))) (hp : p ∈ S) :
      w p + w (r p) + w (r (r p)) + w (r (r (r p))) = 1 := by
    have hne : p ≠ gridCenter m := fun e => hc (e ▸ hp)
    simp only [gridCenter, Ne, Prod.ext_iff, Fin.ext_iff] at hne
    simp only [w, r, quarterTurn]
    split_ifs <;> omega
  calc
    S.card = ∑ _p ∈ S, (1 : ℕ) := by simp
    _ = ∑ p ∈ S, (w p + w (r p) + w (r (r p)) + w (r (r (r p)))) :=
      Finset.sum_congr rfl fun p hp => (hone p hp).symm
    _ = 4 * (sector S).card := by
      simp only [Finset.sum_add_distrib]
      rw [rot (fun p => w (r (r p))), rot (fun p => w (r p)), rot w, hw]
      omega

/-- Exact defect formula. In particular a nontrivial full configuration has
size at least `2n - 6` precisely when at most one radius is omitted. -/
theorem fullSymmetry_defect (hn : IsNoThreeInLine S) (hs : IsFullySymmetric S)
    (hsize : 1 < S.card) :
    2 * (2 * m + 1) = S.card + 2 + 4 * (omittedRadii S).card := by
  have hk : (occupiedRadii S).card = (sector S).card :=
    Finset.card_image_iff.mpr fun _ hp _ hq he => sector_unique hn hs.1.2 hp hq he
  have hsub : occupiedRadii S ⊆ (Finset.range (m + 1)).erase 0 := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    have h := (Finset.mem_filter.mp hp).2.1
    simp only [Finset.mem_erase, Finset.mem_range]
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (by simp), Finset.card_range, hk] at hcard
  unfold omittedRadii
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (by simp), Finset.card_range, hk]
  have := card_eq_four_sector hn hs hsize
  omega

/-- A threshold check for the exhaustive search, including covers with no omission. -/
theorem fullSymmetry_at_most_one_omission (hn : IsNoThreeInLine S) (hs : IsFullySymmetric S)
    (hsize : 1 < S.card) :
    2 * (2 * m + 1) - 6 ≤ S.card ↔ (omittedRadii S).card ≤ 1 := by
  have := fullSymmetry_defect hn hs hsize
  omega

end TruthMines.NoThreeInLine
