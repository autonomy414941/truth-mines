module

public import TruthMines.Results.OpenSectionComparison.Statement


/-! Lifting across one square and descending through exact rows. -/

public section

namespace TruthMines.Results.OpenSectionComparison

universe u

namespace Grid

variable {A : Grid.{u}} {g : ℕ}

theorem Range.lift_next (R : A.Range g) (i : ℕ) (hi : i + 1 < g)
    {x : A.A i i} {y : A.A (i + 1) (i + 1)}
    (hxy : A.h i i x = A.v (i + 1) i y) : A.Lifts (i + 1) y := by
  obtain ⟨z, hz⟩ := R.columns i hi (A.h (i + 1) (i + 1) y) (by
    rw [← A.hv, ← hxy, A.hh])
  exact ⟨z, hz.symm⟩

/-- The homotopy at a positive index needs only its first lifting condition.
An extension to all larger indices is generated in the proof. -/
theorem Range.diagonal (R : A.Range g) (n i : ℕ)
    (hn : g ≤ i + 1 + n) (hi : i + 1 ≤ g)
    (x : A.A (i + 1) (i + 1)) (hx : A.Lifts (i + 1) x) :
    ∃ a b, x = A.h i (i + 1) a + A.v (i + 1) (i + 1) b := by
  induction n generalizing i with
  | zero =>
    have he : g = i + 1 := by omega
    subst g
    exact ⟨0, 0, by rw [R.top x, map_zero, map_zero, zero_add]⟩
  | succ n ih =>
    rcases hi.eq_or_lt with he | hlt
    · subst g
      exact ⟨0, 0, by rw [R.top x, map_zero, map_zero, zero_add]⟩
    obtain ⟨y, hy⟩ := hx
    have hb : ∃ b, A.h (i + 1) (i + 1) x =
        A.h (i + 1) (i + 1) (A.v (i + 1) (i + 1) b) := by
      rcases (show i + 2 ≤ g by omega).eq_or_lt with he | hlt'
      · subst g
        exact ⟨0, by rw [hy, R.top y, map_zero, map_zero, map_zero]⟩
      obtain ⟨b, c, hbc⟩ := ih (i + 1) (by omega) (by omega) y
        (R.lift_next (i + 1) hlt' hy)
      exact ⟨b, by rw [hy, hbc, map_add, A.vv, add_zero, A.hv]⟩
    obtain ⟨b, hb⟩ := hb
    obtain ⟨a, ha⟩ := R.rows i hlt (x - A.v (i + 1) (i + 1) b) (by
      rw [map_sub, hb, sub_self])
    exact ⟨a, b, by rw [ha, sub_add_cancel]⟩

theorem Range.bottom (R : A.Range g) (x : A.A 0 0) (hx : A.Lifts 0 x) :
    A.Boundary x := by
  by_cases hg : g = 0
  · subst g
    exact ⟨0, by rw [R.top x, map_zero]⟩
  obtain ⟨y, hy⟩ := hx
  by_cases he : g = 1
  · subst g
    have hz : x = 0 := R.first (by decide) x (by rw [hy, R.top y, map_zero])
    exact ⟨0, by rw [hz, map_zero]⟩
  obtain ⟨a, b, hab⟩ := R.diagonal g 0 (by omega) (by omega) y
    (R.lift_next 0 (by omega) hy)
  have h : x - A.v 0 0 a = 0 := R.first (by omega) _ (by
    rw [map_sub, hy, hab, map_add, A.vv, add_zero, A.hv, sub_self])
  exact ⟨a, (sub_eq_zero.mp h).symm⟩

end Grid

end TruthMines.Results.OpenSectionComparison
