module

public import TruthMines.Results.LogBipartisation.Neighborhood

/-!
# Controlling the levels occupied by a third color

A clean interval in the distance from the old defects lets us draw
a collar around the old defects together with all nearby uses of the
third color. For other height functions this collar is still small.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LogBipartisation

variable {V : Type*}

def Height (A : Arcs V) (h : V → ℕ) : Prop :=
  ∀ ⦃u v⦄, (u,v) ∈ A → h v ≤ h u + 1

def third [Fintype V] (c : V → Fin 3) : Finset V :=
  univ.filter (fun v => c v = 2)

def Sparse [Fintype V] (A : Arcs V) (c : V → Fin 3) (s : ℕ) : Prop :=
  ∀ h : V → ℕ, Height A h → ((third c).image h).card ≤ 32*s

variable {A : Arcs V} {h : V → ℕ} {S : V → Prop} {r : ℕ} {v : V}

lemma height_level (A : Arcs V) (S : V → Prop) (cap : ℕ) :
    Height A (level (relation A) S cap) :=
  fun _ _ he => level_step he

lemma Height.range_near (hh : Height A h) (hs : SymmetricArcs A)
    (hv : Near (relation A) S r v) :
    ∃ u, S u ∧ h v ≤ h u + r ∧ h u ≤ h v + r := by
  induction r generalizing v with
  | zero => exact ⟨v, hv, le_rfl, le_rfl⟩
  | succ r ih =>
    rcases hv with hv | ⟨x, hx, e⟩
    · obtain ⟨u, hu, _, _⟩ := ih hv
      exact ⟨u, hu, by omega, by omega⟩
    · obtain ⟨u, hu, _, _⟩ := ih hx
      have := hh e
      have := hh (hs e)
      exact ⟨u, hu, by omega, by omega⟩

lemma Height.count (hh : Height A h) (hs : SymmetricArcs A)
    {Y Z : Finset V} (hZ : ∀ v ∈ Z, Near (relation A) (· ∈ Y) 4 v) :
    (Z.image h).card ≤ (Y.image h).card * 9 := by
  let I := fun j : ℕ => Icc (j-4) (j+4)
  have sub : Z.image h ⊆ (Y.image h).biUnion I := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    obtain ⟨y, hy, hx', hy'⟩ := hh.range_near hs (hZ x hx)
    exact mem_biUnion.mpr ⟨h y, mem_image.mpr ⟨y, hy, rfl⟩, mem_Icc.mpr ⟨by omega, hx'⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g := fun _ => 9) ?_).trans (by simp)
  intro j _
  unfold I
  rw [Nat.card_Icc]
  omega

variable [Fintype V] {c : V → Fin 3} {b : V → Bool} {s t : ℕ}

@[simp] lemma mem_third : v ∈ third c ↔ c v = 2 :=
  mem_filter.trans (and_iff_right (mem_univ _))

private lemma gap (h : V → ℕ) (hh : ((third c).image h).card ≤ 32*s) :
    ∃ j ≤ 32*s, ∀ v ∈ third c, h v ≤ 4*j ∨ 4*j+4 < h v := by
  let J := ((third c).image h).image (fun i => (i-1)/4)
  have hJ : J.card ≤ 32*s := card_image_le.trans hh
  have hn : ¬ range (32*s+1) ⊆ J := by
    intro he
    have := (card_le_card he).trans hJ
    rw [card_range] at this
    omega
  obtain ⟨j, hj, hj'⟩ := not_subset.mp hn
  refine ⟨j, Nat.le_of_lt_succ (mem_range.mp hj), fun v hv => ?_⟩
  by_contra! hout
  exact hj' (mem_image.mpr ⟨h v, mem_image.mpr ⟨v, hv, rfl⟩, by omega⟩)

/-- The collar has room to interpolate between binary assignments.
The core is covered by the old defects and the new third color. -/
theorem collar (ha : SymmetricArcs A) (ht : 0 < t) (hst : 64*s ≤ t)
    (hc : Sparse (inside A (zone A b (6*t))) c s) :
    ∃ U : Finset V, seeds A b ⊆ U ∧ U ⊆ seeds A b ∪ third c ∧
      ∀ v, Near (relation A) (· ∈ U) 4 v →
        v ∈ zone A b (6*t) ∧ (v ∈ third c → v ∈ U) := by
  let h := level (relation A) (· ∈ seeds A b) (6*t+1)
  have hh : Height A h := height_level ..
  obtain ⟨j, hj, gap'⟩ := gap h (hc h fun _ _ e => hh (mem_inside.mp e).1)
  let U := seeds A b ∪ (third c).filter (fun v => h v ≤ 4*j)
  have low : ∀ x ∈ U, h x ≤ 4*j := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · have h₀ : h x ≤ 0 := (level_le_iff (by omega : 0 < 6*t+1)).mpr hx
      omega
    · exact (mem_filter.mp hx).2
  refine ⟨U, subset_union_left, union_subset_union (Subset.refl _) (filter_subset ..), ?_⟩
  intro v hv
  obtain ⟨u, hu, hv', _⟩ := hh.range_near ha hv
  specialize low u hu
  have hv'' : h v ≤ 6*t := by omega
  refine ⟨mem_zone.mpr ((level_le_iff (by omega : 6*t < 6*t+1)).mp hv''), fun h₃ => ?_⟩
  specialize gap' v h₃
  exact mem_union_right _ (mem_filter.mpr ⟨h₃, by omega⟩)

end TruthMines.Results.LogBipartisation
