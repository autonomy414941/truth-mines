module

public import TruthMines.StanleyIdeal.Spaces

/-!
# Restricting arbitrary Stanley spaces to squarefree exponents

Every space with squarefree base meets the Boolean cube in an interval.
Taking all these intervals preserves a lower bound on the number of
free variables. This is the direction of the characteristic-poset
formula needed for the upper bound.
-/

@[expose] public section

namespace TruthMines.StanleyIdeal

open Finset

open StanleyDeficit

variable {W : Type} [Fintype W] [DecidableEq W] {D : Set (Finset W)}
  {P : Finset (Space W)}

private def ends (p : Space W) := (supp p.base, supp p.base ∪ p.free)

private theorem cube_iff (p : Space W) (s : Finset W) :
    p.contains (flag s) ↔ (∀ z, p.base z ≤ 1) ∧ (ends p).1 ⊆ s ∧ s ⊆ (ends p).2 := by
  constructor
  · intro h
    refine ⟨fun z => (h z).1.trans (by unfold flag; split <;> decide), ?_, ?_⟩
    · intro z hz
      have hh := (mem_supp.mp hz).trans_le (h z).1
      by_contra hn
      simp [flag, hn] at hh
    intro z hz
    by_cases hf : z ∈ p.free
    · exact mem_union_right _ hf
    exact mem_union_left _ (mem_supp.mpr (by rw [← (h z).2 hf]; simp [flag, hz]))
  rintro ⟨hh, hl, hu⟩ z
  by_cases hz : z ∈ s
  · rw [flag, ite_eq_left hz]
    refine ⟨hh z, fun hn => ?_⟩
    exact Nat.le_antisymm (mem_supp.mp ((mem_union.mp (hu hz)).resolve_right hn)) (hh z)
  have he : p.base z = 0 := Nat.eq_zero_of_not_pos fun h => hz (hl (mem_supp.mpr h))
  simp [he, flag, hz]

/-- Remember a cube point covered by the original space as well. -/
theorem squarefree_partition_hit (h : Decomposes D P) :
    ∃ Q, Partitions D Q ∧ ∀ q ∈ Q, ∃ p ∈ P, p.free ⊆ q.2 ∧ p.contains (flag q.1) := by
  let Q := {q | ∃ p ∈ P, (∀ z, p.base z ≤ 1) ∧ ends p = q}
  refine ⟨Q, ⟨?_, ?_⟩, ?_⟩
  · rintro q ⟨p, hp, hb, rfl⟩
    have hl : (ends p).1 ⊆ (ends p).2 := subset_union_left
    have hm (s) (ha : (ends p).1 ⊆ s) (hu : s ⊆ (ends p).2) : s ∈ D := by
      simpa only [supp_flag] using h.1 p hp (flag s) ((cube_iff _ _).mpr ⟨hb, ha, hu⟩)
    exact ⟨hm _ Subset.rfl hl, hm _ hl Subset.rfl, hl⟩
  · intro s hs
    obtain ⟨p, ⟨hp, hw⟩, uniq⟩ := h.2 (flag s) (by rwa [supp_flag])
    obtain ⟨hb, hl, hu⟩ := (cube_iff _ _).mp hw
    refine ⟨ends p, ⟨⟨p, hp, hb, rfl⟩, hl, hu⟩, ?_⟩
    rintro q ⟨⟨b, hb', hb'', rfl⟩, h₁, h₂⟩
    exact congrArg ends (uniq b ⟨hb', (cube_iff _ _).mpr ⟨hb'', h₁, h₂⟩⟩)
  rintro q ⟨p, hp, hb, rfl⟩
  exact ⟨p, hp, subset_union_right,
    (cube_iff _ _).mpr ⟨hb, Subset.rfl, subset_union_left⟩⟩

theorem squarefree_partition (h : Decomposes D P) :
    ∃ Q, Partitions D Q ∧ ∀ q ∈ Q, ∃ p ∈ P, p.free ⊆ q.2 := by
  obtain ⟨Q,hq,hl⟩ := squarefree_partition_hit h
  refine ⟨Q,hq,fun q h => ?_⟩
  obtain ⟨p,hp,he,_⟩ := hl q h
  exact ⟨p,hp,he⟩

theorem decomposable (hu : ∀ s ∈ D, ∀ t, s ⊆ t → t ∈ D) : ∃ P, Decomposes D P := by
  let Q := {q : Finset W × Finset W | q.1 ∈ D ∧ q.1 = q.2}
  have hq : Partitions D Q := by
    constructor
    · rintro ⟨s, t⟩ ⟨hs, he⟩
      change s = t at he
      subst t
      exact ⟨hs, hs, Subset.rfl⟩
    intro s hs
    refine ⟨(s, s), ⟨⟨hs, rfl⟩, Subset.rfl, Subset.rfl⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨⟨_, he⟩, hl, hr⟩
    change x = y at he
    subst y
    have e : x = s := Subset.antisymm hl hr
    rw [e]
  obtain ⟨P, hp, _⟩ := lift_partition (fun s hs _ _ t h _ => hu s hs t h) hq
  exact ⟨P, hp⟩

end TruthMines.StanleyIdeal
