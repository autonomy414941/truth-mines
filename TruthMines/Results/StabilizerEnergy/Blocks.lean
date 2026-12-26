module

public import TruthMines.Results.StabilizerEnergy.Statement

@[expose] public section

set_option autoImplicit false

open Finset TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

namespace TruthMines.Results.StabilizerEnergy
noncomputable section

variable {n m : ℕ}

/-! ## Commutation and label fibers -/

@[simp] theorem mem_elements {α : Type} [AddGroup α] [Fintype α]
    {A : AddSubgroup α} {x : α} : x ∈ elements A ↔ x ∈ A := by
  simp [elements]

theorem bits_self (a : Bits n) : a + a = 0 := by
  funext j
  exact CharTwo.add_self_eq_zero (a j)

theorem pairing_add_left (a b c : Bits n) :
    pairing (a + b) c = pairing a c + pairing b c := by
  simp [pairing, add_mul, sum_add_distrib]

theorem pairing_add_right (a b c : Bits n) :
    pairing a (b + c) = pairing a b + pairing a c := by
  simp [pairing, mul_add, sum_add_distrib]

theorem Across.swap {A B : Block n} (h : Across A B) : Across B A :=
  fun q hq p hp => (h p hp q hq).symm

theorem Across.grow {A B C : Block n} (h : Across A B) (k : Across C B) :
    Across (A ⊔ C) B := by
  intro x hx y hy
  obtain ⟨p, hp, q, hq, rfl⟩ := AddSubgroup.mem_sup.mp hx
  simp only [Compatible, Prod.snd_add, Prod.fst_add, pairing_add_left, pairing_add_right]
  rw [show pairing p.2 y.1 = _ from h p hp y hy, show pairing q.2 y.1 = _ from k q hq y hy]

theorem across_bot (A : Block n) : Across ⊥ A := by
  intro p hp q _
  rw [AddSubgroup.mem_bot.mp hp]
  simp [Compatible, pairing]

theorem shift_mem {A : Block n} {p : Word n} (h : p ∈ A) : p.1 ∈ shifts A :=
  AddSubgroup.mem_map.mpr ⟨p, h, rfl⟩

/-- If two words on the remaining blocks each have a representative of their
shift on both sides, their symplectic pairing vanishes. In fact one matching
shift on each of opposite sides is enough. -/
theorem two_sides {A B C D : Block n} {p q : Word n}
    (hab : Across A B) (hbc : Across B C) (had : Across A D)
    (hp : p ∈ C) (hq : q ∈ D) (ha : p.1 ∈ shifts A) (hb : q.1 ∈ shifts B) :
    Compatible p q := by
  obtain ⟨a, ha, hx⟩ := AddSubgroup.mem_map.mp ha
  obtain ⟨b, hb, hy⟩ := AddSubgroup.mem_map.mp hb
  change a.1 = p.1 at hx
  change b.1 = q.1 at hy
  exact calc
    pairing p.2 q.1 = pairing p.2 b.1 := by rw [hy]
    _ = pairing b.2 p.1 := hbc.swap p hp b hb
    _ = pairing b.2 a.1 := by rw [hx]
    _ = pairing a.2 b.1 := hab.swap b hb a ha
    _ = pairing a.2 q.1 := by rw [hy]
    _ = pairing q.2 a.1 := had a ha q hq
    _ = pairing q.2 p.1 := by rw [hx]

/-- The containing coset, represented by its members. -/
def fiber (A : Block n) (x : Bits n) : Finset (Bits n) :=
  univ.filter fun y => y - x ∈ shifts A

theorem fiber_eq {A : Block n} {x y : Bits n} :
    fiber A x = fiber A y ↔ x - y ∈ shifts A := by
  have mem (z w : Bits n) : z ∈ fiber A w ↔ z - w ∈ shifts A := by simp [fiber]
  constructor
  · intro h
    rw [← mem, ← h, mem, sub_self]
    exact (shifts A).zero_mem
  · intro h
    ext z
    rw [mem, mem]
    constructor
    · intro k
      simpa using (shifts A).add_mem k h
    · intro k
      simpa using (shifts A).sub_mem k h

theorem fiber_refines (A C : Block n) {x y : Bits n}
    (h : fiber A x = fiber A y) : fiber (A ⊔ C) x = fiber (A ⊔ C) y := by
  rw [fiber_eq, shifts, AddSubgroup.map_sup]
  exact AddSubgroup.mem_sup_left (fiber_eq.mp h)

theorem fiber_invariant (A : Block n) {C : Block n} {p : Word n}
    (hp : p ∈ C) (x : Bits n) : fiber (A ⊔ C) (x + p.1) = fiber (A ⊔ C) x := by
  rw [fiber_eq, add_sub_cancel_left]
  exact shift_mem (AddSubgroup.mem_sup_right hp)

theorem fiber_bot (P : Law (Bits n)) : P.info (fiber (⊥ : Block n)) = P.entropy := by
  apply P.info_injective
  intro x y
  simp [fiber_eq, shifts, sub_eq_zero]

/-- Extend even a redundant commuting collection of labels. -/
theorem extend_words (S : Finset (Word n))
    (h : ∀ p ∈ S, ∀ q ∈ S, Compatible p q) :
    ∃ T : Finset (Word n), S ⊆ T ∧ ∀ p, p ∈ T ↔ ∀ q ∈ T, Compatible p q := by
  let F : Finset (Finset (Word n)) :=
    univ.filter fun T => S ⊆ T ∧ ∀ p ∈ T, ∀ q ∈ T, Compatible p q
  have hf : S ∈ F := mem_filter.mpr ⟨mem_univ _, Subset.rfl, h⟩
  obtain ⟨T, ht, hmax⟩ := exists_max_image F Finset.card ⟨S, hf⟩
  obtain ⟨_, hst, hc⟩ := mem_filter.mp ht
  refine ⟨T, hst, fun p => ⟨hc p, ?_⟩⟩
  intro hp
  by_contra hn
  have hi : insert p T ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _, hst.trans (subset_insert _ _), ?_⟩
    intro x hx y hy
    rcases mem_insert.mp hx with rfl | h1 <;> rcases mem_insert.mp hy with rfl | h2
    · rfl
    · exact hp _ h2
    · exact (hp _ h1).symm
    · exact hc x h1 y h2
  exact (card_lt_card (ssubset_insert hn)).not_ge (hmax _ hi)

end
end TruthMines.Results.StabilizerEnergy
