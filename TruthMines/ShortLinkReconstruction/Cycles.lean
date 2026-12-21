module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

/-!
# Entry counting for a cyclic list of facets
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

open scoped BigOperators

/-- A label in a single cyclic orbit of facets must enter somewhere unless
it is present throughout the orbit. -/
theorem cycle_entry_cover {I X : Type*} [Fintype I] [DecidableEq X]
    (s : I ≃ I) (T : I → Finset X)
    (horbit : ∀ i j : I, ∃ k : ℕ, (s.symm^[k]) i = j)
    (hno : ∀ x : X, ¬ ∀ i : I, x ∈ T i) :
    Finset.univ.biUnion T ⊆ Finset.univ.biUnion (fun i => T (s i) \ T i) := by
  classical
  intro x hx
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
  by_contra hxE
  have back (j : I) (hj : x ∈ T j) : x ∈ T (s.symm j) := by
    by_contra hjs
    apply hxE
    refine Finset.mem_biUnion.mpr ⟨s.symm j, Finset.mem_univ _, ?_⟩
    exact Finset.mem_sdiff.mpr ⟨by simpa using hj, hjs⟩
  have allBack (k : ℕ) : x ∈ T ((s.symm^[k]) i) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact back _ ih
  apply hno x
  intro j
  obtain ⟨n, hn⟩ := horbit i j
  simpa [hn] using allBack n

/-- On a single cyclic orbit, if no vertex belongs to every facet, each vertex
in the union must occur as a newly entering vertex on some step. This bound
uses only a cardinal increment hypothesis, so it applies to links and charts. -/
theorem carrier_zero_card_union_le {I X : Type*} [Fintype I] [DecidableEq X]
    (s : I ≃ I) (T : I → Finset X)
    (horbit : ∀ i j : I, ∃ k : ℕ, (s.symm^[k]) i = j)
    (hstep : ∀ i : I, (T (s i) \ T i).card ≤ 1)
    (hno : ∀ x : X, ¬ ∀ i : I, x ∈ T i) :
    (Finset.univ.biUnion T).card ≤ Fintype.card I := by
  classical
  let E : I → Finset X := fun i => T (s i) \ T i
  have hsub := cycle_entry_cover s T horbit hno
  calc
    (Finset.univ.biUnion T).card ≤ (Finset.univ.biUnion E).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ (Finset.univ : Finset I), (E i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ (Finset.univ : Finset I), (1 : ℕ) :=
      Finset.sum_le_sum (fun i _ => hstep i)
    _ = Fintype.card I := by simp

theorem hex_prev_succ : ∀ i : Fin 6, (i - 1) + 1 = i := by decide

theorem hex_pred_succ_nonadj :
    ∀ i : Fin 6, (i - 1) ≠ i + 1 ∧ i + 1 ≠ (i - 1) + 1 ∧ i + 1 ≠ (i - 1) - 1 := by
  decide

private theorem hex_disjoint_end_pair :
    ∀ i j : Fin 6, i ≠ j → ∃ a b : Fin 6, (a = i ∨ a = i + 1) ∧
      (b = j ∨ b = j + 1) ∧ a ≠ b ∧ b ≠ a + 1 ∧ b ≠ a - 1 := by
  decide

/-- A chordless hexagon of pairs in a line graph is the sequence of edges of a
hexagon on distinct labels. This is the complement-pair step of the rolling
tetrahedral hexagon classification. -/
theorem hexagon_pair_normal_form {X : Type*} [DecidableEq X]
    (P : Fin 6 → Finset X) (hsize : ∀ i, (P i).card = 2)
    (hadj : ∀ i, (P i ∩ P (i + 1)).card = 1)
    (hfar : ∀ i j : Fin 6, i ≠ j → j ≠ i + 1 → j ≠ i - 1 → Disjoint (P i) (P j)) :
    ∃ L : Fin 6 ↪ X, ∀ i, P i = {L (i - 1), L i} := by
  classical
  have hP : ∀ i, ∃ l, l ∈ P i ∧ l ∈ P (i + 1) := by
    intro i
    have hp : 0 < (P i ∩ P (i + 1)).card := by rw [hadj i]; decide
    obtain ⟨l, h⟩ := Finset.card_pos.mp hp
    exact ⟨l, (Finset.mem_inter.mp h).1, (Finset.mem_inter.mp h).2⟩
  let l (i : Fin 6) := (hP i).choose
  have hl (i : Fin 6) : l i ∈ P i := (hP i).choose_spec.1
  have hR (i : Fin 6) : l i ∈ P (i + 1) := (hP i).choose_spec.2
  have prev_mem (i : Fin 6) : l (i - 1) ∈ P i := by
    simpa [hex_prev_succ] using hR (i - 1)
  have prev_ne (i : Fin 6) : l (i - 1) ≠ l i := by
    intro h
    obtain ⟨hna, hnb, hnc⟩ := hex_pred_succ_nonadj i
    have hd := hfar (i - 1) (i + 1) hna hnb hnc
    exact (Finset.disjoint_left.mp hd) (hl (i - 1)) (h.symm ▸ hR i)
  have hinj : Function.Injective l := by
    intro i j h
    by_contra hn
    obtain ⟨a, b, ha, hb, hab, hba, hb'⟩ := hex_disjoint_end_pair i j hn
    have hx : l i ∈ P a := by
      rcases ha with h | h
      · rw [h]; exact hl i
      · rw [h]; exact hR i
    have hy : l j ∈ P b := by
      rcases hb with h | h
      · rw [h]; exact hl j
      · rw [h]; exact hR j
    exact (Finset.disjoint_left.mp (hfar a b hab hba hb')) hx (h.symm ▸ hy)
  refine ⟨⟨l, hinj⟩, ?_⟩
  intro i
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact prev_mem i
    · exact hl i
  · rw [hsize i]
    simp [prev_ne i]

def hexNext : Fin 6 ≃ Fin 6 where
  toFun i := i + 1
  invFun i := i - 1
  left_inv := by decide
  right_inv := hex_prev_succ

theorem hex_orbit_aux :
    ∀ i j : Fin 6, ∃ k : Fin 6, (hexNext.symm^[k.val]) i = j := by decide

/-- The carrier-zero hexagon consists of six distinct labels, and each
tetrahedron is complementary to the indicated consecutive label pair. -/
theorem carrier_zero_hexagon_normal_form {X : Type*} [DecidableEq X]
    (T : Fin 6 → Finset X) (ht : ∀ i, (T i).card = 4)
    (hadj : ∀ i, (T i ∩ T (i + 1)).card = 3)
    (hfar : ∀ i j : Fin 6, i ≠ j → j ≠ i + 1 → j ≠ i - 1 → (T i ∩ T j).card ≤ 2)
    (hno : ∀ x : X, ¬ ∀ i : Fin 6, x ∈ T i) :
    ∃ L : Fin 6 ↪ X, ∀ i, Finset.univ.biUnion T \ T i = {L (i - 1), L i} := by
  classical
  let U := Finset.univ.biUnion T
  have hsub (i : Fin 6) : T i ⊆ U :=
    fun x h => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩
  have hstep (i : Fin 6) : (T (hexNext i) \ T i).card ≤ 1 := by
    change (T (i + 1) \ T i).card ≤ 1
    rw [Finset.card_sdiff, ht, hadj]
  have horbit (i j : Fin 6) : ∃ k : ℕ, (hexNext.symm^[k]) i = j := by
    obtain ⟨k, hk⟩ := hex_orbit_aux i j
    exact ⟨k.val, hk⟩
  have hbound : U.card ≤ 6 := by
    simpa [U] using carrier_zero_card_union_le hexNext T horbit hstep hno
  have h6 : U.card = 6 := by
    have hp := hfar 0 2 (by decide) (by decide) (by decide)
    have hpair := Finset.card_union_add_card_inter (T 0) (T 2)
    have hlow := Finset.card_le_card (Finset.union_subset (hsub 0) (hsub 2))
    rw [ht 0, ht 2] at hpair
    omega
  let P (i : Fin 6) := U \ T i
  have hpc (i : Fin 6) : (P i).card = 2 := by
    simp [P, Finset.card_sdiff_of_subset (hsub i), h6, ht]
  have intercomp (i j : Fin 6) : P i ∩ P j = U \ (T i ∪ T j) := by
    ext x
    simp only [P, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, not_or]
    constructor
    · rintro ⟨⟨hU, hi⟩, _, hj⟩
      exact ⟨hU, hi, hj⟩
    · rintro ⟨hU, hi, hj⟩
      exact ⟨⟨hU, hi⟩, hU, hj⟩
  have hprod (i j : Fin 6) : (P i ∩ P j).card = (T i ∩ T j).card - 2 := by
    rw [intercomp, Finset.card_sdiff_of_subset (Finset.union_subset (hsub i) (hsub j)), h6]
    have hopp := Finset.card_union_add_card_inter (T i) (T j)
    rw [ht i, ht j] at hopp
    omega
  have hpAdj (i : Fin 6) : (P i ∩ P (i + 1)).card = 1 := by rw [hprod, hadj]
  have hpFar (i j : Fin 6) (h1 : i ≠ j) (h2 : j ≠ i + 1) (h3 : j ≠ i - 1) :
      Disjoint (P i) (P j) := by
    apply Finset.disjoint_iff_inter_eq_empty.mpr
    apply Finset.card_eq_zero.mp
    rw [hprod, Nat.sub_eq_zero_of_le (hfar i j h1 h2 h3)]
  exact hexagon_pair_normal_form P hpc hpAdj hpFar

/-- Tetrahedron in the canonical carrier-zero six-label rolling strip. -/
def rollingFacet (i : Fin 6) : Finset (Fin 6) :=
  Finset.univ \ {i - 1, i}

/-- Relabeling by the injective six-label normal form gives the literal
canonical rolling tetrahedra, not just their complementary pairs. -/
theorem carrier_zero_relabels_rolling {X : Type*} [DecidableEq X]
    (T : Fin 6 → Finset X) (ht : ∀ i, (T i).card = 4)
    (hadj : ∀ i, (T i ∩ T (i + 1)).card = 3)
    (hfar : ∀ i j : Fin 6, i ≠ j → j ≠ i + 1 → j ≠ i - 1 → (T i ∩ T j).card ≤ 2)
    (hno : ∀ x : X, ¬ ∀ i : Fin 6, x ∈ T i) :
    ∃ L : Fin 6 ↪ X, ∀ i, T i = (rollingFacet i).map L := by
  classical
  obtain ⟨L, hL⟩ := carrier_zero_hexagon_normal_form T ht hadj hfar hno
  let U := Finset.univ.biUnion T
  have hsub (i : Fin 6) : T i ⊆ U :=
    fun x hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
  have hcard := Finset.card_sdiff_of_subset (hsub 0)
  have htwo : (U \ T 0).card = 2 := by
    rw [show U \ T 0 = {L (0 - 1), L 0} from hL 0]
    simp
  rw [ht 0, htwo] at hcard
  have h6 : U.card = 6 := by omega
  have hU : (Finset.univ : Finset (Fin 6)).map L = U := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      have hi : L i ∈ U \ T i := by rw [show U \ T i = {L (i - 1), L i} from hL i]; simp
      exact (Finset.mem_sdiff.mp hi).1
    · rw [h6, Finset.card_map]
      decide
  refine ⟨L, fun i => ?_⟩
  rw [rollingFacet, Finset.map_sdiff, hU, Finset.map_insert, Finset.map_singleton,
    ← show U \ T i = {L (i - 1), L i} from hL i]
  ext x
  simp only [Finset.mem_sdiff]
  constructor
  · intro hx
    exact ⟨hsub i hx, fun h => h.2 hx⟩
  · rintro ⟨hu, hn⟩
    by_contra h
    exact hn ⟨hu, h⟩

#print axioms carrier_zero_card_union_le
#print axioms hexagon_pair_normal_form
#print axioms carrier_zero_hexagon_normal_form
#print axioms carrier_zero_relabels_rolling

end TruthMines.ShortLinkReconstruction
