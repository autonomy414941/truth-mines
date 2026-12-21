module

public import TruthMines.ShortLinkReconstruction.BandTransport
public import TruthMines.ShortLinkReconstruction.ClosedTriangleDual
public import TruthMines.ShortLinkReconstruction.CubicCuts

/-!
# The sole band possible in a bipartite spherical vertex link
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.ShortLinkReconstruction

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {F : Finset (Finset X)}

theorem zmod_two_add_eq_zero : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
theorem zmod_two_add_eq_one : ∀ a b : ZMod 2, a + b = 1 ↔ a ≠ b := by decide

theorem ring_constant : ∀ p : Fin 6 → ZMod 2,
    (∀ i, p i = p (i + 1)) → ∀ i, p i = p 0 := by decide

private theorem band_two_cut_incidence :
    let C : Finset (Fin 6) := {0, 1, 3}
    ∀ i : Fin 6, (((bandFace (bandType 2) i).powersetCard 2).filter (· ⊆ C)).card =
      if i ∈ ({0, 1, 3} : Finset (Fin 6)) then 1 else 0 := by decide

theorem band_cut_potential_and_support
    (htri : ∀ t ∈ F, t.card = 3)
    (htwo : ∀ x y : X, x ≠ y → (trianglesAtPair F x y).Nonempty →
      (trianglesAtPair F x y).card = 2)
    (P : SimpleGraph X) (hA : P.IsAcyclic) (hTree : (dualOutside F P).IsTree)
    (L : Fin 6 → Fin 3) (T : Fin 6 → ↑F) (l : Fin 6 ↪ X)
    (hMap : ∀ i, (T i).val = (bandFace L i).map l)
    (D : Finset (Fin 6)) (hD : D.card = 3) (hEdges : D.powersetCard 2 ⊆ bandEdges L) :
    ∃ p : ↑F → ZMod 2,
      (∀ a b, (triangleDual F).Adj a b →
        p a + p b = if a.val ∩ b.val ⊆ D.map l then 1 else 0) ∧
      ∀ a b, (triangleDual F).Adj a b → a.val ∩ b.val ⊆ D.map l →
        a ∈ Set.range T ∨ b ∈ Set.range T := by
  classical
  let C := D.map l
  have hC : C.card = 3 := by simp [C, hD]
  have occur (r : Finset X) (hr : r ⊆ C) (hrc : r.card = 2) : ∃ i, r ⊆ (T i).val := by
    have hR : r ∈ C.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨hr, hrc⟩
    rw [show C = D.map l from rfl, Finset.powersetCard_map] at hR
    obtain ⟨d, hd, hEq⟩ := Finset.mem_map.mp hR
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hEdges hd)
    refine ⟨i, ?_⟩
    rw [← hEq, hMap]
    exact (finset_map_subset_relabel l _ _).mpr (Finset.mem_powersetCard.mp hi).1
  have hE (x y : X) (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
      (primalGraph F).Adj x y := by
    have hs : ({x, y} : Finset X) ⊆ C := by
      intro a ha
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using ha :
        a = x ∨ a = y) with rfl | rfl <;> assumption
    obtain ⟨i, hi⟩ := occur {x, y} hs (by simp [hxy])
    exact ⟨hxy, ⟨(T i).val, Finset.mem_filter.mpr ⟨(T i).property, hi (by simp), hi (by simp)⟩⟩⟩
  obtain ⟨p, hp⟩ := triangle_cut_potential_of_dualTree F htri htwo P hA hTree C hC hE
  refine ⟨p, hp, ?_⟩
  intro a b hab hR
  obtain ⟨i, hi⟩ := occur _ hR hab.2
  rcases triangle_dual_incident_ridge htri htwo hab (T i) hi with he | he
  · exact Or.inl ⟨i, he⟩
  · exact Or.inr ⟨i, he⟩

omit [Fintype X] in
theorem band_ridge_subset_iff {L : Fin 6 → Fin 3} {T : Fin 6 → ↑F} {l : Fin 6 ↪ X}
    (hMap : ∀ i, (T i).val = (bandFace L i).map l)
    (D : Finset (Fin 6)) (i : Fin 6) :
    (T i).val ∩ (T (i + 1)).val ⊆ D.map l ↔ bandRidge L i ⊆ D := by
  rw [hMap, hMap, finset_map_inter_relabel, finset_map_subset_relabel]
  rfl

omit [Fintype X] in
private theorem no_odd_band_cut
    {L : Fin 6 → Fin 3} {T : Fin 6 → ↑F} {l : Fin 6 ↪ X}
    (hMap : ∀ i, (T i).val = (bandFace L i).map l)
    (hAdj : ∀ i, (triangleDual F).Adj (T i) (T (i + 1)))
    (D : Finset (Fin 6)) (p : ↑F → ZMod 2)
    (hp : ∀ a b, (triangleDual F).Adj a b →
        p a + p b = if a.val ∩ b.val ⊆ D.map l then 1 else 0) :
    (((Finset.univ.filter fun i : Fin 6 => bandRidge L i ⊆ D).card : ℕ) : ZMod 2) = 0 := by
  classical
  calc
    _ = ∑ i : Fin 6, if bandRidge L i ⊆ D then (1 : ZMod 2) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ i : Fin 6, (p (T i) + p (T (i + 1))) := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [band_ridge_subset_iff hMap D i] using (hp _ _ (hAdj i)).symm
    _ = 0 := by
      change (∑ i : Fin 6, (p (T i) + p (T (hexNext i)))) = 0
      have hPerm : (∑ i : Fin 6, p (T (hexNext i))) = ∑ i : Fin 6, p (T i) :=
        Equiv.sum_comp hexNext (fun i => p (T i))
      rw [Finset.sum_add_distrib, hPerm, ← two_mul]
      simp [show (2 : ZMod 2) = 0 by decide]

omit [Fintype X] in
private theorem map_pair_filter_card (l : Fin 6 ↪ X) (B D : Finset (Fin 6)) :
    (((B.map l).powersetCard 2).filter (· ⊆ D.map l)).card =
      ((B.powersetCard 2).filter (· ⊆ D)).card := by
  rw [Finset.powersetCard_map, Finset.filter_map, Finset.card_map]
  congr 1
  ext r
  simp [Function.comp_def]

omit [Fintype X] in
private theorem band_two_impossible
    (htri : ∀ t ∈ F, t.card = 3)
    (htwo : ∀ x y : X, x ≠ y → (trianglesAtPair F x y).Nonempty →
      (trianglesAtPair F x y).card = 2)
    {T : Fin 6 → ↑F} (hInj : Function.Injective T) {l : Fin 6 ↪ X}
    (hMap : ∀ i, (T i).val = (bandFace (bandType 2) i).map l)
    (hAdj : ∀ i, (triangleDual F).Adj (T i) (T (i + 1)))
    (color : ↑F → Bool) (hBip : ∀ a b, (triangleDual F).Adj a b → color a ≠ color b)
    (p : ↑F → ZMod 2)
    (hp : ∀ a b, (triangleDual F).Adj a b →
        p a + p b = if a.val ∩ b.val ⊆ ({0, 1, 3} : Finset (Fin 6)).map l then 1 else 0)
    (hsupport : ∀ a b, (triangleDual F).Adj a b →
        a.val ∩ b.val ⊆ ({0, 1, 3} : Finset (Fin 6)).map l →
        a ∈ Set.range T ∨ b ∈ Set.range T) : False := by
  classical
  let G := triangleDual F
  let D : Finset (Fin 6) := {0, 1, 3}
  let C := D.map l
  let A := Finset.univ.filter fun a : ↑F => p a ≠ p (T 0)
  have hr (i : Fin 6) : ¬ (T i).val ∩ (T (i + 1)).val ⊆ C := by
    intro h
    exact band_type_two_bipartite_obstruction.2.2.1 i ((band_ridge_subset_iff hMap D i).mp h)
  have hConst : ∀ i, p (T i) = p (T 0) := ring_constant (p ∘ T) (fun i => by
    have hh := hp _ _ (hAdj i)
    change p (T i) + p (T (i + 1)) = (if (T i).val ∩ (T (i + 1)).val ⊆ C then 1 else 0) at hh
    exact (zmod_two_add_eq_zero _ _).mp (by simpa [hr i] using hh))
  have hNA (i : Fin 6) : T i ∉ A := by simp [A, hConst i]
  have cross (z w : ↑F) (hz : z ∉ A) (hzw : G.Adj z w) :
      w ∈ A ↔ z.val ∩ w.val ⊆ C := by
    have ha : p z = p (T 0) := by simpa [A] using hz
    have h' := hp z w hzw
    change p z + p w = (if z.val ∩ w.val ⊆ C then 1 else 0) at h'
    by_cases h : z.val ∩ w.val ⊆ C
    · have hn := (zmod_two_add_eq_one _ _).mp (by simpa [h] using h')
      simp [A, h, show p w ≠ p (T 0) from fun e => hn (ha.trans e.symm)]
    · have he := (zmod_two_add_eq_zero _ _).mp (by simpa [h] using h')
      simp [A, h, he.symm.trans ha]
  have htgt (z : ↑F) (hz : z ∉ A) : (A.filter fun w => G.Adj z w).card =
      if z ∈ ({T 0, T 1, T 3} : Finset ↑F) then 1 else 0 := by
    by_cases hR : z ∈ Set.range T
    · obtain ⟨i, rfl⟩ := hR
      have he : A.filter (fun w => G.Adj (T i) w) =
          Finset.univ.filter (fun w => G.Adj (T i) w ∧ (T i).val ∩ w.val ⊆ C) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hA', hG⟩ => ⟨hG, (cross _ _ hz hG).mp hA'⟩,
          fun ⟨hG, hC⟩ => ⟨(cross _ _ hz hG).mpr hC, hG⟩⟩
      rw [he]
      change (Finset.univ.filter fun w => (triangleDual F).Adj (T i) w ∧ (T i).val ∩ w.val ⊆ C).card = _
      rw [triangle_dual_ridge_filter_card htri htwo (T i) (fun r => r ⊆ C), hMap]
      change (((((bandFace (bandType 2) i).map l).powersetCard 2).filter (· ⊆ D.map l)).card) = _
      rw [map_pair_filter_card]
      simpa only [Finset.mem_insert, Finset.mem_singleton, hInj.eq_iff] using band_two_cut_incidence i
    · have he : A.filter (fun w => G.Adj z w) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w hw
        obtain ⟨hwA, hwG⟩ := Finset.mem_filter.mp hw
        rcases hsupport z w hwG ((cross z w hz hwG).mp hwA) with hzR | hwR
        · exact hR hzR
        · obtain ⟨j, rfl⟩ := hwR
          exact hNA j hwA
      have hs : z ∉ ({T 0, T 1, T 3} : Finset ↑F) := by
        intro hn
        rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hn :
          z = T 0 ∨ z = T 1 ∨ z = T 3) with rfl | rfl | rfl
        · exact hR ⟨0, rfl⟩
        · exact hR ⟨1, rfl⟩
        · exact hR ⟨3, rfl⟩
      simp [he, hs]
  have he := cubic_bipartite_three_cut_not_mixed G (triangle_dual_degree_three htri htwo)
    color hBip A (T 0) (T 1) (T 3)
    (fun e => (by decide : (0 : Fin 6) ≠ 1) (hInj e))
    (fun e => (by decide : (0 : Fin 6) ≠ 3) (hInj e))
    (fun e => (by decide : (1 : Fin 6) ≠ 3) (hInj e)) (hNA 0) (hNA 1) (hNA 3) htgt
  exact hBip (T 0) (T 1) (hAdj 0) he

/-- A canonical hexagonal band in a bipartite spherical triangle dual
has the all-three duration pattern. -/
theorem spherical_bipartite_band_regular
    (htri : ∀ t ∈ F, t.card = 3)
    (htwo : ∀ x y : X, x ≠ y → (trianglesAtPair F x y).Nonempty →
      (trianglesAtPair F x y).card = 2)
    (P : SimpleGraph X) (hA : P.IsAcyclic) (hTree : (dualOutside F P).IsTree)
    {T : Fin 6 → ↑F} (hInj : Function.Injective T) {l : Fin 6 ↪ X} (k : Fin 4)
    (hMap : ∀ i, (T i).val = (bandFace (bandType k) i).map l)
    (hAdj : ∀ i, (triangleDual F).Adj (T i) (T (i + 1)))
    (color : ↑F → Bool) (hBip : ∀ a b, (triangleDual F).Adj a b → color a ≠ color b) :
    k = 0 := by
  fin_cases k
  · rfl
  · obtain ⟨p, hp, _⟩ := band_cut_potential_and_support htri htwo P hA hTree _ T l hMap _
      band_type_one_odd.1 band_type_one_odd.2.1
    have hann := no_odd_band_cut hMap hAdj _ p hp
    change (↑((Finset.univ.filter fun i : Fin 6 =>
      bandRidge (bandType 1) i ⊆ ({1, 3, 5} : Finset (Fin 6))).card) : ZMod 2) = 0 at hann
    rw [band_type_one_odd.2.2] at hann
    exact ((by decide : (1 : ZMod 2) ≠ 0) hann).elim
  · obtain ⟨p, hp, hs⟩ := band_cut_potential_and_support htri htwo P hA hTree _ T l hMap _
      band_type_two_bipartite_obstruction.1 band_type_two_bipartite_obstruction.2.1
    exact (band_two_impossible htri htwo hInj hMap hAdj color hBip p hp hs).elim
  · obtain ⟨p, hp, _⟩ := band_cut_potential_and_support htri htwo P hA hTree _ T l hMap _
      band_type_three_odd.1 band_type_three_odd.2.1
    have hann := no_odd_band_cut hMap hAdj _ p hp
    change (↑((Finset.univ.filter fun i : Fin 6 =>
      bandRidge (bandType 3) i ⊆ ({1, 3, 5} : Finset (Fin 6))).card) : ZMod 2) = 0 at hann
    rw [band_type_three_odd.2.2] at hann
    exact ((by decide : (3 : ZMod 2) ≠ 0) hann).elim

#print axioms band_cut_potential_and_support
#print axioms spherical_bipartite_band_regular

end TruthMines.ShortLinkReconstruction
