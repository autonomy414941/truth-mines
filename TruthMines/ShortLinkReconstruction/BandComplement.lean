module

public import TruthMines.ShortLinkReconstruction.SphericalBandCuts

/-!
# A regular band separates its complementary triangle dual
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

private theorem band_even_boundary :
    let D : Finset (Fin 6) := {0, 2, 4}
    D.card = 3 ∧ D.powersetCard 2 ⊆ bandEdges (bandType 0) ∧
    (∀ i : Fin 6, ¬ bandRidge (bandType 0) i ⊆ D) ∧
    bandPort (bandType 0) 0 ⊆ D ∧ ¬ bandPort (bandType 0) 1 ⊆ D := by decide

private theorem band_port_separated : ∀ i : Fin 6,
    (bandPort (bandType 0) i).card = 2 ∧
    bandPort (bandType 0) i ≠ bandRidge (bandType 0) i ∧
    bandPort (bandType 0) i ≠ bandRidge (bandType 0) (i - 1) := by decide

/-- A chordless regular band is not facial: the dual graph with its six
nodes removed is disconnected. One triangle-cut potential proves this
directly, without an embedding or Jordan-curve formalization. -/
theorem regular_band_complement_disconnected {X : Type*} [Fintype X] [DecidableEq X]
    {F : Finset (Finset X)} (htri : ∀ t ∈ F, t.card = 3)
    (htwo : ∀ x y : X, x ≠ y → (trianglesAtPair F x y).Nonempty →
      (trianglesAtPair F x y).card = 2)
    (P : SimpleGraph X) (hA : P.IsAcyclic) (hTree : (dualOutside F P).IsTree)
    (T : Fin 6 → ↑F) (l : Fin 6 ↪ X) (hMap : ∀ i, (T i).val = (bandFace (bandType 0) i).map l)
    (hAdj : ∀ i j, (triangleDual F).Adj (T i) (T j) ↔ j = i - 1 ∨ j = i + 1) :
    ¬ ((triangleDual F).induce (Set.range T)ᶜ).Connected := by
  classical
  intro hConn
  let D : Finset (Fin 6) := {0, 2, 4}
  let C := D.map l
  let G := triangleDual F
  obtain ⟨p, hp, hS⟩ := band_cut_potential_and_support htri htwo P hA hTree _ T l hMap D
    band_even_boundary.1 band_even_boundary.2.1
  have hConst : ∀ i, p (T i) = p (T 0) := ring_constant (p ∘ T) (fun i => by
    have hN : ¬ (T i).val ∩ (T (i + 1)).val ⊆ C := fun h =>
      band_even_boundary.2.2.1 i ((band_ridge_subset_iff hMap D i).mp h)
    have hh := hp _ _ ((hAdj i (i + 1)).mpr (Or.inr rfl))
    change p (T i) + p (T (i + 1)) = (if (T i).val ∩ (T (i + 1)).val ⊆ C then 1 else 0) at hh
    exact (zmod_two_add_eq_zero _ _).mp (by simpa [hN] using hh))
  let r (i : Fin 6) := (bandPort (bandType 0) i).map l
  have ra (i : Fin 6) : ∃ u : ↑F, G.Adj (T i) u ∧ (T i).val ∩ u.val = r i ∧ u ∉ Set.range T := by
    have hs : r i ⊆ (T i).val := by
      rw [hMap]
      exact (finset_map_subset_relabel l _ _).mpr Finset.sdiff_subset
    have hr : (r i).card = 2 := by simpa [r] using (band_port_separated i).1
    obtain ⟨u, ⟨ha, hR⟩, _⟩ := triangle_dual_ridge_neighbour htri htwo (T i) (r i) hs hr
    refine ⟨u, ha, hR, ?_⟩
    rintro ⟨j, rfl⟩
    rcases (hAdj i j).mp ha with h | h
    · rw [h, hMap, hMap, finset_map_inter_relabel, Finset.map_inj] at hR
      apply (band_port_separated i).2.2
      rw [bandRidge, hex_prev_succ, Finset.inter_comm]
      exact hR.symm
    · rw [h, hMap, hMap, finset_map_inter_relabel, Finset.map_inj] at hR
      exact (band_port_separated i).2.1 hR.symm
  obtain ⟨a, ha, hRa, haOut⟩ := ra 0
  obtain ⟨b, hb, hRb, hbOut⟩ := ra 1
  have haCross : (T 0).val ∩ a.val ⊆ C := by
    rw [hRa]
    exact (finset_map_subset_relabel l _ _).mpr band_even_boundary.2.2.2.1
  have hbCross : ¬ (T 1).val ∩ b.val ⊆ C := by
    rw [hRb]
    exact fun e => band_even_boundary.2.2.2.2 ((finset_map_subset_relabel l _ _).mp e)
  have hPA : p (T 0) ≠ p a := by
    apply (zmod_two_add_eq_one _ _).mp
    have ht := hp _ _ ha
    change p (T 0) + p a = (if (T 0).val ∩ a.val ⊆ C then 1 else 0) at ht
    simpa [haCross] using ht
  have hPB : p (T 0) = p b := by
    have ht := hp _ _ hb
    change p (T 1) + p b = (if (T 1).val ∩ b.val ⊆ C then 1 else 0) at ht
    exact (hConst 1).symm.trans ((zmod_two_add_eq_zero _ _).mp (by simpa [hbCross] using ht))
  let R := (Set.range T)ᶜ
  let obs (x : ↑R) := p x.val
  have hStep ⦃x y : ↑R⦄ (hxy : (G.induce R).Adj x y) : obs x = obs y := by
    have hn : ¬ x.val.val ∩ y.val.val ⊆ C := by
      intro h
      exact (hS _ _ hxy h).elim x.property y.property
    have hh := hp x.val y.val hxy
    change p x.val + p y.val = (if x.val.val ∩ y.val.val ⊆ C then 1 else 0) at hh
    exact (zmod_two_add_eq_zero _ _).mp (by simpa [hn] using hh)
  have hAB := constant_on_connected (G.induce R) hConn obs hStep ⟨a, haOut⟩ ⟨b, hbOut⟩
  exact hPA (hPB.trans hAB.symm)

#print axioms regular_band_complement_disconnected

end TruthMines.ShortLinkReconstruction
