module

public import TruthMines.ShortLinkReconstruction.TriangleCutPotential

/-!
# Exact ridge counts in a closed triangular surface
-/

@[expose] public section

namespace TruthMines.ShortLinkReconstruction

variable {X : Type*} [DecidableEq X]

/-- A pair in a triangle has precisely one other incident triangle. -/
theorem triangle_dual_ridge_neighbour {F : Finset (Finset X)}
    (htri : ∀ t ∈ F, t.card = 3)
    (htwo : ∀ x y : X, x ≠ y → (trianglesAtPair F x y).Nonempty →
      (trianglesAtPair F x y).card = 2)
    (t : ↑F) (r : Finset X) (hrt : r ⊆ t.val) (hrc : r.card = 2) :
    ∃! u : ↑F, (triangleDual F).Adj t u ∧ t.val ∩ u.val = r := by
  classical
  obtain ⟨a, b, hab, hr⟩ := Finset.card_eq_two.mp hrc
  have hta : a ∈ t.val := hrt (by simp [hr])
  have htb : b ∈ t.val := hrt (by simp [hr])
  let P := trianglesAtPair F a b
  have htP : t.val ∈ P := Finset.mem_filter.mpr ⟨t.property, hta, htb⟩
  have hPc : P.card = 2 := htwo a b hab ⟨t.val, htP⟩
  have hPos : 0 < (P.erase t.val).card := by rw [Finset.card_erase_of_mem htP, hPc]; decide
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hPos
  obtain ⟨hne, hzP⟩ := Finset.mem_erase.mp hz
  obtain ⟨hzF, hza, hzb⟩ := Finset.mem_filter.mp hzP
  let u : ↑F := ⟨z, hzF⟩
  have hne' : t ≠ u := fun h => hne (congrArg Subtype.val h.symm)
  have hI : t.val ∩ u.val = r := (triangle_inter_pair htri hne' hab ⟨hta, htb⟩ ⟨hza, hzb⟩).trans hr.symm
  refine ⟨u, ⟨⟨hne', hI.symm ▸ hrc⟩, hI⟩, ?_⟩
  intro w hw
  have hSub : r ⊆ w.val := fun x hx => (Finset.mem_inter.mp (hw.2.symm ▸ hx)).2
  have hwP : w.val ∈ P := Finset.mem_filter.mpr
    ⟨w.property, hSub (by simp [hr]), hSub (by simp [hr])⟩
  have hPpair : P = {t.val, u.val} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hx :
        x = t.val ∨ x = u.val) with rfl | rfl
      · exact htP
      · exact hzP
    · rw [hPc]
      simp [show t.val ≠ u.val from fun h => hne' (Subtype.ext h)]
  rw [hPpair] at hwP
  rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hwP :
    w.val = t.val ∨ w.val = u.val) with h | h
  · exact (hw.1.ne (Subtype.ext h.symm)).elim
  · exact Subtype.ext h

/-- Counting neighbours in the triangle dual is the same as counting
the pairs in the primal face satisfying the desired ridge condition. -/
theorem triangle_dual_ridge_filter_card {F : Finset (Finset X)}
    [DecidableRel (triangleDual F).Adj]
    (htri : ∀ t ∈ F, t.card = 3)
    (htwo : ∀ x y : X, x ≠ y → (trianglesAtPair F x y).Nonempty →
      (trianglesAtPair F x y).card = 2)
    (t : ↑F) (H : Finset X → Prop) [DecidablePred H] :
    (Finset.univ.filter fun u : ↑F => (triangleDual F).Adj t u ∧ H (t.val ∩ u.val)).card =
      ((t.val.powersetCard 2).filter H).card := by
  apply Finset.card_bij (fun u _ => t.val ∩ u.val)
  · intro u hu
    have hp := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hp.1.2⟩, hp.2⟩
  · intro u hu v hv he
    have hup := (Finset.mem_filter.mp hu).2
    have hvp := (Finset.mem_filter.mp hv).2
    obtain ⟨w, _, hU⟩ := triangle_dual_ridge_neighbour htri htwo t _ Finset.inter_subset_left hup.1.2
    exact (hU u ⟨hup.1, rfl⟩).trans (hU v ⟨hvp.1, he.symm⟩).symm
  · intro r hr
    obtain ⟨⟨hs, hc⟩, hh⟩ := (Finset.mem_filter.mp hr).imp_left Finset.mem_powersetCard.mp
    obtain ⟨u, ⟨ha, hR⟩, _⟩ := triangle_dual_ridge_neighbour htri htwo t r hs hc
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hR.symm ▸ hh⟩, hR⟩

theorem triangle_dual_degree_three {F : Finset (Finset X)}
    [DecidableRel (triangleDual F).Adj]
    (htri : ∀ t ∈ F, t.card = 3)
    (htwo : ∀ x y : X, x ≠ y → (trianglesAtPair F x y).Nonempty →
      (trianglesAtPair F x y).card = 2)
    (t : ↑F) : (Finset.univ.filter fun u : ↑F => (triangleDual F).Adj t u).card = 3 := by
  have h := triangle_dual_ridge_filter_card htri htwo t (fun _ => True)
  simpa [Finset.card_powersetCard, htri _ t.property] using h

/-- If a primal pair in a dual ridge is also contained in any triangle,
that triangle is one of the two endpoints of the dual edge. -/
theorem triangle_dual_incident_ridge {F : Finset (Finset X)}
    (htri : ∀ t ∈ F, t.card = 3)
    (htwo : ∀ x y : X, x ≠ y → (trianglesAtPair F x y).Nonempty →
      (trianglesAtPair F x y).card = 2)
    {a b : ↑F} (hab : (triangleDual F).Adj a b) (t : ↑F)
    (hsub : a.val ∩ b.val ⊆ t.val) : t = a ∨ t = b := by
  by_cases h : t = a
  · exact Or.inl h
  right
  let r := a.val ∩ b.val
  obtain ⟨x, y, hxy, hR⟩ := Finset.card_eq_two.mp hab.2
  have hxa : x ∈ a.val := (Finset.mem_inter.mp (by rw [hR]; simp)).1
  have hya : y ∈ a.val := (Finset.mem_inter.mp (by rw [hR]; simp)).1
  have hxt : x ∈ t.val := hsub (by rw [hR]; simp)
  have hyt : y ∈ t.val := hsub (by rw [hR]; simp)
  have hat : a.val ∩ t.val = r :=
    (triangle_inter_pair htri (fun e => h e.symm) hxy ⟨hxa, hya⟩ ⟨hxt, hyt⟩).trans hR.symm
  obtain ⟨u, _, hu⟩ := triangle_dual_ridge_neighbour htri htwo a r Finset.inter_subset_left hab.2
  exact (hu t ⟨⟨(fun e => h e.symm), hat.symm ▸ hab.2⟩, hat⟩).trans (hu b ⟨hab, rfl⟩).symm

#print axioms triangle_dual_ridge_neighbour
#print axioms triangle_dual_ridge_filter_card
#print axioms triangle_dual_degree_three
#print axioms triangle_dual_incident_ridge

end TruthMines.ShortLinkReconstruction
