module

public import TruthMines.Results.MaximumDualVC.Filling

/-!
# A Radon partition in the maximum class

Carry the simplex of a Radon-independent set to the cubical chains by
filling one dimension at a time. Disjoint faces have disjoint hulls.
Applying the mod-two partition count yields the Radon upper bound.
-/

@[expose] public section

namespace TruthMines.Results.MaximumDualVC

open Finset SharpDualVC Parity Cubical

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V]
variable {v : Fin n → V} {d : ℕ} {O : Row n} {S : Finset (Row n)}

private theorem map_through (hn : 0 < n) (hs : S ⊆ vectorClass v d O) (k : ℕ) :
    ∃ u : Finset (Row n) → Cubes n, u ∅ = unitCell none ∧
      ∀ P ⊆ S, P.card ≤ k →
        On (layer v d O P P.card n) (u P) ∧ boundary (u P) = faces u P := by
  classical
  induction k with
  | zero =>
    refine ⟨fun _ => unitCell none, rfl, fun P _ hp => ?_⟩
    have he : P = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hp)
    subst P
    exact ⟨On.cell ⟨trivial, rfl, by simp⟩, by simp [faces]⟩
  | succ k ih =>
    obtain ⟨u, he, hu⟩ := ih
    have step (P : Finset (Row n)) : ∃ w : Cubes n, P ⊆ S → P.card = k + 1 →
        On (layer v d O P P.card n) w ∧ boundary w = faces u P := by
      by_cases h : P ⊆ S ∧ P.card = k + 1
      · have ha (a : Row n) (ha : a ∈ P) : (P.erase a).card = k := by
          rw [card_erase_of_mem ha, h.2, Nat.add_sub_cancel]
        have hc : On (layer v d O P k n) (faces u P) := by
          refine On.sum fun a ha' => ?_
          have h' := (hu _ ((erase_subset ..).trans h.1) (ha a ha').le).1
          rw [ha a ha'] at h'
          exact h'.mono (layer_mono (erase_subset ..))
        have hz : boundary (faces u P) = 0 := by
          rw [faces, map_sum]
          exact (sum_congr rfl fun a ha' =>
            (hu _ ((erase_subset ..).trans h.1) (ha a ha').le).2).trans (faces_faces u P)
        have hne := card_pos.mp (h.2 ▸ Nat.succ_pos k : 0 < P.card)
        obtain ⟨w, hw, hw'⟩ := fill hn (h.1.trans hs) hne hc hz
        exact ⟨w, fun _ hp => ⟨by rwa [hp], hw'⟩⟩
      · exact ⟨0, fun hp hp' => (h ⟨hp, hp'⟩).elim⟩
    choose w hw using step
    let u' (P : Finset (Row n)) := if P.card ≤ k then u P else w P
    refine ⟨u', by simp [u', he], fun P hp hc => ?_⟩
    have hf : faces u' P = faces u P := by
      apply sum_congr rfl
      intro a ha
      have h : (P.erase a).card ≤ k := by rw [card_erase_of_mem ha]; omega
      exact ite_eq_left h
    rw [hf]
    unfold u'
    split
    · exact hu P hp ‹_›
    · exact hw P hp (by omega)

private theorem hull_mono {C P Q : Finset (Row n)} {R : Row n} (hs : P ⊆ Q)
    (h : InHull C P R) : InHull C Q R := by
  refine ⟨h.1, h.2.1.mono hs, fun i => ⟨?_, ?_⟩⟩
  · exact fun hx => (h.2.2 i).1 fun r hr => hx r (hs hr)
  · exact fun hx => (h.2.2 i).2 fun r hr => hx r (hs hr)

private theorem separated_faces (hs : RadonIndependent (vectorClass v d O) S)
    (P Q : Finset (Row n)) (hp : P ⊆ S) (hq : Q ⊆ S) (h : Disjoint P Q)
    (i : Cell n) (hi : inside v d O P i) (hj : inside v d O Q i) :
    boundary (unitCell i) = 0 := by
  rcases i with _ | ⟨R, D⟩
  · exact boundary_empty
  · have h₁ := Fits.top_inHull hi
    have hsub : Q ⊆ S \ P :=
      fun _ hr => mem_sdiff.mpr ⟨hq hr, fun hr' => disjoint_left.mp h hr' hr⟩
    have h₂ := hull_mono hsub (Fits.top_inHull hj)
    exact (hs.2 P hp h₁.2.1 h₂.2.1 ⟨_, h₁, h₂⟩).elim

/-- A direct Radon upper bound for these classes, including arbitrary
reversals of columns. -/
theorem vectorClass_radon_le (hn : 0 < n) (v : Fin n → V) (d : ℕ) (O : Row n) :
    radonNumber (vectorClass v d O) ≤ 2 * d + 1 := by
  apply radon_le
  intro S hs
  obtain ⟨u, he, hu⟩ := map_through hn hs.1 S.card
  have hon (P : Finset (Row n)) (hp : P ⊆ S) := (hu P hp (card_le_card hp)).1
  have hb : ChainMap boundary u S := fun P hp => (hu P hp (card_le_card hp)).2
  refine chain_bound boundary none boundary_twice u hb he (inside v d O)
    (fun P hp => (hon P hp).mono fun _ h => h.1) (fun P _ => inside_stable v d O P)
    (separated_faces hs) ?_
  intro P hp hbig
  apply (hon P hp).eq_zero
  rintro (_ | ⟨R, D⟩) h
  · have ha : 0 = P.card := h.2.1
    omega
  · obtain ⟨hfit, hgrade, _⟩ := layer_cube.mp h
    have := hfit.card_le
    omega

end TruthMines.Results.MaximumDualVC
