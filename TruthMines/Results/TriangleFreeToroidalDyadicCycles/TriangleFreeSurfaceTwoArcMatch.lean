module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceCollisions

/-!
# Resolving the two possible intersections of a pair of hexagonal arcs

Only one pair or two consecutive pairs of exterior points can match.
Under these hypotheses, the checked octagons exclude all double hits
and all single hits except the two extreme point contacts.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

def twoHexCenterLabel (i : Fin 5) : Fin 14 := i.castLE (by decide)

private theorem two_hex_labels :
    ∀ a : Fin 14, a ≠ 9 →
      (∃ i, twoHexCenterLabel i = a) ∨ (∃ i, firstHexArc i = a) ∨ (∃ i, secondHexArc i = a) := by
  decide

private theorem one_contact_unused : ∀ i j, (9 : Fin 14) ∉ oneContactOctagon i j := by decide
private theorem edge_contact_unused : ∀ b i j, (9 : Fin 14) ∉ edgeContactOctagon b i j := by decide

structure TwoHexCollisionData {V : Type*} (G : SimpleGraph V) (f : Fin 14 → V) : Prop where
  edges : ∀ a b, twoHexArcEdge a b = true → G.Adj (f a) (f b)
  center_inj : Function.Injective (f ∘ twoHexCenterLabel)
  left_inj : Function.Injective (f ∘ firstHexArc)
  right_inj : Function.Injective (f ∘ secondHexArc)
  center_left : ∀ a b, f (twoHexCenterLabel a) ≠ f (firstHexArc b)
  center_right : ∀ a b, f (twoHexCenterLabel a) ≠ f (secondHexArc b)
  contacts_bounded : ∀ a b, f (firstHexArc a) = f (secondHexArc b) → a.val < 3 ∧ 0 < b.val
  contacts_proper : ∀ a b c d, a ≠ c →
    f (firstHexArc a) = f (secondHexArc b) → f (firstHexArc c) = f (secondHexArc d) →
    (a.val + 1 = c.val ∨ c.val + 1 = a.val) ∧ (b.val + 1 = d.val ∨ d.val + 1 = b.val) ∧
    ∀ p q, f (firstHexArc p) = f (secondHexArc q) → (p = a ∧ q = b) ∨ (p = c ∧ q = d)

namespace TwoHexCollisionData

variable {V : Type*} {G : SimpleGraph V} {f : Fin 14 → V} (D : TwoHexCollisionData G f)

include D in
private theorem same_rep {rep : Fin 14 → Fin 14}
    (hCross : ∀ a b, f (firstHexArc a) = f (secondHexArc b) →
      rep (firstHexArc a) = rep (secondHexArc b))
    {a b : Fin 14} (ha : a ≠ 9) (hb : b ≠ 9) (he : f a = f b) : rep a = rep b := by
  rcases two_hex_labels a ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases two_hex_labels b hb with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [D.center_inj he]
  · exact False.elim (D.center_left i j he)
  · exact False.elim (D.center_right i j he)
  · exact False.elim (D.center_left j i he.symm)
  · rw [D.left_inj he]
  · exact hCross i j he
  · exact False.elim (D.center_right j i he.symm)
  · exact (hCross j i he.symm).symm
  · rw [D.right_inj he]

include D in
private theorem contact_octagon {rep : Fin 14 → Fin 14} {vs : List (Fin 14)}
    (hNo9 : (9 : Fin 14) ∉ vs)
    (hPreserve : ∀ a, f (rep a) = f a)
    (hCross : ∀ a b, f (firstHexArc a) = f (secondHexArc b) →
      rep (firstHexArc a) = rep (secondHexArc b))
    (row : CheckedCollapsedOctagon twoHexArcEdge rep vs) : HasCycleLength G 8 := by
  refine checkedOctagon_realizes f ?_ (fun _ _ h => collapsedEdge_sound f hPreserve D.edges h) row.1
  intro a ha b hb he
  have haa : a ≠ 9 := fun h => hNo9 (h ▸ ha)
  have hbb : b ≠ 9 := fun h => hNo9 (h ▸ hb)
  rw [← row.2 a ha, ← row.2 b hb]
  exact D.same_rep hCross haa hbb he

private theorem single_contact_pair :
    ∀ (i j : Fin 3), singleContactRep i j (firstHexArc ⟨i.val, by have := i.isLt; omega⟩) =
      singleContactRep i j (secondHexArc ⟨j.val + 1, by have := j.isLt; omega⟩) := by decide

include D in
theorem unique_interior_match_has_C8 {a b : Fin 4}
    (hEq : f (firstHexArc a) = f (secondHexArc b))
    (hMiddle : 2 ≤ a.val + b.val ∧ a.val + b.val ≤ 4)
    (hOnly : ∀ p q, f (firstHexArc p) = f (secondHexArc q) → p = a ∧ q = b) :
    HasCycleLength G 8 := by
  obtain ⟨ha, hb⟩ := D.contacts_bounded _ _ hEq
  let i : Fin 3 := ⟨a.val, ha⟩
  let j : Fin 3 := ⟨b.val - 1, by have := b.isLt; omega⟩
  have hai : (⟨i.val, by have := i.isLt; omega⟩ : Fin 4) = a := Fin.ext rfl
  have hbj : (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin 4) = b := Fin.ext (by dsimp [j]; omega)
  have hKept (x : Fin 14) : f (singleContactRep i j x) = f x := by
    unfold singleContactRep
    rw [hai, hbj]
    split
    · next h => rwa [h]
    · rfl
  have hCross (p q : Fin 4) (h : f (firstHexArc p) = f (secondHexArc q)) :
      singleContactRep i j (firstHexArc p) = singleContactRep i j (secondHexArc q) := by
    obtain ⟨rfl, rfl⟩ := hOnly _ _ h
    simpa only [hai, hbj] using single_contact_pair i j
  refine D.contact_octagon (one_contact_unused i j) hKept hCross (single_contact_octagon_checked i j ?_)
  dsimp [i, j]
  omega

def edgeLeftA (i : Fin 2) : Fin 4 := ⟨i.val, by have := i.isLt; omega⟩
def edgeLeftB (i : Fin 2) : Fin 4 := ⟨i.val + 1, by have := i.isLt; omega⟩

def edgeRightA (rev : Bool) (j : Fin 2) : Fin 4 :=
  ⟨j.val + 1 + (if rev then 1 else 0), by have := j.isLt; split <;> omega⟩

def edgeRightB (rev : Bool) (j : Fin 2) : Fin 4 :=
  ⟨j.val + 1 + (if rev then 0 else 1), by have := j.isLt; split <;> omega⟩

private theorem edge_contact_pairs : ∀ r i j,
    edgeContactRep r i j (firstHexArc (edgeLeftA i)) =
      edgeContactRep r i j (secondHexArc (edgeRightA r j)) ∧
    edgeContactRep r i j (firstHexArc (edgeLeftB i)) =
      edgeContactRep r i j (secondHexArc (edgeRightB r j)) := by decide

private theorem edge_contacts_order (a b c e : Fin 4)
    (ha : a.val < 3) (hc : c.val < 3) (hb : 0 < b.val) (he : 0 < e.val)
    (h₁ : a.val + 1 = c.val ∨ c.val + 1 = a.val)
    (h₂ : b.val + 1 = e.val ∨ e.val + 1 = b.val) :
    ∃ r : Bool, ∃ i j : Fin 2,
      (edgeLeftA i = a ∧ edgeRightA r j = b ∧ edgeLeftB i = c ∧ edgeRightB r j = e) ∨
      (edgeLeftA i = c ∧ edgeRightA r j = e ∧ edgeLeftB i = a ∧ edgeRightB r j = b) := by
  have hb' := b.isLt
  have he' := e.isLt
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · refine ⟨false, ⟨a.val, by omega⟩, ⟨b.val - 1, by omega⟩, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      apply Fin.ext <;> simp [edgeLeftA, edgeLeftB, edgeRightA, edgeRightB] <;> omega
  · refine ⟨true, ⟨a.val, by omega⟩, ⟨e.val - 1, by omega⟩, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      apply Fin.ext <;> simp [edgeLeftA, edgeLeftB, edgeRightA, edgeRightB] <;> omega
  · refine ⟨true, ⟨c.val, by omega⟩, ⟨b.val - 1, by omega⟩, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      apply Fin.ext <;> simp [edgeLeftA, edgeLeftB, edgeRightA, edgeRightB] <;> omega
  · refine ⟨false, ⟨c.val, by omega⟩, ⟨e.val - 1, by omega⟩, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      apply Fin.ext <;> simp [edgeLeftA, edgeLeftB, edgeRightA, edgeRightB] <;> omega

include D in
private theorem paired_contacts_has_C8 {r : Bool} {i j : Fin 2}
    (hA : f (firstHexArc (edgeLeftA i)) = f (secondHexArc (edgeRightA r j)))
    (hB : f (firstHexArc (edgeLeftB i)) = f (secondHexArc (edgeRightB r j)))
    (hOnly : ∀ p q, f (firstHexArc p) = f (secondHexArc q) →
      (p = edgeLeftA i ∧ q = edgeRightA r j) ∨ (p = edgeLeftB i ∧ q = edgeRightB r j)) :
    HasCycleLength G 8 := by
  have hKept (x : Fin 14) : f (edgeContactRep r i j x) = f x := by
    change f (if x = secondHexArc (edgeRightA r j) then firstHexArc (edgeLeftA i)
      else if x = secondHexArc (edgeRightB r j) then firstHexArc (edgeLeftB i) else x) = f x
    by_cases h₁ : x = secondHexArc (edgeRightA r j)
    · simp only [h₁, ite_true]
      exact hA
    · simp only [h₁, ite_false]
      by_cases h₂ : x = secondHexArc (edgeRightB r j)
      · simp only [h₂, ite_true]
        exact hB
      · simp only [h₂, ite_false]
  have hCross (p q : Fin 4) (h : f (firstHexArc p) = f (secondHexArc q)) :
      edgeContactRep r i j (firstHexArc p) = edgeContactRep r i j (secondHexArc q) := by
    rcases hOnly _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (edge_contact_pairs r i j).1
    · exact (edge_contact_pairs r i j).2
  exact D.contact_octagon (edge_contact_unused r i j) hKept hCross (edge_contact_octagon_checked r i j)

include D in
theorem two_matches_has_C8 {a b c e : Fin 4} (hNe : a ≠ c)
    (h₁ : f (firstHexArc a) = f (secondHexArc b)) (h₂ : f (firstHexArc c) = f (secondHexArc e)) :
    HasCycleLength G 8 := by
  obtain ⟨ha, hb⟩ := D.contacts_bounded _ _ h₁
  obtain ⟨hc, he⟩ := D.contacts_bounded _ _ h₂
  obtain ⟨hA, hB, hRest⟩ := D.contacts_proper _ _ _ _ hNe h₁ h₂
  obtain ⟨r, i, j, h⟩ := edge_contacts_order a b c e ha hc hb he hA hB
  rcases h with ⟨hLa, hRa, hLb, hRb⟩ | ⟨hLa, hRa, hLb, hRb⟩
  · exact D.paired_contacts_has_C8 (r := r) (i := i) (j := j) (by simpa only [hLa, hRa] using h₁)
      (by simpa only [hLb, hRb] using h₂)
      (fun p q h => by simpa only [hLa, hRa, hLb, hRb] using hRest p q h)
  · exact D.paired_contacts_has_C8 (r := r) (i := i) (j := j) (by simpa only [hLa, hRa] using h₂)
      (by simpa only [hLb, hRb] using h₁)
      (fun p q h => by simpa only [hLa, hRa, hLb, hRb, or_comm] using hRest p q h)

include D in
theorem only_extreme_single_contacts (hNo8 : ¬ HasCycleLength G 8) {a b : Fin 4}
    (hEq : f (firstHexArc a) = f (secondHexArc b)) :
    (a.val = 0 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) := by
  obtain ⟨ha, hb⟩ := D.contacts_bounded _ _ hEq
  have hb' := b.isLt
  by_contra h
  have hOnly (p q : Fin 4) (hm : f (firstHexArc p) = f (secondHexArc q)) : p = a ∧ q = b := by
    by_cases hpa : p = a
    · refine ⟨hpa, D.right_inj ?_⟩
      subst p
      exact hm.symm.trans hEq
    · exact False.elim (hNo8 (D.two_matches_has_C8 hpa hm hEq))
  exact hNo8 (D.unique_interior_match_has_C8 hEq (by omega) hOnly)

end TwoHexCollisionData
end TruthMines.Results.TriangleFreeToroidalDyadicCycles
