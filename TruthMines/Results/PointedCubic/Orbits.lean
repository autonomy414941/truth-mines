module

public import TruthMines.Results.PointedCubic.Circulant

/-! Five orbits of squarefree cubics and the two cyclic relations. -/

public section

namespace TruthMines.Results.PointedCubic

variable {M : Type*} [AddCommGroup M]

/-- The last two indices of a triple are offsets from the first. -/
structure Relations (t : Fin 7 → Fin 7 → Fin 7 → M) : Prop where
  square : ∀ i a, t i a a = 0
  swap : ∀ i a b, t i a b = t i b a
  rotate : ∀ i a b, t i a b = t (i+a) (b-a) (-a)
  mixed : ∀ i a, t i a 1 = t i a (a+1)
  band : ∀ i k, k = 2 ∨ k = 3 → ∑ a, t i a (a+k) = 0

private abbrev basic (a b : Fin 7) :=
  a = b ∨ a = 0 ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
    (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 2 ∧ b = 4)

private instance basicDec (a b : Fin 7) : Decidable (basic a b) := by
  unfold basic
  infer_instance

private theorem classify : ∀ a b : Fin 7,
    basic a b ∨ basic b a ∨ basic (b-a) (-a) ∨ basic (-a) (b-a) ∨
      basic (a-b) (-b) ∨ basic (-b) (a-b) := by
  decide

private theorem seven (f : Fin 7 → M) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

namespace Relations

variable {t : Fin 7 → Fin 7 → Fin 7 → M} (r : Relations t)
include r

theorem repeated (i a : Fin 7) : t i 0 a = 0 := by
  rw [r.swap, r.rotate i a 0, zero_sub, r.square]

theorem consecutive (i : Fin 7) : t i 1 2 = 0 := by
  exact (r.mixed i 1).symm.trans (r.square i 1)

theorem short (i : Fin 7) : t i 2 3 = 0 := by
  exact (r.mixed i 2).symm.trans ((r.swap i 2 1).trans (r.consecutive i))

theorem long (i : Fin 7) : t i 3 4 = t i 1 3 := by
  exact (r.mixed i 3).symm.trans (r.swap i 3 1)

theorem first_band (i : Fin 7) :
    t i 1 3 + t i 2 4 + t (i+3) 2 4 = 0 := by
  have h := r.band i 2 (Or.inl rfl)
  rw [seven] at h
  change t i 0 2 + (t i 1 3 + (t i 2 4 + (t i 3 5 + (t i 4 6 +
    (t i 5 0 + t i 6 1))))) = 0 at h
  have v35 : t i 3 5 = t (i+3) 2 4 := r.rotate i 3 5
  have v46 : t i 4 6 = 0 := (r.rotate i 4 6).trans (r.short (i+4))
  have v61 : t i 6 1 = 0 :=
    (r.rotate i 6 1).trans ((r.swap (i+6) 2 1).trans (r.consecutive _))
  rw [r.repeated, v35, v46, r.swap i 5 0, r.repeated, v61] at h
  simpa only [zero_add, add_zero, add_assoc] using h

theorem second_band (i : Fin 7) :
    t (i+4) 1 3 + t (i+5) 2 4 + t (i+3) 1 3 + t (i+6) 1 3 = 0 := by
  have h := r.band i 3 (Or.inr rfl)
  rw [seven] at h
  change t i 0 3 + (t i 1 4 + (t i 2 5 + (t i 3 6 + (t i 4 0 +
    (t i 5 1 + t i 6 2))))) = 0 at h
  have v14 : t i 1 4 = t (i+4) 1 3 :=
    (r.swap i 1 4).trans ((r.rotate i 4 1).trans
      ((r.swap (i+4) 4 3).trans (r.long _)))
  have v25 : t i 2 5 = t (i+5) 2 4 :=
    (r.swap i 2 5).trans ((r.rotate i 5 2).trans (r.swap (i+5) 4 2))
  have v36 : t i 3 6 = t (i+3) 1 3 := (r.rotate i 3 6).trans (r.long _)
  have v51 : t i 5 1 = 0 :=
    (r.rotate i 5 1).trans ((r.swap (i+5) 3 2).trans (r.short _))
  have v62 : t i 6 2 = t (i+6) 1 3 := (r.rotate i 6 2).trans (r.swap (i+6) 3 1)
  rw [r.repeated, v14, v25, v36, r.swap i 4 0, r.repeated, v51, v62] at h
  simpa only [zero_add, add_zero, add_assoc] using h

theorem zero [Module ℚ M] (i a b : Fin 7) : t i a b = 0 := by
  obtain ⟨hd,he⟩ := solve (fun j => t j 1 3) (fun j => t j 2 4)
    r.first_band r.second_band
  have hz (j u v : Fin 7) (h : basic u v) : t j u v = 0 := by
    rcases h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact r.square _ _
    · exact r.repeated _ _
    · exact r.consecutive _
    · exact r.short _
    · exact hd _
    · exact (r.long _).trans (hd _)
    · exact he _
  rcases classify a b with h | h | h | h | h | h
  · exact hz _ _ _ h
  · exact (r.swap i a b).trans (hz _ _ _ h)
  · exact (r.rotate i a b).trans (hz _ _ _ h)
  · rw [r.rotate, r.swap]
    exact hz _ _ _ h
  · rw [r.swap, r.rotate]
    exact hz _ _ _ h
  · rw [r.swap, r.rotate, r.swap]
    exact hz _ _ _ h

end Relations

end TruthMines.Results.PointedCubic
