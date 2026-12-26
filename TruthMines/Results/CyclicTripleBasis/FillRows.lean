module

public import TruthMines.Results.CyclicTripleBasis.Slots

/-! # Solving all the remaining rows of one edge

First solve the three rows at each other mark independently. Subtract
their known contributions from the global row and use it to complete
the three rows at the chosen mark.
-/

@[expose] public section

open Finset Matrix
open scoped Classical

namespace TruthMines.Results.CyclicTripleBasis.Design

variable {V S : Type} {q L : ℕ} [Fintype V] [Fintype S] [NeZero q] (D : Design V S q)

abbrev Vars (S : Type) [Fintype S] (q L : ℕ) := ZMod q → Fin (width (Fintype.card S) L)
abbrev Bundle (S : Type) [Fintype S] (q L : ℕ) :=
  ZMod q → Fin 3 → Fin (width (Fintype.card S) L)

noncomputable def linear (v : V) (x : Vars S q L) : LiftRow q → ℤ
  | none => ∑ r, ident v ^ 2 * signed (x r)
  | some (r, j) => ![D.square r v, 1, ident v] j * signed (x r)

noncomputable def offset (v : V) (a : Fin (L+1)) : LiftRow q → ℤ
  | none => 0
  | some (r, j) => if j = 0 then D.lookup r v a else 0

noncomputable def total (s : ZMod q) (e : S) (X : Bundle S q L) (j : LiftRow q) :=
  ∑ i, D.linear (S := S) (L := L) (D.edge s e i) (fun r => X r i) j

noncomputable def globalTerm (s : ZMod q) (e : S) (_r : ZMod q)
    (x : Fin 3 → Fin (width (Fintype.card S) L)) :=
  ∑ i, ident (D.edge s e i) ^ 2 * signed (x i)

lemma total_global (s : ZMod q) (e : S) (X : Bundle S q L) :
    D.total s e X none = ∑ r, D.globalTerm (L := L) s e r (X r) := by
  simp only [total, linear, globalTerm]
  rw [sum_comm]

lemma total_local (s : ZMod q) (e : S) (X : Bundle S q L) (r : ZMod q) (j : Fin 3)
    (h : ¬ (r = s ∧ j = 0)) :
    D.total s e X (some (r,j)) = (D.matrix s e r *ᵥ (signed ∘ X r)) j := by
  unfold total
  simp only [linear, matrix, mulVec, dotProduct, of_apply, Function.comp_apply]
  apply sum_congr rfl
  intro i _
  by_cases hr : r = s
  · have hj : j ≠ 0 := fun h' => h ⟨hr, h'⟩
    fin_cases j <;> first | contradiction | rfl
  · simp [coeff, hr]

lemma total_slot (s : ZMod q) (hs : D.good s) (e : S) (X : Bundle S q L) :
    D.total s e X (some (s,0)) = 0 := by
  apply sum_eq_zero
  intro i _
  have hu : D.used s (D.edge s e i) := ⟨hs, e, i, rfl⟩
  simp [linear, square, hu]

variable {D} (F : D.Frame L)

theorem Frame.fill {s : ZMod q} (hs : D.good s) (e : S) (y : LiftRow q → ℤ) :
    ∃ X : Bundle S q L, ∀ j, j ≠ some (s,0) →
      (F.m j : ℤ) ∣ D.total s e X j - y j := by
  classical
  choose x hx using fun r => F.fits s hs e r (y ∘ useRow s r)
  let A := ∑ r ∈ univ.erase s, D.globalTerm (L := L) s e r (x r)
  let z (j : Fin 3) := if j = 0 then y none - A else y (some (s,j))
  obtain ⟨u, hu⟩ := F.fits s hs e s z
  let X (r : ZMod q) := if r = s then u else x r
  refine ⟨X, ?_⟩
  rintro (_ | ⟨r,j⟩) h
  · have he : D.total s e X none = A + (D.matrix s e s *ᵥ (signed ∘ u)) 0 := by
      rw [total_global, ← sum_erase_add _ _ (mem_univ s)]
      congr 1
      · exact sum_congr rfl fun r hr => by simp [X, (mem_erase.mp hr).1]
      · simp [X, globalTerm, matrix, mulVec, dotProduct, coeff]
    rw [he, add_comm A, ← sub_sub_eq_add_sub]
    simpa [useRow, z] using hu 0
  · have hn : ¬(r = s ∧ j = 0) := by simpa using h
    rw [total_local _ _ _ _ _ _ hn]
    by_cases hr : r = s
    · subst r
      have hj : j ≠ 0 := fun he => hn ⟨rfl, he⟩
      simpa [X, useRow, z, hj] using hu j
    · simpa [X, useRow, hr] using hx r j

end TruthMines.Results.CyclicTripleBasis.Design
