module

public import TruthMines.Results.FixedOrderBases.Slots

/-! # Solving all the remaining rows of one edge

First solve the rows at each other mark independently. Subtract
their known contributions from the global row and use it to complete
the rows at the chosen mark.
-/

@[expose] public section

open Finset Matrix TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.FixedOrderBases.Lift

variable {V S : Type} {q k L : ℕ} [Fintype V] [Fintype S] [NeZero q] (D : Lift V S q k)

abbrev Vars (S : Type) [Fintype S] (q k L : ℕ) := ZMod q → Fin (width k (Fintype.card S) L)
abbrev Bundle (S : Type) [Fintype S] (q k L : ℕ) :=
  ZMod q → Pos k → Fin (width k (Fintype.card S) L)

noncomputable def linear (v : V) (x : Vars S q k L) : Row q k → ℤ
  | none => ∑ r, D.w v * signed (x r)
  | some (r, j) => atop (mask (D.used r) D.w) D.d v j * signed (x r)

noncomputable def offset (v : V) (a : Fin (L+1)) : Row q k → ℤ
  | none => 0
  | some (r, j) => if j = none then D.lookup r v a else 0

noncomputable def total (s : ZMod q) (e : S) (X : Bundle S q k L) (j : Row q k) :=
  ∑ i, D.linear (S := S) (L := L) (D.edge s e i) (fun r => X r i) j

noncomputable def globalTerm (s : ZMod q) (e : S) (_r : ZMod q)
    (x : Pos k → Fin (width k (Fintype.card S) L)) :=
  ∑ i, D.w (D.edge s e i) * signed (x i)

lemma total_global (s : ZMod q) (e : S) (X : Bundle S q k L) :
    D.total s e X none = ∑ r, D.globalTerm (L := L) s e r (X r) := by
  simp only [total, linear, globalTerm]
  rw [sum_comm]

lemma total_local (s : ZMod q) (e : S) (X : Bundle S q k L) (r : ZMod q) (j : Pos k)
    (h : ¬ (r = s ∧ j = none)) :
    D.total s e X (some (r,j)) = (D.matrix s e r *ᵥ (signed ∘ X r)) j := by
  unfold total
  simp only [linear, matrix, columns, mulVec, dotProduct, of_apply, Function.comp_apply]
  apply sum_congr rfl
  intro i _
  by_cases hr : r = s
  · have hj : j ≠ none := fun h' => h ⟨hr, h'⟩
    cases j <;> first | contradiction | rfl
  · simp [coeff, hr]

lemma total_slot (s : ZMod q) (hs : D.good s) (e : S) (X : Bundle S q k L) :
    D.total s e X (some (s,none)) = 0 := by
  apply sum_eq_zero
  intro i _
  simp [linear, atop, mask, D.used_self hs]

variable {D} (F : D.Frame L)

theorem Frame.fill {s : ZMod q} (hs : D.good s) (e : S) (y : Row q k → ℤ) :
    ∃ X : Bundle S q k L, ∀ j, j ≠ some (s,none) →
      (F.m j : ℤ) ∣ D.total s e X j - y j := by
  classical
  choose x hx using fun r => F.fits s hs e r (y ∘ useRow s r)
  let A := ∑ r ∈ univ.erase s, D.globalTerm (L := L) s e r (x r)
  let z (j : Pos k) := if j = none then y none - A else y (some (s,j))
  obtain ⟨u, hu⟩ := F.fits s hs e s z
  let X (r : ZMod q) := if r = s then u else x r
  refine ⟨X, ?_⟩
  rintro (_ | ⟨r,j⟩) h
  · have he : D.total s e X none = A + (D.matrix s e s *ᵥ (signed ∘ u)) none := by
      rw [total_global, ← sum_erase_add _ _ (mem_univ s)]
      congr 1
      · exact sum_congr rfl fun r hr => by simp [X, (mem_erase.mp hr).1]
      · simp [X, globalTerm, matrix, columns, mulVec, dotProduct, coeff, atop, mask]
    rw [he, add_comm A, ← sub_sub_eq_add_sub]
    simpa [useRow, z] using hu none
  · have hn : ¬(r = s ∧ j = none) := by simpa using h
    rw [total_local _ _ _ _ _ _ hn]
    by_cases hr : r = s
    · subst r
      have hj : j ≠ none := fun he => hn ⟨rfl, he⟩
      simpa [X, useRow, z, hj] using hu j
    · simpa [X, useRow, hr] using hx r j

end TruthMines.Results.FixedOrderBases.Lift
