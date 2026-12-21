import TruthMines.ParityPolicy.Tables

/-!
Maintain actual words whose states span all reachable states.
Use linear dependence tests and retain the labels of independent states.
-/

open Matrix Module TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy

noncomputable section

variable {α V : Type} [AddCommGroup V] [Module Bit V]

def generated (g : α → V) (xs : List α) :=
  Submodule.span Bit (g '' {x | x ∈ xs})

theorem gen_mem {x : α} (g : α → V) {xs : List α} (hx : x ∈ xs) :
    g x ∈ generated g xs := Submodule.subset_span ⟨_,hx,rfl⟩

theorem gen_le {g : α → V} {xs : List α} {U : Submodule Bit V}
    (h : ∀ x ∈ xs, g x ∈ U) : generated g xs ≤ U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

open Classical in
def prune (g : α → V) : List α → List α
  | [] => []
  | x::xs =>
    let ys := prune g xs
    if g x ∈ generated g ys then ys else x :: ys

theorem prune_mem {g : α → V} {xs : List α} {x : α} (hx : x ∈ prune g xs) : x ∈ xs := by
  induction xs with
  | nil => exact hx
  | cons y ys ih =>
    simp only [prune] at hx
    split at hx
    · exact List.mem_cons_of_mem _ (ih hx)
    rcases List.mem_cons.mp hx with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem gen_tail (g : α → V) (x : α) (xs : List α) :
    generated g xs ≤ generated g (x :: xs) :=
  gen_le fun _ h => gen_mem _ (List.mem_cons_of_mem _ h)

theorem prune_span (g : α → V) (xs : List α) :
    generated g xs ≤ generated g (prune g xs) := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    apply gen_le
    intro y hy
    simp only [prune]
    rcases List.mem_cons.mp hy with rfl | hy
    · split
      · assumption
      · exact gen_mem _ List.mem_cons_self
    · have h := ih (gen_mem _ hy)
      split
      · exact h
      · exact gen_tail _ _ _ h

theorem prune_length [Module.Finite Bit V] (g : α → V) (xs : List α) :
    (prune g xs).length ≤ finrank Bit V := by
  refine le_trans ?_ (Submodule.finrank_le (generated g (prune g xs)))
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    by_cases hx : g x ∈ generated g (prune g xs)
    · have hpr : prune g (x :: xs) = prune g xs := by simp [prune,hx]
      rw [hpr]
      exact ih
    · have hpr : prune g (x :: xs) = x :: prune g xs := by simp [prune,hx]
      rw [hpr]
      have hlt : generated g (prune g xs) < generated g (x :: prune g xs) :=
        ⟨gen_tail _ _ _,fun h => hx (h (gen_mem _ List.mem_cons_self))⟩
      exact Nat.succ_le_of_lt (ih.trans_lt (Submodule.finrank_lt_finrank_of_lt hlt))

variable {ι : Type} [Fintype ι]

/-- An arbitrary basis of the solution space works. -/
def alphabet (S : Submodule Bit (Vec ι)) [Module.Finite Bit S] : List (Vec ι) :=
  List.ofFn fun i => (finBasis Bit S i).val

omit [Fintype ι] in
theorem alphabet_span (S : Submodule Bit (Vec ι)) [Module.Finite Bit S] :
    generated id (alphabet S) = S := by
  let B := finBasis Bit S
  have he : id '' {x | x ∈ alphabet S} = S.subtype '' Set.range B := by
    ext x; simp [alphabet, B]
  rw [generated,he,← Submodule.map_span,B.span_eq,Submodule.map_subtype_top]

theorem alphabet_size (M : Matrix ι ι Poly) (e : ℕ) :
    (alphabet (solutions M e)).length ≤ Fintype.card ι * e := by
  rw [alphabet,List.length_ofFn, ← window_dim]
  exact Submodule.finrank_mono (show solutions M e ≤ window ι e from inf_le_left)

end

end TruthMines.ParityPolicy
