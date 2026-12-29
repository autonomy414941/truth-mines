module

public import TruthMines.Results.AlternatingRank.Gram
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.Data.List.OfFn

/-! Package the list contraction as a matrix-valued alternating map. -/

@[expose] public section

namespace TruthMines.AlternatingRank

private theorem update_front {V : Type*} {k : ℕ} (x : Fin k → V) (i : Fin k) :
    ∃ l : List V, ∀ a : V, (List.ofFn (Function.update x i a)).Perm (a::l) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      refine ⟨List.ofFn (fun j : Fin k => x j.succ), fun a => ?_⟩
      rw [List.ofFn_succ]
      simp
    | succ i =>
      obtain ⟨l, hl⟩ := ih (fun j => x j.succ) i
      refine ⟨x 0 :: l, fun a => ?_⟩
      have hh : (fun j : Fin k => Function.update x i.succ a j.succ) =
          Function.update (fun j => x j.succ) i a := by
        funext j
        by_cases h : j = i
        · subst j; simp
        · simp [Function.update_of_ne, h]
      rw [List.ofFn_succ, hh, Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
      exact (List.Perm.cons _ (hl a)).trans (List.Perm.swap _ _ _)

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CharP R 2]

private theorem repeated {l : List (ι → R)} (h : ¬ l.Nodup) (f : Bits ι → R) :
    applyList l f = 0 := by
  induction l with
  | nil => exact False.elim (h List.nodup_nil)
  | cons a l ih =>
    by_cases ha : a ∈ l
    · obtain ⟨r,s,e⟩ := List.mem_iff_append.mp ha
      rw [e, apply_perm (List.Perm.cons a List.perm_middle), applyList, applyList, deriv_sq]
    · rw [applyList, ih (fun hn => h (List.nodup_cons.mpr ⟨ha, hn⟩))]
      funext x
      simp [deriv]

private abbrev standardDec (k : ℕ) : DecidableEq (Fin k) := inferInstance

def form (f : Bits ι → R) (k : ℕ) : (ι → R) [⋀^Fin k]→ₗ[R] Matrix ι ι R where
  toFun x := gram f (List.ofFn x)
  map_update_add' x i a b := by
    rename_i d
    have he : d = standardDec k := Subsingleton.elim _ _
    subst d
    obtain ⟨l, hl⟩ := update_front x i
    rw [gram_perm f (hl _), gram_perm f (hl a), gram_perm f (hl b), gram_add]
  map_update_smul' x i t a := by
    rename_i d
    have he : d = standardDec k := Subsingleton.elim _ _
    subst d
    obtain ⟨l, hl⟩ := update_front x i
    rw [gram_perm f (hl _), gram_perm f (hl a), gram_smul]
  map_eq_zero_of_eq' x i j h hij := by
    have hr : ¬ (List.ofFn x).Nodup := fun hn => hij ((List.nodup_ofFn.mp hn) h)
    ext a b
    simp [gram, repeated hr]

theorem form_apply (f : Bits ι → R) (k : ℕ) (x : Fin k → ι → R) :
    form f k x = gram f (List.ofFn x) := rfl

end TruthMines.AlternatingRank
