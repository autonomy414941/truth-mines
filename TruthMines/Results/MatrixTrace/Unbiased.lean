module

public import TruthMines.Results.MatrixTrace.Model

/-!
# A two-dimensional unbiased inverse

The inverse uses the visible width. The empty grid tests as a constant
for every width, so the first inversion does not require the hidden width
when there are no rows. Neither inverse uses the original column labels.
-/

@[expose] public section

namespace TruthMines.Results.MatrixTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace AverageTrace

variable {p : Parameter} {n : ℕ} {U V : Grid} {I : List ℕ}

def undo (p : Parameter) (F : Probe) (m : ℕ) (U : Grid) :=
  invTest p (fun I => F (columns U I)) (List.range m)

def recover (p : Parameter) (F : Probe) (U : Grid) :=
  invTest p (undo p F (width U)) U

lemma inv_map {ι κ : Type} (p : Parameter) (u : ι → κ) (l : List ι)
    (f : List ι → ℂ) (g : List κ → ℂ)
    (h : ∀ v, v.length ≤ l.length → (∀ a ∈ v, a ∈ l) → f v = g (v.map u)) :
    invTest p f l = invTest p g (l.map u) := by
  induction l using List.reverseRecOn generalizing f g with
  | nil => simpa using h [] (by simp) (by simp)
  | append_singleton l a ih =>
    rw [List.map_append,List.map_singleton,inv_append,inv_append,
      ih (fun w => f (w++[a])) (fun w => g (w++[u a])) (by
        intro w hl hw
        rw [h (w++[a]) (by simpa) (by
          intro b hb
          exact List.mem_append.mpr ((List.mem_append.mp hb).imp_left (hw b))),
          List.map_append,List.map_singleton]),
      ih f g (by
        intro w hl hw
        exact h w (by simp; omega) fun b hb => List.mem_append_left _ (hw b hb))]

lemma undo_columns (p : Parameter) (F : Probe) (U : Grid) (I : List ℕ) :
    undo p F I.length (columns U I) = invTest p (fun J => F (columns U J)) I := by
  have hh := inv_map p (entry I) (List.range I.length)
    (fun J => F (columns (columns U I) J)) (fun J => F (columns U J))
    (fun _ _ h => congrArg F (columns_comp U h))
  rwa [entry_range] at hh

lemma recover_fixed (F : Probe) (h : 0 < (trace p (columns U I)).mass V) :
    recover p F V = invTest p (undo p F I.length) V := by
  cases V with
  | nil =>
    have he (m : ℕ) : undo p F m [] = F [] := by
      have hh := inv_geometric p 1 (F []) (List.range m)
      rw [show weighted 1 (fun _ : List ℕ => F []) = fun _ => F [] by
        funext x; simp [weighted],inverse_one,one_pow,one_mul] at hh
      exact hh
    simp only [recover,inv_nil,he]
  | cons x v =>
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (trace_mem h (List.mem_cons_self ..))
    simp [recover,width,pick]

lemma unbiased_grid (p : Parameter) (F : Probe) (h : Square n U) :
    cm (submatrix p n U) (recover p F) = F U := by
  have hI (I : List ℕ) : cm (trace p (columns U I)) (recover p F) =
      invTest p (fun J => F (columns U J)) I := by
    rw [← undo_columns,← unbiased p (undo p F I.length)]
    exact Complex.ext (econgr (P := trace p (columns U I)) fun _ h => congrArg Complex.re (recover_fixed F h))
      (econgr (P := trace p (columns U I)) fun _ h => congrArg Complex.im (recover_fixed F h))
  change cm (trace p (List.range n)) (fun I => cm (trace p (columns U I)) (recover p F)) = _
  simp_rw [hI]
  rw [unbiased,columns_range h]

end

end TruthMines.Results.MatrixTrace
