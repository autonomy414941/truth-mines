module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.ArrayMacros

/-! A non-destructive array read in a bounded number of actual symbol
steps, with distinct finite roles for array, index, result and scratch.
This is used when storing fixed-width polynomial coefficient vectors. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured

open Function

variable {K : Type} [DecidableEq K]

/-- Array, index, destination, temporary array, temporary index,
scratch, respectively. -/
def readCellAt (r : Fin 6 ↪ K) : Cmd K Bool :=
  .seq (copyStack (r 0) (r 3) (r 5))
    (.seq (copyStack (r 1) (r 4) (r 5))
      (.seq (skipCells (r 3) (r 4))
        (.seq (readCell (r 3) (r 2)) (clear (r 3)))))

theorem readCellAt_exec (r : Fin 6 ↪ K) (pre post : List ℕ) (a : ℕ)
    (S : K → List Bool)
    (hA : S (r 0) = encodeCells (pre ++ a :: post))
    (hI : S (r 1) = List.replicate pre.length true)
    (hT : S (r 3) = []) (hU : S (r 4) = []) (hV : S (r 5) = []) :
    ∃ n ≤ 9 * (encodeCells (pre ++ a :: post)).length + 10 * pre.length + 10,
      Exec (readCellAt r) S (update S (r 2) (List.replicate a true ++ S (r 2))) n := by
  have hne : ∀ {i j : Fin 6}, i ≠ j → r i ≠ r j := fun h e => h (r.injective e)
  let A := encodeCells (pre ++ a :: post)
  let I := List.replicate pre.length true
  let S₁ := update S (r 3) A
  let S₂ := update S₁ (r 4) I
  let S₃ := update (update S₂ (r 3) (encodeCells (a::post))) (r 4) []
  let S₄ := update (update S₃ (r 3) (encodeCells post)) (r 2) (List.replicate a true ++ S₃ (r 2))
  have h₁ := copyStack_exec (r 0) (r 3) (r 5)
    (hne (by decide)) (hne (by decide)) (hne (by decide)) S hV
  rw [hA, hT, List.append_nil] at h₁
  have h1V : S₁ (r 5) = [] := by simp [S₁, hne (by decide : (5:Fin 6) ≠ 3), hV]
  have h₂ := copyStack_exec (r 1) (r 4) (r 5)
    (hne (by decide)) (hne (by decide)) (hne (by decide)) S₁ h1V
  have h1I : S₁ (r 1) = I := by simp [S₁, I, hne (by decide : (1:Fin 6) ≠ 3), hI]
  have h1U : S₁ (r 4) = [] := by simp [S₁, hne (by decide : (4:Fin 6) ≠ 3), hU]
  rw [h1I, h1U, List.append_nil, show I.length = pre.length by simp [I]] at h₂
  have h2A : S₂ (r 3) = A := by simp [S₂, S₁, hne (by decide : (3:Fin 6) ≠ 4)]
  have h2I : S₂ (r 4) = I := by simp [S₂]
  have h₃ := skipCells_exec (r 3) (r 4) (hne (by decide))
    pre (a::post) S₂ h2A h2I
  have h3A : S₃ (r 3) = List.replicate a true ++ false :: encodeCells post := by
    simp [S₃, encodeCells, hne (by decide : (3:Fin 6) ≠ 4)]
  have h₄ := readCell_exec (r 3) (r 2) (hne (by decide)) a (encodeCells post) S₃ h3A
  have h4A : S₄ (r 3) = encodeCells post := by simp [S₄, hne (by decide : (3:Fin 6) ≠ 2)]
  have h₅ := clear_exec (r 3) S₄
  rw [h4A] at h₅
  have h3dst : S₃ (r 2) = S (r 2) := by
    simp [S₃, S₂, S₁, hne (by decide : (2:Fin 6) ≠ 3), hne (by decide : (2:Fin 6) ≠ 4)]
  have he : update S₄ (r 3) [] = update S (r 2) (List.replicate a true ++ S (r 2)) := by
    unfold S₄
    rw [h3dst]
    funext k
    by_cases hk2 : k = r 2
    · subst k
      simp [hne (by decide : (2:Fin 6) ≠ 3)]
    · by_cases hk3 : k = r 3
      · subst k; simp [hk2, hT]
      · by_cases hk4 : k = r 4
        · subst k
          simp [S₃, hne (by decide : (4:Fin 6) ≠ 3),
            hne (by decide : (4:Fin 6) ≠ 2), hU]
        · simp [S₃, S₂, S₁, hk2, hk3, hk4]
  rw [he] at h₅
  have h := Exec.seq h₁ (Exec.seq h₂ (Exec.seq h₃ (Exec.seq h₄ h₅)))
  refine ⟨_, ?_, h⟩
  rw [encodeCells_length, encodeCells_length, List.sum_append, List.length_append,
      List.sum_cons, List.length_cons]
  omega

end TruthMines.Core.Complexity.FiniteStackTM2.Structured

