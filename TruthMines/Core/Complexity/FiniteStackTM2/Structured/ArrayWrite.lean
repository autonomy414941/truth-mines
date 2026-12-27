module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.ArrayAccess

/-! A polynomial-cost in-place update of a delimiter-separated unary
array. The prefix is reversed onto a temporary stack, the old cell is
replaced, and the prefix is restored. Index, value and scratch roles
are distinct and all temporary stacks are empty again on return. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured

open Function

variable {K : Type} [DecidableEq K]

theorem encodeCells_append (xs ys : List ℕ) :
    encodeCells (xs ++ ys) = encodeCells xs ++ encodeCells ys := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      simp [encodeCells, ih, List.append_assoc]

/-- Transfer one encoded cell to a prefix stack, reversing its symbols. -/
def moveCell (src dst : K) : Cmd K Bool :=
  .seq (.loop src isUnaryTop (.move src dst)) (.move src dst)

theorem moveCell_exec (src dst : K) (hne : src ≠ dst)
    (a : ℕ) (tail : List Bool) (S : K → List Bool)
    (hs : S src = List.replicate a true ++ false :: tail) :
    Exec (moveCell src dst) S
      (update (update S src tail) dst ((encodeCells [a]).reverse ++ S dst)) (2*a+2) := by
  let S' := update (update S src (false :: tail)) dst (List.replicate a true ++ S dst)
  have h₁ := readCellContent_exec src dst hne a tail S hs
  have h₂ := Exec.move src dst S'
  have hs' : S' src = false :: tail := by simp [S', hne]
  have hd' : S' dst = List.replicate a true ++ S dst := by simp [S']
  have he : takeTop S' src dst true =
      update (update S src tail) dst ((encodeCells [a]).reverse ++ S dst) := by
    simp [takeTop, hs', Ne.symm hne, hd', encodeCells]
    funext k
    by_cases hk : k = dst
    · subst k; simp [S']
    · by_cases hk' : k = src <;> simp [S', hk, hk', hne]
  rw [he] at h₂
  have h := Exec.seq h₁ h₂
  simpa only [moveCell, show 2*a+2 = (2*a+1)+1 by omega] using h

/-- Reverse a whole array prefix into a buffer, consuming the separate
unary number of cells. -/
def movePrefix (src idx dst : K) : Cmd K Bool :=
  .loop idx Option.isSome (.seq (moveCell src dst) (.pop idx))

theorem movePrefix_exec (src idx dst : K)
    (hsi : src ≠ idx) (hsd : src ≠ dst) (hid : idx ≠ dst)
    (pre post : List ℕ) (S : K → List Bool)
    (hs : S src = encodeCells (pre ++ post))
    (hi : S idx = List.replicate pre.length true) :
    Exec (movePrefix src idx dst) S
      (update (update (update S src (encodeCells post)) idx [])
        dst ((encodeCells pre).reverse ++ S dst))
      (2*pre.sum+4*pre.length+1) := by
  induction pre generalizing S with
  | nil =>
      have he : update (update (update S src (encodeCells post)) idx []) dst
          ((encodeCells []).reverse ++ S dst) = S := by
        simp only [List.nil_append] at hs
        simp only [List.length_nil, List.replicate_zero] at hi
        rw [← hs, update_eq_self, ← hi, update_eq_self]
        simp [encodeCells]
      rw [he]
      exact Exec.loopFalse (by simp [hi])
  | cons a as ih =>
      let S₁ := update (update S src (encodeCells (as ++ post))) dst
        ((encodeCells [a]).reverse ++ S dst)
      let S' := update S₁ idx (S₁ idx).tail
      have h₁ : Exec (moveCell src dst) S S₁ (2*a+2) :=
        moveCell_exec src dst hsd a (encodeCells (as ++ post)) S (by simpa [encodeCells] using hs)
      have h₂ := Exec.pop idx S₁
      have h's : S' src = encodeCells (as ++ post) := by simp [S', S₁, hsi, hsd]
      have h'i : S' idx = List.replicate as.length true := by simp [S', S₁, hid, Ne.symm hsi, hi]
      have h'd : S' dst = (encodeCells [a]).reverse ++ S dst := by simp [S', S₁, Ne.symm hid]
      have hr := ih S' h's h'i
      have he : update (update (update S' src (encodeCells post)) idx []) dst
          ((encodeCells as).reverse ++ S' dst) =
          update (update (update S src (encodeCells post)) idx []) dst
            ((encodeCells (a::as)).reverse ++ S dst) := by
        rw [h'd, show a::as = [a] ++ as by rfl, encodeCells_append,
          List.reverse_append, List.append_assoc]
        funext k
        by_cases hd : k = dst
        · subst k; simp
        · by_cases hi' : k = idx
          · subst k; simp [hid]
          · by_cases hs' : k = src <;> simp [S', S₁, hd, hi', hs', hsi, hsd]
      rw [he] at hr
      have h := Exec.loopTrue (show ((S idx).head?).isSome = true by simp [hi])
        (Exec.seq h₁ h₂) hr
      simpa only [movePrefix, List.sum_cons, List.length_cons,
        show 2*(a+as.sum)+4*(as.length+1)+1 =
          1+((2*a+2)+1)+(2*as.sum+4*as.length+1) by omega] using h

/-- Overwrite the selected array cell with the unary value. Roles are
array, index, value, prefix, temporary index, scratch. -/
def writeCellAt (r : Fin 6 ↪ K) : Cmd K Bool :=
  .seq (copyStack (r 1) (r 4) (r 5))
    (.seq (movePrefix (r 0) (r 4) (r 3))
      (.seq (dropCell (r 0))
        (.seq (.push (r 0) false)
          (.seq (copyStack (r 2) (r 0) (r 5))
            (reverseMove (r 3) (r 0))))))

theorem writeCellAt_exec (r : Fin 6 ↪ K) (pre post : List ℕ) (old new : ℕ)
    (S : K → List Bool)
    (hA : S (r 0) = encodeCells (pre ++ old :: post))
    (hI : S (r 1) = List.replicate pre.length true)
    (hN : S (r 2) = List.replicate new true)
    (hT : S (r 3) = []) (hU : S (r 4) = []) (hV : S (r 5) = []) :
    ∃ n ≤ 6 * (encodeCells (pre ++ old :: post)).length + 10 * pre.length + 6 * new + 10,
      Exec (writeCellAt r) S (update S (r 0) (encodeCells (pre ++ new :: post))) n := by
  have hne : ∀ {i j : Fin 6}, i ≠ j → r i ≠ r j := fun h e => h (r.injective e)
  let S₁ := update S (r 4) (List.replicate pre.length true)
  have h₁ := copyStack_exec (r 1) (r 4) (r 5) (hne (by decide)) (hne (by decide))
    (hne (by decide)) S hV
  rw [hI, hU, List.append_nil, List.length_replicate] at h₁
  have h1A : S₁ (r 0) = encodeCells (pre ++ old :: post) := by
    simp [S₁, hne (by decide : (0:Fin 6) ≠ 4), hA]
  have h1I : S₁ (r 4) = List.replicate pre.length true := by simp [S₁]
  have h1T : S₁ (r 3) = [] := by simp [S₁, hne (by decide : (3:Fin 6) ≠ 4), hT]
  let S₂ := update (update (update S₁ (r 0) (encodeCells (old::post))) (r 4) [])
    (r 3) (encodeCells pre).reverse
  have h₂ := movePrefix_exec (r 0) (r 4) (r 3)
    (hne (by decide)) (hne (by decide)) (hne (by decide)) pre (old::post) S₁ h1A h1I
  rw [h1T, List.append_nil] at h₂
  let S₃ := update S₂ (r 0) (encodeCells post)
  have h2A : S₂ (r 0) = List.replicate old true ++ false :: encodeCells post := by
    simp [S₂, hne (by decide : (0:Fin 6) ≠ 3), hne (by decide : (0:Fin 6) ≠ 4), encodeCells]
  have h₃ := dropCell_exec (r 0) old (encodeCells post) S₂ h2A
  let S₄ := update S₃ (r 0) (false :: encodeCells post)
  have h₄ := Exec.push (r 0) false S₃
  have h3A : S₃ (r 0) = encodeCells post := by simp [S₃]
  rw [h3A] at h₄
  have h4N : S₄ (r 2) = List.replicate new true := by
    simp [S₄, S₃, S₂, S₁, hne (by decide : (2:Fin 6) ≠ 0),
      hne (by decide : (2:Fin 6) ≠ 3), hne (by decide : (2:Fin 6) ≠ 4), hN]
  have h4V : S₄ (r 5) = [] := by
    simp [S₄, S₃, S₂, S₁, hne (by decide : (5:Fin 6) ≠ 0),
      hne (by decide : (5:Fin 6) ≠ 3), hne (by decide : (5:Fin 6) ≠ 4), hV]
  have h4A : S₄ (r 0) = false :: encodeCells post := by simp [S₄]
  let S₅ := update S₄ (r 0) (encodeCells (new::post))
  have h₅ := copyStack_exec (r 2) (r 0) (r 5) (hne (by decide)) (hne (by decide))
    (hne (by decide)) S₄ h4V
  rw [h4N, h4A, List.length_replicate] at h₅
  have h5T : S₅ (r 3) = (encodeCells pre).reverse := by
    simp [S₅, S₄, S₃, S₂, hne (by decide : (3:Fin 6) ≠ 0)]
  have h5A : S₅ (r 0) = encodeCells (new::post) := by simp [S₅]
  have h₆ := reverseMove_exec (r 3) (r 0) (hne (by decide)) S₅
  rw [h5T, h5A, List.reverse_reverse, List.length_reverse, ← encodeCells_append] at h₆
  have he : update (update S₅ (r 3) []) (r 0) (encodeCells (pre ++ new::post)) =
      update S (r 0) (encodeCells (pre ++ new::post)) := by
    funext k
    by_cases hk0 : k = r 0
    · subst k; simp
    · by_cases hk3 : k = r 3
      · subst k; simp [hk0, hT]
      · by_cases hk4 : k = r 4
        · subst k
          simp [S₅, S₄, S₃, S₂, S₁, hne (by decide : (4:Fin 6) ≠ 0),
            hne (by decide : (4:Fin 6) ≠ 3), hU]
        · simp [S₅, S₄, S₃, S₂, S₁, hk0, hk3, hk4]
  rw [he] at h₆
  have h := Exec.seq h₁ (Exec.seq h₂ (Exec.seq h₃ (Exec.seq h₄ (Exec.seq h₅ h₆))))
  refine ⟨_, ?_, h⟩
  simp only [encodeCells_length, List.sum_append, List.length_append, List.sum_cons, List.length_cons]
  omega

end TruthMines.Core.Complexity.FiniteStackTM2.Structured

