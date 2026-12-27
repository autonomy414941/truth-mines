module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.UnaryMacros

/-! Random access to finite arrays of unary residues, represented by
a delimiter-separated word. Each read/write scans a number of actual
symbols linear in the encoded array size, not in the numerical value
of an arbitrary input binary identifier. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured

open Function

variable {K : Type} [DecidableEq K]

/-- Each cell consists of its unary content followed by a delimiter. -/
def encodeCells : List ℕ → List Bool
  | [] => []
  | a :: as => List.replicate a true ++ false :: encodeCells as

theorem encodeCells_length (l : List ℕ) :
    (encodeCells l).length = l.sum + l.length := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [encodeCells, ih]; omega

/-- The guard examines exactly one symbol, true before the delimiter. -/
def isUnaryTop : Option Bool → Bool
  | some true => true
  | _ => false

/-- Discard one complete encoded cell. -/
def dropCell (s : K) : Cmd K Bool :=
  .seq (.loop s isUnaryTop (.pop s)) (.pop s)

private theorem dropCellContent_exec (s : K) (a : ℕ) (tail : List Bool) (S : K → List Bool)
    (h : S s = List.replicate a true ++ false :: tail) :
    Exec (.loop s isUnaryTop (.pop s)) S (update S s (false :: tail)) (2*a+1) := by
  induction a generalizing S with
  | zero =>
      have he : update S s (false :: tail) = S := by
        simp at h
        rw [← h, update_eq_self]
      rw [he]
      exact Exec.loopFalse (by simp [h, isUnaryTop])
  | succ a ih =>
      let S' := update S s (S s).tail
      have hS' : S' s = List.replicate a true ++ false :: tail := by
        simp [S', h, List.replicate_succ]
      have hr := ih S' hS'
      rw [show update S' s (false :: tail) = update S s (false :: tail) by
        simp [S', update_idem]] at hr
      have hstep := Exec.pop s S
      have h' := Exec.loopTrue (show isUnaryTop (S s).head? = true by
        simp [h, List.replicate_succ, isUnaryTop]) hstep hr
      simpa only [show 2 * (a+1)+1 = 1+1+(2*a+1) by omega] using h'

theorem dropCell_exec (s : K) (a : ℕ) (tail : List Bool) (S : K → List Bool)
    (h : S s = List.replicate a true ++ false :: tail) :
    Exec (dropCell s) S (update S s tail) (2*a+2) := by
  have h₁ := dropCellContent_exec s a tail S h
  have h₂ := Exec.pop s (update S s (false :: tail))
  have he : update (update S s (false :: tail)) s ((update S s (false :: tail) s).tail) =
      update S s tail := by simp [update_idem]
  rw [he] at h₂
  have h := Exec.seq h₁ h₂
  simpa only [dropCell, show 2*a+2 = (2*a+1)+1 by omega] using h

/-- Read one cell by moving its unary content to a separate destination,
then discard the delimiter. -/
def readCell (src dst : K) : Cmd K Bool :=
  .seq (.loop src isUnaryTop (.move src dst)) (.pop src)

theorem readCellContent_exec (src dst : K) (hne : src ≠ dst)
    (a : ℕ) (tail : List Bool) (S : K → List Bool)
    (h : S src = List.replicate a true ++ false :: tail) :
    Exec (.loop src isUnaryTop (.move src dst)) S
      (update (update S src (false :: tail)) dst (List.replicate a true ++ S dst)) (2*a+1) := by
  induction a generalizing S with
  | zero =>
      have he : update (update S src (false :: tail)) dst (List.replicate 0 true ++ S dst) = S := by
        simp at h
        rw [← h, update_eq_self]
        simp
      rw [he]
      exact Exec.loopFalse (by simp [h, isUnaryTop])
  | succ a ih =>
      let S' := takeTop S src dst true
      have he' : S' = update (update S src (List.replicate a true ++ false :: tail))
          dst (true :: S dst) := by simp [S', takeTop, h, List.replicate_succ, Ne.symm hne]
      have hs : S' src = List.replicate a true ++ false :: tail := by simp [he', hne]
      have hd : S' dst = true :: S dst := by simp [he']
      have hr := ih S' hs
      have he : update (update S' src (false :: tail)) dst (List.replicate a true ++ S' dst) =
          update (update S src (false :: tail)) dst (List.replicate (a+1) true ++ S dst) := by
        rw [hd, he']
        have hrep : List.replicate a true ++ true :: S dst =
            List.replicate (a+1) true ++ S dst := by
          rw [List.replicate_add]
          simp
        rw [hrep]
        funext k
        by_cases hk : k = dst
        · subst k; simp
        · by_cases hk' : k = src <;> simp [hk, hk', hne]
      rw [he] at hr
      have h' := Exec.loopTrue (show isUnaryTop (S src).head? = true by
        simp [h, List.replicate_succ, isUnaryTop]) (Exec.move src dst S) hr
      simpa only [show 2 * (a+1)+1 = 1+1+(2*a+1) by omega] using h'

theorem readCell_exec (src dst : K) (hne : src ≠ dst)
    (a : ℕ) (tail : List Bool) (S : K → List Bool)
    (h : S src = List.replicate a true ++ false :: tail) :
    Exec (readCell src dst) S
      (update (update S src tail) dst (List.replicate a true ++ S dst)) (2*a+2) := by
  let S' := update (update S src (false :: tail)) dst (List.replicate a true ++ S dst)
  have h₁ := readCellContent_exec src dst hne a tail S h
  have h₂ := Exec.pop src S'
  have he : update S' src (S' src).tail =
      update (update S src tail) dst (List.replicate a true ++ S dst) := by
    have hs : S' src = false :: tail := by simp [S', hne]
    rw [hs]
    funext k
    by_cases hk : k = dst
    · subst k; simp [S', Ne.symm hne]
    · by_cases hk' : k = src <;> simp [S', hk, hk', hne]
  rw [he] at h₂
  have h := Exec.seq h₁ h₂
  simpa only [readCell, show 2*a+2 = (2*a+1)+1 by omega] using h

/-- Drop exactly a number of complete cells, controlled by a separate
unary index stack. The actual cost is linear in the skipped prefix. -/
def skipCells (src idx : K) : Cmd K Bool :=
  .loop idx Option.isSome (.seq (dropCell src) (.pop idx))

theorem skipCells_exec (src idx : K) (hne : src ≠ idx)
    (pre post : List ℕ) (S : K → List Bool)
    (hs : S src = encodeCells (pre ++ post))
    (hi : S idx = List.replicate pre.length true) :
    Exec (skipCells src idx) S (update (update S src (encodeCells post)) idx [])
      (2*pre.sum + 4*pre.length + 1) := by
  induction pre generalizing S with
  | nil =>
      have he : update (update S src (encodeCells post)) idx [] = S := by
        simp at hi hs
        rw [← hs, update_eq_self, ← hi, update_eq_self]
      rw [he]
      exact Exec.loopFalse (by simp [hi])
  | cons a as ih =>
      let S₁ := update S src (encodeCells (as ++ post))
      let S' := update S₁ idx (S₁ idx).tail
      have h₁ : Exec (dropCell src) S S₁ (2*a+2) := dropCell_exec src a
        (encodeCells (as ++ post)) S (by simpa [encodeCells] using hs)
      have h₂ : Exec (.pop idx) S₁ S' 1 := Exec.pop idx S₁
      have h's : S' src = encodeCells (as ++ post) := by simp [S', S₁, hne]
      have h'i : S' idx = List.replicate as.length true := by simp [S', S₁, Ne.symm hne, hi]
      have hr := ih S' h's h'i
      have he : update (update S' src (encodeCells post)) idx [] =
          update (update S src (encodeCells post)) idx [] := by
        funext k
        by_cases hk : k = idx
        · subst k; simp
        · by_cases hk' : k = src
          · subst k; simp [hne]
          · simp [S', S₁, hk, hk']
      rw [he] at hr
      have h := Exec.loopTrue (show ((S idx).head?).isSome = true by simp [hi])
        (Exec.seq h₁ h₂) hr
      simpa only [skipCells, List.sum_cons, List.length_cons,
        show 2*(a+as.sum)+4*(as.length+1)+1 =
          1+((2*a+2)+1)+(2*as.sum+4*as.length+1) by omega] using h

end TruthMines.Core.Complexity.FiniteStackTM2.Structured

