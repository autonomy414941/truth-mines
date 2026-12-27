module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.ArrayWrite

/-! A linear-time, native finite-stack transducer between raw binary
words and arrays of zero/one unary cells. This is an actual input and
output bridge for the register language; no restriction on binary
input strings is made. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured

open Function

variable {K : Type} [DecidableEq K]

/-- Raw binary data represented as an array of natural bits. -/
def bitCells (xs : List Bool) : List Bool := encodeCells (xs.map Bool.toNat)

theorem bitCells_length_le (xs : List Bool) : (bitCells xs).length ≤ 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
      cases b <;> simp [bitCells, encodeCells] at * <;> omega

/-- Consume a single input bit and prepend the reversed encoded cell. -/
def encodeBitStep (src buf : K) : Cmd K Bool :=
  .branch src isUnaryTop
    (.seq (.pop src) (.seq (.push buf true) (.push buf false)))
    (.seq (.pop src) (.push buf false))

theorem encodeBitStep_exec (src buf : K) (hne : src ≠ buf) (b : Bool)
    (xs : List Bool) (S : K → List Bool) (h : S src = b::xs) :
    Exec (encodeBitStep src buf) S
      (update (update S src xs) buf ((bitCells [b]).reverse ++ S buf))
      (if b then 4 else 3) := by
  let S₁ := update S src xs
  have hp : Exec (.pop src) S S₁ 1 := by simpa [S₁,h] using Exec.pop src S
  have hbuf : S₁ buf = S buf := by simp [S₁, Ne.symm hne]
  cases b with
  | false =>
      have hh := Exec.push buf false S₁
      rw [hbuf] at hh
      exact Exec.branchFalse (by simp [h,isUnaryTop]) (Exec.seq hp hh)
  | true =>
      let S₂ := update S₁ buf (true::S buf)
      have h₁ : Exec (.push buf true) S₁ S₂ 1 := by
        simpa [S₂,hbuf] using Exec.push buf true S₁
      have h₂ := Exec.push buf false S₂
      have h₂state : update S₂ buf (false :: S₂ buf) =
          update (update S src xs) buf ((bitCells [true]).reverse ++ S buf) := by
        simp [S₂,S₁,bitCells,encodeCells]
      rw [h₂state] at h₂
      exact Exec.branchTrue (by simp [h,isUnaryTop]) (Exec.seq hp (Exec.seq h₁ h₂))

/-- The input transducer's accumulating loop. -/
def encodeBitsLoop (src buf : K) : Cmd K Bool :=
  .loop src Option.isSome (encodeBitStep src buf)

theorem encodeBitsLoop_exec (src buf : K) (hne : src ≠ buf) (xs : List Bool)
    (S : K → List Bool) (h : S src = xs) :
    ∃ n ≤ 5*xs.length+1,
      Exec (encodeBitsLoop src buf) S
        (update (update S src []) buf ((bitCells xs).reverse ++ S buf)) n := by
  induction xs generalizing S with
  | nil =>
      have he : update (update S src []) buf ((bitCells []).reverse ++ S buf) = S := by
        rw [show update S src [] = S by rw [← h,update_eq_self]]
        simp [bitCells,encodeCells]
      rw [he]
      exact ⟨1, by simp, Exec.loopFalse (by simp [h])⟩
  | cons b xs ih =>
      let S' := update (update S src xs) buf ((bitCells [b]).reverse ++ S buf)
      have hs' : S' src = xs := by simp [S',hne]
      have hb' : S' buf = (bitCells [b]).reverse ++ S buf := by simp [S']
      obtain ⟨n, hn, hr⟩ := ih S' hs'
      have he : update (update S' src []) buf ((bitCells xs).reverse ++ S' buf) =
          update (update S src []) buf ((bitCells (b::xs)).reverse ++ S buf) := by
        rw [hb']
        have henc : bitCells (b::xs) = bitCells [b] ++ bitCells xs := by
          unfold bitCells
          rw [show b::xs = [b]++xs by rfl, List.map_append, encodeCells_append]
        rw [henc,List.reverse_append,List.append_assoc]
        funext k
        by_cases hk : k = buf
        · subst k; simp
        · by_cases hk' : k = src
          · subst k; simp [hne]
          · simp [S',hk,hk']
      rw [he] at hr
      have hstep := encodeBitStep_exec src buf hne b xs S h
      have hh := Exec.loopTrue (show (S src).head?.isSome = true by simp [h]) hstep hr
      refine ⟨_, ?_, hh⟩
      cases b <;> simp at * <;> omega

/-- Convert a raw input word into the register machine's array layout.
The source and scratch buffer finish empty. -/
def encodeBitsToArray (src buf dst : K) : Cmd K Bool :=
  .seq (encodeBitsLoop src buf) (reverseMove buf dst)

theorem encodeBitsToArray_exec (src buf dst : K)
    (hsb : src ≠ buf) (hsd : src ≠ dst) (hbd : buf ≠ dst)
    (xs : List Bool) (S : K → List Bool) (hs : S src = xs) (hb : S buf = []) :
    ∃ n ≤ 9*xs.length+2,
      Exec (encodeBitsToArray src buf dst) S
        (update (update S src []) dst (bitCells xs ++ S dst)) n := by
  obtain ⟨n,hn,h₁⟩ := encodeBitsLoop_exec src buf hsb xs S hs
  rw [hb,List.append_nil] at h₁
  let S' := update (update S src []) buf (bitCells xs).reverse
  have hb' : S' buf = (bitCells xs).reverse := by simp [S']
  have hd' : S' dst = S dst := by simp [S',Ne.symm hsd,Ne.symm hbd]
  have h₂ := reverseMove_exec buf dst hbd S'
  rw [hb',hd',List.reverse_reverse,List.length_reverse] at h₂
  have he : update (update S' buf []) dst (bitCells xs ++ S dst) =
      update (update S src []) dst (bitCells xs ++ S dst) := by
    dsimp [S']
    rw [update_idem,update_comm hsb,← hb,update_eq_self]
  rw [he] at h₂
  have hh := Exec.seq h₁ h₂
  refine ⟨_, ?_, hh⟩
  have := bitCells_length_le xs
  omega

/-- Read one zero/one cell and prepend its raw bit to a buffer. -/
def decodeBitStep (src buf : K) : Cmd K Bool :=
  .branch src isUnaryTop
    (.seq (.pop src) (.seq (.pop src) (.push buf true)))
    (.seq (.pop src) (.push buf false))

theorem decodeBitStep_exec (src buf : K) (hne : src ≠ buf) (b : Bool)
    (xs : List Bool) (S : K → List Bool) (h : S src = bitCells (b::xs)) :
    Exec (decodeBitStep src buf) S
      (update (update S src (bitCells xs)) buf (b :: S buf))
      (if b then 4 else 3) := by
  cases b with
  | false =>
      let S₁ := update S src (bitCells xs)
      have h' : S src = false :: bitCells xs := by simpa [bitCells,encodeCells] using h
      have hp : Exec (.pop src) S S₁ 1 := by simpa [S₁,h'] using Exec.pop src S
      have hh := Exec.push buf false S₁
      rw [show S₁ buf = S buf by simp [S₁,Ne.symm hne]] at hh
      exact Exec.branchFalse (by simp [h',isUnaryTop]) (Exec.seq hp hh)
  | true =>
      let S₁ := update S src (false::bitCells xs)
      let S₂ := update S src (bitCells xs)
      have h' : S src = true :: false :: bitCells xs := by simpa [bitCells,encodeCells] using h
      have hp : Exec (.pop src) S S₁ 1 := by simpa [S₁,h'] using Exec.pop src S
      have hp₂ : Exec (.pop src) S₁ S₂ 1 := by
        simpa [S₁,S₂,Function.update_idem] using Exec.pop src S₁
      have hh := Exec.push buf true S₂
      rw [show S₂ buf = S buf by simp [S₂,Ne.symm hne]] at hh
      exact Exec.branchTrue (by simp [h',isUnaryTop]) (Exec.seq hp (Exec.seq hp₂ hh))

def decodeBitsLoop (src buf : K) : Cmd K Bool :=
  .loop src Option.isSome (decodeBitStep src buf)

theorem decodeBitsLoop_exec (src buf : K) (hne : src ≠ buf) (xs : List Bool)
    (S : K → List Bool) (h : S src = bitCells xs) :
    ∃ n ≤ 5*xs.length+1, Exec (decodeBitsLoop src buf) S
      (update (update S src []) buf (xs.reverse ++ S buf)) n := by
  induction xs generalizing S with
  | nil =>
      have he : update (update S src []) buf (([] : List Bool).reverse ++ S buf) = S := by
        have hs : S src = [] := by simpa [bitCells,encodeCells] using h
        rw [show update S src [] = S by rw [← hs,update_eq_self]]
        simp
      rw [he]
      exact ⟨1, by simp, Exec.loopFalse (by simp [h,bitCells,encodeCells])⟩
  | cons b xs ih =>
      let S' := update (update S src (bitCells xs)) buf (b :: S buf)
      have hs' : S' src = bitCells xs := by simp [S',hne]
      have hb' : S' buf = b::S buf := by simp [S']
      obtain ⟨n,hn,hr⟩ := ih S' hs'
      have he : update (update S' src []) buf (xs.reverse ++ S' buf) =
          update (update S src []) buf ((b::xs).reverse ++ S buf) := by
        rw [hb']
        funext k
        by_cases hk : k = buf
        · subst k; simp [List.reverse_cons,List.append_assoc]
        · by_cases hk' : k = src
          · subst k; simp [hne]
          · simp [S',hk,hk']
      rw [he] at hr
      have hstep := decodeBitStep_exec src buf hne b xs S h
      have ht : (S src).head?.isSome = true := by cases b <;> simp [h,bitCells,encodeCells]
      have hh := Exec.loopTrue ht hstep hr
      refine ⟨_, ?_, hh⟩
      cases b <;> simp at * <;> omega

/-- Convert a zero/one cell array into an arbitrary raw binary word. -/
def decodeArrayToBits (src buf dst : K) : Cmd K Bool :=
  .seq (decodeBitsLoop src buf) (reverseMove buf dst)

theorem decodeArrayToBits_exec (src buf dst : K)
    (hsb : src ≠ buf) (hsd : src ≠ dst) (hbd : buf ≠ dst)
    (xs : List Bool) (S : K → List Bool)
    (hs : S src = bitCells xs) (hb : S buf = []) :
    ∃ n ≤ 7*xs.length+2,
      Exec (decodeArrayToBits src buf dst) S
        (update (update S src []) dst (xs ++ S dst)) n := by
  obtain ⟨n,hn,h₁⟩ := decodeBitsLoop_exec src buf hsb xs S hs
  rw [hb,List.append_nil] at h₁
  let S' := update (update S src []) buf xs.reverse
  have hb' : S' buf = xs.reverse := by simp [S']
  have hd' : S' dst = S dst := by simp [S',Ne.symm hsd,Ne.symm hbd]
  have h₂ := reverseMove_exec buf dst hbd S'
  rw [hb',hd',List.reverse_reverse,List.length_reverse] at h₂
  have he : update (update S' buf []) dst (xs ++ S dst) =
      update (update S src []) dst (xs ++ S dst) := by
    dsimp [S']
    rw [update_idem,update_comm hsb,← hb,update_eq_self]
  rw [he] at h₂
  have hh := Exec.seq h₁ h₂
  exact ⟨_, by omega, hh⟩

end TruthMines.Core.Complexity.FiniteStackTM2.Structured
