module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterArrayOps

/-! Executable interpretation of straight-line register code for
compositional proof engineering. It does not add any machine
instructions or charge unbounded computations at unit cost. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

def RegCmd.evalStraight : RegCmd S A → Registers S A → Option (Registers S A × ℕ)
  | .skip,M => some (M,1)
  | .inc r,M => some (M.setScalar r (M.scalar r+1),1)
  | .dec r,M => some (M.setScalar r (M.scalar r-1),1)
  | .clear r,M => some (M.setScalar r 0,2*M.scalar r+1)
  | .copy src dst _,M => some (M.setScalar dst (M.scalar src),(2*M.scalar dst+1)+(5*M.scalar src+2))
  | .add src dst,M => some (M.setScalar dst (M.scalar src+M.scalar dst),7*M.scalar src+3)
  | .sub src dst,M => some (M.setScalar dst (M.scalar dst-M.scalar src),8*M.scalar src+3)
  | .get a idx dst _,M =>
    if h : M.scalar idx < (M.array a).length then
      some (M.setScalar dst ((M.array a)[M.scalar idx]'h),
        (2*M.scalar dst+1)+(9*(encodeCells (M.array a)).length+10*M.scalar idx+10))
    else none
  | .put a idx val _,M =>
    if M.scalar idx < (M.array a).length then
      some (M.setArray a ((M.array a).set (M.scalar idx) (M.scalar val)),
        6*(encodeCells (M.array a)).length+10*M.scalar idx+6*M.scalar val+10)
    else none
  | .cons a val,M => some (M.setArray a (M.scalar val::M.array a),1+(5*M.scalar val+2))
  | .tail a,M => match M.array a with
    | [] => none
    | v::vs => some (M.setArray a vs,2*v+2)
  | .clearArray a,M => some (M.setArray a [],2*(encodeCells (M.array a)).length+1)
  | .seq p q,M => do
    let (N,n) ← p.evalStraight M
    let (P,m) ← q.evalStraight N
    pure (P,n+m)
  | .ifNonzero r p q,M => do
    let (N,n) ← (if 0 < M.scalar r then p.evalStraight M else q.evalStraight M)
    pure (N,1+n)
  | .whileNonzero _ _,_ => none

private theorem set_eq_take_cons_drop (xs : List ℕ) (i v : ℕ) (hi : i < xs.length) :
    xs.set i v = xs.take i ++ v::xs.drop (i+1) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have h : i < xs.length := by simpa using hi
      simp [List.set,ih i h,List.take_succ_cons,List.drop_succ_cons]

/-- Every successful straight-line evaluation is a derivation in the
quantitative operational semantics, hence lowers to actual TM2. -/
theorem RegCmd.evalStraight_correct {p : RegCmd S A} {M N : Registers S A} {t : ℕ}
    (h : p.evalStraight M = some (N,t)) : RegExec p M N t := by
  induction p generalizing M N t with
  | skip => cases h; exact RegExec.skip M
  | inc => cases h; exact RegExec.inc _ _
  | dec => cases h; exact RegExec.dec _ _
  | clear => cases h; exact RegExec.clear _ _
  | copy => cases h; exact RegExec.copy _ _ _ _
  | add => cases h; exact RegExec.add _ _ _
  | sub => cases h; exact RegExec.sub _ _ _
  | get a idx dst hne =>
    unfold RegCmd.evalStraight at h
    split at h
    · rename_i hi
      cases h
      exact getAt_exec M a idx dst hne hi
    · contradiction
  | put a idx val hne =>
    unfold RegCmd.evalStraight at h
    split at h
    · rename_i hi
      cases h
      rw [set_eq_take_cons_drop _ _ _ hi]
      have hd := List.drop_eq_getElem_cons hi
      have hsplit : M.array a = (M.array a).take (M.scalar idx) ++
          (M.array a)[M.scalar idx] :: (M.array a).drop (M.scalar idx+1) := by
        rw [← hd,List.take_append_drop]
      exact RegExec.put M a idx val hne _ _ _ hsplit (by
        simp [Nat.min_eq_left (Nat.le_of_lt hi)])
    · contradiction
  | cons => cases h; exact RegExec.cons _ _ _
  | tail a =>
    unfold RegCmd.evalStraight at h
    split at h
    · contradiction
    · rename_i v vs he
      cases h
      exact RegExec.tail M a v vs he
  | clearArray => cases h; exact RegExec.clearArray _ _
  | seq p q ihp ihq =>
    unfold RegCmd.evalStraight at h
    cases hp : p.evalStraight M with
    | none => simp [hp] at h
    | some pair =>
      rcases pair with ⟨P,n⟩
      cases hq : q.evalStraight P with
      | none => simp [hp,hq] at h
      | some pair =>
        rcases pair with ⟨Q,m⟩
        simp [hp,hq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact RegExec.seq (ihp hp) (ihq hq)
  | ifNonzero r p q ihp ihq =>
    unfold RegCmd.evalStraight at h
    by_cases hr : 0 < M.scalar r
    · cases hp : p.evalStraight M with
      | none => simp [hr,hp] at h
      | some pair =>
        rcases pair with ⟨P,n⟩
        simp [hr,hp] at h
        obtain ⟨rfl,rfl⟩ := h
        exact RegExec.ifTrue hr (ihp hp)
    · cases hq : q.evalStraight M with
      | none => simp [hr,hq] at h
      | some pair =>
        rcases pair with ⟨P,n⟩
        simp [hr,hq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact RegExec.ifFalse (by omega) (ihq hq)
  | whileNonzero => contradiction

end TruthMines.Core.Complexity.FiniteStackTM2.Structured
