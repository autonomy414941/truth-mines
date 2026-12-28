module

public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage

/-! Proof-side straight-line evaluation of bounded counting blocks.
The guard tests below certify the chosen mathematical trace. They
are not part of the generated machine, which executes every primitive
using the proven instruction expansions. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage

open FiniteStackTM2.Structured RegisterBinary

variable {S A : Type} [DecidableEq S] [DecidableEq A]

open scoped Classical in
noncomputable def Cmd.evalStraight (B : ℕ) : Cmd S A → Registers S A → Option (Registers S A × ℕ)
  | .skip,M => some (M,1)
  | .assign op dst x y,M =>
      if Bounded B M then some (M.setScalar dst (op.eval (M.scalar x) (M.scalar y)),1) else none
  | .const dst n,M => if Bounded B M ∧ n≤B then some (M.setScalar dst n,1) else none
  | .copy src dst _,M => if Bounded B M then some (M.setScalar dst (M.scalar src),1) else none
  | .get a idx dst _,M => if Bounded B M then
      if h : M.scalar idx<(M.array a).length then some (M.setScalar dst ((M.array a)[M.scalar idx]'h),1)
      else none else none
  | .put a idx src _,M => if Bounded B M ∧ M.scalar idx<(M.array a).length then
      some (M.setArray a ((M.array a).set (M.scalar idx) (M.scalar src)),1) else none
  | .cons a src,M => if Bounded B M then some (M.setArray a (M.scalar src::M.array a),1) else none
  | .tail a,M => if Bounded B M then
      match M.array a with | [] => none | _::vs => some (M.setArray a vs,1) else none
  | .clearArray a,M => if Bounded B M then some (M.setArray a [],1) else none
  | .seq p q,M => do
      let (P,t) ← p.evalStraight B M
      let (N,u) ← q.evalStraight B P
      pure (N,t+u)
  | .ifNonzero r p q,M => do
      let (N,t) ← (if 0<M.scalar r then p.evalStraight B M else q.evalStraight B M)
      pure (N,1+t)
  | .whileNonzero _ _,_ => none

theorem Cmd.evalStraight_correct {p : Cmd S A} {M N : Registers S A} {B t : ℕ}
    (h : p.evalStraight B M=some (N,t)) : Exec B p M N t := by
  induction p generalizing M N t with
  | skip => cases h; exact Exec.skip _
  | assign op dst x y =>
    unfold Cmd.evalStraight at h
    split at h
    · rename_i hb; cases h; exact Exec.assign _ _ _ _ _ hb
    · contradiction
  | const dst n =>
    unfold Cmd.evalStraight at h
    split at h
    · rename_i hb; cases h; exact Exec.const _ _ _ hb.1 hb.2
    · contradiction
  | copy src dst hne =>
    unfold Cmd.evalStraight at h
    split at h
    · rename_i hb; cases h; exact Exec.copy _ _ _ hne hb
    · contradiction
  | get a idx dst hne =>
    unfold Cmd.evalStraight at h
    split at h
    · rename_i hb
      split at h
      · rename_i hi; cases h; exact Exec.get _ _ _ _ hne hb hi
      · contradiction
    · contradiction
  | put a idx src hne =>
    unfold Cmd.evalStraight at h
    split at h
    · rename_i hb; cases h; exact Exec.put _ _ _ _ hne hb.1 hb.2
    · contradiction
  | cons a src =>
    unfold Cmd.evalStraight at h
    split at h
    · rename_i hb; cases h; exact Exec.cons _ _ _ hb
    · contradiction
  | tail a =>
    unfold Cmd.evalStraight at h
    split at h
    · rename_i hb
      split at h
      · contradiction
      · rename_i v vs he; cases h; exact Exec.tail _ _ _ _ hb he
    · contradiction
  | clearArray a =>
    unfold Cmd.evalStraight at h
    split at h
    · rename_i hb; cases h; exact Exec.clearArray _ _ hb
    · contradiction
  | seq p q ihp ihq =>
    unfold Cmd.evalStraight at h
    cases hp : p.evalStraight B M with
    | none => simp [hp] at h
    | some pair =>
      rcases pair with ⟨P,s⟩
      cases hq : q.evalStraight B P with
      | none => simp [hp,hq] at h
      | some pair =>
        rcases pair with ⟨Q,u⟩
        simp [hp,hq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact Exec.seq (ihp hp) (ihq hq)
  | ifNonzero r p q ihp ihq =>
    unfold Cmd.evalStraight at h
    by_cases hr : 0<M.scalar r
    · cases hp : p.evalStraight B M with
      | none => simp [hr,hp] at h
      | some pair =>
        rcases pair with ⟨P,s⟩
        simp [hr,hp] at h
        obtain ⟨rfl,rfl⟩ := h
        exact Exec.ifTrue hr (ihp hp)
    · cases hq : q.evalStraight B M with
      | none => simp [hr,hq] at h
      | some pair =>
        rcases pair with ⟨P,s⟩
        simp [hr,hq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact Exec.ifFalse (by omega) (ihq hq)
  | whileNonzero => contradiction

/-- A sequence of commands in the finite program text. -/
def sequence : List (Cmd S A) → Cmd S A
  | [] => .skip
  | p::ps => .seq p (sequence ps)

def Cmd.writesScalar (x : S) : Cmd S A → Prop
  | .assign _ dst _ _ | .const dst _ | .copy _ dst _ | .get _ _ dst _ => dst=x
  | .seq p q | .ifNonzero _ p q => p.writesScalar x ∨ q.writesScalar x
  | .whileNonzero _ p => p.writesScalar x
  | _ => False

def Cmd.writesArray (a : A) : Cmd S A → Prop
  | .put b _ _ _ | .cons b _ | .tail b | .clearArray b => b=a
  | .seq p q | .ifNonzero _ p q => p.writesArray a ∨ q.writesArray a
  | .whileNonzero _ p => p.writesArray a
  | _ => False

theorem Exec.scalar_preserved {B : ℕ} {p : Cmd S A} {M N : Registers S A} {t : ℕ}
    (h : Exec B p M N t) (x : S) (hx : ¬p.writesScalar x) : N.scalar x=M.scalar x := by
  induction h with
  | assign => exact Registers.scalar_set_ne _ (Ne.symm hx) _
  | const => exact Registers.scalar_set_ne _ (Ne.symm hx) _
  | copy => exact Registers.scalar_set_ne _ (Ne.symm hx) _
  | get => exact Registers.scalar_set_ne _ (Ne.symm hx) _
  | skip | put | cons | tail | clearArray | whileFalse => rfl
  | seq hp hq ihp ihq =>
    exact (ihq (fun he => hx (Or.inr he))).trans (ihp (fun he => hx (Or.inl he)))
  | ifTrue hr hp ih => exact ih (fun he => hx (Or.inl he))
  | ifFalse hr hq ih => exact ih (fun he => hx (Or.inr he))
  | whileTrue hr hp hw ihp ihw => exact (ihw hx).trans (ihp hx)

theorem Exec.array_preserved {B : ℕ} {p : Cmd S A} {M N : Registers S A} {t : ℕ}
    (h : Exec B p M N t) (a : A) (ha : ¬p.writesArray a) : N.array a=M.array a := by
  induction h with
  | put => exact Registers.array_set_ne _ (Ne.symm ha) _
  | cons => exact Registers.array_set_ne _ (Ne.symm ha) _
  | tail => exact Registers.array_set_ne _ (Ne.symm ha) _
  | clearArray => exact Registers.array_set_ne _ (Ne.symm ha) _
  | skip | assign | const | copy | get | whileFalse => rfl
  | seq hp hq ihp ihq =>
    exact (ihq (fun he => ha (Or.inr he))).trans (ihp (fun he => ha (Or.inl he)))
  | ifTrue hr hp ih => exact ih (fun he => ha (Or.inl he))
  | ifFalse hr hq ih => exact ih (fun he => ha (Or.inr he))
  | whileTrue hr hp hw ihp ihw => exact (ihw ha).trans (ihp ha)

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage
