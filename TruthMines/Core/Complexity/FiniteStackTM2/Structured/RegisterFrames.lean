module

public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterArithmetic

/-! Frame rules for disjoint mutable registers. These apply to the
actual terminating operational semantics, including every loop. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

/-- A conservative syntactic write set. -/
def RegCmd.writesScalar (r : S) : RegCmd S A → Prop
  | .inc q | .dec q | .clear q | .copy _ q _ | .add _ q | .sub _ q
  | .get _ _ q _ => q = r
  | .seq p q | .ifNonzero _ p q => writesScalar r p ∨ writesScalar r q
  | .whileNonzero _ p => writesScalar r p
  | _ => False

def RegCmd.writesArray (a : A) : RegCmd S A → Prop
  | .put b _ _ _ | .cons b _ | .tail b | .clearArray b => b = a
  | .seq p q | .ifNonzero _ p q => writesArray a p ∨ writesArray a q
  | .whileNonzero _ p => writesArray a p
  | _ => False

theorem RegExec.scalar_preserved {p : RegCmd S A} {M N : Registers S A} {t : ℕ}
    (h : RegExec p M N t) (r : S) (hr : ¬p.writesScalar r) : N.scalar r = M.scalar r := by
  induction h with
  | skip => rfl
  | inc M q => exact Registers.scalar_set_ne _ (Ne.symm hr) _
  | dec M q => exact Registers.scalar_set_ne _ (Ne.symm hr) _
  | clear M q => exact Registers.scalar_set_ne _ (Ne.symm hr) _
  | copy M _ q _ => exact Registers.scalar_set_ne _ (Ne.symm hr) _
  | add M _ q => exact Registers.scalar_set_ne _ (Ne.symm hr) _
  | sub M _ q => exact Registers.scalar_set_ne _ (Ne.symm hr) _
  | get M _ _ _ _ _ _ _ _ _ => exact Registers.scalar_set_ne _ (Ne.symm hr) _
  | put => rfl
  | cons => rfl
  | tail => rfl
  | clearArray => rfl
  | seq hp hq ihp ihq =>
      exact (ihq (fun h => hr (Or.inr h))).trans (ihp (fun h => hr (Or.inl h)))
  | ifTrue _ _ ih => exact ih (fun h => hr (Or.inl h))
  | ifFalse _ _ ih => exact ih (fun h => hr (Or.inr h))
  | whileFalse => rfl
  | whileTrue _ _ _ ihp ihw => exact (ihw hr).trans (ihp hr)

theorem RegExec.array_preserved {p : RegCmd S A} {M N : Registers S A} {t : ℕ}
    (h : RegExec p M N t) (a : A) (ha : ¬p.writesArray a) : N.array a = M.array a := by
  induction h with
  | skip => rfl
  | inc => rfl
  | dec => rfl
  | clear => rfl
  | copy => rfl
  | add => rfl
  | sub => rfl
  | get => rfl
  | put M b _ _ _ _ _ _ _ _ =>
      exact Function.update_of_ne (Ne.symm ha) _ _
  | cons M b _ => exact Function.update_of_ne (Ne.symm ha) _ _
  | tail M b _ _ _ => exact Function.update_of_ne (Ne.symm ha) _ _
  | clearArray M b => exact Function.update_of_ne (Ne.symm ha) _ _
  | seq hp hq ihp ihq =>
      exact (ihq (fun h => ha (Or.inr h))).trans (ihp (fun h => ha (Or.inl h)))
  | ifTrue _ _ ih => exact ih (fun h => ha (Or.inl h))
  | ifFalse _ _ ih => exact ih (fun h => ha (Or.inr h))
  | whileFalse => rfl
  | whileTrue _ _ _ ihp ihw => exact (ihw ha).trans (ihp ha)

end TruthMines.Core.Complexity.FiniteStackTM2.Structured
