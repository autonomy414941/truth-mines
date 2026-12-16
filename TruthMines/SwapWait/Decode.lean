module

public import TruthMines.SwapWait.Labels

/-!
# The boundary equation after reading the answers
-/

@[expose] public section

namespace TruthMines.SwapWait

open Finset Function
open SetAgreement (Box Chain unitTerm boundary)
open SetAgreement.Space (Ch On pt bind twice cancel cancel_left cancel_right
  pt_bind add_bind zero_bind sum_bind sum_eval bind_bind)

variable {X Y Z : Type}

variable {P A S D W : Type} [Fintype P] [DecidableEq P] [DecidableEq A]
  {k : ℕ}

variable {M : Protocol P A S D W} {i j : P} {U T : View P A S D W}
  {F : Frame X (History P A S D W)} {x : X}

variable [Fintype D] [DecidableEq D]

theorem distribute {B : X → Prop} {c : Ch X} (h : On B c)
    (u : X → Chain D) (Q : Finset D) :
    boundary (fun R => c (fun y => u y R)) Q = c (fun y => boundary (u y) Q) := by
  induction h with
  | zero => simp [boundary]
  | atom => rfl
  | add _ _ u v =>
    simp only [boundary,Pi.add_apply,sum_add_distrib] at *
    rw [u,v]

omit [Fintype P] [DecidableEq P] [DecidableEq A] in
theorem label_bd {x : X} (h : F.good x) (g : Done M (F.view x)) (R : Finset D) :
    boundary (label F M x) R = rim F (label F M) x R := by
  rw [label_eq h g]
  apply SetAgreement.Space.cone_boundary
  intro Q
  have e : boundary (unitTerm (F.dim x)) Q = 0 := by
    exact sum_eq_zero fun _ _ => by simp [unitTerm]
  have eq : boundary (rim F (label F M) x) Q =
      boundary (unitTerm (F.dim x)) Q +
      boundary (fun R => F.bd x (fun y => label F M y R)) Q := by
    simp [boundary,rim,sum_add_distrib]
  rw [eq,e,zero_add,distribute (F.faces x h)]
  refine Eq.trans (tests (F.faces x h)
    (v := fun y => rim F (label F M) y Q)
    (fun y hy => label_bd hy.1 (smaller hy.2.2 g) Q)) ?_
  have split : F.bd x (fun y => rim F (label F M) y Q) =
      F.bd x (fun y => unitTerm (F.dim y) Q) +
      bind (F.bd x) F.bd (fun y => label F M y Q) := by
    have d := F.faces x h
    generalize F.bd x = c at d ⊢
    induction d with
    | zero => simp
    | atom => rfl
    | add _ _ u v => simp only [Pi.add_apply,add_bind,u,v,add_add_add_comm]
  rw [split,F.square x h,Pi.zero_apply,add_zero]
  by_cases a : Q = ∅
  · subst Q; simpa [unitTerm,aug] using F.zero x h
  simp only [unitTerm,a,and_false,ite_false]
  exact
    (by exact congrFun ((F.faces x h).vanish (F := fun _ => (0 : Ch X))
      (fun _ _ => rfl)) (fun _ => 0))
termination_by F.dim x
decreasing_by have := hy.2.1; omega

omit [Fintype P] [DecidableEq P] [DecidableEq A] in
theorem read_bd {z : Ch X} (h : On (fun x => F.good x ∧ Done M (F.view x)) z)
    (R : Finset D) :
    boundary (fun Q => z (fun x => label F M x Q)) R =
    z (fun x => unitTerm (F.dim x) R) + bind z F.bd (fun x => label F M x R) := by
  rw [distribute h]
  induction h with
  | zero => simp
  | atom hx => exact label_bd hx.1 hx.2 R
  | add _ _ u v => simp only [Pi.add_apply,add_bind,u,v,add_add_add_comm]

end TruthMines.SwapWait
