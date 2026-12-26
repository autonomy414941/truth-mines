module

public import TruthMines.Results.ReadableSwap.Correction
public import TruthMines.Results.SetAgreement.Space.Output

/-!
# Composition of the stage maps

The same maps work for every restriction on the proposals. They
preserve the boundary and the augmentation and take an initial cell
through r + 1 stages to a chain supported on cells with a decision.
-/

@[expose] public section

namespace TruthMines.Results.ReadableSwap

open Finset Function
open SetAgreement (Box)
open SetAgreement.Space (Disk On Ch Test pt bind pt_bind sum_bind sum_eval bind_bind zero_bind)

variable {P A V S D : Type} [Fintype P] [LinearOrder P]
  [DecidableEq A] [DecidableEq S] [DecidableEq D]
  {M : Model P A V S D} {B : Box P D} {x y : Cell P A V S D}
  {i p : P} {a : A} {s t : Local D S} {c : Cut P D S} {k n : ℕ}

open SetAgreement (unitTerm)
open SetAgreement.Space (aug aug_bd)

theorem eval_eq {X : Type} {z : Ch X} {Q : X → Prop} (h : On Q z)
    (f g : Test X) (e : ∀ x, Q x → f x = g x) : z f = z g := by
  induction h with
  | zero => rfl
  | atom hx => exact e _ hx
  | add _ _ h g => rw [Pi.add_apply, Pi.add_apply, h, g]

theorem eval_zero {X : Type} {z : Ch X} {Q : X → Prop} (h : On Q z)
    (f : Test X) (e : ∀ x, Q x → f x = 0) : z f = 0 := by
  induction h with
  | zero => rfl
  | atom hx => exact e _ hx
  | add _ _ h g => rw [Pi.add_apply, h, g, zero_add]

variable [Fintype A] {H : Map P A V S D}

theorem Correct.augment (hc : Correct M k n H x) (h : Input M k (n+1) x)
    (ih : ∀ c ∈ x.cuts univ, Correct M k n H (x.cut c)) (R : Finset D) :
    result H x (aug R) = aug R x := by
  have he : bind (Disk.bd univ x) H (aug R) = 0 := by
    rw [Disk.bd,sum_bind,sum_eval]
    refine sum_eq_zero fun c ha => ?_
    rw [pt_bind]
    by_cases hn : Stage M k n (x.cut c)
    · rw [(ih c ha).idle hn]; rfl
    apply eval_zero ((ih c ha).fill (h.cut ha) hn)
    intro y hy
    simp [aug,unitTerm,hy.dim]
  have hw : bind (H x) (Disk.bd univ) (aug R) = 0 := by
    by_cases hn : Stage M k n x
    · rw [hc.idle hn,zero_bind]; rfl
    exact eval_zero (hc.fill h hn) _ fun y _ => aug_bd R y
  rw [result,rim, Pi.add_apply,Pi.add_apply,he,hw,add_zero,add_zero]
  rfl

structure Final (M : Model P A V S D) (F : Map P A V S D) (x : Cell P A V S D) : Prop where
  out : On (fun y => Carries M x y ∧ Done M y) (F x)
  faces : bind (F x) (Disk.bd univ) = bind (Disk.bd univ x) F
  unit : ∀ R : Finset D, F x (aug R) = aug R x

theorem chain_map (g : M.ObstructionFree) (ht : threshold k (Fintype.card A) ≤ Fintype.card P)
    (hs : n ≤ Fintype.card A + 1) : ∃ F, ∀ x, Input M k n x → Final M F x := by
  induction n with
  | zero =>
    exact ⟨pt,fun x h => ⟨.atom ⟨fun _ h => h,h.stage.done⟩,rfl,fun _ => rfl⟩⟩
  | succ n ih =>
    obtain ⟨F,hF⟩ := ih (by omega)
    obtain ⟨H,hH⟩ := corrections hs ht g (k+1)
    have corr (x) (h : Input M k (n+1) x) := hH x h (Nat.lt_succ_of_le h.dim)
    refine ⟨fun x => bind (result H x) F,fun x h => ?_⟩
    have hc := corr x h
    refine ⟨hc.next.subst ?_,?_,?_⟩
    · intro y hy
      exact (hF y hy.1).out.mono fun w hw =>
        ⟨fun B g => hw.1 B (hy.2.1 B g),hw.2⟩
    · rw [bind_bind,hc.next.cong (F := fun y => bind (F y) (Disk.bd univ))
        (G := fun y => bind (Disk.bd univ y) F) (fun y hy => (hF y hy.1).faces),
        ← bind_bind,hc.faces h,bind_bind]
    intro R
    exact (eval_eq hc.next (fun y => F y (aug R)) (aug R) fun y hy =>
      (hF y hy.1).unit R).trans (hc.augment h (fun _ ha => corr _ (h.cut ha)) R)

end TruthMines.Results.ReadableSwap
