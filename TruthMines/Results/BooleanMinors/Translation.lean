module

public import TruthMines.Results.BooleanMinors.Limit
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public noncomputable section

namespace TruthMines.Results.BooleanMinors

open Function
variable {V : Type} [AddCommGroup V] {n : ℕ}

abbrev Poly (V : Type) [AddCommGroup V] (n : ℕ) := {f : V → Bit // Low n f}

/-- Operators congruent to identity modulo a drop in the degree filtration. -/
structure Tri (V : Type) [AddCommGroup V] where
  act : (V → Bit) → (V → Bit)
  linear : ∀ f g, act (f+g) = act f + act g
  keep : ∀ {i f}, Low i f → Low i (act f)
  drop : ∀ {i f}, Low (i+1) f → Low i (act f + f)

def shift (v : ℕ → V) : Tri V where
  act f x := lim (fun i => f (x + v i))
  linear f g := by ext x; exact lim_add _ _
  keep h := low_limit _ (fun i => h.shift (v i))
  drop := by
    intro i f h
    convert low_limit (fun j => diff (v j) f) (fun j => h (v j)) using 1
    ext x; simp only [diff,Pi.add_apply,lim_add]
    rw [lim_eq (g := fun _ => f x) (a := f x) (Filter.Eventually.of_forall (fun _ => rfl))]

namespace Tri

def seq (s t : Tri V) : Tri V where
  act f := s.act (t.act f)
  linear f g := by rw [t.linear,s.linear]
  keep h := s.keep (t.keep h)
  drop := by
    intro i f h
    convert (s.drop (t.keep h)).add (t.drop h) using 1
    ext x; simp only [Pi.add_apply,add_assoc,xorFlip]

def it (s : Tri V) : ℕ → Tri V
  | 0 => ⟨id,fun _ _ => rfl,fun h => h,by
      intro i f _
      convert low_zero (V := V) i using 1; ext x; simp⟩
  | n+1 => s.seq (s.it n)

theorem it_act (s : Tri V) (m) : (s.it m).act = s.act^[m] := by
  induction m with
  | zero => rfl
  | succ m ih => ext f x; simp only [it,seq,ih,iterate_succ_apply']

/-- Frobenius doubling kills the error one filtration step at a time. -/
theorem period (s : Tri V) (f : V → Bit) (h : Low n f) : s.act^[2^n] f = f := by
  induction n generalizing f with
  | zero =>
    rw [pow_zero, iterate_one]
    exact funext fun x => (s.keep h x).trans (h x).symm
  | succ n ih =>
    let t := s.it (2^n)
    have he := ih _ (t.drop h)
    rw [← it_act] at he
    change t.act (t.act f + f) = t.act f + f at he
    rw [t.linear] at he
    rw [pow_succ,mul_two,iterate_add_apply,← it_act]
    exact add_right_cancel (he.trans (add_comm _ _))

def onPoly (s : Tri V) (n) : Poly V n → Poly V n := fun f => ⟨s.act f.val,s.keep f.property⟩

theorem on_iter (s : Tri V) (f : Poly V n) (m) :
    ((s.onPoly n)^[m] f).val = s.act^[m] f.val := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply',iterate_succ_apply' s.act]; exact congrArg s.act ih

def perm (s : Tri V) (n) : Equiv.Perm (Poly V n) :=
  have h (x : Poly V n) : (s.onPoly n)^[2^n-1+1] x = x := by
    rw [Nat.sub_add_cancel (Nat.one_le_two_pow)]
    exact Subtype.ext ((s.on_iter x _).trans (s.period _ x.property))
  ⟨s.onPoly n,(s.onPoly n)^[2^n-1],fun x => by rw [← iterate_succ_apply]; exact h x,
    fun x => by rw [← iterate_succ_apply' (s.onPoly n)]; exact h x⟩

theorem order (s : Tri V) (n) : s.perm n ^ (2^n : ℕ) = 1 := by
  apply Equiv.ext
  intro f
  rw [Equiv.Perm.coe_pow]
  exact Subtype.ext ((s.on_iter f _).trans (s.period _ f.property))

theorem perm_seq (s t : Tri V) (n) : (s.seq t).perm n = s.perm n * t.perm n := by apply Equiv.ext; intro x; rfl

theorem perm_it (s : Tri V) (n m) : (s.it m).perm n = s.perm n ^ m := by
  induction m with
  | zero => rw [pow_zero]; apply Equiv.ext; intro x; rfl
  | succ m ih => rw [it,perm_seq,ih,pow_succ']

end Tri

end TruthMines.Results.BooleanMinors
