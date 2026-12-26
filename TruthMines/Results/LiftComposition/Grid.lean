module

public import TruthMines.Results.LiftComposition.Panel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! One port-dependent replacement implementing all the small covers. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

namespace Grid

variable {I R : Type} [Fintype I] [Fintype R] {q : ℕ}

def route (q : ℕ) (i j : Part (I × R)) (l : Fin (q+q)) :
    Pin (Width I q) (Width I q) :=
  Sum.elim (fun u => .inl (lane I q (j.2.1,u))) (fun v => .inr (.inl (lane I q (i.2.1,v))))
    (finSumFinEquiv.symm l)

omit [Fintype R] in
theorem distinct (q : ℕ) (i j : Part (I × R)) :
    Function.Injective (resolve id id ∘ route q i j) := by
  intro x y
  obtain ⟨u,rfl⟩ := (finSumFinEquiv (m := q) (n := q)).surjective x
  obtain ⟨v,rfl⟩ := (finSumFinEquiv (m := q) (n := q)).surjective y
  simp only [Function.comp_apply, route, Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]
  cases u <;> cases v <;> simp [resolve]

def model (I R : Type) [Fintype I] (q : ℕ) :
    Replacement (I × R) Unit (Width I q) (Width I q) (q+q) where
  law := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  l := fun _ _ => id
  r := fun _ _ => id
  pins := fun i j _ => route q i j
  distinct := fun i j _ => distinct q i j
  effect := fun _ _ _ => check flipBits
  positive := fun _ _ _ => (effect _ flip_involutive).1
  bounded := fun _ _ _ => (effect _ flip_involutive).2

def embed (i : I) (u : Part R) : Part (I × R) := (u.1,i,u.2)
def copyTwist (I : Type) (τ : Twist R) : Twist (I × R) :=
  fun x y => τ (x.1,x.2.2) (y.1,y.2.2)

omit [Fintype R] in
private theorem placement (τ : Twist R) (s : Bool) (c : Cell I) (u v : Part R) :
    (model I R q).wires (copyTwist I τ) s (embed c.1 u) (embed c.2 v) () =
      panel q c (left s u) (right τ s u v) := by
  funext l
  revert l
  apply sides
  · intro l
    rw [panel_left]
    simp only [Replacement.wires,Function.comp_apply,model,route,fstQ,Equiv.symm_apply_apply]
    rfl
  intro l
  rw [panel_right]
  simp only [Replacement.wires,Function.comp_apply,model,route,sndQ,Equiv.symm_apply_apply]
  rfl

variable (e : Bits q ≃ Letter R)

set_option synthInstance.maxSize 256 in
theorem edge (τ : Twist R) (s : Bool) (c : Cell I) (u v : Part R)
    (ψ : Raw I R q → ℂ) :
    (∑ x, ∑ y, star (ψ x) *
      (model I R q).entry (copyTwist I τ) s (embed c.1 u) (embed c.2 v) () x y * ψ y).re =
    (∑ z, ‖ψ ((pack e I).symm z) +
      ψ ((pack e I).symm (turn c (left s u) (right τ s u v) z))‖^2) / 4 := by
  let a := left s u
  let b := right τ s u v
  have he (x y) :
      (model I R q).entry (copyTwist I τ) s (embed c.1 u) (embed c.2 v) () x y =
        check (perm e c a b) x y := by
    unfold Replacement.entry
    rw [placement τ s c u v]
    exact on_wires _ flipBits _ x y (spectators e c a b x) (selected e c a b x)
  simp_rw [he]
  rw [expectation _ (involution e c a b),← Equiv.sum_comp (pack e I).symm]
  simp only [perm,Equiv.apply_symm_apply,a,b]

end Grid

end TruthMines.Results.LiftComposition
