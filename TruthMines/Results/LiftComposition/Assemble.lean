module

public import TruthMines.Results.LiftComposition.Sections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The large-instance energy is the mean of the small-cell energies. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

namespace Grid

variable {I R : Type} [Fintype I] [Fintype R] {q : ℕ}

set_option synthInstance.maxSize 256

private def relabelEdges (I R : Type) : Cell I × Bool × Part R × Part R ≃
    Bool × Part (I × R) × Part (I × R) where
  toFun x := (x.2.1,embed x.1.1 x.2.2.1,embed x.1.2 x.2.2.2)
  invFun x := ((x.2.1.2.1,x.2.2.2.1),x.1,(x.2.1.1,x.2.1.2.2),(x.2.2.1,x.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem regroup (f : Bool → Part (I × R) → Part (I × R) → ℝ) :
    ∑ s, ∑ i, ∑ j, f s i j =
    ∑ c : Cell I, ∑ s, ∑ u, ∑ v, f s (embed c.1 u) (embed c.2 v) := by
  have h := Equiv.sum_comp (relabelEdges I R)
    (fun x : Bool × Part (I × R) × Part (I × R) => f x.1 x.2.1 x.2.2)
  simpa only [Fintype.sum_prod_type,relabelEdges,embed,Equiv.coe_fn_mk] using h.symm

private theorem size (I R : Type) [Fintype I] [Fintype R] :
    mass (I × R) = Fintype.card (Cell I) * mass R := by
  simp only [mass,Part,Cell,Fintype.card_prod,Nat.cast_mul]
  ring

theorem assemble [Nonempty I] [Nonempty R] (e : Bits q ≃ Letter R)
    (ψ : Raw I R q → ℂ) (τ : Twist R) :
    ∑ c, ∑ z, logical τ (sectionAt e ψ c z) =
      (Fintype.card (Cell I) * mult R) * (model I R q).energy (copyTwist I τ) ψ := by
  let f := fun s i j =>
    (∑ x, ∑ y, star (ψ x) * (model I R q).entry (copyTwist I τ) s i j () x y * ψ y).re
  have he : (model I R q).energy (copyTwist I τ) ψ =
      (∑ s, ∑ i, ∑ j, f s i j) / mass (I × R) := by
    unfold Replacement.energy
    have hu (p : Law Unit) (g : Unit → ℝ) : p.mean g = g () := p.const (g ())
    refine congrArg (· / mass (I × R)) (sum_congr rfl fun s _ =>
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
    rw [hu]
    unfold f
    refine congrArg Complex.re (sum_congr (by ext; simp) fun x _ =>
      sum_congr (by ext; simp) fun y _ => rfl)
  have oneCell (c : Cell I) : ∑ z, logical τ (sectionAt e ψ c z) =
      mult R * (∑ s, ∑ u, ∑ v, f s (embed c.1 u) (embed c.2 v)) / mass R := by
    unfold logical
    rw [← sum_div,sum_comm]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    unfold f
    rw [section_loss,edge e τ s c u v ψ]
  simp_rw [oneCell]
  rw [← sum_div,← mul_sum,he,size,regroup f]
  have hp : (Fintype.card (Cell I) : ℝ) ≠ 0 := by positivity
  rw [← mul_div_assoc, mul_assoc, mul_div_mul_left _ _ hp]

end Grid

end TruthMines.Results.LiftComposition
