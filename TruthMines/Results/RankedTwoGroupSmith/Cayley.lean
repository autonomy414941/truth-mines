module

public import TruthMines.Results.RankedTwoGroupSmith.Aggregate
import Mathlib.Tactic.Ring

/-! Identification of the aggregate group-ring action with the actual
vertex-indexed weighted Cayley multigraph Laplacian. -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.RankedTwoGroupSmith
open scoped Classical BigOperators Matrix
open Matrix AddMonoidAlgebra

private theorem cayley_action (g n : ℕ) (w : Group g → ℕ)
    (x : Group g → Coeff n) (y : Group g) :
    (aggregateCayleyLaplacian g n w *ᵥ x) y =
      ∑ v : Group g, (w v : Coeff n) * (x y-x (y+v)) := by
  classical
  change (∑ z : Group g,
      ((if y=z then ∑ v : Group g, (w v : Coeff n) else 0) -
      ∑ v : Group g, if y+v=z then (w v : Coeff n) else 0) * x z) = _
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp [ite_mul, Finset.sum_ite_eq, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

private theorem coeff_weight_mul (n : ℕ) {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    (v y : G) (b : Coeff n) (x : RingAt n G) :
    ((AddMonoidAlgebra.single 0 b - AddMonoidAlgebra.single v b) * x).coeff y =
      b * (x.coeff y - x.coeff (y+v)) := by
  have hv : -v=v := by rw [neg_eq_iff_add_eq_zero]; exact add_self_zero v
  rw [sub_mul]
  change (AddMonoidAlgebra.single 0 b * x).coeff y - (AddMonoidAlgebra.single v b * x).coeff y = _
  rw [mul_comm (AddMonoidAlgebra.single 0 b),mul_comm (AddMonoidAlgebra.single v b),
    AddMonoidAlgebra.coeff_mul_single_zero,AddMonoidAlgebra.coeff_mul_single_apply]
  rw [show y-v = y+v by rw [sub_eq_add_neg,hv]]
  ring

private theorem cayley_groupRing_action (g n : ℕ) (w : Group g → ℕ)
    (x : RingAt n (Group g)) (y : Group g) :
    ((ringLaplacianMatrix n w *ᵥ (fun _ : Unit => x)) ()).coeff y =
      ∑ v : Group g, (w v : Coeff n) * (x.coeff y-x.coeff (y+v)) := by
  change (ringLaplacian n w * x).coeff y = _
  simp only [ringLaplacian,Finset.sum_mul,coeff_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro v _
  exact coeff_weight_mul n v y (w v : Coeff n) x

theorem cayley_kernelCard_eq_ringLaplacian (g n : ℕ) (w : Group g → ℕ) :
    kernelCard (aggregateCayleyLaplacian g n w) =
      kernelCard (ringLaplacianMatrix n w) := by
  classical
  unfold kernelCard
  apply Nat.card_congr
  let e' : (Group g → Coeff n) ≃ (Unit → RingAt n (Group g)) :=
    (coeffEquivFun n).symm.trans
      { toFun := fun x _ => x
        invFun := fun x => x ()
        left_inv := fun _ => rfl
        right_inv := fun x => by funext i; cases i; rfl }
  apply Equiv.subtypeEquiv e'
  intro x
  constructor
  · intro hx
    funext i
    cases i
    ext y
    change ((ringLaplacianMatrix n w *ᵥ
      (fun _ : Unit => (coeffEquivFun n).symm x)) ()).coeff y = 0
    rw [cayley_groupRing_action]
    have hy := congrFun hx y
    rw [cayley_action] at hy
    simpa using hy
  · intro hx
    funext y
    rw [cayley_action]
    have hy := congrArg (fun z : Unit → RingAt n (Group g) => (z ()).coeff y) hx
    change ((ringLaplacianMatrix n w *ᵥ
      (fun _ : Unit => (coeffEquivFun n).symm x)) ()).coeff y = 0 at hy
    rw [cayley_groupRing_action] at hy
    simpa using hy

end TruthMines.Results.RankedTwoGroupSmith
