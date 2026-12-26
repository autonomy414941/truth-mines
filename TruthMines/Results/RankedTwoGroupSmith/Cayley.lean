module

public import TruthMines.Results.RankedTwoGroupSmith.Top
import Mathlib.Tactic.Ring

/-! Coefficient-coordinate identification with actual weighted graph Laplacians. -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.RankedTwoGroupSmith

open scoped Classical BigOperators
open Matrix AddMonoidAlgebra

private def cayleyCoeffs (g m n : ℕ) (u : Fin m → ℕ) :
    Fin m → Matrix Unit Unit (RingAt n (Group g)) :=
  fun j _ _ => -(↑(2 * u j + 1) : RingAt n (Group g))

private theorem cayleyCoeffs_residual (g m n : ℕ) (u : Fin m → ℕ) (j : Fin m) :
    ((cayleyCoeffs g m n u j).map (residualAugmentation n (Group g))).det ≠ 0 := by
  rw [Matrix.det_unique]
  simp [cayleyCoeffs, Nat.cast_add, Nat.cast_mul, show (residualAugmentation n (Group g)) 2 = 0 by simpa only [map_ofNat] using (show (2 : F₂) = 0 by decide)]

private theorem cayley_action (g m n : ℕ) (v : Fin m → Group g) (a u : Fin m → ℕ)
    (x : Group g → Coeff n) (y : Group g) :
    (cayleyLaplacian g m n v a u *ᵥ x) y =
      ∑ j, ((2 ^ a j * (2*u j+1) : ℕ) : Coeff n) * (x y-x (y+v j)) := by
  classical
  let w (j : Fin m) : Coeff n := ↑(2^a j*(2*u j+1))
  change (∑ z : Group g, ((if y=z then ∑ j, w j else 0) -
      ∑ j, if y+v j=z then w j else 0) * x z) =
      ∑ j, w j * (x y-x (y+v j))
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp [ite_mul, Finset.sum_ite_eq, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

private theorem coeff_diff_mul (n : ℕ) {G : Type*} [AddCommGroup G] [Module F₂ G]
    (v y : G) (x : RingAt n G) :
    (difference n v * x).coeff y = x.coeff (y+v) - x.coeff y := by
  have hv : -v = v := by rw [neg_eq_iff_add_eq_zero]; exact add_self_zero v
  rw [mul_comm, difference, mul_sub, mul_one]
  change (x * single v 1).coeff y - x.coeff y = _
  rw [AddMonoidAlgebra.coeff_mul_single_apply, mul_one, sub_eq_add_neg, hv]
  rw [sub_eq_add_neg]

private theorem coeff_natCast_mul (n : ℕ) {G : Type*} [AddCommGroup G]
    (b : ℕ) (x : RingAt n G) (y : G) :
    (((b : RingAt n G) * x).coeff y) = (b : Coeff n) * x.coeff y := by
  have hb : (b : RingAt n G) = single 0 (b : Coeff n) := by
    change _ = algebraMap (Coeff n) (RingAt n G) (b : Coeff n)
    simp
  rw [hb, mul_comm, AddMonoidAlgebra.coeff_mul_single_zero, mul_comm]

private theorem cayley_groupRing_action (g m n : ℕ) (v : Fin m → Group g)
    (a u : Fin m → ℕ) (x : RingAt n (Group g)) (y : Group g) :
    ((weighted n v a (cayleyCoeffs g m n u) *ᵥ (fun _ : Unit => x)) ()).coeff y =
      ∑ j, ((2 ^ a j * (2*u j+1) : ℕ) : Coeff n) *
        (x.coeff y-x.coeff (y+v j)) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton,
    weighted, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, coeff_sum,
    Finsupp.finsetSum_apply, cayleyCoeffs]
  apply Finset.sum_congr rfl
  intro j _
  have h : (2 : RingAt n (Group g))^a j * difference n (v j) *
      -(↑(2*u j+1) : RingAt n (Group g)) * x =
      -((↑(2^a j*(2*u j+1) : ℕ) : RingAt n (Group g)) * (difference n (v j) * x)) := by
    push_cast
    ring
  rw [h]
  change -(((↑(2^a j*(2*u j+1) : ℕ) : RingAt n (Group g)) * (difference n (v j) * x)).coeff y) = _
  rw [coeff_natCast_mul, coeff_diff_mul]
  ring

private theorem cayley_kernelCard_eq_weighted (g m n : ℕ)
    (v : Fin m → Group g) (a u : Fin m → ℕ) :
    kernelCard (cayleyLaplacian g m n v a u) =
      kernelCard (weighted n v a (cayleyCoeffs g m n u)) := by
  classical
  unfold kernelCard
  apply Nat.card_congr
  -- Use the coefficient equivalence and evaluate the one-component column.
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
    change ((weighted n v a (cayleyCoeffs g m n u) *ᵥ (fun _ : Unit => (coeffEquivFun n).symm x)) ()).coeff y = 0
    rw [cayley_groupRing_action]
    have hy := congrFun hx y
    rw [cayley_action] at hy
    simpa using hy
  · intro hx
    funext y
    rw [cayley_action]
    have hy := congrArg (fun z : Unit → RingAt n (Group g) => (z ()).coeff y) hx
    change ((weighted n v a (cayleyCoeffs g m n u) *ᵥ (fun _ : Unit => (coeffEquivFun n).symm x)) ()).coeff y = 0 at hy
    rw [cayley_groupRing_action] at hy
    simpa using hy

theorem cayley_laplacian_profile (g m n : ℕ) (v : Fin m → Group g)
    (a u : Fin m → ℕ) (hs : Submodule.span F₂ (Set.range v) = ⊤)
    (ha : StrictMono a) :
    matrixCokernelCard (cayleyLaplacian g m n v a u) =
      2 ^ profileExponent g 1 n (fun i : Fin 0 => i.elim0) v a := by
  rw [matrixCokernelCard_eq_kernelCard, cayley_kernelCard_eq_weighted]
  have hp := weighted_kernel_profile m n 0 v a (cayleyCoeffs g m n u) hs ha
    (fun j _ => cayleyCoeffs_residual g m n u j)
  simpa [profileExponent, singularExponent, Group, Module.finrank_fintype_fun_eq_card]
    using hp

end TruthMines.Results.RankedTwoGroupSmith
