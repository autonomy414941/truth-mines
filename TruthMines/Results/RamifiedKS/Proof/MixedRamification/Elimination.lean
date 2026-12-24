module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.FibreIdeal
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.HomogeneousPart
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Projective elimination with complex coefficients

At a point outside the projection we lift all words of a common
degree, then take the determinant of a square matrix of equations.
Subtracting the coefficient matrix at the chosen point and adding
the identity absorbs nonunique expressions in the ordered words.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Graph

open Finset MvPolynomial

variable {I J K : Type}

def IsCone (S : Set (Points (I ⊕ K))) : Prop :=
  ∀ x y, join x y ∈ S → ∀ t : ℂ, join x (t • y) ∈ S

theorem zero_line {S : Set (Points (I ⊕ K))} (hc : IsCone S)
    {p : Equation (I ⊕ K)} (hp : ∀ u ∈ S, eval u p = 0)
    {x : Points I} {y : Points K} (h : join x y ∈ S) :
    linePoly x y p = 0 := by
  apply Polynomial.funext
  intro t
  rw [eval_linePoly,hp _ (hc _ _ h t),Polynomial.eval_zero]

theorem prescribed_line {D : ℕ} {x : Points I} {p : Equation (I ⊕ K)}
    {w : Fin D → K} (he : ∀ y, eval (join x y) p = ∏ i, y (w i)) (y : Points K) :
    (linePoly x y p).coeff D = word y w := by
  have e : linePoly x y p = Polynomial.C (word y w) * Polynomial.X ^ D := by
    apply Polynomial.funext
    intro t
    rw [eval_linePoly,he]
    rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
    simp only [Pi.smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,card_univ,
      Fintype.card_fin,word]
    exact mul_comm _ _
  rw [e,Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]

theorem word_ne_zero (D : ℕ) {y : Points K} (h : y ≠ 0) :
    (word y : (Fin D → K) → ℂ) ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  intro h'
  have hh := congrFun h' (fun _ => j)
  exact pow_ne_zero D hj (by simpa [word] using hh)

open Matrix

theorem matrix_separate [Fintype J] [DecidableEq J] (A : Matrix J J (Equation I))
    (x : Points I) (S : Set (Points I))
    (he : ∀ z ∈ S, ∃ v : J → ℂ, v ≠ 0 ∧
      ((eval z).mapMatrix A) *ᵥ v = 0 ∧ ((eval x).mapMatrix A) *ᵥ v = v) :
    ∃ p : Equation I, (∀ z ∈ S, eval z p = 0) ∧ eval x p ≠ 0 := by
  let B := (C : ℂ →+* Equation I).mapMatrix ((eval x).mapMatrix A)
  have hb (z : Points I) : (eval z).mapMatrix B = (eval x).mapMatrix A := by
    ext i j
    simp [B, RingHom.mapMatrix_apply]
  refine ⟨(1 + A - B).det,fun z hz => ?_,?_⟩
  · obtain ⟨v,hv,h₀,h₁⟩ := he z hz
    rw [RingHom.map_det,map_sub,map_add,map_one,hb]
    by_contra h
    apply hv
    apply Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
    rw [Matrix.mulVec_zero,sub_mulVec,add_mulVec,one_mulVec,h₀,h₁,add_zero,sub_self]
  · rw [RingHom.map_det,map_sub,map_add,map_one,hb,add_sub_cancel_right,Matrix.det_one]
    exact one_ne_zero

theorem projectAway_closed [Fintype K] {S : Set (Points (I ⊕ K))} (hs : ZClosed S) (hc : IsCone S) :
    ZClosed (projectAway S) := by
  classical
  apply closed_of_separate
  intro x hx
  obtain ⟨D,hD⟩ := word_lift hs hx
  choose p hp he using hD
  choose a ha using fun w => expansion (p w) D
  let A : Matrix (Fin D → K) (Fin D → K) (Equation I) := Matrix.of a
  have ha' (z : Points I) (y : Points K) (w : Fin D → K) :
      (((eval z).mapMatrix A) *ᵥ (word y)) w = (linePoly z y (p w)).coeff D := by
    rw [ha]
    rfl
  apply matrix_separate A
  rintro z ⟨y,hy,hzy⟩
  refine ⟨word y,word_ne_zero D hy,?_,?_⟩
  · funext w
    rw [ha',zero_line hc (hp w) hzy,Polynomial.coeff_zero]
    rfl
  · funext w
    rw [ha',prescribed_line (he w)]

end Graph

end

end TruthMines.MixedRamification
