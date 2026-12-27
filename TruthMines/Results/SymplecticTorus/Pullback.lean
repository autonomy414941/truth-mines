module

public import TruthMines.Results.SymplecticTorus.Four
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}


abbrev Trilinear (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ

def precompose (f : V →ₗ[ℝ] V) (w : Trilinear V) : Trilinear V :=
  LinearMap.mk₂ ℝ (fun x y => (w (f x) (f y)).comp f)
    (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp)

lemma precompose_apply (f : V →ₗ[ℝ] V) (w : Trilinear V) (x y z : V) :
    precompose f w x y z = w (f x) (f y) (f z) := rfl

def pull (A : Action G V Λ) (f : V →ₗ[ℝ] V)
    (hf : ∀ k u, f (A.ρ k u) = A.ρ k (f u)) : A.cubics →ₗ[ℝ] A.cubics where
  toFun w := ⟨precompose f w.val, by
    refine ⟨fun _ _ _ => w.property.1 _ _ _,fun _ _ _ => w.property.2.1 _ _ _,?_⟩
    intro k u x y
    simp only [precompose_apply,hf,w.property.2.2]⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

lemma cubics_lower [Module.Finite ℝ A.cubics] (w : A.cubics) (hn : w.val ≠ 0) :
    4 ≤ finrank ℝ A.cubics := by
  let : AddCommGroup A.cubics := Module.addCommMonoidToAddCommGroup ℝ
  let i := A.pull A.I.toLinearEquiv.toLinearMap A.commI
  let j := A.pull A.J.toLinearEquiv.toLinearMap A.commJ
  have hw : w ≠ 0 := fun he => hn (congrArg Subtype.val he)
  refine four_le i j ?_ ?_ ?_ hw
  · intro u
    rw [← neg_one_smul ℝ u]
    ext a b c
    change u.val (A.I (A.I a)) (A.I (A.I b)) (A.I (A.I c)) = (-1 : ℝ) * u.val a b c
    simp only [A.sqI, map_neg, LinearMap.neg_apply, neg_neg, neg_one_mul]
  · intro u
    rw [← neg_one_smul ℝ u]
    ext a b c
    change u.val (A.J (A.J a)) (A.J (A.J b)) (A.J (A.J c)) = (-1 : ℝ) * u.val a b c
    simp only [A.sqJ, map_neg, LinearMap.neg_apply, neg_neg, neg_one_mul]
  · intro u
    rw [← neg_one_smul ℝ (i (j u))]
    ext a b c
    change u.val (A.I (A.J a)) (A.I (A.J b)) (A.I (A.J c)) =
      (-1:ℝ) * u.val (A.J (A.I a)) (A.J (A.I b)) (A.J (A.I c))
    simp only [A.anti, map_neg, LinearMap.neg_apply, neg_neg, neg_one_mul]

end TruthMines.Results.SymplecticTorus.Action
