module

public import TruthMines.Results.VacuumLens.Form
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cofactor identities in the two angular orders
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

open Filter Topology Test

namespace Exterior
variable {e : Exterior} {X : ℝ}

theorem paired.product (p : e.paired X) :
    e.A.matrix e.h e.B X * inverseFrame (e.B.matrix e.h e.A (e.h-X)) = 1 := by
  rw [p.2, mul_neg, Matrix.mul_adjugate, p.1]
  simp

private theorem paired.reverse (p : e.paired X) :
    e.A.matrix e.h e.B X = -(inverseFrame (e.B.matrix e.h e.A (e.h-X))).adjugate := by
  let F := e.A.matrix e.h e.B X
  let H := inverseFrame (e.B.matrix e.h e.A (e.h-X))
  have hp : F * H = 1 := p.product
  have hd : F.det = -1 := p.1
  have hh := congrArg Matrix.det hp
  rw [Matrix.det_mul,hd,Matrix.det_one,neg_one_mul] at hh
  have hd' : H.det = -1 := by linarith
  have he : F * (H * H.adjugate) = H.adjugate := by
    rw [← Matrix.mul_assoc,hp,Matrix.one_mul]
  rw [Matrix.mul_adjugate,hd'] at he
  change F = -H.adjugate
  simpa using congrArg Neg.neg he

theorem paired.time (p : e.paired X) :
    e.A.form e.h e.B clock clock X * e.B.form e.h e.A clock clock (e.h-X) -
    e.A.form e.h e.B clock free X * e.B.form e.h e.A clock axis (e.h-X) +
    e.A.form e.h e.B clock axis X * e.B.form e.h e.A clock free (e.h-X) = 1 := by
  have ht := congrFun (congrFun p.product 0) 0
  simpa [inverseFrame,toInverse,Chain.matrix,Matrix.mul_apply,Fin.sum_univ_succ,
    sub_eq_add_neg,add_assoc] using ht

theorem paired.left (p : e.paired X) (a b : ℝ) :
    e.A.form e.h e.B (angular a b) (angular a b) X =
      -e.B.form e.h e.A clock clock (e.h-X) *
        e.B.form e.h e.A (angular a b) (angular a b) (e.h-X) +
        e.B.form e.h e.A clock (angular a b) (e.h-X)^2 := by
  have hf := p.reverse
  have h₁ := congrFun (congrFun hf 1) 1
  have h₂ := congrFun (congrFun hf 1) 2
  have h₃ := congrFun (congrFun hf 2) 2
  simp [inverseFrame,toInverse,Chain.matrix,Matrix.adjugate_fin_three] at h₁ h₂ h₃
  rw [Chain.form_basis, e.B.form_basis e.h e.A (angular a b) (angular a b),
    e.B.form_right e.h e.A clock (angular a b)]
  simp only [angular,zero_mul,zero_add,h₁,h₂,h₃]
  ring

theorem paired.right (p : e.paired X) (a b : ℝ) :
    e.B.form e.h e.A (angular a b) (angular a b) (e.h-X) =
      -e.A.form e.h e.B clock clock X *
        e.A.form e.h e.B (angular a b) (angular a b) X +
        e.A.form e.h e.B clock (angular a b) X^2 := by
  have hf := p.2
  have h₁ := congrFun (congrFun hf 1) 1
  have h₂ := congrFun (congrFun hf 1) 2
  have h₃ := congrFun (congrFun hf 2) 2
  simp [inverseFrame,toInverse,Chain.matrix,Matrix.adjugate_fin_three] at h₁ h₂ h₃
  rw [neg_eq_iff_eq_neg] at h₂
  rw [Chain.form_basis, e.A.form_basis e.h e.B (angular a b) (angular a b),
    e.A.form_right e.h e.B clock (angular a b)]
  simp only [angular,zero_mul,zero_add,h₁,h₂,h₃]
  ring

variable {j k : ℝ}

private theorem generic_point (u : Filter ℝ) (h : ℝ) (A B : Chain)
    (hu : ∀ a : ℝ, ∀ᶠ X in u, X ≠ a) :
    ∀ᶠ X in u, X ∉ A.sites ∧ h-X ∉ B.sites := by
  have h₁ : ∀ᶠ X in u, ∀ i ∈ A.sites, X ≠ i :=
    (eventually_all_finset _).mpr fun _ _ => hu _
  have h₂ : ∀ᶠ X in u, ∀ i ∈ B.sites, X ≠ h-i :=
    (eventually_all_finset _).mpr fun _ _ => hu _
  filter_upwards [h₁,h₂] with X hA hB
  exact ⟨fun hx => hA X hx rfl,fun hx => hB _ hx (by ring)⟩

private theorem punctured (i a : ℝ) : ∀ᶠ X in 𝓝[≠] i, X ≠ a := by
  by_cases he : i=a
  · subst a; exact self_mem_nhdsWithin
  exact (eventually_ne_nhds he).filter_mono nhdsWithin_le_nhds

theorem Source.near_left (p : e.Source j k) (i : ℝ) :
    ∀ᶠ X in 𝓝[≠] i, e.paired X := by
  filter_upwards [generic_point _ e.h e.A e.B (punctured i)] with X hX
  exact p.matrices X hX.1 hX.2

theorem Source.near_right (p : e.Source j k) (i : ℝ) :
    ∀ᶠ Y in 𝓝[≠] i, e.paired (e.h-Y) := by
  filter_upwards [generic_point _ e.h e.B e.A (punctured i)] with Y hY
  exact p.matrices _ hY.2 (by rw [sub_sub_cancel]; exact hY.1)

theorem Source.high (p : e.Source j k) : ∀ᶠ X in atTop, e.paired X := by
  filter_upwards [generic_point _ e.h e.A e.B eventually_ne_atTop] with X hX
  exact p.matrices X hX.1 hX.2

end Exterior

end TruthMines.Results.VacuumLens
