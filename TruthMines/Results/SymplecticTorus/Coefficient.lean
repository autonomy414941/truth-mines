module

public import TruthMines.Results.SymplecticTorus.Seed
import Mathlib.Tactic.Module

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

/-- The quaternionic coefficient along y, written using the frame at d. -/
def coefficient (A : Action G V Λ) (d y : V) : V →ₗ[ℝ] V where
  toFun x := ⟪y,x⟫ • d + ⟪A.I y,x⟫ • A.I d + ⟪A.J y,x⟫ • A.J d +
    ⟪A.I (A.J y),x⟫ • A.I (A.J d)
  map_add' x z := by simp only [inner_add_right]; module
  map_smul' c x := by simp only [real_inner_smul_right,RingHom.id_apply]; module

variable {d : V}
omit [FiniteDimensional ℝ V] in
lemma coefficient_sub (A : Action G V Λ) (d x y z : V) :
    A.coefficient d (x-y) z = A.coefficient d x z - A.coefficient d y z := by
  simp only [coefficient,LinearMap.coe_mk,AddHom.coe_mk,map_sub,inner_sub_left]
  module

omit [FiniteDimensional ℝ V] in
lemma coefficient_I (A : Action G V Λ) (d y x : V) :
    A.coefficient d y (A.I x) = A.I (A.coefficient d y x) := by
  simp only [coefficient,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul,A.sqI,
    A.I.inner_map_map]
  have e (u : V) : ⟪u,A.I x⟫ = -⟪A.I u,x⟫ := by rw [A.i_skew, neg_neg]
  rw [e y, e (A.J y)]
  module

omit [FiniteDimensional ℝ V] in
lemma coefficient_J (A : Action G V Λ) (d y x : V) :
    A.coefficient d y (A.J x) = A.J (A.coefficient d y x) := by
  have ht (u : V) : A.J (A.I u) = -A.I (A.J u) := by rw [A.anti,neg_neg]
  simp only [coefficient,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul,ht,A.sqJ,map_neg,
    neg_neg,A.J.inner_map_map]
  have e (u : V) : ⟪u,A.J x⟫ = -⟪A.J u,x⟫ := by rw [A.j_skew, neg_neg]
  simp only [e,ht,A.sqJ,map_neg,neg_neg,inner_neg_left]
  module

omit [FiniteDimensional ℝ V] in
lemma coefficient_equivariant (A : Action G V Λ) (d : V) (a : G) (y x : V) :
    A.coefficient d (A.ρ a y) (A.ρ a x) = A.coefficient d y x := by
  simp only [coefficient,LinearMap.coe_mk,AddHom.coe_mk,A.commI,A.commJ,A.iso]

omit [FiniteDimensional ℝ V] in
lemma coefficient_mem (hd : d ∈ A.normal g) (y x : V) :
    A.coefficient d y x ∈ A.normal g := by
  let N := A.normal g
  exact N.add_mem (N.add_mem (N.add_mem (N.smul_mem _ hd)
    (N.smul_mem _ (normal_I hd))) (N.smul_mem _ (normal_J hd)))
    (N.smul_mem _ (normal_I (normal_J hd)))

lemma coefficient_self (hg : A.Mirror g) (hd : d ∈ A.normal g) (hn : d ≠ 0)
    (hx : x ∈ A.normal g) : A.coefficient d d x = ⟪d,d⟫ • x := by
  have e : A.coefficient d d d = ⟪d,d⟫ • d := by
    simp only [coefficient,LinearMap.coe_mk,AddHom.coe_mk,A.i_skew d d,A.j_skew d d,A.k_skew d d,neg_zero,
      A.i_ortho,A.j_ortho,A.k_ortho,zero_smul,add_zero]
  exact hg.extend hd hn _ (A.coefficient_I _ _) (A.coefficient_J _ _) e hx

omit [FiniteDimensional ℝ V] in
lemma coefficient_move (hg : A.Scale g 4) (hd : d ∈ A.normal g) (x : V) :
    A.coefficient d d (A.move g x) = (2:ℝ) • A.coefficient d d x := by
  have he := A.coefficient_equivariant d g d x
  rw [hg.minus hd] at he
  have e : A.coefficient d d (A.ρ g x) = -A.coefficient d d x := by
    rw [← neg_inj,neg_neg,← he]
    simp only [coefficient,LinearMap.coe_mk,AddHom.coe_mk,map_neg,inner_neg_left]
    module
  rw [move_apply,map_sub,e,sub_neg_eq_add,two_smul]

end TruthMines.Results.SymplecticTorus.Action
