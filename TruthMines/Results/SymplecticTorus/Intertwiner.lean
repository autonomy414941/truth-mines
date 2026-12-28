module

public import TruthMines.Results.SymplecticTorus.Lines
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

variable {f a b : V →ₗ[ℝ] V}

/-- Equivariance under the linear parts of all group elements. -/
def Equivariant (A : Action G V Λ) (f : V →ₗ[ℝ] V) : Prop :=
  ∀ k u, f (A.ρ k u) = A.ρ k (f u)

/-- Commutation with both the finite group and the two complex structures. -/
structure Intertwiner (A : Action G V Λ) (f : V →ₗ[ℝ] V) : Prop where
  inv : A.Equivariant f
  i : ∀ v, f (A.I v) = A.I (f v)
  j : ∀ v, f (A.J v) = A.J (f v)

def Skew (f : V →ₗ[ℝ] V) : Prop := ∀ x y : V, ⟪f x,y⟫ = -⟪x,f y⟫

lemma Intertwiner.comp (ha : A.Intertwiner a) (hb : A.Intertwiner b) :
    A.Intertwiner (a.comp b) := by
  constructor
  · intro k x
    rw [LinearMap.comp_apply,hb.inv,ha.inv,LinearMap.comp_apply]
  · intro x
    rw [LinearMap.comp_apply,hb.i,ha.i,LinearMap.comp_apply]
  · intro x
    rw [LinearMap.comp_apply,hb.j,ha.j,LinearMap.comp_apply]

lemma Intertwiner.add (ha : A.Intertwiner a) (hb : A.Intertwiner b) :
    A.Intertwiner (a + b) := by
  constructor
  · intro k x
    rw [LinearMap.add_apply,hb.inv,ha.inv,LinearMap.add_apply,map_add]
  · intro x
    rw [LinearMap.add_apply,hb.i,ha.i,LinearMap.add_apply,map_add]
  · intro x
    rw [LinearMap.add_apply,hb.j,ha.j,LinearMap.add_apply,map_add]

lemma Intertwiner.injective (hf : A.Intertwiner f) (hne : f ≠ 0) :
    Function.Injective f := by
  rw [← LinearMap.ker_eq_bot]
  apply Or.resolve_right (A.irreducible (LinearMap.ker f) ?_ ?_ ?_)
  · exact fun e => hne (LinearMap.ker_eq_top.mp e)
  · intro v hv
    rw [LinearMap.mem_ker,hf.i,LinearMap.mem_ker.mp hv,map_zero]
  · intro v hv
    rw [LinearMap.mem_ker,hf.j,LinearMap.mem_ker.mp hv,map_zero]
  · intro k v hv
    rw [LinearMap.mem_ker,hf.inv,LinearMap.mem_ker.mp hv,map_zero]

variable [FiniteDimensional ℝ V]

/-- A symmetric intertwiner is scalar, so one nonzero vector detects it
by a single diagonal matrix element. -/
lemma Intertwiner.detect (hf : A.Intertwiner f) (hs : f.IsSymmetric)
    (hx : x ≠ 0) (he : ⟪f x,x⟫ = 0) : f = 0 := by
  have h : ∃ r : ℝ, Module.End.eigenspace f r ≠ ⊥ := by
    by_contra! h
    exact hx (@Subsingleton.elim _ (hs.subsingleton_of_no_eigenvalue_finiteDimensional h) _ _)
  obtain ⟨r,hr⟩ := h
  have ht : Module.End.eigenspace f r = ⊤ := by
    apply Or.resolve_left (A.irreducible _ ?_ ?_ ?_) hr
    · intro v hv
      rw [Module.End.mem_eigenspace_iff,hf.i,Module.End.mem_eigenspace_iff.mp hv,map_smul]
    · intro v hv
      rw [Module.End.mem_eigenspace_iff,hf.j,Module.End.mem_eigenspace_iff.mp hv,map_smul]
    · intro k v hv
      rw [Module.End.mem_eigenspace_iff,hf.inv,Module.End.mem_eigenspace_iff.mp hv,map_smul]
  have hd (y : V) : f y = r • y := Module.End.mem_eigenspace_iff.mp (by rw [ht]; exact Submodule.mem_top)
  rw [hd,real_inner_smul_left] at he
  have hz := (mul_eq_zero.mp he).resolve_right (real_inner_self_pos.mpr hx).ne'
  ext y
  rw [hd, hz, zero_smul, LinearMap.zero_apply]

lemma Intertwiner.anti (ha : A.Intertwiner a) (hb : A.Intertwiner b)
    (sa : Skew a) (sb : Skew b) (hx : x ≠ 0) (he : ⟪b x,a x⟫ = 0) (y : V) :
    b (a y) = -a (b y) := by
  have hsym : (b.comp a + a.comp b).IsSymmetric := by
    intro u v
    simp only [LinearMap.add_apply,LinearMap.comp_apply,inner_add_left,inner_add_right]
    rw [sb (a u),sa u,sa (b u),sb u,neg_neg,neg_neg,add_comm]
  have h₀ : ⟪(b.comp a + a.comp b) x,x⟫ = 0 := by
    rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,inner_add_left,
      sa,sb, real_inner_comm (b x),he,neg_zero,add_zero]
  have e := ((hb.comp ha).add (ha.comp hb)).detect hsym hx h₀
  exact eq_neg_iff_add_eq_zero.mpr (LinearMap.congr_fun e y)

end TruthMines.Results.SymplecticTorus.Action
