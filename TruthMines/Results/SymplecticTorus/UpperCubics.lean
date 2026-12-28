module

public import TruthMines.Results.SymplecticTorus.FixedDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

variable {w : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

lemma ThreeForm.contract_ne [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hw : A.ThreeForm w) (ht : A.hasThird) (hg : A.Mirror g)
    (hx : x ∈ A.normal g) (hn : x ≠ 0) : A.contract w x ≠ 0 := by
  obtain ⟨y,hy,hy',he,_⟩ := hw.nonzero_contract ht hg
  let c := ‖x‖ / ‖y‖
  have hc : 0 < c := div_pos (norm_pos_iff.mpr hn) (norm_pos_iff.mpr hy')
  have e : ⟪c • y,c • y⟫ = ⟪x,x⟫ := by
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,
      abs_of_pos hc,show c = ‖x‖ / ‖y‖ from rfl,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy')]
  intro hz
  have f := (hw.contract_eq hg hx hn ((A.normal g).smul_mem c hy) e).trans hz
  have h₁ : A.contract w (c • y) = c • (c • A.contract w y) := by
    ext u
    simp only [contract,LinearMap.add_apply, map_smul,LinearMap.smul_apply,smul_add]
  rw [h₁] at f
  exact smul_ne_zero hc.ne' (smul_ne_zero hc.ne' he) f

def contractAt (A : Action G V Λ) (x : V) : A.cubics →ₗ[ℝ] V where
  toFun w := (InnerProductSpace.toDual ℝ V).symm
    (LinearMap.toContinuousLinearMap (A.contract w.val x))
  map_add' a b := by
    apply ext_inner_right ℝ
    intro u
    rw [inner_add_left, InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply,
      InnerProductSpace.toDual_symm_apply]
    change (A.contract (a.val+b.val) x) u = (A.contract a.val x) u + (A.contract b.val x) u
    simp only [contract, LinearMap.add_apply]
    abel
  map_smul' c a := by
    apply ext_inner_right ℝ
    intro u
    rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply,
      InnerProductSpace.toDual_symm_apply]
    change (A.contract (c • a.val) x) u = c * (A.contract a.val x) u
    simp only [contract,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,mul_add]

lemma contractAt_inner (w : A.cubics) (x v : V) :
    ⟪A.contractAt x w,v⟫ = A.contract w.val x v := InnerProductSpace.toDual_symm_apply

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ]

lemma contractAt_fixed (ht : A.hasThird) (hg : A.Mirror g) (hx : x ∈ A.normal g)
    (hn : x ≠ 0) (w : A.cubics) : A.contractAt x w ∈ A.fixedPart g := by
  by_cases he : w.val = 0
  · rw [show w = 0 from Subtype.ext he,map_zero]
    exact (A.fixedPart g).zero_mem
  have hw : A.ThreeForm w.val := ⟨he,w.property.1,w.property.2.1,w.property.2.2⟩
  intro k hk
  apply ext_inner_right ℝ
  intro u
  rw [inner_rho, contractAt_inner, contractAt_inner,
    hw.contract_central hg hx hn _ hk.inv_left (rigidity ht hg).2.1]

lemma cubics_upper (ht : A.hasThird) (hg : A.Mirror g) :
    Module.Finite ℝ A.cubics ∧ finrank ℝ A.cubics ≤ 4 := by
  let : AddCommGroup A.cubics := Module.addCommMonoidToAddCommGroup ℝ
  obtain ⟨x,hx,hn⟩ := hg.exists_ne
  let f : A.cubics →ₗ[ℝ] A.fixedPart g := LinearMap.codRestrict _ (A.contractAt x)
    (contractAt_fixed ht hg hx hn)
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    apply Subtype.ext
    by_contra he
    have hc : A.ThreeForm w.val := ⟨he,w.property.1,w.property.2.1,w.property.2.2⟩
    have hv : A.contractAt x w = 0 := congrArg (fun u : A.fixedPart g => (u : V)) hw
    apply hc.contract_ne ht hg hx hn
    ext y
    rw [← contractAt_inner w, hv, inner_zero_left, LinearMap.zero_apply]
  have h := LinearMap.finrank_le_finrank_of_injective hf
  rw [fixed_dim ht hg] at h
  exact ⟨Module.Finite.of_injective f hf,h⟩

end TruthMines.Results.SymplecticTorus.Action
