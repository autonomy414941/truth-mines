import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalEulerMass
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.GroupTheory.Coset.Card

/-! Solving a Sylvester equation modulo a cyclic vector. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Projection.Graph

variable {R V W : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
variable (A : V →ₗ[R] V) (C : W →ₗ[R] W) (e : W)

def operator : ((V →ₗ[R] W) × (V →ₗ[R] R)) →+ (V →ₗ[R] W) where
  toFun z := (C.comp z.1 - z.1.comp A) + z.2.smulRight e
  map_zero' := by ext v; simp
  map_add' z w := by ext v; simp [add_smul]; abel

lemma times_C (F : V →ₗ[R] W) (hF : F ∈ (operator A C e).range) :
    C.comp F ∈ (operator A C e).range := by
  obtain ⟨⟨U,g⟩,rfl⟩ := hF
  refine ⟨(C.comp U + g.smulRight e, g.comp A), ?_⟩
  ext v
  simp [operator]
  abel

lemma lifted_pow (g : V →ₗ[R] R) (j : ℕ) :
    g.smulRight (C^[j] e) ∈ (operator A C e).range := by
  induction j with
  | zero =>
    refine ⟨(0,g), ?_⟩
    ext v
    simp [operator]
  | succ j ih =>
    convert times_C A C e _ ih using 1
    ext v
    simp [Function.iterate_succ_apply']

theorem surjective (hcyc : ∀ F : V →ₗ[R] W, ∃ (s : Finset ℕ) (g : ℕ → V →ₗ[R] R),
    F = ∑ j ∈ s, (g j).smulRight (C^[j] e)) : Function.Surjective (operator A C e) := by
  intro F
  change F ∈ (operator A C e).range
  obtain ⟨s,g,rfl⟩ := hcyc F
  exact AddSubgroup.sum_mem _ (fun j _ ↦ lifted_pow A C e _ _)

/-- For a finite quotient, uniform rows and graph maps supply the precise
multiplicity, without requiring the Sylvester difference itself to be onto. -/
theorem card_kernel [Finite (V →ₗ[R] W)] [Finite (V →ₗ[R] R)]
    (hs : Function.Surjective (operator A C e)) :
    Nat.card (operator A C e).ker = Nat.card (V →ₗ[R] R) := by
  let f := operator A C e
  have h := AddSubgroup.card_mul_index f.ker
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hs, AddSubgroup.card_top,
    Nat.card_prod,mul_comm (Nat.card (V →ₗ[R] W))] at h
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h

end Projection.Graph
