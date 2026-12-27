module

public import TruthMines.Results.SymplecticTorus.SumZero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.SumZero


abbrev P := Equiv.Perm (Fin 3)

def rows (g : P) (x : T) : T :=
  ⟨WithLp.toLp 2 (fun i => x.val (g⁻¹ i)), by
    change ∑ i, x.val (g⁻¹ i) = 0
    exact (Equiv.sum_comp g.symm x.val.ofLp).trans x.property⟩

def perm : P →* (T ≃ₗ[ℝ] T) where
  toFun g :=
    { toFun := rows g
      invFun := rows g⁻¹
      left_inv := by
        intro x
        apply Subtype.ext
        apply PiLp.ext
        intro i
        change x.val (g⁻¹ (g⁻¹⁻¹ i)) = x.val i
        simp [Equiv.Perm.inv_def]
      right_inv := by
        intro x
        apply Subtype.ext
        apply PiLp.ext
        intro i
        change x.val (g⁻¹⁻¹ (g⁻¹ i)) = x.val i
        simp [Equiv.Perm.inv_def]
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

lemma perm_apply (g : P) (x : T) (i : Fin 3) : (perm g x).val i = x.val (g⁻¹ i) := rfl

lemma iso (g : P) (x y : T) : ⟪perm g x,perm g y⟫ = ⟪x,y⟫ := by
  change ⟪(perm g x).val,(perm g y).val⟫ = ⟪x.val,y.val⟫
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact Equiv.sum_comp g.symm (fun i => ⟪x.val i,y.val i⟫)

def basis : Basis (Fin 4) ℝ Q := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

def integralBasis := (basis.prod basis).map chart.symm

abbrev lattice := Submodule.span ℤ (Set.range ⇑integralBasis)

abbrev baseLattice := Submodule.span ℤ (Set.range ⇑basis)

lemma row_lattice (x : T) : x ∈ lattice ↔ x.val 1 ∈ baseLattice ∧ x.val 2 ∈ baseLattice := by
  rw [integralBasis.mem_span_iff_repr_mem ℤ, basis.mem_span_iff_repr_mem ℤ,
    basis.mem_span_iff_repr_mem ℤ]
  have l (i : Fin 4) : integralBasis.repr x (Sum.inl i) = basis.repr (x.val 1) i := by
    simp only [integralBasis,Basis.map_repr,LinearEquiv.symm_symm]
    rfl
  have r (i : Fin 4) : integralBasis.repr x (Sum.inr i) = basis.repr (x.val 2) i := by
    simp only [integralBasis,Basis.map_repr,LinearEquiv.symm_symm]
    rfl
  constructor
  · intro h
    exact ⟨fun i => by rw [← l]; exact h _,fun i => by rw [← r]; exact h _⟩
  · rintro ⟨a,b⟩ (i|i)
    · rw [l]; exact a _
    · rw [r]; exact b _

lemma integral (g : P) (x : T) (hx : x ∈ lattice) : perm g x ∈ lattice := by
  obtain ⟨h₁,h₂⟩ := (row_lattice x).mp hx
  have h (i : Fin 3) : x.val i ∈ baseLattice := by
    fin_cases i
    · change x.val 0 ∈ baseLattice
      rw [head]
      exact baseLattice.sub_mem (baseLattice.neg_mem h₁) h₂
    · exact h₁
    · exact h₂
  exact (row_lattice _).mpr ⟨h _,h _⟩

def root : Q →ₗ[ℝ] T where
  toFun x := chart.symm (x,0)
  map_add' x y := by rw [← map_add]; simp
  map_smul' c x := by rw [← map_smul]; simp

lemma faithful : Function.Injective perm := by
  let a := basis 0
  let x := root a
  have h : Function.Injective x.val.ofLp := by
    have hn : a ≠ 0 := basis.ne_zero 0
    have hna : -a ≠ a := by
      intro e
      have hh : (2:ℝ) • a = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp e
      exact smul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hn hh
    intro i j he
    change ![-a-0,a,0] i = ![-a-0,a,0] j at he
    rw [sub_zero] at he
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (hn he).elim | exact (hn he.symm).elim | exact (hna he).elim |
        exact (hna he.symm).elim | exact ((neg_ne_zero.mpr hn) he).elim |
        exact ((neg_ne_zero.mpr hn) he.symm).elim
  intro g k he
  apply inv_injective
  apply Equiv.ext
  intro i
  exact h (congrArg (fun f : T ≃ₗ[ℝ] T => (f x).val i) he)

end TruthMines.Results.SymplecticTorus.SumZero
