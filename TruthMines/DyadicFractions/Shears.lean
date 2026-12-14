module

public import TruthMines.DyadicFractions.Fixed

/-!
# Interpolating diagonal weights on the two shear directions

The weights need not distinguish every digit. Any function of a known
diagonal weight acts on the space of available shear directions.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.ContinuedFractions TruthMines.SparseFractions Matrix

variable {J K : Type} [Fintype J] [Field K]

def rootMat (x : Fin 2) (c : K) := if x = 0 then upper c else lower c

def Shear (v : Bits J → K) (x : Fin 2) (a : J → K) := Kills v (fun j => rootMat x (a j))

def Weight (v : Bits J → K) (a : J → K) := Kills v (fun j => diag (a j))

variable {v : Bits J → K} {x : Fin 2} {a d : J → K}

theorem Shear.pair (h : Shear v 0 a) (g : Shear v 1 d) : Weight v (fun j => a j * d j) := by
  apply (Kills.bracket h g).cong
  intro j
  ext i k; fin_cases i <;> fin_cases k <;> simp [rootMat,SparseFractions.diag,upper,lower,mul_comm]

theorem rootMat_add (x : Fin 2) (a b : K) : rootMat x (a+b) = rootMat x a + rootMat x b := by
  ext i k; fin_cases x <;> fin_cases i <;> fin_cases k <;> simp [rootMat,upper,lower]

theorem rootMat_smul (x : Fin 2) (a b : K) : rootMat x (a*b) = a • rootMat x b := by
  ext i k; fin_cases x <;> fin_cases i <;> fin_cases k <;> simp [rootMat,upper,lower]

variable [CharZero K]

theorem Shear.fixed (h : Shear v x a) : pack (fun j => raise x (a j)) *ᵥ v = v := by
  have hn (j : J) : rootMat x (a j) * rootMat x (a j) = 0 := by
    ext i k; fin_cases x <;> fin_cases i <;> fin_cases k <;> simp [rootMat,upper,lower]
  simpa only [one_smul,raise,rootMat] using Kills.integrate h hn 1

theorem Shear.of_fixed (h : pack (fun j => raise x (a j)) *ᵥ v = v) : Shear v x a := by
  refine Kills.of_fixed fun n => ?_
  simp_rw [← rootMat_smul]
  change pack (fun j => raise x ((n : K) * a j)) *ᵥ v = v
  induction n with
  | zero => simp [raise_zero,pack_one]
  | succ n ih =>
    simp only [Nat.cast_succ,add_mul,one_mul,raise_add,pack_mul,← mulVec_mulVec,h,ih]

theorem Shear.mul (h : Shear v x a) (g : Weight v d) : Shear v x (fun j => d j * a j) := by
  fin_cases x
  · apply ((Kills.bracket g h).smul (2 : K)⁻¹).cong
    intro j
    ext i k; fin_cases i <;> fin_cases k <;> simp [rootMat,SparseFractions.diag,upper]; ring
  · apply ((Kills.bracket h g).smul (2 : K)⁻¹).cong
    intro j
    ext i k; fin_cases i <;> fin_cases k <;> simp [rootMat,SparseFractions.diag,lower]; ring

theorem Shear.functional (h : Shear v x a) (g : Weight v d) (f : K → K) :
    Shear v x (fun j => f (d j) * a j) := by
  let p : J → Set.range d := Set.rangeFactorization d
  let V : Submodule K (Set.range d → K) := {
    carrier := {y | Shear v x (fun j => y (p j) * a j)}
    zero_mem' := by
      exact (Kills.smul h 0).cong fun j => (rootMat_smul x 0 (a j)).symm
    add_mem' := by
      intro y z hy hz
      apply (Kills.add hy hz).cong
      intro j
      simp only [Pi.add_apply,add_mul,rootMat_add]
    smul_mem' := by
      intro c y hy
      apply (Kills.smul hy c).cong
      intro j
      simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,rootMat_smul] }
  have hv : (fun i : Set.range d => f i.1) ∈ V := by
    apply interpolate
    · intro i k hik
      refine ⟨Subtype.val, fun he => hik (Subtype.ext he),fun y hy => ?_⟩
      change Shear v x (fun j => (d j * y (p j)) * a j)
      simp_rw [mul_assoc]
      exact Shear.mul hy g
    · intro i _
      refine ⟨1,?_,one_ne_zero⟩
      change Shear v x (fun j => 1 * a j)
      simpa only [one_mul] using h
  exact hv


end TruthMines.DyadicFractions
