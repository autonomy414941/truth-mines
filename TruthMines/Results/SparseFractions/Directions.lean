module

public import TruthMines.Results.SparseFractions.Tangent
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Directions from one column of exceptional digits

In an eigenbasis of the background letter the free parameter is a
common diagonal matrix. One change of letter acts by the shear
`shock t`. Two copies of the diagonal symmetry, on either side of a
shock, give upper and lower triangular directions and a diagonal
direction weighted by the square of the change.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions
open Filter Finset
open scoped Classical Topology

variable {K J : Type} [Field K] [Fintype J]

def torus (s : K) : Mat K := !![1, 0; 0, s]

def shock (t : K) : Mat K := !![1+t, t; -t, 1-t]

def vertical (K : Type) [Field K] : Mat K := !![0, 0; 0, 1]

def diag (t : K) : Mat K := !![t, 0; 0, -t]

def upper (t : K) : Mat K := !![0, t; 0, 0]

def lower (t : K) : Mat K := !![0, 0; t, 0]

theorem torus_one : torus (1 : K) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [torus]

theorem torus_mul (s t : K) : torus s * torus t = torus (s*t) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [torus, Matrix.mul_apply, Fin.sum_univ_two]

theorem shock_add (s t : K) : shock s * shock t = shock (s+t) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [shock, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem shock_zero : shock (0 : K) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shock]

theorem shock_cancel (s : K) : shock (-s) * shock s = 1 := by
  rw [shock_add, neg_add_cancel, shock_zero]

theorem shock_cancel' (s : K) : shock s * shock (-s) = 1 := by
  rw [shock_add, add_neg_cancel, shock_zero]

/-- Matrices whose infinitesimal action belongs to the given subalgebra. -/
def Good (S : Subalgebra K (Tensor J K)) (A : J → Mat K) : Prop := tangent A ∈ S

namespace Good

variable {S : Subalgebra K (Tensor J K)} {A B : J → Mat K}

theorem cong (h : Good S A) (he : ∀ j, A j = B j) : Good S B :=
  funext he ▸ h

theorem add (h : Good S A) (g : Good S B) : Good S (fun j => A j + B j) := by
  rw [Good, tangent_add]
  exact S.add_mem h g

theorem sub (h : Good S A) (g : Good S B) : Good S (fun j => A j - B j) := by
  rw [Good, tangent_sub]
  exact S.sub_mem h g

theorem smul (h : Good S A) (a : K) : Good S (fun j => a • A j) := by
  rw [Good, tangent_smul]
  exact S.smul_mem h a

theorem bracket (h : Good S A) (g : Good S B) :
    Good S (fun j => A j * B j - B j * A j) := by
  rw [Good, tangent_bracket]
  exact S.sub_mem (S.mul_mem h g) (S.mul_mem g h)

end Good

variable [CharZero K] {S : Subalgebra K (Tensor J K)}

def TorusStable (S : Subalgebra K (Tensor J K)) : Prop :=
  ∀ s : K, pack (fun _ => torus s) ∈ S

def Crosses (S : Subalgebra K (Tensor J K)) (t : J → K) : Prop :=
  ∀ s : K, pack (fun j => shock (-t j) * torus s * shock (t j)) ∈ S

theorem TorusStable.good (h : TorusStable S) : Good S (fun _ => vertical K) := by
  refine extract fun x => ?_
  have he : (1 : Mat K) + x • vertical K = torus (1 + x) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [vertical, torus]
  simp only [he]
  exact h _

theorem Crosses.good {t : J → K} (h : Crosses S t) :
    Good S (fun j => shock (-t j) * vertical K * shock (t j)) := by
  refine extract fun x => ?_
  have he (r : K) :
      1 + x • (shock (-r) * vertical K * shock r) = shock (-r) * torus (1+x) * shock r := by
    have e : (1 : Mat K) + x • vertical K = torus (1+x) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [vertical, torus]
    rw [← e, mul_add, mul_one, add_mul, shock_cancel, mul_smul_comm, smul_mul_assoc]
  simp only [he]
  exact h _

theorem directions {t : J → K} (h : TorusStable S) (g : Crosses S t) :
    Good S (fun j => diag (t j ^ 2)) ∧
    Good S (fun j => upper (t j ^ 2 - t j)) ∧
    Good S (fun j => lower (-(t j ^ 2 + t j))) := by
  have v := h.good
  have b := v.bracket g.good
  have c := v.bracket b
  refine ⟨((g.good.sub v).sub c).cong fun j => ?_,
    ((c.sub b).smul (2 : K)⁻¹).cong fun j => ?_,
    ((c.add b).smul (2 : K)⁻¹).cong fun j => ?_⟩
  all_goals
    ext i k; fin_cases i <;> fin_cases k <;>
      simp [diag, upper, lower, shock, vertical] <;> ring

end TruthMines.SparseFractions
