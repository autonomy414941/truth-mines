module

public import TruthMines.Results.MultilinearStrength.Evaluation
public import TruthMines.Core.Algebra.PolynomialStrength
import Mathlib.Algebra.MvPolynomial.Funext

/-! The two Pfaffians furnish six products of actual homogeneous
quadratics per block. Verify the coefficient identity in MvPolynomial. -/

@[expose] public section

namespace TruthMines.Results.MultilinearStrength
open Finset MvPolynomial TruthMines.Core.Algebra.PolynomialStrength
open TruthMines.Core.Algebra.PartitionRank (multilinear)
noncomputable section

abbrev Six := Fin 3 ⊕ Fin 3

def factors {I R : Type} [CommRing R] (a : Vars I → R) (i : I) (j : Six) : R × R :=
  let p := mix (blades (input a 0 i) (input a 1 i)) + blades (input a 2 i) (output a i)
  Sum.elim (fun k => (p.1.1 k,p.1.2 k)) (fun k => (p.2.1 k,p.2.2 k)) j

variable {K I : Type} [Field K]

def quadL (p : I × Six) : Poly I K := (factors X p.1 p.2).1
def quadR (p : I × Six) : Poly I K := (factors X p.1 p.2).2

private theorem minor (x y : Four (Poly I K)) (hx : ∀ i, (x i).IsHomogeneous 1)
    (hy : ∀ i, (y i).IsHomogeneous 1) (j : Fin 3) :
    ((blade x y).1 j).IsHomogeneous 2 ∧ ((blade x y).2 j).IsHomogeneous 2 := by
  fin_cases j <;> constructor <;> simp only [blade] <;> exact ((hx _).mul (hy _)).sub ((hx _).mul (hy _))

theorem degree_two (p : I × Six) :
    (quadL p : Poly I K).IsHomogeneous 2 ∧ (quadR p : Poly I K).IsHomogeneous 2 := by
  obtain ⟨i,j⟩ := p
  let a := (X : Vars I → Poly I K)
  have hu := minor (input a 0 i).1 (input a 1 i).1 (fun _ => isHomogeneous_X _ _)
    (fun _ => isHomogeneous_X _ _)
  have hv := minor (input a 0 i).2 (input a 1 i).2 (fun _ => isHomogeneous_X _ _)
    (fun _ => isHomogeneous_X _ _)
  have hs := minor (input a 2 i).1 (output a i).1 (fun _ => isHomogeneous_X _ _)
    (fun _ => isHomogeneous_X _ _)
  have ht := minor (input a 2 i).2 (output a i).2 (fun _ => isHomogeneous_X _ _)
    (fun _ => isHomogeneous_X _ _)
  cases j with
  | inl j => exact ⟨((hu j).1.add (hv j).2).add (hs j).1,((hu j).2.add (hv j).1).add (hs j).2⟩
  | inr j => exact ⟨((hu j).2.sub (hv j).1).add (ht j).1,((hu j).1.sub (hv j).2).add (ht j).2⟩

theorem eval_factors (a : Vars I → K) (i : I) (j : Six) :
    eval a (quadL (i,j) * quadR (i,j)) = (factors a i j).1 * (factors a i j).2 := by
  cases j with
  | inl j => fin_cases j <;> simp [quadL,quadR,factors,mix,blades,blade,input,output]
  | inr j => fin_cases j <;> simp [quadL,quadR,factors,mix,blades,blade,input,output]

variable [Fintype I]

theorem factors_eq [Infinite K] :
    multilinear (table I K) = ∑ p : I × Six, quadL p * quadR p := by
  apply MvPolynomial.funext
  intro a
  rw [table_eval,Fintype.sum_prod_type,map_sum]
  apply sum_congr rfl
  intro i _
  rw [six,map_sum]
  simp only [Fintype.sum_sum_type,eval_factors]
  rfl

theorem strength_upper [Infinite K] :
    (multilinear (table I K)).IsHomogeneous 4 ∧
      Quartic.Splits (multilinear (table I K)) (6 * Fintype.card I) ∧
      Quartic.strength (multilinear (table I K)) ≤ 6 * Fintype.card I := by
  rw [factors_eq]
  have h := Quartic.quadrics (quadL (I := I) (K := K)) quadR degree_two
  rw [show Fintype.card (I × Six) = 6 * Fintype.card I by simp [Six,mul_comm]] at h
  exact ⟨IsHomogeneous.sum _ _ _ (fun i _ =>
    (degree_two i).1.mul (degree_two i).2), h,
    Nat.sInf_le (s := {r | Quartic.Splits (∑ p : I × Six, quadL p * quadR p : Poly I K) r}) h⟩

end
end TruthMines.Results.MultilinearStrength
