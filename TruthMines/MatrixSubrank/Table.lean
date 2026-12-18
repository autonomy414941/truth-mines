import TruthMines.MatrixSubrank.Transport
import TruthMines.PartitionSubrank.Subrank

/-! The ordinary subrank of square matrix multiplication over any field. -/

open Finset Module
open TruthMines.Core.Algebra.PartitionRank TruthMines.PartitionSubrank
open scoped Matrix

namespace TruthMines.MatrixSubrank
noncomputable section

variable {K : Type} [Field K] {n r : ℕ}

abbrev Entry (n : ℕ) := Fin n × Fin n

/-- Coefficient tensor of (X,Y) ↦ XY in the elementary matrix bases. -/
def multiplication (K : Type) [Field K] (n : ℕ) : Tensor 2 (Entry n) (Entry n) K :=
  fun p a => if (p 0).1 = a.1 then
    if (p 1).1 = (p 0).2 then if (p 1).2 = a.2 then 1 else 0 else 0 else 0

theorem contract_mul (x : Fin 2 → Entry n → K) (a : Entry n) :
    contract (multiplication K n) x a = ∑ j, x 0 (a.1,j) * x 1 (j,a.2) := by
  rw [contract,← (finTwoArrowEquiv (Entry n)).symm.sum_comp]
  simp only [Fintype.sum_prod_type,Fin.prod_univ_two,multiplication]
  change ∑ i, ∑ j, ∑ k, ∑ l, (if i = a.1 then
    if k = j then if l = a.2 then (1 : K) else 0 else 0 else 0) *
      (x 0 (i,j) * x 1 (k,l)) = _
  simp [ite_mul,sum_ite_irrel]

private theorem readout (L : (Entry n → K) →ₗ[K] (Fin r → K)) (t : Fin r)
    (P : Sq n K) :
    observe (fun a => L (Pi.single a 1) t) P = L (fun a => P a.1 a.2) t := by
  have he : (fun a : Entry n => P a.1 a.2) = ∑ a : Entry n, P a.1 a.2 • Pi.single a (1 : K) := by
    funext a
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  rw [he,map_sum,Finset.sum_apply]
  simp [observe]

theorem restriction_bound (h : HasUnit (multiplication K n) r) :
    2*r ≤ n*(n+1) ∧ (0 < n → Even n → 2*r < n*(n+1)) := by
  obtain ⟨y,L,hy⟩ := h
  let A (i : Fin r) : Sq n K := Matrix.of fun j a => y 0 i (a,j)
  let B (i : Fin r) : Sq n K := Matrix.of fun j b => y 1 i (j,b)
  apply diagonal_bound (A := A) (B := B) (c := fun t a => L (Pi.single a 1) t)
  intro i j t
  have he : (fun a : Entry n => ((A i)ᵀ * B j) a.1 a.2) =
      grid (multiplication K n) y ![i,j] := by
    funext a
    rw [grid,contract_mul,Matrix.mul_apply]
    rfl
  rw [readout,he,hy,unitTable]
  have hi : (![i,j] = fun _ : Fin 2 => t) ↔ i = t ∧ j = t := by
    constructor
    · exact fun h => ⟨congrFun h 0,congrFun h 1⟩
    · rintro ⟨rfl,rfl⟩
      funext a
      fin_cases a <;> rfl
  simp [hi,ite_and]

/-- The subrank is at most n(n+1)/2, with strict inequality for even n > 0. -/
theorem subrank_multiplication (K : Type) [Field K] (n : ℕ) :
    2 * subrank (multiplication K n) ≤ n*(n+1) ∧
    (0 < n → Even n → 2 * subrank (multiplication K n) < n*(n+1)) := by
  have hz : HasUnit (multiplication K n) 0 :=
    ⟨0,0,fun j => Fin.elim0 (j 0)⟩
  have hb : BddAbove {r | HasUnit (multiplication K n) r} :=
    ⟨Fintype.card (Entry n),fun _ h => unit_le (by decide : 0 < 2) h⟩
  exact restriction_bound (K := K) (n := n) (Nat.sSup_mem ⟨0,hz⟩ hb)

end
end TruthMines.MatrixSubrank
