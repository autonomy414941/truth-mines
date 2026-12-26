module

public import TruthMines.Results.CyclicCover.Tensor
public import TruthMines.Results.CyclicCover.Descent
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Characterizations of the zero set needed for the two point counts. -/

@[expose] public section

namespace TruthMines.Results.CyclicCover
open Finset Module
noncomputable section

variable {F K E : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
  [Field E] [Fintype E] [Algebra F E] {s n L : ℕ}

theorem cover_of_zero (hL : finrank F K = L) (b : Basis (Fin L) F K)
    (hm : Nat.Coprime L (finrank F E)) (x : Fin s → Input L → E)
    (hz : ∀ o, contract (extend E (tensor s n b)) x o = 0) (e : Edge s n L) :
    ∃ i, ∀ j, x i (e.val i,j) = 0 := by
  let C := AlgebraicClosure E
  let : Algebra F C := Algebra.compHom C (algebraMap F E)
  let φ : K →ₐ[F] C := IsAlgClosed.lift
  let y := fun i j => algebraMap E C (x i j)
  have hy (j : Fin L) : contract (extend C (tensor s n b)) y (e,j) = 0 := by
    have hh := congrArg (algebraMap E C) (hz (e,j))
    simp only [contract, extend, map_sum, map_mul, map_prod, map_zero] at hh
    exact hh
  have hh := (split_product b φ y e 0).symm
  simp only [hy, orbit, mul_zero, sum_const_zero, zero_add] at hh
  obtain ⟨i,_,hi⟩ := prod_eq_zero_iff.mp hh
  exact ⟨i,descend hL b (φ.comp (shift F (twist e i))) (fun j => x i (e.val i,j)) hm hi⟩

omit [Fintype E] in
theorem zero_of_prefix (hL : finrank F K = L) (b : Basis (Fin L) F K)
    (φ : K →ₐ[F] E) (x : Fin s → Input L → E)
    (hx : ∀ i v (t : Fin L), t.val < weight n v →
      orbit b φ (fun j => x i (v,j)) t.val = 0) :
    ∀ o, contract (extend E (tensor s n b)) x o = 0 := by
  rintro ⟨e,j⟩
  let z := fun j => contract (extend E (tensor s n b)) x (e,j)
  have hz (t : Fin L) : orbit b φ z t.val = 0 := by
    rw [show orbit b φ z t.val = _ from split_product b φ x e t.val]
    obtain ⟨i,hi⟩ := hits e t
    refine prod_eq_zero (mem_univ i) ?_
    rw [← orbit_mod hL]
    exact hx i (e.val i) ⟨_,Nat.mod_lt _ (Nat.zero_le t.val |>.trans_lt t.isLt)⟩ hi
  change z j = 0
  rw [← orbit_inverse hL b φ z j]
  simp [hz]

end
end TruthMines.Results.CyclicCover
