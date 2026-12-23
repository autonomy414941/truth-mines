module

public import TruthMines.Core.Complexity.ArithmeticCircuit.WallaceProduct.Numerical

/-!
# The ordinary partial product of two supplied binary words

The row belonging to a supplied right-hand digit is a shifted copy
of that bit times each given left-hand bit. Nothing is inferred about
the operands. The padded rows have the exact natural-number product
as their weighted sum.
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators
namespace TruthMines.Core.Complexity.DivisionFree.WallaceProduct

/-- The significant positions of partial row j start at j. -/
def partialRow {n : ℕ} (x y : BitVec n) (j : Fin n) : Bits (2*n) :=
  fun k => if j.val≤k.val ∧ k.val-j.val<n then
    x.getLsbD (k.val-j.val) && y.getLsbD j.val else false

private def slot {n : ℕ} (j : Fin n) : Fin n ↪ Fin (2*n) :=
  ⟨fun i => ⟨j.val+i.val,by have h := j.isLt; have h' := i.isLt; omega⟩,
    fun i k h => Fin.ext (by
      have h' := congrArg Fin.val h
      change j.val+i.val=j.val+k.val at h'
      omega)⟩

private theorem value_and (a b : Bool) : (a && b).toNat=a.toNat*b.toNat := by
  cases a <;> cases b <;> decide

/-- The padding zeros occupy physical coordinates but do not
contribute to the value of the shifted row. -/
theorem partial_weight {n : ℕ} (x y : BitVec n) (j : Fin n) :
    weight (partialRow x y j) = 2^j.val*(y.getLsbD j.val).toNat*x.toNat := by
  let F (i : Fin (2*n)) := 2^i.val*(partialRow x y j i).toNat
  have sum_on_slots :
      (∑ i : Fin (2*n), F i) = ∑ i : Fin n, F (slot j i) := calc
    _ = ∑ i ∈ Finset.univ.map (slot j), F i := by
      apply Eq.symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ h
      have e : ¬ (j.val ≤ i.val ∧ i.val-j.val<n) := by
        rintro ⟨hj,hk⟩
        apply h
        refine Finset.mem_map.mpr ⟨⟨i.val-j.val,hk⟩,Finset.mem_univ _,?_⟩
        apply Fin.ext
        change j.val+(i.val-j.val)=i.val
        omega
      simp [F,partialRow,e]
    _ = _ := Finset.sum_map ..
  unfold weight
  change (∑ i : Fin (2*n), F i)=_
  rw [sum_on_slots]
  have term (i : Fin n) :
      F (slot j i)= (2^j.val*(y.getLsbD j.val).toNat) * (2^i.val*(x.getLsbD i.val).toNat) := by
    change 2^(j.val+i.val)*(partialRow x y j (slot j i)).toNat=_
    have hstep : j.val≤(slot j i).val ∧ (slot j i).val-j.val<n := by
      change j.val≤j.val+i.val ∧ (j.val+i.val)-j.val<n
      omega
    have hval : (slot j i).val-j.val=i.val := by change (j.val+i.val)-j.val=i.val; omega
    have digit : partialRow x y j (slot j i) = (x.getLsbD i.val && y.getLsbD j.val) := by
      unfold partialRow
      rw [ite_eq_left hstep,hval]
    rw [digit,value_and,pow_add]
    ring
  simp_rw [term,← Finset.mul_sum]
  change _ * weight (nativeBits x)=_
  rw [weight_native]

/-- Each original pair of supplied bits contributes at precisely its
binary position. This is the ordinary untruncated natural number. -/
theorem partials_weight {n : ℕ} (x y : BitVec n) :
    (∑ j : Fin n, weight (partialRow x y j)) = x.toNat*y.toNat := by
  rw [show (∑ j : Fin n, weight (partialRow x y j))=
    ∑ j : Fin n, 2^j.val*(y.getLsbD j.val).toNat*x.toNat by simp only [partial_weight],
    ← Finset.sum_mul]
  change weight (nativeBits y)*x.toNat=x.toNat*y.toNat
  rw [weight_native,Nat.mul_comm]

end TruthMines.Core.Complexity.DivisionFree.WallaceProduct
