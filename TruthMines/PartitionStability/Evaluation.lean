import TruthMines.PartitionStability.Rank

/-!
Scalar constraints from a partition decomposition. For each cut the
constraint is linear in its last slot with coefficients in the earlier slots.
-/

open Finset

namespace TruthMines.PartitionStability

noncomputable section

variable {n : ℕ} {ι ο K : Type} [Fintype ι] [Field K]

def contract (T : Tensor n ι ο K) (x : Fin n → ι → K) (o : ο) : K :=
  ∑ f, T f o * ∏ i, x i (f i)

def Cut.eval (c : Cut n ι K) (x : Fin n → ι → K) : K :=
  ∑ f, c.coeff f * ∏ i : ↥c.mask, x i (f i)

theorem Piece.zero (P : Piece n ι ο K) (x : Fin n → ι → K) (o : ο)
    (h : P.toCut.eval x = 0) : contract P.entry x o = 0 := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ P.mask) (fun _ => ι)
  let a (f : ↥P.mask → ι) := P.coeff f * ∏ i : ↥P.mask, x i (f i)
  let b (g : {i // i ∉ P.mask} → ι) := P.other g o * ∏ i : {i // i ∉ P.mask}, x i (g i)
  calc
    _ = ∑ f, a (e f).1 * b (e f).2 := by
      refine sum_congr rfl fun f _ => ?_
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ P.mask)]
      unfold Piece.entry
      rw [mul_mul_mul_comm]
      unfold a b
      congr! 4
    _ = ∑ fg : (↥P.mask → ι) × ({i // i ∉ P.mask} → ι), a fg.1 * b fg.2 := e.sum_comp (fun fg => a fg.1 * b fg.2)
    _ = P.toCut.eval x * ∑ g, b g := by
      rw [Fintype.sum_prod_type, show P.toCut.eval x = ∑ f, a f from rfl, sum_mul]
      simp only [mul_sum]
    _ = 0 := by rw [h, zero_mul]

theorem Represents.zero {I : Type} [Fintype I] {P : I → Piece n ι ο K}
    {T : Tensor n ι ο K} (h : Represents P T) (x : Fin n → ι → K)
    (hx : ∀ t, (P t).toCut.eval x = 0) (o : ο) : contract T x o = 0 := by
  unfold Represents at h
  simp only [contract, h, sum_mul]
  rw [sum_comm]
  exact sum_eq_zero fun t _ => (P t).zero x o (hx t)

namespace Cut

def last (c : Cut n ι K) := c.mask.max' c.active

def pivot (c : Cut n ι K) : ↥c.mask := ⟨c.last, max'_mem _ _⟩

theorem congr (c : Cut n ι K) (x y : Fin n → ι → K)
    (h : ∀ i, i ≤ c.last → x i = y i) : c.eval x = c.eval y := by
  refine sum_congr rfl fun f _ => congrArg (c.coeff f * ·) (prod_congr rfl ?_)
  intro i _
  rw [h i (le_max' _ _ i.property)]

open scoped Classical in
def row (c : Cut n ι K) (x : Fin n → ι → K) (j : ι) : K :=
  ∑ f, if f c.pivot = j then c.coeff f * ∏ i ∈ univ.erase c.pivot, x i (f i) else 0

theorem linear (c : Cut n ι K) (x : Fin n → ι → K) (v : ι → K) :
    c.eval (Function.update x c.last v) = ∑ j, c.row x j * v j := by
  classical
  simp only [row, sum_mul]
  rw [sum_comm (f := fun j f =>
    (if f c.pivot = j then c.coeff f * ∏ i ∈ univ.erase c.pivot, x i (f i) else 0) * v j)]
  refine sum_congr rfl fun f _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  rw [← prod_erase_mul _ _ (mem_univ c.pivot), mul_assoc,
    show c.pivot.val = c.last from rfl, Function.update_self]
  refine congrArg (c.coeff f * ·) (congrArg (· * v (f c.pivot)) (prod_congr rfl ?_))
  intro i hi
  rw [Function.update_of_ne (show i.val ≠ c.last from
    fun he => (mem_erase.mp hi).1 (Subtype.ext he))]

end Cut

end
end TruthMines.PartitionStability
