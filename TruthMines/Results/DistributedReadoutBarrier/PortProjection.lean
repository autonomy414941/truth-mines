module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Ports

/-!
# Erasing unused port coordinates

Changing basis, keeping a subset of cells and changing back preserves the
clean local label. The contraction can be performed independently at
different players.
-/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {n b d c q : ℕ}

open Function (update)

variable {P Q : Port d} {i j : Fin b} {v : Vec b d c q}


private theorem overlap_self_complex {ι : Type} [Fintype ι] (u : ι → ℂ) :
    overlap u u = (vectorNormSq u : ℂ) := by
  unfold overlap dotProduct vectorNormSq
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, Pi.star_apply, Complex.star_def,
    Complex.conj_mul']

private theorem unitary_norm (M : Op (Letter d)) (hu : Mᴴ * M = 1) (u : Letter d → ℂ) :
    vectorNormSq (M *ᵥ u) = vectorNormSq u := by
  apply Complex.ofReal_injective
  rw [← overlap_self_complex, ← overlap_self_complex]
  unfold overlap
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    hu, Matrix.one_mulVec]

public theorem Port.isometry (P : Port d) (u : Letter d → ℂ) :
    vectorNormSq (P.U *ᵥ u) = vectorNormSq u :=
  unitary_norm _ P.left _

public theorem Port.mask_norm (P : Port d) (u : Letter d → ℂ) :
    vectorNormSq (P.mask *ᵥ u) =
      ∑ j, if P.cell j ∈ P.kept then ‖(P.U *ᵥ u) j‖^2 else 0 := by
  rw [mask, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    unitary_norm P.Uᴴ (by rw [Matrix.conjTranspose_conjTranspose, P.right])]
  unfold vectorNormSq
  apply sum_congr rfl
  intro j _
  rw [Matrix.mulVec_diagonal]
  split <;> simp

public theorem Port.mask_bound (P : Port d) (u : Letter d → ℂ) :
    vectorNormSq (P.mask *ᵥ u) ≤ vectorNormSq u := by
  rw [P.mask_norm, ← P.isometry u]
  apply sum_le_sum
  intro j _
  split
  · exact le_rfl
  · exact sq_nonneg _

public theorem slice_retain (P : Port d) (i : Fin b) (f : Labels b d)
    (v : Vec b d c q) (z : Data c × Data q) :
    slice i f (P.retain i v) z = P.mask *ᵥ slice i f v z := by
  funext a
  have he : slice i (update f i a) v z = slice i f v z := by
    funext j
    simp only [slice, Function.update_idem]
  change (P.mask *ᵥ slice i (update f i a) v z) (update f i a i) = _
  rw [he, Function.update_self]

/-- Preservation of every zero slice, with arbitrary remaining labels. -/
@[expose] public def Port.fixedAtZero (P : Port d) (i : Fin b) (v : Vec b d c q) : Prop :=
  ∀ f : Labels b d, f i = 0 → ∀ z, P.retain i v (f,z) = v (f,z)

public theorem Port.fixed (h : P.encoded i v) : P.fixedAtZero i v := by
  intro f hf z
  have h0 : (slice i f v z) 0 = v (f,z) := by
    unfold slice
    rw [← hf, Function.update_eq_self]
  have he : (P.Uᴴ *ᵥ P.U *ᵥ slice i f v z) 0 = v (f,z) := by
    rw [Matrix.mulVec_mulVec, P.left, Matrix.one_mulVec, h0]
  refine Eq.trans ?_ he
  change (P.mask *ᵥ slice i f v z) (f i) = _
  rw [hf, Port.mask, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  let D := Matrix.diagonal (fun j => if P.cell j ∈ P.kept then (1 : ℂ) else 0)
  change (∑ j, P.Uᴴ 0 j * (D *ᵥ P.U *ᵥ slice i f v z) j) =
    ∑ j, P.Uᴴ 0 j * (P.U *ᵥ slice i f v z) j
  apply sum_congr rfl
  intro j _
  rw [Matrix.conjTranspose_apply]
  by_cases hj : P.U j 0 = 0
  · simp [hj]
  unfold D
  rw [Matrix.mulVec_diagonal]
  split
  · rw [one_mul]
  · next hn => rw [h.2 f z j hj hn, zero_mul]

public theorem Port.retain_zero (P : Port d) (i : Fin b) :
    P.retain i (0 : Vec b d c q) = 0 := by
  funext p
  simp [retain, slice, Matrix.mulVec, dotProduct]

public theorem Port.commute (P Q : Port d) (h : i ≠ j) (v : Vec b d c q) :
    P.retain i (Q.retain j v) = Q.retain j (P.retain i v) := by
  funext p
  simp only [retain, slice, Matrix.mulVec, dotProduct, Function.update_of_ne h,
    Function.update_of_ne h.symm, Function.update_comm h, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro l _
  rw [mul_left_comm]

public theorem Port.fixed_after (h : i ≠ j) (hp : P.fixedAtZero i v) (Q : Port d) :
    P.fixedAtZero i (Q.retain j v) := by
  intro f hf z
  rw [P.commute Q h]
  unfold retain
  simp only [Matrix.mulVec, dotProduct, slice]
  apply sum_congr rfl
  intro a _
  have e := hp (update f j a) (by rw [Function.update_of_ne h, hf]) z
  unfold retain at e
  simp only [Matrix.mulVec, dotProduct, slice] at e
  rw [e]

end
end TruthMines.Results.DistributedReadoutBarrier
