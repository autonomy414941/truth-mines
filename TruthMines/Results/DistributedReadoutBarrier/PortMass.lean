module
public import TruthMines.Results.DistributedReadoutBarrier.PortProjection

/-! Exact mass of the projection in a single player fibre. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {n b d c q : ℕ}

open Function (update)

variable {P Q : Port d} {i j : Fin b} {v : Vec b d c q}


@[expose] public def massAt (v : Vec b d c q) (f : Labels b d) : ℝ :=
  ∑ z : Data c × Data q, ‖v (f,z)‖^2

public theorem massAt_nonneg (v : Vec b d c q) (f : Labels b d) :
    0 ≤ massAt v f := sum_nonneg fun _ _ => sq_nonneg _

private theorem sum_cells (P : Port d) (i : Fin b) (f : Labels b d) (v : Vec b d c q)
    (s : Finset (Fin (P.k+1))) :
    (∑ a ∈ s, P.cellMass i f v a) =
      ∑ z, ∑ j, if P.cell j ∈ s then ‖(P.U *ᵥ slice i f v z) j‖^2 else 0 := by
  unfold Port.cellMass
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_ite_eq]

private theorem total_cells (P : Port d) (i : Fin b) (f : Labels b d) (v : Vec b d c q) :
    ∑ a, P.cellMass i f v a = ∑ j : Letter d, massAt v (update f i j) := by
  rw [sum_cells]
  simp only [mem_univ, ite_true]
  unfold massAt
  rw [sum_comm (s := (univ : Finset (Letter d)))]
  exact sum_congr rfl fun z _ => P.isometry (slice i f v z)

private theorem kept_cells (P : Port d) (i : Fin b) (f : Labels b d) (v : Vec b d c q) :
    ∑ a ∈ P.kept, P.cellMass i f v a =
      ∑ j : Letter d, massAt (P.retain i v) (update f i j) := by
  rw [sum_cells]
  unfold massAt
  rw [sum_comm (s := (univ : Finset (Letter d)))]
  apply sum_congr rfl
  intro z _
  rw [← P.mask_norm, ← slice_retain]
  rfl

public theorem Port.mass_bound (P : Port d) (i : Fin b) (f : Labels b d)
    (v : Vec b d c q) :
    ∑ j : Letter d, massAt (P.retain i v) (update f i j) ≤
      ∑ j : Letter d, massAt v (update f i j) := by
  unfold massAt
  rw [sum_comm, sum_comm (s := (univ : Finset (Letter d)))]
  apply sum_le_sum
  intro z _
  change vectorNormSq (slice i f (P.retain i v) z) ≤ vectorNormSq (slice i f v z)
  rw [slice_retain]
  exact P.mask_bound _

public theorem Port.retention (h : P.encoded i v) (f : Labels b d)
    {τ : ℝ} (hc : (P.kept.card : ℝ) ≤ τ * (P.k+1 : ℝ)) :
    (∑ j : Letter d, massAt (P.retain i v) (update f i j)) ≤
      τ * ∑ j : Letter d, massAt v (update f i j) := by
  rw [← kept_cells, ← total_cells P]
  have e (a) : P.cellMass i f v a = P.cellMass i f v 0 := h.1 f a 0
  have hn : 0 ≤ P.cellMass i f v 0 := by
    apply sum_nonneg
    intro z _
    apply sum_nonneg
    intro j _
    split
    · exact sq_nonneg _
    · exact le_rfl
  have e' (s : Finset (Fin (P.k+1))) :
      ∑ a ∈ s, P.cellMass i f v a = (s.card : ℝ) * P.cellMass i f v 0 := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun a _ => e a
  rw [e', e', card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc hn

end
end TruthMines.Results.DistributedReadoutBarrier
