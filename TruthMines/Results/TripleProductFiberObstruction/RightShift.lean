/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.CompactInput

/-!
# Right rank-one translations detected by a simple root

For an outer product of a column v and a row l, conjugation by g gives
the outer product of gv and lg⁻¹. Work with the actual group element and
the inverse image of a compact level in matrix coordinates.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open Matrix Topology Filter
open scoped Matrix.Norms.Elementwise

variable {n : ℕ}

public lemma entry_level {U : Set (G n)} (hu : U ∈ 𝓝 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : G n, (∀ i j, ‖(h.val-1) i j‖ < δ) → h ∈ U := by
  have e : IsEmbedding (Units.val : G n → Matrix (Fin n) (Fin n) K) := by
    open scoped Matrix.Norms.Operator in
      exact Units.isOpenEmbedding_val.isEmbedding
  rw [e.isInducing.nhds_eq_comap] at hu
  obtain ⟨s,hs,hsub⟩ := mem_comap.mp hu
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨ε,hε,fun h hh => hsub (hB ?_)⟩
  rw [Metric.mem_ball,dist_eq_norm]
  exact (Matrix.norm_lt_iff hε).mpr hh

public lemma col_change (g : G n) (i : Fin n) :
    g.val *ᵥ (g⁻¹.val.col i) = Pi.single i 1 := by
  funext j
  change (g.val * g⁻¹.val) j i = _
  rw [Units.mul_inv]
  simp [Matrix.one_apply,Pi.single_apply]

public lemma row_change (g : G n) (i : Fin n) :
    g.val.row i ᵥ* g⁻¹.val = Pi.single i 1 := by
  funext j
  change (g.val * g⁻¹.val) i j = _
  rw [Units.mul_inv]
  simp [Matrix.one_apply,Pi.single_apply,eq_comm]

public lemma conjugated_entries (g h : G n) (v l : Fin n → K)
    (a : K) (hm : h.val = 1 + a • vecMulVec (g.val *ᵥ v) (l ᵥ* g⁻¹.val)) :
    (g⁻¹ * h * g).val - 1 = a • vecMulVec v l := by
  rw [Units.val_mul,Units.val_mul,hm,mul_add,mul_one,mul_smul_comm,mul_vecMulVec,
    mulVec_mulVec,Units.inv_mul,one_mulVec,add_mul,Units.inv_mul,smul_mul_assoc,vecMulVec_mul,
    vecMul_vecMul,Units.inv_mul,vecMul_one,add_sub_cancel_left]

end TruthMines.Results.TripleProductFiberObstruction.Chart
