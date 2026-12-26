module
public import TruthMines.Results.WilsonAdjointEdge.Variational
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Represent fixed-dimensional low spaces by bounded orthonormal frames. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section


variable {L : ℕ+} {U : Config L} {E : ℝ} {n : ℕ}

abbrev HilbertField (L : ℕ+) := EuclideanSpace ℝ (Vertex L × Fin 3)
abbrev Modes (n : ℕ) := EuclideanSpace ℝ (Fin n)

def flatten (L : ℕ+) : Field L ≃ₗ[ℝ] HilbertField L where
  toFun v := WithLp.toLp 2 (fun i => v i.1 i.2)
  invFun v := fun x a => v (x,a)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flatten_norm (v : Field L) : ‖flatten L v‖^2 = mass v := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,spin_mass]
  simp only [EuclideanSpace.norm_sq_eq]
  rfl

theorem unflatten_mass (u : HilbertField L) : mass ((flatten L).symm u) = ‖u‖^2 := by
  rw [← flatten_norm,LinearEquiv.apply_symm_apply]

abbrev Frame (L : ℕ+) (n : ℕ) :=
  ↥(closedBall (0 : Modes n →L[ℝ] HilbertField L) 1)

theorem frame_iff (U : Config L) (E : ℝ) (n : ℕ) :
    n ∈ levels U E ↔ ∃ T : Frame L n, ∀ x,
      ‖T.val x‖ = ‖x‖ ∧ energy U ((flatten L).symm (T.val x)) ≤ E * ‖x‖^2 := by
  constructor
  · rintro ⟨W,hW,hw⟩
    let S := W.map (flatten L).toLinearMap
    have hh : Module.finrank ℝ S = n := ((flatten L).finrank_map_eq W).trans hW
    rw [← hh]
    let R := (stdOrthonormalBasis ℝ S).repr.symm
    let T := S.subtypeL.comp R.toContinuousLinearEquiv.toContinuousLinearMap
    have hn (x) : ‖T x‖ = ‖x‖ := R.norm_map x
    have hb : T ∈ closedBall (0 : Modes _ →L[ℝ] HilbertField L) 1 := by
      rw [mem_closedBall,dist_zero_right]
      exact T.opNorm_le_bound zero_le_one fun x => by rw [hn,one_mul]
    refine ⟨⟨T,hb⟩,fun x => ⟨hn x,?_⟩⟩
    have hmem : (flatten L).symm (T x) ∈ W := by
      have htx : T x ∈ S := (R x).property
      obtain ⟨v,hv,hf⟩ := htx
      change flatten L v = T x at hf
      rwa [← hf,LinearEquiv.symm_apply_apply]
    have h := hw _ hmem
    rw [unflatten_mass, hn] at h
    exact h
  · rintro ⟨T,hT⟩
    let F := (flatten L).symm.toLinearMap.comp T.val.toLinearMap
    have hi : Function.Injective F := by
      rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
      intro x hx
      have hz : T.val x = 0 := (flatten L).symm.injective (hx.trans
        (map_zero (flatten L).symm).symm)
      exact norm_eq_zero.mp ((hT x).1.symm.trans (by rw [hz, norm_zero]))
    refine ⟨F.range,?_,?_⟩
    · rw [LinearMap.finrank_range_of_inj hi,finrank_euclideanSpace,Fintype.card_fin]
    · rintro _ ⟨x,rfl⟩
      change energy U ((flatten L).symm (T.val x)) ≤ E * mass ((flatten L).symm (T.val x))
      rw [unflatten_mass,(hT x).1]
      exact (hT x).2

end
end
end TruthMines.Results.WilsonAdjointEdge
