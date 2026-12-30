module

public import TruthMines.Results.TangentSegments.Statement
import TruthMines.Results.TangentSegments.Algebra
import TruthMines.Results.TangentSegments.Compact

/-! Uniform quantitative stability and the exact order of contact. -/

public section

namespace TruthMines.Results.TangentSegments

open Matrix Filter Set Topology


theorem uniform : Claim.uniform := by
  intro ι κ _ _ _ _ X _ x₀ A E B C D hA hE hB hC hD hD₀ hA₀ hS
  have hc := normalized_continuous x₀ A E B C D hA hE hB hC hD
  obtain ⟨a,b,ha,hb,hbounds⟩ := interval_bounds hc x₀
    (normalized_pos (A x₀) (E x₀) (B x₀) (C x₀) (D x₀) hD₀ hA₀ hS)
  refine ⟨a,b,ha,hb,?_⟩
  filter_upwards [hbounds, hD.matrix_det.continuousAt.eventually_ne hD₀] with x hx hdx
  intro u v w hu hm
  obtain ⟨z,hz,hscale⟩ := normalize_parameters u v w hu hm
  have hn := pow_nonneg (add_nonneg hu hm) (Fintype.card ι)
  rw [normalized_det _ _ _ _ _ hdx u v w z hscale, mul_left_comm]
  exact ⟨mul_le_mul_of_nonneg_left (hx z hz).1 hn,
    mul_le_mul_of_nonneg_left (hx z hz).2 hn⟩

theorem contact : Claim.contact := by
  intro ι κ _ _ _ _ E B C D hE hB hC hD hd hs
  have h := det_base (E 0) (B 0) (C 0) (D 0) hd
  refine ⟨fun t => (fromBlocks (E t) (B t) (C t) (D t)).det,
    (hE.matrix_fromBlocks hB hC hD).matrix_det, ?_, h, ?_⟩
  · change (fromBlocks (E 0) (B 0) (C 0) (D 0)).det ≠ 0
    rw [h]
    exact mul_ne_zero hd hs
  · intro p q t
    rw [exact_contact, pow_mul, pow_add]


end TruthMines.Results.TangentSegments
