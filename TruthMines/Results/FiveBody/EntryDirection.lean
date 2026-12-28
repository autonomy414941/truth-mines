module

public import TruthMines.Results.FiveBody.SlabEnergy
public import TruthMines.Results.FiveBody.Reverse

/-!
# An outward direction for the reversed messenger flight

Choose the negative unit momentum. Contraction of the triple determines
the sign of the longitudinal component once the spin is small enough.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open NormedSpace PhaseChange

lemma entry_sign {x z y p : Space} {d : ℝ} (hd : 0 < d) (hp : 0 < ‖p‖)
    (hy : 4*d ≤ ‖y‖) (hx : ‖x‖*‖z‖ ≤ d*‖p‖)
    (hl : ‖spin x z+spin y p‖ ≤ d*‖p‖) (hc : ⟪x,z⟫ + ⟪y,p⟫ < 0) :
    d < ⟪-normalize p,y⟫ := by
  have hh : ‖spin y p‖ ≤ 2*(d*‖p‖) := by
    have hu := norm_sub_le (spin x z+spin y p) (spin x z)
    rw [add_sub_cancel_left] at hu
    linarith only [hu,hl,(norm_spin_le _ _).trans hx]
  have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [norm_spin_sq] at hs
  have hu := (abs_le.mp ((abs_real_inner_le_norm x z).trans hx)).1
  rw [inner_neg_left,NormedSpace.normalize,real_inner_smul_left,real_inner_comm y,inv_mul_eq_div,
    ← neg_div,lt_div_iff₀ hp]
  by_contra! hn
  have ha := sq_le_sq' (show -(d*‖p‖) ≤ ⟪y,p⟫ by linarith) (show ⟪y,p⟫ ≤ d*‖p‖ by linarith)
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hy 2) (sq_nonneg ‖p‖)
  linarith only [he,hs,ha,mul_pos (sq_pos_of_pos hd) (sq_pos_of_pos hp)]

namespace System

variable {X : System} {m : Masses} {t d : ℝ}

lemma reverse_y (X : System) (m : Masses) (t : ℝ) :
    ((X.reverse t).y m).q 0 = (X.y m).q t ∧ ((X.reverse t).y m).u 0 = -(X.y m).u t := by
  simp only [y,binary,Motion.bary,Motion.sub_q,Motion.sub_u,reverse,Motion.reverse,sub_zero,
    PairMass.center_neg,neg_sub_neg]
  simp

lemma reverse_direction (hd : 0 < d) (hp : 0 < ‖X.momentum m t‖)
    (hy : 4*d ≤ ‖(X.y m).q t‖) (hx : ‖X.x.q t‖*‖X.innerMomentum m t‖ ≤ d*‖X.momentum m t‖)
    (hl : ‖X.rotation m t‖ ≤ d*‖X.momentum m t‖) (hs : 1 ≤ X.size m t) (hc : X.rate m t < 0)
    (hu : m.triple.μ * (t * (8*m.total/d^2)) ≤ ‖X.momentum m t‖) :
    ∃ e : Space, ‖e‖ = 1 ∧ d < ⟪e,((X.reverse t).y m).q 0⟫ ∧
      t * (8*m.total/d^2) ≤ ⟪e,((X.reverse t).y m).u 0⟫ := by
  have hq : X.contraction m t < 0 :=
    by simpa using (div_lt_iff₀ (zero_lt_one.trans_le hs)).mp hc
  refine ⟨-normalize (X.momentum m t),by rw [norm_neg]; exact norm_normalize_eq_one_iff.mpr (norm_pos_iff.mp hp),?_,?_⟩
  · rw [(X.reverse_y m t).1]
    exact entry_sign hd hp hy hx hl hq
  · rw [(X.reverse_y m t).2,inner_neg_left,inner_neg_right,neg_neg]
    apply le_of_mul_le_mul_left _ m.triple.μ_pos
    rw [← real_inner_smul_right]
    change _ ≤ ⟪normalize (X.momentum m t),X.momentum m t⟫
    rw [NormedSpace.normalize,real_inner_smul_left,real_inner_self_eq_norm_sq,
      show ‖X.momentum m t‖⁻¹ * ‖X.momentum m t‖^2 = ‖X.momentum m t‖ by field_simp]
    exact hu

end System
end TruthMines.FiveBody
