import TruthMines.PlanarPhoton.Compact
import TruthMines.PlanarPhoton.Eigen

/-!
# Reduction to strict negativity of logarithmic energy at mean zero

For a nonconstant mode of the centered logarithmic operator the contribution
to the angular trace is another logarithmic energy divided by a positive
eigenvalue. Constant modes account for the entire lower bound.
-/
noncomputable section

namespace TruthMines.PlanarPhoton

open Set Filter MeasureTheory
open scoped Topology Real
open scoped InnerProductSpace

namespace Curve

variable {z : ℝ → ℂ} (h : Curve z)

/-- The quadratic form needed from the logarithmic kernel. -/
def Negative (h : Curve z) : Prop :=
  ∀ f : H, ⟪f,oneVec⟫_ℝ = 0 → f ≠ 0 → ⟪h.L f,f⟫_ℝ < 0

private def S (h : Curve z) : H →L[ℝ] H := (-center).comp (h.L.comp center)

include h

private theorem S_apply (f : H) : h.S f = -center (h.L (center f)) := rfl

private theorem S_symm : h.S.IsSymmetric := by
  intro f g
  change ⟪h.S f,g⟫_ℝ = ⟪f,h.S g⟫_ℝ
  rw [S_apply, S_apply, inner_neg_left, inner_neg_right, center_symm, h.L_symm, center_symm]

private theorem mode (hn : h.Negative) {c : ℝ} (hc : h.K oneVec = c • oneVec)
    (e : H) {a : ℝ} (he : h.S e = a • e) :
    c^2 * (⟪oneVec,e⟫_ℝ * ⟪e,oneVec⟫_ℝ) ≤ ⟪h.K e,h.KT e⟫_ℝ ∧
    (c^2 * (⟪oneVec,e⟫_ℝ * ⟪e,oneVec⟫_ℝ) = ⟪h.K e,h.KT e⟫_ℝ → h.KT (center e) = 0) := by
  by_cases ez : center e = 0
  · have eq : e = ⟪e,oneVec⟫_ℝ • oneVec := sub_eq_zero.mp ((center_apply e).symm.trans ez)
    refine ⟨?_, fun _ => by rw [ez, map_zero]⟩
    rw [← h.adj, show h.K e = ⟪e,oneVec⟫_ℝ • (c • oneVec) from
      (congrArg h.K eq).trans (by rw [map_smul, hc]), map_smul, map_smul, hc,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm e oneVec]
    exact le_of_eq (by ring)
  have ha : 0 < a := by
    have hh := hn (center e) (center_zero e) ez
    have eq := congrArg (fun x => ⟪x,e⟫_ℝ) he
    rw [S_apply, inner_neg_left, center_symm, real_inner_smul_left, real_inner_self_eq_norm_sq] at eq
    exact pos_of_mul_pos_left (show 0 < a * ‖e‖^2 by linarith) (sq_nonneg _)
  have em : ⟪e,oneVec⟫_ℝ = 0 := by
    have eq := congrArg (fun x => ⟪x,oneVec⟫_ℝ) he
    rw [S_apply, inner_neg_left, center_zero, neg_zero, real_inner_smul_left] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left ha.ne'
  have kt : ⟪oneVec,h.KT e⟫_ℝ = 0 := by
    rw [← h.adj, hc, real_inner_smul_left, real_inner_comm e oneVec, em, mul_zero]
  have lt : ⟪h.L (h.KT e),h.KT e⟫_ℝ ≤ 0 := by
    by_cases q : h.KT e = 0
    · simp [q]
    exact (hn _ ((real_inner_comm _ _).trans kt) q).le
  rw [em, mul_zero, mul_zero]
  have eq : a * ⟪h.K e,h.KT e⟫_ℝ = -⟪h.L (h.KT e),h.KT e⟫_ℝ := by
    rw [← real_inner_smul_left, ← map_smul, ← he, S_apply, center_id em, center_apply,
      map_neg, map_sub, map_smul, hc, inner_neg_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, kt, mul_zero, mul_zero, sub_zero, h.operator_reciprocity]
  refine ⟨nonneg_of_mul_nonneg_right ((neg_nonneg.mpr lt).trans eq.ge) ha, ?_⟩
  intro zero
  rw [center_id em]
  by_contra q
  rw [← zero, mul_zero] at eq
  linarith [hn _ ((real_inner_comm _ _).trans kt) q]

theorem trace_bound (hn : h.Negative) :
    π ^ 2 ≤ (∫ x, ∫ y, angle z x y * angle z y x ∂unit ∂unit) ∧
    ((∫ x, ∫ y, angle z x y * angle z y x ∂unit ∂unit) = π ^ 2 →
      ∃ (ι : Type) (b : HilbertBasis ι ℝ H), ∀ i, h.KT (center (b i)) = 0) := by
  have hc : IsCompactOperator h.S :=
    (h.compact_log.comp_clm center).clm_comp (-center)
  obtain ⟨ι, b, hb⟩ := eigenbasis h.S hc h.S_symm
  obtain ⟨c, lower, rows⟩ := h.rows
  have ht := Sq.basis_expansion b (k := angle z) (l := fun x y => angle z y x)
    h.angle_mem (Sq.transpose (k := angle z) h.angle_mem)
  have hs := (b.hasSum_inner_mul_inner oneVec oneVec).mul_left (c^2)
  rw [one_one, mul_one] at hs
  have hm (i : ι) := h.mode hn (h.K_one rows) (b i) (hb i).choose_spec
  refine ⟨lower.trans (hasSum_le (fun i => (hm i).1) hs ht), fun e => ⟨ι,b,fun i => ?_⟩⟩
  apply (hm i).2
  apply le_antisymm (hm i).1
  have le := (ht.sub hs).summable.le_tsum i (fun j _ => sub_nonneg.mpr (hm j).1)
  rw [(ht.sub hs).tsum_eq, e] at le
  exact sub_nonpos.mp (le.trans (sub_nonpos.mpr lower))

end Curve

end TruthMines.PlanarPhoton
