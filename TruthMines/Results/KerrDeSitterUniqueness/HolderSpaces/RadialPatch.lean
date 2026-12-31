/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.LocalBounds
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.AffinePullback
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # A fixed smooth radial patch

The patch agrees with the norm map on a neighborhood of the unit sphere
and vanishes near the singular axis. Its coefficient estimates are
uniform and independent of the later radial scale.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped NNReal ContDiff Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

private def radialNormBump : ContDiffBump (1:ℝ) := ⟨3/4,7/8,by norm_num,by norm_num⟩

private def radialNormPatch (x : X) : ℝ := radialNormBump (‖x‖^2)*‖x‖

omit [FiniteDimensional ℝ X] in
private theorem radialNormPatch_smooth : ContDiff ℝ ∞ (radialNormPatch : X → ℝ) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x = 0
  · subst x
    have hz : ∀ᶠ y : X in 𝓝 (0:X), ‖y‖^2 < (1:ℝ)/8 :=
      (isOpen_lt ((continuous_norm : Continuous (norm : X → ℝ)).pow 2) continuous_const).mem_nhds
        (by norm_num)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    have h : radialNormBump (‖y‖^2) = 0 := radialNormBump.zero_of_le_dist (by
      rw [Real.dist_eq,abs_of_nonpos (by linarith)]
      dsimp [radialNormBump]
      linarith)
    simp [radialNormPatch,h]
  · exact (radialNormBump.contDiff.comp (contDiff_norm_sq ℝ)).contDiffAt.mul
      (contDiffAt_norm ℝ hx)

private def radialSpaceBump : ContDiffBump (0:X × P) := ⟨2,3,by norm_num,by norm_num⟩

/-- The fixed cutoff of the actual radial map. -/
@[no_expose] def radialPatch (z : X × P) : ℝ × P :=
  (radialSpaceBump (X := X) (P := P)) z • (radialNormPatch z.1,z.2)

theorem radialPatch_smooth : ContDiff ℝ ∞ (radialPatch : X × P → ℝ × P) := by
  unfold radialPatch
  exact (radialSpaceBump (X := X) (P := P)).contDiff.smul ((radialNormPatch_smooth.comp contDiff_fst).prodMk contDiff_snd)

theorem radialPatch_hasCompactSupport : HasCompactSupport (radialPatch : X × P → ℝ × P) := by
  unfold radialPatch
  let h : X × P → ℝ := radialSpaceBump (X := X) (P := P)
  let g : X × P → ℝ × P := fun z => (radialNormPatch z.1,z.2)
  have hh : HasCompactSupport h := (radialSpaceBump (X := X) (P := P)).hasCompactSupport
  exact (hh.smul_right (f' := g) : HasCompactSupport (h • g))

/-- On a fixed annulus (including every unit direction) the patch is the
exact norm map, with the parameters unchanged. -/
theorem radialPatch_eq {z : X × P} (hx : (3:ℝ)/4 < ‖z.1‖) (hx' : ‖z.1‖ < 5/4)
    (hy : ‖z.2‖ < 1) : radialPatch z = (‖z.1‖,z.2) := by
  have hnr : ‖z.1‖^2 ≤ (7:ℝ)/4 := by
    nlinarith [sq_nonneg (‖z.1‖-5/4),mul_nonneg (sub_nonneg.mpr hx'.le) (by positivity : 0 ≤ ‖z.1‖+5/4)]
  have hnl : (1:ℝ)/4 ≤ ‖z.1‖^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) (by positivity : 0 ≤ ‖z.1‖+3/4)]
  have hb : radialNormBump (‖z.1‖^2) = 1 := radialNormBump.one_of_mem_closedBall (by
    rw [mem_closedBall,Real.dist_eq,abs_le]
    dsimp [radialNormBump]
    constructor <;> linarith)
  have hs : (radialSpaceBump (X := X) (P := P)) z = 1 := (radialSpaceBump (X := X) (P := P)).one_of_mem_closedBall (by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    dsimp [radialSpaceBump]
    constructor <;> linarith)
  simp [radialPatch,radialNormPatch,hb,hs]

/-- A uniform composition estimate on the unit radial patch. The
constant and the radius of its image do not depend on the outer function. -/
theorem exists_radialPatch_comp_bound (n : ℕ) (α : ℝ≥0) (hα : α ≤ 1) :
    ∃ R K : ℝ, 1 ≤ R ∧ 0 ≤ K ∧
      ∀ {g : ℝ × P → ℝ} {C : ℝ}, 0 ≤ C →
        HolderJetBoundsOn n α C g (closedBall 0 R) →
        HolderJetBoundsOn n α (K*C) (g ∘ (radialPatch : X × P → ℝ × P)) univ := by
  obtain ⟨B,hB,hjet⟩ := (radialPatch_hasCompactSupport (X := X) (P := P)).exists_bound_iteratedFDeriv
    (radialPatch_smooth (X := X) (P := P)) (n+1)
  let R := max 1 B
  have hR : 1 ≤ R := le_max_left _ _
  have hB' := Real.coe_toNNReal B hB
  have hlip : LipschitzWith B.toNNReal (radialPatch : X × P → ℝ × P) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      ((radialPatch_smooth (X := X) (P := P)).differentiable (by simp))
    intro z
    rw [← NNReal.coe_le_coe,coe_nnnorm,hB',← norm_iteratedFDeriv_one]
    exact hjet 1 (by omega) z
  have hh := hasBoundedHolder_of_derivative_bound hα ((radialPatch_smooth (X := X) (P := P)).of_le (by simp))
    B.toNNReal (by simpa only [hB'] using hjet)
  let u := BoundedHolder.ofFun (radialPatch : X × P → ℝ × P) hh
  have he : (u : X × P → ℝ × P) = radialPatch := BoundedHolder.coe_ofFun _ _
  let D := max 1 (2*‖u‖)
  have hD : 1 ≤ D := le_max_left _ _
  have hu : HolderJetBoundsOn n α D (radialPatch : X × P → ℝ × P) univ := by
    rw [← he]
    have h := HolderJetBoundsOn.ofBoundedHolder u hα
    refine ⟨h.smooth, fun j hj z hz => (h.norm_le j hj z hz).trans (le_max_right _ _), ?_⟩
    intro j hj z hz w hw
    exact (h.norm_sub_le j hj z hz w hw).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
  have hm : MapsTo (radialPatch : X × P → ℝ × P) univ (closedBall 0 R) := by
    intro z _
    rw [mem_closedBall,dist_zero_right]
    have hb := hjet 0 (Nat.zero_le _) z
    rw [norm_iteratedFDeriv_zero] at hb
    exact hb.trans (le_max_right _ _)
  obtain ⟨K,hK,h⟩ := HolderJetBoundsOn.exists_comp_bound
    (E := X × P) (F := ℝ × P) (G := ℝ) n α D B.toNNReal hD
  exact ⟨R,K,hR,hK,fun hC hg => h hu hlip.lipschitzOnWith hm hC hg⟩

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
