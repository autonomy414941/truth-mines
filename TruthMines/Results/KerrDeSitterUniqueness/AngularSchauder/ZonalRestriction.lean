/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.ZonalAmbientOperator
import Mathlib.Analysis.Normed.Operator.Prod

/-! # Genuine circle restriction and its bounded Hölder estimate -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set InnerProductSpace
open scoped ContDiff NNReal

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

variable {i j : ℕ}

def radialUnit (i : ℕ) : ZonalRadialSpace i := EuclideanSpace.basisFun (Fin (i+1)) ℝ 0

@[simp] theorem radialUnit_norm (i : ℕ) : ‖radialUnit i‖=1 :=
  (EuclideanSpace.basisFun (Fin (i+1)) ℝ).norm_eq_one 0

def zonalCircle (i : ℕ) (r t : ℝ) : ZonalSpace (ZonalRadialSpace i) :=
  WithLp.toLp 2 (r*Real.cos t,(r*Real.sin t) • radialUnit i)

theorem zonalCircle_norm (i : ℕ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ‖zonalCircle i r t‖=r := by
  apply (sq_eq_sq₀ (norm_nonneg _) hr).1
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [zonalCircle,WithLp.toLp_fst,WithLp.toLp_snd,norm_smul,radialUnit_norm,mul_one,
    Real.norm_eq_abs,sq_abs]
  rw [show (r*Real.cos t)^2+(r*Real.sin t)^2=r^2*(Real.sin t^2+Real.cos t^2) by ring,Real.sin_sq_add_cos_sq,mul_one]

theorem zonalCircle_cos (i : ℕ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    zonalCos (zonalCircle i r t)=Real.cos t := by
  rw [zonalCos,zonalCircle_norm i hr.le]
  change r*Real.cos t/r=Real.cos t
  field_simp

def angularCircle (i j : ℕ) (r s : ℝ) (z : ℝ × ℝ) : AngularAmbient i j :=
  WithLp.toLp 2 (zonalCircle i r z.1,zonalCircle j s z.2)

theorem angularCircle_restrict {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {f : ℝ × ℝ→ℝ} (hf : IsCosinePolynomial f) (z : ℝ × ℝ) :
    zonalLift f (angularCircle i j r s z)=f z := by
  apply hf.eq_of_cos_eq
  · rw [zonalCos_arccos]
    exact zonalCircle_cos i hr z.1
  · rw [zonalCos_arccos]
    exact zonalCircle_cos j hs z.2

private def radialAxis (i : ℕ) : ZonalSpace (ZonalRadialSpace i) :=
  WithLp.toLp 2 (0,radialUnit i)

private def arcX (i j : ℕ) (r : ℝ) : AngularAmbient i j :=
  WithLp.toLp 2 (r • axisUnit,0)

private def arcY (i j : ℕ) (r : ℝ) : AngularAmbient i j :=
  WithLp.toLp 2 (r • radialAxis i,0)

private def arcZ (i j : ℕ) (s : ℝ) : AngularAmbient i j :=
  WithLp.toLp 2 (0,s • axisUnit)

private def arcW (i j : ℕ) (s : ℝ) : AngularAmbient i j :=
  WithLp.toLp 2 (0,s • radialAxis j)

private theorem arc_decomp (r s : ℝ) (z : ℝ × ℝ) :
    angularCircle i j r s z=Real.cos z.1 • arcX i j r+Real.sin z.1 • arcY i j r+
      Real.cos z.2 • arcZ i j s+Real.sin z.2 • arcW i j s := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> apply WithLp.ofLp_injective 2 <;> apply Prod.ext <;>
    simp [angularCircle,zonalCircle,arcX,arcY,arcZ,arcW,axisUnit,radialAxis,smul_smul,mul_comm]

private theorem sineHolder_exists (m : ℕ) (α : ℝ≥0) (hα : α≤1) :
    ∃ u : BoundedHolder ℝ ℝ m α,(u : ℝ→ℝ)=Real.sin := by
  refine ⟨BoundedHolder.affineHolder (ContinuousLinearMap.id ℝ ℝ) (-Real.pi/2)
    ContinuousLinearMap.norm_id_le hα (cosHolder m α hα),?_⟩
  funext x
  simp only [BoundedHolder.affineHolder_apply,ContinuousLinearMap.id_apply,cosHolder_apply]
  rw [show x+ -Real.pi/2=x-Real.pi/2 by ring,Real.cos_sub,Real.cos_pi_div_two,Real.sin_pi_div_two]
  ring

/-- The actual circle parametrization is bounded and smooth to every
finite order on the full angular plane. -/
theorem exists_angularCircleHolder (m : ℕ) (α : ℝ≥0) (hα : α≤1) (r s : ℝ) :
    ∃ u : BoundedHolder (ℝ × ℝ) (AngularAmbient i j) m α,(u : ℝ × ℝ→AngularAmbient i j)=angularCircle i j r s := by
  obtain ⟨T,hT⟩ := sineHolder_exists m α hα
  let cx := BoundedHolder.affineHolder (ContinuousLinearMap.fst ℝ ℝ ℝ) 0
    (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) hα (cosHolder m α hα)
  let cy := BoundedHolder.affineHolder (ContinuousLinearMap.snd ℝ ℝ ℝ) 0
    (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) hα (cosHolder m α hα)
  let sx := BoundedHolder.affineHolder (ContinuousLinearMap.fst ℝ ℝ ℝ) 0
    (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) hα T
  let sy := BoundedHolder.affineHolder (ContinuousLinearMap.snd ℝ ℝ ℝ) 0
    (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) hα T
  let incl (v : AngularAmbient i j) := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  refine ⟨BoundedHolder.postcompCLM (incl (arcX i j r)) cx+
    BoundedHolder.postcompCLM (incl (arcY i j r)) sx+
    BoundedHolder.postcompCLM (incl (arcZ i j s)) cy+
    BoundedHolder.postcompCLM (incl (arcW i j s)) sy,?_⟩
  funext z
  simp only [BoundedHolder.add_apply,BoundedHolder.postcompCLM_apply,incl,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,cx,cy,sx,sy,
    BoundedHolder.affineHolder_apply,add_zero,cosHolder_apply]
  change Real.cos z.1 • arcX i j r+T z.1 • arcY i j r+Real.cos z.2 • arcZ i j s+T z.2 • arcW i j s = _
  rw [congrFun hT z.1,congrFun hT z.2]
  exact (arc_decomp r s z).symm

/-- Quantitative restriction to the pair of great circles. This lower
bound for the intrinsic norm has no dependence on the chosen function. -/
theorem exists_circleRestriction_bound (m : ℕ) (α : ℝ≥0) (hα : α≤1) (r s : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (v : BoundedHolder (AngularAmbient i j) ℝ m α)
      (u : BoundedHolder (ℝ × ℝ) ℝ m α),
      (u : ℝ × ℝ→ℝ)=(v : AngularAmbient i j→ℝ) ∘ angularCircle i j r s →
      ‖u‖≤C*‖v‖ := by
  obtain ⟨F,hF⟩ := exists_angularCircleHolder (i:=i) (j:=j) (m+1) α hα r s
  let f := F.lowerHolder (Nat.le_succ m) hα
  have hf : (f : ℝ × ℝ→AngularAmbient i j)=angularCircle i j r s :=
    (BoundedHolder.coe_lowerHolder _ _ _).trans hF
  let D := max 1 (2*‖f‖)
  have hd : 1≤D := le_max_left _ _
  have hD0 : 0≤D := by linarith
  have hjets : HolderJetBoundsOn m α D (angularCircle i j r s) univ := by
    rw [← hf]
    have h := HolderJetBoundsOn.ofBoundedHolder f hα
    exact ⟨h.smooth,fun n hn x hx => (h.norm_le n hn x hx).trans (le_max_right _ _),
      fun n hn x hx y hy => (h.norm_sub_le n hn x hx y hy).trans
       (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))⟩
  have hLip : LipschitzWith ‖F‖₊ (angularCircle i j r s) := by
    rw [← hF]
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜:=ℝ) (F.contDiff.differentiable (by simp))
    intro x
    rw [← NNReal.coe_le_coe,coe_nnnorm,← norm_iteratedFDeriv_one]
    exact ((F.norm_le_iff ‖F‖₊).1 le_rfl).1 1 (by omega) x
  obtain ⟨K,hK,h⟩ := HolderJetBoundsOn.exists_comp_bound (E:=ℝ × ℝ) (F:=AngularAmbient i j)
    (G:=ℝ) m α D ‖F‖₊ hd
  refine ⟨2*K,by positivity,?_⟩
  intro v u hu
  have hh := h hjets hLip.lipschitzOnWith (mapsTo_univ _ _) (show 0≤2*‖v‖ by positivity)
    (HolderJetBoundsOn.ofBoundedHolder v hα)
  rw [← hu] at hh
  exact (HolderJetBoundsOn.norm_le_of_coe hh (by positivity)).trans_eq (by ring)

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
