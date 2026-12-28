-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.NonVacuity
public import TruthMines.Results.GL4BeyondEndoscopy.RealCartanShell4

/-! # Exact positive-center quotient as the determinant shell

The existing genuine determinant normalization element gives an equivariant
coordinate on the entire real group. Its calibrated shell has unit Haar mass,
so the trivial trace is an actual ambient integral on the determinant shell. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Topology Filter
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ

/-- Determinant of a positive scalar group element. -/
theorem scalarGL4_det4 (r : ℝˣ) : (scalarGL4Hom r).val.det = (r : ℝ)^4 := by
  change (Matrix.diagonal (fun _ : Fin 4 => (r : ℝ))).det = _
  rw [Matrix.det_diagonal,Fin.prod_univ_four]
  ring

/-- The exact determinant shell of the positive-center coordinate. -/
theorem detCenterFactor4_det (g : RealGL4) : (detCenterFactor4 g).val.val.det = |g.val.det| := by
  let ρ := (g.val.det^2 : ℝ)^((1 : ℝ)/8)
  change (Matrix.diagonal (fun _ : Fin 4 => ρ)).det = _
  rw [Matrix.det_diagonal,Fin.prod_univ_four,show ρ*ρ*ρ*ρ = ρ^4 by ring]
  dsimp only [ρ]
  rw [← Real.rpow_natCast,← Real.rpow_mul (sq_nonneg g.val.det)]
  norm_num
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]

/-- Measurable actual center normalization. -/
theorem measurable_detCenterFactor4 : Measurable detCenterFactor4 := by
  have hm : Measurable (fun g : RealGL4 => (detCenterFactor4 g).val.val) := by
    have he : (fun g : RealGL4 => (detCenterFactor4 g).val.val) = fun g =>
        Matrix.scalar (Fin 4) ((g.val.det^2 : ℝ)^((1 : ℝ)/8)) := rfl
    rw [he]
    apply (continuous_matrix fun i j => ?_).measurable
    by_cases hij : i = j
    · subst j
      simp only [Matrix.scalar_apply,Matrix.diagonal_apply_eq]
      exact ((realGL_chart 4).continuous.matrix_det.pow 2).rpow_const (p := (1 : ℝ)/8) (fun _ => Or.inr (by norm_num))
    · simpa [Matrix.scalar_apply,hij] using (continuous_const : Continuous (fun _ : RealGL4 => (0 : ℝ)))
  have hv : Measurable (fun g : RealGL4 => (detCenterFactor4 g).val) :=
    (realGL_chart 4).measurableEmbedding.measurable_comp_iff.mp hm
  exact hv.subtype_mk

/-- Equivariance of the genuine center factor follows from the existing
positive-scalar invariance of normalization. -/
theorem detCenterFactor4_mul (z : posCenterSubgroup4) (g : RealGL4) :
    detCenterFactor4 (z.val*g) = z*detCenterFactor4 g := by
  have hnorm : normedMat4 (z.val*g).val = normedMat4 g.val := by
    rcases z.2 with ⟨u,hu,hzu⟩
    rw [← hzu]
    have hmul : ((scalarGL4Hom u)*g).val = (u : ℝ) • g.val := by
      change Matrix.scalar (Fin 4) (u : ℝ) * g.val = _
      ext i j; simp [Matrix.scalar_apply]
    rw [hmul,normedMat4_pos_smul (show 0 < (u : ℝ) from hu)]
  have he : (detCenterFactor4 (z.val*g)).val⁻¹*(z.val*g) = (detCenterFactor4 g).val⁻¹*g := by
    apply Units.ext
    rw [detCenterFactor4_inv_mul_val,detCenterFactor4_inv_mul_val,hnorm]
  apply Subtype.ext
  change (detCenterFactor4 (z.val*g)).val = z.val*(detCenterFactor4 g).val
  calc
    _ = (detCenterFactor4 (z.val*g)).val*((detCenterFactor4 g).val⁻¹*g)*g⁻¹*(detCenterFactor4 g).val := by group
    _ = _ := by rw [← he]; group

private theorem center_comm4 (u v : posCenterSubgroup4) : u*v = v*u := by
  rcases u with ⟨_,a,_,rfl⟩
  rcases v with ⟨_,b,_,rfl⟩
  apply Subtype.ext
  simp only [Subgroup.coe_mul,← map_mul,mul_comm]

private def centerShell4 : Set posCenterSubgroup4 :=
  {z | z.val.val.det ∈ Icc (1 : ℝ) (Real.exp 1)}

private theorem isCompact_centerShell4 : IsCompact centerShell4 := by
  let R := Real.exp (1/4 : ℝ)
  have hR : 1 < R := by simpa only [Real.exp_zero,R] using (Real.exp_lt_exp.mpr (show (0:ℝ)<1/4 by norm_num))
  have hR4 : R^4 = Real.exp 1 := by
    dsimp only [R]
    rw [← Real.exp_nat_mul]
    norm_num
  let f (r : Icc (1 : ℝ) R) : posCenterSubgroup4 := by
    have hr : 0 < r.val := zero_lt_one.trans_le r.prop.1
    exact ⟨scalarGL4Hom (Units.mk0 r.val hr.ne'),⟨Units.mk0 r.val hr.ne',hr,rfl⟩⟩
  have hfval : Continuous (fun r : Icc (1 : ℝ) R => (f r).val.val) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun r : Icc (1 : ℝ) R => if i = j then (r : ℝ) else 0)
    by_cases hij : i = j
    · simpa [hij] using (continuous_subtype_val : Continuous (fun r : Icc (1 : ℝ) R => (r : ℝ)))
    · simpa [hij] using (continuous_const : Continuous (fun _ : Icc (1:ℝ) R => (0:ℝ)))
  have hf : Continuous f :=
    (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : posCenterSubgroup4 → RealGL4)).continuous_iff.mpr
      ((realGL_chart 4).isEmbedding.isInducing.continuous_iff.mpr hfval)
  have hEq : centerShell4 = Set.range f := by
    ext z
    constructor
    · rintro hz
      rcases z with ⟨_,u,hu,rfl⟩
      change (scalarGL4Hom u).val.det ∈ Icc 1 (Real.exp 1) at hz
      rw [scalarGL4_det4,← hR4] at hz
      have hl : 1 ≤ (u : ℝ) := (pow_le_pow_iff_left₀ zero_le_one (le_of_lt (show 0 < (u:ℝ) from hu))
        (by decide : (4:ℕ)≠0)).mp (by simpa using hz.1)
      have hr : (u : ℝ) ≤ R := (pow_le_pow_iff_left₀ (le_of_lt (show 0 < (u:ℝ) from hu)) (by positivity)
        (by decide : (4:ℕ)≠0)).mp hz.2
      refine ⟨⟨u,hl,hr⟩,?_⟩
      apply Subtype.ext
      apply Units.ext
      rfl
    · rintro ⟨r,rfl⟩
      change (scalarGL4Hom _).val.det ∈ Icc 1 (Real.exp 1)
      rw [scalarGL4_det4,← hR4]
      exact ⟨by simpa using pow_le_pow_left₀ zero_le_one r.prop.1 4,
        pow_le_pow_left₀ (by linarith [r.prop.1]) r.prop.2 4⟩
  rw [hEq]
  let : CompactSpace (Icc (1 : ℝ) R) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact isCompact_range hf

private theorem centerShell4_interior_nonempty : (interior centerShell4).Nonempty := by
  let R := Real.exp (1/8 : ℝ)
  let z : posCenterSubgroup4 := ⟨scalarGL4Hom (Units.mk0 R (Real.exp_ne_zero _)),
    ⟨_,Real.exp_pos _,rfl⟩⟩
  let U : Set posCenterSubgroup4 := {z | z.val.val.det ∈ Ioo (1:ℝ) (Real.exp 1)}
  have hU : IsOpen U := isOpen_Ioo.preimage
    (((realGL_chart 4).continuous.comp continuous_subtype_val).matrix_det)
  have hsub : U ⊆ centerShell4 := fun g hg => ⟨hg.1.le,hg.2.le⟩
  refine ⟨z,interior_mono hsub ?_⟩
  rw [hU.interior_eq]
  change (scalarGL4Hom _).val.det ∈ Ioo 1 (Real.exp 1)
  rw [scalarGL4_det4]
  have hr : R^4 = Real.exp (1/2 : ℝ) := by
    dsimp only [R]
    rw [← Real.exp_nat_mul]
    norm_num
  change R^4 ∈ Ioo 1 (Real.exp 1)
  rw [hr]
  refine ⟨?_,Real.exp_lt_exp.mpr (by norm_num)⟩
  simpa only [Real.exp_zero] using (Real.exp_lt_exp.mpr (show (0:ℝ)<1/2 by norm_num))

/-- The frozen positive-center quotient measure is exactly the pushforward
of the actual determinant shell in the native Haar measure. -/
theorem archCenterQuotientMeasure4_eq_detShell :
    archCenterQuotientMeasure4 = ((realGLWeighted 4).restrict
      {g | |g.val.det| ∈ Icc (1 : ℝ) (Real.exp 1)}).map (inverseCoset posCenterSubgroup4) := by
  have h := realQuotientMeasureAbelian4_eq_equivariantShell4 posCenterSubgroup4
    posCenterSubgroup4_isClosed center_comm4 centerShell4 isCompact_centerShell4
    centerShell4_interior_nonempty 1 zero_lt_one Set.univ MeasurableSet.univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) (fun _ _ => by simp)
    detCenterFactor4 measurable_detCenterFactor4 (fun u g _ => detCenterFactor4_mul u g)
  change archCenterQuotientMeasure4 = _ at h
  simp only [ENNReal.ofReal_one,inv_one,one_smul] at h
  have hset : detCenterFactor4 ⁻¹' centerShell4 = {g : RealGL4 | |g.val.det| ∈ Icc 1 (Real.exp 1)} := by
    ext g
    change (detCenterFactor4 g).val.val.det ∈ Icc 1 (Real.exp 1) ↔ |g.val.det| ∈ Icc 1 (Real.exp 1)
    rw [detCenterFactor4_det]
  rw [h,hset]

/-- The ordinary Bochner expression for the genuine trivial trace on the
full determinant shell (with its exact unit center normalization). -/
theorem archTrivialTrace4_eq_detShell (f : RealGL4 → ℂ) (hf : IsAdmissibleArchTest4 f) :
    archTrivialTrace4 f = ∫ g in {g : RealGL4 | |g.val.det| ∈ Icc 1 (Real.exp 1)}, f g ∂realGLWeighted 4 := by
  rw [archTrivialTrace4,dite_eq_left hf.center_inv,archCenterQuotientMeasure4_eq_detShell]
  rcases hf.smooth_ext with ⟨F,hF,hfg⟩
  have hcont : Continuous f := by
    rw [show f = F ∘ (fun g : RealGL4 => g.val) from funext hfg]
    exact hF.continuousOn.comp_continuous (realGL_chart 4).continuous (fun g => g.det_ne_zero)
  have hdesc : Measurable (descend posCenterSubgroup4 f hf.center_inv) :=
    measurable_descend _ hcont.measurable _
  rw [integral_map (measurable_inverseCoset posCenterSubgroup4).aemeasurable hdesc.aestronglyMeasurable]
  simp_rw [descend_inverseCoset]

end TruthMines.Results.GL4BeyondEndoscopy
