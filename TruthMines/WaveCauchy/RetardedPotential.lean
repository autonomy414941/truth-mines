import TruthMines.WaveCauchy.ConeIntegral

/-!
# The retarded potential in three space dimensions

`ret g (t, x) = ∫ σ in 0..t, (t - σ) ⨍ g (σ, x + (t - σ) e)`, the average being over rotated unit
vectors `e`. If `g` is continuous and has jointly continuous spatial derivatives up to order two,
then `ret g` is `C²` on space-time, vanishes with its time derivative at `t = 0`, and solves
`u_tt - Δu = g`. No differentiability of `g` in time is needed.
-/

open MeasureTheory Set Filter TruthMines.Core.OrthogonalHaar TruthMines.WaveComparison
open scoped Topology Laplacian

namespace TruthMines.WaveCauchy

/-- Shortcut instance: the search for it fails for bilinear forms on `ℝ × E3`. -/
noncomputable local instance instNormedBilin :
    NormedAddCommGroup (ℝ × E3 →L[ℝ] ℝ × E3 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup

/-- Shortcut instance: the search for it fails for bilinear forms on `ℝ × E3`. -/
noncomputable local instance instNormedSpaceBilin :
    NormedSpace ℝ (ℝ × E3 →L[ℝ] ℝ × E3 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- `g` is continuous on space-time and `g'`, `g''` are its first two spatial derivatives, both
jointly continuous. -/
structure SpatialC2 (g : ℝ × E3 → ℝ) (g' : ℝ × E3 → E3 →L[ℝ] ℝ)
    (g'' : ℝ × E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) : Prop where
  cont : Continuous g
  cont' : Continuous g'
  cont'' : Continuous g''
  hasFDerivAt : ∀ σ y, HasFDerivAt (fun x => g (σ, x)) (g' (σ, y)) y
  hasFDerivAt' : ∀ σ y, HasFDerivAt (fun x => g' (σ, x)) (g'' (σ, y)) y

theorem SpatialC2.contDiff {g : ℝ × E3 → ℝ} {g' : ℝ × E3 → E3 →L[ℝ] ℝ}
    {g'' : ℝ × E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} (h : SpatialC2 g g' g'') (σ : ℝ) :
    ContDiff ℝ 2 (fun x => g (σ, x)) := by
  have hc : Continuous (fun x : E3 => ((σ, x) : ℝ × E3)) := by fun_prop
  have h1 : ContDiff ℝ 1 (fun x => g' (σ, x)) :=
    contDiff_one_iff_hasFDerivAt.2 ⟨fun x => g'' (σ, x), h.cont''.comp hc, h.hasFDerivAt' σ⟩
  exact contDiff_succ_iff_hasFDerivAt.2 ⟨fun x => g' (σ, x), h1, h.hasFDerivAt σ⟩

/-- The point `x + r e`. -/
noncomputable def pt (z : ℝ × E3) (e : Orth 3) : E3 := z.2 + z.1 • frame e 0

/-- `pt` as a linear map of `(r, x)`. -/
noncomputable def ptL (e : Orth 3) : ℝ × E3 →L[ℝ] E3 :=
  ContinuousLinearMap.snd ℝ ℝ E3 + (ContinuousLinearMap.fst ℝ ℝ E3).smulRight (frame e 0)

theorem ptL_apply (e : Orth 3) (z : ℝ × E3) : ptL e z = pt z e := rfl

theorem hasFDerivAt_pt (z : ℝ × E3) (e : Orth 3) : HasFDerivAt (fun w => pt w e) (ptL e) z :=
  (ptL e).hasFDerivAt

theorem continuous_pt : Continuous (fun q : (ℝ × E3) × Orth 3 => pt q.1 q.2) :=
  (continuous_snd.comp continuous_fst).add
    ((continuous_fst.comp continuous_fst).smul ((continuous_frame 0).comp continuous_snd))

section Kernel

variable (g : ℝ × E3 → ℝ) (g' : ℝ × E3 → E3 →L[ℝ] ℝ) (g'' : ℝ × E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ)

/-- The integrand `r g (σ, x + r e)`. -/
noncomputable def ker₀ (σ : ℝ) (z : ℝ × E3) (e : Orth 3) : ℝ := z.1 * g (σ, pt z e)

/-- The derivative of `ker₀` in `(r, x)`. -/
noncomputable def ker₁ (σ : ℝ) (z : ℝ × E3) (e : Orth 3) : ℝ × E3 →L[ℝ] ℝ :=
  z.1 • (g' (σ, pt z e)).comp (ptL e) + g (σ, pt z e) • ContinuousLinearMap.fst ℝ ℝ E3

/-- The derivative of `ker₁` in `(r, x)`. -/
noncomputable def ker₂ (σ : ℝ) (z : ℝ × E3) (e : Orth 3) : ℝ × E3 →L[ℝ] ℝ × E3 →L[ℝ] ℝ :=
  z.1 • ((ContinuousLinearMap.compL ℝ (ℝ × E3) E3 ℝ).flip (ptL e)).comp
      ((g'' (σ, pt z e)).comp (ptL e))
    + (ContinuousLinearMap.fst ℝ ℝ E3).smulRight ((g' (σ, pt z e)).comp (ptL e))
    + ((g' (σ, pt z e)).comp (ptL e)).smulRight (ContinuousLinearMap.fst ℝ ℝ E3)

/-- The kernel of the retarded potential: `r` times the spherical mean of radius `r`. -/
noncomputable def retKer₀ (σ : ℝ) (z : ℝ × E3) : ℝ := ∫ e, ker₀ g σ z e ∂(orthHaar 3)

/-- The derivative of `retKer₀` in `(r, x)`. -/
noncomputable def retKer₁ (σ : ℝ) (z : ℝ × E3) : ℝ × E3 →L[ℝ] ℝ :=
  ∫ e, ker₁ g g' σ z e ∂(orthHaar 3)

/-- The derivative of `retKer₁` in `(r, x)`. -/
noncomputable def retKer₂ (σ : ℝ) (z : ℝ × E3) : ℝ × E3 →L[ℝ] ℝ × E3 →L[ℝ] ℝ :=
  ∫ e, ker₂ g' g'' σ z e ∂(orthHaar 3)

/-- The retarded potential of `g`. -/
noncomputable def ret : ℝ × E3 → ℝ := coneInt (retKer₀ g)

end Kernel

section Regularity

variable {g : ℝ × E3 → ℝ} {g' : ℝ × E3 → E3 →L[ℝ] ℝ} {g'' : ℝ × E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ}

/-- The map `(σ, z, e) ↦ (σ, x + r e)`. -/
theorem continuous_arg :
    Continuous (fun q : (ℝ × (ℝ × E3)) × Orth 3 => (q.1.1, pt q.1.2 q.2)) :=
  (continuous_fst.comp continuous_fst).prodMk
    (continuous_pt.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

theorem continuous_ptL_apply (y : ℝ × E3) :
    Continuous (fun q : (ℝ × (ℝ × E3)) × Orth 3 => ptL q.2 y) :=
  continuous_const.add (((continuous_frame 0).comp continuous_snd).const_smul y.1)

theorem continuous_ker₀ (hg : Continuous g) :
    Continuous (Function.uncurry fun (q : ℝ × (ℝ × E3)) (e : Orth 3) => ker₀ g q.1 q.2 e) :=
  (continuous_fst.comp (continuous_snd.comp continuous_fst)).mul (hg.comp continuous_arg)

theorem continuous_ker₁ (h : SpatialC2 g g' g'') :
    Continuous (Function.uncurry fun (q : ℝ × (ℝ × E3)) (e : Orth 3) => ker₁ g g' q.1 q.2 e) := by
  refine continuous_clm_apply.2 fun y => ?_
  have hr : Continuous (fun q : (ℝ × (ℝ × E3)) × Orth 3 => q.1.2.1) := by fun_prop
  exact (hr.mul ((h.cont'.comp continuous_arg).clm_apply (continuous_ptL_apply y))).add
    ((h.cont.comp continuous_arg).mul continuous_const)

theorem continuous_ker₂ (h : SpatialC2 g g' g'') :
    Continuous (Function.uncurry fun (q : ℝ × (ℝ × E3)) (e : Orth 3) => ker₂ g' g'' q.1 q.2 e) := by
  refine continuous_clm_apply.2 fun y => continuous_clm_apply.2 fun w => ?_
  have hr : Continuous (fun q : (ℝ × (ℝ × E3)) × Orth 3 => q.1.2.1) := by fun_prop
  have h1 := h.cont'.comp continuous_arg
  have h2 := h.cont''.comp continuous_arg
  exact ((hr.mul ((h2.clm_apply (continuous_ptL_apply y)).clm_apply (continuous_ptL_apply w))).add
    (continuous_const.mul (h1.clm_apply (continuous_ptL_apply w)))).add
      ((h1.clm_apply (continuous_ptL_apply y)).mul continuous_const)

theorem hasFDerivAt_pt_comp (h : SpatialC2 g g' g'') (σ : ℝ) (z : ℝ × E3) (e : Orth 3) :
    HasFDerivAt (fun w => g (σ, pt w e)) ((g' (σ, pt z e)).comp (ptL e)) z :=
  HasFDerivAt.comp (g := fun x => g (σ, x)) (f := fun w => pt w e) z (h.hasFDerivAt σ (pt z e))
    (hasFDerivAt_pt z e)

theorem hasFDerivAt_pt_comp' (h : SpatialC2 g g' g'') (σ : ℝ) (z : ℝ × E3) (e : Orth 3) :
    HasFDerivAt (fun w => g' (σ, pt w e)) ((g'' (σ, pt z e)).comp (ptL e)) z :=
  HasFDerivAt.comp (g := fun x => g' (σ, x)) (f := fun w => pt w e) z (h.hasFDerivAt' σ (pt z e))
    (hasFDerivAt_pt z e)

theorem hasFDerivAt_ker₀ (h : SpatialC2 g g' g'') (σ : ℝ) (z : ℝ × E3) (e : Orth 3) :
    HasFDerivAt (fun w => ker₀ g σ w e) (ker₁ g g' σ z e) z :=
  hasFDerivAt_fst.mul (hasFDerivAt_pt_comp h σ z e)

theorem hasFDerivAt_ker₁ (h : SpatialC2 g g' g'') (σ : ℝ) (z : ℝ × E3) (e : Orth 3) :
    HasFDerivAt (fun w => ker₁ g g' σ w e) (ker₂ g' g'' σ z e) z := by
  have h1 := hasFDerivAt_pt_comp h σ z e
  have h2 := hasFDerivAt_pt_comp' h σ z e
  have h3 : HasFDerivAt (fun w => (g' (σ, pt w e)).comp (ptL e))
      (((ContinuousLinearMap.compL ℝ (ℝ × E3) E3 ℝ).flip (ptL e)).comp
        ((g'' (σ, pt z e)).comp (ptL e))) z :=
    ((ContinuousLinearMap.compL ℝ (ℝ × E3) E3 ℝ).flip (ptL e)).hasFDerivAt.comp z h2
  exact (hasFDerivAt_fst.smul h3).add (h1.smul_const (ContinuousLinearMap.fst ℝ ℝ E3))

/-- Fixing the time variable in a jointly continuous kernel. -/
theorem continuous_fix {G : Type*} [TopologicalSpace G] {m : ℝ → ℝ × E3 → Orth 3 → G}
    (hm : Continuous (Function.uncurry fun (q : ℝ × (ℝ × E3)) (e : Orth 3) => m q.1 q.2 e))
    (σ : ℝ) : Continuous (Function.uncurry (m σ)) :=
  hm.comp (f := fun q : (ℝ × E3) × Orth 3 => ((σ, q.1), q.2)) (by fun_prop)

theorem continuous_retKer₀ (hg : Continuous g) : Continuous (Function.uncurry (retKer₀ g)) :=
  continuous_integral_orth (continuous_ker₀ hg)

theorem continuous_retKer₁ (h : SpatialC2 g g' g'') :
    Continuous (Function.uncurry (retKer₁ g g')) :=
  continuous_integral_orth (continuous_ker₁ h)

theorem continuous_retKer₂ (h : SpatialC2 g g' g'') :
    Continuous (Function.uncurry (retKer₂ g' g'')) :=
  continuous_integral_orth (continuous_ker₂ h)

theorem hasFDerivAt_retKer₀ (h : SpatialC2 g g' g'') (σ : ℝ) (z : ℝ × E3) :
    HasFDerivAt (retKer₀ g σ) (retKer₁ g g' σ z) z :=
  hasFDerivAt_integral_orth (continuous_fix (continuous_ker₀ h.cont) σ)
    (continuous_fix (continuous_ker₁ h) σ) (hasFDerivAt_ker₀ h σ) z

theorem hasFDerivAt_retKer₁ (h : SpatialC2 g g' g'') (σ : ℝ) (z : ℝ × E3) :
    HasFDerivAt (retKer₁ g g' σ) (retKer₂ g' g'' σ z) z :=
  hasFDerivAt_integral_orth (continuous_fix (continuous_ker₁ h) σ)
    (continuous_fix (continuous_ker₂ h) σ) (hasFDerivAt_ker₁ h σ) z

theorem continuous_ret (hg : Continuous g) : Continuous (ret g) :=
  continuous_coneInt (continuous_retKer₀ hg)

/-- The first derivative of the retarded potential. -/
theorem hasFDerivAt_ret (h : SpatialC2 g g' g'') (z : ℝ × E3) :
    HasFDerivAt (ret g) (coneInt (retKer₁ g g') z) z := by
  have h0 : retKer₀ g z.1 (0, z.2) = 0 := by simp [retKer₀, ker₀]
  refine (hasFDerivAt_coneInt (continuous_retKer₀ h.cont) (continuous_retKer₁ h)
    (hasFDerivAt_retKer₀ h) z).congr_fderiv ?_
  rw [h0]
  ext <;> simp

/-- The second derivative of the retarded potential. -/
noncomputable def retHess (g : ℝ × E3 → ℝ) (g' : ℝ × E3 → E3 →L[ℝ] ℝ)
    (g'' : ℝ × E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (z : ℝ × E3) : ℝ × E3 →L[ℝ] ℝ × E3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ E3).smulRight (retKer₁ g g' z.1 (0, z.2))
    + coneInt (retKer₂ g' g'') z

theorem hasFDerivAt_ret' (h : SpatialC2 g g' g'') (z : ℝ × E3) :
    HasFDerivAt (coneInt (retKer₁ g g')) (retHess g g' g'' z) z :=
  hasFDerivAt_coneInt (continuous_retKer₁ h) (continuous_retKer₂ h) (hasFDerivAt_retKer₁ h) z

theorem continuous_retHess (h : SpatialC2 g g' g'') : Continuous (retHess g g' g'') := by
  have h1 : Continuous (fun z : ℝ × E3 => retKer₁ g g' z.1 (0, z.2)) :=
    (continuous_retKer₁ h).comp (f := fun z : ℝ × E3 => (z.1, ((0 : ℝ), z.2))) (by fun_prop)
  refine Continuous.add (continuous_clm_apply.2 fun y => ?_)
    (continuous_coneInt (continuous_retKer₂ h))
  exact h1.const_smul y.1

/-- **The retarded potential is `C²` on space-time.** -/
theorem contDiff_ret (h : SpatialC2 g g' g'') : ContDiff ℝ 2 (ret g) := by
  have h1 : ContDiff ℝ 1 (coneInt (retKer₁ g g')) :=
    contDiff_one_iff_hasFDerivAt.2 ⟨_, continuous_retHess h, hasFDerivAt_ret' h⟩
  exact contDiff_succ_iff_hasFDerivAt.2 ⟨_, h1, hasFDerivAt_ret h⟩

/-- The wave operator as a linear functional of the space-time Hessian. -/
noncomputable def boxL : (ℝ × E3 →L[ℝ] ℝ × E3 →L[ℝ] ℝ) →L[ℝ] ℝ :=
  let ev : ℝ × E3 → (ℝ × E3 →L[ℝ] ℝ × E3 →L[ℝ] ℝ) →L[ℝ] ℝ := fun v =>
    (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (ℝ × E3 →L[ℝ] ℝ) v)
  ev (1, 0) - (ev (0, frame 1 0) + ev (0, frame 1 1) + ev (0, frame 1 2))

theorem boxL_apply (B : ℝ × E3 →L[ℝ] ℝ × E3 →L[ℝ] ℝ) :
    boxL B = B (1, 0) (1, 0) - (B (0, frame 1 0) (0, frame 1 0) + B (0, frame 1 1) (0, frame 1 1)
      + B (0, frame 1 2) (0, frame 1 2)) := rfl

/-- `r` times the spherical mean of radius `r` of a `C²` function solves the wave equation in
`(r, x)`. -/
theorem boxL_retKer₂ (h : SpatialC2 g g' g'') (σ : ℝ) (z : ℝ × E3) :
    boxL (retKer₂ g' g'' σ z) = 0 := by
  have hint : Integrable (ker₂ g' g'' σ z) (orthHaar 3) :=
    ((continuous_fix (continuous_ker₂ h) σ).uncurry_left z).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hH := h.contDiff σ
  have hd : fderiv ℝ (fun x => g (σ, x)) = fun y => g' (σ, y) :=
    funext fun y => (h.hasFDerivAt σ y).fderiv
  have hd' : fderiv ℝ (fun y => g' (σ, y)) = fun y => g'' (σ, y) :=
    funext fun y => (h.hasFDerivAt' σ y).fderiv
  have key := integral_radial_eq_integral_laplacian hH z.2 z.1
  have hlap : ∀ y, Δ (fun x => g (σ, x)) y = g'' (σ, y) (frame 1 0) (frame 1 0)
      + g'' (σ, y) (frame 1 1) (frame 1 1) + g'' (σ, y) (frame 1 2) (frame 1 2) := by
    intro y
    rw [laplacian_eq_frame _ y 1, hd, hd']
  simp only [hd, hd', hlap] at key
  have hc : Continuous (fun e : Orth 3 => ((σ, z.2 + z.1 • frame e 0) : ℝ × E3)) :=
    continuous_const.prodMk (continuous_const.add ((continuous_frame 0).const_smul z.1))
  have c1 : Continuous (fun e : Orth 3 => g' (σ, z.2 + z.1 • frame e 0) (frame e 0)) :=
    (h.cont'.comp hc).clm_apply (continuous_frame 0)
  have c2 : Continuous (fun e : Orth 3 =>
      g'' (σ, z.2 + z.1 • frame e 0) (frame e 0) (frame e 0)) :=
    ((h.cont''.comp hc).clm_apply (continuous_frame 0)).clm_apply (continuous_frame 0)
  have c3 : ∀ v : E3, Continuous (fun e : Orth 3 => g'' (σ, z.2 + z.1 • frame e 0) v v) := fun v =>
    ((h.cont''.comp hc).clm_apply continuous_const).clm_apply continuous_const
  have i1 : Integrable (fun e : Orth 3 => 2 * g' (σ, z.2 + z.1 • frame e 0) (frame e 0)
      + z.1 * g'' (σ, z.2 + z.1 • frame e 0) (frame e 0) (frame e 0)) (orthHaar 3) :=
    integrable_of_continuous ((c1.const_mul 2).add (c2.const_mul z.1))
  have i2 : Integrable (fun e : Orth 3 =>
      z.1 * (g'' (σ, z.2 + z.1 • frame e 0) (frame 1 0) (frame 1 0)
        + g'' (σ, z.2 + z.1 • frame e 0) (frame 1 1) (frame 1 1)
        + g'' (σ, z.2 + z.1 • frame e 0) (frame 1 2) (frame 1 2))) (orthHaar 3) :=
    integrable_of_continuous
      ((((c3 (frame 1 0)).add (c3 (frame 1 1))).add (c3 (frame 1 2))).const_mul z.1)
  rw [retKer₂, ← boxL.integral_comp_comm hint]
  rw [← sub_eq_zero, ← integral_sub i1 i2] at key
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun e => ?_)) key
  simp only [boxL_apply, ker₂, ptL_apply, pt, smul_apply, zero_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', smul_eq_mul, zero_smul, one_smul, zero_add, add_zero, mul_zero,
    mul_one, map_add]
  ring

/-- **The retarded potential solves the inhomogeneous wave equation.** -/
theorem waveOp_ret (h : SpatialC2 g g' g'') (t : ℝ) (x : E3) :
    waveOp (fun s y => ret g (s, y)) t x = g (t, x) := by
  have hU : ∀ z ∈ (univ : Set ℝ) ×ˢ (univ : Set E3),
      HasFDerivAt (fun z : ℝ × E3 => ret g (z.1, z.2)) (coneInt (retKer₁ g g') z) z :=
    fun z _ => hasFDerivAt_ret h z
  have hD : ∀ z ∈ (univ : Set ℝ) ×ˢ (univ : Set E3),
      HasFDerivAt (coneInt (retKer₁ g g')) (retHess g g' g'' z) z :=
    fun z _ => hasFDerivAt_ret' h z
  have hbox : waveOp (fun s y => ret g (s, y)) t x = boxL (retHess g g' g'' (t, x)) := by
    rw [waveOp, iteratedDeriv_two_slice (u := fun s y => ret g (s, y)) isOpen_univ hU hD
      (mem_univ t) x, laplacian_eq_frame _ x 1,
      fderiv_fderiv_slice (u := fun s y => ret g (s, y)) hU hD (mem_univ t),
      fderiv_fderiv_slice (u := fun s y => ret g (s, y)) hU hD (mem_univ t),
      fderiv_fderiv_slice (u := fun s y => ret g (s, y)) hU hD (mem_univ t), boxL_apply]
  have h0 : retKer₁ g g' t (0, x) = g (t, x) • ContinuousLinearMap.fst ℝ ℝ E3 := by
    simp [retKer₁, ker₁, pt]
  have hint : IntervalIntegrable (fun σ => retKer₂ g' g'' σ (t - σ, x)) volume 0 t :=
    ((continuous_shift (continuous_retKer₂ h)).uncurry_left (t, x)).intervalIntegrable _ _
  have h1 : boxL (coneInt (retKer₂ g' g'') (t, x)) = 0 := by
    rw [coneInt, ← boxL.intervalIntegral_comp_comm hint]
    simp only [boxL_retKer₂ h, intervalIntegral.integral_zero]
  rw [hbox, retHess, map_add, h1, h0, boxL_apply]
  simp

theorem ret_zero (g : ℝ × E3 → ℝ) (x : E3) : ret g (0, x) = 0 := coneInt_zero _ x

theorem hasDerivAt_ret_zero (h : SpatialC2 g g' g'') (x : E3) :
    HasDerivAt (fun t => ret g (t, x)) 0 0 := by
  have h1 := hasFDerivAt_ret h (0, x)
  rw [coneInt_zero] at h1
  have h2 : HasDerivAt (fun t : ℝ => (t, x)) ((1 : ℝ), (0 : E3)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
  exact HasFDerivAt.comp_hasDerivAt (l := ret g) (f := fun t : ℝ => (t, x)) 0 h1 h2

end Regularity

end TruthMines.WaveCauchy
