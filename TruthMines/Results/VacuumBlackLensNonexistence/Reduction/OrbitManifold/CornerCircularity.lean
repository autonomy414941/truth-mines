module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.BochnerCharts
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.CircularEnd
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.Interfaces
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circularized Axis-Corner Bochner Charts (`CornerCircularity.lean`)

Upgrades any raw `U(1)²`-equivariant axis-axis corner chart `C : RawAxisCornerChart S q₀ vL vR`
(from `BochnerCharts.lean`) into a circularized `AxisCornerBochnerChart S (S.sliceMarking.map q₀) vL vR`
(from `Reduction/Interfaces.lean`), satisfying the `t`-`φ`-`p`-`q₀` block-diagonal orthogonality
condition `map_circular` on the positive quadrant `p ≥ 0, q₀ ≥ 0`.

Also provides the algebraic reparameterizations `AxisCornerBochnerChart.swap`, `.negLeft`, and
`.negRight` used by `BoundaryAndRods.lean` to align corner rod orientations along the ordered rod
chains.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Bundle Filter Matrix MeasureTheory Set Topology TruthMines.Results.WeylBlackLens
open scoped ContDiff Manifold

noncomputable section

/-! ## Section 1: Open-Interval Parametric Integral Smoothness & Ball-Domain `divP2` / `divQ2` -/

/-- Open spatial cylinder `ballDomain R = {x : Coord5 | spatialRadius x < R}`. -/
def ballDomain (R : ℝ) : Set Coord5 := {x : Coord5 | spatialRadius x < R}

theorem isOpen_ballDomain (R : ℝ) : IsOpen (ballDomain R) :=
  isOpen_lt continuous_spatialRadius continuous_const

theorem ballDomain_subset_ballDomain {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    ballDomain R₁ ⊆ ballDomain R₂ := fun _ hx => lt_of_lt_of_le hx h

theorem mem_ballDomain_zero {R : ℝ} (hR : 0 < R) : (0 : Coord5) ∈ ballDomain R := by
  show spatialRadius (0 : Coord5) < R
  simpa [spatialRadius] using hR

theorem mem_ballDomain_timeShift5 {R : ℝ} (s : ℝ) {x : Coord5} (hx : x ∈ ballDomain R) :
    timeShift5 s x ∈ ballDomain R := by
  show spatialRadius (timeShift5 s x) < R; rw [spatialRadius_timeShift5]; exact hx

theorem mem_ballDomain_axialRot5 {R : ℝ} (θ₁ θ₂ : ℝ) {x : Coord5} (hx : x ∈ ballDomain R) :
    axialRot5 θ₁ θ₂ x ∈ ballDomain R := by
  show spatialRadius (axialRot5 θ₁ θ₂ x) < R; rw [spatialRadius_axialRot5]; exact hx

theorem mem_ballDomain_swapPlanes {R : ℝ} {x : Coord5} (hx : x ∈ ballDomain R) :
    swapPlanes x ∈ ballDomain R := by
  show spatialRadius (swapPlanes x) < R; rw [spatialRadius_swapPlanes]; exact hx

theorem mem_ballDomain_scaleP {R : ℝ} {t : ℝ} (ht : |t| ≤ 1) {x : Coord5}
    (hx : x ∈ ballDomain R) : scaleP t x ∈ ballDomain R := by
  show spatialRadius (scaleP t x) < R
  refine lt_of_le_of_lt ?_ hx
  unfold spatialRadius
  apply Real.sqrt_le_sqrt
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  simp only [scaleP, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]

theorem mem_ballDomain_scaleSpatial {R : ℝ} {t : ℝ} (ht : |t| ≤ 1) {x : Coord5}
    (hx : x ∈ ballDomain R) : scaleSpatial t x ∈ ballDomain R := by
  show spatialRadius (scaleSpatial t x) < R
  refine lt_of_le_of_lt ?_ hx
  unfold spatialRadius
  apply Real.sqrt_le_sqrt
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  simp only [scaleSpatial, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4)]

theorem timeShift5_apply (s : ℝ) (x : Coord5) (k : Fin 5) :
    timeShift5 s x k = x k + if k = 0 then s else 0 := by
  simp [timeShift5, Pi.single_apply]

private theorem hasFDerivAt_eq_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f₁' f₂' : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f f₁' x) (heq : f₁' = f₂') : HasFDerivAt f f₂' x :=
  heq ▸ h

/-- Open-domain variant of parametric `[0, 1]`-integral smoothness: if `F` is `C^∞` on `U ×ˢ V`
where `U` is open, `V` is open, and `[0, 1] ⊆ V`, then `x ↦ ∫ t in 0..1, F x t` is `C^∞` on `U`
and differentiates under the integral sign. -/
theorem intervalIntegral_contDiffOn_open
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set H} (hU : IsOpen U) {V : Set ℝ} (hV : IsOpen V) (hIcc : Set.Icc (0 : ℝ) 1 ⊆ V)
    {F : H → ℝ → E} (hF : ContDiffOn ℝ ∞ (fun p : H × ℝ => F p.1 p.2) (U ×ˢ V)) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, F x t) U ∧
    ∀ x ∈ U, HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, F y t)
      (∫ t in (0 : ℝ)..1, fderiv ℝ (fun y => F y t) x) x := by
  have hfirst : ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
      {G : H → ℝ → E'},
      ContDiffOn ℝ ∞ (fun p : H × ℝ => G p.1 p.2) (U ×ˢ V) →
      ContDiffOn ℝ ∞ (fun p : H × ℝ => fderiv ℝ (fun y => G y p.2) p.1) (U ×ˢ V) ∧
      ∀ x ∈ U, HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, G y t)
        (∫ t in (0 : ℝ)..1, fderiv ℝ (fun y => G y t) x) x := by
    intro E' _ _ _ G hG
    let G' : H → ℝ → (H →L[ℝ] E') := fun x t => fderiv ℝ (fun y => G y t) x
    have hG'_sm : ContDiffOn ℝ ∞ (fun p : H × ℝ => G' p.1 p.2) (U ×ˢ V) := by
      let incl : H →L[ℝ] (H × ℝ) := ContinuousLinearMap.inl ℝ H ℝ
      let post : ((H × ℝ) →L[ℝ] E') →L[ℝ] (H →L[ℝ] E') :=
        (ContinuousLinearMap.compL ℝ H (H × ℝ) E').flip incl
      have hfd_sm : ContDiffOn ℝ ∞ (fderiv ℝ (fun p : H × ℝ => G p.1 p.2)) (U ×ˢ V) :=
        hG.fderiv_of_isOpen (hU.prod hV) (m := ∞) (by simp)
      have heq : Set.EqOn (fun p : H × ℝ => G' p.1 p.2)
          (post ∘ fderiv ℝ (fun p : H × ℝ => G p.1 p.2)) (U ×ˢ V) := fun p hp => by
        have hd : DifferentiableAt ℝ (fun q : H × ℝ => G q.1 q.2) p :=
          (hG.contDiffAt ((hU.prod hV).mem_nhds hp)).differentiableAt (by simp)
        have h1 : HasFDerivAt (fun y : H => (y, p.2)) incl p.1 :=
          (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
        exact (hd.hasFDerivAt.comp p.1 h1).fderiv
      exact (post.contDiff.comp_contDiffOn hfd_sm).congr heq
    refine ⟨hG'_sm, fun x hx => ?_⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU x hx
    let B : Set H := Metric.closedBall x (δ / 2)
    have hB_sub : B ⊆ U := fun y hy => hδ_sub (Metric.closedBall_subset_ball (by linarith) hy)
    have hK_comp : IsCompact (B ×ˢ Set.Icc (0 : ℝ) 1) :=
      (isCompact_closedBall x (δ / 2)).prod isCompact_Icc
    have hG'_cont : ContinuousOn (fun p : H × ℝ => G' p.1 p.2) (B ×ˢ Set.Icc (0 : ℝ) 1) :=
      hG'_sm.continuousOn.mono (Set.prod_mono hB_sub hIcc)
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hG'_cont
    have hG_cont : ContinuousOn (fun p : H × ℝ => G p.1 p.2) (B ×ˢ Set.Icc (0 : ℝ) 1) :=
      hG.continuousOn.mono (Set.prod_mono hB_sub hIcc)
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (H := H) (E := E') (F := G) (F' := G')
      (s := B) (bound := fun _ : ℝ => max M 0)
      (Metric.closedBall_mem_nhds x (half_pos hδ_pos)) ?_ ?_ ?_ ?_
      (intervalIntegrable_const (μ := volume)) ?_
    · filter_upwards [Metric.closedBall_mem_nhds x (half_pos hδ_pos)] with y hy
      have hc : ContinuousOn (fun t => G y t) (Set.Icc 0 1) :=
        hG_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hy, ht⟩)
      rw [Set.uIoc_of_le zero_le_one]
      exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · have hc : ContinuousOn (fun t => G x t) (Set.Icc 0 1) :=
        hG_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun t ht => ⟨Metric.mem_closedBall_self (half_pos hδ_pos).le, ht⟩)
      exact hc.intervalIntegrable_of_Icc zero_le_one
    · have hc : ContinuousOn (fun t => G' x t) (Set.Icc 0 1) :=
        hG'_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun t ht => ⟨Metric.mem_closedBall_self (half_pos hδ_pos).le, ht⟩)
      rw [Set.uIoc_of_le zero_le_one]
      exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · refine Filter.Eventually.of_forall fun t ht => fun y hy => ?_
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
      exact (hM (y, t) ⟨hy, ht'⟩).trans (le_max_left _ _)
    · refine Filter.Eventually.of_forall fun t ht => fun y hy => ?_
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
      have hd : DifferentiableAt ℝ (fun q : H × ℝ => G q.1 q.2) (y, t) :=
        (hG.contDiffAt ((hU.prod hV).mem_nhds ⟨hB_sub hy, hIcc ht'⟩)).differentiableAt (by simp)
      have h1 : DifferentiableAt ℝ (fun z : H => (z, t)) y :=
        differentiableAt_id.prodMk (differentiableAt_const t)
      exact (hd.comp y h1).hasFDerivAt
  have hind : ∀ (k : ℕ) {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
      {G : H → ℝ → E'},
      ContDiffOn ℝ ∞ (fun p : H × ℝ => G p.1 p.2) (U ×ˢ V) →
      ContDiffOn ℝ k (fun x => ∫ t in (0 : ℝ)..1, G x t) U := by
    intro k
    induction k with
    | zero =>
      intro E' _ _ _ G hG
      exact contDiffOn_zero.mpr fun x hx => ((hfirst hG).2 x hx).continuousAt.continuousWithinAt
    | succ k ih =>
      intro E' _ _ _ G hG
      obtain ⟨hG'_sm, hfd_at⟩ := hfirst hG
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast]
      rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
      exact ⟨fun x hx => (hfd_at x hx).differentiableAt.differentiableWithinAt,
        fun h => by simp at h, (ih hG'_sm).congr fun x hx => (hfd_at x hx).fderiv⟩
  exact ⟨contDiffOn_infty.mpr fun k => hind k hF, (hfirst hF).2⟩

theorem laplacian12_axialRot5_ball {R : ℝ} {f : Coord5 → ℝ}
    (hf_sm : ContDiffOn ℝ ∞ f (ballDomain R))
    (hf_ax : ∀ θ₁ θ₂ y, y ∈ ballDomain R → f (axialRot5 θ₁ θ₂ y) = f y)
    (θ₁ θ₂ : ℝ) {x : Coord5} (hx : x ∈ ballDomain R) :
    laplacian12 f (axialRot5 θ₁ θ₂ x) = laplacian12 f x := by
  let A : Coord5 →L[ℝ] Coord5 := (axialRot5CLM θ₁ θ₂).toContinuousLinearMap
  have h1st : ∀ u : Coord5,
      (fun y => fderiv ℝ f y u) =ᶠ[𝓝 x] (fun y => fderiv ℝ f (A y) (A u)) := fun u => by
    filter_upwards [(isOpen_ballDomain R).mem_nhds hx] with y hy
    have hAy : A y ∈ ballDomain R := mem_ballDomain_axialRot5 θ₁ θ₂ hy
    have hd : DifferentiableAt ℝ f (A y) :=
      (hf_sm.contDiffAt ((isOpen_ballDomain R).mem_nhds hAy)).differentiableAt (by simp)
    have hinv_y : (fun z => f (A z)) =ᶠ[𝓝 y] f := by
      filter_upwards [(isOpen_ballDomain R).mem_nhds hy] with z hz
      exact hf_ax θ₁ θ₂ z hz
    have hcomp := (hd.hasFDerivAt.comp y A.hasFDerivAt).fderiv
    change fderiv ℝ (fun z => f (A z)) y = fderiv ℝ f (A y) ∘L A at hcomp
    rw [hinv_y.fderiv_eq] at hcomp
    exact congrArg (fun T : Coord5 →L[ℝ] ℝ => T u) hcomp
  have h2nd : ∀ u v : Coord5,
      fderiv ℝ (fun y => fderiv ℝ f y u) x v =
        fderiv ℝ (fun y => fderiv ℝ f y (A u)) (A x) (A v) := fun u v => by
    have hAx : A x ∈ ballDomain R := mem_ballDomain_axialRot5 θ₁ θ₂ hx
    have hsm1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y (A u)) (ballDomain R) :=
      (ContinuousLinearMap.apply ℝ ℝ (A u)).contDiff.comp_contDiffOn
        (hf_sm.fderiv_of_isOpen (isOpen_ballDomain R) (m := ∞) (by simp))
    have hd2 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (A u)) (A x) :=
      (hsm1.contDiffAt ((isOpen_ballDomain R).mem_nhds hAx)).differentiableAt (by simp)
    have hcomp := (hd2.hasFDerivAt.comp x A.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => fderiv ℝ f (A y) (A u)) x = _ at hcomp
    rw [(h1st u).symm.fderiv_eq] at hcomp
    exact congrArg (fun T : Coord5 →L[ℝ] ℝ => T v) hcomp
  let e1 : Coord5 := Pi.single 1 1
  let e2 : Coord5 := Pi.single 2 1
  have hAe1 : A e1 = Real.cos θ₁ • e1 + Real.sin θ₁ • e2 := by
    ext i; fin_cases i <;> simp [A, axialRot5CLM, axialRot5, e1, e2]
  have hAe2 : A e2 = (-Real.sin θ₁) • e1 + Real.cos θ₁ • e2 := by
    ext i; fin_cases i <;> simp [A, axialRot5CLM, axialRot5, e1, e2]
  have hAx : A x ∈ ballDomain R := mem_ballDomain_axialRot5 θ₁ θ₂ hx
  have hlin_u : ∀ (c₁ c₂ : ℝ) (v : Coord5),
      fderiv ℝ (fun y => fderiv ℝ f y (c₁ • e1 + c₂ • e2)) (A x) v =
        c₁ * fderiv ℝ (fun y => fderiv ℝ f y e1) (A x) v +
        c₂ * fderiv ℝ (fun y => fderiv ℝ f y e2) (A x) v := fun c₁ c₂ v => by
    have hsm_e : ∀ w : Coord5, DifferentiableAt ℝ (fun y => fderiv ℝ f y w) (A x) := fun w =>
      (((ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp_contDiffOn
        (hf_sm.fderiv_of_isOpen (isOpen_ballDomain R) (m := ∞) (by simp))).contDiffAt
        ((isOpen_ballDomain R).mem_nhds hAx)).differentiableAt (by simp)
    have hfun : (fun y => fderiv ℝ f y (c₁ • e1 + c₂ • e2)) =
        (fun y => c₁ * fderiv ℝ f y e1 + c₂ * fderiv ℝ f y e2) := by
      funext y; simp [map_add, map_smul, smul_eq_mul]
    rw [hfun]
    have hfd := ((hsm_e e1).hasFDerivAt.const_mul c₁).fun_add ((hsm_e e2).hasFDerivAt.const_mul c₂)
    rw [hfd.fderiv]; simp [smul_eq_mul]
  have hsym12 : fderiv ℝ (fun y => fderiv ℝ f y e1) (A x) e2 =
      fderiv ℝ (fun y => fderiv ℝ f y e2) (A x) e1 := by
    have h2at : ContDiffAt ℝ 2 f (A x) :=
      (hf_sm.contDiffAt ((isOpen_ballDomain R).mem_nhds hAx)).of_le (by simp)
    have hsym := h2at.isSymmSndFDerivAt (by simp) e1 e2
    have hfd_eval : ∀ u v : Coord5,
        fderiv ℝ (fderiv ℝ f) (A x) v u = fderiv ℝ (fun y => fderiv ℝ f y u) (A x) v := fun u v => by
      have hd : DifferentiableAt ℝ (fderiv ℝ f) (A x) :=
        ((hf_sm.fderiv_of_isOpen (isOpen_ballDomain R) (m := ∞) (by simp)).contDiffAt
          ((isOpen_ballDomain R).mem_nhds hAx)).differentiableAt (by simp)
      have hcomp := ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp (A x) hd.hasFDerivAt).fderiv
      exact (congrArg (fun T : Coord5 →L[ℝ] ℝ => T v) hcomp).symm
    rw [← hfd_eval e1 e2, ← hfd_eval e2 e1, hsym]
  unfold laplacian12
  change fderiv ℝ (fun y => fderiv ℝ f y e1) (A x) e1 +
      fderiv ℝ (fun y => fderiv ℝ f y e2) (A x) e2 =
    fderiv ℝ (fun y => fderiv ℝ f y e1) x e1 + fderiv ℝ (fun y => fderiv ℝ f y e2) x e2
  rw [h2nd e1 e1, h2nd e2 e2, hAe1, hAe2, hlin_u, hlin_u]
  simp only [map_add, map_smul, smul_eq_mul, hsym12]
  have hsc := Real.sin_sq_add_cos_sq θ₁
  linear_combination -((fderiv ℝ (fun y => fderiv ℝ f y e1) (A x)) e1 +
    (fderiv ℝ (fun y => fderiv ℝ f y e2) (A x)) e2) * hsc

theorem laplacian12_timeShift5_ball {R : ℝ} {f : Coord5 → ℝ}
    (hf_t : ∀ s y, y ∈ ballDomain R → f (timeShift5 s y) = f y)
    (s : ℝ) {x : Coord5} (hx : x ∈ ballDomain R) :
    laplacian12 f (timeShift5 s x) = laplacian12 f x := by
  have h1 : ∀ u : Coord5,
      (fun y => fderiv ℝ f (timeShift5 s y) u) =ᶠ[𝓝 x] (fun y => fderiv ℝ f y u) := fun u => by
    filter_upwards [(isOpen_ballDomain R).mem_nhds hx] with y hy
    have hev : (fun z => f (timeShift5 s z)) =ᶠ[𝓝 y] f := by
      filter_upwards [(isOpen_ballDomain R).mem_nhds hy] with z hz
      exact hf_t s z hz
    have hcomp := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := y) (s • Pi.single (0 : Fin 5) (1 : ℝ))
    change fderiv ℝ (fun z => f (timeShift5 s z)) y = fderiv ℝ f (timeShift5 s y) at hcomp
    rw [hev.fderiv_eq] at hcomp
    exact (congrArg (fun T : Coord5 →L[ℝ] ℝ => T u) hcomp).symm
  have h2 : ∀ u : Coord5,
      fderiv ℝ (fun y => fderiv ℝ f y u) (timeShift5 s x) u =
        fderiv ℝ (fun y => fderiv ℝ f y u) x u := fun u => by
    have hcomp := fderiv_comp_add_right (𝕜 := ℝ) (f := fun y => fderiv ℝ f y u) (x := x)
      (s • Pi.single (0 : Fin 5) (1 : ℝ))
    change fderiv ℝ (fun y => fderiv ℝ f (timeShift5 s y) u) x =
      fderiv ℝ (fun y => fderiv ℝ f y u) (timeShift5 s x) at hcomp
    rw [(h1 u).fderiv_eq] at hcomp
    exact (congrArg (fun T : Coord5 →L[ℝ] ℝ => T u) hcomp).symm
  unfold laplacian12
  rw [h2 (Pi.single 1 1), h2 (Pi.single 2 1)]

/-- Ball-domain 2D polar integral identity: for ANY `x ∈ ballDomain R`,
`f x = (x₁² + x₂²) * ∫₀¹ s * ∫₀¹ u * laplacian12 f (scaleP (s * u) x) du ds`. -/
private theorem radial_laplacian12_ode_ball {R : ℝ} {f : Coord5 → ℝ}
    (hf_sm : ContDiffOn ℝ ∞ f (ballDomain R))
    (hf_ax : ∀ θ₁ θ₂ y, y ∈ ballDomain R → f (axialRot5 θ₁ θ₂ y) = f y)
    {x : Coord5} {ρ_max : ℝ} (hρ_max_pos : 0 < ρ_max)
    (hpt_mem : ∀ a b : ℝ, a ^ 2 + b ^ 2 < ρ_max ^ 2 → (![x 0, a, b, x 3, x 4] : Coord5) ∈ ballDomain R)
    {r : ℝ} (hr : 0 < r) (hr_lt : r < ρ_max) :
    HasDerivAt (fun t => t * deriv (fun s => f ![x 0, s, 0, x 3, x 4]) t)
      (r * laplacian12 f ![x 0, r, 0, x 3, x 4]) r := by
  let emb : ℝ → Coord5 := fun t => ![x 0, t, 0, x 3, x 4]
  let h : ℝ → ℝ := fun t => f (emb t)
  let J : Set ℝ := Set.Ioo (-ρ_max) ρ_max
  have hJ_open : IsOpen J := isOpen_Ioo
  have hrJ : r ∈ J := ⟨by linarith, hr_lt⟩
  have hemb_in : ∀ t ∈ J, emb t ∈ ballDomain R := fun t ht => by
    apply hpt_mem t 0
    have habs : |t| < ρ_max := abs_lt.mpr ht
    have hsq : t ^ 2 < ρ_max ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
    linarith
  have hemb_sm : ContDiff ℝ ∞ emb := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact contDiff_const
    · exact contDiff_id
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
  have hh_sm : ContDiffOn ℝ ∞ h J :=
    hf_sm.comp hemb_sm.contDiffOn (fun t ht => hemb_in t ht)
  have hemb_d : ∀ t, HasDerivAt emb (Pi.single 1 1) t := fun t => by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [emb] using hasDerivAt_const t (x 0)
    · exact hasDerivAt_id' t
    · simpa [emb] using hasDerivAt_const t (0 : ℝ)
    · simpa [emb] using hasDerivAt_const t (x 3)
    · simpa [emb] using hasDerivAt_const t (x 4)
  have hh'_eq : ∀ t ∈ J, deriv h t = fderiv ℝ f (emb t) (Pi.single 1 1) := fun t ht => by
    have hd : DifferentiableAt ℝ f (emb t) :=
      (hf_sm.contDiffAt ((isOpen_ballDomain R).mem_nhds (hemb_in t ht))).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp_hasDerivAt t (hemb_d t)).deriv
  have hh''_eq : HasDerivAt (deriv h)
      (fderiv ℝ (fun y => fderiv ℝ f y (Pi.single 1 1)) (emb r) (Pi.single 1 1)) r := by
    have hsm1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y (Pi.single 1 1)) (ballDomain R) :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single (1 : Fin 5) (1 : ℝ))).contDiff.comp_contDiffOn
        (hf_sm.fderiv_of_isOpen (isOpen_ballDomain R) (by simp))
    have hd : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single 1 1)) (emb r) :=
      (hsm1.contDiffAt ((isOpen_ballDomain R).mem_nhds (hemb_in r hrJ))).differentiableAt (by simp)
    have hev : deriv h =ᶠ[𝓝 r] ((fun y => fderiv ℝ f y (Pi.single 1 1)) ∘ emb) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨J, hJ_open.mem_nhds hrJ, hh'_eq⟩
    exact (hd.hasFDerivAt.comp_hasDerivAt r (hemb_d r)).congr_of_eventuallyEq hev
  have h22_eq : fderiv ℝ (fun z => fderiv ℝ f z (Pi.single 2 1)) (emb r) (Pi.single 2 1) =
      deriv h r / r := by
    let δ_y : ℝ := Real.sqrt (ρ_max ^ 2 - r ^ 2)
    have hδ_y_pos : 0 < δ_y := Real.sqrt_pos.mpr (by nlinarith)
    have hδ_y_sq : δ_y ^ 2 = ρ_max ^ 2 - r ^ 2 := Real.sq_sqrt (by nlinarith)
    let slice2 : ℝ → Coord5 := fun y => ![x 0, r, y, x 3, x 4]
    have hs2_0 : slice2 0 = emb r := by ext i; fin_cases i <;> rfl
    have hs2_d : ∀ y, HasDerivAt slice2 (Pi.single 2 1) y := fun y => by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · simpa [slice2] using hasDerivAt_const y (x 0)
      · simpa [slice2] using hasDerivAt_const y r
      · exact hasDerivAt_id' y
      · simpa [slice2] using hasDerivAt_const y (x 3)
      · simpa [slice2] using hasDerivAt_const y (x 4)
    have hrot2 : ∀ y : ℝ, |y| < δ_y → f (slice2 y) = h (Real.sqrt (r ^ 2 + y ^ 2)) := fun y hy => by
      let ρ := Real.sqrt (r ^ 2 + y ^ 2)
      have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
      have hρ_sq : ρ ^ 2 = r ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
      have hy_sq : y ^ 2 < δ_y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
      have hρ_lt : ρ < ρ_max := by
        have : ρ ^ 2 < ρ_max ^ 2 := by linarith
        nlinarith
      have hsq1 : (r / ρ) ^ 2 + (y / ρ) ^ 2 = 1 := by field_simp [hρ_pos.ne']; linarith
      let α := Complex.arg ⟨r / ρ, y / ρ⟩
      have hnorm : ‖(⟨r / ρ, y / ρ⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp only [← sq, hsq1, Real.sqrt_one]
      have hca : Real.cos α = r / ρ := by
        simpa [hnorm] using Complex.cos_arg (x := (⟨r / ρ, y / ρ⟩ : ℂ))
          (by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm)
      have hsa : Real.sin α = y / ρ := by
        simpa [hnorm] using Complex.sin_arg (x := (⟨r / ρ, y / ρ⟩ : ℂ))
      have hpt : axialRot5 α 0 (emb ρ) = slice2 y := by
        ext i; fin_cases i
        · rfl
        · simp [axialRot5, emb, slice2, hca]; field_simp [hρ_pos.ne']
        · simp [axialRot5, emb, slice2, hsa]; field_simp [hρ_pos.ne']
        · simp [axialRot5, emb, slice2]
        · simp [axialRot5, emb, slice2]
      rw [← hpt]; exact hf_ax α 0 (emb ρ) (hemb_in ρ ⟨by linarith, hρ_lt⟩)
    have hd1 : ∀ y : ℝ, |y| < δ_y → fderiv ℝ f (slice2 y) (Pi.single 2 1) =
        deriv h (Real.sqrt (r ^ 2 + y ^ 2)) * (y / Real.sqrt (r ^ 2 + y ^ 2)) := fun y hy => by
      have hy_sq : y ^ 2 < δ_y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
      have hL : HasDerivAt (fun t => f (slice2 t)) (fderiv ℝ f (slice2 y) (Pi.single 2 1)) y :=
        ((hf_sm.contDiffAt ((isOpen_ballDomain R).mem_nhds (hpt_mem r y (by linarith)))).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt y (hs2_d y)
      have hρ_lt : Real.sqrt (r ^ 2 + y ^ 2) < ρ_max := by
        rw [Real.sqrt_lt' hρ_max_pos]; linarith
      have hsq_d : HasDerivAt (fun t => Real.sqrt (r ^ 2 + t ^ 2))
          (y / Real.sqrt (r ^ 2 + y ^ 2)) y := by
        have h1 : HasDerivAt (fun t : ℝ => r ^ 2 + t ^ 2) (2 * y) y := by
          simpa using (hasDerivAt_pow 2 y).const_add (r ^ 2)
        have h2 := h1.sqrt (by positivity)
        convert h2 using 1; field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < r ^ 2 + y ^ 2)]
      have hh_d : DifferentiableAt ℝ h (Real.sqrt (r ^ 2 + y ^ 2)) :=
        (hh_sm.contDiffAt (hJ_open.mem_nhds ⟨by linarith [Real.sqrt_nonneg (r ^ 2 + y ^ 2)], hρ_lt⟩)).differentiableAt (by simp)
      have hR : HasDerivAt (h ∘ fun t => Real.sqrt (r ^ 2 + t ^ 2))
          (deriv h (Real.sqrt (r ^ 2 + y ^ 2)) * (y / Real.sqrt (r ^ 2 + y ^ 2))) y :=
        hh_d.hasDerivAt.comp y hsq_d
      have hev_rot : (fun t => f (slice2 t)) =ᶠ[𝓝 y] (h ∘ fun t => Real.sqrt (r ^ 2 + t ^ 2)) := by
        filter_upwards [(isOpen_Ioo (a := -δ_y) (b := δ_y)).mem_nhds (abs_lt.mp hy)] with t ht
        exact hrot2 t (abs_lt.mpr ht)
      exact (hL.congr_of_eventuallyEq hev_rot.symm).unique hR
    have hL2 : HasDerivAt (fun y => fderiv ℝ f (slice2 y) (Pi.single 2 1))
        (fderiv ℝ (fun z => fderiv ℝ f z (Pi.single 2 1)) (emb r) (Pi.single 2 1)) 0 := by
      have hsm2 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z (Pi.single 2 1)) (ballDomain R) :=
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single (2 : Fin 5) (1 : ℝ))).contDiff.comp_contDiffOn
          (hf_sm.fderiv_of_isOpen (isOpen_ballDomain R) (by simp))
      have hd : DifferentiableAt ℝ (fun z => fderiv ℝ f z (Pi.single 2 1)) (emb r) :=
        (hsm2.contDiffAt ((isOpen_ballDomain R).mem_nhds (hemb_in r hrJ))).differentiableAt (by simp)
      rw [← hs2_0] at hd ⊢
      exact hd.hasFDerivAt.comp_hasDerivAt 0 (hs2_d 0)
    have hR2 : HasDerivAt (fun y => deriv h (Real.sqrt (r ^ 2 + y ^ 2)) * (y / Real.sqrt (r ^ 2 + y ^ 2)))
        (deriv h r / r) 0 := by
      have hsq0 : HasDerivAt (fun y => Real.sqrt (r ^ 2 + y ^ 2)) 0 0 := by
        have h1 : HasDerivAt (fun y : ℝ => r ^ 2 + y ^ 2) 0 0 := by
          simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add (r ^ 2)
        simpa using h1.sqrt (by positivity)
      have ha : HasDerivAt (fun y => deriv h (Real.sqrt (r ^ 2 + y ^ 2))) 0 0 := by
        have hsr0 : Real.sqrt (r ^ 2 + 0 ^ 2) = r := by rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr.le]
        have hsm_h' : ContDiffOn ℝ ∞ (deriv h) J := by
          have hfd : ContDiffOn ℝ ∞ (fderiv ℝ h) J := hh_sm.fderiv_of_isOpen hJ_open (by simp)
          have h1 : ContDiffOn ℝ ∞ (fun t => fderiv ℝ h t 1) J :=
            (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn hfd
          exact h1.congr fun t _ => (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := h) (x := t)).symm
        have hd_h' : DifferentiableAt ℝ (deriv h) (Real.sqrt (r ^ 2 + 0 ^ 2)) := by
          rw [hsr0]; exact (hsm_h'.contDiffAt (hJ_open.mem_nhds hrJ)).differentiableAt (by simp)
        have hcomp := hd_h'.hasDerivAt.comp (0 : ℝ) hsq0
        rw [mul_zero] at hcomp; exact hcomp
      have hb : HasDerivAt (fun y => y / Real.sqrt (r ^ 2 + y ^ 2)) (1 / r) 0 := by
        have hdiv := (hasDerivAt_id' (0 : ℝ)).fun_div hsq0 (by simp [Real.sqrt_sq hr.le, hr.ne'])
        convert hdiv using 1
        rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr.le]
        field_simp [hr.ne']; ring
      have hmul := ha.mul hb
      convert hmul using 1
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr.le]; ring
    have hev2 : (fun y => fderiv ℝ f (slice2 y) (Pi.single 2 1)) =ᶠ[𝓝 (0 : ℝ)]
        (fun y => deriv h (Real.sqrt (r ^ 2 + y ^ 2)) * (y / Real.sqrt (r ^ 2 + y ^ 2))) := by
      filter_upwards [(isOpen_Ioo (a := -δ_y) (b := δ_y)).mem_nhds ⟨by linarith, hδ_y_pos⟩] with y hy
      exact hd1 y (abs_lt.mpr hy)
    exact (hL2.congr_of_eventuallyEq hev2.symm).unique hR2
  have hprod : HasDerivAt (fun t => t * deriv h t)
      (1 * deriv h r + r * fderiv ℝ (fun y => fderiv ℝ f y (Pi.single 1 1)) (emb r) (Pi.single 1 1)) r :=
    (hasDerivAt_id r).mul hh''_eq
  convert hprod using 1
  unfold laplacian12
  rw [h22_eq]; field_simp [hr.ne']; ring

private theorem radial_ftc_01 {p : ℝ} {g : ℝ → ℝ}
    (hg_d : ∀ s ∈ Set.uIcc (0 : ℝ) 1, DifferentiableAt ℝ g (s * p))
    (hg_c : ContinuousOn (fun s : ℝ => p * deriv g (s * p)) (Set.Icc 0 1)) :
    ∫ s in (0 : ℝ)..1, p * deriv g (s * p) = g p - g 0 := by
  have hsub : g p - g 0 = (fun s : ℝ => g (s * p)) 1 - (fun s : ℝ => g (s * p)) 0 := by simp
  rw [hsub]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => g (s * p)) ?_
    (hg_c.intervalIntegrable_of_Icc zero_le_one)
  intro s hs
  have h1 : HasDerivAt (fun t : ℝ => t * p) p s := by simpa using (hasDerivAt_id' s).mul_const p
  have h2 := (hg_d s hs).hasDerivAt.comp s h1
  rw [mul_comm] at h2; exact h2

theorem eq_pSq_mul_double_integral_laplacian12_ball {R : ℝ} {f : Coord5 → ℝ}
    (hf_sm : ContDiffOn ℝ ∞ f (ballDomain R))
    (hf_ax : ∀ θ₁ θ₂ y, y ∈ ballDomain R → f (axialRot5 θ₁ θ₂ y) = f y)
    (hf_zero : ∀ y ∈ ballDomain R, y 1 = 0 → y 2 = 0 → f y = 0)
    {x : Coord5} (hx : x ∈ ballDomain R) :
    f x = (x 1 ^ 2 + x 2 ^ 2) *
      ∫ s in (0 : ℝ)..1, s *
        ∫ u in (0 : ℝ)..1, u * laplacian12 f (scaleP (s * u) x) := by
  have hR_pos : 0 < R := lt_of_le_of_lt (spatialRadius_nonneg x) hx
  have hx_sq : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 < R ^ 2 := by
    have hsq := spatialRadius_sq x
    have hlt : spatialRadius x < R := hx
    nlinarith [spatialRadius_nonneg x]
  let p : ℝ := Real.sqrt (x 1 ^ 2 + x 2 ^ 2)
  have hp_nn : 0 ≤ p := Real.sqrt_nonneg _
  have hp_sq : p ^ 2 = x 1 ^ 2 + x 2 ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hp0 : p = 0
  · have h12 : x 1 = 0 ∧ x 2 = 0 := by
      have : x 1 ^ 2 + x 2 ^ 2 = 0 := by rw [← hp_sq, hp0]; norm_num
      exact ⟨by nlinarith, by nlinarith⟩
    rw [hf_zero x hx h12.1 h12.2, h12.1, h12.2]; simp
  · have hp_pos : 0 < p := lt_of_le_of_ne hp_nn (Ne.symm hp0)
    let ρ_max : ℝ := Real.sqrt (R ^ 2 - x 3 ^ 2 - x 4 ^ 2)
    have hρ_max_sq : ρ_max ^ 2 = R ^ 2 - x 3 ^ 2 - x 4 ^ 2 :=
      Real.sq_sqrt (by linarith [sq_nonneg (x 1), sq_nonneg (x 2)])
    have hp_lt_max : p < ρ_max := by
      have h1 : p ^ 2 < ρ_max ^ 2 := by linarith
      nlinarith [Real.sqrt_nonneg (R ^ 2 - x 3 ^ 2 - x 4 ^ 2)]
    have hρ_max_pos : 0 < ρ_max := lt_trans hp_pos hp_lt_max
    have hpt_mem : ∀ (a b : ℝ), a ^ 2 + b ^ 2 < ρ_max ^ 2 →
        (![x 0, a, b, x 3, x 4] : Coord5) ∈ ballDomain R := fun a b hab => by
      show spatialRadius ![x 0, a, b, x 3, x 4] < R
      unfold spatialRadius
      rw [Real.sqrt_lt' hR_pos]
      simp only [Matrix.cons_val_one, Matrix.cons_val]; linarith
    let emb : ℝ → Coord5 := fun r => ![x 0, r, 0, x 3, x 4]
    let h : ℝ → ℝ := fun r => f (emb r)
    let J : Set ℝ := Set.Ioo (-ρ_max) ρ_max
    have hJ_open : IsOpen J := isOpen_Ioo
    have hemb_in : ∀ r ∈ J, emb r ∈ ballDomain R := fun r hr => by
      apply hpt_mem r 0
      have habs : |r| < ρ_max := abs_lt.mpr hr
      have hsq : r ^ 2 < ρ_max ^ 2 := by nlinarith [sq_abs r, abs_nonneg r]
      linarith
    have hemb_sm : ContDiff ℝ ∞ emb := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact contDiff_const
      · exact contDiff_id
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const
    have hh_sm : ContDiffOn ℝ ∞ h J :=
      hf_sm.comp hemb_sm.contDiffOn (fun r hr => hemb_in r hr)
    have hh0 : h 0 = 0 := hf_zero (emb 0) (hemb_in 0 ⟨by linarith, hρ_max_pos⟩) rfl rfl
    obtain ⟨φ, hcosφ, hsinφ⟩ : ∃ φ : ℝ, Real.cos φ = x 1 / p ∧ Real.sin φ = x 2 / p := by
      have hsq : (x 1 / p) ^ 2 + (x 2 / p) ^ 2 = 1 := by field_simp [hp_pos.ne']; linarith [hp_sq]
      refine ⟨Complex.arg ⟨x 1 / p, x 2 / p⟩, ?_, ?_⟩
      · have hnorm : ‖(⟨x 1 / p, x 2 / p⟩ : ℂ)‖ = 1 := by
          rw [Complex.norm_def, Complex.normSq_apply]; simp only [← sq, hsq, Real.sqrt_one]
        simpa [hnorm] using Complex.cos_arg (x := (⟨x 1 / p, x 2 / p⟩ : ℂ))
          (by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm)
      · have hnorm : ‖(⟨x 1 / p, x 2 / p⟩ : ℂ)‖ = 1 := by
          rw [Complex.norm_def, Complex.normSq_apply]; simp only [← sq, hsq, Real.sqrt_one]
        simpa [hnorm] using Complex.sin_arg (x := (⟨x 1 / p, x 2 / p⟩ : ℂ))
    have hrot_scale : ∀ c : ℝ, axialRot5 φ 0 (emb (c * p)) = scaleP c x := fun c => by
      ext i; fin_cases i
      · rfl
      · simp [axialRot5, emb, scaleP, hcosφ]; field_simp [hp_pos.ne']
      · simp [axialRot5, emb, scaleP, hsinφ]; field_simp [hp_pos.ne']
      · simp [axialRot5, emb, scaleP]
      · simp [axialRot5, emb, scaleP]
    have hfx_eq : f x = h p := by
      have h1 := hf_ax φ 0 (emb p) (hemb_in p ⟨by linarith, hp_lt_max⟩)
      have h2 := hrot_scale 1; simp only [one_mul] at h2
      have hsc1 : scaleP 1 x = x := by ext i; fin_cases i <;> simp [scaleP]
      rw [hsc1] at h2; rw [h2] at h1; exact h1
    have hode : ∀ r : ℝ, 0 < r → r < ρ_max →
        HasDerivAt (fun t => t * deriv h t) (r * laplacian12 f (emb r)) r := fun r hr hr_lt =>
      radial_laplacian12_ode_ball hf_sm hf_ax hρ_max_pos hpt_mem hr hr_lt
    have hlap_contOn : ContinuousOn (fun r => r * laplacian12 f (emb r)) J := by
      have hsm_l : ContDiffOn ℝ ∞ (laplacian12 f) (ballDomain R) :=
        laplacian12_contDiffOn (isOpen_ballDomain R) hf_sm
      exact continuousOn_id.mul (hsm_l.continuousOn.comp hemb_sm.continuous.continuousOn (fun r hr => hemb_in r hr))
    have hh'_contOn : ContinuousOn (deriv h) J := by
      have hfd : ContDiffOn ℝ ∞ (fderiv ℝ h) J := hh_sm.fderiv_of_isOpen hJ_open (by simp)
      have h1 : ContDiffOn ℝ ∞ (fun t => fderiv ℝ h t 1) J :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn hfd
      exact (h1.congr fun t _ => (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := h) (x := t)).symm).continuousOn
    have hstep1 : ∀ s : ℝ, 0 < s → s ≤ 1 →
        p * deriv h (s * p) = p ^ 2 * s *
          ∫ u in (0 : ℝ)..1, u * laplacian12 f (scaleP (s * u) x) := by
      intro s hs hs1
      have hsp : 0 < s * p := mul_pos hs hp_pos
      have hsp_le : s * p ≤ p := by nlinarith
      have hIcc_J : Set.Icc (0 : ℝ) (s * p) ⊆ J := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hftc : ∫ r in (0 : ℝ)..(s * p), r * laplacian12 f (emb r) =
          (s * p) * deriv h (s * p) - 0 * deriv h 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
          (f := fun r => r * deriv h r) hsp.le ?_ ?_
          ((hlap_contOn.mono hIcc_J).intervalIntegrable_of_Icc hsp.le)
        · exact (continuousOn_id.mul hh'_contOn).mono hIcc_J
        · intro r hr; exact hode r hr.1 (lt_of_lt_of_le hr.2 (by linarith))
      simp only [zero_mul, sub_zero] at hftc
      have hchg : ∫ r in (0 : ℝ)..(s * p), r * laplacian12 f (emb r) =
          (s * p) ^ 2 * ∫ u in (0 : ℝ)..1, u * laplacian12 f (emb (s * u * p)) := by
        have hcomp := intervalIntegral.integral_comp_mul_left
          (fun r => r * laplacian12 f (emb r)) (a := (0 : ℝ)) (b := 1) (c := s * p) hsp.ne'
        simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
        have h1 : ∫ r in (0 : ℝ)..(s * p), r * laplacian12 f (emb r) =
            (s * p) * ∫ u in (0 : ℝ)..1, (s * p * u) * laplacian12 f (emb (s * p * u)) := by
          rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hsp.ne', one_mul]
        rw [h1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        congr 1; ext u; rw [show s * p * u = s * u * p by ring]; ring
      rw [hchg] at hftc
      have hrot_lap : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          u * laplacian12 f (emb (s * u * p)) = u * laplacian12 f (scaleP (s * u) x) := fun u hu => by
        rw [Set.uIcc_of_le zero_le_one] at hu
        have hsup_lt : s * u * p < ρ_max := by nlinarith [hu.1, hu.2]
        have hsup_nn : 0 ≤ s * u * p := mul_nonneg (mul_nonneg hs.le hu.1) hp_pos.le
        rw [← hrot_scale (s * u),
          (laplacian12_axialRot5_ball hf_sm hf_ax φ 0 (hemb_in _ ⟨by linarith, hsup_lt⟩)).symm]
      rw [intervalIntegral.integral_congr hrot_lap] at hftc
      have : s * (p * deriv h (s * p)) =
          s * (p ^ 2 * s * ∫ u in (0 : ℝ)..1, u * laplacian12 f (scaleP (s * u) x)) := by
        linarith
      exact mul_left_cancel₀ hs.ne' this
    have hstep2 : ∫ s in (0 : ℝ)..1, p * deriv h (s * p) = h p - h 0 := by
      refine radial_ftc_01 (p := p) (g := h) (fun s hs => ?_) ?_
      · rw [Set.uIcc_of_le zero_le_one] at hs
        exact (hh_sm.contDiffAt (hJ_open.mem_nhds ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)).differentiableAt (by simp)
      · exact continuousOn_const.mul (hh'_contOn.comp (continuousOn_id.mul continuousOn_const)
          fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)
    rw [hh0, sub_zero] at hstep2
    have hcongr : ∫ s in (0 : ℝ)..1, p * deriv h (s * p) =
        ∫ s in (0 : ℝ)..1, p ^ 2 * s * ∫ u in (0 : ℝ)..1, u * laplacian12 f (scaleP (s * u) x) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hne] with s _ hs_mem
      rw [Set.uIoc_of_le zero_le_one] at hs_mem
      exact hstep1 s hs_mem.1 hs_mem.2
    rw [hfx_eq, ← hstep2, hcongr, ← hp_sq]
    have hpull : (fun s => p ^ 2 * s * ∫ u in (0 : ℝ)..1, u * laplacian12 f (scaleP (s * u) x)) =
        (fun s => p ^ 2 * (s * ∫ u in (0 : ℝ)..1, u * laplacian12 f (scaleP (s * u) x))) := by
      ext s; ring
    rw [hpull, intervalIntegral.integral_const_mul]

theorem divP2_mul_pSq_ball {R : ℝ} {f : Coord5 → ℝ}
    (hf_zero : ∀ y ∈ ballDomain R, y 1 = 0 → y 2 = 0 → f y = 0)
    {x : Coord5} (hx : x ∈ ballDomain R) :
    (x 1 ^ 2 + x 2 ^ 2) * divP2 f x = f x := by
  unfold divP2
  split_ifs with h0
  · have h1 : x 1 = 0 := by nlinarith
    have h2 : x 2 = 0 := by nlinarith
    rw [h0, zero_mul, hf_zero x hx h1 h2]
  · exact mul_div_cancel₀ (f x) h0

theorem divP2_eq_integral_ball {R : ℝ} {f : Coord5 → ℝ}
    (hf_sm : ContDiffOn ℝ ∞ f (ballDomain R))
    (hf_ax : ∀ θ₁ θ₂ y, y ∈ ballDomain R → f (axialRot5 θ₁ θ₂ y) = f y)
    (hf_zero : ∀ y ∈ ballDomain R, y 1 = 0 → y 2 = 0 → f y = 0)
    {x : Coord5} (hx : x ∈ ballDomain R) :
    divP2 f x = ∫ s in (0 : ℝ)..1, s *
      ∫ u in (0 : ℝ)..1, u * laplacian12 f (scaleP (s * u) x) := by
  unfold divP2
  split_ifs with h0
  · have h1 : x 1 = 0 := by nlinarith
    have h2 : x 2 = 0 := by nlinarith
    have hsc : ∀ t : ℝ, scaleP t x = x := fun t => by
      ext i; fin_cases i <;> simp [scaleP, h1, h2]
    simp_rw [hsc, intervalIntegral.integral_mul_const]
    have hi : ∫ t in (0 : ℝ)..1, t = (1 / 2 : ℝ) := by norm_num
    rw [hi]; ring
  · have h := eq_pSq_mul_double_integral_laplacian12_ball hf_sm hf_ax hf_zero hx
    exact (div_eq_iff h0).mpr (by linarith)

/-- `divP2` preserves `C^∞` smoothness on the entire `ballDomain R` (with NO radius shrinkage!). -/
theorem divP2_smooth_ball {R : ℝ} {f : Coord5 → ℝ}
    (hf_sm : ContDiffOn ℝ ∞ f (ballDomain R))
    (hf_ax : ∀ θ₁ θ₂ y, y ∈ ballDomain R → f (axialRot5 θ₁ θ₂ y) = f y)
    (hf_zero : ∀ y ∈ ballDomain R, y 1 = 0 → y 2 = 0 → f y = 0) :
    ContDiffOn ℝ ∞ (divP2 f) (ballDomain R) := by
  intro x₀ hx₀
  have hR_pos : 0 < R := lt_of_le_of_lt (spatialRadius_nonneg x₀) hx₀
  let r₀ : ℝ := (spatialRadius x₀ + R) / 2
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith [spatialRadius_nonneg x₀]
  have hr₀_lt : r₀ < R := by dsimp only [r₀]; linarith [show spatialRadius x₀ < R from hx₀]
  have hx₀_U : x₀ ∈ ballDomain r₀ := by show spatialRadius x₀ < r₀; dsimp only [r₀]; linarith [show spatialRadius x₀ < R from hx₀]
  let U : Set Coord5 := ballDomain r₀
  let c : ℝ := Real.sqrt (R / r₀)
  have hc_gt1 : 1 < c := by
    have h1 : 1 < R / r₀ := (one_lt_div hr₀_pos).mpr hr₀_lt
    exact (Real.lt_sqrt zero_le_one).mpr (by linarith)
  have hc_sq : c ^ 2 = R / r₀ := Real.sq_sqrt (div_nonneg hR_pos.le hr₀_pos.le)
  let V : Set ℝ := Set.Ioo (-c) c
  have hV_open : IsOpen V := isOpen_Ioo
  have hIcc_V : Set.Icc (0 : ℝ) 1 ⊆ V := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let lap := laplacian12 f
  have hlap_sm : ContDiffOn ℝ ∞ lap (ballDomain R) := laplacian12_contDiffOn (isOpen_ballDomain R) hf_sm
  have hmaps : ∀ q : (Coord5 × ℝ) × ℝ, q ∈ (U ×ˢ V) ×ˢ V → scaleP (q.1.2 * q.2) q.1.1 ∈ ballDomain R := by
    rintro ⟨⟨x, s⟩, u⟩ ⟨⟨hxU, hsV⟩, huV⟩
    show spatialRadius (scaleP (s * u) x) < R
    have hsu_abs : |s * u| < R / r₀ := by
      rw [abs_mul]
      have hs_a : |s| < c := abs_lt.mpr hsV
      have hu_a : |u| < c := abs_lt.mpr huV
      calc |s| * |u| < c * c := mul_lt_mul'' hs_a hu_a (abs_nonneg s) (abs_nonneg u)
        _ = R / r₀ := by rw [← sq, hc_sq]
    have hsu_sq : (s * u) ^ 2 ≤ (R / r₀) ^ 2 := by nlinarith [sq_abs (s * u), abs_nonneg (s * u)]
    have h1_le : (1 : ℝ) ≤ (R / r₀) ^ 2 := by
      have : 1 ≤ R / r₀ := le_of_lt ((one_lt_div hr₀_pos).mpr hr₀_lt)
      nlinarith
    have hx_sq : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 < r₀ ^ 2 := by
      have hlt : spatialRadius x < r₀ := hxU
      have hsq := spatialRadius_sq x
      nlinarith [spatialRadius_nonneg x]
    unfold spatialRadius
    rw [Real.sqrt_lt' hR_pos]
    simp only [scaleP, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_one, Matrix.cons_val]
    have hbound : (s * u * x 1) ^ 2 + (s * u * x 2) ^ 2 + x 3 ^ 2 + x 4 ^ 2 ≤
        (R / r₀) ^ 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) := by
      have h1 : (s * u * x 1) ^ 2 = (s * u) ^ 2 * x 1 ^ 2 := by ring
      have h2 : (s * u * x 2) ^ 2 = (s * u) ^ 2 * x 2 ^ 2 := by ring
      rw [h1, h2]
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4)]
    have hprod : (R / r₀) ^ 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) < (R / r₀) ^ 2 * r₀ ^ 2 :=
      mul_lt_mul_of_pos_left hx_sq (by positivity)
    have hsimp : (R / r₀) ^ 2 * r₀ ^ 2 = R ^ 2 := by field_simp [hr₀_pos.ne']
    linarith
  let F_u : (Coord5 × ℝ) → ℝ → ℝ := fun p u => u * lap (scaleP (p.2 * u) p.1)
  have hFu_sm : ContDiffOn ℝ ∞ (fun q : (Coord5 × ℝ) × ℝ => F_u q.1 q.2) ((U ×ˢ V) ×ˢ V) := by
    have hmap : ContDiffOn ℝ ∞ (fun q : (Coord5 × ℝ) × ℝ => scaleP (q.1.2 * q.2) q.1.1) ((U ×ˢ V) ×ˢ V) := by
      refine (contDiff_pi.mpr fun i => ?_).contDiffOn
      fin_cases i
      · change ContDiff ℝ ∞ (fun q : (Coord5 × ℝ) × ℝ => q.1.1 0)
        exact (contDiff_apply ℝ (fun _ => ℝ) 0).comp (contDiff_fst.comp contDiff_fst)
      · change ContDiff ℝ ∞ (fun q : (Coord5 × ℝ) × ℝ => (q.1.2 * q.2) * q.1.1 1)
        exact ((contDiff_snd.comp contDiff_fst).mul contDiff_snd).mul
          ((contDiff_apply ℝ (fun _ => ℝ) 1).comp (contDiff_fst.comp contDiff_fst))
      · change ContDiff ℝ ∞ (fun q : (Coord5 × ℝ) × ℝ => (q.1.2 * q.2) * q.1.1 2)
        exact ((contDiff_snd.comp contDiff_fst).mul contDiff_snd).mul
          ((contDiff_apply ℝ (fun _ => ℝ) 2).comp (contDiff_fst.comp contDiff_fst))
      · change ContDiff ℝ ∞ (fun q : (Coord5 × ℝ) × ℝ => q.1.1 3)
        exact (contDiff_apply ℝ (fun _ => ℝ) 3).comp (contDiff_fst.comp contDiff_fst)
      · change ContDiff ℝ ∞ (fun q : (Coord5 × ℝ) × ℝ => q.1.1 4)
        exact (contDiff_apply ℝ (fun _ => ℝ) 4).comp (contDiff_fst.comp contDiff_fst)
    exact contDiff_snd.contDiffOn.mul (hlap_sm.comp hmap hmaps)
  have hIin_raw : ContDiffOn ℝ ∞ (fun p : Coord5 × ℝ => ∫ u in (0 : ℝ)..1, F_u p u) (U ×ˢ V) :=
    (intervalIntegral_contDiffOn_open ((isOpen_ballDomain r₀).prod hV_open) hV_open hIcc_V hFu_sm).1
  have houter : ContDiffOn ℝ ∞
      (fun x => ∫ s in (0 : ℝ)..1, s * ∫ u in (0 : ℝ)..1, u * lap (scaleP (s * u) x)) U :=
    (intervalIntegral_contDiffOn_open (isOpen_ballDomain r₀) hV_open hIcc_V
      (contDiff_snd.contDiffOn.mul hIin_raw)).1
  have heq : Set.EqOn (divP2 f)
      (fun x => ∫ s in (0 : ℝ)..1, s * ∫ u in (0 : ℝ)..1, u * lap (scaleP (s * u) x)) U :=
    fun x hx => divP2_eq_integral_ball hf_sm hf_ax hf_zero (ballDomain_subset_ballDomain hr₀_lt.le hx)
  exact ((houter.congr heq).contDiffAt ((isOpen_ballDomain r₀).mem_nhds hx₀_U)).contDiffWithinAt

theorem divP2_axialRot5_ball {R : ℝ} {f : Coord5 → ℝ}
    (hf_sm : ContDiffOn ℝ ∞ f (ballDomain R))
    (hf_ax : ∀ θ₁ θ₂ y, y ∈ ballDomain R → f (axialRot5 θ₁ θ₂ y) = f y)
    (θ₁ θ₂ : ℝ) {x : Coord5} (hx : x ∈ ballDomain R) :
    divP2 f (axialRot5 θ₁ θ₂ x) = divP2 f x := by
  have hp_inv : (axialRot5 θ₁ θ₂ x) 1 ^ 2 + (axialRot5 θ₁ θ₂ x) 2 ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by
    simp only [axialRot5, Matrix.cons_val_one, Matrix.cons_val]
    have hsc := Real.sin_sq_add_cos_sq θ₁
    linear_combination (x 1 ^ 2 + x 2 ^ 2) * hsc
  unfold divP2; rw [hp_inv]; split_ifs
  · rw [laplacian12_axialRot5_ball hf_sm hf_ax θ₁ θ₂ hx]
  · rw [hf_ax θ₁ θ₂ x hx]

theorem divP2_timeShift5_ball {R : ℝ} {f : Coord5 → ℝ}
    (hf_t : ∀ s y, y ∈ ballDomain R → f (timeShift5 s y) = f y)
    (s : ℝ) {x : Coord5} (hx : x ∈ ballDomain R) :
    divP2 f (timeShift5 s x) = divP2 f x := by
  have hp_inv : (timeShift5 s x) 1 ^ 2 + (timeShift5 s x) 2 ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by
    simp [timeShift5]
  unfold divP2; rw [hp_inv]; split_ifs
  · rw [laplacian12_timeShift5_ball hf_t s hx]
  · rw [hf_t s x hx]

/-- On `ballDomain R`, if `f` vanishes on `{y 3 = y 4 = 0}`, then `divP2 f` also vanishes on
`{x 3 = x 4 = 0}` (including at `x 1 = x 2 = 0` where `laplacian12 f x = 0`). -/
theorem divP2_zero_of_zero_q0_ball {R : ℝ} {f : Coord5 → ℝ}
    (hf_sm : ContDiffOn ℝ ∞ f (ballDomain R))
    (hf_zero_q : ∀ y ∈ ballDomain R, y 3 = 0 → y 4 = 0 → f y = 0)
    {x : Coord5} (hx : x ∈ ballDomain R) (h3 : x 3 = 0) (h4 : x 4 = 0) :
    divP2 f x = 0 := by
  unfold divP2
  split_ifs with hp0
  · suffices hlap : laplacian12 f x = 0 by rw [hlap, mul_zero]
    have hdir0 : ∀ j : Fin 5, (j = 1 ∨ j = 2) →
        fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x (Pi.single j 1) = 0 := by
      intro j hj
      let γ : ℝ → Coord5 := fun t => x + t • Pi.single j 1
      have hγ0 : γ 0 = x := by simp [γ]
      have hγ_d : ∀ t, HasDerivAt γ (Pi.single j 1) t := fun t => by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (Pi.single j (1 : ℝ))).const_add x
      have hγ_q : ∀ t, γ t 3 = 0 ∧ γ t 4 = 0 := fun t => by
        rcases hj with rfl | rfl <;> simp [γ, h3, h4]
      have hγ_open : γ ⁻¹' ballDomain R ∈ 𝓝 (0 : ℝ) :=
        (by fun_prop : Continuous γ).continuousAt.preimage_mem_nhds
          (by rw [hγ0]; exact (isOpen_ballDomain R).mem_nhds hx)
      have hfγ0 : (fun t => f (γ t)) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
        filter_upwards [hγ_open] with t ht
        exact hf_zero_q (γ t) ht (hγ_q t).1 (hγ_q t).2
      have h1d : (fun t => fderiv ℝ f (γ t) (Pi.single j 1)) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
        filter_upwards [hγ_open] with t ht
        have hdt : DifferentiableAt ℝ f (γ t) :=
          (hf_sm.contDiffAt ((isOpen_ballDomain R).mem_nhds ht)).differentiableAt (by simp)
        have hcomp := hdt.hasFDerivAt.comp_hasDerivAt t (hγ_d t)
        have hzero_loc : (fun s => f (γ s)) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
          have ht_open : γ ⁻¹' ballDomain R ∈ 𝓝 t :=
            (by fun_prop : Continuous γ).continuousAt.preimage_mem_nhds
              ((isOpen_ballDomain R).mem_nhds ht)
          filter_upwards [ht_open] with s hs
          exact hf_zero_q (γ s) hs (hγ_q s).1 (hγ_q s).2
        exact (hcomp.congr_of_eventuallyEq hzero_loc.symm).unique (hasDerivAt_const t (0 : ℝ))
      have hsm1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y (Pi.single j 1)) (ballDomain R) :=
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).contDiff.comp_contDiffOn
          (hf_sm.fderiv_of_isOpen (isOpen_ballDomain R) (by simp))
      have hd2 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) (γ 0) :=
        (hsm1.contDiffAt ((isOpen_ballDomain R).mem_nhds (by rw [hγ0]; exact hx))).differentiableAt (by simp)
      have hcomp2 := hd2.hasFDerivAt.comp_hasDerivAt 0 (hγ_d 0)
      rw [hγ0] at hcomp2
      exact (hcomp2.congr_of_eventuallyEq h1d.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    unfold laplacian12
    rw [hdir0 1 (Or.inl rfl), hdir0 2 (Or.inr rfl), add_zero]
  · rw [hf_zero_q x hx h3 h4, zero_div]

/-- Helper: 1D second derivative at `0` of `t ↦ c * t² * g t` equals `2 * c * g 0`. -/
private theorem second_deriv_c_tSq_mul {c : ℝ} {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0) :
    deriv (deriv (fun t : ℝ => c * t ^ 2 * g t)) 0 = 2 * c * g 0 := by
  have hg1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (deriv g t) t := by
    have hev := hg.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)
    filter_upwards [hev] with t ht
    exact (ht.differentiableAt (by simp)).hasDerivAt
  have hd1 : deriv (fun t : ℝ => c * t ^ 2 * g t) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => 2 * c * t * g t + c * t ^ 2 * deriv g t) := by
    filter_upwards [hg1] with t ht
    have h1 : HasDerivAt (fun s : ℝ => c * s ^ 2) (2 * c * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul c using 1; ring
    exact (h1.mul ht).deriv
  rw [hd1.deriv_eq]
  have hg0 : HasDerivAt g (deriv g 0) 0 := (hg.differentiableAt (by simp)).hasDerivAt
  have hg'0 : DifferentiableAt ℝ (deriv g) 0 := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ g) 0 := hg.fderiv_right (m := 1) (by norm_num)
    have h2 : ContDiffAt ℝ 1 (fun t => fderiv ℝ g t 1) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0 h1
    have heq : deriv g = fun t => fderiv ℝ g t 1 :=
      funext fun t => (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := g) (x := t)).symm
    rw [heq]; exact h2.differentiableAt (by simp)
  have hA : HasDerivAt (fun t : ℝ => 2 * c * t * g t) (2 * c * g 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * c * t) (2 * c) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * c)
    convert h1.mul hg0 using 1; ring
  have hB : HasDerivAt (fun t : ℝ => c * t ^ 2 * deriv g t) 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ => c * t ^ 2) 0 0 := by
      convert (hasDerivAt_pow 2 (0 : ℝ)).const_mul c using 1; ring
    convert h1.mul hg'0.hasDerivAt using 1; ring
  exact (by simpa only [add_zero] using hA.fun_add hB :
    HasDerivAt (fun t : ℝ => 2 * c * t * g t + c * t ^ 2 * deriv g t) (2 * c * g 0) 0).deriv

private theorem dir2_eq_deriv2 {U : Set Coord5} (hU : IsOpen U) {f : Coord5 → ℝ}
    (hf_sm : ContDiffOn ℝ ∞ f U) {x : Coord5} (hx : x ∈ U) (j : Fin 5) :
    fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x (Pi.single j 1) =
      deriv (deriv (fun t : ℝ => f (x + t • Pi.single j 1))) 0 := by
  let γ : ℝ → Coord5 := fun t => x + t • Pi.single j 1
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ_d : ∀ t, HasDerivAt γ (Pi.single j 1) t := fun t => by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (Pi.single j (1 : ℝ))).const_add x
  have hd1_ev : deriv (fun t => f (γ t)) =ᶠ[𝓝 (0 : ℝ)] (fun t => fderiv ℝ f (γ t) (Pi.single j 1)) := by
    have hopen : γ ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      (by fun_prop : Continuous γ).continuousAt.preimage_mem_nhds (by rw [hγ0]; exact hU.mem_nhds hx)
    filter_upwards [hopen] with t ht
    have hdt : DifferentiableAt ℝ f (γ t) :=
      (hf_sm.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)
    exact (hdt.hasFDerivAt.comp_hasDerivAt t (hγ_d t)).deriv
  have hsm1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y (Pi.single j 1)) U :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).contDiff.comp_contDiffOn
      (hf_sm.fderiv_of_isOpen hU (by simp))
  have hd2 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) (γ 0) :=
    (hsm1.contDiffAt (hU.mem_nhds (by rw [hγ0]; exact hx))).differentiableAt (by simp)
  rw [hd1_ev.deriv_eq]
  have hc := (hd2.hasFDerivAt.comp_hasDerivAt 0 (hγ_d 0)).deriv
  rw [hγ0] at hc; exact hc.symm

/-- Harmonic quadratic vanishing on `ballDomain R`. -/
theorem divP2_harmonic_quad_zero_ball {R : ℝ} {h11 h12 h22 : Coord5 → ℝ}
    (h11_sm : ContDiffOn ℝ ∞ h11 (ballDomain R))
    (h12_sm : ContDiffOn ℝ ∞ h12 (ballDomain R))
    (h22_sm : ContDiffOn ℝ ∞ h22 (ballDomain R))
    {x : Coord5} (hx : x ∈ ballDomain R) (hx1 : x 1 = 0) (hx2 : x 2 = 0) :
    divP2 (fun y => -y 1 * y 2 * h11 y + (y 1 ^ 2 - y 2 ^ 2) * h12 y + y 1 * y 2 * h22 y) x = 0 := by
  have hp0 : x 1 ^ 2 + x 2 ^ 2 = 0 := by simp [hx1, hx2]
  unfold divP2; simp only [hp0, ↓reduceIte]
  let f : Coord5 → ℝ := fun y => -y 1 * y 2 * h11 y + (y 1 ^ 2 - y 2 ^ 2) * h12 y + y 1 * y 2 * h22 y
  have hp1 : ContDiffOn ℝ ∞ (fun y : Coord5 => y 1) (ballDomain R) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (1 : Fin 5)).contDiff.contDiffOn
  have hp2 : ContDiffOn ℝ ∞ (fun y : Coord5 => y 2) (ballDomain R) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (2 : Fin 5)).contDiff.contDiffOn
  have hf_sm : ContDiffOn ℝ ∞ f (ballDomain R) :=
    ((hp1.neg.mul hp2 |>.mul h11_sm).add ((hp1.pow 2 |>.sub (hp2.pow 2)).mul h12_sm)).add
      (hp1.mul hp2 |>.mul h22_sm)
  have hf1 : (fun t : ℝ => f (x + t • Pi.single (1 : Fin 5) (1 : ℝ))) =
      (fun t : ℝ => 1 * t ^ 2 * h12 (x + t • Pi.single (1 : Fin 5) (1 : ℝ))) := by
    ext t; simp [f, hx1, hx2]
  have hf2 : (fun t : ℝ => f (x + t • Pi.single (2 : Fin 5) (1 : ℝ))) =
      (fun t : ℝ => (-1) * t ^ 2 * h12 (x + t • Pi.single (2 : Fin 5) (1 : ℝ))) := by
    ext t; simp [f, hx1, hx2]
  have hg1 : ContDiffAt ℝ 2 (fun t : ℝ => h12 (x + t • Pi.single (1 : Fin 5) (1 : ℝ))) 0 :=
    ContDiffAt.comp 0
      (by simpa using (h12_sm.contDiffAt ((isOpen_ballDomain R).mem_nhds hx)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hg2 : ContDiffAt ℝ 2 (fun t : ℝ => h12 (x + t • Pi.single (2 : Fin 5) (1 : ℝ))) 0 :=
    ContDiffAt.comp 0
      (by simpa using (h12_sm.contDiffAt ((isOpen_ballDomain R).mem_nhds hx)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hlap0 : laplacian12 f x = 0 := by
    unfold laplacian12
    rw [dir2_eq_deriv2 (isOpen_ballDomain R) hf_sm hx 1,
        dir2_eq_deriv2 (isOpen_ballDomain R) hf_sm hx 2,
        hf1, hf2, second_deriv_c_tSq_mul hg1, second_deriv_c_tSq_mul hg2]
    simp
  change (1 / 4 : ℝ) * laplacian12 f x = 0; rw [hlap0, mul_zero]

/-- Value at `0` of `divP2` applied to `y 2 ^ 2 * g11 y - 2 * y 1 * y 2 * g12 y + y 1 ^ 2 * g22 y`. -/
theorem divP2_quad_at_zero_ball {R : ℝ} (hR : 0 < R) {g11 g12 g22 : Coord5 → ℝ}
    (h11_sm : ContDiffOn ℝ ∞ g11 (ballDomain R))
    (h12_sm : ContDiffOn ℝ ∞ g12 (ballDomain R))
    (h22_sm : ContDiffOn ℝ ∞ g22 (ballDomain R)) :
    divP2 (fun y => y 2 ^ 2 * g11 y - 2 * y 1 * y 2 * g12 y + y 1 ^ 2 * g22 y) 0 =
      (g11 0 + g22 0) / 2 := by
  have h0 : (0 : Coord5) ∈ ballDomain R := mem_ballDomain_zero hR
  unfold divP2; simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, ↓reduceIte]
  let f : Coord5 → ℝ := fun y => y 2 ^ 2 * g11 y - 2 * y 1 * y 2 * g12 y + y 1 ^ 2 * g22 y
  have hp1 : ContDiffOn ℝ ∞ (fun y : Coord5 => y 1) (ballDomain R) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (1 : Fin 5)).contDiff.contDiffOn
  have hp2 : ContDiffOn ℝ ∞ (fun y : Coord5 => y 2) (ballDomain R) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (2 : Fin 5)).contDiff.contDiffOn
  have hf_sm : ContDiffOn ℝ ∞ f (ballDomain R) :=
    (((hp2.pow 2).mul h11_sm).sub ((contDiffOn_const.mul hp1 |>.mul hp2).mul h12_sm)).add
      ((hp1.pow 2).mul h22_sm)
  have hf1 : (fun t : ℝ => f (0 + t • Pi.single (1 : Fin 5) (1 : ℝ))) =
      (fun t : ℝ => 1 * t ^ 2 * g22 (0 + t • Pi.single (1 : Fin 5) (1 : ℝ))) := by
    ext t; simp [f]
  have hf2 : (fun t : ℝ => f (0 + t • Pi.single (2 : Fin 5) (1 : ℝ))) =
      (fun t : ℝ => 1 * t ^ 2 * g11 (0 + t • Pi.single (2 : Fin 5) (1 : ℝ))) := by
    ext t; simp [f]
  have hg22 : ContDiffAt ℝ 2 (fun t : ℝ => g22 (0 + t • Pi.single (1 : Fin 5) (1 : ℝ))) 0 :=
    ContDiffAt.comp 0
      (by simpa using (h22_sm.contDiffAt ((isOpen_ballDomain R).mem_nhds h0)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hg11 : ContDiffAt ℝ 2 (fun t : ℝ => g11 (0 + t • Pi.single (2 : Fin 5) (1 : ℝ))) 0 :=
    ContDiffAt.comp 0
      (by simpa using (h11_sm.contDiffAt ((isOpen_ballDomain R).mem_nhds h0)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hlap : laplacian12 f 0 = 2 * g22 0 + 2 * g11 0 := by
    unfold laplacian12
    rw [dir2_eq_deriv2 (isOpen_ballDomain R) hf_sm h0 1,
        dir2_eq_deriv2 (isOpen_ballDomain R) hf_sm h0 2,
        hf1, hf2, second_deriv_c_tSq_mul hg22, second_deriv_c_tSq_mul hg11]
    simp
  change (1 / 4 : ℝ) * laplacian12 f 0 = (g11 0 + g22 0) / 2
  rw [hlap]; ring

theorem divQ2_mul_q0Sq_ball {R : ℝ} {f : Coord5 → ℝ}
    (hf_zero : ∀ y ∈ ballDomain R, y 3 = 0 → y 4 = 0 → f y = 0)
    {x : Coord5} (hx : x ∈ ballDomain R) :
    (x 3 ^ 2 + x 4 ^ 2) * divQ2 f x = f x := by
  have hsz : ∀ y ∈ ballDomain R, y 1 = 0 → y 2 = 0 → (f ∘ swapPlanes) y = 0 := fun y hy h1 h2 =>
    hf_zero (swapPlanes y) (mem_ballDomain_swapPlanes hy) h1 h2
  have h := divP2_mul_pSq_ball hsz (mem_ballDomain_swapPlanes hx)
  have hsw : swapPlanes (swapPlanes x) = x := swapPlanes.symm_apply_apply x
  have hx5 : (![x 0, x 1, x 2, x 3, x 4] : Coord5) = x := by ext i; fin_cases i <;> rfl
  simpa [divQ2, swapPlanes, hsw, hx5] using h

theorem divQ2_smooth_ball {R : ℝ} {f : Coord5 → ℝ}
    (hf_sm : ContDiffOn ℝ ∞ f (ballDomain R))
    (hf_ax : ∀ θ₁ θ₂ y, y ∈ ballDomain R → f (axialRot5 θ₁ θ₂ y) = f y)
    (hf_zero : ∀ y ∈ ballDomain R, y 3 = 0 → y 4 = 0 → f y = 0) :
    ContDiffOn ℝ ∞ (divQ2 f) (ballDomain R) := by
  have hs_sm : ContDiffOn ℝ ∞ (f ∘ swapPlanes) (ballDomain R) :=
    hf_sm.comp swapPlanes.contDiff.contDiffOn (fun _ hy => mem_ballDomain_swapPlanes hy)
  have hs_ax : ∀ θ₁ θ₂ y, y ∈ ballDomain R → (f ∘ swapPlanes) (axialRot5 θ₁ θ₂ y) = (f ∘ swapPlanes) y :=
    fun θ₁ θ₂ y hy => by
      simp only [Function.comp_apply, swapPlanes_axialRot5]
      exact hf_ax θ₂ θ₁ (swapPlanes y) (mem_ballDomain_swapPlanes hy)
  have hs_z : ∀ y ∈ ballDomain R, y 1 = 0 → y 2 = 0 → (f ∘ swapPlanes) y = 0 := fun y hy h1 h2 =>
    hf_zero (swapPlanes y) (mem_ballDomain_swapPlanes hy) h1 h2
  exact (divP2_smooth_ball hs_sm hs_ax hs_z).comp swapPlanes.contDiff.contDiffOn
    (fun _ hy => mem_ballDomain_swapPlanes hy)

theorem divQ2_axialRot5_ball {R : ℝ} {f : Coord5 → ℝ}
    (hf_sm : ContDiffOn ℝ ∞ f (ballDomain R))
    (hf_ax : ∀ θ₁ θ₂ y, y ∈ ballDomain R → f (axialRot5 θ₁ θ₂ y) = f y)
    (θ₁ θ₂ : ℝ) {x : Coord5} (hx : x ∈ ballDomain R) :
    divQ2 f (axialRot5 θ₁ θ₂ x) = divQ2 f x := by
  have hs_sm : ContDiffOn ℝ ∞ (f ∘ swapPlanes) (ballDomain R) :=
    hf_sm.comp swapPlanes.contDiff.contDiffOn (fun _ hy => mem_ballDomain_swapPlanes hy)
  have hs_ax : ∀ a b y, y ∈ ballDomain R → (f ∘ swapPlanes) (axialRot5 a b y) = (f ∘ swapPlanes) y :=
    fun a b y hy => by
      simp only [Function.comp_apply, swapPlanes_axialRot5]
      exact hf_ax b a (swapPlanes y) (mem_ballDomain_swapPlanes hy)
  unfold divQ2; rw [swapPlanes_axialRot5]
  exact divP2_axialRot5_ball hs_sm hs_ax θ₂ θ₁ (mem_ballDomain_swapPlanes hx)

theorem divQ2_timeShift5_ball {R : ℝ} {f : Coord5 → ℝ}
    (hf_t : ∀ s y, y ∈ ballDomain R → f (timeShift5 s y) = f y)
    (s : ℝ) {x : Coord5} (hx : x ∈ ballDomain R) :
    divQ2 f (timeShift5 s x) = divQ2 f x := by
  have hs_t : ∀ t y, y ∈ ballDomain R → (f ∘ swapPlanes) (timeShift5 t y) = (f ∘ swapPlanes) y :=
    fun t y hy => by
      simp only [Function.comp_apply, swapPlanes_timeShift5]
      exact hf_t t (swapPlanes y) (mem_ballDomain_swapPlanes hy)
  unfold divQ2; rw [swapPlanes_timeShift5]
  exact divP2_timeShift5_ball hs_t s (mem_ballDomain_swapPlanes hx)

theorem divQ2_zero_of_zero_p_ball {R : ℝ} {f : Coord5 → ℝ}
    (hf_sm : ContDiffOn ℝ ∞ f (ballDomain R))
    (hf_zero_p : ∀ y ∈ ballDomain R, y 1 = 0 → y 2 = 0 → f y = 0)
    {x : Coord5} (hx : x ∈ ballDomain R) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    divQ2 f x = 0 := by
  have hs_sm : ContDiffOn ℝ ∞ (f ∘ swapPlanes) (ballDomain R) :=
    hf_sm.comp swapPlanes.contDiff.contDiffOn (fun _ hy => mem_ballDomain_swapPlanes hy)
  have hs_z : ∀ y ∈ ballDomain R, y 3 = 0 → y 4 = 0 → (f ∘ swapPlanes) y = 0 := fun y hy h3 h4 =>
    hf_zero_p (swapPlanes y) (mem_ballDomain_swapPlanes hy) h3 h4
  exact divP2_zero_of_zero_q0_ball hs_sm hs_z (mem_ballDomain_swapPlanes hx) h1 h2

/-! ## Section 2: Raw 5D Corner Map, Metric Pullback, `Gtilde1_cor`, `Mtilde1_cor` & `A_cor` -/

/-- Projection `Coord5 →L[ℝ] Coord4` dropping the time coordinate `x 0`. -/
def dropTime : Coord5 →L[ℝ] Coord4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ![x 1, x 2, x 3, x 4]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

theorem dropTime_sq_sum (x : Coord5) :
    ∑ i : Fin 4, dropTime x i ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
  simp [dropTime, Fin.sum_univ_four]

theorem dropTime_ballDomain {R : ℝ} {x : Coord5} (hx : x ∈ ballDomain R) :
    ∑ i : Fin 4, dropTime x i ^ 2 < R ^ 2 := by
  have hR_pos : 0 < R := lt_of_le_of_lt (spatialRadius_nonneg x) hx
  rw [dropTime_sq_sum, ← spatialRadius_sq]
  exact sq_lt_sq' (by linarith [spatialRadius_nonneg x, hR_pos]) hx

theorem dropTime_timeShift5 (s : ℝ) (x : Coord5) : dropTime (timeShift5 s x) = dropTime x := by
  ext i; fin_cases i <;> simp [dropTime, timeShift5]

theorem dropTime_axialRot5 (θL θR : ℝ) (x : Coord5) :
    dropTime (axialRot5 θL θR x) = rotCoord4 θL θR (dropTime x) := by
  ext i; fin_cases i <;> simp [dropTime, axialRot5, rotCoord4]

/-- Raw 5D corner coordinate map built from a `RawAxisCornerChart S q₀ vL vR`:
`cornerRawMap C x = S.stationFlow (x 0) (S.sliceMarking.map (C.sliceMap ![x 1, x 2, x 3, x 4]))`. -/
def cornerRawMap {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x : Coord5) : S.M :=
  S.stationFlow (x 0) (S.sliceMarking.map (C.sliceMap (dropTime x)))

theorem cornerRawMap_zero {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) :
    cornerRawMap C 0 = S.sliceMarking.map q₀ := by
  simp [cornerRawMap, C.sliceMap_zero, S.station_zero]

theorem cornerRawMap_mem_exterior {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    {vL vR : ℤ × ℤ} (C : RawAxisCornerChart S q₀ vL vR) (x : Coord5) :
    cornerRawMap C x ∈ S.exterior :=
  stationFlow_mem_exterior S (x 0) (S.sliceMarking_range ▸ Set.mem_range_self _).2

theorem cornerRawMap_smooth {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) :
    ContMDiffOn 𝓘(ℝ, Coord5) IC₅ ∞ (cornerRawMap C) (ballDomain C.r_euc) := by
  have h1 : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord4) ∞ (C.sliceMap ∘ dropTime) (ballDomain C.r_euc) :=
    C.sliceMap_smooth.comp dropTime.contDiff.contMDiff.contMDiffOn
      (fun _ hx => dropTime_ballDomain hx)
  have h2 : ContMDiffOn 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) ∞
      (fun x : Coord5 => (x 0, C.sliceMap (dropTime x))) (ballDomain C.r_euc) :=
    (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (0 : Fin 5)).contMDiff.contMDiffOn.prodMk h1
  have hsf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) IC₅ ∞ (sliceFlow S) := by
    have h := sliceFlow_smooth S
    rwa [← modelWithCornersSelf_prod] at h
  change ContMDiffOn 𝓘(ℝ, Coord5) IC₅ ∞
    (sliceFlow S ∘ fun x : Coord5 => (x 0, C.sliceMap (dropTime x))) (ballDomain C.r_euc)
  exact hsf.comp_contMDiffOn h2

theorem cornerRawMap_timeShift5 {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    {vL vR : ℤ × ℤ} (C : RawAxisCornerChart S q₀ vL vR) (s : ℝ) (x : Coord5) :
    cornerRawMap C (timeShift5 s x) = S.stationFlow s (cornerRawMap C x) := by
  unfold cornerRawMap
  rw [dropTime_timeShift5]
  have h0 : timeShift5 s x 0 = s + x 0 := by simp [timeShift5]; ring
  rw [h0, S.station_add]

theorem cornerRawMap_axialRot5 {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    {vL vR : ℤ × ℤ} (C : RawAxisCornerChart S q₀ vL vR) (θL θR : ℝ) {x : Coord5}
    (hx : x ∈ ballDomain C.r_euc) :
    cornerRawMap C (axialRot5 θL θR x) =
      S.axialFlow ((vL.1 : ℝ) * θL + (vR.1 : ℝ) * θR) ((vL.2 : ℝ) * θL + (vR.2 : ℝ) * θR)
        (cornerRawMap C x) := by
  unfold cornerRawMap
  rw [dropTime_axialRot5, ← C.sliceMap_equiv θL θR (dropTime x) (dropTime_ballDomain hx),
    sliceMarking_axialSlice, show axialRot5 θL θR x 0 = x 0 from rfl, S.flow_comm]

theorem cornerRawMap_bijective {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    {vL vR : ℤ × ℤ} (C : RawAxisCornerChart S q₀ vL vR) {x : Coord5}
    (hx : x ∈ ballDomain C.r_euc) :
    Function.Bijective (mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x) := by
  let lift : Coord5 → ℝ × S.SliceInt := fun y => (y 0, C.sliceMap (dropTime y))
  have hlift_sm : ContMDiffOn 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) ∞ lift (ballDomain C.r_euc) :=
    (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (0 : Fin 5)).contMDiff.contMDiffOn.prodMk
      (C.sliceMap_smooth.comp dropTime.contDiff.contMDiff.contMDiffOn
        (fun _ hy => dropTime_ballDomain hy))
  have hlift_md : MDifferentiableAt 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) lift x :=
    (hlift_sm.contMDiffAt ((isOpen_ballDomain C.r_euc).mem_nhds hx)).mdifferentiableAt (by simp)
  have hsf_md : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) IC₅ (sliceFlow S) (lift x) := by
    have hsf := sliceFlow_smooth S
    rw [← modelWithCornersSelf_prod] at hsf
    exact hsf.mdifferentiable (by simp) (lift x)
  have hcomp : mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x =
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) IC₅ (sliceFlow S) (lift x)).comp
        (mfderiv 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) lift x) :=
    mfderiv_comp x hsf_md hlift_md
  have hsf_bij : Function.Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) IC₅ (sliceFlow S) (lift x)) := by
    have h := mfderiv_sliceFlow_bijective S (lift x)
    rwa [← modelWithCornersSelf_prod] at h
  have hlift_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) lift x) := by
    have hsl_md : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) C.sliceMap (dropTime x) :=
      (C.sliceMap_smooth.contMDiffAt ((isOpen_lt (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).pow 2) continuous_const).mem_nhds (dropTime_ballDomain hx))).mdifferentiableAt (by simp)
    have hmd1 : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) (fun y : Coord5 => y 0) x :=
      ((contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (0 : Fin 5)).contMDiff (n := ∞)).mdifferentiable (by simp) x
    have hmd2 : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord4) (C.sliceMap ∘ dropTime) x :=
      hsl_md.comp x dropTime.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    have hprod_eq := mfderiv_prodMk hmd1 hmd2
    have hcomp2 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord4) (C.sliceMap ∘ dropTime) x =
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) C.sliceMap (dropTime x)).comp
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord4) dropTime x) :=
      mfderiv_comp x hsl_md dropTime.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    have hdt_eq : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord4) dropTime x = dropTime :=
      dropTime.hasFDerivAt.hasMFDerivAt.mfderiv
    have hp0_eq : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) (fun y : Coord5 => y 0) x =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (0 : Fin 5) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (0 : Fin 5)).hasFDerivAt.hasMFDerivAt.mfderiv
    have hlift_eq : lift = fun y : Coord5 => (y 0, (C.sliceMap ∘ dropTime) y) := rfl
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, Coord5) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) lift x) := by
      intro u v huv
      rw [hlift_eq, hprod_eq] at huv
      change (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) (fun y : Coord5 => y 0) x u,
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord4) (C.sliceMap ∘ dropTime) x u) =
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) (fun y : Coord5 => y 0) x v,
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord4) (C.sliceMap ∘ dropTime) x v) at huv
      have h1 : (u : Coord5) 0 = (v : Coord5) 0 := by
        have hfst := congrArg Prod.fst huv
        dsimp only at hfst
        rwa [hp0_eq] at hfst
      have h2 : dropTime (u : Coord5) = dropTime (v : Coord5) := by
        have hsnd := congrArg Prod.snd huv
        dsimp only at hsnd
        rw [hcomp2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hdt_eq] at hsnd
        exact (C.sliceMap_diffeo (dropTime x) (dropTime_ballDomain hx)).1 hsnd
      exact funext fun i => by
        fin_cases i
        · exact h1
        · exact congrFun h2 0
        · exact congrFun h2 1
        · exact congrFun h2 2
        · exact congrFun h2 3
    have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Coord5) x) =
        Module.finrank ℝ (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord4)) (lift x)) := by
      change Module.finrank ℝ (Fin 5 → ℝ) = Module.finrank ℝ (ℝ × (Fin 4 → ℝ))
      simp [Module.finrank_prod]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  rw [hcomp]; exact hsf_bij.comp hlift_bij

/-- Unimodular determinant of `(vL, vR)` is `±1`, hence nonzero in `ℝ`. -/
theorem corner_det_ne_zero {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) :
    (vL.1 : ℝ) * (vR.2 : ℝ) - (vL.2 : ℝ) * (vR.1 : ℝ) ≠ 0 := by
  have hpm : vL.1 * vR.2 - vL.2 * vR.1 = 1 ∨ vL.1 * vR.2 - vL.2 * vR.1 = -1 := by
    have h := C.unimodular; unfold VacuumLens.index at h; exact Int.natAbs_eq_iff.mp h
  rcases hpm with h | h
  · have hr : (vL.1 : ℝ) * (vR.2 : ℝ) - (vL.2 : ℝ) * (vR.1 : ℝ) = 1 := by exact_mod_cast h
    linarith
  · have hr : (vL.1 : ℝ) * (vR.2 : ℝ) - (vL.2 : ℝ) * (vR.1 : ℝ) = -1 := by exact_mod_cast h
    linarith

/-- At the corner point `p₀ = S.sliceMarking.map q₀`, both axial Killing vectors vanish. -/
theorem corner_Φ_zero {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) :
    S.Φ₁ (S.sliceMarking.map q₀) = 0 ∧ S.Φ₂ (S.sliceMarking.map q₀) = 0 := by
  let d : ℝ := (vL.1 : ℝ) * (vR.2 : ℝ) - (vL.2 : ℝ) * (vR.1 : ℝ)
  have hd : d ≠ 0 := corner_det_ne_zero C
  have hd' : (vL.1 : ℝ) * (vR.2 : ℝ) - (vL.2 : ℝ) * (vR.1 : ℝ) ≠ 0 := hd
  have hfix : ∀ θL θR : ℝ,
      S.axialFlow ((vL.1 : ℝ) * θL + (vR.1 : ℝ) * θR) ((vL.2 : ℝ) * θL + (vR.2 : ℝ) * θR)
        (S.sliceMarking.map q₀) = S.sliceMarking.map q₀ := fun θL θR => by
    have h0 : ∑ i : Fin 4, (0 : Coord4) i ^ 2 < C.r_euc ^ 2 := by
      simp [sq_pos_of_pos C.r_euc_pos]
    have h := congrArg S.sliceMarking.map (C.sliceMap_equiv θL θR 0 h0)
    rw [sliceMarking_axialSlice, C.sliceMap_zero] at h
    have hr0 : rotCoord4 θL θR 0 = 0 := by ext i; fin_cases i <;> simp [rotCoord4]
    rw [hr0, C.sliceMap_zero] at h
    exact h
  constructor
  · have hcurve : (fun t : ℝ => S.axialFlow t 0 (S.sliceMarking.map q₀)) = fun _ => S.sliceMarking.map q₀ := by
      funext t
      have h1 : (vL.1 : ℝ) * ((vR.2 : ℝ) * t / d) + (vR.1 : ℝ) * (-(vL.2 : ℝ) * t / d) = t := by
        dsimp only [d]; field_simp [hd']; ring
      have h2 : (vL.2 : ℝ) * ((vR.2 : ℝ) * t / d) + (vR.2 : ℝ) * (-(vL.2 : ℝ) * t / d) = 0 := by
        dsimp only [d]; field_simp [hd']; ring
      simpa only [h1, h2] using hfix ((vR.2 : ℝ) * t / d) (-(vL.2 : ℝ) * t / d)
    rw [S.Φ₁_gen, hcurve, mfderiv_const]; rfl
  · have hcurve : (fun t : ℝ => S.axialFlow 0 t (S.sliceMarking.map q₀)) = fun _ => S.sliceMarking.map q₀ := by
      funext t
      have h1 : (vL.1 : ℝ) * (-(vR.1 : ℝ) * t / d) + (vR.1 : ℝ) * ((vL.1 : ℝ) * t / d) = 0 := by
        dsimp only [d]; field_simp [hd']; ring
      have h2 : (vL.2 : ℝ) * (-(vR.1 : ℝ) * t / d) + (vR.2 : ℝ) * ((vL.1 : ℝ) * t / d) = t := by
        dsimp only [d]; field_simp [hd']; ring
      simpa only [h1, h2] using hfix (-(vR.1 : ℝ) * t / d) ((vL.1 : ℝ) * t / d)
    rw [S.Φ₂_gen, hcurve, mfderiv_const]; rfl

/-- Constant unimodular `3 × 3` change-of-basis matrix relating `(Kcoord 0, Kcoord 1, Kcoord 2)`
to `(T, Φ₁, Φ₂)`. -/
def cornerBasisMat (vL vR : ℤ × ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     0, (vL.1 : ℝ), (vR.1 : ℝ);
     0, (vL.2 : ℝ), (vR.2 : ℝ)]

theorem cornerBasisMat_det (vL vR : ℤ × ℤ) :
    (cornerBasisMat vL vR).det = (vL.1 : ℝ) * (vR.2 : ℝ) - (vL.2 : ℝ) * (vR.1 : ℝ) := by
  simp [cornerBasisMat, Matrix.det_fin_three]; ring

theorem mfderiv_cornerRawMap_Kcoord {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    {vL vR : ℤ × ℤ} (C : RawAxisCornerChart S q₀ vL vR) {x : Coord5}
    (hx : x ∈ ballDomain C.r_euc) (r : Fin 3) :
    mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x (Kcoord r x) =
      ∑ m : Fin 3, cornerBasisMat vL vR m r • killingFieldM S m (cornerRawMap C x) := by
  have hmd_e : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x :=
    ((cornerRawMap_smooth C).contMDiffAt ((isOpen_ballDomain C.r_euc).mem_nhds hx)).mdifferentiableAt (by simp)
  have hlin_comb : ∀ c₁ c₂ : ℝ,
      mfderiv 𝓘(ℝ, ℝ) IC₅ (fun t => S.axialFlow (c₁ * t) (c₂ * t) (cornerRawMap C x)) 0 (1 : ℝ) =
        c₁ • S.Φ₁ (cornerRawMap C x) + c₂ • S.Φ₂ (cornerRawMap C x) := fun c₁ c₂ => by
    let p0 : ℝ × ℝ := (0, 0)
    have hact_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IC₅ ∞
        (fun a : ℝ × ℝ => S.axialFlow a.1 a.2 (cornerRawMap C x)) :=
      S.axial_smooth.comp (contMDiff_id.prodMk contMDiff_const)
    have hline_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun t : ℝ => (c₁ * t, c₂ * t)) :=
      ((contDiff_const (c := c₁) (n := ∞)).mul contDiff_id).contMDiff.prodMk
        ((contDiff_const (c := c₂) (n := ∞)).mul contDiff_id).contMDiff
    have hc := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I'' := IC₅) (0 : ℝ)
      (hact_sm.mdifferentiable (by simp) _) (hline_sm.mdifferentiable (by simp) 0) (1 : ℝ)
    have hv : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (c₁ * t, c₂ * t)) 0 (1 : ℝ) =
        ((c₁, c₂) : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (c₁ * 0, c₂ * 0)) := by
      have hm1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => c₁ * t) 0 :=
        ((contDiff_const (c := c₁) (n := ∞)).mul contDiff_id).contMDiff.mdifferentiable (by simp) 0
      have hm2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => c₂ * t) 0 :=
        ((contDiff_const (c := c₂) (n := ∞)).mul contDiff_id).contMDiff.mdifferentiable (by simp) 0
      have hfd1 : HasDerivAt (fun t : ℝ => c₁ * t) c₁ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul c₁
      have hfd2 : HasDerivAt (fun t : ℝ => c₂ * t) c₂ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul c₂
      rw [mfderiv_prodMk hm1 hm2]
      change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => c₁ * t) 0 (1 : ℝ),
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => c₂ * t) 0 (1 : ℝ)) = (c₁, c₂)
      rw [hfd1.hasFDerivAt.hasMFDerivAt.mfderiv, hfd2.hasFDerivAt.hasMFDerivAt.mfderiv]
      change ((1 : ℝ) • c₁, (1 : ℝ) • c₂) = (c₁, c₂)
      simp
    have hd1 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IC₅
        (fun a : ℝ × ℝ => S.axialFlow a.1 a.2 (cornerRawMap C x)) p0 ((1 : ℝ), (0 : ℝ)) =
        S.Φ₁ (cornerRawMap C x) := by
      have hm1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t) 0 :=
        mdifferentiableAt_id
      have hm2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) 0 :=
        mdifferentiableAt_const
      let u1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
      have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I'' := IC₅)
        (g := fun a : ℝ × ℝ => S.axialFlow a.1 a.2 (cornerRawMap C x))
        (f := fun t : ℝ => (t, (0 : ℝ))) (0 : ℝ)
        (hact_sm.mdifferentiable (by simp) _) (hm1.prodMk hm2) u1
      have hv1 : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (t, (0 : ℝ))) 0 u1 =
          ((1 : ℝ), (0 : ℝ)) := by
        rw [mfderiv_prodMk hm1 hm2]
        change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t) 0 u1,
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) 0 u1) = ((1 : ℝ), (0 : ℝ))
        have hd_id : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t) 0 u1 = (1 : ℝ) := by
          change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id 0 u1 = u1
          rw [mfderiv_id]; rfl
        have hd_c : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) 0 u1 = (0 : ℝ) := by
          rw [(hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasFDerivAt.hasMFDerivAt.mfderiv]
          change (1 : ℝ) • (0 : ℝ) = 0; norm_num
        exact Prod.ext hd_id hd_c
      rw [hv1] at h1
      rw [← h1]
      change mfderiv 𝓘(ℝ, ℝ) IC₅ (fun t : ℝ => S.axialFlow t 0 (cornerRawMap C x)) 0 (1 : ℝ) =
        S.Φ₁ (cornerRawMap C x)
      exact (S.Φ₁_gen (cornerRawMap C x)).symm
    have hd2 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IC₅
        (fun a : ℝ × ℝ => S.axialFlow a.1 a.2 (cornerRawMap C x)) p0 ((0 : ℝ), (1 : ℝ)) =
        S.Φ₂ (cornerRawMap C x) := by
      have hm1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) 0 :=
        mdifferentiableAt_const
      have hm2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t) 0 :=
        mdifferentiableAt_id
      let u1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
      have h2 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I'' := IC₅)
        (g := fun a : ℝ × ℝ => S.axialFlow a.1 a.2 (cornerRawMap C x))
        (f := fun t : ℝ => ((0 : ℝ), t)) (0 : ℝ)
        (hact_sm.mdifferentiable (by simp) _) (hm1.prodMk hm2) u1
      have hv2 : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => ((0 : ℝ), t)) 0 u1 =
          ((0 : ℝ), (1 : ℝ)) := by
        rw [mfderiv_prodMk hm1 hm2]
        change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) 0 u1,
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t) 0 u1) = ((0 : ℝ), (1 : ℝ))
        have hd_c : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) 0 u1 = (0 : ℝ) := by
          rw [(hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasFDerivAt.hasMFDerivAt.mfderiv]
          change (1 : ℝ) • (0 : ℝ) = 0; norm_num
        have hd_id : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t) 0 u1 = (1 : ℝ) := by
          change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id 0 u1 = u1
          rw [mfderiv_id]; rfl
        exact Prod.ext hd_c hd_id
      rw [hv2] at h2
      rw [← h2]
      change mfderiv 𝓘(ℝ, ℝ) IC₅ (fun t : ℝ => S.axialFlow 0 t (cornerRawMap C x)) 0 (1 : ℝ) =
        S.Φ₂ (cornerRawMap C x)
      exact (S.Φ₂_gen (cornerRawMap C x)).symm
    change mfderiv 𝓘(ℝ, ℝ) IC₅ ((fun a : ℝ × ℝ => S.axialFlow a.1 a.2 (cornerRawMap C x)) ∘
        fun t : ℝ => (c₁ * t, c₂ * t)) 0 (1 : ℝ) = _
    rw [hc, hv]
    have hp0_eq : (c₁ * 0, c₂ * 0) = p0 := by simp [p0]
    let D := mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IC₅ (fun a : ℝ × ℝ => S.axialFlow a.1 a.2 (cornerRawMap C x)) p0
    let e1 : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p0 := ((1 : ℝ), (0 : ℝ))
    let e2 : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p0 := ((0 : ℝ), (1 : ℝ))
    have hD_eq : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IC₅
        (fun a : ℝ × ℝ => S.axialFlow a.1 a.2 (cornerRawMap C x)) (c₁ * 0, c₂ * 0) (c₁, c₂) =
        D (c₁ • e1 + c₂ • e2) := by
      have hdecomp : ((c₁, c₂) : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p0) = c₁ • e1 + c₂ • e2 :=
        Prod.ext (by change c₁ = c₁ * 1 + c₂ * 0; ring) (by change c₂ = c₁ * 0 + c₂ * 1; ring)
      have haux_p : ∀ {q : ℝ × ℝ} (_ : q = p0),
          mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IC₅
            (fun a : ℝ × ℝ => S.axialFlow a.1 a.2 (cornerRawMap C x)) q (c₁, c₂) =
          D (c₁, c₂) := by rintro _ rfl; rfl
      rw [haux_p hp0_eq, hdecomp]
    rw [hD_eq, D.map_add, D.map_smul, D.map_smul, hd1, hd2]
    rfl
  have haux_curve : ∀ (γ : ℝ → Coord5), γ 0 = x → HasDerivAt γ (Kcoord r x) 0 →
      mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x (Kcoord r x) =
        mfderiv 𝓘(ℝ, ℝ) IC₅ (cornerRawMap C ∘ γ) (0 : ℝ) (1 : ℝ) := by
    intro γ hγ0 hγd
    have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5)) (I'' := IC₅)
      (g := cornerRawMap C) (f := γ) (0 : ℝ) (by rw [hγ0]; exact hmd_e)
      hγd.differentiableAt.mdifferentiableAt (1 : ℝ)
    have hγ1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ) = Kcoord r x := by
      rw [hγd.hasFDerivAt.hasMFDerivAt.mfderiv]
      change (1 : ℝ) • Kcoord r x = Kcoord r x; exact one_smul _ _
    rw [hγ1] at hcomp
    have hpt : ∀ {y : Coord5} (_ : y = x),
        mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) y (Kcoord r x) =
          mfderiv 𝓘(ℝ, ℝ) IC₅ (cornerRawMap C ∘ γ) (0 : ℝ) (1 : ℝ) →
        mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x (Kcoord r x) =
          mfderiv 𝓘(ℝ, ℝ) IC₅ (cornerRawMap C ∘ γ) (0 : ℝ) (1 : ℝ) := by
      rintro _ rfl h; exact h
    exact hpt hγ0 hcomp.symm
  fin_cases r
  · have hγd : HasDerivAt (fun t => timeShift5 t x) (Kcoord 0 x) 0 := by
      rw [hasDerivAt_pi]; intro i; fin_cases i <;> simp [timeShift5, Kcoord]
      · simpa using (hasDerivAt_const (0 : ℝ) (x 0)).fun_add (hasDerivAt_id' (0 : ℝ))
      · exact hasDerivAt_const (0 : ℝ) (x 1)
      · exact hasDerivAt_const (0 : ℝ) (x 2)
      · exact hasDerivAt_const (0 : ℝ) (x 3)
      · exact hasDerivAt_const (0 : ℝ) (x 4)
    have h1 := haux_curve (fun t => timeShift5 t x)
      (by ext i; fin_cases i <;> simp [timeShift5]) hγd
    have hcurve : cornerRawMap C ∘ (fun t => timeShift5 t x) =
        fun t => S.stationFlow t (cornerRawMap C x) := funext fun t => cornerRawMap_timeShift5 C t x
    rw [h1, hcurve]
    change mfderiv 𝓘(ℝ, ℝ) IC₅ (fun t => S.stationFlow t (cornerRawMap C x)) 0 (1 : ℝ) =
      ∑ s : Fin 3, cornerBasisMat vL vR s 0 • killingFieldM S s (cornerRawMap C x)
    simp only [Fin.sum_univ_three, cornerBasisMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      one_smul, zero_smul, add_zero, killingFieldM]
    exact (S.T_gen (cornerRawMap C x)).symm
  · have hγd : HasDerivAt (fun t => axialRot5 t 0 x) (Kcoord 1 x) 0 := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact hasDerivAt_const (0 : ℝ) (x 0)
      · simpa [axialRot5, Kcoord] using ((Real.hasDerivAt_cos 0).mul_const (x 1)).fun_sub ((Real.hasDerivAt_sin 0).mul_const (x 2))
      · simpa [axialRot5, Kcoord] using ((Real.hasDerivAt_sin 0).mul_const (x 1)).fun_add ((Real.hasDerivAt_cos 0).mul_const (x 2))
      · simpa [axialRot5, Kcoord] using hasDerivAt_const (0 : ℝ) (x 3)
      · simpa [axialRot5, Kcoord] using hasDerivAt_const (0 : ℝ) (x 4)
    have h1 := haux_curve (fun t => axialRot5 t 0 x)
      (by ext i; fin_cases i <;> simp [axialRot5]) hγd
    have hcurve : cornerRawMap C ∘ (fun t => axialRot5 t 0 x) =
        fun t => S.axialFlow ((vL.1 : ℝ) * t) ((vL.2 : ℝ) * t) (cornerRawMap C x) :=
      funext fun t => by simpa using cornerRawMap_axialRot5 C t 0 hx
    rw [h1, hcurve]
    change mfderiv 𝓘(ℝ, ℝ) IC₅ (fun t => S.axialFlow ((vL.1 : ℝ) * t) ((vL.2 : ℝ) * t) (cornerRawMap C x)) 0 (1 : ℝ) =
      ∑ s : Fin 3, cornerBasisMat vL vR s 1 • killingFieldM S s (cornerRawMap C x)
    simp only [Fin.sum_univ_three, cornerBasisMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      zero_smul, zero_add, killingFieldM]
    exact hlin_comb (vL.1 : ℝ) (vL.2 : ℝ)
  · have hγd : HasDerivAt (fun t => axialRot5 0 t x) (Kcoord 2 x) 0 := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact hasDerivAt_const (0 : ℝ) (x 0)
      · simpa [axialRot5, Kcoord] using hasDerivAt_const (0 : ℝ) (x 1)
      · simpa [axialRot5, Kcoord] using hasDerivAt_const (0 : ℝ) (x 2)
      · simpa [axialRot5, Kcoord] using ((Real.hasDerivAt_cos 0).mul_const (x 3)).fun_sub ((Real.hasDerivAt_sin 0).mul_const (x 4))
      · simpa [axialRot5, Kcoord] using ((Real.hasDerivAt_sin 0).mul_const (x 3)).fun_add ((Real.hasDerivAt_cos 0).mul_const (x 4))
    have h1 := haux_curve (fun t => axialRot5 0 t x)
      (by ext i; fin_cases i <;> simp [axialRot5]) hγd
    have hcurve : cornerRawMap C ∘ (fun t => axialRot5 0 t x) =
        fun t => S.axialFlow ((vR.1 : ℝ) * t) ((vR.2 : ℝ) * t) (cornerRawMap C x) :=
      funext fun t => by simpa using cornerRawMap_axialRot5 C 0 t hx
    rw [h1, hcurve]
    change mfderiv 𝓘(ℝ, ℝ) IC₅ (fun t => S.axialFlow ((vR.1 : ℝ) * t) ((vR.2 : ℝ) * t) (cornerRawMap C x)) 0 (1 : ℝ) =
      ∑ s : Fin 3, cornerBasisMat vL vR s 2 • killingFieldM S s (cornerRawMap C x)
    simp only [Fin.sum_univ_three, cornerBasisMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      zero_smul, zero_add, killingFieldM]
    exact hlin_comb (vR.1 : ℝ) (vR.2 : ℝ)

/-- Pullback metric bilinear form on `Coord5` via `cornerRawMap C`. -/
def gCorner {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x u v : Coord5) : ℝ :=
  S.g.form (cornerRawMap C x)
    (mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x u)
    (mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x v)

/-- Pullback metric matrix entries `gCornerMat C x i j`. -/
def gCornerMat {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x : Coord5) (i j : Fin 5) : ℝ :=
  gCorner C x (Pi.single i 1) (Pi.single j 1)

theorem gCorner_symm {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x u v : Coord5) :
    gCorner C x u v = gCorner C x v u :=
  S.g.symmetric _ _ _

theorem gCornerMat_symm {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x : Coord5) (i j : Fin 5) :
    gCornerMat C x i j = gCornerMat C x j i :=
  gCorner_symm C x _ _

theorem gCorner_bilin {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x u v : Coord5) :
    gCorner C x u v = ∑ i : Fin 5, ∑ j : Fin 5, u i * v j * gCornerMat C x i j := by
  let D : Coord5 →L[ℝ] TangentSpace IC₅ (cornerRawMap C x) := mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x
  have hu : u = ∑ i : Fin 5, u i • Pi.single i (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  have hv : v = ∑ j : Fin 5, v j • Pi.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  change S.g.form (cornerRawMap C x) (D u) (D v) =
    ∑ i : Fin 5, ∑ j : Fin 5, u i * v j * S.g.form (cornerRawMap C x) (D (Pi.single i 1)) (D (Pi.single j 1))
  conv_lhs => rw [hu, hv]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem gCorner_zero_left {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x v : Coord5) :
    gCorner C x 0 v = 0 := by
  let D : Coord5 →L[ℝ] TangentSpace IC₅ (cornerRawMap C x) := mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x
  change S.g.form (cornerRawMap C x) (D 0) (D v) = 0
  rw [map_zero, map_zero]; rfl

theorem gCorner_zero_right {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x u : Coord5) :
    gCorner C x u 0 = 0 := by
  let D : Coord5 →L[ℝ] TangentSpace IC₅ (cornerRawMap C x) := mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x
  change S.g.form (cornerRawMap C x) (D u) (D 0) = 0
  rw [map_zero, map_zero]

theorem gCorner_add_left {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x u₁ u₂ v : Coord5) :
    gCorner C x (u₁ + u₂) v = gCorner C x u₁ v + gCorner C x u₂ v := by
  let D : Coord5 →L[ℝ] TangentSpace IC₅ (cornerRawMap C x) := mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x
  change S.g.form (cornerRawMap C x) (D (u₁ + u₂)) (D v) =
    S.g.form (cornerRawMap C x) (D u₁) (D v) + S.g.form (cornerRawMap C x) (D u₂) (D v)
  simp only [map_add, _root_.add_apply]

theorem gCorner_add_right {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x u v₁ v₂ : Coord5) :
    gCorner C x u (v₁ + v₂) = gCorner C x u v₁ + gCorner C x u v₂ := by
  let D : Coord5 →L[ℝ] TangentSpace IC₅ (cornerRawMap C x) := mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x
  change S.g.form (cornerRawMap C x) (D u) (D (v₁ + v₂)) =
    S.g.form (cornerRawMap C x) (D u) (D v₁) + S.g.form (cornerRawMap C x) (D u) (D v₂)
  simp only [map_add]

theorem gCorner_sub_right {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x u v₁ v₂ : Coord5) :
    gCorner C x u (v₁ - v₂) = gCorner C x u v₁ - gCorner C x u v₂ := by
  let D : Coord5 →L[ℝ] TangentSpace IC₅ (cornerRawMap C x) := mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x
  change S.g.form (cornerRawMap C x) (D u) (D (v₁ - v₂)) =
    S.g.form (cornerRawMap C x) (D u) (D v₁) - S.g.form (cornerRawMap C x) (D u) (D v₂)
  simp only [map_sub]

theorem gCorner_smul_left {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x : Coord5) (c : ℝ) (u v : Coord5) :
    gCorner C x (c • u) v = c * gCorner C x u v := by
  let D : Coord5 →L[ℝ] TangentSpace IC₅ (cornerRawMap C x) := mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x
  change S.g.form (cornerRawMap C x) (D (c • u)) (D v) = c * S.g.form (cornerRawMap C x) (D u) (D v)
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]

theorem gCorner_smul_right {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x : Coord5) (c : ℝ) (u v : Coord5) :
    gCorner C x u (c • v) = c * gCorner C x u v := by
  let D : Coord5 →L[ℝ] TangentSpace IC₅ (cornerRawMap C x) := mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x
  change S.g.form (cornerRawMap C x) (D u) (D (c • v)) = c * S.g.form (cornerRawMap C x) (D u) (D v)
  simp only [map_smul, smul_eq_mul]

theorem gCorner_sum_right {ι : Type} {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    {vL vR : ℤ × ℤ} (C : RawAxisCornerChart S q₀ vL vR) (x u : Coord5) (s : Finset ι)
    (f : ι → Coord5) :
    gCorner C x u (∑ k ∈ s, f k) = ∑ k ∈ s, gCorner C x u (f k) := by
  let D : Coord5 →L[ℝ] TangentSpace IC₅ (cornerRawMap C x) := mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x
  change S.g.form (cornerRawMap C x) (D u) (D (∑ k ∈ s, f k)) =
    ∑ k ∈ s, S.g.form (cornerRawMap C x) (D u) (D (f k))
  simp only [map_sum]

theorem gCornerMat_smooth {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun x => gCornerMat C x i j) (ballDomain C.r_euc) := by
  intro x hx
  have hAt : ContMDiffAt 𝓘(ℝ, Coord5) IC₅ ∞ (cornerRawMap C) x :=
    (cornerRawMap_smooth C).contMDiffAt ((isOpen_ballDomain C.r_euc).mem_nhds hx)
  have hvel : ∀ k : Fin 5, ContMDiffAt 𝓘(ℝ, Coord5) IC₅.tangent ∞
      (fun y => TotalSpace.mk' Coord5 (cornerRawMap C y)
        (mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) y (Pi.single k 1))) x := fun k => by
    let s : ∀ y : Coord5, TangentSpace 𝓘(ℝ, Coord5) y := fun _ => Pi.single k (1 : ℝ)
    have ht : ContMDiffAt (𝓘(ℝ, Coord5)).tangent IC₅.tangent ∞
        (tangentMap 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C)) (TotalSpace.mk' Coord5 x (s x)) :=
      hAt.contMDiffAt_tangentMap (X := TotalSpace.mk' Coord5 x (s x)) (by simp)
    have hsec : ContMDiffAt 𝓘(ℝ, Coord5) (𝓘(ℝ, Coord5)).tangent ∞
        (fun y : Coord5 => (TotalSpace.mk' Coord5 y (s y) :
          TangentBundle 𝓘(ℝ, Coord5) Coord5)) x := by
      rw [Bundle.contMDiffAt_section]
      have htriv : (fun y : Coord5 => (trivializationAt Coord5 (TangentSpace 𝓘(ℝ, Coord5)) x
          (TotalSpace.mk' Coord5 y (s y) :
            TangentBundle 𝓘(ℝ, Coord5) Coord5)).2) = fun _ => Pi.single k 1 := by
        funext y; simp [s]
      rw [htriv]; exact contMDiffAt_const
    exact ht.comp x hsec
  have hform : ContMDiffAt 𝓘(ℝ, Coord5)
      (𝓘(ℝ, Coord5).prod 𝓘(ℝ, Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ)) ∞
      (fun y => TotalSpace.mk' (Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ)
        (E := fun p : S.M => TangentSpace 𝓘(ℝ, Coord5) p →L[ℝ] TangentSpace 𝓘(ℝ, Coord5) p →L[ℝ] ℝ)
        (cornerRawMap C y) (S.g.form (cornerRawMap C y))) x :=
    (S.g.smooth_form (cornerRawMap C x)).comp x hAt
  have htot := ContMDiffAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : S.M => ℝ)
    hform (hvel i) (hvel j)
  have hsc : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun y => gCornerMat C y i j) x :=
    (contMDiffAt_totalSpace.mp htot).2
  exact (contMDiffAt_iff_contDiffAt.mp hsc).contDiffWithinAt

theorem gCorner_timeShift5 {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (s : ℝ) {x : Coord5} (hx : x ∈ ballDomain C.r_euc)
    (u v : Coord5) :
    gCorner C (timeShift5 s x) u v = gCorner C x u v := by
  have hev : (cornerRawMap C ∘ timeShift5 s) =ᶠ[𝓝 x] (S.stationFlow s ∘ cornerRawMap C) :=
    Filter.Eventually.of_forall fun y => cornerRawMap_timeShift5 C s y
  have hts_fd : HasFDerivAt (timeShift5 s) (ContinuousLinearMap.id ℝ Coord5) x := by
    change HasFDerivAt (fun y : Coord5 => y + s • Pi.single 0 1) _ x
    exact (hasFDerivAt_id x).add_const _
  have hmd_e1 : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) (timeShift5 s x) :=
    ((cornerRawMap_smooth C).contMDiffAt ((isOpen_ballDomain C.r_euc).mem_nhds
      (mem_ballDomain_timeShift5 s hx))).mdifferentiableAt (by simp)
  have hmd_e0 : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x :=
    ((cornerRawMap_smooth C).contMDiffAt ((isOpen_ballDomain C.r_euc).mem_nhds hx)).mdifferentiableAt (by simp)
  have hL : ∀ w : Coord5,
      mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C ∘ timeShift5 s) x w =
        mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) (timeShift5 s x) w := fun w => by
    rw [mfderiv_comp_apply x hmd_e1 hts_fd.differentiableAt.mdifferentiableAt w]
    congr 1; rw [mfderiv_eq_fderiv, hts_fd.fderiv]; rfl
  have hR : ∀ w : Coord5,
      mfderiv 𝓘(ℝ, Coord5) IC₅ (S.stationFlow s ∘ cornerRawMap C) x w =
        mfderiv IC₅ IC₅ (S.stationFlow s) (cornerRawMap C x)
          (mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x w) := fun w =>
    mfderiv_comp_apply x ((stationFlow_contMDiff S s).mdifferentiable (by simp) _) hmd_e0 w
  unfold gCorner
  rw [← hL u, ← hL v]
  change S.g.form ((cornerRawMap C ∘ timeShift5 s) x) _ _ = _
  rw [metric_eq_of_eventuallyEq S hev u v, hR u, hR v]
  exact S.station_isom s (cornerRawMap C x) _ _

theorem gCorner_axialRot5 {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (θL θR : ℝ) {x : Coord5} (hx : x ∈ ballDomain C.r_euc)
    (u v : Coord5) :
    gCorner C (axialRot5 θL θR x) (axialRot5 θL θR u) (axialRot5 θL θR v) = gCorner C x u v := by
  let α₁ : ℝ := (vL.1 : ℝ) * θL + (vR.1 : ℝ) * θR
  let α₂ : ℝ := (vL.2 : ℝ) * θL + (vR.2 : ℝ) * θR
  have hev : (cornerRawMap C ∘ axialRot5 θL θR) =ᶠ[𝓝 x] (S.axialFlow α₁ α₂ ∘ cornerRawMap C) := by
    filter_upwards [(isOpen_ballDomain C.r_euc).mem_nhds hx] with y hy
    exact cornerRawMap_axialRot5 C θL θR hy
  have hA_fd : HasFDerivAt (axialRot5 θL θR) (axialRot5CLM θL θR).toContinuousLinearMap x :=
    (axialRot5CLM θL θR).toContinuousLinearMap.hasFDerivAt
  have hmd_e1 : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) (axialRot5 θL θR x) :=
    ((cornerRawMap_smooth C).contMDiffAt ((isOpen_ballDomain C.r_euc).mem_nhds
      (mem_ballDomain_axialRot5 θL θR hx))).mdifferentiableAt (by simp)
  have hmd_e0 : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x :=
    ((cornerRawMap_smooth C).contMDiffAt ((isOpen_ballDomain C.r_euc).mem_nhds hx)).mdifferentiableAt (by simp)
  have hL : ∀ w : Coord5,
      mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C ∘ axialRot5 θL θR) x w =
        mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) (axialRot5 θL θR x) (axialRot5 θL θR w) := fun w => by
    have hAw : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axialRot5 θL θR) x w = axialRot5 θL θR w := by
      rw [mfderiv_eq_fderiv, hA_fd.fderiv]; rfl
    rw [mfderiv_comp_apply x hmd_e1 hA_fd.differentiableAt.mdifferentiableAt w, hAw]
  have hR : ∀ w : Coord5,
      mfderiv 𝓘(ℝ, Coord5) IC₅ (S.axialFlow α₁ α₂ ∘ cornerRawMap C) x w =
        mfderiv IC₅ IC₅ (S.axialFlow α₁ α₂) (cornerRawMap C x)
          (mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x w) := fun w =>
    mfderiv_comp_apply x ((axialFlow_contMDiff S α₁ α₂).mdifferentiable (by simp) _) hmd_e0 w
  unfold gCorner
  rw [← hL u, ← hL v]
  change S.g.form ((cornerRawMap C ∘ axialRot5 θL θR) x) _ _ = _
  rw [metric_eq_of_eventuallyEq S hev u v, hR u, hR v]
  exact S.axial_isom α₁ α₂ (cornerRawMap C x) _ _

/-- At the origin `x = 0`, `gCornerMat C 0` is diagonal with `gCornerMat C 0 0 0 < 0` and
`gCornerMat C 0 i.succ j.succ = δ_{ij}`. -/
theorem gCornerMat_at_zero {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) :
    gCornerMat C 0 0 0 < 0 ∧
    (∀ i j : Fin 4, gCornerMat C 0 i.succ j.succ = if i = j then 1 else 0) ∧
    (∀ j : Fin 4, gCornerMat C 0 0 j.succ = 0 ∧ gCornerMat C 0 j.succ 0 = 0) := by
  have h0 : (0 : Coord5) ∈ ballDomain C.r_euc := mem_ballDomain_zero C.r_euc_pos
  have hΦ := corner_Φ_zero C
  obtain ⟨hT_neg, hT_orth⟩ := axisCorner_T_orthogonal_and_timelike S q₀ hΦ.1 hΦ.2
  have hd0 : mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) 0 (Pi.single 0 1) =
      S.T (cornerRawMap C 0) := by
    have h := mfderiv_cornerRawMap_Kcoord C h0 0
    simpa [Kcoord, Fin.sum_univ_three, cornerBasisMat, killingFieldM] using h
  have hd_sp : ∀ i : Fin 4,
      mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) 0 (Pi.single i.succ 1) =
        mfderiv 𝓘(ℝ, Coord4) IC₅ S.sliceMarking.map q₀
          (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) C.sliceMap 0 (Pi.single i 1)) := fun i => by
    let emb : Coord4 → Coord5 := fun w => ![0, w 0, w 1, w 2, w 3]
    have hemb_sm : ContDiff ℝ ∞ emb := by
      refine contDiff_pi.mpr fun k => ?_
      fin_cases k
      · exact contDiff_const
      · exact contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0
      · exact contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1
      · exact contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 2
      · exact contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 3
    have hemb0 : emb 0 = 0 := by ext k; fin_cases k <;> simp [emb]
    have hemb_e : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) emb 0 (Pi.single i 1) = Pi.single i.succ 1 := by
      let L : Coord4 →L[ℝ] Coord5 := LinearMap.toContinuousLinearMap
        { toFun := emb
          map_add' := fun a b => by ext k; fin_cases k <;> simp [emb]
          map_smul' := fun c a => by ext k; fin_cases k <;> simp [emb] }
      have hfd : HasFDerivAt emb L 0 := L.hasFDerivAt
      rw [hfd.hasMFDerivAt.mfderiv]
      change emb (Pi.single i 1) = Pi.single i.succ 1
      ext k; fin_cases i <;> fin_cases k <;> simp [emb]
    have hcomp_eq : cornerRawMap C ∘ emb = S.sliceMarking.map ∘ C.sliceMap := by
      funext w
      have hdt : dropTime (emb w) = w := by ext k; fin_cases k <;> simp [dropTime, emb]
      simp [Function.comp_apply, cornerRawMap, hdt, emb, S.station_zero]
    have hmd_raw : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) (emb 0) := by
      rw [hemb0]
      exact ((cornerRawMap_smooth C).contMDiffAt ((isOpen_ballDomain C.r_euc).mem_nhds h0)).mdifferentiableAt (by simp)
    have hmd_sl : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) C.sliceMap 0 :=
      (C.sliceMap_smooth.contMDiffAt ((isOpen_lt (continuous_finsetSum _ fun k _ =>
        (continuous_apply k).pow 2) continuous_const).mem_nhds
        (by simp [sq_pos_of_pos C.r_euc_pos]))).mdifferentiableAt (by simp)
    have hL := mfderiv_comp_apply (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, Coord5)) (I'' := IC₅)
      0 hmd_raw (hemb_sm.contMDiff.mdifferentiable (by simp) 0) (Pi.single i 1)
    have hR := mfderiv_comp_apply (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, Coord4)) (I'' := IC₅)
      0 (S.sliceMarking.embedded.contMDiff.mdifferentiable (by simp) _) hmd_sl (Pi.single i 1)
    rw [hemb_e] at hL
    have hL' : mfderiv 𝓘(ℝ, Coord4) IC₅ (cornerRawMap C ∘ emb) 0 (Pi.single i 1) =
        mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) 0 (Pi.single i.succ 1) := by
      have hpt : ∀ {y : Coord5} (hy : y = 0),
          mfderiv 𝓘(ℝ, Coord4) IC₅ (cornerRawMap C ∘ emb) 0 (Pi.single i 1) =
            mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) y (Pi.single i.succ 1) →
          mfderiv 𝓘(ℝ, Coord4) IC₅ (cornerRawMap C ∘ emb) 0 (Pi.single i 1) =
            mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) 0 (Pi.single i.succ 1) := by
        rintro _ rfl h; exact h
      exact hpt hemb0 hL
    have hR' : mfderiv 𝓘(ℝ, Coord4) IC₅ (S.sliceMarking.map ∘ C.sliceMap) 0 (Pi.single i 1) =
        mfderiv 𝓘(ℝ, Coord4) IC₅ S.sliceMarking.map q₀
          (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) C.sliceMap 0 (Pi.single i 1)) := by
      have hpt : ∀ {q : S.SliceInt} (hq : q = q₀),
          mfderiv 𝓘(ℝ, Coord4) IC₅ (S.sliceMarking.map ∘ C.sliceMap) 0 (Pi.single i 1) =
            mfderiv 𝓘(ℝ, Coord4) IC₅ S.sliceMarking.map q
              (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) C.sliceMap 0 (Pi.single i 1)) →
          mfderiv 𝓘(ℝ, Coord4) IC₅ (S.sliceMarking.map ∘ C.sliceMap) 0 (Pi.single i 1) =
            mfderiv 𝓘(ℝ, Coord4) IC₅ S.sliceMarking.map q₀
              (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) C.sliceMap 0 (Pi.single i 1)) := by
        rintro _ rfl h; exact h
      exact hpt C.sliceMap_zero hR
    rw [← hL', hcomp_eq, hR']
  refine ⟨?_, ?_, ?_⟩
  · unfold gCornerMat gCorner
    rw [hd0]
    have haux : ∀ {p : S.M} (hp : p = S.sliceMarking.map q₀),
        S.g.form (S.sliceMarking.map q₀) (S.T (S.sliceMarking.map q₀)) (S.T (S.sliceMarking.map q₀)) < 0 →
        S.g.form p (S.T p) (S.T p) < 0 := by rintro _ rfl h; exact h
    exact haux (cornerRawMap_zero C) hT_neg
  · intro i j
    unfold gCornerMat gCorner
    rw [hd_sp i, hd_sp j]
    have haux : ∀ {p : S.M} (hp : p = S.sliceMarking.map q₀)
        (a b : TangentSpace IC₅ (S.sliceMarking.map q₀)),
        S.g.form (S.sliceMarking.map q₀) a b = (if i = j then 1 else 0) →
        S.g.form p a b = if i = j then 1 else 0 := by rintro _ rfl _ _ h; exact h
    exact haux (cornerRawMap_zero C) _ _ (C.orthonormal_at_zero i j)
  · intro j
    have h0j : gCornerMat C 0 0 j.succ = 0 := by
      unfold gCornerMat gCorner
      rw [hd0, hd_sp j]
      have haux : ∀ {p : S.M} (hp : p = S.sliceMarking.map q₀)
          (b : TangentSpace IC₅ (S.sliceMarking.map q₀)),
          S.g.form (S.sliceMarking.map q₀) (S.T (S.sliceMarking.map q₀)) b = 0 →
          S.g.form p (S.T p) b = 0 := by rintro _ rfl _ h; exact h
      exact haux (cornerRawMap_zero C) _ (hT_orth _)
    exact ⟨h0j, (gCornerMat_symm C 0 0 j.succ).symm.trans h0j⟩

/-- Corner Killing Gram matrix `G_cor C r s x = gCorner C x (Kcoord r x) (Kcoord s x)`. -/
def G_cor {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (r s : Fin 3) (x : Coord5) : ℝ :=
  gCorner C x (Kcoord r x) (Kcoord s x)

/-- Corner mixed Killing-radial pairing `M_cor C r a x = gCorner C x (Kcoord r x) (Rcoord a x)`. -/
def M_cor {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (r : Fin 3) (a : Fin 2) (x : Coord5) : ℝ :=
  gCorner C x (Kcoord r x) (Rcoord a x)

theorem G_cor_timeShift5 {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (r s : Fin 3) (t : ℝ) {x : Coord5}
    (hx : x ∈ ballDomain C.r_euc) :
    G_cor C r s (timeShift5 t x) = G_cor C r s x := by
  unfold G_cor; rw [Kcoord_timeShift5, Kcoord_timeShift5, gCorner_timeShift5 C t hx]

theorem G_cor_axialRot5 {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (r s : Fin 3) (θL θR : ℝ) {x : Coord5}
    (hx : x ∈ ballDomain C.r_euc) :
    G_cor C r s (axialRot5 θL θR x) = G_cor C r s x := by
  unfold G_cor; rw [Kcoord_axialRot5, Kcoord_axialRot5, gCorner_axialRot5 C θL θR hx]

theorem M_cor_timeShift5 {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (r : Fin 3) (a : Fin 2) (t : ℝ) {x : Coord5}
    (hx : x ∈ ballDomain C.r_euc) :
    M_cor C r a (timeShift5 t x) = M_cor C r a x := by
  unfold M_cor; rw [Kcoord_timeShift5, Rcoord_timeShift5, gCorner_timeShift5 C t hx]

theorem M_cor_axialRot5 {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (r : Fin 3) (a : Fin 2) (θL θR : ℝ) {x : Coord5}
    (hx : x ∈ ballDomain C.r_euc) :
    M_cor C r a (axialRot5 θL θR x) = M_cor C r a x := by
  unfold M_cor; rw [Kcoord_axialRot5, Rcoord_axialRot5, gCorner_axialRot5 C θL θR hx]

theorem G_cor_expand {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x : Coord5) :
    (G_cor C 0 0 x = gCornerMat C x 0 0) ∧
    (G_cor C 0 1 x = -x 2 * gCornerMat C x 0 1 + x 1 * gCornerMat C x 0 2) ∧
    (G_cor C 0 2 x = -x 4 * gCornerMat C x 0 3 + x 3 * gCornerMat C x 0 4) ∧
    (G_cor C 1 0 x = -x 2 * gCornerMat C x 0 1 + x 1 * gCornerMat C x 0 2) ∧
    (G_cor C 1 1 x = x 2 ^ 2 * gCornerMat C x 1 1 - 2 * x 1 * x 2 * gCornerMat C x 1 2 +
      x 1 ^ 2 * gCornerMat C x 2 2) ∧
    (G_cor C 1 2 x = x 2 * x 4 * gCornerMat C x 1 3 - x 2 * x 3 * gCornerMat C x 1 4 -
      x 1 * x 4 * gCornerMat C x 2 3 + x 1 * x 3 * gCornerMat C x 2 4) ∧
    (G_cor C 2 0 x = -x 4 * gCornerMat C x 0 3 + x 3 * gCornerMat C x 0 4) ∧
    (G_cor C 2 1 x = x 2 * x 4 * gCornerMat C x 1 3 - x 2 * x 3 * gCornerMat C x 1 4 -
      x 1 * x 4 * gCornerMat C x 2 3 + x 1 * x 3 * gCornerMat C x 2 4) ∧
    (G_cor C 2 2 x = x 4 ^ 2 * gCornerMat C x 3 3 - 2 * x 3 * x 4 * gCornerMat C x 3 4 +
      x 3 ^ 2 * gCornerMat C x 4 4) := by
  have hs := fun i j => gCornerMat_symm C x i j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold G_cor; rw [gCorner_bilin];
     simp [Fin.sum_univ_five, Kcoord, Pi.single_apply, hs 1 0, hs 2 0, hs 3 0, hs 4 0,
       hs 2 1, hs 3 1, hs 4 1, hs 3 2, hs 4 2, hs 4 3];
     try ring)

theorem M_cor_expand {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x : Coord5) :
    (M_cor C 0 0 x = x 1 * gCornerMat C x 0 1 + x 2 * gCornerMat C x 0 2) ∧
    (M_cor C 0 1 x = x 3 * gCornerMat C x 0 3 + x 4 * gCornerMat C x 0 4) ∧
    (M_cor C 1 0 x = -x 1 * x 2 * gCornerMat C x 1 1 + (x 1 ^ 2 - x 2 ^ 2) * gCornerMat C x 1 2 +
      x 1 * x 2 * gCornerMat C x 2 2) ∧
    (M_cor C 1 1 x = -x 2 * x 3 * gCornerMat C x 1 3 - x 2 * x 4 * gCornerMat C x 1 4 +
      x 1 * x 3 * gCornerMat C x 2 3 + x 1 * x 4 * gCornerMat C x 2 4) ∧
    (M_cor C 2 0 x = -x 1 * x 4 * gCornerMat C x 1 3 + x 1 * x 3 * gCornerMat C x 1 4 -
      x 2 * x 4 * gCornerMat C x 2 3 + x 2 * x 3 * gCornerMat C x 2 4) ∧
    (M_cor C 2 1 x = -x 3 * x 4 * gCornerMat C x 3 3 + (x 3 ^ 2 - x 4 ^ 2) * gCornerMat C x 3 4 +
      x 3 * x 4 * gCornerMat C x 4 4) := by
  have hs := fun i j => gCornerMat_symm C x i j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold M_cor; rw [gCorner_bilin];
     simp [Fin.sum_univ_five, Kcoord, Rcoord, Pi.single_apply, hs 2 1, hs 3 1, hs 4 1,
       hs 3 2, hs 4 2, hs 4 3];
     try ring)

theorem G_cor_smooth {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (r s : Fin 3) :
    ContDiffOn ℝ ∞ (G_cor C r s) (ballDomain C.r_euc) := by
  have hp : ∀ k : Fin 5, ContDiffOn ℝ ∞ (fun x : Coord5 => x k) (ballDomain C.r_euc) := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k).contDiff.contDiffOn
  have hg := fun i j => gCornerMat_smooth C i j
  fin_cases r <;> fin_cases s
  · exact (hg 0 0).congr fun x _ => (G_cor_expand C x).1
  · exact ((hp 2).neg.mul (hg 0 1) |>.add ((hp 1).mul (hg 0 2))).congr fun x _ => (G_cor_expand C x).2.1
  · exact ((hp 4).neg.mul (hg 0 3) |>.add ((hp 3).mul (hg 0 4))).congr fun x _ => (G_cor_expand C x).2.2.1
  · exact ((hp 2).neg.mul (hg 0 1) |>.add ((hp 1).mul (hg 0 2))).congr fun x _ => (G_cor_expand C x).2.2.2.1
  · exact ((((hp 2).pow 2).mul (hg 1 1)).sub ((contDiffOn_const.mul (hp 1) |>.mul (hp 2)).mul (hg 1 2)) |>.add
      (((hp 1).pow 2).mul (hg 2 2))).congr fun x _ => (G_cor_expand C x).2.2.2.2.1
  · exact (((((hp 2).mul (hp 4)).mul (hg 1 3)).sub (((hp 2).mul (hp 3)).mul (hg 1 4))).sub
      (((hp 1).mul (hp 4)).mul (hg 2 3)) |>.add (((hp 1).mul (hp 3)).mul (hg 2 4))).congr fun x _ =>
      (G_cor_expand C x).2.2.2.2.2.1
  · exact ((hp 4).neg.mul (hg 0 3) |>.add ((hp 3).mul (hg 0 4))).congr fun x _ => (G_cor_expand C x).2.2.2.2.2.2.1
  · exact (((((hp 2).mul (hp 4)).mul (hg 1 3)).sub (((hp 2).mul (hp 3)).mul (hg 1 4))).sub
      (((hp 1).mul (hp 4)).mul (hg 2 3)) |>.add (((hp 1).mul (hp 3)).mul (hg 2 4))).congr fun x _ =>
      (G_cor_expand C x).2.2.2.2.2.2.2.1
  · exact ((((hp 4).pow 2).mul (hg 3 3)).sub ((contDiffOn_const.mul (hp 3) |>.mul (hp 4)).mul (hg 3 4)) |>.add
      (((hp 3).pow 2).mul (hg 4 4))).congr fun x _ => (G_cor_expand C x).2.2.2.2.2.2.2.2

theorem M_cor_smooth {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (r : Fin 3) (a : Fin 2) :
    ContDiffOn ℝ ∞ (M_cor C r a) (ballDomain C.r_euc) := by
  have hp : ∀ k : Fin 5, ContDiffOn ℝ ∞ (fun x : Coord5 => x k) (ballDomain C.r_euc) := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k).contDiff.contDiffOn
  have hg := fun i j => gCornerMat_smooth C i j
  fin_cases r <;> fin_cases a
  · exact ((hp 1).mul (hg 0 1) |>.add ((hp 2).mul (hg 0 2))).congr fun x _ => (M_cor_expand C x).1
  · exact ((hp 3).mul (hg 0 3) |>.add ((hp 4).mul (hg 0 4))).congr fun x _ => (M_cor_expand C x).2.1
  · exact ((((hp 1).neg.mul (hp 2)).mul (hg 1 1)).add ((((hp 1).pow 2).sub ((hp 2).pow 2)).mul (hg 1 2)) |>.add
      (((hp 1).mul (hp 2)).mul (hg 2 2))).congr fun x _ => (M_cor_expand C x).2.2.1
  · exact (((((hp 2).neg.mul (hp 3)).mul (hg 1 3)).sub (((hp 2).mul (hp 4)).mul (hg 1 4))).add
      (((hp 1).mul (hp 3)).mul (hg 2 3)) |>.add (((hp 1).mul (hp 4)).mul (hg 2 4))).congr fun x _ =>
      (M_cor_expand C x).2.2.2.1
  · exact (((((hp 1).neg.mul (hp 4)).mul (hg 1 3)).add (((hp 1).mul (hp 3)).mul (hg 1 4))).sub
      (((hp 2).mul (hp 4)).mul (hg 2 3)) |>.add (((hp 2).mul (hp 3)).mul (hg 2 4))).congr fun x _ =>
      (M_cor_expand C x).2.2.2.2.1
  · exact ((((hp 3).neg.mul (hp 4)).mul (hg 3 3)).add ((((hp 3).pow 2).sub ((hp 4).pow 2)).mul (hg 3 4)) |>.add
      (((hp 3).mul (hp 4)).mul (hg 4 4))).congr fun x _ => (M_cor_expand C x).2.2.2.2.2

/-- Row-divided Gram matrix `Gtilde1_cor C x` regular on all of `ballDomain C.r_euc`. -/
def Gtilde1_cor {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x : Coord5) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r s => match r with
    | 0 => G_cor C 0 s x
    | 1 => divP2 (G_cor C 1 s) x
    | 2 => divQ2 (G_cor C 2 s) x

/-- Doubly divided mixed matrix `Mtilde1_cor C x` regular on all of `ballDomain C.r_euc`. -/
def Mtilde1_cor {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x : Coord5) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun r a => match r, a with
    | 0, 0 => divP2 (M_cor C 0 0) x
    | 0, 1 => divQ2 (M_cor C 0 1) x
    | 1, 0 => divP2 (divP2 (M_cor C 1 0)) x
    | 1, 1 => divQ2 (divP2 (M_cor C 1 1)) x
    | 2, 0 => divP2 (divQ2 (M_cor C 2 0)) x
    | 2, 1 => divQ2 (divQ2 (M_cor C 2 1)) x

/-- Smooth quotient shift matrix `A_cor C x = (Gtilde1_cor C x)⁻¹ * Mtilde1_cor C x`. -/
def A_cor {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x : Coord5) : Matrix (Fin 3) (Fin 2) ℝ :=
  (Gtilde1_cor C x).det⁻¹ • (adj3 (Gtilde1_cor C x) * Mtilde1_cor C x)

theorem Gtilde1_cor_smooth_inv {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (r s : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => Gtilde1_cor C x r s) (ballDomain C.r_euc) ∧
    (∀ t x, x ∈ ballDomain C.r_euc → Gtilde1_cor C (timeShift5 t x) r s = Gtilde1_cor C x r s) ∧
    (∀ θL θR x, x ∈ ballDomain C.r_euc → Gtilde1_cor C (axialRot5 θL θR x) r s = Gtilde1_cor C x r s) := by
  have hGz_p : ∀ k : Fin 3, ∀ y ∈ ballDomain C.r_euc, y 1 = 0 → y 2 = 0 → G_cor C 1 k y = 0 := by
    intro k y _ h1 h2
    have hK : Kcoord 1 y = 0 := by ext i; fin_cases i <;> simp [Kcoord, h1, h2]
    unfold G_cor; rw [hK, gCorner_zero_left]
  have hGz_q : ∀ k : Fin 3, ∀ y ∈ ballDomain C.r_euc, y 3 = 0 → y 4 = 0 → G_cor C 2 k y = 0 := by
    intro k y _ h3 h4
    have hK : Kcoord 2 y = 0 := by ext i; fin_cases i <;> simp [Kcoord, h3, h4]
    unfold G_cor; rw [hK, gCorner_zero_left]
  fin_cases r
  · exact ⟨G_cor_smooth C 0 s, fun t _ hx => G_cor_timeShift5 C 0 s t hx,
      fun θL θR _ hx => G_cor_axialRot5 C 0 s θL θR hx⟩
  · exact ⟨divP2_smooth_ball (G_cor_smooth C 1 s) (fun a b _ hy => G_cor_axialRot5 C 1 s a b hy) (hGz_p s),
      fun t _ hx => divP2_timeShift5_ball (fun τ _ hy => G_cor_timeShift5 C 1 s τ hy) t hx,
      fun θL θR _ hx => divP2_axialRot5_ball (G_cor_smooth C 1 s)
        (fun a b _ hy => G_cor_axialRot5 C 1 s a b hy) θL θR hx⟩
  · exact ⟨divQ2_smooth_ball (G_cor_smooth C 2 s) (fun a b _ hy => G_cor_axialRot5 C 2 s a b hy) (hGz_q s),
      fun t _ hx => divQ2_timeShift5_ball (fun τ _ hy => G_cor_timeShift5 C 2 s τ hy) t hx,
      fun θL θR _ hx => divQ2_axialRot5_ball (G_cor_smooth C 2 s)
        (fun a b _ hy => G_cor_axialRot5 C 2 s a b hy) θL θR hx⟩

theorem Mtilde1_cor_smooth_inv {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (r : Fin 3) (a : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => Mtilde1_cor C x r a) (ballDomain C.r_euc) ∧
    (∀ t x, x ∈ ballDomain C.r_euc → Mtilde1_cor C (timeShift5 t x) r a = Mtilde1_cor C x r a) ∧
    (∀ θL θR x, x ∈ ballDomain C.r_euc → Mtilde1_cor C (axialRot5 θL θR x) r a = Mtilde1_cor C x r a) := by
  have hMz_p : ∀ r' a', (r' = 1 ∨ a' = 0) →
      ∀ y ∈ ballDomain C.r_euc, y 1 = 0 → y 2 = 0 → M_cor C r' a' y = 0 := by
    intro r' a' h y _ h1 h2
    rcases h with rfl | rfl
    · have hK : Kcoord 1 y = 0 := by ext i; fin_cases i <;> simp [Kcoord, h1, h2]
      unfold M_cor; rw [hK, gCorner_zero_left]
    · have hR : Rcoord 0 y = 0 := by ext i; fin_cases i <;> simp [Rcoord, h1, h2]
      unfold M_cor; rw [hR, gCorner_zero_right]
  have hMz_q : ∀ r' a', (r' = 2 ∨ a' = 1) →
      ∀ y ∈ ballDomain C.r_euc, y 3 = 0 → y 4 = 0 → M_cor C r' a' y = 0 := by
    intro r' a' h y _ h3 h4
    rcases h with rfl | rfl
    · have hK : Kcoord 2 y = 0 := by ext i; fin_cases i <;> simp [Kcoord, h3, h4]
      unfold M_cor; rw [hK, gCorner_zero_left]
    · have hR : Rcoord 1 y = 0 := by ext i; fin_cases i <;> simp [Rcoord, h3, h4]
      unfold M_cor; rw [hR, gCorner_zero_right]
  fin_cases r <;> fin_cases a
  · exact ⟨divP2_smooth_ball (M_cor_smooth C 0 0) (fun θL θR _ hy => M_cor_axialRot5 C 0 0 θL θR hy) (hMz_p 0 0 (Or.inr rfl)),
      fun t _ hx => divP2_timeShift5_ball (fun τ _ hy => M_cor_timeShift5 C 0 0 τ hy) t hx,
      fun θL θR _ hx => divP2_axialRot5_ball (M_cor_smooth C 0 0) (fun a b _ hy => M_cor_axialRot5 C 0 0 a b hy) θL θR hx⟩
  · exact ⟨divQ2_smooth_ball (M_cor_smooth C 0 1) (fun θL θR _ hy => M_cor_axialRot5 C 0 1 θL θR hy) (hMz_q 0 1 (Or.inr rfl)),
      fun t _ hx => divQ2_timeShift5_ball (fun τ _ hy => M_cor_timeShift5 C 0 1 τ hy) t hx,
      fun θL θR _ hx => divQ2_axialRot5_ball (M_cor_smooth C 0 1) (fun a b _ hy => M_cor_axialRot5 C 0 1 a b hy) θL θR hx⟩
  · have h1_sm : ContDiffOn ℝ ∞ (divP2 (M_cor C 1 0)) (ballDomain C.r_euc) :=
      divP2_smooth_ball (M_cor_smooth C 1 0) (fun a b _ hy => M_cor_axialRot5 C 1 0 a b hy) (hMz_p 1 0 (Or.inl rfl))
    have h1_ax : ∀ a b y, y ∈ ballDomain C.r_euc → divP2 (M_cor C 1 0) (axialRot5 a b y) = divP2 (M_cor C 1 0) y :=
      fun a b _ hy => divP2_axialRot5_ball (M_cor_smooth C 1 0) (fun u v _ hz => M_cor_axialRot5 C 1 0 u v hz) a b hy
    have h1_t : ∀ t y, y ∈ ballDomain C.r_euc → divP2 (M_cor C 1 0) (timeShift5 t y) = divP2 (M_cor C 1 0) y :=
      fun t _ hy => divP2_timeShift5_ball (fun τ _ hz => M_cor_timeShift5 C 1 0 τ hz) t hy
    have h1_z : ∀ y ∈ ballDomain C.r_euc, y 1 = 0 → y 2 = 0 → divP2 (M_cor C 1 0) y = 0 := by
      intro y hy h1 h2
      have heq : M_cor C 1 0 = fun z => -z 1 * z 2 * gCornerMat C z 1 1 +
          (z 1 ^ 2 - z 2 ^ 2) * gCornerMat C z 1 2 + z 1 * z 2 * gCornerMat C z 2 2 :=
        funext fun z => (M_cor_expand C z).2.2.1
      rw [heq]
      exact divP2_harmonic_quad_zero_ball (gCornerMat_smooth C 1 1) (gCornerMat_smooth C 1 2)
        (gCornerMat_smooth C 2 2) hy h1 h2
    exact ⟨divP2_smooth_ball h1_sm h1_ax h1_z,
      fun t _ hx => divP2_timeShift5_ball h1_t t hx,
      fun θL θR _ hx => divP2_axialRot5_ball h1_sm h1_ax θL θR hx⟩
  · have h1_sm : ContDiffOn ℝ ∞ (divP2 (M_cor C 1 1)) (ballDomain C.r_euc) :=
      divP2_smooth_ball (M_cor_smooth C 1 1) (fun a b _ hy => M_cor_axialRot5 C 1 1 a b hy) (hMz_p 1 1 (Or.inl rfl))
    have h1_ax : ∀ a b y, y ∈ ballDomain C.r_euc → divP2 (M_cor C 1 1) (axialRot5 a b y) = divP2 (M_cor C 1 1) y :=
      fun a b _ hy => divP2_axialRot5_ball (M_cor_smooth C 1 1) (fun u v _ hz => M_cor_axialRot5 C 1 1 u v hz) a b hy
    have h1_t : ∀ t y, y ∈ ballDomain C.r_euc → divP2 (M_cor C 1 1) (timeShift5 t y) = divP2 (M_cor C 1 1) y :=
      fun t _ hy => divP2_timeShift5_ball (fun τ _ hz => M_cor_timeShift5 C 1 1 τ hz) t hy
    have h1_z : ∀ y ∈ ballDomain C.r_euc, y 3 = 0 → y 4 = 0 → divP2 (M_cor C 1 1) y = 0 :=
      fun _ hy h3 h4 => divP2_zero_of_zero_q0_ball (M_cor_smooth C 1 1) (hMz_q 1 1 (Or.inr rfl)) hy h3 h4
    exact ⟨divQ2_smooth_ball h1_sm h1_ax h1_z,
      fun t _ hx => divQ2_timeShift5_ball h1_t t hx,
      fun θL θR _ hx => divQ2_axialRot5_ball h1_sm h1_ax θL θR hx⟩
  · have h1_sm : ContDiffOn ℝ ∞ (divQ2 (M_cor C 2 0)) (ballDomain C.r_euc) :=
      divQ2_smooth_ball (M_cor_smooth C 2 0) (fun a b _ hy => M_cor_axialRot5 C 2 0 a b hy) (hMz_q 2 0 (Or.inl rfl))
    have h1_ax : ∀ a b y, y ∈ ballDomain C.r_euc → divQ2 (M_cor C 2 0) (axialRot5 a b y) = divQ2 (M_cor C 2 0) y :=
      fun a b _ hy => divQ2_axialRot5_ball (M_cor_smooth C 2 0) (fun u v _ hz => M_cor_axialRot5 C 2 0 u v hz) a b hy
    have h1_t : ∀ t y, y ∈ ballDomain C.r_euc → divQ2 (M_cor C 2 0) (timeShift5 t y) = divQ2 (M_cor C 2 0) y :=
      fun t _ hy => divQ2_timeShift5_ball (fun τ _ hz => M_cor_timeShift5 C 2 0 τ hz) t hy
    have h1_z : ∀ y ∈ ballDomain C.r_euc, y 1 = 0 → y 2 = 0 → divQ2 (M_cor C 2 0) y = 0 :=
      fun _ hy h1 h2 => divQ2_zero_of_zero_p_ball (M_cor_smooth C 2 0) (hMz_p 2 0 (Or.inr rfl)) hy h1 h2
    exact ⟨divP2_smooth_ball h1_sm h1_ax h1_z,
      fun t _ hx => divP2_timeShift5_ball h1_t t hx,
      fun θL θR _ hx => divP2_axialRot5_ball h1_sm h1_ax θL θR hx⟩
  · have h1_sm : ContDiffOn ℝ ∞ (divQ2 (M_cor C 2 1)) (ballDomain C.r_euc) :=
      divQ2_smooth_ball (M_cor_smooth C 2 1) (fun a b _ hy => M_cor_axialRot5 C 2 1 a b hy) (hMz_q 2 1 (Or.inl rfl))
    have h1_ax : ∀ a b y, y ∈ ballDomain C.r_euc → divQ2 (M_cor C 2 1) (axialRot5 a b y) = divQ2 (M_cor C 2 1) y :=
      fun a b _ hy => divQ2_axialRot5_ball (M_cor_smooth C 2 1) (fun u v _ hz => M_cor_axialRot5 C 2 1 u v hz) a b hy
    have h1_t : ∀ t y, y ∈ ballDomain C.r_euc → divQ2 (M_cor C 2 1) (timeShift5 t y) = divQ2 (M_cor C 2 1) y :=
      fun t _ hy => divQ2_timeShift5_ball (fun τ _ hz => M_cor_timeShift5 C 2 1 τ hz) t hy
    have h1_z : ∀ y ∈ ballDomain C.r_euc, y 3 = 0 → y 4 = 0 → divQ2 (M_cor C 2 1) y = 0 := by
      intro y hy h3 h4
      unfold divQ2
      have heq : M_cor C 2 1 ∘ swapPlanes = fun z => -z 1 * z 2 * gCornerMat C (swapPlanes z) 3 3 +
          (z 1 ^ 2 - z 2 ^ 2) * gCornerMat C (swapPlanes z) 3 4 + z 1 * z 2 * gCornerMat C (swapPlanes z) 4 4 :=
        funext fun z => by
          simpa [Function.comp_apply, swapPlanes] using (M_cor_expand C (swapPlanes z)).2.2.2.2.2
      rw [heq]
      have hsw_sm : ∀ i j, ContDiffOn ℝ ∞ (fun z => gCornerMat C (swapPlanes z) i j) (ballDomain C.r_euc) :=
        fun i j => (gCornerMat_smooth C i j).comp swapPlanes.contDiff.contDiffOn
          (fun _ hz => mem_ballDomain_swapPlanes hz)
      exact divP2_harmonic_quad_zero_ball (hsw_sm 3 3) (hsw_sm 3 4) (hsw_sm 4 4)
        (mem_ballDomain_swapPlanes hy) h3 h4
    exact ⟨divQ2_smooth_ball h1_sm h1_ax h1_z,
      fun t _ hx => divQ2_timeShift5_ball h1_t t hx,
      fun θL θR _ hx => divQ2_axialRot5_ball h1_sm h1_ax θL θR hx⟩

/-- Algebraic identity: whenever `(Gtilde1_cor C x).det ≠ 0`, `A_cor C x` solves the exact
Killing-radial system `∑ s, G_cor C r s x * ((p², q₀²)_a * A_cor C x s a) = M_cor C r a x`. -/
theorem G_cor_mul_A_cor {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) {x : Coord5} (hx : x ∈ ballDomain C.r_euc)
    (hdet : (Gtilde1_cor C x).det ≠ 0) (r : Fin 3) :
    (∑ s : Fin 3, G_cor C r s x * ((x 1 ^ 2 + x 2 ^ 2) * A_cor C x s 0) = M_cor C r 0 x) ∧
    (∑ s : Fin 3, G_cor C r s x * ((x 3 ^ 2 + x 4 ^ 2) * A_cor C x s 1) = M_cor C r 1 x) := by
  have hGtA : Gtilde1_cor C x * A_cor C x = Mtilde1_cor C x := by
    unfold A_cor
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, mul_adj3, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have hrow : ∀ a : Fin 2, ∑ s : Fin 3, Gtilde1_cor C x r s * A_cor C x s a = Mtilde1_cor C x r a :=
    fun a => by simpa [Matrix.mul_apply] using congrFun (congrFun hGtA r) a
  have hGz_p : ∀ k : Fin 3, ∀ y ∈ ballDomain C.r_euc, y 1 = 0 → y 2 = 0 → G_cor C 1 k y = 0 := by
    intro k y _ h1 h2
    have hK : Kcoord 1 y = 0 := by ext i; fin_cases i <;> simp [Kcoord, h1, h2]
    unfold G_cor; rw [hK, gCorner_zero_left]
  have hGz_q : ∀ k : Fin 3, ∀ y ∈ ballDomain C.r_euc, y 3 = 0 → y 4 = 0 → G_cor C 2 k y = 0 := by
    intro k y _ h3 h4
    have hK : Kcoord 2 y = 0 := by ext i; fin_cases i <;> simp [Kcoord, h3, h4]
    unfold G_cor; rw [hK, gCorner_zero_left]
  have hMz_p : ∀ r' a', (r' = 1 ∨ a' = 0) →
      ∀ y ∈ ballDomain C.r_euc, y 1 = 0 → y 2 = 0 → M_cor C r' a' y = 0 := by
    intro r' a' h y _ h1 h2
    rcases h with rfl | rfl
    · have hK : Kcoord 1 y = 0 := by ext i; fin_cases i <;> simp [Kcoord, h1, h2]
      unfold M_cor; rw [hK, gCorner_zero_left]
    · have hR : Rcoord 0 y = 0 := by ext i; fin_cases i <;> simp [Rcoord, h1, h2]
      unfold M_cor; rw [hR, gCorner_zero_right]
  have hMz_q : ∀ r' a', (r' = 2 ∨ a' = 1) →
      ∀ y ∈ ballDomain C.r_euc, y 3 = 0 → y 4 = 0 → M_cor C r' a' y = 0 := by
    intro r' a' h y _ h3 h4
    rcases h with rfl | rfl
    · have hK : Kcoord 2 y = 0 := by ext i; fin_cases i <;> simp [Kcoord, h3, h4]
      unfold M_cor; rw [hK, gCorner_zero_left]
    · have hR : Rcoord 1 y = 0 := by ext i; fin_cases i <;> simp [Rcoord, h3, h4]
      unfold M_cor; rw [hR, gCorner_zero_right]
  let p2 := x 1 ^ 2 + x 2 ^ 2
  let q2 := x 3 ^ 2 + x 4 ^ 2
  have hM10_z : ∀ y ∈ ballDomain C.r_euc, y 1 = 0 → y 2 = 0 → divP2 (M_cor C 1 0) y = 0 := by
    intro y hy h1 h2
    have heq : M_cor C 1 0 = fun z => -z 1 * z 2 * gCornerMat C z 1 1 +
        (z 1 ^ 2 - z 2 ^ 2) * gCornerMat C z 1 2 + z 1 * z 2 * gCornerMat C z 2 2 :=
      funext fun z => (M_cor_expand C z).2.2.1
    rw [heq]
    exact divP2_harmonic_quad_zero_ball (gCornerMat_smooth C 1 1) (gCornerMat_smooth C 1 2)
      (gCornerMat_smooth C 2 2) hy h1 h2
  have hM21_z : ∀ y ∈ ballDomain C.r_euc, y 3 = 0 → y 4 = 0 → divQ2 (M_cor C 2 1) y = 0 := by
    intro y hy h3 h4
    unfold divQ2
    have heq : M_cor C 2 1 ∘ swapPlanes = fun z => -z 1 * z 2 * gCornerMat C (swapPlanes z) 3 3 +
        (z 1 ^ 2 - z 2 ^ 2) * gCornerMat C (swapPlanes z) 3 4 + z 1 * z 2 * gCornerMat C (swapPlanes z) 4 4 :=
      funext fun z => by
        simpa [Function.comp_apply, swapPlanes] using (M_cor_expand C (swapPlanes z)).2.2.2.2.2
    rw [heq]
    have hsw_sm : ∀ i j, ContDiffOn ℝ ∞ (fun z => gCornerMat C (swapPlanes z) i j) (ballDomain C.r_euc) :=
      fun i j => (gCornerMat_smooth C i j).comp swapPlanes.contDiff.contDiffOn
        (fun _ hz => mem_ballDomain_swapPlanes hz)
    exact divP2_harmonic_quad_zero_ball (hsw_sm 3 3) (hsw_sm 3 4) (hsw_sm 4 4)
      (mem_ballDomain_swapPlanes hy) h3 h4
  match r with
  | 0 =>
    constructor
    · calc ∑ s : Fin 3, G_cor C 0 s x * (p2 * A_cor C x s 0)
          = p2 * ∑ s : Fin 3, Gtilde1_cor C x 0 s * A_cor C x s 0 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by simp [Gtilde1_cor]; ring
        _ = p2 * Mtilde1_cor C x 0 0 := by rw [hrow 0]
        _ = M_cor C 0 0 x := divP2_mul_pSq_ball (hMz_p 0 0 (Or.inr rfl)) hx
    · calc ∑ s : Fin 3, G_cor C 0 s x * (q2 * A_cor C x s 1)
          = q2 * ∑ s : Fin 3, Gtilde1_cor C x 0 s * A_cor C x s 1 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by simp [Gtilde1_cor]; ring
        _ = q2 * Mtilde1_cor C x 0 1 := by rw [hrow 1]
        _ = M_cor C 0 1 x := divQ2_mul_q0Sq_ball (hMz_q 0 1 (Or.inr rfl)) hx
  | 1 =>
    constructor
    · calc ∑ s : Fin 3, G_cor C 1 s x * (p2 * A_cor C x s 0)
          = p2 * (p2 * ∑ s : Fin 3, Gtilde1_cor C x 1 s * A_cor C x s 0) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              have hdiv := divP2_mul_pSq_ball (hGz_p s) hx
              change G_cor C 1 s x * (p2 * A_cor C x s 0) = p2 * (p2 * (divP2 (G_cor C 1 s) x * A_cor C x s 0))
              rw [← hdiv]; ring
        _ = p2 * (p2 * Mtilde1_cor C x 1 0) := by rw [hrow 0]
        _ = p2 * divP2 (M_cor C 1 0) x := by
              congr 1; exact divP2_mul_pSq_ball hM10_z hx
        _ = M_cor C 1 0 x := divP2_mul_pSq_ball (hMz_p 1 0 (Or.inl rfl)) hx
    · calc ∑ s : Fin 3, G_cor C 1 s x * (q2 * A_cor C x s 1)
          = p2 * (q2 * ∑ s : Fin 3, Gtilde1_cor C x 1 s * A_cor C x s 1) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              have hdiv := divP2_mul_pSq_ball (hGz_p s) hx
              change G_cor C 1 s x * (q2 * A_cor C x s 1) = p2 * (q2 * (divP2 (G_cor C 1 s) x * A_cor C x s 1))
              rw [← hdiv]; ring
        _ = p2 * (q2 * Mtilde1_cor C x 1 1) := by rw [hrow 1]
        _ = p2 * divP2 (M_cor C 1 1) x := by
              congr 1
              exact divQ2_mul_q0Sq_ball (fun _ hy h3 h4 =>
                divP2_zero_of_zero_q0_ball (M_cor_smooth C 1 1) (hMz_q 1 1 (Or.inr rfl)) hy h3 h4) hx
        _ = M_cor C 1 1 x := divP2_mul_pSq_ball (hMz_p 1 1 (Or.inl rfl)) hx
  | 2 =>
    constructor
    · calc ∑ s : Fin 3, G_cor C 2 s x * (p2 * A_cor C x s 0)
          = q2 * (p2 * ∑ s : Fin 3, Gtilde1_cor C x 2 s * A_cor C x s 0) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              have hdiv := divQ2_mul_q0Sq_ball (hGz_q s) hx
              change G_cor C 2 s x * (p2 * A_cor C x s 0) = q2 * (p2 * (divQ2 (G_cor C 2 s) x * A_cor C x s 0))
              rw [← hdiv]; ring
        _ = q2 * (p2 * Mtilde1_cor C x 2 0) := by rw [hrow 0]
        _ = q2 * divQ2 (M_cor C 2 0) x := by
              congr 1
              exact divP2_mul_pSq_ball (fun _ hy h1 h2 =>
                divQ2_zero_of_zero_p_ball (M_cor_smooth C 2 0) (hMz_p 2 0 (Or.inr rfl)) hy h1 h2) hx
        _ = M_cor C 2 0 x := divQ2_mul_q0Sq_ball (hMz_q 2 0 (Or.inl rfl)) hx
    · calc ∑ s : Fin 3, G_cor C 2 s x * (q2 * A_cor C x s 1)
          = q2 * (q2 * ∑ s : Fin 3, Gtilde1_cor C x 2 s * A_cor C x s 1) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              have hdiv := divQ2_mul_q0Sq_ball (hGz_q s) hx
              change G_cor C 2 s x * (q2 * A_cor C x s 1) = q2 * (q2 * (divQ2 (G_cor C 2 s) x * A_cor C x s 1))
              rw [← hdiv]; ring
        _ = q2 * (q2 * Mtilde1_cor C x 2 1) := by rw [hrow 1]
        _ = q2 * divQ2 (M_cor C 2 1) x := by
              congr 1; exact divQ2_mul_q0Sq_ball hM21_z hx
        _ = M_cor C 2 1 x := divQ2_mul_q0Sq_ball (hMz_q 2 1 (Or.inl rfl)) hx

/-- At the origin `x = 0`, `Gtilde1_cor C 0` is lower-triangular with diagonal
`(gCornerMat C 0 0 0, 1, 1)`, hence `(Gtilde1_cor C 0).det = gCornerMat C 0 0 0 < 0`. -/
theorem Gtilde1_cor_zero_det_neg {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    {vL vR : ℤ × ℤ} (C : RawAxisCornerChart S q₀ vL vR) :
    (Gtilde1_cor C 0).det < 0 := by
  have h0 : (0 : Coord5) ∈ ballDomain C.r_euc := mem_ballDomain_zero C.r_euc_pos
  obtain ⟨hg00_neg, hg_on, _⟩ := gCornerMat_at_zero C
  have h00 : Gtilde1_cor C 0 0 0 = gCornerMat C 0 0 0 := (G_cor_expand C 0).1
  have h01 : Gtilde1_cor C 0 0 1 = 0 := by
    change G_cor C 0 1 0 = 0; rw [(G_cor_expand C 0).2.1]; simp
  have h02 : Gtilde1_cor C 0 0 2 = 0 := by
    change G_cor C 0 2 0 = 0; rw [(G_cor_expand C 0).2.2.1]; simp
  have h11 : Gtilde1_cor C 0 1 1 = 1 := by
    change divP2 (G_cor C 1 1) 0 = 1
    have heq : G_cor C 1 1 = fun y => y 2 ^ 2 * gCornerMat C y 1 1 -
        2 * y 1 * y 2 * gCornerMat C y 1 2 + y 1 ^ 2 * gCornerMat C y 2 2 :=
      funext fun y => (G_cor_expand C y).2.2.2.2.1
    rw [heq, divP2_quad_at_zero_ball C.r_euc_pos (gCornerMat_smooth C 1 1)
      (gCornerMat_smooth C 1 2) (gCornerMat_smooth C 2 2)]
    have h1 : gCornerMat C 0 1 1 = 1 := by simpa using hg_on 0 0
    have h2 : gCornerMat C 0 2 2 = 1 := by simpa using hg_on 1 1
    change (gCornerMat C 0 1 1 + gCornerMat C 0 2 2) / 2 = 1
    rw [h1, h2]; norm_num
  have h12 : Gtilde1_cor C 0 1 2 = 0 := by
    change divP2 (G_cor C 1 2) 0 = 0
    refine divP2_zero_of_zero_q0_ball (G_cor_smooth C 1 2) ?_ h0 rfl rfl
    intro y _ h3 h4
    have hK : Kcoord 2 y = 0 := by ext i; fin_cases i <;> simp [Kcoord, h3, h4]
    unfold G_cor; rw [hK, gCorner_zero_right]
  have h22 : Gtilde1_cor C 0 2 2 = 1 := by
    change divQ2 (G_cor C 2 2) 0 = 1
    unfold divQ2
    have hsw0 : swapPlanes (0 : Coord5) = 0 := by ext i; fin_cases i <;> simp [swapPlanes]
    rw [hsw0]
    have heq : G_cor C 2 2 ∘ swapPlanes = fun y => y 2 ^ 2 * gCornerMat C (swapPlanes y) 3 3 -
        2 * y 1 * y 2 * gCornerMat C (swapPlanes y) 3 4 + y 1 ^ 2 * gCornerMat C (swapPlanes y) 4 4 :=
      funext fun y => by
        simpa [Function.comp_apply, swapPlanes] using (G_cor_expand C (swapPlanes y)).2.2.2.2.2.2.2.2
    rw [heq]
    have hsw_sm : ∀ i j, ContDiffOn ℝ ∞ (fun y => gCornerMat C (swapPlanes y) i j) (ballDomain C.r_euc) :=
      fun i j => (gCornerMat_smooth C i j).comp swapPlanes.contDiff.contDiffOn
        (fun _ hy => mem_ballDomain_swapPlanes hy)
    rw [divP2_quad_at_zero_ball C.r_euc_pos (hsw_sm 3 3) (hsw_sm 3 4) (hsw_sm 4 4), hsw0]
    have h3 : gCornerMat C 0 3 3 = 1 := by simpa using hg_on 2 2
    have h4 : gCornerMat C 0 4 4 = 1 := by simpa using hg_on 3 3
    change (gCornerMat C 0 3 3 + gCornerMat C 0 4 4) / 2 = 1
    rw [h3, h4]; norm_num
  rw [Matrix.det_fin_three, h00, h01, h02, h11, h12, h22]
  linarith

/-- Shrinking to `r₁ ∈ (0, C.r_euc]` where `(Gtilde1_cor C x).det < 0` everywhere on `ballDomain r₁`,
yielding smooth `timeShift5`- and `axialRot5`-invariant shift coefficients `A_cor`. -/
theorem exists_r1_corner_data {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ C.r_euc ∧
      (∀ x ∈ ballDomain r₁, (Gtilde1_cor C x).det < 0) ∧
      (∀ r a, ContDiffOn ℝ ∞ (fun x => A_cor C x r a) (ballDomain r₁)) ∧
      (∀ r a t, ∀ x ∈ ballDomain r₁, A_cor C (timeShift5 t x) r a = A_cor C x r a) ∧
      (∀ r a θL θR, ∀ x ∈ ballDomain r₁, A_cor C (axialRot5 θL θR x) r a = A_cor C x r a) := by
  have hdet_sm : ContDiffOn ℝ ∞ (fun x => (Gtilde1_cor C x).det) (ballDomain C.r_euc) := by
    have h1 := fun r s => (Gtilde1_cor_smooth_inv C r s).1
    have hdet_eq : (fun x => (Gtilde1_cor C x).det) = fun x =>
        Gtilde1_cor C x 0 0 * Gtilde1_cor C x 1 1 * Gtilde1_cor C x 2 2 -
        Gtilde1_cor C x 0 0 * Gtilde1_cor C x 1 2 * Gtilde1_cor C x 2 1 -
        Gtilde1_cor C x 0 1 * Gtilde1_cor C x 1 0 * Gtilde1_cor C x 2 2 +
        Gtilde1_cor C x 0 1 * Gtilde1_cor C x 1 2 * Gtilde1_cor C x 2 0 +
        Gtilde1_cor C x 0 2 * Gtilde1_cor C x 1 0 * Gtilde1_cor C x 2 1 -
        Gtilde1_cor C x 0 2 * Gtilde1_cor C x 1 1 * Gtilde1_cor C x 2 0 :=
      funext fun x => Matrix.det_fin_three (Gtilde1_cor C x)
    rw [hdet_eq]
    exact (((((h1 0 0).mul (h1 1 1) |>.mul (h1 2 2)).sub ((h1 0 0).mul (h1 1 2) |>.mul (h1 2 1))).sub
      ((h1 0 1).mul (h1 1 0) |>.mul (h1 2 2))).add ((h1 0 1).mul (h1 1 2) |>.mul (h1 2 0))).add
      ((h1 0 2).mul (h1 1 0) |>.mul (h1 2 1)) |>.sub ((h1 0 2).mul (h1 1 1) |>.mul (h1 2 0))
  have hdet_cont0 : ContinuousAt (fun x => (Gtilde1_cor C x).det) 0 :=
    hdet_sm.continuousOn.continuousAt ((isOpen_ballDomain C.r_euc).mem_nhds (mem_ballDomain_zero C.r_euc_pos))
  have hopen_neg : {x : Coord5 | (Gtilde1_cor C x).det < 0} ∈ 𝓝 (0 : Coord5) :=
    hdet_cont0.preimage_mem_nhds (isOpen_Iio.mem_nhds (Gtilde1_cor_zero_det_neg C))
  obtain ⟨r_b, hr_b_pos, hr_b_sub⟩ := Metric.mem_nhds_iff.mp hopen_neg
  let r₁ : ℝ := min r_b C.r_euc
  have hr₁_pos : 0 < r₁ := lt_min hr_b_pos C.r_euc_pos
  have hr₁_le : r₁ ≤ C.r_euc := min_le_right _ _
  have hr₁_le_b : r₁ ≤ r_b := min_le_left _ _
  have hdet_neg : ∀ x ∈ ballDomain r₁, (Gtilde1_cor C x).det < 0 := by
    intro x hx
    let y : Coord5 := timeShift5 (-x 0) x
    have hy_ball : y ∈ Metric.ball (0 : Coord5) r_b := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr_b_pos]
      have hx_sq : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 < r₁ ^ 2 := by
        rw [← spatialRadius_sq]
        exact sq_lt_sq' (by linarith [spatialRadius_nonneg x, hr₁_pos]) hx
      intro i
      match i with
      | 0 => simp [y, timeShift5, hr_b_pos]
      | 1 =>
        have hy1 : y 1 = x 1 := by simp [y, timeShift5_apply]
        rw [hy1, Real.norm_eq_abs]
        exact lt_of_lt_of_le (abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4)]) hr₁_pos.le) hr₁_le_b
      | 2 =>
        have hy2 : y 2 = x 2 := by simp [y, timeShift5_apply]
        rw [hy2, Real.norm_eq_abs]
        exact lt_of_lt_of_le (abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4)]) hr₁_pos.le) hr₁_le_b
      | 3 =>
        have hy3 : y 3 = x 3 := by simp [y, timeShift5_apply]
        rw [hy3, Real.norm_eq_abs]
        exact lt_of_lt_of_le (abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 4)]) hr₁_pos.le) hr₁_le_b
      | 4 =>
        have hy4 : y 4 = x 4 := by simp [y, timeShift5_apply]
        rw [hy4, Real.norm_eq_abs]
        exact lt_of_lt_of_le (abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]) hr₁_pos.le) hr₁_le_b
    have hGt_eq : Gtilde1_cor C y = Gtilde1_cor C x := by
      ext r s; exact (Gtilde1_cor_smooth_inv C r s).2.1 (-x 0) x (ballDomain_subset_ballDomain hr₁_le hx)
    rw [← hGt_eq]; exact hr_b_sub hy_ball
  have hA_sm : ∀ r a, ContDiffOn ℝ ∞ (fun x => A_cor C x r a) (ballDomain r₁) := by
    have hG := fun i j => (Gtilde1_cor_smooth_inv C i j).1.mono (ballDomain_subset_ballDomain hr₁_le)
    have hM := fun i j => (Mtilde1_cor_smooth_inv C i j).1.mono (ballDomain_subset_ballDomain hr₁_le)
    have hinv : ContDiffOn ℝ ∞ (fun x => (Gtilde1_cor C x).det⁻¹) (ballDomain r₁) :=
      (hdet_sm.mono (ballDomain_subset_ballDomain hr₁_le)).inv fun x hx => (hdet_neg x hx).ne
    have hadj_sm : ∀ r k : Fin 3, ContDiffOn ℝ ∞ (fun x => adj3 (Gtilde1_cor C x) r k) (ballDomain r₁) := by
      intro r k
      match r, k with
      | 0, 0 => exact ((hG 1 1).mul (hG 2 2)).sub ((hG 1 2).mul (hG 2 1))
      | 0, 1 => exact ((hG 0 1).mul (hG 2 2) |>.sub ((hG 0 2).mul (hG 2 1))).neg
      | 0, 2 => exact ((hG 0 1).mul (hG 1 2)).sub ((hG 0 2).mul (hG 1 1))
      | 1, 0 => exact ((hG 1 0).mul (hG 2 2) |>.sub ((hG 1 2).mul (hG 2 0))).neg
      | 1, 1 => exact ((hG 0 0).mul (hG 2 2)).sub ((hG 0 2).mul (hG 2 0))
      | 1, 2 => exact ((hG 0 0).mul (hG 1 2) |>.sub ((hG 0 2).mul (hG 1 0))).neg
      | 2, 0 => exact ((hG 1 0).mul (hG 2 1)).sub ((hG 1 1).mul (hG 2 0))
      | 2, 1 => exact ((hG 0 0).mul (hG 2 1) |>.sub ((hG 0 1).mul (hG 2 0))).neg
      | 2, 2 => exact ((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).mul (hG 1 0))
    intro r a
    have heq : (fun x => A_cor C x r a) =
        fun x => (Gtilde1_cor C x).det⁻¹ * ∑ k : Fin 3, adj3 (Gtilde1_cor C x) r k * Mtilde1_cor C x k a :=
      funext fun x => by simp [A_cor, Matrix.mul_apply]
    rw [heq]
    exact hinv.mul (ContDiffOn.sum fun k _ => (hadj_sm r k).mul (hM k a))
  have hA_t : ∀ r a t, ∀ x ∈ ballDomain r₁, A_cor C (timeShift5 t x) r a = A_cor C x r a := by
    intro r a t x hx
    have hG : Gtilde1_cor C (timeShift5 t x) = Gtilde1_cor C x := by
      ext i j; exact (Gtilde1_cor_smooth_inv C i j).2.1 t x (ballDomain_subset_ballDomain hr₁_le hx)
    have hM : Mtilde1_cor C (timeShift5 t x) = Mtilde1_cor C x := by
      ext i j; exact (Mtilde1_cor_smooth_inv C i j).2.1 t x (ballDomain_subset_ballDomain hr₁_le hx)
    simp only [A_cor, hG, hM]
  have hA_ax : ∀ r a θL θR, ∀ x ∈ ballDomain r₁, A_cor C (axialRot5 θL θR x) r a = A_cor C x r a := by
    intro r a θL θR x hx
    have hG : Gtilde1_cor C (axialRot5 θL θR x) = Gtilde1_cor C x := by
      ext i j; exact (Gtilde1_cor_smooth_inv C i j).2.2 θL θR x (ballDomain_subset_ballDomain hr₁_le hx)
    have hM : Mtilde1_cor C (axialRot5 θL θR x) = Mtilde1_cor C x := by
      ext i j; exact (Mtilde1_cor_smooth_inv C i j).2.2 θL θR x (ballDomain_subset_ballDomain hr₁_le hx)
    simp only [A_cor, hG, hM]
  exact ⟨r₁, hr₁_pos, hr₁_le, hdet_neg, hA_sm, hA_t, hA_ax⟩

/-! ## Section 3: Closed Shift 1-Forms `omegaCor`, Compact Radial Potential `psiCorner`, and `circCornerMap` -/

/-- The smooth 1-form components `ω_r(x)` solving `gCorner (Kcoord s) (Rcoord a - ∑ r ω_r(Rcoord a) Kcoord r) = 0`. -/
def omegaCor {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (r : Fin 3) (i : Fin 5) (x : Coord5) : ℝ :=
  match i with
  | 0 => 0
  | 1 => x 1 * A_cor C x r 0
  | 2 => x 2 * A_cor C x r 0
  | 3 => x 3 * A_cor C x r 1
  | 4 => x 4 * A_cor C x r 1

/-- Continuous linear map `v ↦ ∑ i, omegaCor C r i x * v i`. -/
def omegaCorCLM {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (r : Fin 3) (x : Coord5) : Coord5 →L[ℝ] ℝ :=
  ∑ i : Fin 5, omegaCor C r i x •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i

theorem omegaCorCLM_apply {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (r : Fin 3) (x v : Coord5) :
    omegaCorCLM C r x v = ∑ i : Fin 5, omegaCor C r i x * v i := by
  simp [omegaCorCLM, smul_eq_mul]

theorem omegaCor_Kcoord_zero {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    {vL vR : ℤ × ℤ} (C : RawAxisCornerChart S q₀ vL vR) (r s : Fin 3) (x : Coord5) :
    omegaCorCLM C r x (Kcoord s x) = 0 := by
  rw [omegaCorCLM_apply]
  fin_cases s <;> simp [Fin.sum_univ_five, Kcoord, omegaCor] <;> ring

theorem omegaCor_zero_at_zero {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    {vL vR : ℤ × ℤ} (C : RawAxisCornerChart S q₀ vL vR) (r : Fin 3) (i : Fin 5) :
    omegaCor C r i 0 = 0 := by
  fin_cases i <;> simp [omegaCor]

theorem omegaCor_smooth {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) {r₁ : ℝ}
    (hA_sm : ∀ r a, ContDiffOn ℝ ∞ (fun x => A_cor C x r a) (ballDomain r₁))
    (r : Fin 3) (i : Fin 5) :
    ContDiffOn ℝ ∞ (omegaCor C r i) (ballDomain r₁) := by
  have hp : ∀ k : Fin 5, ContDiffOn ℝ ∞ (fun x : Coord5 => x k) (ballDomain r₁) :=
    fun k => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k).contDiff.contDiffOn
  fin_cases i
  · exact contDiffOn_const
  · exact (hp 1).mul (hA_sm r 0)
  · exact (hp 2).mul (hA_sm r 0)
  · exact (hp 3).mul (hA_sm r 1)
  · exact (hp 4).mul (hA_sm r 1)

private theorem inv_deriv_ball {r₁ : ℝ} {F : Coord5 → ℝ}
    (hF_sm : ContDiffOn ℝ ∞ F (ballDomain r₁))
    (hF_t : ∀ t y, y ∈ ballDomain r₁ → F (timeShift5 t y) = F y)
    (hF_ax : ∀ θL θR y, y ∈ ballDomain r₁ → F (axialRot5 θL θR y) = F y)
    {y : Coord5} (hy : y ∈ ballDomain r₁) :
    fderiv ℝ F y (Pi.single 0 1) = 0 ∧
    -y 2 * fderiv ℝ F y (Pi.single 1 1) + y 1 * fderiv ℝ F y (Pi.single 2 1) = 0 ∧
    -y 4 * fderiv ℝ F y (Pi.single 3 1) + y 3 * fderiv ℝ F y (Pi.single 4 1) = 0 := by
  have hd : DifferentiableAt ℝ F y :=
    (hF_sm.contDiffAt ((isOpen_ballDomain r₁).mem_nhds hy)).differentiableAt (by simp)
  refine ⟨?_, ?_, ?_⟩
  · have hconst : (fun t : ℝ => F (timeShift5 t y)) = fun _ => F y := funext fun t => hF_t t y hy
    have hγ : HasDerivAt (fun t : ℝ => timeShift5 t y) (Pi.single 0 1) 0 := by
      rw [hasDerivAt_pi]; intro i; fin_cases i <;> simp [timeShift5]
      · simpa using (hasDerivAt_const (0 : ℝ) (y 0)).fun_add (hasDerivAt_id' (0 : ℝ))
      · exact hasDerivAt_const (0 : ℝ) (y 1)
      · exact hasDerivAt_const (0 : ℝ) (y 2)
      · exact hasDerivAt_const (0 : ℝ) (y 3)
      · exact hasDerivAt_const (0 : ℝ) (y 4)
    have h0 : timeShift5 0 y = y := by ext i; fin_cases i <;> simp [timeShift5]
    have h1 := (by rw [h0]; exact hd.hasFDerivAt : HasFDerivAt F (fderiv ℝ F y) (timeShift5 0 y)).comp_hasDerivAt 0 hγ
    change HasDerivAt (fun t : ℝ => F (timeShift5 t y)) _ 0 at h1
    rw [hconst] at h1
    exact h1.unique (hasDerivAt_const (0 : ℝ) (F y))
  · have hconst : (fun θ : ℝ => F (axialRot5 θ 0 y)) = fun _ => F y := funext fun θ => hF_ax θ 0 y hy
    have hγ : HasDerivAt (fun θ : ℝ => axialRot5 θ 0 y) (Kcoord 1 y) 0 := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact hasDerivAt_const (0 : ℝ) (y 0)
      · simpa [axialRot5, Kcoord] using ((Real.hasDerivAt_cos 0).mul_const (y 1)).fun_sub ((Real.hasDerivAt_sin 0).mul_const (y 2))
      · simpa [axialRot5, Kcoord] using ((Real.hasDerivAt_sin 0).mul_const (y 1)).fun_add ((Real.hasDerivAt_cos 0).mul_const (y 2))
      · simpa [axialRot5, Kcoord] using hasDerivAt_const (0 : ℝ) (y 3)
      · simpa [axialRot5, Kcoord] using hasDerivAt_const (0 : ℝ) (y 4)
    have h1 := (by rw [axialRot5_zero]; exact hd.hasFDerivAt : HasFDerivAt F (fderiv ℝ F y) (axialRot5 0 0 y)).comp_hasDerivAt 0 hγ
    change HasDerivAt (fun θ : ℝ => F (axialRot5 θ 0 y)) _ 0 at h1
    rw [hconst] at h1
    have h0 := h1.unique (hasDerivAt_const (0 : ℝ) (F y))
    have hK1 : Kcoord 1 y = (-y 2) • Pi.single 1 1 + y 1 • Pi.single 2 1 := by
      ext i; fin_cases i <;> simp [Kcoord]
    rw [hK1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
    exact h0
  · have hconst : (fun θ : ℝ => F (axialRot5 0 θ y)) = fun _ => F y := funext fun θ => hF_ax 0 θ y hy
    have hγ : HasDerivAt (fun θ : ℝ => axialRot5 0 θ y) (Kcoord 2 y) 0 := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact hasDerivAt_const (0 : ℝ) (y 0)
      · simpa [axialRot5, Kcoord] using hasDerivAt_const (0 : ℝ) (y 1)
      · simpa [axialRot5, Kcoord] using hasDerivAt_const (0 : ℝ) (y 2)
      · simpa [axialRot5, Kcoord] using ((Real.hasDerivAt_cos 0).mul_const (y 3)).fun_sub ((Real.hasDerivAt_sin 0).mul_const (y 4))
      · simpa [axialRot5, Kcoord] using ((Real.hasDerivAt_sin 0).mul_const (y 3)).fun_add ((Real.hasDerivAt_cos 0).mul_const (y 4))
    have h1 := (by rw [axialRot5_zero]; exact hd.hasFDerivAt : HasFDerivAt F (fderiv ℝ F y) (axialRot5 0 0 y)).comp_hasDerivAt 0 hγ
    change HasDerivAt (fun θ : ℝ => F (axialRot5 0 θ y)) _ 0 at h1
    rw [hconst] at h1
    have h0 := h1.unique (hasDerivAt_const (0 : ℝ) (F y))
    have hK2 : Kcoord 2 y = (-y 4) • Pi.single 3 1 + y 3 • Pi.single 4 1 := by
      ext i; fin_cases i <;> simp [Kcoord]
    rw [hK2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
    exact h0

private theorem quad_flat_A_cor {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    {vL vR : ℤ × ℤ} (C : RawAxisCornerChart S q₀ vL vR) {r₁ : ℝ} (hr₁_le : r₁ ≤ C.r_euc)
    (hdet : ∀ x ∈ ballDomain r₁, (Gtilde1_cor C x).det < 0)
    (hA_sm : ∀ r a, ContDiffOn ℝ ∞ (fun x => A_cor C x r a) (ballDomain r₁))
    (r : Fin 3) :
    ∀ p q₀ : ℝ, 0 < p → 0 < q₀ → Real.sqrt (p ^ 2 + q₀ ^ 2) < r₁ →
      let y : Coord5 := ![0, p, 0, q₀, 0]
      q₀ * fderiv ℝ (fun z => A_cor C z r 1) y (Pi.single 1 1) =
        p * fderiv ℝ (fun z => A_cor C z r 0) y (Pi.single 3 1) := by
    let U : Set Plane := {w : Plane | 0 < w.1 ∧ 0 < w.2 ∧ Real.sqrt (w.1 ^ 2 + w.2 ^ 2) < r₁}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt) continuous_const))
    let secC : Plane → Coord5 := fun w => ![0, w.1, 0, w.2, 0]
    let σ : Plane → S.M := cornerRawMap C ∘ secC
    have hsecC_mem : ∀ w ∈ U, secC w ∈ ballDomain r₁ := fun w hw => by
      show spatialRadius ![0, w.1, 0, w.2, 0] < r₁
      unfold spatialRadius; simpa using hw.2.2
    have hsecC_mem_euc : ∀ w ∈ U, secC w ∈ ballDomain C.r_euc := fun w hw =>
      ballDomain_subset_ballDomain hr₁_le (hsecC_mem w hw)
    have hsecC_sm : ContDiff ℝ ∞ secC := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact contDiff_const
      · exact contDiff_fst
      · exact contDiff_const
      · exact contDiff_snd
      · exact contDiff_const
    have hσ_sm : ContMDiffOn 𝓘(ℝ, Plane) IC₅ ∞ σ U :=
      (cornerRawMap_smooth C).comp hsecC_sm.contMDiff.contMDiffOn (fun w hw => hsecC_mem_euc w hw)
    have hσ_reg : ∀ w ∈ U, σ w ∈ regularExterior S := fun w hw => by
      have hsq : ∑ i : Fin 4, (dropTime (secC w) i) ^ 2 < C.r_euc ^ 2 := by
        have hlt : spatialRadius (secC w) < C.r_euc := hsecC_mem_euc w hw
        have h1 : spatialRadius (secC w) ^ 2 < C.r_euc ^ 2 :=
          sq_lt_sq' (by linarith [spatialRadius_nonneg (secC w), C.r_euc_pos]) hlt
        rw [spatialRadius_sq] at h1
        simpa [Fin.sum_univ_four, dropTime, secC] using h1
      change S.stationFlow 0 (S.sliceMarking.map (C.sliceMap (dropTime (secC w)))) ∈ regularExterior S
      rw [S.station_zero]
      exact (C.sliceMap_regular_iff (dropTime (secC w)) hsq).mpr
        ⟨Or.inl (by simp [dropTime, secC, hw.1.ne']), Or.inl (by simp [dropTime, secC, hw.2.1.ne'])⟩
    let d : ℝ := (vL.1 : ℝ) * (vR.2 : ℝ) - (vL.2 : ℝ) * (vR.1 : ℝ)
    have hd : d ≠ 0 := corner_det_ne_zero C
    let θL_fn : ℝ → ℝ → ℝ := fun a₁ a₂ => ((vR.2 : ℝ) * a₁ - (vR.1 : ℝ) * a₂) / d
    let θR_fn : ℝ → ℝ → ℝ := fun a₁ a₂ => (-(vL.2 : ℝ) * a₁ + (vL.1 : ℝ) * a₂) / d
    have hθ_inv1 : ∀ a₁ a₂ : ℝ, (vL.1 : ℝ) * θL_fn a₁ a₂ + (vR.1 : ℝ) * θR_fn a₁ a₂ = a₁ := fun a₁ a₂ => by
      dsimp only [θL_fn, θR_fn]; rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd]; dsimp only [d]; ring
    have hθ_inv2 : ∀ a₁ a₂ : ℝ, (vL.2 : ℝ) * θL_fn a₁ a₂ + (vR.2 : ℝ) * θR_fn a₁ a₂ = a₂ := fun a₁ a₂ => by
      dsimp only [θL_fn, θR_fn]; rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd]; dsimp only [d]; ring
    have hσ_bij : ∀ w ∈ U,
        Function.Bijective (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot w)) := fun w hw => by
      let pol : (Slot → ℝ) → Coord5 := fun v =>
        timeShift5 (v (.inr 0))
          (axialRot5 (θL_fn (v (.inr 1)) (v (.inr 2))) (θR_fn (v (.inr 1)) (v (.inr 2)))
            ![0, v (.inl 0), 0, v (.inl 1), 0])
      have hθL0 : θL_fn 0 0 = 0 := by simp [θL_fn]
      have hθR0 : θR_fn 0 0 = 0 := by simp [θR_fn]
      have hpol_at : pol (planeToSlot w) = secC w := by
        ext i; fin_cases i <;> simp [pol, planeToSlot, hθL0, hθR0, timeShift5, axialRot5, secC]
      have hev : invMap S σ =ᶠ[𝓝 (planeToSlot w)] (cornerRawMap C ∘ pol) := by
        have hopen_v : IsOpen {v : Slot → ℝ | (v (.inl 0), v (.inl 1)) ∈ U} :=
          hU_open.preimage ((continuous_apply (.inl 0 : Slot)).prodMk (continuous_apply (.inl 1 : Slot)))
        filter_upwards [hopen_v.mem_nhds (by simpa [planeToSlot] using hw)] with v hv
        have hmem : secC (v (.inl 0), v (.inl 1)) ∈ ballDomain C.r_euc := hsecC_mem_euc _ hv
        simp only [Function.comp_apply, invMap, σ, pol]
        rw [cornerRawMap_timeShift5 C, cornerRawMap_axialRot5 C _ _ hmem,
          hθ_inv1, hθ_inv2]
      let L_pol : (Slot → ℝ) →L[ℝ] Coord5 :=
        ({ toFun := fun v => ![v (.inr 0), v (.inl 0), w.1 * θL_fn (v (.inr 1)) (v (.inr 2)),
            v (.inl 1), w.2 * θR_fn (v (.inr 1)) (v (.inr 2))]
           map_add' := fun a b => by ext i; fin_cases i <;> simp [θL_fn, θR_fn] <;> ring
           map_smul' := fun c a => by ext i; fin_cases i <;> simp [θL_fn, θR_fn] <;> ring } :
          (Slot → ℝ) →ₗ[ℝ] Coord5).toContinuousLinearMap
      have hpol_fd : HasFDerivAt pol L_pol (planeToSlot w) := by
        have hL_pi : L_pol = ContinuousLinearMap.pi fun i =>
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).comp L_pol := by
          ext v i; rfl
        rw [hL_pi, hasFDerivAt_pi]; intro i
        have hp : ∀ s : Slot, HasFDerivAt (fun v : Slot → ℝ => v s)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Slot => ℝ) s) (planeToSlot w) :=
          fun s => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Slot => ℝ) s).hasFDerivAt
        let L_θL : (Slot → ℝ) →L[ℝ] ℝ :=
          ({ toFun := fun v => θL_fn (v (.inr 1)) (v (.inr 2))
             map_add' := fun a b => by simp [θL_fn]; ring
             map_smul' := fun c a => by simp [θL_fn]; ring } : (Slot → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap
        let L_θR : (Slot → ℝ) →L[ℝ] ℝ :=
          ({ toFun := fun v => θR_fn (v (.inr 1)) (v (.inr 2))
             map_add' := fun a b => by simp [θR_fn]; ring
             map_smul' := fun c a => by simp [θR_fn]; ring } : (Slot → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap
        have hθL_fd : HasFDerivAt (fun v : Slot → ℝ => θL_fn (v (.inr 1)) (v (.inr 2))) L_θL (planeToSlot w) :=
          L_θL.hasFDerivAt
        have hθR_fd : HasFDerivAt (fun v : Slot → ℝ => θR_fn (v (.inr 1)) (v (.inr 2))) L_θR (planeToSlot w) :=
          L_θR.hasFDerivAt
        fin_cases i
        · change HasFDerivAt (fun v => pol v 0)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (0 : Fin 5)).comp L_pol) (planeToSlot w)
          have heq : (fun v => pol v 0) = fun v => v (.inr 0) := by
            ext v; simp [pol, timeShift5_apply, axialRot5]
          rw [heq]; exact hasFDerivAt_eq_fderiv (hp (.inr 0)) (by ext v; rfl)
        · change HasFDerivAt (fun v => pol v 1)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (1 : Fin 5)).comp L_pol) (planeToSlot w)
          have heq : (fun v => pol v 1) = fun v => Real.cos (θL_fn (v (.inr 1)) (v (.inr 2))) * v (.inl 0) := by
            ext v; simp [pol, timeShift5_apply, axialRot5]
          rw [heq]
          have hcos := (Real.hasDerivAt_cos (θL_fn (planeToSlot w (.inr 1)) (planeToSlot w (.inr 2)))).comp_hasFDerivAt (planeToSlot w) hθL_fd
          exact hasFDerivAt_eq_fderiv (hcos.fun_mul (hp (.inl 0))) (by
            ext v; simp [planeToSlot, L_pol, hθL0, Function.comp_apply])
        · change HasFDerivAt (fun v => pol v 2)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (2 : Fin 5)).comp L_pol) (planeToSlot w)
          have heq : (fun v => pol v 2) = fun v => Real.sin (θL_fn (v (.inr 1)) (v (.inr 2))) * v (.inl 0) := by
            ext v; simp [pol, timeShift5_apply, axialRot5]
          rw [heq]
          have hsin := (Real.hasDerivAt_sin (θL_fn (planeToSlot w (.inr 1)) (planeToSlot w (.inr 2)))).comp_hasFDerivAt (planeToSlot w) hθL_fd
          exact hasFDerivAt_eq_fderiv (hsin.fun_mul (hp (.inl 0))) (by
            ext v; simp [planeToSlot, L_pol, L_θL, hθL0, Function.comp_apply])
        · change HasFDerivAt (fun v => pol v 3)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (3 : Fin 5)).comp L_pol) (planeToSlot w)
          have heq : (fun v => pol v 3) = fun v => Real.cos (θR_fn (v (.inr 1)) (v (.inr 2))) * v (.inl 1) := by
            ext v; simp [pol, timeShift5_apply, axialRot5]
          rw [heq]
          have hcos := (Real.hasDerivAt_cos (θR_fn (planeToSlot w (.inr 1)) (planeToSlot w (.inr 2)))).comp_hasFDerivAt (planeToSlot w) hθR_fd
          exact hasFDerivAt_eq_fderiv (hcos.fun_mul (hp (.inl 1))) (by
            ext v; simp [planeToSlot, L_pol, hθR0, Function.comp_apply])
        · change HasFDerivAt (fun v => pol v 4)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (4 : Fin 5)).comp L_pol) (planeToSlot w)
          have heq : (fun v => pol v 4) = fun v => Real.sin (θR_fn (v (.inr 1)) (v (.inr 2))) * v (.inl 1) := by
            ext v; simp [pol, timeShift5_apply, axialRot5]
          rw [heq]
          have hsin := (Real.hasDerivAt_sin (θR_fn (planeToSlot w (.inr 1)) (planeToSlot w (.inr 2)))).comp_hasFDerivAt (planeToSlot w) hθR_fd
          exact hasFDerivAt_eq_fderiv (hsin.fun_mul (hp (.inl 1))) (by
            ext v; simp [planeToSlot, L_pol, L_θR, hθR0, Function.comp_apply])
      have hL_bij : Function.Bijective L_pol := by
        have hinj : Function.Injective L_pol := fun a b hab => by
          have h0 : a (.inr 0) = b (.inr 0) := congrFun hab 0
          have h1 : a (.inl 0) = b (.inl 0) := congrFun hab 1
          have h3 : a (.inl 1) = b (.inl 1) := congrFun hab 3
          have h2 : w.1 * θL_fn (a (.inr 1)) (a (.inr 2)) = w.1 * θL_fn (b (.inr 1)) (b (.inr 2)) :=
            congrFun hab 2
          have h4 : w.2 * θR_fn (a (.inr 1)) (a (.inr 2)) = w.2 * θR_fn (b (.inr 1)) (b (.inr 2)) :=
            congrFun hab 4
          have hθL_eq : θL_fn (a (.inr 1)) (a (.inr 2)) = θL_fn (b (.inr 1)) (b (.inr 2)) :=
            mul_left_cancel₀ hw.1.ne' h2
          have hθR_eq : θR_fn (a (.inr 1)) (a (.inr 2)) = θR_fn (b (.inr 1)) (b (.inr 2)) :=
            mul_left_cancel₀ hw.2.1.ne' h4
          have ha1 : a (.inr 1) = b (.inr 1) := by
            rw [← hθ_inv1 (a (.inr 1)) (a (.inr 2)), ← hθ_inv1 (b (.inr 1)) (b (.inr 2)), hθL_eq, hθR_eq]
          have ha2 : a (.inr 2) = b (.inr 2) := by
            rw [← hθ_inv2 (a (.inr 1)) (a (.inr 2)), ← hθ_inv2 (b (.inr 1)) (b (.inr 2)), hθL_eq, hθR_eq]
          funext s; rcases s with α | k
          · fin_cases α
            · exact h1
            · exact h3
          · fin_cases k
            · exact h0
            · exact ha1
            · exact ha2
        have hfr : Module.finrank ℝ (Slot → ℝ) = Module.finrank ℝ Coord5 := by
          simp [Fintype.card_sum]
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L_pol.toLinearMap) hfr).mp hinj⟩
      have hcomp := mfderiv_comp (planeToSlot w)
        (((cornerRawMap_smooth C).contMDiffAt ((isOpen_ballDomain C.r_euc).mem_nhds
          (by rw [hpol_at]; exact hsecC_mem_euc w hw))).mdifferentiableAt (by simp))
        hpol_fd.differentiableAt.mdifferentiableAt
      have hpt_eq : invMap S σ (planeToSlot w) = (cornerRawMap C ∘ pol) (planeToSlot w) := hev.self_of_nhds
      have haux_bij : ∀ {q₁ q₂ : S.M} (_ : q₁ = q₂)
          (T : TangentSpace 𝓘(ℝ, Slot → ℝ) (planeToSlot w) →L[ℝ] TangentSpace IC₅ q₂),
          Function.Bijective T →
          Function.Bijective ((tangentSpaceCast IC₅ q₂ q₁).toContinuousLinearMap.comp T) := by
        rintro _ _ rfl T hT; exact hT
      rw [hev.mfderiv_eq]
      apply haux_bij hpt_eq
      rw [hcomp]
      have hbij_e : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) (pol (planeToSlot w))) := by
        rw [hpol_at]; exact cornerRawMap_bijective C (hsecC_mem_euc w hw)
      have hbij_pol : Function.Bijective (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) pol (planeToSlot w)) := by
        rw [hpol_fd.hasMFDerivAt.mfderiv]; exact hL_bij
      exact hbij_e.comp hbij_pol
    -- Apply `circularity_flat_connection_of_regular_section` on `U`!
    have hcirc := circularity_flat_connection_of_regular_section S hU_open hσ_sm hσ_reg hσ_bij
    have hconn_sm := hcirc.2.1
    have hflat_U := hcirc.2.2.2.2.2
    -- Relate `A_cor` to `conn` via constant invertible `P = cornerBasisMat vL vR`!
    let P : Matrix (Fin 3) (Fin 3) ℝ := cornerBasisMat vL vR
    have hP_det : P.det ≠ 0 := by rw [cornerBasisMat_det]; exact hd
    have hP_inv_mul : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP_det)
    have hPT_inv_mul : Pᵀ⁻¹ * Pᵀ = 1 :=
      Matrix.nonsing_inv_mul Pᵀ (isUnit_iff_ne_zero.mpr (by rw [Matrix.det_transpose]; exact hP_det))
    let connFn : Plane → Matrix (Fin 3) (Fin 2) ℝ := fun w =>
      (S.killingGram (σ w))⁻¹ *
        Matrix.of fun k α => S.g.form (σ w) (killingFieldM S k (σ w))
          (mfderiv 𝓘(ℝ, Plane) IC₅ σ w (WeylBlackLens.dir α))
    have hconn_eq : ∀ w ∈ U, ∀ r' : Fin 3,
        (w.1 * A_cor C (secC w) r' 0 = ∑ k : Fin 3, P⁻¹ r' k * connFn w k 0) ∧
        (w.2 * A_cor C (secC w) r' 1 = ∑ k : Fin 3, P⁻¹ r' k * connFn w k 1) := by
      intro w hw r'
      let Gw : Matrix (Fin 3) (Fin 3) ℝ := S.killingGram (σ w)
      have hGw_det : Gw.det ≠ 0 :=
        (S.regular_orbit_gram (σ w) (hσ_reg w hw).1 (hσ_reg w hw).2).2.ne
      have hGw_inv_mul : Gw⁻¹ * Gw = 1 := Matrix.nonsing_inv_mul Gw (isUnit_iff_ne_zero.mpr hGw_det)
      let mixW : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun k α =>
        S.g.form (σ w) (killingFieldM S k (σ w)) (mfderiv 𝓘(ℝ, Plane) IC₅ σ w (WeylBlackLens.dir α))
      have hsecC_d0 : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) secC w (WeylBlackLens.dir 0) =
          (Pi.single 1 (1 : ℝ) : Coord5) := by
        let L_s : Plane →L[ℝ] Coord5 :=
          ({ toFun := secC
             map_add' := fun a b => by ext i; fin_cases i <;> simp [secC]
             map_smul' := fun c a => by ext i; fin_cases i <;> simp [secC] } : Plane →ₗ[ℝ] Coord5).toContinuousLinearMap
        have hfd : HasFDerivAt secC L_s w := L_s.hasFDerivAt
        rw [hfd.hasMFDerivAt.mfderiv]
        change secC (WeylBlackLens.dir 0) = _
        ext i; fin_cases i <;> simp [secC, WeylBlackLens.dir]
      have hsecC_d1 : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) secC w (WeylBlackLens.dir 1) =
          (Pi.single 3 (1 : ℝ) : Coord5) := by
        let L_s : Plane →L[ℝ] Coord5 :=
          ({ toFun := secC
             map_add' := fun a b => by ext i; fin_cases i <;> simp [secC]
             map_smul' := fun c a => by ext i; fin_cases i <;> simp [secC] } : Plane →ₗ[ℝ] Coord5).toContinuousLinearMap
        have hfd : HasFDerivAt secC L_s w := L_s.hasFDerivAt
        rw [hfd.hasMFDerivAt.mfderiv]
        change secC (WeylBlackLens.dir 1) = _
        ext i; fin_cases i <;> simp [secC, WeylBlackLens.dir]
      have hσ_d0 : mfderiv 𝓘(ℝ, Plane) IC₅ σ w (WeylBlackLens.dir 0) =
          mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) (secC w) (Pi.single 1 (1 : ℝ) : Coord5) := by
        have hmd_e : HasMFDerivAt 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) (secC w)
            (mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) (secC w)) :=
          (((cornerRawMap_smooth C).contMDiffAt ((isOpen_ballDomain C.r_euc).mem_nhds
            (hsecC_mem_euc w hw))).mdifferentiableAt (by simp)).hasMFDerivAt
        have hmd_s : HasMFDerivAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) secC w
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) secC w) :=
          (hsecC_sm.contMDiff.mdifferentiable (by simp) w).hasMFDerivAt
        change mfderiv 𝓘(ℝ, Plane) IC₅ (cornerRawMap C ∘ secC) w (WeylBlackLens.dir 0) = _
        rw [(hmd_e.comp w hmd_s).mfderiv]
        change mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) (secC w)
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) secC w (WeylBlackLens.dir 0)) = _
        rw [hsecC_d0]
      have hσ_d1 : mfderiv 𝓘(ℝ, Plane) IC₅ σ w (WeylBlackLens.dir 1) =
          mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) (secC w) (Pi.single 3 (1 : ℝ) : Coord5) := by
        have hmd_e : HasMFDerivAt 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) (secC w)
            (mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) (secC w)) :=
          (((cornerRawMap_smooth C).contMDiffAt ((isOpen_ballDomain C.r_euc).mem_nhds
            (hsecC_mem_euc w hw))).mdifferentiableAt (by simp)).hasMFDerivAt
        have hmd_s : HasMFDerivAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) secC w
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) secC w) :=
          (hsecC_sm.contMDiff.mdifferentiable (by simp) w).hasMFDerivAt
        change mfderiv 𝓘(ℝ, Plane) IC₅ (cornerRawMap C ∘ secC) w (WeylBlackLens.dir 1) = _
        rw [(hmd_e.comp w hmd_s).mfderiv]
        change mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) (secC w)
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) secC w (WeylBlackLens.dir 1)) = _
        rw [hsecC_d1]
      -- Identify `G_cor` with `Pᵀ * Gw * P` and `M_cor` with `(w.1, w.2) * (Pᵀ * mixW)`!
      have hG_P : ∀ a b : Fin 3, G_cor C a b (secC w) = (Pᵀ * Gw * P) a b := fun a b => by
        unfold G_cor gCorner
        rw [mfderiv_cornerRawMap_Kcoord C (hsecC_mem_euc w hw) a,
            mfderiv_cornerRawMap_Kcoord C (hsecC_mem_euc w hw) b]
        simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
          _root_.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
        have hGm : S.g.form (cornerRawMap C (secC w)) (killingFieldM S m (cornerRawMap C (secC w)))
            (killingFieldM S n (cornerRawMap C (secC w))) = Gw m n := by
          fin_cases m <;> fin_cases n <;> rfl
        rw [hGm]; dsimp only [P]; ring
      have hM_P : ∀ a : Fin 3,
          M_cor C a 0 (secC w) = w.1 * (Pᵀ * mixW) a 0 ∧
          M_cor C a 1 (secC w) = w.2 * (Pᵀ * mixW) a 1 := fun a => by
        constructor
        · unfold M_cor
          have hR0 : Rcoord 0 (secC w) = w.1 • Pi.single 1 1 := by
            ext i; fin_cases i <;> simp [Rcoord, secC]
          rw [hR0, gCorner_smul_right]
          unfold gCorner
          rw [mfderiv_cornerRawMap_Kcoord C (hsecC_mem_euc w hw) a, ← hσ_d0]
          simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
            _root_.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
            mixW, Matrix.of_apply]
          rfl
        · unfold M_cor
          have hR1 : Rcoord 1 (secC w) = w.2 • Pi.single 3 1 := by
            ext i; fin_cases i <;> simp [Rcoord, secC]
          rw [hR1, gCorner_smul_right]
          unfold gCorner
          rw [mfderiv_cornerRawMap_Kcoord C (hsecC_mem_euc w hw) a, ← hσ_d1]
          simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
            _root_.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
            mixW, Matrix.of_apply]
          rfl
      let Xmat : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun s α =>
        match α with | 0 => w.1 * A_cor C (secC w) s 0 | 1 => w.2 * A_cor C (secC w) s 1
      have hPGP_X : (Pᵀ * Gw * P) * Xmat = Pᵀ * mixW := by
        ext a α
        have hGA := G_cor_mul_A_cor C (hsecC_mem_euc w hw) (hdet (secC w) (hsecC_mem w hw)).ne a
        match α with
        | 0 =>
          apply mul_left_cancel₀ hw.1.ne'
          rw [← (hM_P a).1, ← hGA.1, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← hG_P a s]; simp [Xmat, secC]; ring
        | 1 =>
          apply mul_left_cancel₀ hw.2.1.ne'
          rw [← (hM_P a).2, ← hGA.2, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← hG_P a s]; simp [Xmat, secC]; ring
      have hX_eq : Xmat = P⁻¹ * connFn w := by
        have h1 : Gw * (P * Xmat) = mixW := by
          have h := congrArg (Pᵀ⁻¹ * ·) hPGP_X
          simp only [← Matrix.mul_assoc, hPT_inv_mul, Matrix.one_mul] at h
          simpa [Matrix.mul_assoc] using h
        have h2 : P * Xmat = connFn w := by
          have h := congrArg (Gw⁻¹ * ·) h1
          simp only [← Matrix.mul_assoc, hGw_inv_mul, Matrix.one_mul] at h
          exact h
        have h3 := congrArg (P⁻¹ * ·) h2
        simp only [← Matrix.mul_assoc, hP_inv_mul, Matrix.one_mul] at h3
        exact h3
      exact ⟨by simpa [Xmat, Matrix.mul_apply] using congrFun (congrFun hX_eq r') 0,
        by simpa [Xmat, Matrix.mul_apply] using congrFun (congrFun hX_eq r') 1⟩
    intro p q₀ hp hq₀ hRpq
    have hwU : (p, q₀) ∈ U := ⟨hp, hq₀, hRpq⟩
    have hev0 : (fun w : Plane => w.1 * A_cor C (secC w) r 0) =ᶠ[𝓝 (p, q₀)]
        (fun w : Plane => ∑ k : Fin 3, P⁻¹ r k * connFn w k 0) := by
      filter_upwards [hU_open.mem_nhds hwU] with w hw; exact (hconn_eq w hw r).1
    have hev1 : (fun w : Plane => w.2 * A_cor C (secC w) r 1) =ᶠ[𝓝 (p, q₀)]
        (fun w : Plane => ∑ k : Fin 3, P⁻¹ r k * connFn w k 1) := by
      filter_upwards [hU_open.mem_nhds hwU] with w hw; exact (hconn_eq w hw r).2
    have hdiff_c : ∀ k α, DifferentiableAt ℝ (fun w : Plane => connFn w k α) (p, q₀) := fun k α =>
      ((hconn_sm k α).contDiffAt (hU_open.mem_nhds hwU)).differentiableAt (by simp)
    have hfd_sum : ∀ α : Fin 2, ∀ v : Plane,
        fderiv ℝ (fun w : Plane => ∑ k : Fin 3, P⁻¹ r k * connFn w k α) (p, q₀) v =
          ∑ k : Fin 3, P⁻¹ r k * fderiv ℝ (fun w : Plane => connFn w k α) (p, q₀) v := fun α v => by
      have hfd : HasFDerivAt (fun w : Plane => ∑ k : Fin 3, P⁻¹ r k * connFn w k α)
          (∑ k : Fin 3, P⁻¹ r k • fderiv ℝ (fun w : Plane => connFn w k α) (p, q₀)) (p, q₀) :=
        HasFDerivAt.fun_sum fun k _ => (hdiff_c k α).hasFDerivAt.const_mul (P⁻¹ r k)
      rw [hfd.fderiv]
      simp [smul_eq_mul]
    have hfl : fderiv ℝ (fun w : Plane => w.2 * A_cor C (secC w) r 1) (p, q₀) (WeylBlackLens.dir 0) =
        fderiv ℝ (fun w : Plane => w.1 * A_cor C (secC w) r 0) (p, q₀) (WeylBlackLens.dir 1) := by
      rw [hev1.fderiv_eq, hev0.fderiv_eq, hfd_sum 1, hfd_sum 0]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hfk := hflat_U (p, q₀) hwU k
      unfold WeylMap.partialP at hfk
      rw [hfk]
    let L_s : Plane →L[ℝ] Coord5 :=
      ({ toFun := secC
         map_add' := fun a b => by ext i; fin_cases i <;> simp [secC]
         map_smul' := fun c a => by ext i; fin_cases i <;> simp [secC] } : Plane →ₗ[ℝ] Coord5).toContinuousLinearMap
    have hA1_d : DifferentiableAt ℝ (fun z => A_cor C z r 1) (secC (p, q₀)) :=
      ((hA_sm r 1).contDiffAt ((isOpen_ballDomain r₁).mem_nhds (hsecC_mem (p, q₀) hwU))).differentiableAt (by simp)
    have hA0_d : DifferentiableAt ℝ (fun z => A_cor C z r 0) (secC (p, q₀)) :=
      ((hA_sm r 0).contDiffAt ((isOpen_ballDomain r₁).mem_nhds (hsecC_mem (p, q₀) hwU))).differentiableAt (by simp)
    have hfd1 : HasFDerivAt (fun w : Plane => w.2 * A_cor C (secC w) r 1) _ (p, q₀) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fun_mul (hA1_d.hasFDerivAt.comp (p, q₀) L_s.hasFDerivAt)
    have hfd0 : HasFDerivAt (fun w : Plane => w.1 * A_cor C (secC w) r 0) _ (p, q₀) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fun_mul (hA0_d.hasFDerivAt.comp (p, q₀) L_s.hasFDerivAt)
    rw [hfd1.fderiv, hfd0.fderiv] at hfl
    have hL0 : L_s (WeylBlackLens.dir 0) = Pi.single 1 1 := by
      ext i; fin_cases i <;> simp [L_s, secC, WeylBlackLens.dir]
    have hL1 : L_s (WeylBlackLens.dir 1) = Pi.single 3 1 := by
      ext i; fin_cases i <;> simp [L_s, secC, WeylBlackLens.dir]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, hL0, hL1] at hfl
    simpa [WeylBlackLens.dir] using hfl

/-- **Closedness of `omegaCor C r` on `ballDomain r₁`:**
`fderiv (omegaCor C r j) x e_0 = 0` and
`fderiv (omegaCor C r j) x e_i = fderiv (omegaCor C r i) x e_j` for all `x ∈ ballDomain r₁`. -/
theorem omegaCor_closed {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) {r₁ : ℝ} (hr₁_le : r₁ ≤ C.r_euc)
    (hdet : ∀ x ∈ ballDomain r₁, (Gtilde1_cor C x).det < 0)
    (hA_sm : ∀ r a, ContDiffOn ℝ ∞ (fun x => A_cor C x r a) (ballDomain r₁))
    (hA_t : ∀ r a t, ∀ x ∈ ballDomain r₁, A_cor C (timeShift5 t x) r a = A_cor C x r a)
    (hA_ax : ∀ r a θL θR, ∀ x ∈ ballDomain r₁, A_cor C (axialRot5 θL θR x) r a = A_cor C x r a)
    (r : Fin 3) {x : Coord5} (hx : x ∈ ballDomain r₁) :
    (∀ j : Fin 5, fderiv ℝ (omegaCor C r j) x (Pi.single 0 1) = 0) ∧
    (∀ i j : Fin 5, fderiv ℝ (omegaCor C r j) x (Pi.single i 1) =
      fderiv ℝ (omegaCor C r i) x (Pi.single j 1)) := by
  have _ := hdet
  -- Part 1: `∂₀ (omegaCor C r j) x = 0`
  have hpart0 : ∀ j : Fin 5, fderiv ℝ (omegaCor C r j) x (Pi.single 0 1) = 0 := fun j => by
    have hA0d := (inv_deriv_ball (hA_sm r 0) (hA_t r 0) (hA_ax r 0) hx).1
    have hA1d := (inv_deriv_ball (hA_sm r 1) (hA_t r 1) (hA_ax r 1) hx).1
    have hA0_diff : DifferentiableAt ℝ (fun z => A_cor C z r 0) x :=
      ((hA_sm r 0).contDiffAt ((isOpen_ballDomain r₁).mem_nhds hx)).differentiableAt (by simp)
    have hA1_diff : DifferentiableAt ℝ (fun z => A_cor C z r 1) x :=
      ((hA_sm r 1).contDiffAt ((isOpen_ballDomain r₁).mem_nhds hx)).differentiableAt (by simp)
    have hp_fd : ∀ k : Fin 5, HasFDerivAt (fun z : Coord5 => z k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k) x :=
      fun k => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k).hasFDerivAt
    fin_cases j
    · change fderiv ℝ (fun _ : Coord5 => (0 : ℝ)) x (Pi.single 0 1) = 0; simp
    · have hfd := (hp_fd 1).fun_mul hA0_diff.hasFDerivAt
      change fderiv ℝ (fun z => z 1 * A_cor C z r 0) x (Pi.single 0 1) = 0
      rw [hfd.fderiv]; simp [hA0d]
    · have hfd := (hp_fd 2).fun_mul hA0_diff.hasFDerivAt
      change fderiv ℝ (fun z => z 2 * A_cor C z r 0) x (Pi.single 0 1) = 0
      rw [hfd.fderiv]; simp [hA0d]
    · have hfd := (hp_fd 3).fun_mul hA1_diff.hasFDerivAt
      change fderiv ℝ (fun z => z 3 * A_cor C z r 1) x (Pi.single 0 1) = 0
      rw [hfd.fderiv]; simp [hA1d]
    · have hfd := (hp_fd 4).fun_mul hA1_diff.hasFDerivAt
      change fderiv ℝ (fun z => z 4 * A_cor C z r 1) x (Pi.single 0 1) = 0
      rw [hfd.fderiv]; simp [hA1d]
  refine ⟨hpart0, ?_⟩
  -- Part 2: Prove closedness on the dense open set `{p > 0 ∧ q₀ > 0} ∩ ballDomain r₁`, then extend by continuity!
  have hclosed_dense : ∀ y ∈ ballDomain r₁,
      0 < y 1 ^ 2 + y 2 ^ 2 → 0 < y 3 ^ 2 + y 4 ^ 2 →
      ∀ i j : Fin 5,
        fderiv ℝ (omegaCor C r j) y (Pi.single i 1) =
          fderiv ℝ (omegaCor C r i) y (Pi.single j 1) := by
    intro y hy hp_pos hq_pos i j
    have hA0_diff : DifferentiableAt ℝ (fun z => A_cor C z r 0) y :=
      ((hA_sm r 0).contDiffAt ((isOpen_ballDomain r₁).mem_nhds hy)).differentiableAt (by simp)
    have hA1_diff : DifferentiableAt ℝ (fun z => A_cor C z r 1) y :=
      ((hA_sm r 1).contDiffAt ((isOpen_ballDomain r₁).mem_nhds hy)).differentiableAt (by simp)
    have hA0_inv := inv_deriv_ball (hA_sm r 0) (hA_t r 0) (hA_ax r 0) hy
    have hA1_inv := inv_deriv_ball (hA_sm r 1) (hA_t r 1) (hA_ax r 1) hy
    have hcross : ∀ (i0 : Fin 5) (j0 : Fin 5), (i0 = 1 ∨ i0 = 2) → (j0 = 3 ∨ j0 = 4) →
        y j0 * fderiv ℝ (fun z => A_cor C z r 1) y (Pi.single i0 1) =
          y i0 * fderiv ℝ (fun z => A_cor C z r 0) y (Pi.single j0 1) := by
      let p : ℝ := Real.sqrt (y 1 ^ 2 + y 2 ^ 2)
      let q₀ : ℝ := Real.sqrt (y 3 ^ 2 + y 4 ^ 2)
      have hp : 0 < p := Real.sqrt_pos.mpr hp_pos
      have hq₀ : 0 < q₀ := Real.sqrt_pos.mpr hq_pos
      have hp2 : p ^ 2 = y 1 ^ 2 + y 2 ^ 2 := Real.sq_sqrt hp_pos.le
      have hq2 : q₀ ^ 2 = y 3 ^ 2 + y 4 ^ 2 := Real.sq_sqrt hq_pos.le
      have hRpq : Real.sqrt (p ^ 2 + q₀ ^ 2) < r₁ := by
        have hy' : spatialRadius y < r₁ := hy
        unfold spatialRadius at hy'
        rw [hp2, hq2]; convert hy' using 2; ring
      let y0 : Coord5 := ![0, p, 0, q₀, 0]
      have hy0_mem : y0 ∈ ballDomain r₁ := by
        show spatialRadius y0 < r₁; unfold spatialRadius; simpa [y0] using hRpq
      obtain ⟨φ₁, hc1, hs1⟩ : ∃ φ₁ : ℝ, Real.cos φ₁ = y 1 / p ∧ Real.sin φ₁ = y 2 / p := by
        have hsq : (y 1 / p) ^ 2 + (y 2 / p) ^ 2 = 1 := by field_simp [hp.ne']; linarith
        refine ⟨Complex.arg ⟨y 1 / p, y 2 / p⟩, ?_, ?_⟩
        · have hn : ‖(⟨y 1 / p, y 2 / p⟩ : ℂ)‖ = 1 := by rw [Complex.norm_def, Complex.normSq_apply]; simp [← sq, hsq]
          simpa [hn] using Complex.cos_arg (x := (⟨y 1 / p, y 2 / p⟩ : ℂ)) (by intro h0; rw [h0, norm_zero] at hn; norm_num at hn)
        · have hn : ‖(⟨y 1 / p, y 2 / p⟩ : ℂ)‖ = 1 := by rw [Complex.norm_def, Complex.normSq_apply]; simp [← sq, hsq]
          simpa [hn] using Complex.sin_arg (x := (⟨y 1 / p, y 2 / p⟩ : ℂ))
      obtain ⟨φ₂, hc2, hs2⟩ : ∃ φ₂ : ℝ, Real.cos φ₂ = y 3 / q₀ ∧ Real.sin φ₂ = y 4 / q₀ := by
        have hsq : (y 3 / q₀) ^ 2 + (y 4 / q₀) ^ 2 = 1 := by field_simp [hq₀.ne']; linarith
        refine ⟨Complex.arg ⟨y 3 / q₀, y 4 / q₀⟩, ?_, ?_⟩
        · have hn : ‖(⟨y 3 / q₀, y 4 / q₀⟩ : ℂ)‖ = 1 := by rw [Complex.norm_def, Complex.normSq_apply]; simp [← sq, hsq]
          simpa [hn] using Complex.cos_arg (x := (⟨y 3 / q₀, y 4 / q₀⟩ : ℂ)) (by intro h0; rw [h0, norm_zero] at hn; norm_num at hn)
        · have hn : ‖(⟨y 3 / q₀, y 4 / q₀⟩ : ℂ)‖ = 1 := by rw [Complex.norm_def, Complex.normSq_apply]; simp [← sq, hsq]
          simpa [hn] using Complex.sin_arg (x := (⟨y 3 / q₀, y 4 / q₀⟩ : ℂ))
      have hy_rot : timeShift5 (y 0) (axialRot5 φ₁ φ₂ y0) = y := by
        ext k; fin_cases k
        · simp [timeShift5, axialRot5, y0]
        · simp [timeShift5, axialRot5, y0, hc1]; field_simp [hp.ne']
        · simp [timeShift5, axialRot5, y0, hs1]; field_simp [hp.ne']
        · simp [timeShift5, axialRot5, y0, hc2]; field_simp [hq₀.ne']
        · simp [timeShift5, axialRot5, y0, hs2]; field_simp [hq₀.ne']
      have hpush_A : ∀ (a : Fin 2) (v : Coord5),
          fderiv ℝ (fun z => A_cor C z r a) y v =
            fderiv ℝ (fun z => A_cor C z r a) y0 (axialRot5 (-φ₁) (-φ₂) v) := fun a v => by
        let T : Coord5 → Coord5 := fun z => timeShift5 (-y 0) (axialRot5 (-φ₁) (-φ₂) z)
        have hTy : T y = y0 := by
          have h0 : T (timeShift5 (y 0) (axialRot5 φ₁ φ₂ y0)) = y0 := by
            dsimp only [T]
            rw [← timeShift5_axialRot5_comm, ← axialRot5_add]
            ext k; fin_cases k <;> simp [timeShift5_apply, axialRot5, y0]
          rw [← hy_rot]; exact h0
        have hT_fd : HasFDerivAt T (axialRot5CLM (-φ₁) (-φ₂)).toContinuousLinearMap y := by
          have heq : T = fun z => (axialRot5CLM (-φ₁) (-φ₂)).toContinuousLinearMap z + (-y 0) • Pi.single 0 1 := by
            ext z; rfl
          rw [heq]; exact (axialRot5CLM (-φ₁) (-φ₂)).toContinuousLinearMap.hasFDerivAt.add_const _
        have hev_A : (fun z => A_cor C z r a) =ᶠ[𝓝 y] (fun z => A_cor C (T z) r a) := by
          filter_upwards [(isOpen_ballDomain r₁).mem_nhds hy] with z hz
          dsimp only [T]
          have hz_ax : axialRot5 (-φ₁) (-φ₂) z ∈ ballDomain r₁ := mem_ballDomain_axialRot5 _ _ hz
          rw [hA_t r a (-y 0) _ hz_ax, hA_ax r a (-φ₁) (-φ₂) z hz]
        have hd0 : DifferentiableAt ℝ (fun z => A_cor C z r a) y0 :=
          ((hA_sm r a).contDiffAt ((isOpen_ballDomain r₁).mem_nhds hy0_mem)).differentiableAt (by simp)
        have hcomp := ((by rw [hTy]; exact hd0.hasFDerivAt : HasFDerivAt (fun z => A_cor C z r a)
          (fderiv ℝ (fun z => A_cor C z r a) y0) (T y)).comp y hT_fd).fderiv
        rw [hev_A.fderiv_eq]
        change fderiv ℝ ((fun z => A_cor C z r a) ∘ T) y v = _
        rw [hcomp]; rfl
      have hA1_d2 : fderiv ℝ (fun z => A_cor C z r 1) y0 (Pi.single 2 1) = 0 := by
        have h := (inv_deriv_ball (hA_sm r 1) (hA_t r 1) (hA_ax r 1) hy0_mem).2.1
        simp only [y0, Matrix.cons_val_one, Matrix.cons_val, neg_zero, zero_mul, zero_add] at h
        exact (mul_eq_zero.mp h).resolve_left hp.ne'
      have hA0_d4 : fderiv ℝ (fun z => A_cor C z r 0) y0 (Pi.single 4 1) = 0 := by
        have h := (inv_deriv_ball (hA_sm r 0) (hA_t r 0) (hA_ax r 0) hy0_mem).2.2
        simp only [y0, Matrix.cons_val, neg_zero, zero_mul, zero_add] at h
        exact (mul_eq_zero.mp h).resolve_left hq₀.ne'
      have hfl := quad_flat_A_cor C hr₁_le hdet hA_sm r p q₀ hp hq₀ hRpq
      have hrot_e1 : axialRot5 (-φ₁) (-φ₂) (Pi.single 1 1) =
          Real.cos φ₁ • Pi.single 1 1 + (-Real.sin φ₁) • Pi.single 2 1 := by
        ext k; fin_cases k <;> simp [axialRot5, Real.cos_neg, Real.sin_neg]
      have hrot_e2 : axialRot5 (-φ₁) (-φ₂) (Pi.single 2 1) =
          Real.sin φ₁ • Pi.single 1 1 + Real.cos φ₁ • Pi.single 2 1 := by
        ext k; fin_cases k <;> simp [axialRot5, Real.cos_neg, Real.sin_neg]
      have hrot_e3 : axialRot5 (-φ₁) (-φ₂) (Pi.single 3 1) =
          Real.cos φ₂ • Pi.single 3 1 + (-Real.sin φ₂) • Pi.single 4 1 := by
        ext k; fin_cases k <;> simp [axialRot5, Real.cos_neg, Real.sin_neg]
      have hrot_e4 : axialRot5 (-φ₁) (-φ₂) (Pi.single 4 1) =
          Real.sin φ₂ • Pi.single 3 1 + Real.cos φ₂ • Pi.single 4 1 := by
        ext k; fin_cases k <;> simp [axialRot5, Real.cos_neg, Real.sin_neg]
      have hy1 : y 1 = p * Real.cos φ₁ := by rw [hc1]; field_simp [hp.ne']
      have hy2 : y 2 = p * Real.sin φ₁ := by rw [hs1]; field_simp [hp.ne']
      have hy3 : y 3 = q₀ * Real.cos φ₂ := by rw [hc2]; field_simp [hq₀.ne']
      have hy4 : y 4 = q₀ * Real.sin φ₂ := by rw [hs2]; field_simp [hq₀.ne']
      intro i0 j0 hi0 hj0
      rcases hi0 with rfl | rfl <;> rcases hj0 with rfl | rfl
      · rw [hpush_A 1, hpush_A 0, hrot_e1, hrot_e3]
        simp only [map_add, map_smul, smul_eq_mul, hA1_d2, hA0_d4, mul_zero, add_zero]
        rw [hy1, hy3]; linear_combination Real.cos φ₁ * Real.cos φ₂ * hfl
      · rw [hpush_A 1, hpush_A 0, hrot_e1, hrot_e4]
        simp only [map_add, map_smul, smul_eq_mul, hA1_d2, hA0_d4, mul_zero, add_zero]
        rw [hy1, hy4]; linear_combination Real.cos φ₁ * Real.sin φ₂ * hfl
      · rw [hpush_A 1, hpush_A 0, hrot_e2, hrot_e3]
        simp only [map_add, map_smul, smul_eq_mul, hA1_d2, hA0_d4, mul_zero, add_zero]
        rw [hy2, hy3]; linear_combination Real.sin φ₁ * Real.cos φ₂ * hfl
      · rw [hpush_A 1, hpush_A 0, hrot_e2, hrot_e4]
        simp only [map_add, map_smul, smul_eq_mul, hA1_d2, hA0_d4, mul_zero, add_zero]
        rw [hy2, hy4]; linear_combination Real.sin φ₁ * Real.sin φ₂ * hfl
    have hfd_om : ∀ k l : Fin 5,
        fderiv ℝ (omegaCor C r k) y (Pi.single l 1) =
          match k with
          | 0 => 0
          | 1 => (if l = 1 then A_cor C y r 0 else 0) + y 1 * fderiv ℝ (fun z => A_cor C z r 0) y (Pi.single l 1)
          | 2 => (if l = 2 then A_cor C y r 0 else 0) + y 2 * fderiv ℝ (fun z => A_cor C z r 0) y (Pi.single l 1)
          | 3 => (if l = 3 then A_cor C y r 1 else 0) + y 3 * fderiv ℝ (fun z => A_cor C z r 1) y (Pi.single l 1)
          | 4 => (if l = 4 then A_cor C y r 1 else 0) + y 4 * fderiv ℝ (fun z => A_cor C z r 1) y (Pi.single l 1) := by
      have hp_fd : ∀ m : Fin 5, HasFDerivAt (fun z : Coord5 => z m)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) m) y :=
        fun m => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) m).hasFDerivAt
      intro k l; fin_cases k
      · change fderiv ℝ (fun _ : Coord5 => (0 : ℝ)) y (Pi.single l 1) = 0; simp
      · have hfd := (hp_fd 1).fun_mul hA0_diff.hasFDerivAt
        change fderiv ℝ (fun z => z 1 * A_cor C z r 0) y (Pi.single l 1) =
          (if l = 1 then A_cor C y r 0 else 0) + y 1 * fderiv ℝ (fun z => A_cor C z r 0) y (Pi.single l 1)
        rw [hfd.fderiv]; simp [Pi.single_apply, eq_comm]; ring
      · have hfd := (hp_fd 2).fun_mul hA0_diff.hasFDerivAt
        change fderiv ℝ (fun z => z 2 * A_cor C z r 0) y (Pi.single l 1) =
          (if l = 2 then A_cor C y r 0 else 0) + y 2 * fderiv ℝ (fun z => A_cor C z r 0) y (Pi.single l 1)
        rw [hfd.fderiv]; simp [Pi.single_apply, eq_comm]; ring
      · have hfd := (hp_fd 3).fun_mul hA1_diff.hasFDerivAt
        change fderiv ℝ (fun z => z 3 * A_cor C z r 1) y (Pi.single l 1) =
          (if l = 3 then A_cor C y r 1 else 0) + y 3 * fderiv ℝ (fun z => A_cor C z r 1) y (Pi.single l 1)
        rw [hfd.fderiv]; simp [Pi.single_apply, eq_comm]; ring
      · have hfd := (hp_fd 4).fun_mul hA1_diff.hasFDerivAt
        change fderiv ℝ (fun z => z 4 * A_cor C z r 1) y (Pi.single l 1) =
          (if l = 4 then A_cor C y r 1 else 0) + y 4 * fderiv ℝ (fun z => A_cor C z r 1) y (Pi.single l 1)
        rw [hfd.fderiv]; simp [Pi.single_apply, eq_comm]; ring
    rw [hfd_om j i, hfd_om i j]
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => simp only [Fin.reduceEq, ↓reduceIte, hA0_inv.1, mul_zero, add_zero]
    | 0, 2 => simp only [Fin.reduceEq, ↓reduceIte, hA0_inv.1, mul_zero, add_zero]
    | 0, 3 => simp only [Fin.reduceEq, ↓reduceIte, hA1_inv.1, mul_zero, add_zero]
    | 0, 4 => simp only [Fin.reduceEq, ↓reduceIte, hA1_inv.1, mul_zero, add_zero]
    | 1, 0 => simp only [Fin.reduceEq, ↓reduceIte, hA0_inv.1, mul_zero, add_zero]
    | 1, 1 => rfl
    | 1, 2 => simp only [Fin.reduceEq, ↓reduceIte, zero_add]; linarith [hA0_inv.2.1]
    | 1, 3 => simp only [Fin.reduceEq, ↓reduceIte, zero_add]; exact hcross 1 3 (Or.inl rfl) (Or.inl rfl)
    | 1, 4 => simp only [Fin.reduceEq, ↓reduceIte, zero_add]; exact hcross 1 4 (Or.inl rfl) (Or.inr rfl)
    | 2, 0 => simp only [Fin.reduceEq, ↓reduceIte, hA0_inv.1, mul_zero, add_zero]
    | 2, 1 => simp only [Fin.reduceEq, ↓reduceIte, zero_add]; linarith [hA0_inv.2.1]
    | 2, 2 => rfl
    | 2, 3 => simp only [Fin.reduceEq, ↓reduceIte, zero_add]; exact hcross 2 3 (Or.inr rfl) (Or.inl rfl)
    | 2, 4 => simp only [Fin.reduceEq, ↓reduceIte, zero_add]; exact hcross 2 4 (Or.inr rfl) (Or.inr rfl)
    | 3, 0 => simp only [Fin.reduceEq, ↓reduceIte, hA1_inv.1, mul_zero, add_zero]
    | 3, 1 => simp only [Fin.reduceEq, ↓reduceIte, zero_add]; exact (hcross 1 3 (Or.inl rfl) (Or.inl rfl)).symm
    | 3, 2 => simp only [Fin.reduceEq, ↓reduceIte, zero_add]; exact (hcross 2 3 (Or.inr rfl) (Or.inl rfl)).symm
    | 3, 3 => rfl
    | 3, 4 => simp only [Fin.reduceEq, ↓reduceIte, zero_add]; linarith [hA1_inv.2.2]
    | 4, 0 => simp only [Fin.reduceEq, ↓reduceIte, hA1_inv.1, mul_zero, add_zero]
    | 4, 1 => simp only [Fin.reduceEq, ↓reduceIte, zero_add]; exact (hcross 1 4 (Or.inl rfl) (Or.inr rfl)).symm
    | 4, 2 => simp only [Fin.reduceEq, ↓reduceIte, zero_add]; exact (hcross 2 4 (Or.inr rfl) (Or.inr rfl)).symm
    | 4, 3 => simp only [Fin.reduceEq, ↓reduceIte, zero_add]; linarith [hA1_inv.2.2]
    | 4, 4 => rfl
  intro i j
  have hom_sm : ∀ k : Fin 5, ContDiffOn ℝ ∞ (omegaCor C r k) (ballDomain r₁) :=
    omegaCor_smooth C hA_sm r
  let D : Coord5 → ℝ := fun y =>
    fderiv ℝ (omegaCor C r j) y (Pi.single i 1) - fderiv ℝ (omegaCor C r i) y (Pi.single j 1)
  have hD_cont : ContinuousAt D x := by
    have hc : ∀ a b : Fin 5, ContinuousOn (fun y => fderiv ℝ (omegaCor C r a) y (Pi.single b 1)) (ballDomain r₁) :=
      fun a b => (((hom_sm a).fderiv_of_isOpen (m := ∞) (isOpen_ballDomain r₁) (by simp)).clm_apply
        contDiffOn_const).continuousOn
    exact ((hc j i).continuousAt ((isOpen_ballDomain r₁).mem_nhds hx)).sub
      ((hc i j).continuousAt ((isOpen_ballDomain r₁).mem_nhds hx))
  let sgn : ℝ → ℝ := fun a => if 0 ≤ a then 1 else -1
  let seq : ℕ → Coord5 := fun n =>
    ![x 0, x 1 + sgn (x 1) / (n + 1 : ℝ), x 2, x 3 + sgn (x 3) / (n + 1 : ℝ), x 4]
  have hseq_tend : Tendsto seq atTop (𝓝 x) := by
    rw [tendsto_pi_nhds]; intro k
    fin_cases k
    · exact tendsto_const_nhds
    · simpa [seq] using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := sgn (x 1))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    · exact tendsto_const_nhds
    · simpa [seq] using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := sgn (x 3))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    · exact tendsto_const_nhds
  have hseq_D0 : ∀ᶠ n in atTop, D (seq n) = 0 := by
    filter_upwards [hseq_tend.eventually ((isOpen_ballDomain r₁).mem_nhds hx)] with n hn
    have hpos_pert : ∀ a : ℝ, 0 < (a + sgn a / (n + 1 : ℝ)) ^ 2 := fun a => by
      have hdiv_pos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      dsimp only [sgn]; split_ifs with ha
      · positivity
      · push Not at ha
        have hneg : a + (-1) / (n + 1 : ℝ) < 0 := by rw [neg_div]; linarith
        exact sq_pos_of_neg hneg
    have hp_n : 0 < (seq n) 1 ^ 2 + (seq n) 2 ^ 2 := by
      simp only [seq, Matrix.cons_val_one, Matrix.cons_val]; linarith [hpos_pert (x 1), sq_nonneg (x 2)]
    have hq_n : 0 < (seq n) 3 ^ 2 + (seq n) 4 ^ 2 := by
      simp only [seq, Matrix.cons_val]; linarith [hpos_pert (x 3), sq_nonneg (x 4)]
    exact sub_eq_zero.mpr (hclosed_dense (seq n) hn hp_n hq_n i j)
  have hlim : Tendsto (D ∘ seq) atTop (𝓝 (D x)) := hD_cont.tendsto.comp hseq_tend
  have hlim0 : Tendsto (D ∘ seq) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr' (hseq_D0.mono fun _ h => h.symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim hlim0)

private theorem spatialRadius_scaleSpatial_abs (t : ℝ) (x : Coord5) :
    spatialRadius (scaleSpatial t x) = |t| * spatialRadius x := by
  unfold spatialRadius
  have hsum : (scaleSpatial t x 1) ^ 2 + (scaleSpatial t x 2) ^ 2 +
      (scaleSpatial t x 3) ^ 2 + (scaleSpatial t x 4) ^ 2 =
      t ^ 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) := by
    simp [scaleSpatial]; ring
  rw [hsum, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

/-- Compact radial Poincaré shift potential `psiCorner C r x = -∫₀¹ ∑ i, ω_r,i(scaleSpatial t x) x_i dt`,
satisfying `psiCorner C r 0 = 0`, `timeShift5`- and `axialRot5`-invariance, `C^∞` smoothness, and
`HasFDerivAt (psiCorner C r) (-omegaCorCLM C r x) x` on all of `ballDomain r₁`. -/
def psiCorner {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (r : Fin 3) (x : Coord5) : ℝ :=
  -∫ t in (0 : ℝ)..1, ∑ i : Fin 5, omegaCor C r i (scaleSpatial t x) * x i

theorem psiCorner_zero {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (r : Fin 3) :
    psiCorner C r 0 = 0 := by
  simp [psiCorner]

theorem psiCorner_timeShift5 {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) {r₁ : ℝ}
    (hA_t : ∀ r a t, ∀ x ∈ ballDomain r₁, A_cor C (timeShift5 t x) r a = A_cor C x r a)
    (r : Fin 3) (s : ℝ) {x : Coord5} (hx : x ∈ ballDomain r₁) :
    psiCorner C r (timeShift5 s x) = psiCorner C r x := by
  unfold psiCorner
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have htx : scaleSpatial t x ∈ ballDomain r₁ := by
    show spatialRadius (scaleSpatial t x) < r₁
    rw [spatialRadius_scaleSpatial ht.1]
    calc t * spatialRadius x ≤ 1 * spatialRadius x :=
          mul_le_mul_of_nonneg_right ht.2 (spatialRadius_nonneg x)
      _ = spatialRadius x := one_mul _
      _ < r₁ := hx
  rw [scaleSpatial_timeShift5]
  refine Finset.sum_congr rfl fun i _ => ?_
  fin_cases i
  · simp [omegaCor]
  · simp [omegaCor, timeShift5_apply, hA_t r 0 s _ htx]
  · simp [omegaCor, timeShift5_apply, hA_t r 0 s _ htx]
  · simp [omegaCor, timeShift5_apply, hA_t r 1 s _ htx]
  · simp [omegaCor, timeShift5_apply, hA_t r 1 s _ htx]

theorem psiCorner_axialRot5 {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) {r₁ : ℝ}
    (hA_ax : ∀ r a θL θR, ∀ x ∈ ballDomain r₁, A_cor C (axialRot5 θL θR x) r a = A_cor C x r a)
    (r : Fin 3) (θL θR : ℝ) {x : Coord5} (hx : x ∈ ballDomain r₁) :
    psiCorner C r (axialRot5 θL θR x) = psiCorner C r x := by
  unfold psiCorner
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have htx : scaleSpatial t x ∈ ballDomain r₁ := by
    show spatialRadius (scaleSpatial t x) < r₁
    rw [spatialRadius_scaleSpatial ht.1]
    calc t * spatialRadius x ≤ 1 * spatialRadius x :=
          mul_le_mul_of_nonneg_right ht.2 (spatialRadius_nonneg x)
      _ = spatialRadius x := one_mul _
      _ < r₁ := hx
  have hA0 : A_cor C (scaleSpatial t (axialRot5 θL θR x)) r 0 = A_cor C (scaleSpatial t x) r 0 := by
    rw [scaleSpatial_axialRot5]; exact hA_ax r 0 θL θR _ htx
  have hA1 : A_cor C (scaleSpatial t (axialRot5 θL θR x)) r 1 = A_cor C (scaleSpatial t x) r 1 := by
    rw [scaleSpatial_axialRot5]; exact hA_ax r 1 θL θR _ htx
  have hsc : ∀ (y : Coord5), scaleSpatial t y 1 = t * y 1 ∧ scaleSpatial t y 2 = t * y 2 ∧
      scaleSpatial t y 3 = t * y 3 ∧ scaleSpatial t y 4 = t * y 4 := fun y =>
    ⟨rfl, rfl, rfl, rfl⟩
  simp only [Fin.sum_univ_five, omegaCor, zero_mul, zero_add, hA0, hA1,
    (hsc x).1, (hsc x).2.1, (hsc x).2.2.1, (hsc x).2.2.2,
    (hsc (axialRot5 θL θR x)).1, (hsc (axialRot5 θL θR x)).2.1,
    (hsc (axialRot5 θL θR x)).2.2.1, (hsc (axialRot5 θL θR x)).2.2.2]
  have h12 : (axialRot5 θL θR x 1) ^ 2 + (axialRot5 θL θR x 2) ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by
    change (Real.cos θL * x 1 - Real.sin θL * x 2) ^ 2 +
        (Real.sin θL * x 1 + Real.cos θL * x 2) ^ 2 = x 1 ^ 2 + x 2 ^ 2
    have hcs := Real.cos_sq_add_sin_sq θL
    linear_combination (x 1 ^ 2 + x 2 ^ 2) * hcs
  have h34 : (axialRot5 θL θR x 3) ^ 2 + (axialRot5 θL θR x 4) ^ 2 = x 3 ^ 2 + x 4 ^ 2 := by
    change (Real.cos θR * x 3 - Real.sin θR * x 4) ^ 2 +
        (Real.sin θR * x 3 + Real.cos θR * x 4) ^ 2 = x 3 ^ 2 + x 4 ^ 2
    have hcs := Real.cos_sq_add_sin_sq θR
    linear_combination (x 3 ^ 2 + x 4 ^ 2) * hcs
  linear_combination t * A_cor C (scaleSpatial t x) r 0 * h12 +
    t * A_cor C (scaleSpatial t x) r 1 * h34

/-- Smoothness and exact exterior derivative `HasFDerivAt (psiCorner C r) (-omegaCorCLM C r x) x`
on all of `ballDomain r₁`. -/
theorem psiCorner_hasFDerivAt_and_smooth {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    {vL vR : ℤ × ℤ} (C : RawAxisCornerChart S q₀ vL vR) {r₁ : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ C.r_euc)
    (hdet : ∀ x ∈ ballDomain r₁, (Gtilde1_cor C x).det < 0)
    (hA_sm : ∀ r a, ContDiffOn ℝ ∞ (fun x => A_cor C x r a) (ballDomain r₁))
    (hA_t : ∀ r a t, ∀ x ∈ ballDomain r₁, A_cor C (timeShift5 t x) r a = A_cor C x r a)
    (hA_ax : ∀ r a θL θR, ∀ x ∈ ballDomain r₁, A_cor C (axialRot5 θL θR x) r a = A_cor C x r a)
    (r : Fin 3) :
    (∀ x ∈ ballDomain r₁, HasFDerivAt (psiCorner C r) (-omegaCorCLM C r x) x) ∧
    ContDiffOn ℝ ∞ (psiCorner C r) (ballDomain r₁) := by
  let F : Coord5 → ℝ → ℝ := fun y t => ∑ i : Fin 5, omegaCor C r i (scaleSpatial t y) * y i
  have hom_sm : ∀ i : Fin 5, ContDiffOn ℝ ∞ (omegaCor C r i) (ballDomain r₁) :=
    omegaCor_smooth C hA_sm r
  have hpoint : ∀ x₀ ∈ ballDomain r₁,
      HasFDerivAt (psiCorner C r) (-omegaCorCLM C r x₀) x₀ ∧
      ContDiffAt ℝ ∞ (psiCorner C r) x₀ := by
    intro x₀ hx₀
    have hx₀_lt : spatialRadius x₀ < r₁ := hx₀
    let r₀ : ℝ := (spatialRadius x₀ + r₁) / 2
    have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith [spatialRadius_nonneg x₀, hr₁_pos]
    have hx₀_r0 : x₀ ∈ ballDomain r₀ := by show spatialRadius x₀ < r₀; dsimp only [r₀]; linarith [hx₀_lt]
    have hr₀_lt : r₀ < r₁ := by dsimp only [r₀]; linarith [hx₀_lt]
    let V : Set ℝ := Set.Ioo (-(r₁ / r₀)) (r₁ / r₀)
    have h1_lt : 1 < r₁ / r₀ := (one_lt_div hr₀_pos).mpr hr₀_lt
    have hIcc : Set.Icc (0 : ℝ) 1 ⊆ V := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsc_in : ∀ p : Coord5 × ℝ, p ∈ ballDomain r₀ ×ˢ V → scaleSpatial p.2 p.1 ∈ ballDomain r₁ := by
      rintro ⟨y, t⟩ ⟨hy, ht⟩
      show spatialRadius (scaleSpatial t y) < r₁
      rw [spatialRadius_scaleSpatial_abs]
      have ht_abs : |t| < r₁ / r₀ := abs_lt.mpr ht
      have h1 : |t| * spatialRadius y ≤ (r₁ / r₀) * spatialRadius y :=
        mul_le_mul_of_nonneg_right ht_abs.le (spatialRadius_nonneg y)
      have h2 : (r₁ / r₀) * spatialRadius y < (r₁ / r₀) * r₀ :=
        mul_lt_mul_of_pos_left hy (div_pos hr₁_pos hr₀_pos)
      rw [div_mul_cancel₀ r₁ hr₀_pos.ne'] at h2
      exact lt_of_le_of_lt h1 h2
    have hsc_sm : ContDiff ℝ ∞ (fun p : Coord5 × ℝ => scaleSpatial p.2 p.1) := by
      have hp : ∀ k : Fin 5, ContDiff ℝ ∞ (fun p : Coord5 × ℝ => p.1 k) := fun k =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k).contDiff.comp contDiff_fst
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact hp 0
      · exact contDiff_snd.mul (hp 1)
      · exact contDiff_snd.mul (hp 2)
      · exact contDiff_snd.mul (hp 3)
      · exact contDiff_snd.mul (hp 4)
    have hF_sm : ContDiffOn ℝ ∞ (fun p : Coord5 × ℝ => F p.1 p.2) (ballDomain r₀ ×ˢ V) :=
      ContDiffOn.sum fun i _ =>
        ((hom_sm i).comp hsc_sm.contDiffOn hsc_in).mul
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).contDiff).comp contDiff_fst).contDiffOn
    obtain ⟨hInt_sm, hInt_fd⟩ :=
      intervalIntegral_contDiffOn_open (isOpen_ballDomain r₀) isOpen_Ioo hIcc hF_sm
    have hpsi_sm_at : ContDiffAt ℝ ∞ (psiCorner C r) x₀ :=
      (hInt_sm.neg.contDiffAt ((isOpen_ballDomain r₀).mem_nhds hx₀_r0))
    have hfd_raw := hInt_fd x₀ hx₀_r0
    -- Identify `∫ t in 0..1, fderiv ℝ (fun y => F y t) x₀` with `omegaCorCLM C r x₀` via FTC on `[0, 1]`!
    have hL_eq : (∫ t in (0 : ℝ)..1, fderiv ℝ (fun y => F y t) x₀) = omegaCorCLM C r x₀ := by
      -- First check interval integrability of `t ↦ fderiv ℝ (fun y => F y t) x₀` on `[0, 1]`
      have hfd_cont : ContinuousOn (fun t : ℝ => fderiv ℝ (fun y => F y t) x₀) (Set.Icc 0 1) := by
        let incl : Coord5 →L[ℝ] (Coord5 × ℝ) := ContinuousLinearMap.inl ℝ Coord5 ℝ
        let post : ((Coord5 × ℝ) →L[ℝ] ℝ) →L[ℝ] (Coord5 →L[ℝ] ℝ) :=
          (ContinuousLinearMap.compL ℝ Coord5 (Coord5 × ℝ) ℝ).flip incl
        have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (fun p : Coord5 × ℝ => F p.1 p.2)) (ballDomain r₀ ×ˢ V) :=
          hF_sm.fderiv_of_isOpen ((isOpen_ballDomain r₀).prod isOpen_Ioo) (m := ∞) (by simp)
        have h2 : ContinuousOn (fun t : ℝ => post (fderiv ℝ (fun p : Coord5 × ℝ => F p.1 p.2) (x₀, t)))
            (Set.Icc 0 1) :=
          (post.contDiff.comp_contDiffOn h1).continuousOn.comp
            (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hx₀_r0, hIcc ht⟩)
        refine h2.congr fun t ht => ?_
        have hd : DifferentiableAt ℝ (fun p : Coord5 × ℝ => F p.1 p.2) (x₀, t) :=
          (hF_sm.contDiffAt (((isOpen_ballDomain r₀).prod isOpen_Ioo).mem_nhds ⟨hx₀_r0, hIcc ht⟩)).differentiableAt (by simp)
        have hi : HasFDerivAt (fun y : Coord5 => (y, t)) incl x₀ :=
          (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const t x₀)
        exact (hd.hasFDerivAt.comp x₀ hi).fderiv
      have hint : IntervalIntegrable (fun t : ℝ => fderiv ℝ (fun y => F y t) x₀) volume 0 1 :=
        hfd_cont.intervalIntegrable_of_Icc zero_le_one
      -- Evaluate both sides on each basis vector `Pi.single j 1`
      have hbasis : ∀ j : Fin 5,
          (∫ t in (0 : ℝ)..1, fderiv ℝ (fun y => F y t) x₀) (Pi.single j 1) =
            omegaCorCLM C r x₀ (Pi.single j 1) := by
        intro j
        rw [← ContinuousLinearMap.apply_apply (𝕜 := ℝ) (Pi.single j 1),
          ← (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).intervalIntegral_comp_comm hint]
        simp only [ContinuousLinearMap.apply_apply]
        -- Show `fderiv (fun y => F y t) x₀ e_j = d/dt (t * omegaCor C r j (scaleSpatial t x₀))` for `t ∈ [0, 1]`!
        have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ => s * omegaCor C r j (scaleSpatial s x₀))
              (fderiv ℝ (fun y => F y t) x₀ (Pi.single j 1)) t := by
          intro t ht
          rw [Set.uIcc_of_le zero_le_one] at ht
          have htx : scaleSpatial t x₀ ∈ ballDomain r₁ := hsc_in (x₀, t) ⟨hx₀_r0, hIcc ht⟩
          have hcl := omegaCor_closed C hr₁_le hdet hA_sm hA_t hA_ax r htx
          have hd_om : ∀ i : Fin 5, DifferentiableAt ℝ (omegaCor C r i) (scaleSpatial t x₀) := fun i =>
            ((hom_sm i).contDiffAt ((isOpen_ballDomain r₁).mem_nhds htx)).differentiableAt (by simp)
          -- Compute `fderiv ℝ (fun y => F y t) x₀ (Pi.single j 1)` explicitly
          have hFy_fd : HasFDerivAt (fun y => F y t)
              (∑ i : Fin 5, (omegaCor C r i (scaleSpatial t x₀) •
                  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i +
                x₀ i • ((fderiv ℝ (omegaCor C r i) (scaleSpatial t x₀)).comp (scaleSpatial t))))
              x₀ :=
            HasFDerivAt.fun_sum fun i _ =>
              ((hd_om i).hasFDerivAt.comp x₀ (scaleSpatial t).hasFDerivAt).fun_mul
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).hasFDerivAt
          have hFy_val : fderiv ℝ (fun y => F y t) x₀ (Pi.single j 1) =
              omegaCor C r j (scaleSpatial t x₀) +
                ∑ i : Fin 5, x₀ i * fderiv ℝ (omegaCor C r i) (scaleSpatial t x₀) (scaleSpatial t (Pi.single j 1)) := by
            rw [hFy_fd.fderiv]
            simp only [FunLike.coe_sum, Finset.sum_apply, _root_.add_apply,
              _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
              smul_eq_mul, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          -- Compute `HasDerivAt (fun s => s * omegaCor C r j (scaleSpatial s x₀))` directly
          let v₀ : Coord5 := ![0, x₀ 1, x₀ 2, x₀ 3, x₀ 4]
          have hsc_d : HasDerivAt (fun s : ℝ => scaleSpatial s x₀) v₀ t := by
            rw [hasDerivAt_pi]; intro i; fin_cases i
            · simpa [scaleSpatial, v₀] using hasDerivAt_const t (x₀ 0)
            · simpa [scaleSpatial, v₀] using (hasDerivAt_id' t).mul_const (x₀ 1)
            · simpa [scaleSpatial, v₀] using (hasDerivAt_id' t).mul_const (x₀ 2)
            · simpa [scaleSpatial, v₀] using (hasDerivAt_id' t).mul_const (x₀ 3)
            · simpa [scaleSpatial, v₀] using (hasDerivAt_id' t).mul_const (x₀ 4)
          have hcomp_s : HasDerivAt (fun s => omegaCor C r j (scaleSpatial s x₀))
              (fderiv ℝ (omegaCor C r j) (scaleSpatial t x₀) v₀) t := by
            change HasDerivAt (omegaCor C r j ∘ fun s => scaleSpatial s x₀) _ t
            exact (hd_om j).hasFDerivAt.comp_hasDerivAt t hsc_d
          have hprod_s := (hasDerivAt_id' t).fun_mul hcomp_s
          convert hprod_s using 1
          rw [hFy_val]
          have hv₀_exp : v₀ = ∑ i : Fin 5, (if i = 0 then (0 : ℝ) else x₀ i) • Pi.single i 1 := by
            ext k; fin_cases k <;> simp [v₀, Fin.sum_univ_five]
          rw [one_mul, hv₀_exp, map_sum]
          simp only [map_smul, smul_eq_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsc_single : ∀ k : Fin 5,
              scaleSpatial t (Pi.single k 1) = (if k = 0 then (1 : ℝ) else t) • Pi.single k 1 := fun k => by
            ext m; fin_cases k <;> fin_cases m <;> simp [scaleSpatial]
          by_cases hj0 : j = 0
          · subst hj0
            have hom0 : omegaCor C r 0 = Function.const Coord5 (0 : ℝ) := funext fun _ => rfl
            rw [hsc_single 0]
            simp [hcl.1 i, hom0]
          · rw [hsc_single j]
            simp only [hj0, ↓reduceIte, map_smul, smul_eq_mul, hcl.2 j i]
            by_cases hi0 : i = 0
            · subst hi0; simp [hcl.1 j]
            · simp only [hi0, ↓reduceIte]; ring
        have hint_j : IntervalIntegrable (fun t => fderiv ℝ (fun y => F y t) x₀ (Pi.single j 1)) volume 0 1 :=
          ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).continuous.comp_continuousOn hfd_cont).intervalIntegrable_of_Icc zero_le_one
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_j,
          scaleSpatial_one, one_mul, zero_mul, sub_zero, omegaCorCLM_apply]
        simp [Pi.single_apply]
      ext v
      have hv : v = ∑ j : Fin 5, v j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
      conv_lhs => rw [hv]
      conv_rhs => rw [hv]
      simp only [map_sum, map_smul, hbasis]
    rw [hL_eq] at hfd_raw
    exact ⟨hfd_raw.neg, hpsi_sm_at⟩
  exact ⟨fun x hx => (hpoint x hx).1, fun x hx => (hpoint x hx).2.contDiffWithinAt⟩

/-- Coordinate shift `shiftCornerMap C x = timeShift5 (ψ₀ x) (axialRot5 (ψ₁ x) (ψ₂ x) x)`. -/
def shiftCornerMap {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x : Coord5) : Coord5 :=
  timeShift5 (psiCorner C 0 x) (axialRot5 (psiCorner C 1 x) (psiCorner C 2 x) x)

/-- Circularized 5D corner chart `circCornerMap C x = cornerRawMap C (shiftCornerMap C x)`. -/
def circCornerMap {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x : Coord5) : S.M :=
  cornerRawMap C (shiftCornerMap C x)

/-- Tangent shear `U_cor C x v = v - ∑ r, ω_r(x)(v) • Kcoord r x` at `x`. -/
def U_cor {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x : Coord5) : Coord5 →L[ℝ] Coord5 :=
  ContinuousLinearMap.id ℝ Coord5 -
    ∑ r : Fin 3, (omegaCorCLM C r x).smulRight (Kcoord r x)

/-- Explicit unipotent inverse `V_cor C x v = v + ∑ r, ω_r(x)(v) • Kcoord r x` of `U_cor C x`. -/
def V_cor {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x : Coord5) : Coord5 →L[ℝ] Coord5 :=
  ContinuousLinearMap.id ℝ Coord5 +
    ∑ r : Fin 3, (omegaCorCLM C r x).smulRight (Kcoord r x)

theorem U_cor_apply {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x v : Coord5) :
    U_cor C x v = v - ∑ r : Fin 3, (∑ i : Fin 5, omegaCor C r i x * v i) • Kcoord r x := by
  simp [U_cor, omegaCorCLM_apply]

theorem U_cor_at_zero {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (v : Coord5) :
    U_cor C 0 v = v := by
  rw [U_cor_apply]
  have h0 : ∑ r : Fin 3, (∑ i : Fin 5, omegaCor C r i 0 * v i) • Kcoord r 0 = 0 :=
    Finset.sum_eq_zero fun r _ => by simp [omegaCor_zero_at_zero]
  rw [h0, sub_zero]

theorem U_cor_bijective {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x : Coord5) :
    Function.Bijective (U_cor C x) := by
  have hUV : ∀ v, U_cor C x (V_cor C x v) = v := fun v => by
    have hV : V_cor C x v = v + ∑ r : Fin 3, omegaCorCLM C r x v • Kcoord r x := by
      simp [V_cor]
    have hU : ∀ w, U_cor C x w = w - ∑ r : Fin 3, omegaCorCLM C r x w • Kcoord r x := fun w => by
      simp [U_cor]
    rw [hU, hV]
    have homV : ∀ r : Fin 3, omegaCorCLM C r x (v + ∑ s : Fin 3, omegaCorCLM C s x v • Kcoord s x) =
        omegaCorCLM C r x v := fun r => by
      rw [map_add, map_sum]
      have h0 : ∑ s : Fin 3, omegaCorCLM C r x (omegaCorCLM C s x v • Kcoord s x) = 0 :=
        Finset.sum_eq_zero fun s _ => by rw [map_smul, omegaCor_Kcoord_zero, smul_zero]
      rw [h0, add_zero]
    simp_rw [homV]; abel
  have hVU : ∀ v, V_cor C x (U_cor C x v) = v := fun v => by
    have hU : U_cor C x v = v - ∑ r : Fin 3, omegaCorCLM C r x v • Kcoord r x := by
      simp [U_cor]
    have hV : ∀ w, V_cor C x w = w + ∑ r : Fin 3, omegaCorCLM C r x w • Kcoord r x := fun w => by
      simp [V_cor]
    rw [hV, hU]
    have homU : ∀ r : Fin 3, omegaCorCLM C r x (v - ∑ s : Fin 3, omegaCorCLM C s x v • Kcoord s x) =
        omegaCorCLM C r x v := fun r => by
      rw [map_sub, map_sum]
      have h0 : ∑ s : Fin 3, omegaCorCLM C r x (omegaCorCLM C s x v • Kcoord s x) = 0 :=
        Finset.sum_eq_zero fun s _ => by rw [map_smul, omegaCor_Kcoord_zero, smul_zero]
      rw [h0, sub_zero]
    simp_rw [homU]; abel
  exact ⟨Function.LeftInverse.injective hVU, Function.RightInverse.surjective hUV⟩

private theorem U_cor_coord {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) (x v : Coord5) :
    (U_cor C x v 0 = v 0 - omegaCorCLM C 0 x v) ∧
    (U_cor C x v 1 = v 1 + x 2 * omegaCorCLM C 1 x v) ∧
    (U_cor C x v 2 = v 2 - x 1 * omegaCorCLM C 1 x v) ∧
    (U_cor C x v 3 = v 3 + x 4 * omegaCorCLM C 2 x v) ∧
    (U_cor C x v 4 = v 4 - x 3 * omegaCorCLM C 2 x v) := by
  have hK : ∀ k : Fin 5,
      U_cor C x v k = v k - (omegaCorCLM C 0 x v * Kcoord 0 x k +
        omegaCorCLM C 1 x v * Kcoord 1 x k + omegaCorCLM C 2 x v * Kcoord 2 x k) := fun k => by
    simp [U_cor, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [hK, Kcoord]
  · simp [hK, Kcoord]; ring
  · simp [hK, Kcoord]; ring
  · simp [hK, Kcoord]; ring
  · simp [hK, Kcoord]; ring

theorem spatialRadius_shiftCornerMap {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    {vL vR : ℤ × ℤ} (C : RawAxisCornerChart S q₀ vL vR) (x : Coord5) :
    spatialRadius (shiftCornerMap C x) = spatialRadius x := by
  unfold shiftCornerMap
  rw [spatialRadius_timeShift5, spatialRadius_axialRot5]

/-- **Pullback Identity & Derivative Factorization for `circCornerMap`:**
At every `x₀ ∈ ballDomain r₁`, letting
`Φ₀ p := S.stationFlow (ψ₀ x₀) (S.axialFlow (vL.1 * ψ₁ x₀ + vR.1 * ψ₂ x₀) (vL.2 * ψ₁ x₀ + vR.2 * ψ₂ x₀) p)`,
we have:
1. `mfderiv (circCornerMap C) x₀ v = mfderiv Φ₀ (cornerRawMap C x₀) (mfderiv (cornerRawMap C) x₀ (U_cor C x₀ v))`.
2. `S.g.form (circCornerMap C x₀) (d(circCornerMap) u) (d(circCornerMap) v) = gCorner C x₀ (U_cor C x₀ u) (U_cor C x₀ v)`. -/
theorem circCornerMap_deriv_and_metric {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    {vL vR : ℤ × ℤ} (C : RawAxisCornerChart S q₀ vL vR) {r₁ : ℝ} (hr₁_le : r₁ ≤ C.r_euc)
    (hpsi_fd : ∀ r : Fin 3, ∀ x ∈ ballDomain r₁, HasFDerivAt (psiCorner C r) (-omegaCorCLM C r x) x)
    {x₀ : Coord5} (hx₀ : x₀ ∈ ballDomain r₁) :
    let Φ₀ : S.M → S.M := fun p =>
      S.stationFlow (psiCorner C 0 x₀)
        (S.axialFlow ((vL.1 : ℝ) * psiCorner C 1 x₀ + (vR.1 : ℝ) * psiCorner C 2 x₀)
          ((vL.2 : ℝ) * psiCorner C 1 x₀ + (vR.2 : ℝ) * psiCorner C 2 x₀) p)
    (∀ v : Coord5,
      mfderiv 𝓘(ℝ, Coord5) IC₅ (circCornerMap C) x₀ v =
        mfderiv IC₅ IC₅ Φ₀ (cornerRawMap C x₀)
          (mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x₀ (U_cor C x₀ v))) ∧
    (∀ u v : Coord5,
      S.g.form (circCornerMap C x₀)
        (mfderiv 𝓘(ℝ, Coord5) IC₅ (circCornerMap C) x₀ u)
        (mfderiv 𝓘(ℝ, Coord5) IC₅ (circCornerMap C) x₀ v) =
      gCorner C x₀ (U_cor C x₀ u) (U_cor C x₀ v)) := by
  intro Φ₀
  let s₀ := psiCorner C 0 x₀
  let θL₀ := psiCorner C 1 x₀
  let θR₀ := psiCorner C 2 x₀
  let Δmap : Coord5 → Coord5 := fun x =>
    timeShift5 (psiCorner C 0 x - s₀)
      (axialRot5 (psiCorner C 1 x - θL₀) (psiCorner C 2 x - θR₀) x)
  have hΔ_x₀ : Δmap x₀ = x₀ := by
    dsimp only [Δmap, s₀, θL₀, θR₀]
    simp only [sub_self, axialRot5_zero]
    ext i; fin_cases i <;> simp [timeShift5]
  have hev_map : circCornerMap C =ᶠ[𝓝 x₀] (fun x => Φ₀ (cornerRawMap C (Δmap x))) := by
    filter_upwards [(isOpen_ballDomain r₁).mem_nhds hx₀] with x hx
    have hx_euc : x ∈ ballDomain C.r_euc := ballDomain_subset_ballDomain hr₁_le hx
    simp only [circCornerMap, shiftCornerMap, Φ₀, Δmap]
    rw [cornerRawMap_timeShift5 C, cornerRawMap_axialRot5 C _ _ hx_euc,
        cornerRawMap_timeShift5 C, cornerRawMap_axialRot5 C _ _ hx_euc,
        ← S.flow_comm, ← S.station_add, ← S.axial_add]
    congr 1 <;> [ring; (congr 1 <;> ring)]
  have hΔ_fd : HasFDerivAt Δmap (U_cor C x₀) x₀ := by
    have hp : ∀ i : Fin 5, HasFDerivAt (fun x : Coord5 => x i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i) x₀ :=
      fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).hasFDerivAt
    have hdψ : ∀ r : Fin 3, HasFDerivAt (fun x => psiCorner C r x - psiCorner C r x₀)
        (-omegaCorCLM C r x₀) x₀ := fun r => (hpsi_fd r x₀ hx₀).sub_const _
    have hU_pi : U_cor C x₀ = ContinuousLinearMap.pi fun i =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i).comp (U_cor C x₀) := by
      ext v i; rfl
    rw [hU_pi, hasFDerivAt_pi]; intro i
    fin_cases i
    · change HasFDerivAt (fun x => Δmap x 0)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (0 : Fin 5)).comp (U_cor C x₀)) x₀
      have heq : (fun x => Δmap x 0) = fun x => x 0 + (psiCorner C 0 x - s₀) := by
        ext x; simp [Δmap, timeShift5_apply, axialRot5]
      rw [heq]
      exact hasFDerivAt_eq_fderiv ((hp 0).fun_add (hdψ 0)) (by
        ext v; simp [(U_cor_coord C x₀ v).1]; ring)
    · change HasFDerivAt (fun x => Δmap x 1)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (1 : Fin 5)).comp (U_cor C x₀)) x₀
      have heq : (fun x => Δmap x 1) = fun x =>
          Real.cos (psiCorner C 1 x - θL₀) * x 1 - Real.sin (psiCorner C 1 x - θL₀) * x 2 := by
        ext x; simp [Δmap, timeShift5_apply, axialRot5]
      rw [heq]
      have hcos := (Real.hasDerivAt_cos (psiCorner C 1 x₀ - θL₀)).comp_hasFDerivAt x₀ (hdψ 1)
      have hsin := (Real.hasDerivAt_sin (psiCorner C 1 x₀ - θL₀)).comp_hasFDerivAt x₀ (hdψ 1)
      exact hasFDerivAt_eq_fderiv ((hcos.fun_mul (hp 1)).fun_sub (hsin.fun_mul (hp 2))) (by
        ext v; simp [θL₀, (U_cor_coord C x₀ v).2.1, Function.comp_apply])
    · change HasFDerivAt (fun x => Δmap x 2)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (2 : Fin 5)).comp (U_cor C x₀)) x₀
      have heq : (fun x => Δmap x 2) = fun x =>
          Real.sin (psiCorner C 1 x - θL₀) * x 1 + Real.cos (psiCorner C 1 x - θL₀) * x 2 := by
        ext x; simp [Δmap, timeShift5_apply, axialRot5]
      rw [heq]
      have hsin := (Real.hasDerivAt_sin (psiCorner C 1 x₀ - θL₀)).comp_hasFDerivAt x₀ (hdψ 1)
      have hcos := (Real.hasDerivAt_cos (psiCorner C 1 x₀ - θL₀)).comp_hasFDerivAt x₀ (hdψ 1)
      exact hasFDerivAt_eq_fderiv ((hsin.fun_mul (hp 1)).fun_add (hcos.fun_mul (hp 2))) (by
        ext v; simp [θL₀, (U_cor_coord C x₀ v).2.2.1, Function.comp_apply]; ring)
    · change HasFDerivAt (fun x => Δmap x 3)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (3 : Fin 5)).comp (U_cor C x₀)) x₀
      have heq : (fun x => Δmap x 3) = fun x =>
          Real.cos (psiCorner C 2 x - θR₀) * x 3 - Real.sin (psiCorner C 2 x - θR₀) * x 4 := by
        ext x; simp [Δmap, timeShift5_apply, axialRot5]
      rw [heq]
      have hcos := (Real.hasDerivAt_cos (psiCorner C 2 x₀ - θR₀)).comp_hasFDerivAt x₀ (hdψ 2)
      have hsin := (Real.hasDerivAt_sin (psiCorner C 2 x₀ - θR₀)).comp_hasFDerivAt x₀ (hdψ 2)
      exact hasFDerivAt_eq_fderiv ((hcos.fun_mul (hp 3)).fun_sub (hsin.fun_mul (hp 4))) (by
        ext v; simp [θR₀, (U_cor_coord C x₀ v).2.2.2.1, Function.comp_apply])
    · change HasFDerivAt (fun x => Δmap x 4)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (4 : Fin 5)).comp (U_cor C x₀)) x₀
      have heq : (fun x => Δmap x 4) = fun x =>
          Real.sin (psiCorner C 2 x - θR₀) * x 3 + Real.cos (psiCorner C 2 x - θR₀) * x 4 := by
        ext x; simp [Δmap, timeShift5_apply, axialRot5]
      rw [heq]
      have hsin := (Real.hasDerivAt_sin (psiCorner C 2 x₀ - θR₀)).comp_hasFDerivAt x₀ (hdψ 2)
      have hcos := (Real.hasDerivAt_cos (psiCorner C 2 x₀ - θR₀)).comp_hasFDerivAt x₀ (hdψ 2)
      exact hasFDerivAt_eq_fderiv ((hsin.fun_mul (hp 3)).fun_add (hcos.fun_mul (hp 4))) (by
        ext v; simp [θR₀, (U_cor_coord C x₀ v).2.2.2.2, Function.comp_apply]; ring)
  have hΦ₀_sm : ContMDiff IC₅ IC₅ ∞ Φ₀ :=
    (stationFlow_contMDiff S _).comp (axialFlow_contMDiff S _ _)
  have hmd_e : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x₀ :=
    ((cornerRawMap_smooth C).contMDiffAt ((isOpen_ballDomain C.r_euc).mem_nhds
      (ballDomain_subset_ballDomain hr₁_le hx₀))).mdifferentiableAt (by simp)
  have hΦ₀_isom : ∀ p a b,
      S.g.form (Φ₀ p) (mfderiv IC₅ IC₅ Φ₀ p a) (mfderiv IC₅ IC₅ Φ₀ p b) = S.g.form p a b := fun p a b => by
    let α₁ := (vL.1 : ℝ) * θL₀ + (vR.1 : ℝ) * θR₀
    let α₂ := (vL.2 : ℝ) * θL₀ + (vR.2 : ℝ) * θR₀
    have hcomp_p : ∀ v, mfderiv IC₅ IC₅ Φ₀ p v =
        mfderiv IC₅ IC₅ (S.stationFlow s₀) (S.axialFlow α₁ α₂ p)
          (mfderiv IC₅ IC₅ (S.axialFlow α₁ α₂) p v) := fun v =>
      mfderiv_comp_apply (g := S.stationFlow s₀) (f := S.axialFlow α₁ α₂) p
        ((stationFlow_contMDiff S s₀).mdifferentiable (by simp) _)
        ((axialFlow_contMDiff S α₁ α₂).mdifferentiable (by simp) _) v
    change S.g.form (S.stationFlow s₀ (S.axialFlow α₁ α₂ p)) _ _ = _
    rw [hcomp_p a, hcomp_p b, S.station_isom, S.axial_isom]
  have hcomp_rhs : ∀ v : Coord5,
      mfderiv 𝓘(ℝ, Coord5) IC₅ (fun x => Φ₀ (cornerRawMap C (Δmap x))) x₀ v =
        mfderiv IC₅ IC₅ Φ₀ (cornerRawMap C (Δmap x₀))
          (mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) (Δmap x₀) (U_cor C x₀ v)) := fun v => by
    have hmd_eΔ : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) (Δmap x₀) := by
      rw [hΔ_x₀]; exact hmd_e
    have hmd_eΔc : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C ∘ Δmap) x₀ :=
      hmd_eΔ.comp x₀ hΔ_fd.differentiableAt.mdifferentiableAt
    have h1 := mfderiv_comp_apply (g := Φ₀) (f := cornerRawMap C ∘ Δmap) x₀
      (hΦ₀_sm.mdifferentiable (by simp) _) hmd_eΔc v
    have h2 := mfderiv_comp_apply (g := cornerRawMap C) (f := Δmap) x₀ hmd_eΔ
      hΔ_fd.differentiableAt.mdifferentiableAt v
    have hΔv : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Δmap x₀ v = U_cor C x₀ v := by
      rw [mfderiv_eq_fderiv, hΔ_fd.fderiv]; rfl
    rw [hΔv] at h2
    exact h1.trans (congrArg (mfderiv IC₅ IC₅ Φ₀ (cornerRawMap C (Δmap x₀))) h2)
  constructor
  · intro v
    have h1 := congrArg (fun T => T v) (hev_map.mfderiv_eq (I := 𝓘(ℝ, Coord5)) (I' := IC₅))
    have hcomp_v := hcomp_rhs v
    have haux_Δ : ∀ {y : Coord5} (hy : y = x₀) (w : Coord5),
        mfderiv IC₅ IC₅ Φ₀ (cornerRawMap C y) (mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) y w) =
          mfderiv IC₅ IC₅ Φ₀ (cornerRawMap C x₀) (mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x₀ w) := by
      rintro _ rfl _; rfl
    rw [haux_Δ hΔ_x₀] at hcomp_v
    have haux_cast : ∀ {p q : S.M} (hpq : p = q) (w : TangentSpace IC₅ q),
        ((tangentSpaceCast IC₅ q p w : TangentSpace IC₅ p) : Coord5) = (w : Coord5) := by
      rintro _ _ rfl _; rfl
    have hpt_ev : circCornerMap C x₀ = Φ₀ (cornerRawMap C (Δmap x₀)) := hev_map.self_of_nhds
    exact (congrArg (fun x : TangentSpace IC₅ (circCornerMap C x₀) => (x : Coord5)) h1).trans
      ((haux_cast hpt_ev _).trans hcomp_v)
  · intro u v
    rw [metric_eq_of_eventuallyEq S hev_map u v, hcomp_rhs u, hcomp_rhs v, hΦ₀_isom]
    have haux_g : ∀ {y : Coord5} (hy : y = x₀) (a b : Coord5),
        S.g.form (cornerRawMap C y)
          (mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) y a)
          (mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) y b) =
        gCorner C x₀ a b := by
      rintro _ rfl _ _; rfl
    exact haux_g hΔ_x₀ _ _

/-! ## Section 4: `RawAxisCornerChart.toAxisCornerBochnerChart` & Reparameterizations -/

/-- Canonical embedding `Coord4 →L[ℝ] Coord5`, `w ↦ ![0, w 0, w 1, w 2, w 3]`. -/
def liftCoord4 : Coord4 →L[ℝ] Coord5 :=
  ({ toFun := fun w => ![0, w 0, w 1, w 2, w 3]
     map_add' := fun a b => by ext i; fin_cases i <;> simp
     map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Coord4 →ₗ[ℝ] Coord5).toContinuousLinearMap

theorem liftCoord4_single (k : Fin 4) : liftCoord4 (Pi.single k 1) = Pi.single k.succ 1 := by
  ext m
  refine Fin.cases ?_ (fun j => ?_) m
  · simp [liftCoord4]
  · fin_cases j <;> fin_cases k <;> simp [liftCoord4]

private theorem mfderiv_comp_liftCoord4 {S : SmoothVacuumBlackHoleExterior}
    (f : Coord5 → S.M) (hf : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ f 0) (k : Fin 4) :
    ((mfderiv 𝓘(ℝ, Coord4) IC₅ (fun w => f (liftCoord4 w)) 0 (Pi.single k 1) :
        TangentSpace IC₅ (f (liftCoord4 0))) : Coord5) =
      ((mfderiv 𝓘(ℝ, Coord5) IC₅ f 0 (Pi.single k.succ 1) :
        TangentSpace IC₅ (f 0)) : Coord5) := by
  have hl0 : liftCoord4 0 = 0 := map_zero liftCoord4
  have hmd : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ f (liftCoord4 0) := by rwa [hl0]
  have hc := mfderiv_comp_apply (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, Coord5)) (I'' := IC₅)
    (0 : Coord4) hmd liftCoord4.hasFDerivAt.hasMFDerivAt.mdifferentiableAt (Pi.single k 1)
  have hlk : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) liftCoord4 0 (Pi.single k 1) = Pi.single k.succ 1 := by
    rw [liftCoord4.hasFDerivAt.hasMFDerivAt.mfderiv]
    exact liftCoord4_single k
  rw [hlk] at hc
  have hpt : ∀ {y : Coord5} (_ : y = 0),
      ((mfderiv 𝓘(ℝ, Coord5) IC₅ f y (Pi.single k.succ 1) : TangentSpace IC₅ (f y)) : Coord5) =
        ((mfderiv 𝓘(ℝ, Coord5) IC₅ f 0 (Pi.single k.succ 1) : TangentSpace IC₅ (f 0)) : Coord5) := by
    rintro _ rfl; rfl
  exact hc.trans (hpt hl0)

private theorem g_form_congr {S : SmoothVacuumBlackHoleExterior} {p q : S.M} (hpq : p = q)
    {u₁ u₂ v₁ v₂ : Coord5} (hu : u₁ = u₂) (hv : v₁ = v₂) :
    S.g.form p u₁ v₁ = S.g.form q u₂ v₂ := by
  subst hpq; subst hu; subst hv; rfl

private theorem circCornerMap_zero {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    {vL vR : ℤ × ℤ} (C : RawAxisCornerChart S q₀ vL vR) :
    circCornerMap C 0 = S.sliceMarking.map q₀ := by
  unfold circCornerMap shiftCornerMap
  rw [psiCorner_zero, psiCorner_zero, psiCorner_zero, axialRot5_zero]
  have hts0 : timeShift5 0 (0 : Coord5) = 0 := by ext m; fin_cases m <;> simp [timeShift5]
  rw [hts0]; unfold cornerRawMap
  have hd0 : dropTime (0 : Coord5) = 0 := by ext m; fin_cases m <;> simp [dropTime]
  rw [hd0, C.sliceMap_zero]; exact S.station_zero _

theorem toAxisCornerBochnerChart_orthonormal
    {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) {r₁ : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ C.r_euc)
    (hpsi_fd : ∀ r : Fin 3, ∀ x ∈ ballDomain r₁, HasFDerivAt (psiCorner C r) (-omegaCorCLM C r x) x)
    (hcirc_sm : ContMDiffOn 𝓘(ℝ, Coord5) IC₅ ∞ (circCornerMap C) (ballDomain r₁))
    (i j : Fin 4) :
    S.g.form (S.sliceMarking.map q₀)
      (mfderiv 𝓘(ℝ, Coord4) IC₅ (fun w => circCornerMap C (liftCoord4 w)) 0 (Pi.single i 1))
      (mfderiv 𝓘(ℝ, Coord4) IC₅ (fun w => circCornerMap C (liftCoord4 w)) 0 (Pi.single j 1)) =
      if i = j then 1 else 0 := by
  have h0_in : (0 : Coord5) ∈ ballDomain r₁ := mem_ballDomain_zero hr₁_pos
  have hmd0 : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ (circCornerMap C) 0 :=
    (hcirc_sm.contMDiffAt ((isOpen_ballDomain r₁).mem_nhds h0_in)).mdifferentiableAt (by simp)
  have hci := mfderiv_comp_liftCoord4 (circCornerMap C) hmd0 i
  have hcj := mfderiv_comp_liftCoord4 (circCornerMap C) hmd0 j
  have hmet := (circCornerMap_deriv_and_metric C hr₁_le hpsi_fd h0_in).2
    (Pi.single i.succ 1) (Pi.single j.succ 1)
  rw [U_cor_at_zero, U_cor_at_zero] at hmet
  have h1 := g_form_congr (circCornerMap_zero C).symm hci hcj
  exact h1.trans (hmet.trans ((gCornerMat_at_zero C).2.1 i j))

theorem toAxisCornerBochnerChart_diffeo
    {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) {r₁ : ℝ}
    (hr₁_le : r₁ ≤ C.r_euc)
    (hpsi_fd : ∀ r : Fin 3, ∀ x ∈ ballDomain r₁, HasFDerivAt (psiCorner C r) (-omegaCorCLM C r x) x)
    (hF5_eq : ∀ x ∈ ballDomain r₁,
      S.stationFlow (x 0) (circCornerMap C (liftCoord4 ![x 1, x 2, x 3, x 4])) = circCornerMap C x)
    {w : Coord4} (hx₀ : liftCoord4 w ∈ ballDomain r₁) :
    Function.Bijective
      (mfderiv 𝓘(ℝ, Coord5) IC₅
        (fun x : Coord5 => S.stationFlow (x 0) (circCornerMap C (liftCoord4 ![x 1, x 2, x 3, x 4])))
        ![0, w 0, w 1, w 2, w 3]) := by
  let x₀ : Coord5 := ![0, w 0, w 1, w 2, w 3]
  have hx₀' : x₀ ∈ ballDomain r₁ := hx₀
  have hev : (fun x : Coord5 => S.stationFlow (x 0) (circCornerMap C (liftCoord4 ![x 1, x 2, x 3, x 4]))) =ᶠ[𝓝 x₀]
      circCornerMap C := by
    filter_upwards [(isOpen_ballDomain r₁).mem_nhds hx₀'] with x hx
    exact hF5_eq x hx
  rw [hev.mfderiv_eq]
  have hpt_eq := hev.self_of_nhds
  have haux_bij : ∀ {q₁ q₂ : S.M} (_ : q₁ = q₂)
      (T : TangentSpace 𝓘(ℝ, Coord5) x₀ →L[ℝ] TangentSpace IC₅ q₂),
      Function.Bijective T →
      Function.Bijective ((tangentSpaceCast IC₅ q₂ q₁).toContinuousLinearMap.comp T) := by
    rintro _ _ rfl T hT; exact hT
  apply haux_bij hpt_eq
  have hdm := (circCornerMap_deriv_and_metric C hr₁_le hpsi_fd hx₀').1
  let α₁ := (vL.1 : ℝ) * psiCorner C 1 x₀ + (vR.1 : ℝ) * psiCorner C 2 x₀
  let α₂ := (vL.2 : ℝ) * psiCorner C 1 x₀ + (vR.2 : ℝ) * psiCorner C 2 x₀
  let Φ₀ : S.M → S.M := fun p => S.stationFlow (psiCorner C 0 x₀) (S.axialFlow α₁ α₂ p)
  let Φ₀_inv : S.M → S.M := fun p => S.axialFlow (-α₁) (-α₂) (S.stationFlow (-psiCorner C 0 x₀) p)
  have hΦ_sm : ContMDiff IC₅ IC₅ ∞ Φ₀ := (stationFlow_contMDiff S _).comp (axialFlow_contMDiff S _ _)
  have hΦi_sm : ContMDiff IC₅ IC₅ ∞ Φ₀_inv := (axialFlow_contMDiff S _ _).comp (stationFlow_contMDiff S _)
  have hΦ_li : Φ₀_inv ∘ Φ₀ = id := by
    funext p; simp only [Function.comp_apply, id_eq, Φ₀_inv, Φ₀, ← S.station_add,
      neg_add_cancel, S.station_zero, ← S.axial_add, S.axial_zero]
  have hΦ_bij : Function.Bijective (mfderiv IC₅ IC₅ Φ₀ (cornerRawMap C x₀)) := by
    have hinj : Function.Injective (mfderiv IC₅ IC₅ Φ₀ (cornerRawMap C x₀)) := fun u v huv => by
      have hcomp_app : ∀ z, mfderiv IC₅ IC₅ (Φ₀_inv ∘ Φ₀) (cornerRawMap C x₀) z =
          mfderiv IC₅ IC₅ Φ₀_inv (Φ₀ (cornerRawMap C x₀)) (mfderiv IC₅ IC₅ Φ₀ (cornerRawMap C x₀) z) :=
        fun z => mfderiv_comp_apply (cornerRawMap C x₀)
          (hΦi_sm.mdifferentiable (by simp) _) (hΦ_sm.mdifferentiable (by simp) _) z
      have hu := hcomp_app u
      have hv := hcomp_app v
      rw [hΦ_li, mfderiv_id] at hu hv
      exact hu.trans ((congrArg (mfderiv IC₅ IC₅ Φ₀_inv (Φ₀ (cornerRawMap C x₀))) huv).trans hv.symm)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv IC₅ IC₅ Φ₀ (cornerRawMap C x₀)).toLinearMap) rfl).mp hinj⟩
  have heq_fn : (mfderiv 𝓘(ℝ, Coord5) IC₅ (circCornerMap C) x₀ : Coord5 → Coord5) =
      (mfderiv IC₅ IC₅ Φ₀ (cornerRawMap C x₀)) ∘ (mfderiv 𝓘(ℝ, Coord5) IC₅ (cornerRawMap C) x₀) ∘
        (U_cor C x₀) := funext hdm
  change Function.Bijective (mfderiv 𝓘(ℝ, Coord5) IC₅ (circCornerMap C) x₀ : Coord5 → Coord5)
  rw [heq_fn]
  exact hΦ_bij.comp ((cornerRawMap_bijective C (ballDomain_subset_ballDomain hr₁_le hx₀')).comp
    (U_cor_bijective C x₀))

theorem toAxisCornerBochnerChart_circular
    {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) {r₁ : ℝ}
    (hr₁_le : r₁ ≤ C.r_euc)
    (hdet_neg : ∀ x ∈ ballDomain r₁, (Gtilde1_cor C x).det < 0)
    (hA_sm : ∀ r a, ContDiffOn ℝ ∞ (fun x => A_cor C x r a) (ballDomain r₁))
    (hpsi_fd : ∀ r : Fin 3, ∀ x ∈ ballDomain r₁, HasFDerivAt (psiCorner C r) (-omegaCorCLM C r x) x)
    (hF5_eq : ∀ x ∈ ballDomain r₁,
      S.stationFlow (x 0) (circCornerMap C (liftCoord4 ![x 1, x 2, x 3, x 4])) = circCornerMap C x)
    {p q₀' : ℝ} (hp : 0 ≤ p) (hq₀' : 0 ≤ q₀') (hx_in : (![0, p, 0, q₀', 0] : Coord5) ∈ ballDomain r₁)
    {i : Fin 5} (hi : i ∈ ({0, 2, 4} : Finset (Fin 5)))
    {j : Fin 5} (hj : j ∈ ({1, 3} : Finset (Fin 5))) :
    S.g.form (S.stationFlow 0 (circCornerMap C (liftCoord4 ![p, 0, q₀', 0])))
      (mfderiv 𝓘(ℝ, Coord5) IC₅
        (fun y : Coord5 => S.stationFlow (y 0) (circCornerMap C (liftCoord4 ![y 1, y 2, y 3, y 4])))
        ![0, p, 0, q₀', 0] (Pi.single i 1))
      (mfderiv 𝓘(ℝ, Coord5) IC₅
        (fun y : Coord5 => S.stationFlow (y 0) (circCornerMap C (liftCoord4 ![y 1, y 2, y 3, y 4])))
        ![0, p, 0, q₀', 0] (Pi.single j 1)) = 0 := by
  let x : Coord5 := ![0, p, 0, q₀', 0]
  have hev : (fun y : Coord5 => S.stationFlow (y 0) (circCornerMap C (liftCoord4 ![y 1, y 2, y 3, y 4]))) =ᶠ[𝓝 x]
      circCornerMap C := by
    filter_upwards [(isOpen_ballDomain r₁).mem_nhds hx_in] with y hy
    exact hF5_eq y hy
  have hmet_ev := metric_eq_of_eventuallyEq S hev (Pi.single i 1) (Pi.single j 1)
  have hmet := (circCornerMap_deriv_and_metric C hr₁_le hpsi_fd hx_in).2
    (Pi.single i 1) (Pi.single j 1)
  refine hmet_ev.trans (hmet.trans ?_)
  have hpos_vanish : ∀ p' q' : ℝ, 0 < p' → 0 < q' →
      (![0, p', 0, q', 0] : Coord5) ∈ ballDomain r₁ →
      let y : Coord5 := ![0, p', 0, q', 0]
      gCorner C y (U_cor C y (Pi.single i 1)) (U_cor C y (Pi.single j 1)) = 0 := by
    intro p' q' hp' hq' hy_in y
    have hdet_ne : (Gtilde1_cor C y).det ≠ 0 := (hdet_neg y hy_in).ne
    have hUi : U_cor C y (Pi.single i 1) = Pi.single i 1 := by
      rw [U_cor_apply]
      have hsum0 : ∑ r : Fin 3, (∑ k : Fin 5, omegaCor C r k y * (Pi.single i (1 : ℝ) : Coord5) k) • Kcoord r y = 0 :=
        Finset.sum_eq_zero fun r _ => by
          have hi0 : omegaCor C r i y = 0 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl <;> simp [omegaCor, y]
          simp [Pi.single_apply, hi0]
      rw [hsum0, sub_zero]
    rw [hUi]
    have hGA := G_cor_mul_A_cor C (ballDomain_subset_ballDomain hr₁_le hy_in) hdet_ne
    have hK_pair : ∀ s : Fin 3, gCorner C y (Kcoord s y) (U_cor C y (Pi.single j 1)) = 0 := fun s => by
      rw [U_cor_apply, gCorner_sub_right, gCorner_sum_right]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · apply mul_left_cancel₀ hp'.ne'
        rw [mul_zero, mul_sub, ← gCorner_smul_right]
        have hR0 : p' • (Pi.single 1 (1 : ℝ) : Coord5) = Rcoord 0 y := by
          ext k; fin_cases k <;> simp [Rcoord, y]
        rw [hR0]
        have hsum_eq : p' * ∑ r : Fin 3, gCorner C y (Kcoord s y)
            ((∑ k : Fin 5, omegaCor C r k y * (Pi.single 1 (1 : ℝ) : Coord5) k) • Kcoord r y) =
            ∑ r : Fin 3, G_cor C s r y * ((y 1 ^ 2 + y 2 ^ 2) * A_cor C y r 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [gCorner_smul_right]; change p' * (_ * G_cor C s r y) = _
          simp [omegaCor, y, Pi.single_apply]; ring
        rw [hsum_eq, (hGA s).1]; exact sub_self _
      · apply mul_left_cancel₀ hq'.ne'
        rw [mul_zero, mul_sub, ← gCorner_smul_right]
        have hR1 : q' • (Pi.single 3 (1 : ℝ) : Coord5) = Rcoord 1 y := by
          ext k; fin_cases k <;> simp [Rcoord, y]
        rw [hR1]
        have hsum_eq : q' * ∑ r : Fin 3, gCorner C y (Kcoord s y)
            ((∑ k : Fin 5, omegaCor C r k y * (Pi.single 3 (1 : ℝ) : Coord5) k) • Kcoord r y) =
            ∑ r : Fin 3, G_cor C s r y * ((y 3 ^ 2 + y 4 ^ 2) * A_cor C y r 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [gCorner_smul_right]; change q' * (_ * G_cor C s r y) = _
          simp [omegaCor, y, Pi.single_apply]; ring
        rw [hsum_eq, (hGA s).2]; exact sub_self _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact hK_pair 0
    · apply mul_left_cancel₀ hp'.ne'
      rw [mul_zero, ← gCorner_smul_left]
      have hK1 : p' • (Pi.single 2 (1 : ℝ) : Coord5) = Kcoord 1 y := by
        ext k; fin_cases k <;> simp [Kcoord, y]
      rw [hK1]; exact hK_pair 1
    · apply mul_left_cancel₀ hq'.ne'
      rw [mul_zero, ← gCorner_smul_left]
      have hK2 : q' • (Pi.single 4 (1 : ℝ) : Coord5) = Kcoord 2 y := by
        ext k; fin_cases k <;> simp [Kcoord, y]
      rw [hK2]; exact hK_pair 2
  let F_circ : Coord5 → ℝ := fun y => gCorner C y (U_cor C y (Pi.single i 1)) (U_cor C y (Pi.single j 1))
  have hU_cont : ∀ (k l : Fin 5), ContinuousOn (fun y => U_cor C y (Pi.single k 1) l) (ballDomain r₁) := by
    intro k l
    have heq : (fun y => U_cor C y (Pi.single k 1) l) =
        fun y => (Pi.single k (1 : ℝ) : Coord5) l - ∑ r : Fin 3, omegaCor C r k y * Kcoord r y l := by
      ext y; rw [U_cor_apply]
      simp [Pi.single_apply]
    rw [heq]
    refine continuousOn_const.sub (continuousOn_finsetSum Finset.univ fun r _ => ?_)
    have hK_cont : Continuous (fun y : Coord5 => Kcoord r y l) := by
      fin_cases r <;> fin_cases l <;> simp [Kcoord] <;>
        first | exact continuous_const | exact continuous_apply _ | exact (continuous_apply _).neg
    exact (omegaCor_smooth C hA_sm r k).continuousOn.mul hK_cont.continuousOn
  have hF_contOn : ContinuousOn F_circ (ballDomain r₁) := by
    have heq : F_circ = fun y => ∑ a : Fin 5, ∑ b : Fin 5,
        U_cor C y (Pi.single i 1) a * U_cor C y (Pi.single j 1) b * gCornerMat C y a b :=
      funext fun y => gCorner_bilin C y _ _
    rw [heq]
    refine continuousOn_finsetSum Finset.univ fun a _ =>
      continuousOn_finsetSum Finset.univ fun b _ =>
        ((hU_cont i a).mul (hU_cont j b)).mul
          ((gCornerMat_smooth C a b).mono (ballDomain_subset_ballDomain hr₁_le)).continuousOn
  have hF_cont : ContinuousAt F_circ x :=
    hF_contOn.continuousAt ((isOpen_ballDomain r₁).mem_nhds hx_in)
  let seq : ℕ → Coord5 := fun n => ![0, p + 1 / (n + 1 : ℝ), 0, q₀' + 1 / (n + 1 : ℝ), 0]
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hseq_tend : Tendsto seq atTop (𝓝 x) := by
    rw [tendsto_pi_nhds]; intro k; fin_cases k
    · exact tendsto_const_nhds
    · simpa [seq, x] using (tendsto_const_nhds (x := p)).add hinv
    · exact tendsto_const_nhds
    · simpa [seq, x] using (tendsto_const_nhds (x := q₀')).add hinv
    · exact tendsto_const_nhds
  have hseq_0 : ∀ᶠ n in atTop, F_circ (seq n) = 0 := by
    filter_upwards [hseq_tend.eventually ((isOpen_ballDomain r₁).mem_nhds hx_in)] with n hn
    have hpos_n : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    exact hpos_vanish (p + 1 / (n + 1 : ℝ)) (q₀' + 1 / (n + 1 : ℝ)) (by linarith) (by linarith) hn
  have hlim : Tendsto (F_circ ∘ seq) atTop (𝓝 (F_circ x)) := hF_cont.tendsto.comp hseq_tend
  have hlim0 : Tendsto (F_circ ∘ seq) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr' (hseq_0.mono fun _ h => h.symm)
  exact tendsto_nhds_unique hlim hlim0

/-- Upgrade any raw axis-corner chart `C : RawAxisCornerChart S q₀ vL vR` into a circularized
`AxisCornerBochnerChart S (S.sliceMarking.map q₀) vL vR`. -/
noncomputable def RawAxisCornerChart.toAxisCornerBochnerChart
    {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt} {vL vR : ℤ × ℤ}
    (C : RawAxisCornerChart S q₀ vL vR) :
    AxisCornerBochnerChart S (S.sliceMarking.map q₀) vL vR := by
  have hex := exists_r1_corner_data C
  let r₁ : ℝ := hex.choose
  have hr₁_spec := hex.choose_spec
  have hr₁_pos : 0 < r₁ := hr₁_spec.1
  have hr₁_le : r₁ ≤ C.r_euc := hr₁_spec.2.1
  have hdet_neg : ∀ x ∈ ballDomain r₁, (Gtilde1_cor C x).det < 0 := hr₁_spec.2.2.1
  have hA_sm : ∀ r a, ContDiffOn ℝ ∞ (fun x => A_cor C x r a) (ballDomain r₁) := hr₁_spec.2.2.2.1
  have hA_t : ∀ r a t, ∀ x ∈ ballDomain r₁, A_cor C (timeShift5 t x) r a = A_cor C x r a :=
    hr₁_spec.2.2.2.2.1
  have hA_ax : ∀ r a θL θR, ∀ x ∈ ballDomain r₁, A_cor C (axialRot5 θL θR x) r a = A_cor C x r a :=
    hr₁_spec.2.2.2.2.2
  have hpsi := fun r => psiCorner_hasFDerivAt_and_smooth C hr₁_pos hr₁_le hdet_neg hA_sm hA_t hA_ax r
  have hpsi_fd : ∀ r : Fin 3, ∀ x ∈ ballDomain r₁, HasFDerivAt (psiCorner C r) (-omegaCorCLM C r x) x :=
    fun r => (hpsi r).1
  have hpsi_sm : ∀ r : Fin 3, ContDiffOn ℝ ∞ (psiCorner C r) (ballDomain r₁) :=
    fun r => (hpsi r).2
  let δ : ℝ := r₁ / 2
  have hδ_pos : 0 < δ := half_pos hr₁_pos
  have hlift_in : ∀ w : Coord4, ‖w‖ < δ → liftCoord4 w ∈ ballDomain r₁ := by
    intro w hw
    show spatialRadius ![0, w 0, w 1, w 2, w 3] < r₁
    unfold spatialRadius
    have hwi : ∀ i : Fin 4, w i ^ 2 < δ ^ 2 := fun i => by
      have h1 : |w i| < δ := lt_of_le_of_lt (norm_le_pi_norm w i) hw
      simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg (w i), hδ_pos]) h1
    have hsum : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 < r₁ ^ 2 := by
      have h4 : 4 * δ ^ 2 = r₁ ^ 2 := by dsimp only [δ]; ring
      linarith [hwi 0, hwi 1, hwi 2, hwi 3]
    calc Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2)
        < Real.sqrt (r₁ ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsum
      _ = r₁ := Real.sqrt_sq hr₁_pos.le
  have hsh_sm : ContDiffOn ℝ ∞ (shiftCornerMap C) (ballDomain r₁) := by
    refine contDiffOn_pi.mpr fun i => ?_
    have hx : ∀ k : Fin 5, ContDiffOn ℝ ∞ (fun x : Coord5 => x k) (ballDomain r₁) :=
      fun k => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k).contDiff.contDiffOn
    fin_cases i
    · exact ((hx 0).add (hpsi_sm 0)).congr fun x _ => by simp [shiftCornerMap, timeShift5, axialRot5]
    · exact (((Real.contDiff_cos.comp_contDiffOn (hpsi_sm 1)).mul (hx 1)).sub
        ((Real.contDiff_sin.comp_contDiffOn (hpsi_sm 1)).mul (hx 2))).congr fun x _ => by
          simp [shiftCornerMap, timeShift5, axialRot5]
    · exact (((Real.contDiff_sin.comp_contDiffOn (hpsi_sm 1)).mul (hx 1)).add
        ((Real.contDiff_cos.comp_contDiffOn (hpsi_sm 1)).mul (hx 2))).congr fun x _ => by
          simp [shiftCornerMap, timeShift5, axialRot5]
    · exact (((Real.contDiff_cos.comp_contDiffOn (hpsi_sm 2)).mul (hx 3)).sub
        ((Real.contDiff_sin.comp_contDiffOn (hpsi_sm 2)).mul (hx 4))).congr fun x _ => by
          simp [shiftCornerMap, timeShift5, axialRot5]
    · exact (((Real.contDiff_sin.comp_contDiffOn (hpsi_sm 2)).mul (hx 3)).add
        ((Real.contDiff_cos.comp_contDiffOn (hpsi_sm 2)).mul (hx 4))).congr fun x _ => by
          simp [shiftCornerMap, timeShift5, axialRot5]
  have hcirc_sm : ContMDiffOn 𝓘(ℝ, Coord5) IC₅ ∞ (circCornerMap C) (ballDomain r₁) :=
    (cornerRawMap_smooth C).comp (contMDiffOn_iff_contDiffOn.mpr hsh_sm) fun x hx => by
      show spatialRadius (shiftCornerMap C x) < C.r_euc
      rw [spatialRadius_shiftCornerMap]; exact ballDomain_subset_ballDomain hr₁_le hx
  have hcirc_ts : ∀ s x, x ∈ ballDomain r₁ →
      circCornerMap C (timeShift5 s x) = S.stationFlow s (circCornerMap C x) := by
    intro s x hx
    have hts_sh : shiftCornerMap C (timeShift5 s x) = timeShift5 s (shiftCornerMap C x) := by
      unfold shiftCornerMap
      rw [psiCorner_timeShift5 C hA_t 0 s hx,
          psiCorner_timeShift5 C hA_t 1 s hx,
          psiCorner_timeShift5 C hA_t 2 s hx,
          ← timeShift5_axialRot5_comm]
      ext i; fin_cases i <;> simp [timeShift5_apply]; ring
    unfold circCornerMap
    rw [hts_sh, cornerRawMap_timeShift5 C s]
  have hcirc_ax : ∀ θL θR x, x ∈ ballDomain r₁ →
      circCornerMap C (axialRot5 θL θR x) =
        S.axialFlow ((vL.1 : ℝ) * θL + (vR.1 : ℝ) * θR) ((vL.2 : ℝ) * θL + (vR.2 : ℝ) * θR)
          (circCornerMap C x) := by
    intro θL θR x hx
    have hsh_euc : shiftCornerMap C x ∈ ballDomain C.r_euc := by
      show spatialRadius (shiftCornerMap C x) < C.r_euc
      rw [spatialRadius_shiftCornerMap]; exact ballDomain_subset_ballDomain hr₁_le hx
    have hax_sh : shiftCornerMap C (axialRot5 θL θR x) = axialRot5 θL θR (shiftCornerMap C x) := by
      unfold shiftCornerMap
      rw [psiCorner_axialRot5 C hA_ax 0 θL θR hx,
          psiCorner_axialRot5 C hA_ax 1 θL θR hx,
          psiCorner_axialRot5 C hA_ax 2 θL θR hx,
          ← axialRot5_add, ← timeShift5_axialRot5_comm, ← axialRot5_add,
          add_comm (psiCorner C 1 x) θL, add_comm (psiCorner C 2 x) θR]
    unfold circCornerMap
    rw [hax_sh, cornerRawMap_axialRot5 C θL θR hsh_euc]
  have hF5_eq : ∀ x ∈ ballDomain r₁,
      S.stationFlow (x 0) (circCornerMap C (liftCoord4 ![x 1, x 2, x 3, x 4])) = circCornerMap C x := by
    intro x hx
    have hx0_in : liftCoord4 ![x 1, x 2, x 3, x 4] ∈ ballDomain r₁ := by
      show spatialRadius ![0, x 1, x 2, x 3, x 4] < r₁
      exact hx
    have hts : timeShift5 (x 0) (liftCoord4 ![x 1, x 2, x 3, x 4]) = x := by
      ext i; fin_cases i <;> simp [timeShift5, liftCoord4]
    rw [← hcirc_ts (x 0) _ hx0_in, hts]
  exact {
    vL_prim := C.vL_prim
    vR_prim := C.vR_prim
    unimodular := C.unimodular
    δ := δ
    δ_pos := hδ_pos
    map := fun w => circCornerMap C (liftCoord4 w)
    map_smooth := hcirc_sm.comp liftCoord4.contDiff.contMDiff.contMDiffOn fun w hw => hlift_in w hw
    map_zero := by
      have h0 : liftCoord4 (0 : Coord4) = 0 := map_zero liftCoord4
      rw [h0]
      unfold circCornerMap shiftCornerMap
      rw [psiCorner_zero, psiCorner_zero, psiCorner_zero, axialRot5_zero]
      have hts0 : timeShift5 0 (0 : Coord5) = 0 := by ext i; fin_cases i <;> simp [timeShift5]
      rw [hts0]
      change S.stationFlow 0 (S.sliceMarking.map (C.sliceMap (dropTime 0))) = S.sliceMarking.map q₀
      rw [S.station_zero]
      have hd0 : dropTime (0 : Coord5) = 0 := by ext i; fin_cases i <;> simp [dropTime]
      rw [hd0, C.sliceMap_zero]
    map_mem_exterior := fun _ _ =>
      stationFlow_mem_exterior S _ (S.sliceMarking_range ▸ Set.mem_range_self _).2
    map_regular_iff := fun w hw => by
      have hx : liftCoord4 w ∈ ballDomain r₁ := hlift_in w hw
      have hx_euc : liftCoord4 w ∈ ballDomain C.r_euc := ballDomain_subset_ballDomain hr₁_le hx
      have heq_flow : circCornerMap C (liftCoord4 w) =
          S.stationFlow (psiCorner C 0 (liftCoord4 w))
            (S.axialFlow
              ((vL.1 : ℝ) * psiCorner C 1 (liftCoord4 w) + (vR.1 : ℝ) * psiCorner C 2 (liftCoord4 w))
              ((vL.2 : ℝ) * psiCorner C 1 (liftCoord4 w) + (vR.2 : ℝ) * psiCorner C 2 (liftCoord4 w))
              (S.sliceMarking.map (C.sliceMap w))) := by
        unfold circCornerMap shiftCornerMap
        rw [cornerRawMap_timeShift5 C, cornerRawMap_axialRot5 C _ _ hx_euc]
        have hraw : cornerRawMap C (liftCoord4 w) = S.sliceMarking.map (C.sliceMap w) := by
          unfold cornerRawMap
          have h0 : (liftCoord4 w) 0 = 0 := rfl
          have hd : dropTime (liftCoord4 w) = w := by ext i; fin_cases i <;> simp [dropTime, liftCoord4]
          rw [h0, hd, S.station_zero]
        rw [hraw]
      have hreg_iff_flow : circCornerMap C (liftCoord4 w) ∈ regularExterior S ↔
          S.sliceMarking.map (C.sliceMap w) ∈ regularExterior S := by
        rw [heq_flow]
        constructor
        · intro h
          have h1 := stationFlow_mem_regularExterior S (-psiCorner C 0 (liftCoord4 w)) h
          rw [← S.station_add, neg_add_cancel, S.station_zero] at h1
          have h2 := axialFlow_mem_regularExterior S
            (-((vL.1 : ℝ) * psiCorner C 1 (liftCoord4 w) + (vR.1 : ℝ) * psiCorner C 2 (liftCoord4 w)))
            (-((vL.2 : ℝ) * psiCorner C 1 (liftCoord4 w) + (vR.2 : ℝ) * psiCorner C 2 (liftCoord4 w))) h1
          rw [← S.axial_add, neg_add_cancel, neg_add_cancel, S.axial_zero] at h2
          exact h2
        · intro h
          exact stationFlow_mem_regularExterior S _ (axialFlow_mem_regularExterior S _ _ h)
      have hsq : ∑ i : Fin 4, w i ^ 2 < C.r_euc ^ 2 := by
        have h1 : spatialRadius (liftCoord4 w) ^ 2 < C.r_euc ^ 2 :=
          sq_lt_sq' (by linarith [spatialRadius_nonneg (liftCoord4 w), C.r_euc_pos]) hx_euc
        rw [spatialRadius_sq] at h1
        simpa [Fin.sum_univ_four, liftCoord4] using h1
      exact hreg_iff_flow.trans (C.sliceMap_regular_iff w hsq)
    map_equivariant := fun θL θR w hw => by
      have hx : liftCoord4 w ∈ ballDomain r₁ := hlift_in w hw
      have hrot : axialRot5 θL θR (liftCoord4 w) =
          liftCoord4 ![Real.cos θL * w 0 - Real.sin θL * w 1,
            Real.sin θL * w 0 + Real.cos θL * w 1,
            Real.cos θR * w 2 - Real.sin θR * w 3,
            Real.sin θR * w 2 + Real.cos θR * w 3] := by
        ext i; fin_cases i <;> simp [axialRot5, liftCoord4]
      rw [← hcirc_ax θL θR _ hx, hrot]
    orthonormal_at_zero := fun i j =>
      toAxisCornerBochnerChart_orthonormal C hr₁_pos hr₁_le hpsi_fd hcirc_sm i j
    map_diffeo := fun w hw =>
      toAxisCornerBochnerChart_diffeo C hr₁_le hpsi_fd hF5_eq (hlift_in w hw)
    map_circular := fun p q₀' hp hq₀' hnorm i hi j hj =>
      toAxisCornerBochnerChart_circular C hr₁_le hdet_neg hA_sm hpsi_fd hF5_eq hp hq₀'
        (hlift_in ![p, 0, q₀', 0] hnorm) hi hj
  }

/-! ### Reparameterizations of `AxisCornerBochnerChart` -/

/-- Swap the left and right rods `(vL, vR) ↦ (vR, vL)` by swapping the `(0, 1)` and `(2, 3)` planes. -/
noncomputable def AxisCornerBochnerChart.swap {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M}
    {vL vR : ℤ × ℤ} (C : AxisCornerBochnerChart S p₀ vL vR) :
    AxisCornerBochnerChart S p₀ vR vL := by
  let sw4 : Coord4 →L[ℝ] Coord4 :=
    ({ toFun := fun w => ![w 2, w 3, w 0, w 1]
       map_add' := fun a b => by ext i; fin_cases i <;> simp
       map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Coord4 →ₗ[ℝ] Coord4).toContinuousLinearMap
  let sw5 : Coord5 →L[ℝ] Coord5 :=
    ({ toFun := fun x => ![x 0, x 3, x 4, x 1, x 2]
       map_add' := fun a b => by ext i; fin_cases i <;> simp
       map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Coord5 →ₗ[ℝ] Coord5).toContinuousLinearMap
  have hsw4_norm : ∀ w : Coord4, ‖sw4 w‖ = ‖w‖ := fun w => by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg w)]
      intro i; fin_cases i <;> exact norm_le_pi_norm w _
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (sw4 w))]
      intro i; fin_cases i
      · exact norm_le_pi_norm (sw4 w) 2
      · exact norm_le_pi_norm (sw4 w) 3
      · exact norm_le_pi_norm (sw4 w) 0
      · exact norm_le_pi_norm (sw4 w) 1
  have hsw5_inv : ∀ x, sw5 (sw5 x) = x := fun x => by ext i; fin_cases i <;> simp [sw5]
  have hsw5_bij : Function.Bijective sw5 :=
    ⟨Function.LeftInverse.injective hsw5_inv, Function.RightInverse.surjective hsw5_inv⟩
  have hF5_sm : ∀ w : Coord4, ‖w‖ < C.δ →
      MDifferentiableAt 𝓘(ℝ, Coord5) IC₅
        (fun x : Coord5 => S.stationFlow (x 0) (C.map ![x 1, x 2, x 3, x 4])) ![0, w 0, w 1, w 2, w 3] := by
    intro w hw
    let proj4 : Coord5 →L[ℝ] Coord4 :=
      ({ toFun := fun x => ![x 1, x 2, x 3, x 4]
         map_add' := fun a b => by ext i; fin_cases i <;> simp
         map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Coord5 →ₗ[ℝ] Coord4).toContinuousLinearMap
    have hball_open : IsOpen {z : Coord4 | ‖z‖ < C.δ} := isOpen_lt continuous_norm continuous_const
    have hmap_at : ContMDiffAt 𝓘(ℝ, Coord5) IC₅ ∞ (fun x : Coord5 => C.map (proj4 x)) ![0, w 0, w 1, w 2, w 3] :=
      (C.map_smooth.contMDiffAt (hball_open.mem_nhds (by
        have heq : proj4 ![0, w 0, w 1, w 2, w 3] = w := by ext i; fin_cases i <;> simp [proj4]
        rwa [heq]))).comp _ (proj4.contDiff.contMDiff.contMDiffAt)
    have h0_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun x : Coord5 => x 0) ![0, w 0, w 1, w 2, w 3] :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (0 : Fin 5)).contDiff.contMDiff.contMDiffAt
    exact (S.station_smooth.contMDiffAt.comp _ (h0_at.prodMk hmap_at)).mdifferentiableAt (by simp)
  exact {
    vL_prim := C.vR_prim
    vR_prim := C.vL_prim
    unimodular := by
      have h : vR.1 * vL.2 - vR.2 * vL.1 = -(vL.1 * vR.2 - vL.2 * vR.1) := by ring
      rw [h, Int.natAbs_neg]; exact C.unimodular
    δ := C.δ
    δ_pos := C.δ_pos
    map := fun w => C.map (sw4 w)
    map_smooth := C.map_smooth.comp sw4.contDiff.contMDiff.contMDiffOn fun w hw => by
      change ‖sw4 w‖ < C.δ; rw [hsw4_norm]; exact hw
    map_zero := by rw [map_zero]; exact C.map_zero
    map_mem_exterior := fun w hw => C.map_mem_exterior (sw4 w) (by rw [hsw4_norm]; exact hw)
    map_regular_iff := fun w hw => by
      rw [C.map_regular_iff (sw4 w) (by rw [hsw4_norm]; exact hw)]
      exact and_comm
    map_equivariant := fun θL θR w hw => by
      have h1 : (vR.1 : ℝ) * θL + (vL.1 : ℝ) * θR = (vL.1 : ℝ) * θR + (vR.1 : ℝ) * θL := add_comm _ _
      have h2 : (vR.2 : ℝ) * θL + (vL.2 : ℝ) * θR = (vL.2 : ℝ) * θR + (vR.2 : ℝ) * θL := add_comm _ _
      rw [h1, h2, C.map_equivariant θR θL (sw4 w) (by rw [hsw4_norm]; exact hw)]
      exact congrArg C.map (by ext i; fin_cases i <;> simp [sw4])
    orthonormal_at_zero := fun i j => by
      have hball_open : IsOpen {z : Coord4 | ‖z‖ < C.δ} := isOpen_lt continuous_norm continuous_const
      have hmd : MDifferentiableAt 𝓘(ℝ, Coord4) IC₅ C.map (sw4 0) := by
        rw [map_zero]
        exact (C.map_smooth.contMDiffAt (hball_open.mem_nhds (by simp [C.δ_pos]))).mdifferentiableAt (by simp)
      let perm : Fin 4 → Fin 4 := fun k => match k with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1
      have hcomp_k : ∀ k : Fin 4,
          mfderiv 𝓘(ℝ, Coord4) IC₅ (fun w => C.map (sw4 w)) 0 (Pi.single k 1) =
            mfderiv 𝓘(ℝ, Coord4) IC₅ C.map 0 (Pi.single (perm k) 1) := fun k => by
        have hc := mfderiv_comp_apply (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, Coord4)) (I'' := IC₅)
          (0 : Coord4) hmd sw4.hasFDerivAt.hasMFDerivAt.mdifferentiableAt (Pi.single k 1)
        have hsw_k : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sw4 0 (Pi.single k 1) = Pi.single (perm k) 1 := by
          rw [mfderiv_eq_fderiv, sw4.hasFDerivAt.fderiv]
          change sw4 (Pi.single k 1) = Pi.single (perm k) 1
          fin_cases k <;> (ext m; fin_cases m <;> simp [sw4, perm])
        rw [hsw_k] at hc
        have hpt : ∀ {y : Coord4} (hy : y = 0),
            mfderiv 𝓘(ℝ, Coord4) IC₅ C.map y (Pi.single (perm k) 1) =
              mfderiv 𝓘(ℝ, Coord4) IC₅ C.map 0 (Pi.single (perm k) 1) := by rintro _ rfl; rfl
        exact hc.trans (hpt (map_zero sw4))
      rw [hcomp_k i, hcomp_k j, C.orthonormal_at_zero (perm i) (perm j)]
      fin_cases i <;> fin_cases j <;> simp [perm]
    map_diffeo := fun w hw => by
      dsimp only
      let F5 : Coord5 → S.M := fun x => S.stationFlow (x 0) (C.map ![x 1, x 2, x 3, x 4])
      have hF5_eq : (fun x : Coord5 => S.stationFlow (x 0) (C.map (sw4 ![x 1, x 2, x 3, x 4]))) = F5 ∘ sw5 := by
        funext x; simp [F5, sw4, sw5]
      rw [hF5_eq]
      have hsw_pt : sw5 ![0, w 0, w 1, w 2, w 3] = ![0, (sw4 w) 0, (sw4 w) 1, (sw4 w) 2, (sw4 w) 3] := by
        ext i; fin_cases i <;> simp [sw4, sw5]
      have hmd : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ F5 (sw5 ![0, w 0, w 1, w 2, w 3]) := by
        rw [hsw_pt]; exact hF5_sm (sw4 w) (by rw [hsw4_norm]; exact hw)
      rw [mfderiv_comp (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, Coord5)) (I'' := IC₅) _ hmd
        sw5.hasFDerivAt.hasMFDerivAt.mdifferentiableAt]
      have hbij_F5 : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) IC₅ F5 (sw5 ![0, w 0, w 1, w 2, w 3])) := by
        rw [hsw_pt]; exact C.map_diffeo (sw4 w) (by rw [hsw4_norm]; exact hw)
      have hbij_sw : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) sw5 ![0, w 0, w 1, w 2, w 3]) := by
        rw [mfderiv_eq_fderiv, sw5.hasFDerivAt.fderiv]; exact hsw5_bij
      exact hbij_F5.comp hbij_sw
    map_circular := fun p q₀ hp hq₀ hnorm i hi j hj => by
      dsimp only
      let F5 : Coord5 → S.M := fun x => S.stationFlow (x 0) (C.map ![x 1, x 2, x 3, x 4])
      have hF5_eq : (fun x : Coord5 => S.stationFlow (x 0) (C.map (sw4 ![x 1, x 2, x 3, x 4]))) = F5 ∘ sw5 := by
        funext x; simp [F5, sw4, sw5]
      let x : Coord5 := ![0, p, 0, q₀, 0]
      have hrew : ∀ {G : Coord5 → S.M} (_ : G = F5 ∘ sw5),
          S.g.form (G x)
            (mfderiv 𝓘(ℝ, Coord5) IC₅ G x (Pi.single i 1))
            (mfderiv 𝓘(ℝ, Coord5) IC₅ G x (Pi.single j 1)) = 0 := by
        rintro _ rfl
        have hsw_x : sw5 x = ![0, q₀, 0, p, 0] := by ext k; fin_cases k <;> simp [sw5, x]
        have hnorm' : ‖(![q₀, 0, p, 0] : Coord4)‖ < C.δ := by
          have h1 : sw4 ![p, 0, q₀, 0] = ![q₀, 0, p, 0] := by ext k; fin_cases k <;> simp [sw4]
          rw [← h1, hsw4_norm]; exact hnorm
        have hmd : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ F5 (sw5 x) := by
          rw [hsw_x]; exact hF5_sm ![q₀, 0, p, 0] hnorm'
        let perm5 : Fin 5 → Fin 5 := fun k => match k with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 1 | 4 => 2
        have hcomp_k : ∀ k : Fin 5,
            mfderiv 𝓘(ℝ, Coord5) IC₅ (F5 ∘ sw5) x (Pi.single k 1) =
              mfderiv 𝓘(ℝ, Coord5) IC₅ F5 (sw5 x) (Pi.single (perm5 k) 1) := fun k => by
          have hc := mfderiv_comp_apply (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, Coord5)) (I'' := IC₅)
            x hmd sw5.hasFDerivAt.hasMFDerivAt.mdifferentiableAt (Pi.single k 1)
          have hsw_k : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) sw5 x (Pi.single k 1) = Pi.single (perm5 k) 1 := by
            rw [sw5.hasFDerivAt.hasMFDerivAt.mfderiv]
            change sw5 (Pi.single k 1) = Pi.single (perm5 k) 1
            fin_cases k <;> (ext m; fin_cases m <;> simp [sw5, perm5])
          rw [hsw_k] at hc; exact hc
        rw [hcomp_k i, hcomp_k j]
        have hhi : perm5 i ∈ ({0, 2, 4} : Finset (Fin 5)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
          rcases hi with rfl | rfl | rfl <;> simp [perm5]
        have hhj : perm5 j ∈ ({1, 3} : Finset (Fin 5)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢
          rcases hj with rfl | rfl <;> simp [perm5]
        have haux : ∀ {y : Coord5} (_ : y = ![0, q₀, 0, p, 0]),
            S.g.form (F5 y)
              (mfderiv 𝓘(ℝ, Coord5) IC₅ F5 y (Pi.single (perm5 i) 1))
              (mfderiv 𝓘(ℝ, Coord5) IC₅ F5 y (Pi.single (perm5 j) 1)) = 0 := by
          rintro _ rfl; exact C.map_circular q₀ p hq₀ hp hnorm' (perm5 i) hhi (perm5 j) hhj
        exact haux hsw_x
      exact hrew hF5_eq
  }

/-- Negate the left rod vector `vL ↦ -vL` by reflecting the `w 1` axis (`![w 0, -w 1, w 2, w 3]`). -/
noncomputable def AxisCornerBochnerChart.negLeft {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M}
    {vL vR : ℤ × ℤ} (C : AxisCornerBochnerChart S p₀ vL vR) :
    AxisCornerBochnerChart S p₀ (-vL.1, -vL.2) vR := by
  let ref4 : Coord4 →L[ℝ] Coord4 :=
    ({ toFun := fun w => ![w 0, -w 1, w 2, w 3]
       map_add' := fun a b => by ext i; fin_cases i <;> (simp; try ring)
       map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Coord4 →ₗ[ℝ] Coord4).toContinuousLinearMap
  let ref5 : Coord5 →L[ℝ] Coord5 :=
    ({ toFun := fun x => ![x 0, x 1, -x 2, x 3, x 4]
       map_add' := fun a b => by ext i; fin_cases i <;> (simp; try ring)
       map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Coord5 →ₗ[ℝ] Coord5).toContinuousLinearMap
  have href4_norm : ∀ w : Coord4, ‖ref4 w‖ = ‖w‖ := fun w => by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg w)]
      intro i; fin_cases i
      · exact norm_le_pi_norm w 0
      · simpa [ref4, norm_neg] using norm_le_pi_norm w 1
      · exact norm_le_pi_norm w 2
      · exact norm_le_pi_norm w 3
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (ref4 w))]
      intro i; fin_cases i
      · exact norm_le_pi_norm (ref4 w) 0
      · simpa [ref4, norm_neg] using norm_le_pi_norm (ref4 w) 1
      · exact norm_le_pi_norm (ref4 w) 2
      · exact norm_le_pi_norm (ref4 w) 3
  have href5_inv : ∀ x, ref5 (ref5 x) = x := fun x => by ext i; fin_cases i <;> simp [ref5]
  have href5_bij : Function.Bijective ref5 :=
    ⟨Function.LeftInverse.injective href5_inv, Function.RightInverse.surjective href5_inv⟩
  have hF5_sm : ∀ w : Coord4, ‖w‖ < C.δ →
      MDifferentiableAt 𝓘(ℝ, Coord5) IC₅
        (fun x : Coord5 => S.stationFlow (x 0) (C.map ![x 1, x 2, x 3, x 4])) ![0, w 0, w 1, w 2, w 3] := by
    intro w hw
    let proj4 : Coord5 →L[ℝ] Coord4 :=
      ({ toFun := fun x => ![x 1, x 2, x 3, x 4]
         map_add' := fun a b => by ext i; fin_cases i <;> simp
         map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Coord5 →ₗ[ℝ] Coord4).toContinuousLinearMap
    have hball_open : IsOpen {z : Coord4 | ‖z‖ < C.δ} := isOpen_lt continuous_norm continuous_const
    have hmap_at : ContMDiffAt 𝓘(ℝ, Coord5) IC₅ ∞ (fun x : Coord5 => C.map (proj4 x)) ![0, w 0, w 1, w 2, w 3] :=
      (C.map_smooth.contMDiffAt (hball_open.mem_nhds (by
        have heq : proj4 ![0, w 0, w 1, w 2, w 3] = w := by ext i; fin_cases i <;> simp [proj4]
        rwa [heq]))).comp _ (proj4.contDiff.contMDiff.contMDiffAt)
    have h0_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun x : Coord5 => x 0) ![0, w 0, w 1, w 2, w 3] :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (0 : Fin 5)).contDiff.contMDiff.contMDiffAt
    exact (S.station_smooth.contMDiffAt.comp _ (h0_at.prodMk hmap_at)).mdifferentiableAt (by simp)
  exact {
    vL_prim := by
      show Int.gcd (-vL.1) (-vL.2) = 1
      rw [Int.gcd_neg, Int.gcd_comm, Int.gcd_neg, Int.gcd_comm]; exact C.vL_prim
    vR_prim := C.vR_prim
    unimodular := by
      have h : (-vL.1) * vR.2 - (-vL.2) * vR.1 = -(vL.1 * vR.2 - vL.2 * vR.1) := by ring
      rw [h, Int.natAbs_neg]; exact C.unimodular
    δ := C.δ
    δ_pos := C.δ_pos
    map := fun w => C.map (ref4 w)
    map_smooth := C.map_smooth.comp ref4.contDiff.contMDiff.contMDiffOn fun w hw => by
      change ‖ref4 w‖ < C.δ; rw [href4_norm]; exact hw
    map_zero := by rw [map_zero]; exact C.map_zero
    map_mem_exterior := fun w hw => C.map_mem_exterior (ref4 w) (by rw [href4_norm]; exact hw)
    map_regular_iff := fun w hw => by
      rw [C.map_regular_iff (ref4 w) (by rw [href4_norm]; exact hw)]
      simp [ref4]
    map_equivariant := fun θL θR w hw => by
      have h1 : ((-vL.1 : ℤ) : ℝ) * θL + (vR.1 : ℝ) * θR = (vL.1 : ℝ) * (-θL) + (vR.1 : ℝ) * θR := by
        push_cast; ring
      have h2 : ((-vL.2 : ℤ) : ℝ) * θL + (vR.2 : ℝ) * θR = (vL.2 : ℝ) * (-θL) + (vR.2 : ℝ) * θR := by
        push_cast; ring
      rw [h1, h2, C.map_equivariant (-θL) θR (ref4 w) (by rw [href4_norm]; exact hw)]
      congr 1; ext i; fin_cases i <;> (simp [ref4, Real.cos_neg, Real.sin_neg]; try ring)
    orthonormal_at_zero := fun i j => by
      have hball_open : IsOpen {z : Coord4 | ‖z‖ < C.δ} := isOpen_lt continuous_norm continuous_const
      have hmd : MDifferentiableAt 𝓘(ℝ, Coord4) IC₅ C.map (ref4 0) := by
        rw [map_zero]
        exact (C.map_smooth.contMDiffAt (hball_open.mem_nhds (by simp [C.δ_pos]))).mdifferentiableAt (by simp)
      let sgn4 : Fin 4 → ℝ := fun k => if k = 1 then -1 else 1
      have hcomp_k : ∀ k : Fin 4,
          mfderiv 𝓘(ℝ, Coord4) IC₅ (fun w => C.map (ref4 w)) 0 (Pi.single k 1) =
            sgn4 k • mfderiv 𝓘(ℝ, Coord4) IC₅ C.map 0 (Pi.single k 1) := fun k => by
        let ek : TangentSpace 𝓘(ℝ, Coord4) (0 : Coord4) := Pi.single k 1
        let ek' : TangentSpace 𝓘(ℝ, Coord4) (ref4 0) := Pi.single k 1
        have hc := mfderiv_comp_apply (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, Coord4)) (I'' := IC₅)
          (0 : Coord4) hmd ref4.hasFDerivAt.hasMFDerivAt.mdifferentiableAt ek
        have href_k : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ref4 0 ek = sgn4 k • ek' := by
          rw [ref4.hasFDerivAt.hasMFDerivAt.mfderiv]
          have hvec : ref4 (Pi.single k 1) = (sgn4 k : ℝ) • (Pi.single k 1 : Coord4) := by
            ext m
            change ref4 (Pi.single k 1) m = sgn4 k * (Pi.single k 1 : Fin 4 → ℝ) m
            fin_cases k <;> fin_cases m <;> simp [ref4, sgn4]
          exact hvec
        rw [href_k] at hc
        have hsm : mfderiv 𝓘(ℝ, Coord4) IC₅ C.map (ref4 0) (sgn4 k • ek') =
            sgn4 k • mfderiv 𝓘(ℝ, Coord4) IC₅ C.map (ref4 0) ek' :=
          (mfderiv 𝓘(ℝ, Coord4) IC₅ C.map (ref4 0)).map_smul (sgn4 k) ek'
        rw [hsm] at hc
        have hpt : ∀ {y : Coord4} (_ : y = 0),
            sgn4 k • mfderiv 𝓘(ℝ, Coord4) IC₅ C.map y (Pi.single k 1) =
              sgn4 k • mfderiv 𝓘(ℝ, Coord4) IC₅ C.map 0 (Pi.single k 1) := by rintro _ rfl; rfl
        exact hc.trans (hpt (map_zero ref4))
      let ui : TangentSpace IC₅ p₀ := mfderiv 𝓘(ℝ, Coord4) IC₅ C.map 0 (Pi.single i 1)
      let uj : TangentSpace IC₅ p₀ := mfderiv 𝓘(ℝ, Coord4) IC₅ C.map 0 (Pi.single j 1)
      have hci : mfderiv 𝓘(ℝ, Coord4) IC₅ (fun w => C.map (ref4 w)) 0 (Pi.single i 1) = sgn4 i • ui :=
        hcomp_k i
      have hcj : mfderiv 𝓘(ℝ, Coord4) IC₅ (fun w => C.map (ref4 w)) 0 (Pi.single j 1) = sgn4 j • uj :=
        hcomp_k j
      rw [hci, hcj, map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
      have horth : S.g.form p₀ ui uj = if i = j then 1 else 0 := C.orthonormal_at_zero i j
      rw [horth]
      fin_cases i <;> fin_cases j <;> simp [sgn4]
    map_diffeo := fun w hw => by
      dsimp only
      let F5 : Coord5 → S.M := fun x => S.stationFlow (x 0) (C.map ![x 1, x 2, x 3, x 4])
      have hF5_eq : (fun x : Coord5 => S.stationFlow (x 0) (C.map (ref4 ![x 1, x 2, x 3, x 4]))) = F5 ∘ ref5 := by
        funext x; simp [F5, ref4, ref5]
      rw [hF5_eq]
      have href_pt : ref5 ![0, w 0, w 1, w 2, w 3] = ![0, (ref4 w) 0, (ref4 w) 1, (ref4 w) 2, (ref4 w) 3] := by
        ext i; fin_cases i <;> simp [ref4, ref5]
      have hmd : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ F5 (ref5 ![0, w 0, w 1, w 2, w 3]) := by
        rw [href_pt]; exact hF5_sm (ref4 w) (by rw [href4_norm]; exact hw)
      rw [mfderiv_comp (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, Coord5)) (I'' := IC₅) _ hmd
        ref5.hasFDerivAt.hasMFDerivAt.mdifferentiableAt]
      have hbij_F5 : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) IC₅ F5 (ref5 ![0, w 0, w 1, w 2, w 3])) := by
        rw [href_pt]; exact C.map_diffeo (ref4 w) (by rw [href4_norm]; exact hw)
      have hbij_ref : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ref5 ![0, w 0, w 1, w 2, w 3]) := by
        rw [ref5.hasFDerivAt.hasMFDerivAt.mfderiv]; exact href5_bij
      exact hbij_F5.comp hbij_ref
    map_circular := fun p q₀ hp hq₀ hnorm i hi j hj => by
      dsimp only
      let F5 : Coord5 → S.M := fun x => S.stationFlow (x 0) (C.map ![x 1, x 2, x 3, x 4])
      have hF5_eq : (fun x : Coord5 => S.stationFlow (x 0) (C.map (ref4 ![x 1, x 2, x 3, x 4]))) = F5 ∘ ref5 := by
        funext x; simp [F5, ref4, ref5]
      let x : Coord5 := ![0, p, 0, q₀, 0]
      have hrew : ∀ {G : Coord5 → S.M} (_ : G = F5 ∘ ref5),
          S.g.form (G x)
            (mfderiv 𝓘(ℝ, Coord5) IC₅ G x (Pi.single i 1))
            (mfderiv 𝓘(ℝ, Coord5) IC₅ G x (Pi.single j 1)) = 0 := by
        rintro _ rfl
        have href_x : ref5 x = x := by ext k; fin_cases k <;> simp [ref5, x]
        have hmd : MDifferentiableAt 𝓘(ℝ, Coord5) IC₅ F5 (ref5 x) := by
          rw [href_x]; exact hF5_sm ![p, 0, q₀, 0] hnorm
        let sgn5 : Fin 5 → ℝ := fun k => if k = 2 then -1 else 1
        have hcomp_k : ∀ k : Fin 5,
            mfderiv 𝓘(ℝ, Coord5) IC₅ (F5 ∘ ref5) x (Pi.single k 1) =
              sgn5 k • mfderiv 𝓘(ℝ, Coord5) IC₅ F5 (ref5 x) (Pi.single k 1) := fun k => by
          let ek : TangentSpace 𝓘(ℝ, Coord5) x := Pi.single k 1
          let ek' : TangentSpace 𝓘(ℝ, Coord5) (ref5 x) := Pi.single k 1
          have hc := mfderiv_comp_apply (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, Coord5)) (I'' := IC₅)
            x hmd ref5.hasFDerivAt.hasMFDerivAt.mdifferentiableAt ek
          have href_k : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ref5 x ek = sgn5 k • ek' := by
            rw [ref5.hasFDerivAt.hasMFDerivAt.mfderiv]
            have hvec : ref5 (Pi.single k 1) = (sgn5 k : ℝ) • (Pi.single k 1 : Coord5) := by
              ext m
              change ref5 (Pi.single k 1) m = sgn5 k * (Pi.single k 1 : Fin 5 → ℝ) m
              fin_cases k <;> fin_cases m <;> simp [ref5, sgn5]
            exact hvec
          rw [href_k] at hc
          exact hc.trans ((mfderiv 𝓘(ℝ, Coord5) IC₅ F5 (ref5 x)).map_smul (sgn5 k) ek')
        let ui : TangentSpace IC₅ ((F5 ∘ ref5) x) := mfderiv 𝓘(ℝ, Coord5) IC₅ F5 (ref5 x) (Pi.single i 1)
        let uj : TangentSpace IC₅ ((F5 ∘ ref5) x) := mfderiv 𝓘(ℝ, Coord5) IC₅ F5 (ref5 x) (Pi.single j 1)
        have hci : mfderiv 𝓘(ℝ, Coord5) IC₅ (F5 ∘ ref5) x (Pi.single i 1) = sgn5 i • ui := hcomp_k i
        have hcj : mfderiv 𝓘(ℝ, Coord5) IC₅ (F5 ∘ ref5) x (Pi.single j 1) = sgn5 j • uj := hcomp_k j
        rw [hci, hcj, map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
        have haux : ∀ {y : Coord5} (_ : y = x),
            S.g.form (F5 y)
              (mfderiv 𝓘(ℝ, Coord5) IC₅ F5 y (Pi.single i 1))
              (mfderiv 𝓘(ℝ, Coord5) IC₅ F5 y (Pi.single j 1)) = 0 := by
          rintro _ rfl; exact C.map_circular p q₀ hp hq₀ hnorm i hi j hj
        change sgn5 j * (sgn5 i * S.g.form (F5 (ref5 x))
          (mfderiv 𝓘(ℝ, Coord5) IC₅ F5 (ref5 x) (Pi.single i 1))
          (mfderiv 𝓘(ℝ, Coord5) IC₅ F5 (ref5 x) (Pi.single j 1))) = 0
        rw [haux href_x, mul_zero, mul_zero]
      exact hrew hF5_eq
  }

/-- Negate the right rod vector `vR ↦ -vR`. -/
noncomputable def AxisCornerBochnerChart.negRight {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M}
    {vL vR : ℤ × ℤ} (C : AxisCornerBochnerChart S p₀ vL vR) :
    AxisCornerBochnerChart S p₀ vL (-vR.1, -vR.2) :=
  AxisCornerBochnerChart.swap (AxisCornerBochnerChart.negLeft (AxisCornerBochnerChart.swap C))

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
