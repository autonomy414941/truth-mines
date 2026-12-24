import TruthMines.BoussinesqPlaneBlowup.LabelFlow

/-!
# Label flows from scalar components

The displacement, the velocity and the acceleration are given by their two components. All
conditions are stated for scalar functions and their partial derivatives.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

namespace TruthMines.BoussinesqPlaneBlowup

/-- The vector with components `x` and `y`. -/
noncomputable def labelFlowVec (x y : ℝ) : Plane :=
  x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1

/-- Scalar conditions on the components of the displacement `ξ`, the velocity `ξ'` and the
acceleration `ξ''` of a label flow. -/
structure LabelFlowComponents (S : ℝ) (ξ ξ' ξ'' : Fin 2 → ℝ → Plane → ℝ) (ϑ : Plane → ℝ) :
    Prop where
  init : ∀ i a, ξ i 0 a = 0
  contDiff₀ : ∀ i, ∀ t ∈ Icc 0 S, ContDiff ℝ 2 (ξ i t)
  contDiff₁ : ∀ i, ∀ t ∈ Icc 0 S, ContDiff ℝ 1 (ξ' i t)
  contDiff₂ : ∀ i, ∀ t ∈ Icc 0 S, ContDiff ℝ 1 (ξ'' i t)
  contDiff_ϑ : ContDiff ℝ 1 ϑ
  deriv₀ : ∀ i, ∀ t ∈ Icc 0 S, ∀ a, HasDerivWithinAt (fun s => ξ i s a) (ξ' i t a) (Icc 0 S) t
  deriv₁ : ∀ i, ∀ t ∈ Icc 0 S, ∀ a, HasDerivWithinAt (fun s => ξ' i s a) (ξ'' i t a) (Icc 0 S) t
  deriv_fderiv : ∀ i k, ∀ t ∈ Icc 0 S, ∀ a,
    HasDerivWithinAt (fun s => fderiv ℝ (ξ i s) a (EuclideanSpace.single k 1))
      (fderiv ℝ (ξ' i t) a (EuclideanSpace.single k 1)) (Icc 0 S) t
  continuousOn₂ : ∀ i, ContinuousOn (Function.uncurry (ξ'' i)) (Icc 0 S ×ˢ univ)
  continuousOn_fderiv : ∀ i k, ContinuousOn
    (Function.uncurry fun t a => fderiv ℝ (ξ' i t) a (EuclideanSpace.single k 1)) (Icc 0 S ×ˢ univ)
  bound : ∃ B, ∀ i, ∀ t ∈ Icc 0 S, ∀ a, |ξ' i t a| ≤ B ∧
    ∀ k, |fderiv ℝ (ξ i t) a (EuclideanSpace.single k 1)| ≤ B ∧
      ∀ l, |fderiv ℝ (fun y => fderiv ℝ (ξ i t) y (EuclideanSpace.single k 1)) a
        (EuclideanSpace.single l 1)| ≤ B
  energy : ∃ C, ∀ i, ∀ t ∈ Icc 0 S, Integrable (fun a => ξ i t a ^ 2) ∧
    Integrable (fun a => ξ' i t a ^ 2) ∧ Integrable (fun a => ξ'' i t a ^ 2) ∧
    (∫ a, ξ i t a ^ 2) ≤ C ∧ (∫ a, ξ' i t a ^ 2) ≤ C ∧ (∫ a, ξ'' i t a ^ 2) ≤ C
  integrable_ϑ : Integrable (fun a => ϑ a ^ 2)
  area : ∀ t ∈ Icc 0 S, ∀ a, (1 + fderiv ℝ (ξ 0 t) a (EuclideanSpace.single 0 1)) *
      (1 + fderiv ℝ (ξ 1 t) a (EuclideanSpace.single 1 1)) -
    fderiv ℝ (ξ 0 t) a (EuclideanSpace.single 1 1) *
      fderiv ℝ (ξ 1 t) a (EuclideanSpace.single 0 1) = 1
  closed : ∀ t ∈ Icc 0 S, ∀ a,
    fderiv ℝ (fun a => (ϑ a - ξ'' 1 t a) * (1 + fderiv ℝ (ξ 1 t) a (EuclideanSpace.single 1 1)) -
      ξ'' 0 t a * fderiv ℝ (ξ 0 t) a (EuclideanSpace.single 1 1)) a (EuclideanSpace.single 0 1) =
    fderiv ℝ (fun a => (ϑ a - ξ'' 1 t a) * fderiv ℝ (ξ 1 t) a (EuclideanSpace.single 0 1) -
      ξ'' 0 t a * (1 + fderiv ℝ (ξ 0 t) a (EuclideanSpace.single 0 1))) a
        (EuclideanSpace.single 1 1)

section Vectors

theorem labelFlowVec_zero (x y : ℝ) : labelFlowVec x y 0 = x := by simp [labelFlowVec]

theorem labelFlowVec_one (x y : ℝ) : labelFlowVec x y 1 = y := by simp [labelFlowVec]

theorem norm_labelFlowVec_sq (x y : ℝ) : ‖labelFlowVec x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, labelFlowVec_zero, labelFlowVec_one]

theorem norm_labelFlowVec_le (x y : ℝ) : ‖labelFlowVec x y‖ ≤ |x| + |y| := by
  refine (norm_add_le _ _).trans ?_
  simp [norm_smul]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem labelFlow_clm_eq (M : Plane →L[ℝ] F) : M =
    ContinuousLinearMap.smulRightL ℝ Plane F (EuclideanSpace.proj 0)
        (M (EuclideanSpace.single 0 1)) +
      ContinuousLinearMap.smulRightL ℝ Plane F (EuclideanSpace.proj 1)
        (M (EuclideanSpace.single 1 1)) := by
  ext w
  conv_lhs => rw [plane_eq w]
  simp

theorem labelFlow_opNorm_le (M : Plane →L[ℝ] F) :
    ‖M‖ ≤ ‖M (EuclideanSpace.single 0 1)‖ + ‖M (EuclideanSpace.single 1 1)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have h : ∀ i : Fin 2, ‖w i‖ ≤ ‖w‖ := fun i => PiLp.norm_apply_le w i
  conv_lhs => rw [plane_eq w, map_add, map_smul, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, add_mul, mul_comm ‖w 0‖, mul_comm ‖w 1‖]
  gcongr <;> exact h _

end Vectors

namespace LabelFlowComponents

variable {S : ℝ} {ξ ξ' ξ'' : Fin 2 → ℝ → Plane → ℝ} {ϑ : Plane → ℝ}

theorem hasFDerivAt_vec {f g : Plane → ℝ} {a : Plane} (hf : DifferentiableAt ℝ f a)
    (hg : DifferentiableAt ℝ g a) (b : Plane) :
    DifferentiableAt ℝ (fun a => labelFlowVec (f a) (g a)) a ∧
      fderiv ℝ (fun a => labelFlowVec (f a) (g a)) a b =
        labelFlowVec (fderiv ℝ f a b) (fderiv ℝ g a b) := by
  have h : HasFDerivAt (fun a => labelFlowVec (f a) (g a)) _ a :=
    (hf.hasFDerivAt.smul_const (EuclideanSpace.single 0 1 : Plane)).add
      (hg.hasFDerivAt.smul_const (EuclideanSpace.single 1 1 : Plane))
  exact ⟨h.differentiableAt, by rw [h.fderiv]; simp [labelFlowVec]⟩

theorem contDiff_vec {f g : Plane → ℝ} {n : ℕ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n fun a => labelFlowVec (f a) (g a) :=
  (hf.smul contDiff_const).add (hg.smul contDiff_const)

/-- The gradient of the particle map in components. -/
theorem fderiv_X (h : LabelFlowComponents S ξ ξ' ξ'' ϑ) {t : ℝ} (ht : t ∈ Icc 0 S) (a b : Plane) :
    fderiv ℝ (fun a => a + labelFlowVec (ξ 0 t a) (ξ 1 t a)) a b =
      b + labelFlowVec (fderiv ℝ (ξ 0 t) a b) (fderiv ℝ (ξ 1 t) a b) := by
  have h1 := hasFDerivAt_vec ((h.contDiff₀ 0 t ht).differentiable two_ne_zero a)
    ((h.contDiff₀ 1 t ht).differentiable two_ne_zero a) b
  have h2 : HasFDerivAt (fun a => a + labelFlowVec (ξ 0 t a) (ξ 1 t a)) _ a :=
    (hasFDerivAt_id a).add h1.1.hasFDerivAt
  rw [h2.fderiv, add_apply, h1.2]; rfl

theorem hasDerivWithinAt_vec {f g : ℝ → ℝ} {f' g' t : ℝ} {s : Set ℝ}
    (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun r => labelFlowVec (f r) (g r)) (labelFlowVec f' g') s t :=
  (hf.smul_const _).add (hg.smul_const _)

theorem continuousOn_vec {Y : Type*} [TopologicalSpace Y] {f g : Y → ℝ} {s : Set Y}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun r => labelFlowVec (f r) (g r)) s :=
  (hf.smul continuousOn_const).add (hg.smul continuousOn_const)

theorem integrable_vec {f g : Plane → ℝ} {C : ℝ} (hf : Integrable fun a => f a ^ 2)
    (hg : Integrable fun a => g a ^ 2) (hfC : ∫ a, f a ^ 2 ≤ C) (hgC : ∫ a, g a ^ 2 ≤ C) :
    Integrable (fun a => ‖labelFlowVec (f a) (g a)‖ ^ 2) ∧
      ∫ a, ‖labelFlowVec (f a) (g a)‖ ^ 2 ≤ 2 * C := by
  simp only [norm_labelFlowVec_sq]
  refine ⟨hf.add hg, ?_⟩
  rw [integral_add hf hg]; linarith

/-- Scalar conditions give a label flow. -/
theorem labelFlow (h : LabelFlowComponents S ξ ξ' ξ'' ϑ) :
    LabelFlow S (fun t a => a + labelFlowVec (ξ 0 t a) (ξ 1 t a))
      (fun t a => labelFlowVec (ξ' 0 t a) (ξ' 1 t a))
      (fun t a => labelFlowVec (ξ'' 0 t a) (ξ'' 1 t a)) ϑ := by
  have hV : ∀ t ∈ Icc 0 S, ∀ a b, fderiv ℝ (fun a => labelFlowVec (ξ' 0 t a) (ξ' 1 t a)) a b =
      labelFlowVec (fderiv ℝ (ξ' 0 t) a b) (fderiv ℝ (ξ' 1 t) a b) := fun t ht a b =>
    (hasFDerivAt_vec ((h.contDiff₁ 0 t ht).differentiable one_ne_zero a)
      ((h.contDiff₁ 1 t ht).differentiable one_ne_zero a) b).2
  have hXc : ∀ t ∈ Icc 0 S, ContDiff ℝ 2 fun a => a + labelFlowVec (ξ 0 t a) (ξ 1 t a) :=
    fun t ht => contDiff_id.add (contDiff_vec (n := 2) (h.contDiff₀ 0 t ht) (h.contDiff₀ 1 t ht))
  have hW : ∀ t ∈ Icc 0 S, ∀ k a, ⟪ϑ a • e₂ - labelFlowVec (ξ'' 0 t a) (ξ'' 1 t a),
      fderiv ℝ (fun a => a + labelFlowVec (ξ 0 t a) (ξ 1 t a)) a (EuclideanSpace.single k 1)⟫ =
      (ϑ a - ξ'' 1 t a) * ((EuclideanSpace.single k 1 : Plane) 1 +
        fderiv ℝ (ξ 1 t) a (EuclideanSpace.single k 1)) -
      ξ'' 0 t a * ((EuclideanSpace.single k 1 : Plane) 0 +
        fderiv ℝ (ξ 0 t) a (EuclideanSpace.single k 1)) := by
    intro t ht k a
    rw [h.fderiv_X ht, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, labelFlowVec_zero,
      labelFlowVec_one, e₂, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    simp
    ring
  obtain ⟨B, hB⟩ := h.bound
  obtain ⟨C, hC⟩ := h.energy
  have h1 : ∀ k : Fin 2, ‖(EuclideanSpace.single k (1 : ℝ) : Plane)‖ = 1 := fun k => by simp
  exact
    { init := fun a => by simp [h.init, labelFlowVec]
      contDiff_X := hXc
      contDiff_V := fun t ht =>
        contDiff_vec (n := 1) (h.contDiff₁ 0 t ht) (h.contDiff₁ 1 t ht)
      contDiff_A := fun t ht =>
        contDiff_vec (n := 1) (h.contDiff₂ 0 t ht) (h.contDiff₂ 1 t ht)
      contDiff_ϑ := h.contDiff_ϑ
      deriv_X := fun t ht a =>
        (hasDerivWithinAt_vec (h.deriv₀ 0 t ht a) (h.deriv₀ 1 t ht a)).const_add a
      deriv_V := fun t ht a => hasDerivWithinAt_vec (h.deriv₁ 0 t ht a) (h.deriv₁ 1 t ht a)
      deriv_DX := fun t ht a => by
        have hk : ∀ k : Fin 2, HasDerivWithinAt (fun s =>
            fderiv ℝ (fun a => a + labelFlowVec (ξ 0 s a) (ξ 1 s a)) a (EuclideanSpace.single k 1))
            (fderiv ℝ (fun a => labelFlowVec (ξ' 0 t a) (ξ' 1 t a)) a (EuclideanSpace.single k 1))
            (Icc 0 S) t := fun k => by
          rw [hV t ht]
          exact ((hasDerivWithinAt_vec (h.deriv_fderiv 0 k t ht a)
            (h.deriv_fderiv 1 k t ht a)).const_add _).congr (fun s hs => h.fderiv_X hs a _)
              (h.fderiv_X ht a _)
        rw [labelFlow_clm_eq (fderiv ℝ (fun a => labelFlowVec (ξ' 0 t a) (ξ' 1 t a)) a)]
        refine HasDerivWithinAt.congr (((ContinuousLinearMap.hasFDerivAt _).comp_hasDerivWithinAt t
          (hk 0)).add ((ContinuousLinearMap.hasFDerivAt _).comp_hasDerivWithinAt t (hk 1)))
          (fun s _ => labelFlow_clm_eq _) (labelFlow_clm_eq _)
      continuousOn_A := continuousOn_vec (h.continuousOn₂ 0) (h.continuousOn₂ 1)
      continuousOn_DV := by
        have hk : ∀ k : Fin 2, ContinuousOn (fun p : ℝ × Plane =>
            labelFlowVec (fderiv ℝ (ξ' 0 p.1) p.2 (EuclideanSpace.single k 1))
              (fderiv ℝ (ξ' 1 p.1) p.2 (EuclideanSpace.single k 1))) (Icc 0 S ×ˢ univ) := fun k =>
          continuousOn_vec (h.continuousOn_fderiv 0 k) (h.continuousOn_fderiv 1 k)
        refine ContinuousOn.congr (((ContinuousLinearMap.smulRightL ℝ Plane Plane
          (EuclideanSpace.proj 0)).continuous.comp_continuousOn (hk 0)).add
          ((ContinuousLinearMap.smulRightL ℝ Plane Plane
            (EuclideanSpace.proj 1)).continuous.comp_continuousOn (hk 1))) fun p hp => ?_
        simp only [Function.uncurry]
        rw [labelFlow_clm_eq (fderiv ℝ (fun a => labelFlowVec (ξ' 0 p.1 a) (ξ' 1 p.1 a)) p.2),
          hV p.1 hp.1, hV p.1 hp.1]
        rfl
      bound := by
        refine ⟨max (2 * B) (max (2 + 4 * B) (8 * B)), fun t ht a => ⟨?_, ?_, ?_⟩⟩
        · refine le_trans ?_ (le_max_left _ _)
          exact (norm_labelFlowVec_le _ _).trans (by linarith [(hB 0 t ht a).1, (hB 1 t ht a).1])
        · refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
          have hk : ∀ k, ‖fderiv ℝ (fun a => a + labelFlowVec (ξ 0 t a) (ξ 1 t a)) a
              (EuclideanSpace.single k 1)‖ ≤ 1 + 2 * B := fun k => by
            rw [h.fderiv_X ht]
            refine (norm_add_le _ _).trans (add_le_add (h1 k).le ?_)
            exact (norm_labelFlowVec_le _ _).trans
              (by linarith [((hB 0 t ht a).2 k).1, ((hB 1 t ht a).2 k).1])
          exact (labelFlow_opNorm_le _).trans (by linarith [hk 0, hk 1])
        · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
          have hD : DifferentiableAt ℝ
              (fderiv ℝ fun a => a + labelFlowVec (ξ 0 t a) (ξ 1 t a)) a :=
            ((hXc t ht).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero a
          have hd : ∀ i k, DifferentiableAt ℝ
              (fun y => fderiv ℝ (ξ i t) y (EuclideanSpace.single k 1)) a := fun i k =>
            ((((h.contDiff₀ i t ht).fderiv_right (m := 1) (by norm_num)).clm_apply
              contDiff_const).differentiable one_ne_zero a)
          have hkl : ∀ l k, ‖fderiv ℝ (fderiv ℝ fun a => a + labelFlowVec (ξ 0 t a) (ξ 1 t a)) a
              (EuclideanSpace.single l 1) (EuclideanSpace.single k 1)‖ ≤ 2 * B := fun l k => by
            have e1 := (hD.hasFDerivAt.clm_apply
              (hasFDerivAt_const (EuclideanSpace.single k 1 : Plane) a)).fderiv
            have e2 : (fun y => fderiv ℝ (fun a => a + labelFlowVec (ξ 0 t a) (ξ 1 t a)) y
                (EuclideanSpace.single k 1)) = fun y => (EuclideanSpace.single k 1 : Plane) +
                labelFlowVec (fderiv ℝ (ξ 0 t) y (EuclideanSpace.single k 1))
                  (fderiv ℝ (ξ 1 t) y (EuclideanSpace.single k 1)) :=
              funext fun y => h.fderiv_X ht y _
            have e3 := congrArg (fun M : Plane →L[ℝ] Plane => M (EuclideanSpace.single l 1)) e1
            simp only [ContinuousLinearMap.comp_zero, zero_add,
              ContinuousLinearMap.flip_apply] at e3
            rw [← e3, e2, fderiv_const_add, (hasFDerivAt_vec (hd 0 k) (hd 1 k) _).2]
            exact (norm_labelFlowVec_le _ _).trans
              (by linarith [((hB 0 t ht a).2 k).2 l, ((hB 1 t ht a).2 k).2 l])
          have hl : ∀ l, ‖fderiv ℝ (fderiv ℝ fun a => a + labelFlowVec (ξ 0 t a) (ξ 1 t a)) a
              (EuclideanSpace.single l 1)‖ ≤ 4 * B := fun l =>
            (labelFlow_opNorm_le _).trans (by linarith [hkl l 0, hkl l 1])
          exact (labelFlow_opNorm_le _).trans (by linarith [hl 0, hl 1])
      energy := by
        refine ⟨2 * C, fun t ht => ?_⟩
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hC 0 t ht
        obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hC 1 t ht
        have c1 := integrable_vec a1 b1 a4 b4
        have c2 := integrable_vec a2 b2 a5 b5
        have c3 := integrable_vec a3 b3 a6 b6
        simp only [add_sub_cancel_left]
        exact ⟨c1.1, c2.1, c3.1, c1.2, c2.2, c3.2⟩
      integrable_ϑ := h.integrable_ϑ
      area := fun t ht a => by
        rw [h.fderiv_X ht, h.fderiv_X ht]
        simp only [PiLp.add_apply, labelFlowVec_zero, labelFlowVec_one]
        have := h.area t ht a
        simp
        linarith
      closed := fun t ht a => by
        simp only [hW t ht]
        have := h.closed t ht a
        simpa using this }

end LabelFlowComponents

end TruthMines.BoussinesqPlaneBlowup
