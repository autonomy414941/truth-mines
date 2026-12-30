/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FinitePlaquetteReflection
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MassiveGibbsSteinIBP
import all TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MassiveWardSawtooth
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# Expected massive Hessian covariance

The effective action is differentiated through the genuine affine
symmetries of the link coordinates. In the reflected harmonic box the
full-period translation is essential for expectation invariance, but
does not enter the tangent map. After integrating the true mixed
derivatives, site translation and all four axis reflections give the
midpoint inversion of the relative-displacement kernel.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

omit [∀ μ, NeZero (L μ)] in
private theorem action_translate_of_weight (Γ : NoncompactGaugeConfig L → ℝ)
    (W : NoncompactGaugeConfig L → ℝ)
    (h : massiveGibbsFermionWeight Γ 1 = W)
    (hW : ∀ a A, W (translateRealLinks a A) = W A)
    (a : Site4D L) (θ : NoncompactGaugeConfig L) :
    Γ (translateRealLinks a θ) = Γ θ := by
  have hh := hW a θ
  rw [← h] at hh
  simpa only [massiveGibbsFermionWeight,one_smul,Real.exp_eq_exp,neg_inj] using hh

omit [∀ μ, NeZero (L μ)] in
private theorem action_reflect_of_weight (Γ : NoncompactGaugeConfig L → ℝ)
    (W : NoncompactGaugeConfig L → ℝ)
    (h : massiveGibbsFermionWeight Γ 1 = W)
    (α : Fin 4) (hW : ∀ A, W (fundamentalAxisReflect α 1 A) = W A)
    (θ : NoncompactGaugeConfig L) :
    Γ (fundamentalAxisReflect α 1 θ) = Γ θ := by
  have hh := hW θ
  rw [← h] at hh
  simpa only [massiveGibbsFermionWeight,one_smul,Real.exp_eq_exp,neg_inj] using hh

theorem wilsonEffectiveAction_translate (h0 : 1 < L 0) (κ : ℝ)
    (hκ : |κ| < 1/8) (Nf : ℕ) (a : Site4D L) (θ : NoncompactGaugeConfig L) :
    wilsonEffectiveAction κ Nf (translateRealLinks a θ) = wilsonEffectiveAction κ Nf θ :=
  action_translate_of_weight _ _ (wilsonGibbsFermionWeight_eq κ hκ Nf 1)
    (wilsonFermionWeight_translate h0 _ κ 1 one_ne_zero) a θ

theorem staggeredEffectiveAction_translate (h0 : 1 < L 0)
    (hEven : ∀ μ, 2 ∣ L μ) (m : ℝ) (hm : 0 < m) (Nf : ℕ)
    (a : Site4D L) (θ : NoncompactGaugeConfig L) :
    staggeredEffectiveAction m Nf (translateRealLinks a θ) = staggeredEffectiveAction m Nf θ :=
  action_translate_of_weight _ _ (staggeredGibbsFermionWeight_eq hEven m hm Nf 1)
    (staggeredFermionWeight_translate h0 hEven _ m 1 one_ne_zero) a θ

theorem wilsonEffectiveAction_reflect (hSize : ∀ μ, 1 < L μ) (κ : ℝ)
    (hκ : |κ| < 1/8) (Nf : ℕ) (α : Fin 4) (θ : NoncompactGaugeConfig L) :
    wilsonEffectiveAction κ Nf (fundamentalAxisReflect α 1 θ) = wilsonEffectiveAction κ Nf θ :=
  action_reflect_of_weight _ _ (wilsonGibbsFermionWeight_eq κ hκ Nf 1)
    α (wilsonFermionWeight_fundamentalAxisReflect hSize α _ κ 1 one_pos) θ

theorem staggeredEffectiveAction_reflect (hSize : ∀ μ, 1 < L μ)
    (hEven : ∀ μ, 2 ∣ L μ) (m : ℝ) (hm : 0 < m) (Nf : ℕ)
    (α : Fin 4) (θ : NoncompactGaugeConfig L) :
    staggeredEffectiveAction m Nf (fundamentalAxisReflect α 1 θ) = staggeredEffectiveAction m Nf θ :=
  action_reflect_of_weight _ _ (staggeredGibbsFermionWeight_eq hEven m hm Nf 1)
    α (staggeredFermionWeight_fundamentalAxisReflect hSize hEven α _ m 1 one_pos) θ

private def linkTranslateCLM (a : Site4D L) :
    NoncompactGaugeConfig L →L[ℝ] NoncompactGaugeConfig L :=
  let t : NoncompactGaugeConfig L →ₗ[ℝ] NoncompactGaugeConfig L :=
    { toFun := translateRealLinks a
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  ⟨t, t.continuous_of_finiteDimensional⟩

private def linkReflectCLM (α : Fin 4) :
    NoncompactGaugeConfig L →L[ℝ] NoncompactGaugeConfig L :=
  let t : NoncompactGaugeConfig L →ₗ[ℝ] NoncompactGaugeConfig L :=
    { toFun := axisReflectReal α
      map_add' := fun A B ↦ by
        funext p; by_cases h : p.2=α <;> simp [axisReflectReal,h,Pi.add_apply,add_comm]
      map_smul' := fun c A ↦ by
        funext p; by_cases h : p.2=α <;> simp [axisReflectReal,h,Pi.smul_apply,smul_eq_mul] }
  ⟨t, t.continuous_of_finiteDimensional⟩

private theorem linkTranslateCLM_apply (a : Site4D L) (A : NoncompactGaugeConfig L) :
    linkTranslateCLM a A = translateRealLinks a A := rfl
private theorem linkReflectCLM_apply (α : Fin 4) (A : NoncompactGaugeConfig L) :
    linkReflectCLM α A = axisReflectReal α A := rfl

private theorem linkTranslateCLM_single (a x : Site4D L) (μ : Fin 4) :
    linkTranslateCLM a (singleLinkDirection (x+a,μ)) = singleLinkDirection (x,μ) := by
  funext p
  obtain ⟨y,ν⟩ := p
  simp only [linkTranslateCLM_apply,translateRealLinks,singleLinkDirection,Pi.single_apply,
    Prod.mk.injEq,add_right_cancel_iff]

private def linkReflectSign (α : Fin 4) (p : Link4D L) : ℝ :=
  if p.2 = α then -1 else 1

private theorem linkReflectCLM_single (α : Fin 4) (p : Link4D L) :
    linkReflectCLM α (singleLinkDirection (axisReflectPartner α p)) =
      linkReflectSign α p • singleLinkDirection p := by
  funext q
  have he : axisReflectPartner α p = axisReflectPartner α q ↔ p=q :=
    by
      constructor
      · intro h
        simpa only [axisReflectPartner_involutive] using congrArg (axisReflectPartner α) h
      · intro h
        exact congrArg (axisReflectPartner α) h
  by_cases hqp : p=q
  · subst q
    by_cases h : p.2=α <;> simp [linkReflectCLM_apply,axisReflectReal,h,singleLinkDirection,
      linkReflectSign,Pi.smul_apply,smul_eq_mul]
  · have hne := fun h ↦ hqp (he.mp h)
    by_cases h : q.2=α <;> simp [linkReflectCLM_apply,axisReflectReal,h,singleLinkDirection,
      linkReflectSign,Pi.smul_apply,smul_eq_mul,Ne.symm hne,Ne.symm hqp]

private theorem linkReflect_charge (α : Fin 4) (e₀ : ℝ) (he : e₀ ≠ 0)
    (A : NoncompactGaugeConfig L) :
    e₀ • fundamentalAxisReflect α e₀ A = fundamentalAxisReflect α 1 (e₀ • A) := by
  funext p
  have hL : (L α : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (L α)
  by_cases h : p.2=α
  · simp only [fundamentalAxisReflect,axisReflectReal,h,ite_true,harmonicAngleShift,
      Pi.smul_apply,smul_eq_mul,Pi.add_apply,one_mul]
    field_simp
  · simp [fundamentalAxisReflect,axisReflectReal,h,harmonicAngleShift,Pi.smul_apply,smul_eq_mul]

private theorem fderiv_affine_eq (G H : NoncompactGaugeConfig L → ℝ)
    (T : NoncompactGaugeConfig L →L[ℝ] NoncompactGaugeConfig L)
    (b θ v : NoncompactGaugeConfig L)
    (hG : DifferentiableAt ℝ G (T θ+b))
    (hH : DifferentiableAt ℝ H θ)
    (h : ∀ t, G (T t+b)=H t) :
    fderiv ℝ G (T θ+b) (T v) = fderiv ℝ H θ v := by
  have hh := hG.hasFDerivAt.comp θ (T.hasFDerivAt.add_const b)
  have hh' : HasFDerivAt H ((fderiv ℝ G (T θ+b)).comp T) θ := by
    rw [← show (fun t ↦ G (T t+b))=H from funext h]
    exact hh
  exact congrArg (fun f : NoncompactGaugeConfig L →L[ℝ] ℝ ↦ f v)
    (hh'.unique hH.hasFDerivAt)

private theorem second_affine_eq (Γ : NoncompactGaugeConfig L → ℝ)
    (hΓ : ContDiff ℝ 2 Γ)
    (T : NoncompactGaugeConfig L →L[ℝ] NoncompactGaugeConfig L)
    (b : NoncompactGaugeConfig L) (h : ∀ θ, Γ (T θ+b)=Γ θ)
    (θ v w : NoncompactGaugeConfig L) :
    fderiv ℝ (fun t ↦ fderiv ℝ Γ t (T w)) (T θ+b) (T v) =
      fderiv ℝ (fun t ↦ fderiv ℝ Γ t w) θ v := by
  have hd : ContDiff ℝ 1 (fderiv ℝ Γ) := hΓ.fderiv_right (by norm_num)
  apply fderiv_affine_eq _ _ T b θ v
  · exact (hd.clm_apply (contDiff_const (c := T w))).contDiffAt.differentiableAt (by norm_num)
  · exact (hd.clm_apply (contDiff_const (c := w))).contDiffAt.differentiableAt (by norm_num)
  · intro t
    exact fderiv_affine_eq Γ Γ T b t w (hΓ.differentiable (by norm_num) _)
      (hΓ.differentiable (by norm_num) _) h

private def linkSecond (Γ : NoncompactGaugeConfig L → ℝ)
    (θ : NoncompactGaugeConfig L) (p q : Link4D L) : ℝ :=
  fderiv ℝ (fun t ↦ fderiv ℝ Γ t (singleLinkDirection q)) θ (singleLinkDirection p)

private theorem linkSecond_translate (Γ : NoncompactGaugeConfig L → ℝ)
    (hΓ : ContDiff ℝ 2 Γ) (hT : ∀ a θ, Γ (translateRealLinks a θ)=Γ θ)
    (a x y : Site4D L) (μ ν : Fin 4) (θ : NoncompactGaugeConfig L) :
    linkSecond Γ (translateRealLinks a θ) (x,μ) (y,ν) =
      linkSecond Γ θ (x+a,μ) (y+a,ν) := by
  have hh := second_affine_eq Γ hΓ (linkTranslateCLM a) 0
    (fun t ↦ by simpa only [linkTranslateCLM_apply,add_zero] using hT a t)
    θ (singleLinkDirection (x+a,μ)) (singleLinkDirection (y+a,ν))
  rw [linkTranslateCLM_single,linkTranslateCLM_single] at hh
  simpa only [linkTranslateCLM_apply,add_zero,linkSecond] using hh

private theorem linkSecond_reflect (Γ : NoncompactGaugeConfig L → ℝ)
    (hΓ : ContDiff ℝ 2 Γ)
    (hR : ∀ α θ, Γ (fundamentalAxisReflect α 1 θ)=Γ θ)
    (α : Fin 4) (θ : NoncompactGaugeConfig L) (p q : Link4D L) :
    linkReflectSign α p * linkReflectSign α q *
      linkSecond Γ (fundamentalAxisReflect α 1 θ) p q =
      linkSecond Γ θ (axisReflectPartner α p) (axisReflectPartner α q) := by
  have hh := second_affine_eq Γ hΓ (linkReflectCLM α)
    (harmonicAngleShift α 1 (2*Real.pi)) (fun t ↦ hR α t)
    θ (singleLinkDirection (axisReflectPartner α p))
      (singleLinkDirection (axisReflectPartner α q))
  simp only [hessian_apply_eq Γ hΓ] at hh
  rw [linkReflectCLM_single,linkReflectCLM_single] at hh
  simp only [linkReflectCLM_apply,map_smul,smul_apply,smul_eq_mul] at hh
  simpa only [linkSecond,fundamentalAxisReflect,hessian_apply_eq Γ hΓ,mul_assoc,mul_left_comm] using hh

/-- The normalized law uses exactly the original zero-mode domain and
Wilson Boltzmann density, with the even-flavor convention. -/
abbrev wilsonMassiveLinkProbability (κ : ℝ) (Nf : ℕ) (e₀ ξ : ℝ)
    (he : 0 < e₀) (hξ : 0 < ξ) : ProbabilityMeasure (NoncompactGaugeConfig L) :=
  boltzmannProbabilityMeasure (volume.restrict (zeroModeDomain L e₀))
    (wilsonBoltzmannWeight L (2*Nf) κ e₀ ξ)
    (wilsonBoltzmannWeight_nonneg Nf κ e₀ ξ)
    (wilsonBoltzmannWeight_integrableOn (2*Nf) κ e₀ ξ he hξ)

/-- Same normalized finite-volume law for positive staggered mass. -/
abbrev staggeredMassiveLinkProbability (hEven : ∀ μ, 2 ∣ L μ) (m : ℝ) (hm : 0 < m)
    (Nf : ℕ) (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ) :
    ProbabilityMeasure (NoncompactGaugeConfig L) :=
  boltzmannProbabilityMeasure (volume.restrict (zeroModeDomain L e₀))
    (staggeredBoltzmannWeight L Nf m e₀ ξ)
    (staggeredBoltzmannWeight_nonneg hEven Nf m e₀ ξ hm.le)
    (staggeredBoltzmannWeight_integrableOn Nf m e₀ ξ he hξ)

theorem integral_wilsonMassiveLinkProbability (κ : ℝ) (Nf : ℕ) (e₀ ξ : ℝ)
    (he : 0 < e₀) (hξ : 0 < ξ) (hZ : 0 < wilsonPartitionFunction L (2*Nf) κ e₀ ξ)
    (F : NoncompactGaugeConfig L → ℝ) :
    (∫ A, F A ∂(wilsonMassiveLinkProbability (L:=L) κ Nf e₀ ξ he hξ : Measure _)) =
      wilsonExpectation L (2*Nf) κ e₀ ξ F :=
  integral_boltzmannProbabilityMeasure _ _ _
    ((continuous_freeMaxwellBoltzmannWeight (L:=L) ξ).mul
      (continuous_wilsonFermionWeight (2*Nf) κ e₀)).measurable _ hZ F

theorem integral_staggeredMassiveLinkProbability (hEven : ∀ μ, 2 ∣ L μ)
    (m : ℝ) (hm : 0 < m) (Nf : ℕ) (e₀ ξ : ℝ)
    (he : 0 < e₀) (hξ : 0 < ξ) (hZ : 0 < staggeredPartitionFunction L Nf m e₀ ξ)
    (F : NoncompactGaugeConfig L → ℝ) :
    (∫ A, F A ∂(staggeredMassiveLinkProbability hEven m hm Nf e₀ ξ he hξ : Measure _)) =
      staggeredExpectation L Nf m e₀ ξ F :=
  integral_boltzmannProbabilityMeasure _ _ _
    ((continuous_freeMaxwellBoltzmannWeight (L:=L) ξ).mul
      (continuous_staggeredFermionWeight Nf m e₀)).measurable _ hZ F

private theorem linkSecond_polarize (Γ : NoncompactGaugeConfig L → ℝ)
    (hΓ : ContDiff ℝ 2 Γ) (e₀ : ℝ) (p q : Link4D L) (A : NoncompactGaugeConfig L) :
    linkSecond Γ (e₀ • A) p q =
      (1/2:ℝ) * (massiveFermionSecond Γ e₀ (singleLinkDirection p+singleLinkDirection q) A -
        massiveFermionSecond Γ e₀ (singleLinkDirection p) A -
        massiveFermionSecond Γ e₀ (singleLinkDirection q) A) := by
  simp only [linkSecond,massiveFermionSecond,hessian_apply_eq Γ hΓ]
  simp only [map_add,add_apply]
  have hh := ((hΓ.contDiffAt (x:=e₀ • A)).isSymmSndFDerivAt (by simp))
    (singleLinkDirection p) (singleLinkDirection q)
  rw [hh]
  ring

private theorem linkSecond_test (Γ : NoncompactGaugeConfig L → ℝ)
    (hΓ : ContDiff ℝ 2 Γ) (e₀ : ℝ)
    (ht : ∀ v, Continuous (massiveFermionSecond Γ e₀ v) ∧
      GibbsTestGrowth (massiveFermionSecond Γ e₀ v)) (p q : Link4D L) :
    Continuous (fun A ↦ linkSecond Γ (e₀ • A) p q) ∧
      GibbsTestGrowth (fun A ↦ linkSecond Γ (e₀ • A) p q) := by
  have h := funext (linkSecond_polarize Γ hΓ e₀ p q)
  rw [h]
  refine ⟨continuous_const.mul (((ht _).1.sub (ht _).1).sub (ht _).1),?_⟩
  have hsub {f g : NoncompactGaugeConfig L → ℝ}
      (hf : GibbsTestGrowth f) (hg : GibbsTestGrowth g) :
      GibbsTestGrowth (fun A ↦ f A-g A) := by
    simpa only [sub_eq_add_neg,neg_one_mul] using gibbsGrowth_add hf (gibbsGrowth_scale hg (-1))
  exact gibbsGrowth_scale (hsub (hsub (ht _).2 (ht _).2) (ht _).2) (1/2)

private theorem wilsonLinkSecond_integrable (κ : ℝ) (hκ : |κ| < 1/8)
    (Nf : ℕ) (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (hZ : 0 < wilsonPartitionFunction L (2*Nf) κ e₀ ξ) (p q : Link4D L) :
    Integrable (fun A ↦ linkSecond (wilsonEffectiveAction κ Nf) (e₀ • A) p q)
      (wilsonMassiveLinkProbability (L:=L) κ Nf e₀ ξ he hξ : Measure _) := by
  obtain ⟨hc,hg⟩ := linkSecond_test (wilsonEffectiveAction κ Nf)
    (wilsonEffectiveAction_contDiff κ hκ Nf) e₀
    (fun v ↦ (wilsonGibbs_score_test_growth κ hκ Nf e₀ ξ v).2.2) p q
  exact normalizedBoltzmann_integrable_of_mul _ _ _
    ((continuous_freeMaxwellBoltzmannWeight (L:=L) ξ).mul
      (continuous_wilsonFermionWeight (2*Nf) κ e₀)).measurable _ hZ _
    (wilsonGibbs_integrable_test κ hκ Nf e₀ ξ he hξ _ hc hg)

private theorem staggeredLinkSecond_integrable (hEven : ∀ μ, 2 ∣ L μ)
    (m : ℝ) (hm : 0 < m) (Nf : ℕ) (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (hZ : 0 < staggeredPartitionFunction L Nf m e₀ ξ) (p q : Link4D L) :
    Integrable (fun A ↦ linkSecond (staggeredEffectiveAction m Nf) (e₀ • A) p q)
      (staggeredMassiveLinkProbability hEven m hm Nf e₀ ξ he hξ : Measure _) := by
  obtain ⟨hc,hg⟩ := linkSecond_test (staggeredEffectiveAction m Nf)
    (staggeredEffectiveAction_contDiff hEven m hm Nf) e₀
    (fun v ↦ (staggeredGibbs_score_test_growth hEven m hm Nf e₀ ξ v).2.2) p q
  exact normalizedBoltzmann_integrable_of_mul _ _ _
    ((continuous_freeMaxwellBoltzmannWeight (L:=L) ξ).mul
      (continuous_staggeredFermionWeight Nf m e₀)).measurable _ hZ _
    (staggeredGibbs_integrable_test hEven m hm Nf e₀ ξ he hξ _ hc hg)

theorem wilsonLinkHessian_integrable (κ : ℝ) (hκ : |κ| < 1/8)
    (Nf : ℕ) (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (hZ : 0 < wilsonPartitionFunction L (2*Nf) κ e₀ ξ) (p q : Link4D L) :
    Integrable (fun A ↦ wilsonLinkHessian κ Nf (e₀ • A) p q)
      (wilsonMassiveLinkProbability (L:=L) κ Nf e₀ ξ he hξ : Measure _) :=
  wilsonLinkSecond_integrable κ hκ Nf e₀ ξ he hξ hZ p q

theorem staggeredLinkHessian_integrable (hEven : ∀ μ, 2 ∣ L μ)
    (m : ℝ) (hm : 0 < m) (Nf : ℕ) (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (hZ : 0 < staggeredPartitionFunction L Nf m e₀ ξ) (p q : Link4D L) :
    Integrable (fun A ↦ staggeredLinkHessian m Nf (e₀ • A) p q)
      (staggeredMassiveLinkProbability hEven m hm Nf e₀ ξ he hξ : Measure _) :=
  staggeredLinkSecond_integrable hEven m hm Nf e₀ ξ he hξ hZ p q

private theorem averagedLinkKernel_integrable (H : NoncompactGaugeConfig L → Link4D L → Link4D L → ℝ)
    (μ₀ : Measure (NoncompactGaugeConfig L)) (hI : ∀ p q, Integrable (fun A ↦ H A p q) μ₀)
    (μ ν : Fin 4) (z : Site4D L) :
    Integrable (fun A ↦ averagedLinkKernel (H A) μ ν z) μ₀ := by
  unfold averagedLinkKernel
  simp only [div_eq_mul_inv]
  exact (integrable_finsetSum _ (fun x _ ↦ hI (x,μ) (x+z,ν))).mul_const _

theorem wilsonAveragedLinkHessian_integrable (κ : ℝ) (hκ : |κ| < 1/8)
    (Nf : ℕ) (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (hZ : 0 < wilsonPartitionFunction L (2*Nf) κ e₀ ξ) (μ ν : Fin 4) (z : Site4D L) :
    Integrable (fun A ↦ averagedLinkKernel (wilsonLinkHessian κ Nf (e₀ • A)) μ ν z)
      (wilsonMassiveLinkProbability (L:=L) κ Nf e₀ ξ he hξ : Measure _) :=
  averagedLinkKernel_integrable _ _ (wilsonLinkHessian_integrable κ hκ Nf e₀ ξ he hξ hZ) μ ν z

theorem staggeredAveragedLinkHessian_integrable (hEven : ∀ μ, 2 ∣ L μ)
    (m : ℝ) (hm : 0 < m) (Nf : ℕ) (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (hZ : 0 < staggeredPartitionFunction L Nf m e₀ ξ) (μ ν : Fin 4) (z : Site4D L) :
    Integrable (fun A ↦ averagedLinkKernel (staggeredLinkHessian m Nf (e₀ • A)) μ ν z)
      (staggeredMassiveLinkProbability hEven m hm Nf e₀ ξ he hξ : Measure _) :=
  averagedLinkKernel_integrable _ _ (staggeredLinkHessian_integrable hEven m hm Nf e₀ ξ he hξ hZ) μ ν z

/-- Expected kernel, using the frozen original Wilson expectation. -/
def wilsonExpectedHessianKernel (κ : ℝ) (Nf : ℕ) (e₀ ξ : ℝ)
    (μ ν : Fin 4) (z : Site4D L) : ℝ :=
  wilsonExpectation L (2*Nf) κ e₀ ξ
    (fun A ↦ averagedLinkKernel (wilsonLinkHessian κ Nf (e₀ • A)) μ ν z)

/-- Expected kernel, using the frozen original staggered expectation. -/
def staggeredExpectedHessianKernel (m : ℝ) (Nf : ℕ) (e₀ ξ : ℝ)
    (μ ν : Fin 4) (z : Site4D L) : ℝ :=
  staggeredExpectation L Nf m e₀ ξ
    (fun A ↦ averagedLinkKernel (staggeredLinkHessian m Nf (e₀ • A)) μ ν z)

theorem wilsonExpectedHessianKernel_eq_integral (κ : ℝ) (Nf : ℕ) (e₀ ξ : ℝ)
    (he : 0 < e₀) (hξ : 0 < ξ) (hZ : 0 < wilsonPartitionFunction L (2*Nf) κ e₀ ξ)
    (μ ν : Fin 4) (z : Site4D L) :
    wilsonExpectedHessianKernel κ Nf e₀ ξ μ ν z =
      ∫ A, averagedLinkKernel (wilsonLinkHessian κ Nf (e₀ • A)) μ ν z
        ∂(wilsonMassiveLinkProbability (L:=L) κ Nf e₀ ξ he hξ : Measure _) :=
  (integral_wilsonMassiveLinkProbability (L:=L) κ Nf e₀ ξ he hξ hZ _).symm

theorem staggeredExpectedHessianKernel_eq_integral (hEven : ∀ μ, 2 ∣ L μ)
    (m : ℝ) (hm : 0 < m) (Nf : ℕ) (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (hZ : 0 < staggeredPartitionFunction L Nf m e₀ ξ) (μ ν : Fin 4) (z : Site4D L) :
    staggeredExpectedHessianKernel m Nf e₀ ξ μ ν z =
      ∫ A, averagedLinkKernel (staggeredLinkHessian m Nf (e₀ • A)) μ ν z
        ∂(staggeredMassiveLinkProbability hEven m hm Nf e₀ ξ he hξ : Measure _) :=
  (integral_staggeredMassiveLinkProbability hEven m hm Nf e₀ ξ he hξ hZ _).symm

private def integratedLinkSecond (Γ : NoncompactGaugeConfig L → ℝ) (e₀ : ℝ)
    (P : Measure (NoncompactGaugeConfig L)) (p q : Link4D L) : ℝ :=
  ∫ A, linkSecond Γ (e₀ • A) p q ∂P

private def integratedLinkKernel (Γ : NoncompactGaugeConfig L → ℝ) (e₀ : ℝ)
    (P : Measure (NoncompactGaugeConfig L)) (μ ν : Fin 4) (z : Site4D L) : ℝ :=
  ∫ A, averagedLinkKernel (linkSecond Γ (e₀ • A)) μ ν z ∂P

private theorem integratedLinkSecond_translate (Γ : NoncompactGaugeConfig L → ℝ)
    (hΓ : ContDiff ℝ 2 Γ) (hT : ∀ a θ, Γ (translateRealLinks a θ)=Γ θ)
    (e₀ : ℝ) (P : Measure (NoncompactGaugeConfig L))
    (hPT : ∀ a (F : NoncompactGaugeConfig L → ℝ),
      (∫ A, F (translateRealLinks a A) ∂P)=∫ A, F A ∂P)
    (a x y : Site4D L) (μ ν : Fin 4) :
    integratedLinkSecond Γ e₀ P (x+a,μ) (y+a,ν) =
      integratedLinkSecond Γ e₀ P (x,μ) (y,ν) := by
  unfold integratedLinkSecond
  calc
    _ = ∫ A, linkSecond Γ (e₀ • translateRealLinks a A) (x,μ) (y,ν) ∂P := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun A ↦
        (linkSecond_translate Γ hΓ hT a x y μ ν (e₀ • A)).symm)
    _ = _ := hPT a (fun A ↦ linkSecond Γ (e₀ • A) (x,μ) (y,ν))

private theorem integratedLinkSecond_reflect (Γ : NoncompactGaugeConfig L → ℝ)
    (hΓ : ContDiff ℝ 2 Γ)
    (hR : ∀ α θ, Γ (fundamentalAxisReflect α 1 θ)=Γ θ)
    (e₀ : ℝ) (he : e₀ ≠ 0) (P : Measure (NoncompactGaugeConfig L))
    (hPR : ∀ α (F : NoncompactGaugeConfig L → ℝ),
      (∫ A, F (fundamentalAxisReflect α e₀ A) ∂P)=∫ A, F A ∂P)
    (α : Fin 4) (p q : Link4D L) :
    integratedLinkSecond Γ e₀ P (axisReflectPartner α p) (axisReflectPartner α q) =
      linkReflectSign α p * linkReflectSign α q * integratedLinkSecond Γ e₀ P p q := by
  unfold integratedLinkSecond
  calc
    _ = ∫ A, linkReflectSign α p * linkReflectSign α q *
          linkSecond Γ (e₀ • fundamentalAxisReflect α e₀ A) p q ∂P := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall (fun A ↦ ?_)
      simpa only [linkReflect_charge α e₀ he] using
        (linkSecond_reflect Γ hΓ hR α (e₀ • A) p q).symm
    _ = _ := by rw [integral_const_mul,hPR α (fun A ↦ linkSecond Γ (e₀ • A) p q)]

private theorem integratedLinkKernel_eq_entry (Γ : NoncompactGaugeConfig L → ℝ) (e₀ : ℝ)
    (P : Measure (NoncompactGaugeConfig L))
    (hI : ∀ p q, Integrable (fun A ↦ linkSecond Γ (e₀ • A) p q) P)
    (hE : ∀ (a x y : Site4D L) (μ ν : Fin 4),
      integratedLinkSecond Γ e₀ P (x+a,μ) (y+a,ν) =
        integratedLinkSecond Γ e₀ P (x,μ) (y,ν))
    (x : Site4D L) (μ ν : Fin 4) (z : Site4D L) :
    integratedLinkKernel Γ e₀ P μ ν z = integratedLinkSecond Γ e₀ P (x,μ) (x+z,ν) := by
  have hx (y : Site4D L) :
      integratedLinkSecond Γ e₀ P (y,μ) (y+z,ν) =
        integratedLinkSecond Γ e₀ P (0,μ) (z,ν) := by
    simpa only [zero_add,add_comm z y] using hE y 0 z μ ν
  rw [hx x]
  unfold integratedLinkKernel averagedLinkKernel
  simp only [div_eq_mul_inv]
  rw [integral_mul_const,integral_finsetSum _ (fun y _ ↦ hI (y,μ) (y+z,ν))]
  change (∑ y : Site4D L, integratedLinkSecond Γ e₀ P (y,μ) (y+z,ν)) *
    (Fintype.card (Site4D L):ℝ)⁻¹ = _
  rw [show (∑ y : Site4D L, integratedLinkSecond Γ e₀ P (y,μ) (y+z,ν)) =
    ∑ _y : Site4D L, integratedLinkSecond Γ e₀ P (0,μ) (z,ν) from sum_congr rfl (fun y _ ↦ hx y)]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  have hV : (Fintype.card (Site4D L):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

omit [∀ μ, NeZero (L μ)] in
private theorem reflectPartner_coord (α i : Fin 4) (p : Link4D L) :
    (axisReflectPartner α p).1 i =
      if i=α then 1 - p.1 i - (if p.2=α then 1 else 0) else p.1 i := by
  rcases p with ⟨x,μ⟩
  by_cases hi : i=α
  · subst i
    by_cases h : μ=α <;> simp [axisReflectPartner,axisReflectSite,unshiftSite,h]
  · by_cases h : μ=α <;> simp [axisReflectPartner,axisReflectSite,unshiftSite,h,hi]

private def invertLinkPartner (p : Link4D L) : Link4D L :=
  axisReflectPartner 3 (axisReflectPartner 2 (axisReflectPartner 1 (axisReflectPartner 0 p)))

omit [∀ μ, NeZero (L μ)] in
private theorem invertLinkPartner_eq (x : Site4D L) (μ : Fin 4) :
    invertLinkPartner (x,μ) = ((fun i ↦ (1 : ZMod (L i))) - x - shiftSite 0 μ, μ) := by
  apply Prod.ext
  · funext i
    simp only [invertLinkPartner,reflectPartner_coord,axisReflectPartner_snd,Pi.sub_apply]
    fin_cases i <;> fin_cases μ <;> simp [shiftSite]
  · simp only [invertLinkPartner,axisReflectPartner_snd]

omit [∀ μ, NeZero (L μ)] in
private theorem integratedLinkSecond_invert (Γ : NoncompactGaugeConfig L → ℝ) (e₀ : ℝ)
    (P : Measure (NoncompactGaugeConfig L))
    (hE : ∀ α p q, integratedLinkSecond Γ e₀ P (axisReflectPartner α p) (axisReflectPartner α q) =
      linkReflectSign α p * linkReflectSign α q * integratedLinkSecond Γ e₀ P p q)
    (p q : Link4D L) :
    integratedLinkSecond Γ e₀ P (invertLinkPartner p) (invertLinkPartner q) =
      integratedLinkSecond Γ e₀ P p q := by
  rcases p with ⟨x,μ⟩
  rcases q with ⟨y,ν⟩
  simp only [invertLinkPartner,hE,linkReflectSign,axisReflectPartner_snd]
  fin_cases μ <;> fin_cases ν <;> norm_num

private theorem integratedLinkKernel_midpoint (Γ : NoncompactGaugeConfig L → ℝ) (e₀ : ℝ)
    (P : Measure (NoncompactGaugeConfig L))
    (hK : ∀ x μ ν z, integratedLinkKernel Γ e₀ P μ ν z =
      integratedLinkSecond Γ e₀ P (x,μ) (x+z,ν))
    (hE : ∀ p q, integratedLinkSecond Γ e₀ P (invertLinkPartner p) (invertLinkPartner q) =
      integratedLinkSecond Γ e₀ P p q)
    (μ ν : Fin 4) (z : Site4D L) :
    integratedLinkKernel Γ e₀ P μ ν (-z+shiftSite 0 μ-shiftSite 0 ν) =
      integratedLinkKernel Γ e₀ P μ ν z := by
  let o : Site4D L := fun _ ↦ 1
  let x := o-shiftSite 0 μ
  have hbase : x+(-z+shiftSite 0 μ-shiftSite 0 ν)=o-z-shiftSite 0 ν := by
    dsimp [x]; abel
  rw [hK x,hK 0,zero_add,hbase,← hE (0,μ) (z,ν)]
  rw [invertLinkPartner_eq,invertLinkPartner_eq]
  simp [o,x]

private theorem second_eq_link_sum (Γ : NoncompactGaugeConfig L → ℝ)
    (hΓ : ContDiff ℝ 2 Γ) (e₀ : ℝ) (v A : NoncompactGaugeConfig L) :
    massiveFermionSecond Γ e₀ v A =
      ∑ p : Link4D L, ∑ q : Link4D L, v p * v q * linkSecond Γ (e₀ • A) p q := by
  let B := fderiv ℝ (fderiv ℝ Γ) (e₀ • A)
  have hB (p q : Link4D L) :
      B (singleLinkDirection p) (singleLinkDirection q) = linkSecond Γ (e₀ • A) p q :=
    (hessian_apply_eq Γ hΓ _ _ _).symm
  rw [massiveFermionSecond,hessian_apply_eq Γ hΓ]
  change B v v = _
  calc
    _ = B (∑ p, v p • singleLinkDirection p) (∑ q, v q • singleLinkDirection q) := by
      rw [singleLinkDirection_sum]
    _ = _ := by
      simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,
        smul_eq_mul,Finset.mul_sum,hB]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      have hh := ((hΓ.contDiffAt (x:=e₀ • A)).isSymmSndFDerivAt (by simp))
        (singleLinkDirection q) (singleLinkDirection p)
      rw [← hB q p,← hB p q]
      simpa only [mul_assoc] using congrArg (fun t : ℝ ↦ v p*v q*t) hh

private theorem integratedLinkSecond_quadratic (Γ : NoncompactGaugeConfig L → ℝ)
    (hΓ : ContDiff ℝ 2 Γ) (e₀ : ℝ) (P : Measure (NoncompactGaugeConfig L))
    (hI : ∀ p q, Integrable (fun A ↦ linkSecond Γ (e₀ • A) p q) P)
    (hK : ∀ x μ ν z, integratedLinkKernel Γ e₀ P μ ν z =
      integratedLinkSecond Γ e₀ P (x,μ) (x+z,ν))
    (v : NoncompactGaugeConfig L) :
    (∫ A, massiveFermionSecond Γ e₀ v A ∂P) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ z : Site4D L,
        integratedLinkKernel Γ e₀ P μ ν z * ∑ x : Site4D L, v (x,μ)*v (x+z,ν) := by
  have hsum : (∫ A, massiveFermionSecond Γ e₀ v A ∂P) =
      ∑ p : Link4D L, ∑ q : Link4D L, v p*v q*integratedLinkSecond Γ e₀ P p q := by
    simp_rw [second_eq_link_sum Γ hΓ e₀ v]
    rw [integral_finsetSum _ (fun p _ ↦
      integrable_finsetSum _ (fun q _ ↦ (hI p q).const_mul (v p*v q)))]
    apply sum_congr rfl
    intro p _
    rw [integral_finsetSum _ (fun q _ ↦ (hI p q).const_mul (v p*v q))]
    simp_rw [integral_const_mul,integratedLinkSecond]
  rw [hsum]
  -- Reindex the second site by its displacement from the first site.
  simp only [Fintype.sum_prod_type]
  have hshift (x : Site4D L) (μ : Fin 4) :
      (∑ y : Site4D L, ∑ ν : Fin 4,
        v (x,μ)*v (y,ν)*integratedLinkSecond Γ e₀ P (x,μ) (y,ν)) =
      ∑ z : Site4D L, ∑ ν : Fin 4,
        v (x,μ)*v (x+z,ν)*integratedLinkKernel Γ e₀ P μ ν z := by
    rw [← Equiv.sum_comp (Equiv.addLeft x) (fun y : Site4D L ↦ ∑ ν : Fin 4,
      v (x,μ)*v (y,ν)*integratedLinkSecond Γ e₀ P (x,μ) (y,ν))]
    simp only [Equiv.coe_addLeft,← hK]
  simp_rw [hshift]
  -- All sums are finite, so only rearrangement and distributivity remain.
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro μ _
  let f (x z : Site4D L) (ν : Fin 4) :=
    v (x,μ)*v (x+z,ν)*integratedLinkKernel Γ e₀ P μ ν z
  calc
    (∑ x, ∑ z, ∑ ν, f x z ν) = ∑ z, ∑ x, ∑ ν, f x z ν := Finset.sum_comm
    _ = ∑ z, ∑ ν, ∑ x, f x z ν := sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
    _ = ∑ ν, ∑ z, ∑ x, f x z ν := Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro ν _
      apply sum_congr rfl
      intro z _
      apply sum_congr rfl
      intro x _
      unfold f
      ring

private theorem wilsonLinkProbability_translate (h0 : 1 < L 0) (κ : ℝ) (Nf : ℕ)
    (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (hZ : 0 < wilsonPartitionFunction L (2*Nf) κ e₀ ξ)
    (a : Site4D L) (F : NoncompactGaugeConfig L → ℝ) :
    (∫ A, F (translateRealLinks a A) ∂(wilsonMassiveLinkProbability (L:=L) κ Nf e₀ ξ he hξ : Measure _)) =
      ∫ A, F A ∂(wilsonMassiveLinkProbability (L:=L) κ Nf e₀ ξ he hξ : Measure _) := by
  simp_rw [integral_wilsonMassiveLinkProbability (L:=L) κ Nf e₀ ξ he hξ hZ,← wilsonWeightedExpectation_eq]
  exact fermionWeightedExpectation_translate e₀ ξ _ (wilsonFermionWeight_translate h0 _ κ e₀ he.ne') a F

private theorem staggeredLinkProbability_translate (h0 : 1 < L 0)
    (hEven : ∀ μ, 2 ∣ L μ) (m : ℝ) (hm : 0 < m) (Nf : ℕ)
    (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (hZ : 0 < staggeredPartitionFunction L Nf m e₀ ξ)
    (a : Site4D L) (F : NoncompactGaugeConfig L → ℝ) :
    (∫ A, F (translateRealLinks a A) ∂(staggeredMassiveLinkProbability hEven m hm Nf e₀ ξ he hξ : Measure _)) =
      ∫ A, F A ∂(staggeredMassiveLinkProbability hEven m hm Nf e₀ ξ he hξ : Measure _) := by
  simp_rw [integral_staggeredMassiveLinkProbability hEven m hm Nf e₀ ξ he hξ hZ,
    ← staggeredWeightedExpectation_eq]
  exact fermionWeightedExpectation_translate e₀ ξ _
    (staggeredFermionWeight_translate h0 hEven _ m e₀ he.ne') a F

private theorem wilsonLinkProbability_reflect (hSize : ∀ μ, 1 < L μ)
    (κ : ℝ) (Nf : ℕ) (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (hZ : 0 < wilsonPartitionFunction L (2*Nf) κ e₀ ξ)
    (α : Fin 4) (F : NoncompactGaugeConfig L → ℝ) :
    (∫ A, F (fundamentalAxisReflect α e₀ A) ∂(wilsonMassiveLinkProbability (L:=L) κ Nf e₀ ξ he hξ : Measure _)) =
      ∫ A, F A ∂(wilsonMassiveLinkProbability (L:=L) κ Nf e₀ ξ he hξ : Measure _) := by
  simp_rw [integral_wilsonMassiveLinkProbability (L:=L) κ Nf e₀ ξ he hξ hZ,← wilsonWeightedExpectation_eq]
  exact fermionWeightedExpectation_fundamentalAxisReflect α e₀ ξ _
    (wilsonFermionWeight_fundamentalAxisReflect hSize α _ κ e₀ he) F

private theorem staggeredLinkProbability_reflect (hSize : ∀ μ, 1 < L μ)
    (hEven : ∀ μ, 2 ∣ L μ) (m : ℝ) (hm : 0 < m) (Nf : ℕ)
    (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (hZ : 0 < staggeredPartitionFunction L Nf m e₀ ξ)
    (α : Fin 4) (F : NoncompactGaugeConfig L → ℝ) :
    (∫ A, F (fundamentalAxisReflect α e₀ A)
        ∂(staggeredMassiveLinkProbability hEven m hm Nf e₀ ξ he hξ : Measure _)) =
      ∫ A, F A ∂(staggeredMassiveLinkProbability hEven m hm Nf e₀ ξ he hξ : Measure _) := by
  simp_rw [integral_staggeredMassiveLinkProbability hEven m hm Nf e₀ ξ he hξ hZ,
    ← staggeredWeightedExpectation_eq]
  exact fermionWeightedExpectation_fundamentalAxisReflect α e₀ ξ _
    (staggeredFermionWeight_fundamentalAxisReflect hSize hEven α _ m e₀ he) F

private theorem wilsonIntegratedKernel_eq_entry (h0 : 1 < L 0)
    (κ : ℝ) (hκ : |κ| < 1/8) (Nf : ℕ) (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (hZ : 0 < wilsonPartitionFunction L (2*Nf) κ e₀ ξ)
    (x : Site4D L) (μ ν : Fin 4) (z : Site4D L) :
    let P : Measure (NoncompactGaugeConfig L) := wilsonMassiveLinkProbability (L:=L) κ Nf e₀ ξ he hξ
    integratedLinkKernel (wilsonEffectiveAction κ Nf) e₀ P μ ν z =
      integratedLinkSecond (wilsonEffectiveAction κ Nf) e₀ P (x,μ) (x+z,ν) :=
  integratedLinkKernel_eq_entry _ _ _ (wilsonLinkSecond_integrable κ hκ Nf e₀ ξ he hξ hZ)
    (integratedLinkSecond_translate _ (wilsonEffectiveAction_contDiff κ hκ Nf)
      (wilsonEffectiveAction_translate h0 κ hκ Nf) _ _
      (wilsonLinkProbability_translate h0 κ Nf e₀ ξ he hξ hZ)) x μ ν z

private theorem staggeredIntegratedKernel_eq_entry (h0 : 1 < L 0)
    (hEven : ∀ μ, 2 ∣ L μ) (m : ℝ) (hm : 0 < m) (Nf : ℕ)
    (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (hZ : 0 < staggeredPartitionFunction L Nf m e₀ ξ)
    (x : Site4D L) (μ ν : Fin 4) (z : Site4D L) :
    let P : Measure (NoncompactGaugeConfig L) := staggeredMassiveLinkProbability hEven m hm Nf e₀ ξ he hξ
    integratedLinkKernel (staggeredEffectiveAction m Nf) e₀ P μ ν z =
      integratedLinkSecond (staggeredEffectiveAction m Nf) e₀ P (x,μ) (x+z,ν) :=
  integratedLinkKernel_eq_entry _ _ _ (staggeredLinkSecond_integrable hEven m hm Nf e₀ ξ he hξ hZ)
    (integratedLinkSecond_translate _ (staggeredEffectiveAction_contDiff hEven m hm Nf)
      (staggeredEffectiveAction_translate h0 hEven m hm Nf) _ _
      (staggeredLinkProbability_translate h0 hEven m hm Nf e₀ ξ he hξ hZ)) x μ ν z

theorem wilsonExpectedHessianKernel_eq_entry (h0 : 1 < L 0)
    (κ : ℝ) (hκ : |κ| < 1/8) (Nf : ℕ) (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (hZ : 0 < wilsonPartitionFunction L (2*Nf) κ e₀ ξ)
    (x : Site4D L) (μ ν : Fin 4) (z : Site4D L) :
    wilsonExpectedHessianKernel κ Nf e₀ ξ μ ν z =
      wilsonExpectation L (2*Nf) κ e₀ ξ (fun A ↦ wilsonLinkHessian κ Nf (e₀ • A) (x,μ) (x+z,ν)) := by
  rw [wilsonExpectedHessianKernel_eq_integral κ Nf e₀ ξ he hξ hZ,
    ← integral_wilsonMassiveLinkProbability (L:=L) κ Nf e₀ ξ he hξ hZ]
  exact wilsonIntegratedKernel_eq_entry h0 κ hκ Nf e₀ ξ he hξ hZ x μ ν z

theorem staggeredExpectedHessianKernel_eq_entry (h0 : 1 < L 0)
    (hEven : ∀ μ, 2 ∣ L μ) (m : ℝ) (hm : 0 < m) (Nf : ℕ)
    (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (hZ : 0 < staggeredPartitionFunction L Nf m e₀ ξ)
    (x : Site4D L) (μ ν : Fin 4) (z : Site4D L) :
    staggeredExpectedHessianKernel m Nf e₀ ξ μ ν z =
      staggeredExpectation L Nf m e₀ ξ (fun A ↦ staggeredLinkHessian m Nf (e₀ • A) (x,μ) (x+z,ν)) := by
  rw [staggeredExpectedHessianKernel_eq_integral hEven m hm Nf e₀ ξ he hξ hZ,
    ← integral_staggeredMassiveLinkProbability hEven m hm Nf e₀ ξ he hξ hZ]
  exact staggeredIntegratedKernel_eq_entry h0 hEven m hm Nf e₀ ξ he hξ hZ x μ ν z

/-- Native midpoint inversion: a displacement between link bases is
inverted around the two oriented link midpoints, not around their bases. -/
theorem wilsonExpectedHessianKernel_midpoint (hSize : ∀ μ, 1 < L μ)
    (κ : ℝ) (hκ : |κ| < 1/8) (Nf : ℕ) (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (hZ : 0 < wilsonPartitionFunction L (2*Nf) κ e₀ ξ)
    (μ ν : Fin 4) (z : Site4D L) :
    wilsonExpectedHessianKernel κ Nf e₀ ξ μ ν (-z+shiftSite 0 μ-shiftSite 0 ν) =
      wilsonExpectedHessianKernel κ Nf e₀ ξ μ ν z := by
  simp_rw [wilsonExpectedHessianKernel_eq_integral κ Nf e₀ ξ he hξ hZ]
  exact integratedLinkKernel_midpoint _ _ _
    (wilsonIntegratedKernel_eq_entry (hSize 0) κ hκ Nf e₀ ξ he hξ hZ)
    (integratedLinkSecond_invert _ _ _
      (integratedLinkSecond_reflect _ (wilsonEffectiveAction_contDiff κ hκ Nf)
        (wilsonEffectiveAction_reflect hSize κ hκ Nf) _ he.ne' _
        (wilsonLinkProbability_reflect hSize κ Nf e₀ ξ he hξ hZ))) μ ν z

theorem staggeredExpectedHessianKernel_midpoint (hSize : ∀ μ, 1 < L μ)
    (hEven : ∀ μ, 2 ∣ L μ) (m : ℝ) (hm : 0 < m) (Nf : ℕ)
    (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (hZ : 0 < staggeredPartitionFunction L Nf m e₀ ξ)
    (μ ν : Fin 4) (z : Site4D L) :
    staggeredExpectedHessianKernel m Nf e₀ ξ μ ν (-z+shiftSite 0 μ-shiftSite 0 ν) =
      staggeredExpectedHessianKernel m Nf e₀ ξ μ ν z := by
  simp_rw [staggeredExpectedHessianKernel_eq_integral hEven m hm Nf e₀ ξ he hξ hZ]
  exact integratedLinkKernel_midpoint _ _ _
    (staggeredIntegratedKernel_eq_entry (hSize 0) hEven m hm Nf e₀ ξ he hξ hZ)
    (integratedLinkSecond_invert _ _ _
      (integratedLinkSecond_reflect _ (staggeredEffectiveAction_contDiff hEven m hm Nf)
        (staggeredEffectiveAction_reflect hSize hEven m hm Nf) _ he.ne' _
        (staggeredLinkProbability_reflect hSize hEven m hm Nf e₀ ξ he hξ hZ))) μ ν z

/-- The genuine expected same-direction second derivative is the
translation-averaged lattice kernel quadratic, with no sign averaging
or translation-invariant replacement of the underlying measure. -/
theorem wilsonExpectedHessianKernel_quadratic (h0 : 1 < L 0)
    (κ : ℝ) (hκ : |κ| < 1/8) (Nf : ℕ) (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (hZ : 0 < wilsonPartitionFunction L (2*Nf) κ e₀ ξ)
    (v : NoncompactGaugeConfig L) :
    wilsonExpectation L (2*Nf) κ e₀ ξ (massiveFermionSecond (wilsonEffectiveAction κ Nf) e₀ v) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ z : Site4D L,
        wilsonExpectedHessianKernel κ Nf e₀ ξ μ ν z * ∑ x : Site4D L, v (x,μ)*v (x+z,ν) := by
  rw [← integral_wilsonMassiveLinkProbability (L:=L) κ Nf e₀ ξ he hξ hZ]
  simp_rw [wilsonExpectedHessianKernel_eq_integral κ Nf e₀ ξ he hξ hZ]
  exact integratedLinkSecond_quadratic _ (wilsonEffectiveAction_contDiff κ hκ Nf) _ _
    (wilsonLinkSecond_integrable κ hκ Nf e₀ ξ he hξ hZ)
    (wilsonIntegratedKernel_eq_entry h0 κ hκ Nf e₀ ξ he hξ hZ) v

theorem staggeredExpectedHessianKernel_quadratic (h0 : 1 < L 0)
    (hEven : ∀ μ, 2 ∣ L μ) (m : ℝ) (hm : 0 < m) (Nf : ℕ)
    (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (hZ : 0 < staggeredPartitionFunction L Nf m e₀ ξ)
    (v : NoncompactGaugeConfig L) :
    staggeredExpectation L Nf m e₀ ξ (massiveFermionSecond (staggeredEffectiveAction m Nf) e₀ v) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ z : Site4D L,
        staggeredExpectedHessianKernel m Nf e₀ ξ μ ν z * ∑ x : Site4D L, v (x,μ)*v (x+z,ν) := by
  rw [← integral_staggeredMassiveLinkProbability hEven m hm Nf e₀ ξ he hξ hZ]
  simp_rw [staggeredExpectedHessianKernel_eq_integral hEven m hm Nf e₀ ξ he hξ hZ]
  exact integratedLinkSecond_quadratic _ (staggeredEffectiveAction_contDiff hEven m hm Nf) _ _
    (staggeredLinkSecond_integrable hEven m hm Nf e₀ ξ he hξ hZ)
    (staggeredIntegratedKernel_eq_entry h0 hEven m hm Nf e₀ ξ he hξ hZ) v

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
