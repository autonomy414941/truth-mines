/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Exponentially weighted Volterra operators for finite-dimensional linear ODEs

The Bielecki weighting of the finite-interval integral equation gives
a contraction estimate controlled by the exponential rate. The existing
linear characteristic-constraint proof is independent of a choice of
spacetime chart at this operator level.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.Analysis.ODE

open Filter Finset Function _root_.MeasureTheory Real Set Topology BoundedContinuousFunction
open scoped NNReal BoundedContinuousFunction

/-- Inverse `(1 - T)⁻¹` on the unit open ball `‖T‖ < 1` of continuous linear endomorphisms on a
Banach space `B`, extended by `0` outside `{‖T‖ < 1}`. -/
def invOneSubCLM {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (T : B →L[ℝ] B) : B →L[ℝ] B := by
  classical
  exact if h : ‖T‖ < 1 then ↑(Units.oneSub T h)⁻¹ else 0

lemma one_sub_mul_invOneSubCLM {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {T : B →L[ℝ] B} (h : ‖T‖ < 1) :
    (1 - T) * invOneSubCLM T = 1 := by
  simp only [invOneSubCLM, h, ↓reduceDIte]
  exact Units.mul_inv (Units.oneSub T h)

lemma invOneSubCLM_mul_one_sub {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {T : B →L[ℝ] B} (h : ‖T‖ < 1) :
    invOneSubCLM T * (1 - T) = 1 := by
  simp only [invOneSubCLM, h, ↓reduceDIte]
  exact Units.inv_mul (Units.oneSub T h)

lemma invOneSubCLM_fixed_point {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {T : B →L[ℝ] B} (h : ‖T‖ < 1) (b : B) :
    invOneSubCLM T b = b + T (invOneSubCLM T b) := by
  have hm := congr_arg (fun L : B →L[ℝ] B => L b) (one_sub_mul_invOneSubCLM h)
  change (invOneSubCLM T b - T (invOneSubCLM T b)) = b at hm
  exact eq_add_of_sub_eq hm

/-- Exponentially weighted Volterra integral operator on `unitInterval →ᵇ (Fin n → ℝ)`:
`(W_Λ M w)(t)ᵢ = e^{-Λ t} ∫ s in 0..t, e^{Λ s} (M s (w s))ᵢ`, with operator norm `≤ Λ⁻¹`. -/
def weightedVolterraInnerI01 {n : ℕ} (Λ : ℝ) (_hΛ : 0 < Λ)
    (M : unitInterval →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
    (w : unitInterval →ᵇ (Fin n → ℝ)) : unitInterval →ᵇ (Fin n → ℝ) :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun t : unitInterval => fun i : Fin n =>
      Real.exp (-Λ * (t : ℝ)) *
        ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
            (w (projIcc (0 : ℝ) 1 zero_le_one s)) i),
     continuous_pi fun i => by
       have hcont_ig : Continuous (fun s : ℝ =>
           Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
             (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)) :=
         (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
           (((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
             ((M.continuous.comp continuous_projIcc).clm_apply
               (w.continuous.comp continuous_projIcc))))
       have hprim : Continuous (fun r : ℝ =>
           ∫ s in (0 : ℝ)..r, Real.exp (Λ * s) *
             (M (projIcc (0 : ℝ) 1 zero_le_one s)
               (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)) :=
         intervalIntegral.continuous_primitive (fun a b => hcont_ig.intervalIntegrable a b) 0
       exact (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul
         (hprim.comp continuous_subtype_val)⟩

@[simp] lemma weightedVolterraInnerI01_apply {n : ℕ} (Λ : ℝ) (hΛ : 0 < Λ)
    (M : unitInterval →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
    (w : unitInterval →ᵇ (Fin n → ℝ)) (t : unitInterval) (i : Fin n) :
    weightedVolterraInnerI01 Λ hΛ M w t i =
      Real.exp (-Λ * (t : ℝ)) *
        ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
            (w (projIcc (0 : ℝ) 1 zero_le_one s)) i) := rfl

lemma norm_weightedVolterraInnerI01_le {n : ℕ} {Λ : ℝ} (hΛ : 0 < Λ)
    (M : unitInterval →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
    (w : unitInterval →ᵇ (Fin n → ℝ)) :
    ‖weightedVolterraInnerI01 Λ hΛ M w‖ ≤ Λ⁻¹ * ‖M‖ * ‖w‖ := by
  have hbound_nn : 0 ≤ Λ⁻¹ * ‖M‖ * ‖w‖ := by positivity
  refine (BoundedContinuousFunction.norm_le hbound_nn).mpr fun t => ?_
  refine (pi_norm_le_iff_of_nonneg hbound_nn).mpr fun i => ?_
  rw [weightedVolterraInnerI01_apply, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  let C := ‖M‖ * ‖w‖
  have hpt : ∀ s ∈ Icc (0 : ℝ) (t : ℝ),
      ‖Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
        (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)‖ ≤ C * Real.exp (Λ * s) := by
    intro s _
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    let st := projIcc (0 : ℝ) 1 zero_le_one s
    calc ‖M st (w st) i‖
        ≤ ‖M st (w st)‖ := norm_le_pi_norm (M st (w st)) i
      _ ≤ ‖M st‖ * ‖w st‖ := (M st).le_opNorm (w st)
      _ ≤ ‖M‖ * ‖w‖ := mul_le_mul (BoundedContinuousFunction.norm_coe_le_norm M st)
          (BoundedContinuousFunction.norm_coe_le_norm w st) (norm_nonneg _) (norm_nonneg M)
  have hint1 : IntervalIntegrable (fun s : ℝ =>
      Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
        (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)) volume 0 (t : ℝ) := by
    refine Continuous.intervalIntegrable ?_ 0 (t : ℝ)
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
        ((M.continuous.comp continuous_projIcc).clm_apply
          (w.continuous.comp continuous_projIcc))))
  have hint2 : IntervalIntegrable (fun s : ℝ => C * Real.exp (Λ * s)) volume 0 (t : ℝ) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 (t : ℝ)
  have hle_int : ‖∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
          (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)‖ ≤
      ∫ s in (0 : ℝ)..(t : ℝ), C * Real.exp (Λ * s) := by
    calc ‖∫ s in (0 : ℝ)..(t : ℝ),
            Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
              (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)‖
        ≤ ∫ s in (0 : ℝ)..(t : ℝ),
            ‖Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
              (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht0
      _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), C * Real.exp (Λ * s) :=
          intervalIntegral.integral_mono_on ht0 hint1.norm hint2 hpt
  have hexp_int : (∫ s in (0 : ℝ)..(t : ℝ), C * Real.exp (Λ * s)) =
      C * ((Real.exp (Λ * (t : ℝ)) - 1) / Λ) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hftc : ∀ s ∈ Set.uIcc (0 : ℝ) (t : ℝ),
        HasDerivAt (fun x : ℝ => Real.exp (Λ * x) / Λ) (Real.exp (Λ * s)) s := by
      intro s _
      have hd := (((hasDerivAt_id s).const_mul Λ).exp).div_const Λ
      have heq : Real.exp (Λ * s) * (Λ * 1) / Λ = Real.exp (Λ * s) := by
        field_simp [ne_of_gt hΛ]
      exact hd.congr_deriv heq
    have hint_e : IntervalIntegrable (fun s : ℝ => Real.exp (Λ * s)) volume 0 (t : ℝ) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 (t : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint_e]
    simp [sub_div]
  calc Real.exp (-Λ * (t : ℝ)) *
        ‖∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
            (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)‖
      ≤ Real.exp (-Λ * (t : ℝ)) * (C * ((Real.exp (Λ * (t : ℝ)) - 1) / Λ)) :=
        mul_le_mul_of_nonneg_left (hle_int.trans_eq hexp_int) (Real.exp_pos _).le
    _ = C * ((1 - Real.exp (-Λ * (t : ℝ))) / Λ) := by
        have hexp_mul : Real.exp (-Λ * (t : ℝ)) * Real.exp (Λ * (t : ℝ)) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        calc Real.exp (-Λ * (t : ℝ)) * (C * ((Real.exp (Λ * (t : ℝ)) - 1) / Λ))
            = C * ((Real.exp (-Λ * (t : ℝ)) * Real.exp (Λ * (t : ℝ)) -
                Real.exp (-Λ * (t : ℝ))) / Λ) := by ring
          _ = C * ((1 - Real.exp (-Λ * (t : ℝ))) / Λ) := by rw [hexp_mul]
    _ ≤ C * (1 / Λ) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg M) (norm_nonneg w))
        exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-Λ * (t : ℝ))]) hΛ.le
    _ = Λ⁻¹ * ‖M‖ * ‖w‖ := by dsimp [C]; ring

def weightedVolterraMidI01 {n : ℕ} (Λ : ℝ) (hΛ : 0 < Λ)
    (M : unitInterval →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) :
    (unitInterval →ᵇ (Fin n → ℝ)) →L[ℝ] (unitInterval →ᵇ (Fin n → ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun w => weightedVolterraInnerI01 Λ hΛ M w
      map_add' := fun w₁ w₂ => by
        refine BoundedContinuousFunction.ext fun t => funext fun i => ?_
        simp only [BoundedContinuousFunction.add_apply, Pi.add_apply, weightedVolterraInnerI01_apply]
        have hc₁ : Continuous (fun s : ℝ =>
            Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
              (w₁ (projIcc (0 : ℝ) 1 zero_le_one s)) i)) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
              ((M.continuous.comp continuous_projIcc).clm_apply
                (w₁.continuous.comp continuous_projIcc))))
        have hc₂ : Continuous (fun s : ℝ =>
            Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
              (w₂ (projIcc (0 : ℝ) 1 zero_le_one s)) i)) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
              ((M.continuous.comp continuous_projIcc).clm_apply
                (w₂.continuous.comp continuous_projIcc))))
        have hadd_fn : (fun s : ℝ =>
            Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
              (w₁ (projIcc (0 : ℝ) 1 zero_le_one s) + w₂ (projIcc (0 : ℝ) 1 zero_le_one s)) i)) =
            fun s : ℝ =>
              Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
                (w₁ (projIcc (0 : ℝ) 1 zero_le_one s)) i) +
              Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
                (w₂ (projIcc (0 : ℝ) 1 zero_le_one s)) i) := by
          ext s; simp only [map_add, Pi.add_apply]; ring
        rw [hadd_fn, intervalIntegral.integral_add (hc₁.intervalIntegrable 0 _)
          (hc₂.intervalIntegrable 0 _), mul_add]
      map_smul' := fun c w => by
        refine BoundedContinuousFunction.ext fun t => funext fun i => ?_
        simp only [RingHom.id_apply, BoundedContinuousFunction.smul_apply, Pi.smul_apply,
          smul_eq_mul, weightedVolterraInnerI01_apply]
        have hsmul_fn : (fun s : ℝ =>
            Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
              (c • w (projIcc (0 : ℝ) 1 zero_le_one s)) i)) =
            fun s : ℝ => c * (Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
              (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)) := by
          ext s
          simp only [map_smul, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hsmul_fn, intervalIntegral.integral_const_mul]; ring }
    (Λ⁻¹ * ‖M‖)
    (fun w => norm_weightedVolterraInnerI01_le hΛ M w)

@[simp] lemma weightedVolterraMidI01_apply {n : ℕ} (Λ : ℝ) (hΛ : 0 < Λ)
    (M : unitInterval →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
    (w : unitInterval →ᵇ (Fin n → ℝ)) :
    weightedVolterraMidI01 Λ hΛ M w = weightedVolterraInnerI01 Λ hΛ M w := rfl

def weightedVolterraI01 (n : ℕ) (Λ : ℝ) (hΛ : 0 < Λ) :
    (unitInterval →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) →L[ℝ]
      ((unitInterval →ᵇ (Fin n → ℝ)) →L[ℝ] (unitInterval →ᵇ (Fin n → ℝ))) :=
  LinearMap.mkContinuous
    { toFun := fun (M : unitInterval →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) =>
        weightedVolterraMidI01 Λ hΛ M
      map_add' := fun M₁ M₂ => by
        ext w : 1
        refine BoundedContinuousFunction.ext fun t => funext fun i => ?_
        simp only [_root_.add_apply, BoundedContinuousFunction.add_apply, Pi.add_apply,
          weightedVolterraMidI01_apply, weightedVolterraInnerI01_apply]
        have hc₁ : Continuous (fun s : ℝ =>
            Real.exp (Λ * s) * (M₁ (projIcc (0 : ℝ) 1 zero_le_one s)
              (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
              ((M₁.continuous.comp continuous_projIcc).clm_apply
                (w.continuous.comp continuous_projIcc))))
        have hc₂ : Continuous (fun s : ℝ =>
            Real.exp (Λ * s) * (M₂ (projIcc (0 : ℝ) 1 zero_le_one s)
              (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
              ((M₂.continuous.comp continuous_projIcc).clm_apply
                (w.continuous.comp continuous_projIcc))))
        have hadd_fn : (fun s : ℝ =>
            Real.exp (Λ * s) * ((M₁ (projIcc (0 : ℝ) 1 zero_le_one s))
              (w (projIcc (0 : ℝ) 1 zero_le_one s)) i +
              (M₂ (projIcc (0 : ℝ) 1 zero_le_one s))
              (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)) =
            fun s : ℝ =>
              Real.exp (Λ * s) * (M₁ (projIcc (0 : ℝ) 1 zero_le_one s)
                (w (projIcc (0 : ℝ) 1 zero_le_one s)) i) +
              Real.exp (Λ * s) * (M₂ (projIcc (0 : ℝ) 1 zero_le_one s)
                (w (projIcc (0 : ℝ) 1 zero_le_one s)) i) := by
          ext s; ring
        rw [hadd_fn, intervalIntegral.integral_add (hc₁.intervalIntegrable 0 _)
          (hc₂.intervalIntegrable 0 _), mul_add]
      map_smul' := fun c M => by
        ext w : 1
        refine BoundedContinuousFunction.ext fun t => funext fun i => ?_
        simp only [RingHom.id_apply, _root_.smul_apply, BoundedContinuousFunction.smul_apply,
          Pi.smul_apply, smul_eq_mul, weightedVolterraMidI01_apply, weightedVolterraInnerI01_apply]
        have hsmul_fn : (fun s : ℝ =>
            Real.exp (Λ * s) * (c * (M (projIcc (0 : ℝ) 1 zero_le_one s))
              (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)) =
            fun s : ℝ => c * (Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
              (w (projIcc (0 : ℝ) 1 zero_le_one s)) i)) := by
          ext s; ring
        rw [hsmul_fn, intervalIntegral.integral_const_mul]; ring }
    Λ⁻¹
    (fun M => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      unfold weightedVolterraMidI01
      exact LinearMap.mkContinuous_norm_le _ (mul_nonneg (inv_nonneg.mpr hΛ.le) (norm_nonneg M)) _)

@[simp] lemma weightedVolterraI01_apply {n : ℕ} (Λ : ℝ) (hΛ : 0 < Λ)
    (M : unitInterval →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
    (w : unitInterval →ᵇ (Fin n → ℝ)) (t : unitInterval) (i : Fin n) :
    weightedVolterraI01 n Λ hΛ M w t i =
      Real.exp (-Λ * (t : ℝ)) *
        ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (Λ * s) * (M (projIcc (0 : ℝ) 1 zero_le_one s)
            (w (projIcc (0 : ℝ) 1 zero_le_one s)) i) := rfl

lemma norm_weightedVolterraI01_le {n : ℕ} {Λ : ℝ} (hΛ : 0 < Λ)
    (M : unitInterval →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) :
    ‖weightedVolterraI01 n Λ hΛ M‖ ≤ Λ⁻¹ * ‖M‖ := by
  let _ : NormedAddCommGroup (unitInterval →ᵇ (Fin n → ℝ)) := inferInstance
  let _ : NormedSpace ℝ (unitInterval →ᵇ (Fin n → ℝ)) := inferInstance
  let _ : NormedAddCommGroup (unitInterval →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) := inferInstance
  let _ : NormedSpace ℝ (unitInterval →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) := inferInstance
  have h1 : ‖weightedVolterraI01 n Λ hΛ‖ ≤ Λ⁻¹ := by
    unfold weightedVolterraI01
    exact LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr hΛ.le) _
  exact le_trans ((weightedVolterraI01 n Λ hΛ).le_opNorm M)
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg M))

/-- Continuous linear map `v ↦ (t ↦ e^{α t} • v)` into `unitInterval →ᵇ (Fin n → ℝ)`. -/
def constExpI01 (n : ℕ) (α : ℝ) :
    (Fin n → ℝ) →L[ℝ] (unitInterval →ᵇ (Fin n → ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun v =>
        BoundedContinuousFunction.mkOfCompact
          ⟨fun t : unitInterval => Real.exp (α * (t : ℝ)) • v,
           (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
             continuous_const⟩
      map_add' := fun v₁ v₂ => by
        refine BoundedContinuousFunction.ext fun t => ?_
        exact smul_add _ v₁ v₂
      map_smul' := fun c v => by
        refine BoundedContinuousFunction.ext fun t => ?_
        exact smul_comm (Real.exp (α * (t : ℝ))) c v }
    (Real.exp |α|)
    (fun v => by
      have hnn : 0 ≤ Real.exp |α| * ‖v‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg v)
      refine (BoundedContinuousFunction.norm_le hnn).mpr fun t => ?_
      change ‖Real.exp (α * (t : ℝ)) • v‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg v)
      calc α * (t : ℝ) ≤ |α * (t : ℝ)| := le_abs_self _
        _ = |α| * |(t : ℝ)| := abs_mul _ _
        _ = |α| * (t : ℝ) := by rw [abs_of_nonneg t.2.1]
        _ ≤ |α| * 1 := mul_le_mul_of_nonneg_left t.2.2 (abs_nonneg α)
        _ = |α| := mul_one _)

@[simp] lemma constExpI01_apply {n : ℕ} (α : ℝ) (v : Fin n → ℝ) (t : unitInterval) :
    constExpI01 n α v t = Real.exp (α * (t : ℝ)) • v := rfl

/-- Continuous linear map `u ↦ (t ↦ e^{-Λ t} • ∫ s in 0..t, u s)` on
`unitInterval →ᵇ (Fin n → ℝ)`. -/
def weightedForcingI01 (n : ℕ) (Λ : ℝ) :
    (unitInterval →ᵇ (Fin n → ℝ)) →L[ℝ] (unitInterval →ᵇ (Fin n → ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        BoundedContinuousFunction.mkOfCompact
          ⟨fun t : unitInterval => fun i : Fin n =>
            Real.exp (-Λ * (t : ℝ)) *
              ∫ s in (0 : ℝ)..(t : ℝ), u (projIcc (0 : ℝ) 1 zero_le_one s) i,
           continuous_pi fun i => by
             have hc : Continuous (fun s : ℝ => u (projIcc (0 : ℝ) 1 zero_le_one s) i) :=
               (ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
                 (u.continuous.comp continuous_projIcc)
             have hp : Continuous (fun r : ℝ =>
                 ∫ s in (0 : ℝ)..r, u (projIcc (0 : ℝ) 1 zero_le_one s) i) :=
               intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0
             exact (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul
               (hp.comp continuous_subtype_val)⟩
      map_add' := fun u₁ u₂ => by
        refine BoundedContinuousFunction.ext fun t => funext fun i => ?_
        change Real.exp (-Λ * (t : ℝ)) *
            (∫ s in (0 : ℝ)..(t : ℝ), (u₁ + u₂) (projIcc (0 : ℝ) 1 zero_le_one s) i) =
          Real.exp (-Λ * (t : ℝ)) *
            (∫ s in (0 : ℝ)..(t : ℝ), u₁ (projIcc (0 : ℝ) 1 zero_le_one s) i) +
          Real.exp (-Λ * (t : ℝ)) *
            (∫ s in (0 : ℝ)..(t : ℝ), u₂ (projIcc (0 : ℝ) 1 zero_le_one s) i)
        have hc₁ : Continuous (fun s : ℝ => u₁ (projIcc (0 : ℝ) 1 zero_le_one s) i) :=
          (ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
            (u₁.continuous.comp continuous_projIcc)
        have hc₂ : Continuous (fun s : ℝ => u₂ (projIcc (0 : ℝ) 1 zero_le_one s) i) :=
          (ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
            (u₂.continuous.comp continuous_projIcc)
        have hfn : (fun s : ℝ => (u₁ + u₂) (projIcc (0 : ℝ) 1 zero_le_one s) i) =
            fun s : ℝ => u₁ (projIcc (0 : ℝ) 1 zero_le_one s) i +
              u₂ (projIcc (0 : ℝ) 1 zero_le_one s) i := by
          ext s; rfl
        rw [hfn, intervalIntegral.integral_add (hc₁.intervalIntegrable 0 _)
          (hc₂.intervalIntegrable 0 _), mul_add]
      map_smul' := fun c u => by
        refine BoundedContinuousFunction.ext fun t => funext fun i => ?_
        change Real.exp (-Λ * (t : ℝ)) *
            (∫ s in (0 : ℝ)..(t : ℝ), (c • u) (projIcc (0 : ℝ) 1 zero_le_one s) i) =
          c * (Real.exp (-Λ * (t : ℝ)) *
            ∫ s in (0 : ℝ)..(t : ℝ), u (projIcc (0 : ℝ) 1 zero_le_one s) i)
        have hfn : (fun s : ℝ => (c • u) (projIcc (0 : ℝ) 1 zero_le_one s) i) =
            fun s : ℝ => c * (u (projIcc (0 : ℝ) 1 zero_le_one s) i) := by
          ext s; rfl
        rw [hfn, intervalIntegral.integral_const_mul]; ring }
    (Real.exp |Λ|)
    (fun u => by
      have hnn : 0 ≤ Real.exp |Λ| * ‖u‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg u)
      refine (BoundedContinuousFunction.norm_le hnn).mpr fun t => ?_
      refine (pi_norm_le_iff_of_nonneg hnn).mpr fun i => ?_
      change ‖Real.exp (-Λ * (t : ℝ)) *
          ∫ s in (0 : ℝ)..(t : ℝ), u (projIcc (0 : ℝ) 1 zero_le_one s) i‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp_le : Real.exp (-Λ * (t : ℝ)) ≤ Real.exp |Λ| := by
        apply Real.exp_le_exp.mpr
        calc -Λ * (t : ℝ) ≤ |-Λ * (t : ℝ)| := le_abs_self _
          _ = |Λ| * (t : ℝ) := by rw [abs_mul, abs_neg, abs_of_nonneg t.2.1]
          _ ≤ |Λ| * 1 := mul_le_mul_of_nonneg_left t.2.2 (abs_nonneg Λ)
          _ = |Λ| := mul_one _
      have hint_le : ‖∫ s in (0 : ℝ)..(t : ℝ), u (projIcc (0 : ℝ) 1 zero_le_one s) i‖ ≤ ‖u‖ := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
          (C := ‖u‖) (f := fun s => u (projIcc (0 : ℝ) 1 zero_le_one s) i)
          (fun s _ => le_trans (norm_le_pi_norm _ i) (BoundedContinuousFunction.norm_coe_le_norm u _))
        rw [sub_zero, abs_of_nonneg t.2.1] at h
        exact le_trans h (mul_le_of_le_one_right (norm_nonneg u) t.2.2)
      exact mul_le_mul hexp_le hint_le (norm_nonneg _) (Real.exp_pos _).le)

@[simp] lemma weightedForcingI01_apply {n : ℕ} (Λ : ℝ)
    (u : unitInterval →ᵇ (Fin n → ℝ)) (t : unitInterval) (i : Fin n) :
    weightedForcingI01 n Λ u t i =
      Real.exp (-Λ * (t : ℝ)) *
        ∫ s in (0 : ℝ)..(t : ℝ), u (projIcc (0 : ℝ) 1 zero_le_one s) i := rfl

/-- The exponential-weight solution curve for a finite-dimensional linear,
nonautonomous integral equation. The real factor `ρ` allows both directions
of an affine time rescaling. The inverse uses the same unit-ball convention
as the existing characteristic constraint solver. -/
def weightedLinearCurveI01 {n : ℕ} (Λ : ℝ) (hΛ : 0 < Λ) (ρ : ℝ)
    (M : unitInterval →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
    (F : unitInterval →ᵇ (Fin n → ℝ)) (x : Fin n → ℝ) :
    unitInterval →ᵇ (Fin n → ℝ) :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun t : unitInterval =>
      Real.exp (Λ * (t : ℝ)) • (invOneSubCLM (weightedVolterraI01 n Λ hΛ (ρ • M))
        (constExpI01 n (-Λ) x + ρ • weightedForcingI01 n Λ F) t),
     (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
       (invOneSubCLM (weightedVolterraI01 n Λ hΛ (ρ • M))
        (constExpI01 n (-Λ) x + ρ • weightedForcingI01 n Λ F)).continuous⟩

@[simp] lemma weightedLinearCurveI01_apply {n : ℕ} (Λ : ℝ) (hΛ : 0 < Λ) (ρ : ℝ)
    (M : unitInterval →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
    (F : unitInterval →ᵇ (Fin n → ℝ)) (x : Fin n → ℝ) (t : unitInterval) :
    weightedLinearCurveI01 Λ hΛ ρ M F x t =
      Real.exp (Λ * (t : ℝ)) • (invOneSubCLM (weightedVolterraI01 n Λ hΛ (ρ • M))
        (constExpI01 n (-Λ) x + ρ • weightedForcingI01 n Λ F) t) := rfl

/-- The weighted fixed point solves the original, unweighted integral
equation whenever the exponentially weighted operator is contractive. -/
theorem weightedLinearCurveI01_integral_eq {n : ℕ} {Λ : ℝ} (hΛ : 0 < Λ) (ρ : ℝ)
    (M : unitInterval →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
    (F : unitInterval →ᵇ (Fin n → ℝ)) (x : Fin n → ℝ)
    (hnorm : ‖weightedVolterraI01 n Λ hΛ (ρ • M)‖ < 1)
    (t : unitInterval) (i : Fin n) :
    let u := weightedLinearCurveI01 Λ hΛ ρ M F x
    u t i = x i + ρ * ∫ s in (0 : ℝ)..(t : ℝ),
      (M (projIcc (0 : ℝ) 1 zero_le_one s) (u (projIcc (0 : ℝ) 1 zero_le_one s))) i +
        F (projIcc (0 : ℝ) 1 zero_le_one s) i := by
  intro u
  set w := invOneSubCLM (weightedVolterraI01 n Λ hΛ (ρ • M))
    (constExpI01 n (-Λ) x + ρ • weightedForcingI01 n Λ F)
  have hfp : w t i = _ := congr_fun (congr_arg (fun g : unitInterval →ᵇ (Fin n → ℝ) => g t)
    (invOneSubCLM_fixed_point hnorm (constExpI01 n (-Λ) x + ρ • weightedForcingI01 n Λ F))) i
  simp only [BoundedContinuousFunction.add_apply, Pi.add_apply,
    BoundedContinuousFunction.smul_apply, Pi.smul_apply, smul_eq_mul,
    constExpI01_apply, weightedForcingI01_apply, weightedVolterraI01_apply,
    _root_.smul_apply] at hfp
  have hu_eq : u t i = Real.exp (Λ * (t : ℝ)) * w t i := by
    simp [u, w]
  have hw_unfold : invOneSubCLM (weightedVolterraI01 n Λ hΛ (ρ • M))
      (constExpI01 n (-Λ) x + ρ • weightedForcingI01 n Λ F) = w := rfl
  rw [hw_unfold] at hfp
  rw [hu_eq, hfp]
  have hexp_cancel : Real.exp (Λ * (t : ℝ)) * Real.exp (-Λ * (t : ℝ)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hA_int : (∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (Λ * s) * (ρ * (M (projIcc (0 : ℝ) 1 zero_le_one s)
          (w (projIcc (0 : ℝ) 1 zero_le_one s))) i)) =
      ρ * ∫ s in (0 : ℝ)..(t : ℝ),
        (M (projIcc (0 : ℝ) 1 zero_le_one s)
          (u (projIcc (0 : ℝ) 1 zero_le_one s))) i := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le t.2.1] at hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 t.2.2⟩
    let st := projIcc (0 : ℝ) 1 zero_le_one s
    have hst_val : (st : ℝ) = s := congr_arg Subtype.val (projIcc_of_mem zero_le_one hs01)
    have hust : u st = Real.exp (Λ * s) • w st := by
      simp only [u, weightedLinearCurveI01_apply, hst_val]; rfl
    change Real.exp (Λ * s) * (ρ * (M st (w st)) i) = ρ * (M st (u st)) i
    rw [hust, map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hA_int]
  have hcA : Continuous (fun s : ℝ =>
      (M (projIcc (0 : ℝ) 1 zero_le_one s)
        (u (projIcc (0 : ℝ) 1 zero_le_one s))) i) :=
    (ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
      ((M.continuous.comp continuous_projIcc).clm_apply (u.continuous.comp continuous_projIcc))
  have hcF : Continuous (fun s : ℝ => F (projIcc (0 : ℝ) 1 zero_le_one s) i) :=
    (ContinuousLinearMap.proj (R := ℝ) i).continuous.comp (F.continuous.comp continuous_projIcc)
  rw [intervalIntegral.integral_add (hcA.intervalIntegrable 0 _) (hcF.intervalIntegrable 0 _)]
  calc Real.exp (Λ * (t : ℝ)) *
        (Real.exp (-Λ * (t : ℝ)) * x i +
          ρ * (Real.exp (-Λ * (t : ℝ)) *
            ∫ s in (0 : ℝ)..(t : ℝ), F (projIcc (0 : ℝ) 1 zero_le_one s) i) +
          Real.exp (-Λ * (t : ℝ)) * (ρ *
            ∫ s in (0 : ℝ)..(t : ℝ), (M (projIcc (0 : ℝ) 1 zero_le_one s)
              (u (projIcc (0 : ℝ) 1 zero_le_one s))) i))
      = (Real.exp (Λ * (t : ℝ)) * Real.exp (-Λ * (t : ℝ))) *
          (x i + ρ * ((∫ s in (0 : ℝ)..(t : ℝ),
            (M (projIcc (0 : ℝ) 1 zero_le_one s)
              (u (projIcc (0 : ℝ) 1 zero_le_one s))) i) +
            (∫ s in (0 : ℝ)..(t : ℝ), F (projIcc (0 : ℝ) 1 zero_le_one s) i))) := by ring
    _ = _ := by rw [hexp_cancel, one_mul]

/-- The same contraction characterizes the unique continuous solution
of the unweighted integral equation on the whole unit interval. -/
theorem eq_weightedLinearCurveI01_of_integral {n : ℕ} {Λ : ℝ} (hΛ : 0 < Λ) (ρ : ℝ)
    (M : unitInterval →ᵇ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
    (F : unitInterval →ᵇ (Fin n → ℝ)) (x : Fin n → ℝ)
    (hnorm : ‖weightedVolterraI01 n Λ hΛ (ρ • M)‖ < 1)
    (u : unitInterval →ᵇ (Fin n → ℝ))
    (hu : ∀ (t : unitInterval) (i : Fin n),
      u t i = x i + ρ * ∫ s in (0 : ℝ)..(t : ℝ),
        (M (projIcc (0 : ℝ) 1 zero_le_one s) (u (projIcc (0 : ℝ) 1 zero_le_one s))) i +
          F (projIcc (0 : ℝ) 1 zero_le_one s) i) :
    u = weightedLinearCurveI01 Λ hΛ ρ M F x := by
  let w : unitInterval →ᵇ (Fin n → ℝ) :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t : unitInterval => Real.exp (-Λ * (t : ℝ)) • u t,
       (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul u.continuous⟩
  have hw_app : ∀ s : unitInterval, w s = Real.exp (-Λ * (s : ℝ)) • u s := fun _ => rfl
  have hw_fp : (1 - weightedVolterraI01 n Λ hΛ (ρ • M)) w =
      constExpI01 n (-Λ) x + ρ • weightedForcingI01 n Λ F := by
    refine BoundedContinuousFunction.ext fun t => funext fun i => ?_
    change w t i - weightedVolterraI01 n Λ hΛ (ρ • M) w t i =
      (constExpI01 n (-Λ) x + ρ • weightedForcingI01 n Λ F) t i
    simp only [hw_app, Pi.smul_apply, smul_eq_mul, weightedVolterraI01_apply,
      BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply,
      Pi.add_apply, constExpI01_apply, weightedForcingI01_apply, _root_.smul_apply]
    rw [hu t i]
    have hcA : Continuous (fun s : ℝ =>
        (M (projIcc (0 : ℝ) 1 zero_le_one s)
          (u (projIcc (0 : ℝ) 1 zero_le_one s))) i) :=
      (ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
        ((M.continuous.comp continuous_projIcc).clm_apply (u.continuous.comp continuous_projIcc))
    have hcF : Continuous (fun s : ℝ => F (projIcc (0 : ℝ) 1 zero_le_one s) i) :=
      (ContinuousLinearMap.proj (R := ℝ) i).continuous.comp (F.continuous.comp continuous_projIcc)
    rw [intervalIntegral.integral_add (hcA.intervalIntegrable 0 _) (hcF.intervalIntegrable 0 _)]
    have hA_int : (∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (Λ * s) * (ρ * (M (projIcc (0 : ℝ) 1 zero_le_one s)
            (Real.exp (-Λ * (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)) •
              u (projIcc (0 : ℝ) 1 zero_le_one s))) i)) =
        ρ * ∫ s in (0 : ℝ)..(t : ℝ),
          (M (projIcc (0 : ℝ) 1 zero_le_one s) (u (projIcc (0 : ℝ) 1 zero_le_one s))) i := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le t.2.1] at hs
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 t.2.2⟩
      let st := projIcc (0 : ℝ) 1 zero_le_one s
      have hst_val : (st : ℝ) = s := congr_arg Subtype.val (projIcc_of_mem zero_le_one hs01)
      change Real.exp (Λ * s) * (ρ * (M st (Real.exp (-Λ * (st : ℝ)) • u st)) i) =
        ρ * (M st (u st)) i
      rw [map_smul, Pi.smul_apply, smul_eq_mul, hst_val]
      have hexp_s : Real.exp (Λ * s) * Real.exp (-Λ * s) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      calc Real.exp (Λ * s) * (ρ * (Real.exp (-Λ * s) * (M st (u st)) i))
        = (Real.exp (Λ * s) * Real.exp (-Λ * s)) * (ρ * (M st (u st)) i) := by ring
        _ = _ := by rw [hexp_s, one_mul]
    rw [hA_int]
    ring
  have hw_eq : w = invOneSubCLM (weightedVolterraI01 n Λ hΛ (ρ • M))
      (constExpI01 n (-Λ) x + ρ • weightedForcingI01 n Λ F) := by
    have h1 := congr_arg (invOneSubCLM (weightedVolterraI01 n Λ hΛ (ρ • M))) hw_fp
    have h2 : invOneSubCLM (weightedVolterraI01 n Λ hΛ (ρ • M))
        ((1 - weightedVolterraI01 n Λ hΛ (ρ • M)) w) =
        (invOneSubCLM (weightedVolterraI01 n Λ hΛ (ρ • M)) *
          (1 - weightedVolterraI01 n Λ hΛ (ρ • M))) w := rfl
    rw [h2, invOneSubCLM_mul_one_sub hnorm] at h1
    exact h1
  refine BoundedContinuousFunction.ext fun t => funext fun i => ?_
  have hwi := congr_fun (congr_arg (fun g : unitInterval →ᵇ (Fin n → ℝ) => g t) hw_eq) i
  change Real.exp (-Λ * (t : ℝ)) * u t i = _ at hwi
  simp only [weightedLinearCurveI01_apply, Pi.smul_apply, smul_eq_mul, ← hwi]
  have hexp_t : Real.exp (Λ * (t : ℝ)) * Real.exp (-Λ * (t : ℝ)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc u t i = (Real.exp (Λ * (t : ℝ)) * Real.exp (-Λ * (t : ℝ))) * u t i := by
          rw [hexp_t, one_mul]
    _ = Real.exp (Λ * (t : ℝ)) * (Real.exp (-Λ * (t : ℝ)) * u t i) := by ring

end TruthMines.Core.Analysis.ODE
