-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CentralHaar
public import TruthMines.Core.NumberTheory.Arith.Thesis.CodifferentHaar
public import TruthMines.Core.NumberTheory.Arith.Thesis.SelfDualCovolume
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory

/-!
# Exact idelic norm-shell volume

First compute the residue of an arbitrary genuine Tate pair by splitting
the norm integral. The logarithmic class-slice measure is already known
to be a positive finite scalar times Lebesgue measure on the whole real
line. No independent scalar is introduced in the class-volume identity.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open Filter Set MeasureTheory MeasureTheory.Measure NumberField
open scoped ENNReal Topology Classical BigOperators

namespace TruthMines.Results.GL4BeyondEndoscopy

variable {K : Type*} [Field K] [NumberField K]

local notation "μ" => Idele.classSlice K
local notation "m" => Idele.moduleCharacter (K := K)

def normLog (t : Idele K) : ℝ := Real.log (m t)

private lemma measurable_normLog : Measurable (normLog (K := K)) :=
  (Idele.continuous_moduleCharacter.log (fun t => (Idele.moduleCharacter_pos t).ne')).measurable

/-- The exact mass of the closed norm shell of width one. -/
theorem normShell_measure_from_logMap (C : ℝ≥0∞)
    (hC : (μ).map normLog = C • (volume : Measure ℝ)) :
    μ {t : Idele K | m t ∈ Icc (1 : ℝ) (Real.exp 1)} = C := by
  have hpre : normLog (K := K) ⁻¹' Icc (0 : ℝ) 1 =
      {t : Idele K | m t ∈ Icc (1 : ℝ) (Real.exp 1)} := by
    ext t
    change (0 ≤ Real.log (m t) ∧ Real.log (m t) ≤ 1) ↔
      1 ≤ m t ∧ m t ≤ Real.exp 1
    rw [Real.log_nonneg_iff (Idele.moduleCharacter_pos t),
      Real.log_le_iff_le_exp (Idele.moduleCharacter_pos t)]
  rw [← hpre, ← Measure.map_apply measurable_normLog measurableSet_Icc, hC,
    Measure.smul_apply, Real.volume_Icc]
  simp

private def normPower (s : ℝ) (t : Idele K) : ℂ :=
  ((m t ^ s : ℝ) : ℂ)

private lemma normPower_measurable (s : ℝ) : Measurable (normPower (K := K) s) := by
  have he : normPower (K := K) s = fun t =>
      (Real.exp (Real.log (m t) * s) : ℂ) := by
    funext t
    rw [normPower,Real.rpow_def_of_pos (Idele.moduleCharacter_pos t)]
  rw [he]
  exact Complex.continuous_ofReal.measurable.comp ((measurable_normLog (K := K)).mul_const s).exp

private lemma normPower_ne (s : ℝ) (t : Idele K) : normPower s t ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (Idele.moduleCharacter_pos t) _).ne'

private lemma normPower_mul (s r : ℝ) (t : Idele K) :
    normPower s t * normPower r t = normPower (s+r) t := by
  rw [normPower,normPower,normPower,← Complex.ofReal_mul,
    Real.rpow_add (Idele.moduleCharacter_pos t)]

private lemma normPower_one (t : Idele K) : normPower 1 t = (m t : ℂ) := by
  simp [normPower]

private lemma normPower_inv (s : ℝ) (t : Idele K) :
    normPower s t⁻¹ = normPower (-s) t := by
  rw [normPower,normPower,map_inv, Real.inv_rpow (Idele.moduleCharacter_pos t).le,Real.rpow_neg (Idele.moduleCharacter_pos t).le]

private lemma tateTwist_real (f : Idele K → ℂ) (s : ℝ) :
    Thesis.Tate.twist f (1 : CFT.Hecke K) (s : ℂ) = fun t => f t * normPower s t := by
  funext t
  rw [Thesis.Tate.twist,CFT.Hecke.zetaTwist_apply,CFT.Hecke.one_apply,OneMemClass.coe_one,one_mul,
    normPower, Complex.ofReal_cpow (Idele.moduleCharacter_pos t).le]

/-- The small-norm Mellin integral in the canonical class-slice
measure, including its exact coefficient. -/
private theorem smallNormPower_integral (C : ℝ≥0∞) (hCfin : C < ∞)
    (hC : (μ).map normLog = C • (volume : Measure ℝ))
    (a : ℝ) (ha : 0 < a) :
    Integrable ({t : Idele K | m t ≤ 1}.indicator (normPower a)) μ ∧
      (∫ t, {t : Idele K | m t ≤ 1}.indicator (normPower a) t ∂μ) =
        (C.toReal : ℂ) / (a : ℂ) := by
  let F : ℝ → ℂ := (Iic (0 : ℝ)).indicator
    (fun x => (Real.exp (a*x) : ℂ))
  have hFi : Integrable F (volume : Measure ℝ) := by
    dsimp only [F]
    rw [integrable_indicator_iff measurableSet_Iic]
    exact (integrableOn_exp_mul_Iic ha 0).ofReal
  have hFm : Integrable F ((μ).map normLog) := by
    rw [hC]
    exact hFi.smul_measure hCfin.ne
  have hFcomp : F ∘ normLog =
      {t : Idele K | m t ≤ 1}.indicator (normPower a) := by
    funext t
    have hlog : normLog t ∈ Iic (0 : ℝ) ↔ m t ≤ 1 := by
      change Real.log (m t) ≤ 0 ↔ _
      rw [Real.log_le_iff_le_exp (Idele.moduleCharacter_pos t),Real.exp_zero]
    by_cases h : m t ≤ 1
    · dsimp only [Function.comp_apply,F]
      rw [indicator_of_mem (hlog.mpr h),
        indicator_of_mem (show t ∈ {t : Idele K | m t ≤ 1} from h),normPower,normLog,
        mul_comm,← Real.rpow_def_of_pos (Idele.moduleCharacter_pos t)]
    · dsimp only [Function.comp_apply,F]
      rw [indicator_of_notMem (mt hlog.mp h),
        indicator_of_notMem (show t ∉ {t : Idele K | m t ≤ 1} from h)]
  refine ⟨hFcomp ▸ hFm.comp_measurable measurable_normLog,?_⟩
  rw [← hFcomp]
  change (∫ t, F (normLog t) ∂μ) = _
  rw [← integral_map measurable_normLog.aemeasurable hFm.aestronglyMeasurable, hC, integral_smul_measure]
  have hi : (∫ x : ℝ, F x) = ((a⁻¹ : ℝ) : ℂ) := by
    dsimp only [F]
    rw [integral_indicator measurableSet_Iic]
    have hcast : (∫ x in Iic (0 : ℝ), (Real.exp (a*x) : ℂ)) =
        (((∫ x in Iic (0 : ℝ), Real.exp (a*x)) : ℝ) : ℂ) := integral_complex_ofReal
    rw [hcast, integral_exp_mul_Iic ha]
    simp
  rw [hi]
  simp [Complex.real_smul, div_eq_mul_inv]

private lemma normPower_AEStronglyMeasurable_of_regular (f : Idele K → ℂ)
    (hf : Thesis.Tate.Regular f) : AEStronglyMeasurable f μ := by
  have h2 := (hf.int (1 : CFT.Hecke K) (s := 2) (by norm_num)).aestronglyMeasurable
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,tateTwist_real] at h2
  have hh := h2.mul ((normPower_measurable (K := K) 2).inv.aestronglyMeasurable)
  refine hh.congr (.of_forall fun t => ?_)
  change (f t * normPower 2 t) * (normPower 2 t)⁻¹ = _
  rw [mul_assoc,mul_inv_cancel₀ (normPower_ne 2 t),mul_one]

private lemma largePower_integrable_bound (f : Idele K → ℂ) (hf : Thesis.Tate.Regular f)
    (s : ℝ) (hs : s ≤ 2) (strict : Bool) :
    let S := {t : Idele K | if strict then 1 < m t else 1 ≤ m t}
    Integrable (S.indicator (fun t => f t * normPower s t)) μ ∧
      ‖∫ t, S.indicator (fun t => f t * normPower s t) t ∂μ‖ ≤
        ∫ t, ‖f t * normPower 2 t‖ ∂μ := by
  let S : Set (Idele K) := {t | if strict then 1 < m t else 1 ≤ m t}
  have hS : MeasurableSet S := by
    cases strict
    · exact measurableSet_le measurable_const Idele.continuous_moduleCharacter.measurable
    · exact measurableSet_lt measurable_const Idele.continuous_moduleCharacter.measurable
  have hmeas := ((normPower_AEStronglyMeasurable_of_regular f hf).mul
    (normPower_measurable (K := K) s).aestronglyMeasurable).indicator hS
  have h2 := hf.int (1 : CFT.Hecke K) (s := 2) (by norm_num)
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,tateTwist_real] at h2
  have hbd (t : Idele K) : ‖S.indicator (fun t => f t * normPower s t) t‖ ≤
      ‖f t * normPower 2 t‖ := by
    by_cases ht : t ∈ S
    · have ht1 : 1 ≤ m t := by
        cases strict
        · exact ht
        · exact (show 1 < m t from ht).le
      rw [indicator_of_mem ht,norm_mul,norm_mul,normPower,normPower,
        Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 hs) (norm_nonneg _)
    · rw [indicator_of_notMem ht,norm_zero]; positivity
  have hi := h2.mono hmeas (.of_forall hbd)
  exact ⟨hi,(norm_integral_le_integral_norm _).trans
    (integral_mono hi.norm h2.norm hbd)⟩

/-- The real approach to the residue of a Tate Mellin pair, with the
same canonical norm-log Haar scalar as the shell. -/
theorem tatePair_realResidue (C : ℝ≥0∞) (hCfin : C < ∞)
    (hC : (μ).map normLog = C • (volume : Measure ℝ))
    {f g : Idele K → ℂ} {u v : ℂ}
    (hf : Thesis.Tate.Regular f) (hg : Thesis.Tate.Regular g)
    (hp : Thesis.Tate.Pair f g u v) :
    Tendsto (fun s : ℝ => ((s-1 : ℝ) : ℂ) *
      Thesis.Tate.zeta f 1 (s : ℂ)) (𝓝[>] 1) (𝓝 ((C.toReal : ℂ)*v)) := by
  let A (s : ℝ) := {t : Idele K | 1 < m t}.indicator (fun t => f t * normPower s t)
  let B (s : ℝ) := {t : Idele K | 1 ≤ m t}.indicator (fun t => g t * normPower (1-s) t)
  let S : Set (Idele K) := {t | m t ≤ 1}
  have hBp (s : ℝ) : Idele.Periodic (B s) := by
    intro t x
    have hm : m (t * Idele.diag x) = m t := by rw [map_mul,Idele.moduleCharacter_diag,mul_one]
    by_cases ht : 1 ≤ m t
    · simp [B,ht,normPower,hm,hg.periodic t x]
    · simp [B,ht]
  have hexp (s : ℝ) : (fun t => f t * normPower s t) =
      fun t => A s t + B s t⁻¹ + v * S.indicator (normPower (s-1)) t -
        u * S.indicator (normPower s) t := by
    funext t
    have htpos := Idele.moduleCharacter_pos t
    by_cases ht : 1 < m t
    · have hS : t ∉ S := not_le.mpr ht
      have hB : ¬ 1 ≤ m t⁻¹ := by rw [map_inv]; exact not_le.mpr (inv_lt_one_of_one_lt₀ ht)
      dsimp only [A,B]
      rw [indicator_of_mem (show t ∈ {t : Idele K | 1 < m t} from ht),
        indicator_of_notMem (show t⁻¹ ∉ {t : Idele K | 1 ≤ m t} from hB),
        indicator_of_notMem hS, indicator_of_notMem hS]
      simp
    · have hS : t ∈ S := not_lt.mp ht
      have hB : 1 ≤ m t⁻¹ := by rw [map_inv]; exact (one_le_inv₀ htpos).mpr hS
      dsimp only [A,B]
      rw [indicator_of_notMem (show t ∉ {t : Idele K | 1 < m t} from ht),
        indicator_of_mem (show t⁻¹ ∈ {t : Idele K | 1 ≤ m t} from hB),
        indicator_of_mem hS, indicator_of_mem hS, zero_add, normPower_inv, neg_sub]
      have hfac : normPower (s-1) t * (m t : ℂ) = normPower s t := by
        rw [← normPower_one,normPower_mul,sub_add_cancel]
      have he := hp t
      have hc : (m t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
      have hmul := congrArg (fun z : ℂ => (m t : ℂ)*z) he
      rw [← mul_assoc,mul_inv_cancel₀ hc,one_mul] at hmul
      calc
        _ = f t * (normPower (s-1) t * (m t : ℂ)) := by rw [hfac]
        _ = (g t⁻¹ + v - u * (m t : ℂ)) * normPower (s-1) t := by
          have hfc : f t * (m t : ℂ) = g t⁻¹ + v - u * (m t : ℂ) := by
            rw [mul_add] at hmul
            linear_combination hmul
          rw [show f t * (normPower (s-1) t * (m t : ℂ)) =
            (f t * (m t : ℂ)) * normPower (s-1) t by ring, hfc]
        _ = g t⁻¹ * normPower (s-1) t + v * normPower (s-1) t -
            u * normPower s t := by rw [← hfac]; ring
  let M₁ : ℝ := ∫ t, ‖f t * normPower 2 t‖ ∂μ
  let M₂ : ℝ := ∫ t, ‖g t * normPower 2 t‖ ∂μ
  have hnon₁ : 0 ≤ M₁ := integral_nonneg (fun _ => norm_nonneg _)
  have hnon₂ : 0 ≤ M₂ := integral_nonneg (fun _ => norm_nonneg _)
  have hformula (s : ℝ) (hs : 1 < s) (hs' : s ≤ 2) :
      Thesis.Tate.zeta f 1 (s : ℂ) =
        (∫ t, A s t ∂μ) + (∫ t, B s t ∂μ) +
          v*((C.toReal : ℂ)/((s-1 : ℝ) : ℂ)) - u*((C.toReal : ℂ)/(s : ℂ)) := by
    obtain ⟨hA,_⟩ := largePower_integrable_bound f hf s hs' true
    obtain ⟨hB,_⟩ := largePower_integrable_bound g hg (1-s) (by linarith) false
    change Integrable (A s) μ at hA
    change Integrable (B s) μ at hB
    obtain ⟨hBI,hBval⟩ := (hBp s).invert
    obtain ⟨hS,hSval⟩ := smallNormPower_integral C hCfin hC (s-1) (by linarith)
    obtain ⟨hS',hS'val⟩ := smallNormPower_integral C hCfin hC s (by linarith)
    change Integrable (S.indicator (normPower (s-1))) μ at hS
    change Integrable (S.indicator (normPower s)) μ at hS'
    change (∫ t, S.indicator (normPower (s-1)) t ∂μ) = _ at hSval
    change (∫ t, S.indicator (normPower s) t ∂μ) = _ at hS'val
    rw [Thesis.Tate.zeta,tateTwist_real,hexp s]
    change ∫ t, (((A s + fun t => B s t⁻¹) + fun t => v * S.indicator (normPower (s-1)) t) -
      fun t => u * S.indicator (normPower s) t) t ∂μ = _
    rw [integral_sub' ((hA.add (hBI.mpr hB)).add (hS.const_mul v)) (hS'.const_mul u),
      integral_add' (hA.add (hBI.mpr hB)) (hS.const_mul v),integral_add' hA (hBI.mpr hB),
      hBval,integral_const_mul,integral_const_mul,hSval,hS'val]
  let R (s : ℝ) := ((s-1 : ℝ) : ℂ)*Thesis.Tate.zeta f 1 (s : ℂ) - (C.toReal : ℂ)*v
  let M := M₁+M₂+‖u‖*C.toReal
  have hR (s : ℝ) (hs : 1 < s) (hs' : s ≤ 2) : ‖R s‖ ≤ (s-1)*M := by
    have hA := (largePower_integrable_bound f hf s hs' true).2
    have hB := (largePower_integrable_bound g hg (1-s) (by linarith) false).2
    have hc : ((s-1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hcs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have heq : R s = ((s-1 : ℝ) : ℂ)*
      ((∫ t, A s t ∂μ) + (∫ t, B s t ∂μ) - u*((C.toReal : ℂ)/(s : ℂ))) := by
      dsimp only [R]
      rw [hformula s hs hs']
      field_simp [hc,hcs]
      ring
    rw [heq,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by linarith)
    have hU : ‖u * ((C.toReal : ℂ)/(s : ℂ))‖ ≤ ‖u‖*C.toReal := by
      rw [norm_mul,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg,
        Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by linarith : 0<s)).mpr
        (le_mul_of_one_le_right ENNReal.toReal_nonneg hs.le)) (norm_nonneg _)
    exact (add_le_add (norm_add_le _ _) le_rfl).trans (add_le_add (add_le_add hA hB) hU)
  have hnorm : Tendsto (fun s => ‖R s‖) (𝓝[>] (1:ℝ)) (𝓝 0) := by
    have htop : Tendsto (fun s : ℝ => (s-1)*M) (𝓝[>] (1:ℝ)) (𝓝 0) := by
      have hid : Tendsto (fun s : ℝ => s) (𝓝 (1:ℝ)) (𝓝 1) := tendsto_id
      simpa using ((hid.sub_const (1:ℝ)).mul_const M).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ htop
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (by norm_num : (1:ℝ)<2))] with s hs hs'
    exact hR s hs hs'
  have hzero := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  simpa [R] using hzero.add_const ((C.toReal : ℂ)*v)

/-! ## Specialization to the trivial character and the actual discriminant -/

private lemma trivial_gammaFactor_at_one (w : InfinitePlace K) :
    (1 : CFT.Hecke K).gammaFactor w 1 = 1 := by
  unfold CFT.Hecke.gammaFactor
  split
  · simp [CFT.Hecke.parityBit_one,Complex.Gammaℝ_one]
  · rw [Complex.Gammaℂ_one,div_eq_mul_inv,one_mul,mul_inv_cancel₀]
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

private lemma trivial_invArch_at_one :
    (1 : CFT.Hecke K).invArch 1 = 1 := by
  simp [CFT.Hecke.invArch,trivial_gammaFactor_at_one]

private theorem standard_hat_infinite_zero (w : InfinitePlace K) :
    Thesis.hat (1 : CFT.Hecke K).standard (.inf w) 0 = 1 := by
  let p : Place K := .inf w
  let ψ : CFT.Hecke K := 1
  let f := ψ.standard p
  have hpos (a : p.Completionˣ) : 0 < p.moduleCharacter a := p.moduleCharacter_pos a
  have he (a : p.Completionˣ) :
      (p.moduleCharacter a)⁻¹ • (f a * ψ.localTwist p 1 a) = f a := by
    rw [Complex.real_smul,Complex.ofReal_inv, CFT.Hecke.localTwist_apply]
    have hne : (p.moduleCharacter a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos a).ne'
    simp [ψ,CFT.Hecke.component,Complex.cpow_one]
    field_simp
  rw [Thesis.hat,Place.fourier_apply_zero]
  have h := (Place.dmul_transfer p (by rfl : p.IsInf)
    (fun a => f a * ψ.localTwist p 1 a) f he).2
  have hi : ψ.localZeta (.inf w) (ψ.standard (.inf w)) 1 = 1 := by
    rw [CFT.Hecke.localZeta_standard_inf _ _ (by norm_num),trivial_gammaFactor_at_one]
  exact h.symm.trans hi

private theorem standard_hat_finite_zero (w : FinPlace K) :
    Thesis.hat (1 : CFT.Hecke K).standard (.fin w) 0 =
      ((Place.fin w).dx.real (Place.fin w).subring : ℂ) := by
  have hstd : (1 : CFT.Hecke K).standard (.fin w) = (Place.fin w).basic := by
    simp [CFT.Hecke.standard]
  rw [Thesis.hat,hstd,Place.fourier_basic_fin]
  have hz : (0 : (Place.fin w).Completion) ∈ (Place.fin w).dualBall := by
    simp [Place.dualBall]
  rw [indicator_of_mem hz]
  congr 2
  ext x
  simp [Place.mem_subring_fin,Metric.mem_closedBall,dist_zero_right]

private def finiteSelfDualMassProduct (K : Type*) [Field K] [NumberField K] : ℝ :=
  ∏ᶠ w : FinPlace K, (Place.fin w).dx.real (Place.fin w).subring

private theorem standard_hat_tensor_zero (K : Type*) [Field K] [NumberField K] :
    Thesis.tensor (Thesis.hat (1 : CFT.Hecke K).standard) 0 =
      (finiteSelfDualMassProduct K : ℂ) := by
  classical
  let F : Place K → ℂ := fun p => Thesis.hat (1 : CFT.Hecke K).standard p 0
  let G : FinPlace K → ℝ := fun w => (Place.fin w).dx.real (Place.fin w).subring
  have hf : Function.HasFiniteMulSupport G := eventually_cofinite.mp
    ((Place.eventually_iff_fin.mp (Place.eventually_dx_subring (K := K))).mono fun v hv => by
      change ((Place.fin v).dx (Place.fin v).subring).toReal = 1
      rw [hv,ENNReal.toReal_one])
  unfold Thesis.tensor
  have hz (p : Place K) : (0 : Adele K) p = 0 := rfl
  simp_rw [hz]
  change (∏ᶠ p : Place K, F p) = (((∏ᶠ w, G w) : ℝ) : ℂ)
  change (∏ᶠ p : Place K, F p) = Complex.ofRealHom (∏ᶠ w, G w)
  rw [map_finprod Complex.ofRealHom hf]
  have hinj : Function.Injective (Place.fin : FinPlace K → Place K) :=
    fun _ _ h => Place.fin.inj h
  rw [← finprod_emb_domain' hinj (fun w => Complex.ofRealHom (G w))]
  apply finprod_congr
  intro p
  cases p with
  | inf w =>
    have hF : F (Place.inf w) = 1 := standard_hat_infinite_zero w
    rw [hF]
    split
    · rename_i h
      obtain ⟨z,hz⟩ := h
      cases hz
    · rfl
  | fin w =>
    have hF : F (Place.fin w) = Complex.ofRealHom (G w) := standard_hat_finite_zero w
    rw [hF]
    split
    · rename_i h
      have he : Classical.choose h = w := hinj (Classical.choose_spec h)
      rw [he]
    · rename_i h
      exact False.elim (h (mem_range_self w))

private theorem finiteSelfDualMassProduct_eq (K : Type*) [Field K] [NumberField K] :
    finiteSelfDualMassProduct K = (Real.sqrt |(discr K : ℝ)|)⁻¹ := by
  have hs := finiteLocalSelfDualProduct_square_eq_inv_discriminant K
  have hm : 0 ≤ finiteSelfDualMassProduct K :=
    finprod_nonneg (fun _ => ENNReal.toReal_nonneg)
  have hd : 0 < |(discr K : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
  have hq : 0 < Real.sqrt |(discr K : ℝ)| := Real.sqrt_pos.mpr hd
  have he : ((Real.sqrt |(discr K : ℝ)|)⁻¹)^2 = |(discr K : ℝ)|⁻¹ := by
    rw [inv_pow,Real.sq_sqrt hd.le]
  change (finiteSelfDualMassProduct K)^2 = _ at hs
  have hh : finiteSelfDualMassProduct K ^ 2 =
      ((Real.sqrt |(discr K : ℝ)|)⁻¹)^2 := hs.trans he.symm
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hh) with h|h
  · exact h
  · exfalso
    linarith [inv_pos.mpr hq]

/-- The actual class volume, in the finite-unit/real-log Haar
normalization used by the regular elliptic class terms. -/
theorem ideleClassShell_volume_eq_dedekindResidue (K : Type) [Field K] [NumberField K] :
    ((Idele.classSlice K) {t : Idele K | Idele.moduleCharacter t ∈ Icc (1 : ℝ) (Real.exp 1)}).toReal =
      Real.sqrt |(discr K : ℝ)| * dedekindZeta_residue K := by
  let := Thesis.assemblyStepLTheory.{0}
  obtain ⟨C,_,hCfin,hC⟩ := exists_ideleClassSlice_logMap K
  let ψ : CFT.Hecke K := 1
  let f := ψ.standard
  have hf : Thesis.Test f := ψ.test_standard
  have hTf := hf.regular
  have hTg := hf.hat.regular
  have hp := hf.thetaStar_pair
  have hres := tatePair_realResidue C hCfin hC hTf hTg hp
  have hZ : ∀ s : ℝ, 1 < s →
      Thesis.Tate.zeta (Thesis.thetaStar f) 1 (s : ℂ) =
        dedekindZeta K (s : ℂ) / ψ.invArch (s : ℂ) := by
    intro s hs
    have hc : 1 < (s : ℂ).re := by simpa using hs
    have hne := ψ.invArch_ne (s := (s : ℂ)) (by simpa using (show 0<s by linarith))
    have hz := CFT.Hecke.L_eq_arch_mul_Z ψ hne
    change (1 : CFT.Hecke K).L ∅ (s : ℂ) = _ at hz
    rw [trivialL_eq_dedekindZeta K hc] at hz
    have ht := hf.zetaPair.completed_eq ψ hc
    change Thesis.Z f ψ (s : ℂ) = _ at ht
    rw [← ht]
    apply (eq_div_iff hne).mpr
    rw [mul_comm]
    exact hz.symm
  have hΓ : Tendsto (fun s : ℝ => ψ.invArch (s : ℂ)) (𝓝[>] (1:ℝ)) (𝓝 1) := by
    have hc : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] (1:ℝ)) (𝓝 1) := by
      simpa using (Complex.continuous_ofReal.continuousAt (x := (1:ℝ))).mono_left nhdsWithin_le_nhds
    have hx := ((ψ.analyticAt_invArch 1).continuousAt.tendsto).comp hc
    simpa [ψ,trivial_invArch_at_one, Function.comp_def] using hx
  have hnum := tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have hres' := hnum.div hΓ one_ne_zero
  have hres'' : Tendsto (fun s : ℝ => ((s-1:ℝ) : ℂ) *
      Thesis.Tate.zeta (Thesis.thetaStar f) 1 (s : ℂ))
      (𝓝[>] 1) (𝓝 (dedekindZeta_residue K : ℂ)) := by
    rw [div_one] at hres'
    refine hres'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    change (((s : ℂ) - 1) * dedekindZeta K (s : ℂ)) / ψ.invArch (s : ℂ) = _
    rw [hZ s hs]
    push_cast
    ring
  have he := tendsto_nhds_unique hres hres''
  rw [standard_hat_tensor_zero K,finiteSelfDualMassProduct_eq K] at he
  have hreal := congrArg Complex.re he
  have hmass : C.toReal = Real.sqrt |(discr K : ℝ)| * dedekindZeta_residue K := by
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at hreal
    have hd : 0 < Real.sqrt |(discr K : ℝ)| :=
      Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
    field_simp [hd.ne'] at hreal
    linarith
  rw [normShell_measure_from_logMap C hC,hmass]

end TruthMines.Results.GL4BeyondEndoscopy
